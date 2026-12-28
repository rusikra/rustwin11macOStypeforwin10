#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

use chrono::{Datelike, Local, Timelike};
use eframe::egui;
use std::ffi::c_void;
use std::os::windows::process::CommandExt;
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use windows::core::{w, PCWSTR};
use windows::Win32::Foundation::{BOOL, HWND, LPARAM, POINT, RECT, TRUE};
use windows::Win32::Graphics::Dwm::{DwmGetWindowAttribute, DWMWA_CLOAKED};
use windows::Win32::Media::Audio::Endpoints::IAudioEndpointVolume;
use windows::Win32::Media::Audio::{eConsole, eRender, IMMDeviceEnumerator, MMDeviceEnumerator};
use windows::Win32::System::Com::{
    CoCreateInstance, CoInitializeEx, CLSCTX_ALL, COINIT_MULTITHREADED,
};
use windows::Win32::System::Power::{GetSystemPowerStatus, SYSTEM_POWER_STATUS};
use windows::Win32::UI::HiDpi::GetDpiForSystem;
use windows::Win32::UI::Input::KeyboardAndMouse::{
    keybd_event, GetAsyncKeyState, KEYBD_EVENT_FLAGS, KEYEVENTF_KEYUP, VK_CONTROL, VK_LWIN,
    VK_MENU, VK_SHIFT,
};
use windows::Win32::UI::WindowsAndMessaging::{
    EnumWindows, FindWindowExW, FindWindowW, GetClassNameW, GetCursorPos, GetForegroundWindow,
    GetSystemMetrics, GetWindow, GetWindowLongW, GetWindowRect, GetWindowTextW, IsIconic,
    IsWindowVisible, SetForegroundWindow, ShowWindow, SystemParametersInfoW, GWL_EXSTYLE,
    GW_OWNER, SM_CXSCREEN, SM_CYSCREEN, SPIF_SENDCHANGE, SPI_GETWORKAREA, SPI_SETWORKAREA,
    SW_HIDE, SW_MINIMIZE, SW_RESTORE, SW_SHOW, SYSTEM_PARAMETERS_INFO_UPDATE_FLAGS,
    WS_EX_APPWINDOW, WS_EX_TOOLWINDOW,
};

const CREATE_NO_WINDOW: u32 = 0x0800_0000;
const TOP_BAR_HEIGHT: f32 = 30.0;
const DOCK_HEIGHT: f32 = 62.0;
const DOCK_MARGIN_BOTTOM: f32 = 10.0;
const HUD_SHOW_SECS: f32 = 2.0;

#[derive(Clone)]
struct WindowEntry {
    hwnd_raw: isize,
    title: String,
    monogram: String,
    is_active: bool,
    is_minimized: bool,
    color: [u8; 3],
}

#[derive(Default)]
struct SharedState {
    volume: f32,
    muted: bool,
    volume_triggered: bool,
    pending_volume: Option<f32>,
    pending_mute: Option<bool>,
    active_app_title: String,
    open_windows: Vec<WindowEntry>,
    battery_pct: Option<u8>,
    battery_charging: bool,
    fullscreen_app_active: bool,
    hide_win10_traces: bool,
    auto_hide_fullscreen: bool,
    dark_mode_applied: bool,
    emergency_exit: bool,
}

struct ShellGuard {
    orig_work_area: RECT,
    has_orig_work_area: bool,
    restored: bool,
}

impl ShellGuard {
    fn init(screen_w: i32, screen_h: i32, scale: f32) -> Self {
        let mut orig_work_area = RECT::default();
        let has_orig = unsafe {
            SystemParametersInfoW(
                SPI_GETWORKAREA,
                0,
                Some(&mut orig_work_area as *mut RECT as *mut c_void),
                SYSTEM_PARAMETERS_INFO_UPDATE_FLAGS(0),
            )
            .is_ok()
        };

        let guard = Self {
            orig_work_area,
            has_orig_work_area: has_orig,
            restored: false,
        };
        guard.apply_shell_mode(screen_w, screen_h, scale, true);
        guard
    }

    fn apply_shell_mode(&self, screen_w: i32, screen_h: i32, scale: f32, hide: bool) {
        unsafe {
            set_win10_taskbars_visible(!hide);
            if hide {
                let top_px = (TOP_BAR_HEIGHT * scale).round() as i32;
                let bottom_reserve = ((DOCK_HEIGHT + DOCK_MARGIN_BOTTOM + 6.0) * scale).round() as i32;
                let mut new_rect = RECT {
                    left: 0,
                    top: top_px,
                    right: screen_w,
                    bottom: (screen_h - bottom_reserve).max(top_px + 200),
                };
                let _ = SystemParametersInfoW(
                    SPI_SETWORKAREA,
                    0,
                    Some(&mut new_rect as *mut RECT as *mut c_void),
                    SPIF_SENDCHANGE,
                );
            } else if self.has_orig_work_area {
                let mut orig = self.orig_work_area;
                let _ = SystemParametersInfoW(
                    SPI_SETWORKAREA,
                    0,
                    Some(&mut orig as *mut RECT as *mut c_void),
                    SPIF_SENDCHANGE,
                );
            }
        }
    }

    fn restore(&mut self) {
        if self.restored {
            return;
        }
        self.restored = true;
        unsafe {
            set_win10_taskbars_visible(true);
            if self.has_orig_work_area {
                let mut orig = self.orig_work_area;
                let _ = SystemParametersInfoW(
                    SPI_SETWORKAREA,
                    0,
                    Some(&mut orig as *mut RECT as *mut c_void),
                    SPIF_SENDCHANGE,
                );
            }
        }
    }
}

impl Drop for ShellGuard {
    fn drop(&mut self) {
        self.restore();
    }
}

unsafe fn set_win10_taskbars_visible(visible: bool) {
    let cmd = if visible { SW_SHOW } else { SW_HIDE };

    if let Ok(tray) = FindWindowW(w!("Shell_TrayWnd"), PCWSTR::null()) {
        if !tray.is_invalid() {
            let _ = ShowWindow(tray, cmd);
        }
    }

    let mut sec = HWND::default();
    loop {
        match FindWindowExW(HWND::default(), sec, w!("Shell_SecondaryTrayWnd"), PCWSTR::null()) {
            Ok(h) if !h.is_invalid() => {
                let _ = ShowWindow(h, cmd);
                sec = h;
            }
            _ => break,
        }
    }
}

/// Прячет стандартный чёрный ползунок громкости Windows 10 сверху слева
unsafe fn hide_win10_volume_osd() {
    let mut prev = HWND::default();
    loop {
        match FindWindowExW(HWND::default(), prev, w!("NativeHWNDHost"), w!("")) {
            Ok(hwnd) if !hwnd.is_invalid() => {
                prev = hwnd;
                if IsWindowVisible(hwnd).as_bool() {
                    let has_dui = FindWindowExW(hwnd, HWND::default(), w!("DirectUIHWND"), PCWSTR::null())
                        .map(|h| !h.is_invalid())
                        .unwrap_or(false);
                    if has_dui {
                        let mut r = RECT::default();
                        if GetWindowRect(hwnd, &mut r).is_ok() {
                            let w = r.right - r.left;
                            let h = r.bottom - r.top;
                            if w > 0 && w < 460 && h > 0 && h < 260 && r.left < 180 && r.top < 180 {
                                let _ = ShowWindow(hwnd, SW_HIDE);
                            }
                        }
                    }
                }
            }
            _ => break,
        }
    }
}

unsafe fn get_window_title(hwnd: HWND) -> String {
    let mut buf = [0u16; 256];
    let len = GetWindowTextW(hwnd, &mut buf);
    if len > 0 {
        String::from_utf16_lossy(&buf[..len as usize])
    } else {
        String::new()
    }
}

unsafe fn get_window_class(hwnd: HWND) -> String {
    let mut buf = [0u16; 128];
    let len = GetClassNameW(hwnd, &mut buf);
    if len > 0 {
        String::from_utf16_lossy(&buf[..len as usize])
    } else {
        String::new()
    }
}

fn color_from_str(s: &str) -> [u8; 3] {
    let palette: [[u8; 3]; 8] = [
        [56, 132, 255],  // macOS Blue
        [175, 82, 222],  // Purple
        [255, 69, 58],   // Coral Red
        [48, 209, 88],   // Emerald
        [255, 159, 10],  // Amber
        [100, 210, 255], // Sky Cyan
        [255, 55, 95],   // Pink
        [94, 92, 230],   // Indigo
    ];
    let hash = s.bytes().fold(0usize, |acc, b| acc.wrapping_mul(31).wrapping_add(b as usize));
    palette[hash % palette.len()]
}

fn make_monogram(title: &str) -> String {
    let clean = title
        .rsplit(" - ")
        .next()
        .unwrap_or(title)
        .trim();
    let chars: Vec<char> = clean.chars().filter(|c| c.is_alphanumeric()).take(2).collect();
    if chars.is_empty() {
        "W".to_string()
    } else {
        chars.into_iter().collect::<String>().to_uppercase()
    }
}

struct EnumCollector {
    fg_raw: isize,
    entries: Vec<WindowEntry>,
}

unsafe extern "system" fn enum_windows_proc(hwnd: HWND, lparam: LPARAM) -> BOOL {
    let collector = &mut *(lparam.0 as *mut EnumCollector);

    if !IsWindowVisible(hwnd).as_bool() {
        return TRUE;
    }

    let ex_style = GetWindowLongW(hwnd, GWL_EXSTYLE) as u32;
    if (ex_style & WS_EX_TOOLWINDOW.0) != 0 {
        return TRUE;
    }

    let has_owner = GetWindow(hwnd, GW_OWNER)
        .map(|h| !h.is_invalid())
        .unwrap_or(false);
    if has_owner && (ex_style & WS_EX_APPWINDOW.0) == 0 {
        return TRUE;
    }

    let mut cloaked: u32 = 0;
    let is_cloaked = DwmGetWindowAttribute(
        hwnd,
        DWMWA_CLOAKED,
        &mut cloaked as *mut u32 as *mut c_void,
        std::mem::size_of::<u32>() as u32,
    )
    .is_ok()
        && cloaked != 0;
    if is_cloaked {
        return TRUE;
    }

    let title = get_window_title(hwnd);
    if title.is_empty() || title == "WinMacShell" || title == "Program Manager" {
        return TRUE;
    }

    let class = get_window_class(hwnd);
    if matches!(
        class.as_str(),
        "Progman"
            | "WorkerW"
            | "Shell_TrayWnd"
            | "Shell_SecondaryTrayWnd"
            | "Windows.UI.Core.CoreWindow"
            | "NativeHWNDHost"
    ) {
        return TRUE;
    }

    let hwnd_raw = hwnd.0 as isize;
    let monogram = make_monogram(&title);
    let color = color_from_str(&monogram);
    let is_active = hwnd_raw == collector.fg_raw;
    let is_minimized = IsIconic(hwnd).as_bool();

    collector.entries.push(WindowEntry {
        hwnd_raw,
        title,
        monogram,
        is_active,
        is_minimized,
        color,
    });

    TRUE
}

fn spawn_system_thread(shared: Arc<Mutex<SharedState>>, stop_flag: Arc<AtomicBool>, screen_w: i32, screen_h: i32) {
    thread::spawn(move || unsafe {
        let _ = CoInitializeEx(None, COINIT_MULTITHREADED);

        let get_endpoint = || -> windows::core::Result<IAudioEndpointVolume> {
            let enumerator: IMMDeviceEnumerator =
                CoCreateInstance(&MMDeviceEnumerator, None, CLSCTX_ALL)?;
            let device = enumerator.GetDefaultAudioEndpoint(eRender, eConsole)?;
            device.Activate(CLSCTX_ALL, None)
        };

        let mut endpoint = get_endpoint().ok();
        let mut last_vol: f32 = -1.0;
        let mut last_mute = false;
        let mut first_read = true;
        let mut tick: u32 = 0;

        while !stop_flag.load(Ordering::Relaxed) {
            // Аварийный выход по Ctrl + Shift + Alt + Q
            let ctrl = (GetAsyncKeyState(VK_CONTROL.0 as i32) as u16 & 0x8000) != 0;
            let shift = (GetAsyncKeyState(VK_SHIFT.0 as i32) as u16 & 0x8000) != 0;
            let alt = (GetAsyncKeyState(VK_MENU.0 as i32) as u16 & 0x8000) != 0;
            let q = (GetAsyncKeyState(b'Q' as i32) as u16 & 0x8000) != 0;
            if ctrl && shift && alt && q {
                shared.lock().unwrap().emergency_exit = true;
                break;
            }

            // 1. Аудио (каждые 35 мс)
            if endpoint.is_none() {
                endpoint = get_endpoint().ok();
            }

            let (req_vol, req_mute, hide_traces) = {
                let mut st = shared.lock().unwrap();
                (
                    st.pending_volume.take(),
                    st.pending_mute.take(),
                    st.hide_win10_traces,
                )
            };

            if hide_traces {
                hide_win10_volume_osd();
            }

            if let Some(ref ep) = endpoint {
                if let Some(v) = req_vol {
                    let v = v.clamp(0.0, 1.0);
                    let _ = ep.SetMasterVolumeLevelScalar(v, std::ptr::null());
                    if v > 0.01 {
                        let _ = ep.SetMute(BOOL::from(false), std::ptr::null());
                    }
                    last_vol = v;
                }
                if let Some(m) = req_mute {
                    let _ = ep.SetMute(BOOL::from(m), std::ptr::null());
                    last_mute = m;
                }

                match (ep.GetMasterVolumeLevelScalar(), ep.GetMute()) {
                    (Ok(vol), Ok(mute_bool)) => {
                        let muted = mute_bool.as_bool();
                        if (vol - last_vol).abs() > 0.005 || muted != last_mute {
                            last_vol = vol;
                            last_mute = muted;
                            let mut st = shared.lock().unwrap();
                            st.volume = vol;
                            st.muted = muted;
                            if !first_read {
                                st.volume_triggered = true;
                            }
                            first_read = false;
                        }
                    }
                    _ => {
                        endpoint = None;
                    }
                }
            }

            // 2. Окна, батарея, fullscreen и удержание скрытия панели Win 10 (раз в ~350 мс)
            if tick % 10 == 0 {
                if hide_traces {
                    if let Ok(tray) = FindWindowW(w!("Shell_TrayWnd"), PCWSTR::null()) {
                        if !tray.is_invalid() && IsWindowVisible(tray).as_bool() {
                            set_win10_taskbars_visible(false);
                        }
                    }
                }

                let fg = GetForegroundWindow();
                let mut fg_title = String::from("Рабочий стол");
                let mut is_fullscreen = false;

                if !fg.is_invalid() {
                    let t = get_window_title(fg);
                    let c = get_window_class(fg);
                    if !t.is_empty() && t != "WinMacShell" && t != "Program Manager" {
                        fg_title = t.rsplit(" - ").next().unwrap_or(&t).trim().to_string();
                        if !matches!(c.as_str(), "Progman" | "WorkerW" | "Shell_TrayWnd") {
                            let mut r = RECT::default();
                            if GetWindowRect(fg, &mut r).is_ok() {
                                if r.left <= 0 && r.top <= 0 && r.right >= screen_w && r.bottom >= screen_h {
                                    is_fullscreen = true;
                                }
                            }
                        }
                    }
                }

                let mut collector = EnumCollector {
                    fg_raw: fg.0 as isize,
                    entries: Vec::new(),
                };
                let _ = EnumWindows(
                    Some(enum_windows_proc),
                    LPARAM(&mut collector as *mut EnumCollector as isize),
                );
                collector.entries.truncate(10);

                let mut power = SYSTEM_POWER_STATUS::default();
                let (bat_pct, charging) = if GetSystemPowerStatus(&mut power).is_ok() {
                    if power.BatteryFlag == 128 || power.BatteryLifePercent == 255 {
                        (None, false)
                    } else {
                        (Some(power.BatteryLifePercent), power.ACLineStatus == 1)
                    }
                } else {
                    (None, false)
                };

                let mut st = shared.lock().unwrap();
                st.active_app_title = fg_title;
                st.open_windows = collector.entries;
                st.battery_pct = bat_pct;
                st.battery_charging = charging;
                st.fullscreen_app_active = is_fullscreen;
            }

            tick = tick.wrapping_add(1);
            thread::sleep(Duration::from_millis(35));
        }
    });
}

fn run_hidden_cmd(args: &[&str]) {
    let _ = Command::new("cmd")
        .args(args)
        .creation_flags(CREATE_NO_WINDOW)
        .spawn();
}

fn trigger_win_key() {
    unsafe {
        keybd_event(VK_LWIN.0 as u8, 0, KEYBD_EVENT_FLAGS(0), 0);
        keybd_event(VK_LWIN.0 as u8, 0, KEYEVENTF_KEYUP, 0);
    }
}

fn trigger_win_search() {
    unsafe {
        keybd_event(VK_LWIN.0 as u8, 0, KEYBD_EVENT_FLAGS(0), 0);
        keybd_event(b'S', 0, KEYBD_EVENT_FLAGS(0), 0);
        keybd_event(b'S', 0, KEYEVENTF_KEYUP, 0);
        keybd_event(VK_LWIN.0 as u8, 0, KEYEVENTF_KEYUP, 0);
    }
}

fn apply_windows_dark_theme(enable: bool) {
    let val = if enable { "0" } else { "1" };
    run_hidden_cmd(&[
        "/C",
        "reg",
        "add",
        r"HKCU\Software\Microsoft\Windows\CurrentVersion\Themes\Personalize",
        "/v",
        "AppsUseLightTheme",
        "/t",
        "REG_DWORD",
        "/d",
        val,
        "/f",
    ]);
    run_hidden_cmd(&[
        "/C",
        "reg",
        "add",
        r"HKCU\Software\Microsoft\Windows\CurrentVersion\Themes\Personalize",
        "/v",
        "SystemUsesLightTheme",
        "/t",
        "REG_DWORD",
        "/d",
        val,
        "/f",
    ]);
}

fn focus_or_toggle_window(hwnd_raw: isize, is_active: bool, is_minimized: bool) {
    unsafe {
        let hwnd = HWND(hwnd_raw as *mut c_void);
        if is_active && !is_minimized {
            let _ = ShowWindow(hwnd, SW_MINIMIZE);
        } else {
            if is_minimized {
                let _ = ShowWindow(hwnd, SW_RESTORE);
            }
            let _ = SetForegroundWindow(hwnd);
        }
    }
}

fn format_ru_datetime() -> String {
    let now = Local::now();
    let weekdays = ["Пн", "Вт", "Ср", "Чт", "Пт", "Сб", "Вс"];
    let months = [
        "янв", "фев", "мар", "апр", "май", "июн", "июл", "авг", "сен", "окт", "ноя", "дек",
    ];
    let wd = weekdays[now.weekday().num_days_from_monday() as usize];
    let mon = months[now.month0() as usize];
    format!("{}, {} {}  {:02}:{:02}", wd, now.day(), mon, now.hour(), now.minute())
}

fn truncate_chars(s: &str, max: usize) -> String {
    let count = s.chars().count();
    if count <= max {
        s.to_string()
    } else {
        let mut out: String = s.chars().take(max.saturating_sub(1)).collect();
        out.push('…');
        out
    }
}

struct WinMacApp {
    shared: Arc<Mutex<SharedState>>,
    stop_flag: Arc<AtomicBool>,
    guard: ShellGuard,
    screen_w_px: i32,
    screen_h_px: i32,
    dpi_scale: f32,
    display_volume: f32,
    hud_alpha: f32,
    hud_last_active: Instant,
    show_launcher: bool,
    show_control_center: bool,
    show_apple_menu: bool,
    mouse_passthrough: bool,
    interactive_rects: Vec<egui::Rect>,
}

impl WinMacApp {
    fn new(
        shared: Arc<Mutex<SharedState>>,
        stop_flag: Arc<AtomicBool>,
        guard: ShellGuard,
        screen_w_px: i32,
        screen_h_px: i32,
        dpi_scale: f32,
    ) -> Self {
        let vol = shared.lock().unwrap().volume;
        Self {
            shared,
            stop_flag,
            guard,
            screen_w_px,
            screen_h_px,
            dpi_scale,
            display_volume: vol,
            hud_alpha: 0.0,
            hud_last_active: Instant::now() - Duration::from_secs(10),
            show_launcher: false,
            show_control_center: false,
            show_apple_menu: false,
            mouse_passthrough: true,
            interactive_rects: Vec::new(),
        }
    }

    fn safe_exit(&mut self, ctx: &egui::Context) {
        self.stop_flag.store(true, Ordering::Relaxed);
        self.guard.restore();
        ctx.send_viewport_cmd(egui::ViewportCommand::Close);
    }
}

impl eframe::App for WinMacApp {
    fn clear_color(&self, _visuals: &egui::Visuals) -> [f32; 4] {
        [0.0, 0.0, 0.0, 0.0]
    }

    fn update(&mut self, ctx: &egui::Context, _frame: &mut eframe::Frame) {
        let (
            sys_vol,
            sys_muted,
            vol_triggered,
            active_app,
            open_windows,
            battery_pct,
            battery_charging,
            fullscreen_active,
            hide_traces,
            auto_hide_fs,
            dark_mode,
            emergency_exit,
        ) = {
            let mut st = self.shared.lock().unwrap();
            let trig = st.volume_triggered;
            st.volume_triggered = false;
            (
                st.volume,
                st.muted,
                trig,
                st.active_app_title.clone(),
                st.open_windows.clone(),
                st.battery_pct,
                st.battery_charging,
                st.fullscreen_app_active,
                st.hide_win10_traces,
                st.auto_hide_fullscreen,
                st.dark_mode_applied,
                st.emergency_exit,
            )
        };

        if emergency_exit {
            self.safe_exit(ctx);
            return;
        }

        if vol_triggered {
            self.hud_last_active = Instant::now();
        }

        // Читаем глобальную позицию курсора (работает даже при MousePassthrough!)
        let ppp = ctx.pixels_per_point().max(0.5);
        let global_cursor = unsafe {
            let mut pt = POINT::default();
            if GetCursorPos(&mut pt).is_ok() {
                Some(egui::pos2(pt.x as f32 / ppp, pt.y as f32 / ppp))
            } else {
                None
            }
        };

        // Режим автоскрытия, если открыта игра или видео на весь экран
        if fullscreen_active && auto_hide_fs {
            if !self.mouse_passthrough {
                self.mouse_passthrough = true;
                ctx.send_viewport_cmd(egui::ViewportCommand::MousePassthrough(true));
            }
            ctx.request_repaint_after(Duration::from_millis(200));
            return;
        }

        // Управляем MousePassthrough по попаданию курсора в наши панели
        let any_popup_open = self.show_launcher || self.show_control_center || self.show_apple_menu;
        let cursor_over_ui = global_cursor
            .map(|p| self.interactive_rects.iter().any(|r| r.expand(4.0).contains(p)))
            .unwrap_or(false);

        let should_passthrough = !(cursor_over_ui || any_popup_open);
        if should_passthrough != self.mouse_passthrough {
            self.mouse_passthrough = should_passthrough;
            ctx.send_viewport_cmd(egui::ViewportCommand::MousePassthrough(should_passthrough));
        }

        // Анимация HUD громкости
        let dt = ctx.input(|i| i.stable_dt).min(0.05);
        let hud_visible = self.hud_last_active.elapsed().as_secs_f32() < HUD_SHOW_SECS
            && !self.show_control_center;
        let target_hud_alpha = if hud_visible { 1.0 } else { 0.0 };
        self.hud_alpha += (target_hud_alpha - self.hud_alpha) * (12.0 * dt).min(1.0);
        if (target_hud_alpha - self.hud_alpha).abs() < 0.01 {
            self.hud_alpha = target_hud_alpha;
        }

        let target_vol = if sys_muted { 0.0 } else { sys_vol };
        self.display_volume += (target_vol - self.display_volume) * (18.0 * dt).min(1.0);

        self.interactive_rects.clear();
        let mut should_exit = false;
        let mut toggle_hide_traces: Option<bool> = None;

        egui::CentralPanel::default()
            .frame(egui::Frame::none())
            .show(ctx, |ui| {
                let screen = ctx.screen_rect();
                let painter = ui.painter();

                // Закрываем открытые всплывающие меню при клике по пустому месту
                if any_popup_open && ctx.input(|i| i.pointer.any_pressed()) {
                    if let Some(pos) = ctx.input(|i| i.pointer.interact_pos()) {
                        let clicked_inside = self
                            .interactive_rects
                            .iter()
                            .any(|r| r.contains(pos));
                        // Проверим также после отрисовки через флаг ниже;
                        // здесь обработаем мягко: закрытие делаем если клик мимо всех панелей
                        let _ = clicked_inside;
                    }
                }

                // =========================================================
                // 1. ВЕРХНИЙ MACOS MENU BAR
                // =========================================================
                let top_rect = egui::Rect::from_min_size(
                    screen.min,
                    egui::vec2(screen.width(), TOP_BAR_HEIGHT),
                );
                self.interactive_rects.push(top_rect);

                painter.rect_filled(
                    top_rect,
                    egui::Rounding::ZERO,
                    egui::Color32::from_rgba_unmultiplied(18, 19, 24, 218),
                );
                painter.line_segment(
                    [
                        egui::pos2(top_rect.left(), top_rect.bottom()),
                        egui::pos2(top_rect.right(), top_rect.bottom()),
                    ],
                    egui::Stroke::new(1.0, egui::Color32::from_rgba_unmultiplied(255, 255, 255, 24)),
                );

                // Левая кнопка: WinMac Menu
                let brand_rect = egui::Rect::from_min_size(
                    egui::pos2(8.0, 3.0),
                    egui::vec2(34.0, TOP_BAR_HEIGHT - 6.0),
                );
                let brand_resp = ui.interact(brand_rect, ui.id().with("top_brand"), egui::Sense::click());
                if brand_resp.hovered() || self.show_apple_menu {
                    painter.rect_filled(
                        brand_rect,
                        egui::Rounding::same(6.0),
                        egui::Color32::from_rgba_unmultiplied(255, 255, 255, 32),
                    );
                    ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                }
                draw_win11_logo(painter, brand_rect.center(), 13.0, false);
                if brand_resp.clicked() {
                    self.show_apple_menu = !self.show_apple_menu;
                    self.show_control_center = false;
                    self.show_launcher = false;
                }

                // Имя активного приложения рядом с логотипом (как в macOS)
                let app_label = truncate_chars(&active_app, 32);
                painter.text(
                    egui::pos2(brand_rect.right() + 10.0, top_rect.center().y),
                    egui::Align2::LEFT_CENTER,
                    app_label,
                    egui::FontId::proportional(13.0),
                    egui::Color32::from_rgba_unmultiplied(245, 245, 250, 240),
                );

                // Правая часть Menu Bar: Часы + Control Center + Звук + Батарея
                let clock_str = format_ru_datetime();
                let clock_rect = egui::Rect::from_min_size(
                    egui::pos2(screen.right() - 154.0, 3.0),
                    egui::vec2(146.0, TOP_BAR_HEIGHT - 6.0),
                );
                let clock_resp = ui.interact(clock_rect, ui.id().with("top_clock"), egui::Sense::click());
                if clock_resp.hovered() {
                    painter.rect_filled(
                        clock_rect,
                        egui::Rounding::same(6.0),
                        egui::Color32::from_rgba_unmultiplied(255, 255, 255, 22),
                    );
                    ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                }
                painter.text(
                    clock_rect.center(),
                    egui::Align2::CENTER_CENTER,
                    clock_str,
                    egui::FontId::proportional(12.5),
                    egui::Color32::from_rgba_unmultiplied(245, 245, 250, 245),
                );
                if clock_resp.clicked() {
                    self.show_control_center = !self.show_control_center;
                    self.show_apple_menu = false;
                    self.show_launcher = false;
                }

                // Кнопка Control Center (две macOS-капсулы)
                let cc_btn_rect = egui::Rect::from_min_size(
                    egui::pos2(clock_rect.left() - 34.0, 3.0),
                    egui::vec2(30.0, TOP_BAR_HEIGHT - 6.0),
                );
                let cc_resp = ui.interact(cc_btn_rect, ui.id().with("top_cc"), egui::Sense::click());
                if cc_resp.hovered() || self.show_control_center {
                    painter.rect_filled(
                        cc_btn_rect,
                        egui::Rounding::same(6.0),
                        egui::Color32::from_rgba_unmultiplied(255, 255, 255, 32),
                    );
                    ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                }
                draw_control_center_icon(painter, cc_btn_rect.center());
                if cc_resp.clicked() {
                    self.show_control_center = !self.show_control_center;
                    self.show_apple_menu = false;
                    self.show_launcher = false;
                }

                // Кнопка звука в верхнем баре
                let vol_btn_rect = egui::Rect::from_min_size(
                    egui::pos2(cc_btn_rect.left() - 34.0, 3.0),
                    egui::vec2(30.0, TOP_BAR_HEIGHT - 6.0),
                );
                let vol_resp = ui.interact(vol_btn_rect, ui.id().with("top_vol"), egui::Sense::click());
                if vol_resp.hovered() {
                    painter.rect_filled(
                        vol_btn_rect,
                        egui::Rounding::same(6.0),
                        egui::Color32::from_rgba_unmultiplied(255, 255, 255, 26),
                    );
                    ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                }
                draw_mac_speaker(painter, vol_btn_rect.center(), sys_vol, sys_muted, 1.0, 0.72);
                if vol_resp.clicked() {
                    self.show_control_center = !self.show_control_center;
                    self.show_apple_menu = false;
                    self.show_launcher = false;
                }

                // Батарея (если ноутбук)
                if let Some(pct) = battery_pct {
                    let bat_rect = egui::Rect::from_min_size(
                        egui::pos2(vol_btn_rect.left() - 62.0, 3.0),
                        egui::vec2(56.0, TOP_BAR_HEIGHT - 6.0),
                    );
                    painter.text(
                        egui::pos2(bat_rect.left() + 22.0, bat_rect.center().y),
                        egui::Align2::RIGHT_CENTER,
                        format!("{}%", pct),
                        egui::FontId::proportional(11.5),
                        egui::Color32::from_rgba_unmultiplied(230, 230, 238, 220),
                    );
                    draw_battery_icon(
                        painter,
                        egui::pos2(bat_rect.right() - 16.0, bat_rect.center().y),
                        pct,
                        battery_charging,
                    );
                }

                // =========================================================
                // 2. НИЖНИЙ ГИБРИДНЫЙ DOCK (WIN 11 + MACOS GLASS)
                // =========================================================
                let pinned_count = 6; // Пуск, Поиск, Проводник, Браузер, Терминал, Параметры
                let running_count = open_windows.len();
                let item_size = 44.0;
                let item_gap = 8.0;
                let sep_width = if running_count > 0 { 16.0 } else { 0.0 };
                let dock_padding = 14.0;

                let total_items = pinned_count + running_count;
                let dock_w = (dock_padding * 2.0
                    + (total_items as f32) * item_size
                    + ((total_items.saturating_sub(1)) as f32) * item_gap
                    + sep_width)
                    .min(screen.width() - 32.0);

                let dock_rect = egui::Rect::from_min_size(
                    egui::pos2(
                        (screen.width() - dock_w) * 0.5,
                        screen.height() - DOCK_HEIGHT - DOCK_MARGIN_BOTTOM,
                    ),
                    egui::vec2(dock_w, DOCK_HEIGHT),
                );
                self.interactive_rects.push(dock_rect);

                // Тень и корпус матового стекла Dock
                painter.rect_filled(
                    dock_rect.expand(2.0),
                    egui::Rounding::same(22.0),
                    egui::Color32::from_rgba_unmultiplied(0, 0, 0, 70),
                );
                painter.rect(
                    dock_rect,
                    egui::Rounding::same(20.0),
                    egui::Color32::from_rgba_unmultiplied(24, 25, 32, 224),
                    egui::Stroke::new(1.0, egui::Color32::from_rgba_unmultiplied(255, 255, 255, 42)),
                );

                let mut x = dock_rect.left() + dock_padding;
                let center_y = dock_rect.center().y - 1.0;

                let pinned_items: [(&str, &str); 6] = [
                    ("start", "Пуск (Win 11 + Mac)"),
                    ("search", "Поиск Windows"),
                    ("explorer", "Проводник"),
                    ("browser", "Браузер"),
                    ("terminal", "Терминал"),
                    ("settings", "Параметры"),
                ];

                let mut tooltip_to_draw: Option<(egui::Pos2, String)> = None;

                for (key, label) in pinned_items {
                    let base_rect = egui::Rect::from_center_size(
                        egui::pos2(x + item_size * 0.5, center_y),
                        egui::vec2(item_size, item_size),
                    );
                    let resp = ui.interact(base_rect, ui.id().with(format!("dock_{}", key)), egui::Sense::click());
                    let lift = if resp.hovered() { 5.0 } else { 0.0 };
                    let draw_rect = egui::Rect::from_center_size(
                        egui::pos2(base_rect.center().x, base_rect.center().y - lift),
                        egui::vec2(item_size + lift * 0.6, item_size + lift * 0.6),
                    );

                    if resp.hovered() {
                        ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                        tooltip_to_draw = Some((
                            egui::pos2(base_rect.center().x, dock_rect.top() - 16.0),
                            label.to_string(),
                        ));
                    }

                    match key {
                        "start" => {
                            let bg = if self.show_launcher {
                                egui::Color32::from_rgba_unmultiplied(56, 132, 255, 90)
                            } else {
                                egui::Color32::from_rgba_unmultiplied(255, 255, 255, 22)
                            };
                            painter.rect_filled(draw_rect, egui::Rounding::same(12.0), bg);
                            draw_win11_logo(painter, draw_rect.center(), 20.0, true);
                        }
                        "search" => {
                            painter.rect_filled(
                                draw_rect,
                                egui::Rounding::same(12.0),
                                egui::Color32::from_rgba_unmultiplied(255, 255, 255, 20),
                            );
                            draw_search_icon(painter, draw_rect.center());
                        }
                        "explorer" => draw_explorer_icon(painter, draw_rect),
                        "browser" => draw_browser_icon(painter, draw_rect),
                        "terminal" => draw_terminal_icon(painter, draw_rect),
                        "settings" => draw_settings_icon(painter, draw_rect),
                        _ => {}
                    }

                    if resp.clicked() {
                        match key {
                            "start" => {
                                self.show_launcher = !self.show_launcher;
                                self.show_control_center = false;
                                self.show_apple_menu = false;
                            }
                            "search" => trigger_win_search(),
                            "explorer" => {
                                let _ = Command::new("explorer.exe").spawn();
                            }
                            "browser" => run_hidden_cmd(&["/C", "start", "https://"]),
                            "terminal" => {
                                if Command::new("wt.exe").spawn().is_err() {
                                    let _ = Command::new("powershell.exe").spawn();
                                }
                            }
                            "settings" => run_hidden_cmd(&["/C", "start", "ms-settings:"]),
                            _ => {}
                        }
                    }

                    x += item_size + item_gap;
                }

                // Вертикальный разделитель macOS между закреплёнными и открытыми окнами
                if !open_windows.is_empty() {
                    let sep_x = x + 3.0;
                    painter.line_segment(
                        [
                            egui::pos2(sep_x, dock_rect.top() + 14.0),
                            egui::pos2(sep_x, dock_rect.bottom() - 14.0),
                        ],
                        egui::Stroke::new(1.0, egui::Color32::from_rgba_unmultiplied(255, 255, 255, 45)),
                    );
                    x += sep_width;

                    for (idx, win) in open_windows.iter().enumerate() {
                        if x + item_size > dock_rect.right() - dock_padding + 2.0 {
                            break;
                        }
                        let base_rect = egui::Rect::from_center_size(
                            egui::pos2(x + item_size * 0.5, center_y),
                            egui::vec2(item_size, item_size),
                        );
                        let resp = ui.interact(
                            base_rect,
                            ui.id().with(("dock_win", idx, win.hwnd_raw)),
                            egui::Sense::click(),
                        );
                        let lift = if resp.hovered() { 5.0 } else { 0.0 };
                        let draw_rect = egui::Rect::from_center_size(
                            egui::pos2(base_rect.center().x, base_rect.center().y - lift),
                            egui::vec2(item_size + lift * 0.5, item_size + lift * 0.5),
                        );

                        if resp.hovered() {
                            ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                            tooltip_to_draw = Some((
                                egui::pos2(base_rect.center().x, dock_rect.top() - 16.0),
                                truncate_chars(&win.title, 44),
                            ));
                        }

                        let [r, g, b] = win.color;
                        let alpha = if win.is_minimized { 150 } else { 235 };
                        painter.rect(
                            draw_rect,
                            egui::Rounding::same(12.0),
                            egui::Color32::from_rgba_unmultiplied(r, g, b, alpha),
                            egui::Stroke::new(
                                1.0,
                                egui::Color32::from_rgba_unmultiplied(255, 255, 255, 55),
                            ),
                        );
                        painter.text(
                            draw_rect.center(),
                            egui::Align2::CENTER_CENTER,
                            &win.monogram,
                            egui::FontId::proportional(15.0),
                            egui::Color32::WHITE,
                        );

                        // Индикатор активности снизу (полоска Win 11 для активного, точка macOS для остальных)
                        let dot_y = dock_rect.bottom() - 5.0;
                        if win.is_active && !win.is_minimized {
                            let pill = egui::Rect::from_center_size(
                                egui::pos2(base_rect.center().x, dot_y),
                                egui::vec2(14.0, 3.0),
                            );
                            painter.rect_filled(
                                pill,
                                egui::Rounding::same(2.0),
                                egui::Color32::from_rgb(100, 200, 255),
                            );
                        } else {
                            painter.circle_filled(
                                egui::pos2(base_rect.center().x, dot_y),
                                2.0,
                                egui::Color32::from_rgba_unmultiplied(235, 235, 240, 175),
                            );
                        }

                        if resp.clicked() {
                            focus_or_toggle_window(win.hwnd_raw, win.is_active, win.is_minimized);
                        }

                        x += item_size + item_gap;
                    }
                }

                // Стеклянная подсказка над иконкой Dock
                if let Some((pos, text)) = tooltip_to_draw {
                    let approx_w = (text.chars().count() as f32 * 7.6 + 22.0).clamp(76.0, 360.0);
                    let tip_rect = egui::Rect::from_center_size(pos, egui::vec2(approx_w, 26.0));
                    painter.rect(
                        tip_rect,
                        egui::Rounding::same(8.0),
                        egui::Color32::from_rgba_unmultiplied(24, 25, 32, 240),
                        egui::Stroke::new(1.0, egui::Color32::from_rgba_unmultiplied(255, 255, 255, 40)),
                    );
                    painter.text(
                        tip_rect.center(),
                        egui::Align2::CENTER_CENTER,
                        text,
                        egui::FontId::proportional(12.0),
                        egui::Color32::from_rgb(245, 245, 250),
                    );
                }

                // =========================================================
                // 3. ВСПЛЫВАЮЩЕЕ МЕНЮ СЛЕВА СВЕРХУ (MACOS SYSTEM MENU)
                // =========================================================
                if self.show_apple_menu {
                    let menu_rect = egui::Rect::from_min_size(
                        egui::pos2(8.0, TOP_BAR_HEIGHT + 6.0),
                        egui::vec2(236.0, 212.0),
                    );
                    self.interactive_rects.push(menu_rect);

                    painter.rect(
                        menu_rect,
                        egui::Rounding::same(14.0),
                        egui::Color32::from_rgba_unmultiplied(26, 27, 34, 242),
                        egui::Stroke::new(1.0, egui::Color32::from_rgba_unmultiplied(255, 255, 255, 42)),
                    );

                    let items: [(&str, bool); 5] = [
                        ("Параметры Windows", false),
                        ("Диспетчер задач", false),
                        ("Перезапустить Explorer", false),
                        ("Заблокировать экран", false),
                        ("Вернуть Win 10 и выйти", true),
                    ];

                    for (i, (label, is_danger)) in items.iter().enumerate() {
                        let row = egui::Rect::from_min_size(
                            egui::pos2(menu_rect.left() + 8.0, menu_rect.top() + 10.0 + i as f32 * 38.0),
                            egui::vec2(menu_rect.width() - 16.0, 32.0),
                        );
                        let resp = ui.interact(row, ui.id().with(("apple_item", i)), egui::Sense::click());
                        if resp.hovered() {
                            let hover_c = if *is_danger {
                                egui::Color32::from_rgba_unmultiplied(255, 69, 58, 180)
                            } else {
                                egui::Color32::from_rgba_unmultiplied(56, 132, 255, 180)
                            };
                            painter.rect_filled(row, egui::Rounding::same(8.0), hover_c);
                            ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                        }
                        let txt_c = if *is_danger && !resp.hovered() {
                            egui::Color32::from_rgb(255, 110, 100)
                        } else {
                            egui::Color32::from_rgb(245, 245, 250)
                        };
                        painter.text(
                            egui::pos2(row.left() + 12.0, row.center().y),
                            egui::Align2::LEFT_CENTER,
                            *label,
                            egui::FontId::proportional(13.0),
                            txt_c,
                        );

                        if resp.clicked() {
                            self.show_apple_menu = false;
                            match i {
                                0 => run_hidden_cmd(&["/C", "start", "ms-settings:"]),
                                1 => {
                                    let _ = Command::new("taskmgr.exe").spawn();
                                }
                                2 => run_hidden_cmd(&["/C", "taskkill /f /im explorer.exe & start explorer.exe"]),
                                3 => run_hidden_cmd(&["/C", "rundll32.exe user32.dll,LockWorkStation"]),
                                4 => should_exit = true,
                                _ => {}
                            }
                        }
                    }
                }

                // =========================================================
                // 4. CONTROL CENTER (MACOS SONOMA + WIN 11 QUICK SETTINGS)
                // =========================================================
                if self.show_control_center {
                    let cc_w = 320.0;
                    let cc_h = 266.0;
                    let cc_rect = egui::Rect::from_min_size(
                        egui::pos2(screen.right() - cc_w - 10.0, TOP_BAR_HEIGHT + 8.0),
                        egui::vec2(cc_w, cc_h),
                    );
                    self.interactive_rects.push(cc_rect);

                    painter.rect(
                        cc_rect,
                        egui::Rounding::same(18.0),
                        egui::Color32::from_rgba_unmultiplied(24, 25, 33, 242),
                        egui::Stroke::new(1.0, egui::Color32::from_rgba_unmultiplied(255, 255, 255, 45)),
                    );

                    // Заголовок
                    painter.text(
                        egui::pos2(cc_rect.left() + 16.0, cc_rect.top() + 20.0),
                        egui::Align2::LEFT_CENTER,
                        "Пункт управления",
                        egui::FontId::proportional(13.5),
                        egui::Color32::from_rgb(245, 245, 250),
                    );

                    // Карточка громкости
                    let vol_card = egui::Rect::from_min_size(
                        egui::pos2(cc_rect.left() + 14.0, cc_rect.top() + 38.0),
                        egui::vec2(cc_w - 28.0, 62.0),
                    );
                    painter.rect_filled(
                        vol_card,
                        egui::Rounding::same(14.0),
                        egui::Color32::from_rgba_unmultiplied(255, 255, 255, 18),
                    );

                    painter.text(
                        egui::pos2(vol_card.left() + 12.0, vol_card.top() + 15.0),
                        egui::Align2::LEFT_CENTER,
                        "Звук",
                        egui::FontId::proportional(12.0),
                        egui::Color32::from_rgba_unmultiplied(220, 220, 230, 210),
                    );
                    let pct_val = if sys_muted { 0 } else { (sys_vol * 100.0).round() as i32 };
                    painter.text(
                        egui::pos2(vol_card.right() - 12.0, vol_card.top() + 15.0),
                        egui::Align2::RIGHT_CENTER,
                        format!("{}%", pct_val),
                        egui::FontId::proportional(12.0),
                        egui::Color32::from_rgba_unmultiplied(220, 220, 230, 210),
                    );

                    let mute_rect = egui::Rect::from_min_size(
                        egui::pos2(vol_card.left() + 8.0, vol_card.top() + 28.0),
                        egui::vec2(28.0, 26.0),
                    );
                    let mute_resp = ui.interact(mute_rect, ui.id().with("cc_mute"), egui::Sense::click());
                    if mute_resp.hovered() {
                        ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                    }
                    if mute_resp.clicked() {
                        self.shared.lock().unwrap().pending_mute = Some(!sys_muted);
                    }
                    draw_mac_speaker(painter, mute_rect.center(), sys_vol, sys_muted, 1.0, 0.8);

                    let slider_rect = egui::Rect::from_min_max(
                        egui::pos2(mute_rect.right() + 6.0, vol_card.top() + 30.0),
                        egui::pos2(vol_card.right() - 12.0, vol_card.top() + 52.0),
                    );
                    let slider_resp = ui.interact(
                        slider_rect,
                        ui.id().with("cc_vol_slider"),
                        egui::Sense::click_and_drag(),
                    );
                    if slider_resp.hovered() || slider_resp.dragged() {
                        ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                    }
                    if slider_resp.dragged() || slider_resp.clicked() {
                        if let Some(p) = slider_resp.interact_pointer_pos() {
                            let v = ((p.x - slider_rect.left()) / slider_rect.width()).clamp(0.0, 1.0);
                            self.display_volume = v;
                            self.shared.lock().unwrap().pending_volume = Some(v);
                        }
                    }
                    painter.rect_filled(
                        slider_rect,
                        egui::Rounding::same(11.0),
                        egui::Color32::from_rgba_unmultiplied(255, 255, 255, 32),
                    );
                    let fill_w = (slider_rect.width() * self.display_volume).clamp(0.0, slider_rect.width());
                    if fill_w > 1.0 {
                        let eff = fill_w.max(20.0).min(slider_rect.width());
                        let fill_r = egui::Rect::from_min_size(slider_rect.min, egui::vec2(eff, slider_rect.height()));
                        painter.rect_filled(fill_r, egui::Rounding::same(11.0), egui::Color32::from_rgb(245, 245, 248));
                    }

                    // Сетка плиток 2x2 в стиле Win11 / macOS
                    let tile_w = (cc_w - 38.0) * 0.5;
                    let tile_h = 46.0;
                    let grid_top = vol_card.bottom() + 10.0;

                    let tiles = [
                        ("Скрыть Win 10", if hide_traces { "Вкл" } else { "Выкл" }, hide_traces),
                        ("Тёмная тема", if dark_mode { "Применена" } else { "Включить" }, dark_mode),
                        ("Скрывать в играх", if auto_hide_fs { "Авто" } else { "Всегда поверх" }, auto_hide_fs),
                        ("Обычный Пуск", "Открыть Win", false),
                    ];

                    for (idx, (t_title, t_sub, active)) in tiles.iter().enumerate() {
                        let col = (idx % 2) as f32;
                        let row = (idx / 2) as f32;
                        let tr = egui::Rect::from_min_size(
                            egui::pos2(
                                cc_rect.left() + 14.0 + col * (tile_w + 10.0),
                                grid_top + row * (tile_h + 8.0),
                            ),
                            egui::vec2(tile_w, tile_h),
                        );
                        let resp = ui.interact(tr, ui.id().with(("cc_tile", idx)), egui::Sense::click());
                        if resp.hovered() {
                            ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                        }
                        let bg = if *active {
                            egui::Color32::from_rgba_unmultiplied(56, 132, 255, 215)
                        } else if resp.hovered() {
                            egui::Color32::from_rgba_unmultiplied(255, 255, 255, 34)
                        } else {
                            egui::Color32::from_rgba_unmultiplied(255, 255, 255, 18)
                        };
                        painter.rect_filled(tr, egui::Rounding::same(12.0), bg);
                        painter.text(
                            egui::pos2(tr.left() + 11.0, tr.top() + 16.0),
                            egui::Align2::LEFT_CENTER,
                            *t_title,
                            egui::FontId::proportional(12.2),
                            egui::Color32::WHITE,
                        );
                        painter.text(
                            egui::pos2(tr.left() + 11.0, tr.top() + 33.0),
                            egui::Align2::LEFT_CENTER,
                            *t_sub,
                            egui::FontId::proportional(10.8),
                            egui::Color32::from_rgba_unmultiplied(235, 235, 245, 200),
                        );

                        if resp.clicked() {
                            match idx {
                                0 => toggle_hide_traces = Some(!hide_traces),
                                1 => {
                                    let next = !dark_mode;
                                    apply_windows_dark_theme(next);
                                    self.shared.lock().unwrap().dark_mode_applied = next;
                                }
                                2 => {
                                    self.shared.lock().unwrap().auto_hide_fullscreen = !auto_hide_fs;
                                }
                                3 => {
                                    self.show_control_center = false;
                                    trigger_win_key();
                                }
                                _ => {}
                            }
                        }
                    }

                    // Кнопка безопасного выхода и возврата Win 10
                    let exit_rect = egui::Rect::from_min_size(
                        egui::pos2(cc_rect.left() + 14.0, cc_rect.bottom() - 44.0),
                        egui::vec2(cc_w - 28.0, 32.0),
                    );
                    let exit_resp = ui.interact(exit_rect, ui.id().with("cc_exit"), egui::Sense::click());
                    let exit_bg = if exit_resp.hovered() {
                        ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                        egui::Color32::from_rgba_unmultiplied(255, 69, 58, 220)
                    } else {
                        egui::Color32::from_rgba_unmultiplied(255, 69, 58, 70)
                    };
                    painter.rect_filled(exit_rect, egui::Rounding::same(10.0), exit_bg);
                    painter.text(
                        exit_rect.center(),
                        egui::Align2::CENTER_CENTER,
                        "Вернуть Win 10 и выйти  (Ctrl+Shift+Alt+Q)",
                        egui::FontId::proportional(11.8),
                        egui::Color32::WHITE,
                    );
                    if exit_resp.clicked() {
                        should_exit = true;
                    }
                }

                // =========================================================
                // 5. ПЛАВАЮЩИЙ ПУСК (WIN 11 CENTER START + MACOS LAUNCHPAD)
                // =========================================================
                if self.show_launcher {
                    let lw = 420.0;
                    let lh = 264.0;
                    let l_rect = egui::Rect::from_min_size(
                        egui::pos2(
                            (screen.width() - lw) * 0.5,
                            dock_rect.top() - lh - 12.0,
                        ),
                        egui::vec2(lw, lh),
                    );
                    self.interactive_rects.push(l_rect);

                    painter.rect(
                        l_rect,
                        egui::Rounding::same(20.0),
                        egui::Color32::from_rgba_unmultiplied(24, 25, 34, 244),
                        egui::Stroke::new(1.0, egui::Color32::from_rgba_unmultiplied(255, 255, 255, 45)),
                    );

                    painter.text(
                        egui::pos2(l_rect.left() + 20.0, l_rect.top() + 24.0),
                        egui::Align2::LEFT_CENTER,
                        "Приложения и быстрые действия",
                        egui::FontId::proportional(14.0),
                        egui::Color32::from_rgb(245, 245, 250),
                    );

                    let apps: [(&str, &str, [u8; 3]); 8] = [
                        ("Проводник", "ПР", [56, 132, 255]),
                        ("Браузер", "WEB", [48, 176, 199]),
                        ("Терминал", ">_", [44, 46, 56]),
                        ("Параметры", "SET", [110, 114, 128]),
                        ("Диспетчер", "CPU", [48, 209, 88]),
                        ("Блокнот", "TXT", [255, 159, 10]),
                        ("Калькулятор", "+-", [175, 82, 222]),
                        ("Поиск Win", "?", [94, 92, 230]),
                    ];

                    let cell_w = (lw - 40.0) / 4.0;
                    let cell_h = 78.0;
                    for (i, (name, badge, [r, g, b])) in apps.iter().enumerate() {
                        let col = (i % 4) as f32;
                        let row = (i / 4) as f32;
                        let cr = egui::Rect::from_min_size(
                            egui::pos2(l_rect.left() + 20.0 + col * cell_w, l_rect.top() + 46.0 + row * cell_h),
                            egui::vec2(cell_w - 6.0, cell_h - 6.0),
                        );
                        let resp = ui.interact(cr, ui.id().with(("launch_app", i)), egui::Sense::click());
                        if resp.hovered() {
                            painter.rect_filled(
                                cr,
                                egui::Rounding::same(12.0),
                                egui::Color32::from_rgba_unmultiplied(255, 255, 255, 24),
                            );
                            ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                        }

                        let icon_r = egui::Rect::from_center_size(
                            egui::pos2(cr.center().x, cr.top() + 26.0),
                            egui::vec2(38.0, 38.0),
                        );
                        painter.rect_filled(
                            icon_r,
                            egui::Rounding::same(11.0),
                            egui::Color32::from_rgb(*r, *g, *b),
                        );
                        painter.text(
                            icon_r.center(),
                            egui::Align2::CENTER_CENTER,
                            *badge,
                            egui::FontId::proportional(13.0),
                            egui::Color32::WHITE,
                        );
                        painter.text(
                            egui::pos2(cr.center().x, cr.bottom() - 12.0),
                            egui::Align2::CENTER_CENTER,
                            *name,
                            egui::FontId::proportional(11.2),
                            egui::Color32::from_rgb(235, 235, 242),
                        );

                        if resp.clicked() {
                            self.show_launcher = false;
                            match i {
                                0 => { let _ = Command::new("explorer.exe").spawn(); }
                                1 => run_hidden_cmd(&["/C", "start", "https://"]),
                                2 => {
                                    if Command::new("wt.exe").spawn().is_err() {
                                        let _ = Command::new("powershell.exe").spawn();
                                    }
                                }
                                3 => run_hidden_cmd(&["/C", "start", "ms-settings:"]),
                                4 => { let _ = Command::new("taskmgr.exe").spawn(); }
                                5 => { let _ = Command::new("notepad.exe").spawn(); }
                                6 => { let _ = Command::new("calc.exe").spawn(); }
                                7 => trigger_win_search(),
                                _ => {}
                            }
                        }
                    }

                    // Нижняя полоса питания (как в Windows 11 Start)
                    let footer = egui::Rect::from_min_size(
                        egui::pos2(l_rect.left(), l_rect.bottom() - 46.0),
                        egui::vec2(lw, 46.0),
                    );
                    painter.rect_filled(
                        footer,
                        egui::Rounding { nw: 0.0, ne: 0.0, sw: 20.0, se: 20.0 },
                        egui::Color32::from_rgba_unmultiplied(15, 16, 22, 190),
                    );

                    let footer_btns = [
                        ("Обычный Пуск", 0),
                        ("Блок", 1),
                        ("Сон", 2),
                        ("Выход в Win 10", 3),
                    ];
                    let fb_w = (lw - 32.0 - 18.0) / 4.0;
                    for (idx, (lbl, act)) in footer_btns.iter().enumerate() {
                        let br = egui::Rect::from_min_size(
                            egui::pos2(footer.left() + 16.0 + idx as f32 * (fb_w + 6.0), footer.top() + 9.0),
                            egui::vec2(fb_w, 28.0),
                        );
                        let resp = ui.interact(br, ui.id().with(("launch_foot", idx)), egui::Sense::click());
                        let is_exit = *act == 3;
                        if resp.hovered() {
                            ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                        }
                        let bg = if is_exit {
                            if resp.hovered() {
                                egui::Color32::from_rgba_unmultiplied(255, 69, 58, 210)
                            } else {
                                egui::Color32::from_rgba_unmultiplied(255, 69, 58, 70)
                            }
                        } else if resp.hovered() {
                            egui::Color32::from_rgba_unmultiplied(255, 255, 255, 36)
                        } else {
                            egui::Color32::from_rgba_unmultiplied(255, 255, 255, 16)
                        };
                        painter.rect_filled(br, egui::Rounding::same(8.0), bg);
                        painter.text(
                            br.center(),
                            egui::Align2::CENTER_CENTER,
                            *lbl,
                            egui::FontId::proportional(11.2),
                            egui::Color32::WHITE,
                        );
                        if resp.clicked() {
                            self.show_launcher = false;
                            match act {
                                0 => trigger_win_key(),
                                1 => run_hidden_cmd(&["/C", "rundll32.exe user32.dll,LockWorkStation"]),
                                2 => run_hidden_cmd(&["/C", "rundll32.exe powrprof.dll,SetSuspendState 0,1,0"]),
                                3 => should_exit = true,
                                _ => {}
                            }
                        }
                    }
                }

                // =========================================================
                // 6. ВСТРОЕННЫЙ MACOS VOLUME HUD (НАД DOCK)
                // =========================================================
                if self.hud_alpha > 0.02 {
                    let a = self.hud_alpha;
                    let hud_w = 290.0;
                    let hud_h = 58.0;
                    let hud_rect = egui::Rect::from_min_size(
                        egui::pos2(
                            (screen.width() - hud_w) * 0.5,
                            dock_rect.top() - hud_h - 14.0,
                        ),
                        egui::vec2(hud_w, hud_h),
                    );
                    self.interactive_rects.push(hud_rect);

                    painter.rect(
                        hud_rect,
                        egui::Rounding::same(18.0),
                        egui::Color32::from_rgba_unmultiplied(24, 25, 33, (232.0 * a) as u8),
                        egui::Stroke::new(
                            1.0,
                            egui::Color32::from_rgba_unmultiplied(255, 255, 255, (40.0 * a) as u8),
                        ),
                    );

                    draw_mac_speaker(
                        painter,
                        egui::pos2(hud_rect.left() + 28.0, hud_rect.center().y),
                        sys_vol,
                        sys_muted,
                        a,
                        0.95,
                    );

                    let s_rect = egui::Rect::from_min_max(
                        egui::pos2(hud_rect.left() + 52.0, hud_rect.center().y - 10.0),
                        egui::pos2(hud_rect.right() - 48.0, hud_rect.center().y + 10.0),
                    );
                    let s_resp = ui.interact(s_rect, ui.id().with("hud_vol_slider"), egui::Sense::click_and_drag());
                    if s_resp.hovered() || s_resp.dragged() {
                        self.hud_last_active = Instant::now();
                        ctx.set_cursor_icon(egui::CursorIcon::PointingHand);
                    }
                    if s_resp.dragged() || s_resp.clicked() {
                        if let Some(p) = s_resp.interact_pointer_pos() {
                            let v = ((p.x - s_rect.left()) / s_rect.width()).clamp(0.0, 1.0);
                            self.display_volume = v;
                            self.hud_last_active = Instant::now();
                            self.shared.lock().unwrap().pending_volume = Some(v);
                        }
                    }

                    painter.rect_filled(
                        s_rect,
                        egui::Rounding::same(10.0),
                        egui::Color32::from_rgba_unmultiplied(255, 255, 255, (32.0 * a) as u8),
                    );
                    let fill_w = (s_rect.width() * self.display_volume).clamp(0.0, s_rect.width());
                    if fill_w > 1.0 {
                        let eff = fill_w.max(18.0).min(s_rect.width());
                        painter.rect_filled(
                            egui::Rect::from_min_size(s_rect.min, egui::vec2(eff, s_rect.height())),
                            egui::Rounding::same(10.0),
                            egui::Color32::from_rgba_unmultiplied(245, 245, 248, (245.0 * a) as u8),
                        );
                    }

                    let pct = if sys_muted { 0 } else { (sys_vol * 100.0).round() as i32 };
                    painter.text(
                        egui::pos2(hud_rect.right() - 24.0, hud_rect.center().y),
                        egui::Align2::CENTER_CENTER,
                        format!("{}%", pct),
                        egui::FontId::proportional(12.5),
                        egui::Color32::from_rgba_unmultiplied(235, 235, 242, (225.0 * a) as u8),
                    );
                }

                // Закрываем открытые попапы, если кликнули по пустому пространству экрана
                if any_popup_open && ctx.input(|i| i.pointer.any_pressed()) {
                    if let Some(pos) = ctx.input(|i| i.pointer.interact_pos()) {
                        let in_any = self.interactive_rects.iter().any(|r| r.contains(pos));
                        if !in_any {
                            self.show_launcher = false;
                            self.show_control_center = false;
                            self.show_apple_menu = false;
                        }
                    }
                }
            });

        if let Some(hide) = toggle_hide_traces {
            self.shared.lock().unwrap().hide_win10_traces = hide;
            self.guard
                .apply_shell_mode(self.screen_w_px, self.screen_h_px, self.dpi_scale, hide);
        }

        if should_exit {
            self.safe_exit(ctx);
            return;
        }

        // Экономичная перерисовка: 60 FPS во время анимации/взаимодействия, ~20 FPS в покое
        if self.hud_alpha > 0.01 || cursor_over_ui || any_popup_open {
            ctx.request_repaint_after(Duration::from_millis(16));
        } else {
            ctx.request_repaint_after(Duration::from_millis(50));
        }
    }
}

// =========================================================================
// ВЕКТОРНЫЕ ИКОНКИ В СТИЛЕ WINDOWS 11 + MACOS (ZERO ASSETS)
// =========================================================================

fn draw_win11_logo(painter: &egui::Painter, center: egui::Pos2, size: f32, colored: bool) {
    let gap = (size * 0.1).max(1.5);
    let sq = (size - gap) * 0.5;
    let half = size * 0.5;
    let colors = if colored {
        [
            egui::Color32::from_rgb(76, 194, 255),
            egui::Color32::from_rgb(50, 168, 255),
            egui::Color32::from_rgb(35, 148, 250),
            egui::Color32::from_rgb(20, 128, 240),
        ]
    } else {
        [egui::Color32::from_rgb(240, 242, 248); 4]
    };

    let offsets = [
        (0.0, 0.0),
        (sq + gap, 0.0),
        (0.0, sq + gap),
        (sq + gap, sq + gap),
    ];
    for (i, (dx, dy)) in offsets.iter().enumerate() {
        let r = egui::Rect::from_min_size(
            egui::pos2(center.x - half + dx, center.y - half + dy),
            egui::vec2(sq, sq),
        );
        painter.rect_filled(r, egui::Rounding::same(1.8), colors[i]);
    }
}

fn draw_search_icon(painter: &egui::Painter, center: egui::Pos2) {
    let c = egui::pos2(center.x - 2.0, center.y - 2.0);
    let stroke = egui::Stroke::new(2.1, egui::Color32::from_rgb(235, 240, 250));
    painter.circle_stroke(c, 6.5, stroke);
    painter.line_segment(
        [
            egui::pos2(c.x + 4.8, c.y + 4.8),
            egui::pos2(c.x + 10.5, c.y + 10.5),
        ],
        stroke,
    );
}

fn draw_explorer_icon(painter: &egui::Painter, rect: egui::Rect) {
    painter.rect_filled(rect, egui::Rounding::same(12.0), egui::Color32::from_rgb(40, 128, 240));
    let tab = egui::Rect::from_min_size(
        egui::pos2(rect.left() + 9.0, rect.top() + 12.0),
        egui::vec2(12.0, 6.0),
    );
    let body = egui::Rect::from_min_size(
        egui::pos2(rect.left() + 9.0, rect.top() + 15.0),
        egui::vec2(rect.width() - 18.0, rect.height() - 26.0),
    );
    painter.rect_filled(tab, egui::Rounding::same(2.5), egui::Color32::from_rgb(255, 212, 92));
    painter.rect_filled(body, egui::Rounding::same(4.0), egui::Color32::from_rgb(255, 200, 65));
}

fn draw_browser_icon(painter: &egui::Painter, rect: egui::Rect) {
    painter.rect_filled(rect, egui::Rounding::same(12.0), egui::Color32::from_rgb(36, 168, 218));
    let c = rect.center();
    let st = egui::Stroke::new(1.7, egui::Color32::WHITE);
    painter.circle_stroke(c, 10.5, st);
    painter.line_segment([egui::pos2(c.x - 10.5, c.y), egui::pos2(c.x + 10.5, c.y)], st);
    painter.line_segment([egui::pos2(c.x, c.y - 10.5), egui::pos2(c.x, c.y + 10.5)], st);
}

fn draw_terminal_icon(painter: &egui::Painter, rect: egui::Rect) {
    painter.rect(
        rect,
        egui::Rounding::same(12.0),
        egui::Color32::from_rgb(34, 36, 44),
        egui::Stroke::new(1.0, egui::Color32::from_rgba_unmultiplied(255, 255, 255, 45)),
    );
    painter.text(
        rect.center(),
        egui::Align2::CENTER_CENTER,
        ">_",
        egui::FontId::monospace(15.0),
        egui::Color32::from_rgb(100, 235, 160),
    );
}

fn draw_settings_icon(painter: &egui::Painter, rect: egui::Rect) {
    painter.rect_filled(rect, egui::Rounding::same(12.0), egui::Color32::from_rgb(98, 104, 118));
    let c = rect.center();
    painter.circle_stroke(c, 8.0, egui::Stroke::new(3.2, egui::Color32::from_rgb(235, 238, 245)));
    painter.circle_filled(c, 3.0, egui::Color32::from_rgb(235, 238, 245));
}

fn draw_control_center_icon(painter: &egui::Painter, center: egui::Pos2) {
    let fg = egui::Color32::from_rgb(238, 240, 248);
    let r1 = egui::Rect::from_center_size(egui::pos2(center.x, center.y - 3.6), egui::vec2(14.0, 5.2));
    let r2 = egui::Rect::from_center_size(egui::pos2(center.x, center.y + 3.6), egui::vec2(14.0, 5.2));
    painter.rect_stroke(r1, egui::Rounding::same(3.0), egui::Stroke::new(1.2, fg));
    painter.circle_filled(egui::pos2(r1.left() + 3.5, r1.center().y), 2.1, fg);
    painter.rect_filled(r2, egui::Rounding::same(3.0), egui::Color32::from_rgba_unmultiplied(238, 240, 248, 80));
    painter.circle_filled(egui::pos2(r2.right() - 3.5, r2.center().y), 2.1, fg);
}

fn draw_battery_icon(painter: &egui::Painter, center: egui::Pos2, pct: u8, charging: bool) {
    let body = egui::Rect::from_center_size(center, egui::vec2(22.0, 11.0));
    painter.rect_stroke(
        body,
        egui::Rounding::same(3.0),
        egui::Stroke::new(1.2, egui::Color32::from_rgba_unmultiplied(235, 238, 245, 210)),
    );
    let tip = egui::Rect::from_min_size(
        egui::pos2(body.right() + 1.0, center.y - 2.2),
        egui::vec2(2.0, 4.4),
    );
    painter.rect_filled(tip, egui::Rounding::same(1.0), egui::Color32::from_rgba_unmultiplied(235, 238, 245, 210));

    let fill_color = if charging {
        egui::Color32::from_rgb(48, 209, 88)
    } else if pct <= 20 {
        egui::Color32::from_rgb(255, 69, 58)
    } else {
        egui::Color32::from_rgb(240, 242, 248)
    };
    let max_w = body.width() - 4.0;
    let fill_w = (max_w * (pct as f32 / 100.0)).clamp(2.0, max_w);
    let fill_r = egui::Rect::from_min_size(
        egui::pos2(body.left() + 2.0, body.top() + 2.0),
        egui::vec2(fill_w, body.height() - 4.0),
    );
    painter.rect_filled(fill_r, egui::Rounding::same(1.5), fill_color);
}

fn draw_mac_speaker(
    painter: &egui::Painter,
    center: egui::Pos2,
    vol: f32,
    muted: bool,
    alpha: f32,
    scale: f32,
) {
    let color = egui::Color32::from_rgba_unmultiplied(240, 242, 248, (240.0 * alpha) as u8);
    let ox = center.x - 3.5 * scale;
    let oy = center.y;

    let body = vec![
        egui::pos2(ox - 6.5 * scale, oy - 3.2 * scale),
        egui::pos2(ox - 2.8 * scale, oy - 3.2 * scale),
        egui::pos2(ox + 2.0 * scale, oy - 7.5 * scale),
        egui::pos2(ox + 2.0 * scale, oy + 7.5 * scale),
        egui::pos2(ox - 2.8 * scale, oy + 3.2 * scale),
        egui::pos2(ox - 6.5 * scale, oy + 3.2 * scale),
    ];
    painter.add(egui::Shape::convex_polygon(body, color, egui::Stroke::NONE));

    if muted || vol < 0.01 {
        let slash_color = egui::Color32::from_rgba_unmultiplied(255, 95, 86, (240.0 * alpha) as u8);
        painter.line_segment(
            [
                egui::pos2(center.x - 8.0 * scale, center.y - 8.0 * scale),
                egui::pos2(center.x + 8.0 * scale, center.y + 8.0 * scale),
            ],
            egui::Stroke::new(1.8 * scale, slash_color),
        );
    } else {
        let waves = if vol > 0.66 { 3 } else if vol > 0.33 { 2 } else { 1 };
        for i in 1..=waves {
            let radius = (3.2 + (i as f32) * 3.0) * scale;
            let mut pts = Vec::new();
            for s in 0..=8 {
                let angle = -0.75 + 1.5 * (s as f32 / 8.0);
                pts.push(egui::pos2(
                    ox + 2.2 * scale + radius * angle.cos(),
                    oy + radius * angle.sin(),
                ));
            }
            painter.add(egui::Shape::line(pts, egui::Stroke::new(1.6 * scale, color)));
        }
    }
}

fn main() -> eframe::Result<()> {
    let (screen_w_px, screen_h_px, dpi_scale) = unsafe {
        let w = GetSystemMetrics(SM_CXSCREEN);
        let h = GetSystemMetrics(SM_CYSCREEN);
        let dpi = GetDpiForSystem();
        let scale = if dpi > 0 { dpi as f32 / 96.0 } else { 1.0 };
        (w, h, scale)
    };

    let shared = Arc::new(Mutex::new(SharedState {
        hide_win10_traces: true,
        auto_hide_fullscreen: true,
        active_app_title: String::from("Рабочий стол"),
        ..Default::default()
    }));
    let stop_flag = Arc::new(AtomicBool::new(false));

    let guard = ShellGuard::init(screen_w_px, screen_h_px, dpi_scale);
    spawn_system_thread(
        Arc::clone(&shared),
        Arc::clone(&stop_flag),
        screen_w_px,
        screen_h_px,
    );

    // Высота на 1px меньше экрана, чтобы Windows 10 DWM не включал полноэкранный режим с чёрным фоном
    let logical_w = (screen_w_px as f32 / dpi_scale).round();
    let logical_h = ((screen_h_px - 1) as f32 / dpi_scale).round();

    let options = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default()
            .with_inner_size([logical_w, logical_h])
            .with_position([0.0, 0.0])
            .with_decorations(false)
            .with_transparent(true)
            .with_taskbar(false)
            .with_window_level(egui::WindowLevel::AlwaysOnTop)
            .with_mouse_passthrough(true),
        ..Default::default()
    };

    eframe::run_native(
        "WinMacShell",
        options,
        Box::new(move |_cc| {
            Ok(Box::new(WinMacApp::new(
                shared,
                stop_flag,
                guard,
                screen_w_px,
                screen_h_px,
                dpi_scale,
            )))
        }),
    )
}
