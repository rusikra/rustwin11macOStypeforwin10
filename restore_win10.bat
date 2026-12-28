@echo off
taskkill /f /im winmac_shell.exe >nul 2>&1
taskkill /f /im explorer.exe >nul 2>&1
start explorer.exe
