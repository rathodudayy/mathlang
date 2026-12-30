# MathLang build orchestrator (Windows-first, Phase 3)
param(
    [ValidateSet("phase0", "check-abi", "legacy-test", "build-math", "tools")]
    [string]$Target = "build-math",
    [switch]$Dynamic
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot

function Find-Tool {
    param([string]$Name, [string[]]$Fallbacks = @())
    $cmd = Get-Command $Name -ErrorAction SilentlyContinue
    if ($cmd) { return $cmd.Source }
    foreach ($fb in $Fallbacks) {
        if (Test-Path $fb) { return $fb }
    }
    return $null
}

$Gcc   = Find-Tool "gcc"   @("C:\msys64\mingw64\bin\gcc.exe", "C:\msys64\ucrt64\bin\gcc.exe")
$Gxx   = Find-Tool "g++"   @("C:\msys64\mingw64\bin\g++.exe", "C:\msys64\ucrt64\bin\g++.exe")
$Cmake = Find-Tool "cmake" @("C:\Program Files\CMake\bin\cmake.exe", "C:\msys64\mingw64\bin\cmake.exe")
$Cargo = Find-Tool "cargo" @("$env:USERPROFILE\.cargo\bin\cargo.exe")
$Rustc = Find-Tool "rustc" @("$env:USERPROFILE\.cargo\bin\rustc.exe")
$Clang = Find-Tool "clang" @("C:\msys64\mingw64\bin\clang.exe")
$Node  = Find-Tool "node"  @()

if ($Gcc) {
    $GccDir = Split-Path -Parent $Gcc
    if ($env:PATH -notlike "*$GccDir*") { $env:PATH = "$GccDir;$env:PATH" }
}

if ($Target -eq "tools" -or $Target -eq "phase0") {
    Write-Host "=== Toolchain Probe ==="
    Write-Host ("gcc   : " + ($(if ($Gcc)   { $Gcc }   else { "MISSING" })))
    Write-Host ("g++   : " + ($(if ($Gxx)   { $Gxx }   else { "MISSING" })))
    Write-Host ("cmake : " + ($(if ($Cmake) { $Cmake } else { "MISSING (optional)" })))
    Write-Host ("cargo : " + ($(if ($Cargo) { $Cargo } else { "MISSING (pending install for libmathv-rs)" })))
    Write-Host ("rustc : " + ($(if ($Rustc) { $Rustc } else { "MISSING (pending install for libmathv-rs)" })))
    Write-Host ("clang : " + ($(if ($Clang) { $Clang } else { "MISSING (pending install for C WASM)" })))
    Write-Host ("node  : " + ($(if ($Node)  { $Node }  else { "MISSING" })))
}

if ($Target -eq "check-abi" -or $Target -eq "phase0") {
    if (-not $Gcc) { throw "gcc not found." }
    & $Gcc -std=c11 -Wall -Wextra -Wpedantic -Werror -x c -fsyntax-only (Join-Path $Root "kernel\include\mathv_abi.h")
    if ($LASTEXITCODE -ne 0) { throw "mathv_abi.h failed C11 strict check." }
    Write-Host "PASS: kernel/include/mathv_abi.h compiles cleanly."
}

if ($Target -eq "legacy-test" -or $Target -eq "phase0") {
    if (-not $Node) { throw "node not found." }
    & $Node (Join-Path $Root "tests\legacy_exploits\run_exploits.js")
    if ($LASTEXITCODE -ne 0) { throw "Legacy exploit suite failed." }
}

if ($Target -eq "build-math") {
    if (-not $Gxx) { throw "g++ not found." }
    $OutDir = Join-Path $Root "compiler\build"
    New-Item -ItemType Directory -Force -Path $OutDir | Out-Null
    $LinkFlags = if ($Dynamic) { @() } else { @("-static-libgcc", "-static-libstdc++", "-Wl,-Bstatic", "-lstdc++", "-lpthread", "-Wl,-Bdynamic") }
    $LibMathvC = Join-Path $Root "kernel\mathv-c\build\libmathv-c.a"
    $Ar = Find-Tool "ar" @((Join-Path (Split-Path -Parent $Gcc) "ar.exe"), "C:\msys64\mingw64\bin\ar.exe", "C:\msys64\ucrt64\bin\ar.exe")
    if (-not (Test-Path $LibMathvC)) {
        if (-not $Gcc -or -not $Ar) { throw "Frozen libmathv-c.a missing at $LibMathvC and gcc/ar not found to build it." }
        Write-Host "=== Building libmathv-c (C11) on clean checkout ==="
        $CBuild = Join-Path $Root "kernel\mathv-c\build"
        New-Item -ItemType Directory -Force -Path $CBuild | Out-Null
        & $Gcc -std=c11 -O2 -Wall -Wextra -Werror -I (Join-Path $Root "kernel\include") -c (Join-Path $Root "kernel\mathv-c\mathv_c.c") -o (Join-Path $CBuild "mathv_c.o")
        if ($LASTEXITCODE -ne 0) { throw "Failed to compile mathv_c.c" }
        & $Gcc -std=c11 -O2 -Wall -Wextra -Werror -I (Join-Path $Root "kernel\include") -c (Join-Path $Root "kernel\mathv-c\mathv_sha256.c") -o (Join-Path $CBuild "mathv_sha256.o")
        if ($LASTEXITCODE -ne 0) { throw "Failed to compile mathv_sha256.c" }
        & $Ar rcs $LibMathvC (Join-Path $CBuild "mathv_c.o") (Join-Path $CBuild "mathv_sha256.o")
        if ($LASTEXITCODE -ne 0) { throw "Failed to archive libmathv-c.a" }
        & $Gcc -std=c11 -O2 -Wall -Wextra -Werror -I (Join-Path $Root "kernel\include") (Join-Path $Root "kernel\mathv-c\mathv_cli.c") $LibMathvC -o (Join-Path $CBuild "mathv-c.exe")
        if ($LASTEXITCODE -ne 0) { throw "Failed to link mathv-c.exe" }
    }
    $DisasmExe = Join-Path $Root "kernel\mpb-disasm\build\mpb-disasm.exe"
    if (-not (Test-Path $DisasmExe)) {
        if (-not $Gcc) { throw "gcc not found to build mpb-disasm.exe" }
        Write-Host "=== Building mpb-disasm.exe on clean checkout ==="
        $DBuild = Join-Path $Root "kernel\mpb-disasm\build"
        New-Item -ItemType Directory -Force -Path $DBuild | Out-Null
        & $Gcc -std=c11 -O2 -Wall -Wextra -Werror -I (Join-Path $Root "kernel\include") (Join-Path $Root "kernel\mpb-disasm\mpb_disasm.c") $LibMathvC -o $DisasmExe
        if ($LASTEXITCODE -ne 0) { throw "Failed to link mpb-disasm.exe" }
    }
    Write-Host "=== Building standalone math.exe (linked with frozen libmathv-c.a) ==="
    & $Gxx -std=c++20 -O2 -Wall -Wextra -Werror `
        -I (Join-Path $Root "compiler\include") `
        -I (Join-Path $Root "kernel\include") `
        (Join-Path $Root "compiler\src\lexer.cpp") `
        (Join-Path $Root "compiler\src\parser.cpp") `
        (Join-Path $Root "compiler\src\typecheck.cpp") `
        (Join-Path $Root "compiler\src\export.cpp") `
        (Join-Path $Root "compiler\src\store\spec_bin.cpp") `
        (Join-Path $Root "compiler\src\store\store.cpp") `
        (Join-Path $Root "compiler\src\elaborator\elaborator.cpp") `
        (Join-Path $Root "compiler\src\import_mm.cpp") `
        (Join-Path $Root "compiler\src\notebook.cpp") `
        (Join-Path $Root "compiler\src\mathir\concept_map.cpp") `
        (Join-Path $Root "compiler\src\mathir\lean_reader.cpp") `
        (Join-Path $Root "compiler\src\mathir\emitter.cpp") `
        (Join-Path $Root "compiler\src\mathir\mm_lifter.cpp") `
        (Join-Path $Root "compiler\src\vm\mathvm.cpp") `
        (Join-Path $Root "compiler\src\codegen_c\codegen_c.cpp") `
        (Join-Path $Root "compiler\src\main.cpp") `
        $LibMathvC `
        @LinkFlags `
        -o (Join-Path $OutDir "math.exe")
    if ($LASTEXITCODE -ne 0) { throw "Failed to build math.exe" }
    Write-Host "PASS: built $OutDir\math.exe"
}
