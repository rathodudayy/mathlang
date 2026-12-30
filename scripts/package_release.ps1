# Builds and clean-room smoke-tests dist/mathlang-v0.3.0-windows-x64.zip
param(
    [string]$Version = "0.3.0"
)
$ErrorActionPreference = "Stop"

$Root = Split-Path -Parent $PSScriptRoot
$DistDir = Join-Path $Root "dist"
$StageName = "mathlang-v$Version-windows-x64"
$StageDir = Join-Path $DistDir $StageName
$ZipPath = Join-Path $DistDir "$StageName.zip"

$MathExe   = Join-Path $Root "compiler\build\math.exe"
$RustExe   = Join-Path $Root "kernel\mathv-rs\target\release\mathv-rs.exe"
$DisasmExe = Join-Path $Root "kernel\mpb-disasm\build\mpb-disasm.exe"
$WasmFile  = Join-Path $Root "studio\wasm\libmathv.wasm"

foreach ($req in @($MathExe, $RustExe, $DisasmExe, $WasmFile)) {
    if (-not (Test-Path $req)) { throw "Required release artifact missing: $req" }
}

if (Test-Path $StageDir) { Remove-Item -Recurse -Force $StageDir }
if (Test-Path $ZipPath)  { Remove-Item -Force $ZipPath }
New-Item -ItemType Directory -Force -Path $StageDir | Out-Null

# Copy standalone binaries
Copy-Item $MathExe   (Join-Path $StageDir "math.exe")
Copy-Item $RustExe   (Join-Path $StageDir "mathv-rs.exe")
Copy-Item $DisasmExe (Join-Path $StageDir "mpb-disasm.exe")

# Copy library, examples, Studio (including libmathv.wasm), docs & root release files
Copy-Item -Recurse (Join-Path $Root "std")      (Join-Path $StageDir "std")
Copy-Item -Recurse (Join-Path $Root "examples") (Join-Path $StageDir "examples")
$ImportedOut = Join-Path $StageDir "examples\imported_mm\out"
if (Test-Path $ImportedOut) { Remove-Item -Recurse -Force $ImportedOut }
Copy-Item -Recurse (Join-Path $Root "studio")   (Join-Path $StageDir "studio")
Copy-Item -Recurse (Join-Path $Root "docs")     (Join-Path $StageDir "docs")
foreach ($f in @("README.md", "LICENSE", "CHANGELOG.md", "CONTRIBUTING.md")) {
    Copy-Item (Join-Path $Root $f) (Join-Path $StageDir $f)
}

Write-Host "=== Packing $ZipPath ==="
Compress-Archive -Path $StageDir -DestinationPath $ZipPath -Force
$ZipSizeMB = [Math]::Round((Get-Item $ZipPath).Length / 1MB, 2)
Write-Host "PASS: Created $ZipPath ($ZipSizeMB MB)"

# Clean-room unpack & smoke test with ZERO MSYS2 on PATH
$SmokeRoot = Join-Path $env:TEMP ("mathlang-smoke-" + [Guid]::NewGuid().ToString("N").Substring(0, 8))
New-Item -ItemType Directory -Force -Path $SmokeRoot | Out-Null
try {
    Expand-Archive -Path $ZipPath -DestinationPath $SmokeRoot -Force
    $Unpacked = Join-Path $SmokeRoot $StageName
    $CleanPath = "C:\Windows\System32;$env:ProgramFiles\nodejs"
    $SavedPath = $env:PATH
    $env:PATH = $CleanPath
    Push-Location $Unpacked
    try {
        Write-Host "=== Clean-room smoke test (no MSYS2 on PATH) ==="
        $ver = (& ".\math.exe" --version) -join " "
        if ($LASTEXITCODE -ne 0 -or $ver -notmatch "0\.3\.0") {
            throw "Clean-room math --version failed: $ver"
        }
        Write-Host "  [OK] math --version ($ver)"

        $outRun = & ".\math.exe" run "examples/collatz_exact.math"
        if ($LASTEXITCODE -ne 0 -or ($outRun -join "`n") -notmatch "steps=1465") {
            throw "Clean-room math run failed!"
        }
        Write-Host "  [OK] math run examples/collatz_exact.math"

        $storeTmp = Join-Path $SmokeRoot ".mathlang_smoke"
        foreach ($pair in @(
            @("std/core/logic.math", "std/core/logic.mspec"),
            @("std/core/nat.math", "std/core/nat.mspec"),
            @("std/math/number_theory.math", "std/math/number_theory.mspec"),
            @("std/gps/chamber.math", "std/gps/chamber.mspec"),
            @("std/algebra/countermodels.math", "std/algebra/countermodels.mspec"),
            @("std/algebra/ring.math", "std/algebra/ring.mspec")
        )) {
            $chk = & ".\math.exe" check $pair[0] --spec $pair[1] --store $storeTmp
            if ($LASTEXITCODE -ne 0 -or ($chk -join "`n") -notmatch "Rust: ACCEPT") {
                throw "Clean-room math check failed on $($pair[0]): $($chk -join "`n")"
            }
        }
        Write-Host "  [OK] math check (C11: ACCEPT | Rust: ACCEPT) on std/core, std/math, std/gps, std/algebra/ring"

        # Direct math verify using stored gnomon_identity proof
        $aliases = Get-Content (Join-Path $storeTmp "aliases.json") -Raw | ConvertFrom-Json
        $th = $aliases.'std.gps.chamber.gnomon_identity'
        $rc = Get-Content (Join-Path $storeTmp "store\rcpt\$($th.Substring(0,2))\$th.json") -Raw | ConvertFrom-Json
        $mpb = Join-Path $storeTmp "store\mpb\$($rc.proof_hash.Substring(0,2))\$($rc.proof_hash).mpb"
        $msp = Join-Path $storeTmp "store\spec\$($rc.spec_hash.Substring(0,2))\$($rc.spec_hash).mspb"
        $vr = & ".\math.exe" verify $msp $mpb
        if ($LASTEXITCODE -ne 0 -or ($vr -join "`n") -notmatch "C11: ACCEPT \| Rust: ACCEPT") {
            throw "Clean-room math verify failed: $($vr -join "`n")"
        }
        Write-Host "  [OK] math verify gnomon_identity ($($vr -join ' '))"

        $tex = & ".\math.exe" export "std/gps/chamber.mspec" --latex
        if ($LASTEXITCODE -ne 0 -or ($tex -join "`n") -notmatch "\\mathrm\{gnomon\}\(s\) :=") {
            throw "Clean-room math export --latex failed!"
        }
        Write-Host "  [OK] math export std/gps/chamber.mspec --latex"

        $nbRun = & ".\math.exe" notebook run "examples/notebooks/gps_oppermann_exploration.mnb"
        if ($LASTEXITCODE -ne 0 -or ($nbRun -join "`n") -notmatch "EMPIRICAL PASS test#1 \(199/199 - NOT A FORMAL PROOF\)") {
            throw "Clean-room math notebook run failed!"
        }
        $nbChk = & ".\math.exe" notebook check "examples/notebooks/gps_oppermann_exploration.mnb" --store $storeTmp
        if ($LASTEXITCODE -ne 0 -or ($nbChk -join "`n") -notmatch "Rust: ACCEPT") {
            throw "Clean-room math notebook check failed!"
        }
        $bunTmp = Join-Path $SmokeRoot "gps_bundle"
        & ".\math.exe" notebook bundle "examples/notebooks/gps_oppermann_exploration.mnb" -o $bunTmp --store $storeTmp | Out-Null
        if ($LASTEXITCODE -ne 0) { throw "Clean-room math notebook bundle failed!" }
        $vb = & ".\math.exe" verify-bundle $bunTmp
        if ($LASTEXITCODE -ne 0 -or ($vb -join "`n") -notmatch "BUNDLE ACCEPT") {
            throw "Clean-room math verify-bundle failed: $($vb -join "`n")"
        }
        Write-Host "  [OK] math notebook run, check, bundle & verify-bundle"
    } finally {
        Pop-Location
        $env:PATH = $SavedPath
    }
    Write-Host "PASS: Clean-room release zip smoke test succeeded!"
} finally {
    Remove-Item -Recurse -Force $SmokeRoot -ErrorAction SilentlyContinue
}
