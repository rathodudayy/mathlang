# Reproducible CC0 1.0 Metamath set.mm prefix fetcher (keeps repo lean <= 2.4 MB)
param(
    [int]$MaxBytes = 2350000,
    [string]$OutFile = (Join-Path $PSScriptRoot "set_mm_prefix.mm")
)
$ErrorActionPreference = "Stop"
$url = "https://raw.githubusercontent.com/metamath/set.mm/develop/set.mm"
$tmp = [System.IO.Path]::GetTempFileName()
try {
    $req = [System.Net.HttpWebRequest]::Create($url)
    $req.AddRange(0, $MaxBytes + 50000)
    $resp = $req.GetResponse()
    $in = $resp.GetResponseStream()
    $out = [System.IO.File]::Create($tmp)
    $in.CopyTo($out)
    $out.Close(); $in.Close(); $resp.Close()
    $txt = [System.IO.File]::ReadAllText($tmp)
    $cut = $txt.LastIndexOf("`n  `$.", $MaxBytes)
    if ($cut -lt 0) { $cut = $txt.LastIndexOf("`n  `$}", $MaxBytes) }
    $cut = $txt.IndexOf("`n", $cut + 1)
    [System.IO.File]::WriteAllText($OutFile, $txt.Substring(0, $cut + 1))
    Write-Host "Wrote $OutFile ($([Math]::Round((Get-Item $OutFile).Length / 1MB, 2)) MB)"
} finally {
    Remove-Item -Force $tmp -ErrorAction SilentlyContinue
}
