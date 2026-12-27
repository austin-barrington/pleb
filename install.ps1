# Install a prebuilt Pleb compiler release for Windows x86-64 with SHA-256 verification.
#
#   irm https://raw.githubusercontent.com/pleblang/pleb/main/install.ps1 | iex
#   $env:PLEB_VERSION = 'v1.0.0-rc.1'; irm https://raw.githubusercontent.com/pleblang/pleb/main/install.ps1 | iex
$ErrorActionPreference = 'Stop'
[Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12

$Repo = if ($env:PLEB_REPO) { $env:PLEB_REPO } else { 'pleblang/pleb' }
$Version = if ($env:PLEB_VERSION) { $env:PLEB_VERSION } else { 'latest' }
$InstallDir = if ($env:PLEB_INSTALL_DIR) {
    $env:PLEB_INSTALL_DIR
} else {
    Join-Path $env:LOCALAPPDATA 'pleb\bin'
}

$Archive = 'pleb-windows-x86_64.zip'

if ($Version -eq 'latest') {
    $LatestProbeUrl = "https://github.com/$Repo/releases/latest/download/SHA256SUMS"
    $UseLatest = $false
    try {
        $null = Invoke-WebRequest -Uri $LatestProbeUrl -Method Head -UseBasicParsing -Headers @{ 'User-Agent' = 'pleb-installer' }
        $UseLatest = $true
    } catch {
        $UseLatest = $false
    }

    if ($UseLatest) {
        $BaseUrl = "https://github.com/$Repo/releases/latest/download"
    } else {
        # GitHub's /releases/latest ignores pre-releases; fall back to the newest non-draft release.
        $ReleasesUrl = "https://api.github.com/repos/$Repo/releases?per_page=10"
        $Releases = Invoke-RestMethod -Uri $ReleasesUrl -UseBasicParsing -Headers @{
            Accept       = 'application/vnd.github+json'
            'User-Agent' = 'pleb-installer'
        }
        $Resolved = $Releases | Where-Object { -not $_.draft -and $_.tag_name } | Select-Object -First 1
        if (-not $Resolved) {
            throw "Could not resolve a published release tag for $Repo"
        }
        Write-Host "Resolved latest release: $($Resolved.tag_name)"
        $BaseUrl = "https://github.com/$Repo/releases/download/$($Resolved.tag_name)"
    }
} else {
    $BaseUrl = "https://github.com/$Repo/releases/download/$Version"
}

$Tmp = Join-Path ([System.IO.Path]::GetTempPath()) ("pleb-install-" + [Guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $Tmp -Force | Out-Null

try {
    $ArchivePath = Join-Path $Tmp $Archive
    $SumsPath = Join-Path $Tmp 'SHA256SUMS'
    $ExtractDir = Join-Path $Tmp 'extract'

    Write-Host "Downloading $Archive from $BaseUrl..."
    Invoke-WebRequest -Uri "$BaseUrl/$Archive" -OutFile $ArchivePath -UseBasicParsing -Headers @{ 'User-Agent' = 'pleb-installer' }
    Invoke-WebRequest -Uri "$BaseUrl/SHA256SUMS" -OutFile $SumsPath -UseBasicParsing -Headers @{ 'User-Agent' = 'pleb-installer' }

    $Expected = $null
    foreach ($Line in Get-Content -Path $SumsPath) {
        $Parts = $Line.Trim() -split '\s+'
        if ($Parts.Length -ge 2 -and $Parts[1] -eq $Archive) {
            $Expected = $Parts[0].ToLowerInvariant()
            break
        }
    }
    if (-not $Expected) {
        throw "Could not find checksum for $Archive in SHA256SUMS"
    }

    $Actual = (Get-FileHash -Path $ArchivePath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($Actual -ne $Expected) {
        throw "SHA-256 mismatch for ${Archive}: expected $Expected, got $Actual"
    }

    Expand-Archive -Path $ArchivePath -DestinationPath $ExtractDir -Force
    $SourceExe = Join-Path $ExtractDir 'pleb.exe'
    if (-not (Test-Path -Path $SourceExe)) {
        throw "Archive $Archive did not contain pleb.exe"
    }

    New-Item -ItemType Directory -Path $InstallDir -Force | Out-Null
    $TargetExe = Join-Path $InstallDir 'pleb.exe'
    Move-Item -Path $SourceExe -Destination $TargetExe -Force

    Write-Host "Installed $TargetExe"
    & $TargetExe --version
    if ($LASTEXITCODE -ne 0) {
        throw "Installed pleb.exe exited with code $LASTEXITCODE"
    }

    $PathEntries = @($env:PATH -split ';' | ForEach-Object { $_.TrimEnd('\') })
    if ($PathEntries -notcontains $InstallDir.TrimEnd('\')) {
        Write-Host "Add $InstallDir to your PATH to run 'pleb' directly."
    }
} finally {
    if (Test-Path -Path $Tmp) {
        Remove-Item -Path $Tmp -Recurse -Force -ErrorAction SilentlyContinue
    }
}
