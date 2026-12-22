[CmdletBinding(DefaultParameterSetName='Verify')]
param(
    [Parameter(ParameterSetName='Refresh')][switch]$Refresh,
    [Parameter(ParameterSetName='Hashes')][switch]$HashesOnly,
    [string]$Lean = 'lean',
    [string]$MathlibPath = $env:LEAN_PATH,
    [ValidateRange(1,64)][int]$Threads = 2,
    [ValidateRange(1,8)][int]$Jobs = 3
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$Root = [IO.Path]::GetFullPath($PSScriptRoot)
$Utf8 = [Text.UTF8Encoding]::new($false, $true)
$LogName = 'verify.log'
$CertName = 'files.sha256'
$LF = [string][char]10

function Get-RelativeInventory {
    $list = [Collections.Generic.List[string]]::new()
    foreach ($file in Get-ChildItem -LiteralPath $Root -File -Force -Recurse) {
        $rel = $file.FullName.Substring($Root.Length + 1).Replace('\','/')
        if ($rel -cne $CertName) { $list.Add($rel) }
    }
    $list.Sort([StringComparer]::Ordinal)
    return $list.ToArray()
}

function Get-DigestText {
    $lines = [Collections.Generic.List[string]]::new()
    $sha = [Security.Cryptography.SHA256]::Create()
    try {
        foreach ($name in Get-RelativeInventory) {
            $bytes = [IO.File]::ReadAllBytes((Join-Path $Root $name))
            $digest = [BitConverter]::ToString($sha.ComputeHash($bytes)).Replace('-','').ToLowerInvariant()
            $lines.Add($digest + '  ' + $name)
        }
    } finally { $sha.Dispose() }
    return ($lines.ToArray() -join $LF) + $LF
}

function Assert-Bytes([string]$Name, [string]$Value) {
    $path = Join-Path $Root $Name
    if (-not [IO.File]::Exists($path)) { throw "Missing $Name" }
    $a = [IO.File]::ReadAllBytes($path)
    $b = $Utf8.GetBytes($Value)
    if ($a.Length -ne $b.Length -or
        [Convert]::ToBase64String($a) -cne [Convert]::ToBase64String($b)) {
        throw "Byte mismatch for $Name"
    }
}

function Write-VerifiedText([string]$Name, [string]$Value) {
    $path = Join-Path $Root $Name
    [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($path))
    [IO.File]::WriteAllText($path, $Value, $Utf8)
}

function Test-Inventory {
    $cert = Get-DigestText
    Assert-Bytes $CertName $cert
    Write-Host ('SHA-256 verified for {0} files.' -f @($cert.TrimEnd().Split([char]10)).Count)
}

if (-not $Refresh) { Test-Inventory }
if ($HashesOnly) { return }

$ModuleText = @'
Bases.Expectation
Bases.Scales
Bases.Selection
Bases.SupportCost
Bases.Defects
Bases.Incidence
Bases.Poisson
Bases.Rapid
Bases.Association
Bases.Differences
Bases.Factors
Bases.Means
Bases.Switch
Bases.Binary
Bases.Centers
Bases.Replacement
Bases.Stirling
Bases.Cubic
Bases.Projection
Bases.Tangent
Bases.Reference
Bases.Sampling
Bases.DoubleTail
Bases.Envelopes
Bases.ReadTwice
Bases.Semantics
Bases.Trimming
Bases.Divergence
Bases.Classes
Bases.SizeOrder
Bases.Variation
Bases.Independence
Bases.Spread
Bases.Stopped
Bases.Transfer
Bases.ClassCount
Bases.Normal
Bases.Regimes
Bases.Slices
Bases.Thinning
Bases.Bulk
Bases.Curvature
Bases.Diagonal
Bases.Dimers
Bases.EmptyTest
Bases.Expansion
Bases.Heavy
Bases.Quadrant
Bases.Rounding
Bases.Stability
Bases.NormalGap
Bases.Passage
Bases.Phase
Bases.Repeats
Bases.WeightedSlices
Bases.Contacts
Bases.Survival
Bases.Light
Bases.Matching
Bases.Tuples
Bases.Barrier
Bases.LabelledRate
Bases.OneSet
Bases.Profiles
Bases.Visits
Bases.Flank
Bases.Isolation
Bases.Neighbors
Bases.PairCharge
Bases.Separation
Bases.SmallTuples
Bases.CoinPeak
Bases.CoupledReadout
Bases.Cyclic
Bases.Exceptional
Bases.PairLimit
Bases.Benchmarks
Bases.Ceiling
Bases.Exposure
Bases.Motions
Bases.Polarization
Bases.Sizing
Bases.Elementary
Bases.PairTest
Bases.PoissonCriterion
Bases.Rigidity
Bases.Sharpness
Bases.Signed
Bases.WordProfiles
Bases.Obstructions
Bases.ProfileBound
Bases.Transitions
Bases.WordCost
Bases.Heisenberg
Bases.Inspect
Bases.Lamps
Bases.Positive
Bases.Optimal
Bases.ProjectionLaw
Bases.Raising
Bases.Locus
Bases.Simultaneous
Bases.SparseMean
Bases.Overflow
Bases.SurvivalBias
Bases.Mixed
Bases.ShiftedBench
Bases.Panel
Bases.SmallCounts
Bases.MarkedContacts
Bases.PairedSteps
Bases.OverflowBudget
Bases.CoinOverflow
Bases.Witnesses
Bases.WatchCosts
Bases.CensoredSizes
Bases.Censored
Conventions
'@
$Modules = $ModuleText.Trim() -split '\s+'

$ImportMap = @{}
function Test-Sources {
    $known = @{}
    foreach ($m in $Modules) {
        $ImportMap[$m] = [Collections.Generic.List[string]]::new()
        if ($known.ContainsKey($m)) { throw "Repeated module $m" }
        $rel = $m.Replace('.','/') + '.lean'
        foreach ($line in [IO.File]::ReadAllLines((Join-Path $Root $rel), $Utf8)) {
            if ($line -cmatch '^import ' -and $line -cnotmatch '^import (Mathlib\.\w[\w.]*|Bases\.\w+|Conventions)$') {
                throw "Unrecognized import in $m"
            }
            if ($line -cmatch '^import (Bases\.\w+|Conventions)$' -and
                -not $known.ContainsKey($Matches[1])) {
                throw "Dependency out of order in $m"
            }
            if ($line -cmatch '^import (Bases\.\w+|Conventions)$') { $ImportMap[$m].Add($Matches[1]) }
        }
        $known[$m] = $true
    }
    $n = 0
    foreach ($path in Get-RelativeInventory) {
        if ($path -match '\.(o|i)lean(\.|$)') { throw "Build product in source tree" }
        if ($path -cnotmatch '\.lean$') { continue }
        if ($path -cin @('Check.lean','Kernel.lean')) { continue }
        $n++
        if (-not $known.ContainsKey($path.Substring(0,$path.Length-5).Replace('/','.'))) {
            throw "Unlisted source $path"
        }
    }
    if ($n -ne $Modules.Count) { throw 'Missing proof module' }
}

function Get-ProofInventory {
    $proofs = [Collections.Generic.List[string]]::new()
    foreach ($m in $Modules) {
        $ns = [Collections.Generic.List[string]]::new()
        $rel = $m.Replace('.','/') + '.lean'
        foreach ($line in [IO.File]::ReadAllLines((Join-Path $Root $rel), $Utf8)) {
            if ($line -cmatch '^namespace ([\p{L}\p{N}_.\x27]+)$') {
                $ns.Add($Matches[1])
            } elseif ($line -cmatch '^end ([\p{L}\p{N}_.\x27]+)$') {
                if (-not $ns.Count -or $ns[$ns.Count-1] -cne $Matches[1]) {
                    throw "Scope mismatch in $m"
                }
                $ns.RemoveAt($ns.Count-1)
            } elseif ($line -cmatch '^(?:@\[[^\]]+\] )?(theorem|lemma) ([\p{L}\p{N}_.\x27]+)( |$)') {
                $proofs.Add(($ns.ToArray() -join '.') + '.' + $Matches[2])
            }
        }
        if ($ns.Count) { throw "Unclosed scope in $m" }
    }
    return $proofs.ToArray()
}

function Start-ProofCompiler([string]$CommandLine) {
    $psi = [Diagnostics.ProcessStartInfo]::new()
    $psi.FileName = $Binary
    $psi.WorkingDirectory = $Root
    $psi.Arguments = $CommandLine
    $psi.UseShellExecute = $false
    $psi.CreateNoWindow = $true
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.StandardOutputEncoding = $Utf8
    $psi.StandardErrorEncoding = $Utf8
    $psi.EnvironmentVariables['LEAN_PATH'] = $Search
    $psi.EnvironmentVariables['LEAN_ABORT_ON_PANIC'] = '1'
    $psi.EnvironmentVariables['NO_COLOR'] = '1'
    $psi.EnvironmentVariables['LEAN_NUM_THREADS'] = [string]$Threads
    foreach ($key in 'TEMP','TMP','TMPDIR') { $psi.EnvironmentVariables[$key] = $Build }
    $proc = [Diagnostics.Process]::Start($psi)
    return [pscustomobject]@{
        Proc = $proc
        Out = $proc.StandardOutput.ReadToEndAsync()
        Err = $proc.StandardError.ReadToEndAsync()
    }
}

function Receive-ProofCompiler($Task) {
    $proc = $Task.Proc
    $stdout = $Task.Out
    $stderr = $Task.Err
    try {
        $proc.WaitForExit()

        $outText = $stdout.GetAwaiter().GetResult().Replace("`r`n","`n")
        $errText = $stderr.GetAwaiter().GetResult()
        if ($proc.ExitCode -ne 0 -or $errText.Length -ne 0) {
            throw ("Lean failed with exit code {0}.`n{1}`n{2}" -f $proc.ExitCode,$outText,$errText)
        }
        return $outText
    } finally { $proc.Dispose() }
}

function Invoke-Compiler([string]$CommandLine) {
    return Receive-ProofCompiler (Start-ProofCompiler $CommandLine)
}

function Invoke-ProofBuild {
    $active = @{}
    $done = @{}
    try {
        while ($done.Count -lt $Modules.Count) {
            foreach ($m in $Modules) {
                if ($active.Count -ge $Jobs) { break }
                if ($done.ContainsKey($m) -or $active.ContainsKey($m)) { continue }
                $ready = $true
                foreach ($dep in $ImportMap[$m]) {
                    if (-not $done.ContainsKey($dep)) { $ready = $false; break }
                }
                if (-not $ready) { continue }
                $relative = $m.Replace('.','/')
                $source = $relative + '.lean'
                $dest = Join-Path $Build ($relative + '.olean')
                $active[$m] = Start-ProofCompiler "$Flags -o `"$dest`" `"$source`""
            }
            if (-not $active.Count) { throw 'No module ready. Check import order.' }
            $progress = $false
            foreach ($m in $Modules) {
                if (-not $active.ContainsKey($m) -or -not $active[$m].Proc.HasExited) { continue }
                $task = $active[$m]
                $active.Remove($m)
                $msg = Receive-ProofCompiler $task
                if ($msg.Length -gt 0) { throw "Unexpected compiler output for $m`n$msg" }
                $dest = Join-Path $Build ($m.Replace('.','/') + '.olean')
                if (-not [IO.File]::Exists($dest)) { throw "Missing build product for $m" }
                $done[$m] = $true
                $progress = $true
                Write-Host ('[{0}/{1}] {2}' -f $done.Count,$Modules.Count,$m)
            }
            if (-not $progress) {
                foreach ($jobName in $active.Keys) {
                    [void]$active[$jobName].Proc.WaitForExit(100)
                    break
                }
            }
        }
    } finally {
        foreach ($task in $active.Values) {
            try { $task.Proc.WaitForExit() } finally { $task.Proc.Dispose() }
        }
    }
    foreach ($m in $Modules) { $Lines.Add("PASS $m") }
}

Test-Sources
$InitialState = Get-DigestText
$Binary = (Get-Command -Name $Lean -CommandType Application -ErrorAction Stop |
    Select-Object -First 1).Source
$Work = [IO.Path]::GetFullPath((Join-Path $Root '../work'))
[void][IO.Directory]::CreateDirectory($Work)
if (([IO.File]::GetAttributes($Work) -band [IO.FileAttributes]::ReparsePoint) -ne 0) {
    throw 'Use a regular directory for temporary builds.'
}
$Token = 'verify-' + [Guid]::NewGuid().ToString('N')
$Build = Join-Path $Work $Token
$Paths = [Collections.Generic.List[string]]::new()
$Paths.Add($Build)
foreach ($d in ([string]$MathlibPath).Split([IO.Path]::PathSeparator)) {
    if ([string]::IsNullOrWhiteSpace($d)) { continue }
    $d = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($d)
    if (-not [IO.Directory]::Exists($d)) { continue }
    if ([IO.Directory]::Exists((Join-Path $d 'Bases')) -or
        [IO.File]::Exists((Join-Path $d 'Bases.olean'))) {
        throw 'Remove existing project modules from the library search path.'
    }
    if ([IO.File]::Exists((Join-Path $d 'Conventions.olean'))) {
        throw 'Remove existing Conventions modules from the library search path.'
    }
    $Paths.Add($d)
}
if ($Paths.Count -eq 1) { throw 'Supply Mathlib v4.24.0 via LEAN_PATH or -MathlibPath.' }
$Search = $Paths.ToArray() -join [IO.Path]::PathSeparator
$Flags = '--trust=0 -DwarningAsError=true'
$Lines = [Collections.Generic.List[string]]::new()
if (Test-Path -LiteralPath $Build) { throw 'Build directory already exists.' }
[void](New-Item -ItemType Directory -Path $Build -ErrorAction Stop)
try {
    if (@(Get-ChildItem -LiteralPath $Build -Force).Count -ne 0) { throw 'Build directory is not empty.' }
    $version = (Invoke-Compiler '--short-version').Trim()
    if ($version -cne '4.24.0') { throw 'Lean 4.24.0 required.' }
    $Lines.Add("Lean $version $Flags")
    $Lines.Add('Empty build directory. Source order follows dependencies.')
    [void][IO.Directory]::CreateDirectory((Join-Path $Build 'Bases'))
    Invoke-ProofBuild
    Write-Host 'Checking public statements and dependencies...'
    $dest = Join-Path $Build 'Check.olean'
    $check = Invoke-Compiler "$Flags -o `"$dest`" Check.lean"
    if (-not [IO.File]::Exists($dest)) { throw 'Missing Check module.' }
    $source = [IO.File]::ReadAllText((Join-Path $Root 'Check.lean'),$Utf8)
    $checks = [regex]::Matches($source,'(?m)^#print axioms ([\p{L}\p{N}_.\x27]+)\r?$')
    $found = [regex]::Matches($check,'(?m)^''([\p{L}\p{N}_.\x27]+)'' (?:depends on axioms: \[([^\]\n]+)\]|does not depend on any axioms)$')
    if ($checks.Count -ne 1644 -or $found.Count -ne $checks.Count) {
        throw ('Unexpected dependency list. Expected {0}, found {1}.' -f $checks.Count,$found.Count)
    }
    $proofs = @(Get-ProofInventory)
    if ($proofs.Count -ne $checks.Count) { throw 'Named proof coverage mismatch.' }
    $seen = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $allThree = 0
    for ($i=0; $i -lt $checks.Count; $i++) {
        $name = $checks[$i].Groups[1].Value
        if ($proofs[$i] -cne $name -or -not $seen.Add($name) -or $found[$i].Groups[1].Value -cne $name) {
            throw "Repeated or mismatched dependency report for $name"
        }
        $dependencies = $found[$i].Groups[2].Value
        if ($dependencies.Length -eq 0) { continue }
        if ($dependencies -ceq 'propext, Classical.choice, Quot.sound') { $allThree++ }
        foreach ($item in $dependencies.Split(',')) {
            if ($item.Trim() -cnotin @('propext','Classical.choice','Quot.sound')) {
                throw "Unexpected dependency of $name"
            }
        }
    }
    $Lines.Add('--- Check.lean ---')
    $Lines.Add($check.TrimEnd([char]10))
    $Lines.Add("PASS Check.lean ($($checks.Count) dependency lists, $allThree using all three standard principles)")
    Write-Host 'Replaying declarations in the kernel...'
    $replay = Invoke-Compiler "$Flags --run Kernel.lean `"$Build`""
    $expect = 'Kernel replay OK for 118 modules, 3554 distinct declarations and 2842 theorem entries. Exact repeats = 5.' +
        $LF + 'All replayed declarations together use [propext, Classical.choice, Quot.sound].'
    if ($replay.TrimEnd([char]10) -cne $expect) { throw "Unexpected kernel report`n$replay" }
    $Lines.Add('--- Kernel.lean ---')
    $Lines.Add($replay.TrimEnd([char]10))
    $report = ($Lines.ToArray() -join $LF) + $LF
    if ($InitialState -cne (Get-DigestText)) { throw 'Source tree changed during verification.' }
    if ($Refresh) {
        Write-VerifiedText $LogName $report
        Write-VerifiedText $CertName (Get-DigestText)
    }
    Assert-Bytes $LogName $report
    Test-Inventory
    Write-Host $expect
    Write-Host "Verified $($checks.Count) dependency lists and exact log bytes."
} finally {
    $resolved = (Resolve-Path -LiteralPath $Build -ErrorAction Stop).ProviderPath
    if ($resolved -cne $Build -or [IO.Path]::GetDirectoryName($resolved) -cne $Work -or
        [IO.Path]::GetFileName($resolved) -cne $Token -or
        (([IO.File]::GetAttributes($resolved) -band [IO.FileAttributes]::ReparsePoint) -ne 0)) {
        throw 'Temporary build path changed.'
    }
    Remove-Item -LiteralPath $resolved -Recurse -Force
}
