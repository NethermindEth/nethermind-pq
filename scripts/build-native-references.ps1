# Builds the reference implementations that the performance tables compare this library with, runs their timing
# programs (benchmarks\native) and writes what they print to artifacts\native-references.txt:
#
#   keccak       Keccak-f[1600] of the Keccak team's code package (XKCP), C: eight states in AVX-512 registers
#   lms          LMS and HSS of the authors of RFC 8554 (cisco/hash-sigs), C, SHA-256 of OpenSSL
#   xmss         XMSS and XMSS^MT of the authors of RFC 8391 (XMSS/xmss-reference), C, SHA-256 of OpenSSL
#   leansig      leanSig (leanEthereum/leanSig), Rust on Plonky3
#   leansphincs  leanSPHINCS (leanEthereum/leanVM, crates/lean_sphincs), Rust
#
# The SPHINCS+ reference for SLH-DSA is built by scripts\build-native-baselines.ps1 and timed by the C# benchmark
# itself. Run that script first: it downloads the C compiler (w64devkit) that this script uses.
#
# The Rust programs need cargo (https://rustup.rs, toolchain stable-x86_64-pc-windows-gnu); without it they are
# skipped. The C programs for LMS and XMSS link against the libcrypto of Git for Windows, which has no headers:
# benchmarks\native\openssl-shim declares the few functions they use.
#
# Every source is fetched at a fixed commit into artifacts\native-src, and each Rust program is built with the
# lock file of its repository. Everything is compiled for this processor (-march=native, target-cpu=native),
# unless -Arch names another one: "x86-64-v3" stops at AVX2, which is what a processor without AVX-512 would run.
# The programs and the results of another -Arch get its name as a suffix (artifacts\native-references-x86-64-v3.txt).
# Two things differ then. The XKCP program is the one for four states in AVX2 registers, in the three forms the
# package offers. And leanVM gets one line changed, in a source folder of its own: its Keccak chooses AVX-512
# while the program runs when the processor has it, whatever the compiler was told, so that choice is taken out.
#
#     pwsh scripts\build-native-references.ps1                      # everything
#     pwsh scripts\build-native-references.ps1 -Only lms,xmss       # some of it
#     pwsh scripts\build-native-references.ps1 -Only leansphincs -Vectors
#     pwsh scripts\build-native-references.ps1 -Arch x86-64-v3
#
# -Vectors also writes the keys and signatures of the leanVM reference into the tests' Data folder
# (LeanSphincsRustVector*.txt). They are deterministic, so the files do not change.
param(
    [string[]]$Only = @(),
    [switch]$Vectors,
    [string]$Arch = "native",
    [string]$XkcpCommit = "d789b57c26dd7d5f628f7527c2bd006bc33b6a93",
    [string]$HashSigsCommit = "77688282cbfc0070f5355efeae8d2ea2f57b9168",
    [string]$XmssReferenceCommit = "171ccbd26f098542a67eb5d2b128281c80bd71a6",
    [string]$LeanSigCommit = "c08a3bae74b0d85379cab72dcbefa4091546ecbb",
    [string]$LeanVmCommit = "324c10bd3ecfc33375e53e3a4d8573fed145f381",
    [string]$LibCrypto = ""
)

$ErrorActionPreference = "Stop"

$repoRoot = Resolve-Path (Join-Path $PSScriptRoot "..")
$harness = Join-Path $repoRoot "benchmarks\native"
$sourceRoot = Join-Path $repoRoot "artifacts\native-src"
$suffix = $Arch -eq "native" ? "" : "-$Arch"
$binRoot = Join-Path $repoRoot "artifacts\native-bin$suffix"
$kitBin = Join-Path $repoRoot "artifacts\native-tools\extract\w64devkit\bin"
$gcc = Join-Path $kitBin "gcc.exe"
$results = Join-Path $repoRoot "artifacts\native-references$suffix.txt"
New-Item -ItemType Directory -Force -Path $sourceRoot, $binRoot | Out-Null

function Test-Wanted([string]$Name) { $Only.Count -eq 0 -or $Only -contains $Name }

# The folder of a repository at one commit: fetched when it is not there or stands at another commit.
function Get-Source([string]$Name, [string]$Url, [string]$Commit) {
    $path = Join-Path $sourceRoot $Name
    if (!(Test-Path -LiteralPath (Join-Path $path ".git"))) {
        New-Item -ItemType Directory -Force -Path $path | Out-Null
        git -C $path init --quiet | Out-Null
        git -C $path remote add origin $Url | Out-Null
    }
    $head = git -C $path rev-parse --verify --quiet HEAD
    if ($head -ne $Commit) {
        Write-Host "Fetching $Name at $Commit..."
        git -C $path fetch --quiet --depth 1 origin $Commit | Out-Null
        if ($LASTEXITCODE -ne 0) { throw "git fetch failed for $Name" }
        git -C $path checkout --quiet --detach FETCH_HEAD | Out-Null
        if ($LASTEXITCODE -ne 0) { throw "git checkout failed for $Name" }
    }
    return $path
}

function Invoke-Gcc([string]$Output, [string[]]$Arguments) {
    Write-Host "Building $Output..."
    $previousPath = $env:PATH
    $env:PATH = "$kitBin;$env:PATH"
    try {
        & $gcc -O3 "-march=$Arch" -mtune=native -fomit-frame-pointer -o (Join-Path $binRoot $Output) @Arguments
        if ($LASTEXITCODE -ne 0) { throw "gcc failed for $Output" }
    }
    finally { $env:PATH = $previousPath }
}

# cargo with the flags of every Rust build here. The compiler kit must not be on the path: the Rust toolchain
# brings its own linker, and only needs the kit's dlltool to make import libraries.
function Invoke-Cargo([string]$Folder, [string[]]$Arguments) {
    Write-Host "cargo build $($Arguments -join ' ') in $Folder..."
    $separator = [char]0x1f
    $previous = $env:CARGO_ENCODED_RUSTFLAGS
    $env:CARGO_ENCODED_RUSTFLAGS = @("-C", "target-cpu=$Arch", "-C", "dlltool=$(Join-Path $kitBin 'dlltool.exe')") -join $separator
    Push-Location -LiteralPath $Folder
    try {
        & $cargo build --release --locked --target-dir "target$suffix" @Arguments
        if ($LASTEXITCODE -ne 0) { throw "cargo failed in $Folder" }
    }
    finally {
        Pop-Location
        $env:CARGO_ENCODED_RUSTFLAGS = $previous
    }
}

function Invoke-Timing([string]$Title, [string]$Program, [string[]]$Arguments = @()) {
    ""
    "## $Title"
    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) { throw "$Program failed" }
}

if (!(Test-Path -LiteralPath $gcc)) { throw "No compiler at $gcc. Run scripts\build-native-baselines.ps1 first: it downloads w64devkit." }

if (!$LibCrypto) {
    # git.exe is found in Git\cmd or in Git\mingw64\bin, depending on the shell that started this script.
    $git = Get-Command git -ErrorAction SilentlyContinue
    if ($git) {
        $folder = Split-Path $git.Source
        $candidates = (Join-Path (Split-Path $folder) "mingw64\bin\libcrypto-3-x64.dll"), (Join-Path $folder "libcrypto-3-x64.dll")
        $LibCrypto = $candidates | Where-Object { Test-Path -LiteralPath $_ } | Select-Object -First 1
        if (!$LibCrypto) { $LibCrypto = $candidates[0] }
    }
}
$haveLibCrypto = $LibCrypto -and (Test-Path -LiteralPath $LibCrypto)
if (!$haveLibCrypto) { Write-Warning "No libcrypto-3-x64.dll (looked for '$LibCrypto'; -LibCrypto names another): the LMS and XMSS references are skipped." }

$cargo = (Get-Command cargo -ErrorAction SilentlyContinue)?.Source
if (!$cargo) {
    $candidate = Join-Path $env:USERPROFILE ".cargo\bin\cargo.exe"
    if (Test-Path -LiteralPath $candidate) { $cargo = $candidate }
}
if (!$cargo) { Write-Warning "No cargo: the Rust references (leanSig, leanSPHINCS) are skipped. Install Rust from https://rustup.rs with the toolchain stable-x86_64-pc-windows-gnu." }

$shim = Join-Path $harness "openssl-shim"
$vectorFolder = Join-Path $repoRoot "tests\Nethermind.PQ.Tests\Data"
$programs = [System.Collections.Generic.List[object]]::new()

if (Test-Wanted "keccak") {
    $xkcp = Join-Path (Get-Source "XKCP" "https://github.com/XKCP/XKCP" $XkcpCommit) "lib"
    $include = @("-I$(Join-Path $harness 'xkcp-shim')", "-I$(Join-Path $xkcp 'common')", "-I$(Join-Path $xkcp 'low\common')")
    if ($Arch -eq "native") {
        $times8 = Join-Path $xkcp "low\KeccakP-1600-times8\AVX512"
        Invoke-Gcc "keccakx8_bench.exe" ($include + @("-I$times8", (Join-Path $harness "keccakx8_bench.c"), (Join-Path $times8 "KeccakP-1600-times8-AVX512.c")))
        $programs.Add(@("Keccak-f[1600], eight states: XKCP $XkcpCommit (C, AVX-512), microseconds per call", (Join-Path $binRoot "keccakx8_bench.exe"), @()))
    }
    else {
        $times4 = Join-Path $xkcp "low\KeccakP-1600-times4\AVX2"
        $include += "-I$times4", "-I$(Join-Path $times4 'SnP')", "-I$(Join-Path $xkcp 'low\KeccakP-1600\common')"
        $forms = @{ Name = "u6"; Define = "KeccakP1600times4_AVX2_unrolling=6"; Text = "6 rounds written out" },
            @{ Name = "u12"; Define = "KeccakP1600times4_AVX2_unrolling=12"; Text = "12 rounds written out" },
            @{ Name = "ua"; Define = "KeccakP1600times4_AVX2_fullUnrolling"; Text = "all rounds written out" }
        foreach ($form in $forms) {
            $program = "keccakx4_bench_$($form.Name).exe"
            # The package's header keeps its own choice (12 rounds) unless the name of the configuration is defined too.
            Invoke-Gcc $program ($include + @("-DKeccakP1600times4_AVX2_implementation_config=0", "-D$($form.Define)",
                (Join-Path $harness "keccakx4_bench.c"), (Join-Path $times4 "KeccakP-1600-times4-AVX2.c")))
            $programs.Add(@("Keccak-f[1600], four states: XKCP $XkcpCommit (C, AVX2, $($form.Text)), microseconds per call", (Join-Path $binRoot $program), @()))
        }
    }
}

if ((Test-Wanted "lms") -and $haveLibCrypto) {
    $hashSigs = Get-Source "hash-sigs" "https://github.com/cisco/hash-sigs" $HashSigsCommit
    # The library's build for one thread: hss_thread_single.c in place of hss_thread_pthread.c.
    $sources = "hss.c", "hss_alloc.c", "hss_aux.c", "hss_common.c", "hss_compute.c", "hss_generate.c", "hss_keygen.c", "hss_param.c", "hss_reserve.c",
        "hss_sign.c", "hss_sign_inc.c", "hss_thread_single.c", "hss_verify.c", "hss_verify_inc.c", "hss_derive.c", "hss_zeroize.c", "lm_common.c",
        "lm_ots_common.c", "lm_ots_sign.c", "lm_ots_verify.c", "lm_verify.c", "endian.c", "hash.c", "sha256.c" | ForEach-Object { Join-Path $hashSigs $_ }
    Invoke-Gcc "lms_bench.exe" (@("-I$shim", "-I$hashSigs", (Join-Path $harness "lms_bench.c")) + $sources + @($LibCrypto))
    $programs.Add(@("LMS and HSS: cisco/hash-sigs $HashSigsCommit (C, one thread), microseconds per call", (Join-Path $binRoot "lms_bench.exe"), @()))
}

if ((Test-Wanted "xmss") -and $haveLibCrypto) {
    $xmss = Get-Source "xmss-reference" "https://github.com/XMSS/xmss-reference" $XmssReferenceCommit
    # The reference reads /dev/urandom; on Windows the randomness comes from the system generator instead.
    $random = Join-Path $binRoot "randombytes_windows.c"
    Set-Content -LiteralPath $random -Encoding ascii -Value @'
#include <windows.h>
#include <bcrypt.h>
#include <stdlib.h>
void randombytes(unsigned char *x, unsigned long long xlen)
{
    if (BCryptGenRandom(NULL, x, (ULONG)xlen, BCRYPT_USE_SYSTEM_PREFERRED_RNG) != 0) abort();
}
'@
    # xmss_core_fast.c is the variant that keeps the state of the BDS tree traversal in the secret key.
    $sources = "params.c", "hash.c", "fips202.c", "hash_address.c", "wots.c", "xmss.c", "xmss_core_fast.c", "xmss_commons.c", "utils.c" | ForEach-Object { Join-Path $xmss $_ }
    Invoke-Gcc "xmss_bench.exe" (@("-I$shim", "-I$xmss", (Join-Path $harness "xmss_bench.c")) + $sources + @($random, $LibCrypto, "-lbcrypt"))
    $programs.Add(@("XMSS and XMSS^MT: XMSS/xmss-reference $XmssReferenceCommit (C, one thread), microseconds per call", (Join-Path $binRoot "xmss_bench.exe"), @()))
}

if ((Test-Wanted "leansig") -and $cargo) {
    $leanSig = Get-Source "leanSig" "https://github.com/leanEthereum/leanSig" $LeanSigCommit
    Copy-Item -LiteralPath (Join-Path $harness "leansig_bench.rs") -Destination (Join-Path $leanSig "src\bin\pq_bench.rs") -Force
    Invoke-Cargo $leanSig @("--bin", "pq_bench")
    $program = Join-Path $leanSig "target$suffix\release\pq_bench.exe"
    $programs.Add(@("leanSig: leanEthereum/leanSig $LeanSigCommit (Rust), one thread, microseconds per call", $program, @("1"), "1"))
    $programs.Add(@("leanSig: the same, all threads, microseconds per call", $program, @("3")))
}

if ((Test-Wanted "leansphincs") -and $cargo) {
    $leanVm = Get-Source "leanVM-two-layer$($Arch -eq 'native' ? '' : '-avx2')" "https://github.com/leanEthereum/leanVM" $LeanVmCommit
    $vectorArguments = $Vectors ? @($vectorFolder) : @()
    $keccakNote = ""
    if ($Arch -ne "native") {
        # crates/keccak256 looks at the processor while the program runs and takes AVX-512 when it is there. Remove
        # that entry from its list, so that the program runs what a processor without AVX-512 would run.
        $lanes = Join-Path $leanVm "crates\keccak256\src\lanes.rs"
        $text = [System.IO.File]::ReadAllText($lanes)
        $choice = '"avx512f" => x86::Avx512, '
        if ($text.Contains($choice)) { [System.IO.File]::WriteAllText($lanes, $text.Replace($choice, "")) }
        elseif (!$text.Contains('$ret; "avx2" => x86::Avx2; u64)')) { throw "The line that chooses the Keccak code was not found in $lanes." }
        $keccakNote = ", its AVX-512 Keccak taken out"
    }
    $examples = Join-Path $leanVm "crates\lean_sphincs\examples"
    New-Item -ItemType Directory -Force -Path $examples | Out-Null
    Copy-Item -LiteralPath (Join-Path $harness "leansphincs_bench.rs") -Destination (Join-Path $examples "pq_leansphincs.rs") -Force
    Invoke-Cargo $leanVm @("-p", "lean_sphincs", "--example", "pq_leansphincs")
    $programs.Add(@("leanSPHINCS: leanEthereum/leanVM $LeanVmCommit, crates/lean_sphincs (Rust, one thread$keccakNote), microseconds per call",
        (Join-Path $leanVm "target$suffix\release\examples\pq_leansphincs.exe"), $vectorArguments))
}

# Everything is built before anything is timed, so no compiler runs beside a measurement.
$previousPath = $env:PATH
$previousThreads = $env:RAYON_NUM_THREADS
if ($haveLibCrypto) { $env:PATH = "$(Split-Path $LibCrypto);$env:PATH" }
try {
    & {
        "# Reference implementations built for $Arch, timed on $(Get-Date -Format 'yyyy-MM-dd') by scripts\build-native-references.ps1"
        foreach ($entry in $programs) {
            $env:RAYON_NUM_THREADS = $entry.Count -gt 3 ? $entry[3] : $previousThreads
            Invoke-Timing $entry[0] $entry[1] $entry[2]
        }
    } | Tee-Object -FilePath $results
}
finally {
    $env:PATH = $previousPath
    $env:RAYON_NUM_THREADS = $previousThreads
}
Write-Host "Written to $results"
