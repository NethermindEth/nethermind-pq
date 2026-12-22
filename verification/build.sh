#!/usr/bin/env bash
# Builds a project, by default Nethermind.PQ.Ethereum, as the proofs read it: with the SDK of global.json here and the
# settings of build.props, whatever the repository around uses. The output is under artifacts/build/bin.
set -euo pipefail
project=$(realpath "${1:-$(dirname "$0")/../src/Nethermind.PQ.Ethereum/Nethermind.PQ.Ethereum.csproj}")
cd "$(dirname "$0")"
here=$(cygpath -m "$PWD" 2>/dev/null || pwd)
dotnet build "$project" -c Release -f net11.0 -p:DirectoryBuildPropsPath="$here/build.props"
