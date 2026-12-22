#!/usr/bin/env bash
# Fails if a file under the given paths differs from the commit, is untracked or is deleted.
set -euo pipefail
git diff --exit-code HEAD -- "$@"
# Regeneration can recreate a missing tracked artifact under an ignore rule.
untracked=$(git ls-files --others -- "$@")
if [[ -n "$untracked" ]]; then
  echo "Files under $* are missing from the commit:" >&2
  echo "$untracked" >&2
  exit 1
fi
