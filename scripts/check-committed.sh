#!/usr/bin/env bash
# Fails if a file under the given paths differs from the commit, is untracked or is deleted.
set -euo pipefail
changes=$(git status --porcelain --untracked-files=all -- "$@")
if [[ -n "$changes" ]]; then
  echo "Files under $* do not match the commit:" >&2
  echo "$changes" >&2
  git diff -- "$@" >&2
  exit 1
fi
