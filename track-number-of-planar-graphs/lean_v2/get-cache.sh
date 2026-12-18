#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Suppress Mathlib's full-cache hook when Lake updates dependencies.
export MATHLIB_NO_CACHE_ON_UPDATE=1
shopt -s globstar nullglob
# Include the project modules but skip the hidden .lake dependency tree.
mapfile -t modules < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' \
  *.lean */**/*.lean | sort -u)
# An empty argument list would fetch all of Mathlib.
if (( ${#modules[@]} == 0 )); then
  echo "No Mathlib imports found" >&2
  exit 1
fi

# On a fresh checkout the interpreter needs the imports of Cache/Main.lean.
lake build Cache.Requests
exec lake env lean --run .lake/packages/mathlib/Cache/Main.lean get "${modules[@]}"
