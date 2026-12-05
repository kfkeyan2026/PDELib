#!/usr/bin/env bash
# Run the public R58 disk entry against the historical Lean and Mathlib pins.
set -euo pipefail
if (( $# )); then
  echo 'Usage: bash scripts/verify-r58.sh' >&2
  exit 2
fi
cd "$(dirname "$0")/.."
if ! command -v lake >/dev/null 2>&1; then
  echo 'Lake not found. Install elan and run this command from the R58 checkout.' >&2
  exit 127
fi
version=$(lake env lean --version)
printf '%s\n' "$version"
if ! grep -Eq 'version 4\.36\.0-rc2([ ,)]|$)' <<<"$version"; then
  echo 'Expected Lean 4.36.0-rc2 from lean-toolchain.' >&2
  exit 1
fi
revision=$(git -C .lake/packages/mathlib rev-parse HEAD)
printf 'Mathlib %s\n' "$revision"
if [[ "$revision" != '1d2d28f3e26701df896ceae6d5f96e5fb8be4519' ]]; then
  echo 'Mathlib checkout differs from the R58 lockfile.' >&2
  exit 1
fi
lake build +PDELibNextR58:olean
