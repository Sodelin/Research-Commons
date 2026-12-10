#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
prefix=proofbridge-2026-12-10-
check() {
  local branch=$1 disks=$2 source=$3
  shift 3
  local gap
  for gap in "$@"; do
    printf 'Replaying %s at a=%s (disks=%s)\n' "$branch" "$gap" "${disks:-default}"
    GAP="$gap" DISKS="$disks" node --expose-gc --max-old-space-size=390 "$prefix$source"
  done
}
check C9 '' 2230-five-offset-winding-ten-C9-difference.js 10 11 12 13 14 15 40
check C10 '' 2230-five-offset-winding-ten-C10-difference.js 10 11 12 13 14 38
check C11 0 2215-five-offset-winding-ten-C11-marks.js 10 11 12 13 36
check C11 2 2215-five-offset-winding-ten-C11-marks.js 10 11 12 13 36
check C12 1 2215-five-offset-winding-ten-C12-saturated.js 10 11 12 34
