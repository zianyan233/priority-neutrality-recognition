#!/bin/sh
# Run in a Lake environment or with a matching compiled mathlib on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use lake env ./verify.sh or set LEAN_PATH to mathlib and its dependencies}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$tmp:$LEAN_PATH"
export LEAN_NUM_THREADS=1
lean --version
for mod in Trace Cut Region Front Obstruction Winners Criterion Sparse Sweep Proposals PartialMarket Completion Reduction; do
    printf '%s\n' "Checking $mod.lean"
    rc=0
    lean -j1 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" || rc=$?
    printf '%s: exit %s\n' "$mod.lean" "$rc"
    [ "$rc" -eq 0 ] || exit "$rc"
done
