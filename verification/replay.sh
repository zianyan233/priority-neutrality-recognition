#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -V
run() {
    printf 'python3 -B %s\n' "$*"
    rc=0
    python3 -B "$@" || rc=$?
    echo "exit $rc"
    [ "$rc" -eq 0 ] || exit "$rc"
}
run check.py tiny rectangular
run check.py complete random
run check.py graphs lower
run examples.py
