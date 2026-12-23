#!/bin/bash
# audit.sh [DIR] -- audit of the Lean project in DIR (default: the folder above this script): builds
# every module of the library Paper, runs Audit.lean (next to this script) on all of them, and
# replays all their declarations in Lean's kernel with Replay.lean. Exit 0 iff all three pass.
set -uo pipefail
here=$(dirname "$(readlink -f "$0")")
cd "${1:-$here/..}" || exit 1
mods=$(find Paper -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | sort)
[ -n "$mods" ] || { echo "audit: no modules under Paper/"; exit 1; }
echo "# lake build ($(wc -l <<<"$mods") modules)"
lake build $mods || { echo "audit: build failed"; exit 1; }
t=$(mktemp --suffix=.lean); trap 'rm -f "$t"' EXIT
{ printf 'import Lean\nimport Std.Data.HashMap\n'; sed 's/^/import /' <<<"$mods"; cat "$here/Audit.lean"; } > "$t"
echo "# Audit.lean"
lake env lean "$t" || { echo "audit: Audit.lean failed"; exit 1; }
echo "# kernel replay"
lake env lean --run "$here/Replay.lean" $mods || { echo "audit: kernel replay failed"; exit 1; }
echo "audit: passed"
