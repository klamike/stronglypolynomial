#!/bin/sh
# Create a lightweight working copy of the Lean library for one agent.
#
#   scripts/new-workspace.sh DEST
#
# DEST gets its own copy of the sources (formal/SPLP, SPLP.lean, FinalCheck.lean and the Lake
# files) and its own build directory, but NOT its own Mathlib: DEST/.lake/packages is a
# symbolic link to formal/.lake/packages, which is shared by every workspace and must be
# treated as read-only. The build directory starts as a copy-on-write clone of the main one
# (APFS), so a first `lake build` in DEST has nothing to do and costs no disk space.
#
# Rules for whoever works in DEST: never run `lake update`, `lake exe cache get` or
# `lake clean` there (they act on the shared packages), and delete DEST when its results have
# been merged.
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SRC="$ROOT/formal"
DEST="${1:?usage: scripts/new-workspace.sh DEST}"
if [ -e "$DEST" ]; then
  echo "$DEST already exists" >&2
  exit 1
fi
if [ ! -d "$SRC/.lake/packages/mathlib" ]; then
  echo "$SRC/.lake/packages/mathlib is missing: build formal/ first" >&2
  exit 1
fi
mkdir -p "$DEST/.lake"
cp -R "$SRC/SPLP" "$DEST/SPLP"
cp "$SRC/SPLP.lean" "$SRC/FinalCheck.lean" "$SRC/lakefile.toml" "$SRC/lake-manifest.json" \
   "$SRC/lean-toolchain" "$DEST/"
ln -s "$SRC/.lake/packages" "$DEST/.lake/packages"
if [ -d "$SRC/.lake/build" ]; then
  cp -cR "$SRC/.lake/build" "$DEST/.lake/build" 2>/dev/null || cp -R "$SRC/.lake/build" "$DEST/.lake/build"
fi
echo "workspace ready: $DEST (Mathlib shared from $SRC/.lake/packages)"
