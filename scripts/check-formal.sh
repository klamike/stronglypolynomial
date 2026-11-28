#!/bin/sh
# Final check of the Lean library in formal/. Fails if any step fails.
#   1. Source gate: no construct that could make a proof unsound or run code at build time.
#   2. Build, including FinalCheck.lean, which fails if a headline theorem depends on
#      anything but the axioms propext, Classical.choice and Quot.sound.
#   3. Replay every module of the library through the kernel with leanchecker (part of the
#      Lean toolchain). Skip with NOCHECKER=1; it takes a few minutes.
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT/formal"

# Comment lines are ignored. `macro`, `syntax` and `elab` are listed because Lean code can
# run arbitrary programs while it is elaborated; the library needs none of them.
PATTERN='(^|[^A-Za-z_.])(sorry|admit|native_decide|bv_decide|unsafe|implemented_by|run_cmd|run_tac|run_meta)([^A-Za-z_]|$)|decide \+native|^[[:space:]]*(axiom|partial def|elab|elab_rules|macro|macro_rules|syntax|notation3?|initialize|#eval|set_option debug)[[:space:]]|@\[extern'
if grep -nE "$PATTERN" SPLP.lean SPLP/*.lean FinalCheck.lean | grep -vE '^[^:]+:[0-9]+:[[:space:]]*(--|/-)' ; then
  echo "source gate: forbidden construct found" >&2
  exit 1
fi
echo "source gate: ok"

lake build

if [ "${NOCHECKER:-0}" != 1 ]; then
  MODS="$(ls SPLP/*.lean | sed 's|/|.|;s|\.lean$||' | tr '\n' ' ')"
  # shellcheck disable=SC2086
  lake env leanchecker $MODS SPLP FinalCheck
  echo "leanchecker: ok"
fi
