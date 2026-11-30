#!/bin/sh
# Rebuild upstream's top-level theorems (strongly_polynomial_optimization and
# strongly_polynomial_feasibility, 1552 modules) with the width (N+1)^6 replaced by
# (7N^2+8)N+1. Needs scripts/fetch-upstream.sh to have been run and
#   git -C src sparse-checkout add lean/OAI/Computability
# Downloads the Lean 4.34.1 toolchain, Mathlib with its cache and the Hex lattice libraries
# (about 8 GB) into upstream-build/. The build takes on the order of half an hour.
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SRC="$ROOT/src/lean"
OUT="${1:-$ROOT/upstream-build}"
HERE="$ROOT/upstream-patches"
mkdir -p "$OUT"
while read -r m; do
  [ -z "$m" ] && continue
  f="$(echo "$m" | tr . /).lean"
  mkdir -p "$OUT/$(dirname "$f")"
  cp "$SRC/$f" "$OUT/$f"
done < "$HERE/modules-top.txt"
cp "$SRC/lean-toolchain" "$OUT/"
cp "$HERE/lakefile-full.lean" "$OUT/lakefile.lean"
cd "$OUT"
lake update HexBareiss HexLLLMathlib
lake exe cache get
patch -p1 < "$HERE/full-width.patch"
# Optional second patch: lower the constants of upstream's price search
# (query bound x^1510 -> x^989). Applies on top of full-width.patch.
if [ "${CLOCK:-1}" = 1 ]; then patch -p1 < "$HERE/clock.patch"; fi
# Optional third patch: lower the precision radius 100(N+1)^3 -> 6N+16. Applies on top of
# the first two.
if [ "${CLOCK:-1}" = 1 ] && [ "${RADIUS:-1}" = 1 ]; then patch -p1 < "$HERE/radius.patch"; fi
# Optional fourth patch: tighten the bit-length bound of the compressed values
# (onlineMinorBitFormula from about 80 w^8 to about 10 w^5, degree 24 -> 15 in N). Applies on
# top of the first three and adds the module Compression/PinnedPoint.lean.
if [ "${CLOCK:-1}" = 1 ] && [ "${RADIUS:-1}" = 1 ] && [ "${W8:-1}" = 1 ]; then patch -p1 < "$HERE/w8.patch"; fi
# Optional fifth patch: retune the constants of upstream's price search (probes per node
# 2^557+1 -> 2^150+1, query bound x^989 -> x^284). Needs the first three patches.
if [ "${CLOCK:-1}" = 1 ] && [ "${RADIUS:-1}" = 1 ] && [ "${SIGMA:-1}" = 1 ]; then patch -p1 < "$HERE/sigma.patch"; fi
# Optional sixth patch: run the price search of the top-level procedure with the range given
# by the compression bit bound instead of the clock of the compression service, and record
# that range in a theorem (strongly_polynomial_feasibility_price_range). Needs the fourth.
if [ "${CLOCK:-1}" = 1 ] && [ "${RADIUS:-1}" = 1 ] && [ "${W8:-1}" = 1 ] && [ "${RANGE:-1}" = 1 ]; then patch -p1 < "$HERE/range.patch"; fi
# Optional seventh patch: clear the rows of the clipping system with their common
# denominator (onlineMinorBitFormula from about 10 w^5 to about 6 w^4, degree 15 -> 12 in N).
# Needs the fourth.
if [ "${CLOCK:-1}" = 1 ] && [ "${RADIUS:-1}" = 1 ] && [ "${W8:-1}" = 1 ] && [ "${ROWS:-1}" = 1 ]; then patch -p1 < "$HERE/rows.patch"; fi
# Optional eighth patch: score local experts with their own threshold, so that the learning
# rate no longer has to be proportional to the charging constant (probes per node
# 2^150+1 -> 2^77+1, query bound x^284 -> x^188). This changes upstream's scoring procedure,
# not only its analysis. Needs all the patches above.
if [ "${CLOCK:-1}" = 1 ] && [ "${RADIUS:-1}" = 1 ] && [ "${W8:-1}" = 1 ] && [ "${SIGMA:-1}" = 1 ] && [ "${RANGE:-1}" = 1 ] && [ "${ROWS:-1}" = 1 ] && [ "${MOMENT:-1}" = 1 ]; then patch -p1 < "$HERE/moment.patch"; fi
# Optional ninth patch: compute the commitments at the logarithmic width
# (7N^2+8)*size(N)+1 and run the price search of the feasibility procedure with a range
# exponent of degree 9 (1439145 n^9 + 3343) instead of degree 12. This changes upstream's
# algorithm (the width of its commitments). The new exponent is larger than the old one at
# n = 2, 3, 4 and smaller from n = 5 on. Needs all the patches above.
if [ "${CLOCK:-1}" = 1 ] && [ "${RADIUS:-1}" = 1 ] && [ "${W8:-1}" = 1 ] && [ "${SIGMA:-1}" = 1 ] && [ "${RANGE:-1}" = 1 ] && [ "${ROWS:-1}" = 1 ] && [ "${MOMENT:-1}" = 1 ] && [ "${LOGWIDTH:-1}" = 1 ]; then patch -p1 < "$HERE/logwidth.patch"; fi
lake build OAI.Optimization.LinearProgramming.Optimization OAI.Optimization.LinearProgramming.Feasibility
