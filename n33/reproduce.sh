#!/usr/bin/env bash
# reproduce.sh — re-encode, re-solve and re-check the computer-assisted part of the proof that every 33-point
# planar set has an angle of at least 9π/11 (see note/erdos504-33points.md, §4–5).
#
#   ./reproduce.sh [quick|full] [WORKDIR]        WORKDIR must not exist yet, or be empty (default: a new temp folder)
#
# quick (default, a few minutes):
#   1. the finite lemma of §3.3, three programs;
#   2. encoder B writes the 23 CNFs; their SHA-256 must equal expected/encoderB-cnf.sha256, and so must the
#      shipped CNFs in certificates/cnfs-encoderB.tar.xz;
#   3. encoder A (needs python-sat) writes its 23 CNFs and re-checks rotation invariance; SHA-256 against
#      expected/encoderA-cnf.sha256 and certificates/cnfs-encoderA.tar.xz; its 818 cycle cuts are validated;
#      without python-sat only the shipped encoder-A CNFs and the cuts are checked;
#   4. the case split, independently of both encoders, including the unit clauses of all 46 CNFs;
#   5. encoder B calibrated on known maxima and tested for soundness against the exact definition;
#   6. the 8 small pieces solved by CaDiCaL (LRAT), trimmed by lrat-trim and checked by cake_lpr.
# full (hours): step 6 for all 23 pieces. ENCODER=A solves encoder A's CNFs instead of encoder B's.
# CERTS=<folder> (either mode): checks published certificates: for every piece of set CERT_SET (A, default, or B)
#   the folder must hold <name>.trim.lrat or <name>.trim.lrat.zst (names as in expected/encoder?-cnf.sha256,
#   without .cnf); each is checked by cake_lpr against the CNF with the expected hash. A missing one is an error.
#
# Tools (on PATH or given by variables): PY (python3 ≥ 3.10), CADICAL (CaDiCaL 3.1.0), LRAT_TRIM (lrat-trim),
# CAKE_LPR (cake_lpr), PYSAT_PY (a python with python-sat; default PY), zstd (only for .zst certificates), tar
# with xz support. JOBS = parallel solver processes (default 2). Every process runs under nice.
# cake_lpr's verdict is taken ONLY from the exact output line "s VERIFIED UNSAT" (it exits 0 on rejection).
# Ends with "REPRODUCTION OK" only if every check passed; any failed check prints FAIL and the script exits 1.
set -uo pipefail
MODE=${1:-quick}
case $MODE in quick|full) ;; *) echo "usage: $0 [quick|full] [WORKDIR]" >&2; exit 2 ;; esac
HERE=$(cd "$(dirname "$0")" && pwd)
if [ $# -ge 2 ]; then
  WORK=$2
  if [ -e "$WORK" ] && [ -n "$(ls -A "$WORK" 2>/dev/null)" ]; then echo "WORKDIR $WORK exists and is not empty" >&2; exit 2; fi
  mkdir -p "$WORK" || exit 2
  WORK=$(cd "$WORK" && pwd)
else
  WORK=$(mktemp -d "${TMPDIR:-/tmp}/e504-repro.XXXXXX") || exit 2
fi
PY=${PY:-python3}; CADICAL=${CADICAL:-cadical}; LRAT_TRIM=${LRAT_TRIM:-lrat-trim}; CAKE_LPR=${CAKE_LPR:-cake_lpr}
PYSAT_PY=${PYSAT_PY:-$PY}; JOBS=${JOBS:-2}; ENCODER=${ENCODER:-B}; CERT_SET=${CERT_SET:-A}
case "$ENCODER$CERT_SET" in AA|AB|BA|BB) ;; *) echo "ENCODER and CERT_SET must be A or B" >&2; exit 2 ;; esac
export CADICAL
FAIL=0
say()  { printf '%s\n' "$*"; }
bad()  { printf 'FAIL: %s\n' "$*"; FAIL=1; }
sha()  { if command -v shasum >/dev/null 2>&1; then shasum -a 256 "$1" | cut -d' ' -f1; else sha256sum "$1" | cut -d' ' -f1; fi; }
for t in "$PY" "$CADICAL" "$LRAT_TRIM" "$CAKE_LPR" tar; do
  command -v "$t" >/dev/null 2>&1 || { echo "missing tool: $t (see README.md)" >&2; exit 2; }
done
for f in expected/encoderA-cnf.sha256 expected/encoderB-cnf.sha256 code/pieces.txt; do
  [ "$(grep -c . "$HERE/$f")" = 23 ] || { echo "$f must have 23 lines" >&2; exit 2; }
done
say "work folder: $WORK   mode: $MODE   jobs: $JOBS"
cp -R "$HERE/code" "$WORK/code" || { echo "cannot copy code/" >&2; exit 2; }
C=$WORK/code
# compare every CNF named in a manifest with the file of that name in a folder
hashcheck() {  # $1 = manifest, $2 = folder, $3 = label
  local n=0 h f
  while read -r h f; do
    if [ -f "$2/$f" ] && [ "$(sha "$2/$f")" = "$h" ]; then n=$((n+1)); else bad "$3: $f missing or hash differs"; fi
  done < "$1"
  [ "$n" = 23 ] || bad "$3: only $n of 23 CNFs match"
  say "  $3: $n/23 SHA-256 equal $(basename "$1")"
}

say "== 1. finite lemma (13 -> 7 bitonic), three programs"
if ( cd "$C/finite_lemma" && nice -n 10 "$PY" -I bitonic13.py ) > "$WORK/bitonic13.out" 2>&1; then
  say "  bitonic13.py: all asserts pass (no 13-term circular sequence without a 7-term bitonic subsequence)"
else bad "bitonic13.py: see $WORK/bitonic13.out"; fi
if ( cd "$C/finite_lemma" && nice -n 10 "$PY" -I bitonic_validate.py ) > "$WORK/bitonic_validate.out" 2>&1 \
   && grep -q "^VALIDATION OK$" "$WORK/bitonic_validate.out"; then
  say "  bitonic_validate.py: the enumeration logic equals brute force on smaller cases"
else bad "bitonic_validate.py: see $WORK/bitonic_validate.out"; fi
if ( cd "$C/finite_lemma" && nice -n 10 "$PY" -I bitonic_indep.py ) > "$WORK/bitonic_indep.out" 2>&1 \
   && [ "$(awk '/^[0-9]+ [0-9]+ /{printf "%s:%s ", $1, $2}' "$WORK/bitonic_indep.out")" = \
        "4:3 5:12 6:60 7:344 8:2040 9:11264 10:50816 11:145408 12:178176 13:0 " ] \
   && grep -q "^DONE: survivors at 13 = 0$" "$WORK/bitonic_indep.out"; then
  say "  bitonic_indep.py: same counts with a different valley test, none at length 13"
else bad "bitonic_indep.py: see $WORK/bitonic_indep.out"; fi

say "== 2. encoder B: the 23 CNFs"
mkdir -p "$WORK/cnfB" "$WORK/shippedB" "$WORK/shippedA"
while read -r tag args; do
  [ -z "$tag" ] && continue
  # shellcheck disable=SC2086
  nice -n 10 "$PY" -I "$C/encoder_b/enc2.py" 5 3 21 "$WORK/cnfB/$tag.cnf" --window 12 --lemmaA $args 2>/dev/null \
    || bad "enc2.py $tag"
done < "$C/pieces.txt"
hashcheck "$HERE/expected/encoderB-cnf.sha256" "$WORK/cnfB" "encoder B, regenerated"
tar -xf "$HERE/certificates/cnfs-encoderB.tar.xz" -C "$WORK/shippedB" || bad "cannot unpack cnfs-encoderB.tar.xz"
hashcheck "$HERE/expected/encoderB-cnf.sha256" "$WORK/shippedB" "encoder B, shipped"

say "== 3. encoder A: the 23 CNFs and the cycle cuts"
tar -xf "$HERE/certificates/cnfs-encoderA.tar.xz" -C "$WORK/shippedA" || bad "cannot unpack cnfs-encoderA.tar.xz"
hashcheck "$HERE/expected/encoderA-cnf.sha256" "$WORK/shippedA" "encoder A, shipped"
A_DONE=0
if "$PYSAT_PY" -c "import pysat" >/dev/null 2>&1; then
  mkdir -p "$WORK/cnfA"
  if ( cd "$C/encoder_a" && nice -n 10 "$PYSAT_PY" check_split.py "$WORK/cnfA" ) > "$WORK/encoderA.out" 2>&1 \
     && grep -q "^RESULT OK$" "$WORK/encoderA.out"; then
    say "  encoder A: orbits, rotation invariance of its constraints, cube partition: OK"
  else bad "encoder A checks: see $WORK/encoderA.out"; fi
  hashcheck "$HERE/expected/encoderA-cnf.sha256" "$WORK/cnfA" "encoder A, regenerated"
  A_DONE=1
else
  say "  encoder A regeneration SKIPPED: $PYSAT_PY cannot import pysat (pip install python-sat), or set PYSAT_PY"
fi
if ( cd "$C/encoder_a" && nice -n 10 "$PY" -I check_cuts.py "$WORK/shippedA/A_orbit1.cnf" ) > "$WORK/cuts.out" 2>&1 \
   && grep -q "^CUTS OK$" "$WORK/cuts.out"; then
  say "  $(head -1 "$WORK/cuts.out")"
else bad "check_cuts.py: see $WORK/cuts.out"; fi

say "== 4. the case split, checked independently of both encoders"
for e in B A; do
  if [ $e = B ]; then dir=$WORK/cnfB; else dir=$WORK/shippedA; fi
  if nice -n 10 "$PY" -I "$C/checks/check_cases.py" "$C/pieces.txt" "$dir" $e > "$WORK/check_cases_$e.out" 2>&1 \
     && grep -q "^min cover 1 max cover 1 -> partition$" "$WORK/check_cases_$e.out" \
     && grep -q "^unit clauses of all 23 CNFs = their cases: OK (encoder $e)$" "$WORK/check_cases_$e.out" \
     && grep -q "^CASES OK$" "$WORK/check_cases_$e.out"; then
    say "  encoder $e: 17 cubes partition {0,1}^13; 154 skeletons in 7 orbits of 22; every CNF's case units as specified"
  else bad "check_cases.py ($e): see $WORK/check_cases_$e.out"; fi
done

say "== 5. encoder B: known maxima, decoding, soundness against the exact definition"
mkdir -p "$WORK/cal"
CALFAIL=0
while read -r m c N want; do
  if ! nice -n 10 "$PY" -I "$C/encoder_b/enc2.py" "$m" "$c" "$N" "$WORK/cal/m${m}c${c}n${N}.cnf" 2>/dev/null; then
    bad "calibration m=$m c=$c N=$N: encoder failed"; CALFAIL=1; continue
  fi
  got=$(nice -n 10 "$CADICAL" -q "$WORK/cal/m${m}c${c}n${N}.cnf" | grep '^s ' | cut -c3-)
  [ "$got" = "$want" ] || { bad "calibration m=$m c=$c N=$N: $got (expected $want)"; CALFAIL=1; }
done <<'EOF'
3 1 6 SATISFIABLE
3 1 7 UNSATISFIABLE
3 3 2 SATISFIABLE
3 3 3 UNSATISFIABLE
4 1 8 SATISFIABLE
4 1 9 UNSATISFIABLE
4 3 8 SATISFIABLE
4 3 9 UNSATISFIABLE
5 1 10 SATISFIABLE
5 1 11 UNSATISFIABLE
5 5 2 SATISFIABLE
5 5 3 UNSATISFIABLE
5 3 20 SATISFIABLE
EOF
[ $CALFAIL = 0 ] && say "  calibrations: 2·C(m,c) satisfiable and 2·C(m,c)+1 unsatisfiable for 6 classes; 20 satisfiable for (5,3)"
for t in "converse:CONVERSE" "random 3 20261130:RANDOM" "pairs 20000 7:PAIRS"; do
  args=${t%%:*}; key=${t##*:}
  # shellcheck disable=SC2086
  if ( cd "$C/encoder_b" && nice -n 10 "$PY" -I soundtest.py $args ) > "$WORK/sound_$key.out" 2>&1; then
    say "  $(grep "^$key" "$WORK/sound_$key.out" | head -1)"
  else bad "soundtest.py $args: see $WORK/sound_$key.out"; fi
done
if ( cd "$C/encoder_b" && nice -n 10 "$PY" -I neartest.py 20000 11 ) > "$WORK/near.out" 2>&1; then
  say "  $(grep '^NEAR' "$WORK/near.out")"
else bad "neartest.py: see $WORK/near.out"; fi

say "== 6. solve, trim and check pieces with cake_lpr"
check_piece() {  # $1 = CNF; writes <cnf>.verdict
  local cnf=$1 base=${1%.cnf} heap
  nice -n 10 "$CADICAL" -q --lrat "$cnf" "$base.lrat" > "$base.solve" 2>&1
  if ! grep -qx 's UNSATISFIABLE' "$base.solve"; then echo NOT-UNSAT > "$base.verdict"; rm -f "$base.lrat"; return; fi
  nice -n 10 "$LRAT_TRIM" -q "$cnf" "$base.lrat" "$base.trim.lrat" > "$base.lt" 2>&1; rm -f "$base.lrat"
  for heap in 8000 24000 32000; do
    nice -n 10 "$CAKE_LPR" --CML_HEAP_SIZE=$heap --CML_STACK_SIZE=4000 "$cnf" "$base.trim.lrat" > "$base.cake" 2>&1
    grep -q "heap space exhausted" "$base.cake" || break
  done
  if grep -qx 's VERIFIED UNSAT' "$base.cake"; then echo VERIFIED-UNSAT > "$base.verdict"; else echo REJECTED > "$base.verdict"; fi
  rm -f "$base.trim.lrat"
}
export -f check_piece; export LRAT_TRIM CAKE_LPR
if [ "$ENCODER" = A ]; then
  SRC=$WORK/shippedA; [ $A_DONE = 1 ] && SRC=$WORK/cnfA
  LIST=$(awk '{print $2}' "$HERE/expected/encoderA-cnf.sha256" | sed 's/\.cnf$//')
  [ "$MODE" = quick ] && LIST=$(echo "$LIST" | grep -E 'orbit|o0_69_p\.99_p$|o0_69_m\.99_m\.105_p\.107_p$')
else
  SRC=$WORK/cnfB
  LIST=$(cut -d' ' -f1 "$C/pieces.txt")
  [ "$MODE" = quick ] && LIST=$(echo "$LIST" | grep -E '^(B_orbit[1-6]|B_o0_69p\.99p|B_o0_69m\.99m\.105p\.107p)$')
fi
for t in $LIST; do printf '%s\0' "$SRC/$t.cnf"; done | xargs -0 -P "$JOBS" -I{} bash -c 'check_piece "$1"' _ {}
nv=0; nt=0
for t in $LIST; do
  nt=$((nt+1)); v=$(cat "$SRC/$t.verdict" 2>/dev/null || echo MISSING)
  if [ "$v" = VERIFIED-UNSAT ]; then nv=$((nv+1)); else bad "piece $t: $v"; fi
done
if [ "$MODE" = full ]; then want=23; else want=8; fi
[ "$nt" = "$want" ] || bad "expected $want pieces in step 6, found $nt"
say "  encoder $ENCODER: $nv/$nt pieces solved here, cake_lpr s VERIFIED UNSAT"

NC=0
if [ -n "${CERTS:-}" ]; then
  say "== 7. published certificates in $CERTS (set $CERT_SET)"
  [ -d "$CERTS" ] || bad "CERTS folder $CERTS does not exist"
  SRCC=$WORK/shippedA; [ "$CERT_SET" = B ] && SRCC=$WORK/shippedB
  while read -r h f; do
    base=${f%.cnf}; lr=""
    for cand in "$CERTS/$base.trim.lrat" "$CERTS/$base.trim.lrat.zst"; do [ -f "$cand" ] && lr=$cand; done
    if [ -z "$lr" ]; then bad "no certificate for $base in $CERTS"; continue; fi
    if [ "${lr%.zst}" != "$lr" ]; then zstd -q -d -c "$lr" > "$WORK/cert.lrat" || bad "cannot decompress $lr"; lr=$WORK/cert.lrat; fi
    for heap in 8000 24000 32000; do
      nice -n 10 "$CAKE_LPR" --CML_HEAP_SIZE=$heap --CML_STACK_SIZE=4000 "$SRCC/$f" "$lr" > "$WORK/cert.cake" 2>&1
      grep -q "heap space exhausted" "$WORK/cert.cake" || break
    done
    if grep -qx 's VERIFIED UNSAT' "$WORK/cert.cake"; then NC=$((NC+1)); else bad "certificate rejected: $base"; fi
    rm -f "$WORK/cert.lrat"
  done < "$HERE/expected/encoder$CERT_SET-cnf.sha256"
  [ "$NC" = 23 ] || bad "only $NC of 23 certificates of set $CERT_SET verified"
  say "  $NC/23 published certificates (set $CERT_SET): cake_lpr s VERIFIED UNSAT"
fi

say "== coverage: encoder $ENCODER pieces checked by cake_lpr in this run: $nv of 23; published certificates: $NC of 23"
if [ $FAIL = 0 ]; then
  if [ $A_DONE = 1 ]; then say "REPRODUCTION OK"; else say "REPRODUCTION OK (encoder A regeneration skipped: python-sat not available)"; fi
else
  say "REPRODUCTION FAILED (see the FAIL lines above; work folder $WORK)"; exit 1
fi
