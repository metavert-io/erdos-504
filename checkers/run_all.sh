#!/bin/sh
# Run the self-test and every checker of STOPS.md. Standard library Python 3.8 or later; no solver needed.
# Usage, from the repository root: sh checkers/run_all.sh
# Exit status 0 only if every checker passed.
set -u
cd "$(dirname "$0")/.." || exit 2
PY=${PYTHON:-python3}
fail=0
run() {
  echo "== $*"
  "$PY" -I "$@" || fail=1
  echo
}
run checkers/selftest.py
run checkers/check_clean_domino_m4.py witnesses/clean-domino-m4.json
run checkers/check_forced_dirty.py witnesses/clean-domino-m27.json
run checkers/check_forced_dirty.py witnesses/half-domino-m30.json
run checkers/check_blank_support_m6.py witnesses/blank-support-m6.json
run checkers/check_lift_m4.py witnesses/lift-m4.json
run checkers/check_averaging.py witnesses/averaging-m5-m8.json
if [ "$fail" -eq 0 ]; then
  echo "ALL CHECKERS PASSED"
else
  echo "SOME CHECKERS FAILED"
fi
exit "$fail"
