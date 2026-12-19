#!/usr/bin/env bash
# Reproduce the machine checks of the paper: build every proof and the checker, audit the axioms,
# and rerun the 58-protocol corpus against its expected verdicts. Runs in the container
# (/artifact) or on a host with elan and python3, from a checkout (artifact/reproduce.sh).
# The registry and literature screens (examples/screen/) query live services and are not rerun.
# Exit status is non-zero if any step fails.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [ -d "$HERE/lean" ]; then ROOT="$HERE"; else ROOT="$(cd "$HERE/.." && pwd)"; fi
LEAN="$ROOT/lean"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$HOME/.elan/bin:$PATH"

T0=$SECONDS
STEP=""
begin() { STEP="$1"; STEP_T=$SECONDS; printf '\n==== [%s] ====\n' "$1"; }
end()   { printf -- '---- [%s] OK (%ds)\n' "$STEP" $((SECONDS - STEP_T)); }
trap 'rc=$?; [ $rc -ne 0 ] && printf "\n!!!! FAILED in step: %s (exit %d)\n" "$STEP" "$rc" >&2' EXIT

begin "1/3 lake build (all proofs + adaptcert-check)"
(cd "$LEAN" && lake build)
[ -x "$LEAN/.lake/build/bin/adaptcert-check" ] || { echo "adaptcert-check binary missing"; exit 1; }
end

begin "2/3 axiom audit (every constant of every module, then AxiomAudit.lean)"
"$LEAN/scripts/check_axioms.sh"
end

begin "3/3 protocol corpus (examples/run_eval.sh -> examples/results.md)"
"$ROOT/examples/run_eval.sh"
end

echo
echo "All steps passed in $((SECONDS - T0))s."
