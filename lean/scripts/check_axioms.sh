#!/usr/bin/env bash
# Axiom audit: fails on `sorryAx` or any axiom besides propext, Classical.choice, Quot.sound.
# Two passes: (1) scripts/AuditAll.lean checks every constant of every package module (catches a
# `sorry` anywhere, ignores comments/strings); (2) AxiomAudit.lean prints the headline theorems.
# Run from anywhere; set LAKE to override the `lake` binary.
set -uo pipefail
cd "$(dirname "$0")/.."
LAKE="${LAKE:-lake}"

fail=0

"$LAKE" build Main >/dev/null || { echo "ERROR: building Main failed" >&2; exit 1; }
all=$("$LAKE" env lean scripts/AuditAll.lean 2>&1) || {
  echo "$all" >&2; echo "ERROR: whole-library audit failed" >&2; exit 1; }
echo "$all"

out=$("$LAKE" env lean AxiomAudit.lean 2>&1) || { echo "$out" >&2; echo "ERROR: AxiomAudit.lean failed to elaborate" >&2; exit 1; }
echo "$out"

if echo "$out" | grep -q 'sorryAx'; then
  echo "ERROR: sorryAx appears in the axiom audit" >&2
  fail=1
fi

n=$(echo "$out" | grep -c 'depends on axioms')
if [ "$n" -eq 0 ]; then
  echo "ERROR: no 'depends on axioms' lines in audit output" >&2
  fail=1
fi

# Every axiom list must be a subset of the three standard axioms.
bad=$(echo "$out" | grep 'depends on axioms' | sed -E 's/.*depends on axioms: \[(.*)\]/\1/' \
  | tr ',' '\n' | sed -E 's/^[[:space:]]+|[[:space:]]+$//g' | grep -v '^$' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [ -n "$bad" ]; then
  echo "ERROR: non-standard axioms:" >&2
  echo "$bad" >&2
  fail=1
fi

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "Axiom audit OK ($n declarations)"
