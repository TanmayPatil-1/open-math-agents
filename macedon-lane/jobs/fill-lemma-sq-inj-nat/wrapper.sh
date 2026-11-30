#!/bin/bash
# fill-lemma-sq-inj-nat.sh — compile + axiom-audit check for the Tier-1
# reusable lemma `sq_inj_nat` (FILL-LEMMA, P3 filler; GPT Utilization
# Directive Nov 29 ~21:41 ET §2 P3).
#
# FILED ONLY — staged for the queue-master via QUEUE_REPAIR_REQUESTS.md
# (idempotent key: FILL-LEMMA-T1:sq_inj_nat:b388cf9a73c75213921bd3792d26a492).
# Per compile-queue law the author did NOT run this wrapper or any direct
# lake build, and did NOT edit queue.tsv; the queue-master runs it and the
# verdict is read from LOG CONTENT only, never results.tsv's exit column.
#
# Environment: lean-env project, Mathlib v4.36.0 (Lean 4.36.0).
# Draft: contribution-lane/work-132-two-lines/lean/reusable-tier1/SqInjNat.lean
# (md5 b388cf9a73c75213921bd3792d26a492, 0 sorry; statement verbatim from
# ThreeLines.lean line 84, program's own work).
# PASS condition (log content): "FILL-LEMMA SQ-INJ-NAT COMPILE EXIT: 0" and
# "FILL-LEMMA SQ-INJ-NAT AUDIT EXIT: 0", no "error:" lines, and the
# #print axioms line for ThreeLinesL8.sq_inj_nat lists only
# propext / Classical.choice / Quot.sound (no sorryAx).
export ELAN_HOME=$HOME/workspace/lefttosolve/lean-env/elan
export PATH="$ELAN_HOME/bin:$PATH"
cd $HOME/workspace/lefttosolve/lean-env/proj || exit 99
FILE=$HOME/workspace/lefttosolve/contribution-lane/work-132-two-lines/lean/reusable-tier1/SqInjNat.lean
md5sum $FILE
sha256sum $FILE
lake env lean $FILE
rc=$?
echo "FILL-LEMMA SQ-INJ-NAT COMPILE EXIT: $rc"
if [ $rc -ne 0 ]; then exit $rc; fi
TMP=$(mktemp -d)
cp $FILE $TMP/SqInjNat_audit.lean || exit 98
printf '\n#print axioms ThreeLinesL8.sq_inj_nat\n' >> $TMP/SqInjNat_audit.lean
lake env lean $TMP/SqInjNat_audit.lean
rc=$?
echo "FILL-LEMMA SQ-INJ-NAT AUDIT EXIT: $rc"
rm -rf $TMP
exit $rc
