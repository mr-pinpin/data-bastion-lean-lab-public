#!/bin/sh
# Checks the 28 theorems the manuscript cites. Builds in a fresh directory,
# needs only Lake and the pinned Lean toolchain, and calls nothing else.
#   sh proofs/check.sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/manuscript-proofs.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp lean-toolchain lakefile.toml lake-manifest.json Worker.lean DomainLoss.lean Oracle.lean \
   Provenance.lean AuthorityIsolated.lean Renewal.lean Cut.lean Claims.lean "$work/"
cd "$work"
lake build Worker
lake env lean -DwarningAsError=true -o DomainLoss.olean DomainLoss.lean >/dev/null
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for module in Oracle Provenance AuthorityIsolated Renewal Cut; do
    lake env lean -DwarningAsError=true -o "$module.olean" "$module.lean" >/dev/null
done
if ! lake env lean -DwarningAsError=true Claims.lean >proofs.log 2>&1; then
    cat proofs.log >&2
    exit 1
fi
cat proofs.log
set -- AuthorityIsolated.isolated AuthorityIsolated.recovery AuthorityIsolated.withdrawn \
    Cut.checked Cut.delay Cut.holds Cut.late Cut.once Cut.possible Cut.witness \
    DomainLoss.no_reliable_verdict DomainLoss.same_report \
    Oracle.admin_separation Oracle.ceiling Oracle.clear_exactly_baseline Oracle.examples \
    Oracle.observers_insufficient Oracle.oracle_missing_or_stale Oracle.readmission \
    Oracle.suspect_veto Oracle.veto_recorded Provenance.prior_and_current \
    Renewal.fixed_expiry Renewal.frozen_witness Renewal.pair_cutoff Renewal.renewal_witness \
    Renewal.single_cutoff Worker.cached_safe_only
for theorem do
    grep -Fxq "'$theorem' does not depend on any axioms" proofs.log || {
        echo "Missing axiom-free proof for $theorem" >&2
        exit 1
    }
done
if grep -Fq ' depends on axioms:' proofs.log; then
    echo 'A cited theorem depends on an axiom' >&2
    exit 1
fi
printf 'Checked %s theorems cited in the manuscript, none depending on any axiom.\n' "$#"
