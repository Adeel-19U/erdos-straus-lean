import ErdosStraus.RangeCert7
import ErdosStraus.RangeCert1e9
-- Certified-range headline theorems (Briefs 128, 139), named in README.md. Heavy (`decide +kernel` chunks), so they
-- are kept out of RootAudit.lean and the `build` job. Checked by scripts/audit_range.sh (after
-- `lake build ErdosStrausRange`); kept complete by scripts/audit_coverage.py.
#print axioms ES_lt_1e7
#print axioms erdos_242_lt_1e7
#print axioms ES_lt_1e9
#print axioms erdos_242_lt_1e9
