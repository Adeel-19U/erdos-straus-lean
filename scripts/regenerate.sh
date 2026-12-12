#!/usr/bin/env bash
# Regenerate every generated Lean file in ErdosStraus/ from scratch, then rebuild.
# Needs Python 3.13 with the pinned versions in requirements.txt (pip install -r requirements.txt).
# From an empty data directory it takes about five minutes (measured on 2 cores, December 2026);
# NOBUILD=1 skips the final `lake build`.
# scripts/check_reproducible.sh runs this in a clean checkout and compares the result.
# Nothing here is trusted: Lean re-checks every witness, family and certificate.
set -euo pipefail
cd "$(dirname "$0")"
DATA=${DATA:-data}
QS="11 13 17 19 23 29 31 37 41 43"
mkdir -p "$DATA"

# 1. One congruence witness per class mod 840 (Mordell's theorem).
python3 gen_mordell.py ../ErdosStraus/Mordell.lean

# 2. Polynomial families for subclasses mod 840q that have no congruence witness.
for q in $QS; do
  [ -f "$DATA/f$q.json" ] || python3 families.py "$q" "$DATA/f$q.json" 600 600
done
FILES=$(for q in $QS; do printf '%s/f%s.json ' "$DATA" "$q"; done)
python3 gen_sub.py ../ErdosStraus/Subclasses.lean $FILES

# 2b. Ionascu-Wilson mod 1320: polynomial families for 601 and 1129, then the Lean file.
[ -f "$DATA/f1320.json" ] || python3 -c "
import sys, json
sys.argv = ['families.py', '11', '/dev/null', '1200', '1200']
g = {}; exec(open('families.py').read().split('if __name__')[0], g); g['M'] = 1320
json.dump([g['find'](r) for r in (601, 1129)], open('$DATA/f1320.json', 'w'))"
python3 gen_iw.py ../ErdosStraus/IonascuWilson.lean "$DATA/f1320.json"

# 2c. Tree certificates for Ionascu and Wilson's modulus 2,762,760 and Salez's G4 to G7:
#     refine Mordell's six classes one prime at a time, then split the classes left at the last
#     level by an extra factor where every piece is settled; the rest are the listed classes.
#     sync_statement.py copies each list of listed classes into the theorem statements.
PRIMES=11,13,23 SPLITS=2,3,6,17 PFX=big DIR=Big DOC="$(cat doc_big.txt)" python3 gen_tree.py
PRIMES=11,13 SPLITS=2,3 PFX=salez4 DIR=Salez4 DOC="$(cat doc_salez4.txt)" python3 gen_tree.py
PRIMES=11,13,17 SPLITS=2,3,19 PFX=salez5 DIR=Salez5 DOC="$(cat doc_salez5.txt)" python3 gen_tree.py
PRIMES=11,13,17,19 SPLITS=2,3,6 PFX=salez6 DIR=Salez6 DOC="$(cat doc_salez6.txt)" python3 gen_tree.py
PRIMES=11,13,17,19,23 SPLITS=2,3,6 ECH=400 PER=4 PFX=salez7 DIR=Salez7 DOC="$(cat doc_salez7.txt)" python3 gen_tree.py
M=2762760 PFX=big DIR=Big SQ=1980 python3 sync_statement.py
M=120120 PFX=salez4 DIR=Salez4 SQ=180 python3 sync_statement.py
M=2042040 PFX=salez5 DIR=Salez5 SQ=1440 python3 sync_statement.py
M=38798760 PFX=salez6 DIR=Salez6 SQ=12960 python3 sync_statement.py
M=892371480 PFX=salez7 DIR=Salez7 SQ=142560 python3 sync_statement.py

# 3. Verified range: 239 chunks of 500 blocks of 840, i.e. n < 100,380,000.
python3 gen_certs.py 239 ../ErdosStraus/Certificates.lean $FILES

# 4. Lean module format (required by Palomar) for the freshly generated files.
python3 modulize.py

# 5. Coverage figures quoted in the README.
python3 coverage.py "$DATA"

cd ..
[ -n "${NOBUILD:-}" ] || lake build
