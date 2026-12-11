#!/usr/bin/env bash
# Regenerate the three data files in ErdosStraus/ from scratch, then rebuild.
# Needs python3 with sympy (pip install sympy). The polynomial search takes a few minutes.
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

# 3. Verified range: 239 chunks of 500 blocks of 840, i.e. n < 100,380,000.
python3 gen_certs.py 239 ../ErdosStraus/Certificates.lean $FILES

# 4. Lean module format (required by Palomar) for the freshly generated files.
python3 modulize.py

# 5. Coverage figures quoted in the README.
python3 coverage.py "$DATA"

cd .. && lake build
