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

# 2c. Modulo 2,762,760 = 840·11·13·23: the tree cover (gen_tree.py), then the split classes.
PRIMES=11,13,23 PFX=big DIR=Big DOC="$(cat doc_big.txt)" python3 gen_tree.py
# Listed classes whose pieces mod Q·2,762,760 are all covered (found by split_search.py), then
# the final list in the statements.
python3 split_build.py 2 90721,175081,323569,451081,811441,813409,1173649,1238449,1412041,1532161,1598689,1663489,1811209,1892521,2010241,2088529,2252881,2493121,2752369 "$DATA/split2.json"
python3 split_build.py 3 77281,169009,233521,317521,658561,688921,798001,871081,991201,1158361,1160161,1278481,1520521,1554841,1640641,1675969,1711921,1758961,1879081,1979881,2001001,2035321,2119321,2460361,2490721,2601601,2721721 "$DATA/split3.json"
python3 split_build.py 6 103321,248161,605641,786361,964441,1179721,1359121,1432201,1682041,1969081,2184361,2220241,2363761,2471401,2614921 "$DATA/split6.json"
python3 split_build.py 17 510721,2081689 "$DATA/split17.json"
python3 gen_split.py "$DATA/split2.json" "$DATA/split3.json" "$DATA/split6.json" "$DATA/split17.json"
python3 ../scripts/sync_big_statement.py

# 2d. Salez's sieve moduli 120,120 and 2,042,040: tree covers, split classes, final lists.
PRIMES=11,13 PFX=salez4 DIR=Salez4 DOC="$(cat doc_salez4.txt)" python3 gen_tree.py
PRIMES=11,13,17 PFX=salez5 DIR=Salez5 DOC="$(cat doc_salez5.txt)" python3 gen_tree.py
M0=120120 python3 split_build.py 2 90721 "$DATA/split_s4_2.json"
M0=120120 python3 split_build.py 3 77281,79081 "$DATA/split_s4_3.json"
M0=2042040 python3 split_build.py 2 90721,330961,571201,691321,1073521,1171801,1412041,1532161,1892521 "$DATA/split_s5_2.json"
M0=2042040 python3 split_build.py 3 557761,798001,799801,918121,1040041,1518721,1999201 "$DATA/split_s5_3.json"
M0=2042040 python3 split_build.py 19 621121,1204561 "$DATA/split_s5_19.json"
NAME=Salez4Split SPFX=salez4Split python3 gen_split.py "$DATA/split_s4_2.json" "$DATA/split_s4_3.json"
NAME=Salez5Split SPFX=salez5Split python3 gen_split.py "$DATA/split_s5_2.json" "$DATA/split_s5_3.json" "$DATA/split_s5_19.json"
M=120120 PFX=salez4 DIR=Salez4 SPFX=salez4Split NAME=Salez4Split SQ=180 python3 ../scripts/sync_big_statement.py
M=2042040 PFX=salez5 DIR=Salez5 SPFX=salez5Split NAME=Salez5Split SQ=1440 python3 ../scripts/sync_big_statement.py
# Salez's G6 = 38,798,760: tree cover; the listed classes from big_pipeline.py feed split_fast.py.
python3 big_pipeline.py 38798760 "$DATA/pipe_38798760.json"
python3 -c "import json; json.dump(json.load(open('$DATA/pipe_38798760.json'))['extra'], open('$DATA/list_38798760.json', 'w'))"
PRIMES=11,13,17,19 PFX=salez6 DIR=Salez6 DOC="$(cat doc_salez6.txt)" python3 gen_tree.py
python3 split_fast.py 38798760 2 "$DATA/list_38798760.json" "$DATA/split_s6_2.json"
python3 split_fast.py 38798760 3 "$DATA/list_38798760.json" "$DATA/split_s6_3.json"
python3 -c "
import json
L = json.load(open('$DATA/list_38798760.json'))
a = set(json.load(open('$DATA/split_s6_2.json'))['classes']); b = set(json.load(open('$DATA/split_s6_3.json'))['classes'])
json.dump(sorted(b - a), open('$DATA/only3.json', 'w')); json.dump([r for r in L if r not in a | b], open('$DATA/rem_38798760.json', 'w'))"
python3 split_fast.py 38798760 3 "$DATA/only3.json" "$DATA/split_s6_3b.json"
python3 split_fast.py 38798760 6 "$DATA/rem_38798760.json" "$DATA/split_s6_6.json"
NAME=Salez6Split SPFX=salez6Split python3 gen_split.py "$DATA/split_s6_2.json" "$DATA/split_s6_3b.json" "$DATA/split_s6_6.json"
M=38798760 PFX=salez6 DIR=Salez6 SPFX=salez6Split NAME=Salez6Split SQ=12960 python3 ../scripts/sync_big_statement.py

# 3. Verified range: 239 chunks of 500 blocks of 840, i.e. n < 100,380,000.
python3 gen_certs.py 239 ../ErdosStraus/Certificates.lean $FILES

# 4. Lean module format (required by Palomar) for the freshly generated files.
python3 modulize.py

# 5. Coverage figures quoted in the README.
python3 coverage.py "$DATA"

cd ..
[ -n "${NOBUILD:-}" ] || lake build
