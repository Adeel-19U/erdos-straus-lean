#!/usr/bin/env bash
# Regenerate every generated Lean file in ErdosStraus/ from scratch, then rebuild.
#
#   scripts/regenerate.sh              all stages, then `lake build`
#   scripts/regenerate.sh tree certs   only the named stages (in the order below)
#   NOBUILD=1 scripts/regenerate.sh    skip the final `lake build`
#   CACHE7=file scripts/regenerate.sh  reuse (or save) the search results mod 892,371,480
#
# Needs Python 3.13 with the pinned versions in requirements.txt (pip install -r requirements.txt).
# All stages from an empty data directory take about 20 minutes on 2 cores (December 2026), most
# of it the search mod 892,371,480. scripts/check_reproducible.sh runs this in a clean checkout
# and compares the result with the committed files.
#
# Nothing here is trusted: Lean re-checks every witness, family and certificate. The stages:
#
#   mordell   gen_mordell.py               -> Mordell.lean       a witness per class mod 840
#   families  families.py                  -> data/f<q>.json     polynomial families mod 840·q
#   sub       gen_sub.py                   -> Subclasses.lean    subclasses mod 840·q, q ≤ 43
#   iw        families.py, gen_iw.py       -> IonascuWilson.lean the theorems mod 1320 and 9240
#   tree      gen_tree.py, sync_statement.py -> Big/, Salez4/ … Salez7/ and their top files,
#                                             and the listed classes in the three statement files
#   certs     gen_certs.py                 -> Certificates.lean, Range/   every n < 100,380,000
#   modules   modulize.py                  -> module headers (required by Palomar); always runs
#   coverage  coverage.py                  -> the coverage figure quoted in the README
set -euo pipefail
cd "$(dirname "$0")"
DATA=${DATA:-data}
QS="11 13 17 19 23 29 31 37 41 43"
FILES=$(for q in $QS; do printf '%s/f%s.json ' "$DATA" "$q"; done)
mkdir -p "$DATA"

stage_mordell() {
  python3 gen_mordell.py ../ErdosStraus/Mordell.lean
}

stage_families() {
  for q in $QS; do
    [ -f "$DATA/f$q.json" ] || python3 families.py "$q" "$DATA/f$q.json" 600 600
  done
}

stage_sub() {
  python3 gen_sub.py ../ErdosStraus/Subclasses.lean $FILES
}

stage_iw() {
  # Polynomial families for 601 and 1129 mod 1320, then the Lean file.
  [ -f "$DATA/f1320.json" ] || python3 -c "
import sys, json
sys.argv = ['families.py', '11', '/dev/null', '1200', '1200']
g = {}; exec(open('families.py').read().split('if __name__')[0], g); g['M'] = 1320
json.dump([g['find'](r) for r in (601, 1129)], open('$DATA/f1320.json', 'w'))"
  python3 gen_iw.py ../ErdosStraus/IonascuWilson.lean "$DATA/f1320.json"
}

stage_tree() {
  # Refine Mordell's six classes one prime at a time, then split the classes left at the last
  # level by one more factor where every piece is settled; what remains are the listed
  # classes, which sync_statement.py copies into the theorem statements.
  PRIMES=11,13,23 SPLITS=2,3,6,17 PFX=big DIR=Big DOC="$(cat doc_big.txt)" python3 gen_tree.py
  PRIMES=11,13 SPLITS=2,3 PFX=salez4 DIR=Salez4 DOC="$(cat doc_salez4.txt)" python3 gen_tree.py
  PRIMES=11,13,17 SPLITS=2,3,19 PFX=salez5 DIR=Salez5 DOC="$(cat doc_salez5.txt)" python3 gen_tree.py
  PRIMES=11,13,17,19 SPLITS=2,3,6 PFX=salez6 DIR=Salez6 DOC="$(cat doc_salez6.txt)" python3 gen_tree.py
  CACHE=${CACHE7:-} PRIMES=11,13,17,19,23 SPLITS=2,3,6 ECH=400 PER=4 PFX=salez7 DIR=Salez7 DOC="$(cat doc_salez7.txt)" python3 gen_tree.py
  M=2762760 PFX=big DIR=Big SQ=1980 python3 sync_statement.py
  M=120120 PFX=salez4 DIR=Salez4 SQ=180 python3 sync_statement.py
  M=2042040 PFX=salez5 DIR=Salez5 SQ=1440 python3 sync_statement.py
  M=38798760 PFX=salez6 DIR=Salez6 SQ=12960 python3 sync_statement.py
  M=892371480 PFX=salez7 DIR=Salez7 SQ=142560 python3 sync_statement.py
}

stage_certs() {
  # 239 chunks of 500 blocks of 840, i.e. n < 100,380,000.
  python3 gen_certs.py 239 ../ErdosStraus/Certificates.lean $FILES
}

stage_modules() {
  python3 modulize.py
}

stage_coverage() {
  python3 coverage.py "$DATA"
}

ALL="mordell families sub iw tree certs modules coverage"
WANT=${*:-$ALL}
for s in $WANT; do
  case " $ALL " in *" $s "*) ;; *) echo "unknown stage: $s (stages: $ALL)" >&2; exit 2 ;; esac
done
wanted() { case " $WANT " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }
for s in $ALL; do
  if wanted "$s" || [ "$s" = modules ]; then echo "== $s"; "stage_$s"; fi
done

cd ..
[ -n "${NOBUILD:-}" ] || lake build
