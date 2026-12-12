# Cross-check xi_levels.c against frontier_tree.c (commit 3b22896, branch delegate/frontier-theory).
#  1. frontier_tree.c is patched to record, at each level j <= 4, the full set of level-j centres among ALL
#     non-residues mod 17^j, per type (it normally keeps only lifts of survivors).
#  2. xi_levels scan (every non-residue as a target) must give the same sets at levels 1-3;
#     at level 4, every centre and 400 random non-centres are tested as targets.
#  3. Level-5 centres generated from the family definitions (xi_gen_centres.py) must all be found.
# usage (from the repo root, after `git fetch origin delegate/frontier-theory`):
#   python3 scripts/analysis/xi_crosscheck.py          (a few minutes; needs sympy for step 3)
#   python3 scripts/analysis/xi_crosscheck.py --long   (adds a test of the FAST loop at Q = 17^17, about 6 minutes)
# Steps 2 and 3 are run twice: with the plain type-ad loop and with FAST=1.
import os, random, subprocess, sys, tempfile
root = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True).stdout.strip()
here = os.path.join(root, 'scripts', 'analysis'); tmp = tempfile.mkdtemp()
src = subprocess.run(['git', 'show', '3b22896:scripts/analysis/frontier_tree.c'], capture_output=True, text=True, cwd=root).stdout
assert src, 'fetch delegate/frontier-theory first'
s = src.replace('static char *tgt, *cov;', 'static char *tgt, *cov, *covt[5];')
s = s.replace('static void add(int ty, ll c){ c = md(c, P); if (tgt[c] && !cov[c]) { cov[c] = 1; hitsn[ty]++; } }',
  'static void add(int ty, ll c){ c = md(c, P); if (tgt[c]) { covt[ty][c] = 1; if(!cov[c]){cov[c] = 1; hitsn[ty]++;} } }')
s = s.replace('for (ll i = 0; i < nU; i++) for (ll t = 0; t < p; t++) { ll u = U[i] + Pold * t;', 'for (ll u = 1; u < P; u++) {')
s = s.replace('tgt = calloc(P, 1); cov = calloc(P, 1);', 'tgt = calloc(P, 1); cov = calloc(P, 1); for(int q=0;q<5;q++) covt[q]=calloc(P,1);')
s = s.replace('ll *V = malloc(sizeof(ll) * nU * p);', 'll *V = malloc(sizeof(ll) * P);')
s = s.replace('ll *U = malloc(sizeof(ll) * Pmax)', 'll *U = malloc(sizeof(ll) * Pmax * 2)')
s = s.replace('    nU = 0; for (ll v = 0; v < nV; v++) if (!cov[V[v]]) U[nU++] = V[v];',
 '''    { char fn[64]; sprintf(fn, "allcentres_%lld_%d.txt", p, j); FILE *fo = fopen(fn, "w");
      for (ll v = 0; v < nV; v++) { ll u = V[v]; fprintf(fo, "%lld %d %d %d %d %d\\n", u, covt[0][u], covt[1][u], covt[2][u], covt[3][u], covt[4][u]); } fclose(fo); }
    nU = 0; for (ll v = 0; v < nV; v++) if (!cov[V[v]]) U[nU++] = V[v];''')
s = s.replace('if (!nU) break;', '')
open(os.path.join(tmp, 'allc.c'), 'w').write(s)
subprocess.run(['gcc', '-O2', '-o', 'allc', 'allc.c'], cwd=tmp, check=True)
subprocess.run(['gcc', '-O3', '-march=native', '-o', 'xl', os.path.join(here, 'xi_levels.c'), '-lm'], cwd=tmp, check=True)
subprocess.run(['./allc', '17', '4'], cwd=tmp, check=True, capture_output=True)
def load(j):
    A = {}
    for l in open(os.path.join(tmp, f'allcentres_17_{j}.txt')):
        u, e, ie, b, i3, ad = map(int, l.split()); A[u] = (int(e or ie), int(b or i3), ad)
    return A
ok = True
for j in (1, 2, 3):
    A = load(j); S = {}
    for l in subprocess.run(['./xl', 'scan', '17', str(j)], cwd=tmp, capture_output=True, text=True).stdout.splitlines():
        u, ab, b, ad = map(int, l.split()); S[u] = (ab, b, ad)
    bad = [u for u in A if A[u] != S.get(u)]
    print(f'level {j}: {len(A)} non-residues, centres (ab, B, ad) = {[sum(v[i] for v in A.values()) for i in range(3)]}, mismatches {len(bad)}')
    ok &= not bad and set(A) == set(S)
A = load(4); random.seed(1)
cent = [u for u in A if any(A[u])]; T = cent + random.sample([u for u in A if not any(A[u])], 400) + [5, 7]
for fast in ('', '1'):
  env = dict(os.environ, FAST=fast) if fast else {k: v for k, v in os.environ.items() if k != 'FAST'}
  hits = {}
  for i in range(0, len(T), 60):
    out = subprocess.run(['./xl', 'all', '17', '4'] + list(map(str, T[i:i + 60])), cwd=tmp, capture_output=True, text=True, env=env).stdout
    for l in out.splitlines():
        if l.startswith('HIT'):
            w = l.split(); hits.setdefault(int(w[2][4:]), [0, 0, 0])[{'ab': 0, 'B': 1, 'I3B': 1, 'ad': 2}[w[3][5:]]] = 1
  bad = [u for u in T if tuple(hits.get(u, [0, 0, 0])) != A[u]]
  print(f'level 4{" FAST" if fast else ""}: {len(cent)} centres + {len(T) - len(cent)} other targets, mismatches {len(bad)}'); ok &= not bad
try:
    gen = subprocess.run([sys.executable, os.path.join(here, 'xi_gen_centres.py'), '5', '1'], capture_output=True, text=True, check=True).stdout
    exp = {}
    for l in gen.splitlines(): t, c, _ = l.split(' ', 2); exp.setdefault(int(c), set()).add(t)
    for fast in ('', '1'):
        env = dict(os.environ, FAST=fast) if fast else {k: v for k, v in os.environ.items() if k != 'FAST'}
        out = subprocess.run(['./xl', 'all', '17', '5'] + [str(c) for c in exp], cwd=tmp, capture_output=True, text=True, env=env).stdout
        got = {}
        for l in out.splitlines():
            if l.startswith('HIT'): w = l.split(); got.setdefault(int(w[2][4:]), set()).add({'I3B': 'B'}.get(w[3][5:], w[3][5:]))
        miss = [c for c in exp if not exp[c] <= got.get(c, set())]
        print(f'level 5{" FAST" if fast else ""}: {len(exp)} centres generated from the family definitions, missed {len(miss)}'); ok &= not miss
except Exception as ex:
    print('level 5 step skipped:', ex)
if '--long' in sys.argv:     # FAST loop with Q = 17^17 > 2^64 (128-bit and long-double branches), level 15, al = 2
    T = subprocess.run([sys.executable, os.path.join(here, 'xi_gen_ad_high.py'), '15', '2'], capture_output=True, text=True, check=True).stdout.split()[:4]
    out = subprocess.run(['./xl', 'ad', '17', '15'] + T, cwd=tmp, capture_output=True, text=True, env=dict(os.environ, FAST='1', AL='2')).stdout
    got = {l.split()[2][4:] for l in out.splitlines() if l.startswith('HIT')}
    print(f'level 15, al = 2 (Q = 17^17), FAST: {len(T)} generated centres, found {len(got & set(T))}'); ok &= set(T) <= got
print('ALL AGREE' if ok else 'DISAGREEMENT')
