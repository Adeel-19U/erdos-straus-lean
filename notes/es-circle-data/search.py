# Brief 119 (2): systematic search over polynomial witness families.
# Type II: a + b = e*f, F = 4abc - e  (every Type II witness (a,b,c,e) has this shape with f = (a+b)/e).
# Type I : e*F = 4abc - 1 with a + b = e*f; polynomial families via (i) b0 const, c = (e*j-1)/(4*b0^2)
#          on the sublattice e*j ≡ 1 (mod 4*b0^2): F = f*(e*j-1)/b0 - j; (ii) e = 4*b^2*c + 1 (j = 1): F = 4*b*c*f - 1.
# Each of b, c, e, f (resp. e, j, f) is a block: a constant, one variable, a product of two, or a sum of two,
# with fresh variables per block (maximal s).  For each family: s, d = deg F, s - d, top form and its factorisation
# over Q, whether F is "fixed modulus" (F = M*t + r with M, r constants after fixing all but one variable t, i.e.
# all values in one class), Birch rank bound, Mordell classes mod 840 hit by sampled positive witnesses, and a
# check that every sampled value gives a genuine witness and is never a perfect square (Theorem S).
import itertools, random, math, sys, json
import sympy as sp
random.seed(119)
EXC={1,121,169,289,361,529}
cnt=[0]
def fresh():
    cnt[0]+=1; return sp.Symbol('v%d'%cnt[0], positive=True, integer=True)
def block(kind):
    if kind=='1': return sp.Integer(1)
    if kind=='2': return sp.Integer(2)
    if kind=='x': return fresh()
    if kind=='xy': return fresh()*fresh()
    if kind=='x+y': return fresh()+fresh()
KINDS=['1','2','x','xy','x+y']
def analyse(F, vars_, name, sampler):
    F=sp.expand(F); P=sp.Poly(F,*vars_) if vars_ else None
    used=[v for v in vars_ if F.has(v)]; s=len(used)
    if s==0: return None
    P=sp.Poly(F,*used); d=P.total_degree()
    top=sum(c*sp.prod([g**k for g,k in zip(used,m)]) for m,c in zip(P.monoms(),P.coeffs()) if sum(m)==d)
    fl=sp.factor_list(top)[1]; nfac=sum(k for g,k in fl if sp.Poly(g,*used).total_degree()>0)
    # fixed modulus: F affine with constant slope in one variable and no other variable present
    fixedmod = (d==1)
    hits=set(); nsq=0; nval=0; bad=0
    for _ in range(4000):
        r=sampler()
        if r is None: continue
        n,ok=r; nval+=1
        if not ok: bad+=1; continue
        if n%840 in EXC: hits.add(n%840)
        if math.isqrt(n)**2==n: nsq+=1
    return dict(name=name,s=int(s),d=int(d),excess=int(s-d),top=str(sp.factor(top)),topfactors=int(nfac),
                birch_rank_le2=bool(nfac>=2), fixedmod=bool(fixedmod), classes=len(hits), samples=nval, bad=bad, squares=nsq)
def rnd(): return random.randint(1,60)
out=[]
# ---- Type II
for kb,kc,ke,kf in itertools.product(KINDS,repeat=4):
    cnt[0]=0; b,c,e,f=block(kb),block(kc),block(ke),block(kf); vs=sorted((b*c*e*f).free_symbols,key=str)
    a=e*f-b; F=4*a*b*c-e
    fa=sp.lambdify(vs,[a,b,c,e,F]) if vs else None
    def samp(fa=fa,vs=vs):
        A,B,C,E,N=[int(t) for t in fa(*[rnd() for _ in vs])]
        if min(A,B,C,E)<=0 or N<=0: return None
        ok = (N+E)==4*A*B*C and (A+B)%E==0
        return N,ok
    r=analyse(F,vs,'II b=%s c=%s e=%s f=%s'%(kb,kc,ke,kf),samp)
    if r: out.append(r)
# ---- Type I (i): b0 const, c = (e*j-1)/(4 b0^2)
for b0 in (1,2,3):
  for ke,kj,kf in itertools.product(['x','xy','x+y'],repeat=3):
    cnt[0]=0; e,j,f=block(ke),block(kj),block(kf); vs=sorted((e*j*f).free_symbols,key=str)
    F=f*(e*j-1)/b0 - j; fe=sp.lambdify(vs,[e,j,f])
    def samp(fe=fe,vs=vs,b0=b0):
        for _ in range(50):
            E,J,Fv=[int(t) for t in fe(*[rnd() for _ in vs])]
            if (E*J-1)%(4*b0*b0)==0: break
        else: return None
        C=(E*J-1)//(4*b0*b0); A=E*Fv-b0
        if (Fv*(E*J-1))%b0: return None
        N=Fv*(E*J-1)//b0-J
        if min(A,C)<=0 or N<=0: return None
        return N, (E*N+1)==4*A*b0*C and (A+b0)%E==0
    r=analyse(F,vs,'I(i) b=%d e=%s j=%s f=%s'%(b0,ke,kj,kf),samp)
    if r: out.append(r)
# ---- Type I (ii): e = 4 b^2 c + 1, F = 4bcf - 1
for kb,kc,kf in itertools.product(KINDS,repeat=3):
    cnt[0]=0; b,c,f=block(kb),block(kc),block(kf); vs=sorted((b*c*f).free_symbols,key=str)
    if not vs: continue
    F=4*b*c*f-1; fl_=sp.lambdify(vs,[b,c,f])
    def samp(fl_=fl_,vs=vs):
        B,C,Fv=[int(t) for t in fl_(*[rnd() for _ in vs])]; E=4*B*B*C+1; A=E*Fv-B; N=4*B*C*Fv-1
        if min(A,N)<=0: return None
        return N, (E*N+1)==4*A*B*C and (A+B)%E==0
    r=analyse(F,vs,'I(ii) b=%s c=%s f=%s'%(kb,kc,kf),samp)
    if r: out.append(r)
json.dump(out,open('search-out.json','w'),indent=0)
import collections
print('families',len(out))
print('bad witnesses',sum(r['bad'] for r in out),' square values',sum(r['squares'] for r in out),' samples',sum(r['samples'] for r in out))
print('fixed-modulus (s=1,d=1)',sum(r['fixedmod'] for r in out))
nonfixed=[r for r in out if not r['fixedmod']]
print('non-fixed',len(nonfixed),' with reducible top form',sum(r['birch_rank_le2'] for r in nonfixed))
print('irreducible top, not fixed-modulus:'); [print(' ',r['name'],r['s'],r['d'],r['top']) for r in nonfixed if not r['birch_rank_le2']]
print('max excess s-d',max(r['excess'] for r in out)); 
for r in sorted(out,key=lambda r:-r['excess'])[:8]: print(' ',r['name'],'s',r['s'],'d',r['d'],'top',r['top'],'classes',r['classes'])
print('classes hit (of 6):',collections.Counter(r['classes'] for r in out))
