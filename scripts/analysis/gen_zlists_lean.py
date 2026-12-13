"""Brief 58: generate optimality/Xi5/ZListsData<i>.lean from notes/zlists-data/zlists.txt (research-notes).
usage: python3 gen_zlists_lean.py <zlists.txt> <defname> <tau_from> <tau_to> <out.lean>
e.g. zTab1 1 30, zTab2 31 60, zTab3 61 76, zTab4 77 89, zTab5 90 100. A guide only: Lean checks every row."""
import sys
rows={}
for line in open(sys.argv[1]):
    p=[s.strip() for s in line.split('|')]
    t=int(p[0].split()[1]); Z=list(map(int,p[1].split()[1:])); E=list(map(int,p[2].split()[1:]))
    W=[]
    for w in p[3].split()[1:]:
        z,v=w.split(':'); mu,k,a,b,c=map(int,v.split(',')); W.append((mu,k,a,b,c,int(z)))
    assert [w[5] for w in W]==Z
    rows[t]=(Z,E,W)
def factor(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def cert(z):
    f=factor(z)
    if len(f)==1:
        p=list(f)[0]; assert f[p]<=16; return (z,p,0)
    p=min(f); x=p**f[p]; return (z,x,z//x)
def lst(x): return '['+', '.join(map(str,x))+']'
def chunk(name, taus, out):
    L=[f"import Xi5.ZLists\n\n/-! Brief 58 data: τ = {taus[0]}..{taus[-1]} (from notes/zlists-data/zlists.txt, Brief 46). Checked by `decide +kernel`. -/\n\nnamespace Xi5\n\n"]
    L.append(f"/-- Rows τ = {taus[0]}..{taus[-1]}: (τ, Z-list, exceptional primes, one solution (μ, k, a, b, c, Z) per Z). -/\ndef {name} : List Entry := [\n")
    ents=[]
    for t in taus:
        Z,E,W=rows[t]
        ws=', '.join('('+','.join(map(str,w))+')' for w in W)
        cs=', '.join('('+','.join(map(str,cert(z)))+')' for z in Z)
        ents.append(f"  ({t}, {lst(Z)},\n    {lst(E)},\n    [{ws}],\n    [{cs}])")
    L.append(',\n'.join(ents)+"]\n\n")
    L.append(f"theorem {name}_ok : {name}.all entryOK = true := by decide +kernel\n\nend Xi5\n")
    open(out,'w').write(''.join(L))
if __name__=='__main__':
    name=sys.argv[2]; a=int(sys.argv[3]); b=int(sys.argv[4]); out=sys.argv[5]
    chunk(name,list(range(a,b+1)),out)
