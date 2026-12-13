# Which 9-edge graphs on the 2-subsets of {1..5} realise BFF II (25) and are forests?
from itertools import combinations, product
L=[(1,a) for a in (2,3,4,5)]
def edges_missing(d):  # left {1,a} -- right pair, union = {1..5}\{d}
    rest=[i for i in (2,3,4,5) if i!=d]
    return [((1,a),tuple(sorted(set(rest)-{a}))) for a in rest]
def is_forest(E):
    par={}
    def f(x):
        while par.get(x,x)!=x: x=par[x]
        return x
    for u,v in E:
        a,b=f(u),f(v)
        if a==b: return False
        par[a]=b
    return True
sols=[]
for c3 in combinations(edges_missing(3),2):
    for c2 in combinations(edges_missing(2),1):
        E=edges_missing(5)+edges_missing(4)+list(c3)+list(c2)
        if is_forest(E): sols.append(E)
print(len(sols),"forests"); 
for E in sols: print(sorted(E))
