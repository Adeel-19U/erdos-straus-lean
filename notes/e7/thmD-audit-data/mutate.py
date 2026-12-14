# Mutation test of dchk: corrupted versions of the 4,583,103,525 certificate must all be rejected.
import random, subprocess
src=open('certs/D_4583103525.txt').read().splitlines()
T=[i for i,l in enumerate(src) if l.startswith('T ')]
C=[i for i,l in enumerate(src) if l.startswith('C ')]
rnd=random.Random(7)
def run(lines,name):
    open('mut/'+name,'w').write('\n'.join(lines)+'\n')
    r=subprocess.run(['./chk/target/release/dchk','mut/'+name],capture_output=True,text=True).stdout
    return 'VERIFIED' in r
res=[]
L=list(src); L.pop(rnd.choice(T)); res.append(('delete a leaf',run(L,'m1')))
L=list(src); i=rnd.choice(T); t=L[i].split(); j=rnd.randrange(4,len(t)); c,f=t[j].split(':'); t[j]=c+':'+('2' if f=='1' else '1'); L[i]=' '.join(t); res.append(('flip a fibre in a path',run(L,'m2')))
L=list(src); L.pop(rnd.choice(C)); res.append(('drop a class line',run(L,'m3')))
L=list(src); L[0]=L[0].replace('5 2','5 3'); res.append(('header 5^2 -> 5^3',run(L,'m4')))
L=list(src); L[0]=L[0].replace('19 1','19 1 23 1'); res.append(('header: add 23',run(L,'m5')))
acc=0
for r in range(40):
    L=list(src); i=rnd.choice(T); t=L[i].split(); t[1]=str(rnd.choice([0,65536,int(t[1])//2, min(65536,int(t[1])*3//2)])); L[i]=' '.join(t)
    acc+=run(L,'m6')
res.append(('40 random theta changes (accepted count)',acc))
L=list(src); L.insert(T[3],src[T[3]]); res.append(('duplicate a leaf',run(L,'m7')))
for r in res: print(r)
