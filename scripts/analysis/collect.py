# collect parameters of all level-j centres of types B and ad (p=17) from xi_levels
import subprocess, sys, re
p=17; j=int(sys.argv[1]); P=p**j
us=[int(l.split()[0]) for l in open(sys.argv[2]) if l.split()[2]=='1' or l.split()[3]=='1']
out=[]
for i in range(0,len(us),64):
    for ty in ('B','ad'):
        r=subprocess.run(['/tmp/xl',ty,str(p),str(j)]+[str(u) for u in us[i:i+64]],capture_output=True,text=True)
        out+= [l for l in r.stdout.splitlines() if l.startswith('HIT')]
open(sys.argv[3],'w').write('\n'.join(out)+'\n'); print(len(out))
