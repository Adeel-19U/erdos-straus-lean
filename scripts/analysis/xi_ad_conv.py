import re,sys
tau=int(sys.argv[2]); seen=set()
for l in open(sys.argv[1]):
    if not l.startswith('HIT'): continue
    d={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',l)}
    d1,s,x,y,D,a1=d['d1'],d['s'],d['x'],d['y'],d['D'],d['a1']
    if (x+tau*y)%(17*s): x,y=y,x
    R=(x+tau*y)//(17*s); c=4*d1*s*x-tau*R; ct=4*d1*s*y-R
    key=(d1,s,x,y)
    if key in seen: continue
    reg=re.search(r'reg=([SL])',l); seen.add(key); print(d1,s,R,x,y,D,a1,c,ct,reg.group(1) if reg else 'S')
