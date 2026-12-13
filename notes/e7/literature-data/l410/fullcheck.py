from neg import zfull, s
from fractions import Fraction as F
from sympy import factorint
def Zn(n): return zfull([s(p,a) for p,a in factorint(n).items()])
n2=3**5*7**2*11*13*17*19*23*29*31*37*41*43
print("Z(D(80))=",Zn(80)," Z(D(n2))=",float(Zn(n2)), " product=",float(Zn(80)*Zn(n2)), " Z(D(80*n2))=",float(Zn(80*n2)))
# scan multiples of covering numbers 12, 80 for full-divisor-set positivity
pos=[]
for n in range(12,200001,4):
    if n%12 and n%80: continue
    z=Zn(n)
    if z>0: pos.append((n,z))
print("covering-number multiples n<=2e5 (12|n or 80|n) with Z_{D(n)}(1) > 0:",len(pos),pos[:10])
