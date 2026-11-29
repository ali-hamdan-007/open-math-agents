from fractions import Fraction as F
from math import prod
from sympy import primerange,factorint
CAP=100_000
B={3,5,7,19,31,223}
D={13,37,61,127,151,1783,607}
core=prod(F(q+1,q) for q in B)
ok=set(B)
starts=[]
up={}
for p in primerange(3,CAP+1):
 if p in B or p==257 or p in D or core*F(p+1,p)>=2:continue
 fac=factorint(p+1); odds=[q for q in fac if q not in (2,257)]
 if any(q not in ok or q in {3,5,7} or fac[q]>1 for q in odds):continue
 ok.add(p)
 if not odds:starts.append(p)
 for q in odds:up.setdefault(q,[]).append(p)
tail=F(2,CAP-1)
W={}
for p in sorted(ok,reverse=True):
 W[p]=F(1,p)+max([tail]+[W[q] for q in up.get(p,[])])
# Dyadic-257 leaves omitted above the threshold are bounded by geometric series.
# For v=0,1,2 (257²=66049), explicitly sum over u for 2^u*257^v > CAP+1.
# Remaining v>=3 have 2*257^v>CAP+1.
c=F(2*(CAP+1),CAP-1)
outside=F(0)
for v in range(3):
 m=2*257**v
 while m<=CAP+1:m*=2
 outside+=2*c/m
outside+=c*F(257,256*257**3)
wt=sum(W[q] for q in starts)+outside+sum(W[q]-F(1,q) for q in (19,31,223))
bound=core*(1+F(1,2**24))*(1+F(1,257**32))/(1-wt)
assert bound<2
print('pure exact rational bound ceilings per billion:',-(-wt*10**9//1),-(-bound*10**9//1))
