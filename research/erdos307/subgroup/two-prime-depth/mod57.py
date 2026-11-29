from itertools import product
from math import gcd
M=57
R=[26,46,49,50]
N=pow(46,68,M)
U=68*pow(46,-1,M)%M
C=N*U%M
# (side product, side reciprocal sum, parity) for all integer class counts.
seen={(1,0,0)}
while True:
 nxt=seen|{(a*r%M,(u+pow(r,-1,M))%M,1-h) for a,u,h in seen for r in R}
 if nxt==seen: break
 seen=nxt
def test(m,a,u):
 b=N*pow(a,-1,m)%m
 return (a*u-b)%m==0 and (b*(U-u)-a)%m==0
assert not any(test(57,a,u) for a,u,h in seen)
for m in [3,19]:
 k=4 if m==3 else 18
 assert test(m,pow(46,k,m),k*pow(46,-1,m))
assert (pow(46,12,M)+pow(46,124,M)-C)%M==0
print(len(seen),N,U,C)
