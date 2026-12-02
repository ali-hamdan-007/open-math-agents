import sys
from bisect import bisect_right
from fractions import Fraction as F
from math import prod
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_weighted_tail import primes_through, reciprocal_prefix, joint_capacity

primes = primes_through(1_248_000)
a = b = F()
A = B = 1
for p in primes[:58]:
    if a <= b:
        a += F(1,p)
        A *= p
    else:
        b += F(1,p)
        B *= p

r, s = 58, 70
k = r+s
q = primes[bisect_right(primes, 99_809):][:k]
assert q[-1] == 101323
S = reciprocal_prefix(q)
K = b*B*prod(q[:s])/A
K_right = a*A*prod(q[:r])/B
assert K_right <= prod(q[:s])
W = prod(q[-r:])
assert W < K

# Exact largest-prime floor given only the product lower bound and r distinct primes.
lo, hi = bisect_right(primes, 99_809)+r-1, len(primes)-1
assert prod(primes[hi-r+1:hi+1]) >= K
while lo < hi:
    mid = (lo+hi)//2
    if prod(primes[mid-r+1:mid+1]) >= K:
        hi = mid
    else:
        lo = mid+1
H = primes[lo]
assert prod(primes[lo-r:lo]) < K <= prod(primes[lo-r+1:lo+1])
x,y = joint_capacity(a+F(1,H),b,r-1,s,S)
assert x*y > 1
lam,mu = y,x
assert lam>mu>0
C=lam*(a+S[r])+mu*(b+S[k]-S[r])
D=lam/q[-1]*(1-W/K)
assert C>D and (C-D)**2 < 4*lam*mu
print(H, float(x*y-1), float((C-D)**2/(4*lam*mu)-1))
