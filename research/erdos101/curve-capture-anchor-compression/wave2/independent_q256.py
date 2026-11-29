"""Independent incidence audit of the equal-sided t=2 construction over GF(256)."""
from collections import Counter
from itertools import combinations, product
from functools import lru_cache
from math import gcd
q = 256
modulus = 0x11B  # x^8 + x^4 + x^3 + x + 1

def mul(x,y):
    z=0
    while y:
        if y & 1: z ^= x
        x <<= 1
        if x >= q: x ^= modulus
        y >>= 1
    return z

def power(x,n):
    v=1
    while n:
        if n & 1:v=mul(v,x)
        x=mul(x,x); n//=2
    return v

assert all(mul(x,power(x,q-2))==1 for x in range(1,q))
K=[x for x in range(q) if power(x,4)==x]
assert len(K)==4
one,w,w2=K[1:]
assert one==1 and mul(w,w)==w2
# Greedy basis over the subfield. Store coordinates for independent checks.
coord={0:()}
for _ in range(4):
    b=next(x for x in range(q) if x not in coord)
    coord={x^mul(c,b):cs+(c,) for x,cs in coord.items() for c in K}
val={v:k for k,v in coord.items()}
U={x for x,cs in coord.items() if cs[2:]==(0,0)}
V={x for x,cs in coord.items() if cs[:2]==(0,0)}
B=U|V
S={x for x,cs in coord.items() if cs[0]==cs[2]==1 and cs[1]==cs[3]}

y=[power(x,4) for x in range(q)]
slopes={d:mul(y[d],power(d,q-2)) for d in range(1,q)}
assert set(Counter(slopes.values()).values())=={3}
# The set T is additive, so checking slopes through 0 checks the whole plane.
def line(a,b):
    slope=slopes[a^b]
    return slope, y[a]^mul(slope,a)

def on(z,L):return y[z]==mul(L[0],z)^L[1]

g={line(a,b) for a,b in combinations(S,2) if coord[a][1]!=coord[b][1]}
def witness(a):
    cs=coord[a]
    u=val[cs[:2]+(0,0)]
    v=val[(0,0)+cs[2:]]
    return [mul(w,u),mul(w2,u),mul(w,v),mul(w2,v)]

def color(a):
    cs=coord[a]
    i=0 if a in U else 2
    alpha,beta=cs[i:i+2]
    return mul(beta,power(alpha,q-2)),i+(alpha==w2)

for a in range(q):
    if a in B:continue
    anchors=witness(a)
    assert len(set(anchors))==4 and set(anchors)<=B
    hits={line(b,c) for b,c in combinations(anchors,2) if on(a,line(b,c))}
    assert len(hits)>=2

for L in g:
    pts=[x for x in range(q) if on(x,L)]
    assert len(pts)==4 and set(pts)<=S
    for p in pts:
        assert {color(a) for a in witness(p)}=={(coord[p][1],j) for j in range(4)}
        for z in set(pts)-{p}:
            A=witness(p); Z=set(witness(z))
            assert not Z.intersection(A)
            assert not any(on(c,line(a,b)) for a,b in combinations(A,2) for c in Z)
    assert {coord[p][1] for p in pts}==set(K)

degree=Counter(p for L in g for p in S if on(p,L))
s=65536
assert len(B)**2<=4*q and len(S)==4 and set(degree.values())=={1}
assert q**2==s*len(g) and all(q<=s*degree[p] for p in S)
assert 9*q**3<=s**2*sum(d*d for d in degree.values())
assert 2*q<=s*len(S) and 2*q*q<=3*s*len(g)
print('q =',q,'anchors =',len(B),'marked points =',len(S),'selected lines =',len(g))
