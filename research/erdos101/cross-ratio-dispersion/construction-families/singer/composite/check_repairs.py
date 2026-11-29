from collections import Counter
from itertools import combinations
from math import isqrt, sqrt

# Perfect difference sets supplied explicitly; every difference is checked.
examples = [(2,{0,1,3}), (3,{0,1,3,9}), (4,{0,1,4,14,16})]
for q,D in examples:
    h, v = q+1, q*q+q+1
    assert len(D)==h and len({(a-b)%v for a in D for b in D if a!=b})==v-1
    T={(a+b)%v for a,b in combinations(D,2)}
    e=[sum((2*b-x)%v in D for b in D) for x in range(v)]
    assert sum((v*y-h*h)**2 for y in e)==v*(v-1)*q*q
    cs=[]
    for s in range(v):
        R={(s-d)%v for d in D}
        A=D|R
        forbidden=T|{(2*s-b)%v for b in T}
        U=set(range(v))-forbidden-{s}
        C=2*len(T)-len(forbidden)
        cs.append(C)
        reps=Counter((a+b)%v for a,b in combinations(A,2))
        assert len(U)>=C and all(reps[t]<=1 for t in U)
        for x in set(range(v))-A:
            assert 2*sum((x+d)%v in T for d in D)==h-e[x]
            assert 2*sum((x+a)%v in U for a in A)<=2*h+e[x]+e[(s-x)%v]
    n=len(T)
    assert sum(cs)==n*n
    variance=sum((v*c-n*n)**2 for c in cs)/v**3
    assert variance <= ((q+sqrt(q))/2)**2*(n/v)*(1-n/v)+1e-12

Q=10**6
t=13/sqrt(37)-2+3/Q
b=t*(1+1/Q)+t*(1+1/Q)/Q+(1+1/Q)*sqrt(t/Q)+t*t/2
assert b<.147 and (1+2/Q)*(1+1/sqrt(Q))**2/16<.0627
assert .0627/(.25-.147)**2 < 6
print('Identity, variance, overlap and coverage checks passed at q=2,3,4. Explicit million threshold verified.')
