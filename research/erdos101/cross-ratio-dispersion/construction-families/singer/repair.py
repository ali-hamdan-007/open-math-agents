from itertools import product, combinations
from math import isqrt, comb
import numpy as np

def singer(p,s):
    n=3*s
    q=p**s
    v=q*q+q+1
    N=q**3-1
    # powers of X modulo a primitive polynomial on the prime field
    for coeff in product(range(p),repeat=n):
        if not coeff[0]:continue
        state=(1,)+(0,)*(n-1)
        arr=[]
        while not arr or state!=arr[0]:
            arr.append(state)
            state=tuple(((state[i-1] if i else 0)-state[-1]*coeff[i])%p for i in range(n))
        if len(arr)==N:break
    D={i for i in range(v) if all((a+b+c)%p==0 for a,b,c in zip(arr[i],arr[q*i%N],arr[q*q*i%N]))}
    assert len(D)==q+1 and len({(x-y)%v for x in D for y in D if x!=y})==v-1
    return D

def test(p,s,D):
    q=p**s
    v=q*q+q+1
    lim=isqrt((169*v-1)//37)
    out={}
    for t in range(v):
        A=D|{(t-d)%v for d in D}
        r=lim-len(A)
        if r<0:continue
        counts=np.bincount([(a+b)%v for a,b in combinations(A,2)],minlength=v)
        delta=np.maximum(2-counts,0)
        # An anchor contributes one pair for each deficient residue in its translate of A
        gains=sum(np.roll(delta>0,-int(a)).astype(int) for a in A)
        gains[list(A)]=0
        ub=sum(sorted(gains,reverse=True)[:r])+comb(r,2)
        gap=int(sum(delta)-ub)
        out[r]=min(out.get(r,10**9),gap)
    print(q,lim,out,sorted(D),flush=True)

if __name__=='__main__':
    for p,s in [(2,4),(17,1),(19,1),(23,1)]:
        D=singer(p,s)
        test(p,s,D)
