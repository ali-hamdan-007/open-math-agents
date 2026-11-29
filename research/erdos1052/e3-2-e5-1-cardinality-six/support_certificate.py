"""An upper bound for log(N / (4/3)) of the unitary abundance N.

Integer upper endpoints use units 10^-12. Run with Python 3 (standard library).
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt, prod
import sys

SCALE = 10**12
LIMIT = 1_000_000
SMALL = 180
WILDCARD = SMALL + 1
ACTIVE = 10_000

def ceil_scaled(x):
    return -(-x.numerator * SCALE // x.denominator)

def rounded(a, b):
    return -(-a*SCALE//b)

prime = bytearray(b'\1')*(LIMIT+1)
prime[0:2] = b'\0\0'
for i in range(2,isqrt(LIMIT)+1):
    if prime[i]:
        prime[i*i::i]=b'\0'*((LIMIT-i*i)//i+1)

def log_upper(q):
    # Alternating Taylor expansion of log(1+1/q), truncated after the cubic.
    return rounded(6*q*q-3*q+2,6*q*q*q)

@cache
def chain(q):
    assert prime[q] and q % 3 == 1 and q % 5 != 4
    m = 2
    best = 0
    while True:
        p = m*q-1
        tail = rounded(2,p-1)
        if tail <= best or p > LIMIT:
            return log_upper(q) + max(best, tail)
        if prime[p] and p % 5 != 4:
            best = max(best,chain(p))
        m += 6

@cache
def roots(u):
    j = 1 if u % 3 == 1 else 2
    acc = 0
    while (1<<j)*u-1 <= LIMIT:
        q = (1<<j)*u-1
        if q > 5 and prime[q] and q % 5 != 4:
            acc += chain(q)
        j+=2
    return acc + rounded(8,3*((1<<j)*u-2))

def product_grid(rs):
    values=[1]
    for r in rs:
        nxt=[]
        for v in values:
            w=v*r
            while w<=ACTIVE:
                nxt.append(w)
                w*=r
        values=nxt
    return values

@cache
def contribution(rs):
    M=prod(rs)
    # Sum all possible roots for u of exact prime support rs, using the bound
    # (4/3)*M/(M-1)/u; the reciprocal u's have a geometric product sum.
    coefficient=F(4*M,3*(M-1))
    whole=coefficient / prod(r-1 for r in rs)
    if WILDCARD in rs or M>ACTIVE:
        return ceil_scaled(whole)
    total=0
    for u in product_grid(rs):
        whole-=coefficient/u
        total+=roots(u)
    return total+ceil_scaled(whole)

def smallest_exponent(r):
    if r==WILDCARD: return 2
    return next(i for i in range(2,7) if pow(r,i,3)!=2 and pow(r,i,5)!=4)

@cache
def one(r):
    return contribution((r,))+log_upper(r**smallest_exponent(r))

@cache
def interactions(rs):
    if len(rs)==1:return one(rs[0])
    return contribution(rs)

def bound(R):
    a0=len(R)+8
    while a0%2==0 or a0%3==0: a0+=1
    score=roots(1)+rounded(1,1<<a0)
    for r in R:
        # A repeated Mersenne prime cannot start its own pure dyadic chain.
        if r!=WILDCARD and (r+1)&r==0 and r%3==1 and r%5!=4:
            score -= chain(r)
    for size in range(1,len(R)+1):
        for rs in combinations(R,size):score+=interactions(rs)
    return score

def profiles(k):
    small=[r for r in range(7,SMALL+1) if prime[r]]
    for n in range(k+1):
        for row in combinations(small,n):
            yield row+(WILDCARD,)*(k-n)

LOG_LOWER=F(2,5)+F(2,3*125)+F(2,5*3125) # 2 atanh(1/5), first three terms

if __name__=='__main__':
    for k in map(int,sys.argv[1:] or [1,2,3]):
        rows=sorted([(bound(R),R) for R in profiles(k)],reverse=True)
        bad=[(s,R) for s,R in rows if s*LOG_LOWER.denominator>=LOG_LOWER.numerator*SCALE]
        print(f'non-3 repeated={k}; {len(rows)} profiles; maximum {rows[0]}; log(3/2)>{float(LOG_LOWER):.9f}; {len(bad)} unresolved')
        print(bad[:25])
