"""Exact sufficient obstructions for the 607 core, with odd cofactor at most 2,000,000."""
from array import array
from math import isqrt
from collections import defaultdict
import hashlib

BOUND = 3_000_000
LIMIT = 2_000_000
SCALE = 10**12
SMALL = {2, 3, 5, 7, 19, 31, 223, 607}
PAID = {3, 5, 7, 19}

def primes_to(n):
    prime = bytearray(b'\x01') * (n+1)
    prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = bytes((n-p*p)//p+1)
    return prime

def factor_primes(x):
    d = 2
    while d*d <= x:
        if x%d == 0:
            yield d
            while x%d == 0:
                x //= d
        d = 3 if d == 2 else d+2
    if x>1:
        yield x

def candidates():
    primes = primes_to(BOUND)
    rows = defaultdict(list)
    for p in range(513, BOUND+1, 512):
        if not primes[p]:
            continue
        forbidden = next((r for r in factor_primes(p+1)
                          if r<2100 and (r not in SMALL or r in PAID)), None)
        if forbidden is None:
            continue
        order = p-1
        for r in factor_primes(p-1):
            while order%r == 0 and pow(2,order//r,p) == 1:
                order //= r
        e = (order & -order).bit_length()-1
        if e >= 8:
            d = order >> e
            assert pow(2,(1<<(e-1))*d,p) == p-1
            rows[e-1].append((p,d,forbidden))
    return rows

def minimal_obstructions(rows):
    # Index i corresponds to the odd cofactor 2*i+1.
    size = LIMIT//2
    count = array('H',[0])*size
    mass = array('Q',[0])*size
    for p,d,_ in rows:
        for i in range(d//2,size,d):
            count[i] += 1
            mass[i] += SCALE//(p+1)
    extra = int(all(d!=1 for _,d,_ in rows))
    redundant = bytearray(size)
    for i in range(size):
        if redundant[i]:
            continue
        if 2097*(3+count[i]+extra)*mass[i] > 4*SCALE:
            u = 2*i+1
            yield u
            redundant[i::u] = b'\x01'*((size-1-i)//u+1)

if __name__ == '__main__':
    for h, rows in sorted(candidates().items()):
        ds = list(minimal_obstructions(rows))
        if ds:
            digest = hashlib.sha256(','.join(map(str,ds)).encode()).hexdigest()
            first = ds[0]
            print('h',h,'count',len(ds),'minimum',first,'sha256',digest)
            print('witness',[(p,d,r) for p,d,r in rows if first%d==0])
