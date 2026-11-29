"""Integer-only finite check for the classical Singer repair exclusion."""
from itertools import combinations, product
from math import comb, isqrt


def factors(n):
    out = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def singer(p, a):
    q, n = p**a, 3*a
    N, v = q**3-1, q*q+q+1
    zero, one = (0,)*n, (1,)+(0,)*(n-1)
    X = (0,1)+(0,)*(n-2)
    divisors = factors(N)

    def mul(x, y):
        z = [0]*(2*n-1)
        for i,xi in enumerate(x):
            for j,yj in enumerate(y):
                z[i+j] += xi*yj
        for i in range(2*n-2,n-1,-1):
            for j,cj in enumerate(coeff):
                z[i-n+j] -= (z[i] % p)*cj
        return tuple(u % p for u in z[:n])

    def power(x, e):
        b = one
        while e:
            if e % 2:
                b = mul(b,x)
            x = mul(x,x)
            e //= 2
        return b

    # The norm of a primitive X is primitive in F_p; skip other constants
    # before iterating the remaining coefficients of its minimal polynomial.
    constants = [c for c in range(1,p)
                 if all(pow((-1)**n*c,(p-1)//d,p)!=1 for d in factors(p-1))]
    coeffs = ((c,)+tail for c in constants for tail in product(range(p), repeat=n-1))
    for coeff in coeffs:
        if power(X,N)==one and all(power(X,N//d)!=one for d in divisors):
            break
    # An element of order p^n-1 exhausts all nonzero vectors; this is a field.
    gamma = power(X,v)
    K = [zero]
    x = one
    for _ in range(q-1):
        K.append(x)
        x = mul(x,gamma)
    # Any F_q-projective line is a multiplicative translate of trace zero.
    # Multiplication by X can wrap around in the chosen polynomial basis.
    XK = [mul(X,c) for c in K]
    L = {tuple((u+w) % p for u,w in zip(b,c)) for b in K for c in XK}
    assert len(L)==q*q
    D = set()
    x = one
    for i in range(v):
        if x in L:
            D.add(i)
        x = tuple(((x[j-1] if j else 0)-x[-1]*coeff[j]) % p for j in range(n))
    assert len(D)==q+1 and len({(b-c)%v for b in D for c in D if b!=c})==v-1
    return D


def mask(vals):
    return sum(1 << x for x in set(vals))


def rot(m, i, v, full):
    i %= v
    return ((m << i) & full) | (m >> (v-i))


def check(p, a):
    q = p**a
    v, h = q*q+q+1, q+1
    kmax = isqrt((169*v-1)//37)
    D = singer(p,a)
    T = {(b+c)%v for b,c in combinations(D,2)}
    mT, mnegT = mask(T), mask(-x%v for x in T)
    full = (1<<v)-1
    min_overlap = min((mT & rot(mnegT,2*s,v,full)).bit_count() for s in range(v))
    r = kmax - 2*q
    # From the Sidon bound on overlap of the halves, r is a uniform upper budget.
    w = v*(min_overlap - r*h - comb(r,2)) - r*h*h
    assert w > 0 and w*w > r*(v-1)*q*q*v
    print(q, v, kmax, r, min_overlap, flush=True)


if __name__ == '__main__':
    print("q v max_size max_additions min_overlap", flush=True)
    for q in range(65,125):
        f = factors(q)
        if len(f)!=1:
            continue
        p = f[0]
        a, t = 0, q
        while t>1:
            a, t = a+1,t//p
        check(p,a)
