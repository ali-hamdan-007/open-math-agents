"""Exact divisor, local-balance and seed tests for the odd-nine e=11 branch."""

from collections import Counter, deque
from fractions import Fraction
from math import gcd, isqrt, prod


FORBIDDEN = (4,6,15,16,17,10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,
             35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,
             74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,
             121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157)
K = {5,7,11,17,19,23,31,43,47,61,67,83,127,331,661}
LIMIT = 1_000_000
EXTRA_SEED = {
    307:(24365977,), 317:(326330579,), 349:(131282633,), 383:(5342851,75585817),
    433:(2837017,), 463:(487719571,), 491:(583676251,), 547:(1533926272849,),
    587:(2769467,13387123,34631827), 619:(2109553,), 643:(5151683851,),
    673:(1330725593,), 691:(4668478921,),
    647:(4570409,9021769,52923307), 733:(1037929,1350187,32312107),
    761:(10355689,), 827:(3751273,), 853:(2465171,6423091,18460627),
    859:(4045891,6478579), 941:(1507483,1738969), 983:(1368337,),
    991:(1783801,3060209,5819153),
}


def factors(n):
    counts = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            n //= d
            counts[d] += 1
        d = 3 if d == 2 else d + 2
    if n > 1:
        counts[n] += 1
    return counts


def basic_checks():
    divisors = {d // gcd(d, 9) for d in FORBIDDEN if d % 2}
    minimal = sorted(d for d in divisors if not any(e < d and d % e == 0 for e in divisors))
    assert all(factors(d) == {d:1} for d in minimal)
    print("prime divisors forbidden in u:", *minimal)
    assert factors(3**11+1)[2] + sum(factors(q+1)[2] for q in K) == 40

    base = K | {137, 487}
    incoming = factors(513)
    incoming.update(factors(3**11 + 1))
    for q in base:
        incoming.update(factors(q + 1))
    assert set(incoming) <= base | {2,3}
    assert incoming[2] == 44 and incoming[3] == 11
    assert all(incoming[q] <= 1 for q in base)
    open_targets = sorted(q for q in base if incoming[q] == 0)
    assert open_targets == [43,47,127,137,487]
    abundance = Fraction(3**11 + 1, 3**11) * prod(Fraction(q+1,q) for q in base)
    assert abundance == Fraction(17_592_186_044_416, 8_784_902_138_949) > 2
    print("local model odd abundance", abundance, "open targets", *open_targets)
    return set(minimal)


def exceptional_prime(p):
    """Pocklington certificates for (2^p+1)/3 when p is 61 or 199."""
    certificates = {
        61: ((2,3,5,5,7,11,13,31,41,61,151,331,1321), 1824726041, 3, 4),
        199: ((2,3,3,7,19,23,67,73,89,199,683,5347,20857,153649,599479),
              197002597249, 5, 3),
    }
    if p not in certificates:
        return None
    q = (2**p + 1)//3
    primes, r, t, e = certificates[p]
    f = prod(primes)
    assert (q-1) % f == 0 and f*f > q
    assert all(factors(v) == {v:1} for v in set(primes))
    assert pow(3,q-1,q) == 1
    assert all(gcd(pow(3,(q-1)//v,q)-1,q) == 1 for v in set(primes))
    assert factors(r) == {r:1} and (q+1) % r == 0 and (r+1) % (t**e) == 0
    return f"prime (2^{p}+1)/3 forces {r}, whose successor is divisible by {t}^{e}"


def seed_test(p, prime):
    """Try to contradict p | u using small factors of 2^(9p)+1."""
    special = exceptional_prime(p)
    if special:
        return special
    seed = {19}
    extra = EXTRA_SEED.get(p, ())
    assert all(factors(q) == {q:1} and pow(2,9*p,q) == q-1 for q in extra)
    seed.update(extra)
    seed.update(q for q in range(2*p + 1, LIMIT + 1, 2*p)
                if prime[q] and pow(2, 9*p, q) == q-1)
    for q in seed:
        if pow(2, 9*p, q*q) == q*q-1:
            return f"{q} squared in seed"
        if p % 3 == 1 and q % 3 == 2:
            # Such a q divides (2^p+1)/3, which is 1 modulo 3.
            return f"seed prime {q} is 2 modulo 3"
    present = K | seed
    queue = deque(sorted(present))
    incoming = Counter({3:3, 67:1, 661:1})
    incoming.update(seed)
    while queue:
        q = queue.popleft()
        for r, v in factors(q+1).items():
            if r == 2:
                continue
            if p % 3 == 2 and r != 3 and r % 3 == 2 and r not in K:
                return f"nonseed component {q}+1 supplies the unique 2-mod-3 prime {r}"
            incoming[r] += v
            if incoming[r] > (11 if r == 3 else 1):
                return f"over-supply at {r} from forced components"
            if r != 3 and r not in present:
                present.add(r)
                queue.append(r)
    return None


if __name__ == "__main__":
    forbidden = basic_checks()
    prime = bytearray([1]) * (LIMIT + 1)
    prime[:2] = bytes(2)
    for i in range(2, isqrt(LIMIT) + 1):
        if prime[i]:
            prime[i*i::i] = bytes(len(range(i*i, LIMIT + 1, i)))
    tested = [p for p in range(5,1000,2) if prime[p] and p not in forbidden]
    failed = {p:w for p in tested if (w := seed_test(p, prime))}
    assert len(tested) == len(failed) == 148
    assert not any(prime[n] for n in range(998,1009)) and prime[1009]
    print(f"new exclusions among residual primes <= 997: {len(failed)}/{len(tested)}")
    print("excluded:", *failed)
    print("undecided:", *(p for p in tested if p not in failed))
    print("u > 1, minimum possible prime factor 1009, hence a >= 9081")
    for p in (31, 61, 199, 547, 691):
        print(f"{p}: {failed.get(p, 'undecided')}")
