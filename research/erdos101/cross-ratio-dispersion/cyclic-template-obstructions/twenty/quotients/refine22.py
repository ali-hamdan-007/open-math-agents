from collections import Counter

from mod22 import check, restricted_sums

def g(x):
    return (x-4)*(x-5)

def min_energy(total,count):
    lo,rest=divmod(total,count)
    return (count-rest)*g(lo)+rest*g(lo+1)

def partitions(total, low=(1,0)):
    if total == 0:
        yield ()
        return
    for e in range(low[0], min(total,8)+1):
        for b in range(3):
            if (e,b)<low or 4+2*e+b>20:
                continue
            for suffix in partitions(total-e,(e,b)):
                yield ((e,b),)+suffix

def profiles(triple):
    multis = sorted(Counter(triple).values())
    for odds in (((3,0),), ((1,0),(2,0)), ((1,0),)*3):
        parts = sorted(e for e,b in odds)
        if len(parts)<len(multis) or (len(parts)==len(multis) and parts!=multis):
            continue
        for evens in partitions(11):
            yield odds,evens

def placements(profile,excess,diagonal,antipodes):
    if not profile:
        yield ()
        return
    e,b=profile[0]
    for t in range(0,22,2):
        if excess[t]<e or diagonal[t]<b or antipodes[t]<(b==2):
            continue
        excess[t]-=e
        diagonal[t]-=b
        antipodes[t]-=(b==2)
        for suffix in placements(profile[1:],excess,diagonal,antipodes):
            yield (t,)+suffix
        excess[t]+=e
        diagonal[t]+=b
        antipodes[t]+=(b==2)

def run():
    cases = check()
    tally = Counter()
    for triple,examples in zip(((0,0,0),(0,0,1),(0,1,2),(0,1,3)),cases):
        for a,b in examples:
            n=[(a if i%2==0 else b)[i%11] for i in range(22)]
            diagonal=[sum(n[i] for i in range(22) if 2*i%22==t) for t in range(22)]
            antipodes=[sum(n[i]//2 for i in range(22) if 2*i%22==t) for t in range(22)]
            diff=[sum(n[i]*n[(i-k)%22] for i in range(22)) for k in range(22)]
            even_excess=[s-8 for s in restricted_sums(a,b)]
            group = tally[triple]
            for odds,evens in profiles(triple):
                E=sum(e*(4*e+4*b-2) for e,b in odds+evens)
                for J in range(max(sum(max(0,k-2) for k in n),sum(b==2 for e,b in evens)),sum(k//2 for k in n)+1):
                    B=E-240+2*J-g(2*J)
                    residual=diff[0]-20-2*J
                    if min(residual,B)<0 or residual%2 or diff[11]%2:
                        continue
                    low=2*g(residual//2) + 2*min_energy(diff[11]//2,2) + 2*sum(min_energy(diff[k],4) for k in range(1,11))
                    if low>B:
                        continue
                    for even_targets in placements(evens,even_excess[:],diagonal[:],antipodes[:]):
                        tally[triple]+=1
            if tally[triple]>group:
                print('refined witness',triple,n,tally[triple]-group)
    print('refined tally',dict(tally))
    assert not sum(tally.values())

if __name__ == '__main__':
    run()
