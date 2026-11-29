"""Exact finite-core certificate for the simultaneous 223 and 607 branch."""
from fractions import Fraction as Q
from functools import cache
from heapq import nlargest
from itertools import product
from math import prod
import core

OPTIONS = (3967, 7933, 8191, 16381, 19423, 37633, 63487, 63463)
CHILDREN = {3967:(31,), 7933:(3967,), 8191:(), 16381:(8191,),
            19423:(607,), 37633:(31,607), 63487:(31,), 63463:(7933,)}
MERSENNE = (131071,524287)
DUALS = tuple(Q(i,100) for i in (0,85,100,110,115,120))
prime = core.primes_through(core.LIMIT)
for q in OPTIONS:
    assert prime[q] and (q+1)//((q+1)&(-q-1))==prod(CHILDREN[q])
for j in range(2,31):
    if j not in (2,3,5,7,13,17,19):
        q=2**j-1
        assert any(q%d==0 for d in range(2,core.isqrt(q)+1))
anchors=[]
for p in range(513,core.LIMIT+1,512):
    if not prime[p] or p%3!=2:continue
    x=pow(2,128,p)
    for t in range(7,((p-1)&(1-p)).bit_length()-1):
        if x==p-1:anchors.append(p)
        x=x*x%p
assert anchors==[114689,974849,2424833]

def check(s, claim, refine=False):
    cap,minimum,coefficient,residual=core.kernel_terms(s)
    core.MIN_REPEATED=minimum
    base=core.possible_simple(prime)
    banned=(3967,8191) if claim=='either' else ((3967,) if claim=='first' else ())
    for q in banned:base[q]=0
    _,base_weight=core.make_weights(base)
    profiles=tuple((p,base_weight(p)) for p in range(minimum,core.PRIME_LIMIT)
                   if prime[p]) if refine else ()
    @cache
    def free_bound(mandatory,anchor):
        slots=s-len(mandatory)-int(anchor)
        budget=cap-sum(Q(1,p) for p in mandatory)
        values=[(p,w) for p,w in profiles if p not in mandatory and Q(1,p)<=budget]
        def dual_bound(d):
            high=max(0,coefficient-d)/core.PRIME_LIMIT
            return d*budget+sum(nlargest(slots,[w-d/p for p,w in values]+[high]*slots))
        return min(dual_bound(d) for d in DUALS)
    feasible=0
    margins=[]
    for bits in product((False,True),repeat=len(OPTIONS)):
        selected={q for q,bit in zip(OPTIONS,bits) if bit}
        if any(q in selected for q in banned):continue
        if claim=='large' and 3967 in selected and len(selected&{7933,8191})==1:continue
        children=[p for q in selected for p in CHILDREN[q]]
        used=[p for p in children if p in core.SMALL or p in selected]
        mandatory=tuple(sorted(set(children)-set(used)))
        if len(used)!=len(set(used)):continue
        if any(p<minimum for p in mandatory) or sum(Q(1,p) for p in mandatory)>cap:continue
        fixed_product=core.CORE*prod(Q(p+1,p) for p in selected)
        gap=1-fixed_product/2
        if gap<=0:continue
        allowed=base.copy()
        for q in OPTIONS:
            if q not in selected:allowed[q]=0
        for child in used:core.erase_successors(allowed,child)
        for q in selected:allowed[q]=1
        tail,_=core.make_weights(allowed)
        tips=({31,223,607}|selected)-set(used)
        fixed=sum(tail(p) for p in tips)
        fixed+=sum(Q(1,p)+tail(p) for p in MERSENNE)+Q(1,2**28)+Q(1,2**128)
        upper=fixed+residual+coefficient*cap
        if upper>=gap and refine:
            for q in selected:allowed[q]=0
            _,weight=core.make_weights(allowed)
            paid=sum(weight(p) for p in mandatory)
            if s<len(mandatory)+1:continue
            assert all(p<anchors[0] for p in mandatory)
            anchor=max(coefficient/(2*core.LIMIT),*(weight(p) for p in anchors))
            upper=min(upper,fixed+residual+paid+free_bound(mandatory,False),
                      fixed+residual+paid+anchor+free_bound(mandatory,True))
        feasible+=1
        margins.append(gap-upper)
        assert upper<gap,(s,claim,sorted(selected),float(upper-gap))
    print(s,claim,feasible,'min margin over 10^12',int(min(margins)*10**12),flush=True)

if __name__=='__main__':
    for s in range(2,6):check(s,'either',True)
    check(6,'either')
    for s in range(10,13):check(s,'first',True)
    check(13,'first')
    check(19,'large')
