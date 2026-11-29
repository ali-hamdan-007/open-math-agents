from verify import *
s=2
cap,minimum,coef,res=core.kernel_terms(s)
core.MIN_REPEATED=minimum
base=core.possible_simple(prime)
max_p=31969
pool=[p for p in range(minimum,max_p+1) if prime[p]]
survive={}
for bits in product((False,True),repeat=len(OPTIONS)):
    selected={q for q,b in zip(OPTIONS,bits) if b}
    if not selected&{3967,8191}:continue
    children=[p for q in selected for p in CHILDREN[q]]
    used=[p for p in children if p in core.SMALL or p in selected]
    mandatory=set(children)-set(used)
    if len(used)!=len(set(used)) or len(mandatory)>1:continue
    if any(p not in pool for p in mandatory):continue
    fixed_product=core.CORE*prod(Q(q+1,q) for q in selected)
    gap=1-fixed_product/2
    if gap<=0:continue
    allowed=base.copy()
    for q in OPTIONS:
        if q not in selected:allowed[q]=0
    for p in used:core.erase_successors(allowed,p)
    for q in selected:allowed[q]=1
    tail,_=core.make_weights(allowed)
    tips=({31,223,607}|selected)-set(used)
    fixed=sum(tail(p) for p in tips)
    fixed+=sum(Q(1,p)+tail(p) for p in MERSENNE)+Q(1,2**28)+Q(1,2**128)
    for q in selected:allowed[q]=0
    _,single=core.make_weights(allowed)
    successful=[]
    for p in (mandatory or pool):
        if p in selected:continue
        # higher smooth roots consist of all smooth u except 1,p,r.
        ra=min(anchors)
        high_smooth=Q(p,p-1)*Q(ra,ra-1)-1-Q(1,p)-Q(1,ra)
        rem=Q(1,p*p)+Q(1,ra*ra)+coef*high_smooth
        if fixed+rem+single(p)+max(coef/(2*core.LIMIT),*(single(a) for a in anchors))>=gap:
            successful.append(p)
    if successful:survive[tuple(sorted(selected))]=sorted(successful)
if __name__=='__main__':
    for mask,ps in survive.items():print(mask,len(ps),min(ps),max(ps),ps if len(ps)<=20 else '')
