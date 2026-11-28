from fractions import Fraction as F
from math import prod
from sympy import isprime
from erdos1052_h3_three import CORE, USED, C, ONE

Q=1238926361552897
R=93461639715357977769163558199606896584051237541638188580280321
R1=6813678835133
R2=6858383112618019943789085627966716441736433191317

def upper(small, huge, limit=10_000_000, extra_min=None, extra_count=0):
    assert limit < min(huge)
    max_u=(limit+1)//2
    small=tuple(small)
    u_values=[]
    def smooth(i, x):
        if i==len(small):
            u_values.append(x)
            return
        while x<=max_u:
            smooth(i+1,x)
            x*=small[i]
    smooth(0,1)
    pool = frozenset(CORE) - USED
    out = {}
    while True:
        ns=sorted(pool)
        new={}
        def rec(u, children, start):
            qplus=2*u
            while qplus <= limit+1:
                q=qplus-1
                if q>=1899 and q%3==1 and q not in small and q not in out and q not in new and isprime(q):
                    new[q]=children
                qplus*=2
            for i in range(start,len(ns)):
                if u*ns[i]>max_u:
                    break
                rec(u*ns[i], children | {ns[i]}, i+1)
        for u in u_values:
            rec(u, frozenset(), 0)
        if not new:
            break
        out.update(new)
        pool = pool | new.keys()
    vals = sorted(out.items())
    assert not extra_count or extra_min>max_u
    extra_smooth=F(extra_min,extra_min-1)**extra_count if extra_count else ONE
    extra_kernel=(1+F(1,extra_min**2))**extra_count if extra_count else ONE
    smooth_tail = prod(F(p,p-1) for p in small + tuple(huge))*extra_smooth - sum(F(1,u) for u in u_values)
    x = len(u_values)*F(8,3*limit) + F(4,3)*F(max_u+1,max_u)*smooth_tail
    tail_kern = extra_kernel*prod(1+F(1,p*p) for p in small+tuple(huge))*(1+F(1,2**256))/(1-x)
    tails = [(1+F(2,limit))**i for i in range(len(CORE)+len(vals)+1)]
    ans = ONE
    def dfs(i, chosen, used, abund):
        nonlocal ans
        if i==len(vals):
            ans = max(ans,abund*tail_kern*tails[len(chosen-used)])
            return
        p,cs = vals[i]
        dfs(i+1,chosen,used,abund)
        if cs <= chosen and cs.isdisjoint(used):
            dfs(i+1,chosen|{p},used|cs,abund*(1+F(1,p)))
    dfs(0,set(CORE),set(USED),C)
    print('extra min',extra_min,'extra count',extra_count,'kernel small',small,'kernel large',huge,'candidates',len(vals),'upper',float(ans),'shortfall',float(2-ans))
    return ans

if __name__=='__main__':
    for small in [(13313,39937),(6007,13313,39937)]:
        for huge in [(Q,R),(Q,R1,R2)]:
            assert upper(small,huge)<2
