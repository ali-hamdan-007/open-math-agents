from math import prod
from fractions import Fraction as F
from erdos1052_h3_three import C, CORE, ONE, ROOTS, USED, candidates, tail_bound
import sys

def up(f, m):
    return (f.numerator*m + f.denominator-1)//f.denominator

def down(f,m):
    return f.numerator*m//f.denominator

def test(r,B):
    m=1<<96
    cands=candidates(r,B)
    idx={p:i for i,p in enumerate(CORE+tuple(p for p,_ in cands))}
    mask=lambda xs: sum(1<<idx[x] for x in xs)
    cp=mask(CORE)
    used=mask(USED)
    arr=[(p,1<<idx[p],mask(chs)) for p,chs in cands]
    sf=[ONE]*(len(arr)+1)
    lef=[0]*(len(arr)+1)
    for i in range(len(arr)-1,-1,-1):
        p,_,cm=arr[i]
        sf[i]=sf[i+1]*F(p+1,p)
        lef[i]=lef[i+1]+(not cm)
    kr=(1+F(1,r**16))*prod(1+F(1,p**2) for p in ROOTS)*(ONE+F(1,2**128))
    lt=tail_bound(r,B,0)*kr
    at=[(1+F(2,B))**i for i in range(len(CORE)+lef[0]+1)]
    ext=[[up(f*tail*lt,m) for tail in at] for f in sf]
    cases=nodes=0
    lo_best=m
    def dfs(i,chosen,used,nopen,lo,hi):
        nonlocal cases,nodes,lo_best
        nodes+=1
        if lo>=2*m or hi*ext[i][nopen+lef[i]]<2*m*m:
            return
        if i==len(arr):
            cases+=1
            lo_best=max(lo,lo_best)
            return
        p,b,cm=arr[i]
        dfs(i+1,chosen,used,nopen,lo,hi)
        if not cm&~chosen and not cm&used:
            dfs(i+1,chosen|b,used|cm,nopen+1-cm.bit_count(),lo*(p+1)//p,(hi*(p+1)+p-1)//p)
    dfs(0,cp,used,len(CORE)-len(USED),down(C,m),up(C,m))
    print(r,B,'candidates',len(cands),'nodes',nodes,'cases',cases,'minimum deficit',float(F(2*m,lo_best)-1),flush=True)

if __name__=='__main__':
    for r in map(int,sys.argv[2:]):
        test(r,int(sys.argv[1]))
