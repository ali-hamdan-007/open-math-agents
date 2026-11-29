from itertools import combinations

M,K=72,18
def g(x): return (x-4)*(x-5)
def low(s,n):
    if n==0:return 0 if s==0 else 10**6
    if s<0:return 10**6
    a,b=divmod(s,n)
    return (n-b)*g(a)+b*g(a+1)

def profile(q, a):
    v=M//q
    es=[]
    upper=0
    for t in range(q):
        b=sum(a[i] for i in range(q) if 2*i%q==t)
        counts=sum(a[i]*a[(t-i)%q] for i in range(q))
        er=(counts-b)//2-2*v
        if er<0: return
        cap=sum(min(a[i],a[(t-i)%q]) if i!=(t-i)%q else (a[i]//2)*2 for i in range(q))//2-2
        if cap < 0 or (er and cap == 0):return
        es.append(er)
        if er:
            maxb=min(2,b)
            whole,rest=divmod(er,cap)
            upper+=whole*cap*(4*cap+4*maxb-2)+rest*(4*rest+4*maxb-2)
    if upper<178:return
    de=[sum(a[i]*a[(i-t)%q] for i in range(q)) for t in range(q)]
    j0=36%q
    viable=[]
    for j in range(10):
        l=182-2*j+g(2*j)
        for t in range(q):
            s,n=de[t],v
            if t==0:s-=K;n-=1
            if t==j0:s-=2*j;n-=1
            l+=low(s,n)
        if l<=upper: viable.append((j,l))
    if viable:return es,upper,viable

def compositions(n,q):
    for stops in combinations(range(n+q-1),q-1):
        h=(-1,*stops,n+q-1)
        a=tuple(y-x-1 for x,y in zip(h,h[1:]))
        if max(a)<=M//q and a[0]==max(a):
            yield a

def flows(a,b):
    a=list(a); b=list(b)
    rows=[i for i,x in enumerate(a) if x]
    cols=[j for j,x in enumerate(b) if x]
    out=[]
    def visit(p):
        if p==len(rows)*len(cols):
            if not any(a) and not any(b):yield tuple(out)
            return
        i=rows[p//len(cols)]; j=cols[p%len(cols)]
        for x in range(min(a[i],b[j])+1):
            a[i]-=x;b[j]-=x
            if x:out.append(((9*i+64*j)%72,x))
            yield from visit(p+1)
            if x:out.pop()
            a[i]+=x;b[j]+=x
    yield from visit(0)

def cap(a,t,alloc):
    q=len(a)
    remaining=tuple(a[i]-alloc.count(i) for i in range(q))
    if min(remaining)<0:return -1
    return sum(min(remaining[i],remaining[(t-i)%q]) if i!=(t-i)%q else remaining[i]//2*2 for i in range(q))//2-2

def match(prof8,prof9, exclude_reflection):
    from itertools import product
    for a,pa in prof8:
        for b,pb in prof9:
            lj8=dict(pa[2]); lj9=dict(pb[2])
            for flow in flows(pa[0],pb[0]):
                choices=[]
                for t,e in flow:
                    if exclude_reflection and e >= 7:break
                    diag=[] if t%2 else [t//2,t//2+36]
                    cand=[]
                    for f in range(len(diag)+1):
                        for ds in combinations(diag,f):
                            if not (exclude_reflection and e==6 and f==2) and e<=min(cap(a,t%8,[z%8 for z in ds]),cap(b,t%9,[z%9 for z in ds])):
                                cand.append(ds)
                    if not cand:break
                    choices.append(cand)
                else:
                    for ds in product(*choices):
                        z=[i for f in ds for i in f]
                        jmin=sum(len(f)==2 for f in ds)
                        jmax=jmin+(K-len(z))//2
                        if any(sum(i%8==r for i in z)>a[r] for r in range(8)):continue
                        if any(sum(i%9==r for i in z)>b[r] for r in range(9)):continue
                        upper=sum(e*(4*e+4*len(f)-2) for (t,e),f in zip(flow,ds))
                        for j in lj8.keys()&lj9.keys():
                            if jmin<=j<=jmax and upper>=max(lj8[j],lj9[j]):
                                return a,b,flow,ds,j,upper,lj8[j],lj9[j]

if __name__ == "__main__":
    projected = [
        [(a, p) for a in compositions(K, q) if (p := profile(q, a))]
        for q in (8, 9)
    ]
    assert [len(p) for p in projected] == [17, 6]
    print("Projected profile counts:", [len(p) for p in projected])
    print("Relaxation witness:", match(*projected, exclude_reflection=False))
    print("Nonreflection relaxation:", match(*projected, exclude_reflection=True))
    assert match(*projected, exclude_reflection=True) is None
