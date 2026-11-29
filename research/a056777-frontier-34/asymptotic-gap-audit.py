from itertools import product, combinations_with_replacement
from math import gcd
def solve(m):
    u=[i for i in range(m) if gcd(i,m)==1]
    vec={}
    for a,b,c in combinations_with_replacement(u,3):
        v=((a+b+c)%m,(a*b+b*c+c*a)%m,a*b*c%m)
        vec.setdefault(v,set()).update([a,b,c])
    K=set()
    for p,q0 in product(u,repeat=2):
      for q in ((q0,q0+m) if m%2==0 else (q0,)):
        if (p-3)%gcd(m,4) or (q-3)%gcd(2*m if m%2==0 else m,8) or (p+q)%gcd(m,3) or (q-2)%gcd(m,5) or all((p-r)%gcd(m,5) for r in [2,3]):continue
        A=p*p+p-1
        # choose q odd representative to evaluate moments before halving
        Q=q+m if q%2==0 else q
        h=p*p+p+1
        e1=h*((Q+1)//2)+p**3
        e2=p**4+p**3*Q+h*((Q+1)//2)-1
        e3=p**4*Q+12
        for x in vec.get((e1%m,e2%m,e3%m),[]):
            d=x-q
            R2=d*(x*x+2-p*(2*x+3))-12
            K.update(i for i in range(m) if (i*A+R2)%m==0)
    return sorted(K)
for m in (2,4,8,16,32,3,9,27,5,25,7,11,13,17,19,23,29,31): print(m,solve(m))
