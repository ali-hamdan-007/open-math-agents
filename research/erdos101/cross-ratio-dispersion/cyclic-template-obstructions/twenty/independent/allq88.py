from itertools import combinations_with_replacement
from collections import Counter
def mul(a,b):
 z=0
 for j in range(11):
  if a>>j&1:
   z^=b<<j
 return (z^(z>>11))&2047
def inverse(a):
 b=a
 for _ in range(9): b=mul(mul(b,b),a)
 # b=a^1023, then use a^1022 instead
 b=1
 for _ in range(10): b=mul(b,b); b=mul(b,a)
 assert b==1
 b=1
 for j in range(9): b=mul(mul(b,b),a)
 return mul(b,b)
def pack(x):return sum((t%2)<<i for i,t in enumerate(x))
inv={}
def conv(a,b):return [sum(a[j]*b[(i-j)%11] for j in range(11)) for i in range(11)]
def g(x):return (x-4)*(x-5)
def ming(vals,num):
 q,r=divmod(vals,num)
 return (num-r)*g(q)+r*g(q+1)
profiles=[(0,0,0),(0,0,1),(0,1,2),(0,1,3)]
hist=Counter()
for indices in combinations_with_replacement(range(11),7):
 a=[indices.count(i) for i in range(11)]
 if max(a)>4:continue
 aa=pack(a)
 if aa not in inv:inv[aa]=inverse(aa);assert mul(aa,inv[aa])==1
 for triple in profiles:
  target=[8+triple.count(i) for i in range(11)]
  b=[0]*11
  for m in [1,2,4]:
   c=conv(a,b)
   delta=mul(inv[aa],pack([(x-y)//m for x,y in zip(target,c)]))
   b=[v+m*((delta>>i)&1) for i,v in enumerate(b)]
  if max(b)>4 or sum(b)!=13 or conv(a,b)!=target:continue
  n=[(a,b)[i%2][i%11] for i in range(22)]
  diag=[sum(n[i] for i in range(22) if 2*i%22==t) for t in range(22)]
  ex=[(sum(n[i]*n[(t-i)%22] for i in range(22))-diag[t])//2-8 for t in range(22)]
  if min(ex)<0:continue
  E=sum(e*(4*e+4*min(2,bt)-2) for e,bt in zip(ex,diag))
  d=[sum(n[i]*n[(i-t)%22] for i in range(22)) for t in range(22)]
  hist[triple,'floor']+=1
  for J in range(sum(max(0,x-2) for x in n),sum(x//2 for x in n)+1):
   low=2*g((d[0]-20-2*J)//2)+2*ming(d[11]//2,2)+2*sum(ming(x,4) for x in d[1:11])
   if low<=E-240+2*J-g(2*J):hist[triple,'possible']+=1;break
print(hist)
