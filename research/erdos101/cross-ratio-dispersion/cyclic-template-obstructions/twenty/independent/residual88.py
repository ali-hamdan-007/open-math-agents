import numpy as np
from itertools import product
from collections import Counter
from math import comb
def vectors(s,n):
 if n==1:
  if 0<=s<=4:yield [s]
 else:
  for x in range(max(0,s-4*(n-1)),min(s,4)+1):
   for a in vectors(s-x,n-1):yield [x]+a
def g(x):return (x-4)*(x-5)
def ming(x,k):
 q,r=divmod(x,k);return (k-r)*g(q)+r*g(q+1)
T=np.array([[pow(9,i*j,67) for j in range(11)] for i in range(11)])
I=np.array([[pow(11,-1,67)*pow(9,-i*j,67)%67 for j in range(11)] for i in range(11)])
iv=np.array([0]+[pow(i,-1,67) for i in range(1,67)])
for k in [9,10]:
 a=np.array(list(vectors(k,11)))
 f=(a@T)%67
 mask=(f!=0).all(axis=1)
 a=a[mask];f=f[mask]
 target=np.array([k*(20-k)-80]+[8]*10)
 rhs=(T@target)%67;assert min(rhs)>0
 b=((iv[f]*rhs)%67)@I%67
 mask=(b<=4).all(axis=1)&(b.sum(axis=1)==20-k)
 hist=Counter()
 for av,bv in zip(a[mask].tolist(),b[mask].tolist()):
  assert [sum(av[i]*bv[(t-i)%11] for i in range(11)) for t in range(11)]==list(target)
  n=[(av,bv)[t%2][t%11] for t in range(22)]
  diag=[sum(n[i] for i in range(22) if 2*i%22==t) for t in range(22)]
  ex=[(sum(n[i]*n[(t-i)%22] for i in range(22))-diag[t])//2-8 for t in range(22)]
  hist['cross']+=1
  if min(ex)<0:continue
  hist['floor']+=1
  d=[sum(n[i]*n[(i-t)%22] for i in range(22)) for t in range(22)]
  for E,lb in ((268,10),) if k==9 else ((292,12),):
   for J in range(max(lb//2,sum(max(0,x-2) for x in n)),sum(x//2 for x in n)+1):
    low=2*g((d[0]-20-2*J)//2)+2*ming(d[11]//2,2)+2*sum(ming(x,4) for x in d[1:11])
    if low<=E-240+2*J-g(2*J):hist['energy']+=1;break
 print(k,hist)
