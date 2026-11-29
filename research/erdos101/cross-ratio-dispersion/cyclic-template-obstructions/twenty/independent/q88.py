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
target=[11]+[8]*10
N=M=0
for indices in combinations_with_replacement(range(11),7):
 tally=Counter(indices)
 if max(tally.values())>4:continue
 a=[tally[i] for i in range(11)]
 aa=pack(a)
 if aa not in inv:inv[aa]=inverse(aa);assert mul(aa,inv[aa])==1
 b=[0]*11
 for m in [1,2,4]:
  c=conv(a,b)
  delta=mul(inv[aa],pack([(x-y)//m for x,y in zip(target,c)]))
  b=[v+m*((delta>>i)&1) for i,v in enumerate(b)]
 N+=1
 M+=max(b)<=4 and sum(b)==13 and conv(a,b)==target
print(N,M)
