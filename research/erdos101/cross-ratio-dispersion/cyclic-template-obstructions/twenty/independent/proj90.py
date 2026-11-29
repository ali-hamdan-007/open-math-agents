from itertools import product
from collections import Counter
for d in (3,5,9,15):
 out=Counter()
 h=(d-1)//2
 def visit(rows,room):
  if len(rows)<h:
   for i in range(min(90//d,room//2)+1):visit(rows+[i],room-2*i)
   return
  if room>90//d:return
  a=[room]+rows+rows[::-1]
  e=[(sum(a[i]*a[(r-i)%d] for i in range(d))-a[(r*pow(2,-1,d))%d])//2-180//d for r in range(d)]
  if min(e)>=0:
   for v in (7,8):
    if e[0]>=v:out[v]+=1
 visit([],20)
 print(d,dict(out))
