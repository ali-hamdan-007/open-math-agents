from itertools import combinations_with_replacement,product
def g(x):return (x-4)*(x-5)
def patterns(total,bs,cap):
 for n in range(total+1):
  for es in combinations_with_replacement(range(1,cap+1),n):
   if sum(es)!=total:continue
   for bits in product(bs,repeat=n):
    p=tuple(zip(es,bits))
    if tuple(sorted(p))==p and all(4+2*e+b<=19 for e,b in p):yield p
for k in (7,8,9):
 so=k*(19-k)-80
 out=set()
 for odds,evens in product(patterns(so,[0],k-2),patterns(11-so,[0,1,2],7)):
  a=odds+evens
  u=sum(e*(4*e+4*b-2) for e,b in a)
  if u<206:continue
  # Reflection intersections force difference lags. Only difference 40 can escape pair bound.
  for j in range(10):
   budget=u-210+2*j-g(2*j)
   if budget<0:continue
   edges=[]
   ok=True
   for i,(e,b) in enumerate(a):
    for h,(ee,bb) in enumerate(a[:i]):
     l=4+2*e+b+4+2*ee+bb-19
     if l<=5 or 2*g(l)<=budget:continue
     if l>2*j or (i<len(odds))!=(h<len(odds)) or i in edges or h in edges:
      ok=False;break
     edges.extend((i,h))
    if not ok:break
   if ok:out.add((odds,evens))
 print(k,len(out))
 for p in sorted(out): print(p)
