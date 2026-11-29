from itertools import combinations
def parts(n,maximum):
 if n==0:yield []
 for v in range(1,min(n,maximum)+1):
  for tail in parts(n-v,v):yield [v]+tail
def marks(parts):
 if not parts:yield []
 else:
  for b in range(3):
   if 4+2*parts[0]+b<=19:
    for tail in marks(parts[1:]):yield [b]+tail
def ok(rows):
 u=sum(e*(4*e+4*b-2) for e,b,_ in rows)
 for midpoint in range(0,19,2):
  residual=u-210+midpoint-(midpoint-4)*(midpoint-5)
  if residual<0:continue
  mandatory=[]
  for i,j in combinations(range(len(rows)),2):
   ei,bi,pi=rows[i];ej,bj,pj=rows[j]
   v=max(5,2*(ei+ej)+bi+bj-11)
   if 2*(v-4)*(v-5)>residual:
    if pi!=pj or v>midpoint:break
    mandatory+= [i,j]
  else:
   if len(set(mandatory))==len(mandatory):return True
 return False
for k in range(10):
 excess=k*(19-k)-80
 result=set()
 for odd in parts(excess,k-2):
  for even in parts(11-excess,7):
   for b in marks(even):
    r=[(e,0,1) for e in odd]+[(e,x,0) for e,x in zip(even,b)]
    if ok(r):result.add(tuple(sorted(r)))
 print(k,sorted(result))
