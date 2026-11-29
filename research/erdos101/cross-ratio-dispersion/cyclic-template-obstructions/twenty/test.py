from functools import lru_cache
from collections import Counter
def g(x): return (x-4)*(x-5)
@lru_cache(None)
def pats(total,cap,bmax,lo=(1,0)):
 if total==0:return [()]
 return [((e,b),)+rest for e in range(lo[0],min(total,cap)+1)
         for b in range(bmax+1) if (e,b)>=lo and 4+2*e+b<=20
         for rest in pats(total-e,cap,bmax,(e,b))]
def check(m):
 s=190-2*m
 splits=[(None,0)] if m%2 else [(k,k*(20-k)-m) for k in range(11) if 0<=k*(20-k)-m<=s]
 out=[]
 for k,so in splits:
  for odds in pats(so,k-2 if k else 0,0):
   for evens in pats(s-so,8,1 if m%2 else 2):
    a=odds+evens
    E=sum(e*(4*e+4*b-2) for e,b in a)
    if E<240-(4 if m%2==0 else 0):continue
    size=[4+2*e+b for e,b in a]
    for j in ([0] if m%2 else range(11)):
     B=E-240+(0 if m%2 else 2*j-g(2*j))
     if B<0:continue
     used=set()
     ok=True
     for i in range(len(a)):
      for h in range(i):
       L=size[i]+size[h]-20
       if L<=5 or 2*g(L)<=B:continue
       if m%2 or L>2*j or ((i<len(odds))!=(h<len(odds)))!=(m//2%2==1) or i in used or h in used:
        ok=False;break
       used.update((i,h))
      if not ok:break
     if ok:
      out.append((k,odds,evens,max(size)));break
 return out
if __name__=='__main__':
 for m in range(88,92):
  out=check(m)
  print(m,Counter(row[-1] for row in out))
  with open(f'patterns{m}.tsv','w') as f:
   for row in out:print(*row,sep='\t',file=f)
