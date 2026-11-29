from math import gcd,lcm
M=57
def order(a):
 return next(i for i in range(1,37) if pow(a,i,M)==1)
for x in range(1,M):
 if gcd(x,M)!=1 or x in (26,46,49,50):continue
 T=lcm(2,57,order(x))
 zs=[]
 for a in range(69):
  for b in range(T+1):
   P=pow(46,a,M)*pow(x,b,M)%M; U=(a*pow(46,-1,M)+b*pow(x,-1,M))%M
   if (a+b)%2==0 and P==1 and U==7:zs.append((a+b,b,a))
 print(x,order(x),T,min(zs) if zs else None)
