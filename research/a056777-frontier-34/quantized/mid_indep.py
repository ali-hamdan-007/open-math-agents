import sympy as s
u,v,H,J,Y=s.symbols('u v H J Y')
p=H/(u**4*v);q=J/(u**3*v);d=1/(u*v);x=q+d;A=p*p+p-1
e1=(A+2)*(q+1)/2+p**3;e2=p**4+p**3*q+(A+2)*(q+1)/2-1;e3=p**4*q+12
root=(x**3-e1*x**2+e2*x-e3)*2
rem=-(4*d**2+6*d)*p-4*d*p*q+2*d*q**2+4*d**2*q+2*d**3+4*d-24
mid=u**8*v**2*Y**2-u**12*v**3*(e1-x)*Y+u**16*v**4*(e2-x*(e1-x))
eq=[s.Poly(s.expand(z),u,H,J,Y) for z in [root*u**17*v**5,(rem+2*A/v)*u**8*v**3,mid]]
zero={u:0,H:16,J:8,Y:16}
jac=s.Matrix([e.as_expr() for e in eq]).jacobian([H,J,Y]).subs(zero)
print(jac,flush=True)
# Kronecker coefficient extraction in dimension 3, apply Newton coefficient by coefficient
series=[[s.Integer(16)],[s.Integer(8)],[s.Integer(16)]]
from functools import lru_cache
for n in range(1,10):
 @lru_cache(None)
 def coeff(i,j,k,r):
  if r<0:return 0
  if i+j+k==0:return int(r==0)
  ex=[i,j,k]; pos=next(l for l,z in enumerate(ex) if z);ex[pos]-=1
  return s.expand(sum(a*coeff(*ex,r-l) for l,a in enumerate(series[pos]) if l<=r))
 rhs=s.Matrix([sum(c*coeff(i,j,k,n-t) for (t,i,j,k),c in e.terms()) for e in eq])
 update=(-jac.inv()*rhs).applyfunc(s.factor)
 for a,b in zip(series,update):a.append(b)
 wh=s.factor(series[2][n]-series[0][n]+series[1][n-1]/2+(1 if n==2 else v/2 if n==4 else 0))
 print(n,wh)
