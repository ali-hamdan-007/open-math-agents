"""Exact polynomial checks for the uniform expansion. Run with Python and SymPy."""
import sympy as s
p,q,d,K,t,u,v,H,J=s.symbols("p q d K t u v H J")
A=p**2+p-1
h=A+2
x=q+d
F=2*x**3-(h*(q+1)+2*p**3)*x**2+(2*p**4+2*p**3*q+h*(q+1)-2)*x-2*p**4*q-24
R=-(4*d**2+6*d)*p-4*d*p*q+2*d*q**2+4*d**2*q+2*d**3+4*d-24
subs={p:H/(u**4*v),q:J/(u**3*v),d:1/(u*v),K:1/v}
f=s.Poly(s.expand(F).subs(subs)*u**17*v**5,u,v,H,J)
g=s.Poly(s.expand(R+2*A*K).subs(subs)*u**8*v**3,u,v,H,J)
f,g=f.as_expr(),g.as_expr()
initial=[s.factor(e.subs(u,0)) for e in [f,g]]
assert initial==[H**2*(2*H**2-J**3),2*H*(H-2*J)]
jac=s.Matrix(initial).jacobian([H,J]).subs({H:16,J:8})
assert jac.det()==524288
h4=16-20*u+6*u**2-(1-36*v)*u**3/4-(1+4*v)*u**4/16
j4=8-8*u+u**2/2+3*v*u**3-(1-24*v)*u**4/32
h4 -= 3*(1-20*v)*u**5/64+(5-116*v+184*v**2)*u**6/128
j4 -= (1-22*v)*u**5/32+(7-160*v+184*v**2)*u**6/256
for e in [f,g]:
 # Evaluate truncated polynomials using the quotient ring modulo u^7.
 ring=s.QQ.poly_ring(v)
 def coeffs(expr):
  poly=s.Poly(expr,u)
  return [ring.from_sympy(poly.nth(i)) for i in range(7)]
 def mul(a,b):
  return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(7)]
 a,b=coeffs(h4),coeffs(j4)
 out=[ring.zero]*7
 for (i,j,k),c in s.Poly(e,u,H,J).terms():
  if i>=7: continue
  term=coeffs(c*u**i)
  for m in range(j): term=mul(term,a)
  for m in range(k): term=mul(term,b)
  out=[x+y for x,y in zip(out,term)]
 assert not any(out)
print("Normalized equations, Jacobian and Taylor coefficients verified.")
