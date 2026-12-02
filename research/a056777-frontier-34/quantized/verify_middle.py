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
Y=s.symbols('Y')
# F(y), multiply standard normalization
G=s.expand(F.subs(d,Y-q)).subs({**subs,Y:Y/(u**4*v)})
G=s.Poly(G*u**20*v**5,u,H,J,Y).as_expr()
assert s.factor(G.subs({u:0,H:16,J:8})) == -8192*Y*(Y-16)
ring=s.QQ.poly_ring(v)
def coeffs(expr,N):
 pp=s.Poly(expr,u)
 return [ring.from_sympy(pp.nth(i)) for i in range(N+1)]
def mul(a,b):
 return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(len(a))]
def val(G,arrays,N):
 out=[ring.zero]*(N+1)
 for powers,c in s.Poly(G,u,H,J,Y).terms():
  i,*rest=powers
  if i>N:continue
  a=coeffs(c*u**i,N)
  for j,arr in zip(rest,arrays):
   for _ in range(j):a=mul(a,coeffs(arr,N))
  out=[x+y for x,y in zip(a,out)]
 return out[-1].as_expr()
Hp=s.sympify(16); Jp=s.sympify(8); Yp=s.sympify(16)
der=s.diff(G,Y).subs({u:0,H:16,J:8,Y:16})
for i in range(1,11):
 hv,jv=-jac.inv()*s.Matrix([val(e,[Hp,Jp,Yp],i) for e in [f,g]])
 Hp+=s.factor(hv)*u**i; Jp+=s.factor(jv)*u**i
 yv=s.factor(-val(G,[Hp,Jp,Yp],i)/der)
 Yp+=yv*u**i
W=s.Poly(s.expand(Yp-Hp+u*Jp/2+u**2+v*u**4/2),u)
expected = [0, 0, 0, 0, 0, -3*v/16, -9*v/64, -29*v/256,
            v*(68*v-49)/512, v*(450*v-169)/2048]
assert all(s.expand(W.nth(i)-value) == 0 for i, value in enumerate(expected))
w=s.symbols('w')
# variable w=K²/d, u=wv; M=W/(v²u⁴)
M=s.series(sum(W.nth(i)*w**(i-4)*v**(i-6) for i in range(5,11)),v,0,5).removeO().expand()
print('M',s.collect(M,v))
# put b=d/K², so w=1/b; solve b(v) with b0=C
C=s.symbols('C', positive=True)
B=C
for i in range(1,4):
 coeff=s.factor(s.series(M.subs(w,1/B),v,0,i+1).removeO().coeff(v,i))
 B+=s.factor(-coeff*(16*C**2)/3)*v**i
 print('B',i,s.factor(B.coeff(v,i)),flush=True)

assert s.simplify(B-C-3*v/4-v**2/(24*C)+v**3/(192*C**2))==0
