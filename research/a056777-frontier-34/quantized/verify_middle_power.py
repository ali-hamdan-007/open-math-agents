"""Verify the inverse used in middle-power-gap.md."""
import sympy as s
u=s.symbols('u')
h=3*u/16+9*u**2/64+29*u**3/256+49*u**4/512
reciprocal=3/(16*h)+s.Rational(3,4)+2*h/9-4*h**2/27
assert s.series(reciprocal-1/u,u,0,3).removeO().expand()==0
possible={2*i*i%9 for i in range(9)}
assert possible=={0,2,5,8}
assert min(n for n in range(1,37) if n%4==3 and n%9 in possible)==11
print("Inverse expansion and integer residues verified.")
