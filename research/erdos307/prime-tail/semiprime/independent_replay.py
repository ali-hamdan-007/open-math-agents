from sympy import primerange
from math import prod
qs=list(primerange(3,16000))
m=1412
P=prod(qs[:m]); S=sum(P//q for q in qs[:m]); P0=prod(qs[:17])
num=S*P0-2*(P0-2)*P; den=P*P0
core=[q for q in qs[:m] if (qs[m]-q)*den>num*q*qs[m]]
cap=den*qs[m-1]//(den-num*qs[m-1])
R=prod(core)
# Reconstruct the least residue independently prime by prime
u,h=0,1
for q in core:
 wanted=-4*pow(R//q,-1,q)%q
 u+=h*((wanted-u)*pow(h,-1,q)%q)
 h*=q
print(len(core),core[-1],cap,R.bit_length(),u.bit_length(),pow(cap,m-len(core)).bit_length())
assert pow(cap,m-len(core))<u<R
