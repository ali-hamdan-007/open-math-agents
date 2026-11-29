from fractions import Fraction as F

Q = 125
z = F(14599,100000)
# 13/sqrt(37)-2 < .13719, and the constant correction for q>=Q is <1.1
assert 169 < 37*(2+F(13719,100000))**2
assert 169*(F(1,2)+F(3,8*Q))**2 < 37*F(11,10)**2
assert z == F(13719,100000)+F(11,10*Q)
# Isolate the radical on each side before squaring.
c = 1+F(1,Q)
w = F(194,1000)-z*c*c-z*z/2
assert w>0 and w*w > c*c*z/Q
w = 1-F(5,Q)-4*F(195,1000)
assert w>0 and w*w > F(4,Q)
print('q>=125: repair upper bound <0.194 q^2, overlap lower bound >0.195 q^2')
