"""Check the valuation of the exceptional level-23 Fermat divisor."""
z = 167772161
exp = 1 << 23
residue = (pow(2, exp, z*z) + 1) % (z*z)
assert 0 < residue < z*z
assert residue % z == 0
print(f'F_23 modulo {z}^2 = {residue} = {residue//z} * {z}')
print('v_z(F_23) = 1')
