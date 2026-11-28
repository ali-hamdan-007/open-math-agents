import Lean.Elab.Tactic.Omega

namespace Graph189UniformExteriorArithmetic

theorem two_connected_core {k q m n c : Nat} (lo : 7 ≤ k) (half : k ≤ 2*q)
    (large : 2*q ≤ m) (cy : 2*q ≤ c) (span : m + 2*c + 2*((c+1)/2) + 5 ≤ n)
    (ord : n ≤ 5*k-5) (core : 3*q+3 ≤ 2*k → ∃ e ≤ 1,
      let t := 2*k-(3*q+1)+e
      m+t+(t+1)*(q+1-e)+2 ≤ n) : False := by
  have dense : 3*q+3 ≤ 2*k := by omega
  obtain ⟨e, small, bound⟩ := core dense
  let t := 2*k-(3*q+1)+e
  change m+t+(t+1)*(q+1-e)+2 ≤ n at bound
  have eqn : t+3*q+1 = 2*k+e := by dsimp [t]; omega
  by_cases many : 7 ≤ t
  · have prod := Nat.mul_le_mul (show 8 ≤ t+1 by omega) (show q ≤ q+1-e by omega)
    omega
  have cases : t=4 ∨ t=5 ∨ t=6 := by omega
  rcases cases with h|h|h <;> rw [h] at bound eqn <;> omega

theorem large_leaf {k q m n c s : Nat} (lo : 7 ≤ k)
    (half : k ≤ 2*q) (leaf : 2*q+(k+1)/2 ≤ m+1) (cycle : 2*q ≤ c+1)
    (links : m+2*c+2*((c+1)/2)+5 ≤ n) (ord : n ≤ 5*k-5)
    (core : 3*q+3 ≤ 2*k → m+s+(s+1)*q ≤ n ∧ 2*k ≤ s+3*q+1) : False := by
  have dense : 3*q+3 ≤ 2*k := by omega
  obtain ⟨bound, minLength⟩ := core dense
  by_cases many : 7 ≤ s
  · have prod := Nat.mul_le_mul_right q (show 8 ≤ s+1 by omega)
    omega
  have len : s=6 := by omega
  subst s; omega

theorem short_leaf_product {k d : Nat} (lo : 7 ≤ k) (half : k ≤ 2*d)
    (small : d+2 < k) :
    5*k-5 < d+1+(k+1)/2+(k-d)+(k-d+1)*d+2*(1+(k+1)/2) := by
  by_cases wide : 4 ≤ k-d
  · have prod := Nat.mul_le_mul_right d (show 5 ≤ k-d+1 by omega)
    omega
  have width : k-d = 3 := by omega
  rw [width]
  omega

end Graph189UniformExteriorArithmetic
#print axioms Graph189UniformExteriorArithmetic.two_connected_core
#print axioms Graph189UniformExteriorArithmetic.large_leaf
#print axioms Graph189UniformExteriorArithmetic.short_leaf_product
