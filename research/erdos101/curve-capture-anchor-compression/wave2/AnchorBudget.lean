import Mathlib.Tactic

namespace Erdos101CurveCapture

/-- The two roles occupying at most one half of the anchors already give
the necessary parameter inequality. Quantities are real cardinalities. -/
theorem anchorBudget {n s C g M u v h j : ℝ}
    (hn : 0 < n) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hd : n^2 ≤ s*g) (hg : g ≤ h*j)
    (hb : M^2 ≤ C*n) (hsmall : 2*(u+v) ≤ M)
    (h0 : 8*h ≤ 3*u^2) (h1 : 8*j ≤ 3*v^2) :
    16384 ≤ 9*s*C^2 := by
  have ha := mul_self_le_mul_self (show 0 ≤ 2*(u+v) by positivity) hsmall
  have hp : 16*(u*v) ≤ M^2 := by nlinarith [sq_nonneg (u-v)]
  have hpp := mul_self_le_mul_self (show 0 ≤ 16*(u*v) by positivity) hp
  have hhh := mul_le_mul h0 h1 (show 0 ≤ 8*j by positivity) (show 0 ≤ 3*u^2 by positivity)
  have hgg : 16384*g ≤ 9*(M^2)^2 := by nlinarith
  have hbb := mul_self_le_mul_self (sq_nonneg M) hb
  have bound : 16384*(n^2) ≤ (9*s*C^2)*(n^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hgg hs, mul_le_mul_of_nonneg_left hbb hs]
  exact (le_of_mul_le_mul_right bound (sq_pos_of_pos hn))

end Erdos101CurveCapture
