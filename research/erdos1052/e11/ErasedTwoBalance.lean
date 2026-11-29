import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The exact binary valuation recovers the index from the erased support. -/
namespace FermatPredecessorIndex
open Finset

/-- The normalized successor product has a prescribed total binary valuation. -/
theorem two_balance {a : ℕ} {Q : Finset ℕ} (apos : 0<a)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p)) :
    13 + (∑p∈Q,(p+1).factorization 2) = a+1 := by
  have divis : 2∣2^a := dvd_pow_self 2 apos.ne'
  have seed : (2^a+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have pzero (p : ℕ) (hp : p∈Q) : p.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd fun d => (valid p hp).2.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (valid p hp).1).mp d).symm
  have pn (p : ℕ) (hp : p∈Q) : p≠0 := (valid p hp).1.ne_zero
  have ps (p : ℕ) (_ : p∈Q) : p+1≠0 := Nat.succ_ne_zero p
  have v := congrArg (fun n : ℕ => n.factorization 2) E
  change ((2^a+1)*8192*(∏p∈Q,(p+1))).factorization 2 =
    (2^(a+1)*6561*(∏p∈Q,p)).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr ps),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,seed,
    show Nat.factorization 8192 2=13 by decide +kernel, Nat.factorization_prod_apply ps,
    Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr pn),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,show Nat.factorization 6561 2=0 by decide +kernel,
    Nat.factorization_prod_apply pn,sum_eq_zero pzero] at v
  omega

private theorem seed_two_cost {p : ℕ} (h : p%8=1 ∨ p%8=3) :
    1≤(p+1).factorization 2 ∧ (p+1).factorization 2≤2 := by
  have pay := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p)
    (show 2∣p+1 by omega)
  have nobig : ¬3≤(p+1).factorization 2 := by
    intro big
    have bad := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr big
    change 8∣p+1 at bad
    omega
  exact ⟨pay,by omega⟩

/-- Exact binary balance after deleting two distinct source vertices. -/
theorem erased_two_balance {a z w : ℕ} {Q : Finset ℕ} (apos : 0<a)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p))
    (zm : z∈Q) (wm : w∈Q) (zw : z≠w) :
    a+1=13+(∑p∈((Q.erase z).erase w),(p+1).factorization 2)+
      (z+1).factorization 2+(w+1).factorization 2 := by
  have eq := two_balance apos valid E
  have s1 := sum_erase_add Q (fun x : ℕ => (x+1).factorization 2) zm
  have s2 := sum_erase_add (Q.erase z) (fun x : ℕ => (x+1).factorization 2)
    (mem_erase.mpr ⟨zw.symm,wm⟩)
  omega

/-- At most three integers can equal 2^k after erasing the two binary roots.
The root residues are the conclusion of the published source_mod_eight theorem. -/
theorem erased_index_candidates {a k z w : ℕ} {Q : Finset ℕ} (apos : 0<a)
    (shape : a+1=2^k) (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p))
    (zm : z∈Q) (wm : w∈Q) (zw : z≠w)
    (zr : z%8=1 ∨ z%8=3) (wr : w%8=1 ∨ w%8=3) :
    let A := ∑p∈((Q.erase z).erase w),(p+1).factorization 2
    2^k=A+15 ∨ 2^k=A+16 ∨ 2^k=A+17 := by
  dsimp only
  have eq := erased_two_balance apos valid E zm wm zw
  have zc := seed_two_cost zr
  have wc := seed_two_cost wr
  omega

/-- The exact finite post-erasure witness certified by verify_window_model.py. -/
def windowSupport : Finset ℕ := {5,11,19,23,31,37,43,73,127,367,733,3967,5503,6143,7933,8191,9343,24571,131071,524287,562943,1048447,1048573,2096893,2251771,18014167,67108351,532610821,536866807,2147483647,2885156863,206116487167,4363147845631,21543214371967,70368206127103,139620731060191,6050595174612997}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem window_support_two_cost :
    (∑p∈windowSupport,(p+1).factorization 2)=264 := by decide +kernel

/-- No binary exponent gives a predecessor for this admissible clipped support. -/
theorem window_support_no_completion {a k z w : ℕ} {Q : Finset ℕ} (apos : 0<a)
    (shape : a+1=2^k) (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p))
    (zm : z∈Q) (wm : w∈Q) (zw : z≠w)
    (zr : z%8=1 ∨ z%8=3) (wr : w%8=1 ∨ w%8=3)
    (fixed : (Q.erase z).erase w=windowSupport) : False := by
  have cand := erased_index_candidates apos shape valid E zm wm zw zr wr
  dsimp only at cand
  rw [fixed,window_support_two_cost] at cand
  by_cases small : k≤8
  · have lo := Nat.pow_le_pow_right (n:=2) (by decide) small
    norm_num at lo
    omega
  · have hi := Nat.pow_le_pow_right (n:=2) (by decide) (show 9≤k by omega)
    norm_num at hi
    omega

end FermatPredecessorIndex

#print axioms FermatPredecessorIndex.erased_index_candidates

#print axioms FermatPredecessorIndex.window_support_no_completion
