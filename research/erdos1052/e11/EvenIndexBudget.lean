import ErasedTwoBalance
import Mathlib.Data.Nat.ModEq

/-! Exact ternary cost and both normalized binary residues for an even index. -/
namespace FermatPredecessorIndex
open Finset

private theorem modular_power {x m P r N : ℕ} (rem : m%P=r)
    (period : x^P ≡ 1 [MOD N]) : x^m ≡ x^r [MOD N] := by
  have decomp : m=P*(m/P)+r := by
    rw [←rem,add_comm]
    exact (Nat.mod_add_div m P).symm
  conv_lhs => rw [decomp,pow_add,pow_mul]
  simpa only [one_pow,one_mul] using (period.pow (m/P)).mul_right (x^r)

/-- At an even index with 6 not dividing it, the source is 9 or 18 modulo 27. -/
theorem even_source_residues {k a : ℕ} (index : 0<k) (even : 2∣k) (notSix : ¬6∣k)
    (shape : a+1=2^k) :
    (k%6=2 ∧ (2^a+1)%27=9) ∨ (k%6=4 ∧ (2^a+1)%27=18) := by
  have two : 2∣2^k := dvd_pow_self 2 index.ne'
  have odd : a%2=1 := by omega
  rcases (show k%6=2 ∨ k%6=4 by omega) with h|h
  · left
    refine ⟨h,?_⟩
    have am := modular_power h (by decide : (2:ℕ)^6 ≡ 1 [MOD 9])
    change 2^k%9=4 at am
    have ar : a%18=3 := by omega
    have xx := modular_power ar (by decide : (2:ℕ)^18 ≡ 1 [MOD 27])
    change 2^a%27=8 at xx
    omega
  · right
    refine ⟨h,?_⟩
    have am := modular_power h (by decide : (2:ℕ)^6 ≡ 1 [MOD 9])
    change 2^k%9=7 at am
    have ar : a%18=15 := by omega
    have xx := modular_power ar (by decide : (2:ℕ)^18 ≡ 1 [MOD 27])
    change 2^a%27=17 at xx
    omega

/-- The k=4 modulo 6 source remaining after division by nine is negative modulo three. -/
theorem normalized_source_negative {k a : ℕ} (index : 0<k) (even : 2∣k) (notSix : ¬6∣k)
    (shape : a+1=2^k) (classFour : k%6=4) : ((2^a+1)/9)%3=2 := by
  have res := even_source_residues index even notSix shape
  omega

/-- The ternary successor valuation in the full normalized set is exactly six. -/
theorem even_six {a k : ℕ} {Q : Finset ℕ} (index : 0<k) (even : 2∣k) (notSix : ¬6∣k)
    (shape : a+1=2^k) (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏p∈Q,(p+1))=2^(a+1)*6561*(∏p∈Q,p)) :
    (∑p∈Q,(p+1).factorization 3)=6 := by
  have res := even_source_residues index even notSix shape
  have lo : 2≤(2^a+1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (2^a))).mp
      (show 9∣2^a+1 by omega)
  have hi : ¬3≤(2^a+1).factorization 3 := fun h =>
    (show ¬27∣2^a+1 by omega) ((Nat.prime_three.pow_dvd_iff_le_factorization
      (Nat.succ_ne_zero (2^a))).mpr h)
  have seed : (2^a+1).factorization 3=2 := by omega
  have pzero (p : ℕ) (hp : p∈Q) : p.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd fun d => (valid p hp).2.2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (valid p hp).1).mp d).symm
  have two : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d))
  have pn (p : ℕ) (hp : p∈Q) : p≠0 := (valid p hp).1.ne_zero
  have ps (p : ℕ) (_ : p∈Q) : p+1≠0 := Nat.succ_ne_zero p
  have v := congrArg (fun n : ℕ => n.factorization 3) E
  change ((2^a+1)*8192*(∏p∈Q,(p+1))).factorization 3 =
    (2^(a+1)*6561*(∏p∈Q,p)).factorization 3 at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr ps),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,seed,
    show Nat.factorization 8192 3=0 by decide +kernel, Nat.factorization_prod_apply ps,
    Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr pn),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,two,
    show Nat.factorization 6561 3=8 by decide +kernel,
    Nat.factorization_prod_apply pn,sum_eq_zero pzero] at v
  omega

end FermatPredecessorIndex
#print axioms FermatPredecessorIndex.normalized_source_negative
#print axioms FermatPredecessorIndex.even_six
