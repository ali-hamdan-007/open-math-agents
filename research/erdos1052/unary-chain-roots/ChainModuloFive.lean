import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

namespace Erdos1052.ChainRoots

private theorem pow_two_mod_five (k : ℕ) : (2^k : ℕ) % 5 = (2^(k%4) : ℕ) % 5 := by
  have period (j : ℕ) : ((2:ℕ)^4)^j % 5 = 1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Nat.mul_mod]
  rw [period, mul_one, Nat.mod_mod]

private theorem odd_power_mod_five {k : ℕ} (odd : Odd k) :
    ((2^k : ℕ) % 5 = 2 ∧ k%4=1) ∨ ((2^k : ℕ) % 5 = 3 ∧ k%4=3) := by
  have hk : k%4=1 ∨ k%4=3 := by
    obtain ⟨j, hj⟩ := odd
    omega
  rw [pow_two_mod_five]
  rcases hk with h | h
  · left
    simp [h]
  · right
    simp [h]

/-- Listed from leaf to root, 3 modulo 4 can occur at most once as a
nonterminal shift exponent, immediately below the root. A chain of at
least two edges also has leaf exponent 1 modulo 4. -/
theorem chain_shifts_mod_four {n k : ℕ} {p e : ℕ → ℕ}
    (hn : 0 < n) (hk : Odd k) (hleaf : 1+p 0 = 2^k)
    (hprime : ∀ i ≤ n, (p i).Prime ∧ 5 < p i)
    (hodd : ∀ i < n, Odd (e i))
    (hstep : ∀ i < n, 1+p (i+1) = 2^(e i)*p i)
    (htop : e (n-1)=1) :
    (∀ i < n, e i % 4 = 1 ∨ (e i % 4 = 3 ∧ i+2=n)) ∧
      (1 < n → k%4=1) := by
  have nonzero (i : ℕ) (hi : i≤n) : p i%5≠0 := by
    intro h
    have hd : 5 ∣ p i := Nat.dvd_of_mod_eq_zero h
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (hprime i hi).1).mp hd
    have hl := (hprime i hi).2
    omega
  have leaf (h : (2^k : ℕ)%5 = 2 ∨ (2^k : ℕ)%5 = 3) :
      p 0%5=1 ∨ p 0%5=2 := by
    have he := congrArg (fun x : ℕ => x%5) hleaf
    rw [Nat.add_mod] at he
    omega
  have hleaf' := leaf ((odd_power_mod_five hk).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have trans (i : ℕ) (hi : i < n) :
      ((1+p (i+1)%5)%5) = (((2^(e i) : ℕ)%5)*(p i%5))%5 := by
    have he := congrArg (fun x : ℕ => x%5) (hstep i hi)
    rw [Nat.add_mod, Nat.mul_mod] at he
    exact he
  have small (i : ℕ) (hi : i ≤ n) : p i%5=1 ∨ p i%5=2 ∨ p i%5=3 := by
    induction i with
    | zero => exact hleaf'.elim Or.inl (fun h => Or.inr (Or.inl h))
    | succ i ih =>
      have ht := trans i (by omega)
      have hne := nonzero (i+1) hi
      rcases odd_power_mod_five (hodd i (by omega)) with he | he <;> rw [he.1] at ht
      all_goals
        rcases ih (by omega) with h | h | h <;> rw [h] at ht <;> norm_num1 at ht <;> omega
  have stuck (i : ℕ) (hi : i<n) (hp : p i%5=3) : p (i+1)%5=3 := by
    have ht := trans i hi
    have hne := nonzero (i+1) (by omega)
    rcases odd_power_mod_five (hodd i hi) with e | e <;>
      rw [e.1,hp] at ht <;> norm_num1 at ht <;> omega
  have no_three (i : ℕ) (hi : i<n) : p i%5≠3 := by
    intro hp
    have run (j : ℕ) (hj : i+j < n) : p (i+j)%5=3 := by
      induction j with
      | zero => simpa using hp
      | succ j ih =>
        exact stuck (i+j) (by omega) (ih (by omega))
    have last := run (n-1-i) (by omega)
    have j : i+(n-1-i)=n-1 := by omega
    rw [j] at last
    have ht := trans (n-1) (by omega)
    rw [htop,last,show n-1+1=n by omega] at ht
    norm_num1 at ht
    have hne := nonzero n le_rfl
    omega
  have from_two (i : ℕ) (hi : i<n) (h2 : p i%5=2) : i+1=n := by
    have ht := trans i hi
    have hne := nonzero (i+1) (by omega)
    rcases odd_power_mod_five (hodd i hi) with e | e <;>
      rw [e.1,h2] at ht <;> norm_num1 at ht
    · by_contra! h
      exact no_three (i+1) (by omega) (by omega)
    · omega
  constructor
  · intro i hi
    rcases odd_power_mod_five (hodd i hi) with e3 | e3
    · exact Or.inl e3.2
    apply Or.inr
    refine ⟨e3.2, ?_⟩
    have hbefore : i+1<n := by
      by_contra! h
      have eq : i=n-1 := by omega
      rw [eq,htop] at e3
      norm_num at e3
    have hp := small i (by omega)
    have ht := trans i hi
    rw [e3.1] at ht
    rcases hp with h | h | h
    · have next : p (i+1)%5=2 := by rw [h] at ht; norm_num1 at ht; omega
      have := from_two (i+1) hbefore next
      omega
    · have hne := nonzero (i+1) (by omega)
      rw [h] at ht
      norm_num1 at ht
      omega
    · exact (no_three i hi h).elim
  · intro hlong
    rcases odd_power_mod_five hk with h | h
    · exact h.2
    have he := congrArg (fun x : ℕ => x%5) hleaf
    rw [Nat.add_mod, h.1] at he
    have eq := from_two 0 hn (by omega)
    omega

end Erdos1052.ChainRoots

#print axioms Erdos1052.ChainRoots.chain_shifts_mod_four
