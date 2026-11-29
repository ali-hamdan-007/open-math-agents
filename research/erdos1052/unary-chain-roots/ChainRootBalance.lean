import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1
import ChainRootCertificates

namespace Erdos1052.ChainRoots

open Finset OMA.E1052.SeedTree

variable {a c K : ℕ} {S : Finset ℕ}

private theorem support_of_factor {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hc : ¬p ∣ c)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hd : p ∣ (2^a+1)*K*(∏ q ∈ S, (1+q))) : p ∈ S := by
  rw [bal] at hd
  have h2 : ¬p ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hbase : ¬p ∣ 2*(2^a*c) := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact h2 h
    · rcases hp.dvd_mul.mp h with h | h
      · exact h2 (hp.dvd_of_dvd_pow h)
      · exact hc h
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp
    ((hp.dvd_mul.mp hd).resolve_left hbase)
  exact ((Nat.prime_dvd_prime_iff_eq hp (pr q hq).1).mp hpq) ▸ hq

private theorem support_of_seed {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hc : ¬p ∣ c)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hd : p ∣ 2^a+1) : p ∈ S :=
  support_of_factor hp hodd hc pr bal (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)

private theorem support_of_shift {p q : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hc : ¬p ∣ c)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hq : q ∈ S) (hd : p ∣ 1+q) : p ∈ S :=
  support_of_factor hp hodd hc pr bal
    (dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun t => 1+t) hq)) _)

private theorem square_in_core {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (ha : 0 < a) (hc : c ≠ 0) (hK : K ≠ 0)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hseed : p^2 ∣ 2^a+1) : p ∣ c := by
  by_contra no
  have hd := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hseed
  have hs := support_of_seed hp hodd no pr bal hd
  have hv := (seed_source_exclusive ha hc hK hs pr bal hd).1
  have hl := (hp.pow_dvd_iff_le_factorization (by positivity : 2^a+1 ≠ 0)).mp hseed
  omega

/-- The roots 61 and 16381 force at least two of three other seed paths to
hit the core before reaching 7, unless 7 itself belongs to the core. -/
theorem seed_30_core_cuts (ha : 0 < a) (hc : c ≠ 0) (hK : K ≠ 0)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hd : 2^30+1 ∣ 2^a+1) :
    5 ∣ c ∧ (7 ∣ c ∨
      ((13 ∣ c ∨ 41 ∣ c) ∧
       (13 ∣ c ∨ 1321 ∣ c ∨ 661 ∣ c ∨ 331 ∣ c ∨ 83 ∣ c) ∧
       (41 ∣ c ∨ 1321 ∣ c ∨ 661 ∣ c ∨ 331 ∣ c ∨ 83 ∣ c))) := by
  refine ⟨square_in_core (by decide : Nat.Prime 5) (by decide) ha hc hK pr bal
    ((by decide : 5^2 ∣ 2^30+1).trans hd), ?_⟩
  by_cases h7 : 7 ∣ c
  · exact Or.inl h7
  apply Or.inr
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
  have d13 : 13 ∣ 2^a+1 := (by decide : 13 ∣ 2^30+1).trans hd
  have d41 : 41 ∣ 2^a+1 := (by decide : 41 ∣ 2^30+1).trans hd
  have d1321 : 1321 ∣ 2^a+1 := (by decide : 1321 ∣ 2^30+1).trans hd
  have path13 (h : ¬13 ∣ c) : 13 ∈ S ∧ reaches 13 7 := by
    have hs := support_of_seed (by decide : Nat.Prime 13) (by decide) h pr bal d13
    have leaf := support_of_shift (by decide : Nat.Prime 7) (by decide) h7 pr bal hs (by decide)
    exact ⟨hs, .single ⟨leaf, by decide, by decide⟩⟩
  have path41 (h : ¬41 ∣ c) : 41 ∈ S ∧ reaches 41 7 := by
    have hs := support_of_seed (by decide : Nat.Prime 41) (by decide) h pr bal d41
    have leaf := support_of_shift (by decide : Nat.Prime 7) (by decide) h7 pr bal hs (by decide)
    exact ⟨hs, .single ⟨leaf, by decide, by decide⟩⟩
  have path1321 (h1 : ¬1321 ∣ c) (h2 : ¬661 ∣ c) (h3 : ¬331 ∣ c) (h4 : ¬83 ∣ c) :
      1321 ∈ S ∧ reaches 1321 7 := by
    have hs := support_of_seed (by decide : Nat.Prime 1321) (by decide) h1 pr bal d1321
    have h661 := support_of_shift (by decide : Nat.Prime 661) (by decide) h2 pr bal hs (by decide)
    have h331 := support_of_shift (by decide : Nat.Prime 331) (by decide) h3 pr bal h661 (by decide)
    have h83 := support_of_shift (by decide : Nat.Prime 83) (by decide) h4 pr bal h331 (by decide)
    have leaf := support_of_shift (by decide : Nat.Prime 7) (by decide) h7 pr bal h83 (by decide)
    have p1 : reaches 1321 661 := .single ⟨h661, by decide, by decide⟩
    have p2 : reaches 1321 331 := p1.tail ⟨h331, by decide, by decide⟩
    have p3 : reaches 1321 83 := p2.tail ⟨h83, by decide, by decide⟩
    exact ⟨hs, p3.tail ⟨leaf, by decide, by decide⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra! bad
    obtain ⟨s13,p13⟩ := path13 bad.1
    obtain ⟨s41,p41⟩ := path41 bad.2
    have eq := registered_root_unique ha hc hK pr bal s13 s41 d13 d41 p13 p41
    omega
  · by_contra! bad
    obtain ⟨s13,p13⟩ := path13 bad.1
    obtain ⟨s1321,p1321⟩ := path1321 bad.2.1 bad.2.2.1 bad.2.2.2.1 bad.2.2.2.2
    have eq := registered_root_unique ha hc hK pr bal s13 s1321 d13 d1321 p13 p1321
    omega
  · by_contra! bad
    obtain ⟨s41,p41⟩ := path41 bad.1
    obtain ⟨s1321,p1321⟩ := path1321 bad.2.1 bad.2.2.1 bad.2.2.2.1 bad.2.2.2.2
    have eq := registered_root_unique ha hc hK pr bal s41 s1321 d41 d1321 p41 p1321
    omega

/-- The root 1048573 forces 5 or 29 into the core, since both divide the
fourteenth seed and 29 + 1 supplies another factor of 5. -/
theorem seed_14_core_cut (ha : 0 < a) (hc : c ≠ 0) (hK : K ≠ 0)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q))
    (hd : 2^14+1 ∣ 2^a+1) : 5 ∣ c ∨ 29 ∣ c := by
  by_contra! bad
  have d5 : 5 ∣ 2^a+1 := (by decide : 5 ∣ 2^14+1).trans hd
  have d29 : 29 ∣ 2^a+1 := (by decide : 29 ∣ 2^14+1).trans hd
  have s5 := support_of_seed (by decide : Nat.Prime 5) (by decide) bad.1 pr bal d5
  have s29 := support_of_seed (by decide : Nat.Prime 29) (by decide) bad.2 pr bal d29
  exact (seed_source_exclusive ha hc hK s5 pr bal d5).2.2 29 s29 (by decide)

/-- Consequences of the exact target balance for three specified seed roots. -/
theorem seed_root_core_restrictions (ha : 0 < a) (hc : Odd c)
    (pr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q)) :
    ((61 ∣ 2^a+1 ∨ 16381 ∣ 2^a+1) →
      5 ∣ c ∧ (7 ∣ c ∨
        ((13 ∣ c ∨ 41 ∣ c) ∧
         (13 ∣ c ∨ 1321 ∣ c ∨ 661 ∣ c ∨ 331 ∣ c ∨ 83 ∣ c) ∧
         (41 ∣ c ∨ 1321 ∣ c ∨ 661 ∣ c ∨ 331 ∣ c ∨ 83 ∣ c)))) ∧
    (1048573 ∣ 2^a+1 → 5 ∣ c ∨ 29 ∣ c) ∧
    (16381 ∣ 2^a+1 → 13 ∣ c) := by
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at bal
  have hk : (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => by positivity
  exact ⟨fun h => seed_30_core_cuts ha hc.pos.ne' hk pr bal (seed_30_dvd h),
    fun h => seed_14_core_cut ha hc.pos.ne' hk pr bal (seed_14_dvd h),
    fun h => square_in_core (by decide : Nat.Prime 13) (by decide) ha hc.pos.ne' hk pr bal
      ((by decide : 13^2 ∣ 2^78+1).trans (seed_78_dvd h))⟩

end Erdos1052.ChainRoots

#print axioms Erdos1052.ChainRoots.seed_root_core_restrictions
