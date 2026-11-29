import E11PairedIndex113
open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1
def H2 : Prop :=
  ∃ K : ℕ, ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    19∣m → 31∣m → k≤K

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1

/-- The paired-source predecessor with multiples of 113 removed. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    19∣m → 31∣m → (¬113∣k) → k≤K

theorem main
    (strip : ∀ (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1),
    ∃ Q : Finset ℕ, (∀q∈Q,q∣n) ∧ (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧ 5∈Q ∧ 11∈Q ∧ Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ) ∧
      (2^(padicValNat 2 n)+1)*8192*(∏q∈Q,(q+1))=
        2^(padicValNat 2 n+1)*6561*(∏q∈Q,q))
    (fiveDvd : ∀ m : ℕ, Erdos1052.IsUnitaryPerfect m →
      (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) → m.factorization 3=11 → 5∣m) : H1 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1.H2 := by
  rintro ⟨K,residual⟩
  refine ⟨K,?_⟩
  intro k m a ha hk fermat perfect repeated eleven gone shape sieve pair h19 h31
  apply residual k m a ha hk fermat perfect repeated eleven gone shape sieve pair h19 h31
  have two : 2∣2^k := dvd_pow_self 2 (by omega : k≠0)
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨Q,_,valid,five,elevenMem,_,E⟩ :=
    strip m perfect repeated eleven
      (fiveDvd m perfect repeated eleven) (ha ▸ Nat.odd_iff.mp odd)
  rw [←ha] at E
  obtain ⟨z,w,zp,wp,zw,zs,ws,zc,wc,zb,wb⟩ := pair
  exact FermatPredecessorIndex.not_113_of_pair shape odd valid five elevenMem E
    zp wp zw zs ws zc wc zb wb

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1.main
