import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    19∣m → 31∣m → (¬113∣k) → k≤K

def H2 : Prop :=
  ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    19∣m → 31∣m → ¬113∣k

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1.H2 := by
  rintro ⟨K,residual⟩ exclusion
  refine ⟨K,?_⟩
  intro k m a ha hk fermat perfect repeated eleven gone shape sieve pair h19 h31
  exact residual k m a ha hk fermat perfect repeated eleven gone shape sieve pair h19 h31
    (exclusion k m a ha hk fermat perfect repeated eleven gone shape sieve pair h19 h31)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H2_R1
