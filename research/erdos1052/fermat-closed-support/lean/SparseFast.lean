import FastReplay
import Sparse

namespace FermatEnum

/-- Fast replay using sparse candidate rows, the bounded ternary budget and the
precomputed pure-tail allowance. -/
def sparseRun : ℕ → Finset ℕ → ℕ → Bool := fastRun sparseGenerate

theorem sparseRun_eq (fuel : ℕ) (K : Finset ℕ) (lower : ℕ) :
    sparseRun fuel K lower = run defaultCutoff fuel K lower :=
  fastRun_eq sparseGenerate sparseGenerate_eq fuel K lower

theorem boundedH2_of_sparseRun (fuel : ℕ) (h : sparseRun fuel ∅ 5 = true) : BoundedH2 :=
  boundedH2_of_fastRun sparseGenerate sparseGenerate_eq fuel h

/-- The same sparse evaluator certifies a proper subtree. -/
theorem sparseRun_sound (fuel : ℕ) (K : Finset ℕ) (lower : ℕ)
    (h : sparseRun fuel K lower = true) :
    ∀ S, Admissible S → (∀ q ∈ S, q < 2^96) →
      (243/128 : ℚ) - 1/2^79 ≤ stateMass S → stateMass S < 243/128 →
      K ⊆ S → (∀ q ∈ S, q ∉ K → lower ≤ q) → False :=
  run_sound defaultCutoff fuel K lower ((sparseRun_eq fuel K lower) ▸ h)

end FermatEnum

#print axioms FermatEnum.sparseRun_eq
#print axioms FermatEnum.boundedH2_of_sparseRun
#print axioms FermatEnum.sparseRun_sound
