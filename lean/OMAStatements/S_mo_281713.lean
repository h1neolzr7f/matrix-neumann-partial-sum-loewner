import Mathlib

/-! Source: https://mathoverflow.net/questions/281713 -/

namespace OMA.S_mo_281713

open scoped MatrixOrder Matrix.Norms.L2Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def partialSum {n : ℕ} (A : Mat n) (t : ℕ) : Mat n :=
  ∑ k ∈ Finset.range (t + 1), A ^ k

noncomputable def totalSum {n : ℕ} (A : Mat n) : Mat n :=
  ∑' k : ℕ, A ^ k

def scales {n : ℕ} (A B : Mat n) : Set ℝ := {c | 1 ≤ c ∧ A ≤ c • B}

noncomputable def gamma {n : ℕ} (A B : Mat n) : ℝ := sInf (scales A B)

/-- The finite and infinite comparison factors have a two-sided multiplicative estimate. -/
theorem main : ∀ (n : ℕ) (A B : Mat n) (ε : ℝ), 0 ≤ A → 0 ≤ B →
    ‖A‖ < 1 → ‖B‖ < 1 → 0 ≤ ε → ε < 1 →
    (1 - ε) • (1 - B) ≤ 1 - A → 1 - A ≤ (1 + ε) • (1 - B) →
    ∀ t : ℕ,
      let g := gamma (partialSum A t) (partialSum B t)
      let gTop := gamma (totalSum A) (totalSum B)
      IsLeast (scales (partialSum A t) (partialSum B t)) g ∧
      IsLeast (scales (totalSum A) (totalSum B)) gTop ∧
      (1 - ‖A‖ ^ (t + 1)) * gTop ≤ g ∧ g ≤ gTop / (1 - ‖B‖ ^ (t + 1)) := by sorry

end OMA.S_mo_281713
