# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-281713`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/281713](https://mathoverflow.net/questions/281713) (MathOverflow unanswered with comment heuristic (RaphaelB4); rigorous formalization)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_281713.lean`](lean/OMAStatements/S_mo_281713.lean)
- **Statement Author**: `@marcusbuffett` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_281713.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_281713.main` (`proof`)
- **Proof SHA-256**: `d427db0c54090a7ed6ac12d2d3b61003b3c12354c2a2c8d6b2945a7fc3a5c0a1`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_281713.lean`)

```lean
theorem main : ∀ (n : ℕ) (A B : Mat n) (ε : ℝ), 0 ≤ A → 0 ≤ B →
    ‖A‖ < 1 → ‖B‖ < 1 → 0 ≤ ε → ε < 1 →
    (1 - ε) • (1 - B) ≤ 1 - A → 1 - A ≤ (1 + ε) • (1 - B) →
    ∀ t : ℕ,
      let g := gamma (partialSum A t) (partialSum B t)
      let gTop := gamma (totalSum A) (totalSum B)
      IsLeast (scales (partialSum A t) (partialSum B t)) g ∧
      IsLeast (scales (totalSum A) (totalSum B)) gTop ∧
      (1 - ‖A‖ ^ (t + 1)) * gTop ≤ g ∧ g ≤ gTop / (1 - ‖B‖ ^ (t + 1)) := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_281713.main for PSD matrices with ||A||_2, ||B||_2 < 1.
- **Proof Technique Summary**: Two-sided multiplicative Loewner-order comparison and infimum attainability for truncated matrix Neumann series (390 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-281713.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_281713.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
