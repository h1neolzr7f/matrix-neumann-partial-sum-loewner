# Two-Sided Multiplicative Loewner-Order Comparison for Truncated Matrix Neumann Series

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/matrix-neumann-partial-sum-loewner/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/matrix-neumann-partial-sum-loewner/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24773003.svg)](https://doi.org/10.5281/zenodo.24773003)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 281713](https://mathoverflow.net/questions/281713) (posed by `Daniel86`, September 21, 2017; comment discussion by `RaphaelB4` and `user100927`; formalized in Lean 4 by `@marcusbuffett` as `OMA.S_mo_281713.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_281713.lean`](lean/OMAStatements/S_mo_281713.lean) (third-party frozen statement by `@marcusbuffett`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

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

## Main Result

We formally prove `OMA.S_mo_281713.main` (`OMA.solution`) in Lean 4 for arbitrary positive semidefinite complex Hermitian matrices $0 \preceq A, B \in \mathcal{M}_n(\mathbb{C})$ with $\ell^2$ operator norms $\|A\|_2 < 1$ and $\|B\|_2 < 1$:

- **Truncated & Infinite Matrix Neumann Series:** $A_t = \sum_{k=0}^t A^k$, $B_t = \sum_{k=0}^t B^k$, $A_\infty = \sum_{k=0}^\infty A^k = (I - A)^{-1}$, $B_\infty = (I - B)^{-1}$.
- **Optimal Loewner Comparison Factors:** $g_t = \inf\{c \ge 1 : A_t \preceq c\,B_t\}$ and $g_\infty = \inf\{c \ge 1 : A_\infty \preceq c\,B_\infty\}$ are both **attained** (`IsLeast`), certified via topological closedness of quadratic-form half-line intersections (`isClosed_scales` + `IsClosed.csInf_mem`).
- **Two-Sided Constant-Free Multiplicative Comparison:** For every $t \in \mathbb{N}$,
  $$(1 - \|A\|_2^{t+1})\,g_\infty \;\le\; g_t \;\le\; \frac{g_\infty}{1 - \|B\|_2^{t+1}}.$$
- **Structural Insights:**
  1. The $\varepsilon$-proximity assumptions $(1-\varepsilon)(I - B) \preceq I - A \preceq (1+\varepsilon)(I - B)$ are **never used** to compare $g_t$ with $g_\infty$; they serve solely to bound $g_\infty \le (1-\varepsilon)^{-1}$ via Löwner–Heinz operator antitonicity.
  2. Commuting contractions ($AB = BA$) always yield monotone non-decreasing $1 = g_0 \le g_1 \le \dots \le g_\infty$, whereas non-commuting pairs strictly overshoot $g_\infty$ already in minimal dimension $n = 2$ via an explicit rational Pythagorean $9$–$40$–$41$ construction.
- **Kernel Hygiene:** `lean/mo-281713.lean` ($390$ lines, $21{,}156$ bytes, $13$ theorems/lemmas; SHA-256 `d427db0c54090a7ed6ac12d2d3b61003b3c12354c2a2c8d6b2945a7fc3a5c0a1`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 0.1 second)

```bash
# 1. Independently verify Lean hygiene, 12 Hermitian matrix pairs (n = 2, 3, 4),
#    144 pair-horizon checks, 1,152 Loewner-order checks, and 300 Cholesky IsLeast
#    certificates in pure stdlib Python (~0.085s)
python3 scripts/01_verify_artifact.py lean/mo-281713.lean lean/OMAStatements/S_mo_281713.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_281713
lake env lean mo-281713.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to OMA.S_mo_281713.main for PSD matrices with ||A||_2, ||B||_2 < 1.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_281713.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-281713.lean`, `lean/OMAStatements/S_mo_281713.lean` | Self-contained Lean 4.33.1 proof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent pure-stdlib Hermitian/Cholesky/Jacobi Python verifier (0.085s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
