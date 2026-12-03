import OMAStatements.S_mo_281713

-- Problem: Bounding the distance between two matrix power sequences (MathOverflow 281713)
-- Credit: @h1neolzr7f

namespace OMA.Mo281713Proof

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
open Matrix Filter Topology OMA.S_mo_281713

private lemma eigenvalues_le_norm {n : ℕ} {A : Mat n} (hA : 0 ≤ A) (i : Fin n) :
    (Matrix.nonneg_iff_posSemidef.1 hA).isHermitian.eigenvalues i ≤ ‖A‖ := by
  have hpsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.1 hA
  have hherm : A.IsHermitian := hpsd.isHermitian
  have hspec : A = Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hherm.eigenvalues)) := hherm.spectral_theorem
  have hnorm_eq : ‖A‖ = ‖Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hherm.eigenvalues)‖ := by
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [hnorm_eq, Matrix.l2_opNorm_diagonal]
  have hnonneg : 0 ≤ hherm.eigenvalues i := hpsd.eigenvalues_nonneg i
  have hle : ‖(hherm.eigenvalues i : ℂ)‖ ≤ ‖(RCLike.ofReal (K := ℂ) ∘ hherm.eigenvalues : Fin n → ℂ)‖ :=
    norm_le_pi_norm (RCLike.ofReal (K := ℂ) ∘ hherm.eigenvalues) i
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle

private lemma conj_diagonal_le {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    {f g : Fin n → ℝ} (hfg : ∀ i, f i ≤ g i) :
    Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal (fun i => (f i : ℂ))) ≤
      Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal (fun i => (g i : ℂ))) := by
  rw [Matrix.le_iff, ← map_sub]
  have hsub_diag : Matrix.diagonal (fun i => (g i : ℂ)) - Matrix.diagonal (fun i => (f i : ℂ)) =
      Matrix.diagonal (fun i => ((g i - f i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsub_diag]
  have hdiag : (Matrix.diagonal (fun i => ((g i - f i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.le_def]
    exact ⟨by simpa using sub_nonneg.2 (hfg i), by simp⟩
  simpa [Unitary.conjStarAlgAut_apply] using
    (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff.2 hdiag

private lemma conj_diagonal_pow {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℂ) (k : ℕ) :
    (Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal d)) ^ k =
      Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal (fun i => d i ^ k)) := by
  rw [← map_pow, Matrix.diagonal_pow]
  rfl

private lemma partialSum_spectral {n : ℕ} {A : Mat n} (hA : 0 ≤ A) (t : ℕ) :
    let hherm := (Matrix.nonneg_iff_posSemidef.1 hA).isHermitian
    partialSum A t = Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary
      (Matrix.diagonal (fun i => ((∑ k ∈ Finset.range (t + 1), hherm.eigenvalues i ^ k : ℝ) : ℂ))) := by
  intro hherm
  unfold partialSum
  have hspec := hherm.spectral_theorem
  have hterm : ∀ k : ℕ, A ^ k = Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary
      (Matrix.diagonal (fun i => (hherm.eigenvalues i : ℂ) ^ k)) := by
    intro k
    conv_lhs => rw [hspec]
    exact conj_diagonal_pow hherm.eigenvectorUnitary (RCLike.ofReal ∘ hherm.eigenvalues) k
  simp_rw [hterm, ← map_sum]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, hij]

private lemma totalSum_spectral {n : ℕ} {A : Mat n} (hA : 0 ≤ A) (hAn : ‖A‖ < 1) :
    let hherm := (Matrix.nonneg_iff_posSemidef.1 hA).isHermitian
    totalSum A = Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary
      (Matrix.diagonal (fun i => (((1 - hherm.eigenvalues i)⁻¹ : ℝ) : ℂ))) := by
  intro hherm
  unfold totalSum
  have hpsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.1 hA
  have hspec := hherm.spectral_theorem
  have hterm : ∀ k : ℕ, A ^ k = Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary
      (Matrix.diagonal (fun i => (hherm.eigenvalues i : ℂ) ^ k)) := by
    intro k
    conv_lhs => rw [hspec]
    exact conj_diagonal_pow hherm.eigenvectorUnitary (RCLike.ofReal ∘ hherm.eigenvalues) k
  have hdiag_hasSum : HasSum (fun k : ℕ => Matrix.diagonal (fun i => (hherm.eigenvalues i : ℂ) ^ k))
      (Matrix.diagonal (fun i => (((1 - hherm.eigenvalues i)⁻¹ : ℝ) : ℂ))) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdiff_norm : ∀ N : ℕ,
          ‖(∑ k ∈ Finset.range N, Matrix.diagonal (fun i => (hherm.eigenvalues i : ℂ) ^ k)) -
            Matrix.diagonal (fun i => (((1 - hherm.eigenvalues i)⁻¹ : ℝ) : ℂ))‖ ≤
            ‖A‖ ^ N / (1 - ‖A‖) := by
        intro N
        have heq : (∑ k ∈ Finset.range N, Matrix.diagonal (fun i => (hherm.eigenvalues i : ℂ) ^ k)) -
            Matrix.diagonal (fun i => (((1 - hherm.eigenvalues i)⁻¹ : ℝ) : ℂ)) =
            Matrix.diagonal (fun i => ((-(hherm.eigenvalues i ^ N / (1 - hherm.eigenvalues i)) : ℝ) : ℂ)) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have hlam1 : hherm.eigenvalues i < 1 := lt_of_le_of_lt (eigenvalues_le_norm hA i) hAn
            simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.diagonal_apply_eq]
            have hreal : (∑ k ∈ Finset.range N, hherm.eigenvalues i ^ k) - (1 - hherm.eigenvalues i)⁻¹ =
                -(hherm.eigenvalues i ^ N / (1 - hherm.eigenvalues i)) := by
              rw [geom_sum_eq hlam1.ne]
              field_simp [sub_ne_zero.2 hlam1.ne, sub_ne_zero.2 hlam1.ne']
              ring
            exact_mod_cast hreal
          · simp [Matrix.sum_apply, hij]
        rw [heq, Matrix.l2_opNorm_diagonal,
          pi_norm_le_iff_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg A) N) (sub_nonneg.2 hAn.le))]
        intro i
        have hlam0 : 0 ≤ hherm.eigenvalues i := hpsd.eigenvalues_nonneg i
        have hlam_le : hherm.eigenvalues i ≤ ‖A‖ := eigenvalues_le_norm hA i
        have hlam1 : hherm.eigenvalues i < 1 := lt_of_le_of_lt hlam_le hAn
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (div_nonneg (pow_nonneg hlam0 N) (sub_nonneg.2 hlam1.le))]
        exact div_le_div₀ (pow_nonneg (norm_nonneg A) N) (pow_le_pow_left₀ hlam0 hlam_le N)
          (sub_pos.2 hAn) (by linarith)
      have ht0 : Tendsto (fun N : ℕ => ‖A‖ ^ N / (1 - ‖A‖)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ‖A‖ ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hAn
        simpa using h1.div_const (1 - ‖A‖)
      exact squeeze_zero (fun _ => norm_nonneg _) hdiff_norm ht0
    · have hnorm_term : ∀ k : ℕ, ‖Matrix.diagonal (fun i => (hherm.eigenvalues i : ℂ) ^ k)‖ ≤ ‖A‖ ^ k := by
        intro k
        rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg A) k)]
        intro i
        have hlam0 : 0 ≤ hherm.eigenvalues i := hpsd.eigenvalues_nonneg i
        have hlam_le : hherm.eigenvalues i ≤ ‖A‖ := eigenvalues_le_norm hA i
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam0]
        exact pow_le_pow_left₀ hlam0 hlam_le k
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term
        (summable_geometric_of_lt_one (norm_nonneg A) hAn)
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary) := by
    have hfun : (Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary : Mat n → Mat n) =
        fun M => (hherm.eigenvectorUnitary : Mat n) * M * star (hherm.eigenvectorUnitary : Mat n) := by
      ext M i j; simp [Unitary.conjStarAlgAut_apply]
    rw [hfun]
    fun_prop
  have hhasSum := hdiag_hasSum.map (Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary) hcont
  have hhasSum' : HasSum (fun k : ℕ => A ^ k)
      (Unitary.conjStarAlgAut ℂ (Mat n) hherm.eigenvectorUnitary
        (Matrix.diagonal (fun i => (((1 - hherm.eigenvalues i)⁻¹ : ℝ) : ℂ)))) :=
    hhasSum.congr_fun fun k => hterm k
  exact hhasSum'.tsum_eq

private lemma real_smul_conj_diagonal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (c : ℝ) (f : Fin n → ℝ) :
    c • Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal (fun i => (f i : ℂ))) =
      Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal (fun i => ((c * f i : ℝ) : ℂ))) := by
  have h1 : c • Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal (fun i => (f i : ℂ))) =
      (c : ℂ) • Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal (fun i => (f i : ℂ))) :=
    (Complex.coe_smul _ _).symm
  rw [h1, ← map_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma partialSum_bounds {n : ℕ} {A : Mat n} (hA : 0 ≤ A) (hAn : ‖A‖ < 1) (t : ℕ) :
    (1 : Mat n) ≤ partialSum A t ∧
    partialSum A t ≤ totalSum A ∧
    (1 - ‖A‖ ^ (t + 1)) • totalSum A ≤ partialSum A t ∧
    totalSum A ≤ (1 - ‖A‖)⁻¹ • (1 : Mat n) := by
  have hpsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.1 hA
  set hherm : A.IsHermitian := hpsd.isHermitian
  set U := hherm.eigenvectorUnitary
  have hpart := partialSum_spectral hA t
  have htot := totalSum_spectral hA hAn
  have hone : (1 : Mat n) = Unitary.conjStarAlgAut ℂ (Mat n) U
      (Matrix.diagonal (fun _ : Fin n => ((1 : ℝ) : ℂ))) := by
    have : Matrix.diagonal (fun _ : Fin n => ((1 : ℝ) : ℂ)) = (1 : Mat n) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [this, map_one]
  have hgeom_id : ∀ i : Fin n,
      (∑ k ∈ Finset.range (t + 1), hherm.eigenvalues i ^ k) =
        (1 - hherm.eigenvalues i ^ (t + 1)) * (1 - hherm.eigenvalues i)⁻¹ := by
    intro i
    have hlam1 : hherm.eigenvalues i < 1 := lt_of_le_of_lt (eigenvalues_le_norm hA i) hAn
    rw [geom_sum_eq hlam1.ne, div_eq_mul_inv]
    have h1 : hherm.eigenvalues i ^ (t + 1) - 1 = -(1 - hherm.eigenvalues i ^ (t + 1)) := by ring
    have h2 : hherm.eigenvalues i - 1 = -(1 - hherm.eigenvalues i) := by ring
    rw [h1, h2, inv_neg, neg_mul_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1 ≤ partialSum A t
    rw [hone, hpart]
    refine conj_diagonal_le U fun i => ?_
    have hlam0 : 0 ≤ hherm.eigenvalues i := hpsd.eigenvalues_nonneg i
    have h0mem : 0 ∈ Finset.range (t + 1) := Finset.mem_range.2 (Nat.succ_pos t)
    have hle := Finset.single_le_sum (f := fun k => hherm.eigenvalues i ^ k)
      (fun k _ => pow_nonneg hlam0 k) h0mem
    simpa using hle
  · -- partialSum A t ≤ totalSum A
    rw [hpart, htot]
    refine conj_diagonal_le U fun i => ?_
    rw [hgeom_id i]
    have hlam0 : 0 ≤ hherm.eigenvalues i := hpsd.eigenvalues_nonneg i
    have hlam1 : hherm.eigenvalues i < 1 := lt_of_le_of_lt (eigenvalues_le_norm hA i) hAn
    have hinv_pos : 0 ≤ (1 - hherm.eigenvalues i)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hlam1.le)
    have hpow : 0 ≤ hherm.eigenvalues i ^ (t + 1) := pow_nonneg hlam0 (t + 1)
    nlinarith
  · -- (1 - ‖A‖^(t+1)) • totalSum A ≤ partialSum A t
    rw [htot, real_smul_conj_diagonal, hpart]
    refine conj_diagonal_le U fun i => ?_
    rw [hgeom_id i]
    have hlam0 : 0 ≤ hherm.eigenvalues i := hpsd.eigenvalues_nonneg i
    have hlam_le : hherm.eigenvalues i ≤ ‖A‖ := eigenvalues_le_norm hA i
    have hlam1 : hherm.eigenvalues i < 1 := lt_of_le_of_lt hlam_le hAn
    have hinv_pos : 0 ≤ (1 - hherm.eigenvalues i)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hlam1.le)
    have hpow_le : hherm.eigenvalues i ^ (t + 1) ≤ ‖A‖ ^ (t + 1) :=
      pow_le_pow_left₀ hlam0 hlam_le (t + 1)
    exact mul_le_mul_of_nonneg_right (by linarith) hinv_pos
  · -- totalSum A ≤ (1 - ‖A‖)⁻¹ • 1
    rw [htot, hone, real_smul_conj_diagonal]
    refine conj_diagonal_le U fun i => ?_
    have hlam_le : hherm.eigenvalues i ≤ ‖A‖ := eigenvalues_le_norm hA i
    rw [mul_one]
    exact inv_anti₀ (sub_pos.2 hAn) (by linarith)

private lemma isHermitian_conj_diagonal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : Fin n → ℝ) :
    (Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal (fun i => (f i : ℂ)))).IsHermitian := by
  have hd : (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact Complex.conj_ofReal (f i)
  rw [Matrix.isHermitian_iff_isSelfAdjoint] at hd ⊢
  exact hd.map (Unitary.conjStarAlgAut ℂ (Mat n) U)

private lemma quad_im_zero_of_isHermitian {n : ℕ} {M : Mat n} (hM : M.IsHermitian)
    (v : Fin n → ℂ) : (star v ⬝ᵥ M *ᵥ v).im = 0 := by
  have hconj : star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hMij : star (M j i) = M i j := by
      have := congrFun (congrFun hM.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hMij]
    simp only [Pi.star_apply, star_star]
    ring
  have := congrArg Complex.im hconj
  simp at this
  linarith

private lemma isClosed_scales {n : ℕ} {X Y : Mat n} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    IsClosed (scales X Y) := by
  have heq : scales X Y = Set.Ici (1 : ℝ) ∩
      ⋂ v : Fin n → ℂ, {c : ℝ | (star v ⬝ᵥ X *ᵥ v).re ≤ c * (star v ⬝ᵥ Y *ᵥ v).re} := by
    ext c
    simp only [scales, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
    have hlin : ∀ v : Fin n → ℂ, (star v ⬝ᵥ (c • Y - X) *ᵥ v).re =
        c * (star v ⬝ᵥ Y *ᵥ v).re - (star v ⬝ᵥ X *ᵥ v).re := by
      intro v
      have h1 : (c • Y - X) *ᵥ v = c • (Y *ᵥ v) - X *ᵥ v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [h1, dotProduct_sub, dotProduct_smul, Complex.sub_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    constructor
    · rintro ⟨hc1, hle⟩
      refine ⟨hc1, fun v => ?_⟩
      have hpsd : (c • Y - X).PosSemidef := Matrix.le_iff.1 hle
      have h0 : (0 : ℂ) ≤ star v ⬝ᵥ (c • Y - X) *ᵥ v :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 v
      have hre : 0 ≤ (star v ⬝ᵥ (c • Y - X) *ᵥ v).re := (Complex.le_def.1 h0).1
      linarith [hlin v]
    · rintro ⟨hc1, hall⟩
      refine ⟨hc1, Matrix.le_iff.2 (Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v => ?_⟩)⟩
      · have hsmul : (c • Y).IsHermitian := by
          rw [Matrix.isHermitian_iff_isSelfAdjoint] at hY ⊢
          exact IsSelfAdjoint.smul (IsSelfAdjoint.all c) hY
        exact hsmul.sub hX
      · have hM_herm : (c • Y - X).IsHermitian := by
          have hsmul : (c • Y).IsHermitian := by
            rw [Matrix.isHermitian_iff_isSelfAdjoint] at hY ⊢
            exact IsSelfAdjoint.smul (IsSelfAdjoint.all c) hY
          exact hsmul.sub hX
        rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
        exact ⟨by linarith [hall v, hlin v], (quad_im_zero_of_isHermitian hM_herm v).symm⟩
  rw [heq]
  exact isClosed_Ici.inter (isClosed_iInter fun v =>
    isClosed_le continuous_const (continuous_id.mul continuous_const))

private lemma smul_le_smul_of_nonneg_left_mat {n : ℕ} {X Y : Mat n} {c : ℝ}
    (hc : 0 ≤ c) (hXY : X ≤ Y) : c • X ≤ c • Y := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.1 hXY).smul hc

theorem main_proof :
    ∀ (n : ℕ) (A B : Mat n) (ε : ℝ), 0 ≤ A → 0 ≤ B →
      ‖A‖ < 1 → ‖B‖ < 1 → 0 ≤ ε → ε < 1 →
      (1 - ε) • (1 - B) ≤ 1 - A → 1 - A ≤ (1 + ε) • (1 - B) →
      ∀ t : ℕ,
        let g := gamma (partialSum A t) (partialSum B t)
        let gTop := gamma (totalSum A) (totalSum B)
        IsLeast (scales (partialSum A t) (partialSum B t)) g ∧
        IsLeast (scales (totalSum A) (totalSum B)) gTop ∧
        (1 - ‖A‖ ^ (t + 1)) * gTop ≤ g ∧ g ≤ gTop / (1 - ‖B‖ ^ (t + 1)) := by
  intro n A B ε hA hB hAn hBn _ _ _ _ t
  dsimp only
  have hAb := partialSum_bounds hA hAn t
  have hBb := partialSum_bounds hB hBn t
  have hpartA_herm : (partialSum A t).IsHermitian := by
    rw [partialSum_spectral hA t]; exact isHermitian_conj_diagonal _ _
  have hpartB_herm : (partialSum B t).IsHermitian := by
    rw [partialSum_spectral hB t]; exact isHermitian_conj_diagonal _ _
  have htotA_herm : (totalSum A).IsHermitian := by
    rw [totalSum_spectral hA hAn]; exact isHermitian_conj_diagonal _ _
  have htotB_herm : (totalSum B).IsHermitian := by
    rw [totalSum_spectral hB hBn]; exact isHermitian_conj_diagonal _ _
  have h1A_inv_ge1 : 1 ≤ (1 - ‖A‖)⁻¹ :=
    one_le_inv₀ (sub_pos.2 hAn) |>.2 (by linarith [norm_nonneg A])
  have h1A_inv_nonneg : 0 ≤ (1 - ‖A‖)⁻¹ := by linarith
  have hnonempty_part : (scales (partialSum A t) (partialSum B t)).Nonempty := by
    refine ⟨(1 - ‖A‖)⁻¹, h1A_inv_ge1, ?_⟩
    calc partialSum A t ≤ totalSum A := hAb.2.1
      _ ≤ (1 - ‖A‖)⁻¹ • (1 : Mat n) := hAb.2.2.2
      _ ≤ (1 - ‖A‖)⁻¹ • partialSum B t := smul_le_smul_of_nonneg_left_mat h1A_inv_nonneg hBb.1
  have hnonempty_tot : (scales (totalSum A) (totalSum B)).Nonempty := by
    refine ⟨(1 - ‖A‖)⁻¹, h1A_inv_ge1, ?_⟩
    calc totalSum A ≤ (1 - ‖A‖)⁻¹ • (1 : Mat n) := hAb.2.2.2
      _ ≤ (1 - ‖A‖)⁻¹ • totalSum B :=
        smul_le_smul_of_nonneg_left_mat h1A_inv_nonneg (le_trans hBb.1 hBb.2.1)
  have hbdd_part : BddBelow (scales (partialSum A t) (partialSum B t)) :=
    ⟨1, fun _ hc => hc.1⟩
  have hbdd_tot : BddBelow (scales (totalSum A) (totalSum B)) :=
    ⟨1, fun _ hc => hc.1⟩
  have hleast_part : IsLeast (scales (partialSum A t) (partialSum B t))
      (gamma (partialSum A t) (partialSum B t)) := by
    refine ⟨(isClosed_scales hpartA_herm hpartB_herm).csInf_mem hnonempty_part hbdd_part, ?_⟩
    intro c hc
    exact csInf_le hbdd_part hc
  have hleast_tot : IsLeast (scales (totalSum A) (totalSum B))
      (gamma (totalSum A) (totalSum B)) := by
    refine ⟨(isClosed_scales htotA_herm htotB_herm).csInf_mem hnonempty_tot hbdd_tot, ?_⟩
    intro c hc
    exact csInf_le hbdd_tot hc
  set g := gamma (partialSum A t) (partialSum B t)
  set gTop := gamma (totalSum A) (totalSum B)
  have hA_pow_lt : ‖A‖ ^ (t + 1) < 1 := pow_lt_one₀ (norm_nonneg A) hAn (Nat.succ_ne_zero t)
  have hB_pow_lt : ‖B‖ ^ (t + 1) < 1 := pow_lt_one₀ (norm_nonneg B) hBn (Nat.succ_ne_zero t)
  have h1Ap : 0 < 1 - ‖A‖ ^ (t + 1) := sub_pos.2 hA_pow_lt
  have h1Bp : 0 < 1 - ‖B‖ ^ (t + 1) := sub_pos.2 hB_pow_lt
  refine ⟨hleast_part, hleast_tot, ?_, ?_⟩
  · -- (1 - ‖A‖^(t+1)) * gTop ≤ g
    have hg1 : 1 ≤ g := hleast_part.1.1
    have hgle : partialSum A t ≤ g • partialSum B t := hleast_part.1.2
    have hmem : g / (1 - ‖A‖ ^ (t + 1)) ∈ scales (totalSum A) (totalSum B) := by
      refine ⟨?_, ?_⟩
      · rw [one_le_div h1Ap]
        have : 0 ≤ ‖A‖ ^ (t + 1) := pow_nonneg (norm_nonneg A) (t + 1)
        linarith
      · have h1 : (1 - ‖A‖ ^ (t + 1)) • totalSum A ≤ g • totalSum B :=
          calc (1 - ‖A‖ ^ (t + 1)) • totalSum A
              ≤ partialSum A t := hAb.2.2.1
            _ ≤ g • partialSum B t := hgle
            _ ≤ g • totalSum B := smul_le_smul_of_nonneg_left_mat (by linarith) hBb.2.1
        have h2 := smul_le_smul_of_nonneg_left_mat (inv_nonneg.2 h1Ap.le) h1
        rw [smul_smul, inv_mul_cancel₀ h1Ap.ne', one_smul, smul_smul] at h2
        simpa [div_eq_inv_mul] using h2
    have hle_tot : gTop ≤ g / (1 - ‖A‖ ^ (t + 1)) := hleast_tot.2 hmem
    have := mul_le_mul_of_nonneg_left hle_tot h1Ap.le
    rwa [mul_div_cancel₀ _ h1Ap.ne'] at this
  · -- g ≤ gTop / (1 - ‖B‖^(t+1))
    have hgTop1 : 1 ≤ gTop := hleast_tot.1.1
    have hgTople : totalSum A ≤ gTop • totalSum B := hleast_tot.1.2
    have hmem : gTop / (1 - ‖B‖ ^ (t + 1)) ∈ scales (partialSum A t) (partialSum B t) := by
      refine ⟨?_, ?_⟩
      · rw [one_le_div h1Bp]
        have : 0 ≤ ‖B‖ ^ (t + 1) := pow_nonneg (norm_nonneg B) (t + 1)
        linarith
      · have hB_inv : totalSum B ≤ (1 - ‖B‖ ^ (t + 1))⁻¹ • partialSum B t := by
          have h1 := smul_le_smul_of_nonneg_left_mat (inv_nonneg.2 h1Bp.le) hBb.2.2.1
          rwa [smul_smul, inv_mul_cancel₀ h1Bp.ne', one_smul] at h1
        calc partialSum A t ≤ totalSum A := hAb.2.1
          _ ≤ gTop • totalSum B := hgTople
          _ ≤ gTop • ((1 - ‖B‖ ^ (t + 1))⁻¹ • partialSum B t) :=
              smul_le_smul_of_nonneg_left_mat (by linarith) hB_inv
          _ = (gTop / (1 - ‖B‖ ^ (t + 1))) • partialSum B t := by
              rw [smul_smul, div_eq_mul_inv]
    exact hleast_part.2 hmem

end OMA.Mo281713Proof

theorem OMA.solution : type_of% @OMA.S_mo_281713.main :=
  OMA.Mo281713Proof.main_proof
