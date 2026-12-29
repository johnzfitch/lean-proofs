/-
"Softmax Beyond the Simplex", Section 7: the differential of the Gibbs chart in spectral and Peirce
blocks (Theorem 7.10) and the Hessian metric (Corollary 7.11).

For a frame that diagonalizes `x` the differential of `exp_J` acts on the block `ij` by the divided
difference of the exponential (`ExpDerivative.lean`); after normalization the divided difference is
the logarithmic mean of the Gibbs weights. The coarse form with the spectral idempotents of `x` is
deduced from the fine one, with every operator written as a multiplier on the fine blocks.
-/
import GibbsChart.LogMean
import GibbsChart.Thermo

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] {ι : Type*} [Fintype ι]

/-! ### Weights and logarithmic means -/

/-- The logarithmic mean of two Gibbs weights is the normalized divided difference of the
exponential. -/
lemma Lm_weights [Nonempty ι] (a : ι → ℝ) (i j : ι) :
    Lm (weights a i) (weights a j) = (∑ l, Real.exp (a l))⁻¹ * ddExp (a i) (a j) := by
  have hZ := sum_exp_pos a
  have h1 : ∀ i, weights a i = (∑ l, Real.exp (a l))⁻¹ * Real.exp (a i) := fun i => by
    rw [weights, div_eq_inv_mul]
  rw [h1, h1, Lm_mul (inv_pos.2 hZ) (Real.exp_pos _) (Real.exp_pos _)]
  congr 1
  rw [ddExp, Lm]
  by_cases h : a i = a j
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Real.exp_injective h')), Real.log_exp,
      Real.log_exp]

/-- `(w_i - w_j) / (λ_i - λ_j) = Lm(w_i, w_j)` for distinct eigenvalues. -/
theorem divided_difference [Nonempty ι] (a : ι → ℝ) {i j : ι} (h : a i ≠ a j) :
    (weights a i - weights a j) / (a i - a j) = Lm (weights a i) (weights a j) := by
  rw [Lm_weights, ddExp, ite_eq_right h, weights, weights]
  have hZ := (sum_exp_pos a).ne'
  have h1 := sub_ne_zero.2 h
  field_simp

/-- The multiplier of the Gibbs differential. -/
noncomputable def lmw (a : ι → ℝ) (i j : ι) : ℝ := Lm (weights a i) (weights a j)

lemma lmw_self (a : ι → ℝ) (i : ι) : lmw a i i = weights a i := Lm_self _

lemma lmw_comm (a : ι → ℝ) (i j : ι) : lmw a i j = lmw a j i := Lm_comm _ _

lemma lmw_pos [Nonempty ι] (a : ι → ℝ) (i j : ι) : 0 < lmw a i j :=
  Lm_pos (weights_pos a i) (weights_pos a j)

omit [TraceForm J] in
lemma gibbs_eq_weights [TraceForm J] (F : Frame J ι) (a : ι → ℝ) :
    gibbs (F.diag a) = F.diag (weights a) := by
  rw [gibbs_diag]; rfl

variable [Nontrivial J] [LinearOrder ι]

omit [LinearOrder ι] in
lemma Frame.nonempty (F : Frame J ι) : Nonempty ι := by
  rw [← Fintype.card_pos_iff, card_eq_rank F]; exact rank_pos

/-- The differential of the Gibbs chart at `x = ∑ λ_i c_i`, at every `x`: the block `ij` is
multiplied by `Lm(w_i, w_j)`, and the trace part is subtracted. -/
theorem fderiv_gibbs_mult (F : Frame J ι) (a : ι → ℝ) (h : J) :
    fderiv ℝ gibbs (F.diag a) h =
      F.mult (lmw a) h - ⟪gibbs (F.diag a), h⟫_ℝ • gibbs (F.diag a) := by
  have := F.nonempty
  have h1 : fderiv ℝ jexp (F.diag a) h = F.mult (fun i j => ddExp (a i) (a j)) h :=
    LinearMap.congr_fun (fderiv_jexp F a) h
  rw [fderiv_gibbs, h1, tr_jexp_diag]
  congr 1
  simp only [F.mult_apply, smul_add, smul_sum, lmw, Lm_weights, mul_smul]

omit [FiniteDimensional ℝ J] [Nontrivial J] [LinearOrder ι] in
/-- For `h` with diagonal coefficients `h_i = ⟨h, c_i⟩`, `⟨Γ(x), h⟩ = ∑ w_i h_i`. -/
lemma Frame.inner_weights [FiniteDimensional ℝ J] (F : Frame J ι) (a : ι → ℝ) (h : J) :
    ⟪gibbs (F.diag a), h⟫_ℝ = ∑ i, weights a i * ⟪h, F.c i⟫_ℝ := by
  rw [gibbs_eq_weights, F.inner_diag_right]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm]

/-- Theorem 7.10, simple spectrum: for `x = ∑ λ_i c_i` with distinct `λ_i` and
`h = ∑ h_i c_i + ∑_{i<j} h_ij`,
`DΓ(x)[h] = ∑ w_i (h_i - ∑ w_k h_k) c_i + ∑_{i<j} (w_i - w_j) / (λ_i - λ_j) h_ij`, and the frame
coefficient is `Lm(w_i, w_j)`. Here `h_i = ⟨h, c_i⟩` and `h_ij` is the component of `h` in
`J_ij`. -/
theorem fderiv_gibbs_simple (F : Frame J ι) {a : ι → ℝ} (ha : Function.Injective a) (h : J) :
    fderiv ℝ gibbs (F.diag a) h =
      ∑ i, (weights a i * (⟪h, F.c i⟫_ℝ - ∑ k, weights a k * ⟪h, F.c k⟫_ℝ)) • F.c i +
        ∑ p : Pair ι, ((weights a p.1.1 - weights a p.1.2) / (a p.1.1 - a p.1.2)) •
          F.proj p.1.1 p.1.2 h ∧
      ∀ i j, i ≠ j → (weights a i - weights a j) / (a i - a j) =
        (weights a i - weights a j) / (Real.log (weights a i) - Real.log (weights a j)) ∧
        (weights a i - weights a j) / (a i - a j) = Lm (weights a i) (weights a j) := by
  have := F.nonempty
  refine ⟨?_, fun i j hij => ⟨by simp only [log_weights, sub_sub_sub_cancel_right],
    divided_difference a (ha.ne hij)⟩⟩
  rw [fderiv_gibbs_mult, F.inner_weights, gibbs_eq_weights, F.mult_apply, F.diag_def, smul_sum,
    add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [lmw_self]; module
  · refine sum_congr rfl fun p _ => ?_
    rw [divided_difference a (ha.ne p.ne)]; rfl

/-! ### The coarse form -/

section coarse
omit [Nontrivial J]

/-- The components of `F.mult m v`. -/
lemma Frame.inner_mult_c (F : Frame J ι) (m : ι → ι → ℝ) (v : J) (i : ι) :
    ⟪F.mult m v, F.c i⟫_ℝ = m i i * ⟪v, F.c i⟫_ℝ := by
  rw [real_inner_comm, F.inner_mult, sum_eq_single i, sum_eq_zero fun p _ => ?_, add_zero,
    (F.prim i).inner_self, one_mul]
  · rw [F.proj_c p.ne, inner_zero_left, mul_zero]
  · intro k _ hk; rw [F.inner_c hk.symm]; ring
  · simp

lemma Frame.proj_mult (F : Frame J ι) (m : ι → ι → ℝ) (v : J) (p : Pair ι) :
    F.proj p.1.1 p.1.2 (F.mult m v) = m p.1.1 p.1.2 • F.proj p.1.1 p.1.2 v := by
  rw [F.mult_apply, map_add, map_sum, map_sum, sum_eq_zero (s := univ (α := ι)) fun i _ => by
    rw [map_smul, map_smul, F.proj_c p.ne, smul_zero, smul_zero], zero_add, sum_eq_single p]
  · rw [map_smul, F.proj_of_mem (F.proj_mem p.ne v)]
  · intro q _ hq
    rw [map_smul, F.proj_blk hq.symm (F.proj_mem q.ne v), smul_zero]
  · simp

/-- If `v` is an eigenvector of the multipliers `m₁` and `m₂`, then every multiplier that is
constant on the blocks where both take these eigenvalues acts on `v` by that constant. -/
lemma Frame.mult_eq_of (F : Frame J ι) {m₁ m₂ m : ι → ι → ℝ} {t₁ t₂ t : ℝ} {v : J}
    (h₁ : F.mult m₁ v = t₁ • v) (h₂ : F.mult m₂ v = t₂ • v)
    (h : ∀ i j, m₁ i j = t₁ → m₂ i j = t₂ → m i j = t) : F.mult m v = t • v := by
  refine sub_eq_zero.1 (F.eq_zero_of_components (fun i => ?_) fun p => ?_)
  · rw [inner_sub_left, F.inner_mult_c, inner_smul_left, conj_trivial, ← sub_mul]
    by_cases hv : ⟪v, F.c i⟫_ℝ = 0
    · rw [hv, mul_zero]
    · have e1 := congrArg (fun y => ⟪y, F.c i⟫_ℝ) h₁
      have e2 := congrArg (fun y => ⟪y, F.c i⟫_ℝ) h₂
      simp only [F.inner_mult_c, inner_smul_left, conj_trivial] at e1 e2
      rw [h i i (mul_right_cancel₀ hv e1) (mul_right_cancel₀ hv e2), sub_self, zero_mul]
  · rw [map_sub, F.proj_mult, map_smul, ← sub_smul]
    by_cases hv : F.proj p.1.1 p.1.2 v = 0
    · rw [hv, smul_zero]
    · have e1 := congrArg (F.proj p.1.1 p.1.2) h₁
      have e2 := congrArg (F.proj p.1.1 p.1.2) h₂
      rw [F.proj_mult, map_smul] at e1 e2
      rw [h _ _ (smul_left_injective ℝ hv e1) (smul_left_injective ℝ hv e2), sub_self, zero_smul]

/-- The set of distinct eigenvalues of `x`. -/
noncomputable def eigs (x : J) : Finset ℝ := (spec x).toFinset

omit [LinearOrder ι] in
lemma eigs_diag (F : Frame J ι) (a : ι → ℝ) : eigs (F.diag a) = univ.image a := by
  ext t; rw [eigs, spec_diag]; simp

/-- The pairs `θ_a < θ_b` of distinct eigenvalues. -/
noncomputable def eigPairs (x : J) : Finset (ℝ × ℝ) := (eigs x ×ˢ eigs x).filter fun q => q.1 < q.2

/-- The weight `e^θ / Z` with `Z = ∑_a m_a e^{θ_a}`, `m_a = tr E_a`. -/
noncomputable def eigWeight (x : J) (t : ℝ) : ℝ :=
  Real.exp t / ∑ s ∈ eigs x, tr (specIdem x s) * Real.exp s

/-- The component of `h` in `J_aa = V_1(E_a)`. -/
noncomputable def coarseDiag (x : J) (t : ℝ) (h : J) : J := P (specIdem x t) h

/-- The component of `h` in `J_ab = V_{1/2}(E_a) ∩ V_{1/2}(E_b)`. -/
noncomputable def coarseOff (x : J) (t s : ℝ) (h : J) : J :=
  (4 : ℝ) • (specIdem x t ∘ⱼ (specIdem x s ∘ⱼ h))

/-- The indicator of the indices with eigenvalue `t`. -/
noncomputable def ind (a : ι → ℝ) (t : ℝ) (i : ι) : ℝ := if a i = t then 1 else 0

lemma Frame.coarseDiag_eq (F : Frame J ι) (a : ι → ℝ) (t : ℝ) (h : J) :
    coarseDiag (F.diag a) t h = F.mult (fun i j => ind a t i * ind a t j) h := by
  rw [coarseDiag, specIdem_diag, F.P_diag]; rfl

lemma Frame.L_specIdem (F : Frame J ι) (a : ι → ℝ) (t : ℝ) (h : J) :
    specIdem (F.diag a) t ∘ⱼ h = F.mult (fun i j => (ind a t i + ind a t j) / 2) h := by
  rw [specIdem_diag]; exact LinearMap.congr_fun (F.L_diag _) h

lemma Frame.coarseOff_eq (F : Frame J ι) (a : ι → ℝ) (t s : ℝ) (h : J) :
    coarseOff (F.diag a) t s h =
      F.mult (fun i j => (ind a t i + ind a t j) * (ind a s i + ind a s j)) h := by
  rw [coarseOff, F.L_specIdem, F.L_specIdem, ← LinearMap.comp_apply, F.mult_comp]
  simp only [F.mult_apply, smul_add, smul_sum, smul_smul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    congr 1; ring
  · refine sum_congr rfl fun p _ => ?_
    congr 1; ring

omit [FiniteDimensional ℝ J] [TraceForm J] [Fintype ι] [LinearOrder ι] [NormedAddCommGroup J]
  [InnerProductSpace ℝ J] [EuclideanJordan J] in
lemma ind_cases (a : ι → ℝ) (t : ℝ) (i : ι) :
    (a i = t ∧ ind a t i = 1) ∨ (a i ≠ t ∧ ind a t i = 0) := by
  by_cases h : a i = t
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨h, ite_eq_right h⟩

/-- The components lie in the coarse Peirce spaces. -/
lemma coarseDiag_mem (x : J) (t : ℝ) (h : J) : coarseDiag x t h ∈ V 1 (specIdem x t) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [mem_V, F.L_specIdem, F.coarseDiag_eq, ← LinearMap.comp_apply, F.mult_comp, one_smul]
  congr 2; funext i j
  rcases ind_cases a t i with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
    rcases ind_cases a t j with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h1, h2] <;> norm_num

lemma coarseOff_comm (x : J) (t s : ℝ) (h : J) : coarseOff x t s h = coarseOff x s t h := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [F.coarseOff_eq, F.coarseOff_eq]; congr 2; funext i j; ring

lemma coarseOff_mem (x : J) {t s : ℝ} (hts : t ≠ s) (h : J) :
    coarseOff x t s h ∈ V (1 / 2) (specIdem x t) ⊓ V (1 / 2) (specIdem x s) := by
  have key : ∀ {t s : ℝ}, t ≠ s → coarseOff x t s h ∈ V (1 / 2) (specIdem x t) := by
    intro t s hts
    obtain ⟨n, F, a, rfl⟩ := exists_frame x
    rw [mem_V, F.L_specIdem, F.coarseOff_eq, ← LinearMap.comp_apply, F.mult_comp,
      ← LinearMap.smul_apply]
    have hs : (1 / 2 : ℝ) • F.mult (fun i j => (ind a t i + ind a t j) * (ind a s i + ind a s j)) =
        F.mult fun i j => (1 / 2) * ((ind a t i + ind a t j) * (ind a s i + ind a s j)) := by
      refine F.eq_mult (fun i => ?_) fun p v hv => ?_
      · rw [LinearMap.smul_apply, F.mult_c, smul_smul]
      · rw [LinearMap.smul_apply, F.mult_blk_pair _ p hv, smul_smul]
    rw [hs]
    congr 2; funext i j
    rcases ind_cases a t i with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases ind_cases a t j with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases ind_cases a s i with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
      rcases ind_cases a s j with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
      first
      | (rw [h1', h2', h3', h4']; norm_num; done)
      | exact absurd (h1.symm.trans h3) hts
      | exact absurd (h2.symm.trans h4) hts
  refine ⟨key hts, ?_⟩
  rw [coarseOff_comm]; exact key hts.symm

lemma Frame.mult_add (F : Frame J ι) (m m' : ι → ι → ℝ) :
    F.mult m + F.mult m' = F.mult fun i j => m i j + m' i j :=
  F.eq_mult (fun i => by rw [LinearMap.add_apply, F.mult_c, F.mult_c, add_smul]) fun p v hv => by
    rw [LinearMap.add_apply, F.mult_blk_pair _ p hv, F.mult_blk_pair _ p hv, add_smul]

lemma Frame.mult_sum (F : Frame J ι) {κ : Type*} (s : Finset κ) (c : κ → ℝ) (m : κ → ι → ι → ℝ)
    (h : J) : ∑ k ∈ s, c k • F.mult (m k) h = F.mult (fun i j => ∑ k ∈ s, c k * m k i j) h := by
  rw [← LinearMap.congr_fun (F.eq_mult (A := ∑ k ∈ s, c k • F.mult (m k)) (fun i => ?_)
    fun p v hv => ?_) h, LinearMap.sum_apply]
  · rfl
  · rw [LinearMap.sum_apply, sum_smul]
    exact sum_congr rfl fun k _ => by rw [LinearMap.smul_apply, F.mult_c, smul_smul]
  · rw [LinearMap.sum_apply, sum_smul]
    exact sum_congr rfl fun k _ => by rw [LinearMap.smul_apply, F.mult_blk_pair _ p hv, smul_smul]

omit [LinearOrder ι] in
/-- The coarse indicators, summed over the distinct eigenvalues and their pairs. -/
lemma ind_sum (F : Frame J ι) (a : ι → ℝ) (f : ℝ → ℝ) {g : ℝ → ℝ → ℝ} (hg : ∀ t s, g t s = g s t)
    (i j : ι) :
    ∑ t ∈ eigs (F.diag a), f t * (ind a t i * ind a t j) +
      ∑ q ∈ eigPairs (F.diag a), g q.1 q.2 *
        ((ind a q.1 i + ind a q.1 j) * (ind a q.2 i + ind a q.2 j)) =
      if a i = a j then f (a i) else g (a i) (a j) := by
  have hmem : ∀ i, a i ∈ eigs (F.diag a) := fun i => by
    rw [eigs_diag]; exact mem_image_of_mem _ (mem_univ i)
  by_cases hij : a i = a j
  · rw [ite_eq_left hij, sum_eq_single (a i), sum_eq_zero, add_zero]
    · simp [ind, hij]
    · intro q hq
      have hlt := (mem_filter.1 hq).2
      rcases ind_cases a q.1 i with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
      · have h2 : ind a q.2 i = 0 := ite_eq_right fun h => hlt.ne (h1.symm.trans h)
        have h3 : ind a q.2 j = 0 := ite_eq_right fun h => hlt.ne (h1.symm.trans (hij.trans h))
        rw [h2, h3]; ring
      · have h2 : ind a q.1 j = 0 := ite_eq_right fun h => h1 (hij.trans h)
        rw [h1', h2]; ring
    · intro t _ ht
      have h2 : ind a t i = 0 := ite_eq_right fun h => ht h.symm
      rw [h2]; ring
    · exact fun h => absurd (hmem i) h
  · rw [ite_eq_right hij, sum_eq_zero, zero_add]
    · -- the ordered pair of the two values
      have key : ∀ {i j : ι}, a i < a j → ∑ q ∈ eigPairs (F.diag a), g q.1 q.2 *
          ((ind a q.1 i + ind a q.1 j) * (ind a q.2 i + ind a q.2 j)) = g (a i) (a j) := by
        intro i j hlt
        rw [sum_eq_single (a i, a j)]
        · simp [ind, hlt.ne, hlt.ne']
        · rintro ⟨t, s⟩ hq hne
          have hts : t < s := (mem_filter.1 hq).2
          rcases ind_cases a t i with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
            rcases ind_cases a t j with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
            rcases ind_cases a s i with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
            rcases ind_cases a s j with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
            first
            | (rw [h1', h2', h3', h4']; norm_num; done)
            | (exact absurd (Prod.ext h1.symm h4.symm) hne)
            | (exfalso; linarith)
        · exact fun h => absurd (mem_filter.2 ⟨mem_product.2 ⟨hmem i, hmem j⟩, hlt⟩) h
      rcases lt_or_gt_of_ne hij with h | h
      · exact key h
      · rw [hg, ← key h]
        exact sum_congr rfl fun q _ => by ring
    · intro t _
      rcases ind_cases a t i with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
      · have h2 : ind a t j = 0 := ite_eq_right fun h => hij (h1.trans h.symm)
        rw [h2]; ring
      · rw [h1']; ring

/-- The coarse Peirce decomposition of `h`. -/
theorem coarse_decomp (x h : J) :
    h = ∑ t ∈ eigs x, coarseDiag x t h + ∑ q ∈ eigPairs x, coarseOff x q.1 q.2 h := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  have h1 := F.mult_sum (eigs (F.diag a)) (fun _ => 1) (fun t i j => ind a t i * ind a t j) h
  have h2 := F.mult_sum (eigPairs (F.diag a)) (fun _ => 1)
    (fun q i j => (ind a q.1 i + ind a q.1 j) * (ind a q.2 i + ind a q.2 j)) h
  simp only [one_smul, ← F.coarseDiag_eq, ← F.coarseOff_eq] at h1 h2
  rw [h1, h2, ← LinearMap.add_apply, F.mult_add]
  conv_lhs => rw [show h = F.mult (fun _ _ => 1) h by rw [F.mult_one]; rfl]
  congr 2; funext i j
  have h3 := ind_sum F a (fun _ => 1) (g := fun _ _ => 1) (fun _ _ => rfl) i j
  rw [h3, ite_id]

omit [FiniteDimensional ℝ J] [TraceForm J] [Fintype ι] [LinearOrder ι] [NormedAddCommGroup J]
  [InnerProductSpace ℝ J] [EuclideanJordan J] in
lemma ind_one {a : ι → ℝ} {t : ℝ} {i j : ι} (h : (ind a t i + ind a t j) / 2 = 1) :
    a i = t ∧ a j = t := by
  rcases ind_cases a t i with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases ind_cases a t j with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1', h2'] at h <;>
    first | exact ⟨h1, h2⟩ | (norm_num at h)

omit [FiniteDimensional ℝ J] [TraceForm J] [Fintype ι] [LinearOrder ι] [NormedAddCommGroup J]
  [InnerProductSpace ℝ J] [EuclideanJordan J] in
lemma ind_half {a : ι → ℝ} {t s : ℝ} (hts : t ≠ s) {i j : ι}
    (h : (ind a t i + ind a t j) / 2 = 1 / 2) (h' : (ind a s i + ind a s j) / 2 = 1 / 2) :
    (a i = t ∧ a j = s) ∨ (a i = s ∧ a j = t) := by
  rcases ind_cases a t i with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases ind_cases a t j with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1', h2'] at h <;>
    rcases ind_cases a s i with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rcases ind_cases a s j with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;> rw [h3', h4'] at h' <;>
    first
    | exact .inl ⟨h1, h4⟩
    | exact .inr ⟨h3, h2⟩
    | (exfalso; norm_num at h; done)
    | (exfalso; norm_num at h'; done)
    | exact absurd (h1.symm.trans h3) hts
    | exact absurd (h2.symm.trans h4) hts

/-- A multiplier on an element of `V_1(E_s)`. -/
lemma Frame.mult_of_mem_one (F : Frame J ι) (a : ι → ℝ) {s : ℝ} {v : J}
    (hv : v ∈ V 1 (specIdem (F.diag a) s)) {m : ι → ι → ℝ} {t : ℝ}
    (h : ∀ i j, a i = s → a j = s → m i j = t) : F.mult m v = t • v := by
  rw [mem_V, F.L_specIdem] at hv
  exact F.mult_eq_of hv hv fun i j h1 _ => h i j (ind_one h1).1 (ind_one h1).2

/-- A multiplier on an element of `V_{1/2}(E_s) ∩ V_{1/2}(E_u)`. -/
lemma Frame.mult_of_mem_half (F : Frame J ι) (a : ι → ℝ) {s u : ℝ} (hsu : s ≠ u) {v : J}
    (hv : v ∈ V (1 / 2) (specIdem (F.diag a) s) ⊓ V (1 / 2) (specIdem (F.diag a) u))
    {m : ι → ι → ℝ} {t : ℝ}
    (h : ∀ i j, (a i = s ∧ a j = u) ∨ (a i = u ∧ a j = s) → m i j = t) : F.mult m v = t • v := by
  have h1 := mem_V.1 hv.1
  have h2 := mem_V.1 hv.2
  rw [F.L_specIdem] at h1 h2
  exact F.mult_eq_of h1 h2 fun i j h3 h4 => h i j (ind_half hsu h3 h4)

/-- The coarse Peirce decomposition is unique: the components of `∑ h_a + ∑_{a<b} h_ab`, with
`h_a ∈ V_1(E_a)` and `h_ab ∈ V_{1/2}(E_a) ∩ V_{1/2}(E_b)`, are `h_a` and `h_ab`. -/
theorem coarse_unique (x : J) (hd : ℝ → J) (ho : ℝ → ℝ → J)
    (h1 : ∀ t ∈ eigs x, hd t ∈ V 1 (specIdem x t))
    (h2 : ∀ q ∈ eigPairs x, ho q.1 q.2 ∈ V (1 / 2) (specIdem x q.1) ⊓ V (1 / 2) (specIdem x q.2)) :
    let h := ∑ t ∈ eigs x, hd t + ∑ q ∈ eigPairs x, ho q.1 q.2
    (∀ t ∈ eigs x, coarseDiag x t h = hd t) ∧
      ∀ q ∈ eigPairs x, coarseOff x q.1 q.2 h = ho q.1 q.2 := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  intro h
  constructor
  · intro t ht
    rw [F.coarseDiag_eq, map_add, map_sum, map_sum, sum_eq_single t, sum_eq_zero, add_zero]
    · rw [F.mult_of_mem_one a (h1 t ht) (t := 1) fun i j hi hj => by simp [ind, hi, hj], one_smul]
    · intro q hq
      have hne := (mem_filter.1 hq).2.ne
      rw [F.mult_of_mem_half a hne (h2 q hq) (t := 0) fun i j hij => ?_, zero_smul]
      by_cases hi : a i = t
      · have hj : a j ≠ t := by
          rcases hij with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact fun h5 => hne (h3.symm.trans (hi.trans (h5.symm.trans h4)))
          · exact fun h5 => hne (h4.symm.trans (h5.trans (hi.symm.trans h3)))
        simp [ind, hj]
      · simp [ind, hi]
    · intro s hs hst
      rw [F.mult_of_mem_one a (h1 s hs) (t := 0) fun i j hi hj => by simp [ind, hi, hst], zero_smul]
    · exact fun h => absurd ht h
  · intro q hq
    have hlt := (mem_filter.1 hq).2
    rw [F.coarseOff_eq, map_add, map_sum, map_sum, sum_eq_zero, zero_add, sum_eq_single q]
    · rw [F.mult_of_mem_half a hlt.ne (h2 q hq) (t := 1) fun i j hij => ?_, one_smul]
      rcases hij with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [ind, h3, h4, hlt.ne, hlt.ne']
    · intro q' hq' hne
      have hlt' := (mem_filter.1 hq').2
      rw [F.mult_of_mem_half a hlt'.ne (h2 q' hq') (t := 0) fun i j hij => ?_, zero_smul]
      by_contra hcon
      obtain ⟨c1, c2⟩ := mul_ne_zero_iff.1 hcon
      have key : ∀ u, ind a u i + ind a u j ≠ 0 → u = q'.1 ∨ u = q'.2 := fun u hu => by
        rcases ind_cases a u i with ⟨h5, h5'⟩ | ⟨h5, h5'⟩
        · rcases hij with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact .inl (h5.symm.trans h3)
          · exact .inr (h5.symm.trans h3)
        · rcases ind_cases a u j with ⟨h6, h6'⟩ | ⟨h6, h6'⟩
          · rcases hij with ⟨-, h3⟩ | ⟨-, h3⟩
            · exact .inr (h6.symm.trans h3)
            · exact .inl (h6.symm.trans h3)
          · exact absurd (by rw [h5', h6', add_zero]) hu
      refine hne ?_
      rcases key _ c1 with h5 | h5 <;> rcases key _ c2 with h6 | h6
      · linarith
      · exact Prod.ext h5.symm h6.symm
      · linarith
      · linarith
    · exact fun h => absurd hq h
    · intro s hs
      rw [F.mult_of_mem_one a (h1 s hs) (t := 0) fun i j hi hj => ?_, zero_smul]
      by_cases h3 : s = q.1
      · simp [ind, hi, hj, (h3.trans_lt hlt).ne]
      · simp [ind, hi, hj, h3]

/-! ### Theorem 7.10, coarse form -/

omit [LinearOrder ι] in
lemma Frame.tr_specIdem (F : Frame J ι) (a : ι → ℝ) (t : ℝ) :
    tr (specIdem (F.diag a) t) = ∑ i, ind a t i := by
  rw [specIdem_diag, F.tr_diag]; rfl

omit [LinearOrder ι] in
/-- The sum of a function over the eigenvalues with multiplicity. -/
lemma Frame.sum_eigs (F : Frame J ι) (a : ι → ℝ) (f : ℝ → ℝ) :
    ∑ t ∈ eigs (F.diag a), tr (specIdem (F.diag a) t) * f t = ∑ i, f (a i) := by
  simp only [F.tr_specIdem, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (a i)]
  · simp [ind]
  · intro t _ ht; simp [ind, ht.symm]
  · intro h; rw [eigs_diag] at h; exact absurd (mem_image_of_mem _ (mem_univ i)) h

omit [LinearOrder ι] in
lemma Frame.eigWeight_eq (F : Frame J ι) (a : ι → ℝ) (i : ι) :
    eigWeight (F.diag a) (a i) = weights a i := by
  rw [eigWeight, F.sum_eigs a Real.exp]; rfl

/-- Theorem 7.10: `Γ_J(x) = ∑_a w_a E_a`, with `Z = tr (exp x)`. -/
theorem gibbs_eq_eigWeight (x : J) :
    gibbs x = ∑ t ∈ eigs x, eigWeight x t • specIdem x t ∧
      ∑ s ∈ eigs x, tr (specIdem x s) * Real.exp s = tr (jexp x) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  refine ⟨?_, by rw [F.sum_eigs a Real.exp, tr_jexp_diag]⟩
  rw [gibbs_eq_weights, F.diag_def]
  simp only [specIdem_diag, F.diag_def fun i => if a i = _ then (1 : ℝ) else 0, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (a i)]
  · rw [F.eigWeight_eq]; simp
  · intro t _ ht; simp [ht.symm]
  · intro h; rw [eigs_diag] at h; exact absurd (mem_image_of_mem _ (mem_univ i)) h

omit [TraceForm J] in
lemma tr_coarseDiag (x : J) (t : ℝ) (h : J) : tr (coarseDiag x t h) = ⟪specIdem x t, h⟫_ℝ := by
  rw [tr, coarseDiag, P_symmetric, P_apply_e, (isIdem_specIdem x t : _ = _), real_inner_comm]

/-- `∑_a w_a tr h_aa = ⟨Γ_J(x), h⟩`. -/
lemma sum_tr_coarseDiag (x h : J) :
    ∑ t ∈ eigs x, eigWeight x t * tr (coarseDiag x t h) = ⟪gibbs x, h⟫_ℝ := by
  rw [(gibbs_eq_eigWeight x).1, sum_inner]
  exact sum_congr rfl fun t _ => by rw [tr_coarseDiag, inner_smul_left, conj_trivial]

/-- The multiplier part of the Gibbs differential in the coarse blocks. -/
lemma Frame.mult_lmw_eq (F : Frame J ι) (a : ι → ℝ) (h : J) :
    F.mult (lmw a) h = ∑ t ∈ eigs (F.diag a), eigWeight (F.diag a) t • coarseDiag (F.diag a) t h +
      ∑ q ∈ eigPairs (F.diag a), Lm (eigWeight (F.diag a) q.1) (eigWeight (F.diag a) q.2) •
        coarseOff (F.diag a) q.1 q.2 h := by
  simp only [F.coarseDiag_eq, F.coarseOff_eq]
  rw [F.mult_sum, F.mult_sum (eigPairs (F.diag a))
    (fun q => Lm (eigWeight (F.diag a) q.1) (eigWeight (F.diag a) q.2)), ← LinearMap.add_apply,
    F.mult_add]
  congr 2; funext i j
  rw [ind_sum F a (eigWeight (F.diag a))
    (g := fun t s => Lm (eigWeight (F.diag a) t) (eigWeight (F.diag a) s))
    (fun _ _ => Lm_comm _ _) i j, F.eigWeight_eq, F.eigWeight_eq, lmw]
  split_ifs with hij
  · rw [weights, weights, hij, Lm_self]
  · rfl

variable [Nontrivial J]

/-- Theorem 7.10, equation (14): for every `x`, with the distinct eigenvalues `θ_a`,
their spectral idempotents `E_a`, the weights `w_a = e^{θ_a} / Z` and the components `h_aa`, `h_ab`
of `h`,
`DΓ(x)[h] = ∑_a w_a h_aa + ∑_{a<b} Lm(w_a, w_b) h_ab - (∑_a w_a tr h_aa) Γ(x)`. -/
theorem fderiv_gibbs_coarse (x h : J) :
    fderiv ℝ gibbs x h =
      ∑ t ∈ eigs x, eigWeight x t • coarseDiag x t h +
        ∑ q ∈ eigPairs x, Lm (eigWeight x q.1) (eigWeight x q.2) • coarseOff x q.1 q.2 h -
        (∑ t ∈ eigs x, eigWeight x t * tr (coarseDiag x t h)) • gibbs x := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank x
  rw [sum_tr_coarseDiag, ← F.mult_lmw_eq, fderiv_gibbs_mult]

end coarse

/-! ### Corollary 7.11 -/

omit [LinearOrder ι]

/-- The bilinear form `g_x(h, k) = ⟨h, DΓ(x)[k]⟩`. -/
noncomputable def gibbsForm (x h k : J) : ℝ := ⟪h, fderiv ℝ gibbs x k⟫_ℝ

/-- Corollary 7.11: `g_x` is the Hessian of `Ψ_J`. -/
theorem gibbsForm_eq_hessian (x h k : J) :
    gibbsForm x h k = fderiv ℝ (fderiv ℝ (logPart J)) x k h := by
  have h1 : fderiv ℝ (logPart J) = fun y => innerSL ℝ (gibbs y) :=
    funext fun y => (hasFDerivAt_logPart y).fderiv
  have h2 : HasFDerivAt (fun y : J => innerSL ℝ (gibbs y))
      ((innerSL ℝ : J →L[ℝ] J →L[ℝ] ℝ).comp (fderiv ℝ gibbs x)) x :=
    (innerSL ℝ : J →L[ℝ] J →L[ℝ] ℝ).hasFDerivAt.comp x (hasFDerivAt_gibbs x)
  rw [h1, h2.fderiv, gibbsForm, real_inner_comm]; rfl

/-- The Hessian form in the blocks of a frame that diagonalizes `x`, at every `x`. -/
lemma gibbsForm_frame [LinearOrder ι] (F : Frame J ι) (a : ι → ℝ) (h k : J) :
    gibbsForm (F.diag a) h k =
      ∑ i, weights a i * (⟪h, F.c i⟫_ℝ * ⟪k, F.c i⟫_ℝ) -
        (∑ i, weights a i * ⟪h, F.c i⟫_ℝ) * (∑ i, weights a i * ⟪k, F.c i⟫_ℝ) +
        ∑ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) *
          ⟪F.proj p.1.1 p.1.2 h, F.proj p.1.1 p.1.2 k⟫_ℝ := by
  rw [gibbsForm, fderiv_gibbs_mult, inner_sub_right, F.inner_mult, inner_smul_right,
    real_inner_comm (gibbs _) h, F.inner_weights, F.inner_weights]
  simp only [lmw_self]
  change _ + ∑ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) * _ - _ = _
  ring

/-- Corollary 7.11: the Hessian form is symmetric. -/
theorem gibbsForm_symm (x h k : J) : gibbsForm x h k = gibbsForm x k h := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank x
  rw [gibbsForm_frame, gibbsForm_frame]
  simp only [real_inner_comm (F.proj _ _ k), mul_comm ⟪h, F.c _⟫_ℝ]
  ring

/-- Corollary 7.11, first formula: at `x = ∑ λ_i c_i`,
`g_x(h, h) = ∑ w_i h_i² - (∑ w_i h_i)² + ∑_{i<j} Lm(w_i, w_j) ‖h_ij‖²`. The formula holds for every
spectrum, simple or not. -/
theorem gibbsForm_simple [LinearOrder ι] (F : Frame J ι) (a : ι → ℝ) (h : J) :
    gibbsForm (F.diag a) h h =
      ∑ i, weights a i * ⟪h, F.c i⟫_ℝ ^ 2 - (∑ i, weights a i * ⟪h, F.c i⟫_ℝ) ^ 2 +
        ∑ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) * ‖F.proj p.1.1 p.1.2 h‖ ^ 2 := by
  rw [gibbsForm_frame]
  simp only [real_inner_self_eq_norm_sq, pow_two]

/-- Corollary 7.11, second formula, with the coarse components at every `x`:
`g_x(h, h) = ∑_a w_a ‖h_aa‖² - (∑_a w_a tr h_aa)² + ∑_{a<b} Lm(w_a, w_b) ‖h_ab‖²`. -/
theorem gibbsForm_coarse (x h : J) :
    gibbsForm x h h =
      ∑ t ∈ eigs x, eigWeight x t * ‖coarseDiag x t h‖ ^ 2 -
        (∑ t ∈ eigs x, eigWeight x t * tr (coarseDiag x t h)) ^ 2 +
        ∑ q ∈ eigPairs x, Lm (eigWeight x q.1) (eigWeight x q.2) * ‖coarseOff x q.1 q.2 h‖ ^ 2 := by
  have h1 : ∀ t, ⟪h, coarseDiag x t h⟫_ℝ = ‖coarseDiag x t h‖ ^ 2 := fun t => by
    obtain ⟨F, a, rfl⟩ := exists_frame_rank x
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [coarseDiag, P_symmetric, ← coarseDiag, ← coarseDiag, F.coarseDiag_eq a t h,
      F.coarseDiag_eq, ← LinearMap.comp_apply, F.mult_comp]
    rw [F.coarseDiag_eq]
    congr 3; funext i j
    rcases ind_cases a t i with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
      rcases ind_cases a t j with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h1, h2] <;> norm_num
  have h2 : ∀ q ∈ eigPairs x, ⟪h, coarseOff x q.1 q.2 h⟫_ℝ = ‖coarseOff x q.1 q.2 h‖ ^ 2 :=
    fun q hq => by
      have hne := (mem_filter.1 hq).2.ne
      have h3 := coarseOff_mem x hne h
      have h4 : coarseOff x q.1 q.2 (coarseOff x q.1 q.2 h) = coarseOff x q.1 q.2 h := by
        have h5 := mem_V.1 h3.1
        have h6 := mem_V.1 h3.2
        conv_lhs => rw [coarseOff]
        rw [h6, map_smul, h5]; module
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [← h4]
      conv_lhs => rw [coarseOff, inner_smul_right, ← inner_L, ← inner_L]
      conv_rhs => rw [coarseOff_comm x q.1 q.2 h]
      nth_rewrite 2 [coarseOff]
      rw [inner_smul_left, conj_trivial, coarseOff_comm x q.2 q.1 h]
  rw [gibbsForm, fderiv_gibbs_coarse, inner_sub_right, inner_add_right, inner_sum, inner_sum,
    inner_smul_right, real_inner_comm (gibbs x), ← sum_tr_coarseDiag, pow_two,
    add_sub_right_comm]
  congr 1
  · congr 1
    exact sum_congr rfl fun t _ => by rw [inner_smul_right, h1]
  · exact sum_congr rfl fun q hq => by rw [inner_smul_right, h2 q hq]

/-- Corollary 7.11: the form is positive semidefinite and its kernel is `ℝ e`, at every `x`. -/
theorem gibbsForm_nonneg (x h : J) :
    0 ≤ gibbsForm x h h ∧ (gibbsForm x h h = 0 ↔ ∃ t : ℝ, h = t • e) := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank x
  have := F.nonempty
  rw [gibbsForm_simple]
  set m := ∑ i, weights a i * ⟪h, F.c i⟫_ℝ with hm
  have h1 : ∑ i, weights a i * ⟪h, F.c i⟫_ℝ ^ 2 - m ^ 2 =
      ∑ i, weights a i * (⟪h, F.c i⟫_ℝ - m) ^ 2 := by
    have : ∀ i, weights a i * (⟪h, F.c i⟫_ℝ - m) ^ 2 = weights a i * ⟪h, F.c i⟫_ℝ ^ 2 -
        2 * m * (weights a i * ⟪h, F.c i⟫_ℝ) + m ^ 2 * weights a i := fun i => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_weights]
    rw [← hm]; ring
  rw [h1]
  have h2 : 0 ≤ ∑ i, weights a i * (⟪h, F.c i⟫_ℝ - m) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (weights_pos a i).le (sq_nonneg _)
  have h3 : 0 ≤ ∑ p : Pair (Fin (rank J)),
      Lm (weights a p.1.1) (weights a p.1.2) * ‖F.proj p.1.1 p.1.2 h‖ ^ 2 :=
    sum_nonneg fun p _ => mul_nonneg (lmw_pos a _ _).le (sq_nonneg _)
  refine ⟨add_nonneg h2 h3, fun h0 => ⟨m, ?_⟩, ?_⟩
  · obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg h2 h3).1 h0
    rw [sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (weights_pos a i).le (sq_nonneg _)] at h4
    rw [sum_eq_zero_iff_of_nonneg fun p _ =>
      mul_nonneg (Lm_pos (weights_pos a _) (weights_pos a _)).le (sq_nonneg _)] at h5
    rw [F.decomp h, ← F.diag_const, F.diag_def,
      sum_eq_zero (s := univ (α := Pair _)) fun p hp => ?_, add_zero]
    · refine sum_congr rfl fun i hi => ?_
      have := (mul_eq_zero.1 (h4 i hi)).resolve_left (weights_pos a i).ne'
      rw [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)]
    · have := (mul_eq_zero.1 (h5 p hp)).resolve_left (lmw_pos a _ _).ne'
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · rintro ⟨t, rfl⟩
    have h4 : ∀ i, ⟪t • (e : J), F.c i⟫_ℝ = t := fun i => by
      rw [inner_smul_left, F.inner_e_c, conj_trivial, mul_one]
    have h5 : m = t := by simp only [hm, h4, ← sum_mul, sum_weights, one_mul]
    simp only [h4, h5, sub_self]
    rw [sum_eq_zero fun i _ => by ring, sum_eq_zero fun p _ => ?_, add_zero]
    rw [map_smul, ← F.diag_one, F.diag_def, map_sum, sum_eq_zero fun k _ => by
      rw [map_smul, F.proj_c p.ne, smul_zero], smul_zero, norm_zero]; ring

/-- Corollary 7.11: `g` is a real-analytic Riemannian metric on `J₀`: the forms depend analytically
on `x` and are positive definite on `J₀`. -/
theorem gibbsForm_metric :
    (∀ x : J, AnalyticAt ℝ (fun x : J => fderiv ℝ gibbs x) x) ∧
      ∀ x : J, ∀ h ∈ J0 J, h ≠ 0 → 0 < gibbsForm x h h := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  refine ⟨fun x => (analyticAt_gibbs x).fderiv, fun x h hh h0 => ?_⟩
  refine lt_of_le_of_ne (gibbsForm_nonneg x h).1 fun h1 => h0 ?_
  obtain ⟨t, rfl⟩ := (gibbsForm_nonneg x h).2.1 h1.symm
  rw [mem_J0, tr_smul, tr_e] at hh
  have hr : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
  rw [(mul_eq_zero.1 hh).resolve_right hr, zero_smul]

end GibbsChart
