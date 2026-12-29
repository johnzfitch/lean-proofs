/-
"Identity-Protected Recency Transport", Theorem 3.5, the abstract part: a Hilbert space that is the
orthogonal sum of countably many copies of a space `E`, and the operators that multiply the
component of number `n` by a number `m n`.

`V n` is the embedding of the copy of number `n`, and `co V n` is its adjoint, which gives the
component of a vector. Mathlib has the unitary map onto the space of square-summable sequences.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace RecencyTransport

open Filter Topology ComplexConjugate
open scoped InnerProduct ENNReal

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {V : ℕ → E →ₗᵢ[ℂ] H}

/-- The component of number `n` of a vector: the adjoint of the embedding `V n`. -/
noncomputable def co (V : ℕ → E →ₗᵢ[ℂ] H) (n : ℕ) : H →L[ℂ] E := (V n).toContinuousLinearMap†

lemma inner_co (n : ℕ) (x : E) (g : H) : inner ℂ x (co V n g) = inner ℂ (V n x) g :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

/-- The projection onto the copy of number `n`. -/
noncomputable def proj (V : ℕ → E →ₗᵢ[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (V n).toContinuousLinearMap ∘L co V n

@[simp] lemma proj_apply (n : ℕ) (g : H) : proj V n g = V n (co V n g) := rfl

/-- Multiplication by a bounded sequence in the space of square-summable sequences. -/
noncomputable def mulLp (m : ℕ → ℂ) (C : ℝ) (hC : ∀ n, ‖m n‖ ≤ C) :
    lp (fun _ : ℕ => E) 2 →L[ℂ] lp (fun _ : ℕ => E) 2 :=
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hle : ∀ (w : lp (fun _ : ℕ => E) 2) (n : ℕ), ‖m n • w n‖ ^ (2 : ℝ≥0∞).toReal ≤
      C ^ (2 : ℝ≥0∞).toReal * ‖w n‖ ^ (2 : ℝ≥0∞).toReal := fun w n => by
    rw [norm_smul, ← Real.mul_rpow hC0 (norm_nonneg _)]
    gcongr
    exact hC n
  have hs : ∀ w : lp (fun _ : ℕ => E) 2,
      Summable fun n => C ^ (2 : ℝ≥0∞).toReal * ‖w n‖ ^ (2 : ℝ≥0∞).toReal :=
    fun w => ((lp.memℓp w).summable h2).mul_left _
  have hm : ∀ w : lp (fun _ : ℕ => E) 2, Memℓp (fun n => m n • w n) 2 := fun w =>
    memℓp_gen (Summable.of_nonneg_of_le (fun _ => by positivity) (hle w) (hs w))
  LinearMap.mkContinuous
    { toFun := fun w => ⟨fun n => m n • w n, hm w⟩
      map_add' := fun v w => lp.ext (funext fun n => smul_add _ _ _)
      map_smul' := fun c w => lp.ext (funext fun n => smul_comm _ _ _) } C fun w => by
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) h2).1 ?_
    rw [Real.mul_rpow hC0 (norm_nonneg _), lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2,
      ← tsum_mul_left]
    exact Summable.tsum_le_tsum (hle w) ((hm w).summable h2) (hs w)

omit [CompleteSpace E] in
lemma mulLp_apply (m : ℕ → ℂ) (C : ℝ) (hC : ∀ n, ‖m n‖ ≤ C) (w : lp (fun _ : ℕ => E) 2) (n : ℕ) :
    mulLp m C hC w n = m n • w n := rfl

/-- `V` presents `H` as the orthogonal sum of copies of `E`. -/
abbrev IsSum (V : ℕ → E →ₗᵢ[ℂ] H) : Prop := IsHilbertSum ℂ (fun _ : ℕ => E) V

namespace IsSum

variable (hV : IsSum V)
include hV

lemma co_apply (m n : ℕ) (x : E) : co V m (V n x) = if m = n then x else 0 := by
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_co]
  split_ifs with h
  · subst h; exact (V m).inner_map_map y x
  · rw [inner_zero_right]; exact hV.OrthogonalFamily h y x

lemma coe_equiv (g : H) (n : ℕ) : hV.linearIsometryEquiv g n = co V n g := by
  have h1 := hV.hasSum_linearIsometryEquiv_symm (hV.linearIsometryEquiv g)
  rw [LinearIsometryEquiv.symm_apply_apply] at h1
  have h2 := h1.mapL (co V n)
  simp only [hV.co_apply] at h2
  have h3 : ∀ i, (if n = i then hV.linearIsometryEquiv g i else 0) =
      if i = n then hV.linearIsometryEquiv g n else 0 := fun i => by
    by_cases h : i = n
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [h3] at h2
  exact ((hasSum_ite_eq n _).unique h2)

/-- A vector is determined by its components. -/
lemma ext_co {g h : H} (hgh : ∀ n, co V n g = co V n h) : g = h :=
  hV.linearIsometryEquiv.injective <| lp.ext <| funext fun n => by
    rw [hV.coe_equiv, hV.coe_equiv, hgh]

/-- A vector is the sum of its components. -/
lemma hasSum_proj (g : H) : HasSum (fun n => V n (co V n g)) g := by
  have h1 := hV.hasSum_linearIsometryEquiv_symm (hV.linearIsometryEquiv g)
  simpa only [LinearIsometryEquiv.symm_apply_apply, hV.coe_equiv] using h1

/-- Parseval's identity. -/
lemma hasSum_inner (g h : H) : HasSum (fun n => inner ℂ (co V n g) (co V n h)) (inner ℂ g h) := by
  have := lp.hasSum_inner (𝕜 := ℂ) (hV.linearIsometryEquiv g) (hV.linearIsometryEquiv h)
  simpa only [LinearIsometryEquiv.inner_map_map, hV.coe_equiv] using this

lemma hasSum_norm_sq (g : H) : HasSum (fun n => ‖co V n g‖ ^ 2) (‖g‖ ^ 2) := by
  have := (hV.hasSum_inner g g).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using this

/-- Every square-summable sequence is the sequence of components of a vector. -/
lemma exists_co {x : ℕ → E} (hx : Summable fun n => ‖x n‖ ^ 2) : ∃ g, ∀ n, co V n g = x n := by
  have h1 : Memℓp x 2 := memℓp_gen (by simpa using hx)
  refine ⟨hV.linearIsometryEquiv.symm ⟨x, h1⟩, fun n => ?_⟩
  rw [← hV.coe_equiv, LinearIsometryEquiv.apply_symm_apply]

omit hV in
open Classical in
/-- The operator that multiplies the component of number `n` by `m n`, for a bounded sequence `m`.
If `m` is not bounded, it is `0` by convention. -/
noncomputable def diag (hV : IsSum V) (m : ℕ → ℂ) : H →L[ℂ] H :=
  if h : ∃ C, ∀ n, ‖m n‖ ≤ C then
    (hV.linearIsometryEquiv.symm : lp (fun _ : ℕ => E) 2 →L[ℂ] H) ∘L mulLp m h.choose h.choose_spec
      ∘L (hV.linearIsometryEquiv : H →L[ℂ] lp (fun _ : ℕ => E) 2) else 0

variable {m m₁ m₂ : ℕ → ℂ} (hm : ∃ C, ∀ n, ‖m n‖ ≤ C) (h₁ : ∃ C, ∀ n, ‖m₁ n‖ ≤ C)
  (h₂ : ∃ C, ∀ n, ‖m₂ n‖ ≤ C)

include hm in
lemma co_diag (g : H) (n : ℕ) : co V n (hV.diag m g) = m n • co V n g := by
  rw [diag, dite_eq_left hm, ← hV.coe_equiv, ← hV.coe_equiv]
  simp only [ContinuousLinearMap.comp_apply]
  erw [LinearIsometryEquiv.apply_symm_apply]
  rfl

include hm in
lemma hasSum_diag (g : H) : HasSum (fun n => m n • proj V n g) (hV.diag m g) := by
  have := hV.hasSum_proj (hV.diag m g)
  simpa only [hV.co_diag hm, map_smul, proj_apply] using this

include hm in
lemma diag_apply (n : ℕ) (x : E) : hV.diag m (V n x) = m n • V n x := by
  refine hV.ext_co fun k => ?_
  rw [hV.co_diag hm, map_smul, hV.co_apply]
  split_ifs with h
  · rw [h]
  · simp

include hm in
/-- The operator is determined by its values on the copies of `E`. -/
lemma diag_unique {A : H →L[ℂ] H} (hA : ∀ n x, A (V n x) = m n • V n x) : A = hV.diag m := by
  ext1 g
  have h1 := (hV.hasSum_proj g).mapL A
  have h2 := (hV.hasSum_proj g).mapL (hV.diag m)
  simp only [hA, hV.diag_apply hm] at h1 h2
  exact h1.unique h2

lemma diag_one : hV.diag (fun _ => 1) = 1 :=
  (hV.diag_unique ⟨1, fun _ => by simp⟩ fun n x => by simp).symm

include h₁ h₂ in
lemma diag_mul : hV.diag (fun n => m₁ n * m₂ n) = hV.diag m₁ ∘L hV.diag m₂ := by
  have h3 : ∃ C, ∀ n, ‖m₁ n * m₂ n‖ ≤ C := by
    obtain ⟨C, hC⟩ := h₁
    obtain ⟨D, hD⟩ := h₂
    refine ⟨C * D, fun n => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hC n) (hD n) (norm_nonneg _) ((norm_nonneg _).trans (hC n))
  refine (hV.diag_unique h3 fun n x => ?_).symm
  rw [ContinuousLinearMap.comp_apply, hV.diag_apply h₂, map_smul, hV.diag_apply h₁, smul_smul,
    mul_comm]

include h₁ h₂ in
lemma diag_add_smul (c : ℂ) :
    hV.diag (fun n => m₁ n + c * m₂ n) = hV.diag m₁ + c • hV.diag m₂ := by
  have h3 : ∃ C, ∀ n, ‖m₁ n + c * m₂ n‖ ≤ C := by
    obtain ⟨C, hC⟩ := h₁
    obtain ⟨D, hD⟩ := h₂
    refine ⟨C + ‖c‖ * D, fun n => (norm_add_le _ _).trans (add_le_add (hC n) ?_)⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hD n) (norm_nonneg _)
  refine (hV.diag_unique h3 fun n x => ?_).symm
  rw [_root_.add_apply, _root_.smul_apply, hV.diag_apply h₂,
    hV.diag_apply h₁, smul_smul, add_smul]

include hm in
lemma adjoint_diag : (hV.diag m)† = hV.diag fun n => conj (m n) := by
  have h3 : ∃ C, ∀ n, ‖conj (m n)‖ ≤ C := by simpa using hm
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g h
  refine (hV.hasSum_inner _ _).unique ?_
  have := hV.hasSum_inner g (hV.diag m h)
  simp only [hV.co_diag hm, hV.co_diag h3, inner_smul_left, inner_smul_right, Complex.conj_conj]
    at this ⊢
  exact this

lemma norm_diag_le {C : ℝ} (hC : ∀ n, ‖m n‖ ≤ C) : ‖hV.diag m‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun g => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow]
  refine hasSum_le (fun n => ?_) (hV.hasSum_norm_sq (hV.diag m g))
    ((hV.hasSum_norm_sq g).mul_left _)
  rw [hV.co_diag ⟨C, hC⟩, norm_smul, mul_pow]
  gcongr
  exact hC n

/-- If `m n → 0` and `E` has finite dimension, then the operator is compact. -/
lemma isCompactOperator_diag [FiniteDimensional ℂ E] (h0 : Tendsto m atTop (𝓝 0)) :
    IsCompactOperator (hV.diag m) := by
  have hm : ∃ C, ∀ n, ‖m n‖ ≤ C := by
    obtain ⟨C, hC⟩ := h0.norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hp : ∀ n, IsCompactOperator (proj V n) := fun n =>
    (isCompactOperator_of_locallyCompactSpace_rng (V n).toContinuousLinearMap).comp_clm (co V n)
  have hs : ∀ N : ℕ, IsCompactOperator ⇑(∑ n ∈ Finset.range N, m n • proj V n) := fun N => by
    induction N with
    | zero => simpa using isCompactOperator_zero
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact ih.add ((hp N).smul (m N))
  refine isCompactOperator_of_tendsto (F := fun N : ℕ => ∑ n ∈ Finset.range N, m n • proj V n)
    (l := atTop) ?_ (.of_forall hs)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h0) (ε / 2) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h1 : (∑ n ∈ Finset.range k, m n • proj V n) - hV.diag m =
      hV.diag (fun n => if n < k then 0 else -m n) := by
    refine hV.diag_unique ?_ fun n x => ?_
    · obtain ⟨C, hC⟩ := hm
      refine ⟨C, fun n => ?_⟩
      split_ifs
      · simpa using (norm_nonneg _).trans (hC 0)
      · simpa using hC n
    · rw [_root_.sub_apply, hV.diag_apply hm, _root_.sum_apply]
      simp only [_root_.smul_apply, proj_apply, hV.co_apply]
      by_cases h : n < k
      · rw [Finset.sum_eq_single n (fun i _ hi => by simp [hi])
          (fun hi => absurd (Finset.mem_range.2 h) hi)]
        simp [h]
      · rw [Finset.sum_eq_zero fun i hi => by
          have : i ≠ n := fun hin => h (hin ▸ Finset.mem_range.1 hi)
          simp [this]]
        simp [h]
  rw [dist_eq_norm, h1]
  refine (hV.norm_diag_le (C := ε / 2) fun n => ?_).trans_lt (by linarith)
  split_ifs with h
  · simp only [norm_zero]; positivity
  · have := hN n (by omega)
    rw [dist_zero_right] at this
    rw [norm_neg]; exact this.le

/-- The projections are orthogonal projections, and annihilate each other. -/
lemma proj_mul_proj (i j : ℕ) : proj V i ∘L proj V j = if i = j then proj V i else 0 := by
  ext1 g
  rw [ContinuousLinearMap.comp_apply, proj_apply, proj_apply, hV.co_apply]
  split_ifs with h
  · rw [h, proj_apply]
  · simp

omit hV in
lemma isSelfAdjoint_proj (n : ℕ) : IsSelfAdjoint (proj V n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g h => ?_).symm
  rw [proj_apply, proj_apply, ← inner_co, ← inner_conj_symm g, ← inner_co, inner_conj_symm]

lemma range_proj (n : ℕ) : LinearMap.range (proj V n).toLinearMap =
    LinearMap.range (V n).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩; exact ⟨co V n g, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨V n x, by simp [hV.co_apply]⟩

end IsSum

end RecencyTransport
