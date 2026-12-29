/-
Orthonormal bases of `L²(μ)` that are given by functions, with Parseval's identity in terms of
integrals.

The papers of the shadow series expand a shadow in the eigenfunctions of an operator and use
Parseval's identity, for functions with values in `ℝ^d`. `IsL2Basis` says what this needs, namely
orthonormality and completeness, and the lemmas turn it into identities between integrals and sums.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

namespace RecencyOperator

open MeasureTheory Finset

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : ℕ → α → ℝ}

/-- The functions `φ n` are an orthonormal basis of the real space `L²(μ)`: they are orthonormal,
and a square-integrable function that is orthogonal to all of them vanishes almost everywhere. -/
structure IsL2Basis (μ : Measure α) (φ : ℕ → α → ℝ) : Prop where
  memLp : ∀ n, MemLp (φ n) 2 μ
  ortho : ∀ m n, ∫ t, φ m t * φ n t ∂μ = if m = n then 1 else 0
  complete : ∀ f, MemLp f 2 μ → (∀ n, ∫ t, f t * φ n t ∂μ = 0) → f =ᵐ[μ] 0

lemma inner_toLp {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t, f t * g t ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2]; simp [mul_comm]

lemma integrable_mul {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t => f t * g t) μ := hf.integrable_mul hg

namespace IsL2Basis

variable (h : IsL2Basis μ φ)
include h

lemma orthonormal : Orthonormal ℝ fun n => (h.memLp n).toLp (φ n) := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_toLp, h.ortho]

lemma orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range fun n => (h.memLp n).toLp (φ n)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  have hx2 := Lp.memLp x
  have h0 := h.complete x hx2 fun n => by
    have := hx _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [← Lp.toLp_coeFn x hx2, inner_toLp] at this
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _)
  exact (Lp.eq_zero_iff_ae_eq_zero).2 h0

/-- The Hilbert basis of `L²(μ)` with the elements `φ n`. -/
noncomputable def basis : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot h.orthonormal h.orthogonal_eq_bot

lemma basis_apply (n : ℕ) : h.basis n = (h.memLp n).toLp (φ n) := by
  rw [basis, HilbertBasis.coe_mkOfOrthogonalEqBot]

lemma coeFn_basis (n : ℕ) : h.basis n =ᵐ[μ] φ n := by
  rw [basis_apply]; exact (h.memLp n).coeFn_toLp

/-- Parseval's identity for a product. -/
theorem hasSum_mul {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun n => (∫ t, f t * φ n t ∂μ) * ∫ t, g t * φ n t ∂μ) (∫ t, f t * g t ∂μ) := by
  have := h.basis.hasSum_inner_mul_inner (hf.toLp f) (hg.toLp g)
  simp only [basis_apply, inner_toLp] at this
  convert! this using 3
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _)

/-- Parseval's identity. -/
theorem hasSum_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    HasSum (fun n => (∫ t, f t * φ n t ∂μ) ^ 2) (∫ t, f t ^ 2 ∂μ) := by
  simpa only [sq] using h.hasSum_mul hf hf

/-- Two functions with the same coefficients agree almost everywhere. -/
theorem ae_eq {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : ∀ n, ∫ t, f t * φ n t ∂μ = ∫ t, g t * φ n t ∂μ) : f =ᵐ[μ] g := by
  have := h.complete (f - g) (hf.sub hg) fun n => by
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul hf (h.memLp n)) (integrable_mul hg (h.memLp n)), hfg, sub_self]
  filter_upwards [this] with t ht
  exact sub_eq_zero.1 ht

/-- Every square-summable sequence is the sequence of coefficients of a function in `L²(μ)`. -/
theorem exists_coeff {c : ℕ → ℝ} (hc : Summable fun n => c n ^ 2) :
    ∃ f, MemLp f 2 μ ∧ ∀ n, ∫ t, f t * φ n t ∂μ = c n := by
  have hc' : Memℓp c 2 := by
    refine memℓp_gen ?_
    simpa using hc
  refine ⟨h.basis.repr.symm ⟨c, hc'⟩, Lp.memLp _, fun n => ?_⟩
  have h1 : h.basis.repr (h.basis.repr.symm ⟨c, hc'⟩) n = c n := by simp
  rw [← h1, h.basis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_basis n] with t ht
  rw [ht]; simp

lemma memLp_sum (c : ℕ → ℝ) (r : ℕ) : MemLp (fun t => ∑ n ∈ range r, c n * φ n t) 2 μ :=
  memLp_finsetSum _ fun n _ => (h.memLp n).const_mul _

/-- The coefficients of a finite sum. -/
lemma coeff_sum (c : ℕ → ℝ) (r m : ℕ) :
    ∫ t, (∑ n ∈ range r, c n * φ n t) * φ m t ∂μ = if m < r then c m else 0 := by
  have e : ∀ t, (∑ n ∈ range r, c n * φ n t) * φ m t = ∑ n ∈ range r, c n * (φ n t * φ m t) :=
    fun t => by rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [e]
  rw [integral_finsetSum _ fun n _ => (integrable_mul (h.memLp n) (h.memLp m)).const_mul _]
  simp_rw [integral_const_mul, h.ortho]
  simp

/-- The squared norm of the remainder after `r` terms is the sum of the remaining squared
coefficients. -/
theorem hasSum_tail {f : α → ℝ} (hf : MemLp f 2 μ) (r : ℕ) :
    HasSum (fun n => (∫ t, f t * φ (n + r) t ∂μ) ^ 2)
      (∫ t, (f t - ∑ n ∈ range r, (∫ s, f s * φ n s ∂μ) * φ n t) ^ 2 ∂μ) := by
  set c : ℕ → ℝ := fun n => ∫ s, f s * φ n s ∂μ with hc
  have hs := h.memLp_sum c r
  have h1 := h.hasSum_sq (hf.sub hs)
  have e : ∀ m, ∫ t, (f - fun t => ∑ n ∈ range r, c n * φ n t) t * φ m t ∂μ =
      if m < r then 0 else c m := fun m => by
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul hf (h.memLp m)) (integrable_mul hs (h.memLp m)),
      h.coeff_sum c r m]
    split_ifs <;> simp [hc]
  simp_rw [e] at h1
  rw [← hasSum_nat_add_iff' r] at h1
  have h0 : ∑ i ∈ range r, (if i < r then 0 else c i) ^ 2 = 0 :=
    sum_eq_zero fun i hi => by rw [ite_eq_left (mem_range.1 hi)]; simp
  rw [h0, sub_zero] at h1
  simpa using h1

/-! ### Functions with values in `ℝ^d` -/

variable {d : ℕ}

omit h in
lemma memLp_apply {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) (i : Fin d) :
    MemLp (fun t => f t i) 2 μ := (memLp_piLp_iff.1 hf) i

omit h in
lemma integral_apply {f : α → EuclideanSpace ℝ (Fin d)} (hf : Integrable f μ) (i : Fin d) :
    (∫ t, f t ∂μ) i = ∫ t, f t i ∂μ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf).symm

omit h in
lemma integral_norm_sq {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) :
    ∫ t, ‖f t‖ ^ 2 ∂μ = ∑ i, ∫ t, f t i ^ 2 ∂μ := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum _ fun i _ => (memLp_apply hf i).integrable_sq

lemma integrable_smul {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) (n : ℕ) :
    Integrable (fun t => φ n t • f t) μ := memLp_one_iff_integrable.1 ((h.memLp n).smul hf)

lemma coeff_apply {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) (n : ℕ) (i : Fin d) :
    (∫ t, φ n t • f t ∂μ) i = ∫ t, f t i * φ n t ∂μ := by
  rw [integral_apply (h.integrable_smul hf n)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp [mul_comm])

/-- Parseval's identity for the remainder, for functions with values in `ℝ^d`. -/
theorem hasSum_tail_vec {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) (r : ℕ) :
    HasSum (fun n => ‖∫ t, φ (n + r) t • f t ∂μ‖ ^ 2)
      (∫ t, ‖f t - ∑ n ∈ range r, φ n t • ∫ s, φ n s • f s ∂μ‖ ^ 2 ∂μ) := by
  have hm : MemLp (fun t => f t - ∑ n ∈ range r, φ n t • ∫ s, φ n s • f s ∂μ) 2 μ := by
    refine hf.sub (memLp_finsetSum _ fun n _ => ?_)
    rw [memLp_piLp_iff]
    exact fun i => by simpa [mul_comm] using (h.memLp n).const_mul ((∫ s, φ n s • f s ∂μ) i)
  rw [integral_norm_sq hm]
  simp_rw [EuclideanSpace.real_norm_sq_eq, h.coeff_apply hf]
  refine hasSum_sum fun i _ => ?_
  have e : ∀ t, (f t - ∑ n ∈ range r, φ n t • ∫ s, φ n s • f s ∂μ) i =
      f t i - ∑ n ∈ range r, (∫ s, f s i * φ n s ∂μ) * φ n t := fun t => by
    simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact congrArg _ (sum_congr rfl fun n _ => by rw [h.coeff_apply hf n i, mul_comm])
  simp_rw [e]
  exact h.hasSum_tail (memLp_apply hf i) r

theorem hasSum_sq_vec {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) :
    HasSum (fun n => ‖∫ t, φ n t • f t ∂μ‖ ^ 2) (∫ t, ‖f t‖ ^ 2 ∂μ) := by
  simpa using h.hasSum_tail_vec hf 0

end IsL2Basis

end RecencyOperator
