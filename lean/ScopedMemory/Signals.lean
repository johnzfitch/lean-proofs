/-
"Scoped Spectral Memory", the signals: functions of the log-recency with values in `ℝ^d`.

The content of a unit is a vector in `ℝ^d`, so a signal is an element of `L²(μ; ℝ^d)`. A kernel
operator acts on it by the same integral as on scalar functions, `(T g)(t) = ∫ K(t,s) g(s) ds`,
that is, on each of the `d` components. The file defines the components, the lift of an operator
from `L²(μ)` to `L²(μ; ℝ^d)`, the elementary signals `φ(t) v`, and the coefficient
`c = ∫ φ(t) g(t) dt ∈ ℝ^d` of a signal on a profile `φ`. It proves that the lift is given by the
integral, does not increase the norm, and commutes with the filter `T ↦ T (T + λ)⁻¹`.
-/
import EichlerKernel.Truncation
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ScopedMemory

open MeasureTheory EichlerKernel Finset Filter
open scoped InnerProductSpace

/-- The space `ℝ^d` of the content of a unit. -/
abbrev Vec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {μ : Measure ℝ} {d : ℕ}

lemma integrable_smul_of_sq {φ : ℝ → ℝ} {g : ℝ → Vec d} (hφ : MemLp φ 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun s => φ s • g s) μ := by
  have h : MemLp (φ • g) 1 μ := hφ.smul hg
  exact memLp_one_iff_integrable.1 h

/-! ### Components -/

/-- The `i`-th component of a signal. -/
noncomputable def comp (i : Fin d) : Lp (Vec d) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).compLpL 2 μ

lemma comp_ae (i : Fin d) (g : Lp (Vec d) 2 μ) : comp i g =ᵐ[μ] fun t => g t i :=
  ContinuousLinearMap.coeFn_compLpL _ g

/-- The elementary signal `t ↦ φ(t) v` with the profile `φ` and the content `v`. -/
noncomputable def tensor (v : Vec d) : Lp ℝ 2 μ →L[ℝ] Lp (Vec d) 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLpL 2 μ

lemma tensor_ae (v : Vec d) (φ : Lp ℝ 2 μ) : tensor v φ =ᵐ[μ] fun t => φ t • v :=
  ContinuousLinearMap.coeFn_compLpL _ φ

lemma comp_tensor (i : Fin d) (v : Vec d) (φ : Lp ℝ 2 μ) : comp i (tensor v φ) = v i • φ := by
  refine Lp.ext ?_
  filter_upwards [comp_ae i (tensor v φ), tensor_ae v φ, Lp.coeFn_smul (v i) φ] with t h1 h2 h3
  rw [h1, h2, h3]
  simp [mul_comm]

/-- A signal is determined by its components. -/
lemma ext_comp {f g : Lp (Vec d) 2 μ} (h : ∀ i, comp i f = comp i g) : f = g := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ t ∂μ, ∀ i, f t i = g t i := ae_all_iff.2 fun i => by
    filter_upwards [comp_ae i f, comp_ae i g] with t h2 h3
    rw [← h2, ← h3, h i]
  filter_upwards [h1] with t ht
  ext i
  exact ht i

lemma inner_eq_sum (f g : Lp (Vec d) 2 μ) : ⟪f, g⟫_ℝ = ∑ i, ⟪comp i f, comp i g⟫_ℝ := by
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ fun i _ => L2.integrable_inner (comp i f) (comp i g)]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ t ∂μ, ∀ i, comp i f t = f t i := ae_all_iff.2 fun i => comp_ae i f
  have h2 : ∀ᵐ t ∂μ, ∀ i, comp i g t = g t i := ae_all_iff.2 fun i => comp_ae i g
  filter_upwards [h1, h2] with t h3 h4
  simp only [h3, h4, PiLp.inner_apply]

/-- `‖g‖² = ∑ ‖g_i‖²`. -/
lemma norm_sq_eq_sum (g : Lp (Vec d) 2 μ) : ‖g‖ ^ 2 = ∑ i, ‖comp i g‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_eq_sum g g

/-- `‖φ v‖ = ‖v‖ ‖φ‖`. -/
lemma norm_tensor (v : Vec d) (φ : Lp ℝ 2 μ) : ‖tensor v φ‖ = ‖v‖ * ‖φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq_sum, mul_pow, EuclideanSpace.norm_sq_eq, sum_mul]
  exact sum_congr rfl fun i _ => by rw [comp_tensor, norm_smul, mul_pow]

/-! ### The lift of an operator -/

/-- The operator `B` on scalar functions, applied to every component of a signal. For a kernel
operator this is the operator with the same kernel (`lift_intOp_ae`). -/
noncomputable def lift (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Lp (Vec d) 2 μ →L[ℝ] Lp (Vec d) 2 μ :=
  ∑ i, tensor (EuclideanSpace.single i 1) ∘L B ∘L comp i

@[simp] lemma comp_lift (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (i : Fin d) (g : Lp (Vec d) 2 μ) :
    comp i (lift B g) = B (comp i g) := by
  simp only [lift, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum, comp_tensor]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro h; exact absurd (mem_univ i) h

lemma lift_tensor (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (v : Vec d) (φ : Lp ℝ 2 μ) :
    lift B (tensor v φ) = tensor v (B φ) :=
  ext_comp fun i => by rw [comp_lift, comp_tensor, comp_tensor, map_smul]

lemma lift_mul (B C : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    lift (d := d) (B * C) = lift B * lift C := by
  ext1 g
  exact ext_comp fun i => by simp

lemma lift_one : lift (d := d) (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) = 1 := by
  ext1 g
  exact ext_comp fun i => by simp

lemma lift_add_smul (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (c : ℝ) :
    lift (d := d) (B + c • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) = lift B + c • 1 := by
  ext1 g
  exact ext_comp fun i => by simp

/-- The lift does not increase the norm. -/
lemma norm_lift_apply_le (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (g : Lp (Vec d) 2 μ) :
    ‖lift B g‖ ≤ ‖B‖ * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq_sum, mul_pow, norm_sq_eq_sum g, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [comp_lift, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2

/-- **The lift of a kernel operator is given by the integral** `(T g)(t) = ∫ K(t,s) g(s) dμ(s)`
of a function with values in `ℝ^d`. -/
theorem lift_intOp_ae [SFinite μ] {K : ℝ → ℝ → ℝ} (hK : SqKer μ K) (g : Lp (Vec d) 2 μ) :
    lift (intOp μ K) g =ᵐ[μ] fun t => ∫ s, K t s • g s ∂μ := by
  have h1 : ∀ᵐ t ∂μ, ∀ i, lift (intOp μ K) g t i = ∫ s, K t s * comp i g s ∂μ :=
    ae_all_iff.2 fun i => by
      filter_upwards [comp_ae i (lift (intOp μ K) g), intOp_ae hK (comp i g)] with t h2 h3
      rw [← h2, comp_lift, h3]
  filter_upwards [h1, hK.memLp_right] with t h2 h3
  have h4 := integrable_smul_of_sq h3 (Lp.memLp g)
  ext i
  rw [h2]
  have h5 := (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).integral_comp_comm h4
  simp only [PiLp.proj_apply] at h5
  rw [← h5]
  refine integral_congr_ae ?_
  filter_upwards [comp_ae i g] with s hs
  rw [hs]; simp

/-- The filter of the lifted operator is the lift of the filter. -/
lemma filterOp_lift {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {lam : ℝ}
    (hu : IsUnit (T + lam • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))) :
    IsUnit (lift (d := d) T + lam • 1) ∧
      filterOp (lift (d := d) T) lam = lift (filterOp T lam) := by
  set a := T + lam • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) with ha
  have h1 : lift (d := d) a * lift (Ring.inverse a) = 1 := by
    rw [← lift_mul, Ring.mul_inverse_cancel _ hu, lift_one]
  have h2 : lift (d := d) (Ring.inverse a) * lift a = 1 := by
    rw [← lift_mul, Ring.inverse_mul_cancel _ hu, lift_one]
  have h3 : IsUnit (lift (d := d) a) := ⟨⟨_, _, h1, h2⟩, rfl⟩
  have h4 : Ring.inverse (lift (d := d) a) = lift (Ring.inverse a) := by
    rw [← mul_one (Ring.inverse (lift (d := d) a)), ← h1, ← mul_assoc,
      Ring.inverse_mul_cancel _ h3, one_mul]
  rw [← lift_add_smul, ← ha]
  refine ⟨h3, ?_⟩
  rw [filterOp, filterOp, lift_mul, ← lift_add_smul, ← ha, h4]

/-! ### Coefficients -/

/-- The coefficient `c = ∫ φ(t) g(t) dμ(t) ∈ ℝ^d` of the signal `g` on the profile `φ`. -/
noncomputable def coef (φ : Lp ℝ 2 μ) (g : Lp (Vec d) 2 μ) : Vec d := ∫ t, φ t • g t ∂μ

lemma coef_apply (φ : Lp ℝ 2 μ) (g : Lp (Vec d) 2 μ) (i : Fin d) :
    coef φ g i = ⟪φ, comp i g⟫_ℝ := by
  have h4 := integrable_smul_of_sq (Lp.memLp φ) (Lp.memLp g)
  have h5 := (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).integral_comp_comm h4
  simp only [PiLp.proj_apply] at h5
  rw [coef, ← h5, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [comp_ae i g] with s hs
  rw [hs]; simp

lemma coef_add (φ : Lp ℝ 2 μ) (f g : Lp (Vec d) 2 μ) : coef φ (f + g) = coef φ f + coef φ g := by
  ext i; simp [coef_apply, inner_add_right]

lemma coef_sub (φ : Lp ℝ 2 μ) (f g : Lp (Vec d) 2 μ) : coef φ (f - g) = coef φ f - coef φ g := by
  ext i; simp [coef_apply, inner_sub_right]

lemma coef_smul (φ : Lp ℝ 2 μ) (c : ℝ) (g : Lp (Vec d) 2 μ) :
    coef φ (c • g) = c • coef φ g := by
  ext i; simp [coef_apply, real_inner_smul_right]

lemma coef_sum {ι : Type*} (φ : Lp ℝ 2 μ) (s : Finset ι) (g : ι → Lp (Vec d) 2 μ) :
    coef φ (∑ j ∈ s, g j) = ∑ j ∈ s, coef φ (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; simp [coef_apply]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, coef_add, ih]

lemma coef_tensor (φ χ : Lp ℝ 2 μ) (v : Vec d) : coef φ (tensor v χ) = ⟪φ, χ⟫_ℝ • v := by
  ext i; simp [coef_apply, comp_tensor, real_inner_smul_right, mul_comm]

section

variable {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ} {lam : ℝ}

/-- **Parseval's identity** for signals: `‖g‖² = ∑ ‖c_n‖²` with the coefficients on the modes of a
compact injective operator. -/
lemma hasSum_norm_coef_sq (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hi : ∀ u, T u = 0 → u = 0) (g : Lp (Vec d) 2 μ) :
    HasSum (fun n => ‖coef (ψ n) g‖ ^ 2) (‖g‖ ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, coef_apply, Real.norm_eq_abs, sq_abs]
  rw [norm_sq_eq_sum]
  exact hasSum_sum fun i _ => h.hasSum_inner_sq hc hi (comp i g)

/-- A signal with all coefficients zero is zero. -/
lemma eq_of_coef_eq (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hi : ∀ u, T u = 0 → u = 0) {f g : Lp (Vec d) 2 μ} (hfg : ∀ n, coef (ψ n) f = coef (ψ n) g) :
    f = g := by
  refine ext_comp fun i => sub_eq_zero.1 (h.eq_zero hc hi fun n => ?_)
  have := congrArg (fun v : Vec d => v i) (hfg n)
  simp only [coef_apply] at this
  rw [inner_sub_right, this, sub_self]

/-- The filter multiplies the coefficient on `ψ_n` by `σ_n / (σ_n + λ)`. -/
lemma coef_lift_filterOp (h : EigenSeq T σ ψ) (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hl : 0 < lam) (n : ℕ) (g : Lp (Vec d) 2 μ) :
    coef (ψ n) (lift (filterOp T lam) g) = fid (σ n) lam • coef (ψ n) g := by
  ext i
  simp [coef_apply, h.inner_filterOp hc hs hl]

/-- The first `r` modes of a signal, `∑_{n < r} ψ_n c_n`. -/
noncomputable def vtrunc (ψ : ℕ → Lp ℝ 2 μ) (r : ℕ) (g : Lp (Vec d) 2 μ) : Lp (Vec d) 2 μ :=
  ∑ n ∈ range r, tensor (coef (ψ n) g) (ψ n)

lemma coef_vtrunc (h : EigenSeq T σ ψ) (r n : ℕ) (g : Lp (Vec d) 2 μ) :
    coef (ψ n) (vtrunc ψ r g) = if n < r then coef (ψ n) g else 0 := by
  simp only [vtrunc, coef_sum, coef_tensor, h.inner_eq, ite_smul, one_smul, zero_smul, sum_ite_eq,
    mem_range]

lemma vtrunc_sub (r : ℕ) (f g : Lp (Vec d) 2 μ) :
    vtrunc ψ r f - vtrunc ψ r g = vtrunc ψ r (f - g) := by
  refine ext_comp fun i => ?_
  simp only [vtrunc, map_sum, map_sub, comp_tensor, coef_apply, ← sum_sub_distrib, ← sub_smul,
    inner_sub_right]

/-- Truncation does not increase the norm. -/
lemma norm_vtrunc_le (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hi : ∀ u, T u = 0 → u = 0) (r : ℕ) (g : Lp (Vec d) 2 μ) : ‖vtrunc ψ r g‖ ≤ ‖g‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  refine hasSum_le (fun n => ?_) (hasSum_norm_coef_sq h hc hi (vtrunc ψ r g))
    (hasSum_norm_coef_sq h hc hi g)
  rw [coef_vtrunc h]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _

end

end ScopedMemory
