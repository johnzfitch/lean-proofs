/-
"Softmax Beyond the Simplex", Section 2: the exponential `exp_J` and the logarithm `log_J`,
equation (3), and the exponential of a linear operator on `J`. The exponential of a derivation is an
automorphism.
-/
import GibbsChart.Automorphism
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace GibbsChart

open scoped InnerProductSpace Nat
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [FiniteDimensional ℝ J]

/-! ### The exponential of a linear operator -/

/-- A linear operator on `J` as a continuous linear map. -/
noncomputable def clm (A : J →ₗ[ℝ] J) : J →L[ℝ] J := LinearMap.toContinuousLinearMap A

@[simp] lemma clm_apply (A : J →ₗ[ℝ] J) (x : J) : clm A x = A x := rfl

/-- The exponential of a linear operator on `J`. -/
noncomputable def opExp (A : J →ₗ[ℝ] J) : J →ₗ[ℝ] J := (NormedSpace.exp (clm A)).toLinearMap

lemma opExp_apply (A : J →ₗ[ℝ] J) (x : J) : opExp A x = NormedSpace.exp (clm A) x := rfl

/-- `exp A x = ∑ Aⁿ x / n!`. -/
lemma hasSum_opExp (A : J →ₗ[ℝ] J) (x : J) :
    HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ • (A ^ n) x) (opExp A x) := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (clm A)
  have h1 := h.mapL (ContinuousLinearMap.apply ℝ J x)
  refine h1.congr_fun fun n => ?_
  have h2 : ∀ n : ℕ, (clm A ^ n) x = (A ^ n) x := fun n => by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ]; exact ih (A x) (h.mapL _)
  simp [h2]

@[simp] lemma opExp_zero : opExp (0 : J →ₗ[ℝ] J) = LinearMap.id := by
  ext x
  rw [opExp_apply, show clm (0 : J →ₗ[ℝ] J) = 0 from map_zero _, NormedSpace.exp_zero]; rfl

/-- On an eigenvector the exponential acts by the exponential of the eigenvalue. -/
lemma opExp_eigen {A : J →ₗ[ℝ] J} {v : J} {t : ℝ} (h : A v = t • v) :
    opExp A v = Real.exp t • v := by
  have h1 := hasSum_opExp A v
  have h2 : ∀ n : ℕ, (A ^ n) v = t ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']
  have h3 : HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ • t ^ n) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t
  refine h1.unique ((h3.smul_const v).congr_fun fun n => ?_)
  rw [h2, smul_smul, smul_eq_mul]

lemma opExp_add {A B : J →ₗ[ℝ] J} (h : Commute A B) : opExp (A + B) = opExp A * opExp B := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  let : NormedAlgebra ℚ (J →L[ℝ] J) := .restrictScalars ℚ ℝ _
  have h1 : Commute (clm A) (clm B) := ContinuousLinearMap.ext fun x => LinearMap.congr_fun h.eq x
  ext x
  rw [opExp_apply, show clm (A + B) = clm A + clm B from map_add _ _ _,
    NormedSpace.exp_add_of_commute h1]
  rfl

lemma opExp_neg_mul (A : J →ₗ[ℝ] J) : opExp (-A) * opExp A = 1 := by
  rw [← opExp_add (Commute.neg_left rfl), neg_add_cancel, opExp_zero]; rfl

lemma opExp_mul_neg (A : J →ₗ[ℝ] J) : opExp A * opExp (-A) = 1 := by
  rw [← opExp_add (Commute.neg_right rfl), add_neg_cancel, opExp_zero]; rfl

lemma commute_opExp {A B : J →ₗ[ℝ] J} (h : Commute A B) : Commute A (opExp B) := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have h1 : Commute (clm A) (clm B) := ContinuousLinearMap.ext fun x => LinearMap.congr_fun h.eq x
  exact LinearMap.ext fun x => DFunLike.congr_fun h1.exp_right.eq x

lemma opExp_add_smul (A : J →ₗ[ℝ] J) (s t : ℝ) :
    opExp ((s + t) • A) = opExp (s • A) * opExp (t • A) := by
  rw [add_smul, opExp_add ((Commute.refl A).smul_left s |>.smul_right t)]

/-- `d/dt exp(tA) x = A exp(tA) x`. -/
lemma hasDerivAt_opExp (A : J →ₗ[ℝ] J) (x : J) (t : ℝ) :
    HasDerivAt (fun t : ℝ => opExp (t • A) x) (A (opExp (t • A) x)) t := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have h := (hasDerivAt_exp_smul_const' (clm A) t).clm_apply (hasDerivAt_const t x)
  simp only [map_zero, add_zero] at h
  exact h

lemma hasDerivAt_opExp_zero (A : J →ₗ[ℝ] J) (x : J) :
    HasDerivAt (fun t : ℝ => opExp (t • A) x) (A x) 0 := by
  simpa using hasDerivAt_opExp A x 0

/-- The adjoint of `exp A` is the exponential of the adjoint of `A`. -/
lemma inner_opExp {A B : J →ₗ[ℝ] J} (h : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, B y⟫_ℝ) (x y : J) :
    ⟪opExp A x, y⟫_ℝ = ⟪x, opExp B y⟫_ℝ := by
  have h1 := (hasSum_opExp A x).mapL (innerSL ℝ y)
  have h2 := (hasSum_opExp B y).mapL (innerSL ℝ x)
  have h3 : ∀ (n : ℕ) x y, ⟪(A ^ n) x, y⟫_ℝ = ⟪x, (B ^ n) y⟫_ℝ := fun n => by
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      rw [pow_succ, pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, h]
  simp only [innerSL_apply_apply] at h1 h2
  rw [real_inner_comm]
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [inner_smul_right, inner_smul_right, real_inner_comm, h3]

/-- The exponential of an operator as a linear automorphism. -/
noncomputable def expE (A : J →ₗ[ℝ] J) : J ≃ₗ[ℝ] J :=
  LinearEquiv.ofLinearMap (opExp A) (opExp (-A)) (opExp_mul_neg A) (opExp_neg_mul A)

@[simp] lemma expE_apply (A : J →ₗ[ℝ] J) (x : J) : expE A x = opExp A x := rfl

@[simp] lemma expE_symm_apply (A : J →ₗ[ℝ] J) (x : J) : (expE A).symm x = opExp (-A) x := rfl

variable [EuclideanJordan J]

/-! ### The exponential of a derivation -/

variable (J) in
/-- The product as a continuous bilinear map. -/
noncomputable def mulCL : J →L[ℝ] J →L[ℝ] J :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (L (J := J)))

@[simp] lemma mulCL_apply (x y : J) : mulCL J x y = x ∘ⱼ y := rfl

lemma mulCL_eq (x : J) : mulCL J x = clm (L x) := rfl

lemma _root_.HasDerivAt.jmul {f g : ℝ → J} {f' g' : J} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => f t ∘ⱼ g t) (f' ∘ⱼ g t + f t ∘ⱼ g') t :=
  ((mulCL J).hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg

lemma continuous_jmul : Continuous fun p : J × J => p.1 ∘ⱼ p.2 :=
  ((mulCL J).continuous.comp continuous_fst).clm_apply continuous_snd

/-- The exponential of a derivation is an automorphism. -/
theorem expE_mem_autGroup {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) : expE D ∈ autGroup J := by
  intro x y
  let f : ℝ → J := fun t => opExp (t • -D) (opExp (t • D) x ∘ⱼ opExp (t • D) y)
  have hf : ∀ t, HasDerivAt f 0 t := fun t => by
    have : CompleteSpace J := FiniteDimensional.complete ℝ J
    have h1 := hasDerivAt_exp_smul_const (clm (-D)) t
    have h2 := (hasDerivAt_opExp D x t).jmul (hasDerivAt_opExp D y t)
    have h3 := h1.clm_apply h2
    refine h3.congr_deriv ?_
    rw [← hD]
    change opExp (t • -D) ((-D) _) + opExp (t • -D) (D _) = 0
    rw [LinearMap.neg_apply, map_neg, neg_add_cancel]
  have h := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  simp only [f, one_smul, zero_smul, opExp_zero, LinearMap.id_apply] at h
  rw [expE_apply, expE_apply, expE_apply, ← h]
  exact LinearMap.congr_fun (opExp_mul_neg D) _

/-- The exponential of a derivation as an element of `Aut(J)`. -/
noncomputable def expDer {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) : JAut J := ⟨expE D, expE_mem_autGroup hD⟩

@[simp] lemma expDer_apply {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) (x : J) :
    (expDer hD).1 x = opExp D x := rfl

/-! ### The Jordan exponential and logarithm -/

/-- The Jordan exponential `exp_J x = ∑ x^{∘k} / k!`, equation (3). -/
noncomputable def jexp (x : J) : J := ∑' k : ℕ, (k ! : ℝ)⁻¹ • jpow x k

/-- The Jordan logarithm, by spectral calculus. -/
noncomputable def jlog (x : J) : J := jfun Real.log x

lemma jexp_eq_opExp (x : J) : jexp x = opExp (L x) e := by
  rw [← (hasSum_opExp (L x) e).tsum_eq]
  simp only [jexp, jpow_eq]

variable {ι : Type*} [Fintype ι]

/-- Equation (3): `exp_J (∑ λ_i c_i) = ∑ e^{λ_i} c_i`. -/
theorem jexp_diag (F : Frame J ι) (a : ι → ℝ) :
    jexp (F.diag a) = F.diag fun i => Real.exp (a i) := by
  rw [jexp_eq_opExp, ← F.sum_eq, map_sum]
  exact sum_congr rfl fun i _ => opExp_eigen (F.diag_mul_c a i)

lemma jexp_eq_jfun (x : J) : jexp x = jfun Real.exp x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jexp_diag, jfun_diag]

lemma jlog_diag (F : Frame J ι) (a : ι → ℝ) :
    jlog (F.diag a) = F.diag fun i => Real.log (a i) := jfun_diag F a _

@[simp] lemma jlog_jexp (x : J) : jlog (jexp x) = x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jexp_diag, jlog_diag]; simp

@[simp] lemma jexp_zero : jexp (0 : J) = e := by
  rw [jexp_eq_opExp, map_zero, opExp_zero, LinearMap.id_apply]

lemma jexp_add_smul_e (x : J) (t : ℝ) : jexp (x + t • e) = Real.exp t • jexp x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.diag_const, ← F.diag_add, jexp_diag, jexp_diag, ← F.diag_smul]
  congr 1; funext i; simp [Real.exp_add, mul_comm]

lemma JAut.map_jexp (g : JAut J) (x : J) : g.1 (jexp x) = jexp (g.1 x) := by
  rw [jexp_eq_jfun, g.map_jfun, jexp_eq_jfun]

lemma JAut.map_jlog (g : JAut J) (x : J) : g.1 (jlog x) = jlog (g.1 x) := g.map_jfun _ x

/-- `P(exp_J x) = exp(2 L_x)`. -/
theorem P_jexp (x : J) : P (jexp x) = opExp ((2 : ℝ) • L x) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  refine F.linearMap_ext (fun i => ?_) fun i j hij v hv => ?_
  · rw [jexp_diag, F.P_diag_c, opExp_eigen (t := 2 * a i), two_mul, Real.exp_add]
    rw [LinearMap.smul_apply, F.diag_mul_c, smul_smul]
  · rw [jexp_diag, F.P_diag_blk hij _ hv, opExp_eigen (t := a i + a j), Real.exp_add]
    rw [LinearMap.smul_apply, F.diag_mul_blk hij _ hv, smul_smul]; congr 1; ring

lemma P_jexp_half (x : J) : P (jexp ((1 / 2 : ℝ) • x)) = opExp (L x) := by
  rw [P_jexp, map_smul, smul_smul]; norm_num

variable [TraceForm J]

lemma jexp_mem_ocone (x : J) : jexp x ∈ ocone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jexp_diag, F.diag_mem_ocone]
  exact fun i => Real.exp_pos _

lemma jexp_jlog {x : J} (hx : x ∈ ocone J) : jexp (jlog x) = x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jlog_diag, jexp_diag]
  congr 1; funext i; exact Real.exp_log (F.diag_mem_ocone.1 hx i)

/-- `exp_J` is a bijection from `J` onto `Ω`, with inverse `log_J`. -/
noncomputable def jexpEquiv : J ≃ ocone J where
  toFun x := ⟨jexp x, jexp_mem_ocone x⟩
  invFun y := jlog y
  left_inv := jlog_jexp
  right_inv y := Subtype.ext (jexp_jlog y.2)

end GibbsChart
