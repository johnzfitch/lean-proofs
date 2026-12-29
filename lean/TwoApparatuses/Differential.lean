/-
"Two Apparatuses", proof of Theorem 3.2(iii): the operators `dω(H₀) = t∂_t + 1/2`,
`dω(E) = -(i/2) a t²`, `dω(F) = -(i/2)(1/a) ∂_t²`, `a = 2πh`, are the derivatives at the identity of
the oscillator representation `ω` along the one-parameter groups of `H₀`, `E`, `F`.

This is proved on the Gaussians `γ(τ,w)(t) = e^{-(ia/2) τ̄ t² + wt}`, which span a dense subspace,
and pointwise in `t`. On these functions `ω` is given by an explicit formula. The brackets of the
three operators and the eigenvalue equation `dω(J) h_n = -i(n+1/2) h_n` are in `Hermite.lean`.
The operators are skew-symmetric on Schwartz functions. The file also contains the brackets of `H₀`,
`E`, `F` in `𝔰𝔩₂(ℝ)` and the matrix exponentials.
-/
import TwoApparatuses.Weil
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace TwoApparatuses

open Complex MeasureTheory Filter Topology ComplexConjugate MatrixGroups ThreeModels
open scoped Real UpperHalfPlane Manifold SchwartzMap

variable {a : ℝ}

/-- The function `ω(g) γ(τ,w)`. -/
noncomputable def weilGauss (a : ℝ) (g : Mp) (τ : ℍ) (w : ℂ) (t : ℝ) : ℂ :=
  wsc a g τ w * gauss a (g.mat • τ) (w / conj (jac g.mat τ)) t

lemma weil_ae (ha : 0 < a) (g : Mp) (τ : ℍ) (w : ℂ) :
    weil ha g (gvec ha τ w) =ᵐ[volume] weilGauss a g τ w := by
  change weilIsom ha g (gvec ha τ w) =ᵐ[volume] _
  rw [weilIsom_gvec]
  filter_upwards [Lp.coeFn_smul (wsc a g τ w)
    (gvec ha (g.mat • τ) (w / conj (jac g.mat τ))), (memLp_gauss ha (g.mat • τ)
      (w / conj (jac g.mat τ))).coeFn_toLp] with t h1 h2
  rw [h1, Pi.smul_apply, gvec, h2, smul_eq_mul]; rfl

/-! ### The one-parameter groups -/

/-- `exp(sF) = (1, 0; s, 1)`. -/
noncomputable def lMat (s : ℝ) : SL(2, ℝ) := ⟨!![1, 0; s, 1], by simp⟩

lemma jac_lMat (s : ℝ) (τ : ℍ) : jac (lMat s) τ = s * τ + 1 := by simp [jac, lMat]

lemma lMat_mem (s : ℝ) (τ : ℍ) : (s * τ + 1 : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases eq_or_ne s 0 with h | h
  · left; simp [h]
  · right
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, one_im]
    exact mul_ne_zero h τ.im_pos.ne'

/-- The lift of `exp(sF)` to the metaplectic group, with the principal square root of `sτ + 1`. -/
noncomputable def lUp (s : ℝ) : Mp :=
  ⟨lMat s, fun τ => (s * τ + 1 : ℂ) ^ (1 / 2 : ℂ), by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h : MDiff (fun τ : ℍ => (s * τ + 1 : ℂ)) := by
      rw [← funext (jac_lMat s)]; exact mdiff_jac _
    exact (UpperHalfPlane.mdifferentiable_iff.1 h).cpow (differentiableOn_const _)
      fun z _ => lMat_mem s _, fun τ => by
    rw [jac_lMat, sq_cpow_half]⟩

/-- `s ↦ exp(sF)` is a one-parameter group in `Mp`. -/
theorem lUp_add (s r : ℝ) : lUp (s + r) = lUp s * lUp r := by
  have hm : (lUp (s + r)).mat = (lUp s * lUp r).mat := by
    refine Subtype.ext ?_
    change (!![1, 0; s + r, 1] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; s, 1] * !![1, 0; r, 1]
    simp
  -- the two lifts agree up to sign, and the sign is constant along a path
  set τ : ℍ := UpperHalfPlane.I with hτ
  refine Mp.ext_I (by rw [hm]) ?_
  have key : ∀ x : ℝ, (lUp (x * s + r)).root τ = (lUp (x * s) * lUp r).root τ := by
    have c1 : Continuous fun x : ℝ => (lUp (x * s + r)).root τ := by
      change Continuous fun x : ℝ => (((x * s + r : ℝ) : ℂ) * τ + 1) ^ (1 / 2 : ℂ)
      exact Continuous.cpow (by fun_prop) continuous_const fun x => lMat_mem _ τ
    have c2 : Continuous fun x : ℝ => (lUp (x * s) * lUp r).root τ := by
      simp only [Mp.root_mul]
      refine Continuous.mul ?_ continuous_const
      change Continuous fun x : ℝ =>
        (((x * s : ℝ) : ℂ) * (((lUp r).mat • τ : ℍ) : ℂ) + 1) ^ (1 / 2 : ℂ)
      exact Continuous.cpow (by fun_prop) continuous_const fun x => lMat_mem _ _
    have hsq : ∀ x : ℝ, (lUp (x * s + r)).root τ ^ 2 = (lUp (x * s) * lUp r).root τ ^ 2 := by
      intro x
      rw [Mp.sq, Mp.sq]
      congr 1
      refine Subtype.ext ?_
      change (!![1, 0; x * s + r, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, 0; x * s, 1] * !![1, 0; r, 1]
      simp
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq c1.continuousOn c2.continuousOn
      (fun x _ => hsq x) (fun {x} _ => Mp.root_ne_zero _ _) with h | h
    · exact fun x => h (Set.mem_univ x)
    · exfalso
      have h1 := h (Set.mem_univ 0)
      have h2 : lUp 0 = 1 := by
        refine Mp.ext_I ?_ ?_
        · congr 1
          refine Subtype.ext ?_
          change (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1
          exact Matrix.one_fin_two.symm
        · change (((0 : ℝ) : ℂ) * _ + 1) ^ (1 / 2 : ℂ) = 1
          simp
      simp only [zero_mul, zero_add, h2, one_mul, Pi.neg_apply] at h1
      have h3 : (lUp r).root τ = 0 := by
        have : (2 : ℂ) * (lUp r).root τ = 0 := by linear_combination h1
        simpa using this
      exact Mp.root_ne_zero _ _ h3
  have h1 := key 1
  rwa [one_mul] at h1

/-! ### The Lie algebra `𝔰𝔩₂(ℝ)` -/

/-- The matrix `H₀ = (1, 0; 0, -1)`. -/
def matH : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The matrix `E = (0, 1; 0, 0)`. -/
def matE : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The matrix `F = (0, 0; 1, 0)`. -/
def matF : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- The matrix `J = E - F = (0, 1; -1, 0)`, which generates `SO(2)`. -/
def matJ : Matrix (Fin 2) (Fin 2) ℝ := matE - matF

/-- `[H₀,E] = 2E`, `[H₀,F] = -2F`, `[E,F] = H₀` in `𝔰𝔩₂(ℝ)`. -/
theorem sl_brackets : matH * matE - matE * matH = 2 • matE ∧
    matH * matF - matF * matH = -(2 • matF) ∧ matE * matF - matF * matE = matH := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [matH, matE, matF, Matrix.mul_apply, Fin.sum_univ_two]

lemma exp_of_sq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A * A = 0) :
    NormedSpace.exp A = 1 + A := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  change ∑' n : ℕ, (n.factorial⁻¹ : ℝ) • A ^ n = 1 + A
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn => ?_]
  · simp [Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by simp at hn; omega⟩
    rw [pow_add, pow_two, h, zero_mul, smul_zero]

lemma matJ_mul_self : matJ * matJ = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matJ, matE, matF, Matrix.mul_apply, Fin.sum_univ_two]

open scoped Matrix.Norms.Operator in
/-- `exp(θJ) = cos θ + sin θ J`, by the algebra homomorphism `ℂ → M₂(ℝ)` with `i ↦ J`. -/
lemma exp_smul_matJ (θ : ℝ) : NormedSpace.exp (θ • matJ) =
    algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Real.cos θ) + Real.sin θ • matJ := by
  have h1 := NormedSpace.map_exp (Complex.liftAux matJ matJ_mul_self)
    (Complex.liftAux matJ matJ_mul_self).toLinearMap.continuous_of_finiteDimensional ((θ : ℂ) * I)
  have h2 : Complex.liftAux matJ matJ_mul_self ((θ : ℂ) * I) = θ • matJ := by
    simp [Complex.liftAux_apply]
  rw [h2, ← Complex.exp_eq_exp_ℂ, Complex.liftAux_apply] at h1
  rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at h1
  exact h1.symm

/-- The one-parameter groups of `H₀`, `E`, `F` and `J` as matrix exponentials. The elements of `Mp`
over them are `ã(e^{2s})`, `ñ(s)`, `lUp s` and `k̃_s`; in particular `k(s) = exp(sJ)`. -/
theorem exp_basis (s : ℝ) :
    NormedSpace.exp (s • matH) = (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)).mat ∧
    NormedSpace.exp (s • matE) = (Mp.nUp s).mat ∧ NormedSpace.exp (s • matF) = (lUp s).mat ∧
    NormedSpace.exp (s • matJ) = (Mp.kUp s).mat := by
  have hs : √(Real.exp (2 * s)) = Real.exp s := by
    rw [show 2 * s = s + s by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos s).le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : s • matH = Matrix.diagonal ![s, -s] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matH]
    rw [h1, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Mp.aUp, Mp.aMat, hs, Pi.exp_def, ← Real.exp_eq_exp_ℝ, Real.exp_neg]
  · rw [exp_of_sq_zero (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [matE, Matrix.mul_apply, Fin.sum_univ_two])]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matE, Mp.nUp, Mp.nMat]
  · rw [exp_of_sq_zero (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [matF, Matrix.mul_apply, Fin.sum_univ_two])]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matF, lUp, lMat]
  · rw [exp_smul_matJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matJ, matE, matF, Mp.kUp, Mp.kMat, Matrix.algebraMap_eq_diagonal]

/-! ### Derivatives of the Gaussians in `t` -/

lemma gauss_deriv (τ : ℍ) (w : ℂ) (t : ℝ) : HasDerivAt (gauss a τ w)
    ((-(I * a) * conj (τ : ℂ) * t + w) * gauss a τ w t) t := by
  have o : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h1 : HasDerivAt (fun t : ℝ => -(I * a / 2) * conj (τ : ℂ) * (t : ℂ) ^ 2 + w * t)
      (-(I * a) * conj (τ : ℂ) * t + w) t := by
    refine (((o.fun_pow 2).const_mul (-(I * a / 2) * conj (τ : ℂ))).fun_add
      (o.const_mul w)).congr_deriv ?_
    push_cast; ring
  exact h1.cexp.congr_deriv (by rw [gauss]; ring)

lemma gauss_deriv2 (τ : ℍ) (w : ℂ) (t : ℝ) : deriv (deriv (gauss a τ w)) t =
    ((-(I * a) * conj (τ : ℂ) * t + w) ^ 2 - I * a * conj (τ : ℂ)) * gauss a τ w t := by
  have h1 : deriv (gauss a τ w) =
      fun t : ℝ => (-(I * a) * conj (τ : ℂ) * t + w) * gauss a τ w t :=
    funext fun t => (gauss_deriv τ w t).deriv
  have o : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  rw [h1, (((o.const_mul (-(I * a) * conj (τ : ℂ))).add_const w).fun_mul
    (gauss_deriv τ w t)).deriv]
  ring

/-! ### The differential of `ω` -/

/-- `(ω(exp(sE)) f)(t) = e^{-(i/2) a s t²} f(t)` on Gaussians. -/
theorem weilGauss_nUp (s : ℝ) (τ : ℍ) (w : ℂ) (t : ℝ) : weilGauss a (Mp.nUp s) τ w t =
    exp (-(I / 2) * a * t ^ 2 * s) * gauss a τ w t := by
  have hj : jac (Mp.nUp s).mat τ = 1 := Mp.jac_nMat s τ
  have hc : (Mp.nUp s).mat 1 0 = 0 := by simp [Mp.nUp, Mp.nMat]
  rw [weilGauss, wsc, hj, hc, Mp.root_nUp, gauss, gauss, Mp.nUp_act, ← exp_add]
  simp only [map_one, inv_one, one_mul, ofReal_zero, mul_zero, zero_div, neg_zero, zero_mul,
    exp_zero, div_one, map_add, conj_ofReal]
  congr 1; ring

/-- `(ω(exp(sH₀)) f)(t) = e^{s/2} f(e^s t)` on Gaussians, where `exp(sH₀) = ã(e^{2s})`. -/
theorem weilGauss_aUp (s : ℝ) (τ : ℍ) (w : ℂ) (t : ℝ) :
    weilGauss a (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)) τ w t =
      exp (s / 2) * gauss a τ w (Real.exp s * t) := by
  have hq : √(Real.exp (2 * s)) = Real.exp s := by
    rw [← Real.exp_half]; congr 1; ring
  have hj : jac (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)).mat τ = ((Real.exp s)⁻¹ : ℝ) := by
    have := Mp.jac_aMat (Real.exp_pos (2 * s)) τ
    rwa [hq] at this
  have hc : (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)).mat 1 0 = 0 := by
    simp [Mp.aUp, Mp.aMat]
  have hr : ((Real.exp (2 * s)) ^ (-1 / 4 : ℝ) : ℝ) = Real.exp (-(s / 2)) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [weilGauss, wsc, hj, hc, Mp.root_aUp, gauss, gauss, Mp.aUp_act, hr]
  simp only [conj_ofReal, ofReal_zero, mul_zero, zero_div, neg_zero, zero_mul, exp_zero, mul_one,
    map_mul]
  have e1 : ((Real.exp (-(s / 2)) : ℝ) : ℂ)⁻¹ = exp (s / 2) := by
    rw [ofReal_exp, ← exp_neg]; congr 1; push_cast; ring
  rw [e1]
  congr 2
  have e2 : ((Real.exp (2 * s) : ℝ) : ℂ) = (Real.exp s : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← Real.exp_nat_mul]; norm_num
  have e3 : ((Real.exp s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos s).ne'
  rw [e2]
  push_cast at e3 ⊢
  field_simp

/-- **Theorem 3.2, `dω(E)`**: `d/ds (ω(exp(sE)) f)(t) = -(i/2) a t² f(t)` at `s = 0`, on Gaussians
`f`. -/
theorem hasDerivAt_weil_E (τ : ℍ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s => weilGauss a (Mp.nUp s) τ w t) (dE a (gauss a τ w) t) 0 := by
  simp only [weilGauss_nUp]
  have o : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  refine (((o.const_mul (-(I / 2) * a * (t : ℂ) ^ 2)).cexp).mul_const
    (gauss a τ w t)).congr_deriv ?_
  simp [dE]

/-- **Theorem 3.2, `dω(H₀)`**: `d/ds (ω(exp(sH₀)) f)(t) = t f'(t) + f(t)/2` at `s = 0`, on Gaussians
`f`. -/
theorem hasDerivAt_weil_H (τ : ℍ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s => weilGauss a (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)) τ w t)
      (dH (gauss a τ w) t) 0 := by
  simp only [weilGauss_aUp]
  have o : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h1 := (o.div_const 2).cexp
  have h2 : HasDerivAt (fun s : ℝ => Real.exp s * t) t 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const t
  have h3 : HasDerivAt (gauss a τ w) (deriv (gauss a τ w) t) (Real.exp 0 * t) := by
    rw [Real.exp_zero, one_mul]
    exact (gauss_deriv τ w t).differentiableAt.hasDerivAt
  refine (h1.fun_mul (h3.scomp 0 h2)).congr_deriv ?_
  simp [dH]
  ring

/-- **Theorem 3.2, `dω(F)`**: `d/ds (ω(exp(sF)) f)(t) = -(i/2)(1/a) f''(t)` at `s = 0`, on Gaussians
`f`. -/
theorem hasDerivAt_weil_F (ha : a ≠ 0) (τ : ℍ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s => weilGauss a (lUp s) τ w t) (dF a (gauss a τ w) t) 0 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  set T := conj (τ : ℂ) with hT
  have hJ : ∀ s : ℝ, conj (jac (lUp s).mat τ) = s * T + 1 := fun s => by
    change conj (jac (lMat s) τ) = _
    rw [jac_lMat, map_add, map_mul, conj_ofReal, map_one]
  have hr : ∀ s : ℝ, conj ((lUp s).root τ) = (s * T + 1) ^ (1 / 2 : ℂ) := fun s => by
    change conj ((s * τ + 1 : ℂ) ^ (1 / 2 : ℂ)) = _
    have h1 := lMat_mem s τ
    have h2 : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    have h3 := conj_cpow (s * τ + 1 : ℂ) (1 / 2) (slitPlane_arg_ne_pi h1)
    rw [h2] at h3
    rw [← h3, map_add, map_mul, conj_ofReal, map_one]
  have hf : ∀ s : ℝ, weilGauss a (lUp s) τ w t = ((s * T + 1) ^ (1 / 2 : ℂ))⁻¹ *
      exp (-(I * s / (2 * a)) * w ^ 2 / (s * T + 1) +
        (-(I * a / 2) * (T / (s * T + 1)) * t ^ 2 + w / (s * T + 1) * t)) := fun s => by
    have hc : (lUp s).mat 1 0 = s := by simp [lUp, lMat]
    have h00 : (lUp s).mat 0 0 = 1 := by simp [lUp, lMat]
    have h01 : (lUp s).mat 0 1 = 0 := by simp [lUp, lMat]
    rw [weilGauss, wsc, hr, hc, gauss, conj_act, hJ, h00, h01, mul_assoc, ← exp_add, ← hT]
    congr 3
    push_cast; ring
  have o : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have d0 : HasDerivAt (fun s : ℝ => (s : ℂ) * T + 1) T 0 := by
    simpa using (o.mul_const T).add_const 1
  have v0 : (((0 : ℝ) : ℂ) * T + 1) = 1 := by simp
  have ne0 : (((0 : ℝ) : ℂ) * T + 1) ≠ 0 := by rw [v0]; exact one_ne_zero
  have d1 : HasDerivAt (fun s : ℝ => ((s : ℂ) * T + 1) ^ (1 / 2 : ℂ)) (T / 2) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (1 / 2) (((0 : ℝ) : ℂ) * T + 1) := by
      rw [v0]
      refine ((hasDerivAt_id (1 : ℂ)).cpow_const (c := (1 / 2 : ℂ))
        one_mem_slitPlane).congr_deriv ?_
      simp
    have h2 : 1 / 2 * T = T / 2 := by ring
    rw [← h2]
    exact h1.comp (0 : ℝ) d0
  have d2 := d1.fun_inv (by rw [v0, one_cpow]; exact one_ne_zero)
  have d3 := ((((o.const_mul I).div_const (2 * (a : ℂ))).fun_neg.mul_const (w ^ 2)).fun_div d0 ne0)
  have d4 := (((hasDerivAt_const (0 : ℝ) T).fun_div d0 ne0).const_mul
    (-(I * a / 2))).mul_const ((t : ℂ) ^ 2)
  have d5 := ((hasDerivAt_const (0 : ℝ) w).fun_div d0 ne0).mul_const (t : ℂ)
  simp only [hf]
  refine (d2.fun_mul (d3.fun_add (d4.fun_add d5)).cexp).congr_deriv ?_
  rw [dF, gauss_deriv2, gauss, ← hT]
  simp only [one_cpow, ofReal_zero, mul_zero, zero_div, neg_zero, zero_mul, zero_add, div_one,
    mul_one, one_mul, inv_one, one_pow, zero_sub]
  field_simp
  linear_combination (T ^ 2 * a ^ 2 * t ^ 2 * I - 2 * a * T * t * w - T * a) * I_sq

/-! ### Skew symmetry -/

lemma integrable_pow_schwartz (k : ℕ) (f g : 𝓢(ℝ, ℂ)) :
    Integrable fun t : ℝ => (t : ℂ) ^ k * conj (f t) * g t := by
  refine ((g.integrable_pow_mul volume k).const_mul (SchwartzMap.seminorm ℝ 0 0 f)).mono'
    ?_ (.of_forall fun t => ?_)
  · have h1 := f.continuous
    have h2 := g.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_mul, norm_mul, norm_pow, norm_real, RCLike.norm_conj, mul_comm (‖t‖ ^ k), mul_assoc]
    exact mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ t) (by positivity)

lemma hasDerivAt_schwartz (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt f (SchwartzMap.derivCLM ℂ ℂ f t) t := by
  rw [SchwartzMap.derivCLM_apply]
  exact f.differentiableAt.hasDerivAt

lemma hasDerivAt_conj_schwartz (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt (fun t => conj (f t)) (conj (SchwartzMap.derivCLM ℂ ℂ f t)) t :=
  (hasDerivAt_schwartz f t).star

/-- `∫ \bar{f'} g = -∫ \bar f g'`. -/
lemma integral_conj_deriv (f g : 𝓢(ℝ, ℂ)) :
    ∫ t, conj (SchwartzMap.derivCLM ℂ ℂ f t) * g t =
      -∫ t, conj (f t) * SchwartzMap.derivCLM ℂ ℂ g t := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ => conj (f t)) (v := g) (u' := fun t => conj (SchwartzMap.derivCLM ℂ ℂ f t))
    (v' := SchwartzMap.derivCLM ℂ ℂ g) (fun t _ => hasDerivAt_conj_schwartz f t)
    (fun t _ => hasDerivAt_schwartz g t)
    ((integrable_pow_schwartz 0 f (SchwartzMap.derivCLM ℂ ℂ g)).congr
      (.of_forall fun t => by simp))
    ((integrable_pow_schwartz 0 (SchwartzMap.derivCLM ℂ ℂ f) g).congr
      (.of_forall fun t => by simp))
    ((integrable_pow_schwartz 0 f g).congr (.of_forall fun t => by simp))
  rw [h, neg_neg]

/-- `∫ t \bar{f'} g = -∫ \bar f (g + t g')`. -/
lemma integral_conj_deriv_mul (f g : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, (t : ℂ) * conj (SchwartzMap.derivCLM ℂ ℂ f t) * g t =
      -∫ t : ℝ, (conj (f t) * g t + t * conj (f t) * SchwartzMap.derivCLM ℂ ℂ g t) := by
  have o : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t =>
    (hasDerivAt_id t).ofReal_comp
  have i1 := integrable_pow_schwartz 0 f g
  have i2 := integrable_pow_schwartz 1 f (SchwartzMap.derivCLM ℂ ℂ g)
  have i3 := integrable_pow_schwartz 1 (SchwartzMap.derivCLM ℂ ℂ f) g
  have i4 := integrable_pow_schwartz 1 f g
  simp only [pow_zero, one_mul, pow_one] at i1 i2 i3 i4
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ => conj (f t)) (v := fun t : ℝ => (t : ℂ) * g t)
    (u' := fun t => conj (SchwartzMap.derivCLM ℂ ℂ f t))
    (v' := fun t : ℝ => 1 * g t + t * SchwartzMap.derivCLM ℂ ℂ g t)
    (fun t _ => hasDerivAt_conj_schwartz f t)
    (fun t _ => (o t).fun_mul (hasDerivAt_schwartz g t))
    ((i1.add i2).congr (.of_forall fun t => by simp only [Pi.add_apply, Pi.mul_apply]; ring))
    (i3.congr (.of_forall fun t => by simp only [Pi.mul_apply]; ring))
    (i4.congr (.of_forall fun t => by simp only [Pi.mul_apply]; ring))
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) (h.trans (congrArg Neg.neg
    (integral_congr_ae (.of_forall fun t => ?_))))
  · simp only; ring
  · simp only; ring

/-- **Theorem 3.2, skew symmetry**: `⟨dω(X) f, g⟩ = -⟨f, dω(X) g⟩` for `X = H₀, E, F` and Schwartz
functions `f`, `g`. -/
theorem oscillator_skew (a : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ∫ t, conj (dH f t) * g t = -∫ t, conj (f t) * dH g t ∧
    ∫ t, conj (dE a f t) * g t = -∫ t, conj (f t) * dE a g t ∧
    ∫ t, conj (dF a f t) * g t = -∫ t, conj (f t) * dF a g t := by
  have hd : ∀ f : 𝓢(ℝ, ℂ), deriv f = SchwartzMap.derivCLM ℂ ℂ f := fun f => by
    funext t; exact (SchwartzMap.derivCLM_apply ℂ f t).symm
  refine ⟨?_, ?_, ?_⟩
  · have i1 := integrable_pow_schwartz 0 f g
    have i2 := integrable_pow_schwartz 1 f (SchwartzMap.derivCLM ℂ ℂ g)
    have i3 := integrable_pow_schwartz 1 (SchwartzMap.derivCLM ℂ ℂ f) g
    simp only [pow_zero, one_mul, pow_one] at i1 i2 i3
    have h1 : ∀ t : ℝ, conj (dH f t) * g t =
        t * conj (SchwartzMap.derivCLM ℂ ℂ f t) * g t + 1 / 2 * (conj (f t) * g t) := fun t => by
      rw [dH, hd, map_add, map_mul, map_div₀, conj_ofReal, map_ofNat]; ring
    have h2 : ∀ t : ℝ, conj (f t) * dH g t = t * conj (f t) * SchwartzMap.derivCLM ℂ ℂ g t +
        1 / 2 * (conj (f t) * g t) := fun t => by
      rw [dH, hd]; ring
    simp only [h1, h2]
    rw [integral_add i3 (i1.const_mul _), integral_conj_deriv_mul, integral_add i1 i2,
      integral_add i2 (i1.const_mul _), integral_const_mul]
    ring
  · rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [dE, map_mul, map_neg, map_div₀, conj_I, map_ofNat, conj_ofReal, map_pow]
    ring
  · have h1 : ∀ t : ℝ, conj (dF a f t) * g t = I / 2 * (1 / a) *
        (conj (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f) t) * g t) := fun t => by
      rw [dF, hd, hd]
      simp only [map_mul, map_neg, map_div₀, conj_I, map_ofNat, conj_ofReal, map_one]
      ring
    have h2 : ∀ t : ℝ, conj (f t) * dF a g t = -(I / 2 * (1 / a)) *
        (conj (f t) * SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ g) t) := fun t => by
      rw [dF, hd, hd]; ring
    simp only [h1, h2]
    rw [integral_const_mul, integral_const_mul, integral_conj_deriv, integral_conj_deriv]
    ring

end TwoApparatuses
