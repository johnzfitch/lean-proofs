/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Remark 3.1: which weights an intertwiner can reach.

The remark lists five operators and says which weights they reach. This file is about any
real-linear map that carries the action of weight `k` to the action of weight `m`, on any space of
functions on the upper half-plane. No continuity and no locality is assumed, so differential
operators and integral operators are both included, linear and conjugate-linear ones.

* `intertwiner_weight`: if the map is not zero, then `m` is in `(k + 2ℤ) ∪ (-k + 2ℤ)`, that is, `m`
  is reached from `k` by a chain of the shifts in the table.
* `intertwiner_iff`: on the smooth functions there is a nonzero intertwiner from weight `k` to
  weight `m` exactly for these `m`. The converse uses the raising operator, complex conjugation and
  the functions `y^s`, on which `R_k` is multiplication by `s + k/2`.
* `no_intertwiner_three_halves_one`: there is none from weight `3/2` to weight `1`.
* `conj_slash`: `F ↦ y^k conj F` is an intertwiner from weight `k` to weight `-k`. It is not in the
  table. So the table has all weights that can be reached, but not all operators.

Proof of the first statement. The matrix `-1` acts trivially on the half-plane, and in weight `k` it
is the scalar `(-1)^{-k} = e^{-iπk}`. A real-linear map `T` with `T (e^{-iπk} F) = e^{-iπm} T F` is
zero unless the two numbers have the same real part, and `cos πk = cos πm` says that `m ∈ ±k + 2ℤ`.
Only the matrix `-1` is used, so it is enough that `T` carries the action of a subgroup that
contains `-1`. The statement is not about operators on modular forms that do not carry the action,
such as the multiplication by a theta function, which shifts the weight by `1/2` (`Theta.lean`).
-/
import MeasureDeformation.Intertwiners
import MeasureDeformation.Weights
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace MeasureDeformation

open Complex ComplexConjugate Relation
open scoped ContDiff

/-! ### The matrix `-1` -/

/-- The matrix `-1` in `SL(2, ℝ)`. -/
def SL2.negOne : SL2 := ⟨-1, 0, 0, -1, by norm_num⟩

lemma act_negOne (τ : ℂ) : SL2.negOne.act τ = τ := by
  simp [SL2.act, SL2.den, SL2.negOne]

lemma den_negOne (τ : ℂ) : SL2.negOne.den τ = -1 := by simp [SL2.den, SL2.negOne]

lemma slash_negOne (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) :
    slash k SL2.negOne F τ = (-1 : ℂ) ^ (-k : ℂ) * F τ := by
  rw [slash, act_negOne, den_negOne]

lemma slashK_negOne (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) :
    slashK k SL2.negOne F τ = (-1 : ℂ) ^ (-k : ℂ) * F τ := by
  rw [slashK, act_negOne, den_negOne]
  simp

/-- `(-1)^{-x} = cos πx - i sin πx`. -/
lemma neg_one_cpow (x : ℝ) :
    (-1 : ℂ) ^ (-x : ℂ) = (Real.cos (Real.pi * x) : ℂ) - (Real.sin (Real.pi * x) : ℂ) * I := by
  rw [cpow_def_of_ne_zero (by norm_num), log_neg_one,
    show (Real.pi : ℂ) * I * (-x : ℂ) = ((-(Real.pi * x) : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- A real-linear map that is not zero and carries the scalar `e^{-iπk}` to the scalar `e^{-iπm}`
exists only for `m ∈ ±k + 2ℤ`. One vector `f` with `T f ≠ 0` is enough. -/
theorem weights_of_scalar {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {k m : ℝ} (T : V →ₗ[ℝ] W) {f : V} (hf : T f ≠ 0)
    (h : ∀ f, T ((-1 : ℂ) ^ (-k : ℂ) • f) = (-1 : ℂ) ^ (-m : ℂ) • T f) :
    (∃ n : ℤ, m = k + 2 * n) ∨ ∃ n : ℤ, m = -k + 2 * n := by
  have key : Real.cos (Real.pi * m) = Real.cos (Real.pi * k) := by
    -- the scalar `u` satisfies `u² = 2 cos(πk) u - 1`; apply `h` twice
    set u := (-1 : ℂ) ^ (-k : ℂ) with hu
    set v := (-1 : ℂ) ^ (-m : ℂ) with hv
    have sq : ∀ x : ℝ, ((-1 : ℂ) ^ (-x : ℂ)) * ((-1 : ℂ) ^ (-x : ℂ)) =
        ((2 * Real.cos (Real.pi * x) : ℝ) : ℂ) * ((-1 : ℂ) ^ (-x : ℂ)) - 1 := by
      intro x
      rw [neg_one_cpow x]
      have h1 : (Real.sin (Real.pi * x) : ℂ) ^ 2 + (Real.cos (Real.pi * x) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * x)
      push_cast at h1 ⊢
      linear_combination (-1 : ℂ) * h1 + (Complex.sin (Real.pi * x)) ^ 2 * I_sq
    have h2 : T ((u * u) • f) = (v * v) • T f := by
      rw [mul_smul, h, h, ← mul_smul]
    have rs : ∀ (r : ℝ) (x : V), T ((r : ℂ) • x) = (r : ℂ) • T x := by
      intro r x
      rw [show ((r : ℂ) • x) = r • x from Complex.coe_smul r x, map_smul]
      exact (Complex.coe_smul r (T x)).symm
    rw [hu, sq k, hv, sq m, sub_smul, sub_smul, map_sub, mul_smul, rs, h, one_smul, one_smul,
      ← mul_smul] at h2
    have h3 := sub_left_injective h2
    have hv0 : v ≠ 0 := by rw [hv, Ne, cpow_eq_zero_iff]; norm_num
    have h4 := smul_left_injective ℂ hf h3
    have h5 := mul_right_cancel₀ hv0 h4
    have h6 : 2 * Real.cos (Real.pi * k) = 2 * Real.cos (Real.pi * m) := by exact_mod_cast h5
    linarith
  rcases Real.cos_eq_cos_iff.1 key with ⟨n, hn | hn⟩
  · refine .inl ⟨-n, ?_⟩
    have : Real.pi * m = Real.pi * (k + 2 * ((-n : ℤ) : ℝ)) := by push_cast; linarith
    exact mul_left_cancel₀ Real.pi_pos.ne' this
  · refine .inr ⟨n, ?_⟩
    have : Real.pi * m = Real.pi * (-k + 2 * (n : ℝ)) := by linarith
    exact mul_left_cancel₀ Real.pi_pos.ne' this

/-! ### Intertwiners -/

/-- `T` carries the action `A k` of weight `k` to the action `A m` of weight `m`. Here `A` is
`slash` or `slashK`, `V` is a space of functions, and `T` is real-linear, so that conjugate-linear
operators such as `ξ_k` are included. A function on the upper half-plane is written as a function on
`ℂ` of which only the values on `{Im τ > 0}` matter: `G` is any element of `V` that agrees there
with `F|_k γ`. If `F|_k γ` agrees with no element of `V`, nothing is required. -/
def Intertwines (A : ℝ → SL2 → (ℂ → ℂ) → ℂ → ℂ) (k m : ℝ) (V : Submodule ℂ (ℂ → ℂ))
    (T : V →ₗ[ℝ] (ℂ → ℂ)) : Prop :=
  ∀ (γ : SL2) (F G : V), (∀ τ : ℂ, 0 < τ.im → (G : ℂ → ℂ) τ = A k γ F τ) →
    ∀ τ : ℂ, 0 < τ.im → T G τ = A m γ (T F) τ

/-- `T` is not zero as an operator on functions on the upper half-plane. -/
def NonzeroOn (V : Submodule ℂ (ℂ → ℂ)) (T : V →ₗ[ℝ] (ℂ → ℂ)) : Prop :=
  ∃ (F : V) (τ : ℂ), 0 < τ.im ∧ T F τ ≠ 0

lemma weight_of_intertwines {A : ℝ → SL2 → (ℂ → ℂ) → ℂ → ℂ}
    (hA : ∀ (k : ℝ) (F : ℂ → ℂ) (τ : ℂ), A k SL2.negOne F τ = (-1 : ℂ) ^ (-k : ℂ) * F τ)
    {k m : ℝ} {V : Submodule ℂ (ℂ → ℂ)} {T : V →ₗ[ℝ] (ℂ → ℂ)} (h : Intertwines A k m V T)
    (h0 : NonzeroOn V T) : ReflTransGen Step k m := by
  obtain ⟨F, τ, hτ, hF⟩ := h0
  rw [reachable_iff]
  refine weights_of_scalar (T := (LinearMap.proj (R := ℝ) (φ := fun _ : ℂ => ℂ) τ).comp T)
    (f := F) hF fun G => ?_
  have h1 := h SL2.negOne G ((-1 : ℂ) ^ (-k : ℂ) • G) (fun z _ => by rw [hA]; rfl) τ hτ
  rw [hA] at h1
  exact h1

/-- **Remark 3.1, the weights that can be reached.** Let `V` be a complex vector space of functions
and `T` a real-linear map on `V` that carries the action of weight `k` to the action of weight `m`,
for one of the two factors in the remark. If `T` is not zero, then `m` is reached from `k` by a
chain of the shifts `k ↦ k + 2`, `k ↦ k - 2`, `k ↦ 2 - k` of the table, that is,
`m ∈ (k + 2ℤ) ∪ (-k + 2ℤ)`. Nothing is assumed about the continuity of `T`, and `T` may be a
differential operator, an integral operator, or neither. -/
theorem intertwiner_weight {k m : ℝ} {V : Submodule ℂ (ℂ → ℂ)} {T : V →ₗ[ℝ] (ℂ → ℂ)}
    (h : Intertwines slash k m V T ∨ Intertwines slashK k m V T) (h0 : NonzeroOn V T) :
    ReflTransGen Step k m :=
  h.elim (fun h => weight_of_intertwines slash_negOne h h0)
    fun h => weight_of_intertwines slashK_negOne h h0

/-- **Remark 3.1, the consequence**: no intertwiner, in the table or not, takes weight `3/2` to
weight `1`. Every real-linear intertwiner between these weights is zero. -/
theorem no_intertwiner_three_halves_one {V : Submodule ℂ (ℂ → ℂ)} {T : V →ₗ[ℝ] (ℂ → ℂ)}
    (h : Intertwines slash (3 / 2) 1 V T ∨ Intertwines slashK (3 / 2) 1 V T) (F : V) {τ : ℂ}
    (hτ : 0 < τ.im) : T F τ = 0 := by
  by_contra h0
  exact (from_three_halves 1).2 (intertwiner_weight h ⟨F, τ, hτ, h0⟩)

/-! ### Complex conjugation, an operator that is not in the table -/

/-- For `|u| = 1` the principal powers satisfy `conj (u^{-k}) = u^k`. -/
lemma conj_unit_cpow (k : ℝ) {j : ℂ} (hj : j ≠ 0) :
    conj ((j / ‖j‖) ^ (-k : ℂ)) = (j / ‖j‖) ^ (-((-k : ℝ) : ℂ)) := by
  rw [factor_eq k hj, factor_eq (-k) hj, ← exp_conj]
  congr 1
  simp only [map_mul, map_sub, map_div₀, conj_ofReal, conj_conj, map_ofNat]
  push_cast; ring

/-- With the factor `((cτ+d)/|cτ+d|)^k`, complex conjugation takes weight `k` to weight `-k`. -/
theorem conj_slashK (k : ℝ) (γ : SL2) (F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    conj (slashK k γ F τ) = slashK (-k) γ (fun z => conj (F z)) τ := by
  rw [slashK, slashK, map_mul, conj_unit_cpow k (den_ne_zero γ hτ)]

/-- `y^{k/2}` carries the factor `(cτ+d)^k` to the factor `((cτ+d)/|cτ+d|)^k`. -/
lemma slashK_mul_im (k : ℝ) (γ : SL2) (F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    slashK k γ (fun z => ((z.im ^ (k / 2) : ℝ) : ℂ) * F z) τ =
      ((τ.im ^ (k / 2) : ℝ) : ℂ) * slash k γ F τ := by
  have h0 := den_ne_zero γ hτ
  have hn := norm_pos_iff.2 h0
  have h1 : (((γ.act τ).im ^ (k / 2) : ℝ) : ℂ) =
      ((τ.im ^ (k / 2) : ℝ) : ℂ) * ((‖γ.den τ‖ ^ (-k) : ℝ) : ℂ) := by
    rw [act_im γ hτ, ← ofReal_mul, Real.div_rpow hτ.le (sq_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul hn.le, Real.rpow_neg hn.le, div_eq_mul_inv]
    congr 4; push_cast; ring
  have h2 : (γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * ((‖γ.den τ‖ ^ (-k) : ℝ) : ℂ) =
      γ.den τ ^ (-k : ℂ) := by
    rw [factor_eq k h0, Real.rpow_def_of_pos hn, ofReal_exp, ← exp_add, cpow_def_of_ne_zero h0]
    have h3 := add_conj (log (γ.den τ))
    rw [log_re] at h3
    push_cast at h3 ⊢
    congr 1
    linear_combination (k / 2 : ℂ) * h3
  rw [slashK, slash, h1, ← h2]
  ring

/-- **An operator that is not in the table of Remark 3.1.** `F ↦ y^k conj F` takes weight `k` to
weight `-k`: `y^k conj(F|_k γ) = (y^k conj F)|_{-k} γ` on the upper half-plane, for every real `k`
and every function `F`. Its shift `-2k` is not among the shifts `±2` and `2 - 2k` of the table,
unless `k = ±1`. The weight `-k` is reached by the chain `k ↦ 2 - k ↦ -k`. -/
theorem conj_slash (k : ℝ) (γ : SL2) (F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ((τ.im ^ k : ℝ) : ℂ) * conj (slash k γ F τ) =
      slash (-k) γ (fun z => ((z.im ^ k : ℝ) : ℂ) * conj (F z)) τ := by
  have hy : ∀ {y : ℝ}, 0 < y → ((y ^ k : ℝ) : ℂ) = ((y ^ (k / 2) : ℝ) : ℂ) * (y ^ (k / 2) : ℝ) :=
    fun {y} hy => by rw [← ofReal_mul, ← Real.rpow_add hy, add_halves]
  have h1 := congrArg conj (slashK_mul_im k γ F hτ)
  rw [conj_slashK k γ _ hτ, map_mul, conj_ofReal] at h1
  have h2 := slashK_mul_im (-k) γ (fun z => ((z.im ^ k : ℝ) : ℂ) * conj (F z)) hτ
  have h3 : slashK (-k) γ (fun z => conj (((z.im ^ (k / 2) : ℝ) : ℂ) * F z)) τ =
      slashK (-k) γ (fun z => ((z.im ^ (-k / 2) : ℝ) : ℂ) *
        (((z.im ^ k : ℝ) : ℂ) * conj (F z))) τ := by
    have hw : 0 < (γ.act τ).im := by
      rw [act_im γ hτ]; exact div_pos hτ (pow_pos (norm_pos_iff.2 (den_ne_zero γ hτ)) 2)
    rw [slashK, slashK, map_mul, conj_ofReal, ← mul_assoc ((_ : ℝ) : ℂ), ← ofReal_mul,
      ← Real.rpow_add hw]
    congr 5; ring
  rw [h3, h2] at h1
  have h4 : ((τ.im ^ (-k / 2) : ℝ) : ℂ) * ((τ.im ^ (k / 2) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add hτ]
    norm_num
    rw [neg_div, neg_add_cancel, Real.rpow_zero]
  rw [hy hτ]
  linear_combination (-((τ.im ^ (k / 2) : ℝ) : ℂ)) * h1 +
    (slash (-k) γ (fun z => ((z.im ^ k : ℝ) : ℂ) * conj (F z)) τ) * h4

/-! ### Every weight in the list is reached -/

/-- The functions that are smooth, in the real sense, on the upper half-plane. -/
def smoothFn : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | ContDiffOn ℝ ∞ F {τ | 0 < τ.im}}
  add_mem' := ContDiffOn.add
  zero_mem' := contDiffOn_const
  smul_mem' _ _ h := contDiffOn_const.mul h

lemma isOpen_im_pos : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const continuous_im

lemma contDiffAt_of_mem {F : ℂ → ℂ} (hF : F ∈ smoothFn) {τ : ℂ} (hτ : 0 < τ.im) :
    ContDiffAt ℝ ∞ F τ := ContDiffOn.contDiffAt hF (isOpen_im_pos.mem_nhds hτ)

lemma differentiableAt_of_mem {F : ℂ → ℂ} (hF : F ∈ smoothFn) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℝ F τ := (contDiffAt_of_mem hF hτ).differentiableAt (by simp)

lemma act_im_pos (γ : SL2) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (γ.act τ).im := by
  rw [act_im γ hτ]
  exact div_pos hτ (pow_pos (norm_pos_iff.2 (den_ne_zero γ hτ)) 2)

open Classical in
/-- An operator that is real-linear on the smooth functions on the half-plane, as a linear map. The
values below the real axis are set to zero, since a derivative need not exist there. -/
noncomputable def halfOp (O : (ℂ → ℂ) → ℂ → ℂ) (h1 : ∀ F ∈ smoothFn, O F ∈ smoothFn)
    (h2 : ∀ F ∈ smoothFn, ∀ G ∈ smoothFn, ∀ τ : ℂ, 0 < τ.im → O (F + G) τ = O F τ + O G τ)
    (h3 : ∀ (r : ℝ), ∀ F ∈ smoothFn, ∀ τ : ℂ, 0 < τ.im → O (r • F) τ = r * O F τ) :
    smoothFn →ₗ[ℝ] smoothFn where
  toFun F := ⟨fun τ => if 0 < τ.im then O F τ else 0,
    ContDiffOn.congr (h1 F F.2) fun τ hτ => ite_eq_left hτ⟩
  map_add' F G := by
    refine Subtype.ext (funext fun τ => ?_)
    change (if 0 < τ.im then O (F + G) τ else 0) =
      (if 0 < τ.im then O F τ else 0) + if 0 < τ.im then O G τ else 0
    split_ifs with h
    · exact h2 F F.2 G G.2 τ h
    · simp
  map_smul' r F := by
    refine Subtype.ext (funext fun τ => ?_)
    change (if 0 < τ.im then O (r • (F : ℂ → ℂ)) τ else 0) = r • if 0 < τ.im then O F τ else 0
    split_ifs with h
    · rw [h3 r F F.2 τ h]; exact (Complex.real_smul ..).symm
    · simp

lemma halfOp_apply {O : (ℂ → ℂ) → ℂ → ℂ} {h1 h2 h3} (F : smoothFn) {τ : ℂ} (hτ : 0 < τ.im) :
    (halfOp O h1 h2 h3 F : ℂ → ℂ) τ = O F τ :=
  ite_eq_left hτ

lemma contDiffOn_im_rpow (s : ℝ) :
    ContDiffOn ℝ ∞ (fun τ : ℂ => ((τ.im ^ s : ℝ) : ℂ)) {τ | 0 < τ.im} := fun τ hτ =>
  (ofRealCLM.contDiff.contDiffAt.comp τ ((Real.contDiffAt_rpow_const_of_ne
    (ne_of_gt hτ)).comp τ imCLM.contDiff.contDiffAt)).contDiffWithinAt

/-- The function `y^s`. -/
noncomputable def imPow (s : ℝ) : smoothFn := ⟨_, contDiffOn_im_rpow s⟩

/-- Multiplication by `y^s`. -/
noncomputable def mulIm (s : ℝ) : smoothFn →ₗ[ℝ] smoothFn :=
  halfOp (fun F τ => ((τ.im ^ s : ℝ) : ℂ) * F τ) (fun _ hF => (contDiffOn_im_rpow s).mul hF)
    (fun F _ G _ τ _ => mul_add _ _ _)
    fun r F _ τ _ => by simp only [Pi.smul_apply, real_smul]; ring

/-- Complex conjugation. -/
noncomputable def conjOp : smoothFn →ₗ[ℝ] smoothFn :=
  halfOp (fun F τ => conj (F τ)) (fun _ hF => conjCLE.contDiff.comp_contDiffOn hF)
    (fun F _ G _ τ _ => map_add _ _ _)
    fun r F _ τ _ => by simp only [Pi.smul_apply, real_smul, map_mul, conj_ofReal]

lemma mulIm_apply (s : ℝ) (F : smoothFn) {τ : ℂ} (hτ : 0 < τ.im) :
    (mulIm s F : ℂ → ℂ) τ = ((τ.im ^ s : ℝ) : ℂ) * (F : ℂ → ℂ) τ := ite_eq_left hτ

lemma conjOp_apply (F : smoothFn) {τ : ℂ} (hτ : 0 < τ.im) :
    (conjOp F : ℂ → ℂ) τ = conj ((F : ℂ → ℂ) τ) := ite_eq_left hτ

lemma dtau_mem {F : ℂ → ℂ} (hF : F ∈ smoothFn) : dtau F ∈ smoothFn := by
  have h : ContDiffOn ℝ ∞ (fderiv ℝ F) {τ : ℂ | 0 < τ.im} :=
    ContDiffOn.fderiv_of_isOpen hF isOpen_im_pos (by simp)
  have h1 : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun τ => fderiv ℝ F τ v) {τ : ℂ | 0 < τ.im} := fun v =>
    h.clm_apply contDiffOn_const
  exact ((h1 1).sub (contDiffOn_const.mul (h1 I))).div_const 2

/-- The raising operator on the smooth functions. -/
noncomputable def raiseOp (k : ℝ) : smoothFn →ₗ[ℝ] smoothFn :=
  halfOp (raise k)
    (fun F hF => ((contDiff_id.sub conjCLE.contDiff).contDiffOn.mul (dtau_mem hF)).add
      (contDiffOn_const.mul hF))
    (fun F hF G hG τ hτ => by
      rw [raise, raise, raise, dtau, dtau, dtau, fderiv_add (differentiableAt_of_mem hF hτ)
        (differentiableAt_of_mem hG hτ)]
      simp only [add_apply, Pi.add_apply]
      ring)
    fun r F hF τ hτ => by
      rw [raise, raise, dtau, dtau, fderiv_const_smul (differentiableAt_of_mem hF hτ)]
      simp only [smul_apply, Pi.smul_apply, real_smul]
      ring

lemma raiseOp_apply (k : ℝ) (F : smoothFn) {τ : ℂ} (hτ : 0 < τ.im) :
    (raiseOp k F : ℂ → ℂ) τ = raise k F τ := ite_eq_left hτ

lemma raise_congr (k : ℝ) {F G : ℂ → ℂ} (h : ∀ τ : ℂ, 0 < τ.im → F τ = G τ) {τ : ℂ}
    (hτ : 0 < τ.im) : raise k F τ = raise k G τ := by
  have h1 : F =ᶠ[nhds τ] G := (eventually_im hτ).mono h
  rw [raise, raise, dtau, dtau, h1.fderiv_eq, h τ hτ]

/-- `R_k y^s = (s + k/2) y^s`. -/
lemma raise_im_rpow (k s : ℝ) (c : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    raise k (fun z => c * ((z.im ^ s : ℝ) : ℂ)) τ =
      (s + k / 2) * c * ((τ.im ^ s : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun z : ℂ => c * ((z.im ^ s : ℝ) : ℂ))
      (c • (ofRealCLM.comp ((s * τ.im ^ (s - 1)) • (imCLM : ℂ →L[ℝ] ℝ)))) τ :=
    (ofRealCLM.hasFDerivAt.comp τ ((Real.hasDerivAt_rpow_const (p := s)
      (.inl hτ.ne')).comp_hasFDerivAt τ imCLM.hasFDerivAt)).const_mul c
  have h4 : ((τ.im ^ s : ℝ) : ℂ) = ((τ.im ^ (s - 1) : ℝ) : ℂ) * τ.im := by
    rw [← ofReal_mul, ← Real.rpow_add_one hτ.ne', sub_add_cancel]
  rw [raise, dtau, h1.fderiv, sub_conj_eq]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, imCLM_apply, one_im,
    I_im, smul_eq_mul, mul_one, ofRealCLM_apply, ofReal_mul, mul_zero, zero_sub,
    ofReal_zero]
  rw [h4]
  linear_combination (-(c * s * ((τ.im ^ (s - 1) : ℝ) : ℂ) * τ.im)) * I_sq

/-- There is a linear map on the smooth functions that carries weight `k` to weight `m`, for the
factor `((cτ+d)/|cτ+d|)^k`, and takes `y^s` to a nonzero multiple of itself for all large `s`. -/
def Carries (k m : ℝ) : Prop := ∃ T : smoothFn →ₗ[ℝ] smoothFn,
  (∀ (γ : SL2) (F G : smoothFn), (∀ τ : ℂ, 0 < τ.im → (G : ℂ → ℂ) τ = slashK k γ F τ) →
    ∀ τ : ℂ, 0 < τ.im → (T G : ℂ → ℂ) τ = slashK m γ (T F) τ) ∧
  ∃ s₀ : ℝ, ∀ s > s₀, ∃ c : ℂ, c ≠ 0 ∧
    ∀ τ : ℂ, 0 < τ.im → (T (imPow s) : ℂ → ℂ) τ = c * ((τ.im ^ s : ℝ) : ℂ)

lemma carries_refl (k : ℝ) : Carries k k :=
  ⟨LinearMap.id, fun _ _ _ h => h, 0, fun _ _ => ⟨1, one_ne_zero, fun _ _ => (one_mul _).symm⟩⟩

lemma Carries.neg {k m : ℝ} (h : Carries k m) : Carries k (-m) := by
  obtain ⟨T, h1, s₀, h2⟩ := h
  refine ⟨conjOp.comp T, fun γ F G hG τ hτ => ?_, s₀, fun s hs => ?_⟩
  · have h3 : slashK (-m) γ (conjOp (T F)) τ =
        slashK (-m) γ (fun z => conj ((T F : ℂ → ℂ) z)) τ := by
      rw [slashK, slashK, conjOp_apply _ (act_im_pos γ hτ)]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h3, ← conj_slashK m γ _ hτ, conjOp_apply _ hτ,
      h1 γ F G hG τ hτ]
  · obtain ⟨c, hc, h3⟩ := h2 s hs
    refine ⟨conj c, (_root_.map_ne_zero _).2 hc, fun τ hτ => ?_⟩
    rw [LinearMap.comp_apply, conjOp_apply _ hτ, h3 τ hτ, map_mul, conj_ofReal]

lemma Carries.up {k m : ℝ} (h : Carries k m) : Carries k (m + 2) := by
  obtain ⟨T, h1, s₀, h2⟩ := h
  refine ⟨(raiseOp m).comp T, fun γ F G hG τ hτ => ?_, max s₀ (-(m / 2)), fun s hs => ?_⟩
  · have h3 : slashK (m + 2) γ (raiseOp m (T F)) τ = slashK (m + 2) γ (raise m (T F)) τ := by
      rw [slashK, slashK, raiseOp_apply _ _ (act_im_pos γ hτ)]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h3, ← raise_slashK γ m hτ
      (differentiableAt_of_mem (T F).2 (act_im_pos γ hτ)), raiseOp_apply _ _ hτ]
    exact raise_congr m (h1 γ F G hG) hτ
  · obtain ⟨c, hc, h3⟩ := h2 s ((le_max_left _ _).trans_lt hs)
    have h4 : -(m / 2) < s := (le_max_right _ _).trans_lt hs
    refine ⟨(s + m / 2) * c, mul_ne_zero ?_ hc, fun τ hτ => ?_⟩
    · have : ((s + m / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
      simpa using this
    · rw [LinearMap.comp_apply, raiseOp_apply _ _ hτ, raise_congr m h3 hτ,
        raise_im_rpow m s c hτ]

lemma Carries.down {k m : ℝ} (h : Carries k m) : Carries k (m - 2) := by
  have := h.neg.up.neg
  rwa [show -(-m + 2) = m - 2 by ring] at this

lemma carries_of_reachable {k m : ℝ} (h : ReflTransGen Step k m) : Carries k m := by
  induction h with
  | refl => exact carries_refl k
  | tail _ h ih =>
    rcases h with ⟨a⟩ | ⟨a⟩ | ⟨a⟩
    · exact ih.up
    · exact ih.down
    · convert ih.neg.up using 1; ring

/-- **Remark 3.1: the set of weights is exact.** For all real `k` and `m` there is a nonzero
real-linear map on the smooth functions on the upper half-plane that carries the action of weight
`k` to the action of weight `m` if and only if `m` is reached from `k` by the shifts of the table,
that is, `m ∈ (k + 2ℤ) ∪ (-k + 2ℤ)`. This holds for both factors in the remark. The operators of
the converse are compositions of the raising operator and complex conjugation.

So the weights in the remark are all weights that an intertwiner can reach. The list of operators is
not complete, see `conj_slash`. -/
theorem intertwiner_iff (k m : ℝ) :
    ((∃ T, Intertwines slash k m smoothFn T ∧ NonzeroOn smoothFn T) ↔ ReflTransGen Step k m) ∧
    ((∃ T, Intertwines slashK k m smoothFn T ∧ NonzeroOn smoothFn T) ↔
      ReflTransGen Step k m) := by
  refine ⟨⟨fun ⟨T, h, h0⟩ => intertwiner_weight (.inl h) h0, fun h => ?_⟩,
    ⟨fun ⟨T, h, h0⟩ => intertwiner_weight (.inr h) h0, fun h => ?_⟩⟩
  · obtain ⟨T, h1, s₀, h2⟩ := carries_of_reachable h
    let L : smoothFn →ₗ[ℝ] (ℂ → ℂ) := smoothFn.subtype.restrictScalars ℝ
    refine ⟨L.comp ((mulIm (-(m / 2))).comp (T.comp (mulIm (k / 2)))), fun γ F G hG τ hτ => ?_, ?_⟩
    · change (mulIm (-(m / 2)) (T (mulIm (k / 2) G)) : ℂ → ℂ) τ =
        slash m γ (mulIm (-(m / 2)) (T (mulIm (k / 2) F))) τ
      have h3 := h1 γ (mulIm (k / 2) F) (mulIm (k / 2) G) (fun z hz => by
        have h4 : slashK k γ (mulIm (k / 2) F) z =
            slashK k γ (fun w => ((w.im ^ (k / 2) : ℝ) : ℂ) * (F : ℂ → ℂ) w) z := by
          rw [slashK, slashK, mulIm_apply _ _ (act_im_pos γ hz)]
        rw [h4, slashK_mul_im k γ _ hz, ← hG z hz, mulIm_apply _ _ hz]) τ hτ
      set H := T (mulIm (k / 2) F)
      have hw := act_im_pos γ hτ
      have h5 : ∀ y : ℝ, 0 < y → ((y ^ (m / 2) : ℝ) : ℂ) * ((y ^ (-(m / 2)) : ℝ) : ℂ) = 1 :=
        fun y hy => by rw [← ofReal_mul, ← Real.rpow_add hy]; simp
      have h6 : slashK m γ H τ = slashK m γ (fun w => ((w.im ^ (m / 2) : ℝ) : ℂ) *
          (mulIm (-(m / 2)) H : ℂ → ℂ) w) τ := by
        rw [slashK, slashK, mulIm_apply _ _ hw, ← mul_assoc ((_ : ℝ) : ℂ), h5 _ hw, one_mul]
      rw [h6, slashK_mul_im m γ _ hτ] at h3
      rw [mulIm_apply _ _ hτ, h3, ← mul_assoc, mul_comm ((_ : ℝ) : ℂ), h5 _ hτ,
        one_mul]
    · obtain ⟨c, hc, h3⟩ := h2 (s₀ + 1) (by linarith)
      refine ⟨mulIm (-(k / 2)) (imPow (s₀ + 1)), I, by simp, ?_⟩
      change (mulIm (-(m / 2)) (T (mulIm (k / 2) (mulIm (-(k / 2)) (imPow (s₀ + 1))))) : ℂ → ℂ) I ≠
        0
      have h4 : ∀ z : ℂ, 0 < z.im → (mulIm (k / 2) (mulIm (-(k / 2)) (imPow (s₀ + 1))) : ℂ → ℂ) z =
          (imPow (s₀ + 1) : ℂ → ℂ) z := fun z hz => by
        rw [mulIm_apply _ _ hz, mulIm_apply _ _ hz, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add hz]
        simp
      -- `T` sees only the values on the half-plane: take `γ = 1` in the intertwining relation
      have h5 := h1 ⟨1, 0, 0, 1, by norm_num⟩ (imPow (s₀ + 1))
        (mulIm (k / 2) (mulIm (-(k / 2)) (imPow (s₀ + 1))))
        (fun z hz => by rw [h4 z hz]; simp [slashK, SL2.den, SL2.act]) I (by simp)
      rw [mulIm_apply _ _ (by simp), h5]
      have h6 : slashK m ⟨1, 0, 0, 1, by norm_num⟩ (T (imPow (s₀ + 1))) I =
          (T (imPow (s₀ + 1)) : ℂ → ℂ) I := by simp [slashK, SL2.den, SL2.act]
      rw [h6, h3 I (by simp)]
      simpa using hc
  · obtain ⟨T, h1, s₀, h2⟩ := carries_of_reachable h
    let L : smoothFn →ₗ[ℝ] (ℂ → ℂ) := smoothFn.subtype.restrictScalars ℝ
    obtain ⟨c, hc, h3⟩ := h2 (s₀ + 1) (by linarith)
    refine ⟨L.comp T, h1, imPow (s₀ + 1), I, by simp, ?_⟩
    change (T (imPow (s₀ + 1)) : ℂ → ℂ) I ≠ 0
    rw [h3 I (by simp)]
    simpa using hc

end MeasureDeformation
