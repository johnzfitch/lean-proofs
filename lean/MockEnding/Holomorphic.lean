/-
"The Mock Ending Completed", Section 8: the coefficient module `𝔐_hol` of Definition 8.1 and
Theorem 8.2(iii) (Theorem G, enlargement functoriality, the holomorphic layer).

The group is a subgroup `Γ` of finite index in `SL₂(ℤ)`, which acts on the functions on the upper
half-plane by the slash action of real weight `k` with a unitary multiplier `ν`. The proof that a
nonzero cusp form `g` gives an obstructed datum integrates `|g|² y^{-k}` over a fundamental domain.
It is in the library `ContextShadow` (`extension_trivial_iff`), and so is the proof that the periods
of the Eichler integral `g*` are holomorphic functions of moderate growth (`cocycle_mem_module`).
This file has the module `𝔐_hol`, its stability under the slash action, and the translation into
classes in `H¹(Γ, 𝔐_hol)`.

The growth conditions are compared through the function `(2 + |τ|)(1 + 1/y)`: `f` has moderate
growth exactly when `|f|` is bounded by a constant times a power of it.
-/
import CompletionMachine.Slash
import ContextShadow.CocycleModule
import MockEnding.Completion

namespace MockEnding

open CompletionMachine ContextShadow MulOpposite UpperHalfPlane Complex Matrix.SpecialLinearGroup
open scoped MatrixGroups ComplexConjugate Manifold

/-! ### Moderate growth -/

/-- **Definition 8.1**: a function on the upper half-plane has moderate growth if
`|f(τ)| ≤ C(1 + |τ|^a + y^{-b})` for some `a, b, C > 0`, with `y = Im τ`. -/
def ModGrowth (f : ℍ → ℂ) : Prop := ∃ C a b : ℝ, 0 < C ∧ 0 < a ∧ 0 < b ∧
  ∀ τ : ℍ, ‖f τ‖ ≤ C * (1 + ‖(τ : ℂ)‖ ^ a + τ.im ^ (-b))

/-- The comparison function `(2 + |τ|)(1 + 1/y)`. -/
noncomputable def size (τ : ℍ) : ℝ := (2 + ‖(τ : ℂ)‖) * (1 + τ.im⁻¹)

lemma size_bounds (τ : ℍ) : 1 ≤ size τ ∧ 2 + ‖(τ : ℂ)‖ ≤ size τ ∧ τ.im⁻¹ ≤ size τ := by
  have h1 := norm_nonneg (τ : ℂ)
  have h2 : 0 < τ.im⁻¹ := inv_pos.2 τ.im_pos
  have h3 : size τ = 2 + ‖(τ : ℂ)‖ + 2 * τ.im⁻¹ + ‖(τ : ℂ)‖ * τ.im⁻¹ := by rw [size]; ring
  have h4 := mul_nonneg h1 h2.le
  exact ⟨by linarith, by linarith, by linarith⟩

lemma size_pos (τ : ℍ) : 0 < size τ := one_pos.trans_le (size_bounds τ).1

/-- `(a + b)^m ≤ 2^m (a^m + b^m)`. -/
lemma add_rpow_le_two {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have h3 : max a b ^ m ≤ a ^ m + b ^ m := by
    rcases max_cases a b with h | h <;> rw [h.1]
    · linarith [Real.rpow_nonneg hb m]
    · linarith [Real.rpow_nonneg ha m]
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := Real.rpow_le_rpow (by linarith) h1 hm
    _ = 2 ^ m * max a b ^ m := Real.mul_rpow (by norm_num) h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `f` has moderate growth exactly when `|f|` is bounded by a multiple of a power of `size`. -/
theorem modGrowth_iff {f : ℍ → ℂ} :
    ModGrowth f ↔ ∃ C n : ℝ, 0 ≤ C ∧ 0 ≤ n ∧ ∀ τ : ℍ, ‖f τ‖ ≤ C * size τ ^ n := by
  constructor
  · rintro ⟨C, a, b, hC, ha, hb, h⟩
    refine ⟨3 * C, a + b, by positivity, by positivity, fun τ => (h τ).trans ?_⟩
    obtain ⟨h1, h2, h3⟩ := size_bounds τ
    have h4 := norm_nonneg (τ : ℂ)
    have e1 : 1 ≤ size τ ^ (a + b) := Real.one_le_rpow h1 (by positivity)
    have e2 : ‖(τ : ℂ)‖ ^ a ≤ size τ ^ (a + b) :=
      (Real.rpow_le_rpow h4 (by linarith) ha.le).trans
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    have e3 : τ.im ^ (-b) ≤ size τ ^ (a + b) := by
      rw [Real.rpow_neg τ.im_pos.le, ← Real.inv_rpow τ.im_pos.le]
      exact (Real.rpow_le_rpow (inv_nonneg.2 τ.im_pos.le) h3 hb.le).trans
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    calc C * (1 + ‖(τ : ℂ)‖ ^ a + τ.im ^ (-b)) ≤ C * (3 * size τ ^ (a + b)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = 3 * C * size τ ^ (a + b) := by ring
  · rintro ⟨C, n, hC, hn, h⟩
    set m := n + 1 with hm
    have hm0 : 0 < 2 * m := by positivity
    set B : ℝ := 2 ^ (2 * m) * (2 ^ (2 * m) + 1) with hB
    have hB1 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
    refine ⟨(C + 1) * B, 2 * m, 2 * m, by positivity, hm0, hm0, fun τ => (h τ).trans ?_⟩
    have h1 := (size_bounds τ).1
    have h4 := norm_nonneg (τ : ℂ)
    have h5 : 0 < τ.im⁻¹ := inv_pos.2 τ.im_pos
    have e0 : size τ ^ n ≤ size τ ^ m := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have e1 : size τ ^ m ≤ (2 + ‖(τ : ℂ)‖) ^ (2 * m) + (1 + τ.im⁻¹) ^ (2 * m) := by
      have p1 : 0 ≤ (2 + ‖(τ : ℂ)‖) ^ m := by positivity
      have p2 : 0 ≤ (1 + τ.im⁻¹) ^ m := by positivity
      rw [size, Real.mul_rpow (by positivity) (by positivity), mul_comm (2 : ℝ) m,
        Real.rpow_mul (by positivity), Real.rpow_mul (by positivity), Real.rpow_two, Real.rpow_two]
      nlinarith [sq_nonneg ((2 + ‖(τ : ℂ)‖) ^ m - (1 + τ.im⁻¹) ^ m)]
    have e2 := add_rpow_le_two (by norm_num : (0 : ℝ) ≤ 2) h4 hm0.le
    have e3 := add_rpow_le_two (by norm_num : (0 : ℝ) ≤ 1) h5.le hm0.le
    have e4 : τ.im⁻¹ ^ (2 * m) = τ.im ^ (-(2 * m)) := by
      rw [Real.rpow_neg τ.im_pos.le, Real.inv_rpow τ.im_pos.le]
    rw [Real.one_rpow, e4] at e3
    have p3 : 0 ≤ ‖(τ : ℂ)‖ ^ (2 * m) := by positivity
    have p4 : 0 ≤ τ.im ^ (-(2 * m)) := Real.rpow_nonneg τ.im_pos.le _
    set P := ‖(τ : ℂ)‖ ^ (2 * m)
    set Q := τ.im ^ (-(2 * m))
    set T : ℝ := 2 ^ (2 * m) with hT
    have e5 : size τ ^ n ≤ B * (1 + P + Q) := by
      refine (e0.trans e1).trans ((add_le_add e2 e3).trans ?_)
      have : B * (1 + P + Q) - (T * (T + P) + T * (1 + Q)) = T * T * (P + Q) := by
        rw [hB]; ring
      have p5 : 0 ≤ T * T * (P + Q) := by positivity
      linarith
    have p6 : 0 ≤ B * (1 + P + Q) := by positivity
    calc C * size τ ^ n ≤ C * (B * (1 + P + Q)) := mul_le_mul_of_nonneg_left e5 hC
      _ ≤ (C + 1) * (B * (1 + P + Q)) := mul_le_mul_of_nonneg_right (by linarith) p6
      _ = (C + 1) * B * (1 + P + Q) := by ring

lemma ModGrowth.polyGrowth {f : ℍ → ℂ} (h : ModGrowth f) : PolyGrowth (ext f) := by
  obtain ⟨C, a, b, hC, ha, hb, h⟩ := h
  refine ⟨2 * C, a, b, by positivity, ha.le, hb.le, fun τ hτ => ?_⟩
  rw [ext_apply f hτ]
  refine (h ⟨τ, hτ⟩).trans ?_
  change C * (1 + ‖τ‖ ^ a + τ.im ^ (-b)) ≤ _
  have p1 : 0 ≤ ‖τ‖ ^ a := by positivity
  have p2 : 0 ≤ τ.im ^ (-b) := Real.rpow_nonneg hτ.le _
  have h1 : 1 ≤ ‖τ‖ ^ a + τ.im ^ (-b) := by
    rcases le_total 1 τ.im with h2 | h2
    · have h3 : 1 ≤ ‖τ‖ := h2.trans ((le_abs_self _).trans (abs_im_le_norm τ))
      linarith [Real.one_le_rpow h3 ha.le]
    · linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ h2 (by linarith : -b ≤ 0)]
  nlinarith

lemma modGrowth_of_polyGrowth {p : ℂ → ℂ} (h : PolyGrowth p) : ModGrowth fun τ => p τ := by
  obtain ⟨K, ρ, σ, hK, hρ, hσ, h⟩ := h
  refine modGrowth_iff.2 ⟨2 * K, ρ + σ, by positivity, by positivity, fun τ => ?_⟩
  refine (h τ τ.im_pos).trans ?_
  obtain ⟨h1, h2, h3⟩ := size_bounds τ
  have h4 := norm_nonneg (τ : ℂ)
  have e2 : ‖(τ : ℂ)‖ ^ ρ ≤ size τ ^ (ρ + σ) :=
    (Real.rpow_le_rpow h4 (by linarith) hρ).trans
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  have e3 : (τ : ℂ).im ^ (-σ) ≤ size τ ^ (ρ + σ) := by
    change τ.im ^ (-σ) ≤ _
    rw [Real.rpow_neg τ.im_pos.le, ← Real.inv_rpow τ.im_pos.le]
    exact (Real.rpow_le_rpow (inv_nonneg.2 τ.im_pos.le) h3 hσ).trans
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  calc K * (‖(τ : ℂ)‖ ^ ρ + (τ : ℂ).im ^ (-σ)) ≤ K * (2 * size τ ^ (ρ + σ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
    _ = _ := by ring

/-! ### The slash action of real weight with a unitary multiplier -/

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}

/-- A unitary multiplier of weight `k` on `Γ`: `|ν(γ)| = 1`, and the factors `ν(γ)(cτ+d)^k` satisfy
the cocycle rule. The powers are principal. -/
structure IsUnitaryMultiplier (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) : Prop where
  norm_one : ∀ γ ∈ Γ, ‖ν γ‖ = 1
  mult : IsMultiplier k ν Γ

lemma IsUnitaryMultiplier.ne_zero (h : IsUnitaryMultiplier k ν Γ) (γ : Γ) : ν γ ≠ 0 := fun h0 => by
  have := h.norm_one γ γ.2
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- The automorphy factor `J(γ, τ) = ν(γ)(cτ+d)^k`. -/
noncomputable def autFactor (h : IsUnitaryMultiplier k ν Γ) (γ : Γ) (τ : ℍ) : ℂˣ :=
  Units.mk0 (ν γ * den γ τ ^ (k : ℂ)) (mul_ne_zero (h.ne_zero γ) (by
    simp [cpow_eq_zero_iff, den_ne_zero (γ : SL(2, ℤ)) τ.im_ne_zero]))

theorem autFactor_isAutomorphyFactor (h : IsUnitaryMultiplier k ν Γ) :
    IsAutomorphyFactor (autFactor h) := fun A B τ => Units.ext (by
  change ν (A * B : Γ) * den ((A * B : Γ) : SL(2, ℤ)) τ ^ (k : ℂ) =
    ν A * den A ((B • τ : ℍ) : ℂ) ^ (k : ℂ) * (ν B * den B τ ^ (k : ℂ))
  have h1 : ((B • τ : ℍ) : ℂ) = act B τ := (act_coe (B : SL(2, ℤ)) τ).symm
  rw [h1]
  exact h.mult A A.2 B B.2 τ τ.im_pos)

/-- The space `𝓕` of all functions on the upper half-plane, with the slash action of weight `k` and
multiplier `ν`. -/
abbrev HFun (h : IsUnitaryMultiplier k ν Γ) : Type := SlashFun (autFactor_isAutomorphyFactor h)

/-- `(F|γ)(τ) = ν(γ)⁻¹ (cτ+d)^{-k} F(γτ)`. -/
theorem smul_eq_slash (h : IsUnitaryMultiplier k ν Γ) (F : HFun h) (γ : Γ) (τ : ℍ) :
    (op γ • F) τ = slash k ν (ext F) γ τ := by
  have h1 : ext F (act γ τ) = F (γ • τ) := by
    have h2 : act (γ : SL(2, ℤ)) τ = ((γ • τ : ℍ) : ℂ) := act_coe _ _
    rw [h2]
    exact congrArg F (ofComplex_apply _)
  rw [slash_apply, slash, h1]
  change (ν γ * den γ τ ^ (k : ℂ))⁻¹ * _ = _
  rw [mul_inv, cpow_neg]

/-- `(cτ+d)^{±1}`, `γτ` and `1/Im(γτ)` are bounded by powers of `size`. -/
lemma size_act (γ : SL(2, ℤ)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ τ : ℍ, ‖den γ τ‖ ≤ M * size τ ∧
    ‖den γ τ‖⁻¹ ≤ M * size τ ∧ size (γ • τ) ≤ 6 * M ^ 3 * size τ ^ 5 := by
  refine ⟨1 + |(γ 0 0 : ℝ)| + |(γ 0 1 : ℝ)| + |(γ 1 0 : ℝ)| + |(γ 1 1 : ℝ)|, by
    linarith [abs_nonneg (γ 0 0 : ℝ), abs_nonneg (γ 0 1 : ℝ), abs_nonneg (γ 1 0 : ℝ),
      abs_nonneg (γ 1 1 : ℝ)], fun τ => ?_⟩
  set M := 1 + |(γ 0 0 : ℝ)| + |(γ 0 1 : ℝ)| + |(γ 1 0 : ℝ)| + |(γ 1 1 : ℝ)| with hM
  have a0 := abs_nonneg (γ 0 0 : ℝ)
  have b0 := abs_nonneg (γ 0 1 : ℝ)
  have c0 := abs_nonneg (γ 1 0 : ℝ)
  have d0 := abs_nonneg (γ 1 1 : ℝ)
  have t0 := norm_nonneg (τ : ℂ)
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  obtain ⟨h1, h2, h3⟩ := size_bounds τ
  set X := size τ with hX
  have hlin : ∀ x y : ℤ, |(x : ℝ)| + |(y : ℝ)| ≤ M → ‖(x : ℂ) * τ + y‖ ≤ M * X := by
    intro x y hxy
    have e1 : ‖(x : ℂ)‖ = |(x : ℝ)| := by rw [norm_intCast]
    have e2 : ‖(y : ℂ)‖ = |(y : ℝ)| := by rw [norm_intCast]
    have x0 := abs_nonneg (x : ℝ)
    have y0 := abs_nonneg (y : ℝ)
    calc ‖(x : ℂ) * τ + y‖ ≤ |(x : ℝ)| * ‖(τ : ℂ)‖ + |(y : ℝ)| := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, e1, e2]
      _ ≤ |(x : ℝ)| * X + |(y : ℝ)| * X := by nlinarith
      _ = (|(x : ℝ)| + |(y : ℝ)|) * X := by ring
      _ ≤ M * X := mul_le_mul_of_nonneg_right hxy (by linarith)
  have hden : ‖den γ τ‖ ≤ M * X := hlin _ _ (by rw [hM]; linarith)
  have hnum : ‖(γ 0 0 : ℂ) * τ + γ 0 1‖ ≤ M * X := hlin _ _ (by rw [hM]; linarith)
  have hne : 0 < ‖den γ τ‖ := norm_pos_iff.2 (den_ne_zero γ τ.im_ne_zero)
  have hinv : ‖den γ τ‖⁻¹ ≤ X := by
    by_cases hc : γ 1 0 = 0
    · have h4 : γ 1 1 * γ 1 1 = 1 := by
        have h5 := Matrix.SpecialLinearGroup.det_coe γ
        rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h5
        rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ h5) with h6 | h6 <;> rw [h6] <;> rfl
      have h7 : ‖den γ τ‖ = 1 := by
        rw [den, hc, Int.cast_zero, zero_mul, zero_add, norm_intCast]
        rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h4) with h6 | h6 <;> rw [h6] <;> simp
      rw [h7, inv_one]
      exact h1
    · have h4 : τ.im ≤ ‖den γ τ‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        rw [den_im, abs_mul]
        have h5 : (1 : ℝ) ≤ |(γ 1 0 : ℝ)| := by
          exact_mod_cast Int.one_le_abs hc
        have h6 : |(τ : ℂ).im| = τ.im := abs_of_pos τ.im_pos
        rw [h6]
        nlinarith [τ.im_pos]
      exact (inv_anti₀ τ.im_pos h4).trans h3
  have hX0 : 0 < X := by linarith
  have hMX : X ≤ M * X := by nlinarith
  refine ⟨hden, hinv.trans hMX, ?_⟩
  have hact : ‖((γ • τ : ℍ) : ℂ)‖ ≤ M * X ^ 2 := by
    rw [← act_coe, act, norm_div, div_eq_mul_inv]
    calc _ ≤ M * X * X := mul_le_mul hnum hinv (inv_nonneg.2 hne.le) (by positivity)
      _ = _ := by ring
  have him : (γ • τ).im⁻¹ ≤ M ^ 2 * X ^ 3 := by
    have h4 : (γ • τ).im = τ.im / normSq (den γ τ) := by
      have h5 := act_im γ τ
      rw [act_coe] at h5
      exact h5
    rw [h4, inv_div, normSq_eq_norm_sq, div_eq_mul_inv]
    calc _ ≤ (M * X) ^ 2 * X := mul_le_mul (pow_le_pow_left₀ hne.le hden 2) h3
          (inv_nonneg.2 τ.im_pos.le) (by positivity)
      _ = _ := by ring
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ h1
  have hX3 : 1 ≤ X ^ 3 := one_le_pow₀ h1
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have e1 : 2 + ‖((γ • τ : ℍ) : ℂ)‖ ≤ 3 * M * X ^ 2 := by nlinarith
  have e2 : 1 + (γ • τ).im⁻¹ ≤ 2 * M ^ 2 * X ^ 3 := by nlinarith
  calc size (γ • τ) ≤ 3 * M * X ^ 2 * (2 * M ^ 2 * X ^ 3) := by
        rw [size]
        exact mul_le_mul e1 e2 (by linarith [inv_pos.2 (γ • τ).im_pos]) (by positivity)
    _ = _ := by ring

/-- Moderate growth is preserved by the slash action. -/
theorem ModGrowth.smul (h : IsUnitaryMultiplier k ν Γ) {f : HFun h} (hf : ModGrowth f) (γ : Γ) :
    ModGrowth (op γ • f : HFun h) := by
  obtain ⟨C, n, hC, hn, hf⟩ := modGrowth_iff.1 hf
  obtain ⟨M, hM, hγ⟩ := size_act γ
  have hM0 : 0 < M := by linarith
  refine modGrowth_iff.2 ⟨M ^ |k| * (C * (6 * M ^ 3) ^ n), |k| + 5 * n, by positivity,
    by positivity, fun τ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hγ τ
  have hX := size_pos τ
  have hd : 0 < ‖den γ τ‖ := norm_pos_iff.2 (den_ne_zero _ τ.im_ne_zero)
  have hJ : ‖(ν γ * den γ τ ^ (k : ℂ))⁻¹‖ ≤ (M * size τ) ^ |k| := by
    rw [norm_inv, norm_mul, h.norm_one γ γ.2, one_mul, norm_cpow_real,
      ← Real.rpow_neg hd.le]
    rcases le_total 0 k with hk | hk
    · rw [abs_of_nonneg hk, Real.rpow_neg hd.le, ← Real.inv_rpow hd.le]
      exact Real.rpow_le_rpow (inv_nonneg.2 hd.le) h2 hk
    · rw [abs_of_nonpos hk]
      exact Real.rpow_le_rpow hd.le h1 (by linarith)
  have hF : ‖f (γ • τ)‖ ≤ C * (6 * M ^ 3 * size τ ^ 5) ^ n :=
    (hf _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (size_pos _).le h3 hn) hC)
  have e1 : (op γ • f : HFun h) τ = (ν γ * den γ τ ^ (k : ℂ))⁻¹ * f (γ • τ) := slash_apply _ _ _ _
  rw [e1, norm_mul]
  calc _ ≤ (M * size τ) ^ |k| * (C * (6 * M ^ 3 * size τ ^ 5) ^ n) :=
        mul_le_mul hJ hF (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [Real.mul_rpow hM0.le hX.le, Real.mul_rpow (by positivity) (by positivity),
          Real.rpow_add hX, Real.rpow_mul hX.le, ← Real.rpow_natCast (size τ) 5]
        push_cast
        ring

/-! ### The module `𝔐_hol` -/

/-- **Definition 8.1**: `𝔐_hol`, the holomorphic functions of moderate growth on the upper
half-plane, as a subspace of the space of all functions with the slash action. -/
noncomputable def holMod (h : IsUnitaryMultiplier k ν Γ) : Submodule ℂ (HFun h) where
  carrier := {f | MDiff (f : ℍ → ℂ) ∧ ModGrowth f}
  zero_mem' := ⟨mdifferentiable_const, 1, 1, 1, one_pos, one_pos, one_pos, fun τ => by
    change ‖(0 : ℂ)‖ ≤ _
    have := Real.rpow_nonneg τ.im_pos.le (-1)
    rw [norm_zero]
    positivity⟩
  add_mem' {f f'} hf hf' := by
    refine ⟨hf.1.add hf'.1, ?_⟩
    obtain ⟨C, n, hC, hn, h1⟩ := modGrowth_iff.1 hf.2
    obtain ⟨C', n', hC', hn', h2⟩ := modGrowth_iff.1 hf'.2
    refine modGrowth_iff.2 ⟨C + C', n + n', by positivity, by positivity, fun τ => ?_⟩
    have h3 := (size_bounds τ).1
    refine (norm_add_le _ _).trans ((add_le_add (h1 τ) (h2 τ)).trans ?_)
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h3 (by linarith)) hC)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h3 (by linarith)) hC')
  smul_mem' t f hf := by
    refine ⟨hf.1.const_smul t, ?_⟩
    obtain ⟨C, n, hC, hn, h1⟩ := modGrowth_iff.1 hf.2
    refine modGrowth_iff.2 ⟨‖t‖ * C, n, by positivity, hn, fun τ => ?_⟩
    change ‖t * f τ‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 τ) (norm_nonneg t)

lemma mem_holMod {h : IsUnitaryMultiplier k ν Γ} {f : HFun h} :
    f ∈ holMod h ↔ MDiff (f : ℍ → ℂ) ∧ ModGrowth f := Iff.rfl

/-- The slash of a holomorphic function is holomorphic. -/
lemma mdiff_smul (h : IsUnitaryMultiplier k ν Γ) {f : HFun h} (hf : MDiff (f : ℍ → ℂ)) (γ : Γ) :
    MDiff ((op γ • f : HFun h) : ℍ → ℂ) := by
  replace hf := UpperHalfPlane.mdifferentiable_iff.1 hf
  refine UpperHalfPlane.mdifferentiable_iff.2 ?_
  have h1 : ∀ τ : ℂ, 0 < τ.im → ext (op γ • f : HFun h) τ = slash k ν (ext f) γ τ := fun τ hτ => by
    exact (ext_apply (op γ • f : HFun h) hτ).trans (smul_eq_slash h f γ ⟨τ, hτ⟩)
  refine DifferentiableOn.congr (f := slash k ν (ext f) γ) (fun τ hτ => ?_) fun τ hτ => h1 τ hτ
  have hτ : 0 < τ.im := hτ
  have hden : DifferentiableAt ℂ (den γ) τ := by
    unfold den
    fun_prop
  have hne := den_ne_zero (γ : SL(2, ℤ)) hτ.ne'
  have hact : DifferentiableAt ℂ (act γ) τ := by
    unfold act
    exact (by fun_prop : DifferentiableAt ℂ (fun τ : ℂ =>
      ((γ : SL(2, ℤ)) 0 0 : ℂ) * τ + ((γ : SL(2, ℤ)) 0 1 : ℂ)) τ).div hden hne
  have hf1 : DifferentiableAt ℂ (ext f) (act γ τ) :=
    (hf _ (act_im_pos _ hτ)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (act_im_pos _ hτ))
  by_cases hc : (γ : SL(2, ℤ)) 1 0 = 0
  · have h2 : slash k ν (ext f) γ = fun τ => (ν γ)⁻¹ *
        ((γ : SL(2, ℤ)) 1 1 : ℂ) ^ (-(k : ℂ)) * ext f (act γ τ) := funext fun w => by
      rw [slash, den, hc, Int.cast_zero, zero_mul, zero_add]
    rw [h2]
    exact ((hf1.comp τ hact).const_mul _).differentiableWithinAt
  · have h3 : den γ τ ∈ slitPlane := Or.inr (by
      rw [den_im]
      exact mul_ne_zero (Int.cast_ne_zero.2 hc) hτ.ne')
    exact (((hden.cpow_const h3).const_mul _).mul (hf1.comp τ hact)).differentiableWithinAt

/-- **Definition 8.1**: `𝔐_hol` is stable under every slash action of real weight with a unitary
multiplier. -/
theorem holMod_stable (h : IsUnitaryMultiplier k ν Γ) (γ : Γ) (f : HFun h) (hf : f ∈ holMod h) :
    op γ • f ∈ holMod h := ⟨mdiff_smul h hf.1 γ, hf.2.smul h γ⟩

/-! ### Theorem 8.2(iii) -/

/-- The Eichler integral `g*` as an element of `𝓕`. It is
`g*(τ) = (2i)^{k-1} ∫_{-τ̄}^{i∞} conj(g(-w̄)) (w+τ)^{-k} dw`. -/
noncomputable def eichlerFun (h : IsUnitaryMultiplier k ν Γ) (g : ℂ → ℂ) : HFun h :=
  fun τ => eichler k g τ

lemma isMock_of_invariant (h : IsUnitaryMultiplier k ν Γ) {F : HFun h} {g : ℂ → ℂ}
    (hF : MDiff (F : ℍ → ℂ)) (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hinv : ∀ γ : Γ, op γ • (F + eichlerFun h g) = F + eichlerFun h g) :
    IsMock k ν Γ (ext F) g := by
  refine ⟨UpperHalfPlane.mdifferentiable_iff.1 hF, hg, fun γ hγ τ hτ => ?_⟩
  have h1 := congrFun (hinv ⟨γ, hγ⟩) ⟨τ, hτ⟩
  rw [smul_eq_slash, slash_eq_iff (h.ne_zero ⟨γ, hγ⟩) hτ] at h1
  have h2 := ext_apply (F + eichlerFun h g) (act_im_pos γ hτ)
  have h3 := h2.symm.trans h1
  change F _ + eichler k g (act γ τ) = _ * (F _ + eichler k g τ) at h3
  rw [completion, completion]
  exact (congrArg (· + eichler k g (act γ τ)) (ext_apply F (act_im_pos γ hτ))).trans (h3.trans
    (congrArg (fun z => ν γ * den γ τ ^ (k : ℂ) * (z + eichler k g τ)) (ext_apply F hτ).symm))

/-- **Theorem 8.2**(iii) (Theorem G, enlargement functoriality). Let `Γ ⊆ SL₂(ℤ)` have finite index
and act by the slash action of real weight `k` with a unitary multiplier. Let `F` be holomorphic on
the upper half-plane, with `F + g*` invariant, where `g ≠ 0` is a cusp form of weight `2 - k` with
the conjugate multiplier. Then:
* `F` is admissible relative to `𝔐_hol`;
* `F` is obstructed there: `[D(F)] ≠ 0` in `H¹(Γ, 𝔐_hol)`, and no `A ∈ 𝔐_hol` makes `F + A`
  invariant;
* the sum `𝔐_hol + ℂg*` is direct, with `g* ≠ 0`, and it is a `Γ`-module;
* in it `[D(F)] = 0`, and `A = g*` is a completion. -/
theorem enlargement_three [Γ.FiniteIndex] (h : IsUnitaryMultiplier k ν Γ) {F : HFun h} {g : ℂ → ℂ}
    (hF : MDiff (F : ℍ → ℂ)) (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hg0 : ∃ τ : ℂ, 0 < τ.im ∧ g τ ≠ 0)
    (hinv : ∀ γ : Γ, op γ • (F + eichlerFun h g) = F + eichlerFun h g) :
    ∃ (hadm : IsCoefficientModule Γ (holMod h) F)
      (hadm' : IsCoefficientModule Γ (holMod h ⊔ Submodule.span ℂ {eichlerFun h g}) F),
      defClass hadm ≠ 0 ∧ (¬ ∃ A ∈ holMod h, ∀ γ : Γ, op γ • (F + A) = F + A) ∧
      eichlerFun h g ≠ 0 ∧ Disjoint (holMod h) (Submodule.span ℂ {eichlerFun h g}) ∧
      defClass hadm' = 0 ∧
      eichlerFun h g ∈ Comp Γ (holMod h ⊔ Submodule.span ℂ {eichlerFun h g}) F := by
  have hmock := isMock_of_invariant h hF hg.toIsModular hinv
  -- the defect of `F` is the period cocycle
  have hdef : ∀ (γ : Γ) (τ : ℍ), defect F γ τ = cocycle k g γ τ := fun γ τ => by
    have h1 := ((isMock_iff (.inl hg)).1 hmock).2.2 γ γ.2 τ τ.im_pos
    rw [← smul_eq_slash h F γ τ] at h1
    have h2 : F τ = ContextShadow.ext F τ := (congrArg F (ofComplex_apply _)).symm
    exact (congrArg (fun z => (op γ • F) τ - z) h2).trans h1
  have hadm : IsCoefficientModule Γ (holMod h) F := by
    refine ⟨fun γ a ha => holMod_stable h γ a ha, fun γ => ?_⟩
    obtain ⟨h1, h2⟩ := cocycle_mem_module hg.toIsModular (.inl hg) γ.2
    have h3 : defect F γ = (fun τ : ℍ => cocycle k g γ τ : HFun h) := funext (hdef γ)
    rw [h3]
    refine ⟨UpperHalfPlane.mdifferentiable_iff.2 (h1.congr fun τ hτ => ?_),
      modGrowth_of_polyGrowth h2⟩
    exact ext_apply _ hτ
  have hstar : ∀ γ : Γ, op γ • eichlerFun h g = eichlerFun h g - defect F γ := fun γ => by
    have h1 := hinv γ
    rw [smul_add] at h1
    rw [defect, eq_sub_iff_add_eq, ← add_sub_assoc, add_comm (op γ • eichlerFun h g), h1]
    abel
  have hstar' : ∀ γ : Γ, op γ • eichlerFun h g ∈
      holMod h ⊔ Submodule.span ℂ {eichlerFun h g} := fun γ => by
    rw [hstar]
    exact sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (hadm.defect_mem γ))
  have hadm' : IsCoefficientModule Γ (holMod h ⊔ Submodule.span ℂ {eichlerFun h g}) F := by
    refine ⟨fun γ a ha => ?_, fun γ => Submodule.mem_sup_left (hadm.defect_mem γ)⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_add, smul_comm (op γ) t]
    exact add_mem (Submodule.mem_sup_left (hadm.stable γ x hx))
      (Submodule.smul_mem _ _ (hstar' γ))
  have hcomp : eichlerFun h g ∈ Comp Γ (holMod h ⊔ Submodule.span ℂ {eichlerFun h g}) F :=
    mem_Comp_iff.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hinv⟩
  -- no completion in `𝔐_hol`
  have hno : ¬ ∃ A ∈ holMod h, ∀ γ : Γ, op γ • (F + A) = F + A := by
    rintro ⟨A, hA, hA'⟩
    obtain ⟨τ, hτ, hgτ⟩ := hg0
    refine hgτ ((extension_trivial_iff hg).1 ⟨ext (-A : HFun h), ?_, ?_, fun γ hγ τ hτ => ?_⟩ τ hτ)
    · exact UpperHalfPlane.mdifferentiable_iff.1 (neg_mem hA).1
    · exact (neg_mem hA).2.polyGrowth
    · have h1 : defect (-A) (⟨γ, hγ⟩ : Γ) = defect F (⟨γ, hγ⟩ : Γ) := by
        have h2 := hA' ⟨γ, hγ⟩
        rw [smul_add] at h2
        have h3 : op (⟨γ, hγ⟩ : Γ) • F - F = A - op (⟨γ, hγ⟩ : Γ) • A :=
          sub_eq_sub_iff_add_eq_add.2 (h2.trans (add_comm _ _))
        rw [defect, defect, h3, smul_neg]
        abel
      have h3 := (hdef ⟨γ, hγ⟩ ⟨τ, hτ⟩).symm
      rw [← h1] at h3
      refine h3.trans ?_
      change (op (⟨γ, hγ⟩ : Γ) • (-A) : HFun h) ⟨τ, hτ⟩ - (-A : HFun h) ⟨τ, hτ⟩ = _
      rw [smul_eq_slash]
      exact congrArg (fun z => slash k ν (ContextShadow.ext (-A : HFun h)) γ τ - z)
        (ext_apply (-A : HFun h) hτ).symm
  have hclass : defClass hadm ≠ 0 := fun h0 => by
    obtain ⟨A, hA⟩ := (nonempty_Comp_iff hadm).2 h0
    exact hno ⟨A, mem_Comp_iff.1 hA⟩
  have hnot : eichlerFun h g ∉ holMod h := fun h0 => hno ⟨_, h0, hinv⟩
  refine ⟨hadm, hadm', hclass, hno, fun h0 => hnot (h0 ▸ zero_mem _), ?_,
    (nonempty_Comp_iff hadm').1 ⟨_, hcomp⟩, hcomp⟩
  rw [Submodule.disjoint_def]
  intro x hx hy
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  by_contra h0
  have ht : t ≠ 0 := fun ht => h0 (by rw [ht, zero_smul])
  exact hnot ((Submodule.smul_mem_iff _ ht).1 hx)

end MockEnding
