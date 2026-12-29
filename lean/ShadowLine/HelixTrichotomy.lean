/-
"The Shadow Line", Lemma 2.1: the global behaviour of a holomorphic helix of proper order 3 in
`ℂH²(-4)` is read off the roots of the characteristic cubic.

If the roots are real and distinct, the helix is bounded; if two roots are non-real, it is unbounded
with two ideal endpoints; if a root is repeated, it is unbounded with exactly one ideal endpoint
(`helix_trichotomy`). The three kinds of behaviour exclude each other, so the statement also holds
in the other direction (`helix_iff`), and with the discriminant instead of the roots
(`helix_disc`).

The proof uses the explicit solution of the linear system instead of the exponential function of the
matrix `A`. In the first two cases the solution is `∑ c_j e^{μ_j s} v_j` with the eigenvalues
`μ_j = iλ_j` and eigenvectors `v_j`, in the last case it is a polynomial times `e^{μs}` plus an
exponential. The growing terms give the ideal endpoints. One has to check that the coefficients of
these terms are not zero.
-/
import ShadowLine.HelixRoots
import ShadowLine.HelixSolution
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ShadowLine

open Complex ComplexConjugate Filter Topology

/-! ### Exponentials -/

/-- `e^{μs}` for a real `s`. -/
noncomputable def ex (μ : ℂ) (s : ℝ) : ℂ := exp (μ * s)

lemma ex_zero (μ : ℂ) : ex μ 0 = 1 := by simp [ex]

lemma hasDerivAt_ex (μ : ℂ) (s : ℝ) : HasDerivAt (ex μ) (μ * ex μ s) s := by
  have h := ((hasDerivAt_id (s : ℂ)).const_mul μ).cexp.comp_ofReal
  refine h.congr_deriv ?_
  simp [ex, mul_comm]

lemma norm_ex (μ : ℂ) (s : ℝ) : ‖ex μ s‖ = Real.exp (μ.re * s) := by
  rw [ex, norm_exp, re_mul_ofReal]

lemma ex_mul (μ ν : ℂ) (s : ℝ) : ex (-μ) s * ex ν s = ex (ν - μ) s := by
  rw [ex, ex, ex, ← exp_add]; ring_nf

lemma tendsto_ex_atTop {μ : ℂ} (h : μ.re < 0) : Tendsto (ex μ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_ex]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)

lemma tendsto_ex_atBot {μ : ℂ} (h : 0 < μ.re) : Tendsto (ex μ) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_ex]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot h)

/-! ### General facts on curves in the model -/

/-- A curve whose lift is bounded in `ℂ³` is bounded. -/
lemma isBoundedCurve_of_norm_le {y : ℝ → Fin 3 → ℂ} (hy : ∀ s, form (y s) (y s) = -1) {M : ℝ}
    (hM : ∀ s i, ‖y s i‖ ≤ M) : IsBoundedCurve y := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  refine ⟨Real.arcosh (3 * M ^ 2), fun s t => ?_⟩
  have h1 : ‖form (y s) (y t)‖ ≤ 3 * M ^ 2 := by
    have h2 : ∀ i, ‖conj (y s i) * y t i‖ ≤ M ^ 2 := fun i => by
      rw [norm_mul, RCLike.norm_conj, sq]
      exact mul_le_mul (hM s i) (hM t i) (norm_nonneg _) hM0
    rw [form, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have := norm_add_le (conj (y s (Fin.succ 0)) * y t (Fin.succ 0))
      (conj (y s (Fin.succ 1)) * y t (Fin.succ 1))
    linarith [h2 0, h2 (Fin.succ 0), h2 (Fin.succ 1)]
  have h3 := one_le_norm_form (hy s) (hy t)
  exact (Real.arcosh_le_arcosh (by linarith) (by linarith)).2 h1

/-- If the lift converges after multiplication by factors that tend to zero, and the limit is not
zero, then the limit is an ideal endpoint. -/
lemma tendsToIdeal_of {y : ℝ → Fin 3 → ℂ} (hy : ∀ s, form (y s) (y s) = -1) {l : Filter ℝ}
    [l.NeBot] {p : Fin 3 → ℂ} {c : ℝ → ℂ} (hc : Tendsto c l (𝓝 0))
    (hp : Tendsto (fun s => c s • y s) l (𝓝 p)) (h0 : p ≠ 0) : TendsToIdeal y l p := by
  refine ⟨h0, ?_, c, hp⟩
  have h1 : Tendsto (fun s => form (c s • y s) (c s • y s)) l (𝓝 (form p p)) :=
    ((show Continuous fun w : Fin 3 → ℂ => form w w by unfold form; fun_prop).tendsto p).comp hp
  have h2 : Tendsto (fun s => form (c s • y s) (c s • y s)) l (𝓝 0) := by
    have h3 : Tendsto (fun s => conj (c s) * (c s * -1)) l (𝓝 (conj 0 * (0 * -1))) :=
      ((continuous_conj.tendsto 0).comp hc).mul (hc.mul_const _)
    rw [zero_mul, mul_zero] at h3
    refine h3.congr fun s => ?_
    rw [form_smul_left, form_smul_right, hy]
  exact tendsto_nhds_unique h1 h2

/-! ### The eigenvectors -/

variable {κ₁ κ₂ : ℝ}

lemma coord_add (σ : ℝ) (f f₁ f₂ g g₁ g₂ : ℂ) : coord κ₁ κ₂ σ (f + g) (f₁ + g₁) (f₂ + g₂) =
    coord κ₁ κ₂ σ f f₁ f₂ + coord κ₁ κ₂ σ g g₁ g₂ := by
  funext i
  fin_cases i <;> simp [coord]
  ring

lemma coord_smul (σ : ℝ) (c f f₁ f₂ : ℂ) : coord κ₁ κ₂ σ (c * f) (c * f₁) (c * f₂) =
    c • coord κ₁ κ₂ σ f f₁ f₂ := by
  funext i
  fin_cases i <;> simp [coord]
  ring

/-- The eigenvector of the system for the eigenvalue `μ`. -/
noncomputable def eigvec (κ₁ κ₂ : ℝ) (μ : ℂ) : Fin 3 → ℂ := coord κ₁ κ₂ 1 1 μ (μ ^ 2)

lemma eigvec_zero (μ : ℂ) : eigvec κ₁ κ₂ μ 0 = 1 := rfl

lemma eigvec_one (μ : ℂ) : eigvec κ₁ κ₂ μ 1 = μ := rfl

lemma smul_eigvec_ne {c μ : ℂ} (hc : c ≠ 0) : c • eigvec κ₁ κ₂ μ ≠ 0 := fun h => hc (by
  have := congrFun h 0
  simpa [eigvec_zero] using this)

/-- The eigenvalue equation for `μ = iλ`. -/
lemma eigen_eq {x : ℂ} (h : helixCubic κ₁ κ₂ x = 0) : (I * x) ^ 3 =
    I * bigK κ₁ κ₂ * (I * x) ^ 2 + I * x - I * (κ₂ ^ 2 / bigK κ₁ κ₂) := by
  rw [helixCubic] at h
  linear_combination (-I) * h + (I * x ^ 3 - I * bigK κ₁ κ₂ * x ^ 2) * I_sq

lemma comb_congr {a b c a' b' c' : ℂ} {u v w : Fin 3 → ℂ} (h1 : a = a') (h2 : b = b')
    (h3 : c = c') : a • u + b • v + c • w = a' • u + b' • v + c' • w := by rw [h1, h2, h3]

/-! ### Different roots -/

section Distinct

variable {a b c : ℂ}

/-- The solution of the scalar equation for three different roots. -/
lemma isPhi_distinct (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) * (x - b) * (x - c)) :
    let A := (b * c - 1) / ((a - b) * (a - c))
    let B := (a * c - 1) / ((b - a) * (b - c))
    let C := (a * b - 1) / ((c - a) * (c - b))
    IsPhi κ₁ κ₂ (fun s => A * ex (I * a) s + B * ex (I * b) s + C * ex (I * c) s)
      (fun s => A * (I * a * ex (I * a) s) + B * (I * b * ex (I * b) s) +
        C * (I * c * ex (I * c) s))
      (fun s => A * (I * a * (I * a * ex (I * a) s)) + B * (I * b * (I * b * ex (I * b) s)) +
        C * (I * c * (I * c * ex (I * c) s))) := by
  intro A B C
  have ha := eigen_eq (κ₁ := κ₁) (κ₂ := κ₂) (x := a) (by rw [h]; ring)
  have hb := eigen_eq (κ₁ := κ₁) (κ₂ := κ₂) (x := b) (by rw [h]; ring)
  have hc := eigen_eq (κ₁ := κ₁) (κ₂ := κ₂) (x := c) (by rw [h]; ring)
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hac
  have h3 := sub_ne_zero.2 hbc
  have h1' := sub_ne_zero.2 hab.symm
  have h2' := sub_ne_zero.2 hac.symm
  have h3' := sub_ne_zero.2 hbc.symm
  have da := hasDerivAt_ex (I * a)
  have db := hasDerivAt_ex (I * b)
  have dc := hasDerivAt_ex (I * c)
  have e1 : (b - a) = -(a - b) := by ring
  have e2 : (c - a) = -(a - c) := by ring
  have e3 : (c - b) = -(b - c) := by ring
  have s0 : A + B + C = 1 := by
    simp only [A, B, C, e1, e2, e3]; field_simp; ring
  have s1 : A * a + B * b + C * c = 0 := by
    simp only [A, B, C, e1, e2, e3]; field_simp; ring
  have s2 : A * a ^ 2 + B * b ^ 2 + C * c ^ 2 = -1 := by
    simp only [A, B, C, e1, e2, e3]; field_simp; ring
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, ?_, ?_, ?_⟩
  · exact (((da s).const_mul A).add ((db s).const_mul B)).add ((dc s).const_mul C)
  · exact ((((da s).const_mul (I * a)).const_mul A).add
      (((db s).const_mul (I * b)).const_mul B)).add (((dc s).const_mul (I * c)).const_mul C)
  · refine (((((da s).const_mul (I * a)).const_mul (I * a)).const_mul A).add
      ((((db s).const_mul (I * b)).const_mul (I * b)).const_mul B)).add
        ((((dc s).const_mul (I * c)).const_mul (I * c)).const_mul C) |>.congr_deriv ?_
    linear_combination A * ex (I * a) s * ha + B * ex (I * b) s * hb + C * ex (I * c) s * hc
  · simp only [ex_zero, mul_one]; exact s0
  · simp only [ex_zero, mul_one]; linear_combination I * s1
  · simp only [ex_zero, mul_one]; linear_combination I ^ 2 * s2 - I_sq

lemma sol_distinct (A B C : ℂ) (s : ℝ) :
    sol κ₁ κ₂ (fun s => A * ex (I * a) s + B * ex (I * b) s + C * ex (I * c) s)
      (fun s => A * (I * a * ex (I * a) s) + B * (I * b * ex (I * b) s) +
        C * (I * c * ex (I * c) s))
      (fun s => A * (I * a * (I * a * ex (I * a) s)) + B * (I * b * (I * b * ex (I * b) s)) +
        C * (I * c * (I * c * ex (I * c) s))) s =
      (A * ex (I * a) s) • eigvec κ₁ κ₂ (I * a) + (B * ex (I * b) s) • eigvec κ₁ κ₂ (I * b) +
        (C * ex (I * c) s) • eigvec κ₁ κ₂ (I * c) := by
  rw [eigvec, eigvec, eigvec, ← coord_smul, ← coord_smul, ← coord_smul, ← coord_add, ← coord_add,
    sol]
  congr 1 <;> ring

/-- The explicit solution of the linear system for three different roots. -/
lemma exists_distinct (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) * (x - b) * (x - c)) :
    ∃ φ φ₁ φ₂, IsPhi κ₁ κ₂ φ φ₁ φ₂ ∧ ∀ s, sol κ₁ κ₂ φ φ₁ φ₂ s =
      ((b * c - 1) / ((a - b) * (a - c)) * ex (I * a) s) • eigvec κ₁ κ₂ (I * a) +
        ((a * c - 1) / ((b - a) * (b - c)) * ex (I * b) s) • eigvec κ₁ κ₂ (I * b) +
        ((a * b - 1) / ((c - a) * (c - b)) * ex (I * c) s) • eigvec κ₁ κ₂ (I * c) :=
  ⟨_, _, _, isPhi_distinct hab hac hbc h, fun s => sol_distinct _ _ _ s⟩

end Distinct

/-! ### A repeated root -/

section Repeated

variable {a b : ℂ}

/-- The solution for a double root `a` and a simple root `b`. The vector `v'` is the derivative of
the eigenvector with respect to the eigenvalue. -/
lemma exists_double (hab : a ≠ b)
    (h : ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) ^ 2 * (x - b)) :
    ∃ φ φ₁ φ₂, IsPhi κ₁ κ₂ φ φ₁ φ₂ ∧ ∃ (A C : ℂ) (v' : Fin 3 → ℂ), ∀ s : ℝ,
      sol κ₁ κ₂ φ φ₁ φ₂ s =
        ((A + (1 - a * b) / (I * (a - b)) * s) * ex (I * a) s) • eigvec κ₁ κ₂ (I * a) +
          (C * ex (I * b) s) • eigvec κ₁ κ₂ (I * b) + ex (I * a) s • v' := by
  have h1 := sub_ne_zero.2 hab
  set B : ℂ := (1 - a * b) / (I * (a - b)) with hB
  set C : ℂ := (a ^ 2 - 1) / (a - b) ^ 2 with hC
  set A : ℂ := 1 - C with hA
  have hI := I_ne_zero
  have ha := eigen_eq (κ₁ := κ₁) (κ₂ := κ₂) (x := a) (by rw [h]; ring)
  have hb := eigen_eq (κ₁ := κ₁) (κ₂ := κ₂) (x := b) (by rw [h]; ring)
  -- the derivative of the eigenvalue equation at the double root
  have ha' : 3 * (I * a) ^ 2 = 2 * (I * bigK κ₁ κ₂) * (I * a) + 1 := by
    obtain ⟨e1, e2, -⟩ := vieta (a := a) (b := a) (c := b) fun x => by rw [h]; ring
    linear_combination (3 * a ^ 2 - 2 * bigK κ₁ κ₂ * a) * I_sq - 2 * a * e1 + e2
  have da := hasDerivAt_ex (I * a)
  have db := hasDerivAt_ex (I * b)
  have dl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => A + B * (s : ℂ)) B s := fun s => by
    simpa using (((hasDerivAt_id (s : ℂ)).const_mul B).const_add A).comp_ofReal
  have s1 : A * (I * a) + B + C * (I * b) = 0 := by
    have : A * (I * a) + B + C * (I * b) =
        (I ^ 2 * (a * (a - b) - (a ^ 2 - 1)) + (1 - a * b)) / (I * (a - b)) := by
      rw [hA, hC, hB]; field_simp; ring
    rw [this, I_sq, show -1 * (a * (a - b) - (a ^ 2 - 1)) + (1 - a * b) = 0 by ring, zero_div]
  have s2 : A * (I * a) ^ 2 + 2 * B * (I * a) + C * (I * b) ^ 2 = 1 := by
    have e1 : B * (I * a) = a * (1 - a * b) / (a - b) := by rw [hB]; field_simp
    have e2 : A * a ^ 2 + C * b ^ 2 = 2 * (a * (1 - a * b) / (a - b)) - 1 := by
      rw [hA, hC]; field_simp; ring
    linear_combination 2 * e1 - e2 + (A * a ^ 2 + C * b ^ 2) * I_sq
  refine ⟨fun s => (A + B * s) * ex (I * a) s + C * ex (I * b) s,
    fun s => (B + (A + B * s) * (I * a)) * ex (I * a) s + C * (I * b * ex (I * b) s),
    fun s => (2 * B * (I * a) + (A + B * s) * (I * a) ^ 2) * ex (I * a) s +
      C * (I * b * (I * b * ex (I * b) s)), ⟨fun s => ?_, fun s => ?_, fun s => ?_, ?_, ?_, ?_⟩,
    A, C, coord κ₁ κ₂ 1 0 B (2 * B * (I * a)), fun s => ?_⟩
  · refine (((dl s).mul (da s)).add ((db s).const_mul C)).congr_deriv ?_
    ring
  · refine ((((dl s).mul_const (I * a)).const_add B |>.mul (da s)).add
      (((db s).const_mul (I * b)).const_mul C)).congr_deriv ?_
    ring
  · refine ((((dl s).mul_const ((I * a) ^ 2)).const_add (2 * B * (I * a)) |>.mul (da s)).add
      ((((db s).const_mul (I * b)).const_mul (I * b)).const_mul C)).congr_deriv ?_
    linear_combination (A + B * s) * ex (I * a) s * ha + B * ex (I * a) s * ha' +
      C * ex (I * b) s * hb
  · simp only [ex_zero, ofReal_zero, mul_zero, add_zero, mul_one]; rw [hA]; ring
  · simp only [ex_zero, ofReal_zero, mul_zero, add_zero, mul_one]; linear_combination s1
  · simp only [ex_zero, ofReal_zero, mul_zero, add_zero, mul_one]; linear_combination s2
  · rw [eigvec, eigvec, ← coord_smul, ← coord_smul, ← coord_smul, ← coord_add, ← coord_add, sol]
    congr 1 <;> ring

/-- The solution for a triple root. -/
lemma exists_triple (h : ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) ^ 3) :
    ∃ φ φ₁ φ₂, IsPhi κ₁ κ₂ φ φ₁ φ₂ ∧ ∃ v' v'' : Fin 3 → ℂ, ∀ s : ℝ,
      sol κ₁ κ₂ φ φ₁ φ₂ s = ((1 - I * a * s + s ^ 2 / 3) * ex (I * a) s) • eigvec κ₁ κ₂ (I * a) +
        (s * ex (I * a) s) • v' + ex (I * a) s • v'' := by
  obtain ⟨e1, e2, e3⟩ := vieta (a := a) (b := a) (c := a) fun x => by rw [h]; ring
  have ha := eigen_eq (κ₁ := κ₁) (κ₂ := κ₂) (x := a) (by rw [h]; ring)
  have ha2 : a ^ 2 = 1 / 3 := by linear_combination (1 / 3) * e2
  have ha' : 3 * (I * a) ^ 2 = 2 * (I * bigK κ₁ κ₂) * (I * a) + 1 := by
    linear_combination (3 * a ^ 2 - 2 * bigK κ₁ κ₂ * a) * I_sq - 2 * a * e1 + e2
  have ha'' : 3 * (I * a) = I * bigK κ₁ κ₂ := by linear_combination I * e1
  have hm : (I * a) ^ 2 = -(1 / 3) := by linear_combination a ^ 2 * I_sq - ha2
  set m : ℂ := I * a with hmdef
  have da := hasDerivAt_ex m
  have hid : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := fun s =>
    (hasDerivAt_id (s : ℂ)).comp_ofReal
  have dp : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 1 - m * (s : ℂ) + (s : ℂ) ^ 2 / 3)
      (-m + 2 * s / 3) s := fun s => by
    refine ((((hid s).const_mul m).const_sub 1).add (((hid s).pow 2).div_const 3)).congr_deriv ?_
    simp
  have dq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -m + 2 * (s : ℂ) / 3) (2 / 3) s := fun s => by
    refine ((((hid s).const_mul 2).div_const 3).const_add (-m)).congr_deriv ?_
    ring
  refine ⟨fun s => (1 - m * s + s ^ 2 / 3) * ex m s,
    fun s => (-m + 2 * s / 3 + (1 - m * s + s ^ 2 / 3) * m) * ex m s,
    fun s => (2 / 3 + 2 * (-m + 2 * s / 3) * m + (1 - m * s + s ^ 2 / 3) * m ^ 2) * ex m s,
    ⟨fun s => ?_, fun s => ?_, fun s => ?_, ?_, ?_, ?_⟩,
    coord κ₁ κ₂ 1 0 (2 / 3) (4 / 3 * m), coord κ₁ κ₂ 1 0 (-m) (2 / 3 - 2 * m ^ 2), fun s => ?_⟩
  · refine ((dp s).mul (da s)).congr_deriv ?_
    ring
  · refine (((dq s).fun_add ((dp s).mul_const m)).mul (da s)).congr_deriv ?_
    ring
  · refine ((((((dq s).const_mul 2).mul_const m).const_add (2 / 3)).fun_add
      ((dp s).mul_const (m ^ 2))).mul (da s)).congr_deriv ?_
    linear_combination (1 - m * s + s ^ 2 / 3) * ex m s * ha + (-m + 2 * s / 3) * ex m s * ha' +
      2 / 3 * ex m s * ha''
  · simp [ex_zero]
  · simp [ex_zero]
  · simp only [ex_zero, ofReal_zero]; linear_combination -hm
  · rw [eigvec, ← coord_smul, ← coord_smul, ← coord_smul, ← coord_add, ← coord_add, sol]
    congr 1 <;> ring

end Repeated

/-! ### The three cases -/

section Cases

variable {γ : ℝ → Fin 3 → ℂ} {V : Fin 3 → ℝ → Fin 3 → ℂ}

/-- The explicit solution has the form of a lift. -/
lemma sol_point {φ φ₁ φ₂ : ℝ → ℂ} (H : IsHolomorphicHelix κ₁ κ₂ γ V)
    {τ : ℂ ≃+* ℂ} {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ} (hΦ : FormMap τ Φ)
    (h : ∀ s, γ s = Φ (sol κ₁ κ₂ φ φ₁ φ₂ s)) (s : ℝ) :
    form (sol κ₁ κ₂ φ φ₁ φ₂ s) (sol κ₁ κ₂ φ φ₁ φ₂ s) = -1 := by
  have h1 := H.point s
  rw [h, hΦ.map_form] at h1
  refine τ.injective ?_
  rw [h1, map_neg, map_one]

/-- **Lemma 2.1**, first case: if the roots are real and distinct, the helix is bounded. -/
theorem helix_bounded (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂)
    (hr : RealDistinct κ₁ κ₂) : IsBoundedCurve γ := by
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := hr
  obtain ⟨φ, φ₁, φ₂, hφ, hsol⟩ := exists_distinct (by exact_mod_cast hab)
    (by exact_mod_cast hac) (by exact_mod_cast hbc) h
  obtain ⟨τ, Φ, hΦ, hγ⟩ := helix_eq H h1 h2 hφ
  have hy := sol_point H hΦ hγ
  rw [funext hγ]
  refine hΦ.isBounded ?_
  have hb : ∀ (A : ℂ) (x : ℝ) (v : Fin 3 → ℂ) (s : ℝ) (i : Fin 3),
      ‖((A * ex (I * x) s) • v) i‖ ≤ ‖A‖ * ‖v‖ := fun A x v s i => by
    have h3 : ‖ex (I * x) s‖ = 1 := by rw [norm_ex]; simp
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, h3, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
  have hM : ∃ M, ∀ s i, ‖sol κ₁ κ₂ φ φ₁ φ₂ s i‖ ≤ M := ⟨_, fun s i => by
    rw [hsol]
    exact norm_add₃_le.trans (add_le_add_three (hb _ _ _ _ _) (hb _ _ _ _ _) (hb _ _ _ _ _))⟩
  obtain ⟨M, hM⟩ := hM
  exact isBoundedCurve_of_norm_le hy hM

/-- **Lemma 2.1**, second case: if two roots are non-real, the helix has two ideal endpoints. -/
theorem helix_two_ends (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂)
    (hr : NonRealPair κ₁ κ₂) : HasTwoIdealEnds γ := by
  -- a root in the lower half plane
  obtain ⟨z, hz, hz0⟩ : ∃ z : ℂ, z.im < 0 ∧ helixCubic κ₁ κ₂ z = 0 := by
    obtain ⟨z, hz, hz0⟩ := hr
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨z, h, hz0⟩
    · exact ⟨conj z, by rw [conj_im]; linarith, by rw [cubic_conj, hz0, map_zero]⟩
  have hne : z ≠ conj z := fun h0 => hz.ne (by
    have := congrArg im h0
    rw [conj_im] at this; linarith)
  have h := factor_of_two_roots hne hz0 (by rw [cubic_conj, hz0, map_zero])
  set r : ℝ := bigK κ₁ κ₂ - 2 * z.re with hrdef
  have hrC : (bigK κ₁ κ₂ : ℂ) - z - conj z = r := by
    have h3 := add_conj z
    rw [hrdef]; push_cast at h3 ⊢; linear_combination -h3
  rw [hrC] at h
  have hzr : z ≠ r := fun h0 => hz.ne (by rw [h0, ofReal_im])
  have hzr' : conj z ≠ r := fun h0 => hz.ne (by
    have := congrArg im h0
    rw [conj_im, ofReal_im] at this; linarith)
  obtain ⟨φ, φ₁, φ₂, hφ, hsol⟩ := exists_distinct hne hzr hzr' h
  obtain ⟨τ, Φ, hΦ, hγ⟩ := helix_eq H h1 h2 hφ
  have hy := sol_point H hΦ hγ
  rw [funext hγ]
  refine hΦ.hasTwoIdealEnds ?_
  have key : ∀ w : ℂ, w.im ≠ 0 → w * r - 1 ≠ 0 := fun w hw h0 => by
    have h3 := congrArg im h0
    have h4 := congrArg re h0
    simp only [sub_im, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, one_im, sub_zero,
      zero_im, sub_re, mul_re, one_re, zero_re] at h3 h4
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact hw h5
    · rw [h5] at h4; norm_num at h4
  set A := (conj z * r - 1) / ((z - conj z) * (z - r)) with hA
  set B := (z * r - 1) / ((conj z - z) * (conj z - r)) with hB
  set C := (z * conj z - 1) / ((r - z) * (r - conj z)) with hC
  have hA0 : A ≠ 0 := div_ne_zero (key _ (by rw [conj_im]; exact neg_ne_zero.2 hz.ne))
    (mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 hzr))
  have hB0 : B ≠ 0 := div_ne_zero (key _ hz.ne)
    (mul_ne_zero (sub_ne_zero.2 hne.symm) (sub_ne_zero.2 hzr'))
  refine ⟨A • eigvec κ₁ κ₂ (I * z), B • eigvec κ₁ κ₂ (I * conj z), ?_, ?_, fun c hc => ?_⟩
  · refine tendsToIdeal_of hy (c := ex (-(I * z))) (tendsto_ex_atTop (by simpa using hz)) ?_
      (smul_eigvec_ne hA0)
    have t1 : Tendsto (fun s => A • eigvec κ₁ κ₂ (I * z) +
        (B * ex (I * conj z - I * z) s) • eigvec κ₁ κ₂ (I * conj z) +
        (C * ex (I * r - I * z) s) • eigvec κ₁ κ₂ (I * r)) atTop (𝓝 (A • eigvec κ₁ κ₂ (I * z) +
          (B * 0) • eigvec κ₁ κ₂ (I * conj z) + (C * 0) • eigvec κ₁ κ₂ (I * r))) := by
      refine (tendsto_const_nhds.add (((tendsto_ex_atTop ?_).const_mul B).smul_const _)).add
        (((tendsto_ex_atTop ?_).const_mul C).smul_const _)
      · simp; linarith
      · simpa using hz
    rw [mul_zero, mul_zero, zero_smul, zero_smul, add_zero, add_zero] at t1
    refine t1.congr fun s => ?_
    rw [hsol, ← ex_mul, ← ex_mul]
    have h3 : ex (-(I * z)) s * ex (I * z) s = 1 := by rw [ex_mul, sub_self]; simp [ex]
    simp only [smul_add, smul_smul]
    exact comb_congr (by linear_combination -A * h3) (by ring) (by ring)
  · refine tendsToIdeal_of hy (c := ex (-(I * conj z))) (tendsto_ex_atBot (by simpa using hz)) ?_
      (smul_eigvec_ne hB0)
    have t1 : Tendsto (fun s => (A * ex (I * z - I * conj z) s) • eigvec κ₁ κ₂ (I * z) +
        B • eigvec κ₁ κ₂ (I * conj z) +
        (C * ex (I * r - I * conj z) s) • eigvec κ₁ κ₂ (I * r)) atBot
        (𝓝 ((A * 0) • eigvec κ₁ κ₂ (I * z) + B • eigvec κ₁ κ₂ (I * conj z) +
          (C * 0) • eigvec κ₁ κ₂ (I * r))) := by
      refine ((((tendsto_ex_atBot ?_).const_mul A).smul_const _).add tendsto_const_nhds).add
        (((tendsto_ex_atBot ?_).const_mul C).smul_const _)
      · simp; linarith
      · simpa using hz
    rw [mul_zero, mul_zero, zero_smul, zero_smul, add_zero, zero_add] at t1
    refine t1.congr fun s => ?_
    rw [hsol, ← ex_mul, ← ex_mul]
    have h3 : ex (-(I * conj z)) s * ex (I * conj z) s = 1 := by rw [ex_mul, sub_self]; simp [ex]
    simp only [smul_add, smul_smul]
    exact comb_congr (by ring) (by linear_combination -B * h3) (by ring)
  · have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, eigvec_zero, eigvec_one, mul_one] at e0 e1
    have e2 : B * I * (conj z - z) = 0 := by rw [e0] at e1 ⊢; linear_combination e1
    exact mul_ne_zero (mul_ne_zero hB0 I_ne_zero) (sub_ne_zero.2 hne.symm) e2

/-- Two linear terms: `s⁻¹` times a bounded function tends to zero. -/
lemma tendsto_inv_mul {l : Filter ℝ} (hl : Tendsto (fun s : ℝ => |s|) l atTop) {f : ℝ → ℂ}
    {M : ℝ} (hf : ∀ s, ‖f s‖ ≤ M) : Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * f s) l (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => |s|⁻¹ * M) l (𝓝 (0 * M)) :=
    (tendsto_inv_atTop_zero.comp hl).mul_const M
  rw [zero_mul] at h1
  refine squeeze_zero_norm (fun s => ?_) h1
  rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf s) (by positivity)

/-- The roots are real if a root is repeated. -/
lemma im_eq_zero_of_repeated (hr : RepeatedRoot κ₁ κ₂) {x : ℂ} (hx : helixCubic κ₁ κ₂ x = 0) :
    x.im = 0 := by
  by_contra h
  exact (disc_neg ⟨x, h, hx⟩).ne (disc_zero hr)

/-- **Lemma 2.1**, third case: if a root is repeated, the helix has exactly one ideal endpoint. -/
theorem helix_one_end (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂)
    (hr : RepeatedRoot κ₁ κ₂) : HasOneIdealEnd γ := by
  -- it is enough to find one limit for all filters on which `|s|` tends to infinity
  suffices h : ∃ φ φ₁ φ₂, IsPhi κ₁ κ₂ φ φ₁ φ₂ ∧ ∃ p ≠ 0, ∃ c : ℝ → ℂ, ∀ l : Filter ℝ,
      Tendsto (fun s : ℝ => |s|) l atTop → Tendsto c l (𝓝 0) ∧
        Tendsto (fun s => c s • sol κ₁ κ₂ φ φ₁ φ₂ s) l (𝓝 p) by
    obtain ⟨φ, φ₁, φ₂, hφ, p, hp, c, hc⟩ := h
    obtain ⟨τ, Φ, hΦ, hγ⟩ := helix_eq H h1 h2 hφ
    have hy := sol_point H hΦ hγ
    rw [funext hγ]
    obtain ⟨a1, a2⟩ := hc atTop tendsto_abs_atTop_atTop
    obtain ⟨b1, b2⟩ := hc atBot tendsto_abs_atBot_atTop
    exact hΦ.hasOneIdealEnd ⟨p, tendsToIdeal_of hy a1 a2 hp, tendsToIdeal_of hy b1 b2 hp⟩
  obtain ⟨a, b, h⟩ := id hr
  have ha0 : a.im = 0 := im_eq_zero_of_repeated hr (by rw [h]; ring)
  have hb0 : b.im = 0 := im_eq_zero_of_repeated hr (by rw [h]; ring)
  have hre : ∀ {x y : ℂ}, x.im = 0 → y.im = 0 → (I * x - I * y).re = 0 := fun hx hy => by
    simp [hx, hy]
  have hn : ∀ {x : ℂ}, x.re = 0 → ∀ s, ‖ex x s‖ = 1 := fun hx s => by
    rw [norm_ex, hx, zero_mul, Real.exp_zero]
  have hna := hn (x := -(I * a)) (by simp [ha0])
  have hself : ∀ s, ex (-(I * a)) s * ex (I * a) s = 1 := fun s => by
    rw [ex_mul, sub_self]; simp [ex]
  by_cases hab : a = b
  · -- a triple root
    subst hab
    obtain ⟨φ, φ₁, φ₂, hφ, v', v'', hsol⟩ := exists_triple (κ₁ := κ₁) (κ₂ := κ₂) (a := a)
      fun x => by rw [h]; ring
    refine ⟨φ, φ₁, φ₂, hφ, (1 / 3 : ℂ) • eigvec κ₁ κ₂ (I * a), smul_eigvec_ne (by norm_num),
      fun s => (s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * ex (-(I * a)) s), fun l hl => ?_⟩
    have t1 : Tendsto (fun s : ℝ => (s : ℂ)⁻¹) l (𝓝 0) := by
      simpa using tendsto_inv_mul hl (f := fun _ => 1) (M := 1) (by simp)
    have t2 := tendsto_inv_mul hl (fun s => (hna s).le)
    refine ⟨by simpa using t1.mul t2, ?_⟩
    have t3 : Tendsto (fun s : ℝ => ((s : ℂ)⁻¹ * (s : ℂ)⁻¹ - I * a * (s : ℂ)⁻¹ + 1 / 3) •
        eigvec κ₁ κ₂ (I * a) + (s : ℂ)⁻¹ • v' + ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) • v'') l
        (𝓝 ((0 * 0 - I * a * 0 + 1 / 3 : ℂ) • eigvec κ₁ κ₂ (I * a) + (0 : ℂ) • v' +
          (0 * 0 : ℂ) • v'')) :=
      ((((t1.mul t1).sub (t1.const_mul _)).add_const _).smul_const _).add (t1.smul_const _)
        |>.add ((t1.mul t1).smul_const _)
    simp only [mul_zero, sub_zero, zero_add, zero_smul, add_zero] at t3
    refine t3.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast abs_pos.1 hs
    rw [hsol]
    simp only [smul_add, smul_smul]
    refine comb_congr ?_ ?_ ?_
    · field_simp
      linear_combination (-(3 - 3 * I * a * s + s ^ 2)) * hself s
    · field_simp
      linear_combination -hself s
    · field_simp
      linear_combination -hself s
  · -- a double root
    obtain ⟨φ, φ₁, φ₂, hφ, A, C, v', hsol⟩ := exists_double (κ₁ := κ₁) (κ₂ := κ₂) hab h
    set B : ℂ := (1 - a * b) / (I * (a - b)) with hB
    have hB0 : B ≠ 0 := by
      refine div_ne_zero (fun h0 => ?_) (mul_ne_zero I_ne_zero (sub_ne_zero.2 hab))
      obtain ⟨-, e2, -⟩ := vieta (a := a) (b := a) (c := b) fun x => by rw [h]; ring
      have e3 : a ^ 2 = -1 := by linear_combination e2 + 2 * h0
      have e4 := congrArg re e3
      rw [sq, mul_re, ha0, mul_zero, sub_zero, neg_re, one_re] at e4
      nlinarith
    refine ⟨φ, φ₁, φ₂, hφ, B • eigvec κ₁ κ₂ (I * a), smul_eigvec_ne hB0,
      fun s => (s : ℂ)⁻¹ * ex (-(I * a)) s, fun l hl => ?_⟩
    have t1 : Tendsto (fun s : ℝ => (s : ℂ)⁻¹) l (𝓝 0) := by
      simpa using tendsto_inv_mul hl (f := fun _ => 1) (M := 1) (by simp)
    refine ⟨tendsto_inv_mul hl (fun s => (hna s).le), ?_⟩
    have t2 := tendsto_inv_mul hl (fun s => (hn (hre hb0 ha0) s).le)
    have t3 : Tendsto (fun s : ℝ => (A * (s : ℂ)⁻¹ + B) • eigvec κ₁ κ₂ (I * a) +
        (C * ((s : ℂ)⁻¹ * ex (I * b - I * a) s)) • eigvec κ₁ κ₂ (I * b) + (s : ℂ)⁻¹ • v') l
        (𝓝 ((A * 0 + B) • eigvec κ₁ κ₂ (I * a) + (C * 0) • eigvec κ₁ κ₂ (I * b) +
          (0 : ℂ) • v')) :=
      ((((t1.const_mul _).add_const _).smul_const _).add ((t2.const_mul _).smul_const _)).add
        (t1.smul_const _)
    simp only [mul_zero, zero_add, zero_smul, add_zero] at t3
    refine t3.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast abs_pos.1 hs
    rw [hsol, ← ex_mul]
    simp only [smul_add, smul_smul]
    refine comb_congr ?_ ?_ ?_
    · field_simp
      linear_combination (-(A + B * s)) * hself s
    · ring
    · linear_combination (-(s : ℂ)⁻¹) * hself s

/-- **Lemma 2.1** (Adachi and Maeda): the global behaviour of a holomorphic helix of proper order 3
in `ℂH²(-4)`. If the roots of the cubic are real and distinct, the helix is bounded; if two roots
are non-real, it is unbounded with two ideal endpoints; if a root is repeated, it is unbounded with
exactly one. One of the three cases always holds. -/
theorem helix_trichotomy (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    (RealDistinct κ₁ κ₂ → IsBoundedCurve γ) ∧
      (NonRealPair κ₁ κ₂ → ¬ IsBoundedCurve γ ∧ HasTwoIdealEnds γ) ∧
      (RepeatedRoot κ₁ κ₂ → ¬ IsBoundedCurve γ ∧ HasOneIdealEnd γ) ∧
      (RealDistinct κ₁ κ₂ ∨ NonRealPair κ₁ κ₂ ∨ RepeatedRoot κ₁ κ₂) := by
  refine ⟨helix_bounded H h1 h2, fun h => ?_, fun h => ?_, cubic_cases κ₁ κ₂⟩
  · have h3 := helix_two_ends H h1 h2 h
    exact ⟨fun h4 => ((ends_exclusive H.point).1 h4).1 h3, h3⟩
  · have h3 := helix_one_end H h1 h2 h
    exact ⟨fun h4 => ((ends_exclusive H.point).1 h4).2 h3, h3⟩

/-- **Lemma 2.1** in both directions: the behaviour of the helix determines the type of the
roots. -/
theorem helix_iff (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    (IsBoundedCurve γ ↔ RealDistinct κ₁ κ₂) ∧ (HasTwoIdealEnds γ ↔ NonRealPair κ₁ κ₂) ∧
      (HasOneIdealEnd γ ↔ RepeatedRoot κ₁ κ₂) := by
  obtain ⟨a1, a2, a3, a4⟩ := helix_trichotomy H h1 h2
  obtain ⟨b1, b2⟩ := ends_exclusive H.point
  refine ⟨⟨fun h => ?_, a1⟩, ⟨fun h => ?_, fun h => (a2 h).2⟩, ⟨fun h => ?_, fun h => (a3 h).2⟩⟩
  · rcases a4 with h3 | h3 | h3
    exacts [h3, absurd h (a2 h3).1, absurd h (a3 h3).1]
  · rcases a4 with h3 | h3 | h3
    exacts [absurd h (b1 (a1 h3)).1, h3, absurd (a3 h3).2 (b2 h)]
  · rcases a4 with h3 | h3 | h3
    exacts [absurd h (b1 (a1 h3)).2, absurd h (b2 (a2 h3).2), h3]

/-- **Lemma 2.1** with the discriminant of the cubic. -/
theorem helix_disc (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    (IsBoundedCurve γ ↔ 0 < disc κ₁ κ₂) ∧ (HasTwoIdealEnds γ ↔ disc κ₁ κ₂ < 0) ∧
      (HasOneIdealEnd γ ↔ disc κ₁ κ₂ = 0) := by
  rw [← disc_pos_iff, ← disc_neg_iff, ← disc_zero_iff]
  exact helix_iff H h1 h2

end Cases

end ShadowLine
