/-
"Scoped Spectral Memory", Sections 3.1 and 6.1: the combined form of two projects of levels `N_A`
and `N_B` is "guaranteed to be modular only of level `lcm(N_A, N_B)`".

`CombinedLevel.lean` proves that the level `lcm(N_A, N_B)` is right. This file proves that no
smaller one is guaranteed, for modular forms: for all levels `A, B ≥ 1` there are two modular forms
of weight `12`, on `Γ₀(A)` and on `Γ₀(B)`, whose combined form is invariant under `Γ₀(N)` exactly if
`lcm(A, B)` divides `N` (`exists_exact_level`).

Idea. The form of level `A` is a multiple of `Δ(Aτ)`, with the discriminant `Δ`. If it is invariant
under `Γ₀(N)`, then with `p = gcd(A, N)` and `A = p r` the element `(1, 0; N, 1)` turns it into a
multiple of `Δ((pτ + q)/r)` with an integer `q`. Near the cusp the first function is of the size
`e^{-2πAy}` and the second one of the size `e^{-2πpy/r}`, so `r = 1` and `A` divides `N`
(`dvd_of_deltaForm`). For the combined form take multiples of `Δ(Aτ)` and `Δ(Bτ)`. For each `N` that
`A` does not divide at most one multiple of the second makes the sum invariant, so some multiple is
good for all `N`.
-/
import ScopedMemory.CombinedLevel
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.NormTrace

namespace ScopedMemory

open CongruenceSubgroup UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Pointwise

local notation "Δ" => ModularForm.discriminant

/-! ### Matrices -/

/-- The matrix `(a, b; 0, d)`. -/
noncomputable def tri (a b d : ℝ) (h : a * d ≠ 0) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![a, b; 0, d] (by simpa [Matrix.det_fin_two] using h)

lemma det_tri (a b d : ℝ) (h : a * d ≠ 0) : (tri a b d h).det.val = a * d := by
  simp [tri, Matrix.det_fin_two]

lemma im_tri_smul {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (h : a * d ≠ 0) (τ : ℍ) :
    (tri a b d h • τ).im = a / d * τ.im := by
  rw [im_smul_eq_div_normSq, det_tri, abs_of_pos (mul_pos ha hd)]
  simp [tri, denom, Complex.normSq]
  field_simp

lemma norm_slash_tri {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (h : a * d ≠ 0) (F : ℍ → ℂ) (τ : ℍ) :
    ‖(F ∣[(12 : ℤ)] tri a b d h) τ‖ = ‖F (tri a b d h • τ)‖ * (a * d) ^ 11 / d ^ 12 := by
  rw [ModularForm.slash_apply, det_tri, abs_of_pos (mul_pos ha hd)]
  have : denom (tri a b d h) τ = d := by simp [tri, denom]
  rw [this, norm_mul, norm_mul, norm_σ]
  simp [abs_of_pos ha, abs_of_pos hd]
  norm_cast

/-- The matrix `(a, b; c, d)` in `SL(2, ℤ)`. -/
def slMk (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of, h]⟩

lemma val_slMk (a b c d : ℤ) (h : a * d - b * c = 1) :
    ((SpecialLinearGroup.mapGL ℝ (slMk a b c d h) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(a : ℝ), b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma tri_mem {A : ℕ} (hA : ((A : ℝ) * 1) ≠ 0) :
    (Gamma0 A : Subgroup (GL (Fin 2) ℝ)) ≤ ConjAct.toConjAct (tri A 0 1 hA)⁻¹ • 𝒮ℒ := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  obtain ⟨c, hc⟩ : (A : ℤ) ∣ γ 1 0 := by
    have := Gamma0_mem.1 hγ
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  have hdet : γ 0 0 * γ 1 1 - (A * γ 0 1) * c = 1 := by
    have h1 := (Matrix.det_fin_two γ.1).symm.trans γ.2
    rw [hc] at h1
    linarith
  refine ⟨slMk _ _ _ _ hdet, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  have h2 : ((γ 1 0 : ℤ) : ℝ) = A * c := by exact_mod_cast hc
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_slMk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri, Matrix.mul_apply, Fin.sum_univ_two, h2, mul_comm]

/-! ### The form `Δ(Aτ)` -/

/-- The form `A^11 Δ(Aτ)` of weight `12` on `Γ₀(A)`, where `Δ` is the discriminant. -/
noncomputable def deltaForm (A : ℕ) (hA : A ≠ 0) : ModularForm (Gamma0 A) 12 :=
  (ModularForm.translate CuspForm.discriminant (tri A 0 1 (by simpa using hA))).restrict
    (tri_mem _)

lemma coe_deltaForm (A : ℕ) (hA : A ≠ 0) :
    (deltaForm A hA : ℍ → ℂ) = Δ ∣[(12 : ℤ)] tri A 0 1 (by simpa using hA) := rfl

lemma slash_eq_mapGL (F : ℍ → ℂ) (δ : SL(2, ℤ)) :
    F ∣[(12 : ℤ)] δ = F ∣[(12 : ℤ)] (SpecialLinearGroup.mapGL ℝ δ : GL (Fin 2) ℝ) := rfl

lemma slash_SL (δ : SL(2, ℤ)) :
    Δ ∣[(12 : ℤ)] (SpecialLinearGroup.mapGL ℝ δ : GL (Fin 2) ℝ) = Δ :=
  CuspForm.discriminant.slash_action_eq' _ ⟨δ, rfl⟩

lemma tri_mul {p r s : ℕ} {x y : ℤ} (hdet : (r : ℤ) * y - x * s = 1) (hp : p ≠ 0) (hr : r ≠ 0) :
    tri ((p * r : ℕ) : ℝ) 0 1 (by simpa using ⟨hp, hr⟩) *
        SpecialLinearGroup.mapGL ℝ (slMk 1 0 (p * s : ℕ) 1 (by ring)) =
      SpecialLinearGroup.mapGL ℝ (slMk r x s y hdet) * tri p (-x) r (by simpa using ⟨hp, hr⟩) := by
  have h : (r : ℝ) * y - x * s = 1 := by exact_mod_cast hdet
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_slMk, val_slMk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · ring
  · ring
  · linarith

/-- The values of `deltaForm`: `A^11 Δ(Aτ)`. -/
theorem deltaForm_apply {A : ℕ} (hA : A ≠ 0) {τ z : ℍ} (h : (z : ℂ) = A * τ) :
    deltaForm A hA τ = A ^ 11 * Δ z := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast Nat.pos_of_ne_zero hA
  have hdet : 0 < (tri A 0 1 (by simpa using hA)).det.val := by rw [det_tri, mul_one]; exact hA0
  have h1 : tri A 0 1 (by simpa using hA) • τ = z := by
    ext
    rw [coe_smul_of_det_pos hdet, h]
    simp [tri, num, denom]
  rw [coe_deltaForm, ModularForm.slash_apply, h1, det_tri]
  have h2 : denom (tri A 0 1 (by simpa using hA)) τ = 1 := by simp [tri, denom]
  rw [h2, σ, ite_eq_left hdet]
  simp [mul_comm]

/-- Near the cusp `|Δ|` is between two multiples of `e^{-2πy}`. -/
lemma discriminant_bounds : ∃ B C : ℝ, 0 < C ∧ ∀ τ : ℍ, B ≤ τ.im →
    Real.exp (-2 * Real.pi * τ.im) ≤ C * ‖Δ τ‖ ∧ ‖Δ τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  obtain ⟨C1, h1⟩ := ModularForm.exp_isBigO_discriminant.bound
  obtain ⟨C2, h2⟩ := (CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).bound
  obtain ⟨B, hB⟩ := (atImInfty_mem _).1 (h1.and h2)
  refine ⟨B, max (max C1 C2) 1, by positivity, fun τ hτ => ?_⟩
  obtain ⟨h3, h4⟩ := hB τ hτ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h3 h4
  rw [div_one, CuspForm.coe_discriminant] at h4
  refine ⟨h3.trans ?_, h4.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (Real.exp_pos _).le

lemma exists_lt_exp {a : ℝ} (ha : 0 < a) (D B : ℝ) :
    ∃ y : ℝ, 0 < y ∧ B ≤ y ∧ D < Real.exp (a * y) := by
  have h := (Real.tendsto_exp_atTop.comp
    (Filter.tendsto_id.const_mul_atTop ha)).eventually_gt_atTop D
  obtain ⟨y, h1, h2, h3⟩ := (h.and
    ((Filter.eventually_gt_atTop 0).and (Filter.eventually_ge_atTop B))).exists
  exact ⟨y, h2, h3, h1⟩

/-- **The level of `Δ(Aτ)` is `A`**: if it is invariant under `Γ₀(N)`, then `A` divides `N`. -/
theorem dvd_of_deltaForm {A N : ℕ} (hA : A ≠ 0)
    (h : ∀ γ ∈ Gamma0 N, (deltaForm A hA : ℍ → ℂ) ∣[(12 : ℤ)] γ = deltaForm A hA) : A ∣ N := by
  obtain ⟨r, s, hcop, h1, h2⟩ := Nat.exists_coprime A N
  set p := Nat.gcd A N
  rw [mul_comm] at h1 h2
  clear_value p
  subst h1 h2
  have hp : p ≠ 0 := left_ne_zero_of_mul hA
  have hr : r ≠ 0 := right_ne_zero_of_mul hA
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hdet : (r : ℤ) * u - (-v) * s = 1 := by linarith
  -- the equation at one element of the group
  have key := h (slMk 1 0 (p * s : ℕ) 1 (by ring)) (Gamma0_mem.2 (by
    change (((p * s : ℕ) : ℤ) : ZMod (p * s)) = 0
    rw [Int.cast_natCast, ZMod.natCast_self]))
  rw [slash_eq_mapGL, coe_deltaForm, ← SlashAction.slash_mul, tri_mul hdet hp hr,
    SlashAction.slash_mul, slash_SL] at key
  by_contra hdvd
  have hr1 : 2 ≤ r := by
    rcases Nat.lt_or_ge r 2 with h3 | h3
    · have : r = 1 := by omega
      subst this
      exact absurd (by simp) hdvd
    · exact h3
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr1
  have hprpos : (0 : ℝ) < (p * r : ℕ) := by push_cast; positivity
  -- the size of both sides near the cusp
  obtain ⟨B, C, hC, hBC⟩ := discriminant_bounds
  have ha : 0 < 2 * Real.pi * (p * r - p / r) := by
    have h4 : (p : ℝ) / r < p * r := by
      rw [div_lt_iff₀ (by linarith), mul_assoc]
      exact lt_mul_of_one_lt_right (by linarith) (by nlinarith)
    have := Real.pi_pos
    exact mul_pos (by positivity) (by linarith)
  obtain ⟨t, ht0, htB, ht⟩ := exists_lt_exp ha (C * r ^ 12 * C) (|B| * r)
  let τ : ℍ := ⟨t * Complex.I, by simpa using ht0⟩
  have hτ : τ.im = t := by simp [τ, UpperHalfPlane.im]
  have e := congrArg (fun F : ℍ → ℂ => ‖F τ‖) key
  rw [norm_slash_tri (by linarith) (by linarith), norm_slash_tri hprpos one_pos] at e
  have i1 := im_tri_smul (a := p) (b := -((-v : ℤ) : ℝ)) (d := r) (by linarith) (by linarith)
    (by simpa using ⟨hp, hr⟩) τ
  have i2 := im_tri_smul (a := ((p * r : ℕ) : ℝ)) (b := 0) (d := 1) hprpos one_pos
    (by simpa using ⟨hp, hr⟩) τ
  rw [hτ] at i1 i2
  have b1 : B ≤ (p : ℝ) / r * t := by
    have : |B| ≤ t / r := (le_div_iff₀ (by linarith)).2 htB
    calc B ≤ |B| := le_abs_self B
      _ ≤ 1 * (t / r) := by rw [one_mul]; exact this
      _ ≤ p * (t / r) := mul_le_mul_of_nonneg_right hp0 (by positivity)
      _ = _ := by ring
  have b2 : B ≤ ((p * r : ℕ) : ℝ) / 1 * t := by
    refine b1.trans (mul_le_mul_of_nonneg_right ?_ ht0.le)
    push_cast
    rw [div_one, div_le_iff₀ (by linarith), mul_assoc]
    exact le_mul_of_one_le_right (by linarith) (by nlinarith)
  have c1 := (hBC _ (by rw [i1]; exact b1)).1
  have c2 := (hBC _ (by rw [i2]; exact b2)).2
  rw [i1] at c1
  rw [i2] at c2
  set X := ‖Δ (tri p (-((-v : ℤ) : ℝ)) r (by simpa using ⟨hp, hr⟩) • τ)‖
  set Y := ‖Δ (tri ((p * r : ℕ) : ℝ) 0 1 (by simpa using ⟨hp, hr⟩) • τ)‖
  have e2 : X = r ^ 12 * Y := by
    push_cast at e
    field_simp at e
    linarith
  rw [e2] at c1
  have c3 : Real.exp (-2 * Real.pi * (p / r * t)) ≤
      C * r ^ 12 * C * Real.exp (-2 * Real.pi * (((p * r : ℕ) : ℝ) / 1 * t)) := by
    calc _ ≤ C * (r ^ 12 * Y) := c1
      _ ≤ C * (r ^ 12 * (C * Real.exp (-2 * Real.pi * (((p * r : ℕ) : ℝ) / 1 * t)))) := by gcongr
      _ = _ := by ring
  have c4 := mul_lt_mul_of_pos_right ht
    (Real.exp_pos (-2 * Real.pi * (((p * r : ℕ) : ℝ) / 1 * t)))
  rw [← Real.exp_add] at c4
  refine absurd c3 (not_le.2 (c4.trans_le (le_of_eq ?_)))
  congr 1
  push_cast
  ring

/-! ### The combined form -/

/-- **"Guaranteed to be modular only of level `lcm(N_A, N_B)`"** (Sections 3.1 and 6.1). For all
levels `A, B ≥ 1` there are modular forms `f` on `Γ₀(A)` and `g` on `Γ₀(B)`, both of weight `12`,
whose combined form is invariant under `Γ₀(N)` exactly if `lcm(A, B)` divides `N`. -/
theorem exists_exact_level {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ (f : ModularForm (Gamma0 A) 12) (g : ModularForm (Gamma0 B) 12), ∀ N : ℕ,
      (∀ γ ∈ Gamma0 N, (combinedForm f g : ℍ → ℂ) ∣[(12 : ℤ)] γ = combinedForm f g) ↔
        Nat.lcm A B ∣ N := by
  have hinv : ∀ {C N : ℕ} (f : ModularForm (Gamma0 C) 12), C ∣ N → ∀ γ ∈ Gamma0 N,
      (f : ℍ → ℂ) ∣[(12 : ℤ)] γ = f := fun f hCN γ hγ =>
    f.slash_action_eq' _ (mapGL_Gamma0_le hCN ⟨γ, hγ, rfl⟩)
  have h1 : ∀ N : {N : ℕ // ¬ A ∣ N}, ∃ γ ∈ Gamma0 N,
      (deltaForm A hA : ℍ → ℂ) ∣[(12 : ℤ)] γ ≠ deltaForm A hA := fun N => by
    by_contra! h
    exact N.2 (dvd_of_deltaForm hA h)
  choose γ hγ hne using h1
  set F : ℍ → ℂ := ⇑(deltaForm A hA) with hF
  set G : ℍ → ℂ := ⇑(deltaForm B hB) with hG
  have hslash : ∀ (c : ℝ) (δ : SL(2, ℤ)), (F + c • G) ∣[(12 : ℤ)] δ =
      F ∣[(12 : ℤ)] δ + c • G ∣[(12 : ℤ)] δ := fun c δ => by
    rw [SlashAction.add_slash, ModularForm.SL_smul_slash]
  -- for each level that `A` does not divide at most one factor is bad
  have hS : (({0} : Set ℝ) ∪ ⋃ N, {c : ℝ | (F + c • G) ∣[(12 : ℤ)] γ N = F + c • G}).Countable := by
    refine (Set.countable_singleton 0).union (Set.countable_iUnion fun N => ?_)
    refine Set.Subsingleton.countable fun c hc c' hc' => ?_
    simp only [Set.mem_ofPred_eq, hslash] at hc hc'
    by_contra hcc
    refine hne N ?_
    have h2 : (c - c') • (G ∣[(12 : ℤ)] γ N - G) = 0 := by
      rw [sub_smul, smul_sub, smul_sub]
      linear_combination hc - hc'
    have h3 := (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hcc)
    rw [sub_eq_zero.1 h3] at hc
    exact add_right_cancel hc
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({0} : Set ℝ) ∪
      ⋃ N, {c : ℝ | (F + c • G) ∣[(12 : ℤ)] γ N = F + c • G} := by
    by_contra! h
    exact Set.not_countable_univ (hS.mono fun c _ => h c)
  rw [Set.mem_union, not_or, Set.mem_singleton_iff, Set.mem_iUnion, not_exists] at hc
  obtain ⟨hc0, hc⟩ := hc
  refine ⟨deltaForm A hA, c • deltaForm B hB, fun N => ⟨fun h => ?_, fun h => hinv _ h⟩⟩
  have hcoe : (combinedForm (deltaForm A hA) (c • deltaForm B hB) : ℍ → ℂ) = F + c • G := rfl
  rw [hcoe] at h
  have hAN : A ∣ N := by
    by_contra hAN
    exact hc ⟨N, hAN⟩ (h _ (hγ ⟨N, hAN⟩))
  refine Nat.lcm_dvd hAN (dvd_of_deltaForm hB fun δ hδ => ?_)
  have h2 := h δ hδ
  rw [hslash, hF, hinv _ hAN δ hδ] at h2
  exact smul_right_injective _ hc0 (add_left_cancel h2)

end ScopedMemory
