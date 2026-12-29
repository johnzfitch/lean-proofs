/-
"Rotation Maps and Copying", Theorem 3.2: a trilinear score with position maps depends on relative
positions only exactly when the maps stabilize the form.

The equivalence with the stabilizer is the paper's shift argument. The passage to the generator is
spelled out: every continuous one-parameter group is `t ↦ exp(t X)`, and `exp(t X)`, `exp(t Y)`,
`exp(t Z)` stabilize `T` for all `t` exactly when `T(Xu, v, w) + T(u, Yv, w) + T(u, v, Zw) = 0`.
-/
import RotationsNotOrientation.Forms
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace RotationsNotOrientation

open NormedSpace Filter Topology

/-! ### One-parameter groups are exponentials -/

section Banach

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `exp(x + y) = exp x · exp y` for commuting `x`, `y`. -/
lemma exp_add_comm {x y : 𝔸} (h : Commute x y) : exp (x + y) = exp x * exp y := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact exp_add_of_commute h

lemma exp_add_smul (s t : ℝ) (X : 𝔸) : exp ((s + t) • X) = exp (s • X) * exp (t • X) := by
  rw [add_smul, exp_add_comm (((Commute.refl X).smul_left s).smul_right t)]

lemma exp_neg_mul (t : ℝ) (X : 𝔸) : exp ((-t) • X) * exp (t • X) = 1 := by
  rw [← exp_add_smul]; simp

/-- The solution of `F' = F X`, `F(0) = 1` is `exp(t X)`. -/
lemma eq_exp_of_hasDerivAt {F : ℝ → 𝔸} {X : 𝔸} (h0 : F 0 = 1)
    (h : ∀ t, HasDerivAt F (F t * X) t) (t : ℝ) : F t = exp (t • X) := by
  have h1 : ∀ t, HasDerivAt (fun s : ℝ => F s * exp (s • -X)) 0 t := fun t => by
    have := (h t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) t)
    convert this using 1
    simp [mul_assoc]
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  have h3 := exp_neg_mul t X
  simp only [zero_smul, neg_zero, exp_zero, mul_one, h0, smul_neg] at h2
  rw [neg_smul] at h3
  calc F t = F t * (exp (-(t • X)) * exp (t • X)) := by rw [h3, mul_one]
    _ = exp (t • X) := by rw [← mul_assoc, h2, one_mul]

/-- A continuous one-parameter group in a Banach algebra is `t ↦ exp(t X)` for some `X`. -/
lemma exists_eq_exp {F : ℝ → 𝔸} (h0 : F 0 = 1) (hadd : ∀ s t, F (s + t) = F s * F t)
    (hc : Continuous F) : ∃ X, ∀ t, F t = exp (t • X) := by
  set J : ℝ → 𝔸 := fun a => ∫ s in (0 : ℝ)..a, F s with hJ
  have hJ' : ∀ t, HasDerivAt J (F t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hunit : ∃ a : ℝ, IsUnit (J a) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 (hJ' 0)
    rw [h0] at h1
    have h2 := h1.eventually (Units.isOpen.mem_nhds (isUnit_one (M := 𝔸)))
    obtain ⟨a, ha, ha0⟩ := (h2.and self_mem_nhdsWithin).exists
    refine ⟨a, ?_⟩
    have ha0' : a ≠ 0 := ha0
    have h3 : J a = a • slope J 0 a := by
      rw [slope_def_module, sub_zero, smul_smul, mul_inv_cancel₀ ha0', one_smul]
      simp [hJ]
    rw [h3]
    exact (IsUnit.smul (Units.mk0 a ha0') ha)
  obtain ⟨a, U, hU⟩ := hunit
  have h1 : ∀ t, F t * J a = J (t + a) - J t := fun t => by
    rw [hJ]
    simp only
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have h2 := ((ContinuousLinearMap.mul ℝ 𝔸) (F t)).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
    simp only [ContinuousLinearMap.mul_apply'] at h2
    rw [← h2]
    simp_rw [← hadd]
    rw [intervalIntegral.integral_comp_add_left (f := F)]
    simp
  have h2 : ∀ t, F t = (J (t + a) - J t) * ↑U⁻¹ := fun t => by
    rw [← h1, ← hU, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨(F a - 1) * ↑U⁻¹, eq_exp_of_hasDerivAt h0 fun t => ?_⟩
  have h3 : HasDerivAt (fun t => (J (t + a) - J t) * (↑U⁻¹ : 𝔸)) ((F (t + a) - F t) * ↑U⁻¹) t :=
    ((HasDerivAt.comp_add_const t a (hJ' (t + a))).sub (hJ' t)).mul_const _
  rw [show F = fun t => (J (t + a) - J t) * (↑U⁻¹ : 𝔸) from funext h2]
  convert h3 using 1
  simp only [← h2]
  rw [hadd, ← mul_assoc, mul_sub, mul_one]

end Banach

/-! ### Position maps, relative scores, the stabilizer -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A position map on one slot: a continuous one-parameter group `t ↦ A_t` of linear maps, `t ∈ ℝ`.
Each `A_t` is invertible with inverse `A_{-t}`. -/
structure OnePar (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- the map at position `t` -/
  toFun : ℝ → V →L[ℝ] V
  map_zero' : toFun 0 = 1
  map_add' : ∀ s t, toFun (s + t) = toFun s * toFun t
  continuous' : Continuous toFun

instance : CoeFun (OnePar V) fun _ => ℝ → V →L[ℝ] V := ⟨OnePar.toFun⟩

lemma OnePar.map_zero (A : OnePar V) : A 0 = 1 := A.map_zero'
lemma OnePar.map_add (A : OnePar V) (s t : ℝ) : A (s + t) = A s * A t := A.map_add' s t

/-- The score `s_{ijl} = T(A_i q, B_j k, C_l k')` of eq. (2.1). -/
def score (T : Tri V) (A B C : ℝ → V →L[ℝ] V) (i j l : ℝ) (q k k' : V) : ℝ :=
  T (A i q) (B j k) (C l k')

/-- The score is relative: it depends only on `(j - i, l - i)`, for all inputs and all real
positions. -/
def IsRelative (T : Tri V) (A B C : ℝ → V →L[ℝ] V) : Prop :=
  ∀ q k k' (i j l i' j' l' : ℝ), j - i = j' - i' → l - i = l' - i' →
    score T A B C i j l q k k' = score T A B C i' j' l' q k k'

/-- `Stab(T) = {(A, B, C) : T(A·, B·, C·) = T}`. -/
def Stab (T : Tri V) : Set ((V →L[ℝ] V) × (V →L[ℝ] V) × (V →L[ℝ] V)) :=
  {g | ∀ u v w, T (g.1 u) (g.2.1 v) (g.2.2 w) = T u v w}

/-- The Lie algebra of `Stab(T)`: the triples `(X, Y, Z)` with
`T(Xu, v, w) + T(u, Yv, w) + T(u, v, Zw) = 0`. By `stab_iff_stabLie` these are exactly the triples
whose exponentials `exp(t X), exp(t Y), exp(t Z)` stabilize `T` for every `t`. -/
def StabLie (T : Tri V) : Set ((V →L[ℝ] V) × (V →L[ℝ] V) × (V →L[ℝ] V)) :=
  {g | ∀ u v w, T (g.1 u) v w + T u (g.2.1 v) w + T u v (g.2.2 w) = 0}

/-- **Theorem 3.2**, first equivalence: the score is relative if and only if every
`(A_t, B_t, C_t)` lies in the stabilizer of `T`. -/
theorem relative_iff_stab (T : Tri V) (A B C : OnePar V) :
    IsRelative T A B C ↔ ∀ t, (A t, B t, C t) ∈ Stab T := by
  constructor
  · intro h t u v w
    have := h u v w t t t 0 0 0 (by ring) (by ring)
    simpa [score, OnePar.map_zero] using this
  · intro h q k k' i j l i' j' l' h1 h2
    have e : ∀ s i j l : ℝ, score T A B C (s + i) (s + j) (s + l) q k k' =
        score T A B C i j l q k k' := fun s i j l => by
      simp only [score, OnePar.map_add]
      exact h s _ _ _
    rw [← e (i' - i) i j l]
    congr 1 <;> linarith

/-- A continuous position map has a generator: `A_t = exp(t X)`. -/
theorem OnePar.exists_generator [CompleteSpace V] (A : OnePar V) :
    ∃ X : V →L[ℝ] V, ∀ t, A t = exp (t • X) :=
  exists_eq_exp A.map_zero' A.map_add' A.continuous'

/-- The one-parameter group with generator `X`. -/
noncomputable def OnePar.exp [CompleteSpace V] (X : V →L[ℝ] V) : OnePar V where
  toFun t := NormedSpace.exp (t • X)
  map_zero' := by simp
  map_add' s t := exp_add_smul s t X
  continuous' := (differentiable_exp_smul_const (𝕂 := ℝ) X).continuous

@[simp] lemma OnePar.exp_apply [CompleteSpace V] (X : V →L[ℝ] V) (t : ℝ) :
    OnePar.exp X t = NormedSpace.exp (t • X) := rfl

/-! ### The generator of a stabilizing group -/

section FiniteDim

variable [FiniteDimensional ℝ V]

/-- A trilinear form on a finite-dimensional space, as a continuous trilinear map. -/
noncomputable def Tri.toCont (T : Tri V) : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := V →L[ℝ] ℝ)).toLinearMap ∘ₗ
      (LinearMap.llcomp ℝ V (V →ₗ[ℝ] ℝ) (V →L[ℝ] ℝ)
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).toLinearMap) ∘ₗ T)

@[simp] lemma Tri.toCont_apply (T : Tri V) (u v w : V) : T.toCont u v w = T u v w := rfl

/-- The product rule for a trilinear form. -/
lemma Tri.hasDerivAt (T : Tri V) {a b c : ℝ → V} {a' b' c' : V} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => T (a s) (b s) (c s))
      (T a' (b t) (c t) + T (a t) b' (c t) + T (a t) (b t) c') t := by
  have h1 := (T.toCont.hasFDerivAt.comp_hasDerivAt t ha).clm_apply hb
  have h2 := h1.clm_apply hc
  simpa using h2

/-- **Theorem 3.2**, second equivalence, for given generators: `exp(t X), exp(t Y), exp(t Z)`
stabilize `T` for every real `t` if and only if `(X, Y, Z)` lies in the Lie algebra of
`Stab(T)`. -/
theorem stab_iff_stabLie (T : Tri V) (X Y Z : V →L[ℝ] V) :
    (∀ t : ℝ, (exp (t • X), exp (t • Y), exp (t • Z)) ∈ Stab T) ↔ (X, Y, Z) ∈ StabLie T := by
  have := FiniteDimensional.complete ℝ V
  have hd : ∀ (X : V →L[ℝ] V) (u : V) (t : ℝ),
      HasDerivAt (fun s : ℝ => exp (s • X) u) (X (exp (t • X) u)) t := fun X u t => by
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t).clm_apply (hasDerivAt_const t u)
    simpa using this
  constructor
  · intro h u v w
    have h1 := T.hasDerivAt (hd X u 0) (hd Y v 0) (hd Z w 0)
    have h2 : (fun s : ℝ => T (exp (s • X) u) (exp (s • Y) v) (exp (s • Z) w)) =
        fun _ => T u v w := funext fun s => h s u v w
    rw [h2] at h1
    simpa using h1.unique (hasDerivAt_const (0 : ℝ) (T u v w))
  · intro h t u v w
    have h1 : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => T (exp (s • X) u) (exp (s • Y) v) (exp (s • Z) w)) 0 t := fun t => by
      have := T.hasDerivAt (hd X u t) (hd Y v t) (hd Z w t)
      rwa [h] at this
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    simpa using h2

/-- **Theorem 3.2**, second equivalence: if `X`, `Y`, `Z` are the generators of the position maps,
the score is relative if and only if `(X, Y, Z)` lies in the Lie algebra of `Stab(T)`. -/
theorem relative_iff_stabLie (T : Tri V) {A B C : OnePar V} {X Y Z : V →L[ℝ] V}
    (hA : ∀ t, A t = exp (t • X)) (hB : ∀ t, B t = exp (t • Y)) (hC : ∀ t, C t = exp (t • Z)) :
    IsRelative T A B C ↔ (X, Y, Z) ∈ StabLie T := by
  rw [relative_iff_stab, ← stab_iff_stabLie]
  simp only [hA, hB, hC]

/-- **Theorem 3.2** in full: a triple of continuous position maps has generators `(X, Y, Z)`. The
score is relative if and only if every `(A_t, B_t, C_t)` lies in `Stab(T)`, and that holds if and
only if `(X, Y, Z)` lies in the Lie algebra of `Stab(T)`. -/
theorem relative_iff_generator (T : Tri V) (A B C : OnePar V) :
    ∃ X Y Z : V →L[ℝ] V, (∀ t, A t = exp (t • X) ∧ B t = exp (t • Y) ∧ C t = exp (t • Z)) ∧
      (IsRelative T A B C ↔ ∀ t, (A t, B t, C t) ∈ Stab T) ∧
      (IsRelative T A B C ↔ (X, Y, Z) ∈ StabLie T) := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨X, hX⟩ := A.exists_generator
  obtain ⟨Y, hY⟩ := B.exists_generator
  obtain ⟨Z, hZ⟩ := C.exists_generator
  exact ⟨X, Y, Z, fun t => ⟨hX t, hY t, hZ t⟩, relative_iff_stab T A B C,
    relative_iff_stabLie T hX hY hZ⟩

end FiniteDim

/-! ### Integer positions -/

/-- The score is relative at integer positions. -/
def IsRelativeInt (T : Tri V) (A B C : ℤ → V →L[ℝ] V) : Prop :=
  ∀ q k k' (i j l i' j' l' : ℤ), j - i = j' - i' → l - i = l' - i' →
    T (A i q) (B j k) (C l k') = T (A i' q) (B j' k) (C l' k')

/-- A score that is relative at all real positions is relative at the integers. -/
lemma IsRelative.int {T : Tri V} {A B C : ℝ → V →L[ℝ] V} (h : IsRelative T A B C) :
    IsRelativeInt T (fun n => A n) (fun n => B n) fun n => C n :=
  fun q k k' i j l i' j' l' h1 h2 => h q k k' i j l i' j' l' (by exact_mod_cast h1)
    (by exact_mod_cast h2)

/-- "Integer positions", after Theorem 3.4: at integer positions `A_1`, `B_1`, `C_1` may be any
element of the stabilizer, whether or not it lies on a continuous one-parameter group. -/
theorem relativeInt_iff_stab (T : Tri V) (A B C : (V →L[ℝ] V)ˣ) :
    IsRelativeInt T (fun n => ↑(A ^ n)) (fun n => ↑(B ^ n)) (fun n => ↑(C ^ n)) ↔
      ((A : V →L[ℝ] V), (B : V →L[ℝ] V), (C : V →L[ℝ] V)) ∈ Stab T := by
  constructor
  · intro h u v w
    simpa using h u v w 1 1 1 0 0 0 (by ring) (by ring)
  · intro h
    have h1 : ∀ (n : ℕ) u v w, T ((↑(A ^ n) : V →L[ℝ] V) u) ((↑(B ^ n) : V →L[ℝ] V) v)
        ((↑(C ^ n) : V →L[ℝ] V) w) = T u v w := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro u v w
        rw [pow_succ', pow_succ', pow_succ']
        exact (h _ _ _).trans (ih u v w)
    have h2 : ∀ (s : ℕ) (i j l : ℤ) u v w,
        T ((↑(A ^ (s + i)) : V →L[ℝ] V) u) ((↑(B ^ (s + j)) : V →L[ℝ] V) v)
          ((↑(C ^ (s + l)) : V →L[ℝ] V) w) =
        T ((↑(A ^ i) : V →L[ℝ] V) u) ((↑(B ^ j) : V →L[ℝ] V) v)
          ((↑(C ^ l) : V →L[ℝ] V) w) := fun s i j l u v w => by
      simp only [zpow_add, zpow_natCast]
      exact h1 s _ _ _
    intro q k k' i j l i' j' l' h3 h4
    rcases le_total i i' with hi | hi
    · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi)
      rw [← h2 s i j l, show (s : ℤ) + i = i' by omega, show (s : ℤ) + j = j' by omega,
        show (s : ℤ) + l = l' by omega]
    · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi)
      rw [← h2 s i' j' l', show (s : ℤ) + i' = i by omega, show (s : ℤ) + j' = j by omega,
        show (s : ℤ) + l' = l by omega]

end RotationsNotOrientation
