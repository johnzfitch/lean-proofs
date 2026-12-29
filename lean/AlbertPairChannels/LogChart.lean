/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Definition 5.23: the logarithm of `F₄` near the unit.

The exponential of a derivation is an automorphism, and an operator `Z` of small norm whose
exponential is an automorphism is a derivation. For the second statement let `D(x, y)` be the
defect `Z(xy) - (Zx) y - x (Zy)`; the curve `e^{-tZ}((e^{tZ} x)(e^{tZ} y))` is closed, and its
velocity is close to `-D(x, y)` for small `Z`, so the mean value inequality gives `D = 0`. Both are
proved for an arbitrary continuous bilinear product. Together with the inverse function theorem
this gives the charts of Definition 5.23 (`exists_logChart`).
-/
import AlbertPairChannels.ConeExp
import AlbertPairChannels.Derivations
import AlbertPairChannels.Parity
import Mathlib.Analysis.Calculus.MeanValue

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Filter Topology
open NormedSpace (exp)
open scoped RealInnerProductSpace

/-! ### Derivations and automorphisms of a bilinear product -/

section product

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (m : H →L[ℝ] H →L[ℝ] H)

/-- The derivation defect `Z(xy) - (Zx) y - x (Zy)`. -/
noncomputable def defect (Z : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ H H H Z).comp m - m.comp Z -
    ((ContinuousLinearMap.compL ℝ H H H).flip Z).comp m

omit [CompleteSpace H] in
lemma defect_apply (Z : H →L[ℝ] H) (x y : H) :
    defect m Z x y = Z (m x y) - m (Z x) y - m x (Z y) := rfl

lemma exp_neg_apply (Z : H →L[ℝ] H) (x : H) : exp (-Z) (exp Z x) = x := by
  have h := (expU Z).inv_mul
  exact DFunLike.congr_fun h x

/-- The velocity of the curve `e^{-tZ}((e^{tZ} x)(e^{tZ} y))`. -/
lemma hasDerivAt_curve (Z : H →L[ℝ] H) (x y : H) (t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t • -Z) (m (exp (t • Z) x) (exp (t • Z) y)))
      (-exp (t • -Z) (defect m Z (exp (t • Z) x) (exp (t • Z) y))) t := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Z) t
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Z t
  have hx := h2.clm_apply (hasDerivAt_const t x)
  have hy := h2.clm_apply (hasDerivAt_const t y)
  have h3 := h1.clm_apply (((m.hasFDerivAt (x := exp (t • Z) x)).comp_hasDerivAt t hx).clm_apply hy)
  refine h3.congr_deriv ?_
  rw [defect_apply, map_sub, map_sub]
  simp only [Function.comp_apply, map_zero, add_zero]
  change exp (t • -Z) (-Z _) + exp (t • -Z) (m (Z _) _ + m _ (Z _)) = _
  rw [map_add, map_neg]
  abel

/-- The exponential of a derivation is an automorphism of the product. -/
lemma exp_mul_of_defect {Z : H →L[ℝ] H} (hZ : defect m Z = 0) (x y : H) :
    exp Z (m x y) = m (exp Z x) (exp Z y) := by
  have h : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => exp (t • -Z) (m (exp (t • Z) x) (exp (t • Z) y))) 0 t := fun t => by
    have h1 := hasDerivAt_curve m Z x y t
    rw [hZ] at h1
    refine h1.congr_deriv ?_
    change -exp (t • -Z) 0 = 0
    rw [map_zero, neg_zero]
  have h2 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at h2
  have h3 := congrArg (fun z => exp Z z) h2
  have h4 := exp_neg_apply (-Z) (m (exp Z x) (exp Z y))
  rw [neg_neg] at h4
  rw [h4] at h3
  exact h3.symm

/-- An operator of small norm whose exponential is an automorphism is a derivation. -/
theorem exists_defect_eq_zero : ∃ r > 0, ∀ Z : H →L[ℝ] H, ‖Z‖ < r →
    (∀ x y, exp Z (m x y) = m (exp Z x) (exp Z y)) → defect m Z = 0 := by
  have hc : ContinuousAt (exp : (H →L[ℝ] H) → H →L[ℝ] H) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).continuousAt
  obtain ⟨r, hr, h0⟩ := Metric.continuousAt_iff.1 hc (1 / 10) (by norm_num)
  refine ⟨r, hr, fun Z hZ h => ?_⟩
  have small : ∀ W : H →L[ℝ] H, ‖W‖ ≤ ‖Z‖ → ‖exp W - 1‖ ≤ 1 / 10 := fun W hW => by
    have := h0 (x := W) (by rw [dist_zero_right]; exact hW.trans_lt hZ)
    rw [NormedSpace.exp_zero, dist_eq_norm] at this
    exact this.le
  set D := defect m Z with hD
  have key : ∀ x y, ‖D x y‖ ≤ 1 / 2 * ‖D‖ * ‖x‖ * ‖y‖ := by
    intro x y
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t : ℝ => exp (t • -Z) (m (exp (t • Z) x) (exp (t • Z) y)) + t • D x y)
      (f' := fun t => -exp (t • -Z) (D (exp (t • Z) x) (exp (t • Z) y)) + (1 : ℝ) • D x y)
      (C := 1 / 2 * ‖D‖ * ‖x‖ * ‖y‖)
      (fun t _ => ((hasDerivAt_curve m Z x y t).add
        ((hasDerivAt_id t).smul_const _)).hasDerivWithinAt) ?_
    · have h2 : exp (-Z) (m (exp Z x) (exp Z y)) = m x y := by
        rw [← h, exp_neg_apply]
      simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, h2,
        add_zero, add_sub_cancel_left] at h1
      exact h1
    · rintro t ⟨ht0, ht1⟩
      have b1 : ‖t • Z‖ ≤ ‖Z‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1.le
      obtain ⟨a, ha⟩ : ∃ a, a = exp (t • Z) - 1 := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = exp (t • -Z) - 1 := ⟨_, rfl⟩
      have ha1 : ‖a‖ ≤ 1 / 10 := by rw [ha]; exact small _ b1
      have hb1 : ‖b‖ ≤ 1 / 10 := by
        rw [hb]; exact small _ (by rw [smul_neg, norm_neg]; exact b1)
      have ea : ∀ z, exp (t • Z) z = z + a z := fun z => by
        rw [ha]; change _ = z + (exp (t • Z) z - z); abel
      have eb : ∀ z, exp (t • -Z) z = z + b z := fun z => by
        rw [hb]; change _ = z + (exp (t • -Z) z - z); abel
      have na : ∀ z, ‖a z‖ ≤ 1 / 10 * ‖z‖ := fun z => a.le_of_opNorm_le ha1 z
      have nb : ∀ z, ‖b z‖ ≤ 1 / 10 * ‖z‖ := fun z => b.le_of_opNorm_le hb1 z
      have nD : ∀ z w, ‖D z w‖ ≤ ‖D‖ * ‖z‖ * ‖w‖ := D.le_opNorm₂
      obtain ⟨w, hw⟩ : ∃ w, w = D (x + a x) (y + a y) := ⟨_, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖D‖ * ‖x‖ * ‖y‖ := ⟨_, rfl⟩
      have c0 : 0 ≤ c := by rw [hc]; positivity
      have w1 : ‖w - D x y‖ ≤ 21 / 100 * c := by
        have e : w - D x y = D (a x) y + D x (a y) + D (a x) (a y) := by
          rw [hw]
          simp only [map_add, _root_.add_apply]
          abel
        rw [e]
        have n1 : ‖D (a x) y‖ ≤ 1 / 10 * c := by
          refine (nD _ _).trans ?_
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (na x) (norm_nonneg D))
            (norm_nonneg y)
          rw [hc]; linarith
        have n2 : ‖D x (a y)‖ ≤ 1 / 10 * c := by
          refine (nD _ _).trans ?_
          have := mul_le_mul_of_nonneg_left (na y) (mul_nonneg (norm_nonneg D) (norm_nonneg x))
          rw [hc]; linarith
        have n3 : ‖D (a x) (a y)‖ ≤ 1 / 100 * c := by
          refine (nD _ _).trans ?_
          have h1 := mul_le_mul_of_nonneg_left (na x) (norm_nonneg D)
          have h2 := mul_le_mul h1 (na y) (norm_nonneg _)
            (mul_nonneg (norm_nonneg D) (mul_nonneg (by norm_num) (norm_nonneg _)))
          rw [hc]; linarith
        linarith [norm_add_le (D (a x) y + D x (a y)) (D (a x) (a y)),
          norm_add_le (D (a x) y) (D x (a y))]
      have w2 : ‖w‖ ≤ 121 / 100 * c := by
        have h1 := norm_add_le (w - D x y) (D x y)
        rw [sub_add_cancel] at h1
        have h2 := nD x y
        rw [← hc] at h2
        linarith
      rw [one_smul, ea x, ea y, eb, ← hw]
      have e : -(w + b w) + D x y = -(w - D x y) - b w := by abel
      rw [e]
      have h1 := norm_sub_le (-(w - D x y)) (b w)
      rw [norm_neg] at h1
      have h2 := nb w
      have h3 : 1 / 2 * ‖D‖ * ‖x‖ * ‖y‖ = 1 / 2 * c := by rw [hc]; ring
      rw [h3]
      linarith
  have h2 : ‖D‖ ≤ 1 / 2 * ‖D‖ := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_
    exact key x y
  have h3 : ‖D‖ = 0 := by linarith [norm_nonneg D]
  exact norm_eq_zero.1 h3

end product

/-! ### The logarithm of `F₄` -/

/-- The derivations of the Albert algebra as continuous operators. -/
noncomputable def derC : Submodule ℝ (J →L[ℝ] J) where
  carrier := {Z | ∀ x y, Z (x * y) = Z x * y + x * Z y}
  zero_mem' x y := by
    change (0 : J) = 0 * y + x * 0
    rw [zero_mul, mul_zero, add_zero]
  add_mem' {A B} hA hB x y := by
    change A (x * y) + B (x * y) = (A x + B x) * y + x * (A y + B y)
    rw [hA, hB, add_mul, mul_add]; abel
  smul_mem' r A hA x y := by
    change r • A (x * y) = (r • A x) * y + x * r • A y
    rw [hA, smul_add, smul_mul_assoc, mul_smul_comm]

lemma mem_derC {Z : J →L[ℝ] J} : Z ∈ derC ↔ ∀ x y, Z (x * y) = Z x * y + x * Z y := Iff.rfl

lemma toC_mem_derC {D : Module.End ℝ J} : toC D ∈ derC ↔ D ∈ DerJ := Iff.rfl

lemma mem_derC_iff {Z : J →L[ℝ] J} : Z ∈ derC ↔ defect mulC Z = 0 := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    rw [defect_apply]
    change Z (x * y) - Z x * y - x * Z y = 0
    rw [h]; abel
  · intro h x y
    have h1 : defect mulC Z x y = 0 := by rw [h]; rfl
    rw [defect_apply] at h1
    change Z (x * y) - Z x * y - x * Z y = 0 at h1
    rw [sub_sub, sub_eq_zero] at h1
    exact h1

/-- The exponential of a derivation is an element of `F₄`. -/
theorem exp_mem_F4 {Z : J →L[ℝ] J} (hZ : Z ∈ derC) : ∃ g : F4, F4.toCLM g = exp Z := by
  have h := exp_mul_of_defect mulC (mem_derC_iff.1 hZ)
  refine ⟨F4.mk (exp Z : J →L[ℝ] J).toLinearMap (exp (-Z) : J →L[ℝ] J).toLinearMap
    (fun x => ?_) (exp_neg_apply Z) h, rfl⟩
  have := exp_neg_apply (-Z) x
  rwa [neg_neg] at this

/-- **Definition 5.23**: an open neighbourhood `B` of zero in the derivations that is invariant
under the conjugation by `F₄`, on which the exponential is injective with an open image in `F₄`
and an analytic inverse. -/
structure IsLogChart (B : Set (J →L[ℝ] J)) : Prop where
  open_nhds : ∃ U, IsOpen U ∧ B = U ∩ derC
  zero_mem : 0 ∈ B
  conj : ∀ (g : F4), ∀ Z ∈ B, F4.toCLM g * Z * F4.toCLM g⁻¹ ∈ B
  injOn : Set.InjOn exp B
  image : ∃ N, IsOpen N ∧ ∀ g : F4, F4.toCLM g ∈ N ↔ ∃ Z ∈ B, exp Z = F4.toCLM g
  inverse : ∃ l : (J →L[ℝ] J) → J →L[ℝ] J, ∀ Z ∈ B, l (exp Z) = Z ∧ AnalyticAt ℝ l (exp Z)

lemma IsLogChart.mem_derC {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) {Z : J →L[ℝ] J} (hZ : Z ∈ B) :
    Z ∈ derC := by
  obtain ⟨U, -, h⟩ := hB.open_nhds
  rw [h] at hZ
  exact hZ.2

/-- The logarithm of `F₄` in a chart (and zero outside of the image of the chart). -/
noncomputable def logF (B : Set (J →L[ℝ] J)) (g : F4) : J →L[ℝ] J := by
  classical exact if h : ∃ Z ∈ B, exp Z = F4.toCLM g then h.choose else 0

lemma logF_eq {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) {Z : J →L[ℝ] J} (hZ : Z ∈ B) {g : F4}
    (h : F4.toCLM g = exp Z) : logF B g = Z := by
  have h1 : ∃ Z ∈ B, exp Z = F4.toCLM g := ⟨Z, hZ, h.symm⟩
  rw [logF, dite_eq_left h1]
  exact hB.injOn h1.choose_spec.1 hZ (h1.choose_spec.2.trans h)

/-- The logarithm is a derivation. -/
lemma logF_mem {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (g : F4) : logF B g ∈ derC := by
  by_cases h : ∃ Z ∈ B, exp Z = F4.toCLM g
  · obtain ⟨Z, hZ, h1⟩ := h
    rw [logF_eq hB hZ h1.symm]; exact hB.mem_derC hZ
  · rw [logF, dite_eq_right h]; exact zero_mem _

/-- The equivariance of the logarithm. -/
lemma logF_conj {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (g h : F4) :
    logF B (g * h * g⁻¹) = F4.toCLM g * logF B h * F4.toCLM g⁻¹ := by
  by_cases h0 : ∃ Z ∈ B, exp Z = F4.toCLM h
  · obtain ⟨Z, hZ, h1⟩ := h0
    rw [logF_eq hB hZ h1.symm]
    refine logF_eq hB (hB.conj g Z hZ) ?_
    rw [exp_conj, h1]; rfl
  · have h2 : ¬ ∃ Z ∈ B, exp Z = F4.toCLM (g * h * g⁻¹) := by
      rintro ⟨Z, hZ, h1⟩
      refine h0 ⟨_, hB.conj g⁻¹ Z hZ, ?_⟩
      rw [exp_conj, h1]
      refine ContinuousLinearMap.ext fun x => ?_
      change g⁻¹ (g (h (g⁻¹ (g⁻¹⁻¹ x)))) = h x
      rw [F4.inv_apply, F4.apply_inv]
    rw [logF, dite_eq_right h2, logF, dite_eq_right h0, mul_zero, zero_mul]

lemma norm_conj_le (g : F4) (Z : J →L[ℝ] J) : ‖F4.toCLM g * Z * F4.toCLM g⁻¹‖ ≤ ‖Z‖ := by
  calc ‖F4.toCLM g * Z * F4.toCLM g⁻¹‖ ≤ ‖F4.toCLM g‖ * ‖Z‖ * ‖F4.toCLM g⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖Z‖ * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (F4.norm_toCLM_le g) (norm_nonneg _))
          (F4.norm_toCLM_le _) (norm_nonneg _) (by positivity)
    _ = ‖Z‖ := by ring

/-- **Definition 5.23**: such neighbourhoods exist; the balls of small radius are examples. -/
theorem exists_logChart : ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
    IsLogChart (Metric.ball (0 : J →L[ℝ] J) r' ∩ derC) := by
  -- the local inverse of the exponential
  have hs : HasStrictFDerivAt (exp : (J →L[ℝ] J) → J →L[ℝ] J)
      ((ContinuousLinearEquiv.refl ℝ (J →L[ℝ] J) : _ ≃L[ℝ] _) : _ →L[ℝ] _) 0 :=
    hasStrictFDerivAt_exp_zero
  obtain ⟨R, hR⟩ : ∃ R, R = hs.toOpenPartialHomeomorph exp := ⟨_, rfl⟩
  have hRe : ∀ Z, R Z = exp Z := fun Z => by rw [hR]; rfl
  have hR0 : R.source ∈ 𝓝 (0 : J →L[ℝ] J) :=
    R.open_source.mem_nhds (by rw [hR]; exact hs.mem_toOpenPartialHomeomorph_source)
  -- the derivative is invertible near zero
  have han : ∀ Z : J →L[ℝ] J, AnalyticAt ℝ exp Z := NormedSpace.exp_analytic
  have hinv : ∀ᶠ Z in 𝓝 (0 : J →L[ℝ] J),
      ∃ i : (J →L[ℝ] J) ≃L[ℝ] (J →L[ℝ] J), fderiv ℝ exp Z = i := by
    have h1 : ContinuousAt (fderiv ℝ (exp : (J →L[ℝ] J) → J →L[ℝ] J)) 0 :=
      (han 0).fderiv.continuousAt
    have h2 := (ContinuousLinearEquiv.refl ℝ (J →L[ℝ] J)).nhds
    rw [← hs.hasFDerivAt.fderiv] at h2
    filter_upwards [h1 h2] with Z hZ
    obtain ⟨i, hi⟩ := hZ
    exact ⟨i, hi.symm⟩
  obtain ⟨r1, hr1, h1⟩ := exists_defect_eq_zero mulC
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hinv.and hR0)
  refine ⟨min r1 r2, lt_min hr1 hr2, fun r' h0 hr' => ?_⟩
  have hsub : ∀ Z ∈ Metric.ball (0 : J →L[ℝ] J) r', Z ∈ R.source := fun Z hZ =>
    (h2 Z (Metric.ball_subset_ball (hr'.trans (min_le_right _ _)) hZ)).2
  refine ⟨⟨_, Metric.isOpen_ball, rfl⟩, ⟨Metric.mem_ball_self h0, zero_mem _⟩, ?_, ?_, ?_, ?_⟩
  · rintro g Z ⟨hZ, hZ'⟩
    refine ⟨?_, fun x y => ?_⟩
    · rw [mem_ball_zero_iff] at hZ ⊢
      exact (norm_conj_le g Z).trans_lt hZ
    · change g (Z (g⁻¹ (x * y))) = g (Z (g⁻¹ x)) * y + x * g (Z (g⁻¹ y))
      rw [F4.map_mul, hZ', F4.map_add, F4.map_mul, F4.map_mul, F4.apply_inv, F4.apply_inv]
  · intro Z hZ W hW h
    rw [← hRe, ← hRe] at h
    exact R.injOn (hsub Z hZ.1) (hsub W hW.1) h
  · refine ⟨R '' Metric.ball 0 r', R.isOpen_image_of_subset_source Metric.isOpen_ball hsub,
      fun g => ⟨?_, ?_⟩⟩
    · rintro ⟨Z, hZ, h⟩
      rw [hRe] at h
      refine ⟨Z, ⟨hZ, mem_derC_iff.2 (h1 Z ?_ fun x y => ?_)⟩, h⟩
      · rw [mem_ball_zero_iff] at hZ
        exact hZ.trans_le (hr'.trans (min_le_left _ _))
      · rw [h]; exact F4.map_mul g x y
    · rintro ⟨Z, hZ, h⟩
      exact ⟨Z, hZ.1, (hRe Z).trans h⟩
  · refine ⟨R.symm, fun Z hZ => ?_⟩
    have h3 := hsub Z hZ.1
    have h4 : R.symm (exp Z) = Z := by rw [← hRe]; exact R.left_inv h3
    refine ⟨h4, ?_⟩
    obtain ⟨i, hi⟩ :=
      (h2 Z (Metric.ball_subset_ball (hr'.trans (min_le_right _ _)) hZ.1)).1
    have e : (R : (J →L[ℝ] J) → J →L[ℝ] J) = exp := funext hRe
    have h5 := R.analyticAt_symm' (i := i) h3 (by rw [e]; exact han Z) (by rw [e]; exact hi)
    rwa [hRe] at h5

end AlbertPairChannels
