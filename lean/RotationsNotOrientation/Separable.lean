/-
"Rotation Maps and Copying", Theorem 3.4(a) and (b): the determinant and the 3-form `φ` under
their bounded relative position maps.

(a) For a rotation about the axis `e₂` the score `det(u, R_x v, R_y w)` splits into three parts.
The part with the axis coordinate of `w` depends on `x`, the part with that of `v` on `y`, and the
part with that of `u` on `x - y`. (b) For `φ = e⁰ ∧ ω + Re Ω` the first summand splits in the same
way, for all rates. The second is a sum of six phases with the weights `(ρ₁, ρ₂, ρ₃)` in some
order, and their conjugates. So it escapes the single-offset sums when all rates are nonzero, and
not when one rate is zero. By Proposition 3.3 the statements cover every bounded relative map.
-/
import RotationsNotOrientation.BoundedDet
import RotationsNotOrientation.BoundedG2
import RotationsNotOrientation.Weights

namespace RotationsNotOrientation

open Matrix

/-! ### Part (a): the determinant -/

/-- One chunk: the determinant score under a rotation about the axis `e₂`. -/
lemma det3_rot3_singleOffset (ϑ : ℝ) (u v w : Fin 3 → ℝ) :
    SingleOffset fun x y : ℝ => det3 u (rot3 (ϑ * x) *ᵥ v) (rot3 (ϑ * y) *ᵥ w) := by
  refine ⟨fun x => w 2 * (u 0 * (Real.sin (ϑ * x) * v 0 + Real.cos (ϑ * x) * v 1) -
      u 1 * (Real.cos (ϑ * x) * v 0 - Real.sin (ϑ * x) * v 1)),
    fun y => v 2 * (u 1 * (Real.cos (ϑ * y) * w 0 - Real.sin (ϑ * y) * w 1) -
      u 0 * (Real.sin (ϑ * y) * w 0 + Real.cos (ϑ * y) * w 1)),
    fun z => u 2 * (Real.cos (ϑ * z) * (v 0 * w 1 - v 1 * w 0) -
      Real.sin (ϑ * z) * (v 0 * w 0 + v 1 * w 1)), fun x y => ?_⟩
  simp only [det3_eq, rot3_mulVec, cons_val, mul_sub ϑ, Real.cos_sub, Real.sin_sub]
  ring

variable {m : ℕ}

/-- The determinant score under the maps of Proposition 3.3(a), in the bases `P_c`. -/
lemma det_score_eq (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) (q k k' : Chunked m 3) (x y : ℝ) :
    detForm m q (rotGroup P ϑ x k) (rotGroup P ϑ y k') = ∑ c, (P c).1.det *
      det3 ((P c)⁻¹.1 *ᵥ q c) (rot3 (ϑ c * x) *ᵥ ((P c)⁻¹.1 *ᵥ k c))
        (rot3 (ϑ c * y) *ᵥ ((P c)⁻¹.1 *ᵥ k' c)) := by
  simp only [chunkSum_apply, det3T_apply, rotGroup_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← det3_mulVec, mulVec_mulVec (q c), ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_mulVec]

/-- **Theorem 3.4(a)**: every determinant score under a bounded relative map is a sum of
single-offset functions. -/
theorem det_score_singleOffset (A B C : OnePar (Chunked m 3)) (hr : IsRelative (detForm m) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) (q k k' : Chunked m 3) :
    ScoreSingleOffset (detForm m) A B C q k k' := by
  rw [scoreSingleOffset_iff A.map_zero hr]
  obtain ⟨P, ϑ, -, rfl, rfl⟩ := (det_bounded_iff A B C).1 ⟨hr, hA, hB, hC⟩
  simp only [det_score_eq]
  exact SingleOffset.sum _ fun c _ => (det3_rot3_singleOffset _ _ _ _).const_mul _

/-! ### Part (b): the two parts of `φ` -/

section Parts

variable (ρ : Fin 3 → ℝ) (u v w : Fin 7 → ℝ)

/-- The part `e⁰ ∧ ω` of `φ` gives a sum of single-offset functions, for all rates. -/
theorem e0omega_singleOffset : SingleOffset fun x y : ℝ =>
    e0omega u (torus7 (fun k => ρ k * x) *ᵥ v) (torus7 (fun k => ρ k * y) *ᵥ w) := by
  refine ⟨fun x => w 0 * omega u (torus7 (fun k => ρ k * x) *ᵥ v),
    fun y => -(v 0 * omega u (torus7 (fun k => ρ k * y) *ᵥ w)),
    fun z => u 0 * omega (torus7 (fun k => ρ k * z) *ᵥ v) w, fun x y => ?_⟩
  have e : torus7 (fun k => ρ k * x) *ᵥ v =
      torus7 (fun k => ρ k * y) *ᵥ (torus7 (fun k => ρ k * (x - y)) *ᵥ v) := by
    rw [mulVec_mulVec, ← torus7_add]
    congr 2; ext k; simp; ring
  have h1 : omega (torus7 (fun k => ρ k * x) *ᵥ v) (torus7 (fun k => ρ k * y) *ᵥ w) =
      omega (torus7 (fun k => ρ k * (x - y)) *ᵥ v) w := by rw [e, omega_torus7]
  simp only [e0omega, torus7_zero, h1]
  ring

/-- The part `Re Ω` of `φ` is the real part of six terms with the phases
`e^{i(ρ_{σ1} x + ρ_{σ2} y)}`. The term of the permutation `σ` has the weights
`(ρ_{σ0}, ρ_{σ1}, ρ_{σ2})`, and its complex conjugate has the opposite weights. -/
theorem reOmega_phase (x y : ℝ) :
    reOmega u (torus7 (fun k => ρ k * x) *ᵥ v) (torus7 (fun k => ρ k * y) *ᵥ w) =
      (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (zc u (σ 0) * zc v (σ 1) * zc w (σ 2)) * phase (ρ (σ 1)) (ρ (σ 2)) x y).re := by
  rw [reOmega, Omega, ← det_transpose, det_apply']
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_three]
  simp only [transpose_apply, of_apply, cons_val, zc_torus7, phase, mul_add, Complex.exp_add]
  push_cast
  ring

variable {ρ}

/-- **Theorem 3.4(b)**: if all rates are nonzero, no term of `Re Ω` is a sum of single-offset
functions. If one rate is zero, every term is. -/
theorem reOmega_term_iff (hρ : ρ 0 + ρ 1 + ρ 2 = 0) (σ : Equiv.Perm (Fin 3)) :
    SingleOffset (phase (ρ (σ 1)) (ρ (σ 2))) ↔ ∃ k, ρ k = 0 := by
  have h1 : ρ (σ 0) + ρ (σ 1) + ρ (σ 2) = 0 := by
    have := Equiv.sum_comp σ ρ
    rwa [Fin.sum_univ_three, Fin.sum_univ_three, hρ] at this
  rw [phase_singleOffset_iff h1]
  constructor
  · rintro (h | h | h)
    exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl⟩ := σ.surjective k
    fin_cases j
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]

lemma SingleOffset.re {G : Type*} [AddCommGroup G] {F : G → G → ℂ} (h : SingleOffset F) :
    SingleOffset fun x y => (F x y).re := by
  obtain ⟨f₁, f₂, f₃, h⟩ := h
  exact ⟨fun x => (f₁ x).re, fun x => (f₂ x).re, fun x => (f₃ x).re, fun x y => by
    simp only [h, Complex.add_re]⟩

lemma reOmega_singleOffset (hρ : ρ 0 + ρ 1 + ρ 2 = 0) (h : ∃ k, ρ k = 0) :
    SingleOffset fun x y : ℝ =>
      reOmega u (torus7 (fun k => ρ k * x) *ᵥ v) (torus7 (fun k => ρ k * y) *ᵥ w) := by
  simp only [reOmega_phase]
  exact SingleOffset.re (SingleOffset.sum _ fun σ _ =>
    ((reOmega_term_iff hρ σ).2 h).const_mul _)

end Parts

/-! ### Part (b): scores -/

/-- The score of `φ` under the maps of Proposition 3.3(b), in the bases `P_c`, split into the two
parts of `φ`. -/
theorem phi_score_split {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2) (ρ : Fin m → Fin 3 → ℝ)
    (q k k' : Chunked m 7) (x y : ℝ) :
    phiForm m q (torusGroup P ρ x k) (torusGroup P ρ y k') =
      ∑ c, e0omega ((P c)⁻¹.1 *ᵥ q c) (torus7 (fun j => ρ c j * x) *ᵥ ((P c)⁻¹.1 *ᵥ k c))
        (torus7 (fun j => ρ c j * y) *ᵥ ((P c)⁻¹.1 *ᵥ k' c)) +
      ∑ c, reOmega ((P c)⁻¹.1 *ᵥ q c) (torus7 (fun j => ρ c j * x) *ᵥ ((P c)⁻¹.1 *ᵥ k c))
        (torus7 (fun j => ρ c j * y) *ᵥ ((P c)⁻¹.1 *ᵥ k' c)) := by
  simp only [chunkSum_apply, phiT_apply, torusGroup_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← phi_split, ← mem_G2.1 (hP c), mulVec_mulVec (q c), ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mulVec]

/-- **Theorem 3.4(b)**: the score of `φ` is a sum of single-offset functions exactly when the part
that comes from `Re Ω` is. -/
theorem phi_score_iff_reOmega {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) (q k k' : Chunked m 7) :
    ScoreSingleOffset (phiForm m) (torusGroup P ρ) (torusGroup P ρ) (torusGroup P ρ) q k k' ↔
      SingleOffset fun x y : ℝ => ∑ c, reOmega ((P c)⁻¹.1 *ᵥ q c)
        (torus7 (fun j => ρ c j * x) *ᵥ ((P c)⁻¹.1 *ᵥ k c))
        (torus7 (fun j => ρ c j * y) *ᵥ ((P c)⁻¹.1 *ᵥ k' c)) := by
  rw [scoreSingleOffset_iff (torusGroup P ρ).map_zero
    ((relative_iff_stab _ _ _ _).2 (torusGroup_stab hP hρ))]
  simp only [phi_score_split hP]
  have h1 := SingleOffset.sum Finset.univ fun c _ =>
    e0omega_singleOffset (ρ c) ((P c)⁻¹.1 *ᵥ q c) ((P c)⁻¹.1 *ᵥ k c) ((P c)⁻¹.1 *ᵥ k' c)
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using h.sub h1
  · exact fun h => h1.add h

/-- A vector of the chunk `c`, given in the basis `P_c`. -/
lemma inv_mulVec_single (P : Fin m → GL (Fin 7) ℝ) (c d : Fin m) (u : Fin 7 → ℝ) :
    (P d)⁻¹.1 *ᵥ (single c ((P c).1 *ᵥ u) d) = if d = c then u else 0 := by
  by_cases h : d = c
  · subst h
    rw [single_same, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      ite_eq_left rfl]
  · rw [single_ne h, mulVec_zero, ite_eq_right h]

/-- With the inputs `e₁`, `e₂` and `e₄` (or `e₅`) of one chunk, one in each plane, the score is the
real part of `e^{i(ρ₂x + ρ₃y)}` (or of `i e^{i(ρ₂x + ρ₃y)}`). -/
lemma phi_score_basis {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2) (ρ : Fin m → Fin 3 → ℝ)
    (c : Fin m) (w : Fin 7 → ℝ) (x y : ℝ) (h0 : w 0 = 0) :
    phiForm m (single c ((P c).1 *ᵥ Pi.single 1 1))
      (torusGroup P ρ x (single c ((P c).1 *ᵥ Pi.single 2 1)))
      (torusGroup P ρ y (single c ((P c).1 *ᵥ w))) =
        (zc w 2 * phase (ρ c 1) (ρ c 2) x y).re := by
  rw [phi_score_split hP, ← Finset.sum_add_distrib, Finset.sum_eq_single c]
  · simp only [inv_mulVec_single, ite_true]
    rw [e0omega, reOmega, Omega_eq]
    simp only [torus7_zero, zc_torus7, h0]
    have z1 : ∀ k, zc (Pi.single 1 1) k = if k = 0 then 1 else 0 := fun k => by
      fin_cases k <;> simp [zc]
    have z2 : ∀ k, zc (Pi.single 2 1) k = if k = 1 then 1 else 0 := fun k => by
      fin_cases k <;> simp [zc]
    simp only [z1, z2, phase, mul_add, Complex.exp_add]
    simp
    ring
  · intro d _ hd
    simp only [inv_mulVec_single, ite_eq_right hd, mulVec_zero, e0omega, reOmega, Omega_eq]
    simp [zc, omega_eq]
  · simp

/-- If the triple difference of the phase with the rates of one chunk is not zero, some inputs have
a score with a nonzero triple difference. -/
lemma phi_tripleDiff_ne {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2) (ρ : Fin m → Fin 3 → ℝ)
    (c : Fin m) {s : ℝ} (hs : tripleDiff s (phase (ρ c 1) (ρ c 2)) 0 0 ≠ 0) :
    ∃ u v w, tripleDiff s (fun x y : ℝ =>
      phiForm m u (torusGroup P ρ x v) (torusGroup P ρ y w)) 0 0 ≠ 0 := by
  have key : ∀ w : Fin 7 → ℝ, w 0 = 0 → tripleDiff s (fun x y =>
      phiForm m (single c ((P c).1 *ᵥ Pi.single 1 1))
        (torusGroup P ρ x (single c ((P c).1 *ᵥ Pi.single 2 1)))
        (torusGroup P ρ y (single c ((P c).1 *ᵥ w)))) 0 0 =
      (zc w 2 * tripleDiff s (phase (ρ c 1) (ρ c 2)) 0 0).re := fun w hw => by
    simp only [tripleDiff, phi_score_basis hP ρ c w _ _ hw, mul_add, mul_sub, Complex.add_re,
      Complex.sub_re]
  by_cases h4 : (tripleDiff s (phase (ρ c 1) (ρ c 2)) 0 0).re = 0
  · refine ⟨single c ((P c).1 *ᵥ Pi.single 1 1), single c ((P c).1 *ᵥ Pi.single 2 1),
      single c ((P c).1 *ᵥ Pi.single 5 1), ?_⟩
    rw [key _ (by simp)]
    intro h5
    refine hs (Complex.ext h4 ?_)
    simpa [zc] using h5
  · refine ⟨single c ((P c).1 *ᵥ Pi.single 1 1), single c ((P c).1 *ᵥ Pi.single 2 1),
      single c ((P c).1 *ᵥ Pi.single 4 1), ?_⟩
    rw [key _ (by simp)]
    intro h5
    exact h4 (by simpa [zc] using h5)

/-- **Theorem 3.4(b)** for the maps of Proposition 3.3(b): if on some chunk all three rates are
nonzero, the score is not a sum of single-offset functions, for generic inputs. -/
theorem phi_score_generic {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) {c : Fin m}
    (hc : ∀ j, ρ c j ≠ 0) :
    ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (phiForm m) (torusGroup P ρ)
      (torusGroup P ρ) (torusGroup P ρ) q k k' := by
  simp only [scoreSingleOffset_iff (torusGroup P ρ).map_zero
    ((relative_iff_stab _ _ _ _).2 (torusGroup_stab hP hρ))]
  obtain ⟨s, hs⟩ := exists_step (hc 1) (hc 2) fun h => hc 0 (by linarith [hρ c])
  obtain ⟨u, v, w, h⟩ := phi_tripleDiff_ne hP ρ c (hs 0 0)
  exact generic_of_ne s 0 0 h

/-- **Theorem 3.4(b)** for the maps of Proposition 3.3(b): the scores of all inputs are sums of
single-offset functions if and only if on every chunk some rate is zero. -/
theorem phi_score_singleOffset_iff {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) :
    (∀ q k k', ScoreSingleOffset (phiForm m) (torusGroup P ρ) (torusGroup P ρ) (torusGroup P ρ)
      q k k') ↔ ∀ c, ∃ j, ρ c j = 0 := by
  constructor
  · intro h c
    by_contra hc
    push Not at hc
    exact (phi_score_generic hP hρ hc).not_forall h
  · intro h q k k'
    rw [phi_score_iff_reOmega hP hρ]
    exact SingleOffset.sum _ fun c _ => reOmega_singleOffset _ _ _ (hρ c) (h c)

/-- **Theorem 3.4(b)** for an arbitrary bounded relative map of `φ`. It has rates `ρ_c` with sum
zero on every chunk `c`, as in Proposition 3.3(b). If on some chunk no rate is zero, the score is
not a sum of single-offset functions, for generic inputs. If on every chunk some rate is zero, the
score is a sum of single-offset functions, for all inputs. -/
theorem phi_score_dichotomy (A B C : OnePar (Chunked m 7)) (hr : IsRelative (phiForm m) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) :
    ∃ (P : Fin m → GL (Fin 7) ℝ) (ρ : Fin m → Fin 3 → ℝ), (∀ c, P c ∈ G2) ∧
      (∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) ∧
      A = torusGroup P ρ ∧ B = torusGroup P ρ ∧ C = torusGroup P ρ ∧
      ((∃ c, ∀ j, ρ c j ≠ 0) →
        ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (phiForm m) A B C q k k') ∧
      ((∀ c, ∃ j, ρ c j = 0) → ∀ q k k', ScoreSingleOffset (phiForm m) A B C q k k') := by
  obtain ⟨P, ρ, hP, hρ, rfl, rfl, rfl⟩ := (phi_bounded_iff A B C).1 ⟨hr, hA, hB, hC⟩
  exact ⟨P, ρ, hP, hρ, rfl, rfl, rfl, fun ⟨c, hc⟩ => phi_score_generic hP hρ hc,
    (phi_score_singleOffset_iff hP hρ).2⟩

/-! ### The weights of the two forms

After Theorem 3.4 the paper says that what matters is the weights of the representation the form
lives on: the determinant has no nonzero term with three nonzero weights, and the 3-form has one
exactly when some chunk has three nonzero rates. -/

/-- The determinant has no nonzero term with three nonzero weights, for the generator `X` of any
bounded relative map. -/
theorem det_not_hasEscapingTerm {X : Chunked m 3 →L[ℝ] Chunked m 3}
    (hr : IsRelative (detForm m) (OnePar.exp X) (OnePar.exp X) (OnePar.exp X))
    (hb : BoundedMap (OnePar.exp X)) : ¬ HasEscapingTerm (detForm m) X :=
  (singleOffset_iff_weights ((relative_iff_stab _ _ _ _).1 hr) hb).1 fun q k k' =>
    det_score_singleOffset _ _ _ hr hb hb hb q k k'

/-- The 3-form has a nonzero term with three nonzero weights if and only if on some chunk all three
rates are nonzero. Here `X` is the generator of the map of Proposition 3.3(b). -/
theorem phi_hasEscapingTerm_iff {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0)
    {X : Chunked m 7 →L[ℝ] Chunked m 7} (hX : OnePar.exp X = torusGroup P ρ) :
    HasEscapingTerm (phiForm m) X ↔ ∃ c, ∀ j, ρ c j ≠ 0 := by
  have h1 := singleOffset_iff_weights (T := phiForm m) (X := X)
    (by have := torusGroup_stab hP hρ; rw [← hX] at this; exact this)
    (by have := torusGroup_bounded P ρ; rw [← hX] at this; exact this)
  rw [hX, phi_score_singleOffset_iff hP hρ] at h1
  rw [← not_iff_not, ← h1]
  push Not
  rfl

end RotationsNotOrientation
