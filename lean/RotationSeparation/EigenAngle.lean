/-
"How many points can a rotation separate?", eigen-angles of the rotations of `H₃(K)`: the
eigen-angle bound (Lemmas 3.1 and 8.1), the short torus parameter (Lemmas 6.5 and 8.3), four
orthonormal points (Proposition 9.4), and the path from the identity to a rotation.

An eigen-angle is defined without a complexification: `e^{iΘ}` is an eigenvalue of `g` on `V ⊗ ℂ`
with the eigenvector `x + i y` when `g x = cos Θ x - sin Θ y` and `g y = sin Θ x + cos Θ y`.
-/
import RotationSeparation.Main

namespace RotationSeparation

open Finset MeasureTheory Filter Topology

variable {K : Alg} {k n : ℕ} {L : ℝ}

/-- `Θ` is an eigen-angle of `g`: `e^{iΘ}` is an eigenvalue of `g` on `V ⊗ ℂ`, with the eigenvector
`x + i y`. -/
def IsEigenAngle (g : AutJ K) (Θ : ℝ) : Prop := ∃ x ∈ VJ K, ∃ y ∈ VJ K, (x ≠ 0 ∨ y ≠ 0) ∧
  g x = Real.cos Θ • x - Real.sin Θ • y ∧ g y = Real.sin Θ • x + Real.cos Θ • y

lemma circ_eq_iff {a b : ℝ} : circ a = circ b ↔ ∃ N : ℤ, a = b + 2 * Real.pi * N := by
  have hc : ∀ x : ℝ, circ x = Complex.exp (x * Complex.I) := fun x => by
    refine Complex.ext ?_ ?_
    · rw [circ_re, Complex.exp_ofReal_mul_I_re]
    · rw [circ_im, Complex.exp_ofReal_mul_I_im]
  rw [hc, hc, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun N => ?_
  constructor
  · intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  · intro h
    rw [h]; push_cast; ring

lemma circ_eq_one_iff {a : ℝ} : circ a = 1 ↔ ∃ N : ℤ, a = 2 * Real.pi * N := by
  rw [← circ_zero, circ_eq_iff]; simp

lemma circ_eq_add (a : ℝ) : circ a = Real.cos a + Real.sin a * Complex.I := by
  refine Complex.ext ?_ ?_ <;>
    simp [circ_re, circ_im, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma co_zero (w : Pl) : co w (0 : H3 K).1 = 0 := by
  have := co_smul w 0 (0 : H3 K).1
  rw [zero_smul, zero_smul] at this; exact this

lemma ang_neg (w : Pl) (t : Fin 4 → ℝ) : ang w (-t) = -ang w t := by
  simpa using ang_smul w (-1) t

lemma IsEigenAngle.neg {g : AutJ K} {Θ : ℝ} (hg : IsEigenAngle g Θ) : IsEigenAngle g (-Θ) := by
  obtain ⟨x, hx, y, hy, h0, h1, h2⟩ := hg
  have h3 : g (-y) = -g y := g.1.map_neg y
  refine ⟨x, hx, -y, (VJ K).neg_mem hy, h0.imp id neg_ne_zero.2, ?_, ?_⟩
  · rw [Real.cos_neg, Real.sin_neg, h1]; module
  · rw [Real.cos_neg, Real.sin_neg, h3, h2]; module

lemma IsEigenAngle.conj {g : AutJ K} {Θ : ℝ} (h : AutJ K) (hg : IsEigenAngle g Θ) :
    IsEigenAngle (h * g * h⁻¹) Θ := by
  obtain ⟨x, hx, y, hy, h0, h1, h2⟩ := hg
  have e : ∀ z, (h * g * h⁻¹) (h z) = h (g z) := fun z => by
    change h (g (h⁻¹ (h z))) = _
    rw [AutJ.inv_apply]
  have hz : ∀ z : H3 K, z ≠ 0 → h z ≠ 0 := fun z hz hh => hz (h.1.map_eq_zero_iff.1 hh)
  refine ⟨h x, (mem_VJ.2 (by rw [AutJ.tr_map]; exact hx)), h y,
    (mem_VJ.2 (by rw [AutJ.tr_map]; exact hy)), h0.imp (hz x) (hz y), ?_, ?_⟩
  · rw [e, h1, AutJ.map_sub, AutJ.map_smul, AutJ.map_smul]
  · rw [e, h2, AutJ.map_add, AutJ.map_smul, AutJ.map_smul]

lemma isEigenAngle_conj_iff {g : AutJ K} (h : AutJ K) {Θ : ℝ} :
    IsEigenAngle (h * g * h⁻¹) Θ ↔ IsEigenAngle g Θ := by
  refine ⟨fun hg => ?_, fun hg => hg.conj h⟩
  have := hg.conj h⁻¹
  rwa [show h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g by group] at this

lemma co_sub_smul (w : Pl) (x y : H3 K) (a b : ℝ) :
    co w (a • x - b • y : H3 K).1 = a * co w x.1 - b * co w y.1 := by
  change co w (a • x.1 - b • y.1) = _
  rw [sub_eq_add_neg, ← neg_smul, co_add, co_smul, co_smul, Complex.real_smul, Complex.real_smul]
  push_cast; ring

lemma co_add_smul (w : Pl) (x y : H3 K) (a b : ℝ) :
    co w (a • x + b • y : H3 K).1 = a * co w x.1 + b * co w y.1 := by
  change co w (a • x.1 + b • y.1) = _
  rw [co_add, co_smul, co_smul, Complex.real_smul, Complex.real_smul]

lemma dg_sub_smul (i : Fin 3) (x y : H3 K) (a b : ℝ) :
    dg (a • x - b • y : H3 K).1 i = a * dg x.1 i - b * dg y.1 i := by
  change dg (a • x.1 - b • y.1) i = _
  rw [sub_eq_add_neg, ← neg_smul, dg_add, dg_smul, dg_smul]; ring

lemma dg_add_smul (i : Fin 3) (x y : H3 K) (a b : ℝ) :
    dg (a • x + b • y : H3 K).1 i = a * dg x.1 i + b * dg y.1 i := by
  change dg (a • x.1 + b • y.1) i = _
  rw [dg_add, dg_smul, dg_smul]

/-- The eigen-angles of `exp(t)` are `0` and the angles `± ⟨ω, t⟩` of the turning planes, up to
multiples of `2π`. -/
theorem isEigenAngle_torAut {t : Fin 4 → ℝ} {Θ : ℝ} : IsEigenAngle (torAut K t) Θ ↔
    (∃ N : ℤ, Θ = 2 * Real.pi * N) ∨
      ∃ w ∈ planes K, ∃ N : ℤ, ang w t = Θ + 2 * Real.pi * N ∨ ang w t = -Θ + 2 * Real.pi * N := by
  constructor
  · rintro ⟨x, hx, y, hy, h0, h1, h2⟩
    by_cases hd : dg x.1 = 0 ∧ dg y.1 = 0
    · right
      have hw : ∃ w, co w x.1 ≠ 0 ∨ co w y.1 ≠ 0 := by
        by_contra hc
        push Not at hc
        rcases h0 with h0 | h0
        · exact h0 (H3.ext_coord (by rw [hd.1]; rfl) fun w => by
            rw [(hc w).1, co_zero])
        · exact h0 (H3.ext_coord (by rw [hd.2]; rfl) fun w => by
            rw [(hc w).2, co_zero])
      obtain ⟨w, hw⟩ := hw
      have hwK : w ∈ planes K := by
        by_contra h
        rcases hw with hw | hw
        · exact hw (co_eq_zero x.2 h)
        · exact hw (co_eq_zero y.2 h)
      have e1 := congrArg (fun z : H3 K => co w z.1) h1
      have e2 := congrArg (fun z : H3 K => co w z.1) h2
      simp only [torAut_apply, co_torM, co_sub_smul, co_add_smul] at e1 e2
      set X := co w x.1
      set Y := co w y.1
      have hcp := circ_eq_add Θ
      have hcm : circ (-Θ) = Real.cos Θ - Real.sin Θ * Complex.I := by
        rw [circ_eq_add, Real.cos_neg, Real.sin_neg]; push_cast; ring
      have p1 : (circ (ang w t) - circ Θ) * (X + Complex.I * Y) = 0 := by
        rw [hcp]; linear_combination e1 + Complex.I * e2 - Real.sin Θ * Y * Complex.I_sq
      have p2 : (circ (ang w t) - circ (-Θ)) * (X - Complex.I * Y) = 0 := by
        rw [hcm]; linear_combination e1 - Complex.I * e2 - Real.sin Θ * Y * Complex.I_sq
      refine ⟨w, hwK, ?_⟩
      by_cases h3 : X + Complex.I * Y = 0
      · have h4 : X - Complex.I * Y ≠ 0 := fun h4 => by
          have hX : X = 0 := by linear_combination (h3 + h4) / 2
          have hY : Y = 0 := by
            have : Complex.I * Y = 0 := by linear_combination (h3 - h4) / 2
            exact (mul_eq_zero.1 this).resolve_left Complex.I_ne_zero
          rcases hw with hw | hw
          · exact hw hX
          · exact hw hY
        obtain ⟨N, hN⟩ := circ_eq_iff.1 (sub_eq_zero.1 ((mul_eq_zero.1 p2).resolve_right h4))
        exact ⟨N, Or.inr hN⟩
      · obtain ⟨N, hN⟩ := circ_eq_iff.1 (sub_eq_zero.1 ((mul_eq_zero.1 p1).resolve_right h3))
        exact ⟨N, Or.inl hN⟩
    · left
      have hi : ∃ i, dg x.1 i ≠ 0 ∨ dg y.1 i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hd ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
      obtain ⟨i, hi⟩ := hi
      have e1 := congrArg (fun z : H3 K => dg z.1 i) h1
      have e2 := congrArg (fun z : H3 K => dg z.1 i) h2
      simp only [torAut_apply, dg_torM, dg_sub_smul, dg_add_smul] at e1 e2
      set X := dg x.1 i
      set Y := dg y.1 i
      have hs := Real.sin_sq_add_cos_sq Θ
      have hc : (1 - Real.cos Θ) * (X ^ 2 + Y ^ 2) = 0 := by linear_combination X * e1 + Y * e2
      have hpos : X ^ 2 + Y ^ 2 ≠ 0 := by
        rcases hi with hi | hi <;> positivity
      have h3 : Real.cos Θ = 1 := by linarith [(mul_eq_zero.1 hc).resolve_right hpos]
      obtain ⟨N, hN⟩ := (Real.cos_eq_one_iff _).1 h3
      exact ⟨N, by linarith⟩
  · rintro (⟨N, rfl⟩ | ⟨w, hw, N, h⟩)
    · have hc : Real.cos (2 * Real.pi * N) = 1 := (Real.cos_eq_one_iff _).2 ⟨N, by ring⟩
      have hs : Real.sin (2 * Real.pi * N) = 0 := by
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * N)
        rw [hc] at this; nlinarith
      set x : H3 K := elt ![1, -1, 0] 0 fun _ _ => rfl with hx
      have hx1 : x.1 = bld ![1, -1, 0] 0 := rfl
      have hxV : x ∈ VJ K := by
        rw [mem_VJ, tr_eq, hx1, dg_bld]; simp [Fin.sum_univ_three]
      have hx0 : x ≠ 0 := fun h => by
        have h1 := congrFun (congrArg (fun z : H3 K => dg z.1) h) 0
        simp only [hx1, dg_bld] at h1
        have h2 : dg (0 : H3 K).1 0 = 0 := rfl
        rw [h2] at h1; simp at h1
      refine ⟨x, hxV, 0, (VJ K).zero_mem, Or.inl hx0, ?_, ?_⟩
      · rw [hc, hs, one_smul, zero_smul, sub_zero]
        refine H3.ext_coord (dg_torM t x) fun v => ?_
        rw [torAut_apply, co_torM, hx1, co_bld]; simp
      · rw [hc, hs, zero_smul, one_smul, add_zero]; exact (torAut K t).1.map_zero
    · -- the plane `w` itself
      have key : ∀ Θ' : ℝ, ∀ N : ℤ, ang w t = Θ' + 2 * Real.pi * N →
          (torAut K t (unitP ⟨w, hw⟩ 1) = Real.cos Θ' • unitP ⟨w, hw⟩ 1 +
              Real.sin Θ' • unitP ⟨w, hw⟩ Complex.I) ∧
            (torAut K t (unitP ⟨w, hw⟩ Complex.I) = -Real.sin Θ' • unitP ⟨w, hw⟩ 1 +
              Real.cos Θ' • unitP ⟨w, hw⟩ Complex.I) := by
        intro Θ' N hN
        have hcirc : circ (ang w t) = circ Θ' := circ_eq_iff.2 ⟨N, hN⟩
        have hu : ∀ ζ : ℂ, dg (unitP ⟨w, hw⟩ ζ : H3 K).1 = 0 := fun ζ => dg_bld _ _
        have hv : ∀ (ζ : ℂ) (v : Pl),
            co v (unitP ⟨w, hw⟩ ζ : H3 K).1 = (Pi.single w ζ : Pl → ℂ) v :=
          fun ζ v => co_bld _ _ v
        constructor <;>
        · refine H3.ext_coord (funext fun i => ?_) fun v => ?_
          · rw [torAut_apply, dg_torM, hu, dg_add_smul, hu, hu]; simp
          · rw [torAut_apply, co_torM, hv, co_add_smul, hv, hv]
            by_cases hvw : v = w
            · subst hvw
              rw [Pi.single_eq_same, Pi.single_eq_same, hcirc, circ_eq_add]
              push_cast
              first
              | linear_combination Complex.sin Θ' * Complex.I_sq
              | linear_combination
            · rw [Pi.single_eq_of_ne hvw, Pi.single_eq_of_ne hvw]; simp
      have hV : ∀ ζ : ℂ, (unitP ⟨w, hw⟩ ζ : H3 K) ∈ VJ K := fun ζ => by
        have : dg (unitP ⟨w, hw⟩ ζ : H3 K).1 = 0 := dg_bld _ _
        rw [mem_VJ, tr_eq, this]; simp
      have hne : (unitP ⟨w, hw⟩ 1 : H3 K) ≠ 0 := fun h => by
        have h1 := congrArg (fun z : H3 K => co w z.1) h
        have h2 : co w (unitP ⟨w, hw⟩ 1 : H3 K).1 = (Pi.single w 1 : Pl → ℂ) w := co_bld _ _ w
        simp only [h2, co_zero, Pi.single_eq_same] at h1
        exact one_ne_zero h1
      rcases h with h | h
      · obtain ⟨k1, k2⟩ := key Θ N h
        refine ⟨_, hV 1, -unitP ⟨w, hw⟩ Complex.I, (VJ K).neg_mem (hV _), Or.inl hne, ?_, ?_⟩
        · rw [k1]; simp
        · have : torAut K t (-unitP ⟨w, hw⟩ Complex.I) = -torAut K t (unitP ⟨w, hw⟩ Complex.I) :=
            (torAut K t).1.map_neg _
          rw [this, k2]; module
      · obtain ⟨k1, k2⟩ := key (-Θ) N h
        rw [Real.cos_neg, Real.sin_neg, neg_neg] at k2
        rw [Real.cos_neg, Real.sin_neg] at k1
        refine ⟨_, hV 1, unitP ⟨w, hw⟩ Complex.I, hV _, Or.inl hne, ?_, k2⟩
        rw [k1]; module

/-! ### Lemmas 3.1 and 8.1 -/

/-- The trace of `g` on `V`, from its defect. -/
lemma trace_onV (g : AutJ K) :
    LinearMap.trace ℝ (VJ K) (onV g) = K.n * (1 - defectJ g) := by
  have hn := n_pos K
  rw [defectJ]; field_simp; ring

lemma trace_onV_torAut (h : AutJ K) (t : Fin 4 → ℝ) :
    LinearMap.trace ℝ (VJ K) (onV (h * torAut K t * h⁻¹)) =
      2 + ∑ w ∈ planes K, 2 * Real.cos (ang w t) := by
  have hn := n_pos K
  rw [trace_onV, defectJ_conj, defectJ_torAut, defT]; field_simp; ring

lemma eq_zero_of_mem_Icc {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi) {N : ℤ}
    (hN : Θ = 2 * Real.pi * N) : Θ = 0 := by
  have hpi := Real.pi_pos
  have h1 : (N : ℝ) < 1 := by nlinarith [hΘ.2]
  have h2 : (-1 : ℝ) < N := by nlinarith [hΘ.1]
  have h3 : N = 0 := by
    have h1' : N < 1 := by exact_mod_cast h1
    have h2' : -1 < N := by exact_mod_cast h2
    omega
  rw [hN, h3]; simp

/-- **Lemma 8.1 (Eigen-angle bound, all three algebras)**; for `K = ℂ`, `d = 2`, it is
**Lemma 3.1**: if `Θ ∈ [0, π]` is an eigen-angle of the rotation `g` of `H₃(K)`, then
`tr(g|_V) ≤ d + 2 d cos (Θ/2) + 2 cos Θ`. -/
theorem trace_le_of_eigenAngle {g : AutJ K} (hg : IsRot g) {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi)
    (he : IsEigenAngle g Θ) : LinearMap.trace ℝ (VJ K) (onV g) ≤
      K.d + 2 * K.d * Real.cos (Θ / 2) + 2 * Real.cos Θ := by
  obtain ⟨h, t, ht, rfl⟩ := hg
  rw [trace_onV_torAut]
  rw [isEigenAngle_conj_iff, isEigenAngle_torAut] at he
  rcases he with ⟨N, hN⟩ | ⟨w, hw, N, hN | hN⟩
  · rw [eq_zero_of_mem_Icc hΘ hN, zero_div, Real.cos_zero]
    have h4 : ∑ w ∈ planes K, 2 * Real.cos (ang w t) ≤ ∑ w ∈ planes K, (2 : ℝ) :=
      sum_le_sum fun w _ => by linarith [Real.cos_le_one (ang w t)]
    rw [sum_const, nsmul_eq_mul] at h4
    have h5 : 2 * (#(planes K) : ℝ) = 3 * K.d := by exact_mod_cast card_planes K
    linarith
  · exact trace_le hw hΘ N hN
  · have := trace_le (t := -t) hw hΘ (-N) (by rw [ang_neg, hN]; push_cast; ring)
    simpa only [ang_neg, Real.cos_neg] using this

/-- Lemmas 3.1 and 8.1: the bound is the trace of the reference rotation `r_{Θ/2}`, that is
`Δ(g) ≥ Δ_{Θ/2}`. -/
theorem Dref_le_defect {g : AutJ K} (hg : IsRot g) {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi)
    (h : IsEigenAngle g Θ) : Dref K.d (Θ / 2) ≤ defectJ g := by
  have h1 := trace_le_of_eigenAngle hg hΘ h
  have hn := n_pos K
  have hn' : (K.n : ℝ) = 3 * K.d + 2 := by rw [Alg.n]; push_cast; ring
  rw [trace_onV] at h1
  rw [Dref, show 2 * (Θ / 2) = Θ by ring, ← hn', div_le_iff₀ hn]
  nlinarith

/-- Lemmas 3.1 and 8.1, the case of equality: if `Θ < π` and `tr(g|_V)` has the largest value,
every eigen-angle of `g` is `0`, `±Θ/2` or `±Θ`, up to a multiple of `2π`. -/
theorem eigenAngles_of_trace_eq {g : AutJ K} (hg : IsRot g) {Θ : ℝ} (hΘ : Θ ∈ Set.Ico 0 Real.pi)
    (he : IsEigenAngle g Θ) (htr : LinearMap.trace ℝ (VJ K) (onV g) =
      K.d + 2 * K.d * Real.cos (Θ / 2) + 2 * Real.cos Θ) {θ : ℝ} (hθ : IsEigenAngle g θ) :
    ∃ M : ℤ, ∃ ψ ∈ ({0, Θ / 2, -(Θ / 2), Θ, -Θ} : Set ℝ), θ = ψ + 2 * Real.pi * M := by
  obtain ⟨h, t, ht, rfl⟩ := hg
  rw [trace_onV_torAut] at htr
  have key : ∀ w ∈ planes K, ∃ M : ℤ, ∃ ψ ∈ ({0, Θ / 2, -(Θ / 2), Θ, -Θ} : Set ℝ),
      ang w t = ψ + 2 * Real.pi * M := by
    rw [isEigenAngle_conj_iff, isEigenAngle_torAut] at he
    rcases he with ⟨N, hN⟩ | ⟨w, hw, N, hN | hN⟩
    · have h0 := eq_zero_of_mem_Icc ⟨hΘ.1, hΘ.2.le⟩ hN
      rw [h0, zero_div, Real.cos_zero] at htr
      have h5 : 2 * (#(planes K) : ℝ) = 3 * K.d := by exact_mod_cast card_planes K
      have h6 : ∑ w ∈ planes K, (1 - Real.cos (ang w t)) = 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
        rw [← mul_sum] at htr; linarith
      intro v hv
      have h7 := (sum_eq_zero_iff_of_nonneg fun w _ => by
        linarith [Real.cos_le_one (ang w t)]).1 h6 v hv
      obtain ⟨M, hM⟩ := (Real.cos_eq_one_iff _).1 (by linarith : Real.cos (ang v t) = 1)
      exact ⟨M, 0, by simp, by rw [← hM]; ring⟩
    · exact angles_of_trace_eq hw hΘ N hN htr
    · intro v hv
      obtain ⟨M, ψ, hψ, h1⟩ := angles_of_trace_eq (t := -t) hw hΘ (-N)
        (by rw [ang_neg, hN]; push_cast; ring)
        (by simpa only [ang_neg, Real.cos_neg] using htr) v hv
      refine ⟨-M, -ψ, ?_, by rw [ang_neg] at h1; push_cast; linarith⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ ⊢
      rcases hψ with rfl | rfl | rfl | rfl | rfl <;> simp
  rw [isEigenAngle_conj_iff, isEigenAngle_torAut] at hθ
  rcases hθ with ⟨N, hN⟩ | ⟨w, hw, N, hN | hN⟩
  · exact ⟨N, 0, by simp, by rw [hN]; ring⟩
  · obtain ⟨M, ψ, hψ, h1⟩ := key w hw
    exact ⟨M - N, ψ, hψ, by push_cast; linarith⟩
  · obtain ⟨M, ψ, hψ, h1⟩ := key w hw
    refine ⟨N - M, -ψ, ?_, by push_cast; linarith⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ ⊢
    rcases hψ with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Lemmas 3.1 and 8.1, the last statement: if `Δ(g) ≤ Δ_φ`, `0 ≤ φ ≤ π/2`, every eigen-angle
`θ ∈ [-π, π]` of `g` has `|θ| ≤ 2 φ`. -/
theorem abs_eigenAngle_le {g : AutJ K} (hg : IsRot g) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2))
    (hd : defectJ g ≤ Dref K.d φ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi)
    (h : IsEigenAngle g θ) : |θ| ≤ 2 * φ := by
  have h1 : IsEigenAngle g |θ| := by
    rcases abs_choice θ with h2 | h2 <;> rw [h2]
    · exact h
    · exact h.neg
  have h2 : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg _, abs_le.2 hθ⟩
  have h3 := (Dref_le_defect hg h2 h1).trans hd
  have h4 := ((strictMonoOn_Dref K.d).le_iff_le
    ⟨by linarith [h2.1], by linarith [h2.2]⟩ hφ).1 h3
  linarith

/-! ### Lemmas 6.5 and 8.3 -/

lemma torAut_congr {t t' : Fin 4 → ℝ}
    (h : ∀ w ∈ planes K, ∃ N : ℤ, ang w t = ang w t' + 2 * Real.pi * N) :
    torAut K t = torAut K t' := by
  refine Subtype.ext (LinearEquiv.ext fun x => H3.ext_coord ?_ fun w => ?_)
  · change dg (torM t x.1) = dg (torM t' x.1)
    rw [dg_torM, dg_torM]
  · change co w (torM t x.1) = co w (torM t' x.1)
    rw [co_torM, co_torM]
    by_cases hw : w ∈ planes K
    · rw [circ_eq_iff.2 (h w hw)]
    · rw [co_eq_zero x.2 hw, mul_zero, mul_zero]

/-- **Lemma 8.3 (Short torus parameter, all three algebras)**; for `K = ℂ` it is **Lemma 6.5**
(`Δ(g) < 2/9`, `|t|² ≤ (4 π² / 3) Δ(g)`): if `N Δ(g) < 16/9`, `N = 3 d + 2`, then `g` is
conjugate to `exp(t)` with `|t|² ≤ (π² N / (d + 4)) Δ(g)`. -/
theorem exists_short_torus {g : AutJ K} (hg : IsRot g) (hd : K.n * defectJ g < 16 / 9) :
    ∃ h : AutJ K, ∃ t ∈ torus K, g = h * torAut K t * h⁻¹ ∧
      nsq t ≤ Real.pi ^ 2 * K.n / (K.d + 4) * defectJ g := by
  obtain ⟨h, t, ht, rfl⟩ := hg
  rw [defectJ_conj, defectJ_torAut] at hd ⊢
  obtain ⟨t', ht', h1, h2⟩ := short_torus hd
  exact ⟨h, t', ht', by rw [torAut_congr h1], h2⟩

/-! ### Proposition 9.4 -/

/-- **Proposition 9.4 (Four orthonormal points)**: if `x, g x, g² x, g³ x` are orthonormal for a
unit vector `x` of `V`, the rotation `g` has an eigen-angle `θ ∈ [-π, π]` with `|θ| ≥ 3π/4`, and
`Δ(g) ≥ Δ_{3π/8}`. The values `0.73543`, `0.59662`, `0.51120` are in
`Dref_three_pi_div_eight_values`. -/
theorem four_orthonormal_points {g : AutJ K} (hg : IsRot g) {x : H3 K} (hx : IsUnitV x)
    (h : gramJ 4 g x = 1) :
    (∃ θ ∈ Set.Icc (-Real.pi) Real.pi, IsEigenAngle g θ ∧ 3 * Real.pi / 4 ≤ |θ|) ∧
      Dref K.d (3 * Real.pi / 8) ≤ defectJ g := by
  obtain ⟨u, t, ht, rfl⟩ := hg
  rw [gramJ_isRot u t hx] at h
  obtain ⟨⟨w, hw, h1⟩, h2⟩ := four_orthonormal (isMass_massV (hx.map u⁻¹)) h
  obtain ⟨⟨N, hN⟩, h3⟩ := rep_spec (ang w t)
  refine ⟨⟨rep (ang w t), abs_le.1 h3, ?_, h1⟩, by rw [defectJ_conj, defectJ_torAut]; exact h2⟩
  rw [isEigenAngle_conj_iff, isEigenAngle_torAut]
  exact Or.inr ⟨w, hw, N, Or.inl hN⟩

/-! ### The identity component -/

/-- `g` is joined to the identity by a path of automorphisms, continuous at every point of
`H₃(K)`. -/
def InIdentityComponent (g : AutJ K) : Prop :=
  ∃ γ : ℝ → AutJ K, γ 0 = 1 ∧ γ 1 = g ∧ ∀ x, Continuous fun s => γ s x

/-- Every rotation in the sense of `IsRot` is in the identity component of the automorphism group
of `H₃(K)`. -/
theorem IsRot.path {g : AutJ K} (hg : IsRot g) : InIdentityComponent g := by
  obtain ⟨h, t, -, rfl⟩ := hg
  refine ⟨fun s => h * torAut K (s • t) * h⁻¹, by simp [torAut_zero], by simp, fun x => ?_⟩
  have h1 : Continuous h.1 := (h.1 : H3 K →ₗ[ℝ] H3 K).continuous_of_finiteDimensional
  refine h1.comp ?_
  set y := h⁻¹ x
  have h2 : Continuous (coordEquiv K).symm := by
    let f : (Fin 3 → ℝ) × (planes K → ℂ) →ₗ[ℝ] H3 K := (coordEquiv K).symm.toLinearMap
    exact f.continuous_of_finiteDimensional
  have h3 : ∀ s : ℝ, torAut K (s • t) y =
      (coordEquiv K).symm (dg y.1, fun w => circ (s * ang w.1 t) * co w.1 y.1) := fun s => by
    rw [LinearEquiv.eq_symm_apply]
    refine Prod.ext (dg_torM _ y) (funext fun w => ?_)
    change co w.1 (torM _ y.1) = _
    rw [co_torM, ang_smul]
  change Continuous fun s : ℝ => torAut K (s • t) y
  simp only [h3]
  refine h2.comp (continuous_const.prodMk (continuous_pi fun w => ?_))
  exact (continuous_circ.comp (continuous_id.mul continuous_const)).mul continuous_const

end RotationSeparation
