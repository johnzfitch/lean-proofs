/-
Section 1: a single frame `U(n, ℓ)` satisfying both transport laws exists near a point
exactly when the curvature vanishes near that point.
-/
import RotationDilationShear.Holonomy

namespace RotationDilationShear

open Filter Topology Asymptotics Set

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `U` is a frame for both laws near `p`: it is invertible, `∂ₙ U = U Vₙ` and
`∂ₗ U = U Vₗ`. This is eq. `velocities` with one `U`. -/
structure IsFrame (Vn Vl : ℝ × ℝ → 𝔸) (p : ℝ × ℝ) (U : ℝ × ℝ → 𝔸) : Prop where
  isUnit : ∀ᶠ q in 𝓝 p, IsUnit (U q)
  deriv_n : ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => U (s, q.2)) (U q * Vn q) q.1
  deriv_l : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => U (q.1, t)) (U q * Vl q) q.2

/-- A frame for both laws forces the curvature to vanish: the two orders of transport
are both `U(p)⁻¹ U(q)`. -/
theorem IsFrame.curvature_eq_zero {Vn Vl : ℝ × ℝ → 𝔸} {p : ℝ × ℝ} {U : ℝ × ℝ → 𝔸}
    (h : IsFrame Vn Vl p U) (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    curvature Vn Vl p = 0 := by
  let A : ℝ → ℝ → 𝔸 := fun ε η => Ring.inverse (U (p + (0, η))) * U (p + (ε, η))
  let B : ℝ → ℝ → 𝔸 := fun ε η => Ring.inverse (U (p + (ε, 0))) * U (p + (ε, η))
  have t1 : Tendsto (fun q : ℝ × ℝ => p + q) (𝓝 0) (𝓝 p) := by
    have : Continuous fun q : ℝ × ℝ => p + q := by fun_prop
    simpa using this.tendsto 0
  have t2 : Tendsto (fun q : ℝ × ℝ => p + q.swap) (𝓝 0) (𝓝 p) := by
    have : Continuous fun q : ℝ × ℝ => p + q.swap := by fun_prop
    simpa using this.tendsto 0
  have t3 : Tendsto (fun q : ℝ × ℝ => p + (0, q.2)) (𝓝 0) (𝓝 p) := by
    have : Continuous fun q : ℝ × ℝ => p + ((0, q.2) : ℝ × ℝ) := by fun_prop
    exact this.tendsto' _ _ (by ext <;> simp)
  have t4 : Tendsto (fun q : ℝ × ℝ => p + (q.2, 0)) (𝓝 0) (𝓝 p) := by
    have : Continuous fun q : ℝ × ℝ => p + ((q.2, 0) : ℝ × ℝ) := by fun_prop
    exact this.tendsto' _ _ (by ext <;> simp)
  have t5 : Tendsto (fun q : ℝ × ℝ => p + (q.1, 0)) (𝓝 0) (𝓝 p) := by
    have : Continuous fun q : ℝ × ℝ => p + ((q.1, 0) : ℝ × ℝ) := by fun_prop
    exact this.tendsto' _ _ (by ext <;> simp)
  have hT : Transports Vn Vl p A B := by
    refine ⟨⟨(t3.eventually h.isUnit).mono fun q hq => Ring.inverse_mul_cancel _ hq,
        (t1.eventually h.deriv_n).mono fun q hq => ?_⟩,
      ⟨(t4.eventually h.isUnit).mono fun q hq => Ring.inverse_mul_cancel _ hq,
        (t2.eventually h.deriv_l).mono fun q hq => ?_⟩⟩
    · have h1 : HasDerivAt (fun s => p.1 + s) 1 q.1 := (hasDerivAt_id q.1).const_add p.1
      have h2 := HasDerivAt.scomp (h := fun s => p.1 + s)
        (g₁ := fun s => U (s, (p + q).2)) q.1 (by simpa using hq) h1
      have h3 := h2.const_mul (Ring.inverse (U (p + (0, q.2))))
      simpa [A, Function.comp_def, Prod.add_def, mul_assoc] using h3
    · have h1 : HasDerivAt (fun s => p.2 + s) 1 q.1 := (hasDerivAt_id q.1).const_add p.2
      have h2 := HasDerivAt.scomp (h := fun s => p.2 + s)
        (g₁ := fun t => U ((p + q.swap).1, t)) q.1 (by simpa using hq) h1
      have h3 := h2.const_mul (Ring.inverse (U (p + (q.2, 0))))
      simpa [B, Function.comp_def, Prod.add_def, mul_assoc] using h3
  rw [hT.commutation_diagnostic hn hl]
  have hzero : (fun q => viaN A B q - viaL A B q) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [t3.eventually h.isUnit, t5.eventually h.isUnit] with q h3 h5
    have hp : p + ((0, 0) : ℝ × ℝ) = p := by simp
    have e1 : viaN A B q = Ring.inverse (U p) * U (p + q) := by
      simp only [viaN, A, B, hp]
      rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ h5]
    have e2 : viaL A B q = Ring.inverse (U p) * U (p + q) := by
      simp only [viaL, A, B, hp]
      rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ h3]
    rw [e1, e2, sub_self]
  exact (isLittleO_zero _ _).congr' hzero.symm EventuallyEq.rfl

/-- The first-order expansion of a `C¹` field in the second variable is uniform in the
first variable over a compact interval. -/
private lemma uniform_expansion {W : ℝ × ℝ → 𝔸} {r t c : ℝ} (hc : 0 < c)
    (hW : ∀ s ∈ Icc (-r) r, ContDiffAt ℝ 1 W (s, t)) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-r) r,
      ‖W (s, t + h) - W (s, t) - h • fderiv ℝ W (s, t) (0, 1)‖ ≤ c * |h| ∧
      ‖W (s, t + h) - W (s, t)‖ ≤ c := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s₀ hs₀ => ?_
  have hd := hW s₀ hs₀
  have c1 : Tendsto (fun z : ℝ × ℝ => ((z.2, t + z.1) : ℝ × ℝ)) (𝓝 (0, s₀)) (𝓝 (s₀, t)) := by
    have : Continuous fun z : ℝ × ℝ => ((z.2, t + z.1) : ℝ × ℝ) := by fun_prop
    simpa using this.tendsto (0, s₀)
  have c2 : Tendsto (fun z : ℝ × ℝ => ((z.2, t) : ℝ × ℝ)) (𝓝 (0, s₀)) (𝓝 (s₀, t)) := by
    have : Continuous fun z : ℝ × ℝ => ((z.2, t) : ℝ × ℝ) := by fun_prop
    simpa using this.tendsto (0, s₀)
  have h1 := (hd.hasStrictFDerivAt one_ne_zero).isLittleO.def (half_pos hc)
  have h2 := (c1.prodMk_nhds c2).eventually h1
  have h3 : ContinuousAt (fderiv ℝ W) (s₀, t) :=
    (hd.fderiv_right (m := 0) le_rfl).continuousAt
  have h4 : ∀ᶠ z in 𝓝 ((0 : ℝ), s₀), ‖fderiv ℝ W (z.2, t) - fderiv ℝ W (s₀, t)‖ ≤ c / 2 := by
    have := ((h3.tendsto.comp c2).sub_const (fderiv ℝ W (s₀, t))).norm
    simp only [sub_self, norm_zero] at this
    exact (this.eventually (Iio_mem_nhds (half_pos hc))).mono fun z hz => le_of_lt hz
  have h5 : ∀ᶠ z in 𝓝 ((0 : ℝ), s₀), ‖W (z.2, t + z.1) - W (z.2, t)‖ ≤ c := by
    have := ((hd.continuousAt.tendsto.comp c1).sub (hd.continuousAt.tendsto.comp c2)).norm
    simp only [sub_self, norm_zero] at this
    exact (this.eventually (Iio_mem_nhds hc)).mono fun z hz => le_of_lt hz
  filter_upwards [h2, h4, h5] with z h2 h4 h5
  refine ⟨?_, h5⟩
  have e1 : ((z.2, t + z.1) : ℝ × ℝ) - (z.2, t) = z.1 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have e2 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  simp only [e1, map_smul, norm_smul, e2, mul_one, Real.norm_eq_abs] at h2
  have e3 : W (z.2, t + z.1) - W (z.2, t) - z.1 • fderiv ℝ W (z.2, t) (0, 1) =
      (W (z.2, t + z.1) - W (z.2, t) - z.1 • fderiv ℝ W (s₀, t) (0, 1))
        - z.1 • (fderiv ℝ W (z.2, t) - fderiv ℝ W (s₀, t)) (0, 1) := by
    rw [_root_.sub_apply, smul_sub]; abel
  have e4 : ‖z.1 • (fderiv ℝ W (z.2, t) - fderiv ℝ W (s₀, t)) (0, 1)‖ ≤ c / 2 * |z.1| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    gcongr
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rwa [e2, mul_one]
  rw [e3]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Near a point where the curvature vanishes identically, transporting first along `ℓ`
and then along `n` gives a frame for both laws. Stated at the origin. -/
private lemma exists_frame_zero [CompleteSpace 𝔸] {W₁ W₂ : ℝ × ℝ → 𝔸}
    (h₁ : ContDiffAt ℝ 1 W₁ 0) (h₂ : ContDiffAt ℝ 1 W₂ 0)
    (hF : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), curvature W₁ W₂ q = 0) :
    ∃ U, IsFrame W₁ W₂ 0 U := by
  obtain ⟨A, B, hT⟩ := exists_transports h₁ h₂
  have hA := hT.along_n
  have hB := hT.along_l
  simp only [zero_add] at hA hB
  have h₂' : ContinuousAt (fun q : ℝ × ℝ => W₂ q.swap) 0 :=
    ContinuousAt.comp (g := W₂) (f := Prod.swap) (by simpa using h₂.continuousAt)
      continuous_swap.continuousAt
  obtain ⟨K₁, hK₁, r₁, hr₁, H₁⟩ := hA.exists_bound h₁.continuousAt
  obtain ⟨K₂, hK₂, r₂, hr₂, H₂⟩ := hB.exists_bound h₂'
  obtain ⟨r₃, hr₃, H₃⟩ := exists_box (hF.and
    ((h₁.eventually (by simp)).and (h₂.eventually (by simp))))
  obtain ⟨r, hr, hr1, hr2, hr3, hr4⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ 1 :=
    ⟨min (min r₁ r₂) (min r₃ 1), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hz : |(0 : ℝ)| ≤ r := by simpa using hr.le
  let b : ℝ → 𝔸 := fun t => B 0 t
  let U : ℝ → ℝ → 𝔸 := fun s t => b t * A s t
  have hb0 : b 0 = 1 := (H₂ 0 0 (hz.trans hr2) (hz.trans hr2)).1
  have hbd : ∀ t, |t| ≤ r → HasDerivAt b (b t * W₂ (0, t)) t := fun t ht =>
    (H₂ t 0 (ht.trans hr2) (hz.trans hr2)).2.1
  have hA0 : ∀ t, |t| ≤ r → A 0 t = 1 := fun t ht => (H₁ 0 t (hz.trans hr1) (ht.trans hr1)).1
  have hUs : ∀ s t, |s| ≤ r → |t| ≤ r →
      HasDerivAt (fun s => U s t) (U s t * W₁ (s, t)) s := by
    intro s t hs ht
    simpa [U, mul_assoc] using ((H₁ s t (hs.trans hr1) (ht.trans hr1)).2.1).const_mul (b t)
  -- the second law, at every point of the open box
  have hUt : ∀ s t, |s| ≤ r → |t| < r →
      HasDerivAt (fun t => U s t) (U s t * W₂ (s, t)) t := by
    intro s t hs ht
    set N := ‖b t‖ * (‖(1 : 𝔸)‖ + 1) with hN
    have hN0 : 0 ≤ N := by positivity
    have hUN : ∀ s, |s| ≤ r → ‖U s t‖ ≤ N := by
      intro s hs
      obtain ⟨-, -, -, hP, hKr⟩ := H₁ s t (hs.trans hr1) (ht.le.trans hr1)
      have h1 : ‖A s t‖ ≤ ‖(1 : 𝔸)‖ + 1 := by
        have h2 : ‖A s t - 1‖ ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (hs.trans hr1) hK₁
          nlinarith
        calc ‖A s t‖ = ‖1 + (A s t - 1)‖ := by congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
    intro c hc
    set M := 1 + 2 * (K₁ + N + N * K₂) with hM
    have hM0 : 0 < M := by positivity
    set e := c / M with he
    have he0 : 0 < e := by positivity
    have u1 := uniform_expansion (W := W₁) (r := r) (t := t) he0 fun s hs =>
      (H₃ s t ((abs_le.2 hs).trans hr3) (ht.le.trans hr3)).2.1
    have u2 := ((hasDerivAt_iff_isLittleO_nhds_zero.1 (hbd t ht.le)).def he0)
    have u3 : ∀ᶠ h in 𝓝 (0 : ℝ), |t + h| < r := by
      have : Continuous fun h : ℝ => |t + h| := by fun_prop
      have h1 := this.tendsto 0
      simp only [add_zero] at h1
      exact h1.eventually (Iio_mem_nhds ht)
    filter_upwards [u1, u2, u3] with h u1 u2 u3
    let Y : ℝ → 𝔸 := fun s => U s (t + h) - U s t - h • (U s t * W₂ (s, t))
    have hY0 : ‖Y 0‖ ≤ e * |h| := by
      have : Y 0 = b (t + h) - b t - h • (b t * W₂ (0, t)) := by
        simp only [Y, U, hA0 _ u3.le, hA0 _ ht.le, mul_one]
      rw [this]; simpa using u2
    have hYd : ∀ s, |s| ≤ r → HasDerivAt (fun s => Y s - Y 0)
        (Y s * W₁ (s, t + h) + U s t * (W₁ (s, t + h) - W₁ (s, t)
            - h • fderiv ℝ W₁ (s, t) (0, 1))
          + h • (U s t * W₂ (s, t) * (W₁ (s, t + h) - W₁ (s, t)))) s := by
      intro s hs
      obtain ⟨hflat, -, hC2⟩ := H₃ s t (hs.trans hr3) (ht.le.trans hr3)
      have d1 := hUs s (t + h) hs u3.le
      have d2 := hUs s t hs ht.le
      have d3 : HasDerivAt (fun s => W₂ (s, t)) (fderiv ℝ W₂ (s, t) (1, 0)) s := by
        have e1 : HasDerivAt (fun s : ℝ => ((s, t) : ℝ × ℝ)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
        exact ((hC2.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt s e1
      have d4 := ((d1.sub d2).sub ((d2.mul d3).const_smul h)).sub_const (Y 0)
      refine d4.congr_deriv ?_
      have hflat' : fderiv ℝ W₂ (s, t) (1, 0) =
          fderiv ℝ W₁ (s, t) (0, 1) - (W₁ (s, t) * W₂ (s, t) - W₂ (s, t) * W₁ (s, t)) := by
        rw [curvature, Ring.lie_def] at hflat
        rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hflat]; abel
      rw [hflat']
      simp only [Y, sub_mul, mul_sub, smul_sub, smul_add, smul_mul_assoc, mul_smul_comm,
        mul_assoc]
      abel
    have key := norm_le_of_deriv_bound (f := fun s => Y s - Y 0) (r := r) (K := K₁)
      (c := (K₁ + N + N * K₂) * e * |h|) hr.le hK₁ (by positivity) ?_ (by simp) hYd ?_ s hs
    · have h1 : ‖Y s‖ ≤ ‖Y s - Y 0‖ + ‖Y 0‖ := by
        simpa using norm_add_le (Y s - Y 0) (Y 0)
      have h2 : 2 * ((K₁ + N + N * K₂) * e * |h|) * |s| ≤
          2 * ((K₁ + N + N * K₂) * e * |h|) * 1 := by
        gcongr; exact hs.trans hr4
      have h3 : M * e = c := by rw [he]; field_simp
      calc ‖Y s‖ ≤ M * e * |h| := by rw [hM]; linarith
        _ = c * ‖h‖ := by rw [h3, Real.norm_eq_abs]
    · have := (H₁ 0 0 (hz.trans hr1) (hz.trans hr1)).2.2.2.2
      have h1 := mul_le_mul_of_nonneg_left hr1 hK₁
      linarith
    · intro s hs
      obtain ⟨u1a, u1b⟩ := u1 s (abs_le.1 hs)
      have w1 : ‖W₁ (s, t + h)‖ ≤ K₁ := (H₁ s (t + h) (hs.trans hr1) (u3.le.trans hr1)).2.2.1
      have w2 : ‖W₂ (s, t)‖ ≤ K₂ := (H₂ t s (ht.le.trans hr2) (hs.trans hr2)).2.2.1
      have hY : ‖Y s‖ ≤ ‖Y s - Y 0‖ + e * |h| := by
        have := norm_add_le (Y s - Y 0) (Y 0)
        rw [sub_add_cancel] at this
        linarith
      have b1 : ‖Y s * W₁ (s, t + h)‖ ≤ (‖Y s - Y 0‖ + e * |h|) * K₁ :=
        (norm_mul_le _ _).trans (mul_le_mul hY w1 (norm_nonneg _) (by positivity))
      have b2 : ‖U s t * (W₁ (s, t + h) - W₁ (s, t) - h • fderiv ℝ W₁ (s, t) (0, 1))‖ ≤
          N * (e * |h|) :=
        (norm_mul_le _ _).trans (mul_le_mul (hUN s hs) u1a (norm_nonneg _) hN0)
      have b3 : ‖h • (U s t * W₂ (s, t) * (W₁ (s, t + h) - W₁ (s, t)))‖ ≤
          |h| * (N * K₂ * e) := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ u1b (norm_nonneg _) (by positivity))
        exact (norm_mul_le _ _).trans (mul_le_mul (hUN s hs) w2 (norm_nonneg _) hN0)
      calc _ ≤ ‖Y s * W₁ (s, t + h)‖
            + ‖U s t * (W₁ (s, t + h) - W₁ (s, t) - h • fderiv ℝ W₁ (s, t) (0, 1))‖
            + ‖h • (U s t * W₂ (s, t) * (W₁ (s, t + h) - W₁ (s, t)))‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ K₁ * ‖Y s - Y 0‖ + (K₁ + N + N * K₂) * e * |h| := by linarith
  -- the frame is invertible near the origin, because it is near the identity there
  have hlim : Tendsto (fun q : ℝ × ℝ => U q.1 q.2) (𝓝 0) (𝓝 1) := by
    have h1 := hA.tendsto_one h₁.continuousAt
    have h2 : Tendsto (fun q : ℝ × ℝ => b q.2) (𝓝 0) (𝓝 1) := by
      have h3 : Tendsto b (𝓝 0) (𝓝 1) := by
        have := (hbd 0 hz).continuousAt.tendsto
        rwa [hb0] at this
      exact h3.comp (by simpa using (continuous_snd (X := ℝ) (Y := ℝ)).tendsto (0 : ℝ × ℝ))
    simpa using h2.mul h1
  have hr' : 0 < r / 2 := by positivity
  refine ⟨fun q => U q.1 q.2, hlim.eventually (Units.isOpen.mem_nhds isUnit_one), ?_, ?_⟩
  · exact eventually_of_box hr' fun s t hs ht => hUs s t (by linarith) (by linarith)
  · exact eventually_of_box hr' fun s t hs ht => hUt s t (by linarith) (by linarith)

/-- **Section 1.** A single invertible frame `U(n, ℓ)` satisfying both laws exists near
`p` exactly when the curvature vanishes near `p`. -/
theorem exists_isFrame_iff [CompleteSpace 𝔸] {Vn Vl : ℝ × ℝ → 𝔸} {p : ℝ × ℝ}
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    (∃ U, IsFrame Vn Vl p U) ↔ ∀ᶠ q in 𝓝 p, curvature Vn Vl q = 0 := by
  constructor
  · rintro ⟨U, h⟩
    filter_upwards [eventually_eventually_nhds.2 h.isUnit, eventually_eventually_nhds.2 h.deriv_n,
      eventually_eventually_nhds.2 h.deriv_l, hn.eventually (by simp), hl.eventually (by simp)]
      with q a b c d e
    exact IsFrame.curvature_eq_zero ⟨a, b, c⟩ d e
  · intro hF
    have shift : ∀ {V : ℝ × ℝ → 𝔸}, ContDiffAt ℝ 1 V p → ContDiffAt ℝ 1 (fun q => V (p + q)) 0 :=
      fun {V} h => ContDiffAt.comp (g := V) (f := fun q => p + q) 0 (by simpa using h)
        (contDiffAt_const.add contDiffAt_id)
    have t1 : Tendsto (fun q : ℝ × ℝ => p + q) (𝓝 0) (𝓝 p) := by
      have : Continuous fun q : ℝ × ℝ => p + q := by fun_prop
      simpa using this.tendsto 0
    have t2 : Tendsto (fun q : ℝ × ℝ => q - p) (𝓝 p) (𝓝 0) := by
      have : Continuous fun q : ℝ × ℝ => q - p := by fun_prop
      simpa using this.tendsto p
    have hF' : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
        curvature (fun q => Vn (p + q)) (fun q => Vl (p + q)) q = 0 := by
      refine (t1.eventually hF).mono fun q hq => ?_
      simpa [curvature, fderiv_comp_add_left] using hq
    obtain ⟨U, hU⟩ := exists_frame_zero (shift hn) (shift hl) hF'
    refine ⟨fun q => U (q - p), t2.eventually hU.isUnit, ?_, ?_⟩
    · refine (t2.eventually hU.deriv_n).mono fun q hq => ?_
      have h1 : HasDerivAt (fun s => s - p.1) 1 q.1 := (hasDerivAt_id q.1).sub_const p.1
      have h2 := HasDerivAt.scomp (h := fun s => s - p.1)
        (g₁ := fun s => U (s, (q - p).2)) q.1 (by simpa using hq) h1
      simpa [Function.comp_def, Prod.sub_def] using h2
    · refine (t2.eventually hU.deriv_l).mono fun q hq => ?_
      have h1 : HasDerivAt (fun s => s - p.2) 1 q.2 := (hasDerivAt_id q.2).sub_const p.2
      have h2 := HasDerivAt.scomp (h := fun s => s - p.2)
        (g₁ := fun t => U ((q - p).1, t)) q.2 (by simpa using hq) h1
      simpa [Function.comp_def, Prod.sub_def] using h2

end RotationDilationShear
