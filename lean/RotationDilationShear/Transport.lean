/-
Transport along one direction of the `(n, ℓ)` plane, in any real normed algebra.

This file has the analysis behind Section 6 of "Rotation, Dilation, Shear": the
paper writes a transport step as `1 + ε V + O(ε²)`, and here a transport step is a
solution of the differential equation that defines the velocity, `∂P = P V`.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace RotationDilationShear

open Filter Topology Asymptotics Set Metric

/-- A property that holds near the origin of the plane holds on a small box. -/
lemma exists_box {p : ℝ × ℝ → Prop} (h : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), p q) :
    ∃ r > 0, ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → p (s, t) := by
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r / 2, by positivity, fun s t hs ht => H ?_⟩
  rw [Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
  exact (max_le hs ht).trans_lt (by linarith)

/-- The converse: what holds on a small box holds near the origin. -/
lemma eventually_of_box {p : ℝ × ℝ → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → p (s, t)) : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), p q := by
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun q hq => ?_⟩
  rw [Prod.dist_eq] at hq
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero] at hq
  exact h q.1 q.2 ((le_max_left _ _).trans hq.le) ((le_max_right _ _).trans hq.le)

/-- A function that starts at `0` and whose derivative is at most `K ‖f‖ + c` is at
most `2 c |s|` on a short interval. -/
lemma norm_le_of_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {r K c : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hc : 0 ≤ c) (hKr : K * r ≤ 1 / 2)
    (h0 : f 0 = 0) (hf : ∀ s, |s| ≤ r → HasDerivAt f (f' s) s)
    (hb : ∀ s, |s| ≤ r → ‖f' s‖ ≤ K * ‖f s‖ + c) :
    ∀ s, |s| ≤ r → ‖f s‖ ≤ 2 * c * |s| := by
  have hcont : ContinuousOn f (Icc (-r) r) := fun s hs =>
    (hf s (abs_le.2 hs)).continuousAt.continuousWithinAt
  have h0mem : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0mem⟩ hcont.norm
  have key : ∀ s ∈ Icc (-r) r, ‖f s‖ ≤ (K * ‖f m‖ + c) * |s| := by
    intro s hs
    have := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (C := K * ‖f m‖ + c)
      (fun x hx => (hf x (abs_le.2 hx)).hasDerivWithinAt)
      (fun x hx => (hb x (abs_le.2 hx)).trans (by
        have : ‖f x‖ ≤ ‖f m‖ := hmax hx
        gcongr)) h0mem hs
    simpa [h0] using this
  have hM : ‖f m‖ ≤ 2 * c * r := by
    have h1 := key m hm
    have h2 : |m| ≤ r := abs_le.2 hm
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K * ‖f m‖ + c)
    have h4 := mul_le_mul_of_nonneg_right hKr (norm_nonneg (f m))
    nlinarith
  intro s hs
  refine (key s (abs_le.1 hs)).trans ?_
  have h5 : K * ‖f m‖ ≤ c := by
    have h1 := mul_le_mul_of_nonneg_left hM hK
    have h2 := mul_le_mul_of_nonneg_left hKr (by positivity : 0 ≤ 2 * c)
    nlinarith
  have := mul_le_mul_of_nonneg_right h5 (abs_nonneg s)
  nlinarith

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `P s t` is the *transport* along the first coordinate, by the step `s`, at the
transverse position `t`, for the velocity field `W`: it starts at the identity and
solves `∂ₛ P = P W`. This is the paper's `V = U⁻¹ ∂U` for a frame `U` that starts at
the identity. Both conditions are only asked for near the origin. -/
structure IsTransport (W : ℝ × ℝ → 𝔸) (P : ℝ → ℝ → 𝔸) : Prop where
  init : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), P 0 q.2 = 1
  deriv : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), HasDerivAt (fun s => P s q.2) (P q.1 q.2 * W q) q.1

namespace IsTransport

variable {W : ℝ × ℝ → 𝔸} {P : ℝ → ℝ → 𝔸}

/-- A continuous velocity field is bounded near the origin, and a step of size `s`
moves the transport by at most a multiple of `s`. -/
lemma exists_bound (h : IsTransport W P) (hW : ContinuousAt W 0) :
    ∃ K ≥ 0, ∃ r > 0, ∀ s t : ℝ, |s| ≤ r → |t| ≤ r →
      P 0 t = 1 ∧ HasDerivAt (fun s => P s t) (P s t * W (s, t)) s ∧
      ‖W (s, t)‖ ≤ K ∧ ‖P s t - 1‖ ≤ 2 * K * |s| ∧ K * r ≤ 1 / 4 := by
  have hWb : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ‖W q‖ ≤ ‖W 0‖ + 1 := by
    have := hW.norm.eventually (Iio_mem_nhds (lt_add_one ‖W 0‖))
    exact this.mono fun q hq => le_of_lt hq
  obtain ⟨r₀, hr₀, H⟩ := exists_box (h.init.and (h.deriv.and hWb))
  set K := ‖W 0‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, hK0.le, min r₀ (1 / (4 * K)), by positivity, ?_⟩
  have hr4 : K * min r₀ (1 / (4 * K)) ≤ 1 / 4 := by
    calc K * min r₀ (1 / (4 * K)) ≤ K * (1 / (4 * K)) := by gcongr; exact min_le_right _ _
      _ = 1 / 4 := by field_simp
  intro s t hs ht
  have ht' : |t| ≤ r₀ := ht.trans (min_le_left _ _)
  have hin : ∀ s, |s| ≤ min r₀ (1 / (4 * K)) → _ :=
    fun s hs => H s t (hs.trans (min_le_left _ _)) ht'
  refine ⟨(hin s hs).1, (hin s hs).2.1, (hin s hs).2.2, ?_, hr4⟩
  refine norm_le_of_deriv_bound (f := fun s => P s t - 1) (f' := fun s => P s t * W (s, t))
    (r := min r₀ (1 / (4 * K))) (by positivity) hK0.le hK0.le (hr4.trans (by norm_num))
    ?_ ?_ ?_ s hs
  · simp [(hin s hs).1]
  · intro s hs
    exact (hin s hs).2.1.sub_const 1
  · intro s hs
    have h1 : P s t * W (s, t) = (P s t - 1) * W (s, t) + W (s, t) := by noncomm_ring
    have h2 : ‖W (s, t)‖ ≤ K := (hin s hs).2.2
    calc ‖P s t * W (s, t)‖ ≤ ‖P s t - 1‖ * ‖W (s, t)‖ + ‖W (s, t)‖ := by
          rw [h1]; exact (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ K * ‖P s t - 1‖ + K := by
          have := mul_le_mul_of_nonneg_left h2 (norm_nonneg (P s t - 1))
          linarith

/-- Transports tend to the identity. -/
lemma tendsto_one (h : IsTransport W P) (hW : ContinuousAt W 0) :
    Tendsto (fun q : ℝ × ℝ => P q.1 q.2) (𝓝 0) (𝓝 1) := by
  obtain ⟨K, -, r, hr, H⟩ := h.exists_bound hW
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun q : ℝ × ℝ => 2 * K * |q.1|) (𝓝 0) (𝓝 0) := by
    have : Continuous fun q : ℝ × ℝ => 2 * K * |q.1| := by fun_prop
    simpa using this.tendsto 0
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  exact eventually_of_box hr fun s t hs ht => (H s t hs ht).2.2.2.1

/-- **One step to first order**: `P = 1 + s W + o(s)`, uniformly in the transverse
position. This is the paper's `1 + ε V + O(ε²)`. -/
lemma sub_one_isLittleO (h : IsTransport W P) (hW : ContinuousAt W 0) :
    (fun q : ℝ × ℝ => P q.1 q.2 - 1 - q.1 • W 0) =o[𝓝 0] fun q => q.1 := by
  obtain ⟨K, hK, r, hr, H⟩ := h.exists_bound hW
  rw [isLittleO_iff]
  intro c hc
  have hWc : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ‖W q - W 0‖ ≤ c / 4 := by
    have := (hW.sub_const (W 0)).norm
    simp only [sub_self, norm_zero] at this
    exact (this.eventually (Iio_mem_nhds (by positivity : 0 < c / 4))).mono fun q hq => le_of_lt hq
  obtain ⟨r₁, hr₁, H₁⟩ := exists_box hWc
  set d := min (min r r₁) (c / (8 * K ^ 2 + 1)) with hd
  have hd0 : 0 < d := by positivity
  refine eventually_of_box hd0 fun s t hs ht => ?_
  have hdr : d ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hdr₁ : d ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hdc : d ≤ c / (8 * K ^ 2 + 1) := min_le_right _ _
  have key := norm_le_of_deriv_bound (f := fun s => P s t - 1 - s • W 0)
    (f' := fun s => P s t * W (s, t) - W 0) (r := d) (K := 0) (c := c / 2)
    hd0.le le_rfl (by positivity) (by simp) ?_ ?_ ?_ s hs
  · simpa [Real.norm_eq_abs, mul_div_cancel₀] using key
  · simp [(H 0 t (by simpa using hr.le) (ht.trans hdr)).1]
  · intro s hs
    have h1 := (H s t (hs.trans hdr) (ht.trans hdr)).2.1.sub_const (1 : 𝔸)
    have h2 := h1.sub ((hasDerivAt_id' s).smul_const (W 0))
    rwa [one_smul] at h2
  · intro s hs
    obtain ⟨-, -, hWK, hP, -⟩ := H s t (hs.trans hdr) (ht.trans hdr)
    have h1 : P s t * W (s, t) - W 0 = (P s t - 1) * W (s, t) + (W (s, t) - W 0) := by
      noncomm_ring
    have h2 : ‖W (s, t) - W 0‖ ≤ c / 4 := H₁ s t (hs.trans hdr₁) (ht.trans hdr₁)
    have h3 : ‖(P s t - 1) * W (s, t)‖ ≤ 2 * K * d * K :=
      (norm_mul_le _ _).trans (by gcongr; exact hP.trans (by gcongr))
    have h4 : 2 * K * d * K ≤ c / 4 := by
      have : d * (8 * K ^ 2 + 1) ≤ c := by rwa [le_div_iff₀ (by positivity)] at hdc
      nlinarith
    calc ‖P s t * W (s, t) - W 0‖ ≤ ‖(P s t - 1) * W (s, t)‖ + ‖W (s, t) - W 0‖ := by
          rw [h1]; exact norm_add_le _ _
      _ ≤ 0 * ‖P s t - 1 - s • W 0‖ + c / 2 := by linarith

/-- **How a step varies with the transverse position**: to leading order it is
`s t ∂W/∂t`. This is the term `ε η ∂V` in the paper's expansion. -/
lemma sub_transverse_isLittleO (h : IsTransport W P) {W' : ℝ × ℝ →L[ℝ] 𝔸}
    (hW : HasStrictFDerivAt W W' 0) :
    (fun q : ℝ × ℝ => P q.1 q.2 - P q.1 0 - (q.1 * q.2) • W' (0, 1)) =o[𝓝 0]
      fun q => q.1 * q.2 := by
  obtain ⟨K, hK, r, hr, H⟩ := h.exists_bound hW.continuousAt
  -- the velocity field varies by `t ∂W/∂t` across the strip, uniformly in `s`
  have hvar : ∀ c > 0, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      ‖W q - W (q.1, 0) - q.2 • W' (0, 1)‖ ≤ c * |q.2| := by
    intro c hc
    have h1 := hW.isLittleO.def hc
    have h2 : Tendsto (fun q : ℝ × ℝ => (q, ((q.1, 0) : ℝ × ℝ))) (𝓝 0) (𝓝 (0, 0)) := by
      have : Continuous fun q : ℝ × ℝ => (q, ((q.1, 0) : ℝ × ℝ)) := by fun_prop
      exact this.tendsto' _ _ rfl
    refine (h2.eventually h1).mono fun q hq => ?_
    have h3 : q - (q.1, 0) = q.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    have h4 : ‖q - (q.1, 0)‖ = |q.2| := by
      rw [h3, norm_smul]; simp [Prod.norm_def]
    simp only [h4] at hq
    rwa [h3, map_smul] at hq
  set v := W' (0, 1) with hv
  set L := ‖v‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨r₁, hr₁, H₁⟩ := exists_box ((hvar 1 one_pos).and (hvar (c / 4) (by positivity)))
  set d := min (min r r₁) (c / (24 * K * L + 1)) with hd
  have hd0 : 0 < d := by positivity
  have hdr : d ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hdr₁ : d ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hdc : d ≤ c / (24 * K * L + 1) := min_le_right _ _
  have hKd : K * d ≤ 1 / 4 := by
    have := (H 0 0 (by simpa using hr.le) (by simpa using hr.le)).2.2.2.2
    exact (mul_le_mul_of_nonneg_left hdr hK).trans this
  refine eventually_of_box hd0 fun s t hs ht => ?_
  have hz : |(0 : ℝ)| ≤ r := by simpa using hr.le
  -- the difference of velocities
  have hX : ∀ s, |s| ≤ d → ‖W (s, t) - W (s, 0)‖ ≤ L * |t| := by
    intro s hs
    have h1 := (H₁ s t (hs.trans hdr₁) (ht.trans hdr₁)).1
    simp only at h1
    have h2 : W (s, t) - W (s, 0) = (W (s, t) - W (s, 0) - t • v) + t • v := by abel
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hL]
    nlinarith [abs_nonneg t]
  have hder : ∀ s, |s| ≤ d → HasDerivAt (fun s => P s t - P s 0)
      (P s t * W (s, t) - P s 0 * W (s, 0)) s := fun s hs =>
    (H s t (hs.trans hdr) (ht.trans hdr)).2.1.sub (H s 0 (hs.trans hdr) hz).2.1
  have hinit : P 0 t - P 0 0 = 0 := by
    rw [(H 0 t hz (ht.trans hdr)).1, (H 0 0 hz hz).1, sub_self]
  -- the difference of steps is of size `s t`
  have hw : ∀ s, |s| ≤ d → ‖P s t - P s 0‖ ≤ 2 * (2 * L * |t|) * |s| := by
    refine norm_le_of_deriv_bound (f := fun s => P s t - P s 0) (K := K) hd0.le hK
      (by positivity) (hKd.trans (by norm_num)) hinit hder ?_
    intro s hs
    obtain ⟨-, -, -, hP, -⟩ := H s t (hs.trans hdr) (ht.trans hdr)
    obtain ⟨-, -, hW0, -, -⟩ := H s 0 (hs.trans hdr) hz
    have h1 : P s t * W (s, t) - P s 0 * W (s, 0) = (P s t - P s 0) * W (s, 0)
        + ((P s t - 1) * (W (s, t) - W (s, 0)) + (W (s, t) - W (s, 0))) := by noncomm_ring
    have h2 : ‖P s t - 1‖ ≤ 1 := by
      have : K * |s| ≤ K * d := by gcongr
      nlinarith
    have h3 : ‖(P s t - 1) * (W (s, t) - W (s, 0))‖ ≤ 1 * (L * |t|) :=
      (norm_mul_le _ _).trans (mul_le_mul h2 (hX s hs) (norm_nonneg _) zero_le_one)
    have h4 : ‖(P s t - P s 0) * W (s, 0)‖ ≤ ‖P s t - P s 0‖ * K :=
      (norm_mul_le _ _).trans (by gcongr)
    calc _ ≤ ‖(P s t - P s 0) * W (s, 0)‖
          + (‖(P s t - 1) * (W (s, t) - W (s, 0))‖ + ‖W (s, t) - W (s, 0)‖) := by
          rw [h1]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ K * ‖P s t - P s 0‖ + 2 * L * |t| := by linarith [hX s hs]
  have key := norm_le_of_deriv_bound (f := fun s => P s t - P s 0 - (s * t) • v)
    (f' := fun s => P s t * W (s, t) - P s 0 * W (s, 0) - t • v) (r := d) (K := 0)
    (c := c / 2 * |t|) hd0.le le_rfl (by positivity) (by simp) ?_ ?_ ?_ s hs
  · simp only at key ⊢
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ 2 * (c / 2 * |t|) * |s| := key
      _ = c * (|s| * |t|) := by ring
  · simpa using hinit
  · intro s hs
    have h2 := (hder s hs).sub (((hasDerivAt_id' s).mul_const t).smul_const v)
    rwa [one_mul] at h2
  · intro s hs
    obtain ⟨-, -, -, hP, -⟩ := H s t (hs.trans hdr) (ht.trans hdr)
    obtain ⟨-, -, hW0, -, -⟩ := H s 0 (hs.trans hdr) hz
    have h1 : P s t * W (s, t) - P s 0 * W (s, 0) - t • v = (P s t - P s 0) * W (s, 0)
        + (P s t - 1) * (W (s, t) - W (s, 0)) + (W (s, t) - W (s, 0) - t • v) := by noncomm_ring
    have h2 := (H₁ s t (hs.trans hdr₁) (ht.trans hdr₁)).2
    simp only at h2
    have h3 : ‖(P s t - 1) * (W (s, t) - W (s, 0))‖ ≤ 2 * K * d * (L * |t|) :=
      (norm_mul_le _ _).trans (mul_le_mul (hP.trans (by gcongr)) (hX s hs) (norm_nonneg _)
        (by positivity))
    have h4 : ‖(P s t - P s 0) * W (s, 0)‖ ≤ 2 * (2 * L * |t|) * d * K :=
      (norm_mul_le _ _).trans (mul_le_mul ((hw s hs).trans (by gcongr)) hW0 (norm_nonneg _)
        (by positivity))
    have h5 : 6 * K * L * d ≤ c / 4 := by
      have : d * (24 * K * L + 1) ≤ c := by rwa [le_div_iff₀ (by positivity)] at hdc
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (abs_nonneg t)
    calc _ ≤ ‖(P s t - P s 0) * W (s, 0)‖ + ‖(P s t - 1) * (W (s, t) - W (s, 0))‖
          + ‖W (s, t) - W (s, 0) - t • v‖ := by
          rw [h1]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 0 * ‖P s t - P s 0 - (s * t) • v‖ + c / 2 * |t| := by linarith

end IsTransport

/-- **Transports exist**, near any point where the velocity field is `C¹`. So the
theorems about them are not empty. -/
theorem exists_isTransport [CompleteSpace 𝔸] {W : ℝ × ℝ → 𝔸} (hW : ContDiffAt ℝ 1 W 0) :
    ∃ P, IsTransport W P := by
  -- make the position part of the state, so that the vector field is autonomous
  let f : 𝔸 × ℝ × ℝ → 𝔸 × ℝ × ℝ := fun x => (x.1 * W x.2, (1, 0))
  have hf : ContDiffAt ℝ 1 f (1, (0, 0)) := by
    have h1 : ContDiffAt ℝ 1 (fun x : 𝔸 × ℝ × ℝ => W x.2) (1, (0, 0)) :=
      ContDiffAt.comp (g := W) (f := Prod.snd) (1, ((0 : ℝ), (0 : ℝ))) hW contDiffAt_snd
    exact (contDiffAt_fst.mul h1).prodMk contDiffAt_const
  obtain ⟨r, hr, e, he, H⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  have hmem : ∀ t : ℝ, |t| ≤ r →
      ((1 : 𝔸), ((0 : ℝ), t)) ∈ closedBall ((1 : 𝔸), ((0 : ℝ), (0 : ℝ))) r := by
    intro t ht
    simp only [mem_closedBall, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    simp [ht]
  choose α hα0 hα using H
  classical
  let P : ℝ → ℝ → 𝔸 := fun s t => if ht : |t| ≤ r then (α _ (hmem t ht) s).1 else 1
  have hd0 : 0 < min r (e / 2) := by positivity
  refine ⟨P, eventually_of_box hd0 fun s t _ ht => ?_, eventually_of_box hd0 fun s t hs ht => ?_⟩
  · have ht' := ht.trans (min_le_left _ _)
    simp [P, ht', hα0]
  · have ht' := ht.trans (min_le_left _ _)
    have hP : (fun s => P s t) = fun s => (α _ (hmem t ht') s).1 := by
      funext s; simp [P, ht']
    have hIoo : ∀ s, |s| ≤ min r (e / 2) → s ∈ Ioo (0 - e) (0 + e) := by
      intro s hs
      have := abs_le.1 (hs.trans (min_le_right _ _))
      constructor <;> linarith [this.1, this.2]
    -- the position part of the state is the position
    have hpos : (α _ (hmem t ht') s).2 = (s, t) := by
      have := norm_le_of_deriv_bound (f := fun s => (α _ (hmem t ht') s).2 - (s, t))
        (f' := fun _ => 0) (r := min r (e / 2)) (K := 0) (c := 0) hd0.le le_rfl le_rfl (by simp)
        (by simp [hα0]) ?_ (by simp) s hs
      · simpa [sub_eq_zero] using this
      · intro s hs
        have h1 : HasDerivAt (fun s => (α _ (hmem t ht') s).2) ((1, 0) : ℝ × ℝ) s :=
          (ContinuousLinearMap.snd ℝ 𝔸 (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
            (hα _ (hmem t ht') s (hIoo s hs))
        have h2 : HasDerivAt (fun s => (α _ (hmem t ht') s).2 - (s, t)) ((1, 0) - (1, 0)) s :=
          h1.sub ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
        rwa [sub_self] at h2
    have h1 : HasDerivAt (fun s => (α _ (hmem t ht') s).1)
        ((α _ (hmem t ht') s).1 * W (α _ (hmem t ht') s).2) s :=
      (ContinuousLinearMap.fst ℝ 𝔸 (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
        (hα _ (hmem t ht') s (hIoo s hs))
    rw [hpos] at h1
    simp only
    rw [hP]
    have h2 : P s t = (α _ (hmem t ht') s).1 := by simp [P, ht']
    rw [h2]
    exact h1

end RotationDilationShear
