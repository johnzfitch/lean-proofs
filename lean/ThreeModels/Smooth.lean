/-
"Three Models, One Forcing", Definition 3.1 and Proposition 3.2: the functions in the image of the
Poisson transform are smooth. The definition says that `𝒫_{s,k}` has values in `C^∞(ℍ)`.

The integrals `∫ y^p (z-u)^{-a} (z̄-u)^{-b} F(u) du` form a family that is closed under `∂_x` and
`∂_y` (`ClosedFamily` in `Poisson.lean`). They are continuous, so every member has continuous
partial derivatives of every order.
-/
import ThreeModels.Poisson
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate ContDiff

lemma isOpen_im_pos : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

/-- The real-linear map `w ↦ a Re w + b Im w`. -/
noncomputable def parts (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • (ofRealCLM.comp reCLM) + b • (ofRealCLM.comp imCLM)

/-- A function with continuous partial derivatives on the upper half-plane is differentiable. -/
lemma hasFDerivAt_of_parts {f g h : ℂ → ℂ}
    (hx : ∀ z : ℂ, 0 < z.im → HasDerivAt (fun t : ℝ => f (z + t)) (g z) 0)
    (hy : ∀ z : ℂ, 0 < z.im → HasDerivAt (fun t : ℝ => f (z + t * I)) (h z) 0)
    (hg : ContinuousOn g {z | 0 < z.im}) (hh : ContinuousOn h {z | 0 < z.im}) {z : ℂ}
    (hz : 0 < z.im) : HasFDerivAt f (parts (g z) (h z)) z := by
  set q : ℝ × ℝ → ℂ := fun v => v.1 + v.2 * I with hq
  have qc : Continuous q := by fun_prop
  have qi : ∀ v, (q v).im = v.2 := fun v => by simp [q]
  have hu : ∀ᶠ v : ℝ × ℝ in 𝓝 (z.re, z.im), 0 < v.2 :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds hz
  have qz : q (z.re, z.im) = z := re_add_im z
  have cont : ∀ G : ℂ → ℂ, ContinuousOn G {z | 0 < z.im} →
      ContinuousAt (fun v : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (G (q v)))
        (z.re, z.im) := by
    intro G hG
    have h1 : ContinuousAt G (q (z.re, z.im)) := by
      rw [qz]; exact hG.continuousAt (isOpen_im_pos.mem_nhds hz)
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous.continuousAt.comp
      (h1.comp qc.continuousAt)
  have key := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (z.re, z.im))
    (f := fun x y => f (q (x, y)))
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (g (q (x, y))))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (h (q (x, y))))
    (hu.mono fun v hv => ?_) (hu.mono fun v hv => ?_) (cont g hg) (cont h hh)
  · have h1 := key.hasFDerivAt.comp z equivRealProdCLM.hasFDerivAt
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    · ext w
      simp [parts, Function.HasUncurry.uncurry, q]
      ring
    · simp [Function.HasUncurry.uncurry, q]
  · have h1 := hx (q v) (by rwa [qi])
    have h2 : HasDerivAt (fun x : ℝ => x - v.1) 1 v.1 := (hasDerivAt_id' _).sub_const _
    have h3 := HasDerivAt.scomp v.1 (by rwa [sub_self]) h2
    rw [one_smul] at h3
    refine h3.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, q]
    congr 1; push_cast; ring
  · have h1 := hy (q v) (by rwa [qi])
    have h2 : HasDerivAt (fun x : ℝ => x - v.2) 1 v.2 := (hasDerivAt_id' _).sub_const _
    have h3 := HasDerivAt.scomp v.2 (by rwa [sub_self]) h2
    rw [one_smul] at h3
    refine h3.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, q]
    congr 1; push_cast; ring

/-- The members of a closed family of continuous functions are smooth. -/
lemma ClosedFamily.contDiffOn {c : ℝ} {T : ℂ → ℂ → ℂ → ℂ → ℂ} (h : ClosedFamily c T)
    (hc : ∀ p a b : ℂ, c < (a + b).re → ContinuousOn (T p a b) {z | 0 < z.im}) (n : ℕ) :
    ∀ p a b : ℂ, c < (a + b).re → ContDiffOn ℝ n (T p a b) {z | 0 < z.im} := by
  have s1 : ∀ {a b : ℂ}, c < (a + b).re → c < (a + 1 + b).re := fun h => by
    simp only [add_re, one_re] at *; linarith
  have s2 : ∀ {a b : ℂ}, c < (a + b).re → c < (a + (b + 1)).re := fun h => by
    simp only [add_re, one_re] at *; linarith
  induction n with
  | zero => exact fun p a b hab => contDiffOn_zero.2 (hc p a b hab)
  | succ n ih =>
    intro p a b hab
    have hd : ∀ z : ℂ, 0 < z.im → HasFDerivAt (T p a b)
        (parts (-a * T p (a + 1) b z - b * T p a (b + 1) z)
          (p * T (p - 1) a b z - I * a * T p (a + 1) b z + I * b * T p a (b + 1) z)) z :=
      fun z hz => hasFDerivAt_of_parts (fun w hw => h.deriv_x p a b w hab hw)
        (fun w hw => h.deriv_y p a b w hab hw)
        ((continuousOn_const.mul (hc _ _ _ (s1 hab))).sub
          (continuousOn_const.mul (hc _ _ _ (s2 hab))))
        (((continuousOn_const.mul (hc _ _ _ hab)).sub
          (continuousOn_const.mul (hc _ _ _ (s1 hab)))).add
          (continuousOn_const.mul (hc _ _ _ (s2 hab)))) hz
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_im_pos]
    refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have i1 := ih p (a + 1) b (s1 hab)
    have i2 := ih p a (b + 1) (s2 hab)
    have i0 := ih (p - 1) a b hab
    refine ContDiffOn.congr ?_ fun z hz => (hd z hz).fderiv
    unfold parts
    exact ContDiffOn.add
      (((contDiffOn_const.mul i1).sub (contDiffOn_const.mul i2)).smul contDiffOn_const)
      ((((contDiffOn_const.mul i0).sub (contDiffOn_const.mul i1)).add
        (contDiffOn_const.mul i2)).smul contDiffOn_const)

lemma continuousAt_tf {w : ℂ} (hw : 0 < w.im) (p a b : ℂ) : ContinuousAt (tf p a b) w := by
  have h1 : ContinuousAt (fun w : ℂ => ((w.im : ℝ) : ℂ) ^ p) w :=
    ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by simpa using hw))
  have h2 : ContinuousAt (fun w : ℂ => w ^ (-a)) w :=
    continuousAt_id.cpow continuousAt_const (uhp_slit hw)
  have h3 : ContinuousAt (fun w : ℂ => conj w ^ (-b)) w :=
    ContinuousAt.cpow (by fun_prop) continuousAt_const (uhp_slit' hw)
  exact (h1.mul h2).mul h3

lemma continuousOn_tInt {F : ℝ → ℂ} (hF : AEStronglyMeasurable F volume) {M : ℝ}
    (hM : ∀ u, ‖F u‖ ≤ M) (p : ℂ) {a b : ℂ} (hab : 1 < (a + b).re) :
    ContinuousOn (tInt F p a b) {z | 0 < z.im} := by
  intro z hz
  have hz : 0 < z.im := hz
  obtain ⟨C, hC, h1⟩ := tf_bound hz p a b (by linarith)
  have hn : ∀ᶠ w in 𝓝 z, ‖w - z‖ < z.im / 2 := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hz)] with w hw
    rwa [← dist_eq_norm]
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := fun u => C * (1 + u ^ 2) ^ (-(a + b).re / 2) * M)
    ?_ ?_ (((integrable_bracket hab).const_mul C).mul_const M) (Eventually.of_forall fun u => ?_)
  · filter_upwards [isOpen_im_pos.mem_nhds hz] with w hw
    exact (continuous_tf hw p a b).aestronglyMeasurable.mul hF
  · filter_upwards [hn] with w hw
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul]
    exact mul_le_mul (h1 w hw u) (hM u) (norm_nonneg _) (by positivity)
  · refine ContinuousAt.mul ?_ continuousAt_const
    have h2 : ContinuousAt (fun w : ℂ => w - u) z := by fun_prop
    exact ContinuousAt.comp (g := tf p a b) (f := fun w : ℂ => w - u)
      (continuousAt_tf (by rwa [sub_im']) p a b) h2

/-- **Definition 3.1 and Proposition 3.2, the image is in `C^∞(ℍ)`.** For `Re s > 1/2` and a bounded
measurable function `F` on the line the Poisson transform `𝒫_{s,k} F` is smooth, as a function of
the two real variables, on the upper half-plane. So the derivatives in `laplacian_poisson` are
those of a smooth function. -/
theorem contDiffOn_poisson {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F volume) {M : ℝ} (hM : ∀ u, ‖F u‖ ≤ M) :
    ContDiffOn ℝ ∞ (poisson s k F) {z | 0 < z.im} := by
  have hs' : 1 < (s + k / 2 + (s - k / 2)).re := by
    rw [show s + k / 2 + (s - k / 2) = 2 * s by ring]; simp; linarith
  refine ContDiffOn.congr ?_ fun z hz => poisson_eq hz s k F
  exact contDiffOn_infty.2 fun n => (closedFamily_tInt hF hM).contDiffOn
    (fun p a b hab => continuousOn_tInt hF hM p hab) n _ _ _ hs'

/-- **Definition 3.1**: for `F` continuous on `∂ℍ = ℝ ∪ {∞}` the Poisson transform is in
`C^∞(ℍ)`. -/
theorem contDiffOn_poisson_boundary {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) (F : C(OnePoint ℝ, ℂ)) :
    ContDiffOn ℝ ∞ (poisson s k fun u => F u) {z | 0 < z.im} := by
  obtain ⟨h1, M, h2⟩ := boundary_bounded F
  exact contDiffOn_poisson hs k h1 h2

end ThreeModels
