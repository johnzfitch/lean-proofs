/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.20: the polar family has at most two class coordinates. For continuously differentiable
class functions `f₁, …, f_m` on `F₄` the map `(q, K) ↦ (f₁(𝒰), …, f_m(𝒰))` has a derivative of rank
at most two at every pair of `Ω × Ω`.

The proof differs from the paper, which uses the Hausdorff dimension of the image of a torus. At a
strongly regular pair the two numbers `s = x + x̄` and `r = x x̄` are local coordinates of the
two-dimensional torus, by the inverse function theorem. So near such a pair the compact factor is
conjugate to `diag(e^{iθ₁}, e^{iθ₂}, e^{-i(θ₁ + θ₂)})` with differentiable `θ₁, θ₂`, and the map
factors through the plane. These pairs are dense in `Ω × Ω`, and the rank is lower semicontinuous.
-/
import AlbertPairChannels.ClassAngles
import AlbertPairChannels.Stratum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Filter Topology
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

/-! ### The two numbers are analytic -/

theorem sPair_analytic : AnalyticOnNhd ℝ (fun p : J × J => sPair p.1 p.2) (Om ×ˢ Om) :=
  fun p hp => by
    have h1 : AnalyticAt ℝ (fun p : J × J => p.1) p := analyticAt_fst
    have h2 : AnalyticAt ℝ (fun p : J × J => p.2) p := analyticAt_snd
    have h3 := starJ_mem hp.1 hp.2
    exact analyticAt_const.mul (an_lin tr (an_mul (an_mul (an_invJ (an_sqrtJ
      (an_starJ h1 h2 hp.1) h3) (nrm_sqrtJ_ne h3)) (an_sqrtJ h1 hp.1)) (an_sqrtJ h2 hp.2)))

theorem rPair_analytic : AnalyticOnNhd ℝ (fun p : J × J => rPair p.1 p.2) (Om ×ˢ Om) :=
  fun p hp => by
    let T : (J →L[ℝ] J) →ₗ[ℝ] ℝ := LinearMap.trace ℝ J ∘ₗ ContinuousLinearMap.coeLM ℝ
    have h1 : AnalyticAt ℝ (fun p : J × J => T (F4.toCLM (Uc p.1 p.2))) p :=
      (T.toContinuousLinearMap.analyticAt _).comp (Uc_analytic p hp)
    exact h1.sub (analyticAt_const.mul (sPair_analytic p hp))

/-! ### The angles as local coordinates -/

/-- The point `(e^{iθ₁}, e^{iθ₂}, e^{-i(θ₁ + θ₂)})`. -/
noncomputable def ang (θ : ℝ × ℝ) : Fin 3 → ℂ :=
  ![⟨Real.cos θ.1, Real.sin θ.1⟩, ⟨Real.cos θ.2, Real.sin θ.2⟩,
    ⟨Real.cos (θ.1 + θ.2), -Real.sin (θ.1 + θ.2)⟩]

lemma ang_isTor (θ : ℝ × ℝ) : IsTor (ang θ) := by
  have h1 := Real.sin_sq_add_cos_sq θ.1
  have h2 := Real.sin_sq_add_cos_sq θ.2
  have h3 := Real.sin_sq_add_cos_sq (θ.1 + θ.2)
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · apply Complex.ext <;> simp [ang]
      · linear_combination h1
      · ring
    · apply Complex.ext <;> simp [ang]
      · linear_combination h2
      · ring
    · apply Complex.ext <;> simp only [ang, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.one_re, Complex.one_im, Fin.reduceFinMk, Matrix.cons_val]
      · linear_combination h3
      · ring
  · apply Complex.ext <;> simp only [ang, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Matrix.cons_val]
    · rw [Real.cos_add, Real.sin_add] at h3 ⊢; linear_combination h3
    · rw [Real.cos_add, Real.sin_add]; ring

/-- The number `Re x`. -/
noncomputable def xR (θ : ℝ × ℝ) : ℝ := Real.cos θ.1 + Real.cos θ.2 + Real.cos (θ.1 + θ.2)

/-- The number `Im x`. -/
noncomputable def xI (θ : ℝ × ℝ) : ℝ := Real.sin θ.1 + Real.sin θ.2 - Real.sin (θ.1 + θ.2)

lemma sw_ang (θ : ℝ × ℝ) : sw (ang θ) = ⟨xR θ, xI θ⟩ := by
  rw [sw_eq]
  apply Complex.ext <;> simp [ang, xR, xI]
  ring

lemma sR_ang (θ : ℝ × ℝ) : sR (ang θ) = 2 * xR θ := by rw [sR, sw_ang]
lemma rR_ang (θ : ℝ × ℝ) : rR (ang θ) = xR θ * xR θ + xI θ * xI θ := by
  rw [rR, sw_ang, Complex.normSq_apply]

/-- A linear map of the plane with a determinant different from zero is invertible. -/
noncomputable def planeEquiv (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (h : (T (1, 0)).1 * (T (0, 1)).2 - (T (0, 1)).1 * (T (1, 0)).2 ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (LinearEquiv.ofInjectiveEndo T.toLinearMap (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    have h1 : T (u, v) = u • T (1, 0) + v • T (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have h2 : u • T (1, 0) + v • T (0, 1) = 0 := h1.symm.trans huv
    have h3 : u * (T (1, 0)).1 + v * (T (0, 1)).1 = 0 := congrArg Prod.fst h2
    have h4 : u * (T (1, 0)).2 + v * (T (0, 1)).2 = 0 := congrArg Prod.snd h2
    refine Prod.ext (mul_right_cancel₀ h ?_) (mul_right_cancel₀ h ?_)
    · rw [Prod.fst_zero, zero_mul]
      linear_combination (T (0, 1)).2 * h3 - (T (0, 1)).1 * h4
    · rw [Prod.snd_zero, zero_mul]
      linear_combination (T (1, 0)).1 * h4 - (T (1, 0)).2 * h3)).toContinuousLinearEquiv

lemma planeEquiv_coe (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (h) :
    (planeEquiv T h : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = T := rfl

/-- The map from the angles to the two numbers `s` and `r`. -/
noncomputable def srMap (θ : ℝ × ℝ) : ℝ × ℝ := (sR (ang θ), rR (ang θ))

lemma im_ne_zero (h : IsTor w) (hd : ∀ i j, i ≠ j → w i ≠ w j) :
    ((w 0 - w 2) * conj (w 1 - w 2)).im ≠ 0 := by
  intro h0
  have h1 : (w 0 - w 2) * conj (w 1 - w 2) = conj ((w 0 - w 2) * conj (w 1 - w 2)) :=
    (Complex.conj_eq_iff_im.2 h0).symm
  rw [map_mul, Complex.conj_conj, map_sub, map_sub] at h1
  have e : ∀ k, conj (w k) = (w k)⁻¹ := fun k => eq_inv_of_mul_eq_one_right (h.1 k)
  rw [e, e, e] at h1
  have n0 := h.ne_zero 0
  have n1 := h.ne_zero 1
  have n2 := h.ne_zero 2
  have h2 : (w 0 - w 2) * (w 2 - w 1) * (w 0 - w 1) = 0 := by
    field_simp at h1
    linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hd 0 2 (by decide) (sub_eq_zero.1 h4)
    · exact hd 2 1 (by decide) (sub_eq_zero.1 h4)
  · exact hd 0 1 (by decide) (sub_eq_zero.1 h3)

/-- The derivative of the map from the angles to `s` and `r` is invertible at a regular point. -/
lemma srMap_deriv {θ : ℝ × ℝ} (hd : ∀ i j, i ≠ j → ang θ i ≠ ang θ j) (hI : xI θ ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasStrictFDerivAt srMap (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) θ := by
  have f1 : HasStrictFDerivAt (fun θ : ℝ × ℝ => θ.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) θ :=
    hasStrictFDerivAt_fst
  have f2 : HasStrictFDerivAt (fun θ : ℝ × ℝ => θ.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) θ :=
    hasStrictFDerivAt_snd
  have hR : HasStrictFDerivAt xR _ θ := (f1.cos.add f2.cos).add (f1.add f2).cos
  have hS : HasStrictFDerivAt xI _ θ := (f1.sin.add f2.sin).sub (f1.add f2).sin
  have h : HasStrictFDerivAt (fun θ => (2 * xR θ, xR θ * xR θ + xI θ * xI θ)) _ θ :=
    (hR.const_mul 2).prodMk ((hR.mul hR).add (hS.mul hS))
  have e : srMap = fun θ => (2 * xR θ, xR θ * xR θ + xI θ * xI θ) := funext fun θ => by
    rw [srMap, sR_ang, rR_ang]
  have key := im_ne_zero (ang_isTor θ) hd
  refine ⟨planeEquiv _ ?_, by rw [planeEquiv_coe, e]; exact h⟩
  have h1 : ((ang θ 0 - ang θ 2) * conj (ang θ 1 - ang θ 2)).im =
      (Real.sin θ.1 + Real.sin (θ.1 + θ.2)) * (Real.cos θ.2 - Real.cos (θ.1 + θ.2)) -
      (Real.cos θ.1 - Real.cos (θ.1 + θ.2)) * (Real.sin θ.2 + Real.sin (θ.1 + θ.2)) := by
    simp [ang]; ring
  rw [h1] at key
  refine fun h0 => mul_ne_zero (mul_ne_zero four_ne_zero hI) key ?_
  rw [← neg_eq_zero, ← h0]
  simp [xI]
  ring

/-- The angles of a point of the torus. -/
lemma exists_ang (h : IsTor w) : ∃ θ, ang θ = w := by
  obtain ⟨t, h0, rfl⟩ := h.exists_angles
  have e : ∀ r : ℝ, Complex.exp ((r : ℝ) * Complex.I) = ⟨Real.cos r, Real.sin r⟩ := fun r => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  refine ⟨(2 * Real.pi * t 0, 2 * Real.pi * t 1), funext fun k => ?_⟩
  have h2 : 2 * Real.pi * t 2 = -(2 * Real.pi * t 0 + 2 * Real.pi * t 1) := by
    linear_combination 2 * Real.pi * h0
  rw [tor, e]
  fin_cases k
  · rfl
  · rfl
  · change (⟨_, _⟩ : ℂ) = ⟨Real.cos (2 * Real.pi * t 2), Real.sin (2 * Real.pi * t 2)⟩
    rw [h2, Real.cos_neg, Real.sin_neg]

/-! ### Class functions -/

/-- A continuously differentiable class function on `F₄`: it is constant on the conjugacy classes
and it is the restriction of a continuously differentiable function on the operators of `J`. -/
def IsC1Class (f : F4 → ℝ) : Prop :=
  (∀ g u, f (g * u * g⁻¹) = f u) ∧
    ∃ F : (J →L[ℝ] J) → ℝ, ContDiff ℝ 1 F ∧ ∀ u, f u = F (F4.toCLM u)

/-- The element `(diag(e^{iθ₁}, e^{iθ₂}, e^{-i(θ₁ + θ₂)}), 1)` is a differentiable function of the
angles. -/
lemma ang_contDiff : ContDiff ℝ 1 fun θ => F4.toCLM (act (dS (ang θ) (ang_isTor θ), 1)) := by
  rw [contDiff_clm_apply_iff]
  intro x
  have hc : ∀ k, ContDiff ℝ 1 fun θ => ang θ k := fun k => by
    have h1 : ∀ (f g : ℝ × ℝ → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g →
        ContDiff ℝ 1 fun θ => (⟨f θ, g θ⟩ : ℂ) := fun f g hf hg => by
      have e : (fun θ => (⟨f θ, g θ⟩ : ℂ)) =
          fun θ => Complex.ofRealCLM (f θ) + Complex.ofRealCLM (g θ) * Complex.I :=
        funext fun θ => by apply Complex.ext <;> simp
      rw [e]
      exact (Complex.ofRealCLM.contDiff.comp hf).add
        ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
    fin_cases k
    · exact h1 _ _ (by fun_prop) (by fun_prop)
    · exact h1 _ _ (by fun_prop) (by fun_prop)
    · exact h1 _ _ (by fun_prop) (by fun_prop)
  have hj : ∀ k, ContDiff ℝ 1 fun θ => conj (ang θ k) := fun k =>
    Complex.conjCLE.contDiff.comp (hc k)
  let A : (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] J := phi
  let B : (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] J := psi
  have e : (fun θ => F4.toCLM (act (dS (ang θ) (ang_isTor θ), 1)) x) = fun θ =>
      A.toContinuousLinearMap (fun i j => ang θ i * yp x i j * conj (ang θ j)) +
        B.toContinuousLinearMap (fun i j => conj (ang θ i) * mp x i j) := funext fun θ => by
    have e1 : ((1 : SU3) : M3)ᴴ = 1 := conjTranspose_one
    have e2 : cj (diagonal (ang θ)) = diagonal fun k => conj (ang θ k) := by
      ext i j
      by_cases hij : i = j
      · rw [hij]; simp [cj]
      · simp [cj, hij]
    have e3 : diagonal (ang θ) * yp x * (diagonal (ang θ))ᴴ =
        fun i j => ang θ i * yp x i j * conj (ang θ j) := by
      ext i j
      rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
    have e4 : cj (diagonal (ang θ)) * mp x = fun i j => conj (ang θ i) * mp x i j := by
      ext i j
      rw [e2, diagonal_mul]
    rw [F4.toCLM_apply, act_apply, e1, mul_one, dS_val, e3, e4]
    rfl
  rw [e]
  refine (A.toContinuousLinearMap.contDiff.comp ?_).add (B.toContinuousLinearMap.contDiff.comp ?_)
  · exact contDiff_pi.2 fun i => contDiff_pi.2 fun j => ((hc i).mul contDiff_const).mul (hj j)
  · exact contDiff_pi.2 fun i => contDiff_pi.2 fun j => (hj i).mul contDiff_const

/-- Near a strongly regular pair the compact factor is conjugate to the element of the torus with
differentiable angles. -/
lemma exists_local_angles {p₀ : J × J} (hp₀ : p₀ ∈ Om ×ˢ Om) (hr : StronglyRegular p₀.1 p₀.2) :
    ∃ θ : J × J → ℝ × ℝ, DifferentiableAt ℝ θ p₀ ∧ ∀ᶠ p in 𝓝 p₀,
      ∃ g : F4, Uc p.1 p.2 = g * act (dS (ang (θ p)) (ang_isTor _), 1) * g⁻¹ := by
  obtain ⟨w, hw⟩ := exists_polarEig hp₀.1 hp₀.2
  obtain ⟨θ₀, rfl⟩ := exists_ang hw.isTor
  have hd := ((hw.stronglyRegular_iff hp₀.1 hp₀.2).1 hr).1
  have hI : xI θ₀ ≠ 0 := fun h0 => by
    have h1 := (stronglyRegular_iff_scalar hp₀.1 hp₀.2 hw).1 hr
    rw [mul_ne_zero_iff, mul_ne_zero_iff] at h1
    refine h1.1.1 ?_
    rw [sw_ang, h0]
    apply Complex.ext <;> simp
  obtain ⟨e, he⟩ := srMap_deriv hd hI
  have h0 : (fun p : J × J => (sPair p.1 p.2, rPair p.1 p.2)) p₀ = srMap θ₀ :=
    Prod.ext hw.sPair_eq.symm hw.rPair_eq.symm
  have hsr : DifferentiableAt ℝ (fun p : J × J => (sPair p.1 p.2, rPair p.1 p.2)) p₀ :=
    (sPair_analytic p₀ hp₀).differentiableAt.prodMk (rPair_analytic p₀ hp₀).differentiableAt
  refine ⟨fun p => he.localInverse _ _ _ (sPair p.1 p.2, rPair p.1 p.2), ?_, ?_⟩
  · have h1 := he.to_localInverse.hasFDerivAt.differentiableAt
    rw [← h0] at h1
    exact h1.comp p₀ hsr
  · have h2 := he.eventually_right_inverse
    rw [← h0] at h2
    filter_upwards [hsr.continuousAt.eventually h2,
      (isOpen_Om.prod isOpen_Om).mem_nhds hp₀] with p hp hpO
    obtain ⟨w, hw'⟩ := exists_polarEig hpO.1 hpO.2
    obtain ⟨g₁, h3⟩ := hw'.conj_dS
    obtain ⟨g₂, h4⟩ := conj_of_sr_eq (ang_isTor _) hw'.isTor
      ((congrArg Prod.fst hp).trans hw'.sPair_eq.symm)
      ((congrArg Prod.snd hp).trans hw'.rPair_eq.symm)
    exact ⟨g₁ * g₂, by rw [h3, h4]; group⟩

variable {ι : Type*}

/-- The map `(q, K) ↦ (f_i(𝒰(q, K)))_i` is continuously differentiable. -/
lemma class_contDiffAt [Fintype ι] {f : ι → F4 → ℝ} (hf : ∀ i, IsC1Class (f i)) {p : J × J}
    (hp : p ∈ Om ×ˢ Om) :
    ContDiffAt ℝ 1 (fun p : J × J => fun i => f i (Uc p.1 p.2)) p := by
  rw [contDiffAt_pi]
  intro i
  obtain ⟨-, F, hF, hF'⟩ := hf i
  simp only [hF']
  exact hF.contDiffAt.comp p (Uc_analytic p hp).contDiffAt

/-- **Corollary 6.20**: for continuously differentiable class functions `f_i` on `F₄` the map
`(q, K) ↦ (f_i(𝒰(q, K)))_i` has a derivative of rank at most two at every pair of `Ω × Ω`, generic
or not. -/
theorem class_rank_le_two [Finite ι] {f : ι → F4 → ℝ} (hf : ∀ i, IsC1Class (f i)) {p : J × J}
    (hp : p ∈ Om ×ˢ Om) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun p : J × J => fun i => f i (Uc p.1 p.2)) p).toLinearMap) ≤ 2 := by
  cases nonempty_fintype ι
  obtain ⟨φ, hφ⟩ : ∃ φ : J × J → ι → ℝ, φ = fun p => fun i => f i (Uc p.1 p.2) := ⟨_, rfl⟩
  rw [← hφ]
  -- the strongly regular pairs
  have h1 : ∀ p₀ ∈ Om ×ˢ Om, StronglyRegular p₀.1 p₀.2 →
      Module.finrank ℝ (LinearMap.range (fderiv ℝ φ p₀).toLinearMap) ≤ 2 := by
    intro p₀ hp₀ hr
    obtain ⟨θ, hθ, h2⟩ := exists_local_angles hp₀ hr
    obtain ⟨H, hH⟩ : ∃ H : ℝ × ℝ → ι → ℝ,
      H = fun θ => fun i => f i (act (dS (ang θ) (ang_isTor θ), 1)) := ⟨_, rfl⟩
    have h3 : φ =ᶠ[𝓝 p₀] H ∘ θ := by
      filter_upwards [h2] with p hp
      obtain ⟨g, hg⟩ := hp
      rw [hφ, hH]
      funext i
      change f i (Uc p.1 p.2) = f i _
      rw [hg, (hf i).1]
    have h4 : DifferentiableAt ℝ H (θ p₀) := by
      rw [hH, differentiableAt_pi]
      intro i
      obtain ⟨-, F, hF, hF'⟩ := hf i
      simp only [hF']
      exact (hF.comp ang_contDiff).differentiable one_ne_zero _
    rw [h3.fderiv_eq, fderiv_comp p₀ h4 hθ]
    refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_prod, Module.finrank_self]
  -- the rank is lower semicontinuous
  by_contra h2
  push Not at h2
  have h3 : ∀ T : (J × J) →L[ℝ] (ι → ℝ), ((3 : ℕ) : Cardinal) ≤ T.toLinearMap.rank ↔
      2 < Module.finrank ℝ (LinearMap.range T.toLinearMap) := fun T => by
    rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]; rfl
  have h4 : ContinuousAt (fderiv ℝ φ) p := by
    rw [hφ]
    exact ((class_contDiffAt hf hp).fderiv_right (m := 0) (by norm_num)).continuousAt
  have h5 := h4.preimage_mem_nhds
    ((isOpen_setOfPred_nat_le_rank 3).mem_nhds ((h3 _).2 h2))
  have hO := (isOpen_Om.prod isOpen_Om).mem_nhds hp
  obtain ⟨-, h6, -⟩ := stronglyRegular_open_dense (isOpen_Om.prod isOpen_Om) le_rfl
  obtain ⟨z, hz1, hz2, hz3⟩ := mem_closure_iff_nhds.1 (h6 hp) _ (inter_mem h5 hO)
  exact absurd (h1 z hz2 hz3) (not_le.2 ((h3 _).1 hz1.1))

/-- The traces of the powers are continuously differentiable class functions. -/
lemma isC1Class_trace (m : ℕ) : IsC1Class fun u => LinearMap.trace ℝ J (F4.toEnd u ^ m) := by
  refine ⟨fun g u => ?_, ?_⟩
  · change LinearMap.trace ℝ J (F4.toEnd (g * u * g⁻¹) ^ m) = _
    rw [← F4.toEnd_pow, conj_pow, F4.toEnd_mul, F4.toEnd_mul, LinearMap.trace_mul_comm,
      ← mul_assoc, ← F4.toEnd_mul, inv_mul_cancel, F4.toEnd_one, one_mul, F4.toEnd_pow]
  · let T : (J →L[ℝ] J) →ₗ[ℝ] ℝ := LinearMap.trace ℝ J ∘ₗ ContinuousLinearMap.coeLM ℝ
    refine ⟨fun A => T (A ^ m), T.toContinuousLinearMap.contDiff.comp (contDiff_id.pow m),
      fun u => ?_⟩
    change LinearMap.trace ℝ J (F4.toEnd u ^ m) = LinearMap.trace ℝ J _
    congr 1
    rw [← F4.toEnd_pow]
    refine LinearMap.ext fun x => ?_
    change (u ^ m) x = (F4.toCLM u ^ m) x
    induction m generalizing x with
    | zero => rfl
    | succ m ih => rw [pow_succ, F4.mul_apply, ih, pow_succ]; rfl

/-- **Corollary 6.20** and **Corollary 6.27**: the four class features `tr 𝒰^m`, `m = 1, …, 4`,
have a Jacobian matrix of rank at most two at every pair of `Ω × Ω`. -/
theorem trace_rank_le_two {p : J × J} (hp : p ∈ Om ×ˢ Om) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun p : J × J => fun m : Fin 4 =>
      LinearMap.trace ℝ J (F4.toEnd (Uc p.1 p.2) ^ (m + 1 : ℕ))) p).toLinearMap) ≤ 2 :=
  class_rank_le_two (f := fun (m : Fin 4) u => LinearMap.trace ℝ J (F4.toEnd u ^ (m + 1 : ℕ)))
    (fun m => isC1Class_trace (m + 1)) hp

end AlbertPairChannels
