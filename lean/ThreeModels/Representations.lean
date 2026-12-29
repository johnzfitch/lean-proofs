/-
"Three Models, One Forcing", the last sentence of Theorem 7.4 and Corollary 7.5: the principal
series `π_{s,k}` and the space `D_k` as representations of `Mp₂(ℝ)`, and the statement that they
descend to `SL₂(ℝ)` only for integer weights.

A representation is a group homomorphism into the endomorphisms of a complex vector space, and it
descends if it factors through the projection `Mp₂(ℝ) → SL₂(ℝ)`. By `descends_iff` this is decided
by the non-trivial element of the kernel. It acts by `(-1)^m` in weight `m/2`. The statement is
proved for `π_{s,k}` as a space of functions on the group, for its model on the line for
`Re s = 1/2`, and for `D_k`.
-/
import ThreeModels.Cocycle
import ThreeModels.DiscreteSeries
import ThreeModels.LineModel

namespace ThreeModels

open Complex MeasureTheory Set
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups Manifold

/-! ### The principal series -/

/-- The vector space of `π_{s,k}`. -/
def PS (s : ℂ) (k : ℝ) : Submodule ℂ (Mp → ℂ) where
  carrier := {v | InPS s k v}
  add_mem' := fun {v w} hv hw => ⟨fun x y hy g => by
    simp only [Pi.add_apply]; rw [hv.1 x y hy, hw.1 x y hy]; ring, fun g => by
    simp only [Pi.add_apply]; rw [hv.2, hw.2]; ring⟩
  zero_mem' := ⟨fun x y hy g => by simp, fun g => by simp⟩
  smul_mem' := fun c v hv => ⟨fun x y hy g => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hv.1 x y hy]; ring, fun g => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hv.2]; ring⟩

lemma InPS.translate {s : ℂ} {k : ℝ} {v : Mp → ℂ} (h : InPS s k v) (h' : Mp) :
    InPS s k fun g => v (g * h') :=
  ⟨fun x y hy g => by
    change v (Mp.nUp x * Mp.aUp y hy * g * h') = _
    rw [mul_assoc, h.1 x y hy], fun g => by
    change v (Mp.kUp Real.pi * g * h') = _
    rw [mul_assoc, h.2]⟩

/-- **The representation `π_{s,k}`** of `Mp₂(ℝ)` by right translations, `(π(h)v)(g) = v(gh)`. -/
noncomputable def psRep (s : ℂ) (k : ℝ) : Mp →* Module.End ℂ (PS s k) where
  toFun h :=
    { toFun := fun v => ⟨fun g => v.1 (g * h), InPS.translate v.2 h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v g; simp
  map_mul' h h' := by
    ext v g; simp [mul_assoc]

/-- **`𝒥_0` maps `π_{s,k}` to `π_{1-s,k}`.** With `jacquet_translate` it commutes with the group. -/
theorem jacquet_zero_inPS {s : ℂ} {k : ℝ} {v : Mp → ℂ} (h : InPS s k v) :
    InPS (1 - s) k (jacquet 0 v) := by
  refine ⟨jacquet_zero_left h.1, fun g => ?_⟩
  rw [jacquet, jacquet, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [← mul_assoc, ← kUp_pi_comm, mul_assoc, h.2, mul_assoc]

/-- **`π_{s,k}` descends to `SL₂(ℝ)` exactly for integer `k`**, `k = m/2`. For every `s` and every
`k ∈ ½ + ℤ`, in particular for `k = 3/2`, it does not descend. -/
theorem psRep_descends_iff (s : ℂ) (m : ℤ) :
    (∃ ρ : SL(2, ℝ) →* Module.End ℂ (PS s (m / 2)), psRep s (m / 2) = ρ.comp Mp.proj) ↔
      Even m := by
  rw [descends_iff, Mp.kUp_two_pi]
  constructor
  · intro h
    have h1 : vec s m ∈ PS s (m / 2) := (vec_inPS_iff s m m).2 ⟨0, by ring⟩
    have h2 := congrArg (fun T : Module.End ℂ (PS s (m / 2)) => (T ⟨vec s m, h1⟩).1 1) h
    change vec s m (1 * Mp.eps) = vec s m 1 at h2
    rw [rightType_eps (vec_right s m), vec_one, mul_one] at h2
    by_contra h3
    rw [Int.not_even_iff_odd] at h3
    rw [h3.neg_one_zpow] at h2
    norm_num at h2
  · intro h
    ext v g
    change v.1 (g * Mp.eps) = v.1 g
    have h1 : g * Mp.eps = Mp.kUp Real.pi * (Mp.kUp Real.pi * g) := by
      rw [← mul_assoc, ← Mp.kUp_add, ← two_mul, Mp.kUp_two_pi, Mp.eps_comm]
    rw [h1, v.2.2, v.2.2, ← mul_assoc, ← exp_add]
    obtain ⟨j, rfl⟩ := h
    have h2 : exp (Real.pi * (((j + j : ℤ) / 2 : ℝ) : ℂ) * I +
        Real.pi * (((j + j : ℤ) / 2 : ℝ) : ℂ) * I) = 1 :=
      exp_eq_one_iff.2 ⟨j, by push_cast; ring⟩
    rw [h2, one_mul]

/-- **`π_{s,3/2}` does not descend to `SL₂(ℝ)`**, for every `s`. -/
theorem psRep_three_halves (s : ℂ) :
    ¬ ∃ ρ : SL(2, ℝ) →* Module.End ℂ (PS s (3 / 2)), psRep s (3 / 2) = ρ.comp Mp.proj := by
  have h := psRep_descends_iff s 3
  rw [show (((3 : ℤ) : ℝ) / 2) = 3 / 2 by norm_num] at h
  exact fun h1 => absurd (h.1 h1) (by decide)

/-! ### The model on the line -/

lemma line_eps (s : ℂ) (m : ℤ) (f : ℝ → ℂ) : line s m Mp.eps f = fun x => (-1) ^ m * f x := by
  have h1 : ∀ x, Mp.eps.lj x = 1 := fun x => by simp [Mp.lj]
  have h2 : ∀ x, Mp.eps.mob x = x := fun x => by simp [Mp.mob, h1]
  have h3 : ∀ x, Mp.eps.bd x = -1 := fun x =>
    tendsto_nhds_unique (Mp.eps.tendsto_root (by rw [h1]; exact one_ne_zero) (tendsto_vert x))
      tendsto_const_nhds
  funext x
  rw [line, h1, h2, h3, abs_one, ofReal_one, one_cpow, mul_one, zpow_neg, ← inv_zpow, inv_neg,
    inv_one]

/-- **The unitary representation `π_{s,k}` on `L²(ℝ)`, `Re s = 1/2`, descends to `SL₂(ℝ)` exactly
for integer `k`**, `k = m/2`. -/
theorem lineRep_descends_iff {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) :
    (∃ ρ : SL(2, ℝ) →* (L2R →ₗᵢ[ℂ] L2R), lineRep hs m = ρ.comp Mp.proj) ↔ Even m := by
  have he : Mp.eps⁻¹ = Mp.eps := inv_eq_of_mul_eq_one_right Mp.eps_mul_self
  have h0 : ∀ f : L2R, lineRep hs m Mp.eps f =ᵐ[volume] fun x => (-1) ^ m * f x := fun f => by
    have h := lineRep_ae hs m Mp.eps f
    rwa [he, line_eps] at h
  rw [descends_iff, Mp.kUp_two_pi]
  constructor
  · intro h
    by_contra h3
    rw [Int.not_even_iff_odd] at h3
    set f : L2R := indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) 1
      with hf
    have h1 := h0 f
    rw [h, h3.neg_one_zpow] at h1
    have h2 : f = 0 := by
      refine Lp.ext ?_
      filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h4 h5
      rw [h5, Pi.zero_apply]
      change f x = -1 * f x at h4
      linear_combination (1 / 2 : ℂ) * h4
    have h4 := norm_indicatorConstLp (p := 2) (μ := (volume : Measure ℝ))
      (hs := measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (hμs := by simp) (c := (1 : ℂ))
      two_ne_zero ENNReal.ofNat_ne_top
    rw [← hf, h2, norm_zero] at h4
    simp at h4
  · intro h
    ext f : 1
    refine Lp.ext ((h0 f).trans (.of_forall fun x => ?_))
    simp only [h.neg_one_zpow, one_mul]
    rfl

/-! ### The representation `D_k` -/

lemma aesm_inDH {m : ℤ} {F : ℍ → ℂ} (hF : InDH m F) :
    AEStronglyMeasurable F (volume : Measure ℍ) := hF.1.continuous.aestronglyMeasurable

/-- The vector space `D_k`, `k = m/2`. -/
def DS (m : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {F | InDH m F}
  add_mem' := fun {F G} hF hG => by
    refine ⟨hF.1.add hG.1, ((hF.2.add hG.2).const_mul 2).mono' ?_ (.of_forall fun τ => ?_)⟩
    · have h1 : Continuous fun τ : ℍ => τ.im ^ (m / 2 : ℝ) :=
        UpperHalfPlane.continuous_im.rpow_const fun τ => Or.inl τ.im_pos.ne'
      exact (((hF.1.continuous.add hG.1.continuous).norm.pow 2).mul h1).aestronglyMeasurable
    · have h1 : 0 ≤ τ.im ^ (m / 2 : ℝ) := Real.rpow_nonneg τ.im_pos.le _
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      have h2 : ‖F τ + G τ‖ ^ 2 ≤ 2 * (‖F τ‖ ^ 2 + ‖G τ‖ ^ 2) := by
        have := norm_add_le (F τ) (G τ)
        nlinarith [norm_nonneg (F τ + G τ), sq_nonneg (‖F τ‖ - ‖G τ‖), norm_nonneg (F τ),
          norm_nonneg (G τ)]
      calc _ ≤ 2 * (‖F τ‖ ^ 2 + ‖G τ‖ ^ 2) * τ.im ^ (m / 2 : ℝ) := by gcongr
        _ = _ := by ring
  zero_mem' := ⟨mdifferentiable_const, by simp⟩
  smul_mem' := fun c F hF => by
    refine ⟨hF.1.const_smul c, (hF.2.const_mul (‖c‖ ^ 2)).congr (.of_forall fun τ => ?_)⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    ring

/-- **The representation `D_k`**, `k = m/2`, of `Mp₂(ℝ)`, with the left action `lrep`. By
`lrep_inDH` it is unitary. -/
noncomputable def dsRep (m : ℤ) : Mp →* Module.End ℂ (DS m) where
  toFun g :=
    { toFun := fun F => ⟨lrep m g F.1, (lrep_inDH m g F.2).1⟩
      map_add' := fun F G => Subtype.ext (slash_add m _ F.1 G.1)
      map_smul' := fun c F => Subtype.ext (slash_smul m _ c F.1) }
  map_one' := by
    ext F : 2; exact lrep_one m F.1
  map_mul' g h := by
    ext F : 2; exact lrep_mul m g h F.1

/-- The non-trivial element of the kernel acts by `(-1)^m` on functions on the upper half-plane with
the left action of weight `m/2`. For `m = 3`, in particular on `D_{3/2}`, this is `-1`. -/
theorem lrep_eps (m : ℤ) (F : ℍ → ℂ) : lrep m Mp.eps F = fun τ => (-1) ^ m * F τ := by
  have h : (Mp.flip Mp.eps)⁻¹ = Mp.eps := by
    have h1 : Mp.flip Mp.eps = Mp.eps := by
      rw [← Mp.kUp_two_pi, Mp.flip_kUp, ← mul_one (Mp.kUp (2 * Real.pi)),
        ← Mp.eps_mul_self, ← mul_assoc]
      rw [← Mp.kUp_two_pi, ← Mp.kUp_add, ← Mp.kUp_add]
      have h2 : Mp.kUp (4 * Real.pi) = 1 := kUp_four_pi
      rw [show (2 * Real.pi + 2 * Real.pi + 2 * Real.pi : ℝ) = -(2 * Real.pi) + 4 * Real.pi +
        4 * Real.pi by ring, Mp.kUp_add, Mp.kUp_add, h2, mul_one, mul_one]
    rw [h1, inv_eq_iff_mul_eq_one, Mp.eps_mul_self]
  rw [lrep, h, slash_eps]

/-- **`D_k` descends to `SL₂(ℝ)` exactly for integer `k`**, `k = m/2 > 1`. In particular `D_{3/2}`
does not descend. For `k > 1` the space is not zero. -/
theorem dsRep_descends_iff {m : ℤ} (hm : 2 < m) :
    (∃ ρ : SL(2, ℝ) →* Module.End ℂ (DS m), dsRep m = ρ.comp Mp.proj) ↔ Even m := by
  rw [descends_iff, Mp.kUp_two_pi]
  constructor
  · intro h
    have h1 := congrArg (fun T : Module.End ℂ (DS m) =>
      (T ⟨lowV m 0, lowV_inDH hm 0⟩).1 UpperHalfPlane.I) h
    change lrep m Mp.eps (lowV m 0) UpperHalfPlane.I = lowV m 0 UpperHalfPlane.I at h1
    have h2 : lowV m 0 UpperHalfPlane.I ≠ 0 := by
      rw [lowV, pow_zero, one_mul]; exact zpow_ne_zero _ (qrt_ne _)
    rw [lrep_eps] at h1
    by_contra h3
    rw [Int.not_even_iff_odd] at h3
    rw [h3.neg_one_zpow] at h1
    exact h2 (by linear_combination -(1 / 2 : ℂ) * h1)
  · intro h
    ext F : 2
    change lrep m Mp.eps F.1 = F.1
    rw [lrep_eps, h.neg_one_zpow]
    funext τ; rw [one_mul]

/-- **`D_{3/2}` does not descend to `SL₂(ℝ)`**. -/
theorem dsRep_three_halves :
    ¬ ∃ ρ : SL(2, ℝ) →* Module.End ℂ (DS 3), dsRep 3 = ρ.comp Mp.proj := fun h =>
  absurd ((dsRep_descends_iff (by norm_num)).1 h) (by decide)

end ThreeModels
