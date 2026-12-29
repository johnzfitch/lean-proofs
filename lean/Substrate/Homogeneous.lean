/-
"The Substrate" (paper 06 of the shadow series), Section 2: the upper half-plane as a homogeneous
space of `SL(2, ℝ)`.

* The action (1) is transitive, the stabilizer of `i` is `SO(2)`, equation (2), and `g SO(2) ↦ g i`
  is a homeomorphism of `SL(2, ℝ) / SO(2)` onto the upper half-plane that commutes with the action,
  equation (3).
* The Iwasawa decomposition (4): every `g` is `n a k` in exactly one way. `N` acts by translations,
  `A` by dilations and `K` by rotations about `i`, and the orbit of `i` under `A` is the imaginary
  axis.
* `SO(2)` has a character `e^{ikθ}` only for integers `k` (Sections 2.3 and 8.2).
* The invariance statements of (F2): the only nonempty invariant subset is the whole half-plane, the
  imaginary axis is invariant under `A` and not under `SL(2, ℝ)`, a half-plane `{Im τ > h}` is
  invariant under `N`, and a bounded interval on the imaginary axis is invariant under no nontrivial
  dilation.
-/
import Substrate.Laplacian
import Substrate.Scopes
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

namespace Substrate

open Real Set MatrixGroups UpperHalfPlane Pointwise

/-! ### The action, equations (1) to (3) -/

/-- **Section 2.1.** The action is transitive. -/
theorem transitive (τ τ' : ℍ) : ∃ g : SL(2, ℝ), g • τ = τ' := MulAction.exists_smul_eq _ τ τ'

/-- The rotation matrix `(cos θ, sin θ; -sin θ, cos θ)`. -/
noncomputable def rot (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![cos θ, sin θ; -sin θ, cos θ], by simp [Matrix.det_fin_two, ← sq]⟩

lemma exists_rot {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Ico 0 (2 * π), cos θ = x ∧ sin θ = y := by
  set z : ℂ := ⟨x, y⟩ with hz
  have h1 : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, sqrt_one]
  have h2 : z ≠ 0 := by rw [← norm_ne_zero_iff, h1]; exact one_ne_zero
  refine ⟨toIcoMod two_pi_pos 0 z.arg, ?_, ?_, ?_⟩
  · simpa using toIcoMod_mem_Ico two_pi_pos 0 z.arg
  · rw [toIcoMod, zsmul_eq_mul, cos_sub_int_mul_two_pi, Complex.cos_arg h2, h1, div_one]
  · rw [toIcoMod, zsmul_eq_mul, sin_sub_int_mul_two_pi, Complex.sin_arg, h1, div_one]

/-- The angle in `[0, 2π)` is determined by the matrix. -/
lemma rot_injOn : InjOn rot (Ico 0 (2 * π)) := by
  intro θ hθ θ' hθ' h
  have h1 : cos θ = cos θ' := congrArg (fun g : SL(2, ℝ) => g 0 0) h
  have h2 : sin θ = sin θ' := congrArg (fun g : SL(2, ℝ) => g 0 1) h
  have h3 : (θ : Angle) = θ' := Angle.cos_sin_inj h1 h2
  obtain ⟨n, hn⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 h3
  have h4 : (-1 : ℝ) < n := by
    by_contra hcon
    push Not at hcon
    nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, pi_pos]
  have h5 : (n : ℝ) < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, pi_pos]
  have h6 : n = 0 := by
    have h7 : (-1 : ℤ) < n := by exact_mod_cast h4
    have h8 : n < 1 := by exact_mod_cast h5
    omega
  rw [h6] at hn
  simp at hn
  linarith

lemma smul_I_eq (g : SL(2, ℝ)) : g • I = I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  rw [UpperHalfPlane.ext_iff, coe_smul_eq, moebius, div_eq_iff]
  · rw [cocycle, Complex.ext_iff]
    simp [mul_add, and_comm]
  · exact cocycle_ne_zero I.im_pos

/-- **Equation (2).** The stabilizer of `i` in `SL(2, ℝ)` is `SO(2)`, the group of the rotation
matrices with `θ` in `[0, 2π)`. -/
theorem stabilizer_I (g : SL(2, ℝ)) :
    g ∈ MulAction.stabilizer SL(2, ℝ) I ↔ ∃ θ ∈ Ico 0 (2 * π), g = rot θ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rwa [Matrix.det_fin_two] at this
  rw [MulAction.mem_stabilizer_iff, smul_I_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, hθ, h3, h4⟩ := exists_rot (x := g 0 0) (y := g 0 1) (by
      rw [← h1] at hdet; rw [h2] at hdet ⊢; linarith)
    refine ⟨θ, hθ, Subtype.ext (Matrix.ext fun i j => ?_)⟩
    fin_cases i <;> fin_cases j <;> simp [rot, h3, h4, h1, h2]
  · rintro ⟨θ, -, rfl⟩
    simp [rot]

/-- **Equation (3).** The map `g SO(2) ↦ g i` is a homeomorphism of `SL(2, ℝ) / SO(2)` onto the
upper half-plane, and it commutes with the action of `SL(2, ℝ)`. -/
theorem homogeneous : ∃ e : SL(2, ℝ) ⧸ MulAction.stabilizer SL(2, ℝ) I ≃ₜ ℍ,
    (∀ g : SL(2, ℝ), e (QuotientGroup.mk g) = g • I) ∧
      ∀ (g : SL(2, ℝ)) (x : SL(2, ℝ) ⧸ MulAction.stabilizer SL(2, ℝ) I), e (g • x) = g • e x := by
  refine ⟨{ toFun := MulAction.ofQuotientStabilizer SL(2, ℝ) I
            invFun := fun τ => QuotientGroup.mk τ.toSL2R
            left_inv := fun x => MulAction.injective_ofQuotientStabilizer _ _ ?_
            right_inv := fun τ => ?_
            continuous_toFun := ?_
            continuous_invFun := continuous_quotient_mk'.comp continuous_toSL2R },
    fun g => MulAction.ofQuotientStabilizer_mk _ _ g,
    fun g x => MulAction.ofQuotientStabilizer_smul _ _ g x⟩
  · rw [MulAction.ofQuotientStabilizer_mk, toSL2R_smul_I]
  · exact toSL2R_smul_I τ
  · exact Continuous.quotient_lift (continuous_id.smul continuous_const) _

/-! ### The Iwasawa decomposition, equation (4) -/

/-- The elements `(1, b; 0, 1)` of `N`. -/
def nMat (b : ℝ) : SL(2, ℝ) := ⟨!![1, b; 0, 1], by simp⟩

/-- The elements `(a, 0; 0, a⁻¹)` of `A`, `a > 0`. -/
noncomputable def aMat (a : ℝ) (ha : 0 < a) : SL(2, ℝ) :=
  ⟨!![a, 0; 0, a⁻¹], by simp [ha.ne']⟩

/-- `N` acts by horizontal translations, `τ ↦ τ + b`. -/
theorem nMat_smul (b : ℝ) (τ : ℍ) : ((nMat b • τ : ℍ) : ℂ) = τ + b := by
  rw [coe_smul_eq]; simp [moebius, cocycle, nMat]

/-- `A` acts by dilations, `τ ↦ a² τ`. -/
theorem aMat_smul {a : ℝ} (ha : 0 < a) (τ : ℍ) :
    ((aMat a ha • τ : ℍ) : ℂ) = (a : ℂ) ^ 2 * τ := by
  rw [coe_smul_eq]; simp [moebius, cocycle, aMat]; ring

/-- `K` fixes `i`. -/
theorem rot_smul (θ : ℝ) : rot θ • I = I := (smul_I_eq _).2 (by simp [rot])

/-- `cτ + d` for the rotation by `θ` at the point `i` is `e^{-iθ}`. -/
lemma cocycle_rot (θ : ℝ) : cocycle (rot θ) Complex.I = Complex.exp (-θ * Complex.I) := by
  rw [Complex.exp_mul_I]
  simp [cocycle, rot]
  ring

/-- **Section 2.2.** `K` acts as hyperbolic rotation about `i`: the rotation matrix with the angle
`θ` fixes `i`, it preserves the distance to `i`, and its derivative at `i` is the multiplication by
`e^{2iθ}`. -/
theorem rot_rotation (θ : ℝ) : rot θ • I = I ∧ (∀ τ : ℍ, dist (rot θ • τ) I = dist τ I) ∧
    HasDerivAt (moebius (rot θ)) (Complex.exp (2 * θ * Complex.I)) Complex.I := by
  refine ⟨rot_smul θ, fun τ => ?_, ?_⟩
  · conv_lhs => rw [← rot_smul θ]
    exact dist_smul _ _ _
  · refine (hasDerivAt_moebius (g := rot θ) I.im_pos).congr_deriv ?_
    rw [coe_I, cocycle_rot, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- **Sections 2.3 and 8.2.** The characters of the stabilizer `SO(2)` that are relevant for weight
`k` exist for integers only: there is a homomorphism `χ` with `χ(rot θ) = e^{ikθ}` for all `θ`
exactly when `k` is an integer. For `k = 3/2` there is none, and the double cover is needed. For an
integer `k` the character is `(ci + d)^{-k}`. -/
theorem character_iff (k : ℝ) : (∃ χ : MulAction.stabilizer SL(2, ℝ) I →* ℂ,
    ∀ g : MulAction.stabilizer SL(2, ℝ) I, ∀ θ : ℝ, (g : SL(2, ℝ)) = rot θ →
      χ g = Complex.exp (Complex.I * k * θ)) ↔ ∃ n : ℤ, k = n := by
  constructor
  · rintro ⟨χ, h⟩
    -- the angle `2π` gives the matrix `1`
    have h1 := h 1 (2 * π) (Subtype.ext (by simp [rot, Matrix.one_fin_two]))
    rw [map_one, eq_comm, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨n, ?_⟩
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [pi_pos.ne']
    have h3 : ((k - n : ℝ) : ℂ) * (2 * π * Complex.I) = 0 := by
      push_cast at hn ⊢
      linear_combination hn
    have h4 := (mul_eq_zero.1 h3).resolve_right h2
    exact sub_eq_zero.1 (by exact_mod_cast h4)
  · rintro ⟨n, rfl⟩
    refine ⟨{ toFun := fun g => cocycle g Complex.I ^ (-n)
              map_one' := by simp [cocycle]
              map_mul' := fun g h => ?_ }, fun g θ hg => ?_⟩
    · have h1 : moebius h Complex.I = Complex.I := by
        have h2 := congrArg (fun τ : ℍ => (τ : ℂ)) (MulAction.mem_stabilizer_iff.1 h.2)
        simpa only [coe_smul_eq, coe_I] using h2
      rw [Subgroup.coe_mul, cocycle_mul _ _ (show Complex.I ∈ halfPlane from I.im_pos), h1,
        mul_zpow]
    · change cocycle g Complex.I ^ (-n) = _
      rw [hg, cocycle_rot, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring

lemma nMat_aMat_smul (b : ℝ) {a : ℝ} (ha : 0 < a) :
    (((nMat b * aMat a ha) • I : ℍ) : ℂ) = b + (a ^ 2 : ℝ) * Complex.I := by
  rw [mul_smul, nMat_smul, aMat_smul, coe_I]; push_cast; ring

/-- **The Iwasawa decomposition, equation (4).** Every `g` in `SL(2, ℝ)` is `n a k` with `n` in `N`,
`a` in `A` and `k` in `SO(2)`, in exactly one way. -/
theorem iwasawa (g : SL(2, ℝ)) :
    ∃! p : ℝ × {a : ℝ // 0 < a} × Ico 0 (2 * π),
      g = nMat p.1 * aMat p.2.1 p.2.1.2 * rot p.2.2 := by
  set τ : ℍ := g • I with hτ
  have hs : 0 < √τ.im := sqrt_pos.2 τ.im_pos
  have h1 : (nMat τ.re * aMat _ hs) • I = τ := by
    refine UpperHalfPlane.ext ?_
    rw [nMat_aMat_smul, sq_sqrt τ.im_pos.le]
    exact Complex.re_add_im (τ : ℂ)
  obtain ⟨θ, hθ, h2⟩ := (stabilizer_I ((nMat τ.re * aMat _ hs)⁻¹ * g)).1 (by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hτ, inv_smul_eq_iff, h1])
  refine ⟨(τ.re, ⟨_, hs⟩, ⟨θ, hθ⟩), ?_, ?_⟩
  · change g = nMat τ.re * aMat _ hs * rot θ
    rw [← h2, mul_inv_cancel_left]
  · rintro ⟨b, ⟨a, ha⟩, ⟨θ', hθ'⟩⟩ h3
    replace h3 : g = nMat b * aMat a ha * rot θ' := h3
    have h4 : (τ : ℂ) = b + (a ^ 2 : ℝ) * Complex.I := by
      rw [hτ, h3, mul_smul, rot_smul, nMat_aMat_smul]
    have hb : b = τ.re := by
      have h5 := congrArg Complex.re h4
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero,
        add_zero] at h5
      exact h5.symm
    have ha' : a = √τ.im := by
      have h5 := congrArg Complex.im h4
      have h6 : τ.im = a ^ 2 := by
        simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one,
          zero_add] at h5
        exact h5
      rw [h6, sqrt_sq ha.le]
    subst hb ha'
    have h7 : rot θ' = rot θ := by rw [← h2, h3, inv_mul_cancel_left]
    have h8 := rot_injOn hθ' hθ h7
    subst h8
    rfl

lemma axisPoint_im {y : ℝ} (hy : 0 < y) : (axisPoint y hy).im = y := by
  change (y * Complex.I).im = y; simp

lemma aMat_smul_axisPoint {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    aMat a ha • axisPoint y hy = axisPoint (a ^ 2 * y) (by positivity) := by
  refine UpperHalfPlane.ext ?_
  rw [aMat_smul]
  change (a : ℂ) ^ 2 * (y * Complex.I) = ((a ^ 2 * y : ℝ) : ℂ) * Complex.I
  push_cast; ring

lemma I_eq : I = axisPoint 1 one_pos := by
  refine UpperHalfPlane.ext ?_
  change Complex.I = ((1 : ℝ) : ℂ) * Complex.I
  simp

/-- The orbit of `i` under `A` is the imaginary axis `{iy : y > 0}`. -/
theorem orbit_I : {τ : ℍ | ∃ a, ∃ ha : 0 < a, τ = aMat a ha • I} = recencyAxis := by
  ext τ
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, _, by rw [I_eq, aMat_smul_axisPoint]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨√y, sqrt_pos.2 hy, ?_⟩
    rw [I_eq, aMat_smul_axisPoint]
    refine UpperHalfPlane.ext ?_
    change (y : ℂ) * Complex.I = ((√y ^ 2 * 1 : ℝ) : ℂ) * Complex.I
    rw [sq_sqrt hy.le, mul_one]

/-! ### (F2): invariant subsets -/

/-- **(F2), first part.** The only nonempty subset of the upper half-plane that is invariant under
`SL(2, ℝ)` is the whole half-plane. -/
theorem invariant_eq_univ {S : Set ℍ} (hS : S.Nonempty) (h : ∀ g : SL(2, ℝ), g • S = S) :
    S = univ := by
  obtain ⟨τ, hτ⟩ := hS
  refine eq_univ_of_forall fun τ' => ?_
  obtain ⟨g, rfl⟩ := transitive τ τ'
  rw [← h g]
  exact smul_mem_smul_set hτ

/-- **(F2), second part.** The imaginary axis is invariant under `A` and not under `SL(2, ℝ)`. -/
theorem axis_invariant : (∀ a, ∀ ha : 0 < a, aMat a ha • recencyAxis = recencyAxis) ∧
    ¬ ∀ g : SL(2, ℝ), g • recencyAxis = recencyAxis := by
  refine ⟨fun a ha => ?_, fun h => ?_⟩
  · ext τ
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, _, aMat_smul_axisPoint ha hy⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨axisPoint (y / a ^ 2) (by positivity), ⟨_, _, rfl⟩, ?_⟩
      change aMat a ha • axisPoint _ _ = _
      rw [aMat_smul_axisPoint]
      congr 1
      field_simp
  · have h1 : nMat 1 • I ∈ recencyAxis := by
      rw [← h (nMat 1)]
      exact smul_mem_smul_set ⟨1, one_pos, I_eq⟩
    obtain ⟨y, hy, h2⟩ := h1
    have h3 := congrArg (fun τ : ℍ => (τ : ℂ).re) h2
    simp only [nMat_smul] at h3
    simp [axisPoint] at h3

/-- **(F2), third part.** The horocyclic neighbourhood `{Im τ > h}` of the cusp at infinity is
invariant under `N`. -/
theorem horocyclic_invariant (h b : ℝ) : nMat b • {τ : ℍ | h < τ.im} = {τ : ℍ | h < τ.im} := by
  have key : ∀ (b : ℝ) (τ : ℍ), (nMat b • τ).im = τ.im := fun b τ => by
    have := congrArg Complex.im (nMat_smul b τ)
    simpa using this
  ext τ
  rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq,
    ← key b ((nMat b)⁻¹ • τ), smul_inv_smul]

/-- The dilation `(a, 0; 0, a⁻¹)` carries the segment of `X` to the segment of `a² X`. -/
theorem aMat_smul_segment (X : Interval) {a : ℝ} (ha : 0 < a) :
    aMat a ha • X.segment = (X.scale (a ^ 2) (by positivity)).segment := by
  have h2 : 0 < a ^ 2 := by positivity
  ext τ
  constructor
  · rintro ⟨_, ⟨y, hy, hy0, rfl⟩, rfl⟩
    exact ⟨_, ⟨mul_le_mul_of_nonneg_left hy.1 h2.le, mul_le_mul_of_nonneg_left hy.2 h2.le⟩, _,
      aMat_smul_axisPoint ha hy0⟩
  · rintro ⟨y, hy, hy0, rfl⟩
    refine ⟨axisPoint (y / a ^ 2) (by positivity), ⟨_, ⟨?_, ?_⟩, _, rfl⟩, ?_⟩
    · rw [le_div_iff₀ h2, mul_comm]; exact hy.1
    · rw [div_le_iff₀ h2, mul_comm]; exact hy.2
    · change aMat a ha • axisPoint _ _ = _
      rw [aMat_smul_axisPoint]
      congr 1
      field_simp

/-- **(F2), last part.** A bounded interval on the imaginary axis is invariant under no nontrivial
dilation. -/
theorem segment_invariant (X : Interval) {a : ℝ} (ha : 0 < a) :
    aMat a ha • X.segment = X.segment ↔ a = 1 := by
  rw [aMat_smul_segment]
  constructor
  · intro h
    have h1 := le_antisymm (segment_subset.1 h.subset) (segment_subset.1 h.symm.subset)
    have h2 : a ^ 2 * X.a = X.a := congrArg Interval.a h1
    have h3 : a ^ 2 = 1 := mul_right_cancel₀ X.pos.ne' (h2.trans (one_mul _).symm)
    exact (pow_eq_one_iff_of_nonneg ha.le two_ne_zero).1 h3
  · rintro rfl
    congr 1
    ext <;> simp [Interval.scale]

end Substrate
