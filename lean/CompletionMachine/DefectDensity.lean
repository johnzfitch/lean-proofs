/- Density of the algebraic defect span for Γ₁ in the compact-open sense.
Each compact set admits uniform approximation by finite linear combinations
using any tail of the matrices g T ^ (-n), with g = (1 0; -4f² 1). -/
import CompletionMachine.Augmentation
import CompletionMachine.MomentDensity

namespace CompletionMachine
open Filter Set Topology MeasureTheory Complex CongruenceSubgroup ModularGroup MulOpposite
noncomputable section

def lowerCusp (f : ℕ) : Gamma1' (4 * f ^ 2) := by
  let A := lowerFour ^ (-((f : ℤ) ^ 2))
  have ha : A ∈ Gamma0 (4 * f ^ 2) := by
    unfold A
    rw [Gamma0_mem, lowerFour_zpow]
    have h := ZMod.natCast_self (4 * f ^ 2)
    push_cast at h
    simp [h]
  exact ⟨⟨A, ha⟩, by
    rw [Gamma1_mem']
    change ((A.1 1 1 : ℤ) : ZMod (4 * f ^ 2)) = 1
    simp [A, lowerFour_zpow]⟩

def backShift (N n : ℕ) : Gamma1' N :=
  ⟨⟨T ^ (-(n : ℤ)), by rw [Gamma0_mem, ModularGroup.coe_T_zpow]; simp⟩, by
    rw [Gamma1_mem']
    change (((T ^ (-(n : ℤ))).1 1 1 : ℤ) : ZMod N) = 1
    rw [ModularGroup.coe_T_zpow]; simp⟩

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
local notation "N" => (4 * f ^ 2)

lemma lowerCusp_neg : (lowerCusp f).1.1.1 1 0 < 0 := by
  have hf := NeZero.pos f
  change (lowerFour ^ (-((f : ℤ) ^ 2))).1 1 0 < 0
  rw [lowerFour_zpow]
  change 4 * -((f : ℤ) ^ 2) < 0
  exact mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos (by positivity))

omit [NeZero f] in
lemma shift_slash (F : SlashFun (jChi_cocycle χ)) (n : ℕ) (τ : UpperHalfPlane) :
    (op (backShift N n).1 • F) τ =
      F ⟨(τ : ℂ) - n, by simpa using τ.im_pos⟩ := by
  let h := (backShift N n).1
  have hs : ((h.1 • τ : UpperHalfPlane) : ℂ) = (τ : ℂ) - n := by
    rw [coe_smul_eq, cocyc]
    simp only [h, backShift, ModularGroup.coe_T_zpow]; simp [sub_eq_add_neg]
  have hj : (jChi χ h τ : ℂ) = 1 := by
    have hp : Function.Periodic jacobiTheta 2 := fun x => by rw [add_comm, jacobiTheta_two_add]
    have he : jacobiTheta (2 * (h.1 • τ : UpperHalfPlane)) = jacobiTheta (2 * τ) := by
      rw [hs]
      convert hp.int_mul (-(n : ℤ)) (2 * τ) using 2
      push_cast; ring
    have hd : h.1.1 1 1 = 1 := by simp only [h, backShift, ModularGroup.coe_T_zpow]; simp
    rw [coe_jChi, hd, he, div_self (theta_two_ne_zero τ)]; simp
  change (op h • F) τ = _
  rw [slash_apply, hj, inv_one, one_mul]
  exact congrArg F (UpperHalfPlane.ext hs)

lemma shifted_defect (ho : χ.Odd) (n : ℕ) (τ : UpperHalfPlane)
    (hl : (τ : ℂ).re - n < cuspPt (lowerCusp f).1.1) :
    defect (halfProj χ) (lowerCusp f * backShift N n) τ =
      -eichlerC * periodInt χ (lowerCusp f).1.1 ((τ : ℂ) - n) := by
  let g := (lowerCusp f).1
  let h := (backShift N n).1
  have hh : defect (halfProj χ) h = 0 := defect_eq_zero_iff.mpr
    (slash_halfProj_translation χ h (by simp only [h, backShift, ModularGroup.coe_T_zpow]; simp)
      (by simp only [h, backShift, ModularGroup.coe_T_zpow]; simp))
  change defect (halfProj χ) (g * h) τ = _
  rw [defect_mul, hh, add_zero, shift_slash]
  have hc : g.1.1 1 0 < 0 := lowerCusp_neg
  apply defect_halfProj_pos χ ho g hc.ne
  rw [cocyc_eq_cusp hc.ne, mul_re, intCast_im, zero_mul, sub_zero, intCast_re]
  refine mul_pos_of_neg_of_neg (by exact_mod_cast hc) ?_
  change ((τ : ℂ) - n - (cuspPt g.1 : ℂ)).re < 0
  simp only [sub_re, ofReal_re, natCast_re]
  exact sub_neg.mpr hl

private lemma scale_root {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : 0 < (n : ℝ) + w.re) :
    cutRoot (n + w) = (n : ℂ) ^ (-(1 / 2) : ℂ) * binTail 0 (((n : ℝ)⁻¹ : ℝ) * w) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpos : 0 < ((n : ℂ) + w).re := by simpa using hw
  have hne : (n : ℂ) + w ≠ 0 := fun h => by simp [h] at hpos
  rw [cutRoot_eq_cpow hne (Or.inr hpos)]
  let v := 1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * w
  have he : (n : ℂ) + w = ((n : ℝ) : ℂ) * v := by
    unfold v; push_cast; field_simp
  have hv : v ≠ 0 := (mul_ne_zero_iff.mp (he ▸ hne)).2
  change _ = _ * v ^ (-(1 / 2) : ℂ)
  rw [he, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hn'.ne') hv),
    log_ofReal_mul hn' hv, add_mul, Complex.exp_add, ofReal_log hn'.le,
    ← cpow_def_of_ne_zero hv, cpow_def_of_ne_zero hn0]
  push_cast
  rfl

omit [NeZero f] in
lemma period_scale (g : Gamma0 N) (z : ℂ) {n : ℕ} (hn : 0 < n)
    (hl : z.re - n < cuspPt g.1) :
    periodInt χ g.1 (z - n) = ((n : ℂ) ^ (-(1 / 2) : ℂ) * I) * rayTail χ g 0 (n : ℝ)⁻¹ z := by
  rw [periodInt, rayTail, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have he : (cuspPt g.1 : ℂ) + t * I - (z - n) = n + rayDiff (cuspPt g.1) z t := by
    unfold rayDiff; ring
  have hp : 0 < (n : ℝ) + (rayDiff (cuspPt g.1) z t).re := by
    simp [rayDiff]; linarith
  dsimp only
  rw [he, scale_root hn hp, tailTerm, cuspProfile, pow_zero]
  ring

/-- Extend by zero just to use complex-plane uniform limits on K ⊂ ℍ. -/
def planeMap : SlashFun (jChi_cocycle χ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun F z := if h : 0 < z.im then F ⟨z, h⟩ else 0
  map_add' F G := by
    funext z
    rw [Pi.add_apply]
    split <;> first | rfl | simp
  map_smul' c F := by
    funext z
    simp only [RingHom.id_apply, Pi.smul_apply]
    split <;> first | rfl | simp

/-- Only the indicated tail of one sequence is used. -/
def tailDefects (m : ℕ) : Submodule ℂ (SlashFun (jChi_cocycle χ)) :=
  Submodule.span ℂ (range fun n : Set.Ici m =>
    defect (halfProj χ) (lowerCusp f * backShift N n.val))

theorem halfProj_tail_density (ho : χ.Odd) (m : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hU : K ⊆ {z | 0 < z.im})
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F {z | 0 < z.im}) (ε : ℝ) (hε : 0 < ε) :
    ∃ A ∈ tailDefects χ m, ∀ z ∈ K, ∀ h : 0 < z.im, ‖F z - A ⟨z, h⟩‖ < ε := by
  let g := (lowerCusp f).1
  let S := (tailDefects χ m).map (planeMap χ)
  have ha : F ∈ approxOn K S := by
    apply ray_approx_holomorphic χ g ho lowerCusp_neg.ne hK hU _ hf
    obtain ⟨R, hR⟩ := hK.bddAbove_image (f := Complex.re) continuous_re.continuousOn
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop (0 : ℕ),
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (R - cuspPt g.1)] with n hm hn hlarge
    let a : ℂ := -eichlerC * ((n : ℂ) ^ (-(1 / 2) : ℂ) * I)
    have hne : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr eichlerC_ne_zero)
      (mul_ne_zero (fun e => Nat.cast_ne_zero.mpr hn.ne' ((cpow_eq_zero_iff _ _).mp e).1) I_ne_zero)
    apply approxOn_cancel hne
    let A := defect (halfProj χ) (lowerCusp f * backShift N n)
    have hA : A ∈ tailDefects χ m := Submodule.subset_span ⟨⟨n, hm⟩, rfl⟩
    refine approxOn_of_eq (G := planeMap χ A) ⟨A, hA, rfl⟩ ?_
    intro z hz
    have hl : z.re - n < cuspPt g.1 := by
      have : z.re ≤ R := hR (mem_image_of_mem _ hz)
      linarith
    have hu : 0 < z.im := hU hz
    change a * rayTail χ g 0 (n : ℝ)⁻¹ z = if h : 0 < z.im then A ⟨z, h⟩ else 0
    rw [dite_eq_left hu]
    unfold A
    rw [shifted_defect χ ho n _ hl, period_scale χ g z hn hl]
    exact mul_assoc _ _ _
  obtain ⟨_, ⟨A, hA, rfl⟩, he⟩ := ha ε hε
  refine ⟨A, hA, fun z hz h => ?_⟩
  have hh := he z hz
  rw [dist_eq_norm] at hh
  simpa [planeMap, h] using hh

theorem halfProj_defect_density (ho : χ.Odd)
    {K : Set ℂ} (hK : IsCompact K) (hU : K ⊆ {z | 0 < z.im})
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F {z | 0 < z.im}) (ε : ℝ) (hε : 0 < ε) :
    ∃ A ∈ Submodule.span ℂ (range (defect (G := Gamma1' N) (halfProj χ))),
      ∀ z ∈ K, ∀ h : 0 < z.im, ‖F z - A ⟨z, h⟩‖ < ε := by
  obtain ⟨A, hA, ha⟩ := halfProj_tail_density χ ho 0 hK hU hf ε hε
  exact ⟨A, Submodule.span_mono (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩) hA, ha⟩

end
end CompletionMachine
