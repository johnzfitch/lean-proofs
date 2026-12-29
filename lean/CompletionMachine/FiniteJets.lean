/- A consequence of density. A single element of the defect span can agree
exactly with a given holomorphic function in any finite list of interior
derivative measurements. The order may be zero and points may repeat. -/
import CompletionMachine.DefectDensity
import Mathlib.Analysis.Complex.Liouville

namespace CompletionMachine
open Complex Filter Set Topology CongruenceSubgroup MulOpposite
noncomputable section

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
local notation "N" => (4 * f ^ 2)
private abbrev upperDomain : Set ℂ := {z | 0 < z.im}

omit [NeZero f] in
lemma planeMap_defect_holo (g : Gamma1' N) :
    DifferentiableOn ℂ (planeMap χ (defect (halfProj χ) g)) upperDomain := by
  let M := g.1.1
  let a (z : ℂ) := ((M.1 0 0 : ℂ) * z + (M.1 0 1 : ℂ)) / cocyc M z
  let θ (z : ℂ) := jacobiTheta (2 * z)
  let J (z : ℂ) := χ ((M.1 1 1 : ℤ) : ZMod f) * (θ (a z) / θ z)
  have ha (z : UpperHalfPlane) : a z = ((M • z : UpperHalfPlane) : ℂ) :=
    (coe_smul_eq M z).symm
  have haU : MapsTo a upperDomain upperDomain := by
    intro z hz
    change 0 < (a (⟨z, hz⟩ : UpperHalfPlane)).im
    rw [ha]; exact UpperHalfPlane.im_pos _
  have had : DifferentiableOn ℂ a upperDomain :=
    DifferentiableOn.div (c := fun z : ℂ => (M.1 0 0 : ℂ) * z + (M.1 0 1 : ℂ))
      (d := cocyc M) (by fun_prop) (by unfold cocyc; fun_prop)
      (fun _ hz => cocyc_ne_zero M hz)
  have ht : DifferentiableOn ℂ θ upperDomain := by
    intro z hz
    exact ((differentiableAt_jacobiTheta (two_mul_im_pos ⟨z, hz⟩)).comp z
      (show DifferentiableAt ℂ (fun w : ℂ => 2 * w) z by fun_prop)).differentiableWithinAt
  have hj (z : UpperHalfPlane) : J z = (jChi χ g.1 z : ℂ) := by
    unfold J θ; rw [ha]; rfl
  have hjd : DifferentiableOn ℂ J upperDomain := DifferentiableOn.mul (differentiableOn_const _)
    ((ht.comp had haU).div ht (fun z hz => theta_two_ne_zero ⟨z, hz⟩))
  have hj0 (z : ℂ) (hz : z ∈ upperDomain) : J z ≠ 0 := by
    change J (⟨z, hz⟩ : UpperHalfPlane) ≠ 0
    rw [hj]; exact Units.ne_zero _
  have hp := differentiableOn_halfLattice χ
  refine (((hjd.inv hj0).mul (hp.comp had haU)).sub hp).congr ?_
  intro z hz
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have he : planeMap χ (defect (halfProj χ) g) z = defect (halfProj χ) g.1 τ :=
    dite_eq_left hz
  rw [he, slash_defect_apply]
  change _ = (J τ)⁻¹ * halfLattice (fun n => χ n) (a τ) - halfLattice (fun n => χ n) τ
  rw [hj, ha]
  rfl

omit [NeZero f] in
lemma tailDefects_holo {m : ℕ} {A : SlashFun (jChi_cocycle χ)} (hA : A ∈ tailDefects χ m) :
    DifferentiableOn ℂ (planeMap χ A) upperDomain := by
  unfold tailDefects at hA
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact planeMap_defect_holo χ _
  | zero => rw [map_zero]; exact differentiableOn_const _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul c x _ hx => rw [map_smul]; exact hx.const_smul c

variable {ι : Type*} (p : ι → UpperHalfPlane) (d : ι → ℕ)

/-- Values attainable simultaneously, at the requested points and orders. -/
def jetImage (m : ℕ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∃ A ∈ tailDefects χ m, ∀ i, iteratedDeriv (d i) (planeMap χ A) (p i) = v i}
  zero_mem' := ⟨0, zero_mem _, fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
    refine ⟨A + B, add_mem hA hB, fun i => ?_⟩
    have ha' := (tailDefects_holo χ hA).analyticOnNhd isOpen_upper _ (p i).im_pos
    have hb' := (tailDefects_holo χ hB).analyticOnNhd isOpen_upper _ (p i).im_pos
    rw [map_add, iteratedDeriv_add ha'.contDiffAt hb'.contDiffAt, ha, hb, Pi.add_apply]
  smul_mem' := by
    rintro c x ⟨A, hA, ha⟩
    refine ⟨c • A, Submodule.smul_mem _ _ hA, fun i => ?_⟩
    rw [map_smul, Pi.smul_apply, ← ha]
    exact iteratedDeriv_const_mul_field c _

/-- Every finite list of complex derivatives of a holomorphic target in ℍ
can be matched exactly by a single finite combination from any tail. -/
theorem halfProj_match_jets [Finite ι] (ho : χ.Odd) (m : ℕ)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F upperDomain) :
    ∃ A ∈ tailDefects χ m, ∀ i,
      iteratedDeriv (d i) (planeMap χ A) (p i) = iteratedDeriv (d i) F (p i) := by
  classical
  let := Fintype.ofFinite ι
  choose r hr hball using fun i => Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_upper.mem_nhds (p i).im_pos)
  let K := ⋃ i, Metric.closedBall ((p i) : ℂ) (r i)
  have hK : IsCompact K := isCompact_iUnion (fun i => isCompact_closedBall _ _)
  have hU : K ⊆ upperDomain := iUnion_subset hball
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have he : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  choose A hA ha using fun n => halfProj_tail_density χ ho m hK hU hf (ε n)
    (by unfold ε; positivity)
  let v (n : ℕ) (i : ι) := iteratedDeriv (d i) (planeMap χ (A n)) (p i)
  have hv : Tendsto v atTop (𝓝 (fun i => iteratedDeriv (d i) F (p i))) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (he.const_mul ((d i).factorial : ℝ)).div_const (r i ^ d i)
    rw [mul_zero, zero_div] at h0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
    have hg := tailDefects_holo χ (hA n)
    unfold v
    rw [← iteratedDeriv_sub (hg.analyticOnNhd isOpen_upper _ (p i).im_pos).contDiffAt
      (hf.analyticOnNhd isOpen_upper _ (p i).im_pos).contDiffAt]
    apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (d i) (hr i)
      ((hg.sub hf).diffContOnCl_ball (hball i))
    intro z hz
    have hzK : z ∈ K := mem_iUnion.mpr ⟨i, Metric.sphere_subset_closedBall hz⟩
    rw [Pi.sub_apply, norm_sub_rev]
    simpa [planeMap, show 0 < z.im from hU hzK] using (ha n z hzK (hU hzK)).le
  exact (jetImage χ p d m).closed_of_finiteDimensional.mem_of_tendsto hv
    (.of_forall fun n => ⟨A n, hA n, fun _ => rfl⟩)
end
end CompletionMachine
