/-
Section 7.2 and Construction 10.2 of "Exactly Three Channels Generate F₄-Equivariant Pair
Transport": the two typed readouts of the triangle-curvature branch and the oriented triangle lift.

* Compact-only readout: the edge factors of the channel `52` are automorphisms, so their loops lie
  in `F₄`, and on a logarithm chart the logarithm of a loop is a derivation.
* Full structure-group readout: an element `Z` of `str(J)` is `a I + L_x + D`, with `a`, `x`, `D`
  computed from `Z`, its adjoint, its trace and its value at `e`. The statement is about elements of
  the Lie algebra; a logarithm chart of `Str₊(J)` is not constructed here.
* Construction 10.2: the ordered path tensor of a triangle decomposes into the five channels, the
  derivation map `β` does not see its component in the channel `273`, and this component is not zero
  for all vertex fields.
-/
import AlbertEdgeTransport.JetEdge

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Section 7.2, the compact-only readout -/

/-- The compact edge factor `exp(c₅₂ B₅₂ Π₅₂ θ)`. -/
noncomputable def rotEdge (c52 : ℝ) (θ : V ⊗[ℝ] V) : J →L[ℝ] J :=
  exp (c52 • toC (Biso52 (projR 2 θ)))

/-- **Section 7.2, compact-only readout.** For every family `Θ_ij` of pair tensors the operators
`U_ij = exp(c₅₂ B₅₂ Π₅₂ Θ_ij)` are automorphisms. So the loops `H_ijk = U_ij U_jk U_ik⁻¹` lie in
`F₄`; where `H_ijk` is the exponential of an element of the logarithm chart `B`, its logarithm is a
derivation with exponential `H_ijk`. The role-complete loop `U_ij U_jj⁻¹ U_jk U_ik⁻¹` is the same
element if and only if `U_jj = 1`. -/
theorem compact_readout {ι : Type*} {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (c52 : ℝ)
    (Θ : ι → ι → V ⊗[ℝ] V) :
    ∃ U : ι → ι → F4, (∀ i j, F4.toCLM (U i j) = rotEdge c52 (Θ i j)) ∧
      (∀ i j k, (∃ Z ∈ B, exp Z = F4.toCLM (U i j * U j k * (U i k)⁻¹)) →
        logF B (U i j * U j k * (U i k)⁻¹) ∈ derC ∧
          exp (logF B (U i j * U j k * (U i k)⁻¹)) = F4.toCLM (U i j * U j k * (U i k)⁻¹)) ∧
      ∀ i j k, U i j * (U j j)⁻¹ * U j k * (U i k)⁻¹ = U i j * U j k * (U i k)⁻¹ ↔ U j j = 1 := by
  have h : ∀ i j, ∃ g : F4, F4.toCLM g = rotEdge c52 (Θ i j) := fun i j =>
    exp_mem_F4 (derC.smul_mem c52 (toC_mem_derC.2 (e52.symm (projR 2 (Θ i j))).2))
  choose U hU using h
  refine ⟨U, hU, fun i j k => ?_, fun i j k => ?_⟩
  · rintro ⟨Z, hZ, h⟩
    refine ⟨logF_mem hB _, ?_⟩
    rw [logF_eq hB hZ h.symm, h]
  · rw [mul_left_inj, mul_left_inj, mul_eq_left, inv_eq_one]

/-! ### Section 7.2, the full structure-group readout -/

/-- **Section 7.2, full structure-group readout**, on the Lie algebra. For `Z` in `str(J)` put
`D = ½ (Z - Z*)`, `S = ½ (Z + Z*)`, `a = (1/27) tr Z` and `x = S e - a e`. Then `D` is a derivation,
`S` is a multiplication operator, `x` lies in `V`, and `Z = a I + L_x + D`. The two traces that fix
`a` are `tr L_y = 9 tr y` and `tr D = 0`. -/
theorem structure_readout {Z : Module.End ℝ J} (hZ : Z ∈ strJ) :
    let D := (1 / 2 : ℝ) • (Z - adjoint Z)
    let S := (1 / 2 : ℝ) • (Z + adjoint Z)
    let a := 1 / 27 * LinearMap.trace ℝ J Z
    let x := S 1 - a • (1 : J)
    D ∈ DerJ ∧ S = L (S 1) ∧ x ∈ V ∧ Z = a • LinearMap.id + L x + D ∧
      (∀ y : J, LinearMap.trace ℝ J (L y) = 9 * tr y) ∧ LinearMap.trace ℝ J D = 0 := by
  intro D S a x
  obtain ⟨y, E, hE, rfl⟩ := mem_strJ.1 hZ
  have h1 : adjoint (L y + E) = L y - E := by
    rw [map_add, L_adjoint, DerJ.adjoint hE, sub_eq_add_neg]
  have hD : D = E := by change (1 / 2 : ℝ) • (L y + E - adjoint (L y + E)) = E; rw [h1]; module
  have hS : S = L y := by change (1 / 2 : ℝ) • (L y + E + adjoint (L y + E)) = L y; rw [h1]; module
  have hS1 : S 1 = y := by rw [hS]; exact mul_one y
  have ha : a = tr y / 3 := by
    change 1 / 27 * LinearMap.trace ℝ J (L y + E) = _
    rw [map_add, trace_L, DerJ.trace_eq_zero hE]; ring
  have hx : x = y - (tr y / 3) • (1 : J) := by change S 1 - a • (1 : J) = _; rw [hS1, ha]
  refine ⟨hD ▸ hE, by rw [hS1, hS], ?_, ?_, trace_L, hD ▸ DerJ.trace_eq_zero hE⟩
  · rw [hx, mem_V, map_sub, map_smul, tr_one, smul_eq_mul]; ring
  · rw [hD, hx, ha, map_sub, map_smul, L_one]; module

/-! ### Construction 10.2 -/

/-- The transported difference `d_ij = T_ij u_j - u_i` of a vertex field `u`. -/
noncomputable def edgeDiff {ι : Type*} (T : ι → ι → Module.End ℝ J) (u : ι → J) (i j : ι) : J :=
  T i j (u j) - u i

/-- The ordered path tensor `Ξ_ijk = Π_V d_ij ⊗ Π_V T_ij d_jk` of Construction 10.2. -/
noncomputable def pathTensor {ι : Type*} (T : ι → ι → Module.End ℝ J) (u : ι → J) (i j k : ι) :
    V ⊗[ℝ] V :=
  pi0 (edgeDiff T u i j) ⊗ₜ pi0 (T i j (edgeDiff T u j k))

/-- **Construction 10.2.** The ordered path tensor `Ξ` is the sum of its components in the five
constituents. Its component in the channel `273` lies in the kernel of the derivation map
`β(x ⊗ y) = [L_x, L_y]`; the channel `273` is the kernel of `β` on `Λ² V`, so on the antisymmetric
part this component is exactly what `β` forgets, and `β(Ξ) = β(Π₅₂ Ξ)`. There are vertex fields on
a triangle, with the identity as edge maps, for which this component is not zero. -/
theorem triangle_lift :
    (∀ {ι : Type*} (T : ι → ι → Module.End ℝ J) (u : ι → J) (i j k : ι),
      (∑ a, Pr a (pathTensor T u i j k) = pathTensor T u i j k) ∧
      (∀ a, Pr a (pathTensor T u i j k) ∈ (R a).toSubmodule) ∧
      brT (Pr 3 (pathTensor T u i j k)) = 0 ∧
      brT (pathTensor T u i j k) = brT (Pr 2 (pathTensor T u i j k))) ∧
    (R 3).toSubmodule = Alt2V ⊓ LinearMap.ker brT ∧
    ∃ u : Fin 3 → J, Pr 3 (pathTensor (fun _ _ => LinearMap.id) u 0 1 2) ≠ 0 := by
  have hR : ∀ a θ, Pr a θ ∈ (R a).toSubmodule := fun a θ => by
    fin_cases a <;> exact LinearMap.mem_range_self _ θ
  have hb : ∀ θ, brT (Pr 3 θ) = 0 := fun θ => by
    have h := hR 3 θ
    rw [ker_brT.1] at h
    exact h.2
  refine ⟨fun T u i j k => ⟨?_, fun a => hR a _, hb _, ?_⟩, ker_brT.1, ?_⟩
  · rw [Fin.sum_univ_five]; exact sum_Pr_apply _
  · exact (brT_Pi52 _).symm
  · obtain ⟨x, y, h⟩ := exists_tmul_ne (i := 3) (by decide)
    refine ⟨![0, x, x + y], ?_⟩
    have e : pathTensor (fun _ _ => LinearMap.id) ![0, (x : J), x + y] 0 1 2 = x ⊗ₜ y := by
      change pi0 ((x : J) - 0) ⊗ₜ pi0 ((x : J) + y - x) = _
      rw [sub_zero, add_sub_cancel_left, pi0_coe, pi0_coe]
    rw [e]; exact h

end AlbertEdgeTransport
