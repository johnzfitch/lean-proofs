/-
Complete reducibility for a compact group, and the isotypic part of a semisimple module. Both are
used for Proposition 5.1 of "The Albert-Griess Carrier", where `U` is a sum of finite-dimensional
modules of the compact group `F₄`.

`IsLocallyFinite ρ` says that every vector lies in a finite-dimensional invariant subspace and that
the matrix coefficients `g ↦ ℓ(g v)` are continuous. For a compact group such a representation is
completely reducible (`IsLocallyFinite.isSemisimple`): on a finite-dimensional module the average of
a scalar product over the group is invariant (`exists_invariant_form`), and orthogonal complements
are invariant.

`isCompl_isotypicComponent`: in a semisimple module `M` the `S`-isotypic part, for `S` simple, has
the common kernel of the homomorphisms `M → S` as a complement.
-/
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace AlbertCarrier

noncomputable section

open Representation MeasureTheory
open scoped MonoidAlgebra

/-! ### Invariant forms on finite-dimensional representations -/

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Every vector lies in a finite-dimensional invariant subspace, so that `M` is a sum of
finite-dimensional representations, and the matrix coefficients are continuous. -/
structure IsLocallyFinite (ρ : Representation ℝ G M) : Prop where
  exists_finite : ∀ v, ∃ W : Subrepresentation ρ, FiniteDimensional ℝ W.toSubmodule ∧
    v ∈ W.toSubmodule
  continuous : ∀ (v : M) (l : M →ₗ[ℝ] ℝ), Continuous fun g => l (ρ g v)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- A finite-dimensional continuous representation of a compact group has an invariant scalar
product. -/
theorem exists_invariant_form [FiniteDimensional ℝ M] (ρ : Representation ℝ G M)
    (h : ∀ (v : M) (l : M →ₗ[ℝ] ℝ), Continuous fun g => l (ρ g v)) :
    ∃ β : LinearMap.BilinForm ℝ M, (∀ x y, β x y = β y x) ∧
      (∀ g x y, β (ρ g x) (ρ g y) = β x y) ∧ ∀ x, x ≠ 0 → 0 < β x x := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let m : Measure G := Measure.haar
  let b := Module.finBasis ℝ M
  let f : M → M → G → ℝ := fun x y g => ∑ i, b.coord i (ρ g⁻¹ x) * b.coord i (ρ g⁻¹ y)
  have hf : ∀ x y, Continuous (f x y) := fun x y =>
    continuous_finsetSum _ fun i _ =>
      ((h x (b.coord i)).comp continuous_inv).mul ((h y (b.coord i)).comp continuous_inv)
  have hi : ∀ x y, Integrable (f x y) m := fun x y =>
    (hf x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsymm : ∀ x y, f x y = f y x := fun x y => funext fun g =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hadd : ∀ x x' y, f (x + x') y = f x y + f x' y := fun x x' y => funext fun g => by
    simp only [f, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hsmul : ∀ (r : ℝ) x y, f (r • x) y = r • f x y := fun r x y => funext fun g => by
    simp only [f, Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  let I : M → M → ℝ := fun x y => ∫ g, f x y g ∂m
  have Isymm : ∀ x y, I x y = I y x := fun x y => by simp only [I, hsymm x y]
  have Iadd : ∀ x x' y, I (x + x') y = I x y + I x' y := fun x x' y => by
    simp only [I, hadd]; exact integral_add (hi x y) (hi x' y)
  have Ismul : ∀ (r : ℝ) x y, I (r • x) y = r • I x y := fun r x y => by
    simp only [I, hsmul]; exact integral_smul r (f x y)
  refine ⟨LinearMap.mk₂ ℝ I Iadd Ismul (fun x y y' => ?_) (fun r x y => ?_), Isymm,
    fun g x y => ?_, fun x hx => ?_⟩
  · rw [Isymm, Iadd, Isymm y, Isymm y']
  · rw [Isymm, Ismul, Isymm y]
  · change ∫ k, f (ρ g x) (ρ g y) k ∂m = ∫ k, f x y k ∂m
    rw [← integral_mul_left_eq_self (f x y) g⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change ∑ i, b.coord i (ρ k⁻¹ (ρ g x)) * b.coord i (ρ k⁻¹ (ρ g y)) =
      ∑ i, b.coord i (ρ (g⁻¹ * k)⁻¹ x) * b.coord i (ρ (g⁻¹ * k)⁻¹ y)
    simp only [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  · have h1 : f x x 1 ≠ 0 := by
      have h2 : f x x 1 = ∑ i, b.coord i x * b.coord i x := by
        simp only [f, inv_one, map_one, Module.End.one_apply]
      rw [h2]
      intro h3
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h3
      exact hx (b.ext_elem fun i => by
        rw [map_zero, Finsupp.zero_apply]; exact mul_self_eq_zero.1 (h3 i (Finset.mem_univ i)))
    exact (hf x x).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _)
      (fun g => Finset.sum_nonneg fun i _ => mul_self_nonneg _) h1

/-- A finite-dimensional continuous representation of a compact group is completely reducible. -/
theorem isSemisimple_of_finite [FiniteDimensional ℝ M] (ρ : Representation ℝ G M)
    (h : ∀ (v : M) (l : M →ₗ[ℝ] ℝ), Continuous fun g => l (ρ g v)) :
    IsSemisimpleRepresentation ρ := by
  obtain ⟨β, h1, h2, h3⟩ := exists_invariant_form ρ h
  refine ⟨fun W => ?_⟩
  let W' : Subrepresentation ρ := ⟨β.orthogonal W.toSubmodule, fun g v hv => by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv ⊢
    intro w hw
    have h4 : ρ g (ρ g⁻¹ w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    change β w (ρ g v) = 0
    rw [← h4, h2]
    exact hv _ (W.apply_mem_toSubmodule g⁻¹ hw)⟩
  have h5 : IsCompl W.toSubmodule W'.toSubmodule := by
    refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (fun x y hxy => by
      rw [h1, hxy])).2 (Submodule.disjoint_def.2 fun x hx hx' => ?_)
    by_contra h0
    exact (h3 x h0).ne' (hx' x hx)
  refine ⟨W', disjoint_iff.2 (Subrepresentation.toSubmodule_injective ?_),
    codisjoint_iff.2 (Subrepresentation.toSubmodule_injective ?_)⟩
  · exact disjoint_iff.1 h5.1
  · exact codisjoint_iff.1 h5.2

/-- A locally finite continuous representation of a compact group is completely reducible. -/
theorem IsLocallyFinite.isSemisimple {ρ : Representation ℝ G M} (h : IsLocallyFinite ρ) :
    IsSemisimpleModule ℝ[G] ρ.asModule := by
  choose W hW hv using h.exists_finite
  let i : ∀ v, (W v).toRepresentation.IntertwiningMap ρ := fun v =>
    { toLinearMap := (W v).toSubmodule.subtype, isIntertwining' := fun g => rfl }
  let j : ∀ v, (W v).toRepresentation.asModule →ₗ[ℝ[G]] ρ.asModule := fun v =>
    IntertwiningMap.equivLinearMapAsModule _ _ (i v)
  have hj : ∀ v (x : (W v).toSubmodule), j v x = (x : M) := fun v x => rfl
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun v => LinearMap.range (j v)) (fun v => ?_) ?_
  · have := hW v
    have h1 : IsSemisimpleRepresentation (W v).toRepresentation :=
      isSemisimple_of_finite _ fun x l => by
        obtain ⟨l', hl'⟩ := l.exists_extend
        have h2 := h.continuous x l'
        convert h2 using 2 with g
        rw [← hl']; rfl
    have h2 := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).1 h1
    exact IsSemisimpleModule.range _
  · refine eq_top_iff.2 fun v _ => ?_
    exact Submodule.mem_iSup_of_mem (show M from v) ⟨(⟨v, hv v⟩ : (W v).toSubmodule), rfl⟩

end Compact

/-! ### The isotypic part of a semisimple module -/

section Isotypic

variable {R M S : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S]

/-- In a semisimple module the `S`-isotypic part and the common kernel of the homomorphisms to `S`
are complements. -/
theorem isCompl_isotypicComponent [IsSemisimpleModule R M] [IsSimpleModule R S] :
    IsCompl (isotypicComponent R M S) (⨅ f : M →ₗ[R] S, LinearMap.ker f) := by
  constructor
  · rw [disjoint_iff]
    by_contra h
    obtain ⟨N, hN, hle⟩ := (eq_bot_or_exists_atom_le _).resolve_left h
    have hs : IsSimpleModule R N := isSimpleModule_iff_isAtom.2 hN
    have : ∀ m : {m : Submodule R M | Nonempty (m ≃ₗ[R] S)}, IsSimpleModule R m :=
      fun m => .congr m.2.some
    obtain ⟨m, hm, ⟨e⟩⟩ := Submodule.linearEquiv_of_le_sSup N
      {m : Submodule R M | Nonempty (m ≃ₗ[R] S)} (hle.trans inf_le_left)
    obtain ⟨e'⟩ := hm
    obtain ⟨f, hf⟩ := IsSemisimpleModule.extension_property N.subtype N.injective_subtype
      (e.trans e').toLinearMap
    obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff N).1 hN.1
    have h1 : f x = 0 := (Submodule.mem_iInf _).1 (hle hx).2 f
    have h2 : f x = e' (e ⟨x, hx⟩) := LinearMap.congr_fun hf ⟨x, hx⟩
    rw [h2, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h1
    exact h0 (congrArg Subtype.val h1)
  · rw [codisjoint_iff]
    by_contra h
    obtain ⟨Q, hQ⟩ := exists_isCompl (isotypicComponent R M S ⊔ ⨅ f : M →ₗ[R] S, LinearMap.ker f)
    have hQ0 : Q ≠ ⊥ := fun h0 => h (by rw [← hQ.sup_eq_top, h0, sup_bot_eq])
    obtain ⟨N, hN, hle⟩ := (eq_bot_or_exists_atom_le Q).resolve_left hQ0
    have hs : IsSimpleModule R N := isSimpleModule_iff_isAtom.2 hN
    refine hN.1 (le_bot_iff.1 (hQ.disjoint ?_ hle))
    by_cases h1 : ∀ f : M →ₗ[R] S, f ∘ₗ N.subtype = 0
    · refine le_sup_of_le_right (le_iInf fun f x hx => ?_)
      exact LinearMap.congr_fun (h1 f) ⟨x, hx⟩
    · obtain ⟨f, hf⟩ := not_forall.1 h1
      exact le_sup_of_le_left (le_sSup ⟨LinearEquiv.ofBijective _
        ((f ∘ₗ N.subtype).bijective_of_ne_zero hf)⟩)

end Isotypic

end

end AlbertCarrier
