/-
"Albert 27", Propositions 5.1 and 5.2: the Peirce spaces as spin modules, and the permutations of
the three blocks of a frame.

Let `w` be an idempotent vector. The paper says that `V_½(w)` is the spinor module of the stabilizer
`Spin(9)`, whose vector module is `V_{-1}(w)`, and that the three blocks `V₁₂`, `V₂₃`, `V₃₁` of a
frame are the modules `8_v`, `8_s`, `8_c` of `Spin(8)`. Here the spin modules are described by the
Clifford algebra. The identity `y*(y*v) = ⅛ q(y,y) v` for `y` in `V_{-1}(w)` and `v` in `V_½(w)`
says that `γ(y) = √8 L_y` makes `V_½(w)` a module over the Clifford algebra of `(V_{-1}(w), q)`. A
derivation `D` that kills `w` satisfies `[D, γ(y)] = γ(Dy)`, and `D_{x,y}` with `x ⊥ y`, which acts
on `V_{-1}(w)` as half of the rotation generator `x ∧ y`, acts on `V_½(w)` as `¼ γ(x)γ(y)`. This is
the spin representation, where `x ∧ y` acts as `½ γ(x)γ(y)`.

For a frame, `V₁₂` lies in `V_{-1}(c)` and `V_½(c) = V₂₃ ⊕ V₃₁`, and `γ(x)` for `x` in `V₁₂`
exchanges `V₂₃` and `V₃₁`. So `V₂₃` and `V₃₁` are the two half-spin modules for the vector module
`V₁₂`.
-/
import Albert27.Stabilizer
import Albert27.PeirceAt
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (finrank)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- The quadratic form `q(x,x)` on a subspace of `V`. -/
def quadOn (E : EiconalAlgebra ℝ V) (S : Submodule ℝ V) : QuadraticForm ℝ S :=
  (LinearMap.BilinMap.toQuadraticMap E.B).comp S.subtype

@[simp] lemma quadOn_apply (S : Submodule ℝ V) (x : S) : quadOn E S x = E.B x x := rfl

section Idem

variable {w : V} (hw : IsIdem E w)

include hw

/-- `γ(y) = √8 L_y` on `V_½(w)`, for `y` in `V_{-1}(w)`. -/
def gammaMap : neg E w →ₗ[ℝ] Module.End ℝ (half E w) where
  toFun y := (√8 • E.L (y : V)).restrict fun v hv => by
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (by rw [E.comm]; exact hw.half_mul_neg hv y.2)
  map_add' x y := by
    ext v
    simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, Submodule.coe_add, map_add,
      LinearMap.add_apply, smul_add]
  map_smul' r x := by
    ext v
    simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, Submodule.coe_smul, map_smul,
      RingHom.id_apply]
    rw [smul_comm]

lemma gammaMap_apply (y : neg E w) (v : half E w) :
    ((gammaMap hw y v : half E w) : V) = √8 • E.mul y v := rfl

lemma gammaMap_sq (y : neg E w) : gammaMap hw y * gammaMap hw y =
    algebraMap ℝ (Module.End ℝ (half E w)) (quadOn E (neg E w) y) := by
  ext v
  have h8 : √8 * √8 = 8 := Real.mul_self_sqrt (by norm_num)
  rw [Module.End.mul_apply, gammaMap_apply, gammaMap_apply, map_smul, hw.neg_sq_mul y.2 v.2,
    Module.algebraMap_end_apply, quadOn_apply, Submodule.coe_smul, smul_smul, smul_smul]
  congr 1
  linear_combination (8⁻¹ * E.B y y) * h8

/-- The action of the Clifford algebra of `(V_{-1}(w), q)` on `V_½(w)`. -/
def gamma : CliffordAlgebra (quadOn E (neg E w)) →ₐ[ℝ] Module.End ℝ (half E w) :=
  CliffordAlgebra.lift _ ⟨gammaMap hw, gammaMap_sq hw⟩

lemma gamma_ι (y : neg E w) (v : half E w) :
    ((gamma hw (CliffordAlgebra.ι _ y) v : half E w) : V) = √8 • E.mul y v := by
  rw [gamma, CliffordAlgebra.lift_ι_apply]; rfl

/-- Proposition 5.2: `V_½(w)` is the spin module of the vector module `V_{-1}(w)`. The Clifford
algebra of `(V_{-1}(w), q)` acts on `V_½(w)` by `γ(y) = √8 L_y`. A derivation `D` that kills `w`
satisfies `[D, γ(y)] = γ(Dy)`. For orthogonal `x`, `y` in `V_{-1}(w)` the derivation `D_{x,y}`,
which kills `w`, is `½ x ∧ y` on `V_{-1}(w)` and `¼ γ(x)γ(y)` on `V_½(w)`. For `n = 26` the
Lie algebra of derivations that kill `w` is all of `so(V_{-1}(w)) = so(9)`
(`IsCarrier.isotropy_idem`) and `V_½(w)` has dimension 16, so this is the module `Δ₉`. -/
theorem spin_module (hB : E.B.Nondegenerate) :
    (∀ D ∈ E.kerDefect, D w = 0 → ∀ (y : neg E w) (v : half E w) (hy : D y ∈ neg E w)
      (hv : D v ∈ half E w), D (gamma hw (CliffordAlgebra.ι _ y) v : half E w) =
        (gamma hw (CliffordAlgebra.ι _ ⟨D y, hy⟩) v : half E w) +
          (gamma hw (CliffordAlgebra.ι _ y) ⟨D v, hv⟩ : half E w)) ∧
    (∀ D ∈ E.kerDefect, D w = 0 → (∀ y ∈ neg E w, D y ∈ neg E w) ∧
      ∀ v ∈ half E w, D v ∈ half E w) ∧
    ∀ x y : neg E w, E.B x y = 0 → E.delta x y ∈ E.kerDefect ∧ E.delta x y w = 0 ∧
      (∀ m : neg E w, E.delta x y m = (2⁻¹ : ℝ) • E.wedge x y m) ∧
      ∀ v : half E w, E.delta x y v = (4⁻¹ : ℝ) •
        (gamma hw (CliffordAlgebra.ι _ x * CliffordAlgebra.ι _ y) v : half E w) := by
  refine ⟨fun D hD _ y v hy hv => ?_, fun D hD h0 => ⟨fun y hy => ?_, fun v hv => ?_⟩,
    fun x y hxy => ⟨delta_mem_kerDefect hB _ _, hw.delta_self x.2 y.2, fun m => ?_, fun v => ?_⟩⟩
  · rw [gamma_ι, gamma_ι, gamma_ι, map_smul, der_mul hB hD, smul_add]
  · have h := der_mul hB hD w y
    rw [mem_neg.1 hy, h0, map_zero, LinearMap.zero_apply, zero_add, map_neg] at h
    exact mem_neg.2 h.symm
  · have h := der_mul hB hD w v
    rw [mem_half.1 hv, h0, map_zero, LinearMap.zero_apply, zero_add, map_smul] at h
    exact mem_half.2 h.symm
  · rw [hw.delta_neg x.2 y.2 m.2, wedge_apply]
  · have h8 : √8 * √8 = 8 := Real.mul_self_sqrt (by norm_num)
    rw [hw.delta_on_half x.2 y.2 v.2, hxy, map_mul, Module.End.mul_apply, gamma_ι, gamma_ι,
      map_smul]
    linear_combination (norm := module) (-(4⁻¹ : ℝ) * h8) • E.mul x (E.mul y v)

end Idem

/-- Proposition 5.1: the blocks `V₂₃` and `V₃₁` are the two half-spin modules for the vector module
`V₁₂`. For `x` in `V₁₂` the map `γ(x) = √8 L_x` exchanges `V₂₃` and `V₃₁`, and
`γ(x)γ(y) + γ(y)γ(x) = 2 q(x,y)` on both. For orthogonal `x`, `y` in `V₁₂` the derivation `D_{x,y}`
fixes the frame, is `½ x ∧ y` on `V₁₂`, and is `¼ γ(x)γ(y)` on `V₂₃` and on `V₃₁`. By
`IsCarrier.isotropy_frame` the derivations that fix the frame are `so(V₁₂) = so(8)` for `n = 26`;
the three modules are pairwise inequivalent by `block_inequivalent`. -/
theorem triality (hB : E.B.Nondegenerate) (f : Frame E) {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.U) :
    (∀ v ∈ f.rot.U, √8 • E.mul x v ∈ f.rot.rot.U) ∧
    (∀ v ∈ f.rot.rot.U, √8 • E.mul x v ∈ f.rot.U) ∧
    (∀ v ∈ f.rot.U ⊔ f.rot.rot.U, √8 • E.mul x (√8 • E.mul y v) +
      √8 • E.mul y (√8 • E.mul x v) = (2 * E.B x y) • v) ∧
    (E.B x y = 0 → E.delta x y ∈ E.kerDefect ∧
      E.delta x y f.a = 0 ∧ E.delta x y f.b = 0 ∧ E.delta x y f.c = 0 ∧
      (∀ m ∈ f.U, E.delta x y m = (2⁻¹ : ℝ) • E.wedge x y m) ∧
      ∀ v ∈ f.rot.U ⊔ f.rot.rot.U,
        E.delta x y v = (4⁻¹ : ℝ) • (√8 • E.mul x (√8 • E.mul y v))) := by
  have h8 : √8 * √8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hc : half E f.c = f.rot.U ⊔ f.rot.rot.U := by
    have := f.rot.rot.half_eq
    rw [sup_comm] at this
    exact this
  have hs : ∀ t : V, E.mul x (√8 • t) = √8 • E.mul x t := fun t => map_smul _ _ _
  have hs' : ∀ t : V, E.mul y (√8 • t) = √8 • E.mul y t := fun t => map_smul _ _ _
  refine ⟨fun v hv => Submodule.smul_mem _ _ (f.mul_mem hx hv),
    fun v hv => Submodule.smul_mem _ _ (f.mul_mem' hx hv), fun v hv => ?_, fun hxy =>
      ⟨delta_mem_kerDefect hB _ _, ?_, ?_, f.hc.delta_self (f.U_le_neg hx) (f.U_le_neg hy),
        fun m hm => ?_, fun v hv => ?_⟩⟩
  · rw [← hc] at hv
    have h := f.comp' hx hy hv
    rw [hs, hs', smul_smul, smul_smul, h8, ← smul_add, h, smul_smul]
    congr 1; ring
  · have hx1 := mem_half.1 hx.1
    have hy1 := mem_half.1 hy.1
    rw [delta_apply, E.comm y f.a, E.comm x f.a, hx1, hy1, map_smul, map_smul, E.comm y x,
      E.symm y, E.symm x, f.ha.form_half hx.1, f.ha.form_half hy.1]
    module
  · have hx2 := mem_half.1 hx.2
    have hy2 := mem_half.1 hy.2
    rw [delta_apply, E.comm y f.b, E.comm x f.b, hx2, hy2, map_smul, map_smul, E.comm y x,
      E.symm y, E.symm x, f.hb.form_half hx.2, f.hb.form_half hy.2]
    module
  · rw [f.hc.delta_neg (f.U_le_neg hx) (f.U_le_neg hy) (f.U_le_neg hm), wedge_apply]
  · rw [← hc] at hv
    rw [f.hc.delta_on_half (f.U_le_neg hx) (f.U_le_neg hy) hv, hxy, hs]
    linear_combination (norm := module) (-(4⁻¹ : ℝ) * h8) • E.mul x (E.mul y v)

variable (hE : IsCarrier E)

include hE

/-- Proposition 5.1: a transposition of the frame is induced by an automorphism; it preserves
`V₁₂` and exchanges `V₂₃` and `V₃₁`. With `IsCarrier.block_rotation` this gives all permutations of
the three blocks. -/
theorem IsCarrier.block_transposition (f : Frame E) : ∃ g ∈ Aut E, g f.a = f.b ∧ g f.b = f.a ∧
    g f.c = f.c ∧ f.U.map g.toLinearMap = f.U ∧ f.rot.U.map g.toLinearMap = f.rot.rot.U ∧
      f.rot.rot.U.map g.toLinearMap = f.rot.U := by
  obtain ⟨g, hg, ga, gb, gc⟩ := hE.frame_transitive f f.swap
  have ga : g f.a = f.b := ga
  have gb : g f.b = f.a := gb
  have gc : g f.c = f.c := gc
  have key : ∀ (p q p' q' : V), g p = p' → g q = q' →
      (half E p ⊓ half E q).map g.toLinearMap = half E p' ⊓ half E q' := by
    rintro p q p' q' rfl rfl
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Aut.mem_half hg hu.1, Aut.mem_half hg hu.2⟩
    · intro hx
      refine ⟨g.symm x, ⟨?_, ?_⟩, g.apply_symm_apply x⟩
      · have := Aut.mem_half (inv_mem hg) hx.1
        rwa [show g⁻¹ (g p) = p from g.symm_apply_apply p] at this
      · have := Aut.mem_half (inv_mem hg) hx.2
        rwa [show g⁻¹ (g q) = q from g.symm_apply_apply q] at this
  refine ⟨g, hg, ga, gb, gc, ?_, ?_, ?_⟩
  · exact (key _ _ _ _ ga gb).trans (inf_comm _ _)
  · exact (key _ _ _ _ gb gc).trans (inf_comm _ _)
  · exact (key _ _ _ _ gc ga).trans (inf_comm _ _)

end

end Albert27
