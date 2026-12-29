/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2), Theorem 8.1(2)
and FIG. 1: the metaplectic obstruction class `𝔪` as a characteristic class of symplectic bundles.

The double cover `Mp(2r, ℝ) → Sp(2r, ℝ)` (`mpCover`) gives by `DoubleCover.lean` a class
`mClass P ∈ H²(X; ℤ/2)` for every principal `Sp(2r, ℝ)`-bundle `P` over a paracompact Hausdorff
space `X`. The file proves

* `mClass_congr`, `mClass_map`: the class depends only on the isomorphism class of the bundle, and
  it is natural under pull-back;
* `mClass_eq_zero_iff`: it is zero iff the structure group of `P` lifts to `Mp(2r, ℝ)`;
* `mClass_rho`: for the bundle `E ⊕ E = ρ(E)` with a Euclidean bundle `E` it is `w₁(E) ⌣ w₁(E)`;
* `mClass_axis`: for the axis line of the space of reflectors it is `a²`, and it is not zero iff
  `m ≥ 3`.

The paper defines `𝔪` as an element of `H²(BSp(2r, ℝ); ℤ/2)`. Mathlib has no classifying spaces;
`mClass P` stands for the pull-back of `𝔪` under the classifying map of `P`.
-/
import HouseholderSeam.MetaplecticCover
import HouseholderSeam.Whitney

namespace HouseholderSeam

noncomputable section

open Matrix Set Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : Type} [Fintype n]
  [DecidableEq n]

instance : IsTopologicalGroup (symplecticGroup n ℝ) where
  continuous_inv := continuous_inv_symplectic

instance : T2Space (Mp n) :=
  .of_injective_continuous (f := fun x : Mp n => (x.M, x.φ))
    (fun _ _ h => Mp.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    Mp.isInducing_pair.continuous

/-- The double cover `Mp(2r, ℝ) → Sp(2r, ℝ)`. -/
def mpCover (n : Type) [Fintype n] [DecidableEq n] :
    DoubleCover (Mp n) (symplecticGroup n ℝ) where
  p := Mp.proj
  continuous_p := Mp.continuous_proj
  ε := Mp.eps
  ε_ne_one := Mp.eps_ne_one
  p_eq_one_iff := Mp.proj_eq_one_iff
  exists_local_section := Mp.exists_local_section

/-- The homomorphism `ρ : O(r) → Sp(2r, ℝ)` is continuous. -/
lemma continuous_rho : Continuous (rho : orthogonalGroup n ℝ → symplecticGroup n ℝ) :=
  Continuous.subtype_mk (continuous_subtype_val.matrix_fromBlocks continuous_const
    continuous_const continuous_subtype_val) _

/-- The symplectic bundle `ρ(E)` of a Euclidean bundle `E`: the sum `E ⊕ E` with the transition
functions `ρ(g_{ij}) = diag(g_{ij}, g_{ij})`. -/
def OBundle.rho (T : OBundle X n) : GBundle X (symplecticGroup n ℝ) :=
  T.frames.push HouseholderSeam.rho continuous_rho

/-- The exponents of the elements of `{1, ε}` in `DoubleCover.lean` and in `MetaplecticLift.lean`
agree. -/
lemma mpCover_bit {x : Mp n} (h : x.M = 1) : (mpCover n).bit x = epsBit x := by
  conv_lhs => rw [epsBit_spec h]
  exact (mpCover n).bit_e _

variable [ParacompactSpace X] [T2Space X] [ParacompactSpace Y] [T2Space Y]

/-- The metaplectic obstruction class `𝔪(P) ∈ H²(X; ℤ/2)` of a principal `Sp(2r, ℝ)`-bundle `P`: the
class of the defect of local lifts of its transition functions to `Mp(2r, ℝ)`. -/
def mClass (P : GBundle X (symplecticGroup n ℝ)) : H2 X (ZMod 2) := (mpCover n).cls P

/-- Isomorphic symplectic bundles have the same class `𝔪`. -/
theorem mClass_congr {P P' : GBundle X (symplecticGroup n ℝ)} (h : GBundle.Iso P P') :
    mClass P = mClass P' := (mpCover n).cls_congr h

/-- The class `𝔪` is natural: `𝔪(f^*P) = f^*𝔪(P)`. -/
theorem mClass_map (f : C(X, Y)) (P : GBundle Y (symplecticGroup n ℝ)) :
    mClass (P.map f) = H2.map f (mClass P) := (mpCover n).cls_map f P

/-- **FIG. 1**: `𝔪(P) = 0` iff `P` is isomorphic to the image of a principal `Mp(2r, ℝ)`-bundle. -/
theorem mClass_eq_zero_iff (P : GBundle X (symplecticGroup n ℝ)) :
    mClass P = 0 ↔ (mpCover n).Lifts P := (mpCover n).cls_eq_zero_iff P

/-- **Proposition 3.1(2)**: `ρ^*𝔪 = w₁ ⌣ w₁ = β(w₁)`, for every Euclidean bundle over a paracompact
Hausdorff space. -/
theorem mClass_rho (T : OBundle X n) : mClass T.rho = T.w1.sq ∧ mClass T.rho = T.w1.bock := by
  obtain ⟨e⟩ := nonempty_edgeLift T
  let m := e.toMpCochain
  let L : (mpCover n).Lift T.rho := ⟨m.m, m.cont, fun i j x hi hj => Subtype.ext
    ((m.lift i j x hi hj).trans (congrArg rhoMat (T.frames_g hi hj).symm))⟩
  have h : mClass T.rho = m.defectClass := by
    refine ((mpCover n).cls_eq (.refl _) L).trans (H2.mk_eq_iff.2 (Cocycle2.Rel.of_eq id id
      T.cover (fun _ => subset_rfl) (fun _ => subset_rfl) fun i j l x hi hj hl => ?_))
    exact mpCover_bit (m.defect_M hi hj hl)
  exact ⟨h.trans m.defect_class.2, h.trans m.defect_class.1⟩

/-- **Theorem 8.1(2)** and **Corollary 8.2**: over the space of reflectors the symplectic bundle
`λ ⊕ λ` of the axis line `λ`, in any system of unit frames, has the class `𝔪 = a²`, and this class
is not zero iff `m ≥ 3`. -/
theorem mClass_axis {m : ℕ} (F : Framing (axis m) Unit) :
    mClass F.toOBundle.rho = (aClass m).sq ∧ (mClass F.toOBundle.rho ≠ 0 ↔ 3 ≤ m) := by
  have h : mClass F.toOBundle.rho = (aClass m).sq :=
    (mClass_rho _).1.trans (congrArg H1.sq (w1_axis F))
  exact ⟨h, by rw [h]; exact sq_aClass_ne_zero_iff⟩

/-- The class `𝔪` is not zero in general: over the space of reflectors in `ℝ³` there is a principal
`Sp(2, ℝ)`-bundle with `𝔪 ≠ 0`. So `Mp(2, ℝ) → Sp(2, ℝ)` has no section that is a continuous
homomorphism, because such a section would lift every bundle. -/
theorem exists_mClass_ne_zero :
    ∃ P : GBundle (Refl 3) (symplecticGroup Unit ℝ), mClass P ≠ 0 :=
  ⟨_, (mClass_axis (axisFraming 3)).2.2 le_rfl⟩

end

end HouseholderSeam
