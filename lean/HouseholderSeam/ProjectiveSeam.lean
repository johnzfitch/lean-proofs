/-
"The Householder Seam is the Self-Cup of the Tautological Class", Theorem 8.1 on the projective
space itself.

`Main.lean` works on the space `Refl m` of reflectors. This file carries the statements over to
`ℝP^{m-1}` along the homeomorphism `q([u]) = H(u)` of Lemma 4.1. The bundle is the tautological line
bundle `λ`, whose fibre over a line `p` is `p`, and `aRP m` is the class of the signs
`sign(u_i u_j)` on the sets `u_i ≠ 0`.

* `w1_taut`: `w₁(λ) = a`, in all frames;
* `aRP_ne_zero`, `eq_zero_or_eq_aRP`: `H¹(ℝP^{m-1}; ℤ/2) = {0, a}` with `a ≠ 0` for `m ≥ 2`;
* `sq_aRP_ne_zero_iff`: `a ⌣ a ≠ 0` iff `m ≥ 3`;
* `seam_projective`: parts (1) and (2) of Theorem 8.1;
* `taut_mpStructure_iff`: `λ ⊕ λ` has a metaplectic structure iff `m ≤ 2`;
* `link_projective`, `sphere_link_projective`: part (3) of Theorem 8.1;
* `circleHomeo`: the space of reflectors of the plane is a circle (Non-example 10.1).
-/
import HouseholderSeam.MetaplecticCover
import HouseholderSeam.AxisBundle

namespace HouseholderSeam

noncomputable section

open Matrix Set Topology

universe u v

/-! ### Homeomorphisms and pull-backs -/

section Functoriality

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Type v} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

lemma H2.map_id (x : H2 X A) : H2.map (ContinuousMap.id X) x = x := by
  induction x using H2.ind with | _ a; rfl

lemma H2.map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : H2 Z A) :
    H2.map (g.comp f) x = H2.map f (H2.map g x) := by
  induction x using H2.ind with | _ a; rfl

/-- The pull-back along a homeomorphism is bijective in degree one. -/
lemma H1.map_homeo_bijective (e : X ≃ₜ Y) :
    Function.Bijective (H1.map (A := A) (e : C(X, Y))) := by
  refine Function.bijective_iff_has_inverse.2 ⟨H1.map (e.symm : C(Y, X)), fun x => ?_, fun x => ?_⟩
  · rw [← H1.map_comp, e.toContinuousMap_comp_symm, H1.map_id]
  · rw [← H1.map_comp, e.symm_comp_toContinuousMap, H1.map_id]

/-- The pull-back along a homeomorphism is bijective in degree two. -/
lemma H2.map_homeo_bijective (e : X ≃ₜ Y) :
    Function.Bijective (H2.map (A := A) (e : C(X, Y))) := by
  refine Function.bijective_iff_has_inverse.2 ⟨H2.map (e.symm : C(Y, X)), fun x => ?_, fun x => ?_⟩
  · rw [← H2.map_comp, e.toContinuousMap_comp_symm, H2.map_id]
  · rw [← H2.map_comp, e.symm_comp_toContinuousMap, H2.map_id]

variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ} {E : Y → Submodule ℝ (Fin N → ℝ)}

/-- Pull-back of the frames of an embedded bundle. -/
def Framing.map (f : C(X, Y)) (F : Framing E n) : Framing (fun x => E (f x)) n where
  ι := F.ι
  U i := f ⁻¹' F.U i
  cover := F.cover.preimage f.continuous
  Q i x := F.Q i (f x)
  cont i := (F.cont i).comp f.continuous.continuousOn fun _ hx => hx
  orth i _ hx := F.orth i _ hx
  range i _ hx := F.range i _ hx

/-- `w₁(f^*E) = f^*w₁(E)`. -/
lemma Framing.w1_map (f : C(X, Y)) (F : Framing E n) : (F.map f).w1 = H1.map f F.w1 := rfl

end Functoriality

/-! ### The tautological line bundle -/

variable {m : ℕ}

/-- The tautological line bundle `λ` over `ℝP^{m-1}`: its fibre over the line `p` is `p`. -/
def taut (m : ℕ) (p : RP m) : Submodule ℝ (Fin m → ℝ) := p.submodule

/-- **Lemma 5.1**: `λ = q^*ℓ`. -/
lemma taut_eq : taut m = fun p => axis m (qHomeo m p) := funext fun p => (axis_q p).symm

/-- The class `a ∈ H¹(ℝP^{m-1}; ℤ/2)`, given by the signs `sign(u_i u_j)` on the sets `u_i ≠ 0`. -/
def aRP (m : ℕ) : H1 (RP m) (ZMod 2) := H1.map (qHomeo m : C(RP m, Refl m)) (aClass m)

/-- The tautological line bundle has unit frames. -/
def tautFraming (m : ℕ) : Framing (taut m) Unit :=
  taut_eq ▸ (axisFraming m).map (qHomeo m : C(RP m, Refl m))

/-- **Theorem 8.1(1)** and **Lemmas 5.1, 6.1**: `w₁(λ) = a`, computed in any frames. -/
theorem w1_taut (F : Framing (taut m) Unit) : F.w1 = aRP m := by
  have h : ∀ (E : RP m → Submodule ℝ (Fin m → ℝ)) (_ : E = fun p => axis m (qHomeo m p))
      (F : Framing E Unit), F.w1 = aRP m := by
    rintro _ rfl F
    rw [F.w1_eq ((axisFraming m).map (qHomeo m : C(RP m, Refl m))), Framing.w1_map, w1_axis, aRP]
  exact h _ taut_eq F

/-- **Theorem 8.1(1)**: `a ≠ 0` in `H¹(ℝP^{m-1}; ℤ/2)` for `m ≥ 2`. -/
theorem aRP_ne_zero (hm : 2 ≤ m) : aRP m ≠ 0 := fun h =>
  aClass_ne_zero hm ((H1.map_homeo_bijective (qHomeo m)).1 (h.trans (map_zero _).symm))

/-- **Theorem 8.1(1)**, "the generator of `H¹(ℝP^{m-1}; ℤ/2)`": for `m ≥ 2` the group has the two
elements `0` and `a`. -/
theorem eq_zero_or_eq_aRP (hm : 2 ≤ m) (x : H1 (RP m) (ZMod 2)) : x = 0 ∨ x = aRP m := by
  obtain ⟨y, rfl⟩ := (H1.map_homeo_bijective (qHomeo m)).2 x
  rcases eq_zero_or_eq_aClass hm y with rfl | rfl
  · exact Or.inl (map_zero _)
  · exact Or.inr rfl

/-- **Theorem 8.1(2)** and its last clause: `a² ≠ 0` in `H²(ℝP^{m-1}; ℤ/2)` iff `m ≥ 3`. -/
theorem sq_aRP_ne_zero_iff : (aRP m).sq ≠ 0 ↔ 3 ≤ m := by
  rw [← sq_aClass_ne_zero_iff, aRP, H1.sq_map, Ne, Ne,
    ← map_zero (H2.map (A := ZMod 2) (qHomeo m : C(RP m, Refl m))),
    (H2.map_homeo_bijective (qHomeo m)).1.eq_iff]

/-- **Theorem 9.1(3)**: for `m ≥ 3` the class `a` has no lift to `H¹(ℝP^{m-1}; ℤ/4)`. -/
theorem aRP_no_lift (hm : 3 ≤ m) : ¬ ∃ y : H1 (RP m) (ZMod 4), y.red = aRP m := fun h =>
  sq_aRP_ne_zero_iff.2 hm ((H1.sq_eq_zero_iff _).2 h)

/-- **Theorem 8.1**, (1) and (2), on `ℝP^{m-1}`. Let `m ≥ 3`, let `F` be any system of unit frames
of the tautological line bundle `λ`, let `ζ` be any choice of edge lifts and `M` any system of local
lifts of `ρ(g_{ij})` to `Mp(2, ℝ)`. Then `w₁(λ) = a`, and the class of the triple defect `κ`, which
is also the class of the defect of `M`, is `[κ] = β(w₁(λ)) = w₁(λ) ⌣ w₁(λ) = a ⌣ a ≠ 0`. The names
`w₂(E ⊕ E)` and `(Bρ ∘ f)^* 𝔪` of this class are not part of the statement. -/
theorem seam_projective (hm : 3 ≤ m) (F : Framing (taut m) Unit) (ζ : EdgeLift F.toOBundle)
    (M : MpCochain F.toOBundle) :
    F.w1 = aRP m ∧ ζ.kappaClass = F.w1.bock ∧ ζ.kappaClass = F.w1.sq ∧
      ζ.kappaClass = M.defectClass ∧ ζ.kappaClass = (aRP m).sq ∧ ζ.kappaClass ≠ 0 := by
  have h1 := w1_taut F
  have h2 : ζ.kappaClass = F.w1.sq := ζ.kappaClass_eq_sq
  have h3 : ζ.kappaClass = (aRP m).sq := by rw [h2, h1]
  exact ⟨h1, ζ.kappaClass_eq_bock, h2, (M.defectClass_eq_kappaClass ζ).symm, h3,
    h3 ▸ sq_aRP_ne_zero_iff.2 hm⟩

/-- **Corollary 8.2** and FIG. 1: the symplectic bundle `λ ⊕ λ` over `ℝP^{m-1}` has a metaplectic
structure iff `m ≤ 2`. -/
theorem taut_mpStructure_iff (F : Framing (taut m) Unit) : MpStructure F.toOBundle ↔ m ≤ 2 := by
  have h : F.toOBundle.w1 = aRP m := w1_taut F
  rw [mpStructure_iff, h, ← not_iff_not, not_le]
  exact sq_aRP_ne_zero_iff

/-! ### The links -/

/-- **Theorem 8.1(3)**: on a seam with normal model `Y × (0, ε) × ℝP^{m-1}`, `m ≥ 3`, let `α` be the
pull-back of `a` along the projection to `ℝP^{m-1}`. On every projective link `{(y, t)} × ℝP^{m-1}`
the class `α ⌣ α` restricts to `a ⌣ a ≠ 0`. -/
theorem link_projective (hm : 3 ≤ m) {Y : Type} [TopologicalSpace Y] {ε : ℝ} (y : Y)
    (t : Ioo 0 ε) :
    H2.map (⟨fun p => (y, t, p), by fun_prop⟩ : C(RP m, Y × Ioo 0 ε × RP m))
      (H1.map (⟨fun p => p.2.2, by fun_prop⟩ : C(Y × Ioo 0 ε × RP m, RP m)) (aRP m)).sq =
        (aRP m).sq ∧ (aRP m).sq ≠ 0 := by
  refine ⟨?_, sq_aRP_ne_zero_iff.2 hm⟩
  rw [← H1.sq_map, ← H1.map_comp]
  exact congrArg H1.sq (H1.map_id _)

/-- The map `S^{m-1} → ℝP^{m-1}`, `x ↦ [x]`. -/
def lineC (m : ℕ) : C(Sph m, RP m) :=
  ⟨fun x => Projectivization.mk' ℝ ⟨x.1.ofLp, x.ne_zero⟩, isQuotientMap_mk.continuous.comp
    (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _)⟩

/-- **Theorem 8.1(3)** and **Non-example 10.2**: `a` and `a²` vanish on the sphere link
`S^{m-1} → ℝP^{m-1}`. -/
theorem sphere_link_projective :
    H1.map (lineC m) (aRP m) = 0 ∧ H2.map (lineC m) (aRP m).sq = 0 := by
  have h : H1.map (lineC m) (aRP m) = 0 := by
    rw [aRP, ← H1.map_comp]; exact sphere_link.1
  exact ⟨h, by rw [← H1.sq_map, h, H1.sq_zero]⟩

/-! ### The case `m = 2` -/

/-- The first row of a reflector of the plane is a unit vector. -/
lemma row_unit (H : Refl 2) : ![H.1 0 0, H.1 0 1] ⬝ᵥ ![H.1 0 0, H.1 0 1] = 1 := by
  obtain ⟨u, hu, rfl⟩ := H.exists_mk
  have h := congrFun (congrFun (hou_mul_self u) 0) 0
  have h1 := congrFun (congrFun (hou_transpose u) 1) 0
  rw [mul_apply, Fin.sum_univ_two, ← h1, transpose_apply, one_apply_eq] at h
  rw [vec2_dotProduct]
  exact h

/-- **Non-example 10.1**, `Refl_2 ≅ ℝP¹ ≅ S¹`: a reflector of the plane is determined by its first
row, which runs through the unit circle. -/
def circleHomeo : Refl 2 ≃ₜ Sph 2 := by
  let f : Refl 2 → Sph 2 := fun H => Sph.mk ![H.1 0 0, H.1 0 1] (row_unit H)
  have hf : Continuous f := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_reflVal.matrix_elem 0 0
    · exact continuous_reflVal.matrix_elem 0 1
  have hinj : Function.Injective f := fun H K h => by
    have h0 : H.1 0 0 = K.1 0 0 := congrArg (fun x : Sph 2 => x.1 0) h
    have h1 : H.1 0 1 = K.1 0 1 := congrArg (fun x : Sph 2 => x.1 1) h
    have hs : ∀ H : Refl 2, H.1 1 0 = H.1 0 1 ∧ H.1 1 1 = -H.1 0 0 := fun H => by
      obtain ⟨u, hu, rfl⟩ := H.exists_mk
      refine ⟨congrFun (congrFun (hou_transpose u) 0) 1, ?_⟩
      have h := (dot_self_pos hu).ne'
      change hou u 1 1 = -hou u 0 0
      simp only [hou, Matrix.sub_apply, one_apply_eq, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul]
      rw [dotProduct, Fin.sum_univ_two] at h ⊢
      linear_combination -2 * mul_inv_cancel₀ h
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h1
    · exact (hs H).1.trans (h1.trans (hs K).1.symm)
    · exact (hs H).2.trans ((congrArg Neg.neg h0).trans (hs K).2.symm)
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨θ, -, rfl⟩ := exists_ang x
    let u : Fin 2 → ℝ := ![Real.sin (θ / 2), -Real.cos (θ / 2)]
    have hu : u ⬝ᵥ u = 1 := by simp [u, ← sq]
    have hu0 : u ≠ 0 := fun h => by rw [h, zero_dotProduct] at hu; exact zero_ne_one hu
    have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      rw [← Real.cos_sq_add_sin_sq (θ / 2), show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
      ring_nf
      rw [Real.sin_sq]; ring
    have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    refine ⟨Refl.mk u hu0, Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
    change ![hou u 0 0, hou u 0 1] = ![Real.cos θ, Real.sin θ]
    rw [hou_unit hu, hc, hs]
    funext i
    fin_cases i <;> simp [u] <;> ring
  exact hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)

end

end HouseholderSeam
