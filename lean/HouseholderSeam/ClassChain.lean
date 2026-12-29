/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(1) and (2) and
Theorem 8.1(1) and (2), with all the names of the class.

For a Euclidean bundle `E` over a paracompact Hausdorff space and any choice of the edge lifts,
`kappaClass_chain` is the chain of equalities of the introduction,

  `[κ] = β(w₁(E)) = Sq¹(w₁(E)) = w₁(E)² = w₂(E ⊕ E) = 𝔪(ρ(E))`.

`seam_chain` and `seam_chain_projective` add `w₁(λ) = a` and `a² ≠ 0` for the axis line on the space
of reflectors and for the tautological line on `ℝP^{m-1}`, `m ≥ 3`. The definitions are in
`Steenrod.lean` (`Sq¹` in degree one, the connecting map of `ℤ/2 → ℤ/4 → ℤ/2`), in
`StiefelWhitney.lean` (`w₂`, the obstruction class of `Pin(n) → O(n)`) and in `SymplecticClass.lean`
(`𝔪`, the obstruction class of `Mp(2r, ℝ) → Sp(2r, ℝ)`). The equality `β = Sq¹` holds by the
definition of `Sq¹`; the other classes are defined independently of each other, and their equalities
are proved.
-/
import HouseholderSeam.ProjectiveSeam
import HouseholderSeam.StiefelWhitney
import HouseholderSeam.SymplecticClass

namespace HouseholderSeam

noncomputable section

open Matrix Set Topology

universe u

instance (m : ℕ) : T2Space (RP m) := (qHomeo m).symm.t2Space

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {n : Type} [Fintype n]
  [DecidableEq n]

/-- **Proposition 3.1(1), (2)**: for a Euclidean bundle `E` over a paracompact Hausdorff space and
every choice of the edge lifts,
`[κ] = β(w₁(E)) = Sq¹(w₁(E)) = w₁(E) ⌣ w₁(E) = w₂(E ⊕ E) = 𝔪(ρ(E))`. -/
theorem kappaClass_chain (T : OBundle X n) (ζ : EdgeLift T) :
    ζ.kappaClass = T.w1.bock ∧ ζ.kappaClass = H1.Sq1 T.w1 ∧ ζ.kappaClass = T.w1.cup T.w1 ∧
      ζ.kappaClass = T.double.w2 ∧ ζ.kappaClass = mClass T.rho := by
  obtain ⟨h1, h2, h3⟩ := ζ.kappaClass_eq_Sq1
  exact ⟨h1, h2, h3, h1.trans T.w2_double.2.symm, h1.trans (mClass_rho T).2.symm⟩

/-- **Theorem 8.1(1), (2)** on the space of reflectors, for `m ≥ 3`: in every system of unit frames
of the axis line `λ`, `w₁(λ) = a`, and the classes `[κ]`, `β(a)`, `Sq¹(a)`, `w₂(λ ⊕ λ)` and
`𝔪(ρ(λ))` are all equal to `a ⌣ a ≠ 0`. -/
theorem seam_chain {m : ℕ} (hm : 3 ≤ m) (F : Framing (axis m) Unit)
    (ζ : EdgeLift F.toOBundle) :
    F.w1 = aClass m ∧ ζ.kappaClass = (aClass m).cup (aClass m) ∧
      (aClass m).bock = (aClass m).cup (aClass m) ∧
      H1.Sq1 (aClass m) = (aClass m).cup (aClass m) ∧
      F.toOBundle.double.w2 = (aClass m).cup (aClass m) ∧
      mClass F.toOBundle.rho = (aClass m).cup (aClass m) ∧ (aClass m).cup (aClass m) ≠ 0 := by
  have h : F.toOBundle.w1 = aClass m := w1_axis F
  obtain ⟨h1, h2, h3, h4, h5⟩ := kappaClass_chain F.toOBundle ζ
  rw [h] at h1 h2 h3
  exact ⟨h, h3, h1.symm.trans h3, h2.symm.trans h3, h4.symm.trans h3, h5.symm.trans h3, by
    rw [H1.cup_self]; exact sq_aClass_ne_zero hm⟩

/-- **Theorem 8.1(1), (2)** on `ℝP^{m-1}`, for `m ≥ 3`: in every system of unit frames of the
tautological line bundle `λ`, `w₁(λ) = a`, and the classes `[κ]`, `β(a)`, `Sq¹(a)`, `w₂(λ ⊕ λ)` and
`𝔪(ρ(λ))` are all equal to `a ⌣ a ≠ 0`. -/
theorem seam_chain_projective {m : ℕ} (hm : 3 ≤ m) (F : Framing (taut m) Unit)
    (ζ : EdgeLift F.toOBundle) :
    F.w1 = aRP m ∧ ζ.kappaClass = (aRP m).cup (aRP m) ∧ (aRP m).bock = (aRP m).cup (aRP m) ∧
      H1.Sq1 (aRP m) = (aRP m).cup (aRP m) ∧
      F.toOBundle.double.w2 = (aRP m).cup (aRP m) ∧
      mClass F.toOBundle.rho = (aRP m).cup (aRP m) ∧ (aRP m).cup (aRP m) ≠ 0 := by
  have h : F.toOBundle.w1 = aRP m := w1_taut F
  obtain ⟨h1, h2, h3, h4, h5⟩ := kappaClass_chain F.toOBundle ζ
  rw [h] at h1 h2 h3
  exact ⟨h, h3, h1.symm.trans h3, h2.symm.trans h3, h4.symm.trans h3, h5.symm.trans h3, by
    rw [H1.cup_self]; exact sq_aRP_ne_zero_iff.2 hm⟩

/-- The last clause of **Theorem 8.1** and **FIG. 4**: over `ℝP^{m-1}` the classes `w₂(λ ⊕ λ)` and
`𝔪(ρ(λ))` are not zero iff `m ≥ 3`. In particular both are zero for `m = 2`. -/
theorem classes_ne_zero_iff {m : ℕ} (F : Framing (taut m) Unit) :
    (F.toOBundle.double.w2 ≠ 0 ↔ 3 ≤ m) ∧ (mClass F.toOBundle.rho ≠ 0 ↔ 3 ≤ m) := by
  have h : F.toOBundle.w1 = aRP m := w1_taut F
  rw [F.toOBundle.w2_double.1, (mClass_rho F.toOBundle).1, h]
  exact ⟨sq_aRP_ne_zero_iff, sq_aRP_ne_zero_iff⟩

end

end HouseholderSeam
