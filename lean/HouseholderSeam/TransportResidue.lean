/-
"The Householder Seam is the Self-Cup of the Tautological Class", Theorem 8.1(4): the triple defect
`κ` is a case of the transport realization (E) of the Scalar Residue Completion theorem.

Realization (E) is about invertible linear maps `R_{i←j}` with `R_{i←j} R_{j←k} = ω_{ijk} R_{i←k}`
for scalars `ω_{ijk}` (`ScalarResidue.ProjTransport`). It needs a map for every pair of indices, and
`ζ_{ij}` is a function on `U_i ∩ U_j` only. So the family is formed at each point `x`, and its
index set `OBundle.At x` consists of the charts that contain `x`. The file proves, for every bundle
and every choice of the square roots `ζ_{ij}` of the transition signs `det g_{ij}`:

* the maps "multiply by `det g_{ij}(x)`" of `ℝ` compose strictly (`OBundle.signMap_closes`);
* the maps "multiply by `ζ_{ij}(x)`" of `ℂ` are square roots of them and compose up to the scalars
  `κ_{ijl}(x) = ±1` (`EdgeLift.projTransport`, `EdgeLift.kappaUnit_eq`);
* by Theorem 6.1(E) of the Scalar Residue Completion paper, `κ(x)` satisfies the cocycle identity
  of that theorem and is the only family of scalars for these maps (`EdgeLift.transport_residue`);
* in the metaplectic group the lifts `(ρ(g_{ij}), ζ_{ij})` compose up to the central element `ε`
  (`EdgeLift.toMpCochain_mul`).

For the axis line over the space of reflectors and `m ≥ 3` no choice of the square roots, on any
cover, composes strictly, and the class of `κ` is `a² ≠ 0` (`seam_scalar_residue`). For `m ≤ 2` a
choice that composes strictly exists (`axis_transport_closes`).
-/
import HouseholderSeam.ProjectiveSeam
import HouseholderSeam.Quartic
import ScalarResidue.Main

namespace HouseholderSeam

open Matrix Complex Set Topology ScalarResidue

universe u

variable {X : Type u} [TopologicalSpace X] {n : Type} [Fintype n] [DecidableEq n]

/-! ### The transition signs -/

/-- The indices of the charts of the cover that contain the point `x`. This is the index set of the
family of maps at `x`. -/
abbrev OBundle.At (T : OBundle X n) (x : X) : Type u := {i : T.ι // x ∈ T.U i}

instance (T : OBundle X n) (x : X) : Nonempty (T.At x) :=
  let ⟨i, hi⟩ := T.cover.exists_mem x
  ⟨⟨i, hi⟩⟩

lemma OBundle.det_ne_zero (T : OBundle X n) {i j : T.ι} {x : X} (hi : x ∈ T.U i)
    (hj : x ∈ T.U j) : (T.g i j x).det ≠ 0 := by
  rw [← T.pm_bit hi hj]; exact pm_ne_zero _

/-- The map "multiply by the transition sign `det g_{ij}(x)`" of `ℝ`. For a line bundle it is the
transition map of the bundle from the frame over `U_j` to the frame over `U_i`. -/
noncomputable def OBundle.signMap (T : OBundle X n) (x : X) (i j : T.At x) : ℝ ≃ₗ[ℝ] ℝ :=
  LinearEquiv.smulOfNeZero ℝ ℝ (T.g i j x).det (T.det_ne_zero i.2 j.2)

/-- **Theorem 8.1(4)**, "the transition signs close": the maps "multiply by `det g_{ij}(x)`"
compose strictly, `R_{i←j} R_{j←l} = R_{i←l}`. -/
theorem OBundle.signMap_closes (T : OBundle X n) (x : X) :
    ProjTransport (T.signMap x) fun _ _ _ => 1 := by
  intro i j l t
  change (T.g i j x).det • ((T.g j l x).det • t) = ((1 : ℝˣ) : ℝ) • ((T.g i l x).det • t)
  rw [Units.val_one, one_smul, smul_smul, ← det_mul, T.mul i j l x i.2 j.2 l.2]

/-- For the axis line in the frames `û^{(i)}` the transition sign is the pivot sign
`ε_{ij} = sign(u_i u_j)` of Lemma 6.1. -/
theorem signMap_axis {m : ℕ} {u : Fin m → ℝ} (hu : u ≠ 0)
    (i j : (axisFraming m).toOBundle.At (Refl.mk u hu)) (t : ℝ) :
    (axisFraming m).toOBundle.signMap (Refl.mk u hu) i j t = Real.sign (u i.1 * u j.1) * t := by
  have hi := (mk_mem_chart hu i.1).1 i.2
  have hj := (mk_mem_chart hu j.1).1 j.2
  change ((axisFraming m).toOBundle.g i.1 j.1 (Refl.mk u hu)).det • t = _
  rw [axisFraming_g i.2 j.2, det_unique, of_apply, pm_pivot_mk hu hi hj, smul_eq_mul]

/-! ### The square roots -/

section

variable {T : OBundle X n} (e : EdgeLift T)

lemma EdgeLift.ζ_ne_zero {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    e.ζ i j x ≠ 0 := fun h => by
  have h1 := e.pow_four hi hj
  rw [h, zero_pow (by norm_num)] at h1
  exact zero_ne_one h1

lemma EdgeLift.kappa_ne_zero {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) : e.kappa i j l x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (e.ζ_ne_zero hi hj) (e.ζ_ne_zero hj hl)) (e.ζ_ne_zero hl hi)

/-- The map "multiply by `ζ_{ij}(x)`" of `ℂ`, as in the proof of Theorem 8.1(4). -/
noncomputable def EdgeLift.mulMap (x : X) (i j : T.At x) : ℂ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.smulOfNeZero ℂ ℂ (e.ζ i j x) (e.ζ_ne_zero i.2 j.2)

/-- The triple defect `κ_{ijl}(x)` as a unit of `ℂ`. -/
noncomputable def EdgeLift.kappaUnit (x : X) (i j l : T.At x) : ℂˣ :=
  Units.mk0 (e.kappa i j l x) (e.kappa_ne_zero i.2 j.2 l.2)

/-- The maps "multiply by `ζ_{ij}`" are square roots of the maps "multiply by `det g_{ij}`". -/
theorem EdgeLift.mulMap_mulMap (x : X) (i j : T.At x) (z : ℂ) :
    e.mulMap x i j (e.mulMap x i j z) = (T.signMap x i j 1 : ℝ) * z := by
  change e.ζ i j x • (e.ζ i j x • z) = (((T.g i j x).det • (1 : ℝ) : ℝ) : ℂ) * z
  rw [smul_smul, ← pow_two, e.sq i j x i.2 j.2, smul_eq_mul, smul_eq_mul, mul_one]

/-- **Theorem 8.1(4)**, `ζ_{ij} ζ_{jl} = κ_{ijl} ζ_{il}`: the maps "multiply by `ζ_{ij}(x)`" are a
family as in realization (E), with the scalars `ω_{ijl} = κ_{ijl}(x)`. -/
theorem EdgeLift.projTransport (x : X) : ProjTransport (e.mulMap x) (e.kappaUnit x) := by
  intro i j l z
  change e.ζ i j x • (e.ζ j l x • z) = e.kappa i j l x • (e.ζ i l x • z)
  rw [smul_smul, smul_smul, EdgeLift.kappa, e.inv i l x i.2 l.2, mul_assoc,
    inv_mul_cancel₀ (e.ζ_ne_zero i.2 l.2), mul_one]

/-- **Theorem 8.1(4)**, "up to sign": the scalars are `1` or `-1`. -/
theorem EdgeLift.kappaUnit_eq (x : X) (i j l : T.At x) :
    e.kappaUnit x i j l = 1 ∨ e.kappaUnit x i j l = -1 := by
  have h := e.kappa_eq (x := x) i.2 j.2 l.2
  rcases z2_cases (e.kbit i j l x) with h1 | h1 <;> rw [h1] at h
  · exact Or.inl (Units.ext (by rw [Units.val_one, ← ofReal_one, ← pm_zero]; exact h))
  · refine Or.inr (Units.ext ?_)
    rw [Units.val_neg, Units.val_one, ← ofReal_one, ← ofReal_neg, ← pm_one]; exact h

/-- **Theorem 8.1(4)**, "`κ` is the associated 2-cocycle, residue one scalar per pairing". This is
Theorem 6.1(E) of the Scalar Residue Completion paper for the maps "multiply by `ζ_{ij}(x)`": the
scalars `κ(x)` satisfy `ω_{ijl} ω_{ilp} = ω_{jlp} ω_{ijp}`, and the maps determine them. -/
theorem EdgeLift.transport_residue (x : X) :
    (∀ i j l p : T.At x, e.kappaUnit x i j l * e.kappaUnit x i l p =
      e.kappaUnit x j l p * e.kappaUnit x i j p) ∧
    ∀ ω : T.At x → T.At x → T.At x → ℂˣ, ProjTransport (e.mulMap x) ω → ω = e.kappaUnit x :=
  scalar_residue_completion.{0, 0, u, 0}.2.2.2.2 ℂ (T.At x) (fun _ => ℂ) (e.mulMap x)
    (e.kappaUnit x) (e.projTransport x) ⟨Classical.arbitrary _, inferInstance⟩

/-- At one point the scalars can be removed. Let `x` lie in the chart `U_o`. Then
`κ_{ijl} = κ_{ijo} κ_{jlo} / κ_{ilo}` at `x`, and the maps "multiply by `ζ_{ij} / κ_{ijo}`" compose
strictly. The signs `κ_{ijo}` are defined over `U_o` only, so this is a new choice of the square
roots over `U_o`, and not over the whole space. -/
theorem EdgeLift.transport_strict_at (x : X) (o : T.At x) :
    (∀ i j l, e.kappaUnit x i j l =
      e.kappaUnit x i j o * e.kappaUnit x j l o * (e.kappaUnit x i l o)⁻¹) ∧
    ∀ i j l, ∀ z : ℂ, (e.kappaUnit x i j o)⁻¹ • e.mulMap x i j
      ((e.kappaUnit x j l o)⁻¹ • e.mulMap x j l z) = (e.kappaUnit x i l o)⁻¹ • e.mulMap x i l z :=
  transport_strict (e.projTransport x) o

/-- In the metaplectic group the lifts `m_{ij} = (ρ(g_{ij}), ζ_{ij})` of the transition functions
compose up to the central element: `m_{ij} m_{jl} = ε^k m_{il}` with `κ_{ijl} = (-1)^k`. So the sign
up to which the square roots close is the element `ε` of the kernel of `Mp(2r, ℝ) → Sp(2r, ℝ)`. -/
theorem EdgeLift.toMpCochain_mul {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) :
    e.toMpCochain.m i j x * e.toMpCochain.m j l x =
        Mp.eps ^ (e.kbit i j l x).val * e.toMpCochain.m i l x ∧
      e.kappa i j l x = (pm (e.kbit i j l x) : ℂ) := by
  refine ⟨?_, e.kappa_eq hi hj hl⟩
  rw [← e.toMpCochain_bit hi hj hl, ← e.toMpCochain.defect_eq hi hj hl, MpCochain.defect,
    inv_mul_cancel_right]

/-- If the maps compose strictly at every point, the class of `κ` is zero. -/
theorem EdgeLift.kappaClass_eq_zero (h : ∀ x i j l, e.kappaUnit x i j l = 1) :
    e.kappaClass = 0 := by
  refine H2.mk_eq_zero_iff.2 ⟨T.ι, T.U, id, T.cover, fun _ => subset_rfl,
    (isCob2_zero T.U).congr fun i j l x hi hj hl => ?_⟩
  have h1 : e.kappa i j l x = 1 := congrArg Units.val (h x ⟨i, hi⟩ ⟨j, hj⟩ ⟨l, hl⟩)
  have h2 := sgnBit_pm 0
  rw [pm_zero, ofReal_one] at h2
  change (0 : ZMod 2) = sgnBit (e.kappa i j l x)
  rw [h1, h2]

/-- If the class of `κ` is not zero, the maps do not compose strictly: somewhere a scalar
is `-1`. -/
theorem EdgeLift.exists_kappaUnit_eq_neg_one (h : e.kappaClass ≠ 0) :
    ∃ x i j l, e.kappaUnit x i j l = -1 := by
  by_contra h1
  exact h (e.kappaClass_eq_zero fun x i j l =>
    (e.kappaUnit_eq x i j l).resolve_right fun h2 => h1 ⟨x, i, j, l, h2⟩)

end

/-! ### The axis line -/

variable {m : ℕ}

/-- **Theorem 8.1(4)**. Let `m ≥ 3`. Let the seam scalar be `Φ = S²` as in Proposition 7.1, with
branch scalars `S(·, y)` that are nonzero quadratic forms, invariant under a group `G ⊂ O(m)` that
acts irreducibly. Let `F` be any system of unit frames of the axis line `λ` over the space of
reflectors and `ζ` any choice of square roots of its transition signs. Then:

* `Φ(u, y) = c(y) ‖u‖⁴` with `c(y) > 0`, and `Φ(u, y) = 0` only on the seam `u = 0`, so the
  reflector `H(u)` and the transport are defined where `Φ ≠ 0`;
* at every reflector `H` the maps "multiply by the transition sign" of `ℝ` compose strictly;
* the `ζ_{ij}` lie in `μ₄`, the maps "multiply by `ζ_{ij}(H)`" of `ℂ` are square roots of these
  maps, and they compose up to the scalars `κ_{ijl}(H) = ±1`, as in realization (E) of the Scalar
  Residue Completion theorem;
* by that theorem `κ(H)` satisfies its cocycle identity and is determined by the maps;
* the maps do not compose strictly: at some reflector a scalar is `-1`. This holds for every `F`
  and `ζ`, so no refinement of the cover and no other choice of the square roots helps;
* `κ` represents the class `[κ] = a² ≠ 0` in `H²(Refl m; ℤ/2)`. -/
theorem seam_scalar_residue (hm : 3 ≤ m) {G : Subgroup (orthogonalGroup (Fin m) ℝ)}
    (hG : ActsIrreducibly G) {Y : Type*} (S : Y → QuadraticForm ℝ (Fin m → ℝ))
    (h0 : ∀ y, S y ≠ 0) (hS : ∀ y, ∀ g ∈ G, ∀ u, S y (g.1 *ᵥ u) = S y u)
    (F : Framing (axis m) Unit) (ζ : EdgeLift F.toOBundle) :
    (∃ c : Y → ℝ, (∀ y, 0 < c y) ∧ (∀ y u, S y u ^ 2 = c y * (∑ i, u i ^ 2) ^ 2) ∧
      ∀ y u, S y u ^ 2 = 0 ↔ u = 0) ∧
    (∀ H, ProjTransport (F.toOBundle.signMap H) fun _ _ _ => 1) ∧
    (∀ i j H, H ∈ F.toOBundle.U i → H ∈ F.toOBundle.U j → ζ.ζ i j H ^ 4 = 1) ∧
    (∀ H i j z, ζ.mulMap H i j (ζ.mulMap H i j z) = (F.toOBundle.signMap H i j 1 : ℝ) * z) ∧
    (∀ H, ProjTransport (ζ.mulMap H) (ζ.kappaUnit H)) ∧
    (∀ H i j l, ζ.kappaUnit H i j l = 1 ∨ ζ.kappaUnit H i j l = -1) ∧
    (∀ H i j l p, ζ.kappaUnit H i j l * ζ.kappaUnit H i l p =
      ζ.kappaUnit H j l p * ζ.kappaUnit H i j p) ∧
    (∀ H, ∀ ω : F.toOBundle.At H → F.toOBundle.At H → F.toOBundle.At H → ℂˣ,
      ProjTransport (ζ.mulMap H) ω → ω = ζ.kappaUnit H) ∧
    (∃ H i j l, ζ.kappaUnit H i j l = -1) ∧
    (∀ i j l H, H ∈ F.toOBundle.U i → H ∈ F.toOBundle.U j → H ∈ F.toOBundle.U l →
      ζ.kappa i j l H = (pm (ζ.kbit i j l H) : ℂ)) ∧
    ζ.kappaClass = (aClass m).sq ∧ ζ.kappaClass ≠ 0 := by
  obtain ⟨-, -, -, h1, h2⟩ := seam hm F ζ
  exact ⟨quartic_normal_form hG S h0 hS, F.toOBundle.signMap_closes,
    fun i j H hi hj => ζ.pow_four hi hj, ζ.mulMap_mulMap, ζ.projTransport, ζ.kappaUnit_eq,
    fun H => (ζ.transport_residue H).1,
    fun H => (ζ.transport_residue H).2, ζ.exists_kappaUnit_eq_neg_one h2,
    fun i j l H hi hj hl => ζ.kappa_eq hi hj hl, h1, h2⟩

/-- **Theorem 8.1(4)** on `ℝP^{m-1}`, for the tautological line bundle: for `m ≥ 3`, every system of
unit frames and every choice `ζ` of square roots of the transition signs, the maps "multiply by
`ζ_{ij}(p)`" compose up to the scalars `κ_{ijl}(p) = ±1` as in realization (E), these scalars
satisfy the cocycle identity of that realization and are determined by the maps, some scalar is
`-1`, and `[κ] = a² ≠ 0`. -/
theorem seam_scalar_residue_projective (hm : 3 ≤ m) (F : Framing (taut m) Unit)
    (ζ : EdgeLift F.toOBundle) :
    (∀ p, ProjTransport (F.toOBundle.signMap p) fun _ _ _ => 1) ∧
    (∀ p i j z, ζ.mulMap p i j (ζ.mulMap p i j z) = (F.toOBundle.signMap p i j 1 : ℝ) * z) ∧
    (∀ p, ProjTransport (ζ.mulMap p) (ζ.kappaUnit p)) ∧
    (∀ p i j l, ζ.kappaUnit p i j l = 1 ∨ ζ.kappaUnit p i j l = -1) ∧
    (∀ p i j l q, ζ.kappaUnit p i j l * ζ.kappaUnit p i l q =
      ζ.kappaUnit p j l q * ζ.kappaUnit p i j q) ∧
    (∀ p, ∀ ω : F.toOBundle.At p → F.toOBundle.At p → F.toOBundle.At p → ℂˣ,
      ProjTransport (ζ.mulMap p) ω → ω = ζ.kappaUnit p) ∧
    (∃ p i j l, ζ.kappaUnit p i j l = -1) ∧
    ζ.kappaClass = (aRP m).sq ∧ ζ.kappaClass ≠ 0 := by
  obtain ⟨-, -, -, -, h1, h2⟩ := seam_projective hm F ζ ζ.toMpCochain
  exact ⟨F.toOBundle.signMap_closes, ζ.mulMap_mulMap, ζ.projTransport, ζ.kappaUnit_eq,
    fun p => (ζ.transport_residue p).1, fun p => (ζ.transport_residue p).2,
    ζ.exists_kappaUnit_eq_neg_one h2, h1, h2⟩

/-- The clause `m = 2` of **Theorem 8.1** for part (4): for `m ≤ 2` the square roots of the pivot
signs can be chosen so that the maps "multiply by `ζ_{ij}`" compose strictly. So "only up to sign"
needs `m ≥ 3`. -/
theorem axis_transport_closes (hm : m ≤ 2) : ∃ ζ : EdgeLift (axisFraming m).toOBundle,
    ∀ H, ProjTransport (ζ.mulMap H) fun _ _ _ => 1 := by
  obtain ⟨c, hc, hred⟩ := pivot_lift hm
  refine ⟨⟨fun i j H => i4 (c i j H), fun i j => cont1 i4 (hc.cont i j), fun i j H hi hj => ?_,
    fun i j H hi hj => ?_⟩, fun H i j l z => ?_⟩
  · rw [i4_sq, hred i j H hi hj, axisFraming_g hi hj, det_unique, of_apply]
  · rw [← i4_neg, hc.symm hi hj]
  · change i4 (c i.1 j.1 H) • (i4 (c j.1 l.1 H) • z) = ((1 : ℂˣ) : ℂ) • (i4 (c i.1 l.1 H) • z)
    rw [Units.val_one, one_smul, smul_smul, ← i4_add, hc.add i.1 j.1 l.1 H i.2 j.2 l.2]

end HouseholderSeam
