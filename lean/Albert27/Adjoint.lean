/-
"Albert 27", Section 6.2: Proposition 6.1, the adjoint and Jordan inversion.

The statements hold for the unitization `J` of every eiconal algebra over a field in which 6 is not
0, in particular for the Albert algebra over `ℂ`. The identities `X ∘ X^# = N(X)1` and
`(X^#)^# = N(X)X` are in the library `EiconalAlgebra`. Here we add that `X^#/N(X)` is the only
Jordan inverse of `X`, and the statements on projective space.

Uniqueness of the inverse: if `X ∘ d = 0` and `X² ∘ d = 0`, the linearized Jordan identity gives
`X³ ∘ d = 0`, and `X³ = tr(X)X² - S(X)X + N(X)1` gives `N(X)d = 0`.
-/
import EiconalAlgebra.CubicNorm
import Mathlib.Algebra.Jordan.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {E : EiconalAlgebra k V}

/-! ### The adjoint -/

/-- `y` is the Jordan inverse of `x`: `x ∘ y = 1` and `x² ∘ y = x`. -/
def IsJordanInv (x y : E.J) : Prop := x * y = 1 ∧ x * x * y = x

lemma sharp_smul (a : k) (z : E.J) : E.sharp (a • z) = a ^ 2 • E.sharp z := by
  ext
  · simp only [sharp, J.smul_re, J.smul_im, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  · simp only [sharp, J.smul_re, J.smul_im, map_smul, LinearMap.smul_apply]; module

section

variable [NeZero (6 : k)]

/-- `X^# = X ∘ X - tr(X)X + S(X)1`. -/
lemma sharp_formula (z : E.J) : E.sharp z = z * z - E.tr z • z + E.quadTrace z • 1 := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  ext
  · simp only [sharp, J.add_re, J.sub_re, J.mul_re, J.smul_re, J.one_re, tr_apply, quadTrace]
    field_simp; ring
  · simp only [sharp, J.add_im, J.sub_im, J.mul_im, J.smul_im, J.one_im, tr_apply, quadTrace]
    module

/-- `S(X) = ½(tr(X)² - q_J(X,X))`. -/
lemma quadTrace_formula (z : E.J) : E.quadTrace z = 2⁻¹ * (E.tr z ^ 2 - E.traceForm z z) := by
  have h2 := two_ne (k := k)
  rw [quadTrace, tr_apply, traceForm_apply]; field_simp; ring

/-- `X² ∘ X^# = N(X)X`. -/
lemma sq_mul_sharp (z : E.J) : z * z * E.sharp z = E.norm z • z := by
  have h1 : z * z * (z * z) = z * (z * (z * z)) := IsCommJordan.lmul_comm_rmul_rmul z z
  have h2 := E.cayley_hamilton z
  have h3 := congrArg (fun y => z * y) h2
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one, mul_zero] at h3
  rw [sharp_formula, mul_add, mul_sub, h1, mul_smul_comm, mul_smul_comm, mul_one,
    mul_comm (z * z) z]
  rwa [← sub_eq_zero]

lemma norm_sharp_ne {z : E.J} (hz : E.norm z ≠ 0) :
    E.sharp z ≠ 0 ∧ E.norm (E.sharp z) = E.norm z ^ 2 := by
  have h1 : E.sharp z ≠ 0 := fun h => by
    have h2 := E.sharp_sharp z
    have h3 : z = 0 := by
      rw [h] at h2
      have h4 : E.sharp 0 = 0 := by
        have := sharp_smul (E := E) 0 0
        rwa [zero_smul, zero_pow two_ne_zero, zero_smul] at this
      rw [h4] at h2
      exact (smul_eq_zero.1 h2.symm).resolve_left hz
    exact hz (by rw [h3]; simp [EiconalAlgebra.norm, MetricAlgebra.C, MetricAlgebra.c])
  refine ⟨h1, ?_⟩
  have h2 := E.sharp_sharp (E.sharp z)
  rw [E.sharp_sharp z, sharp_smul] at h2
  exact (smul_left_injective k h1 h2).symm

/-- `X ∘ X^# = N(X)1`. -/
lemma mul_sharp' (z : E.J) : z * E.sharp z = E.norm z • (1 : E.J) := by
  have h := E.cubicNorm.prod_sharp z
  rw [cubicNorm_prod] at h
  change z * E.cubicData.sharp z = E.cubicData.norm z • (1 : E.J) at h
  rwa [cubicData_sharp, cubicData_norm] at h

/-- `X ∘ d = 0`, `X² ∘ d = 0` and `N(X) ≠ 0` imply `d = 0`. -/
lemma eq_zero_of_mul {x d : E.J} (hx : E.norm x ≠ 0) (h1 : x * d = 0) (h2 : x * x * d = 0) :
    d = 0 := by
  have h3 : x * (x * x) * d = 0 := by
    have h := congrArg (fun T : AddMonoid.End E.J => T x)
      (two_nsmul_lie_lmul_lmul_add_add_eq_zero x x d)
    have e : ∀ a b y : E.J, (⁅AddMonoid.End.mulLeft a, AddMonoid.End.mulLeft b⁆ :
        AddMonoid.End E.J) y = a * (b * y) - b * (a * y) := fun _ _ _ => rfl
    have h' : (2 : ℕ) • ((x * (x * d * x) - x * d * (x * x)) +
        (x * (d * x * x) - d * x * (x * x)) + (d * (x * x * x) - x * x * (d * x))) = 0 := h
    rw [mul_comm d x, h1] at h'
    simp only [zero_mul, mul_zero, sub_zero, zero_add] at h'
    have h4 : (2 : k) • (d * (x * x * x)) = 0 := by
      rw [← h', two_smul, two_nsmul]
    rw [mul_comm, mul_comm x (x * x)]
    exact (smul_eq_zero.1 h4).resolve_left two_ne
  have h4 := congrArg (fun y => y * d) (E.cayley_hamilton x)
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, zero_mul, h1, h2, h3, smul_zero, sub_zero,
    add_zero, zero_sub, neg_eq_zero] at h4
  exact (smul_eq_zero.1 h4).resolve_left hx

/-- For `N(X) ≠ 0` the element `X^#/N(X)` is the Jordan inverse of `X`, and there is no other. -/
theorem jordanInv_iff {x : E.J} (hx : E.norm x ≠ 0) (y : E.J) :
    IsJordanInv x y ↔ y = (E.norm x)⁻¹ • E.sharp x := by
  have h1 : x * ((E.norm x)⁻¹ • E.sharp x) = 1 := by
    rw [mul_smul_comm, mul_sharp', smul_smul, inv_mul_cancel₀ hx, one_smul]
  have h2 : x * x * ((E.norm x)⁻¹ • E.sharp x) = x := by
    rw [mul_smul_comm, sq_mul_sharp, smul_smul, inv_mul_cancel₀ hx, one_smul]
  constructor
  · intro h
    rw [← sub_eq_zero]
    refine eq_zero_of_mul hx ?_ ?_
    · rw [mul_sub, h.1, h1, sub_self]
    · rw [mul_sub, h.2, h2, sub_self]
  · rintro rfl
    exact ⟨h1, h2⟩

/-- The derivative of the norm is `(dN)_X(Y) = T(X^#, Y)`: the coefficient of `t` in `N(X + tY)`. -/
theorem norm_add_smul_eq (x y : E.J) (t : k) : E.norm (x + t • y) =
    E.norm x + t * E.traceForm (E.sharp x) y + t ^ 2 * E.traceForm (E.sharp y) x +
      t ^ 3 * E.norm y := by
  have h := E.cubicNorm.norm_add_smul x y t
  rw [E.cubicNorm.dnorm_eq, E.cubicNorm.dnorm_eq] at h
  change E.cubicData.norm _ = E.cubicData.norm x + t * E.cubicData.T (E.cubicData.sharp x) y +
    t ^ 2 * E.cubicData.T (E.cubicData.sharp y) x + t ^ 3 * E.cubicData.norm y at h
  simpa only [cubicData_norm, cubicData_T, cubicData_sharp] using h

omit [NeZero (6 : k)] in
/-- On `V` the adjoint is `x^# = x*x - ⅙q(x,x)1`. -/
theorem sharp_ofV (x : V) :
    E.sharp (J.ofV E x) = J.ofV E (E.mul x x) - (6⁻¹ * E.B x x) • (1 : E.J) := by
  ext
  · simp [sharp]
  · simp [sharp]

end

/-! ### The map on projective space -/

section Projective

open scoped LinearAlgebra.Projectivization

/-- The base locus `{X^# = 0}` in the projective space of `J`: the elements of rank one. -/
def baseLocus (E : EiconalAlgebra k V) : Set (ℙ k E.J) := {p | E.sharp p.rep = 0}

/-- The open set `{N ≠ 0}` in the projective space of `J`: the elements of rank three. -/
def openLocus (E : EiconalAlgebra k V) : Set (ℙ k E.J) := {p | E.norm p.rep ≠ 0}

lemma mk_mem_baseLocus {x : E.J} (hx : x ≠ 0) :
    Projectivization.mk k x hx ∈ baseLocus E ↔ E.sharp x = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k x hx
  change E.sharp _ = 0 ↔ _
  rw [← ha, Units.smul_def, sharp_smul, smul_eq_zero]
  exact or_iff_right (pow_ne_zero 2 a.ne_zero)

lemma norm_smul' (a : k) (z : E.J) : E.norm (a • z) = a ^ 3 * E.norm z := by
  simp only [EiconalAlgebra.norm, J.smul_re, J.smul_im, MetricAlgebra.C, MetricAlgebra.c, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

lemma mk_mem_openLocus {x : E.J} (hx : x ≠ 0) :
    Projectivization.mk k x hx ∈ openLocus E ↔ E.norm x ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k x hx
  change E.norm _ ≠ 0 ↔ _
  rw [← ha, Units.smul_def, norm_smul', Ne, mul_eq_zero]
  exact not_congr (or_iff_right (pow_ne_zero 3 a.ne_zero))

/-- The map `[X] ↦ [X^#]`, defined outside the base locus. -/
noncomputable def polarMap (E : EiconalAlgebra k V) (p : ((baseLocus E)ᶜ : Set (ℙ k E.J))) :
    ℙ k E.J :=
  Projectivization.mk k (E.sharp p.1.rep) p.2

lemma polarMap_mk {x : E.J} (hx : x ≠ 0) (h : Projectivization.mk k x hx ∈ (baseLocus E)ᶜ) :
    polarMap E ⟨Projectivization.mk k x hx, h⟩ =
      Projectivization.mk k (E.sharp x) fun h0 => h ((mk_mem_baseLocus hx).2 h0) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k x hx
  refine (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ⟨(a : k) ^ 2, ?_⟩
  change _ = E.sharp (Projectivization.mk k x hx).rep
  rw [← ha, Units.smul_def, sharp_smul]

variable [NeZero (6 : k)]

lemma openLocus_subset : openLocus E ⊆ (baseLocus E)ᶜ := fun _ hp => (norm_sharp_ne hp).1

/-- On the rank-three locus the map `[X] ↦ [X^#]` is `[X] ↦ [X⁻¹]`, it maps the locus into itself,
and it is an involution. -/
theorem polarMap_involution {p : ℙ k E.J} (hp : p ∈ openLocus E) :
    ∃ h : polarMap E ⟨p, openLocus_subset hp⟩ ∈ openLocus E,
      polarMap E ⟨polarMap E ⟨p, openLocus_subset hp⟩, openLocus_subset h⟩ = p ∧
      ∀ (x y : E.J) (hx : x ≠ 0) (hy : y ≠ 0), Projectivization.mk k x hx = p →
        IsJordanInv x y → polarMap E ⟨p, openLocus_subset hp⟩ = Projectivization.mk k y hy := by
  induction p using Projectivization.ind with
  | h x hx =>
    have hN := (mk_mem_openLocus hx).1 hp
    obtain ⟨h1, h2⟩ := norm_sharp_ne hN
    have e := polarMap_mk hx (openLocus_subset hp)
    have h : polarMap E ⟨Projectivization.mk k x hx, openLocus_subset hp⟩ ∈ openLocus E := by
      rw [e, mk_mem_openLocus, h2]; exact pow_ne_zero 2 hN
    refine ⟨h, ?_, fun x' y hx' hy hxx hxy => ?_⟩
    · have h3 : Projectivization.mk k (E.sharp x) h1 ∈ (baseLocus E)ᶜ := by
        rw [← e]; exact openLocus_subset h
      have h4 : polarMap E ⟨polarMap E ⟨Projectivization.mk k x hx, openLocus_subset hp⟩,
          openLocus_subset h⟩ = polarMap E ⟨Projectivization.mk k (E.sharp x) h1, h3⟩ := by
        congr 1
        exact Subtype.ext e
      rw [h4, polarMap_mk h1 h3]
      refine (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ⟨E.norm x, ?_⟩
      rw [E.sharp_sharp]
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).1 hxx
      have hN' : E.norm x' ≠ 0 := by
        rw [← ha] at hx' ⊢
        rw [norm_smul']
        exact mul_ne_zero (pow_ne_zero 3 fun h0 => hx' (by rw [h0, zero_smul])) hN
      obtain rfl := (jordanInv_iff hN' y).1 hxy
      rw [e]
      refine (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ?_
      have ha0 : a ≠ 0 := fun h0 => hx' (by rw [← ha, h0, zero_smul])
      refine ⟨E.norm x' * (a ^ 2)⁻¹, ?_⟩
      have h3 : E.sharp x' = a ^ 2 • E.sharp x := by rw [← ha, sharp_smul]
      rw [h3, smul_smul (E.norm x')⁻¹, smul_smul]
      have h4 : E.norm x' * (a ^ 2)⁻¹ * ((E.norm x')⁻¹ * a ^ 2) = 1 := by field_simp
      rw [h4, one_smul]

/-- The map `[X] ↦ [X^#]` sends the rank-two locus `{N = 0, X^# ≠ 0}` into the base locus. -/
theorem polarMap_rank_two {p : ((baseLocus E)ᶜ : Set (ℙ k E.J))} (hp : p.1 ∉ openLocus E) :
    polarMap E p ∈ baseLocus E := by
  have h : E.norm p.1.rep = 0 := not_not.1 hp
  refine (mk_mem_baseLocus p.2).2 ?_
  rw [E.sharp_sharp, h, zero_smul]

/-- **Proposition 6.1 (The adjoint and Jordan inversion).** Over every field in which 6 is not 0 and
for the unitization `J` of every eiconal algebra, `X^# = X∘X - tr(X)X + S(X)1` with
`S(X) = ½(tr(X)² - q_J(X,X))` satisfies `X∘X^# = N(X)1`, `(X^#)^# = N(X)X`, and `X^#/N(X)` is the
Jordan inverse of `X` if `N(X) ≠ 0`. The map `[X] ↦ [X^#]` is the polar map of the cubic:
`(dN)_X = T(X^#, ·)`. It is defined outside `{X^# = 0}`, maps the locus `{N = 0, X^# ≠ 0}` into
`{X^# = 0}`, and it is an involution of `{N ≠ 0}`.

The Albert algebra over `ℂ` is the case `E = albertModel ℂ`. "Rank one" is the condition `X^# = 0`
of the paper. That this locus is a complex Cayley plane and an orbit of `E₆(ℂ)` is not
formalized. -/
theorem adjoint_inversion (E : EiconalAlgebra k V) :
    (∀ z : E.J, E.sharp z = z * z - E.tr z • z + E.quadTrace z • 1 ∧
      E.quadTrace z = 2⁻¹ * (E.tr z ^ 2 - E.traceForm z z) ∧
      z * E.sharp z = E.norm z • 1 ∧ E.sharp (E.sharp z) = E.norm z • z ∧
      (E.norm z ≠ 0 → ∀ y, IsJordanInv z y ↔ y = (E.norm z)⁻¹ • E.sharp z)) ∧
    (∀ (x y : E.J) (t : k), E.norm (x + t • y) = E.norm x + t * E.traceForm (E.sharp x) y +
      t ^ 2 * E.traceForm (E.sharp y) x + t ^ 3 * E.norm y) ∧
    (∀ p : ((baseLocus E)ᶜ : Set (ℙ k E.J)), p.1 ∉ openLocus E → polarMap E p ∈ baseLocus E) ∧
    ∀ (p : ℙ k E.J) (hp : p ∈ openLocus E), ∃ h : polarMap E ⟨p, openLocus_subset hp⟩ ∈ openLocus E,
      polarMap E ⟨polarMap E ⟨p, openLocus_subset hp⟩, openLocus_subset h⟩ = p :=
  ⟨fun z => ⟨sharp_formula z, quadTrace_formula z, mul_sharp' z, E.sharp_sharp z, jordanInv_iff⟩,
    norm_add_smul_eq, fun _ hp => polarMap_rank_two hp, fun _ hp =>
      ⟨(polarMap_involution hp).1, (polarMap_involution hp).2.1⟩⟩

end Projective

end Albert27
