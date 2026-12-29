/-
"Eiconal Algebras in Dimension Twenty-Six", three additions to Sections 10 and 11.

* The text after Proposition 10.4: for `n ≥ 3` the map `S ↦ {S, ·}` is injective on self-adjoint
  operators, so for a commutative `B`-associative product the defect identity (D) says the same as
  the contracted identity (26).
* Remark 10.1: the splitting `c = h + c_tr` of the cubic tensor into a trace-free part and a trace
  part, and the resulting form of the defect trace. The two numbers `3(n+1)` and `n - 1` come from
  the general trace formula, applied to `h` and to `c_tr`; the Casimir operator is not used.
* The clauses of Corollaries 11.3 to 11.7 that are linear algebra: when the image of a projector is
  closed under the bracket, the dimension of the complement of a 273-dimensional subspace, and the
  projectors that a two-level operator, a curvature operator and the defect give. The main claims of
  these corollaries, that such data construct an Albert algebra, rest on Theorem 11.2. They are
  proved in the library `F4Rigidity`, over an algebraically closed field.
-/
import EiconalAlgebra.Spectral
import EiconalAlgebra.Constructors

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V]

variable {A : MetricAlgebra k V} (hB : A.B.Nondegenerate)

/-! ### `S ↦ {S, ·}` is injective -/

include hB in
/-- For `n ≥ 3` a `B`-self-adjoint operator `S` with `S X + X S = 0` for every `X` in `so(V, B)` is
zero. -/
theorem antiComm_injective (hn : 3 ≤ finrank k V) (S : Module.End k V)
    (hS : ∀ x y, A.B (S x) y = A.B x (S y)) (h : antiComm S hS = 0) : S = 0 := by
  let b := Module.finBasis k V
  let b' := A.B.dualBasis hB b
  have h1 : ∀ x y z, A.B y z • S x - A.B x z • S y + (A.B y (S z) • x - A.B x (S z) • y) = 0 := by
    intro x y z
    have h2 := congrArg (fun T : A.so => (T : Module.End k V) z)
      (LinearMap.congr_fun h (A.wedgeSo x y))
    simp only [antiComm_coe, wedgeSo_coe, LinearMap.add_apply, Module.End.mul_apply, wedge_apply,
      map_sub, map_smul, LinearMap.zero_apply] at h2
    exact h2
  have h2 : ∀ x, ((finrank k V : k) - 2) • S x + trace k V S • x = 0 := by
    intro x
    have h3 : ∑ i, (A.B (b i) (b' i) • S x - A.B x (b' i) • S (b i) +
        (A.B (b i) (S (b' i)) • x - A.B x (S (b' i)) • b i)) = 0 :=
      Finset.sum_eq_zero fun i _ => h1 x (b i) (b' i)
    have s1 := sum_right' hB b S x
    have s2 := sum_right' hB b LinearMap.id (S x)
    have s3 : ∑ i, A.B (b i) (S (b' i)) = trace k V S := by
      rw [trace_eq_sum hB b]; exact Finset.sum_congr rfl fun i _ => (hS _ _).symm
    simp only [LinearMap.id_apply, hS] at s2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, s3] at h3
    have s4 : ∑ i, A.B (b i) (b' i) = (finrank k V : k) := sum_form_self hB b
    rw [s4, s1, s2] at h3
    linear_combination (norm := module) h3
  have hn' : (finrank k V : k) - 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : finrank k V ≠ 2)
  have hn1 : (finrank k V : k) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : finrank k V ≠ 1)
  have ht : trace k V S = 0 := by
    have h3 : ((finrank k V : k) - 2) • S + trace k V S • (1 : Module.End k V) = 0 :=
      LinearMap.ext h2
    have h4 := congrArg (trace k V) h3
    rw [map_add, map_smul, map_smul, LinearMap.trace_one, map_zero, smul_eq_mul, smul_eq_mul] at h4
    have h5 : (2 * ((finrank k V : k) - 1)) * trace k V S = 0 := by linear_combination h4
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero two_ne_zero hn1)
  refine LinearMap.ext fun x => ?_
  have h3 := h2 x
  rw [ht, zero_smul, add_zero] at h3
  exact (smul_eq_zero.1 h3).resolve_left hn'

/-- The text after Proposition 10.4: let `⋆` be commutative with `B` associative and nondegenerate,
and `n ≥ 3`. The defect identity (D) holds if and only if the contracted identity (26) holds. Axiom
(E) implies both; it is not assumed here. -/
theorem defect_identity_iff_contraction (hn : 3 ≤ finrank k V) :
    DstarD hB = (((finrank k V : k) + 10) / 2) • (1 : Module.End k A.so) - (12 : k) • Rstar hB -
      (3 / 2 : k) • antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)) ↔
    A.L (A.rho hB) + (2 : k) • A.Mop hB =
      (((finrank k V : k) + 2) / 6) • (1 : Module.End k V) := by
  have key : ∀ X : A.so, (antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)) X +
      (2 : k) • antiComm (A.Mop hB) (Mop_adj hB) X - (((finrank k V : k) + 2) / 3) • X : A.so) =
      ((A.L (A.rho hB) + (2 : k) • A.Mop hB -
        (((finrank k V : k) + 2) / 6) • (1 : Module.End k V)) * (X : Module.End k V) +
      (X : Module.End k V) * (A.L (A.rho hB) + (2 : k) • A.Mop hB -
        (((finrank k V : k) + 2) / 6) • (1 : Module.End k V)) : Module.End k V) := by
    intro X
    change (A.L (A.rho hB) * (X : Module.End k V) + (X : Module.End k V) * A.L (A.rho hB)) +
      (2 : k) • (A.Mop hB * (X : Module.End k V) + (X : Module.End k V) * A.Mop hB) -
      (((finrank k V : k) + 2) / 3) • (X : Module.End k V) = _
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [DstarD_general hB]
  constructor
  · intro h
    have hS : ∀ x y, A.B ((A.L (A.rho hB) + (2 : k) • A.Mop hB -
        (((finrank k V : k) + 2) / 6) • (1 : Module.End k V)) x) y =
        A.B x ((A.L (A.rho hB) + (2 : k) • A.Mop hB -
          (((finrank k V : k) + 2) / 6) • (1 : Module.End k V)) y) := by
      intro x y
      have e1 : A.B (A.L (A.rho hB) x) y = A.B x (A.L (A.rho hB) y) := A.mul_adj _ x y
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub,
        map_smul, Module.End.one_apply, Mop_adj hB x y, e1]
    refine sub_eq_zero.1 (antiComm_injective hB hn _ hS (LinearMap.ext fun X => Subtype.ext ?_))
    rw [antiComm_coe, ← key X]
    have h1 := LinearMap.congr_fun h X
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply] at h1
    refine congrArg Subtype.val (?_ : _ = (0 : A.so))
    linear_combination (norm := module) (2 / 3 : k) • h1
  · intro h
    refine LinearMap.ext fun X => ?_
    have h1 := key X
    rw [h, sub_self, zero_mul, mul_zero, add_zero] at h1
    have h2 : antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)) X +
      (2 : k) • antiComm (A.Mop hB) (Mop_adj hB) X - (((finrank k V : k) + 2) / 3) • X = 0 :=
      Subtype.ext h1
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    linear_combination (norm := module) (3 / 2 : k) • h2

/-! ### Remark 10.1 -/

/-- The trace part of the product: `(1/(n+2)) (B(x,y) ρ + B(ρ,x) y + B(ρ,y) x)`. Its cubic tensor is
`c_tr = (1/(n+2)) (B ⊗ ρ + cyclic)`. -/
noncomputable def MetricAlgebra.tracePart (A : MetricAlgebra k V) (hB : A.B.Nondegenerate) :
    MetricAlgebra k V where
  B := A.B
  mul := ((finrank k V : k) + 2)⁻¹ • LinearMap.mk₂ k
    (fun x y => A.B x y • A.rho hB + A.B (A.rho hB) x • y + A.B (A.rho hB) y • x)
    (fun x x' y => by simp only [map_add, LinearMap.add_apply]; module)
    (fun a x y => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; module)
    (fun x y y' => by simp only [map_add]; module)
    (fun a x y => by simp only [map_smul, smul_eq_mul]; module)
  symm := A.symm
  comm x y := by
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, A.symm x y]
    module
  assoc_form x y z := by
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, map_add, map_smul, LinearMap.add_apply,
      smul_eq_mul, A.symm x (A.rho hB)]
    ring

/-- The trace-free part of the product, `⋆` minus its trace part. Its cubic tensor `h` is the
`B`-harmonic part of `c`. -/
noncomputable def MetricAlgebra.harmonicPart (A : MetricAlgebra k V) (hB : A.B.Nondegenerate) :
    MetricAlgebra k V where
  B := A.B
  mul := A.mul - (A.tracePart hB).mul
  symm := A.symm
  comm x y := by
    simp only [LinearMap.sub_apply]
    rw [A.comm x y, (A.tracePart hB).comm x y]
  assoc_form x y z := by
    have h := (A.tracePart hB).assoc_form x y z
    change A.B ((A.tracePart hB).mul x y) z = A.B x ((A.tracePart hB).mul y z) at h
    simp only [LinearMap.sub_apply, map_sub, A.assoc_form, h]

omit [CharZero k] in
/-- `c_tr(x,y,z) = (1/(n+2)) (B(x,y) B(ρ,z) + B(ρ,x) B(y,z) + B(ρ,y) B(x,z))`. -/
lemma tracePart_c (x y z : V) : (A.tracePart hB).c x y z = ((finrank k V : k) + 2)⁻¹ *
    (A.B x y * A.B (A.rho hB) z + A.B (A.rho hB) x * A.B y z + A.B (A.rho hB) y * A.B x z) := by
  change A.B (((finrank k V : k) + 2)⁻¹ • (A.B x y • A.rho hB + A.B (A.rho hB) x • y +
    A.B (A.rho hB) y • x)) z = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

omit [CharZero k] in
/-- `c = h + c_tr`. -/
lemma c_split (x y z : V) :
    A.c x y z = (A.harmonicPart hB).c x y z + (A.tracePart hB).c x y z := by
  change A.B (A.mul x y) z = A.B (A.mul x y - (A.tracePart hB).mul x y) z +
    A.B ((A.tracePart hB).mul x y) z
  rw [map_sub, LinearMap.sub_apply, sub_add_cancel]

omit [CharZero k] in
/-- `∑ c(e_i,e_j,e_l) B(e^i,e^j) B(u,e^l) = B(ρ,u)`. -/
lemma sum_c_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) (u : V) :
    ∑ i, ∑ j, ∑ l, A.c (b i) (b j) (b l) * (A.B (A.B.dualBasis hB b i) (A.B.dualBasis hB b j) *
      A.B u (A.B.dualBasis hB b l)) = A.B (A.rho hB) u := by
  have h1 : ∀ i j, ∑ l, A.c (b i) (b j) (b l) * (A.B (A.B.dualBasis hB b i)
      (A.B.dualBasis hB b j) * A.B u (A.B.dualBasis hB b l)) =
      A.B (A.B.dualBasis hB b i) (A.B.dualBasis hB b j) * A.c (b i) (b j) u := fun i j => by
    have h := sum_form hB b (A.mul (b i) (b j)) u
    change _ = _ * A.B (A.mul (b i) (b j)) u
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold c; ring
  have h2 : ∀ i, ∑ j, A.B (A.B.dualBasis hB b i) (A.B.dualBasis hB b j) * A.c (b i) (b j) u =
      A.B (A.mul (b i) (A.B.dualBasis hB b i)) u := fun i => by
    have h := sum_right' hB b (A.B.flip u ∘ₗ A.mul (b i)) (A.B.dualBasis hB b i)
    simp only [smul_eq_mul] at h
    exact h
  simp only [h1, h2]
  rw [rho_eq_sum hB b, map_sum, LinearMap.sum_apply]

omit [CharZero k] in
/-- `⟨c, c_tr⟩ = 3 B(ρ,ρ)/(n+2)`, more generally for the tensor `c'` of a product `A'` with the same
form `B`, `⟨c', c_tr⟩ = 3 B(ρ',ρ)/(n+2)`. -/
lemma triPair_tracePart (A' : MetricAlgebra k V) (hA : A'.B = A.B) (hB' : A'.B.Nondegenerate) :
    triPair hB A'.cTri (A.tracePart hB).cTri =
      3 * A.B (A'.rho hB') (A.rho hB) / ((finrank k V : k) + 2) := by
  obtain ⟨B, m, s1, s2, s3⟩ := A'
  obtain rfl : B = A.B := hA
  set A' : MetricAlgebra k V := ⟨A.B, m, s1, s2, s3⟩ with hA'
  let b := Module.finBasis k V
  let b' := A.B.dualBasis hB b
  let r := A.rho hB
  have h1 : ∑ i, ∑ j, ∑ l, A'.c (b i) (b j) (b l) * (A.B (b' i) (b' j) * A.B r (b' l)) =
      A.B (A'.rho hB) r := sum_c_trace (A := A') hB b r
  have h2 : ∑ i, ∑ j, ∑ l, A'.c (b i) (b j) (b l) * (A.B r (b' i) * A.B (b' j) (b' l)) =
      A.B (A'.rho hB) r := by
    rw [← h1]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [A'.c_swap (b i) (b j), A'.c_swap' (b j) (b i)]; ring
  have h3 : ∑ i, ∑ j, ∑ l, A'.c (b i) (b j) (b l) * (A.B r (b' j) * A.B (b' i) (b' l)) =
      A.B (A'.rho hB) r := by
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [A'.c_swap' (b i) (b j)]; ring
  have h4 : triPair hB A'.cTri (A.tracePart hB).cTri = ((finrank k V : k) + 2)⁻¹ *
      (∑ i, ∑ j, ∑ l, A'.c (b i) (b j) (b l) * (A.B (b' i) (b' j) * A.B r (b' l)) +
       ∑ i, ∑ j, ∑ l, A'.c (b i) (b j) (b l) * (A.B r (b' i) * A.B (b' j) (b' l)) +
       ∑ i, ∑ j, ∑ l, A'.c (b i) (b j) (b l) * (A.B r (b' j) * A.B (b' i) (b' l))) := by
    rw [triPair_eq_sum hB b]
    simp only [cTri_apply, tracePart_c, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h4, h1, h2, h3]
  change _ = 3 * A.B (A'.rho hB) r / _
  ring

/-- The metric trace vector of the trace part is `ρ`. -/
lemma rho_tracePart : (A.tracePart hB).rho hB = A.rho hB := by
  have hn : (finrank k V : k) + 2 ≠ 0 := by exact_mod_cast (by omega : finrank k V + 2 ≠ 0)
  refine eq_of_form hB fun x => ?_
  have h1 : A.B ((A.tracePart hB).rho hB) x = trace k V ((A.tracePart hB).L x) :=
    form_rho (E := A.tracePart hB) hB x
  have h2 : (A.tracePart hB).L x = ((finrank k V : k) + 2)⁻¹ • ((A.B x).smulRight (A.rho hB) +
      A.B (A.rho hB) x • (1 : Module.End k V) + (A.B (A.rho hB)).smulRight x) := by
    refine LinearMap.ext fun y => ?_
    change ((finrank k V : k) + 2)⁻¹ • (A.B x y • A.rho hB + A.B (A.rho hB) x • y +
      A.B (A.rho hB) y • x) = _
    simp
  rw [h1, h2, map_smul, map_add, map_add, map_smul, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_one, A.symm x (A.rho hB)]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The metric trace vector of the harmonic part is zero: every contraction of `h` with `B`
vanishes. -/
lemma rho_harmonicPart : (A.harmonicPart hB).rho hB = 0 := by
  refine eq_zero hB fun x => ?_
  have h1 : A.B ((A.harmonicPart hB).rho hB) x = trace k V ((A.harmonicPart hB).L x) :=
    form_rho (E := A.harmonicPart hB) hB x
  have h2 : (A.harmonicPart hB).L x = A.L x - (A.tracePart hB).L x := rfl
  have h3 : A.B ((A.tracePart hB).rho hB) x = trace k V ((A.tracePart hB).L x) :=
    form_rho (E := A.tracePart hB) hB x
  rw [h1, h2, map_sub, ← h3, rho_tracePart, form_rho, sub_self]

/-- `‖c_tr‖² = 3 B(ρ,ρ)/(n+2)`. -/
theorem normSq_tracePart : (A.tracePart hB).normSq hB =
    3 * A.B (A.rho hB) (A.rho hB) / ((finrank k V : k) + 2) := by
  have h := triPair_tracePart hB (A.tracePart hB) rfl hB
  rw [rho_tracePart] at h
  rw [← h]
  exact normSq_eq_triPair (E := A.tracePart hB) hB

/-- `‖c‖² = ‖h‖² + ‖c_tr‖²`. -/
theorem normSq_split :
    A.normSq hB = (A.harmonicPart hB).normSq hB + (A.tracePart hB).normSq hB := by
  have h1 : A.normSq hB = triPair hB A.cTri A.cTri := normSq_eq_triPair hB
  have h2 : (A.harmonicPart hB).normSq hB =
      triPair hB (A.harmonicPart hB).cTri (A.harmonicPart hB).cTri :=
    normSq_eq_triPair (E := A.harmonicPart hB) hB
  have h3 : (A.tracePart hB).normSq hB =
      triPair hB (A.tracePart hB).cTri (A.tracePart hB).cTri :=
    normSq_eq_triPair (E := A.tracePart hB) hB
  have h4 := triPair_tracePart hB (A.harmonicPart hB) rfl hB
  rw [rho_harmonicPart, map_zero, LinearMap.zero_apply, mul_zero, zero_div] at h4
  have h5 : triPair hB (A.tracePart hB).cTri (A.harmonicPart hB).cTri =
      triPair hB (A.harmonicPart hB).cTri (A.tracePart hB).cTri := by
    let b := Module.finBasis k V
    have hd : A.B.dualBasis hB (A.B.dualBasis hB b) = b := dual_dual hB b
    rw [triPair_eq_sum hB b, triPair_eq_sum hB (A.B.dualBasis hB b), hd]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h6 : A.cTri = (A.harmonicPart hB).cTri + (A.tracePart hB).cTri := by
    ext x y z; exact c_split hB x y z
  rw [h1, h2, h3, h6]
  simp only [map_add, LinearMap.add_apply]
  rw [h5, h4]; ring

/-- Remark 10.1 (Why the coefficients are what they are). Let `⋆` be commutative with `B`
associative and nondegenerate, let `c = h + c_tr` be the splitting of its cubic tensor into the
trace-free part `h` and the trace part `c_tr = (1/(n+2)) (B ⊗ ρ + cyclic)`. Then
`‖c_tr‖² = 3 B(ρ,ρ)/(n+2)`, and `Tr(D_c* D_c) = 3(n+1) ‖h‖² + (n-1) ‖c_tr‖²`. The two numbers are
`d(d+n-2)` for `d = 3` and `d = 1`: the first is the factor for the trace-free tensor `h` alone, and
the second the factor for `c_tr` alone. That they are eigenvalues of the Casimir operator of
`𝔰𝔬(n)` is not stated here. -/
theorem defect_trace_split :
    (∀ x y z, A.c x y z = (A.harmonicPart hB).c x y z + (A.tracePart hB).c x y z) ∧
    (A.harmonicPart hB).rho hB = 0 ∧
    (A.tracePart hB).normSq hB =
      3 * A.B (A.rho hB) (A.rho hB) / ((finrank k V : k) + 2) ∧
    trace k A.so (DstarD hB) = 3 * ((finrank k V : k) + 1) * (A.harmonicPart hB).normSq hB +
      ((finrank k V : k) - 1) * (A.tracePart hB).normSq hB ∧
    trace k A.so (DstarD (E := A.harmonicPart hB) hB) =
      3 * ((finrank k V : k) + 1) * (A.harmonicPart hB).normSq hB ∧
    trace k A.so (DstarD (E := A.tracePart hB) hB) =
      ((finrank k V : k) - 1) * (A.tracePart hB).normSq hB := by
  have hn : (finrank k V : k) + 2 ≠ 0 := by exact_mod_cast (by omega : finrank k V + 2 ≠ 0)
  have h1 := normSq_tracePart hB
  have h2 := normSq_split hB
  refine ⟨c_split hB, rho_harmonicPart hB, h1, ?_, ?_, ?_⟩
  · rw [trace_DstarD_general hB, h2, h1]
    field_simp
    ring
  · have h := trace_DstarD_general (E := A.harmonicPart hB) hB
    rw [rho_harmonicPart, map_zero, mul_zero, sub_zero] at h
    exact h
  · have h : trace k A.so (DstarD (E := A.tracePart hB) hB) =
        3 * ((finrank k V : k) + 1) * (A.tracePart hB).normSq hB -
          6 * A.B ((A.tracePart hB).rho hB) ((A.tracePart hB).rho hB) :=
      trace_DstarD_general (E := A.tracePart hB) hB
    rw [h, rho_tracePart, h1]
    field_simp
    ring

/-! ### Corollaries 11.3 to 11.7, the linear algebra -/

omit [CharZero k] [FiniteDimensional k V] in
/-- Corollary 11.3, equation (41): for a projector `P` on `so(V, B)`, which is `Λ²V`, the image of
`P` is closed under the bracket if and only if `(I - P)[P X, P Y] = 0` for all `X` and `Y`. That a
projector of rank 52 with this property and an irreducible image constructs an Albert algebra is
`projector` in the library `F4Rigidity`, over an algebraically closed field. -/
theorem bracket_closed_iff (P : Module.End k A.so) (hP : P * P = P) :
    (∀ X ∈ LinearMap.range P, ∀ Y ∈ LinearMap.range P, ⁅X, Y⁆ ∈ LinearMap.range P) ↔
      ∀ X Y, (1 - P) ⁅P X, P Y⁆ = 0 := by
  have hm : ∀ Z, Z ∈ LinearMap.range P ↔ (1 - P) Z = 0 := by
    intro Z
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    constructor
    · rintro ⟨X, rfl⟩; exact (LinearMap.congr_fun hP X).symm
    · intro h; exact ⟨Z, h.symm⟩
  constructor
  · intro h X Y; exact (hm _).1 (h _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩)
  · rintro h _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩; exact (hm _).2 (h X Y)

include hB in
/-- Corollary 11.4, the dimension: for `dim V = 26` a subspace `W` of `so(V, B)` of dimension 273
has an orthogonal complement of dimension 52 for the form (20), whether or not the form is
nondegenerate on `W`. That a bracket closed and irreducible complement constructs an Albert algebra
is `embedded` in the library `F4Rigidity`, over an algebraically closed field. -/
theorem finrank_orthogonal_273 (hn : finrank k V = 26) (W : Submodule k A.so)
    (hW : finrank k W = 273) : finrank k (A.pair.orthogonal W) = 52 := by
  have h1 : finrank k A.so = 325 := by
    have h := finrank_so hB
    rw [hn] at h
    have h2 : (finrank k A.so : k) = ((325 : ℕ) : k) := by rw [h]; norm_num
    exact_mod_cast h2
  rw [LinearMap.BilinForm.finrank_orthogonal (pair_nondegenerate hB), h1, hW]

section TwoLevel

variable {W : Type*} [AddCommGroup W] [Module k W]

omit [CharZero k] in
/-- Corollary 11.5, the projector: if `(K - α)(K - β) = 0` and `α ≠ β` then
`P = (K - β)/(α - β)` is a projector, and its image is the `α`-eigenspace of `K`. That `K` then
constructs an Albert algebra is `two_level` in the library `F4Rigidity`, over an algebraically
closed field. -/
theorem two_level_projector (K : Module.End k W) {α β : k} (hαβ : α ≠ β)
    (hK : (K - α • (1 : Module.End k W)) * (K - β • (1 : Module.End k W)) = 0) :
    ((α - β)⁻¹ • (K - β • (1 : Module.End k W))) * ((α - β)⁻¹ • (K - β • (1 : Module.End k W))) =
      (α - β)⁻¹ • (K - β • (1 : Module.End k W)) ∧
    LinearMap.range ((α - β)⁻¹ • (K - β • (1 : Module.End k W))) = Module.End.eigenspace K α := by
  have h0 : α - β ≠ 0 := sub_ne_zero.2 hαβ
  set P := (α - β)⁻¹ • (K - β • (1 : Module.End k W)) with hP
  have h1 : ∀ x, K (K x) = (α + β) • K x - (α * β) • x := fun x => by
    have h := LinearMap.congr_fun hK x
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, LinearMap.zero_apply] at h
    linear_combination (norm := module) h
  have h2 : ∀ x, P x = (α - β)⁻¹ • (K x - β • x) := fun x => rfl
  have h3 : ∀ x, K x = α • x → P x = x := fun x hx => by
    rw [h2, hx, ← sub_smul, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h4 : ∀ x, K (P x) = α • P x := fun x => by
    rw [h2, map_smul, map_sub, map_smul, h1]
    module
  refine ⟨LinearMap.ext fun x => h3 _ (h4 x), le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩; exact Module.End.mem_eigenspace_iff.2 (h4 x)
  · intro x hx; exact ⟨x, h3 x (Module.End.mem_eigenspace_iff.1 hx)⟩

omit [CharZero k] in
/-- Corollary 11.6, the projector: if `R² = κ R` and `κ ≠ 0` then `P = κ⁻¹ R` is a projector with
the image of `R`. That `R` then constructs an Albert algebra is `curvature` in the library
`F4Rigidity`, over an algebraically closed field. For the curvature
`R_*` of an eiconal product it is `curvature_rank`. -/
theorem curvature_projector (R : Module.End k W) {κ : k} (hκ : κ ≠ 0) (hR : R * R = κ • R) :
    (κ⁻¹ • R) * (κ⁻¹ • R) = κ⁻¹ • R ∧
      LinearMap.range (κ⁻¹ • R) = LinearMap.range R := by
  refine ⟨?_, LinearMap.range_smul _ _ (inv_ne_zero hκ)⟩
  rw [smul_mul_smul_comm, hR, smul_smul, mul_assoc, inv_mul_cancel₀ hκ, _root_.mul_one]

end TwoLevel

/-- Corollary 11.7, the projector: let `⋆` be commutative with `B` associative. If
`D_c* D_c (D_c* D_c - λ) = 0` with `λ ≠ 0` and the kernel of `D_c* D_c` is not larger than
`ker D_c`, then `I - λ⁻¹ D_c* D_c` is the orthogonal projection onto `ker D_c`. The first condition
is how the paper's `Spec(D_c* D_c) = {0⁵², λ²⁷³}` is read, and with `dim ker D_c = 52` it gives the
second. That the defect alone constructs an Albert algebra is `defect_only` in the library
`F4Rigidity`, over an algebraically closed field. (`ker D_c` is a Lie subalgebra
by the definition of `kerDefect`.) -/
theorem defect_projector {l : k} (hl : l ≠ 0) (h : DstarD hB * DstarD hB = l • DstarD hB)
    (hd : finrank k (LinearMap.ker (DstarD hB)) = finrank k A.kerSo) :
    IsOrthProj A (1 - l⁻¹ • DstarD hB) A.kerSo := by
  have hle : A.kerSo ≤ LinearMap.ker (DstarD hB) := fun X hX => by
    change Dstar hB (A.DcSo X) = 0
    rw [LinearMap.mem_ker.1 hX, map_zero]
  have he : A.kerSo = LinearMap.ker (DstarD hB) := Submodule.eq_of_le_of_finrank_eq hle hd.symm
  have hz : ∀ X ∈ A.kerSo, DstarD hB X = 0 := fun X hX => hle hX
  refine ⟨fun X => ?_, fun X hX => ?_, fun X Y hY => ?_⟩
  · rw [he, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul]
    have h1 : DstarD hB (DstarD hB X) = l • DstarD hB X := LinearMap.congr_fun h X
    rw [h1, smul_smul, inv_mul_cancel₀ hl, one_smul, sub_self]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hz X hX, smul_zero,
      sub_zero]
  · have h1 : X - (1 - l⁻¹ • DstarD hB) X = l⁻¹ • DstarD hB X := by
      rw [LinearMap.sub_apply, Module.End.one_apply, sub_sub_cancel, LinearMap.smul_apply]
    have h2 : A.pair (DstarD hB X) Y = 0 := by
      rw [pair_DstarD, LinearMap.mem_ker.1 hY, map_zero]
    rw [h1, map_smul, LinearMap.smul_apply, h2, smul_zero]

omit [CharZero k] [FiniteDimensional k V] in
/-- `(V, B, t ⋆)`, with the cubic form `t C`. -/
def MetricAlgebra.scaleMul (A : MetricAlgebra k V) (t : k) : MetricAlgebra k V where
  B := A.B
  mul := t • A.mul
  symm := A.symm
  comm x y := by simp only [LinearMap.smul_apply, A.comm x y]
  assoc_form x y z := by simp only [LinearMap.smul_apply, map_smul, A.assoc_form]

/-- `D_c* D_c` for the cubic form `t C`, as an operator on `so(V, B)`. -/
noncomputable def MetricAlgebra.DstarDscaled (t : k) : Module.End k A.so :=
  DstarD (E := A.scaleMul t) hB

/-- Multiplying the product by `t` multiplies `D_c* D_c` by `t²`. -/
theorem DstarDscaled_eq (t : k) : DstarDscaled hB t = t ^ 2 • DstarD hB := by
  have h2 : ∀ Z : A.so, (A.scaleMul t).DcSo Z = t • A.DcSo Z := fun Z => by
    ext x y z
    change (A.scaleMul t).Dc (Z : Module.End k V) x y z = t * A.Dc (Z : Module.End k V) x y z
    rw [Dc_apply, Dc_apply]
    change A.B (t • A.mul _ _) _ + A.B (t • A.mul _ _) _ + A.B (t • A.mul _ _) _ =
      t * (A.B (A.mul _ _) _ + A.B (A.mul _ _) _ + A.B (A.mul _ _) _)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h1 : ∀ X Y : A.so, A.pair (DstarDscaled hB t X) Y = t ^ 2 * A.pair (DstarD hB X) Y := by
    intro X Y
    have h : A.pair (DstarDscaled hB t X) Y =
        triPair hB ((A.scaleMul t).DcSo X) ((A.scaleMul t).DcSo Y) :=
      pair_DstarD (E := A.scaleMul t) hB X Y
    rw [h, h2 X, h2 Y, map_smul, map_smul, LinearMap.smul_apply, pair_DstarD]
    simp only [smul_eq_mul]
    ring
  refine LinearMap.ext fun X => pair_ext hB fun Y => ?_
  rw [h1, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Corollary 11.7, the last sentence: let `dim V = 26` and let `C` be the cubic form of a
nondegenerate eiconal algebra. For `t C`, the cubic form of the product `t ⋆`, the operator
`D_c* D_c` is `18 t² (I - Π_{Der J})`. For `t = 1` this is Corollary 10.6. -/
theorem defect_scaled {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (t : k) : (∀ x, (E.scaleMul t).C x = t * E.C x) ∧
      DstarDscaled hB t = (18 * t ^ 2) • (1 - projDer E) := by
  refine ⟨fun x => ?_, ?_⟩
  · change 3⁻¹ * E.B (t • E.mul x x) x = t * (3⁻¹ * E.B (E.mul x x) x)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  · rw [DstarDscaled_eq, (universal_defect hB hn).2.1, smul_smul, mul_comm]

end EiconalAlgebra
