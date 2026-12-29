/-
"Beyond the Communication Map", Proposition 4.4 for the group of the paper, the identity component
`Aut(J)°` of the automorphism group of a Jordan algebra with positive definite trace form.

In an orthonormal basis of `J` for the trace form an automorphism is an orthogonal matrix, so
`Aut(J)` is a closed subgroup of `O(n)`, `n = dim J`, and both it and `Aut(J)°` are compact. For
`x, y ∈ J` the matrices `exp(s [L_x, L_y])` belong to `Aut(J)°`, because `[L_x, L_y]` is a
derivation. With this the hypotheses on the group in `haar_null` and `beta_law_jordan` are verified,
and the proposition holds for Haar measure on `Aut(J)°`.

The group is written with the automorphisms that preserve the trace. For a simple `J` these are all
automorphisms (`tr_aut_of_simple`).
-/
import CommunicationTransport.BetaGeneral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Group.Subgroup

namespace CommunicationTransport

open Finset Matrix MeasureTheory ProbabilityTheory Jordan

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {tr : J →ₗ[ℝ] ℝ} {b : Module.Basis κ ℝ J}

/-- `b` is orthonormal for the trace form. -/
def IsOrthonormalBasis (tr : J →ₗ[ℝ] ℝ) (b : Module.Basis κ ℝ J) : Prop :=
  ∀ i j, tr (b i * b j) = if i = j then 1 else 0

section Coordinates

variable [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]

omit [IsScalarTower ℝ J J] [Fintype κ] in
lemma IsOrthonormalBasis.repr [Finite κ] (hb : IsOrthonormalBasis tr b) (x : J) (i : κ) :
    b.repr x i = tr (b i * x) := by
  have := Fintype.ofFinite κ
  conv_rhs => rw [← b.sum_repr x, mul_sum, map_sum]
  simp [mul_smul_comm, hb i]

omit [IsScalarTower ℝ J J] in
lemma IsOrthonormalBasis.expand (hb : IsOrthonormalBasis tr b) (x : J) :
    x = ∑ i, tr (b i * x) • b i := by
  conv_lhs => rw [← b.sum_repr x]
  exact sum_congr rfl fun i _ => by rw [hb.repr]

/-- The trace of a product in coordinates. -/
lemma IsOrthonormalBasis.tr_mul_mul (hb : IsOrthonormalBasis tr b) (z x y : J) :
    tr (z * (x * y)) = ∑ i, ∑ j, tr (b i * x) * tr (b j * y) * tr (z * (b i * b j)) := by
  conv_lhs => rw [hb.expand x, hb.expand y]
  simp only [sum_mul, mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [Fintype κ] in
/-- The product rule for curves in `J`, tested against the trace form. -/
lemma IsOrthonormalBasis.hasDerivAt_mul [Finite κ] (hb : IsOrthonormalBasis tr b)
    {p q : ℝ → J} {p' q' : J}
    {s : ℝ} (hp : ∀ z, HasDerivAt (fun s => tr (z * p s)) (tr (z * p')) s)
    (hq : ∀ z, HasDerivAt (fun s => tr (z * q s)) (tr (z * q')) s) (z : J) :
    HasDerivAt (fun s => tr (z * (p s * q s))) (tr (z * (p' * q s + p s * q'))) s := by
  have := Fintype.ofFinite κ
  rw [funext fun s => hb.tr_mul_mul z (p s) (q s), mul_add, map_add, hb.tr_mul_mul z p',
    hb.tr_mul_mul z (p s), ← sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  rw [← add_mul]
  exact ((hp (b i)).mul (hq (b j))).mul_const _

omit [IsScalarTower ℝ J J] in
/-- The trace form in coordinates. -/
lemma IsOrthonormalBasis.tr_mul (hb : IsOrthonormalBasis tr b) (x y : J) :
    tr (x * y) = b.repr x ⬝ᵥ b.repr y := by
  conv_lhs => rw [hb.expand y, mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, hb.repr, hb.repr, mul_comm x, smul_eq_mul, mul_comm]

omit [IsScalarTower ℝ J J] in
/-- An endomorphism preserves the trace form exactly when its matrix is orthogonal. -/
lemma IsOrthonormalBasis.mem_orthogonalGroup_iff (hb : IsOrthonormalBasis tr b) (M : Matrix κ κ ℝ) :
    M ∈ orthogonalGroup κ ℝ ↔
      ∀ x y, tr (toLin b b M x * toLin b b M y) = tr (x * y) := by
  have h1 : ∀ x y, tr (toLin b b M x * toLin b b M y) =
      b.repr x ⬝ᵥ ((Mᵀ * M) *ᵥ b.repr y) := by
    intro x y
    rw [hb.tr_mul, repr_toLin, repr_toLin, ← mulVec_mulVec, dotProduct_mulVec _ Mᵀ,
      vecMul_transpose]
  constructor
  · intro hM x y
    rw [h1, mul_eq_one_comm.1 ((Matrix.mem_orthogonalGroup_iff _ _).1 hM), one_mulVec, ← hb.tr_mul]
  · intro h
    refine (Matrix.mem_orthogonalGroup_iff _ _).2 (mul_eq_one_comm.1 ?_)
    ext i j
    have h2 := h (b i) (b j)
    rw [h1, hb i j] at h2
    rw [b.repr_self, b.repr_self, Finsupp.single_eq_pi_single, Finsupp.single_eq_pi_single,
      single_one_dotProduct, mulVec_single_one] at h2
    rw [Matrix.one_apply]; exact h2

/-- An orthonormal basis for the trace form exists when the form is positive definite. -/
theorem exists_isOrthonormalBasis [FiniteDimensional ℝ J] (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ J)) ℝ J, IsOrthonormalBasis tr b := by
  let B : J →ₗ[ℝ] J →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => tr (x * y))
    (fun x x' y => by simp [add_mul]) (fun c x y => by simp [smul_mul_assoc])
    (fun x y y' => by simp [mul_add]) (fun c x y => by simp [mul_smul_comm])
  let core := coreOfForm B (fun x y => by simp [B, mul_comm]) hpos
  let : NormedAddCommGroup J := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ J := InnerProductSpace.ofCore core.toCore
  let e := stdOrthonormalBasis ℝ J
  refine ⟨e.toBasis, fun i j => ?_⟩
  have h : inner ℝ (e i) (e j) = tr (e i * e j) := rfl
  rw [e.coe_toBasis, ← h]
  exact orthonormal_iff_ite.1 e.orthonormal i j

end Coordinates

/-! ### The automorphism group -/

section Group

variable [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]

/-- `Aut(J)` as a group of orthogonal matrices: the matrices, in an orthonormal basis `b` of `J` for
the trace form, of the automorphisms that preserve the trace. In a simple `J` every automorphism
does, by `tr_aut_of_simple`. -/
def autGroup (tr : J →ₗ[ℝ] ℝ) (b : Module.Basis κ ℝ J) : Subgroup (orthogonalGroup κ ℝ) where
  carrier := {R | (∀ x y, toLin b b R.1 (x * y) = toLin b b R.1 x * toLin b b R.1 y) ∧
    ∀ x, tr (toLin b b R.1 x) = tr x}
  one_mem' := by
    refine ⟨fun x y => ?_, fun x => ?_⟩ <;> simp [toLin_one]
  mul_mem' := by
    rintro R S ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [Submonoid.coe_mul, toLin_mul_apply b b b, h3, h1]
    · simp only [Submonoid.coe_mul, toLin_mul_apply b b b, h2, h4]
  inv_mem' := by
    rintro R ⟨h1, h2⟩
    have e1 : ∀ x, toLin b b R.1 (toLin b b (R⁻¹).1 x) = x := by
      intro x
      rw [← toLin_mul_apply b b b, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
        toLin_one, LinearMap.id_apply]
    have e2 : ∀ x, toLin b b (R⁻¹).1 (toLin b b R.1 x) = x := by
      intro x
      rw [← toLin_mul_apply b b b, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
        toLin_one, LinearMap.id_apply]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · conv_lhs => rw [← e1 x, ← e1 y, ← h1, e2]
    · rw [← h2, e1]

/-- The action of `Aut(J)` on `J`. -/
noncomputable def autRep (tr : J →ₗ[ℝ] ℝ) (b : Module.Basis κ ℝ J) :
    autGroup tr b →* Module.End ℝ J where
  toFun R := toLin b b R.1.1
  map_one' := by simp [toLin_one]; rfl
  map_mul' R S := LinearMap.ext fun x => by
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, toLin_mul_apply b b b, Module.End.mul_apply]

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] in
lemma isAut_autRep (R : autGroup tr b) : IsAut (autRep tr b R) := by
  refine ⟨⟨?_, ?_⟩, R.2.1⟩
  · refine Function.LeftInverse.injective (g := autRep tr b R⁻¹) fun x => ?_
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · refine Function.RightInverse.surjective (g := autRep tr b R⁻¹) fun x => ?_
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

omit [IsScalarTower ℝ J J] in
/-- Every automorphism that preserves the trace is in the group. -/
theorem exists_autGroup (hb : IsOrthonormalBasis tr b) {T : Module.End ℝ J} (hT : IsAut T)
    (htr : ∀ x, tr (T x) = tr x) : ∃ R : autGroup tr b, autRep tr b R = T := by
  have h1 : toLin b b (LinearMap.toMatrix b b T) = T := toLin_toMatrix b b T
  refine ⟨⟨⟨LinearMap.toMatrix b b T, (hb.mem_orthogonalGroup_iff _).2 fun x y => ?_⟩, ?_, ?_⟩, h1⟩
  · rw [h1, ← hT.2, htr]
  · simp only [h1]; exact hT.2
  · simp only [h1]; exact htr

/-- In a simple algebra with a positive definite associative trace form every automorphism preserves
the trace. "Simple" says that there is no ideal besides `0` and `J`. -/
theorem tr_aut_of_simple [FiniteDimensional ℝ J]
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    {T : Module.End ℝ J} (hT : IsAut T) (x : J) : tr (T x) = tr x := by
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · rw [Subsingleton.elim (T x) x]
  let B : J →ₗ[ℝ] J →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => tr (x * y))
    (fun x x' y => by simp [add_mul]) (fun c x y => by simp [smul_mul_assoc])
    (fun x y y' => by simp [mul_add]) (fun c x y => by simp [mul_smul_comm])
  let core := coreOfForm B (fun x y => by simp [B, mul_comm]) hpos
  let : NormedAddCommGroup J := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ J := InnerProductSpace.ofCore core.toCore
  have hin : ∀ x y : J, inner ℝ x y = tr (x * y) := fun _ _ => rfl
  set A : Module.End ℝ J := LinearMap.adjoint T * T with hA
  have hAin : ∀ x y : J, tr (A x * y) = tr (T (x * y)) := by
    intro x y
    rw [← hin, hA, Module.End.mul_apply, LinearMap.adjoint_inner_left, hin, hT.2]
  have hsymm : A.IsSymmetric := by
    intro x y
    rw [hin, hAin, real_inner_comm, hin, hAin, mul_comm]
  have hmul : ∀ z x, A (z * x) = z * A x := by
    intro z x
    refine sub_eq_zero.1 (by_contra fun hne => ?_)
    have h1 := hpos _ hne
    have h2 : ∀ y, tr ((A (z * x) - z * A x) * y) = 0 := by
      intro y
      rw [sub_mul, map_sub, hAin, mul_comm z (A x), htr, hAin, hT.2, hT.2, hT.2, hT.2,
        mul_comm (T z) (T x), htr, sub_self]
    exact h1.ne' (h2 _)
  obtain ⟨μ, hμ⟩ : ∃ μ, Module.End.HasEigenvalue A μ := by
    have := hsymm.hasEigenvalue_iSup_of_finiteDimensional
    exact ⟨_, this⟩
  have htop : Module.End.eigenspace A μ = ⊤ := by
    refine (hsimple _ fun z y hy => ?_).resolve_left hμ
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [hmul, hy, mul_smul_comm]
  have hall : ∀ y, tr (T y) = μ * tr y := by
    intro y
    have h1 : A y = μ • y := Module.End.mem_eigenspace_iff.1 (htop ▸ Submodule.mem_top)
    have h2 := hAin y 1
    rw [mul_one, mul_one, h1, map_smul, smul_eq_mul] at h2
    exact h2.symm
  have h1 : tr (T 1) = tr 1 := by
    obtain ⟨y, hy⟩ := hT.1.2 1
    have : T 1 = 1 := by
      calc T 1 = T 1 * T y := by rw [hy, mul_one]
        _ = T y := by rw [← hT.2, one_mul]
        _ = 1 := hy
    rw [this]
  have h2 : 0 < tr (1 : J) := by
    have := hpos 1 one_ne_zero
    rwa [mul_one] at this
  have h3 : μ = 1 := by
    have h4 := hall 1
    rw [h1] at h4
    exact (mul_right_cancel₀ h2.ne' (by rw [← h4, one_mul]))
  rw [hall, h3, one_mul]

omit [IsScalarTower ℝ J J] in
/-- The coefficients of the action are continuous. -/
lemma continuous_autRep (x y : J) :
    Continuous fun R : orthogonalGroup κ ℝ => tr (x * toLin b b R.1 y) := by
  have h : ∀ R : orthogonalGroup κ ℝ, tr (x * toLin b b R.1 y) =
      ∑ i, (R.1 *ᵥ b.repr y) i * tr (x * b i) := by
    intro R
    rw [toLin_apply, mul_sum, map_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, map_smul, smul_eq_mul]
  simp_rw [h]
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
  exact (continuous_apply i).comp (continuous_subtype_val.matrix_mulVec continuous_const)

/-- `Aut(J)` is a closed subgroup of `O(n)`. -/
theorem isClosed_autGroup (hb : IsOrthonormalBasis tr b) (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) :
    IsClosed (autGroup tr b : Set (orthogonalGroup κ ℝ)) := by
  have h1 : (autGroup tr b : Set (orthogonalGroup κ ℝ)) =
      (⋂ x, ⋂ y, ⋂ z, {R | tr (z * toLin b b R.1 (x * y)) =
        tr (z * (toLin b b R.1 x * toLin b b R.1 y))}) ∩
      ⋂ x, {R | tr (1 * toLin b b R.1 x) = tr x} := by
    ext R
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, one_mul]
    refine and_congr ⟨fun h x y z => by rw [h], fun h x y => ?_⟩ Iff.rfl
    by_contra hne
    have h2 := hpos _ (sub_ne_zero.2 hne)
    rw [mul_sub, map_sub, h, sub_self] at h2
    exact lt_irrefl _ h2
  rw [h1]
  refine IsClosed.inter ?_ (isClosed_iInter fun x => isClosed_eq (continuous_autRep _ _)
    continuous_const)
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
    isClosed_eq (continuous_autRep _ _) ?_
  rw [funext fun R : orthogonalGroup κ ℝ => hb.tr_mul_mul z (toLin b b R.1 x) (toLin b b R.1 y)]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_autRep _ _).mul (continuous_autRep _ _)).mul continuous_const

/-- The identity component `Aut(J)°`. -/
abbrev AutComponent (tr : J →ₗ[ℝ] ℝ) (b : Module.Basis κ ℝ J) : Subgroup (autGroup tr b) :=
  Subgroup.connectedComponentOfOne (autGroup tr b)

/-- `Aut(J)°` is compact. -/
theorem compactSpace_autComponent (hb : IsOrthonormalBasis tr b)
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) : CompactSpace (AutComponent tr b) := by
  have : CompactSpace (autGroup tr b) :=
    isCompact_iff_compactSpace.1 (isClosed_autGroup hb hpos).isCompact
  have h : IsClosed (AutComponent tr b : Set (autGroup tr b)) := isClosed_connectedComponent
  exact isCompact_iff_compactSpace.1 h.isCompact

/-! ### The one-parameter groups of the inner derivations -/

section Inner

variable [IsCommJordan J] [FiniteDimensional ℝ J]

open scoped Matrix.Norms.L2Operator in
lemma continuous_exp_matrix (A : Matrix κ κ ℝ) :
    Continuous fun s : ℝ => NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const A s).continuousAt

open scoped Matrix.Norms.L2Operator in
omit [IsCommJordan J] [FiniteDimensional ℝ J] in
lemma hasDerivAt_exp_inner (x y z w : J) (s : ℝ) :
    HasDerivAt
      (fun s : ℝ => tr (z * toLin b b (NormedSpace.exp (s • LinearMap.toMatrix b b (δ x y))) w))
      (tr (z * δ x y (toLin b b (NormedSpace.exp (s • LinearMap.toMatrix b b (δ x y))) w))) s := by
  set A := LinearMap.toMatrix b b (δ x y) with hA
  let ℓ : Matrix κ κ ℝ →ₗ[ℝ] ℝ := tr ∘ₗ L z ∘ₗ LinearMap.applyₗ w ∘ₗ (toLin b b).toLinearMap
  have h1 := (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_exp_smul_const' A s)
  have h2 : tr (z * δ x y (toLin b b (NormedSpace.exp (s • A)) w)) =
      ℓ (A * NormedSpace.exp (s • A)) := by
    change _ = tr (z * toLin b b (A * NormedSpace.exp (s • A)) w)
    rw [toLin_mul_apply b b b, hA, toLin_toMatrix]
  rw [h2]
  exact h1

/-- `exp(s [L_x, L_y])` is an automorphism that preserves the trace, so its matrix is in the group:
`[L_x, L_y]` is a derivation. -/
theorem exp_mem_autGroup (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hb : IsOrthonormalBasis tr b) (x y : J) (s : ℝ) :
    ∃ R : autGroup tr b, R.1.1 = NormedSpace.exp (s • LinearMap.toMatrix b b (δ x y)) := by
  set E : ℝ → J → J := fun s => toLin b b (NormedSpace.exp (s • LinearMap.toMatrix b b (δ x y)))
    with hE
  have hd : ∀ z w s, HasDerivAt (fun s => tr (z * E s w)) (tr (z * δ x y (E s w))) s :=
    fun z w s => hasDerivAt_exp_inner x y z w s
  have h0 : ∀ v, E 0 v = v := by
    intro v; simp [hE, toLin_one]
  have hδ0 : ∀ z, tr (1 * δ x y z) = 0 := by
    intro z
    have h : δ x y (1 : J) = 0 := by rw [δ_apply, mul_one, mul_one, mul_comm, sub_self]
    rw [tr_δ htr, h, zero_mul, map_zero, neg_zero]
  have hconst : ∀ f : ℝ → ℝ, (∀ s, HasDerivAt f 0 s) → ∀ s, f s = f 0 := fun f hf s =>
    is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) s 0
  -- the trace, the form and the trilinear form are preserved
  have h1 : ∀ v s, tr (E s v) = tr v := by
    intro v s
    have h := hconst (fun s => tr (1 * E s v)) (fun s => by
      have := hd 1 v s; rwa [hδ0] at this) s
    simpa [h0] using h
  have h2 : ∀ u v s, HasDerivAt (fun s => tr (1 * (E s u * E s v))) 0 s := by
    intro u v s
    have := hb.hasDerivAt_mul (fun z => hd z u s) (fun z => hd z v s) 1
    rwa [← δ_mul, hδ0] at this
  have h3 : ∀ u v s, tr (E s u * E s v) = tr (u * v) := by
    intro u v s
    simpa [h0] using hconst _ (h2 u v) s
  have h4 : ∀ u v w s, tr (E s u * (E s v * E s w)) = tr (u * (v * w)) := by
    intro u v w s
    have hq : ∀ s z, HasDerivAt (fun s => tr (z * (E s v * E s w)))
        (tr (z * δ x y (E s v * E s w))) s := by
      intro s z
      have := hb.hasDerivAt_mul (fun z => hd z v s) (fun z => hd z w s) z
      rwa [← δ_mul] at this
    have h := hconst (fun s => tr (1 * (E s u * (E s v * E s w)))) (fun s => by
      have := hb.hasDerivAt_mul (fun z => hd z u s) (hq s) 1
      rwa [← δ_mul, hδ0] at this) s
    simpa [h0] using h
  have horth := (hb.mem_orthogonalGroup_iff
    (NormedSpace.exp (s • LinearMap.toMatrix b b (δ x y)))).2 fun u v => h3 u v s
  have hsurj : Function.Surjective (E s) := by
    have hinj : Function.Injective (toLin b b (NormedSpace.exp
        (s • LinearMap.toMatrix b b (δ x y)))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      by_contra hne
      have h5 := h3 v v s
      change tr (toLin b b _ v * toLin b b _ v) = _ at h5
      rw [hv, zero_mul, map_zero] at h5
      exact (hpos v hne).ne h5
    exact LinearMap.injective_iff_surjective.1 hinj
  refine ⟨⟨⟨_, horth⟩, fun v w => ?_, fun v => h1 v s⟩, rfl⟩
  change E s (v * w) = E s v * E s w
  by_contra hne
  have h5 := hpos _ (sub_ne_zero.2 hne)
  obtain ⟨u, hu⟩ := hsurj (E s (v * w) - E s v * E s w)
  rw [← hu] at h5
  nth_rewrite 2 [hu] at h5
  rw [mul_sub, map_sub, h3, h4, sub_self] at h5
  exact lt_irrefl _ h5

/-- `Aut(J)°` contains the one-parameter groups of the inner derivations. -/
theorem containsInner_autComponent (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hb : IsOrthonormalBasis tr b) :
    ContainsInner tr ((autRep tr b).comp (AutComponent tr b).subtype) := by
  intro x y
  choose R hR using exp_mem_autGroup htr hpos hb x y
  have hcont : Continuous R := by
    refine Continuous.subtype_mk (f := fun s => (R s).1) (Continuous.subtype_mk
      (f := fun s => (R s).1.1) ?_ _) _
    rw [funext hR]
    exact continuous_exp_matrix _
  have h1 : R 0 = 1 := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [hR, zero_smul, NormedSpace.exp_zero]; rfl
  have hmem : ∀ s, R s ∈ AutComponent tr b := by
    intro s
    exact (isPreconnected_range hcont).subset_connectedComponent ⟨0, h1⟩ ⟨s, rfl⟩
  refine ⟨fun s => ⟨R s, hmem s⟩, fun z w s => ?_⟩
  have h2 : ∀ s, ((autRep tr b).comp (AutComponent tr b).subtype) ⟨R s, hmem s⟩ =
      toLin b b (NormedSpace.exp (s • LinearMap.toMatrix b b (δ x y))) := by
    intro s; rw [← hR]; rfl
  simp_rw [h2]
  exact hasDerivAt_exp_inner x y z w s

/-! ### Proposition 4.4 for Haar measure on `Aut(J)°` -/

variable [MeasurableSpace (AutComponent tr b)] [BorelSpace (AutComponent tr b)]
  {μ : Measure (AutComponent tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The action of `k ∈ Aut(J)°` on `J`. -/
noncomputable abbrev act (k : AutComponent tr b) (x : J) : J := autRep tr b k.1 x

omit [IsCommJordan J] in
/-- Proposition 4.4 for `k` with the law of Haar measure on `Aut(J)°`, which is assumed to act
irreducibly on `J₀ = ker tr`: the mean `1/r` and the two forms of the variance, with `r = tr e`. -/
theorem haar_null_aut (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hb : IsOrthonormalBasis tr b)
    (hirr : ∀ W ≤ LinearMap.ker tr, (∀ k : AutComponent tr b, ∀ w ∈ W, act k w ∈ W) →
      W = ⊥ ∨ W = LinearMap.ker tr)
    (hdim : Module.finrank ℝ (LinearMap.ker tr) ≠ 1) {q K : J} (hq : tr q ≠ 0) (hK : tr K ≠ 0) :
    ∫ k, tr (q * act k K) / (tr q * tr K) ∂μ = 1 / tr 1 ∧
    Var[fun k => tr (q * act k K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (centered tr q * centered tr q) / tr q ^ 2) *
        (tr (centered tr K * centered tr K) / tr K ^ 2) ∧
    Var[fun k => tr (q * act k K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (q * q) / tr q ^ 2 - 1 / tr 1) * (tr (K * K) / tr K ^ 2 - 1 / tr 1) := by
  have := compactSpace_autComponent hb hpos
  exact haar_null tr hpos ((autRep tr b).comp (AutComponent tr b).subtype)
    (fun k => isAut_autRep k.1) (fun k x => k.1.2.2 x)
    (fun x y => (continuous_autRep x y).comp (continuous_subtype_val.comp continuous_subtype_val))
    hirr hdim hq hK

/-- Proposition 4.4, the Beta law, for `k` with the law of Haar measure on `Aut(J)°`. The primitive
idempotent `c_i` belongs to a Jordan frame of `r ≥ 2` elements, and the Peirce spaces `J_ij`,
`j ≠ i`, have the common dimension `a > 0`. -/
theorem beta_law_aut (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hb : IsOrthonormalBasis tr b) {ι : Type*} [Fintype ι]
    {c : ι → J} (hF : JordanFrame tr c) {a : ℕ} (ha0 : 0 < a) (hr : 2 ≤ Fintype.card ι) {i : ι}
    (ha : ∀ j, j ≠ i → Module.finrank ℝ (peirceSpace (c i) (c j)) = a) {c' : J}
    (hc' : c' * c' = c') (htc' : tr c' = 1) :
    μ.map (fun k => tr (c i * act k c')) =
      betaMeasure ((a : ℝ) / 2) (a * ((Fintype.card ι : ℝ) - 1) / 2) := by
  have := compactSpace_autComponent hb hpos
  exact beta_law_jordan (ρ := (autRep tr b).comp (AutComponent tr b).subtype) htr hpos hF ha0 hr ha
    hc' htc' (fun k => isAut_autRep k.1) (fun k x => k.1.2.2 x)
    (fun x y => (continuous_autRep x y).comp (continuous_subtype_val.comp continuous_subtype_val))
    (containsInner_autComponent htr hpos hb)

end Inner

end Group

end CommunicationTransport
