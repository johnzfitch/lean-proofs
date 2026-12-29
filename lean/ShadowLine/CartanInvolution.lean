/-
"The Shadow Line", Definition 6.1 and Proposition 6.1, octonionic case: the Cartan involution of
the Lie algebra of the group of the linear maps of `J₃(𝕆)` that preserve the cubic norm.

`redStr` is this Lie algebra (`TripleCoincidence.exp_mem_Str_iff`). Its elements are `L_u + D` with
a traceless `u` and a derivation `D`. The involution `theta` is `A ↦ -Aᵀ` for the trace form of
`J`, so `L_u + D ↦ -L_u + D`. It is a Cartan involution: the Killing form satisfies `κ(A, θA) < 0`
for `A ≠ 0` (`killing_theta_neg`). The `+1` eigenspace is `Der(J)`, the compact Lie algebra of type
`F₄`, and the `-1` eigenspace is isomorphic to the space `J₀` of the traceless elements
(`cartan_decomposition`), a maximal compact subalgebra (`derivations_maximal`).

The paper quotes the decomposition from Helgason. Here the Killing form is estimated with the inner
product `tr (A Bᵀ)`, for which `ad (Aᵀ)` is the adjoint of `ad A`.
-/
import Mathlib.Algebra.Lie.Killing
import TripleCoincidence.SymmetricSpace

namespace ShadowLine

open AlbertPairChannels AlbertPairChannels.J TripleCoincidence
open RotationSeparation (Oct inn)
open Module (finrank)
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The involution -/

lemma zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℝ M] {v : M} (h : v = -v) : v = 0 := by
  have h1 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel v
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

lemma neg_adjoint_eq (u : V) {D : Module.End ℝ J} (hD : D ∈ DerJ) :
    -LinearMap.adjoint (L (u : J) + D) = L ((-u : V) : J) + D := by
  rw [map_add, L_adjoint, DerJ.adjoint hD, Submodule.coe_neg, map_neg]; abel

lemma neg_adjoint_mem {A : Module.End ℝ J} (hA : A ∈ redStr) : -LinearMap.adjoint A ∈ redStr := by
  obtain ⟨u, D, hD, rfl⟩ := hA
  rw [neg_adjoint_eq u hD]; exact ⟨-u, D, hD, rfl⟩

lemma adjoint_mul (A B : Module.End ℝ J) :
    LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A :=
  LinearMap.adjoint_comp A B

/-- **Definition 6.1**, `𝕂 = 𝕆`: the Cartan involution `σ_𝕆`, `A ↦ -Aᵀ`, an automorphism of the Lie
algebra. -/
noncomputable def theta : redStr →ₗ⁅ℝ⁆ redStr where
  toFun A := ⟨-LinearMap.adjoint A.1, neg_adjoint_mem A.2⟩
  map_add' A B := Subtype.ext (by
    change -LinearMap.adjoint (A.1 + B.1) = -LinearMap.adjoint A.1 + -LinearMap.adjoint B.1
    rw [map_add, neg_add])
  map_smul' r A := Subtype.ext (by
    change -LinearMap.adjoint (r • A.1) = r • -LinearMap.adjoint A.1
    rw [map_smulₛₗ, smul_neg]; rfl)
  map_lie' {A B} := Subtype.ext (by
    change -LinearMap.adjoint (A.1 * B.1 - B.1 * A.1) =
      -LinearMap.adjoint A.1 * -LinearMap.adjoint B.1 -
        -LinearMap.adjoint B.1 * -LinearMap.adjoint A.1
    rw [map_sub, adjoint_mul, adjoint_mul, neg_mul_neg, neg_mul_neg, neg_sub])

lemma coe_theta (A : redStr) : (theta A).1 = -LinearMap.adjoint A.1 := rfl

/-- The square of `σ_𝕆` is the identity. -/
theorem theta_theta (A : redStr) : theta (theta A) = A := Subtype.ext (by
  rw [coe_theta, coe_theta, map_neg, neg_neg, LinearMap.adjoint_adjoint])

/-- The element `L_u` of the Lie algebra. -/
noncomputable def mulEl : V →ₗ[ℝ] redStr where
  toFun u := ⟨L (u : J), u, 0, DerJ.zero_mem, (add_zero _).symm⟩
  map_add' u v := Subtype.ext (map_add L (u : J) v)
  map_smul' r u := Subtype.ext (map_smul L r (u : J))

lemma coe_mulEl (u : V) : (mulEl u).1 = L (u : J) := rfl

lemma mulEl_injective : Function.Injective mulEl := fun u v h => Subtype.ext (by
  have h1 := congrArg (fun A : redStr => A.1 1) h
  simpa [coe_mulEl] using h1)

lemma theta_mulEl (u : V) : theta (mulEl u) = -mulEl u := Subtype.ext (by
  rw [coe_theta, coe_mulEl, L_adjoint]; rfl)

/-- The `+1` eigenspace of `σ_𝕆` consists of the derivations. -/
theorem theta_eq_self {A : redStr} : theta A = A ↔ A.1 ∈ DerJ := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    obtain ⟨_, u, D, hD, rfl⟩ := A
    rw [coe_theta, neg_adjoint_eq u hD, add_left_inj, Submodule.coe_neg] at h1
    have h2 := congrArg (fun T : Module.End ℝ J => T 1) h1
    simp only [L_apply, mul_one] at h2
    have h3 : (u : J) = 0 := zero_of_eq_neg h2.symm
    change L (u : J) + D ∈ DerJ
    rw [h3, map_zero, zero_add]; exact hD
  · intro h
    exact Subtype.ext (by rw [coe_theta, DerJ.adjoint h, neg_neg])

/-- The `-1` eigenspace of `σ_𝕆` consists of the multiplications by traceless elements. -/
theorem theta_eq_neg {A : redStr} : theta A = -A ↔ ∃ u : V, A = mulEl u := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    obtain ⟨_, u, D, hD, rfl⟩ := A
    refine ⟨u, Subtype.ext ?_⟩
    change -LinearMap.adjoint (L (u : J) + D) = -(L (u : J) + D) at h1
    rw [neg_adjoint_eq u hD, Submodule.coe_neg, map_neg, neg_add, add_right_inj] at h1
    change L (u : J) + D = L (u : J)
    rw [zero_of_eq_neg h1, add_zero]
  · rintro ⟨u, rfl⟩
    exact theta_mulEl u

/-- **Proposition 6.1**, the Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭`: `𝔤` has dimension 78, `𝔨 = Der(J)` is
the `+1` eigenspace and has dimension 52, `𝔭 = {L_u}` is the `-1` eigenspace and has dimension 26.
Each `A` in `𝔤` is `D + L_u` in exactly one way. -/
theorem cartan_decomposition : finrank ℝ redStr = 78 ∧
    finrank ℝ (LinearMap.eqLocus (theta : redStr →ₗ[ℝ] redStr) LinearMap.id) = 52 ∧
    finrank ℝ (LinearMap.eqLocus (theta : redStr →ₗ[ℝ] redStr) (-LinearMap.id)) = 26 ∧
    ∀ A : redStr, ∃! p : redStr × V, theta p.1 = p.1 ∧ A = p.1 + mulEl p.2 := by
  refine ⟨finrank_redStr, ?_, ?_, fun A => ?_⟩
  · have e : LinearMap.eqLocus (theta : redStr →ₗ[ℝ] redStr) LinearMap.id ≃ₗ[ℝ] DerJ :=
      { toFun := fun A => ⟨A.1.1, theta_eq_self.1 A.2⟩
        map_add' := fun A B => rfl
        map_smul' := fun r A => rfl
        invFun := fun D => ⟨⟨D.1, 0, D.1, D.2, by simp⟩, theta_eq_self.2 D.2⟩
        left_inv := fun A => rfl
        right_inv := fun D => rfl }
    rw [e.finrank_eq, finrank_DerJ]
  · have h1 : LinearMap.eqLocus (theta : redStr →ₗ[ℝ] redStr) (-LinearMap.id) =
        LinearMap.range mulEl := by
      ext A
      rw [LinearMap.mem_eqLocus, LinearMap.mem_range]
      exact theta_eq_neg.trans ⟨fun ⟨u, h⟩ => ⟨u, h.symm⟩, fun ⟨u, h⟩ => ⟨u, h.symm⟩⟩
    rw [h1, LinearMap.finrank_range_of_inj mulEl_injective, finrank_V]
  · obtain ⟨_, u, D, hD, rfl⟩ := A
    refine ⟨(⟨D, 0, D, hD, by simp⟩, u), ⟨theta_eq_self.2 hD, Subtype.ext (add_comm _ _)⟩, ?_⟩
    rintro ⟨B, v⟩ ⟨hB, h⟩
    have h1 : L (u : J) + D = B.1 + L (v : J) := congrArg Subtype.val h
    have h2 := congrArg (fun T : Module.End ℝ J => T 1) h1
    have h3 := DerJ.map_one (theta_eq_self.1 hB)
    simp only [LinearMap.add_apply, L_apply, mul_one, DerJ.map_one hD, h3, add_zero,
      zero_add] at h2
    have h4 : v = u := Subtype.ext h2.symm
    subst h4
    rw [add_comm] at h1
    exact Prod.ext (Subtype.ext (add_right_cancel h1).symm) rfl

/-- **Proposition 6.1**: `𝔭 ≅ J₀` as a module of `𝔨 = Der(J)`, `[D, L_u] = L_{Du}`, and
`[𝔭, 𝔭] ⊆ 𝔨`. -/
theorem lie_rules : (∀ (D : redStr) (hD : D.1 ∈ DerJ) (u : V),
      ⁅D, mulEl u⁆ = mulEl ⟨D.1 u, DerJ.apply_mem_V hD _⟩) ∧
    ∀ u v : V, ⁅mulEl u, mulEl v⁆.1 ∈ DerJ :=
  ⟨fun _ hD u => Subtype.ext (DerJ.lie_L hD (u : J)), fun u v => br_mem_DerJ (u : J) v⟩

/-! ### The Killing form -/

/-- If `T` is the negative of the adjoint of `S ≠ 0` for a positive definite form, then
`tr (S T) < 0`. -/
lemma trace_neg_of_adjoint {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    {S T : W →ₗ[ℝ] W} (h : ∀ x y, B (S x) y = -B x (T y)) (hS : S ≠ 0) :
    LinearMap.trace ℝ W (S ∘ₗ T) < 0 := by
  have h0 : ∀ x, 0 ≤ B x x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hp x hx).le
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hs y x
      re_inner_nonneg := h0
      add_left := fun x y z => by rw [map_add]; rfl
      smul_left := fun x y r => by change B (r • x) y = _; rw [map_smul]; rfl
      definite := fun x hx => by
        by_contra h1
        exact (hp x h1).ne' hx }
  let _ : NormedAddCommGroup W := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  have hin : ∀ x y : W, ⟪x, y⟫ = B x y := fun _ _ => rfl
  set b := stdOrthonormalBasis ℝ W
  have h1 : LinearMap.trace ℝ W (S ∘ₗ T) = -∑ i, B (T (b i)) (T (b i)) := by
    rw [LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hin, hs, LinearMap.comp_apply, h]
  rw [h1, neg_lt_zero]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h0 _) fun h2 => hS ?_
  have hT : T = 0 := b.toBasis.ext fun i => by
    by_contra h3
    rw [OrthonormalBasis.coe_toBasis] at h3
    exact (hp _ h3).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 _).1 h2.symm i
      (Finset.mem_univ i))
  refine LinearMap.ext fun x => ?_
  by_contra h3
  have h4 := h x (S x)
  rw [hT, LinearMap.zero_apply, map_zero, neg_zero] at h4
  exact (hp _ h3).ne' h4

/-- The commutator `[L_d, L_y]` for a diagonal `d` sees the entry of `y` opposite to `k` with the
factor `d_{k+2} - d_{k+1}`. -/
lemma en_br_diag (d : Fin 3 → ℝ) (y : J) (k : Fin 3) :
    (br (diag d) y (E (k + 1))).en k = ((d (k + 2) - d (k + 1)) / 4) • y.en k := by
  have h1 : (y * E (k + 1)).en k = (1 / 2 : ℝ) • y.en k := by
    rw [mul_comm, E, en_diag_mul]; fin_cases k <;> simp
  have h2 : diag d * E (k + 1) = d (k + 1) • E (k + 1) := by
    rw [E, diag_mul_diag, diag_smul]; congr 1
    funext i; by_cases hi : i = k + 1 <;> simp [hi]
  rw [br_apply, h2, mul_smul_comm, J.en_sub, J.en_smul, en_diag_mul, h1, smul_smul, smul_smul,
    ← sub_smul]
  congr 1; ring

/-- An element of `𝔤` that commutes with all of `𝔤` is zero. -/
lemma center_trivial {A : redStr} (h : ∀ B : redStr, ⁅A, B⁆ = 0) : A = 0 := by
  obtain ⟨_, u, D, hD, rfl⟩ := A
  have h1 : ∀ v : V, (L (u : J) + D) * L (v : J) - L (v : J) * (L (u : J) + D) = 0 := fun v =>
    congrArg Subtype.val (h (mulEl v))
  have hD0 : D = 0 := by
    refine LinearMap.ext fun x => ?_
    have h2 := congrArg (fun T : Module.End ℝ J => T 1) (h1 (pi0 x))
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, L_apply, mul_one,
      DerJ.map_one hD, add_zero, LinearMap.zero_apply] at h2
    rw [mul_comm (u : J), add_sub_cancel_left, coe_pi0, map_sub, map_smul, DerJ.map_one hD,
      smul_zero, sub_zero] at h2
    exact h2
  subst hD0
  have hu : ∀ v : V, br (u : J) v = 0 := fun v => by
    simpa [br_eq, Module.End.mul_eq_comp] using h1 v
  obtain ⟨g, d, hd⟩ := exists_diag (u : J)
  have h3 : ∀ y : J, br (diag d) y = 0 := fun y => by
    refine LinearMap.ext fun z => ?_
    have h4 := congrArg (fun T : Module.End ℝ J => g (T (g⁻¹ z))) (hu (pi0 (g⁻¹ y)))
    simp only [br_apply, coe_pi0, LinearMap.zero_apply, F4.map_zero, F4.map_sub, F4.map_mul,
      F4.apply_inv, hd, F4.map_smul, sub_mul, mul_sub, smul_mul_assoc, one_mul,
      mul_smul_comm] at h4
    rw [br_apply, LinearMap.zero_apply, ← h4]; abel
  have : Nontrivial Oct := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_Oct]; norm_num)
  obtain ⟨a, ha⟩ := exists_ne (0 : Oct)
  have h5 : ∀ k, d (k + 2) = d (k + 1) := fun k => by
    have h6 := en_br_diag d (cell k a) k
    rw [h3, en_cell_self] at h6
    have h7 := (smul_eq_zero.1 h6.symm).resolve_right ha
    linarith
  have h8 : tr (diag d) = 0 := by rw [← hd, F4.tr_map, tr_coe]
  rw [tr_diag, Fin.sum_univ_three] at h8
  have e0 := h5 0
  have e1 := h5 1
  change d 2 = d 1 at e0
  change d 0 = d 2 at e1
  have h9 : d = 0 := by
    have h10 : ∀ i, d i = 0 := Fin.forall_fin_succ.2 ⟨by linarith, Fin.forall_fin_two.2
      ⟨by change d 1 = 0; linarith, by change d 2 = 0; linarith⟩⟩
    exact funext h10
  have h10 : (u : J) = 0 := F4.injective g (by
    rw [hd, h9, F4.map_zero]; exact J.ext (fun k => by simp) fun k => by simp)
  exact Subtype.ext (by change L (u : J) + 0 = 0; rw [h10, map_zero, add_zero])

/-- The inner product `tr (A Bᵀ)` on `𝔤`. -/
noncomputable def trForm : redStr →ₗ[ℝ] redStr →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B => LinearMap.trace ℝ J (A.1 * LinearMap.adjoint B.1))
    (fun A A' B => by
      change LinearMap.trace ℝ J ((A.1 + A'.1) * _) = _
      rw [add_mul, map_add])
    (fun r A B => by
      change LinearMap.trace ℝ J ((r • A.1) * _) = _
      rw [smul_mul_assoc, map_smul])
    (fun A B B' => by
      change LinearMap.trace ℝ J (A.1 * LinearMap.adjoint (B.1 + B'.1)) = _
      rw [map_add, mul_add, map_add])
    fun r A B => by
      change LinearMap.trace ℝ J (A.1 * LinearMap.adjoint (r • B.1)) = _
      rw [map_smulₛₗ, mul_smul_comm, map_smul]; rfl

lemma trForm_apply (A B : redStr) :
    trForm A B = LinearMap.trace ℝ J (A.1 * LinearMap.adjoint B.1) := rfl

lemma trForm_eq (A B : redStr) :
    trForm A B = ∑ i, ⟪A.1 (stdOrthonormalBasis ℝ J i), B.1 (stdOrthonormalBasis ℝ J i)⟫ := by
  rw [trForm_apply, LinearMap.trace_mul_comm,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ J)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.End.mul_apply, LinearMap.adjoint_inner_right, real_inner_comm]

lemma trForm_pos {A : redStr} (hA : A ≠ 0) : 0 < trForm A A := by
  rw [trForm_eq]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => real_inner_self_nonneg) fun h => hA ?_
  refine Subtype.ext ((stdOrthonormalBasis ℝ J).toBasis.ext fun i => ?_)
  rw [OrthonormalBasis.coe_toBasis]
  exact inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    real_inner_self_nonneg).1 h.symm i (Finset.mem_univ i))

/-- **Proposition 6.1**: `σ_𝕆` is a Cartan involution. The form `-κ(A, σB)` of the Killing form `κ`
is positive definite. -/
theorem killing_theta_neg {A : redStr} (hA : A ≠ 0) : killingForm ℝ redStr A (theta A) < 0 := by
  rw [LieModule.traceForm_apply_apply]
  refine trace_neg_of_adjoint trForm (fun A B => ?_) (fun A => trForm_pos) (fun X Y => ?_) ?_
  · rw [trForm_eq, trForm_eq]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  · change LinearMap.trace ℝ J ((A.1 * X.1 - X.1 * A.1) * LinearMap.adjoint Y.1) =
      -LinearMap.trace ℝ J (X.1 * LinearMap.adjoint
        (-LinearMap.adjoint A.1 * Y.1 - Y.1 * -LinearMap.adjoint A.1))
    rw [map_sub, adjoint_mul, adjoint_mul, map_neg, LinearMap.adjoint_adjoint, sub_mul, map_sub,
      mul_sub, map_sub, mul_neg, mul_neg, neg_mul, mul_neg, map_neg, map_neg,
      ← mul_assoc X.1, ← mul_assoc X.1, LinearMap.trace_mul_comm ℝ (X.1 * LinearMap.adjoint Y.1),
      mul_assoc A.1]
    ring
  · intro h
    exact hA (center_trivial fun B => congrArg (fun T : Module.End ℝ redStr => T B) h)

/-- The Killing form of `𝔤` is negative definite on `𝔨` and positive definite on `𝔭`. -/
theorem killing_signs : (∀ D : redStr, D.1 ∈ DerJ → D ≠ 0 → killingForm ℝ redStr D D < 0) ∧
    ∀ u : V, u ≠ 0 → 0 < killingForm ℝ redStr (mulEl u) (mulEl u) := by
  constructor
  · intro D hD h0
    have h := killing_theta_neg h0
    rwa [theta_eq_self.2 hD] at h
  · intro u hu
    have h := killing_theta_neg (A := mulEl u) fun h => hu (mulEl_injective (h.trans
      (map_zero mulEl).symm))
    rw [theta_mulEl, map_neg] at h
    linarith

/-- The Killing form of `𝔤` is nondegenerate, so `𝔤` is semisimple. -/
instance : LieAlgebra.IsKilling ℝ redStr where
  killingCompl_top_eq_bot := by
    refine (LieSubmodule.eq_bot_iff _).2 fun A hA => ?_
    by_contra h
    have h1 := (LieIdeal.mem_killingCompl ℝ redStr ⊤).1 hA (theta A) (LieSubmodule.mem_top _)
    rw [LieModule.traceForm_comm] at h1
    exact (killing_theta_neg h).ne h1

/-- **Definition 6.1**, **Proposition 6.1**: `𝔨 = Der(J)` is a maximal compact subalgebra: a
subalgebra that contains `𝔨` and on which the Killing form is negative definite is `𝔨`. -/
theorem derivations_maximal (H : LieSubalgebra ℝ redStr) (h1 : ∀ D : redStr, D.1 ∈ DerJ → D ∈ H)
    (h2 : ∀ A ∈ H, A ≠ 0 → killingForm ℝ redStr A A < 0) (A : redStr) :
    A ∈ H ↔ A.1 ∈ DerJ := by
  refine ⟨fun hA => ?_, h1 A⟩
  obtain ⟨⟨D, u⟩, ⟨hD, rfl⟩, -⟩ := cartan_decomposition.2.2.2 A
  have h3 : mulEl u ∈ H := by
    have := H.sub_mem hA (h1 D (theta_eq_self.1 hD))
    rwa [add_sub_cancel_left] at this
  have h4 : u = 0 := by
    by_contra h0
    have h5 : mulEl u ≠ 0 := fun h => h0 (mulEl_injective (h.trans (map_zero mulEl).symm))
    exact lt_asymm (h2 _ h3 h5) (killing_signs.2 u h0)
  rw [h4, map_zero, add_zero]; exact theta_eq_self.1 hD

end ShadowLine
