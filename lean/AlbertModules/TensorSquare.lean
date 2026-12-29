/-
"Eiconal Algebras in Dimension Twenty-Six", equation (23): the five summands of `V ⊗ V` on the
Albert branch and their dimensions.

`eᵢ`, `eⁱ` are dual bases of `V`. The summands are

* `line1`, the multiples of `∑ eᵢ ⊗ eⁱ`,
* `part26`, the tensors `∑ eᵢ ⊗ (eⁱ ⋆ x)` for `x` in `V`,
* `part52`, the tensors `∑ eᵢ ⊗ D eⁱ` for `D` in `ker D_c = Der(J)`,
* `part273`, the antisymmetric tensors that are taken to zero by `x ⊗ y ↦ δ(x, y)`,
* `part324`, the symmetric tensors that are taken to zero by `x ⊗ y ↦ B(x, y)` and
  `x ⊗ y ↦ x ⋆ y`.

The isomorphism `V ⊗ V ≃ End V` of `EiconalAlgebra/SecondTensors.lean` takes the first three to
the multiples of `1`, to the multiplications `L_x` and to `ker D_c`. The Casimir operator is
`12`, `18`, `24`, `26` on the last four. The decompositions follow from `ρ = 0`, `M = (n + 2)/12`
and from `R_* R_* = (3/2) R_*` with the image `ker D_c`.
-/
import AlbertModules.AlbertCasimir
import EiconalAlgebra.SpinModules

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra EiconalAlgebra.TwoTensor
open Module (Basis finrank End)
open scoped TensorProduct
open TensorProduct (comm)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Direct sums and dimensions -/

/-- Subspaces that span a space and whose dimensions add up to its dimension are independent. -/
lemma iSupIndep_of_finrank {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype ι] {S : ι → Submodule k W}
    (h : ∑ i, finrank k (S i) ≤ finrank k ↥(⨆ i, S i)) : iSupIndep S := by
  classical
  have : Module.Finite k (Π₀ i, S i) :=
    Module.Finite.equiv (DFinsupp.linearEquivFunOnFintype (R := k) (M := fun i => S i)).symm
  refine iSupIndep_of_dfinsupp_lsum_injective S ?_
  let f : (Π₀ i, S i) →ₗ[k] W := DFinsupp.lsum ℕ fun i => (S i).subtype
  have h1 : LinearMap.range f = ⨆ i, S i := (Submodule.iSup_eq_range_dfinsupp_lsum S).symm
  have h2 : finrank k (Π₀ i, S i) = ∑ i, finrank k (S i) := by
    exact Module.finrank_directSum k fun i => S i
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  rw [h1, h2] at h3
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega) : LinearMap.ker f = ⊥)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-! ### The tensors `∑ eᵢ ⊗ T eⁱ` -/

/-- The tensor `∑ eᵢ ⊗ T eⁱ` of an operator `T`. -/
noncomputable def opTensor : End k V →ₗ[k] V ⊗[k] V :=
  ∑ i, (TensorProduct.mk k V V (Module.finBasis k V i)) ∘ₗ
    (LinearMap.applyₗ (E.B.dualBasis hB (Module.finBasis k V) i))

lemma opTensor_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι k V) (T : End k V) :
    opTensor hB T = ∑ i, e i ⊗ₜ T (E.B.dualBasis hB e i) := by
  rw [opTensor, LinearMap.sum_apply]
  exact sum_indep hB (Module.finBasis k V) e ((TensorProduct.mk k V V).compl₂ T)

lemma tensorEnd_opTensor (T : End k V) : tensorEnd hB (opTensor hB T) = T :=
  LinearMap.ext fun z => by
    rw [opTensor_eq hB (Module.finBasis k V), map_sum, LinearMap.sum_apply]
    simp only [tensorEnd_tmul]
    exact sum_left hB _ T z

lemma opTensor_tensorEnd (t : V ⊗[k] V) : opTensor hB (tensorEnd hB t) = t :=
  (tensorEnd hB).injective (tensorEnd_opTensor hB _)

lemma opTensor_injective : Function.Injective (opTensor hB) := fun T T' h => by
  rw [← tensorEnd_opTensor hB T, h, tensorEnd_opTensor]

/-- An operator `X` of `so(V, B)` acts on `∑ eᵢ ⊗ T eⁱ` by the commutator. -/
lemma act_opTensor {X : End k V} (hX : X ∈ E.so) (T : End k V) :
    act X (opTensor hB T) = opTensor hB (X * T - T * X) := by
  rw [← opTensor_tensorEnd hB (act X (opTensor hB T)), tensorEnd_act hB hX, tensorEnd_opTensor]
  rfl

/-- Exchanging the factors takes `T` to its adjoint. -/
lemma comm_opTensor {T T' : End k V} (h : ∀ x y, E.B (T x) y = E.B x (T' y)) :
    comm k V V (opTensor hB T) = opTensor hB T' := by
  let e := Module.finBasis k V
  rw [opTensor_eq hB e, opTensor_eq hB e, map_sum]
  simp only [TensorProduct.comm_tmul]
  have h1 := sum_adj hB e h (TensorProduct.mk k V V)
  have h2 := sum_swap hB e ((TensorProduct.mk k V V) ∘ₗ T)
  exact h2.symm.trans h1

/-- `x ⊗ y ↦ B(x, y)` on `∑ eᵢ ⊗ T eⁱ` is the trace of the adjoint. -/
lemma con_opTensor (T : End k V) : con E.toMetricAlgebra (opTensor hB T) =
    LinearMap.trace k V T := by
  let e := Module.finBasis k V
  rw [opTensor_eq hB e, map_sum, trace_eq_sum hB e]
  have h1 := sum_swap hB e (E.B.compl₂ T)
  refine h1.trans (Finset.sum_congr rfl fun i _ => E.symm _ _)

/-- `x ⊗ y ↦ x ⋆ y` on `∑ eᵢ ⊗ T eⁱ`. -/
lemma mul_opTensor {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι k V) (T : End k V) :
    TensorProduct.lift E.mul (opTensor hB T) = ∑ i, E.mul (T (e i)) (E.B.dualBasis hB e i) := by
  rw [opTensor_eq hB e, map_sum]
  have h1 := sum_swap hB e (E.mul.compl₂ T)
  refine h1.trans (Finset.sum_congr rfl fun i _ => E.comm _ _)

include hB in
omit [FiniteDimensional k V] in
/-- An operator that preserves `⋆` commutes with `x ⊗ y ↦ x ⋆ y`. -/
lemma mul_act {X : End k V} (hX : X ∈ E.kerDefect) (t : V ⊗[k] V) :
    TensorProduct.lift E.mul (act X t) = X (TensorProduct.lift E.mul t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [act_tmul, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    exact (mul_of_mem hB hX x y).symm
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

variable [CharZero k]

include hB in
omit [FiniteDimensional k V] [CharZero k] in
lemma lift_delta_act {X : End k V} (hX : X ∈ E.kerDefect) (t : V ⊗[k] V) :
    TensorProduct.lift (deltaL E) (act X t) = X * TensorProduct.lift (deltaL E) t -
      TensorProduct.lift (deltaL E) t * X := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [act_tmul, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    exact (mul_delta hB hX x y).symm
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, mul_add, add_mul]; abel

/-- `∑ δ(x, y) = -2 R_* T` for `t = ∑ x ⊗ y` antisymmetric and `T` its operator. -/
lemma lift_delta_opTensor {T : End k V} (hT : T ∈ E.so) :
    TensorProduct.lift (deltaL E) (opTensor hB T) = (-2 : k) • RstarEnd hB T := by
  let e := Module.finBasis k V
  have h1 := congrArg (RstarEnd hB) (so_eq_sum hB e hT)
  simp only [map_sum, map_smul, RstarEnd_wedge] at h1
  rw [h1, opTensor_eq hB e, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := sum_right' hB e (deltaL E (e i)) (T (E.B.dualBasis hB e i))
  simp only [deltaL_apply] at h2
  rw [TensorProduct.lift.tmul, deltaL_apply, ← h2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by module

/-! ### The summands -/

/-- The multiples of `∑ eᵢ ⊗ eⁱ`, the summand `1` in (23). -/
noncomputable def line1 : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := Submodule.span k {opTensor hB 1}
  lie_mem {X t} ht := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    change ⁅X, a • opTensor hB 1⁆ ∈ Submodule.span k _
    rw [lie_eq_act, map_smul, act_opTensor hB X.2.1, mul_one, one_mul, sub_self, map_zero,
      smul_zero]
    exact Submodule.zero_mem _

/-- The tensors `∑ eᵢ ⊗ (eⁱ ⋆ x)`, the summand `26` in (23). -/
noncomputable def part26 : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := LinearMap.range (opTensor hB ∘ₗ E.mul)
  lie_mem {X t} ht := by
    obtain ⟨x, rfl⟩ := ht
    refine ⟨(X : End k V) x, ?_⟩
    rw [lie_eq_act, LinearMap.comp_apply, LinearMap.comp_apply, act_opTensor hB X.2.1]
    refine congrArg _ (LinearMap.ext fun z => ?_)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, mul_of_mem hB X.2,
      add_sub_cancel_right]

/-- The tensors `∑ eᵢ ⊗ D eⁱ` with `D` in `ker D_c`, the summand `52` in (23). -/
noncomputable def part52 : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := E.kerDefect.toSubmodule.map (opTensor hB)
  lie_mem {X t} ht := by
    obtain ⟨D, hD, rfl⟩ := ht
    refine ⟨X * D - D * X, E.kerDefect.lie_mem X.2 hD, ?_⟩
    rw [lie_eq_act, act_opTensor hB X.2.1]

/-- The antisymmetric tensors `∑ x ⊗ y` with `∑ δ(x, y) = 0`, the summand `273` in (23). -/
noncomputable def part273 : LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  altSq E.kerDefect ⊓
    { LinearMap.ker (TensorProduct.lift (deltaL E)) with
      lie_mem := fun {X t} ht => by
        change TensorProduct.lift (deltaL E) ⁅X, t⁆ = 0
        rw [lie_eq_act, lift_delta_act hB X.2, LinearMap.mem_ker.1 ht, mul_zero, zero_mul,
          sub_zero] }

/-- The symmetric tensors `∑ x ⊗ y` with `∑ B(x, y) = 0` and `∑ x ⋆ y = 0`, the summand `324` in
(23). -/
noncomputable def part324 : LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  symSq E.kerDefect ⊓
    { LinearMap.ker (con E.toMetricAlgebra) ⊓ LinearMap.ker (TensorProduct.lift E.mul) with
      lie_mem := fun {X t} ht => by
        refine ⟨?_, ?_⟩
        · change con E.toMetricAlgebra ⁅X, t⁆ = 0
          rw [lie_eq_act]; exact con_act X.2.1 t
        · change TensorProduct.lift E.mul ⁅X, t⁆ = 0
          rw [lie_eq_act, mul_act hB X.2, LinearMap.mem_ker.1 ht.2, map_zero] }

omit [FiniteDimensional k V] [CharZero k] in
lemma mem_part273 {t : V ⊗[k] V} : t ∈ part273 hB ↔
    comm k V V t = -t ∧ TensorProduct.lift (deltaL E) t = 0 := Iff.rfl

omit [CharZero k] in
omit [FiniteDimensional k V] in
lemma mem_part324 {t : V ⊗[k] V} : t ∈ part324 hB ↔ comm k V V t = t ∧
    con E.toMetricAlgebra t = 0 ∧ TensorProduct.lift E.mul t = 0 := Iff.rfl

/-! ### Dimensions and decompositions -/

variable (h0 : E.rho hB = 0) (hn : finrank k V = 26)

include h0 in
omit [CharZero k] in
lemma trace_L_zero (x : V) : LinearMap.trace k V (E.L x) = 0 := by
  rw [← form_rho hB, h0, map_zero, LinearMap.zero_apply]

include h0 hn in
lemma sum_mul_L {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι k V) (x : V) :
    ∑ i, E.mul (E.L x (e i)) (E.B.dualBasis hB e i) = (7 / 3 : k) • x := by
  have h1 : ∑ i, E.mul (E.L x (e i)) (E.B.dualBasis hB e i) = E.Mop hB x := by
    rw [Mop_apply' hB e]
    exact Finset.sum_congr rfl fun i _ => by rw [E.comm, L, E.comm x]
  rw [h1, Mop_eq, h0, hn, L, map_zero, smul_zero, sub_zero, LinearMap.smul_apply,
    Module.End.one_apply]
  norm_num

omit [CharZero k] in
lemma con_opTensor_one : con E.toMetricAlgebra (opTensor hB 1) = finrank k V := by
  rw [con_opTensor, LinearMap.trace_one]

include h0 in
omit [CharZero k] in
lemma mul_opTensor_one : TensorProduct.lift E.mul (opTensor hB 1) = 0 := by
  rw [mul_opTensor hB (Module.finBasis k V), ← h0, rho_eq_sum hB (Module.finBasis k V)]; rfl

include h0 in
omit [CharZero k] in
lemma con_opTensor_L (x : V) : con E.toMetricAlgebra (opTensor hB (E.L x)) = 0 := by
  rw [con_opTensor, trace_L_zero hB h0]

include h0 hn in
lemma mul_opTensor_L (x : V) :
    TensorProduct.lift E.mul (opTensor hB (E.L x)) = (7 / 3 : k) • x := by
  rw [mul_opTensor hB (Module.finBasis k V), sum_mul_L hB h0 hn]

include h0 hn in
lemma L_injective : Function.Injective E.L := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change E.L x = 0 at hx
  have h1 := mul_opTensor_L hB h0 hn x
  rw [hx, map_zero, map_zero, eq_comm, smul_eq_zero] at h1
  exact h1.resolve_left (by norm_num)

include hB in
omit [CharZero k] in
lemma one_ne_zero_of_pos (hn : 0 < finrank k V) : opTensor hB 1 ≠ 0 := fun h => by
  have h1 := Module.nontrivial_of_finrank_pos hn
  exact one_ne_zero (opTensor_injective hB (h.trans (map_zero _).symm))

include hn in
omit [CharZero k] in
lemma finrank_line1 : finrank k (line1 hB) = 1 :=
  finrank_span_singleton (one_ne_zero_of_pos hB (by omega))

include h0 hn in
lemma finrank_part26 : finrank k (part26 hB) = 26 := by
  have h1 : Function.Injective (opTensor hB ∘ₗ E.mul) :=
    (opTensor_injective hB).comp (L_injective hB h0 hn)
  rw [← hn]
  exact LinearMap.finrank_range_of_inj h1

include h0 hn in
/-- `dim ker D_c = 52` on the Albert branch. -/
lemma finrank_kerDefect : finrank k E.kerDefect = 52 := by
  have h1 := finrank_Der_rho_zero hB h0 (by omega)
  rw [finrank_Der hB (by omega), hn] at h1
  omega

include h0 hn in
lemma finrank_part52 : finrank k (part52 hB) = 52 := by
  rw [← finrank_kerDefect hB h0 hn]
  exact (Submodule.equivMapOfInjective (opTensor hB) (opTensor_injective hB)
    E.kerDefect.toSubmodule).finrank_eq.symm

omit [CharZero k] in
lemma opTensor_mem_alt {T : End k V} : opTensor hB T ∈ altSq E.kerDefect ↔ T ∈ E.so := by
  rw [← tensorEnd_mem_so hB, tensorEnd_opTensor]

lemma opTensor_mem_part273 {T : End k V} : opTensor hB T ∈ part273 hB ↔
    T ∈ E.so ∧ RstarEnd hB T = 0 := by
  have h1 : opTensor hB T ∈ part273 hB ↔ opTensor hB T ∈ altSq E.kerDefect ∧
    TensorProduct.lift (deltaL E) (opTensor hB T) = 0 := Iff.rfl
  rw [h1, opTensor_mem_alt]
  refine and_congr_right fun hT => ?_
  rw [lift_delta_opTensor hB hT, smul_eq_zero, or_iff_right (by norm_num)]

include h0 hn in
lemma disjoint_alt : Disjoint (part52 hB) (part273 hB) := by
  rw [← LieSubmodule.disjoint_toSubmodule, Submodule.disjoint_def]
  rintro _ ⟨D, hD, rfl⟩ h
  have h1 := ((opTensor_mem_part273 hB).1 h).2
  rw [Rstar_eq hB h0 hn hD, smul_eq_zero] at h1
  rw [h1.resolve_left (by norm_num), map_zero]

include h0 hn in
lemma sup_alt : part52 hB ⊔ part273 hB = altSq E.kerDefect := by
  refine le_antisymm (sup_le ?_ inf_le_left) fun t ht => ?_
  · rintro _ ⟨D, hD, rfl⟩
    exact (opTensor_mem_alt hB).2 hD.1
  · let T := tensorEnd hB t
    have hT : T ∈ E.so := (tensorEnd_mem_so hB t).2 ht
    have h1 : RstarEnd hB T ∈ E.kerDefect :=
      (E.mem_kerSo _).1 (Rstar_mem hB (⟨T, hT⟩ : E.so))
    have h2 : t = opTensor hB ((2 / 3 : k) • RstarEnd hB T) +
        opTensor hB (T - (2 / 3 : k) • RstarEnd hB T) := by
      rw [← map_add, add_sub_cancel, opTensor_tensorEnd]
    rw [h2, LieSubmodule.mem_sup]
    refine ⟨_, ⟨_, E.kerDefect.smul_mem _ h1, rfl⟩, _, (opTensor_mem_part273 hB).2 ⟨?_, ?_⟩, rfl⟩
    · exact E.so.sub_mem hT (E.so.smul_mem _ h1.1)
    · rw [map_sub, map_smul, Rstar_eq hB h0 hn h1]; module

include h0 hn in
lemma finrank_part273 : finrank k (part273 hB) = 273 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (part52 hB).toSubmodule
    (part273 hB).toSubmodule
  rw [← LieSubmodule.sup_toSubmodule, sup_alt hB h0 hn,
    (LieSubmodule.disjoint_toSubmodule.2 (disjoint_alt hB h0 hn)).eq_bot, finrank_bot] at h1
  have h2 := finrank_altSq (L := E.kerDefect) hB
  have h3 := finrank_part52 hB h0 hn
  rw [hn] at h2
  change finrank k (altSq E.kerDefect) + 0 = finrank k (part52 hB) + finrank k (part273 hB) at h1
  omega

omit [CharZero k] in
lemma opTensor_one_mem : opTensor hB 1 ∈ symSq E.kerDefect :=
  comm_opTensor hB (T := 1) (T' := 1) fun _ _ => rfl

omit [CharZero k] in
lemma opTensor_L_mem (x : V) : opTensor hB (E.L x) ∈ symSq E.kerDefect :=
  comm_opTensor hB (T := E.L x) (T' := E.L x) fun y z => E.mul_adj x y z

include h0 hn in
lemma disjoint_sym₁ : Disjoint (line1 hB) (part26 hB) := by
  rw [← LieSubmodule.disjoint_toSubmodule, Submodule.disjoint_def]
  rintro _ h ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have h1 := congrArg (con E.toMetricAlgebra) ha
  have h2 : con E.toMetricAlgebra ((opTensor hB ∘ₗ E.mul) x) = 0 := con_opTensor_L hB h0 x
  rw [h2, map_smul, con_opTensor_one, hn, smul_eq_mul, mul_eq_zero] at h1
  rw [← ha, h1.resolve_right (by norm_num), zero_smul]

include h0 hn in
lemma disjoint_sym₂ : Disjoint (line1 hB ⊔ part26 hB) (part324 hB) := by
  rw [← LieSubmodule.disjoint_toSubmodule, Submodule.disjoint_def]
  intro t h h'
  obtain ⟨_, hy, _, ⟨x, rfl⟩, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨-, h1, h2⟩ := h'
  have h3 : con E.toMetricAlgebra ((opTensor hB ∘ₗ E.mul) x) = 0 := con_opTensor_L hB h0 x
  have h4 : TensorProduct.lift E.mul ((opTensor hB ∘ₗ E.mul) x) = (7 / 3 : k) • x :=
    mul_opTensor_L hB h0 hn x
  have h1 : con E.toMetricAlgebra (a • opTensor hB 1 + (opTensor hB ∘ₗ E.mul) x) = 0 := h1
  have h2 : TensorProduct.lift E.mul (a • opTensor hB 1 + (opTensor hB ∘ₗ E.mul) x) = 0 := h2
  rw [map_add, h3, map_smul, con_opTensor_one, hn, add_zero, smul_eq_mul, mul_eq_zero] at h1
  rw [map_add, h4, map_smul, mul_opTensor_one hB h0, smul_zero, zero_add, smul_eq_zero] at h2
  rw [h1.resolve_right (by norm_num), h2.resolve_left (by norm_num), zero_smul, map_zero, add_zero]

include h0 hn in
lemma sup_sym : line1 hB ⊔ part26 hB ⊔ part324 hB = symSq E.kerDefect := by
  refine le_antisymm (sup_le (sup_le ?_ ?_) inf_le_left) fun t ht => ?_
  · intro t ht
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    exact (symSq E.kerDefect).smul_mem _ (opTensor_one_mem hB)
  · rintro _ ⟨x, rfl⟩
    exact opTensor_L_mem hB x
  · let a : k := (26 : k)⁻¹ * con E.toMetricAlgebra t
    let x : V := (3 / 7 : k) • TensorProduct.lift E.mul t
    have h2 : t = (a • opTensor hB 1 + opTensor hB (E.L x)) +
        (t - (a • opTensor hB 1 + opTensor hB (E.L x))) := by abel
    rw [h2, LieSubmodule.mem_sup]
    refine ⟨_, (LieSubmodule.mem_sup _ _ _).2 ⟨_, Submodule.smul_mem _ a
      (Submodule.mem_span_singleton_self _), _, ⟨x, rfl⟩, rfl⟩, _, ⟨?_, ?_, ?_⟩, rfl⟩
    · exact (symSq E.kerDefect).sub_mem ht ((symSq E.kerDefect).add_mem
        ((symSq E.kerDefect).smul_mem _ (opTensor_one_mem hB)) (opTensor_L_mem hB x))
    · change con E.toMetricAlgebra _ = 0
      rw [map_sub, map_add, map_smul, con_opTensor_L hB h0, con_opTensor_one, hn]
      simp only [a, smul_eq_mul]
      push_cast
      ring
    · change TensorProduct.lift E.mul _ = 0
      rw [map_sub, map_add, map_smul, mul_opTensor_one hB h0, mul_opTensor_L hB h0 hn]
      simp only [x]
      module

include h0 hn in
lemma finrank_part324 : finrank k (part324 hB) = 324 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (line1 hB).toSubmodule
    (part26 hB).toSubmodule
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (line1 hB ⊔ part26 hB).toSubmodule
    (part324 hB).toSubmodule
  rw [(LieSubmodule.disjoint_toSubmodule.2 (disjoint_sym₁ hB h0 hn)).eq_bot, finrank_bot,
    ← LieSubmodule.sup_toSubmodule] at h1
  rw [← LieSubmodule.sup_toSubmodule, sup_sym hB h0 hn,
    (LieSubmodule.disjoint_toSubmodule.2 (disjoint_sym₂ hB h0 hn)).eq_bot, finrank_bot] at h2
  have h3 := finrank_symSq (L := E.kerDefect) hB
  have h4 := finrank_line1 hB hn
  have h5 := finrank_part26 hB h0 hn
  rw [hn] at h3
  change finrank k ↥(line1 hB ⊔ part26 hB) + 0 = finrank k (line1 hB) + finrank k (part26 hB) at h1
  change finrank k (symSq E.kerDefect) + 0 = finrank k ↥(line1 hB ⊔ part26 hB) +
    finrank k (part324 hB) at h2
  omega

end AlbertModules
