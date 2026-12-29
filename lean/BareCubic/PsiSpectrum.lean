/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": the eigenvalues of `ψ = ∑ b_i ⊗ c_i` for a
cubic form on a space of dimension 27 with an irreducible stabilizer of dimension 78.

`L` is a semisimple Lie algebra with `dim L = 78`, `W` is a faithful irreducible module of dimension
27, and `F ≠ 0` is an invariant symmetric trilinear form on `W`. The Casimir operator of `W` for the
trace form of `W` is the scalar `78/27 = 26/9`, and `ψ = ½ (Ω_{W ⊗ W} - 52/9)`. Let `K` be the
kernel of the map `S²W → W*`, `x² ↦ F(x,x,·)`, which is onto. Then

* `Ω = 56/9`, that is `ψ = 2/9`, on `K` (`casimir_ker_and_index`);
* `Ω = 50/9`, that is `ψ = -1/9`, on `Λ²W` (`casimir_alt`).

The paper takes `S²W = W* ⊕ K` with `K` irreducible from the list of the modules of `E₆`. Here only
traces are used. Let `A` be the trace of the Casimir operator of the adjoint module. The inequality
of Cauchy and Schwarz for `Ω` on `K` gives `A ≤ 312`. The same inequality for `Ω` on
`End W / (k ⊕ L)`, of dimension 650, and on `L` gives `(A - 312)(7A - 4134) ≤ 0`, so `A ≥ 312`. So
`A = 312`, and there is equality on `K`, and also on `Λ²W`.
-/
import BareCubic.CasimirSpectrum
import BareCubic.PsiTraces

namespace BareCubic

open Module LieModule LieAlgebra TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L W : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup W] [Module k W]
  [LieRingModule L W] [LieModule k L W]

/-! ### The map `S²W → W*` -/

/-- The trilinear form `F` on the module `W` is invariant under `L`. -/
def InvariantCubic (L : Type*) [LieRing L] [LieRingModule L W] (F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k) :
    Prop :=
  ∀ (x : L) (u v w : W), F ⁅x, u⁆ v w + F u ⁅x, v⁆ w + F u v ⁅x, w⁆ = 0

/-- The homomorphism `W ⊗ W → W*`, `x ⊗ y ↦ F(x, y, ·)`. -/
def contr {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (hF : InvariantCubic L F) :
    W ⊗[k] W →ₗ⁅k,L⁆ Dual k W :=
  TensorProduct.LieModule.liftLie k L W W (Dual k W)
    { F with
      map_lie' := fun {x u} => by
        refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
        change F ⁅x, u⁆ v w = -(F u v ⁅x, w⁆) - F u ⁅x, v⁆ w
        linear_combination hF x u v w }

lemma contr_tmul {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (hF : InvariantCubic L F) (u v : W) :
    contr hF (u ⊗ₜ[k] v) = F u v :=
  TensorProduct.LieModule.liftLie_apply k L W W (Dual k W) _ u v

lemma contr_comm {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (hF : InvariantCubic L F)
    (h12 : ∀ x y z, F x y z = F y x z) (m : W ⊗[k] W) :
    contr hF (TensorProduct.comm k W W m) = contr hF m := by
  induction m with
  | add m n hm hn => rw [map_add, map_add, hm, hn, map_add]
  | tmul v w =>
    rw [TensorProduct.comm_tmul, contr_tmul, contr_tmul]
    exact LinearMap.ext fun z => h12 w v z

variable [CharZero k] [FiniteDimensional k W] [LieModule.IsIrreducible k L W]

/-- Each linear form on `W` is `contr m` for a symmetric tensor `m`. -/
theorem contr_surjective {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (hF : InvariantCubic L F)
    (h12 : ∀ x y z, F x y z = F y x z) (h0 : F ≠ 0) (f : Dual k W) :
    ∃ m ∈ symPart k L W, contr hF m = f := by
  let N : LieSubmodule k L W :=
    { carrier := {w | ∀ u v, F u v w = 0}
      add_mem' := fun {w w'} hw hw' u v => by rw [map_add, hw, hw', add_zero]
      zero_mem' := fun u v => map_zero _
      smul_mem' := fun a w hw u v => by rw [map_smul, hw, smul_zero]
      lie_mem := fun {x w} hw u v => by
        have h1 := hF x u v w
        rw [hw, hw, zero_add, zero_add] at h1
        exact h1 }
  have hN : N = ⊥ := (eq_bot_or_eq_top N).resolve_right fun h =>
    h0 (LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => by
      have h1 : w ∈ N := by rw [h]; trivial
      exact h1 u v)
  have h1 : (LinearMap.range (contr hF).toLinearMap).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    have h2 : w ∈ N := fun u v => by
      rw [← contr_tmul hF]
      exact (Submodule.mem_dualCoannihilator _).1 hw _ ⟨_, rfl⟩
    rwa [hN] at h2
  have h2 : LinearMap.range (contr hF).toLinearMap = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := LinearMap.range (contr hF).toLinearMap), h1, Submodule.dualAnnihilator_bot]
  obtain ⟨m, hm⟩ := LinearMap.range_eq_top.1 h2 f
  have h3 : contr hF m = f := hm
  refine ⟨(2 : k)⁻¹ • (m + TensorProduct.comm k W W m), mem_symPart.2 ?_, ?_⟩
  · rw [map_smul, map_add, comm_comm, add_comm]
  · rw [map_smul, map_add, contr_comm hF h12, h3, ← two_smul k f, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ### The traces of the Casimir operators -/

section Spectrum

variable [IsAlgClosed k] [FiniteDimensional k L] [IsKilling k L] [IsFaithful k L W]
  {ι : Type*} [Fintype ι] {b c : ι → L}

omit [IsKilling k L] [IsFaithful k L W] in
/-- The Casimir operator of the irreducible module `W` for its trace form is the scalar
`dim L / dim W`. -/
theorem casimir_scalar (h : IsDual (traceForm k L W) b c) :
    casimir k b c W = ((finrank k L : k) / finrank k W) • 1 := by
  have hn : Nontrivial W := LieModule.nontrivial_of_isIrreducible k L W
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (casimir k b c W)
  let N : LieSubmodule k L W :=
    { (casimir k b c W).eigenspace μ with
      lie_mem := fun {x m} hm => by
        have h1 : casimir k b c W m = μ • m := Module.End.mem_eigenspace_iff.1 hm
        refine Module.End.mem_eigenspace_iff.2 ?_
        rw [← lie_casimir h (traceForm_lieInvariant k L W), h1, lie_smul] }
  have hN : N = ⊤ := (eq_bot_or_eq_top N).resolve_left fun h0 =>
    hμ ((LieSubmodule.toSubmodule_eq_bot N).2 h0)
  have h1 : casimir k b c W = μ • 1 := LinearMap.ext fun w => by
    have h2 : w ∈ N := by rw [hN]; trivial
    exact Module.End.mem_eigenspace_iff.1 h2
  have h2 := trace_casimir h
  rw [h1, map_smul, LinearMap.trace_one, smul_eq_mul] at h2
  have h3 : (finrank k W : k) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [h1, ← h2, mul_div_cancel_right₀ _ h3]

variable (h : IsDual (traceForm k L W) b c) (hW : finrank k W = 27) (hL : finrank k L = 78)

include h hW hL

omit [IsKilling k L] [IsFaithful k L W] in
lemma casimir_scalar' : casimir k b c W = (26 / 9 : k) • 1 := by
  rw [casimir_scalar h, hW, hL]
  norm_num

omit [IsFaithful k L W] in
/-- The traces of `Ω` and `Ω²` on `S²W` and `Λ²W`. -/
lemma trace_sym_alt :
    LinearMap.trace k _ (casimir k b c (symPart k L W)) = 2262 ∧
    LinearMap.trace k _ (casimir k b c (altPart k L W)) = 1950 ∧
    LinearMap.trace k _ (casimir k b c (symPart k L W) ^ 2) =
      42380 / 3 - LinearMap.trace k L (casimir k b c L) ∧
    LinearMap.trace k _ (casimir k b c (altPart k L W) ^ 2) =
      31564 / 3 + LinearMap.trace k L (casimir k b c L) := by
  have hc := casimir_scalar' h hW hL
  have hT := casimir_tensor_eq h hc
  set σ := (TensorProduct.comm k W W).toLinearMap with hσ
  have h1 : LinearMap.trace k _ (1 : Module.End k (W ⊗[k] W)) = 729 := by
    rw [LinearMap.trace_one, finrank_tensorProduct, hW]
    norm_num
  have h1' : LinearMap.trace k _ ((1 : Module.End k (W ⊗[k] W)) ∘ₗ σ) = 27 := by
    have h2 := trace_map_comm (1 : Module.End k W) 1
    rw [show TensorProduct.map (1 : Module.End k W) (1 : Module.End k W) = 1 from
      TensorProduct.map_id, mul_one, LinearMap.trace_one, hW] at h2
    rw [hσ, h2]
    norm_num
  have h2 : LinearMap.trace k _ (psi k b c W W) = 0 := trace_psi
  have h2' : LinearMap.trace k _ (psi k b c W W ∘ₗ σ) = 78 := by
    rw [trace_psi_comm h, hL]
    norm_num
  have h3 : LinearMap.trace k _ (psi k b c W W ^ 2) = 78 := by
    rw [trace_psi_sq h, hL]
    norm_num
  have h3' := trace_psi_sq_comm h hc
  rw [hL] at h3'
  have e2 : casimir k b c (W ⊗[k] W) ^ 2 = (2704 / 81 : k) • 1 + (208 / 9 : k) • psi k b c W W +
      (4 : k) • psi k b c W W ^ 2 := by
    rw [hT, pow_two, pow_two, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, mul_one, one_mul]
    module
  have hcomm : ∀ m, casimir k b c (W ⊗[k] W) (TensorProduct.comm k W W m) =
      TensorProduct.comm k W W (casimir k b c (W ⊗[k] W) m) := fun m => by
    simp only [hT, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
      map_smul, psi_comm h]
  have hcomm2 : ∀ m, (casimir k b c (W ⊗[k] W) ^ 2) (TensorProduct.comm k W W m) =
      TensorProduct.comm k W W ((casimir k b c (W ⊗[k] W) ^ 2) m) := fun m => by
    simp only [pow_two, Module.End.mul_apply, hcomm]
  have hg : ∀ x : symPart k L W, casimir k b c (W ⊗[k] W) (x : W ⊗[k] W) =
      (casimir k b c (symPart k L W) x : W ⊗[k] W) := fun x => (casimir_coe _ x).symm
  have hh : ∀ x : altPart k L W, casimir k b c (W ⊗[k] W) (x : W ⊗[k] W) =
      (casimir k b c (altPart k L W) x : W ⊗[k] W) := fun x => (casimir_coe _ x).symm
  obtain ⟨p1, p2⟩ := trace_parts hcomm hg hh
  obtain ⟨q1, q2⟩ := trace_parts hcomm2
    (pow_compat (i := (symPart k L W).toSubmodule.subtype) hg 2)
    (pow_compat (i := (altPart k L W).toSubmodule.subtype) hh 2)
  rw [← hσ] at p2 q2
  rw [hT, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul] at p1
  rw [hT, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.smul_comp, map_add, map_smul, map_smul,
    h1', h2', smul_eq_mul, smul_eq_mul] at p2
  rw [e2, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at q1
  rw [e2, LinearMap.add_comp, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.smul_comp,
    LinearMap.smul_comp, map_add, map_add, map_smul, map_smul, map_smul, h1', h2', h3', smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at q2
  push_cast at q2
  have hne : (2 : k) ≠ 0 := two_ne_zero
  refine ⟨mul_left_cancel₀ hne ?_, mul_left_cancel₀ hne ?_, mul_left_cancel₀ hne ?_,
    mul_left_cancel₀ hne ?_⟩
  · linear_combination -p1 - p2
  · linear_combination -p1 + p2
  · linear_combination -q1 - q2
  · linear_combination -q1 + q2

/-- The trace `A` of the Casimir operator of the adjoint module is at least 312. -/
lemma index_ge : ∃ a : ℚ, LinearMap.trace k L (casimir k b c L) = a ∧ 312 ≤ a := by
  have hc := casimir_scalar' h hW hL
  have hE := casimir_end_eq h hc
  obtain ⟨a₁, a₂, ha₁, ha₂, ha, -⟩ := trace_sq_le (iSup_eigenspace (M := L) h)
  refine ⟨a₁, ha₁, ?_⟩
  -- the submodule `k ⊕ L` of `End W`
  let i : k × L →ₗ[k] Module.End k W :=
    LinearMap.coprod ((LinearMap.id : k →ₗ[k] k).smulRight 1) (toEnd k L W).toLinearMap
  have hi : ∀ p : k × L, i p = p.1 • 1 + toEnd k L W p.2 := fun p => rfl
  have hn : Nontrivial W := LieModule.nontrivial_of_isIrreducible k L W
  have hinj : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨r, x⟩ h0
    rw [hi] at h0
    have h1 := congrArg (LinearMap.trace k W) h0
    rw [map_add, map_smul, trace_toEnd, LinearMap.trace_one, hW, map_zero, add_zero, smul_eq_mul]
      at h1
    have h2 : r = 0 := (mul_eq_zero.1 h1).resolve_right (by norm_num)
    rw [h2, zero_smul, zero_add] at h0
    change toEnd k L W x = 0 at h0
    rw [h2, IsFaithful.injective_toEnd (R := k) (M := W) (h0.trans (map_zero _).symm)]
    rfl
  let N : LieSubmodule k L (Module.End k W) :=
    { LinearMap.range i with
      lie_mem := by
        rintro x _ ⟨p, rfl⟩
        refine ⟨(0, ⁅x, p.2⁆), ?_⟩
        rw [hi, hi, zero_smul, zero_add, lie_add, lie_smul, LieHom.map_lie]
        have h1 : ⁅x, (1 : Module.End k W)⁆ = 0 := LinearMap.ext fun w => sub_self _
        rw [h1, smul_zero, zero_add]
        rfl }
  let p : Module.End k W →ₗ⁅k,L⁆ (Module.End k W ⧸ N) := LieSubmodule.Quotient.mk' N
  have hp : Function.Surjective p := LieSubmodule.Quotient.surjective_mk' N
  have hex : LinearMap.range i = LinearMap.ker p.toLinearMap := by
    ext Y
    exact (LieSubmodule.Quotient.mk_eq_zero' (N := N) (m := Y)).symm
  let g : Module.End k (k × L) := LinearMap.prodMap 0 (casimir k b c L)
  have hg : ∀ x, casimir k b c (Module.End k W) (i x) = i (g x) := by
    intro x
    have h1 := map_casimir (b := b) (c := c) (actHom k L W) x.2
    have h2 : casimir k b c (Module.End k W) (1 : Module.End k W) = 0 := by
      rw [casimir_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h3 : ⁅c j, (1 : Module.End k W)⁆ = 0 := LinearMap.ext fun w => sub_self _
      rw [h3, lie_zero]
    rw [hi, hi, map_add, map_smul, h2, smul_zero, zero_add]
    change _ = (0 : k) • _ + _
    rw [zero_smul, zero_add]
    exact h1.symm
  have hq : ∀ x, p.toLinearMap (casimir k b c (Module.End k W) x) =
      casimir k b c (Module.End k W ⧸ N) (p.toLinearMap x) := fun x => map_casimir p x
  have t0 := trace_exact hinj hp hex (f := 1) (g := 1) (h := 1) (fun _ => rfl) fun _ => rfl
  have t1 := trace_exact hinj hp hex hg hq
  have t2 := trace_exact hinj hp hex (pow_compat hg 2)
    (fun x => (pow_compat (i := p.toLinearMap) (fun x => (hq x).symm) 2 x).symm)
  have hg2 : g ^ 2 = LinearMap.prodMap 0 (casimir k b c L ^ 2) := by
    rw [pow_two, pow_two]
    refine LinearMap.ext fun x => ?_
    rfl
  obtain ⟨q₁, q₂, hq₁, hq₂, hq', -⟩ := trace_sq_le (iSup_eigenspace (M := Module.End k W ⧸ N) h)
  have hfE : finrank k (Module.End k W) = 729 := by
    rw [finrank_linearMap, hW]
  have s1 : LinearMap.trace k _ (casimir k b c (Module.End k W)) = 4212 := by
    rw [hE, map_sub, map_smul, map_smul, trace_theta, LinearMap.trace_one, hfE, smul_eq_mul]
    norm_num
  have s2 : LinearMap.trace k _ (casimir k b c (Module.End k W) ^ 2) = 24648 := by
    have e2 : casimir k b c (Module.End k W) ^ 2 = (2704 / 81 : k) • 1 -
        (208 / 9 : k) • theta k b c W + (4 : k) • theta k b c W ^ 2 := by
      rw [hE, pow_two, pow_two, sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_smul_comm, mul_one, one_mul]
      module
    rw [e2, map_add, map_sub, map_smul, map_smul, map_smul, trace_theta, trace_theta_sq h, hL,
      LinearMap.trace_one, hfE, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    norm_num
  rw [s1, LinearMap.trace_prodMap', map_zero, zero_add, ha₁, hq₁] at t1
  rw [s2, hg2, LinearMap.trace_prodMap', map_zero, zero_add, ha₂, hq₂] at t2
  rw [LinearMap.trace_one, LinearMap.trace_one, LinearMap.trace_one, hfE, finrank_prod,
    finrank_self, hL] at t0
  have r0 : finrank k (Module.End k W ⧸ N) = 650 := by
    have : ((729 : ℕ) : k) = ((1 + 78 + finrank k (Module.End k W ⧸ N) : ℕ) : k) := by
      exact_mod_cast t0
    have := Nat.cast_injective this
    omega
  have r1 : (4212 : ℚ) = a₁ + q₁ := Rat.cast_injective (α := k) (by push_cast; exact t1)
  have r2 : (24648 : ℚ) = a₂ + q₂ := Rat.cast_injective (α := k) (by push_cast; exact t2)
  rw [r0] at hq'
  rw [hL] at ha
  push_cast at ha hq'
  have e1 : q₁ = 4212 - a₁ := by linarith
  have e2 : q₂ = 24648 - a₂ := by linarith
  rw [e1, e2] at hq'
  by_contra! hlt
  nlinarith

variable {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (hF : InvariantCubic L F)
  (h12 : ∀ x y z, F x y z = F y x z) (h0 : F ≠ 0)

include hF h12 h0 in
/-- `Ω = 56/9` on the kernel of `S²W → W*`, and the trace of the Casimir operator of the adjoint
module is 312. -/
theorem casimir_ker_and_index :
    (∀ m : W ⊗[k] W, TensorProduct.comm k W W m = m → contr hF m = 0 →
      casimir k b c (W ⊗[k] W) m = (56 / 9 : k) • m) ∧
    LinearMap.trace k L (casimir k b c L) = 312 := by
  have hc := casimir_scalar' h hW hL
  obtain ⟨a, ha, ha'⟩ := index_ge h hW hL
  obtain ⟨t1, -, t2, -⟩ := trace_sym_alt h hW hL
  let p : symPart k L W →ₗ⁅k,L⁆ Dual k W := (contr hF).comp (symPart k L W).incl
  have hp : Function.Surjective p := fun f => by
    obtain ⟨m, hm, hm'⟩ := contr_surjective hF h12 h0 f
    exact ⟨⟨m, hm⟩, hm'⟩
  let K := p.ker
  let i : K →ₗ[k] symPart k L W := K.incl
  have hi : Function.Injective i := Subtype.val_injective
  have hex : LinearMap.range i = LinearMap.ker p.toLinearMap :=
    Submodule.range_subtype K.toSubmodule
  have hD : casimir k b c (Dual k W) = (26 / 9 : k) • 1 := by
    refine LinearMap.ext fun f => LinearMap.ext fun w => ?_
    rw [casimir_dual h (traceForm_comm k L W), hc, LinearMap.smul_apply, Module.End.one_apply,
      map_smul]
    rfl
  have hg : ∀ x : K, casimir k b c (symPart k L W) (i x) = i (casimir k b c K x) :=
    fun x => (casimir_coe K x).symm
  have hq : ∀ x, p.toLinearMap (casimir k b c (symPart k L W) x) =
      casimir k b c (Dual k W) (p.toLinearMap x) := fun x => map_casimir p x
  have s0 := trace_exact hi hp hex (f := 1) (g := 1) (h := 1) (fun _ => rfl) fun _ => rfl
  have s1 := trace_exact hi hp hex hg hq
  have s2 := trace_exact hi hp hex (pow_compat hg 2)
    (fun x => (pow_compat (i := p.toLinearMap) (fun x => (hq x).symm) 2 x).symm)
  have hD2 : casimir k b c (Dual k W) ^ 2 = (676 / 81 : k) • 1 := by
    rw [hD, pow_two, smul_mul_smul_comm, mul_one]
    norm_num
  obtain ⟨q₁, q₂, hq₁, hq₂, hq', heq⟩ := trace_sq_le (iSup_eigenspace (M := K) h)
  have hS : finrank k (symPart k L W) = 378 := by
    have := (finrank_parts k L W).1
    rw [hW] at this
    omega
  rw [LinearMap.trace_one, LinearMap.trace_one, LinearMap.trace_one, hS, Subspace.dual_finrank_eq,
    hW] at s0
  rw [t1, hD, map_smul, LinearMap.trace_one, Subspace.dual_finrank_eq, hW, smul_eq_mul, hq₁] at s1
  rw [t2, hD2, map_smul, LinearMap.trace_one, Subspace.dual_finrank_eq, hW, smul_eq_mul, hq₂, ha]
    at s2
  have r0 : finrank k K = 351 := by
    have : ((378 : ℕ) : k) = ((finrank k K + 27 : ℕ) : k) := by exact_mod_cast s0
    have := Nat.cast_injective this
    omega
  have r1 : (2262 : ℚ) = q₁ + 26 / 9 * 27 := Rat.cast_injective (α := k) (by
    push_cast; exact_mod_cast s1)
  have r2 : (42380 / 3 - a : ℚ) = q₂ + 676 / 81 * 27 := Rat.cast_injective (α := k) (by
    push_cast; exact_mod_cast s2)
  rw [r0] at hq' heq
  push_cast at hq' heq
  have e1 : q₁ = 2184 := by linarith
  have e2 : q₂ = 41704 / 3 - a := by linarith
  rw [e1, e2] at hq' heq
  have e3 : a = 312 := by linarith
  refine ⟨fun m hm hm' => ?_, by rw [ha, e3]; norm_num⟩
  have h1 := congrArg (fun x : K => ((x : symPart k L W) : W ⊗[k] W))
    (heq (by rw [e3]; norm_num) ⟨⟨m, mem_symPart.2 hm⟩, hm'⟩)
  change (351 : k) • ((casimir k b c K _ : symPart k L W) : W ⊗[k] W) =
    ((2184 : ℚ) : k) • m at h1
  rw [casimir_coe, casimir_coe] at h1
  change (351 : k) • casimir k b c (W ⊗[k] W) m = _ at h1
  have h2 : (351 : k) ≠ 0 := by norm_num
  refine smul_right_injective _ h2 ?_
  change (351 : k) • casimir k b c (W ⊗[k] W) m = (351 : k) • (56 / 9 : k) • m
  rw [h1, smul_smul]
  norm_num

include hF h12 h0 in
/-- `Ω = 50/9` on `Λ²W`. -/
theorem casimir_alt (m : W ⊗[k] W) (hm : TensorProduct.comm k W W m = -m) :
    casimir k b c (W ⊗[k] W) m = (50 / 9 : k) • m := by
  obtain ⟨-, ha⟩ := casimir_ker_and_index h hW hL hF h12 h0
  obtain ⟨-, t1, -, t2⟩ := trace_sym_alt h hW hL
  obtain ⟨q₁, q₂, hq₁, hq₂, -, heq⟩ := trace_sq_le (iSup_eigenspace (M := altPart k L W) h)
  have hA : finrank k (altPart k L W) = 351 := by
    have := (finrank_parts k L W).2
    rw [hW] at this
    omega
  rw [t1] at hq₁
  rw [t2, ha] at hq₂
  have r1 : (1950 : ℚ) = q₁ := Rat.cast_injective (α := k) (by push_cast; exact hq₁)
  have r2 : (31564 / 3 + 312 : ℚ) = q₂ := Rat.cast_injective (α := k) (by push_cast; exact hq₂)
  rw [hA, ← r1, ← r2] at heq
  have h1 := congrArg (fun x : altPart k L W => (x : W ⊗[k] W))
    (heq (by norm_num) ⟨m, mem_altPart.2 hm⟩)
  change ((351 : ℕ) : k) • ((casimir k b c (altPart k L W) _ : altPart k L W) : W ⊗[k] W) =
    ((1950 : ℚ) : k) • m at h1
  rw [casimir_coe] at h1
  change ((351 : ℕ) : k) • casimir k b c (W ⊗[k] W) m = _ at h1
  have h2 : ((351 : ℕ) : k) ≠ 0 := by norm_num
  refine smul_right_injective _ h2 ?_
  change ((351 : ℕ) : k) • casimir k b c (W ⊗[k] W) m = ((351 : ℕ) : k) • (50 / 9 : k) • m
  rw [h1, smul_smul]
  norm_num

end Spectrum

end BareCubic
