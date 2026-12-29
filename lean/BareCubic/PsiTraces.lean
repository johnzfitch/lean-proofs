/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": the traces of `ψ = ∑ b_i ⊗ c_i`.

`L` is a semisimple Lie algebra, `W` a module, `t` its trace form, `b`, `c` are dual families for
`t`, and the Casimir operator `Ω_W` is a scalar `c₀`. With `d = dim L` and `σ` the exchange of the
factors of `W ⊗ W`,

`Tr ψ = 0`, `Tr ψσ = d`, `Tr ψ² = d`, `Tr ψ²σ = c₀ d - ½ Tr Ω_L`,

where `Ω_L` is the Casimir operator of the adjoint module. The operator `θ(Y) = ∑ b_i Y c_i` on
`End W` has `Tr θ = 0` and `Tr θ² = d`. The spaces `S²W` and `Λ²W` are the submodules `symPart` and
`altPart` of `W ⊗ W`.
-/
import BareCubic.Casimir
import BareCubic.TraceTools
import F4Rigidity.TensorFactor

namespace BareCubic

open Module LieModule LieAlgebra TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L W : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup W] [Module k W]
  [LieRingModule L W] [LieModule k L W]

/-! ### The symmetric and the alternating part of `W ⊗ W` -/

section Parts

lemma comm_lie (x : L) (m : W ⊗[k] W) :
    TensorProduct.comm k W W ⁅x, m⁆ = ⁅x, TensorProduct.comm k W W m⁆ := by
  induction m with
  | add m n hm hn => rw [lie_add, map_add, hm, hn, map_add, lie_add]
  | tmul v w =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, TensorProduct.comm_tmul, TensorProduct.LieModule.lie_tmul_right,
      add_comm]

lemma comm_comm (m : W ⊗[k] W) :
    TensorProduct.comm k W W (TensorProduct.comm k W W m) = m :=
  (TensorProduct.comm k W W).symm_apply_apply m

variable (k L W) in
/-- The submodule `S²W` of the symmetric tensors in `W ⊗ W`. -/
def symPart : LieSubmodule k L (W ⊗[k] W) :=
  { LinearMap.ker ((TensorProduct.comm k W W).toLinearMap - LinearMap.id) with
    lie_mem := fun {x m} hm => by
      have h1 : TensorProduct.comm k W W m - m = 0 := hm
      change TensorProduct.comm k W W ⁅x, m⁆ - ⁅x, m⁆ = 0
      rw [comm_lie, sub_eq_zero.1 h1, sub_self] }

variable (k L W) in
/-- The submodule `Λ²W` of the alternating tensors in `W ⊗ W`. -/
def altPart : LieSubmodule k L (W ⊗[k] W) :=
  { LinearMap.ker ((TensorProduct.comm k W W).toLinearMap + LinearMap.id) with
    lie_mem := fun {x m} hm => by
      have h1 : TensorProduct.comm k W W m + m = 0 := hm
      change TensorProduct.comm k W W ⁅x, m⁆ + ⁅x, m⁆ = 0
      rw [comm_lie, eq_neg_of_add_eq_zero_left h1, lie_neg, neg_add_cancel] }

lemma mem_symPart {m : W ⊗[k] W} : m ∈ symPart k L W ↔ TensorProduct.comm k W W m = m :=
  sub_eq_zero (a := TensorProduct.comm k W W m)

lemma mem_altPart {m : W ⊗[k] W} : m ∈ altPart k L W ↔ TensorProduct.comm k W W m = -m :=
  add_eq_zero_iff_eq_neg (a := TensorProduct.comm k W W m)

variable [CharZero k] [FiniteDimensional k W]

/-- The traces of `f` and `f σ` for an operator `f` on `W ⊗ W` that commutes with `σ`, by its
restrictions to `S²W` and `Λ²W`. -/
theorem trace_parts {f : Module.End k (W ⊗[k] W)}
    (hf : ∀ m, f (TensorProduct.comm k W W m) = TensorProduct.comm k W W (f m))
    {g : Module.End k (symPart k L W)} {h : Module.End k (altPart k L W)}
    (hg : ∀ x : symPart k L W, f x = (g x : W ⊗[k] W))
    (hh : ∀ x : altPart k L W, f x = (h x : W ⊗[k] W)) :
    LinearMap.trace k _ f = LinearMap.trace k _ g + LinearMap.trace k _ h ∧
    LinearMap.trace k _ (f ∘ₗ (TensorProduct.comm k W W).toLinearMap) =
      LinearMap.trace k _ g - LinearMap.trace k _ h := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  let p : W ⊗[k] W →ₗ[k] altPart k L W :=
    LinearMap.codRestrict (altPart k L W).toSubmodule
      ((2 : k)⁻¹ • (LinearMap.id - (TensorProduct.comm k W W).toLinearMap)) fun m => by
        refine mem_altPart.2 ?_
        change TensorProduct.comm k W W ((2 : k)⁻¹ • (m - TensorProduct.comm k W W m)) =
          -((2 : k)⁻¹ • (m - TensorProduct.comm k W W m))
        rw [map_smul, map_sub, comm_comm, ← smul_neg, neg_sub]
  have hp : ∀ m, (p m : W ⊗[k] W) = (2 : k)⁻¹ • (m - TensorProduct.comm k W W m) := fun m => rfl
  have hps : Function.Surjective p := fun x => ⟨x, Subtype.ext (by
    rw [hp, mem_altPart.1 x.2, sub_neg_eq_add, ← two_smul k, smul_smul, inv_mul_cancel₀ h2,
      one_smul])⟩
  have hex : LinearMap.range (symPart k L W).toSubmodule.subtype = LinearMap.ker p := by
    ext m
    rw [Submodule.range_subtype, LinearMap.mem_ker, Subtype.ext_iff, hp]
    change m ∈ symPart k L W ↔ (2 : k)⁻¹ • (m - TensorProduct.comm k W W m) = 0
    rw [mem_symPart, smul_eq_zero, or_iff_right (inv_ne_zero h2), sub_eq_zero, eq_comm]
  have h3 : ∀ x, p (f x) = h (p x) := fun x => Subtype.ext (by
    rw [← hh, hp, hp, map_smul, map_sub, hf])
  refine ⟨trace_exact (Submodule.subtype_injective _) hps hex hg h3, ?_⟩
  rw [sub_eq_add_neg, ← map_neg (LinearMap.trace k (altPart k L W)) h]
  refine trace_exact (Submodule.subtype_injective _) hps hex (fun x => ?_) fun x => ?_
  · change f (TensorProduct.comm k W W (x : W ⊗[k] W)) = _
    rw [mem_symPart.1 x.2]
    exact hg x
  · change p (f (TensorProduct.comm k W W x)) = - h (p x)
    rw [← h3, hf]
    refine Subtype.ext ?_
    rw [hp, comm_comm]
    change _ = -((p (f x) : W ⊗[k] W))
    rw [hp, ← smul_neg, neg_sub]

variable (k L W) in
/-- The dimensions of `S²W` and `Λ²W`. -/
lemma finrank_parts : 2 * finrank k (symPart k L W) = finrank k W * (finrank k W + 1) ∧
    2 * finrank k (altPart k L W) + finrank k W = finrank k W * finrank k W := by
  obtain ⟨h1, h2⟩ := trace_parts (f := 1) (g := (1 : Module.End k (symPart k L W)))
    (h := (1 : Module.End k (altPart k L W))) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have h3 := trace_map_comm (1 : Module.End k W) 1
  rw [show TensorProduct.map (1 : Module.End k W) (1 : Module.End k W) = 1 from
    TensorProduct.map_id, h2, mul_one] at h3
  simp only [LinearMap.trace_one, finrank_tensorProduct] at h1 h3
  have h4 : ((finrank k W * finrank k W : ℕ) : k) =
    ((finrank k (symPart k L W) + finrank k (altPart k L W) : ℕ) : k) := by exact_mod_cast h1
  have h5 : ((finrank k (symPart k L W) : ℕ) : k) =
    ((finrank k W + finrank k (altPart k L W) : ℕ) : k) := by
    push_cast
    linear_combination h3
  have h6 := Nat.cast_injective h4
  have h7 := Nat.cast_injective h5
  constructor <;> lia

end Parts

/-! ### The traces -/

section Traces

lemma sum_comp_right {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M] [Fintype ι]
    (f : ι → Module.End k M) (g : Module.End k M) : (∑ i, f i) ∘ₗ g = ∑ i, f i ∘ₗ g :=
  LinearMap.ext fun x => by simp only [LinearMap.comp_apply, LinearMap.sum_apply]

variable [FiniteDimensional k W] [FiniteDimensional k L] {ι : Type*} [Fintype ι] {b c : ι → L}

omit [FiniteDimensional k W] in
/-- The trace of the Casimir operator of `W` for the trace form of `W` is `dim L`. -/
lemma trace_casimir (h : IsDual (traceForm k L W) b c) :
    LinearMap.trace k W (casimir k b c W) = finrank k L := by
  rw [casimir, map_sum, ← h.sum_form]
  rfl

omit [FiniteDimensional k W] [FiniteDimensional k L] in
/-- `ψ` commutes with the exchange of the factors. -/
lemma psi_comm (h : IsDual (traceForm k L W) b c) (m : W ⊗[k] W) :
    psi k b c W W (TensorProduct.comm k W W m) = TensorProduct.comm k W W (psi k b c W W m) := by
  have h1 := h.sum_swap (traceForm_comm k L W) ((TensorProduct.mapBilinear (.id k) W W W W).compl₁₂
    (toEnd k L W).toLinearMap (toEnd k L W).toLinearMap)
  induction m with
  | add m n hm hn => simp only [map_add, hm, hn]
  | tmul v w =>
    have h2 := LinearMap.congr_fun h1 (w ⊗ₜ v)
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, TensorProduct.mapBilinear_apply,
      TensorProduct.map_tmul, LieHom.coe_toLinearMap, toEnd_apply_apply] at h2
    rw [TensorProduct.comm_tmul, psi_tmul, psi_tmul, ← h2, map_sum]
    rfl

section Killing

variable [IsKilling k L]

omit [FiniteDimensional k W] in
lemma trace_toEnd (x : L) : LinearMap.trace k W (toEnd k L W x) = 0 :=
  F4Rigidity.trace_eq_zero (toEnd k L W) x

lemma trace_psi : LinearMap.trace k _ (psi k b c W W) = 0 := by
  rw [psi, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [LinearMap.trace_tensorProduct', trace_toEnd, zero_mul]

end Killing

lemma trace_psi_comm (h : IsDual (traceForm k L W) b c) :
    LinearMap.trace k _ (psi k b c W W ∘ₗ (TensorProduct.comm k W W).toLinearMap) =
      finrank k L := by
  rw [psi, sum_comp_right, map_sum, ← h.sum_form]
  exact Finset.sum_congr rfl fun i _ => trace_map_comm _ _

omit [FiniteDimensional k W] [FiniteDimensional k L] in
lemma psi_sq : psi k b c W W ^ 2 = ∑ i, ∑ j, TensorProduct.map
    (toEnd k L W (b i) * toEnd k L W (b j)) (toEnd k L W (c i) * toEnd k L W (c j)) := by
  rw [pow_two, psi, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [TensorProduct.map_mul]

omit [FiniteDimensional k W] in
/-- `∑ t(b_i, b_j) t(c_i, c_j) = dim L`. -/
lemma sum_form_sq (h : IsDual (traceForm k L W) b c) :
    ∑ i, ∑ j, traceForm k L W (b i) (b j) * traceForm k L W (c i) (c j) = finrank k L := by
  rw [← h.sum_form]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← h.right (b i), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, traceForm_comm k L W (b i),
    traceForm_comm k L W (c i)]

variable [IsKilling k L]

omit [FiniteDimensional k L] [IsKilling k L] in
lemma trace_psi_sq (h : IsDual (traceForm k L W) b c) [FiniteDimensional k L] :
    LinearMap.trace k _ (psi k b c W W ^ 2) = finrank k L := by
  rw [psi_sq, map_sum, ← sum_form_sq h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => LinearMap.trace_tensorProduct' _ _

/-- The operator `θ(Y) = ∑ b_i Y c_i` on `End W`. -/
def theta (k : Type*) {L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι] (b c : ι → L)
    (W : Type*) [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W] :
    Module.End k (Module.End k W) :=
  ∑ i, LinearMap.mulLeft k (toEnd k L W (b i)) * LinearMap.mulRight k (toEnd k L W (c i))

omit [FiniteDimensional k W] [FiniteDimensional k L] [IsKilling k L] in
lemma theta_apply (Y : Module.End k W) :
    theta k b c W Y = ∑ i, toEnd k L W (b i) * Y * toEnd k L W (c i) := by
  rw [theta, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

lemma trace_theta : LinearMap.trace k _ (theta k b c W) = 0 := by
  rw [theta, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [trace_mulLeft_mulRight, trace_toEnd, zero_mul]

omit [IsKilling k L] in
lemma trace_theta_sq (h : IsDual (traceForm k L W) b c) :
    LinearMap.trace k _ (theta k b c W ^ 2) = finrank k L := by
  have h1 : theta k b c W ^ 2 = ∑ i, ∑ j, LinearMap.mulLeft k
      (toEnd k L W (b i) * toEnd k L W (b j)) *
        LinearMap.mulRight k (toEnd k L W (c j) * toEnd k L W (c i)) := by
    rw [pow_two, theta, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine LinearMap.ext fun Y => ?_
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
  rw [h1, map_sum, ← sum_form_sq h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_mulLeft_mulRight, traceForm_comm k L W (c i)]
  rfl

variable {c₀ : k}

omit [FiniteDimensional k W] [FiniteDimensional k L] [IsKilling k L] in
/-- The Casimir operator of `End W`, if `Ω_W` is the scalar `c₀`. -/
lemma casimir_end_eq (h : IsDual (traceForm k L W) b c) (hc : casimir k b c W = c₀ • 1) :
    casimir k b c (Module.End k W) = (2 * c₀) • 1 - (2 : k) • theta k b c W := by
  refine LinearMap.ext fun Y => ?_
  rw [casimir_end h (traceForm_comm k L W), hc, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.one_apply, theta_apply, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, ← add_smul, ← two_mul]

omit [FiniteDimensional k W] [FiniteDimensional k L] [IsKilling k L] in
/-- The Casimir operator of `W ⊗ W`, if `Ω_W` is the scalar `c₀`. -/
lemma casimir_tensor_eq (h : IsDual (traceForm k L W) b c) (hc : casimir k b c W = c₀ • 1) :
    casimir k b c (W ⊗[k] W) = (2 * c₀) • 1 + (2 : k) • psi k b c W W := by
  rw [casimir_tensor h (traceForm_comm k L W), hc, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, two_mul c₀, add_smul]
  congr 2 <;> exact congrArg (c₀ • ·) TensorProduct.map_id

variable (k L W) in
/-- The action of `L` on `W` as a homomorphism of modules from the adjoint module to `End W`. -/
def actHom : L →ₗ⁅k,L⁆ Module.End k W :=
  { (toEnd k L W).toLinearMap with
    map_lie' := fun {x y} => by
      change toEnd k L W ⁅x, y⁆ = ⁅x, toEnd k L W y⁆
      rw [LieHom.map_lie]
      rfl }

omit [IsKilling k L] in
/-- `Tr ψ²σ = c₀ d - ½ Tr Ω_L`. -/
theorem trace_psi_sq_comm [CharZero k] (h : IsDual (traceForm k L W) b c)
    (hc : casimir k b c W = c₀ • 1) :
    LinearMap.trace k _ ((psi k b c W W ^ 2) ∘ₗ (TensorProduct.comm k W W).toLinearMap) =
      c₀ * finrank k L - 2⁻¹ * LinearMap.trace k L (casimir k b c L) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have h1 : ∀ i, ∑ j, toEnd k L W (b j) * toEnd k L W (c i) * toEnd k L W (c j) =
      c₀ • toEnd k L W (c i) - (2 : k)⁻¹ • toEnd k L W (casimir k b c L (c i)) := fun i => by
    have h3 := map_casimir (b := b) (c := c) (actHom k L W) (c i)
    rw [casimir_end_eq h hc] at h3
    change toEnd k L W (casimir k b c L (c i)) = (2 * c₀) • toEnd k L W (c i) -
      (2 : k) • theta k b c W (toEnd k L W (c i)) at h3
    rw [h3, theta_apply]
    match_scalars <;> field_simp
    ring
  rw [psi_sq, sum_comp_right, map_sum, ← h.sum_form, (h.symm (traceForm_comm k L W)).trace_eq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_comp_right, map_sum]
  have h4 : ∀ j, LinearMap.trace k _ (TensorProduct.map (toEnd k L W (b i) * toEnd k L W (b j))
      (toEnd k L W (c i) * toEnd k L W (c j)) ∘ₗ (TensorProduct.comm k W W).toLinearMap) =
      LinearMap.trace k W (toEnd k L W (b i) * (toEnd k L W (b j) * toEnd k L W (c i) *
        toEnd k L W (c j))) := fun j => by
    rw [trace_map_comm]
    simp only [mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h4 j, ← map_sum, ← Finset.mul_sum, h1, mul_sub, map_sub,
    mul_smul_comm, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    traceForm_comm k L W (casimir k b c L (c i))]
  rfl

end Traces

end BareCubic
