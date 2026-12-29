/-
"The Albert-Griess Carrier", Section 2: the traceless product `a * b` of the Albert algebra, and the
identities (3) to (6).

The Albert algebra `J`, its traceless part `V`, the Lie algebra `𝔣₄ = Der(J)`, the derivations
`D_{a,b} = dd a b` and the group `F₄ = Aut(J)` are those of the library `WeightFourDatum`. There
`x * y` is the Jordan product, which the paper writes `x ∘ y`. The product that the paper writes
`a * b` is `vmul a b` here. The inner product is the trace form.
-/
import WeightFourDatum.Symmetric
import WeightFourDatum.Identities

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The traceless product `a * b = (a ∘ b)° = a ∘ b - ⅓ tr(a ∘ b) 1` on `V`. -/
def vmul : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun a b => traceless ((a : Albert) * b))
    (fun _ _ _ => by rw [Submodule.coe_add, add_mul, map_add])
    (fun _ _ _ => by rw [Submodule.coe_smul, smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [Submodule.coe_add, mul_add, map_add])
    (fun _ _ _ => by rw [Submodule.coe_smul, mul_smul_comm, map_smul])

/-- `a * b = a ∘ b - ⅓ ⟨a, b⟩ 1`. -/
lemma coe_vmul (a b : V) :
    (vmul a b : Albert) = (a : Albert) * b - (3⁻¹ * inner ℝ a b : ℝ) • (1 : Albert) := by
  change (traceless ((a : Albert) * b) : Albert) = _
  rw [coe_traceless, ← inner_eq_tr]; rfl

/-- `a ∘ b = a * b + ⅓ ⟨a, b⟩ 1`. -/
lemma mul_eq (a b : V) :
    (a : Albert) * b = (vmul a b : Albert) + (3⁻¹ * inner ℝ a b : ℝ) • (1 : Albert) := by
  rw [coe_vmul, sub_add_cancel]

lemma vmul_comm (a b : V) : vmul a b = vmul b a :=
  Subtype.ext (by rw [coe_vmul, coe_vmul, mul_comm, real_inner_comm])

lemma inner_one_coe (a : V) : (inner ℝ (a : Albert) 1 : ℝ) = 0 := by
  rw [real_inner_comm, inner_one]; exact a.2

/-- (3): `⟨a * b, c⟩ = ⟨a, b * c⟩`. -/
theorem inner_vmul (a b c : V) : (inner ℝ (vmul a b) c : ℝ) = inner ℝ a (vmul b c) := by
  have h : (inner ℝ (1 : Albert) (c : Albert) : ℝ) = 0 := by rw [inner_one]; exact c.2
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_vmul, coe_vmul, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right,
    inner_one_coe, h, mul_zero, mul_zero, inner_mul_left]

/-- `⟨a, b * c⟩ = ⟨b, a * c⟩`. -/
lemma inner_vmul_swap (a b c : V) : (inner ℝ a (vmul b c) : ℝ) = inner ℝ b (vmul a c) := by
  rw [← inner_vmul, ← inner_vmul, vmul_comm]

/-- (4): a derivation `D` satisfies `D(a * b) = (D a) * b + a * (D b)`. -/
theorem act_vmul (D : f4) (a b : V) :
    act D (vmul a b) = vmul (act D a) b + vmul a (act D b) := by
  refine Subtype.ext ?_
  have h : (inner ℝ (act D a) b : ℝ) + inner ℝ a (act D b) = 0 := by
    rw [Submodule.coe_inner, Submodule.coe_inner, coe_act, coe_act, ev_skew, neg_add_cancel]
  have h' : (3⁻¹ * inner ℝ (act D a) b : ℝ) + 3⁻¹ * inner ℝ a (act D b) = 0 := by
    rw [← mul_add, h, mul_zero]
  rw [Submodule.coe_add, coe_act, coe_vmul, coe_vmul, coe_vmul, map_sub, map_smul, ev_one,
    smul_zero, sub_zero, ev_mul, coe_act, coe_act]
  linear_combination (norm := module) h' • (1 : Albert)

/-- (5): `[D, D_{a,b}] = D_{Da,b} + D_{a,Db}`. -/
theorem lie_dd_V (D : f4) (a b : V) :
    ⁅D, dd (a : Albert) b⁆ = dd (act D a : Albert) b + dd (a : Albert) (act D b) :=
  lie_dd D a b

/-- (6): `D_{a,b} c + D_{b,c} a + D_{c,a} b = 0`. -/
theorem cyclic_V (a b c : V) :
    act (dd (a : Albert) b) c + act (dd (b : Albert) c) a + act (dd (c : Albert) a) b = 0 := by
  have h := q_Ob a b c
  rwa [Ob, map_add, map_add, q_tmul, q_tmul, q_tmul] at h

/-- `D_{a,b}` is antisymmetric in `(a, b)` and skew-adjoint for the trace form. -/
theorem dd_antisymm_skew (a b : V) : dd (b : Albert) a = -dd (a : Albert) b ∧
    ∀ x y : V, (inner ℝ (act (dd (a : Albert) b) x) y : ℝ) =
      -inner ℝ x (act (dd (a : Albert) b) y) :=
  ⟨dd_swap _ _, fun x y => by
    rw [Submodule.coe_inner, Submodule.coe_inner, coe_act, coe_act, ev_skew]⟩

/-- `D_{x,1} = 0`, so `∘` may be replaced by `*`: `D_{a, b*c} = D_{a, b∘c}`. -/
lemma dd_vmul (a : Albert) (b c : V) : dd a (vmul b c : Albert) = dd a ((b : Albert) * c) :=
  dd_traceless_right a _

/-- `D_{a,b} c = a * (b * c) - b * (a * c) + ⅓ (⟨b, c⟩ a - ⟨a, c⟩ b)`, used in Lemma 5.2. -/
theorem act_dd_eq (a b c : V) : act (dd (a : Albert) b) c =
    vmul a (vmul b c) - vmul b (vmul a c) +
      (3⁻¹ : ℝ) • ((inner ℝ b c : ℝ) • a - (inner ℝ a c : ℝ) • b) := by
  refine Subtype.ext ?_
  have h1 : ∀ x y z : V, (x : Albert) * ((y : Albert) * z) = (vmul x (vmul y z) : Albert) +
      (3⁻¹ * inner ℝ x (vmul y z) : ℝ) • (1 : Albert) + (3⁻¹ * inner ℝ y z : ℝ) • (x : Albert) :=
    fun x y z => by rw [mul_eq y z, mul_add, mul_eq x, mul_smul_comm, mul_one]
  rw [coe_act, ev_dd_apply, h1, h1, inner_vmul_swap a b c]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
  module

/-! ### The action of the group -/

lemma onV_traceless (g : F4) (x : Albert) : F4.onV g (traceless x) = traceless (g.1 x) := by
  have h1 : g.1 1 = 1 := by
    have h := F4.map_mul g 1 ((g⁻¹).1 1)
    rwa [one_mul, F4.apply_inv, mul_one, eq_comm] at h
  exact Subtype.ext (by
    rw [F4.coe_onV, coe_traceless, coe_traceless, map_sub, map_smul, h1, F4.tr_map])

/-- `F₄` acts on `(V, *)` by automorphisms. -/
theorem onV_vmul (g : F4) (a b : V) :
    F4.onV g (vmul a b) = vmul (F4.onV g a) (F4.onV g b) := by
  change F4.onV g (traceless _) = traceless _
  rw [onV_traceless, F4.map_mul]; rfl

lemma inner_onV (g : F4) (a b : V) : (inner ℝ (F4.onV g a) (F4.onV g b) : ℝ) = inner ℝ a b :=
  F4.inner_map g a b

/-- (5) for the group: `g D_{a,b} g⁻¹ = D_{ga,gb}`. -/
lemma onF_dd_V (g : F4) (a b : V) :
    F4.onF g (dd (a : Albert) b) = dd (F4.onV g a : Albert) (F4.onV g b : Albert) := F4.onF_dd g a b

/-- `𝔣₄ V = V`: the vectors `D a` span `V`. -/
lemma span_act : Submodule.span ℝ (Set.range fun p : f4 × V => act p.1 p.2) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨t, rfl⟩ := q_surjective v
  induction t using TensorProduct.inductionOn with
  | tmul X c => exact Submodule.subset_span ⟨(X, c), rfl⟩
  | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)

end

end AlbertCarrier
