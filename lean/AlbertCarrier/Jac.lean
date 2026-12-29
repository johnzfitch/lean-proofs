/-
"The Albert-Griess Carrier", Lemma 4.1: the map `ℰ(a, b, c) = D_{a, b*c} - D_{b, a*c}`.

It is antisymmetric in `(a, b)`, its cyclic sum is zero, `ℰ(a, b, b) = 3/2 D_{a, b*b}`, it commutes
with the group `F₄` and with its Lie algebra, and its values span `𝔣₄`. The proofs are the paper's:
the third property is the linearized Jordan identity, and the last one follows from one nonzero
value, since `𝔣₄` is irreducible. `JacL` is the linear map on `Λ²V ⊗ V` given by `ℰ`.
-/
import AlbertCarrier.Data
import WeightFourDatum.Irreducible
import WeightFourDatum.Witness

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `ℰ(a, b, c) = D_{a, b*c} - D_{b, a*c}`. -/
def Jac (a b c : V) : f4 := dd (a : Albert) (vmul b c) - dd (b : Albert) (vmul a c)

/-- Lemma 4.1: `ℰ` is antisymmetric in `(a, b)`. -/
theorem Jac_swap (a b c : V) : Jac b a c = -Jac a b c := by rw [Jac, Jac, neg_sub]

/-- Lemma 4.1: the cyclic sum of `ℰ` is zero. -/
theorem Jac_cyclic (a b c : V) : Jac a b c + Jac b c a + Jac c a b = 0 := by
  rw [Jac, Jac, Jac, vmul_comm c b, vmul_comm c a, vmul_comm b a]
  abel

/-- The linearized Jordan identity: `D_{a, b∘b} + 2 D_{b, a∘b} = 0`. -/
lemma dd_jordan (a b : Albert) : dd a (b * b) + (2 : ℝ) • dd b (a * b) = 0 := by
  have h : ∀ x : Albert, dd x (x * x) = 0 := fun x => by
    refine ev_injective (LinearMap.ext fun y => ?_)
    have h1 := IsCommJordan.lmul_comm_rmul_rmul x y
    rw [ev_dd_apply, map_zero, LinearMap.zero_apply, mul_comm (x * x) y, ← h1,
      mul_comm (x * x) (x * y), sub_self]
  have h1 := h (a + b)
  have h2 := h (-a + b)
  have h3 := h a
  simp only [mul_add, add_mul, neg_mul, mul_neg, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply, mul_comm b a] at h1 h2
  linear_combination (norm := module) (2⁻¹ : ℝ) • h1 - (2⁻¹ : ℝ) • h2 - h3

/-- Lemma 4.1: `ℰ(a, b, b) = 3/2 D_{a, b*b}`. -/
theorem Jac_self (a b : V) : Jac a b b = (3 / 2 : ℝ) • dd (a : Albert) (vmul b b) := by
  have h := dd_jordan a b
  rw [Jac, dd_vmul, dd_vmul]
  linear_combination (norm := module) (-2⁻¹ : ℝ) • h

/-- Lemma 4.1: `ℰ` commutes with the group `F₄`. -/
theorem Jac_onF (g : F4) (a b c : V) :
    F4.onF g (Jac a b c) = Jac (F4.onV g a) (F4.onV g b) (F4.onV g c) := by
  rw [Jac, Jac, map_sub, onF_dd_V, onF_dd_V, onV_vmul, onV_vmul]

/-- Lemma 4.1: `ℰ` commutes with the Lie algebra `𝔣₄`. -/
theorem Jac_lie (D : f4) (a b c : V) :
    ⁅D, Jac a b c⁆ = Jac (act D a) b c + Jac a (act D b) c + Jac a b (act D c) := by
  simp only [Jac, lie_sub, lie_dd_V, act_vmul, Submodule.coe_add, map_add]
  abel

/-- `ℰ` as a linear map `Λ²V ⊗ V → 𝔣₄`. -/
def JacL : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] f4 :=
  TensorProduct.lift <| lift2
    (fun a b => dd (a : Albert) ∘ₗ V.subtype ∘ₗ vmul b - dd (b : Albert) ∘ₗ V.subtype ∘ₗ vmul a)
    (fun a a' b => LinearMap.ext fun c => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
        Submodule.coe_add, Submodule.subtype_apply]
      abel)
    (fun r a b => LinearMap.ext fun c => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
        Submodule.coe_smul, Submodule.subtype_apply, smul_sub])
    (fun a b => by rw [neg_sub]) (fun a => sub_self _)

@[simp] lemma JacL_tmul (a b c : V) : JacL (wedge2 a b ⊗ₜ[ℝ] c) = Jac a b c := by
  rw [JacL, TensorProduct.lift.tmul, lift2_apply, LinearMap.sub_apply, Jac]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]

/-! ### The representations on `Λ²V` and `Λ²V ⊗ V` -/

/-- The representation of `F₄` on `Λ²V`. -/
def onL2 : Representation ℝ F4 (⋀[ℝ]^2 V) where
  toFun := F4.on2
  map_one' := by rw [F4.on2, map_one, Module.End.one_eq_id, exteriorPower.map_id]; rfl
  map_mul' g h := by
    rw [F4.on2, map_mul, Module.End.mul_eq_comp, exteriorPower.map_comp]; rfl

@[simp] lemma onL2_wedge2 (g : F4) (a b : V) :
    onL2 g (wedge2 a b) = wedge2 (F4.onV g a) (F4.onV g b) := F4.on2_wedge2 g a b

/-- The representation of `F₄` on `Λ²V ⊗ V`. -/
def onP : Representation ℝ F4 ((⋀[ℝ]^2 V) ⊗[ℝ] V) := onL2.tprod F4.onV

@[simp] lemma onP_tmul (g : F4) (x : ⋀[ℝ]^2 V) (c : V) :
    onP g (x ⊗ₜ[ℝ] c) = onL2 g x ⊗ₜ[ℝ] F4.onV g c := rfl

/-- `ℰ`, as a map on `Λ²V ⊗ V`, commutes with the group `F₄`. -/
theorem JacL_onP (g : F4) (x : (⋀[ℝ]^2 V) ⊗[ℝ] V) : JacL (onP g x) = F4.onF g (JacL x) := by
  have h : JacL ∘ₗ onP g = F4.onF g ∘ₗ JacL := pair_ext fun a b c => by
    rw [LinearMap.comp_apply, onP_tmul, onL2_wedge2, JacL_tmul, LinearMap.comp_apply, JacL_tmul,
      Jac_onF]
  exact LinearMap.congr_fun h x

/-! ### The values span `𝔣₄` -/

/-- The value of the paper's proof: `D_{a, b*b} ≠ 0` for `a = E₁₂ + E₂₁` and
`b = diag(1, 0, -1)`. -/
lemma dd_witness_ne_zero : dd (wb : Albert) (vmul wk wk) ≠ 0 := fun h => by
  have h1 : (inner ℝ (dd (wb : Albert) ((wk : Albert) * wk))
      (dd (wb : Albert) ((wk : Albert) * wk)) : ℝ) = 0 := by
    rw [← dd_vmul, h, inner_zero_left]
  rw [inner_dd_dd] at h1
  simp only [wb, wk, rl_mul, rl_inner] at h1
  norm_num at h1

/-- `𝔣₄` has no invariant subspace except zero and itself. -/
lemma f4_sub {W : Submodule ℝ f4} (hW : ∀ g, ∀ X ∈ W, F4.onF g X ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have := irreducible_f4
  exact (this.eq_bot_or_eq_top ⟨W, hW⟩).imp (congrArg Subrepresentation.toSubmodule)
    (congrArg Subrepresentation.toSubmodule)

lemma JacL_surjective : Function.Surjective JacL := by
  rw [← LinearMap.range_eq_top]
  refine (f4_sub (W := LinearMap.range JacL) ?_).resolve_left fun h => ?_
  · rintro g _ ⟨x, rfl⟩
    exact ⟨onP g x, JacL_onP g x⟩
  · have h1 : Jac wb wk wk ∈ LinearMap.range JacL := ⟨_, JacL_tmul _ _ _⟩
    rw [h, Submodule.mem_bot, Jac_self] at h1
    exact dd_witness_ne_zero ((smul_eq_zero.1 h1).resolve_left (by norm_num))

/-- Lemma 4.1: the values of `ℰ` span `𝔣₄`. -/
theorem span_Jac : Submodule.span ℝ {X | ∃ a b c : V, X = Jac a b c} = ⊤ := by
  have h : JacL.range ≤ Submodule.span ℝ {X | ∃ a b c : V, X = Jac a b c} := by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul y c =>
      have hy : y ∈ Submodule.span ℝ {x | ∃ a b : V, x = wedge2 a b} := by
        rw [span_wedge2]; trivial
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, b, rfl⟩ := hz
        exact Submodule.subset_span ⟨a, b, c, JacL_tmul a b c⟩
      | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
      | add y z _ _ h1 h2 => rw [TensorProduct.add_tmul, map_add]; exact add_mem h1 h2
      | smul r y _ h1 =>
        rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ _ h1
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 JacL_surjective]
  exact h

end

end AlbertCarrier
