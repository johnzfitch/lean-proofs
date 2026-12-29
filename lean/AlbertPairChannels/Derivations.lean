/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", Lemma 4.2
for the Albert algebra and Theorem 4.3: the derivations of `J`, the brackets `[L_x, L_y]`, the
trace form of the multiplications, and the moment map.

The bracket `[L_x, L_y]` is a derivation by the linearized Jordan identity. For a derivation `D`
one has `[D, L_x] = L_{Dx}` and `tr (D [L_x, L_y]) = 3 ⟨D x, y⟩`. A derivation that is orthogonal
to all brackets is therefore zero, so every derivation is a combination of brackets.
-/
import AlbertPairChannels.Spectra
import EiconalAlgebra.Defect

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### Derivations -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of the derivations of `J`. -/
noncomputable abbrev DerJ : LieSubalgebra ℝ (Module.End ℝ J) := EiconalAlgebra.Der ℝ J

lemma mem_DerJ {D : Module.End ℝ J} : D ∈ DerJ ↔ ∀ x y, D (x * y) = D x * y + x * D y := Iff.rfl

/-- The bracket `[L_x, L_y]`. -/
noncomputable def br : J →ₗ[ℝ] J →ₗ[ℝ] Module.End ℝ J :=
  LinearMap.mk₂ ℝ (fun x y => L x ∘ₗ L y - L y ∘ₗ L x)
    (fun x y z => by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]; abel)
    (fun r x y => by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub])
    (fun x y z => by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]; abel)
    (fun r x y => by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub])

lemma br_eq (x y : J) : br x y = L x ∘ₗ L y - L y ∘ₗ L x := rfl
lemma br_eq_lie (x y : J) : br x y = ⁅L x, L y⁆ := rfl
lemma br_apply (x y z : J) : br x y z = x * (y * z) - y * (x * z) := rfl
lemma br_swap (x y : J) : br y x = -br x y := by rw [br_eq, br_eq, neg_sub]

/-- The brackets are derivations. -/
lemma br_mem_DerJ (x y : J) : br x y ∈ DerJ := EiconalAlgebra.lie_mulLeft_mem_Der x y

variable {D : Module.End ℝ J}

lemma DerJ.map_one (hD : D ∈ DerJ) : D 1 = 0 := by
  have h := hD 1 1
  rw [mul_one, mul_one, one_mul] at h
  exact left_eq_add.1 h

/-- `[D, L_x] = L_{Dx}` for a derivation `D`. -/
lemma DerJ.lie_L (hD : D ∈ DerJ) (x : J) : D ∘ₗ L x - L x ∘ₗ D = L (D x) :=
  LinearMap.ext fun y => by
    change D (x * y) - x * D y = D x * y
    rw [hD]; abel

lemma DerJ.tr_apply (hD : D ∈ DerJ) (x : J) : tr (D x) = 0 := by
  have h := congrArg (LinearMap.trace ℝ J) (DerJ.lie_L hD x)
  rw [map_sub, LinearMap.trace_comp_comm', sub_self, trace_L] at h
  linarith

/-- A derivation is skew for the trace form. -/
lemma DerJ.inner_left (hD : D ∈ DerJ) (x y : J) : ⟪D x, y⟫ = -⟪x, D y⟫ := by
  have h := DerJ.tr_apply hD (x * y)
  rw [hD, map_add] at h
  rw [inner_eq, inner_eq]; linarith

lemma DerJ.apply_mem_V (hD : D ∈ DerJ) (x : J) : D x ∈ V := by rw [mem_V, DerJ.tr_apply hD]

lemma DerJ.adjoint (hD : D ∈ DerJ) : LinearMap.adjoint D = -D :=
  LinearMap.ext fun x => ext_inner_right ℝ fun y => by
    rw [LinearMap.adjoint_inner_left, LinearMap.neg_apply, inner_neg_left, DerJ.inner_left hD,
      neg_neg]

lemma L_adjoint (x : J) : LinearMap.adjoint (L x) = L x :=
  LinearMap.ext fun y => ext_inner_right ℝ fun z => by
    rw [LinearMap.adjoint_inner_left, L_apply, L_apply, inner_mul_left]

/-! ### The trace on `J` and on `V` -/

lemma trace_J (T : Module.End ℝ J) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    LinearMap.trace ℝ J T = ⟪(1 : J), T 1⟫ / 3 + ∑ i, ⟪(b i : J), T (b i)⟫ := by
  have h1 : T = (1 / 3 : ℝ) • (LinearMap.toSpanSingleton ℝ J (T 1) ∘ₗ tr) +
      (T ∘ₗ V.subtype) ∘ₗ pi0 := LinearMap.ext fun x => by
    have h2 : x = (tr x / 3) • (1 : J) + (pi0 x : J) := by rw [coe_pi0]; abel
    have h3 : T x = (tr x / 3) • T 1 + T (pi0 x : J) := by
      conv_lhs => rw [h2, map_add, map_smul]
    rw [h3]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, smul_smul, Submodule.subtype_apply]
    congr 2; ring
  have h4 : LinearMap.trace ℝ J (LinearMap.toSpanSingleton ℝ J (T 1) ∘ₗ tr) = ⟪(1 : J), T 1⟫ := by
    rw [LinearMap.trace_comp_comm', inner_one_left]
    have : tr ∘ₗ LinearMap.toSpanSingleton ℝ J (T 1) = tr (T 1) • LinearMap.id :=
      LinearMap.ext fun r => by simp [mul_comm]
    rw [this, map_smul, LinearMap.trace_id, Module.finrank_self]; simp
  conv_lhs => rw [h1]
  rw [map_add, map_smul, h4, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ b,
    smul_eq_mul]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by
      rw [LinearMap.comp_apply, inner_pi0_right]; rfl

/-- The products in `J` of elements of `V`. -/
lemma coe_mul_coe (x y : V) : (x : J) * (y : J) = vm x y + (⟪x, y⟫ / 3) • (1 : J) := by
  rw [coe_vm]; abel

/-- **Lemma 4.2** for `J = H₃(𝕆)`: `tr (L_x L_y) = 3 ⟨x, y⟩ + 2 tr x tr y`. The paper states the
formula for simple Euclidean Jordan algebras of every rank. -/
theorem trace_L_mul_L (x y : J) :
    LinearMap.trace ℝ J (L x ∘ₗ L y) = 3 * ⟪x, y⟫ + 2 * tr x * tr y := by
  have hV : ∀ u v : V, LinearMap.trace ℝ J (L (u : J) ∘ₗ L (v : J)) = 3 * ⟪u, v⟫ := fun u v => by
    let b := stdOrthonormalBasis ℝ V
    have h0 : ∀ i, ⟪(b i : J), (L (u : J) ∘ₗ L (v : J)) (b i)⟫ =
        ⟪vm (b i) (vm v (b i)), u⟫ + (⟪v, b i⟫ * ⟪b i, u⟫) / 3 := fun i => by
      rw [LinearMap.comp_apply, L_apply, L_apply, ← inner_mul_left, coe_mul_coe, coe_mul_coe,
        inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, inner_one_coe,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, inner_one_left, tr_one,
        real_inner_comm (1 : J), inner_one_coe, inner_vm, vm_comm (b i) u,
        real_inner_comm (vm u (b i)), ← Submodule.coe_inner, real_inner_comm u (b i)]
      ring
    rw [trace_J _ b, sum_congr rfl fun i _ => h0 i, sum_add_distrib, ← sum_inner, contraction_two,
      ← sum_div, b.sum_inner_mul_inner, LinearMap.comp_apply, L_apply, L_apply, mul_one,
      inner_one_left, ← inner_eq, ← Submodule.coe_inner, real_inner_smul_left, real_inner_comm u v]
    ring
  have hx : ∀ x : J, x = (tr x / 3) • (1 : J) + (pi0 x : J) := fun x => by rw [coe_pi0]; abel
  have hL : L (1 : J) = LinearMap.id := LinearMap.ext fun z => one_mul z
  have h1 : ⟪x, y⟫ = tr x * tr y / 3 + ⟪pi0 x, pi0 y⟫ := by
    rw [inner_pi0_left, coe_pi0, inner_sub_right, real_inner_smul_right, inner_one_right]; ring
  conv_lhs => rw [hx x, hx y]
  simp only [map_add, map_smul, hL, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id, hV, trace_L, tr_coe,
    LinearMap.trace_id, finrank_J, smul_eq_mul]
  rw [h1]
  push_cast
  ring

/-- The multiplications by elements of `V` have `tr (L_u L_v) = 3 ⟨u, v⟩`. -/
theorem trace_L_mul_L_coe (u v : V) :
    LinearMap.trace ℝ J (L (u : J) ∘ₗ L (v : J)) = 3 * ⟪u, v⟫ := by
  rw [trace_L_mul_L, tr_coe, tr_coe]; simp

/-- `tr (D [L_x, L_y]) = 3 ⟨D x, y⟩` for a derivation `D`. -/
lemma trace_der_br (hD : D ∈ DerJ) (x y : J) :
    LinearMap.trace ℝ J (D ∘ₗ br x y) = 3 * ⟪D x, y⟫ := by
  have h1 : D ∘ₗ br x y = (D ∘ₗ L x) ∘ₗ L y - (D ∘ₗ L y) ∘ₗ L x := by
    rw [br_eq, LinearMap.comp_sub, LinearMap.comp_assoc, LinearMap.comp_assoc]
  have h2 : LinearMap.trace ℝ J ((D ∘ₗ L y) ∘ₗ L x) =
      LinearMap.trace ℝ J ((L x ∘ₗ D) ∘ₗ L y) := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  rw [h1, map_sub, h2, ← map_sub, ← LinearMap.sub_comp, DerJ.lie_L hD, trace_L_mul_L,
    DerJ.tr_apply hD]
  ring

end AlbertPairChannels
