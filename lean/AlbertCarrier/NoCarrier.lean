/-
"The Albert-Griess Carrier", Theorem 4.2: there is no minimal carrier.

`V` and `𝔣₄` are the compact real forms. A linear map from the complexified module `ℂ ⊗ V` to a
complex vector space `U` is the same as a real-linear map from `V` to `U`, and the main proof is
written for the latter. `transl_A_eq_zero_complex` is the statement for linear maps on `ℂ ⊗ V` and
`ℂ ⊗ 𝔣₄`, with the products of `V` and `𝔣₄` extended `ℂ`-bilinearly.

The proof is the paper's. `jacobi` is the Jacobi identity for `X_a(0) X_b(0) X_c` when the
antisymmetric part of `X_a(0) X_b` is any linear function `F(a ∧ b)`; Proposition 5.1 uses it again.
The four maps (22) and the maps like them have the form `alt f g`, which sends `(a ∧ b) ⊗ c` to
`f(g(b, c), a) - f(g(a, c), b)`.
-/
import AlbertCarrier.Hom273
import AlbertCarrier.Grading
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert VertexAlgebra
open Representation hiding prod
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Maps on `Λ²V ⊗ V` -/

section Alt

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- The linear map on `Λ²V ⊗ V` that sends `(a ∧ b) ⊗ c` to `f(g(b, c), a) - f(g(a, c), b)`. -/
def alt (f : N →ₗ[ℝ] V →ₗ[ℝ] M) (g : V →ₗ[ℝ] V →ₗ[ℝ] N) : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] M :=
  TensorProduct.lift <| lift2 (fun a b => f.flip a ∘ₗ g b - f.flip b ∘ₗ g a)
    (fun a a' b => LinearMap.ext fun c => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]
      abel)
    (fun r a b => LinearMap.ext fun c => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
        smul_sub])
    (fun a b => by rw [neg_sub]) (fun a => sub_self _)

@[simp] lemma alt_tmul (f : N →ₗ[ℝ] V →ₗ[ℝ] M) (g : V →ₗ[ℝ] V →ₗ[ℝ] N) (a b c : V) :
    alt f g (wedge2 a b ⊗ₜ[ℝ] c) = f (g b c) a - f (g a c) b := by
  rw [alt, TensorProduct.lift.tmul, lift2_apply]; rfl

/-- `alt f g` is equivariant if `f` and `g` are. -/
def altMap {τ : Representation ℝ F4 N} {σ : Representation ℝ F4 M} (f : N →ₗ[ℝ] V →ₗ[ℝ] M)
    (g : V →ₗ[ℝ] V →ₗ[ℝ] N) (hf : ∀ h n a, f (τ h n) (F4.onV h a) = σ h (f n a))
    (hg : ∀ h a b, g (F4.onV h a) (F4.onV h b) = τ h (g a b)) : onP.IntertwiningMap σ where
  toLinearMap := alt f g
  isIntertwining' h := pair_ext fun a b c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, onP_tmul, onL2_wedge2, alt_tmul, alt_tmul,
      map_sub, hg, hg, hf, hf]

/-- The bilinear map `(a, b) ↦ D_{a,b}` on `V`. -/
def ddV : V →ₗ[ℝ] V →ₗ[ℝ] f4 := dd.compl₁₂ V.subtype V.subtype

@[simp] lemma ddV_apply (a b : V) : ddV a b = dd (a : Albert) b := rfl

lemma ddV_onV (g : F4) (a b : V) : ddV (F4.onV g a) (F4.onV g b) = F4.onF g (ddV a b) :=
  (onF_dd_V g a b).symm

/-- The trace form of `V` as a bilinear map. -/
def innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := innerₗ V

@[simp] lemma innerV_apply (a b : V) : innerV a b = inner ℝ a b := rfl

/-! ### The maps (22) vanish on the image of an equivariant map from `𝔣₄` -/

variable (ι : F4.onF.IntertwiningMap onP) (D : f4)

lemma nofifty_V (f : onP.IntertwiningMap F4.onV) : f (ι D) = 0 :=
  DFunLike.congr_fun (hom_f4_V (f.comp ι)) D

lemma nofifty_T (f : onP.IntertwiningMap F4.onT) : f (ι D) = 0 :=
  DFunLike.congr_fun (hom_f4_T (f.comp ι)) D

/-- (22), first map: `(a ∧ b) ⊗ c ↦ D_{a,b} ⊗ c` vanishes on the image of `ι`. -/
theorem nofifty_one : B (ι D) = 0 := by
  let f : onP.IntertwiningMap F4.onT :=
    { toLinearMap := B
      isIntertwining' := fun g => pair_ext fun a b c => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, onP_tmul, onL2_wedge2, B_tmul, B_tmul,
          F4.onT_tmul, onF_dd_V] }
  exact nofifty_T ι D f

/-- (22), second map: `(a ∧ b) ⊗ c ↦ a ⊗ D_{b,c} - b ⊗ D_{a,c}` vanishes on the image of `ι`. -/
theorem nofifty_two : alt (TensorProduct.mk ℝ f4 V) ddV (ι D) = 0 :=
  nofifty_T ι D (altMap (τ := F4.onF) _ _ (fun g X a => (F4.onT_tmul g X a).symm) ddV_onV)

/-- (22), third map: `(a ∧ b) ⊗ c ↦ ⟨b, c⟩ a - ⟨a, c⟩ b` vanishes on the image of `ι`. -/
theorem nofifty_three : alt (LinearMap.lsmul ℝ V) innerV (ι D) = 0 :=
  nofifty_V ι D (altMap (τ := Representation.trivial ℝ F4 ℝ) _ _
    (fun g r a => (map_smul (F4.onV g) r a).symm) (fun g a b => inner_onV g a b))

/-- (22), fourth map: `(a ∧ b) ⊗ c ↦ a * (b * c) - b * (a * c)` vanishes on the image of `ι`. -/
theorem nofifty_four : alt vmul.flip vmul (ι D) = 0 :=
  nofifty_V ι D (altMap (τ := F4.onV) _ _ (fun g b a => (onV_vmul g a b).symm)
    (fun g a b => (onV_vmul g a b).symm))

end Alt

/-! ### The Jacobi identity -/

section Main

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U]

/-- The product `u_(n) v` as a real-bilinear map. -/
def rprod (n : ℤ) : U →ₗ[ℝ] U →ₗ[ℝ] U := (prod n).restrictScalars₁₂ ℝ ℝ

@[simp] lemma rprod_apply (n : ℤ) (u v : U) : rprod n u v = prod n u v := rfl

/-- `∂` as a real-linear map. -/
def rtransl : U →ₗ[ℝ] U := transl.restrictScalars ℝ

@[simp] lemma rtransl_apply (u : U) : rtransl u = transl u := rfl

variable {ω : U} {μ : ℂ} {X : V →ₗ[ℝ] U}

/-- `X_a(0) X_b(0) X_c`, when `X_a(0) X_b = ½ ∂(X_{a*b} + μ⟨a,b⟩ω) + F(a, b)`. -/
lemma prod_prod_X {F : V → V → U} (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) + F a b)
    (a b c : V) : prod 0 (X a) (prod 0 (X b) (X c)) =
      (1 / 4 : ℂ) • transl (transl (X (vmul a (vmul b c)))) +
      (1 / 4 * (μ * ((inner ℝ a (vmul b c) : ℝ) : ℂ))) • transl (transl ω) +
      (1 / 2 : ℂ) • transl (F a (vmul b c)) +
      (1 / 2 * (μ * ((inner ℝ b c : ℝ) : ℂ))) • transl (prod 0 (X a) ω) +
      prod 0 (X a) (F b c) := by
  rw [h b c, map_add, map_smul, prod_zero_transl, map_add, map_smul, h a (vmul b c)]
  simp only [map_add, map_smul]
  module

/-- The Jacobi identity `X_a(0) X_b(0) X_c - X_b(0) X_a(0) X_c = (X_a(0) X_b)_(0) X_c`, when
`X_a(0) X_b = ½ ∂(X_{a*b} + μ⟨a,b⟩ω) + F(a, b)`. -/
lemma jacobi {F : V → V → U} (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) + F a b)
    (a b c : V) :
      (1 / 4 : ℂ) • transl (transl (X (vmul a (vmul b c) - vmul b (vmul a c)))) +
      (1 / 2 : ℂ) • transl (F a (vmul b c) - F b (vmul a c)) +
      (μ / 2) • transl (prod 0 (X ((inner ℝ b c : ℝ) • a - (inner ℝ a c : ℝ) • b)) ω) +
      (prod 0 (X a) (F b c) - prod 0 (X b) (F a c)) = prod 0 (F a b) (X c) := by
  have h1 := prod_zero 0 (X a) (X b) (X c)
  rw [prod_prod_X h, prod_prod_X h, h a b, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, transl_prod_zero, smul_zero, zero_add, inner_vmul_swap a b c] at h1
  have h2 : ∀ (r : ℝ) (a : V), prod 0 (X (r • a)) ω = (r : ℂ) • prod 0 (X a) ω := fun r a => by
    rw [map_smul, ← Complex.coe_smul, map_smul, LinearMap.smul_apply]
  rw [map_sub X, map_sub X, map_sub (prod 0), LinearMap.sub_apply, h2, h2]
  simp only [map_sub, map_smul]
  linear_combination (norm := module) h1

/-- **Theorem 4.2**, first statement. Let `U` be a vertex algebra, `ω ∈ U`, and let `X : V → U` and
`A : 𝔣₄ → U` be linear maps with

`X_a(0) X_b = ½ ∂(X_{a*b} + μ⟨a,b⟩ω) + A_{D_{a,b}}`

for some `μ ∈ ℂ`. Then `∂A_D = 0` for every `D ∈ 𝔣₄`. -/
theorem transl_A_eq_zero (ω : U) (μ : ℂ) (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U)
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        A (dd (a : Albert) b)) (D : f4) : transl (A D) = 0 := by
  obtain ⟨ι, hι⟩ := exists_right_inverse
  -- `N (D ⊗ a) = X_a(0) A_D` and `M (D ⊗ a) = A_D(0) X_a`
  let N : T →ₗ[ℝ] U := TensorProduct.lift ((rprod 0).compl₁₂ X A).flip
  let M : T →ₗ[ℝ] U := TensorProduct.lift ((rprod 0).compl₁₂ A X)
  let c : ℂ → U →ₗ[ℝ] U := fun z => (LinearMap.lsmul ℂ U z).restrictScalars ℝ
  have key : c (1 / 4) ∘ₗ rtransl ∘ₗ rtransl ∘ₗ X ∘ₗ alt vmul.flip vmul +
      c (1 / 2) ∘ₗ rtransl ∘ₗ A ∘ₗ JacL +
      c (μ / 2) ∘ₗ rtransl ∘ₗ (rprod 0).flip ω ∘ₗ X ∘ₗ alt (LinearMap.lsmul ℝ V) innerV +
      N ∘ₗ alt (TensorProduct.mk ℝ f4 V) ddV = M ∘ₗ B := pair_ext fun x y z => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, alt_tmul, JacL_tmul, B_tmul, Jac]
    rw [map_sub N, map_sub A]
    exact jacobi h x y z
  have h1 := LinearMap.congr_fun key (ι D)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, nofifty_one, nofifty_two, nofifty_three,
    nofifty_four, hι, map_zero, add_zero, zero_add] at h1
  exact (smul_eq_zero.1 h1).resolve_left (by norm_num)

/-- Theorem 4.2, the step from `∂A = 0` to `U = 0`: if moreover `A_D(2) X_a = X_{Da}` and
`X_a(3) X_b = ⟨a, b⟩ 1`, then `U = 0`. By Remark 4.1 these three relations are all that is used. -/
theorem subsingleton_of_relations (ω : U) (μ : ℂ) (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U)
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        A (dd (a : Albert) b))
    (h2 : ∀ D a, prod 2 (A D) (X a) = X (act D a))
    (h3 : ∀ a b, prod 3 (X a) (X b) = ((inner ℝ a b : ℝ) : ℂ) • vac) : Subsingleton U := by
  have hX : ∀ a, X a = 0 := fun a => by
    have ha : a ∈ Submodule.span ℝ (Set.range fun p : f4 × V => act p.1 p.2) := by
      rw [span_act]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨D, c⟩, rfl⟩ := hx
      rw [← h2, prod_eq_zero_of_transl (transl_A_eq_zero ω μ X A h D) (by norm_num),
        LinearMap.zero_apply]
    | zero => exact map_zero X
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  have hv : (vac : U) = 0 := by
    have h4 := h3 wh wh
    have h5 : ((inner ℝ wh wh : ℝ) : ℂ) ≠ 0 := by
      rw [inner_table.1.2.2.2.2, Complex.ofReal_ne_zero]; norm_num
    rw [hX, map_zero, eq_comm] at h4
    exact (smul_eq_zero.1 h4).resolve_left h5
  refine ⟨fun u v => ?_⟩
  have h6 : ∀ u : U, u = 0 := fun u => by
    have h7 := vac_prod (-1) u
    rw [ite_eq_left rfl, hv, map_zero, LinearMap.zero_apply] at h7
    exact h7.symm
  rw [h6 u, h6 v]

/-! ### The statement for linear maps on the complexified modules -/

/-- The `ℂ`-bilinear extension of a real bilinear map to the complexified modules. -/
def cx {M P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup P] [Module ℝ P]
    (f : M →ₗ[ℝ] M →ₗ[ℝ] P) : (ℂ ⊗[ℝ] M) →ₗ[ℂ] (ℂ ⊗[ℝ] M) →ₗ[ℂ] (ℂ ⊗[ℝ] P) :=
  LinearMap.BilinMap.baseChange ℂ f

lemma cx_tmul {M P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup P] [Module ℝ P]
    (f : M →ₗ[ℝ] M →ₗ[ℝ] P) (z w : ℂ) (x y : M) :
    cx f (z ⊗ₜ[ℝ] x) (w ⊗ₜ[ℝ] y) = (z * w) ⊗ₜ[ℝ] f x y := rfl

/-- The `ℂ`-bilinear extension of the trace form of `V` to `ℂ ⊗ V`. -/
def innerC : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ := LinearMap.BilinForm.baseChange ℂ innerV

lemma innerC_tmul (z w : ℂ) (x y : V) :
    innerC (z ⊗ₜ[ℝ] x) (w ⊗ₜ[ℝ] y) = (inner ℝ x y : ℝ) • (z * w) := rfl

/-- The restriction of a linear map on `ℂ ⊗ M` to `M`. -/
def restr {M : Type*} [AddCommGroup M] [Module ℝ M] (f : (ℂ ⊗[ℝ] M) →ₗ[ℂ] U) : M →ₗ[ℝ] U :=
  f.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ M 1

omit [VertexAlgebra U] in
@[simp] lemma restr_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (f : (ℂ ⊗[ℝ] M) →ₗ[ℂ] U)
    (x : M) : restr f x = f (1 ⊗ₜ[ℝ] x) := rfl

/-- **Theorem 4.2**, first statement, for linear maps on the complex modules `ℂ ⊗ V` and
`ℂ ⊗ 𝔣₄`. -/
theorem transl_A_eq_zero_complex (ω : U) (μ : ℂ) (X : (ℂ ⊗[ℝ] V) →ₗ[ℂ] U)
    (A : (ℂ ⊗[ℝ] f4) →ₗ[ℂ] U)
    (h : ∀ a b, prod 0 (X a) (X b) = (1 / 2 : ℂ) • transl (X (cx vmul a b) +
      (μ * innerC a b) • ω) + A (cx ddV a b)) (D : ℂ ⊗[ℝ] f4) : transl (A D) = 0 := by
  have h1 := transl_A_eq_zero ω μ (restr X) (restr A) fun a b => by
    rw [restr_apply, restr_apply, h, cx_tmul, cx_tmul, innerC_tmul, mul_one, Complex.real_smul,
      mul_one]
    rfl
  induction D using TensorProduct.inductionOn with
  | tmul z D =>
    rw [← mul_one z, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    exact (congrArg (z • ·) (h1 D)).trans (smul_zero z)
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end Main

end

end AlbertCarrier
