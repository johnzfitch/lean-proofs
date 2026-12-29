/-
"Identity-Protected Recency Transport", Section 4, set-up for Corollaries 4.2 and 4.3: the
complexification of a finite-dimensional real inner product space.

The fibres of Section 4 are the Albert algebra and `𝔣₄ ⊗ V`, which are real spaces, while the
operators of Section 3 act on functions with values in a complex space. `Cx V` is the space of the
`x + i y` with `x, y ∈ V`. A real linear map `S` acts on it by `S (x + i y) = S x + i S y`, and
every complex linear map is `X + i Y` with real `X`, `Y`.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace RecencyTransport

noncomputable section

/-- The complexification of `V`: the pair `(x, y)` stands for `x + i y`. -/
def Cx (V : Type*) : Type _ := V × V

namespace Cx

/-- The real part. -/
def re {V : Type*} (p : Cx V) : V := p.1

/-- The imaginary part. -/
def im {V : Type*} (p : Cx V) : V := p.2

/-- `x + i y`. -/
def mk {V : Type*} (x y : V) : Cx V := (x, y)

@[simp] lemma mk_re {V : Type*} (x y : V) : (mk x y).re = x := rfl
@[simp] lemma mk_im {V : Type*} (x y : V) : (mk x y).im = y := rfl

@[ext] lemma ext {V : Type*} {p q : Cx V} (h1 : p.re = q.re) (h2 : p.im = q.im) : p = q :=
  Prod.ext h1 h2

section Module

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

instance : AddCommGroup (Cx V) := inferInstanceAs (AddCommGroup (V × V))

@[simp] lemma add_re (p q : Cx V) : (p + q).re = p.re + q.re := rfl
@[simp] lemma add_im (p q : Cx V) : (p + q).im = p.im + q.im := rfl
@[simp] lemma sub_re (p q : Cx V) : (p - q).re = p.re - q.re := rfl
@[simp] lemma sub_im (p q : Cx V) : (p - q).im = p.im - q.im := rfl
@[simp] lemma zero_re : (0 : Cx V).re = 0 := rfl
@[simp] lemma zero_im : (0 : Cx V).im = 0 := rfl

variable [Module ℝ V] [Module ℝ W]

instance : SMul ℂ (Cx V) :=
  ⟨fun c p => mk (c.re • p.re - c.im • p.im) (c.re • p.im + c.im • p.re)⟩

@[simp] lemma smul_re (c : ℂ) (p : Cx V) : (c • p).re = c.re • p.re - c.im • p.im := rfl
@[simp] lemma smul_im (c : ℂ) (p : Cx V) : (c • p).im = c.re • p.im + c.im • p.re := rfl

instance : Module ℂ (Cx V) where
  one_smul p := by ext <;> simp
  mul_smul c d p := by ext <;> simp <;> module
  smul_zero c := by ext <;> simp
  smul_add c p q := by ext <;> simp <;> module
  add_smul c d p := by ext <;> simp <;> module
  zero_smul p := by ext <;> simp

@[simp] lemma real_smul_re (r : ℝ) (p : Cx V) : (r • p).re = r • p.re := by
  rw [← Complex.coe_smul, smul_re]; simp

@[simp] lemma real_smul_im (r : ℝ) (p : Cx V) : (r • p).im = r • p.im := by
  rw [← Complex.coe_smul, smul_im]; simp

/-- The real part as a real linear map. -/
def reL : Cx V →ₗ[ℝ] V where
  toFun := re
  map_add' _ _ := rfl
  map_smul' := real_smul_re

/-- The imaginary part as a real linear map. -/
def imL : Cx V →ₗ[ℝ] V where
  toFun := im
  map_add' _ _ := rfl
  map_smul' := real_smul_im

/-- The inclusion `V → Cx V`. -/
def incl : V →ₗ[ℝ] Cx V where
  toFun x := mk x 0
  map_add' _ _ := ext rfl (add_zero 0).symm
  map_smul' r x := by ext <;> simp

@[simp] lemma incl_re (x : V) : (incl x).re = x := rfl
@[simp] lemma incl_im (x : V) : (incl x).im = 0 := rfl

lemma eq_incl (p : Cx V) : p = incl p.re + Complex.I • incl p.im := by ext <;> simp

instance [FiniteDimensional ℝ V] : FiniteDimensional ℂ (Cx V) := by
  have h : FiniteDimensional ℝ (Cx V) :=
    Module.Finite.of_injective ((reL (V := V)).prod imL) fun p q h =>
      ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (Cx V)

/-- The complex linear extension of a real linear map. -/
def map (S : V →ₗ[ℝ] W) : Cx V →ₗ[ℂ] Cx W where
  toFun p := mk (S p.re) (S p.im)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

@[simp] lemma map_re (S : V →ₗ[ℝ] W) (p : Cx V) : (map S p).re = S p.re := rfl
@[simp] lemma map_im (S : V →ₗ[ℝ] W) (p : Cx V) : (map S p).im = S p.im := rfl

lemma mem_range_map {S : V →ₗ[ℝ] W} {p : Cx W} :
    p ∈ LinearMap.range (map S) ↔ p.re ∈ LinearMap.range S ∧ p.im ∈ LinearMap.range S := by
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨mk x y, ext hx hy⟩

/-- `X` in `Φ = X + i Y`. -/
def reP (Φ : Cx V →ₗ[ℂ] Cx W) : V →ₗ[ℝ] W := reL ∘ₗ Φ.restrictScalars ℝ ∘ₗ incl

/-- `Y` in `Φ = X + i Y`. -/
def imP (Φ : Cx V →ₗ[ℂ] Cx W) : V →ₗ[ℝ] W := imL ∘ₗ Φ.restrictScalars ℝ ∘ₗ incl

lemma reP_apply (Φ : Cx V →ₗ[ℂ] Cx W) (x : V) : reP Φ x = (Φ (incl x)).re := rfl
lemma imP_apply (Φ : Cx V →ₗ[ℂ] Cx W) (x : V) : imP Φ x = (Φ (incl x)).im := rfl

/-- Every complex linear map is `X + i Y` with real `X`, `Y`. -/
theorem eq_reP_add_imP (Φ : Cx V →ₗ[ℂ] Cx W) (p : Cx V) :
    Φ p = map (reP Φ) p + Complex.I • map (imP Φ) p := by
  conv_lhs => rw [eq_incl p, map_add, map_smul]
  ext <;> simp [reP_apply, imP_apply, add_comm]

end Module

/-! ### The inner product -/

section Inner

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- `⟨x + i y, x' + i y'⟩ = ⟨x, x'⟩ + ⟨y, y'⟩ + i (⟨x, y'⟩ - ⟨y, x'⟩)`. -/
@[instance_reducible] def core (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    InnerProductSpace.Core ℂ (Cx V) where
  inner p q := ⟨inner ℝ p.re q.re + inner ℝ p.im q.im, inner ℝ p.re q.im - inner ℝ p.im q.re⟩
  conj_inner_symm p q := by
    apply Complex.ext <;>
      simp [real_inner_comm p.re, real_inner_comm p.im]
  re_inner_nonneg p := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  add_left p q s := by
    apply Complex.ext <;> simp [inner_add_left] <;> ring
  smul_left p q c := by
    apply Complex.ext <;>
      simp [inner_add_left, inner_sub_left, inner_smul_left] <;> ring
  definite p h := by
    have h1 : (inner ℝ p.re p.re : ℝ) + inner ℝ p.im p.im = 0 := congrArg Complex.re h
    have h2 := real_inner_self_nonneg (x := p.re)
    have h3 := real_inner_self_nonneg (x := p.im)
    have h4 : (inner ℝ p.re p.re : ℝ) = 0 := by linarith
    have h5 : (inner ℝ p.im p.im : ℝ) = 0 := by linarith
    exact ext (inner_self_eq_zero.1 h4) (inner_self_eq_zero.1 h5)

instance : NormedAddCommGroup (Cx V) :=
  letI := core V
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (Cx V) := InnerProductSpace.ofCore (core V).toCore

lemma inner_def (p q : Cx V) : inner ℂ p q =
    (⟨inner ℝ p.re q.re + inner ℝ p.im q.im, inner ℝ p.re q.im - inner ℝ p.im q.re⟩ : ℂ) := rfl

/-- The inclusion `V → Cx V` preserves the inner product. -/
lemma inner_incl (x y : V) : inner ℂ (incl x) (incl y) = ((inner ℝ x y : ℝ) : ℂ) := by
  rw [inner_def]
  apply Complex.ext <;> simp

/-- The extension of a symmetric map is symmetric. -/
lemma map_symm {S : V →ₗ[ℝ] V} (hS : S.IsSymmetric) : (map S).IsSymmetric := fun p q => by
  have h : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y) := hS
  rw [inner_def, inner_def]
  simp only [map_re, map_im, h]

variable [FiniteDimensional ℝ V]

/-- The extension of a real linear map, as a continuous linear map. -/
def lift (S : V →ₗ[ℝ] V) : Cx V →L[ℂ] Cx V := LinearMap.toContinuousLinearMap (map S)

lemma lift_apply (S : V →ₗ[ℝ] V) (p : Cx V) : lift S p = mk (S p.re) (S p.im) := rfl
@[simp] lemma lift_re (S : V →ₗ[ℝ] V) (p : Cx V) : (lift S p).re = S p.re := rfl
@[simp] lemma lift_im (S : V →ₗ[ℝ] V) (p : Cx V) : (lift S p).im = S p.im := rfl

/-- If the extension of `S` is a scalar, then `S` is a scalar. -/
lemma lift_ne_smul {S : V →ₗ[ℝ] V} {x y : V} (hx : S x = x) (hx0 : x ≠ 0) (hy : S y = 0)
    (hy0 : y ≠ 0) (c : ℂ) : lift S ≠ c • 1 := fun h => by
  have h1 := congrArg (fun Q : Cx V →L[ℂ] Cx V => Q (incl x)) h
  have h2 := congrArg (fun Q : Cx V →L[ℂ] Cx V => Q (incl y)) h
  have h3 : incl x = c • incl x := by
    refine Eq.trans ?_ h1
    ext <;> simp [hx]
  have h4 : 0 = c • incl y := by
    refine Eq.trans ?_ h2
    ext <;> simp [hy]
  have h5 : incl y ≠ 0 := fun h => hy0 (congrArg re h)
  rcases smul_eq_zero.1 h4.symm with rfl | h6
  · rw [zero_smul] at h3; exact hx0 (congrArg re h3)
  · exact h5 h6

end Inner

end Cx

end

end RecencyTransport
