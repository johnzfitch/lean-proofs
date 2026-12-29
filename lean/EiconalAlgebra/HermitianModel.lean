/-
"Eiconal Algebras in Dimension Twenty-Six", Example 5.1, first model: the eiconal algebra on the
trace-zero hermitian `3 × 3` matrices over a composition algebra. This file constructs it from an
abstract composition and shows that it is nondegenerate with `ρ = 0`. The octonions and the other
compositions are in `Octonions.lean`, the comparison with matrices in `AlbertModel.lean`.

A symmetric composition `P` on a space `C` with form `n` is a bilinear product with
`n(P(x,y), z) = n(x, P(y,z))` and `P(P(x,y),x) = P(x,P(y,x)) = n(x,x) y`; for the octonions
`P(x,y)` is the conjugate of `xy`. In coordinates `(a, b, c; x₁, x₂, x₃)` for the hermitian matrix
with rows `(a, x₃, x̄₂)`, `(x̄₃, b, x₁)`, `(x₂, x̄₁, c)` the identities of an eiconal algebra follow
from these three rules. That `ρ = 0` is read off from the idempotent vector `(2, -1, -1; 0, 0, 0)`.
-/
import EiconalAlgebra.TraceVector
import EiconalAlgebra.Idempotents

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

/-- A symmetric composition on `C`: a symmetric form `n` and a product `P` with
`n(P(x,y), z) = n(x, P(y,z))` and `P(P(x,y),x) = P(x,P(y,x)) = n(x,x) y`. -/
structure SymComp (k C : Type*) [Field k] [AddCommGroup C] [Module k C] where
  /-- the bilinear form of the norm, with `n x x` the norm of `x` -/
  n : LinearMap.BilinForm k C
  /-- the product -/
  P : C →ₗ[k] C →ₗ[k] C
  symm : ∀ x y, n x y = n y x
  cyc : ∀ x y z, n (P x y) z = n x (P y z)
  left : ∀ x y, P (P x y) x = n x x • y
  right : ∀ x y, P x (P y x) = n x x • y

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [CharZero k]

omit [CharZero k] in
/-- `n(P(x,y), z) = n(y, P(z,x))`. -/
lemma SymComp.rot (S : SymComp k C) (x y z : C) : S.n (S.P x y) z = S.n y (S.P z x) := by
  rw [S.cyc, S.symm, S.cyc]

section Model

variable (S : SymComp k C)

/-- The form of the hermitian model, `aa' + bb' + cc' + 2 ∑ n(xᵢ, xᵢ')` with `c = -a-b`: the trace
form of hermitian matrices with trace zero. -/
def hermForm : LinearMap.BilinForm k (k × k × C × C × C) :=
  LinearMap.mk₂ k (fun x y => x.1 * y.1 + x.2.1 * y.2.1 + (x.1 + x.2.1) * (y.1 + y.2.1) +
      2 * (S.n x.2.2.1 y.2.2.1 + S.n x.2.2.2.1 y.2.2.2.1 + S.n x.2.2.2.2 y.2.2.2.2))
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun a x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun a x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

omit [CharZero k] in
lemma hermForm_apply (x y : k × k × C × C × C) : hermForm S x y =
    x.1 * y.1 + x.2.1 * y.2.1 + (x.1 + x.2.1) * (y.1 + y.2.1) +
      2 * (S.n x.2.2.1 y.2.2.1 + S.n x.2.2.2.1 y.2.2.2.1 + S.n x.2.2.2.2 y.2.2.2.2) := rfl

/-- The product of the hermitian model: the trace-zero part of the Jordan product. -/
def hermMul : (k × k × C × C × C) →ₗ[k] (k × k × C × C × C) →ₗ[k] (k × k × C × C × C) :=
  LinearMap.mk₂ k (fun x y =>
      (x.1 * y.1 + S.n x.2.2.2.1 y.2.2.2.1 + S.n x.2.2.2.2 y.2.2.2.2 - 3⁻¹ * hermForm S x y,
        x.2.1 * y.2.1 + S.n x.2.2.1 y.2.2.1 + S.n x.2.2.2.2 y.2.2.2.2 - 3⁻¹ * hermForm S x y,
        (2⁻¹ : k) • (S.P x.2.2.2.1 y.2.2.2.2 + S.P y.2.2.2.1 x.2.2.2.2 -
          x.1 • y.2.2.1 - y.1 • x.2.2.1),
        (2⁻¹ : k) • (S.P x.2.2.2.2 y.2.2.1 + S.P y.2.2.2.2 x.2.2.1 -
          x.2.1 • y.2.2.2.1 - y.2.1 • x.2.2.2.1),
        (2⁻¹ : k) • (S.P x.2.2.1 y.2.2.2.1 + S.P y.2.2.1 x.2.2.2.1 +
          (x.1 + x.2.1) • y.2.2.2.2 + (y.1 + y.2.1) • x.2.2.2.2)))
    (fun x x' y => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      · ring
      · ring
      all_goals module)
    (fun a x y => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      · ring
      · ring
      all_goals module)
    (fun x y y' => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      · ring
      · ring
      all_goals module)
    (fun a x y => by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      · ring
      · ring
      all_goals module)

lemma hermMul_apply (x y : k × k × C × C × C) : hermMul S x y =
    (x.1 * y.1 + S.n x.2.2.2.1 y.2.2.2.1 + S.n x.2.2.2.2 y.2.2.2.2 - 3⁻¹ * hermForm S x y,
      x.2.1 * y.2.1 + S.n x.2.2.1 y.2.2.1 + S.n x.2.2.2.2 y.2.2.2.2 - 3⁻¹ * hermForm S x y,
      (2⁻¹ : k) • (S.P x.2.2.2.1 y.2.2.2.2 + S.P y.2.2.2.1 x.2.2.2.2 -
        x.1 • y.2.2.1 - y.1 • x.2.2.1),
      (2⁻¹ : k) • (S.P x.2.2.2.2 y.2.2.1 + S.P y.2.2.2.2 x.2.2.1 -
        x.2.1 • y.2.2.2.1 - y.2.1 • x.2.2.2.1),
      (2⁻¹ : k) • (S.P x.2.2.1 y.2.2.2.1 + S.P y.2.2.1 x.2.2.2.1 +
        (x.1 + x.2.1) • y.2.2.2.2 + (y.1 + y.2.1) • x.2.2.2.2)) := rfl

/-- The hermitian model: the eiconal algebra on the trace-zero hermitian `3 × 3` matrices with
entries in `C`. -/
def hermModel : EiconalAlgebra k (k × k × C × C × C) where
  B := hermForm S
  mul := hermMul S
  symm x y := by
    rw [hermForm_apply, hermForm_apply, S.symm x.2.2.1, S.symm x.2.2.2.1, S.symm x.2.2.2.2]; ring
  comm x y := by
    have h : hermForm S x y = hermForm S y x := by
      rw [hermForm_apply, hermForm_apply, S.symm x.2.2.1, S.symm x.2.2.2.1, S.symm x.2.2.2.2]
      ring
    rw [hermMul_apply, hermMul_apply, h, S.symm x.2.2.1, S.symm x.2.2.2.1, S.symm x.2.2.2.2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp only; ring
    · simp only; ring
    all_goals simp only; module
  assoc_form x y z := by
    obtain ⟨a, b, x1, x2, x3⟩ := x
    obtain ⟨a', b', y1, y2, y3⟩ := y
    obtain ⟨a'', b'', z1, z2, z3⟩ := z
    have h1 := S.cyc x2 y3 z1
    have h2 := S.rot y2 x3 z1
    have h3 := S.cyc x3 y1 z2
    have h4 := S.rot y3 x1 z2
    have h5 := S.cyc x1 y2 z3
    have h6 := S.rot y1 x2 z3
    simp only [hermMul_apply, hermForm_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination h1 + h2 + h3 + h4 + h5 + h6
  eiconal x := by
    obtain ⟨a, b, x1, x2, x3⟩ := x
    have h1 : S.n x2 (S.P x3 x1) = S.n x1 (S.P x2 x3) := by rw [← S.cyc, S.symm]
    have h2 : S.n x3 (S.P x1 x2) = S.n x1 (S.P x2 x3) := by rw [← S.cyc, S.rot]
    simp only [hermMul_apply, hermForm_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, S.left, S.right, h1, h2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp only [Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    all_goals simp only [Prod.smul_fst, Prod.smul_snd]; module

/-- The hermitian model is nondegenerate if the norm is. -/
theorem hermModel_nondegenerate (hn : S.n.Nondegenerate) : (hermModel S).B.Nondegenerate := by
  have h2 : (2 : k) ≠ 0 := two_ne
  have key : ∀ x, (∀ y, hermForm S x y = 0) → x = 0 := by
    rintro ⟨a, b, x1, x2, x3⟩ h
    have e1 : a * 1 + (a + b) * 1 = 0 := by simpa [hermForm_apply] using h (1, 0, 0, 0, 0)
    have e2 : b * 1 + (a + b) * 1 = 0 := by simpa [hermForm_apply] using h (0, 1, 0, 0, 0)
    have ha : a = 0 := by linear_combination (2 / 3 : k) * e1 - (1 / 3 : k) * e2
    have hb : b = 0 := by linear_combination (2 / 3 : k) * e2 - (1 / 3 : k) * e1
    have h1 : x1 = 0 := hn.1 _ fun y => by
      simpa [hermForm_apply, h2] using h (0, 0, y, 0, 0)
    have h3 : x2 = 0 := hn.1 _ fun y => by
      simpa [hermForm_apply, h2] using h (0, 0, 0, y, 0)
    have h4 : x3 = 0 := hn.1 _ fun y => by
      simpa [hermForm_apply, h2] using h (0, 0, 0, 0, y)
    rw [ha, hb, h1, h3, h4]; rfl
  exact ⟨key, fun y hy => key y fun x => by
    change (hermModel S).B y x = 0
    rw [(hermModel S).symm]; exact hy x⟩

variable [FiniteDimensional k C]

omit [CharZero k] in
theorem finrank_hermModel : finrank k (k × k × C × C × C) = 3 * finrank k C + 2 := by
  simp only [Module.finrank_prod, Module.finrank_self]; ring

/-- For the hermitian model `ρ = 0`, if `C ≠ 0`. -/
theorem hermModel_rho [Nontrivial C] (hn : S.n.Nondegenerate) :
    (hermModel S).rho (hermModel_nondegenerate S hn) = 0 := by
  by_contra hr
  let w : k × k × C × C × C := (2, -1, 0, 0, 0)
  have hw : IsIdem (hermModel S) w := by
    refine ⟨fun h => two_ne (k := k) (congrArg Prod.fst h), ?_⟩
    change hermMul S w w = w
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp [w, hermMul_apply, hermForm_apply]; norm_num
    · simp [w, hermMul_apply, hermForm_apply]; norm_num
    all_goals simp [w, hermMul_apply]
  have hd := finrank_hermModel (k := k) (C := C)
  have hC : 0 < finrank k C := Module.finrank_pos
  obtain ⟨x, hx⟩ := exists_ne (0 : C)
  -- a vector in `V_½(w)` and two independent vectors in `V_{-1}(w)`
  have h1 : ((0, 0, 0, x, 0) : k × k × C × C × C) ∈ half (hermModel S) w := by
    rw [mem_half]
    change hermMul S w _ = _
    simp [w, hermMul_apply, hermForm_apply]
  have h2 : ((0, 0, x, 0, 0) : k × k × C × C × C) ∈ neg (hermModel S) w := by
    rw [mem_neg]
    change hermMul S w _ = _
    simp [w, hermMul_apply, hermForm_apply]
  have h3 : ((0, 1, 0, 0, 0) : k × k × C × C × C) ∈ neg (hermModel S) w := by
    rw [mem_neg]
    change hermMul S w _ = _
    simp [w, hermMul_apply, hermForm_apply]
    norm_num
  have e1 := hw.finrank_half
  have e2 := hw.finrank_neg
  rw [← form_rho (hermModel_nondegenerate S hn)] at e1 e2
  rcases hw.form_rho_cases (hermModel_nondegenerate S hn) (by omega) hr with h | h
  · rw [h] at e1
    have e3 : finrank k (half (hermModel S) w) = 0 := by
      have : (finrank k (half (hermModel S) w) : k) = ((0 : ℕ) : k) := by rw [e1]; simp
      exact Nat.cast_injective this
    rw [Submodule.finrank_eq_zero] at e3
    rw [e3, Submodule.mem_bot] at h1
    exact hx (congrArg (fun z => z.2.2.2.1) h1)
  · rw [h] at e2
    have e3 : finrank k (neg (hermModel S) w) = 1 := by
      have : (finrank k (neg (hermModel S) w) : k) = ((1 : ℕ) : k) := by
        rw [e2]; push_cast; ring
      exact Nat.cast_injective this
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, h3⟩ : neg (hermModel S) w)
      (fun h => one_ne_zero (congrArg
        (fun z : neg (hermModel S) w => (z : k × k × C × C × C).2.1) h))).1 e3 ⟨_, h2⟩
    have h4 := congrArg (fun z : neg (hermModel S) w => (z : k × k × C × C × C).2.2.1) ht
    exact hx (by simpa using h4.symm)

end Model

end EiconalAlgebra
