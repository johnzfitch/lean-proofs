/-
"The Triple Coincidence at c = 26", Section 8.6, for the proof of Theorem 8.4 that is given in this
library: when a subalgebra of the polynomial ring on `ℝ^σ` contains a given homogeneous polynomial
(`mem_of_fibres` in `SphereProjection.lean`). This file has the two general statements that the
proof uses.

Let `A` contain `|x|²` and be closed under the Laplace operator and under taking homogeneous
parts. If a homogeneous polynomial `h`, multiplied with some homogeneous element of `A` that is not
zero, is constant on the common level sets of `A`, then `h ∈ A`. For the proof let `a` be the
orthogonal projection of `h` to the elements of `A` of the same degree, for the scalar product
`B(f, g) = ∫ f g` over the unit sphere. The spherical Laplace operator is symmetric for `B` and
preserves `A`, and its eigenvalues for different degrees are different, so `h - a` is orthogonal to
all of `A` (`orthogonal_of_filtration`). By the theorem of Stone and Weierstrass it is orthogonal to
a multiple of itself, so `h = a`.
-/
import TripleCoincidence.SphereMean
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace TripleCoincidence

open MvPolynomial MeasureTheory Metric

/-! ### The theorem of Stone and Weierstrass without separation of points -/

/-- A continuous function on a compact space that is constant on the common level sets of a
subalgebra is a uniform limit of elements of the subalgebra. -/
theorem mem_closure_of_fibres {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    (A : Subalgebra ℝ C(Q, ℝ)) {f : C(Q, ℝ)}
    (h : ∀ x y, (∀ a ∈ A, a x = a y) → f x = f y) : f ∈ A.topologicalClosure := by
  -- the image of the map `x ↦ (a(x))_{a ∈ A}`
  let e : Q → A → ℝ := fun x a => a.1 x
  have he : Continuous e := continuous_pi fun a => a.1.continuous
  let R := Set.range e
  have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_range he)
  let e' : C(Q, R) := ⟨Set.rangeFactorization e, he.subtype_mk _⟩
  have hs : Function.Surjective e' := Set.rangeFactorization_surjective
  have hq : Topology.IsQuotientMap e' :=
    e'.continuous.isClosedMap.isQuotientMap e'.continuous hs
  have hf : ∀ x, f (Function.surjInv hs (e' x)) = f x := fun x => h _ _ fun a ha => by
    have := congrArg Subtype.val (Function.surjInv_eq hs (e' x))
    exact congrFun this ⟨a, ha⟩
  let f' : C(R, ℝ) := ⟨fun y => f (Function.surjInv hs y), hq.continuous_iff.2 (by
    refine f.continuous.congr fun x => ?_
    exact (hf x).symm)⟩
  let c : C(R, ℝ) →ₐ[ℝ] C(Q, ℝ) := ContinuousMap.compRightAlgHom ℝ ℝ e'
  have h1 : f = c f' := ContinuousMap.ext fun x => (hf x).symm
  have h2 : (A.comap c).SeparatesPoints := fun y y' hy => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 fun hh => hy (Subtype.ext hh)
    let E : C(R, ℝ) := ⟨fun y => y.1 a, (continuous_apply a).comp continuous_subtype_val⟩
    refine ⟨E, ⟨E, ?_, rfl⟩, ha⟩
    have : c E = a.1 := ContinuousMap.ext fun x => rfl
    change c E ∈ A
    rw [this]; exact a.2
  have h3 := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ h2 f'
  rw [h1]
  have h4 : Continuous c := ContinuousMap.continuous_precomp e'
  exact map_mem_closure h4 h3 fun u hu => hu

/-! ### Orthogonality in a filtration -/

/-- Let `D` be symmetric for the form `B` and act on the quotients `F n / F (n - 1)` of a filtration
by different scalars. If `u ∈ F m` is orthogonal to `A ∩ F m`, for a subspace `A` that `D`
preserves, then `u` is orthogonal to `A ∩ F n` for all `n`. -/
theorem orthogonal_of_filtration {P : Type*} [AddCommGroup P] [Module ℝ P] (F : ℕ → Submodule ℝ P)
    (A : Submodule ℝ P) (D : Module.End ℝ P) (B : P →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (hB : ∀ f g, B (D f) g = B f (D g)) (hA : ∀ f ∈ A, D f ∈ A) (l : ℕ → ℝ)
    (hl : Function.Injective l) (hF : Monotone F) (h0 : ∀ f ∈ F 0, D f = l 0 • f)
    (h1 : ∀ n, ∀ f ∈ F (n + 1), D f - l (n + 1) • f ∈ F n) {m : ℕ} {u : P} (hu : u ∈ F m)
    (huA : ∀ f ∈ A, f ∈ F m → B u f = 0) (n : ℕ) : ∀ f ∈ A, f ∈ F n → B u f = 0 := by
  -- symmetry and invariance for polynomials in `D`
  have sB : ∀ (p : Polynomial ℝ) f g, B (p.aeval D f) g = B f (p.aeval D g) := by
    intro p
    induction p using Polynomial.induction_on with
    | C r => intro f g; simp [Module.algebraMap_end_apply]
    | add p q hp hq => intro f g; simp [hp, hq]
    | monomial n r h =>
      intro f g
      have e : Polynomial.aeval D (Polynomial.C r * Polynomial.X ^ (n + 1)) =
          Polynomial.aeval D (Polynomial.C r * Polynomial.X ^ n) * D := by
        rw [pow_succ, ← mul_assoc, _root_.map_mul, Polynomial.aeval_X]
      have e' : Polynomial.aeval D (Polynomial.C r * Polynomial.X ^ (n + 1)) =
          D * Polynomial.aeval D (Polynomial.C r * Polynomial.X ^ n) := by
        rw [pow_succ', ← mul_assoc, mul_comm (Polynomial.C r), mul_assoc, _root_.map_mul,
          Polynomial.aeval_X]
      rw [e, Module.End.mul_apply, h, hB, ← Module.End.mul_apply, ← e', e]
  have sW : ∀ (W : Submodule ℝ P), (∀ f ∈ W, D f ∈ W) → ∀ (p : Polynomial ℝ), ∀ f ∈ W,
      p.aeval D f ∈ W := by
    intro W hW p
    induction p using Polynomial.induction_on with
    | C r => intro f hf; simpa [Module.algebraMap_end_apply] using W.smul_mem r hf
    | add p q hp hq => intro f hf; simpa using W.add_mem (hp f hf) (hq f hf)
    | monomial n r h =>
      intro f hf
      rw [pow_succ, ← mul_assoc, _root_.map_mul, Polynomial.aeval_X, Module.End.mul_apply]
      exact h _ (hW f hf)
  have DF : ∀ n, ∀ f ∈ F n, D f ∈ F n := by
    rintro (- | n) f hf
    · rw [h0 f hf]; exact (F 0).smul_mem _ hf
    · have := (F (n + 1)).add_mem (hF (Nat.le_succ n) (h1 n f hf))
        ((F (n + 1)).smul_mem (l (n + 1)) hf)
      rwa [sub_add_cancel] at this
  -- a polynomial in `D` that is zero on `F m`
  have kill : ∀ m, ∀ f ∈ F m,
      (∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (l i))).aeval D f = 0 := by
    intro m
    induction m with
    | zero =>
      intro f hf
      simp [h0 f hf, Module.algebraMap_end_apply]
    | succ m ih =>
      intro f hf
      rw [Finset.prod_range_succ, _root_.map_mul, Module.End.mul_apply]
      refine ih _ ?_
      have := h1 m f hf
      simpa [Module.algebraMap_end_apply] using this
  set p := ∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (l i)) with hp
  induction n with
  | zero => exact fun f hf hf0 => huA f hf (hF (Nat.zero_le m) hf0)
  | succ n ih =>
    intro f hf hfn
    rcases Nat.lt_or_ge m (n + 1) with hmn | hmn
    · obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := l (n + 1)) (p := p)
      have e1 : p.aeval D f - p.eval (l (n + 1)) • f = q.aeval D (D f - l (n + 1) • f) := by
        have := congrArg (fun r => Polynomial.aeval D r f) hq
        rw [mul_comm] at this
        simpa [Module.algebraMap_end_apply] using this
      have e2 : B u (q.aeval D (D f - l (n + 1) • f)) = 0 :=
        ih _ (sW A hA q _ (A.sub_mem (hA f hf) (A.smul_mem _ hf))) (sW _ (DF n) q _ (h1 n f hfn))
      rw [← e1, _root_.map_sub, ← sB, kill m u hu, _root_.map_zero, LinearMap.zero_apply, zero_sub,
        neg_eq_zero, _root_.map_smul, smul_eq_mul] at e2
      refine (mul_eq_zero.1 e2).resolve_left ?_
      rw [hp, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun h => by have := hl h; have := Finset.mem_range.1 hi; omega
    · exact huA f hf (hF hmn hfn)

end TripleCoincidence
