/-
"The Triple Coincidence at c = 26", Section 8.6, for the proof of Theorem 8.4 that is given in this
library: when a subalgebra of the polynomial ring on `ℝ^σ` contains a given homogeneous polynomial
(`mem_of_fibres`). The idea of the proof is in `SphereAlgebra.lean`.
-/
import TripleCoincidence.SphereAlgebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

namespace TripleCoincidence

open MvPolynomial MeasureTheory Metric

variable {σ : Type*} [Fintype σ]

/-! ### The Laplace operator and the Euler operator -/

/-- The polynomial `|x|²`. -/
noncomputable def rad (σ : Type*) [Fintype σ] : MvPolynomial σ ℝ := ∑ i, X i ^ 2

/-- The Laplace operator. -/
noncomputable def lapl : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

/-- The Euler operator. -/
noncomputable def euler : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  ∑ i, LinearMap.mulLeft ℝ (X i) ∘ₗ (pderiv i).toLinearMap

lemma lapl_apply (f : MvPolynomial σ ℝ) : lapl f = ∑ i, pderiv i (pderiv i f) := by
  rw [lapl, LinearMap.sum_apply]; rfl

lemma euler_apply (f : MvPolynomial σ ℝ) : euler f = ∑ i, X i * pderiv i f := by
  rw [euler, LinearMap.sum_apply]; rfl

lemma euler_homogeneous {f : MvPolynomial σ ℝ} {n : ℕ} (hf : f.IsHomogeneous n) :
    euler f = (n : ℝ) • f := by
  rw [euler_apply, hf.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

/-- The spherical Laplace operator, up to a multiple of `|x|² - 1`. -/
noncomputable def sphL (σ : Type*) [Fintype σ] : Module.End ℝ (MvPolynomial σ ℝ) :=
  lapl - (euler ∘ₗ euler + ((Fintype.card σ : ℝ) - 2) • euler)

lemma sphL_apply (f : MvPolynomial σ ℝ) :
    sphL σ f = lapl f - (euler (euler f) + ((Fintype.card σ : ℝ) - 2) • euler f) := rfl

/-- The sum of the squares of the infinitesimal rotations. -/
lemma sum_ang (f : MvPolynomial σ ℝ) : ∑ a, ∑ b, ang a b (ang a b f) =
    (2 : ℝ) • (rad σ * lapl f - (euler (euler f) + ((Fintype.card σ : ℝ) - 2) • euler f)) := by
  classical
  have e1 : ∀ a b, ang a b (ang a b f) =
      X a ^ 2 * pderiv b (pderiv b f) + X b ^ 2 * pderiv a (pderiv a f) -
        2 * (X a * (X b * pderiv a (pderiv b f))) - X a * pderiv a f - X b * pderiv b f +
        if a = b then 2 * (X a * pderiv a f) else 0 := fun a b => by
    simp only [ang_apply, _root_.map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul]
    rw [pderiv_comm b a f]
    by_cases h : a = b
    · subst h; simp; ring
    · simp [h, Ne.symm h]; ring
  have e2 : euler (euler f) = euler f + ∑ a, ∑ b, X a * (X b * pderiv a (pderiv b f)) := by
    rw [euler_apply, euler_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [_root_.map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_add]
    rw [add_comm]
    congr 1
    simp [Pi.single_apply]
  have e3 : ∑ a : σ, ∑ _b : σ, X a * pderiv a f = (Fintype.card σ : ℝ) • euler f := by
    simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, ← euler_apply,
      Nat.cast_smul_eq_nsmul]
  have e4 : ∑ _a : σ, ∑ b : σ, X b * pderiv b f = (Fintype.card σ : ℝ) • euler f := by
    simp only [Finset.sum_const, Finset.card_univ, ← euler_apply, Nat.cast_smul_eq_nsmul]
  have e5 : ∑ a : σ, ∑ b : σ, X a ^ 2 * pderiv b (pderiv b f) = rad σ * lapl f := by
    rw [rad, lapl_apply, Finset.sum_mul_sum]
  have e6 : ∑ a : σ, ∑ b : σ, X b ^ 2 * pderiv a (pderiv a f) = rad σ * lapl f := by
    rw [Finset.sum_comm, e5]
  have e7 : ∑ a : σ, ∑ b : σ, 2 * (X a * (X b * pderiv a (pderiv b f))) =
      2 * ∑ a, ∑ b, X a * (X b * pderiv a (pderiv b f)) := by
    simp only [Finset.mul_sum]
  have e8 : ∑ a : σ, 2 * (X a * pderiv a f) = 2 * euler f := by
    rw [← Finset.mul_sum, euler_apply]
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [e3, e4, e5, e6, e7, e8, e2]
  simp only [Algebra.smul_def, _root_.map_sub, _root_.map_ofNat]
  ring

/-! ### The scalar product of polynomials on the sphere -/

lemma evS_rad : evS (rad σ) = 1 := ContinuousMap.ext fun x => by
  rw [evS_apply, rad, _root_.map_sum]
  simp only [_root_.map_pow, eval_X]
  rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 x.2]; norm_num

/-- The integral over the sphere as a linear map. -/
noncomputable def meanL (σ : Type*) [Fintype σ] : C(Sph σ, ℝ) →ₗ[ℝ] ℝ where
  toFun := mean
  map_add' u v := integral_add (integrable_cont u) (integrable_cont v)
  map_smul' r _ := integral_const_mul r _

lemma continuous_mean : Continuous (meanL σ) :=
  AddMonoidHomClass.continuous_of_bound (meanL σ) ((surf σ).real Set.univ) fun u => by
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x =>
      ContinuousMap.norm_coe_le_norm u x)).trans ?_
    rw [mul_comm]

/-- The scalar product `∫ f g` over the sphere. -/
noncomputable def pair (σ : Type*) [Fintype σ] :
    MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => meanL σ (evS (f * g)))
    (fun f f' g => by rw [add_mul, _root_.map_add, _root_.map_add])
    (fun r f g => by rw [smul_mul_assoc, _root_.map_smul, _root_.map_smul])
    (fun f g g' => by rw [mul_add, _root_.map_add, _root_.map_add])
    (fun r f g => by rw [mul_smul_comm, _root_.map_smul, _root_.map_smul])

lemma pair_apply (f g : MvPolynomial σ ℝ) : pair σ f g = meanL σ (evS (f * g)) := rfl

lemma pair_ang (a b : σ) (f g : MvPolynomial σ ℝ) :
    pair σ (ang a b f) g = -pair σ f (ang a b g) := by
  have h := mean_ang a b (f * g)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, _root_.map_add] at h
  have h1 := (meanL σ).map_add (evS (f * ang a b g)) (evS (g * ang a b f))
  rw [show meanL σ (evS (f * ang a b g) + evS (g * ang a b f)) = 0 from h] at h1
  rw [pair_apply, pair_apply, mul_comm (ang a b f)]
  linarith

/-- The spherical Laplace operator is symmetric. -/
lemma pair_sphL (f g : MvPolynomial σ ℝ) : pair σ (sphL σ f) g = pair σ f (sphL σ g) := by
  have e : ∀ f g, 2 * pair σ (sphL σ f) g = ∑ a, ∑ b, pair σ (ang a b (ang a b f)) g := by
    intro f g
    have h1 : evS (sphL σ f * g) = evS ((rad σ * lapl f -
        (euler (euler f) + ((Fintype.card σ : ℝ) - 2) • euler f)) * g) := by
      rw [sphL_apply, _root_.map_mul, _root_.map_mul, _root_.map_sub, _root_.map_sub,
        _root_.map_mul, evS_rad, one_mul]
    rw [pair_apply, h1, ← pair_apply, ← smul_eq_mul, ← LinearMap.smul_apply, ← _root_.map_smul,
      ← sum_ang]
    simp only [_root_.map_sum, LinearMap.sum_apply]
  have h2 : 2 * pair σ (sphL σ f) g = 2 * pair σ f (sphL σ g) := by
    have hs : ∀ f g, pair σ f g = pair σ g f := fun f g => by
      rw [pair_apply, pair_apply, mul_comm]
    rw [hs f, e, e]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pair_ang, pair_ang, neg_neg, hs]
  linarith

/-! ### Homogeneous polynomials -/

omit [Fintype σ] in
lemma eval_smul_homogeneous [Finite σ] {f : MvPolynomial σ ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    (r : ℝ) (x : σ → ℝ) : eval (fun i => r * x i) f = r ^ n * eval x f := by
  have := Fintype.ofFinite σ
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.1 hd) (hf.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [h1]; ring

/-- A homogeneous polynomial that is zero on the sphere is zero. -/
lemma eq_zero_of_evS [Nonempty σ] {f : MvPolynomial σ ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    (h : evS f = 0) : f = 0 := by
  obtain ⟨a⟩ := ‹Nonempty σ›
  have h1 : f * X a = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [_root_.map_mul, eval_X, _root_.map_zero]
    by_cases hx : x = 0
    · rw [hx, Pi.zero_apply, mul_zero]
    have h2 : WithLp.toLp 2 x ≠ (0 : EuclideanSpace ℝ σ) := fun hh => hx (by
      have := congrArg WithLp.ofLp hh; exact this)
    set y : EuclideanSpace ℝ σ := WithLp.toLp 2 x with hy
    have h3 : (‖y‖⁻¹ • y) ∈ Sph σ := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h2)]
    have h4 := congrArg (fun u => u ⟨_, h3⟩) h
    simp only [evS_apply] at h4
    have h5 : (fun i => (‖y‖⁻¹ • y) i) = fun i => ‖y‖⁻¹ * x i := rfl
    rw [h5, eval_smul_homogeneous hf] at h4
    have h6 : eval x f = 0 :=
      (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 h2)))
    rw [h6, zero_mul]
  exact (mul_eq_zero.1 h1).resolve_right (X_ne_zero a)

/-- Homogeneous polynomials whose degrees have different parity are orthogonal. -/
lemma pair_odd {f g : MvPolynomial σ ℝ} {m n : ℕ} (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n)
    (h : Odd (m + n)) : pair σ f g = 0 := by
  have h1 := mean_comp (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ σ))
    (fun x => ⟨-x.1, by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.1 x.2⟩)
    (fun x => rfl) (evS (f * g))
  have h2 : ∀ x : Sph σ, evS (f * g) ⟨-x.1, by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.1 x.2⟩ =
      -evS (f * g) x := fun x => by
    rw [evS_apply, evS_apply]
    have := eval_smul_homogeneous (hf.mul hg) (-1) (fun i => x.1 i)
    rw [h.neg_one_pow, neg_one_mul] at this
    rw [← this]
    congr 1
    refine congrArg _ (funext fun i => ?_)
    rw [neg_one_mul]; rfl
  simp only [h2] at h1
  rw [integral_neg] at h1
  change mean _ = 0
  change -mean _ = _ at h1
  linarith

lemma pair_self_pos [Nonempty σ] {f : MvPolynomial σ ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    (h : pair σ f f = 0) : f = 0 := by
  refine eq_zero_of_evS hf (ContinuousMap.ext fun x => ?_)
  have h1 := (integral_eq_zero_iff_of_nonneg (μ := surf σ) (f := evS (f * f)) (fun x => by
    rw [_root_.map_mul]; exact mul_self_nonneg _) (integrable_cont _)).1 h
  have h2 := (Continuous.ae_eq_iff_eq (surf σ) (evS (f * f)).continuous continuous_zero).1 h1
  have h3 := congrFun h2 x
  rw [_root_.map_mul] at h3
  exact mul_self_eq_zero.1 h3

/-! ### The filtration by the degree -/

lemma lapl_homogeneous {f : MvPolynomial σ ℝ} {n : ℕ} (hf : f.IsHomogeneous n) :
    (lapl f).IsHomogeneous (n - 1 - 1) := by
  rw [lapl_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => hf.pderiv.pderiv

/-- The scalar by which the spherical Laplace operator acts in degree `n`. -/
noncomputable def eig (σ : Type*) [Fintype σ] (n : ℕ) : ℝ :=
  -((n : ℝ) ^ 2 + ((Fintype.card σ : ℝ) - 2) * n)

lemma eig_injective (h2 : 2 ≤ Fintype.card σ) : Function.Injective (eig σ) := by
  have h3 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast h2
  intro m n h
  have h1 : ((m : ℝ) - n) * (m + n + (Fintype.card σ - 2)) = 0 := by
    rw [eig, eig] at h; linear_combination -h
  rcases mul_eq_zero.1 h1 with h4 | h4
  · exact_mod_cast sub_eq_zero.1 h4
  · have hm := Nat.cast_nonneg (α := ℝ) m
    have hn := Nat.cast_nonneg (α := ℝ) n
    have h5 : (m : ℝ) = 0 := by linarith
    have h6 : (n : ℝ) = 0 := by linarith
    exact_mod_cast h5.trans h6.symm

lemma sphL_homogeneous {f : MvPolynomial σ ℝ} {n : ℕ} (hf : f.IsHomogeneous n) :
    sphL σ f = lapl f + eig σ n • f := by
  rw [sphL_apply, euler_homogeneous hf, _root_.map_smul, euler_homogeneous hf, eig]
  module

omit [Fintype σ] in
lemma restrict_le {W : Submodule ℝ (MvPolynomial σ ℝ)} {n : ℕ}
    (h : ∀ i ≤ n, ∀ f : MvPolynomial σ ℝ, f.IsHomogeneous i → f ∈ W) :
    restrictTotalDegree σ ℝ n ≤ W := fun f hf => by
  rw [← sum_homogeneousComponent f]
  refine W.sum_mem fun i hi => h i ?_ _ (homogeneousComponent_isHomogeneous i f)
  have := (mem_restrictTotalDegree _ _ _).1 hf
  have := Finset.mem_range.1 hi
  omega

omit [Fintype σ] in
lemma homogeneous_mem_restrict {f : MvPolynomial σ ℝ} {i n : ℕ} (hf : f.IsHomogeneous i)
    (h : i ≤ n) : f ∈ restrictTotalDegree σ ℝ n :=
  (mem_restrictTotalDegree _ _ _).2 (hf.totalDegree_le.trans h)

lemma sphL_filtration (n : ℕ) : ∀ f ∈ restrictTotalDegree σ ℝ (n + 1),
    sphL σ f - eig σ (n + 1) • f ∈ restrictTotalDegree σ ℝ n := by
  let W := (restrictTotalDegree σ ℝ n).comap (sphL σ - eig σ (n + 1) • LinearMap.id)
  have h : restrictTotalDegree σ ℝ (n + 1) ≤ W := restrict_le fun i hi f hf => by
    change sphL σ f - eig σ (n + 1) • f ∈ restrictTotalDegree σ ℝ n
    have h1 := homogeneous_mem_restrict (n := n) (lapl_homogeneous hf) (by omega)
    rw [sphL_homogeneous hf]
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · have h2 := homogeneous_mem_restrict (n := n) hf (by omega)
      exact Submodule.sub_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
        (Submodule.smul_mem _ _ h2)
    · rw [show i = n + 1 by omega, add_sub_cancel_right]; exact h1
  exact fun f hf => h hf

lemma sphL_zero : ∀ f ∈ restrictTotalDegree σ ℝ 0, sphL σ f = eig σ 0 • f := fun f hf => by
  have h1 := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((mem_restrictTotalDegree _ _ _).1 hf))
  have h2 : lapl f = 0 := by
    rw [lapl_apply, h1]
    exact Finset.sum_eq_zero fun i _ => by rw [pderiv_C, _root_.map_zero]
  rw [sphL_homogeneous (n := 0) (by rw [h1]; exact isHomogeneous_C _ _), h2, zero_add]

/-! ### The theorem -/

/-- Let a subalgebra `A` of the polynomial ring contain `|x|²` and be closed under the Laplace
operator and under taking homogeneous parts, and let `δ ≠ 0` be a homogeneous element of `A`. If `h`
is homogeneous and `δ h` is constant on the common level sets of `A`, then `h ∈ A`. -/
theorem mem_of_fibres (h2 : 2 ≤ Fintype.card σ) (A : Subalgebra ℝ (MvPolynomial σ ℝ))
    (hr : rad σ ∈ A) (hL : ∀ f ∈ A, lapl f ∈ A) (hE : ∀ f ∈ A, ∀ n, homogeneousComponent n f ∈ A)
    {h δ : MvPolynomial σ ℝ} {d e : ℕ} (hh : h.IsHomogeneous d) (hδ : δ.IsHomogeneous e)
    (hδA : δ ∈ A) (hδ0 : δ ≠ 0)
    (hfib : ∀ x y : σ → ℝ, (∀ f ∈ A, eval x f = eval y f) → eval x (δ * h) = eval y (δ * h)) :
    h ∈ A := by
  have hne : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  let K : Submodule ℝ (MvPolynomial σ ℝ) := Subalgebra.toSubmodule A ⊓ homogeneousSubmodule σ ℝ d
  have hfd : FiniteDimensional ℝ (homogeneousSubmodule σ ℝ d) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ ℝ d)
  have hK : FiniteDimensional ℝ K := Submodule.finiteDimensional_inf_right _ _
  -- the orthogonal projection of `h` to `K`
  obtain ⟨a, ha⟩ : ∃ a : K, ∀ f ∈ K, pair σ a f = pair σ h f := by
    let Φ : K →ₗ[ℝ] Module.Dual ℝ K := (pair σ).domRestrict₁₂ K K
    have hi : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun k hk => by
      have h1 : pair σ k k = 0 := congrArg (fun φ => φ k) hk
      exact Subtype.ext (pair_self_pos k.2.2 h1)
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := K)).symm).1 hi
    obtain ⟨a, ha⟩ := hs ((pair σ h).domRestrict K)
    exact ⟨a, fun f hf => congrArg (fun φ => φ ⟨f, hf⟩) ha⟩
  set u := h - a.1 with hu
  have huh : u.IsHomogeneous d := hh.sub a.2.2
  have huK : ∀ f ∈ K, pair σ u f = 0 := fun f hf => by
    rw [hu, _root_.map_sub, LinearMap.sub_apply, ha f hf, sub_self]
  -- `u` is orthogonal to all of `A`
  have base : ∀ f ∈ Subalgebra.toSubmodule A, f ∈ restrictTotalDegree σ ℝ d → pair σ u f = 0 := by
    intro f hf hfd
    rw [← sum_homogeneousComponent f, _root_.map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : j ≤ d := by
      have := (mem_restrictTotalDegree _ _ _).1 hfd
      have := Finset.mem_range.1 hj
      omega
    have hjh := homogeneousComponent_isHomogeneous j f
    rcases Nat.even_or_odd (d + j) with he | ho
    · obtain ⟨i, hi⟩ : ∃ i, d = j + 2 * i := ⟨(d - j) / 2, by obtain ⟨r, hr⟩ := he; omega⟩
      have hrh : (rad σ).IsHomogeneous 2 :=
        IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℝ i).pow 2
      have h1 := huK (homogeneousComponent j f * rad σ ^ i)
        ⟨A.mul_mem (hE f hf j) (A.pow_mem hr i), by rw [hi]; exact hjh.mul (hrh.pow i)⟩
      rw [pair_apply, ← mul_assoc, _root_.map_mul, _root_.map_pow, evS_rad, one_pow, mul_one] at h1
      exact h1
    · exact pair_odd huh hjh ho
  have orth : ∀ f ∈ A, pair σ u f = 0 := fun f hf =>
    orthogonal_of_filtration (restrictTotalDegree σ ℝ) (Subalgebra.toSubmodule A) (sphL σ) (pair σ)
      pair_sphL
      (fun f hf => by
        have he : ∀ f ∈ A, euler f ∈ A := fun f hf => by
          rw [← sum_homogeneousComponent f, _root_.map_sum]
          refine A.sum_mem fun n _ => ?_
          rw [euler_homogeneous (homogeneousComponent_isHomogeneous n f)]
          exact A.smul_mem (hE f hf n) _
        exact A.sub_mem (hL f hf) (A.add_mem (he _ (he f hf)) (A.smul_mem (he f hf) _)))
      (eig σ) (eig_injective h2)
      (fun m n hmn f hf => (mem_restrictTotalDegree _ _ _).2
        (((mem_restrictTotalDegree _ _ _).1 hf).trans hmn))
      sphL_zero sphL_filtration ((mem_restrictTotalDegree _ _ _).2 huh.totalDegree_le)
      base f.totalDegree f hf ((mem_restrictTotalDegree _ _ _).2 le_rfl)
  -- `u` is orthogonal to `δ² u`
  have hcl : evS (δ * u) ∈ (A.map evS).topologicalClosure := by
    refine mem_closure_of_fibres _ fun x y hxy => ?_
    have h1 : ∀ f ∈ A, eval (fun i => x.1 i) f = eval (fun i => y.1 i) f := fun f hf => by
      rw [← evS_apply, ← evS_apply]; exact hxy _ ⟨f, hf, rfl⟩
    rw [evS_apply, evS_apply, hu, mul_sub, _root_.map_sub, _root_.map_sub, hfib _ _ h1,
      h1 _ (A.mul_mem hδA a.2.1)]
  have hcont : Continuous fun v : C(Sph σ, ℝ) => meanL σ (evS (u * δ) * v) :=
    continuous_mean.comp (continuous_const.mul continuous_id)
  have h3 : meanL σ (evS (u * δ) * evS (δ * u)) = 0 := by
    have h4 : closure ((A.map evS : Subalgebra ℝ C(Sph σ, ℝ)) : Set C(Sph σ, ℝ)) ⊆
        {v | meanL σ (evS (u * δ) * v) = 0} := by
      refine closure_minimal ?_ (isClosed_eq hcont continuous_const)
      rintro _ ⟨f, hf, rfl⟩
      change meanL σ (evS (u * δ) * evS f) = 0
      rw [← _root_.map_mul, mul_assoc]
      exact orth _ (A.mul_mem hδA hf)
    exact h4 hcl
  rw [mul_comm δ u, ← _root_.map_mul, ← pair_apply] at h3
  have h5 := (mul_eq_zero.1 (pair_self_pos (huh.mul hδ) h3)).resolve_right hδ0
  rw [sub_eq_zero.1 h5]
  exact a.2.1

end TripleCoincidence
