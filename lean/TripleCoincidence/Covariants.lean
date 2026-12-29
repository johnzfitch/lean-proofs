/-
"The Triple Coincidence at c = 26", Theorem 8.4 and Remark 8.3, first part: the `F₄`-invariant
states of a given type.

The type of a monomial is the number of its factors `x_p` for every `p`. A state of type
`(p, q, …, q)` is linear in `x_p`, or it is a polynomial in `x_q` alone and can be recovered from
its gradient. So an invariant state of this type is `⟨x_p, G(x_q)⟩` for an `F₄`-equivariant
homogeneous polynomial map `G : J₀ → J₀`. By the library `AlbertPairChannels` these maps are
`G(x) = a(|x|², N(x)) x + b(|x|², N(x)) x * x`, which leaves few possibilities in low degree
(`cov_low`). `states_of_type` lists the invariant states of the types with at most four factors
`x_q`.
-/
import TripleCoincidence.Lift
import AlbertPairChannels.InvariantRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace TripleCoincidence

open MvPolynomial Matrix AlbertPairChannels

/-! ### Types -/

section types

variable {ι k : Type*} [Field k]

/-- The type of a variable. -/
noncomputable def lev (a : ι × ℕ) : ℕ →₀ ℕ := Finsupp.single a.2 1

lemma weight_pderiv {M : Type*} [AddCommMonoid M] [IsLeftCancelAdd M] {σ : Type*} {w : σ → M}
    {f : MvPolynomial σ k} {i : σ} {m n : M} (hf : IsWeightedHomogeneous w f n)
    (h : n = w i + m) : IsWeightedHomogeneous w (pderiv i f) m := by
  classical
  rw [f.as_sum, _root_.map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h0 : s i = 0
  · rw [h0, Nat.cast_zero, mul_zero, monomial_zero]; exact isWeightedHomogeneous_zero _ _ _
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  have h1 := hf (mem_support_iff.1 hs)
  have h2 : s = Finsupp.single i 1 + (s - Finsupp.single i 1) := by
    rw [add_tsub_cancel_of_le]
    exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
  rw [h2, _root_.map_add, Finsupp.weight_single, one_smul, h] at h1
  exact add_left_cancel h1

lemma weight_lev [Fintype ι] (s : ι × ℕ →₀ ℕ) (p : ℕ) :
    Finsupp.weight lev s p = ∑ i, s (i, p) := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht =>
    rw [_root_.map_add, Finsupp.add_apply, hs, ht, ← Finset.sum_add_distrib]; rfl
  | single a n =>
    rw [Finsupp.weight_single, lev, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    have e : ∀ i, Finsupp.single a n (i, p) = if a.1 = i then (if a.2 = p then n else 0) else 0 :=
      fun i => by
      by_cases h1 : a.1 = i <;> by_cases h2 : a.2 = p <;>
        simp [Finsupp.single_apply, Prod.ext_iff, h1, h2]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp

lemma type_vars [Finite ι] {f : Fock ι k} {q m : ℕ}
    (hf : IsWeightedHomogeneous lev f (Finsupp.single q m)) {a : ι × ℕ} (ha : a ∈ f.vars) :
    a.2 = q := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨s, hs, hsa⟩ := (mem_vars_iff_mem_support a).1 ha
  by_contra h
  have h1 := DFunLike.congr_fun (hf (mem_support_iff.1 hs)) a.2
  rw [weight_lev, Finsupp.single_apply, ite_eq_right (Ne.symm h), Finset.sum_eq_zero_iff] at h1
  exact Finsupp.mem_support_iff.1 hsa (h1 a.1 (Finset.mem_univ _))

lemma type_homogeneous {f : Fock ι k} {q m : ℕ}
    (hf : IsWeightedHomogeneous lev f (Finsupp.single q m)) : f.IsHomogeneous m := by
  classical
  intro s hs
  have h1 := hf hs
  have h2 : ∀ t : ι × ℕ →₀ ℕ, (Finsupp.weight lev t).degree = Finsupp.weight 1 t := fun t => by
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => rw [_root_.map_add, _root_.map_add, _root_.map_add, hs, ht]
    | single a n => simp [Finsupp.weight_single, lev]
  rw [← h2, h1, Finsupp.degree_single]

/-- Euler's identity for the variables of one level. -/
lemma euler_level [Fintype ι] {f : Fock ι k} {l : ℕ →₀ ℕ} (hf : IsWeightedHomogeneous lev f l)
    (p : ℕ) :
    ∑ i, X (i, p) * pderiv (i, p) f = (l p : k) • f := by
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [MvPolynomial.coeff_sum, coeff_smul, smul_eq_mul]
  simp only [coeff_X_mul_pderiv, ← Finset.sum_mul]
  by_cases h : f.coeff s = 0
  · rw [h, mul_zero, mul_zero]
  · rw [← hf h, weight_lev, Nat.cast_sum]

end types

/-! ### Values at vectors of `J₀` -/

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)

/-- The coordinates of a sequence of vectors of `J₀`. -/
noncomputable def crd (y : ℕ → V) (a : ι × ℕ) : ℝ := inner ℝ (y a.2) (e a.1)

lemma eval_dot (y : ℕ → V) (p q : ℕ) : eval (crd e y) (dot ι ℝ p q) = inner ℝ (y p) (y q) := by
  rw [dot, _root_.map_sum, ← e.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ => by
    rw [_root_.map_mul, eval_X, eval_X, crd, crd, real_inner_comm (y q)]

lemma eval_cub (y : ℕ → V) (p q r : ℕ) :
    eval (crd e y) (cub (dJ e) p q r) = dForm (y p) (y q) (y r) := by
  have h : ∀ z : V, z = ∑ i, inner ℝ z (e i) • e i := fun z => by
    conv_lhs => rw [← e.sum_repr z]
    exact Finset.sum_congr rfl fun i _ => by rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
  simp only [cub, _root_.map_sum, smul_eval, _root_.map_mul, eval_X]
  conv_rhs => rw [h (y p), h (y q), h (y r)]
  rw [_root_.map_sum dForm, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, _root_.map_sum (dForm (e i)),
    LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, _root_.map_sum (dForm (e i) (e j)), smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul]
  simp only [crd, dJ]; ring

/-- Two states with the same values are equal. -/
lemma ext_crd {f g : Fock ι ℝ} (h : ∀ y : ℕ → V, eval (crd e y) f = eval (crd e y) g) : f = g := by
  refine MvPolynomial.funext fun x => ?_
  have h1 := h fun p => ∑ i, x (i, p) • e i
  have h2 : crd e (fun p => ∑ i, x (i, p) • e i) = x := funext fun a => by
    classical
    rw [crd, sum_inner]
    simp only [real_inner_smul_left, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rwa [h2] at h1

lemma eval_mem_polyV (f : Fock ι ℝ) : (fun y : V => eval (crd e fun _ => y) f) ∈ polyV := by
  induction f using MvPolynomial.induction_on with
  | C r => simp only [eval_C]; exact polyV.algebraMap_mem r
  | add p q hp hq => simp only [_root_.map_add]; exact polyV.add_mem hp hq
  | mul_X p a hp =>
    simp only [_root_.map_mul, eval_X]
    refine polyV.mul_mem hp ?_
    have := linear_mem (innerₗ V (e a.1))
    simp only [innerₗ_apply_apply] at this
    simpa only [crd, real_inner_comm] using this

lemma eval_congr_level {f : Fock ι ℝ} {q m : ℕ}
    (hf : IsWeightedHomogeneous lev f (Finsupp.single q m)) {y z : ℕ → V} (h : y q = z q) :
    eval (crd e y) f = eval (crd e z) f :=
  eval₂Hom_congr' rfl (fun a ha _ => by rw [crd, crd, type_vars hf ha, h]) rfl

lemma eval_smul_level {f : Fock ι ℝ} {m : ℕ} (hf : f.IsHomogeneous m) (r : ℝ) (y : V) :
    eval (crd e fun _ => r • y) f = r ^ m * eval (crd e fun _ => y) f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∑ i ∈ s.support, s i = m := by
    have := hf (mem_support_iff.1 hs)
    rwa [Finsupp.weight_apply, Finsupp.sum, Finset.sum_congr rfl fun i _ => by
      rw [Pi.one_apply, smul_eq_mul, mul_one]] at this
  simp only [crd, real_inner_smul_left, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h1]
  ring

variable [DecidableEq ι]

/-- The value of `g f` at `y` is the value of `f` at `g⁻¹ y`. -/
lemma eval_rot_crd (g : F4) (y : ℕ → V) (f : Fock ι ℝ) :
    eval (crd e fun p => F4.onV g (y p)) (rot (matF e g) f) = eval (crd e y) f := by
  rw [eval_rot]
  refine congrArg (fun z => eval z f) (funext fun a => ?_)
  have h : ∀ j, matF e g j a.1 = inner ℝ (e j) (F4.onV g (e a.1)) := fun j => by
    rw [matF, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]; rfl
  simp only [h, crd]
  rw [← (F4.onV g).inner_map_map (y a.2), ← e.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-! ### The equivariant map of an invariant state -/

/-- The map `y ↦ ∑ (∂v/∂x_{i,p})(y) e_i`. -/
noncomputable def gradMap (p : ℕ) (v : Fock ι ℝ) (y : V) : V :=
  ∑ i, eval (crd e fun _ => y) (pderiv (i, p) v) • e i

lemma gradMap_mem {v : Fock ι ℝ} (hv : v ∈ fixedBy (grpF e)) {p q m : ℕ}
    (h : ∀ i, IsWeightedHomogeneous lev (pderiv (i, p) v) (Finsupp.single q m)) :
    gradMap e p v ∈ covK m := by
  refine ⟨mem_cov.2 ⟨fun l => ?_, fun g y => ?_⟩, fun r y => ?_⟩
  · have h1 : (fun y => l (gradMap e p v y)) =
        ∑ i, l (e i) • fun y => eval (crd e fun _ => y) (pderiv (i, p) v) := by
      funext y
      rw [gradMap, _root_.map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [h1]
    exact polyV.sum_mem fun i _ => polyV.smul_mem (eval_mem_polyV e _) _
  · have h1 : ∀ i, eval (crd e fun _ => F4.onV g y) (pderiv (i, p) v) =
        ∑ l, matF e g i l * eval (crd e fun _ => y) (pderiv (l, p) v) := fun i => by
      conv_lhs => rw [← hv _ ⟨g, rfl⟩, pderiv_rot, _root_.map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eval, eval_rot_crd]
    have h2 : ∀ l, F4.onV g (e l) = ∑ i, matF e g i l • e i := fun l => by
      conv_lhs => rw [← e.sum_repr (F4.onV g (e l))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matF, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]; rfl
    simp only [gradMap, h1, _root_.map_sum, map_smul, h2, Finset.smul_sum, Finset.sum_smul,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  · simp only [gradMap, eval_smul_level e (type_homogeneous (h _)), mul_smul, Finset.smul_sum]

omit [DecidableEq ι] in
/-- The value of a state of type `(p, q, …, q)`. -/
lemma eval_gradMap {v : Fock ι ℝ} {l : ℕ →₀ ℕ} (hl : IsWeightedHomogeneous lev v l) {p q m : ℕ}
    (h : l = Finsupp.single p 1 + Finsupp.single q m) (y : ℕ → V) :
    (l p : ℝ) * eval (crd e y) v = inner ℝ (y p) (gradMap e p v (y q)) := by
  have h1 := congrArg (eval (crd e y)) (euler_level hl p)
  rw [smul_eval, _root_.map_sum] at h1
  rw [← h1, gradMap, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : IsWeightedHomogeneous lev (pderiv (i, p) v) (Finsupp.single q m) :=
    weight_pderiv hl h
  rw [_root_.map_mul, eval_X, real_inner_smul_right, mul_comm (eval _ _),
    eval_congr_level e h2 (z := fun _ => y q) rfl]
  rfl

/-! ### Equivariant maps of low degree -/

lemma eval_single {a : MvPolynomial (Fin 2) ℝ} {d₀ : Fin 2 →₀ ℕ}
    (h : ∀ d, a.coeff d ≠ 0 → d = d₀) (x : V) :
    eval ![qV x, nV x] a = a.coeff d₀ * (qV x ^ d₀ 0 * nV x ^ d₀ 1) := by
  classical
  have h1 : a = monomial d₀ (a.coeff d₀) := by
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_monomial]
    split_ifs with h2
    · rw [h2]
    · by_contra h3; exact h2 (h d h3).symm
  conv_lhs => rw [h1, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rfl

lemma eval_none {a : MvPolynomial (Fin 2) ℝ} (h : ∀ d, ¬a.coeff d ≠ 0) (x : V) :
    eval ![qV x, nV x] a = 0 := by
  have : a = 0 := MvPolynomial.ext _ _ fun d => by simpa using h d
  rw [this, _root_.map_zero]

/-- The exponent `(m, n)` of `q^m N^n`. -/
noncomputable def expo (m n : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m, n]

lemma eq_expo {d : Fin 2 →₀ ℕ} {m n : ℕ} (h0 : d 0 = m) (h1 : d 1 = n) : d = expo m n :=
  Finsupp.ext fun i => by fin_cases i; exacts [h0, h1]

/-- The equivariant homogeneous polynomial maps `J₀ → J₀` of degree at most 4. -/
theorem cov_low {G : V → V} :
    (G ∈ covK 0 → ∀ y, G y = 0) ∧
    (G ∈ covK 1 → ∃ c : ℝ, ∀ y, G y = c • y) ∧
    (G ∈ covK 2 → ∃ c : ℝ, ∀ y, G y = c • vm y y) ∧
    (G ∈ covK 3 → ∃ c : ℝ, ∀ y, G y = (c * inner ℝ y y) • y) ∧
    (G ∈ covK 4 → ∃ c c' : ℝ, ∀ y, G y = (c * nrm (y : J)) • y + (c' * inner ℝ y y) • vm y y) := by
  have key : ∀ k, G ∈ covK k → ∃ a b : MvPolynomial (Fin 2) ℝ, G = covMap a b ∧
      (∀ d, a.coeff d ≠ 0 → 2 * d 0 + 3 * d 1 + 1 = k) ∧
      ∀ d, b.coeff d ≠ 0 → 2 * d 0 + 3 * d 1 + 2 = k := fun k h => by
    obtain ⟨⟨a, b⟩, hab, -⟩ := (cov_free G).1 h.1
    exact ⟨a, b, hab, weight_of_covK (hab ▸ h)⟩
  refine ⟨fun h y => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, rfl, ha, hb⟩ := key 0 h
    rw [covMap, eval_none (fun d hd => by have := ha d hd; omega),
      eval_none (fun d hd => by have := hb d hd; omega), zero_smul, zero_smul, add_zero]
  · obtain ⟨a, b, rfl, ha, hb⟩ := key 1 h
    refine ⟨a.coeff (expo 0 0), fun y => ?_⟩
    rw [covMap, eval_none (a := b) (fun d hd => by have := hb d hd; omega),
      eval_single (d₀ := expo 0 0) (fun d hd => by
        have := ha d hd; exact eq_expo (by omega) (by omega)), zero_smul, add_zero]
    simp [expo]
  · obtain ⟨a, b, rfl, ha, hb⟩ := key 2 h
    refine ⟨b.coeff (expo 0 0), fun y => ?_⟩
    rw [covMap, eval_none (a := a) (fun d hd => by have := ha d hd; omega),
      eval_single (d₀ := expo 0 0) (fun d hd => by
        have := hb d hd; exact eq_expo (by omega) (by omega)), zero_smul, zero_add]
    simp [expo]
  · obtain ⟨a, b, rfl, ha, hb⟩ := key 3 h
    refine ⟨a.coeff (expo 1 0), fun y => ?_⟩
    rw [covMap, eval_none (a := b) (fun d hd => by have := hb d hd; omega),
      eval_single (d₀ := expo 1 0) (fun d hd => by
        have := ha d hd; exact eq_expo (by omega) (by omega)), zero_smul, add_zero]
    simp [expo, qV]
  · obtain ⟨a, b, rfl, ha, hb⟩ := key 4 h
    refine ⟨a.coeff (expo 0 1), b.coeff (expo 1 0), fun y => ?_⟩
    rw [covMap, eval_single (d₀ := expo 0 1) (fun d hd => by
        have := ha d hd; exact eq_expo (by omega) (by omega)),
      eval_single (d₀ := expo 1 0) (fun d hd => by
        have := hb d hd; exact eq_expo (by omega) (by omega))]
    simp [expo, qV, nV]

/-- The invariant states of the type `(p, q, …, q)` with at most four factors `x_q`. -/
theorem states_of_type {v : Fock ι ℝ} (hv : v ∈ fixedBy (grpF e)) {l : ℕ →₀ ℕ}
    (hl : IsWeightedHomogeneous lev v l) {p q m : ℕ}
    (h : l = Finsupp.single p 1 + Finsupp.single q m) :
    (m = 0 → v = 0) ∧ (m = 1 → ∃ c : ℝ, v = c • dot ι ℝ p q) ∧
    (m = 2 → ∃ c : ℝ, v = c • cub (dJ e) p q q) ∧
    (m = 3 → ∃ c : ℝ, v = c • (dot ι ℝ q q * dot ι ℝ p q)) ∧
    (m = 4 → ∃ c c' : ℝ, v = c • (cub (dJ e) q q q * dot ι ℝ p q) +
      c' • (dot ι ℝ q q * cub (dJ e) p q q)) := by
  have hG := gradMap_mem e hv (p := p) (q := q) (m := m) fun i => weight_pderiv hl h
  have hp : (l p : ℝ) ≠ 0 := by
    rw [h, Finsupp.add_apply, Finsupp.single_eq_same]; positivity
  have hE : ∀ y : ℕ → V, eval (crd e y) v = (l p : ℝ)⁻¹ * inner ℝ (y p) (gradMap e p v (y q)) :=
    fun y => by rw [← eval_gradMap e hl h, inv_mul_cancel_left₀ hp]
  have hd : ∀ x y : V, inner ℝ x (vm y y) = 2⁻¹ * dForm x y y := fun x y => by
    rw [d_rot, dForm_eq, dV, real_inner_comm]; ring
  obtain ⟨h0, h1, h2, h3, h4⟩ := cov_low (G := gradMap e p v)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact ext_crd e fun y => by rw [hE, h0 hG, inner_zero_right, mul_zero, _root_.map_zero]
  · obtain ⟨c, hc⟩ := h1 hG
    exact ⟨(l p : ℝ)⁻¹ * c, ext_crd e fun y => by
      rw [hE, hc, smul_eval, eval_dot, real_inner_smul_right]; ring⟩
  · obtain ⟨c, hc⟩ := h2 hG
    exact ⟨(l p : ℝ)⁻¹ * c * 2⁻¹, ext_crd e fun y => by
      rw [hE, hc, smul_eval, eval_cub, real_inner_smul_right, hd]; ring⟩
  · obtain ⟨c, hc⟩ := h3 hG
    exact ⟨(l p : ℝ)⁻¹ * c, ext_crd e fun y => by
      rw [hE, hc, smul_eval, _root_.map_mul, eval_dot, eval_dot, real_inner_smul_right]; ring⟩
  · obtain ⟨c, c', hc⟩ := h4 hG
    exact ⟨(l p : ℝ)⁻¹ * c * 6⁻¹, (l p : ℝ)⁻¹ * c' * 2⁻¹, ext_crd e fun y => by
      rw [hE, hc, _root_.map_add, smul_eval, smul_eval, _root_.map_mul, _root_.map_mul, eval_dot,
        eval_dot, eval_cub, eval_cub, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hd, TripleCoincidence.d_self]
      ring⟩

end TripleCoincidence
