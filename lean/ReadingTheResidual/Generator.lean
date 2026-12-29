/-
"Reading the Residual", Figure 2 (right): the population value `441 c⁴/(24 + 28 c² + 1336 c⁴)` of
the odd share of the covariance energy, for the generator of the figure.

A token is a pair `(u, v)` with `u = c M v + √(1 - c²) ξ` and independent standard Gaussian vectors
`v` and `ξ`. The fourth moments of a standard Gaussian vector give the entries of `Σ` for every `M`.
In the figure `M` is the `12 × 10` identity and there are `8` tokens. The energies are then
polynomials in `c²` whose coefficients are finite sums of whole numbers.
-/
import ReadingTheResidual.Interference
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi

namespace ReadingTheResidual

open Matrix Finset MeasureTheory ProbabilityTheory

/-! ### Fourth moments -/

/-- The fourth moment of the standard Gaussian law. -/
lemma integral_pow_four_gaussian : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have hs : integrableExpSet id (gaussianReal 0 1) = Set.univ := by
    ext t; simp [integrableExpSet, integrable_exp_mul_gaussianReal]
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1) (by rw [hs]; simp) 4
  have h1 : mgf id (gaussianReal 0 1) = fun t => Real.exp (t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]; ext t; simp
  have d0 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t :=
    fun t => by
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      simpa [mul_comm] using h2.exp
  have d : ∀ (p : ℝ → ℝ) (p' : ℝ → ℝ), (∀ t, HasDerivAt p (p' t) t) →
      deriv (fun t => p t * Real.exp (t ^ 2 / 2)) =
        fun t => (p' t + t * p t) * Real.exp (t ^ 2 / 2) := by
    intro p p' hp
    ext t
    refine (((hp t).mul (d0 t)).deriv).trans ?_
    ring
  have e1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) :=
    funext fun t => (d0 t).deriv
  have e2 := d (fun t => t) (fun _ => 1) fun t => hasDerivAt_id t
  have e3 := d (fun t => 1 + t * t) (fun t => 2 * t) fun t => by
    have := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_add 1
    simp only [id_eq, one_mul, mul_one] at this
    rw [two_mul]; exact this
  have e4 := d (fun t => 2 * t + t * (1 + t * t)) (fun t => 3 + 3 * t ^ 2) fun t => by
    have h3 : HasDerivAt (fun t : ℝ => 3 * t + t ^ 3) (3 * 1 + 3 * t ^ 2) t :=
      ((hasDerivAt_id t).const_mul 3).add (by simpa using hasDerivAt_pow 3 t)
    rw [mul_one] at h3
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
  rw [h1, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, e1, e2, e3, e4] at h
  simpa using h.symm
section Moments

variable {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {y : κ → Ω → ℝ}
  (hi : iIndepFun y P) (hl : ∀ a, HasLaw (y a) (gaussianReal 0 1) P)

include hl in
lemma memLp_mul_gaussian (a b : κ) : MemLp (fun ω => y a ω * y b ω) 2 P := by
  have h : ∀ a, MemLp (y a) 4 P := fun a =>
    (hl a).memLp (memLp_id_gaussianReal' 4 (by norm_num))
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
      one_mul]⟩
  exact MemLp.mul (r := 2) (h a) (h b)

include hi hl

/-- A factor that differs from the other three makes the mean of the product zero. -/
lemma integral_alone {a b c d : κ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) :
    ∫ ω, y a ω * (y b ω * y c ω * y d ω) ∂P = 0 := by
  classical
  have h := hi.indepFun_finset₀ {a} {b, c, d} (by simp [h1, h2, h3]) fun a => (hl a).aemeasurable
  have h4 : IndepFun (y a) (fun ω => y b ω * y c ω * y d ω) P :=
    h.comp (φ := fun f : ({a} : Finset κ) → ℝ => f ⟨a, by simp⟩)
      (ψ := fun f : ({b, c, d} : Finset κ) → ℝ => f ⟨b, by simp⟩ * f ⟨c, by simp⟩ * f ⟨d, by simp⟩)
      (by fun_prop) (by fun_prop)
  have hm := fun a => (hl a).aemeasurable.aestronglyMeasurable
  rw [h4.integral_fun_mul_eq_mul_integral (hm a) (((hm b).mul (hm c)).mul (hm d)),
    (hl a).integral_eq, integral_id_gaussianReal, zero_mul]

omit hi in
lemma integral_sq_gaussian (a : κ) : ∫ ω, y a ω * y a ω ∂P = 1 := by
  have h3 := (hl a).integral_comp (f := fun x : ℝ => x * x) (by fun_prop)
  simp only [Function.comp_def] at h3
  have h4 := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [variance_id_gaussianReal] at h4
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, sq, mul_zero, sub_zero] at h4
  rw [h3, ← h4]
  rfl

lemma integral_two [DecidableEq κ] (a b : κ) :
    ∫ ω, y a ω * y b ω ∂P = if a = b then 1 else 0 := by
  have hm := fun a => (hl a).aemeasurable.aestronglyMeasurable
  split_ifs with h
  · rw [h, integral_sq_gaussian hl]
  · rw [(hi.indepFun h).integral_fun_mul_eq_mul_integral (hm a) (hm b), (hl a).integral_eq,
      integral_id_gaussianReal, zero_mul]

lemma integral_two_squares {a b : κ} (h : a ≠ b) :
    ∫ ω, y a ω * y a ω * (y b ω * y b ω) ∂P = 1 := by
  have h1 : IndepFun (fun ω => y a ω * y a ω) (fun ω => y b ω * y b ω) P :=
    (hi.indepFun h).comp (φ := fun x : ℝ => x * x) (ψ := fun x : ℝ => x * x) (by fun_prop)
      (by fun_prop)
  have hm := fun a => (hl a).aemeasurable.aestronglyMeasurable
  rw [h1.integral_fun_mul_eq_mul_integral ((hm a).mul (hm a)) ((hm b).mul (hm b)),
    integral_sq_gaussian hl, integral_sq_gaussian hl, mul_one]

/-- The fourth moments of independent standard Gaussian variables. -/
theorem integral_four [DecidableEq κ] (a b c d : κ) :
    ∫ ω, y a ω * y b ω * (y c ω * y d ω) ∂P =
      (if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0) := by
  -- the four ways in which one index stands alone
  have alone : ∀ (e f g h : κ), e ≠ f → e ≠ g → e ≠ h →
      (∀ ω, y a ω * y b ω * (y c ω * y d ω) = y e ω * (y f ω * y g ω * y h ω)) →
        ∫ ω, y a ω * y b ω * (y c ω * y d ω) ∂P = 0 := fun e f g h h1 h2 h3 h4 => by
    simp only [h4]
    exact integral_alone hi hl h1 h2 h3
  have pairs : ∀ e f : κ, e ≠ f →
      (∀ ω, y a ω * y b ω * (y c ω * y d ω) = y e ω * y e ω * (y f ω * y f ω)) →
        ∫ ω, y a ω * y b ω * (y c ω * y d ω) ∂P = 1 := fun e f h1 h2 => by
    simp only [h2]
    exact integral_two_squares hi hl h1
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac
        have h3 := (hl a).integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
        simp only [Function.comp_def] at h3
        rw [integral_pow_four_gaussian] at h3
        have h4 : ∀ ω, y a ω * y a ω * (y a ω * y a ω) = y a ω ^ 4 := fun ω => by ring
        simp only [h4, h3, ite_true]
        norm_num
      · rw [pairs a c hac fun ω => by ring]
        simp [hac]
    · by_cases hac : a = c
      · subst hac
        rw [alone d a a a (Ne.symm hcd) (Ne.symm hcd) (Ne.symm hcd) fun ω => by ring]
        simp [hcd]
      · rw [alone c a a d (Ne.symm hac) (Ne.symm hac) hcd fun ω => by ring]
        simp [hac, hcd]
  · by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd
        rw [pairs a b hab fun ω => by ring]
        simp [hab]
      · rw [alone b a a d (Ne.symm hab) (Ne.symm hab) hbd fun ω => by ring]
        simp [hab, hbd, Ne.symm hab]
    · by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc
          rw [pairs a b hab fun ω => by ring]
          simp [hab]
        · rw [alone b a c a (Ne.symm hab) hbc (Ne.symm hab) fun ω => by ring]
          simp [hab, hac, hbc]
      · rw [alone a b c d hab hac had fun ω => by ring]
        simp [hab, hac, had]

variable [Fintype κ]

omit hi in
lemma memLp_linear (p : κ → ℝ) (b : κ) : MemLp (fun ω => (∑ x, p x * y x ω) * y b ω) 2 P := by
  have h : (fun ω => (∑ x, p x * y x ω) * y b ω) = fun ω => ∑ x, p x * (y x ω * y b ω) := by
    ext ω; rw [sum_mul]; exact sum_congr rfl fun x _ => mul_assoc _ _ _
  rw [h]
  exact memLp_finsetSum _ fun x _ => (memLp_mul_gaussian hl x b).const_mul _

/-- The mean of a linear form times a coordinate. -/
lemma integral_linear_two (p : κ → ℝ) (b : κ) : ∫ ω, (∑ x, p x * y x ω) * y b ω ∂P = p b := by
  classical
  simp only [sum_mul, mul_assoc]
  have : IsProbabilityMeasure P := (hl b).isProbabilityMeasure
  rw [integral_finsetSum _ fun x _ =>
    ((memLp_mul_gaussian hl x b).integrable (by norm_num)).const_mul _]
  simp [integral_const_mul, integral_two hi hl]

/-- The fourth moments with two linear forms. -/
lemma integral_linear_four [DecidableEq κ] (p q : κ → ℝ) (b d : κ) :
    ∫ ω, (∑ x, p x * y x ω) * y b ω * ((∑ x, q x * y x ω) * y d ω) ∂P =
      p b * q d + (∑ x, p x * q x) * (if b = d then 1 else 0) + p d * q b := by
  have h1 : ∀ ω, (∑ x, p x * y x ω) * y b ω * ((∑ x, q x * y x ω) * y d ω) =
      ∑ x, ∑ z, p x * q z * (y x ω * y b ω * (y z ω * y d ω)) := fun ω => by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : ∀ x z, Integrable (fun ω => p x * q z * (y x ω * y b ω * (y z ω * y d ω))) P :=
    fun x z => ((memLp_mul_gaussian hl x b).integrable_mul
      (memLp_mul_gaussian hl z d)).const_mul _
  simp only [h1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => h2 x z]
  simp_rw [integral_finsetSum _ fun z _ => h2 _ z, integral_const_mul, integral_four hi hl]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · congr 1
    · simp
    · rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single x] <;> simp +contextual [eq_comm]
  · simp

end Moments

/-! ### The generator -/

section Generator

variable {τ m n Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All coordinates of the vectors `v_t` and `ξ_t` together are independent standard Gaussian
variables. -/
structure IsGaussianInput (P : Measure Ω) (v : τ → Ω → n → ℝ) (ξ : τ → Ω → m → ℝ) : Prop where
  indep : iIndepFun (fun (x : τ × (n ⊕ m)) ω => Sum.elim (v x.1 ω) (ξ x.1 ω) x.2) P
  law : ∀ x : τ × (n ⊕ m),
    HasLaw (fun ω => Sum.elim (v x.1 ω) (ξ x.1 ω) x.2) (gaussianReal 0 1) P

/-- Such vectors exist: the coordinates under the product measure. -/
theorem isGaussianInput_infinitePi (τ m n : Type*) :
    IsGaussianInput (Measure.infinitePi fun _ : τ × (n ⊕ m) => gaussianReal 0 1)
      (fun t ω k => ω (t, Sum.inl k)) (fun t ω i => ω (t, Sum.inr i)) := by
  have e : (fun (x : τ × (n ⊕ m)) (ω : τ × (n ⊕ m) → ℝ) =>
      Sum.elim (fun k => ω (x.1, Sum.inl k)) (fun i => ω (x.1, Sum.inr i)) x.2) =
        fun x ω => ω x := by
    ext ⟨t, x⟩ ω
    cases x <;> rfl
  constructor
  · rw [e]
    exact iIndepFun_infinitePi (P := fun _ : τ × (n ⊕ m) => gaussianReal 0 1)
      (X := fun _ x => x) fun _ => measurable_id
  · intro x
    rw [congrFun e x]
    exact ⟨(measurable_pi_apply x).aemeasurable, Measure.infinitePi_map_eval _ x⟩

/-- The error vectors of the figure, `u = c M v + √(1 - c²) ξ`. -/
noncomputable def errorVec [Fintype n] (c : ℝ) (M : Matrix m n ℝ) (v : τ → Ω → n → ℝ)
    (ξ : τ → Ω → m → ℝ) (t : τ) (ω : Ω) : m → ℝ :=
  c • M *ᵥ v t ω + √(1 - c ^ 2) • ξ t ω

variable [Fintype τ] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {v : τ → Ω → n → ℝ} {ξ : τ → Ω → m → ℝ}

/-- The coefficients of `u_i` in the coordinates `(v, ξ)`. -/
noncomputable def errorCoeff (c : ℝ) (M : Matrix m n ℝ) (i : m) : n ⊕ m → ℝ :=
  Sum.elim (fun a => c * M i a) fun j => if i = j then √(1 - c ^ 2) else 0

omit [Fintype τ] [MeasurableSpace Ω] [DecidableEq n] in
lemma errorVec_eq (c : ℝ) (M : Matrix m n ℝ) (t : τ) (ω : Ω) (i : m) :
    errorVec c M v ξ t ω i =
      ∑ x, errorCoeff c M i x * Sum.elim (v t ω) (ξ t ω) x := by
  simp [errorVec, errorCoeff, Fintype.sum_sum_type, mulVec, dotProduct, mul_sum, mul_assoc]

omit [Fintype τ] [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The tokens of the generator are independent. -/
lemma indepFun_tokens [Finite m] (h : IsGaussianInput P v ξ) (c : ℝ) (M : Matrix m n ℝ) :
    Pairwise fun t s => IndepFun (fun ω => (errorVec c M v ξ t ω, v t ω))
      (fun ω => (errorVec c M v ξ s ω, v s ω)) P := by
  classical
  have := Fintype.ofFinite m
  intro t s hts
  -- the coordinates of the token `r`, and the token as a function of them
  set S : τ → Finset (τ × (n ⊕ m)) := fun r => univ.image fun x => (r, x) with hS
  have hmem : ∀ r x, (r, x) ∈ S r := fun r x => mem_image_of_mem _ (mem_univ x)
  have hd : Disjoint (S t) (S s) := by
    rw [Finset.disjoint_left]
    simp only [hS, mem_image, mem_univ, true_and]
    rintro _ ⟨x, rfl⟩ ⟨z, hz⟩
    exact hts (congrArg Prod.fst hz).symm
  set F : (r : τ) → (S r → ℝ) → (m → ℝ) × (n → ℝ) := fun r f =>
    (fun i => c * ∑ a, M i a * f ⟨(r, Sum.inl a), hmem r _⟩ +
      √(1 - c ^ 2) * f ⟨(r, Sum.inr i), hmem r _⟩, fun k => f ⟨(r, Sum.inl k), hmem r _⟩) with hF
  have hFm : ∀ r, Measurable (F r) := fun r => by simp only [hF]; fun_prop
  exact (h.indep.indepFun_finset₀ (S t) (S s) hd fun x => (h.law x).aemeasurable).comp
    (hFm t) (hFm s)

omit [Fintype m] in
/-- The entries of `Σ` for the generator with `B` tokens: in row `(i, k)` and column `(j, l)`,
`B² c² M_{ik} M_{jl} + B ((c² M Mᵀ + (1 - c²) I)_{ij} δ_{kl} + c² M_{il} M_{jk})`. -/
theorem gradCov_generator [Finite m] (h : IsGaussianInput P v ξ) {c : ℝ} (hc : c ^ 2 ≤ 1)
    (M : Matrix m n ℝ) (i : m) (k : n) (j : m) (l : n) :
    gradCov P (errorVec c M v ξ) v (i, k) (j, l) =
      (Fintype.card τ : ℝ) ^ 2 * (c ^ 2 * (M i k * M j l)) + Fintype.card τ *
        ((c ^ 2 * (M * Mᵀ) i j + (1 - c ^ 2) * (1 : Matrix m m ℝ) i j) *
          (1 : Matrix n n ℝ) k l + c ^ 2 * (M i l * M j k)) := by
  have := Fintype.ofFinite m
  have hi : ∀ t, iIndepFun (fun (x : n ⊕ m) ω => Sum.elim (v t ω) (ξ t ω) x) P := fun t =>
    h.indep.precomp (g := fun x => (t, x)) (Prod.mk_right_injective t)
  have hl : ∀ t x, HasLaw (fun ω => Sum.elim (v t ω) (ξ t ω) x) (gaussianReal 0 1) P := fun t x =>
    h.law (t, x)
  have e : ∀ t i k, (fun ω => errorVec c M v ξ t ω i * v t ω k) = fun ω =>
      (∑ x, errorCoeff c M i x * Sum.elim (v t ω) (ξ t ω) x) *
        Sum.elim (v t ω) (ξ t ω) (Sum.inl k) := fun t i k => by
    ext ω; rw [errorVec_eq]; rfl
  have hL : ∀ t i k, MemLp (fun ω => errorVec c M v ξ t ω i * v t ω k) 2 P := fun t i k => by
    rw [e]; exact memLp_linear (hl t) _ _
  have h1 : ∀ t i k, ∫ ω, errorVec c M v ξ t ω i * v t ω k ∂P = c * M i k := fun t i k => by
    rw [e, integral_linear_two (hi t) (hl t)]; rfl
  have h2 : ∀ t, ∫ ω, errorVec c M v ξ t ω i * v t ω k * (errorVec c M v ξ t ω j * v t ω l) ∂P =
      c * M i k * (c * M j l) + (c ^ 2 * (M * Mᵀ) i j + (1 - c ^ 2) * (1 : Matrix m m ℝ) i j) *
          (1 : Matrix n n ℝ) k l + c * M i l * (c * M j k) := fun t => by
    have h3 := integral_linear_four (hi t) (hl t) (errorCoeff c M i) (errorCoeff c M j)
      (Sum.inl k) (Sum.inl l)
    simp only [errorVec_eq]
    refine h3.trans ?_
    have h4 : ∑ x, errorCoeff c M i x * errorCoeff c M j x =
        c ^ 2 * (M * Mᵀ) i j + (1 - c ^ 2) * (1 : Matrix m m ℝ) i j := by
      rw [Fintype.sum_sum_type]
      congr 1
      · simp only [errorCoeff, Sum.elim_inl, Matrix.mul_apply, transpose_apply, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · simp only [errorCoeff, Sum.elim_inr, one_apply]
        rcases eq_or_ne i j with rfl | hij
        · simp [Real.mul_self_sqrt (by linarith : 0 ≤ 1 - c ^ 2)]
        · simp [hij]
    rw [h4]
    simp only [errorCoeff, Sum.elim_inl, Sum.inl.injEq, one_apply]
  rw [gradCov_apply (indepFun_tokens h c M) hL]
  simp only [h1, h2, sum_const, card_univ, nsmul_eq_mul]
  ring

end Generator

/-! ### The curve -/

/-- The `12 × 10` identity matrix with whole entries. -/
def idZ (i : Fin 12) (k : Fin 10) : ℤ := if (i : ℕ) = k then 1 else 0

/-- The matrix `M` of the figure, the `12 × 10` identity. -/
def idMat : Matrix (Fin 12) (Fin 10) ℝ := Matrix.of fun i k => (idZ i k : ℝ)

/-- The part of `Σ` that does not depend on `c`. -/
def covZero (p q : Fin 12 × Fin 10) : ℤ := if p.1 = q.1 ∧ p.2 = q.2 then 8 else 0

/-- The coefficient of `c²` in `Σ`. -/
def covOne (p q : Fin 12 × Fin 10) : ℤ :=
  64 * (idZ p.1 p.2 * idZ q.1 q.2) + 8 * (idZ p.1 q.2 * idZ q.1 p.2) -
    if p.1 = q.1 ∧ p.2 = q.2 ∧ 10 ≤ (p.1 : ℕ) then 8 else 0

lemma idMat_mul_transpose (i j : Fin 12) :
    (idMat * idMatᵀ) i j = ((if i = j ∧ (i : ℕ) < 10 then 1 else 0 : ℤ) : ℝ) := by
  have h : ∀ i j : Fin 12, ∑ a, idZ i a * idZ j a = if i = j ∧ (i : ℕ) < 10 then 1 else 0 := by
    decide +kernel
  rw [← h]
  simp [Matrix.mul_apply, idMat]

lemma sum_covZero : ∑ p, ∑ q, covZero p q ^ 2 = 7680 := by
  simp only [Fintype.sum_prod_type, sq]
  decide +kernel

lemma sum_covZero_mul : ∑ p, ∑ q, covZero p q * covOne p q = 4480 := by
  simp only [Fintype.sum_prod_type]
  decide +kernel

lemma sum_covOne : ∑ p, ∑ q, covOne p q ^ 2 = 427520 := by
  simp only [Fintype.sum_prod_type, sq]
  decide +kernel

lemma sum_minors : ∑ p : Fin 12 × Fin 10, ∑ q : Fin 12 × Fin 10,
    (idZ p.1 p.2 * idZ q.1 q.2 - idZ p.1 q.2 * idZ q.1 p.2) ^ 2 = 180 := by
  simp only [Fintype.sum_prod_type, sq]
  decide +kernel

section Curve

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Fin 8 → Ω → Fin 10 → ℝ}
  {ξ : Fin 8 → Ω → Fin 12 → ℝ} {c : ℝ}

lemma gradCov_figure (h : IsGaussianInput P v ξ) (hc : c ^ 2 ≤ 1) (p q : Fin 12 × Fin 10) :
    gradCov P (errorVec c idMat v ξ) v p q = covZero p q + c ^ 2 * covOne p q := by
  obtain ⟨i, k⟩ := p
  obtain ⟨j, l⟩ := q
  rw [gradCov_generator h hc, idMat_mul_transpose]
  simp only [idMat, Matrix.of_apply, covZero, covOne, Fintype.card_fin, one_apply]
  push_cast
  by_cases hij : i = j
  · by_cases hkl : k = l
    · rcases lt_or_ge (i : ℕ) 10 with h10 | h10
      · simp only [hij ▸ h10, hij, hkl, not_le.2 (hij ▸ h10 : (j : ℕ) < 10), and_true, and_false,
          ite_true, ite_false]
        ring
      · simp only [hij ▸ h10, hij, hkl, not_lt.2 (hij ▸ h10 : 10 ≤ (j : ℕ)), and_true, and_false,
          ite_true, ite_false]
        ring
    · simp only [hkl, false_and, and_false, ite_false]
      ring
  · simp only [hij, false_and, ite_false]
    ring

lemma oddPart_figure (h : IsGaussianInput P v ξ) (hc : c ^ 2 ≤ 1) (p q : Fin 12 × Fin 10) :
    oddPart (gradCov P (errorVec c idMat v ξ) v) p q =
      28 * c ^ 2 * ((idZ p.1 p.2 * idZ q.1 q.2 - idZ p.1 q.2 * idZ q.1 p.2 : ℤ) : ℝ) := by
  obtain ⟨i, k⟩ := p
  obtain ⟨j, l⟩ := q
  have h1 : (idMat * idMatᵀ) j i = (idMat * idMatᵀ) i j := by
    rw [← transpose_apply (idMat * idMatᵀ), transpose_mul, transpose_transpose]
  have h2 : (1 : Matrix (Fin 12) (Fin 12) ℝ) j i = (1 : Matrix (Fin 12) (Fin 12) ℝ) i j := by
    simp [one_apply, eq_comm]
  have h3 : ∀ i k, idMat i k = (idZ i k : ℝ) := fun _ _ => rfl
  simp only [oddPart, Matrix.smul_apply, Matrix.sub_apply, pt1_apply, gradCov_generator h hc, h1,
    h2, h3, smul_eq_mul, Fintype.card_fin]
  push_cast
  ring

/-- Figure 2, right: with `B = 8` tokens, `m = 12`, `n = 10`, `M` the `12 × 10` identity and
`u = c M v + √(1 - c²) ξ`, the odd share of the energy of `Σ` is
`441 c⁴/(24 + 28 c² + 1336 c⁴)`. -/
theorem odd_energy_curve (h : IsGaussianInput P v ξ) (hc : c ^ 2 ≤ 1) :
    frobSq (oddPart (gradCov P (errorVec c idMat v ξ) v)) /
      frobSq (gradCov P (errorVec c idMat v ξ) v) =
        441 * c ^ 4 / (24 + 28 * c ^ 2 + 1336 * c ^ 4) := by
  have h1 : frobSq (oddPart (gradCov P (errorVec c idMat v ξ) v)) = 320 * (441 * c ^ 4) := by
    have h2 := congrArg (fun z : ℤ => (z : ℝ)) sum_minors
    simp only [Int.cast_sum, Int.cast_pow] at h2
    simp only [frobSq, oddPart_figure h hc, mul_pow (28 * c ^ 2), ← mul_sum, h2]
    norm_num
    ring
  have h2 : frobSq (gradCov P (errorVec c idMat v ξ) v) =
      320 * (24 + 28 * c ^ 2 + 1336 * c ^ 4) := by
    have h3 := congrArg (fun z : ℤ => (z : ℝ)) sum_covZero
    have h4 := congrArg (fun z : ℤ => (z : ℝ)) sum_covZero_mul
    have h5 := congrArg (fun z : ℤ => (z : ℝ)) sum_covOne
    simp only [Int.cast_sum, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at h3 h4 h5
    have h6 : ∀ x y : ℝ, (x + c ^ 2 * y) ^ 2 = x ^ 2 + 2 * c ^ 2 * (x * y) + c ^ 4 * y ^ 2 :=
      fun x y => by ring
    simp only [frobSq, gradCov_figure h hc, h6, sum_add_distrib, ← mul_sum, h3, h4, h5]
    ring
  rw [h1, h2, mul_div_mul_left _ _ (by norm_num)]

end Curve

end ReadingTheResidual
