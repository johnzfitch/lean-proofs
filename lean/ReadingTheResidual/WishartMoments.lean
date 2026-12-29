/-
"Reading the Residual", Section 5.4: the principal minors of a Wishart matrix. For every law
`W_m(ν, I)`, whatever the real degree `ν` is, the expectation of a `k × k` principal minor is
`c ν (ν - 1) ⋯ (ν - k + 1)` with a constant `c > 0` that depends only on `k` and the minor.

The moment generating function of `tr(Θ S)` is a power `D(t)^{-ν/2}` with `D` independent of `ν`, so
the moments are polynomials in `ν`. By the polarization identity the same holds for products of
linear forms, hence for a `k × k` minor, with degree at most `k`. For `ν = 0, 1, …, k - 1` there is
a law of matrices `A Aᵀ` of rank below `k`, so these are the zeros, and for `ν = k` the value is
positive.
-/
import ReadingTheResidual.Rank
import ReadingTheResidual.Wishart
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Probability.Moments.MGFAnalytic

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory Filter Topology Polynomial
open scoped ENNReal

/-! ### Products as combinations of powers -/

/-- The polarization identity: a product of `k` elements is a combination of `k`-th powers of
partial sums. -/
lemma polarization {R : Type*} [CommRing R] (k : ℕ) (a : Fin k → R) :
    ∑ U : Finset (Fin k), (-1) ^ U.card * (∑ i ∈ Uᶜ, a i) ^ k = k.factorial * ∏ i, a i := by
  classical
  have h1 : ∀ U : Finset (Fin k), (∑ i ∈ Uᶜ, a i) ^ k =
      ∑ f : Fin k → Fin k, if ∀ j, f j ∉ U then ∏ j, a (f j) else 0 := by
    intro U
    have h := Finset.prod_univ_sum (fun _ : Fin k => Uᶜ) fun _ i => a i
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp [Fintype.mem_piFinset]
  have h2 : ∀ f : Fin k → Fin k, ∑ U : Finset (Fin k), (-1) ^ U.card *
      (if ∀ j, f j ∉ U then ∏ j, a (f j) else 0) =
        if Function.Surjective f then ∏ j, a (f j) else 0 := by
    intro f
    have h3 : ∀ U : Finset (Fin k), (∀ j, f j ∉ U) ↔ U ∈ (Finset.univ.image f)ᶜ.powerset := by
      intro U
      rw [Finset.mem_powerset]
      constructor
      · intro h i hi
        rw [Finset.mem_compl, Finset.mem_image]
        rintro ⟨j, _, rfl⟩
        exact h j hi
      · intro h j hj
        exact Finset.mem_compl.1 (h hj) (Finset.mem_image_of_mem f (Finset.mem_univ j))
    simp_rw [h3, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
    have h4 := Finset.sum_powerset_neg_one_pow_card (x := (Finset.univ.image f)ᶜ)
    have h5 : ∑ U ∈ (Finset.univ.image f)ᶜ.powerset, (-1 : R) ^ U.card =
        if (Finset.univ.image f)ᶜ = ∅ then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → R) h4
      push_cast at this
      simpa using this
    have h6 : (Finset.univ.image f)ᶜ = ∅ ↔ Function.Surjective f := by
      rw [Finset.compl_eq_empty_iff, Finset.eq_univ_iff_forall]
      simp [Function.Surjective]
    rw [h5]
    by_cases hf : Function.Surjective f
    · simp [h6.2 hf, hf]
    · simp [mt h6.1 hf, hf]
  calc ∑ U : Finset (Fin k), (-1) ^ U.card * (∑ i ∈ Uᶜ, a i) ^ k
      = ∑ f : Fin k → Fin k, ∑ U : Finset (Fin k), (-1) ^ U.card *
          (if ∀ j, f j ∉ U then ∏ j, a (f j) else 0) := by
        simp_rw [h1, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ f : Fin k → Fin k, if Function.Surjective f then ∏ j, a (f j) else 0 :=
        Finset.sum_congr rfl fun f _ => h2 f
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ j, a (σ j) := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun σ _ => ⇑σ) (fun σ _ => ?_) (fun σ _ τ _ h => ?_)
          (fun f hf => ?_) fun σ _ => rfl
        · simpa using σ.surjective
        · exact DFunLike.coe_injective h
        · have h6 : Function.Bijective f :=
            Finite.surjective_iff_bijective.1 (Finset.mem_filter.1 hf).2
          exact ⟨Equiv.ofBijective f h6, Finset.mem_univ _, rfl⟩
    _ = k.factorial * ∏ i, a i := by
        simp_rw [fun σ : Equiv.Perm (Fin k) => Equiv.prod_comp σ a]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### Moments of linear forms -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped ContDiff in
lemma contDiff_det_line (Θ : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => (1 - (2 : ℝ) • (t • Θ)).det := by
  simp only [det_apply', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  fun_prop

/-- `E exp(t tr(Θ S)) = det(I - 2tΘ)^{-ν/2}` for `t` near zero, and `0` is an interior point of the
set of all `t` for which the expectation is finite. -/
lemma mgf_line {ν : ℝ} {μ : Measure (Matrix ι ι ℝ)} (h : IsWishart ν 1 μ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsSymm) : 0 ∈ interior (integrableExpSet (fun S => (Θ * S).trace) μ) ∧
      mgf (fun S => (Θ * S).trace) μ =ᶠ[𝓝 0]
        fun t => (1 - (2 : ℝ) • (t • Θ)).det ^ (-ν / 2) := by
  have h1 := eventually_smul h.transform Θ
  have e : ∀ (t : ℝ) (S : Matrix ι ι ℝ), t * (Θ * S).trace = (t • Θ * S).trace := fun t S => by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  constructor
  · rw [mem_interior_iff_mem_nhds]
    filter_upwards [h1] with t ht
    change Integrable (fun S : Matrix ι ι ℝ => Real.exp (t * (Θ * S).trace)) μ
    simp only [e]
    exact (ht (hΘ.smul t)).1
  · filter_upwards [h1] with t ht
    simp only [mgf, e]
    rw [(ht (hΘ.smul t)).2, mul_one]

open scoped ContDiff in
/-- The moments of `tr(Θ S)` for a Wishart matrix `S` are polynomials in the degree. The `k`-th one
has degree at most `k`. -/
lemma exists_moment_polynomial {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsSymm) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ (ν : ℝ) (μ : Measure (Matrix ι ι ℝ)), IsWishart ν 1 μ →
      ∫ S, (Θ * S).trace ^ k ∂μ = p.eval ν := by
  set D : ℝ → ℝ := fun t => (1 - (2 : ℝ) • (t • Θ)).det with hD
  set g : ℝ → ℝ := fun t => -(1 / 2) * (deriv D t / D t) with hg
  have hDs : ContDiff ℝ ∞ D := contDiff_det_line Θ
  have hD0 : D 0 = 1 := by simp [hD]
  have hDpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D t :=
    (hDs.continuous.tendsto 0).eventually_const_lt (by rw [hD0]; exact one_pos)
  have hgs : ∀ n : ℕ, ContDiffAt ℝ n g 0 := fun n => by
    have h1 : ContDiff ℝ ∞ (deriv D) := (contDiff_infty_iff_deriv.1 hDs).2
    have h2 : ContDiffAt ℝ ∞ g 0 :=
      contDiffAt_const.mul (h1.contDiffAt.div hDs.contDiffAt (by rw [hD0]; exact one_ne_zero))
    exact h2.of_le (by exact_mod_cast le_top)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · refine ⟨1, by simp, fun ν μ h => ?_⟩
      have := h.prob
      simp
    · choose! p hp1 hp2 using ih
      refine ⟨X * ∑ i ∈ Finset.range (k + 1),
        C (k.choose i * iteratedDeriv i g 0) * p (k - i), ?_, fun ν μ h => ?_⟩
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X, add_comm]
        refine Nat.succ_le_succ (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
        exact (natDegree_C_mul_le _ _).trans ((hp1 (k - i) (by omega)).trans (Nat.sub_le _ _))
      · obtain ⟨h0, h1⟩ := mgf_line h hΘ
        set M := mgf (fun S : Matrix ι ι ℝ => (Θ * S).trace) μ with hM
        have hMs : ∀ n : ℕ, ContDiffAt ℝ n M 0 := fun n => by
          have h2 : ContDiffAt ℝ ∞ (fun t => D t ^ (-ν / 2)) 0 :=
            hDs.contDiffAt.rpow_const_of_ne (by rw [hD0]; exact one_ne_zero)
          exact (h2.of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq h1
        have h3 : deriv M =ᶠ[𝓝 0] fun t => ν * (g * M) t := by
          filter_upwards [h1.deriv, h1, hDpos] with t h4 h5 h6
          have h7 : HasDerivAt D (deriv D t) t :=
            (hDs.differentiable (by simp)).differentiableAt.hasDerivAt
          rw [h4, (h7.rpow_const (Or.inl h6.ne')).deriv, Pi.mul_apply, h5, hg,
            Real.rpow_sub_one h6.ne']
          ring
        have h8 := iteratedDeriv_mgf_zero h0 (k + 1)
        rw [iteratedDeriv_succ', ← hM, h3.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
          iteratedDeriv_mul (hgs k) (hMs k)] at h8
        rw [← show ∫ S, ((fun S : Matrix ι ι ℝ => (Θ * S).trace) ^ (k + 1)) S ∂μ =
          ∫ S, (Θ * S).trace ^ (k + 1) ∂μ from rfl, ← h8, eval_mul, eval_X, eval_finsetSum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [eval_mul, eval_C, ← hp2 (k - i) (by omega) ν μ h, hM, iteratedDeriv_mgf_zero h0]
        rfl


/-- The expectation of a product of linear forms of a Wishart matrix is a polynomial in the
degree. -/
lemma exists_product_polynomial {k : ℕ} {Θ : Fin k → Matrix ι ι ℝ} (hΘ : ∀ i, (Θ i).IsSymm) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ (ν : ℝ) (μ : Measure (Matrix ι ι ℝ)), IsWishart ν 1 μ →
      Integrable (fun S => ∏ i, (Θ i * S).trace) μ ∧
        ∫ S, ∏ i, (Θ i * S).trace ∂μ = p.eval ν := by
  have hs : ∀ U : Finset (Fin k), (∑ i ∈ Uᶜ, Θ i).IsSymm := fun U => by
    rw [IsSymm, transpose_sum]
    exact Finset.sum_congr rfl fun i _ => hΘ i
  choose p hp1 hp2 using fun U : Finset (Fin k) => exists_moment_polynomial (hs U) k
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have e : ∀ S : Matrix ι ι ℝ, ∏ i, (Θ i * S).trace = (k.factorial : ℝ)⁻¹ *
      ∑ U : Finset (Fin k), (-1) ^ U.card * ((∑ i ∈ Uᶜ, Θ i) * S).trace ^ k := fun S => by
    have h := polarization k fun i => (Θ i * S).trace
    simp_rw [← trace_sum, ← Matrix.sum_mul] at h
    rw [h, inv_mul_cancel_left₀ hk]
  refine ⟨C (k.factorial : ℝ)⁻¹ * ∑ U : Finset (Fin k), C ((-1) ^ U.card) * p U, ?_,
    fun ν μ h => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun U _ => ?_)
    exact (natDegree_C_mul_le _ _).trans (hp1 U)
  · have hi : ∀ U : Finset (Fin k), Integrable
        (fun S : Matrix ι ι ℝ => (-1 : ℝ) ^ U.card * ((∑ i ∈ Uᶜ, Θ i) * S).trace ^ k) μ :=
      fun U => (integrable_pow_of_mem_interior_integrableExpSet (mgf_line h (hs U)).1 k).const_mul _
    simp_rw [e]
    refine ⟨(integrable_finsetSum _ fun U _ => hi U).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun U _ => hi U, eval_mul, eval_C,
      eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [integral_const_mul, hp2 U ν μ h, eval_mul, eval_C]

/-- The expectation of a `k × k` principal minor of a Wishart matrix is a polynomial of degree at
most `k` in the degree `ν`. -/
lemma exists_minor_polynomial {k : ℕ} (f : Fin k → ι) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ (ν : ℝ) (μ : Measure (Matrix ι ι ℝ)), IsWishart ν 1 μ →
      Integrable (fun S => (S.submatrix f f).det) μ ∧
        ∫ S, (S.submatrix f f).det ∂μ = p.eval ν := by
  set E : ι → ι → Matrix ι ι ℝ := fun a b =>
    (1 / 2 : ℝ) • (Matrix.single a b 1 + Matrix.single b a 1) with hE
  have hEs : ∀ a b, (E a b).IsSymm := fun a b => by
    rw [IsSymm, hE, transpose_smul, transpose_add, transpose_single, transpose_single, add_comm]
  have hEt : ∀ a b (S : Matrix ι ι ℝ), S.IsSymm → (E a b * S).trace = S a b := by
    intro a b S hS
    rw [hE, Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, trace_single_mul,
      trace_single_mul, hS.apply, smul_eq_mul]
    ring
  choose p hp1 hp2 using fun σ : Equiv.Perm (Fin k) =>
    exists_product_polynomial fun i : Fin k => hEs (f (σ i)) (f i)
  refine ⟨∑ σ : Equiv.Perm (Fin k), C ((Equiv.Perm.sign σ : ℤ) : ℝ) * p σ, ?_, fun ν μ h => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans (hp1 σ)
  · have e : ∀ᵐ S ∂μ, ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, (E (f (σ i)) (f i) * S).trace = (S.submatrix f f).det := by
      filter_upwards [h.symm] with S hS
      rw [det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [hEt _ _ S hS, submatrix_apply]
    have hi : ∀ σ : Equiv.Perm (Fin k), Integrable (fun S : Matrix ι ι ℝ =>
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (E (f (σ i)) (f i) * S).trace) μ :=
      fun σ => ((hp2 σ ν μ h).1).const_mul _
    refine ⟨(integrable_finsetSum _ fun σ _ => hi σ).congr e, ?_⟩
    rw [← integral_congr_ae e, integral_finsetSum _ fun σ _ => hi σ, eval_finsetSum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, (hp2 σ ν μ h).2, eval_mul, eval_C]

lemma eval_eq_of_roots {k : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ k)
    (h : ∀ i ∈ Finset.range k, p.eval (i : ℝ) = 0) :
    ∃ c : ℝ, ∀ x : ℝ, p.eval x = c * ∏ i ∈ Finset.range k, (x - i) := by
  set q : ℝ[X] := ∏ i ∈ Finset.range k, (X - C (i : ℝ)) with hq
  have hqm : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hqd : q.natDegree = k := by
    rw [hq, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hq0 : ∀ x : ℝ, q.eval x = ∏ i ∈ Finset.range k, (x - i) := fun x => by
    rw [hq, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  refine ⟨p.coeff k, fun x => ?_⟩
  have h1 : p = C (p.coeff k) * q := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq
      ((Finset.range k).map ⟨(Nat.cast : ℕ → ℝ), Nat.cast_injective⟩) ?_ ?_
    · rw [Finset.card_map, Finset.card_range]
      refine (degree_lt_iff_coeff_zero _ _).2 fun j hj => ?_
      rw [coeff_sub, coeff_C_mul]
      rcases hj.eq_or_lt with rfl | hj
      · have : q.coeff k = 1 := by
          have := hqm.coeff_natDegree
          rwa [hqd] at this
        rw [this, mul_one, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj),
          coeff_eq_zero_of_natDegree_lt (hqd.trans_lt hj), mul_zero, sub_zero]
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
      rw [Function.Embedding.coeFn_mk, h i hi, eval_mul, hq0,
        Finset.prod_eq_zero hi (sub_self _), mul_zero]
  conv_lhs => rw [h1]
  rw [eval_mul, eval_C, hq0]

/-- `E det(S_{kk}) = c ν (ν - 1) ⋯ (ν - k + 1)` with `c > 0`, for the `k × k` principal minors of a
Wishart matrix of any real degree `ν`. -/
theorem exists_minor_formula {k : ℕ} {f : Fin k → ι} (hf : Function.Injective f) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ν : ℝ) (μ : Measure (Matrix ι ι ℝ)), IsWishart ν 1 μ →
      Integrable (fun S => (S.submatrix f f).det) μ ∧
        ∫ S, (S.submatrix f f).det ∂μ = c * ∏ i ∈ Finset.range k, (ν - i) := by
  obtain ⟨p, hp1, hp2⟩ := exists_minor_polynomial f
  -- the minors of `A Aᵀ` with a Gaussian matrix `A` with `i` columns
  have hG : ∀ i : ℕ, ∃ P : Measure (Unit × ι × Fin i → ℝ), IsProbabilityMeasure P ∧
      ∃ A : Unit → (Unit × ι × Fin i → ℝ) → Matrix ι (Fin i) ℝ, IsStdGaussian P A := fun i =>
    ⟨_, inferInstance, _, isStdGaussian_infinitePi Unit ι (Fin i)⟩
  have hE : ∀ (i : ℕ) (P : Measure (Unit × ι × Fin i → ℝ)) [IsProbabilityMeasure P]
      (A : Unit → (Unit × ι × Fin i → ℝ) → Matrix ι (Fin i) ℝ), IsStdGaussian P A →
      Integrable (fun ω => (((A () ω).submatrix f id) * ((A () ω).submatrix f id)ᵀ).det) P ∧
        ∫ ω, (((A () ω).submatrix f id) * ((A () ω).submatrix f id)ᵀ).det ∂P =
          p.eval (i : ℝ) := by
    intro i P _ A hA
    have hW := isStandardWishart_gaussian hA ()
    rw [Fintype.card_fin] at hW
    have h1 := hp2 _ _ hW.isWishart
    have hc : Continuous fun S : Matrix ι ι ℝ => (S.submatrix f f).det := by fun_prop
    have hm := hA.aemeasurable_mul_transpose ()
    rw [integrable_map_measure hc.aestronglyMeasurable hm,
      integral_map hm hc.aestronglyMeasurable] at h1
    exact h1
  have h0 : ∀ i ∈ Finset.range k, p.eval (i : ℝ) = 0 := by
    intro i hi
    obtain ⟨P, _, A, hA⟩ := hG i
    rw [← (hE i P A hA).2]
    have h2 : ∀ ω, (((A () ω).submatrix f id) * ((A () ω).submatrix f id)ᵀ).det = 0 := fun ω => by
      have := det_sum_eq_zero (T := Unit) (c := fun _ => 1) (fun _ => zero_le_one)
        (fun _ => (A () ω).submatrix f id) (by simpa using hi)
      simpa using this
    simp only [h2, integral_zero]
  have hk : 0 < p.eval (k : ℝ) := by
    obtain ⟨P, _, A, hA⟩ := hG k
    obtain ⟨h3, h1⟩ := hE k P A hA
    rw [← h1]
    have hsq : ∀ ω, (((A () ω).submatrix f id) * ((A () ω).submatrix f id)ᵀ).det =
        ((A () ω).submatrix f id).det ^ 2 := fun ω => by rw [det_mul, det_transpose, sq]
    have h4 := ae_det_ne_zero hA (κ := Fin k) hf (g := fun j => ((), j))
      fun a b h => by simpa using h
    refine lt_of_le_of_ne (integral_nonneg fun ω => ?_) fun h5 => ?_
    · simp only [Pi.zero_apply]
      rw [hsq]; exact sq_nonneg _
    · rw [eq_comm, integral_eq_zero_iff_of_nonneg (fun ω => ?_) h3] at h5
      · obtain ⟨ω, h6, h7⟩ := (h4.and h5).exists
        simp only [Pi.zero_apply] at h7
        rw [hsq] at h7
        exact h6 (pow_eq_zero_iff two_ne_zero |>.1 h7)
      · simp only [Pi.zero_apply]
        rw [hsq]; exact sq_nonneg _
  obtain ⟨c, hc⟩ := eval_eq_of_roots hp1 h0
  refine ⟨c, ?_, fun ν μ h => ?_⟩
  · rw [hc] at hk
    refine pos_of_mul_pos_left hk (Finset.prod_nonneg fun i hi => ?_)
    have : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  · rw [← hc]
    exact hp2 ν μ h

end ReadingTheResidual
