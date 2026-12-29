/-
"Every Context Casts a Shadow", Proposition D.1: the restrictions of the functions `η(24tτ)`,
`t = 1, 2, 3, …`, to a segment of the imaginary axis span a dense subspace of the continuous
functions, and of the weighted `L²` space.

With `x = e^{-2πy}` Euler's pentagonal number theorem gives
`η(24t · iy) = Σ_{k ∈ ℤ} (-1)^k x^{t(6k-1)²}`, which is the series `Σ_{n ≥ 1} χ(n) x^{tn²}` of the
paper, since the numbers `|6k-1|` are the positive integers prime to `6`. The paper then recovers
`x^t` by Möbius inversion. Here the argument is shorter. Let `V` be the closed span and `d_t` the
norm of `x^t` in the quotient by `V`. The term `k = 0` of the series is `x^t`, so
`d_t ≤ Σ_{k ≠ 0} d_{t(6k-1)²}`. If `C` is the supremum of `t d_t`, this gives
`C ≤ C Σ_{k ≠ 0} (6k-1)^{-2}`, and the sum is less than `1`, so `C = 0`. The end of the proof is
that of the paper, with the theorem of Stone and Weierstrass.
-/
import EichlerKernel.Spaces
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.Quotient

namespace ContextShadow

open MeasureTheory Set Filter Topology

/-- The restriction of `η(24tτ)` to `τ = iy`. The values are real (`etaAxis_spec`). -/
noncomputable def etaAxis (t : ℕ) (y : ℝ) : ℝ :=
  (ModularForm.eta (24 * t * (Complex.I * y))).re

/-- `1 + 24 · k(3k-1)/2 = (6k-1)²`. -/
lemma pentagonal_eq (k : ℤ) : 1 + 24 * pentagonal k = (6 * k - 1).natAbs ^ 2 := by
  have h1 : (k * (3 * k - 1)) % 2 = 0 := by
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩ <;> ring_nf <;> omega
  have h2 : 0 ≤ k * (3 * k - 1) / 2 := by
    refine Int.ediv_nonneg ?_ (by norm_num)
    rcases le_or_gt k 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
    · exact mul_nonneg h.le (by linarith)
  zify
  rw [pentagonal_def, Int.toNat_of_nonneg h2, sq_abs]
  have h3 : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := by omega
  linear_combination 12 * h3

/-- The series for `η(24tτ)` on the axis, a form of the pentagonal number theorem:
`η(24t · iy) = Σ_{k ∈ ℤ} (-1)^k x^{t(6k-1)²}` with `x = e^{-2πy}`. In particular the value is
real. -/
theorem etaAxis_spec {t : ℕ} (ht : t ≠ 0) {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => ((k.negOnePow : ℤ) : ℝ) *
        Real.exp (-2 * Real.pi * y) ^ (t * (6 * k - 1).natAbs ^ 2)) (etaAxis t y) ∧
      (etaAxis t y : ℂ) = ModularForm.eta (24 * t * (Complex.I * y)) := by
  set q := Real.exp (-2 * Real.pi * y) with hq
  set z : ℂ := 24 * t * (Complex.I * y) with hz
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    have := mul_pos Real.pi_pos hy
    linarith
  have hX : Complex.exp (2 * Real.pi * Complex.I * z) = ((q ^ (24 * t) : ℝ) : ℂ) := by
    rw [hq, ← Real.exp_nat_mul, Complex.ofReal_exp, hz]
    congr 1
    push_cast
    linear_combination (48 * Real.pi * t * y : ℂ) * Complex.I_sq
  have hX' : Function.Periodic.qParam 24 z = ((q ^ t : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, hq, ← Real.exp_nat_mul, Complex.ofReal_exp, hz]
    congr 1
    push_cast
    linear_combination (2 * Real.pi * t * y : ℂ) * Complex.I_sq
  have hX1 : ‖((q ^ (24 * t) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ hq0.le hq1 (by omega)
  have h1 : ModularForm.eta z = ((q ^ t : ℝ) : ℂ) * eulerFunction ((q ^ (24 * t) : ℝ) : ℂ) := by
    rw [ModularForm.eta, hX', eulerFunction_eq_tprod hX1]
    simp_rw [ModularForm.eta_q_eq_pow, hX]
  have h2 : HasSum (fun k : ℤ => (((k.negOnePow : ℤ) : ℝ) *
      q ^ (t * (6 * k - 1).natAbs ^ 2) : ℝ) : ℤ → ℂ) (ModularForm.eta z) := by
    rw [h1]
    refine ((hasSum_eulerFunction_pentagonal hX1).mul_left _).congr_fun fun k => ?_
    rw [← pentagonal_eq]
    push_cast
    ring
  have h3 := Complex.hasSum_re h2
  have h4 := Complex.hasSum_im h2
  simp only [Complex.ofReal_re, Complex.ofReal_im] at h3 h4
  refine ⟨h3, ?_⟩
  have h5 : (ModularForm.eta z).im = 0 := h4.unique hasSum_zero
  exact Complex.ext (by simp [etaAxis, hz]) (by rw [h5, Complex.ofReal_im])

/-! ### The constant of the recursion -/

lemma five_natAbs_le (k : ℤ) : 5 * (|k| : ℤ) ≤ ((6 * k - 1).natAbs : ℤ) := by
  rcases abs_cases k with h | h <;> omega

/-- `Σ_{k ≠ 0} (6k-1)^{-2} < 1`. -/
lemma recursion_const : ∃ θ < 1, HasSum (fun k : ℤ => if k = 0 then (0 : ℝ) else
    (((6 * k - 1).natAbs : ℝ) ^ 2)⁻¹) θ := by
  have h1 := hasSum_zeta_two
  have h2 : HasSum (fun k : ℤ => (25 : ℝ)⁻¹ * (1 / (k : ℝ) ^ 2))
      ((25 : ℝ)⁻¹ * (Real.pi ^ 2 / 6) + (25 : ℝ)⁻¹ * (Real.pi ^ 2 / 6)) := by
    refine HasSum.of_nat_of_neg_add_one (by simpa using h1.mul_left (25 : ℝ)⁻¹) ?_
    have h3 := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 h1
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, sub_zero] at h3
    refine (h3.mul_left (25 : ℝ)⁻¹).congr_fun fun n => ?_
    push_cast
    rw [neg_sq]
  have h4 : ∀ k : ℤ, (if k = 0 then (0 : ℝ) else (((6 * k - 1).natAbs : ℝ) ^ 2)⁻¹) ≤
      (25 : ℝ)⁻¹ * (1 / (k : ℝ) ^ 2) := fun k => by
    split_ifs with hk
    · positivity
    · have h5 : (5 * |(k : ℝ)|) ≤ ((6 * k - 1).natAbs : ℝ) := by
        have := (Int.cast_le (R := ℝ)).2 (five_natAbs_le k)
        simpa using this
      have h6 : 0 < |(k : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk)
      rw [one_div, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      calc (25 : ℝ) * (k : ℝ) ^ 2 = (5 * |(k : ℝ)|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h5 2
  have h7 : Summable fun k : ℤ => if k = 0 then (0 : ℝ) else (((6 * k - 1).natAbs : ℝ) ^ 2)⁻¹ :=
    h2.summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) h4
  refine ⟨_, ?_, h7.hasSum⟩
  have h8 := hasSum_le h4 h7.hasSum h2
  have h9 : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

/-! ### Density -/

variable {ε Y : ℝ}

/-- The function `x^t`, `x = e^{-2πy}`, on `[ε, Y]`. -/
noncomputable def expMode (ε Y : ℝ) (t : ℕ) : C(Icc ε Y, ℝ) :=
  ⟨fun y => Real.exp (-2 * Real.pi * y) ^ t, by fun_prop⟩

lemma norm_expMode_le (t : ℕ) : ‖expMode ε Y t‖ ≤ Real.exp (-2 * Real.pi * ε) ^ t := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
  rw [expMode, ContinuousMap.coe_mk, Real.norm_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) t
  have := mul_le_mul_of_nonneg_left y.2.1 Real.pi_pos.le
  linarith

/-- The series for `η(24tτ)` converges in `C([ε, Y])`. -/
lemma hasSum_etaMode (hε : 0 < ε) {t : ℕ} (ht : t ≠ 0) :
    ∃ F : C(Icc ε Y, ℝ), (∀ y, F y = etaAxis t y) ∧
      HasSum (fun k : ℤ => ((k.negOnePow : ℤ) : ℝ) •
        expMode ε Y (t * (6 * k - 1).natAbs ^ 2)) F := by
  set q := Real.exp (-2 * Real.pi * ε) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0.le, hq, Real.exp_lt_one_iff]
    have := mul_pos Real.pi_pos hε
    linarith
  have h1 : Summable fun k : ℤ => ‖((k.negOnePow : ℤ) : ℝ) •
      expMode ε Y (t * (6 * k - 1).natAbs ^ 2)‖ := by
    have h2 : Summable fun k : ℤ => q ^ (6 * k - 1).natAbs := by
      have h3 : Function.Injective fun k : ℤ => (6 * k - 1 : ℤ) := fun a b h => by
        simp only at h; omega
      have h4 : Summable fun n : ℤ => q ^ n.natAbs := by
        have h5 := summable_geometric_of_norm_lt_one hq1
        refine Summable.of_nat_of_neg (by simpa using h5) (by simpa using h5)
      exact h4.comp_injective h3
    refine h2.of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_
    have h6 : ‖((k.negOnePow : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]
    rw [norm_smul, h6, one_mul]
    refine (norm_expMode_le _).trans (pow_le_pow_of_le_one hq0.le
      (by rwa [Real.norm_of_nonneg hq0.le] at hq1 : q < 1).le ?_)
    calc (6 * k - 1).natAbs ≤ (6 * k - 1).natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht)
  refine ⟨_, fun y => ?_, h1.of_norm.hasSum⟩
  have h7 := (ContinuousMap.hasSum_apply h1.of_norm.hasSum y)
  exact h7.unique (etaAxis_spec ht (hε.trans_le y.2.1)).1

lemma continuous_etaAxis (hε : 0 < ε) {t : ℕ} (ht : t ≠ 0) :
    Continuous fun y : Icc ε Y => etaAxis t y := by
  obtain ⟨F, hF, -⟩ := hasSum_etaMode (Y := Y) hε ht
  exact F.continuous.congr hF

/-- The restriction of `η(24tτ)`, `t ≥ 1`, to `τ = iy`, `y ∈ [ε, Y]`. -/
noncomputable def etaMode (hε : 0 < ε) (Y : ℝ) (t : ℕ+) : C(Icc ε Y, ℝ) :=
  ⟨fun y => etaAxis t y, continuous_etaAxis hε t.ne_zero⟩

/-- A closed subspace that contains every `η(24tτ)` contains every `x^t`, `t ≥ 1`. -/
lemma expMode_mem (hε : 0 < ε) (V : Submodule ℝ C(Icc ε Y, ℝ))
    (hV : IsClosed (V : Set C(Icc ε Y, ℝ))) (h : ∀ t : ℕ+, etaMode hε Y t ∈ V)
    {t : ℕ} (ht : t ≠ 0) : expMode ε Y t ∈ V := by
  have : IsClosed (V : Set C(Icc ε Y, ℝ)) := hV
  obtain ⟨θ, hθ1, hθ⟩ := recursion_const
  have hθ0 : 0 ≤ θ := hθ.nonneg fun k => by split_ifs <;> positivity
  set d : ℕ → ℝ := fun t => ‖V.mkQ (expMode ε Y t)‖ with hd
  -- the recursion for the distances
  have h1 : ∀ C : ℝ, (∀ t : ℕ, t ≠ 0 → d t ≤ C / t) → ∀ t : ℕ, t ≠ 0 → d t ≤ C * θ / t := by
    intro C hC t ht
    obtain ⟨F, hF, hs⟩ := hasSum_etaMode (Y := Y) hε ht
    have h2 : F ∈ V := by
      have h3 : F = etaMode hε Y ⟨t, Nat.pos_of_ne_zero ht⟩ := ContinuousMap.ext hF
      exact h3 ▸ h _
    have h4 : HasSum (fun k : ℤ => V.mkQ (((k.negOnePow : ℤ) : ℝ) •
        expMode ε Y (t * (6 * k - 1).natAbs ^ 2))) 0 := by
      have h5 := hs.mapL V.mkQL
      rwa [Submodule.mkQL_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).2 h2] at h5
    have h6 := h4.update 0 0
    have h7 : HasSum (fun k : ℤ => C / t * if k = 0 then (0 : ℝ) else
        (((6 * k - 1).natAbs : ℝ) ^ 2)⁻¹) (C / t * θ) := hθ.mul_left _
    have h8 := h6.norm_le_of_bounded h7 fun k => ?_
    · have h9 : ((0 - V.mkQ (((Int.negOnePow 0 : ℤ) : ℝ) •
          expMode ε Y (t * (6 * (0 : ℤ) - 1).natAbs ^ 2))) + 0) = - V.mkQ (expMode ε Y t) := by
        simp
      rw [h9, norm_neg] at h8
      calc d t ≤ C / t * θ := h8
        _ = C * θ / t := by ring
    · by_cases hk : k = 0
      · simp [hk]
      · have h10 : ‖((k.negOnePow : ℤ) : ℝ)‖ = 1 := by
          rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]
        have h11 : (6 * k - 1).natAbs ≠ 0 := by omega
        rw [Function.update_of_ne hk, ite_eq_right hk, map_smul, norm_smul, h10, one_mul]
        refine (hC _ (mul_ne_zero ht (pow_ne_zero 2 h11))).trans (le_of_eq ?_)
        push_cast
        rw [div_mul_eq_div_div, div_eq_mul_inv]
  -- the first bound
  set q := Real.exp (-2 * Real.pi * ε) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    have := mul_pos Real.pi_pos hε
    linarith
  obtain ⟨C, hC⟩ := (tendsto_self_mul_const_pow_of_lt_one hq0.le hq1).bddAbove_range
  have h2 : ∀ n : ℕ, ∀ t : ℕ, t ≠ 0 → d t ≤ C * θ ^ n / t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h3 : d t ≤ q ^ t := (Submodule.Quotient.norm_mk_le V _).trans (norm_expMode_le t)
      have h4 : (t : ℝ) * q ^ t ≤ C := hC ⟨t, rfl⟩
      have h5 : (0 : ℝ) < t := by positivity
      rw [pow_zero, mul_one, le_div_iff₀ h5]
      nlinarith
    | succ n ih =>
      intro t ht
      have h3 := h1 _ ih t ht
      rwa [mul_assoc, ← pow_succ] at h3
  have h3 : Tendsto (fun n : ℕ => C * θ ^ n / t) atTop (𝓝 0) := by
    have h4 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C).div_const (t : ℝ)
    simpa using h4
  have h4 : d t ≤ 0 := ge_of_tendsto' h3 fun n => h2 n t ht
  exact (Submodule.Quotient.mk_eq_zero V).1 (norm_le_zero_iff.1 h4)

/-- **Proposition D.1, continuous functions.** The restrictions of `η(24tτ)`, `t = 1, 2, 3, …`, to
`τ = iy`, `y ∈ [ε, Y]`, span a dense subspace of `C([ε, Y])`. -/
theorem eta_dense (hε : 0 < ε) (Y : ℝ) :
    (Submodule.span ℝ (range (etaMode hε Y))).topologicalClosure = ⊤ := by
  set V := (Submodule.span ℝ (range (etaMode hε Y))).topologicalClosure with hV
  have hVc : IsClosed (V : Set C(Icc ε Y, ℝ)) := Submodule.isClosed_topologicalClosure _
  have h1 : ∀ t : ℕ, t ≠ 0 → expMode ε Y t ∈ V := fun t ht =>
    expMode_mem hε V hVc (fun t => Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨t, rfl⟩)) ht
  -- `x p(x)` lies in `V` for every polynomial `p`
  have h2 : ∀ p ∈ Algebra.adjoin ℝ {expMode ε Y 1}, expMode ε Y 1 * p ∈ V := by
    intro p hp
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hp
    obtain ⟨P, rfl⟩ := hp
    change expMode ε Y 1 * Polynomial.aeval (expMode ε Y 1) P ∈ V
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h3 : expMode ε Y 1 * (P.coeff i • expMode ε Y 1 ^ i) =
        P.coeff i • expMode ε Y (i + 1) := by
      ext y
      simp only [expMode, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
        ContinuousMap.pow_apply, ContinuousMap.coe_mk, smul_eq_mul]
      ring
    rw [h3]
    exact V.smul_mem _ (h1 _ (Nat.succ_ne_zero i))
  -- the polynomials in `x` are dense
  have h3 : (Algebra.adjoin ℝ {expMode ε Y 1}).topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro a b hab
    refine ⟨expMode ε Y 1, ⟨_, Algebra.subset_adjoin rfl, rfl⟩, fun h => hab ?_⟩
    simp only [expMode, ContinuousMap.coe_mk, pow_one] at h
    have h4 := Real.exp_injective h
    have h5 := Real.pi_pos
    exact Subtype.ext (mul_left_cancel₀ (by linarith : -2 * Real.pi ≠ 0) h4)
  rw [eq_top_iff]
  intro f _
  -- approximate `f / x`
  let g : C(Icc ε Y, ℝ) := ⟨fun y => f y * Real.exp (2 * Real.pi * y), by fun_prop⟩
  have h4 : f = expMode ε Y 1 * g := by
    ext y
    simp only [expMode, g, ContinuousMap.mul_apply, ContinuousMap.coe_mk, pow_one]
    rw [mul_left_comm, ← Real.exp_add]
    simp
  have h5 : g ∈ closure ((Algebra.adjoin ℝ {expMode ε Y 1} : Subalgebra ℝ C(Icc ε Y, ℝ)) :
      Set C(Icc ε Y, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, h3]
    trivial
  rw [h4]
  have h6 : Continuous fun p : C(Icc ε Y, ℝ) => expMode ε Y 1 * p :=
    continuous_const.mul continuous_id
  exact hVc.closure_subset (map_mem_closure h6 h5 h2)

/-- **Proposition D.1, `L²`.** The restrictions of `η(24tτ)`, `t = 1, 2, 3, …`, to `τ = iy` span a
dense subspace of `L²([ε, Y], y^{k-2} dy)`. -/
theorem eta_dense_L2 (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    ∃ E : ℕ+ → Lp ℝ 2 (EichlerKernel.measK k ε Y),
      (∀ t, E t =ᵐ[EichlerKernel.measK k ε Y] etaAxis t) ∧
        (Submodule.span ℝ (range E)).topologicalClosure = ⊤ := by
  have hμ := (EichlerKernel.intervalMeasure_measK k hε hY).finite
  -- the map `C([ε, Y]) → L²`
  let p : C(ℝ, Icc ε Y) := ⟨projIcc ε Y hY.le, continuous_projIcc⟩
  let T₀ : C(Icc ε Y, ℝ) →ₗ[ℝ] Lp ℝ 2 (EichlerKernel.measK k ε Y) :=
    { toFun := fun f => BoundedContinuousFunction.toLp 2 (EichlerKernel.measK k ε Y) ℝ
        ((BoundedContinuousFunction.mkOfCompact f).compContinuous p)
      map_add' := fun f g => map_add (BoundedContinuousFunction.toLp 2 _ ℝ)
        ((BoundedContinuousFunction.mkOfCompact f).compContinuous p)
        ((BoundedContinuousFunction.mkOfCompact g).compContinuous p)
      map_smul' := fun c f => map_smul (BoundedContinuousFunction.toLp 2 _ ℝ) c
        ((BoundedContinuousFunction.mkOfCompact f).compContinuous p) }
  have hT₀ : ∀ f, ‖T₀ f‖ ≤
      ‖BoundedContinuousFunction.toLp (E := ℝ) 2 (EichlerKernel.measK k ε Y) ℝ‖ * ‖f‖ := fun f => by
    refine ((BoundedContinuousFunction.toLp (E := ℝ) 2 (EichlerKernel.measK k ε Y) ℝ).le_opNorm
      ((BoundedContinuousFunction.mkOfCompact f).compContinuous p)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (BoundedContinuousFunction.norm_compContinuous_le _ _).trans
      (BoundedContinuousFunction.norm_mkOfCompact f).le
  let T : C(Icc ε Y, ℝ) →L[ℝ] Lp ℝ 2 (EichlerKernel.measK k ε Y) := T₀.mkContinuous _ hT₀
  have hT : ∀ f, T f =ᵐ[EichlerKernel.measK k ε Y] fun y => f (projIcc ε Y hY.le y) := fun f =>
    BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ) _
      ((BoundedContinuousFunction.mkOfCompact f).compContinuous p)
  have hae := EichlerKernel.ae_measK k hY
  refine ⟨fun t => T (etaMode hε Y t), fun t => ?_, ?_⟩
  · filter_upwards [hT (etaMode hε Y t), hae] with y h1 h2
    rw [h1, projIcc_of_mem hY.le h2]
    rfl
  · -- the range of `T` contains the bounded continuous functions, so it is dense
    have h1 : DenseRange T := by
      refine (BoundedContinuousFunction.toLp_denseRange ℝ (EichlerKernel.measK k ε Y) ℝ
        (p := 2) (by norm_num)).mono ?_
      rintro _ ⟨F, rfl⟩
      refine ⟨F.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩, ?_⟩
      refine Lp.ext ?_
      filter_upwards [hT (F.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩),
        F.coeFn_toLp (p := 2) (𝕜 := ℝ) (EichlerKernel.measK k ε Y), hae] with y h1 h2 h3
      rw [h1, h2, projIcc_of_mem hY.le h3]
      rfl
    have h2 : range (fun t => T (etaMode hε Y t)) = T '' range (etaMode hε Y) :=
      range_comp T (etaMode hε Y)
    have h3 : Dense ((Submodule.span ℝ (range (etaMode hε Y)) : Submodule ℝ _) :
        Set C(Icc ε Y, ℝ)) := Submodule.dense_iff_topologicalClosure_eq_top.2 (eta_dense hε Y)
    rw [← Submodule.dense_iff_topologicalClosure_eq_top, h2]
    have h4 := h1.dense_image T.continuous h3
    convert h4 using 1
    exact congrArg _ (Submodule.map_span T.toLinearMap _).symm

end ContextShadow
