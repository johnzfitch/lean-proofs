/-
"Every Context Casts a Shadow", Remark 4.14: the space of the modular forms of weight `k` has
finite dimension, for every real weight, every multiplier of modulus one and every subgroup of
finite index.

The paper cites the theorem of Riemann and Roch. The proof here is elementary. Let `C` bound the
forms `f|A`, for representatives `A` of the cosets, on the half-plane `3/4 ≤ Im τ`. Since every
point can be moved to the fundamental domain, `2^{|k|} C` bounds them on the strip `1/2 ≤ Im τ ≤
1`. If the Taylor coefficients of all `f|A` vanish up to a high order at finitely many points of
the line `Im τ = 3/4`, then `C/2` is a bound on this line, by Cauchy's estimate, and on the
half-plane, by the theorem of Phragmen and Lindelöf. So `f = 0`, and finitely many linear
conditions determine a form.
-/
import ContextShadow.HarmonicMaass
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Modular

namespace ContextShadow

open Set Complex Filter Topology Metric
open scoped MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f : ℂ → ℂ}

/-! ### The modular forms are a vector space -/

lemma IsModular.zero {w : ℝ} (h : ∀ γ ∈ Γ, ‖ν γ‖ = 1) : IsModular w ν Γ fun _ => 0 :=
  ⟨differentiableOn_const _, h, fun _ _ _ _ => by simp,
    fun _ => ⟨0, 0, fun _ _ => by simp [atCusp]⟩⟩

lemma IsModular.const_mul {w : ℝ} {u : ℂ → ℂ} (hu : IsModular w ν Γ u) (c : ℂ) :
    IsModular w ν Γ fun τ => c * u τ := by
  refine ⟨hu.holo.const_mul c, hu.norm_mult, fun γ hγ τ hτ => ?_, fun A => ?_⟩
  · simp only [hu.law γ hγ τ hτ]; ring
  · obtain ⟨C, Y, h1⟩ := hu.bdd A
    refine ⟨‖c‖ * C, Y, fun τ hτ => ?_⟩
    have h3 : atCusp w (fun τ => c * u τ) A τ = c * atCusp w u A τ := by simp only [atCusp]; ring
    rw [h3, norm_mul]
    exact mul_le_mul_of_nonneg_left (h1 τ hτ) (norm_nonneg c)

lemma IsModular.sum {w : ℝ} {n : ℕ} {b : Fin n → ℂ → ℂ} (h : ∀ γ ∈ Γ, ‖ν γ‖ = 1)
    (hb : ∀ i, IsModular w ν Γ (b i)) (c : Fin n → ℂ) :
    IsModular w ν Γ fun τ => ∑ i, c i * b i τ := by
  classical
  have key : ∀ s : Finset (Fin n), IsModular w ν Γ fun τ => ∑ i ∈ s, c i * b i τ := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using IsModular.zero h
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using ((hb i).const_mul (c i)).add ih
  exact key _

/-! ### Estimates for one function -/

/-- A bounded holomorphic function on `3/4 ≤ Im τ` is bounded by its bound on the line
`Im τ = 3/4`. -/
lemma bound_of_line {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet) {C C' : ℝ}
    (hb : ∀ τ : ℂ, 3 / 4 ≤ τ.im → ‖F τ‖ ≤ C) (h0 : ∀ x : ℝ, ‖F (x + (3 / 4 : ℝ) * I)‖ ≤ C') {τ : ℂ}
    (hτ : 3 / 4 ≤ τ.im) : ‖F τ‖ ≤ C' := by
  set L : ℂ → ℂ := fun z => I * z + (3 / 4 : ℝ) * I with hL
  have him : ∀ z, (L z).im = z.re + 3 / 4 := fun z => by simp [hL]
  have h1 : ∀ z : ℂ, 0 ≤ z.re → ‖F (L z)‖ ≤ C := fun z hz => hb _ (by rw [him]; linarith)
  have hd : DifferentiableOn ℂ (fun z => F (L z)) {z | -(1 / 4 : ℝ) < z.re} := by
    refine hF.comp (by fun_prop) fun z hz => ?_
    have hz : -(1 / 4 : ℝ) < z.re := hz
    change 0 < (L z).im
    rw [him]; linarith
  have h2 : DiffContOnCl ℂ (fun z => F (L z)) {z | 0 < z.re} := by
    refine DifferentiableOn.diffContOnCl (hd.mono fun z hz => ?_)
    rw [closure_setOfPred_lt_re] at hz
    have hz : 0 ≤ z.re := hz
    change -(1 / 4 : ℝ) < z.re
    linarith
  have h3 := PhragmenLindelof.right_half_plane_of_bounded_on_real (C := C') (z := -I * τ - 3 / 4) h2
    ⟨0, by norm_num, 0, Asymptotics.IsBigO.of_bound C (by
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      have hz : 0 < z.re := hz
      simpa using h1 z hz.le)⟩
    (isBoundedUnder_of_eventually_le (a := C) (by
      filter_upwards [eventually_ge_atTop 0] with x hx using h1 x (by simpa using hx)))
    (fun x => by
      have := h0 (-x)
      convert this using 3
      simp only [hL]
      push_cast
      linear_combination (x : ℂ) * I_mul_I) (by simp; linarith)
  have h4 : L (-I * τ - 3 / 4) = τ := by
    simp only [hL]
    push_cast
    linear_combination (-τ) * I_mul_I
  simpa only [h4] using h3

/-- If the first `m` Taylor coefficients at `c` vanish, the function is small near `c`. -/
lemma bound_of_order {F : ℂ → ℂ} {c : ℂ} {C : ℝ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hc : c.im = 3 / 4)
    (hb : ∀ τ : ℂ, 1 / 2 ≤ τ.im → τ.im ≤ 1 → ‖F τ‖ ≤ C) {m : ℕ}
    (h0 : ∀ n < m, iteratedDeriv n F c = 0) {z : ℂ} (hz : ‖z - c‖ ≤ 1 / 8) :
    ‖F z‖ ≤ C * 2 * (1 / 2) ^ m := by
  have him : ∀ w ∈ closedBall c (1 / 4), 1 / 2 ≤ w.im ∧ w.im ≤ 1 := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have := (abs_im_le_norm (w - c)).trans hw
    rw [sub_im, hc, abs_le] at this
    constructor <;> linarith [this.1, this.2]
  have h1 : DifferentiableOn ℂ F (closedBall c (1 / 4)) := hF.mono fun w hw => by
    have := (him w hw).1
    change 0 < w.im
    linarith
  have hd : DiffContOnCl ℂ F (ball c (1 / 4)) :=
    DifferentiableOn.diffContOnCl (h1.mono closure_ball_subset_closedBall)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb c (by linarith) (by linarith))
  -- Cauchy's estimate for the terms of the Taylor series
  have h2 : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n F c‖ ≤
      C * (1 / 2) ^ n := fun n => by
    have h3 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hd
      fun w hw => (him w (sphere_subset_closedBall hw)).elim (hb w)
    have h4 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [norm_smul, norm_smul, norm_inv, norm_pow, norm_natCast]
    calc (n.factorial : ℝ)⁻¹ * (‖z - c‖ ^ n * ‖iteratedDeriv n F c‖)
        ≤ (n.factorial : ℝ)⁻¹ * ((1 / 8) ^ n * (n.factorial * C / (1 / 4) ^ n)) := by gcongr
      _ = C * (1 / 2) ^ n := by
          have h5 : (1 / 8 : ℝ) ^ n = (1 / 2) ^ n * (1 / 4) ^ n := by
            rw [← mul_pow]; norm_num
          rw [h5]
          field_simp
  have h3 := hasSum_taylorSeries_on_ball (hd.differentiableOn) (z := z) (by
    rw [mem_ball, dist_eq_norm]; linarith)
  have h4 : ∀ n < m, (n.factorial : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n F c = 0 := fun n hn => by
    rw [h0 n hn]; simp
  rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun n hn => h4 n (Finset.mem_range.1 hn),
    sub_zero] at h3
  have h5 : HasSum (fun n : ℕ => C * (1 / 2 : ℝ) ^ (n + m)) (C * 2 * (1 / 2) ^ m) := by
    have := (hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ m)).mul_left C
    simpa only [← pow_add, mul_assoc] using this
  exact h3.norm_le_of_bounded h5 fun n => h2 (n + m)

/-! ### The forms at all cusps -/

lemma norm_atCusp (A : SL(2, ℤ)) (τ : ℂ) :
    ‖atCusp k f A τ‖ = ‖den A τ‖ ^ (-k) * ‖f (act A τ)‖ := by
  rw [atCusp, norm_mul, ← ofReal_neg, norm_cpow_real]

lemma norm_atCusp_mul (A B : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖atCusp k f (A * B) τ‖ = ‖den B τ‖ ^ (-k) * ‖atCusp k f A (act B τ)‖ := by
  rw [norm_atCusp, norm_atCusp, den_mul A B hτ, act_mul A B hτ, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  ring

lemma IsModular.norm_atCusp_left (hf : IsModular k ν Γ f) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (A : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖atCusp k f (γ * A) τ‖ = ‖atCusp k f A τ‖ := by
  have h1 := act_im_pos A hτ
  have h2 : 0 < ‖den γ (act A τ)‖ := norm_pos_iff.2 (den_ne_zero γ h1.ne')
  rw [norm_atCusp_mul γ A hτ, norm_atCusp, norm_atCusp, hf.law γ hγ _ h1, norm_mul, norm_mul,
    hf.norm_mult γ hγ, norm_cpow_real, one_mul, ← mul_assoc (‖den γ (act A τ)‖ ^ (-k)),
    ← Real.rpow_add h2, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The quotients `γ⁻¹A⁻¹` represent all cosets `Γ B`. -/
lemma exists_rep (Γ : Subgroup SL(2, ℤ)) (B : SL(2, ℤ)) :
    ∃ q : SL(2, ℤ) ⧸ Γ, ∃ γ ∈ Γ, B = γ * q.out⁻¹ := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Γ B⁻¹
  refine ⟨(B⁻¹ : SL(2, ℤ)), h, h.2, ?_⟩
  rw [hh]; group

/-- A bound on `3/4 ≤ Im τ` for all cosets gives a bound on `1/2 ≤ Im τ ≤ 1`. -/
lemma IsModular.bound_strip (hf : IsModular k ν Γ f) {C : ℝ}
    (hC : ∀ q : SL(2, ℤ) ⧸ Γ, ∀ τ : ℂ, 3 / 4 ≤ τ.im → ‖atCusp k f q.out⁻¹ τ‖ ≤ C) (A : SL(2, ℤ))
    {τ : ℂ} (h1 : 1 / 2 ≤ τ.im) (h2 : τ.im ≤ 1) : ‖atCusp k f A τ‖ ≤ 2 ^ |k| * C := by
  have hτ : 0 < τ.im := by linarith
  obtain ⟨B, hB⟩ := ModularGroup.exists_smul_mem_fd ⟨τ, hτ⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hB
  have h4 : (B • (⟨τ, hτ⟩ : UpperHalfPlane)).im = (act B τ).im := by
    rw [← UpperHalfPlane.coe_im, ← act_coe]
  rw [h4] at h3
  have h5 := act_im_pos B hτ
  have h6 : 3 / 4 ≤ (act B τ).im := by nlinarith
  obtain ⟨q, γ, hγ, hq⟩ := exists_rep Γ (A * B⁻¹)
  have h7 : A = A * B⁻¹ * B := by group
  rw [h7, norm_atCusp_mul _ B hτ, hq, hf.norm_atCusp_left hγ _ h5]
  -- the factor `den B τ` is between `1/2` and `2`
  set d := ‖den B τ‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (den_ne_zero B hτ.ne')
  have h8 : 1 / 2 ≤ d := by
    by_cases hc : B 1 0 = 0
    · have h9 : (B 1 1 : ℤ) ≠ 0 := fun h => by
        have := det_eq B
        rw [hc, h] at this
        simp at this
      have h10 : (1 : ℝ) ≤ |(B 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs h9
      have h11 : d = |(B 1 1 : ℝ)| := by
        rw [hd, den, hc]
        simp
      linarith
    · have h10 : (1 : ℝ) ≤ |(B 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      have h11 := abs_im_le_norm (den B τ)
      rw [den_im, abs_mul, abs_of_pos hτ] at h11
      nlinarith
  have h9 : d ≤ 2 := by
    rw [act_im, normSq_eq_norm_sq, ← hd, le_div_iff₀ (by positivity)] at h6
    nlinarith
  have h10 : d ^ (-k) ≤ 2 ^ |k| := by
    rcases le_total 0 k with hk | hk
    · rw [abs_of_nonneg hk, Real.rpow_neg hd0.le, ← Real.inv_rpow hd0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hk
      rw [inv_le_comm₀ hd0 two_pos]
      linarith
    · rw [abs_of_nonpos hk]
      exact Real.rpow_le_rpow hd0.le h9 (by linarith)
  exact mul_le_mul h10 (hC q _ h6) (norm_nonneg _) (by positivity)

/-- At every cusp a translation, the same for all forms, leaves the absolute value invariant. -/
lemma exists_width (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (A : SL(2, ℤ)) : ∃ M : ℕ, 0 < M ∧ ∀ f : ℂ → ℂ, IsModular k ν Γ f → ∀ n : ℤ, ∀ τ : ℂ,
      0 < τ.im → ‖atCusp k f A (τ + n * M)‖ = ‖atCusp k f A τ‖ := by
  obtain ⟨M, hM, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Γ)) (A * ModularGroup.T * A⁻¹)
  have h1 : A * ModularGroup.T ^ M = (A * ModularGroup.T * A⁻¹) ^ M * A := by
    rw [conj_pow]; group
  obtain ⟨h2, h3⟩ := T_pow_apply M
  refine ⟨M, hM, fun f hf => ?_⟩
  have h4 : ∀ τ : ℂ, 0 < τ.im → ‖atCusp k f A (τ + M)‖ = ‖atCusp k f A τ‖ := fun τ hτ => by
    have h5 := norm_atCusp_mul (k := k) (f := f) A (ModularGroup.T ^ M) hτ
    rw [h1, hf.norm_atCusp_left hmem A hτ, h2, h3] at h5
    simpa using h5.symm
  have h5 : ∀ n : ℕ, ∀ τ : ℂ, 0 < τ.im → ‖atCusp k f A (τ + n * M)‖ = ‖atCusp k f A τ‖ := by
    intro n
    induction n with
    | zero => intro τ _; simp
    | succ n ih =>
      intro τ hτ
      have h6 : τ + ((n + 1 : ℕ) : ℂ) * M = (τ + n * M) + M := by push_cast; ring
      rw [h6, h4 _ (by simpa using hτ), ih τ hτ]
  intro n τ hτ
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast h5 m τ hτ
  · have h6 := h5 m (τ + ((-(m : ℤ) : ℤ) : ℂ) * M) (by simpa using hτ)
    rw [← h6]
    congr 2
    push_cast; ring

/-- **The vanishing criterion.** There are finitely many linear conditions on the functions on the
upper half-plane, the vanishing of the first `m` derivatives of `f|A` at the points `j/8 + 3i/4` for
`j ≤ J` and all cosets, such that a modular form that satisfies them is zero. -/
lemma exists_order (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ m J : ℕ, ∀ f : ℂ → ℂ, IsModular k ν Γ f →
      (∀ (q : SL(2, ℤ) ⧸ Γ), ∀ j ≤ J, ∀ n < m,
        iteratedDeriv n (atCusp k f q.out⁻¹) ((j / 8 : ℝ) + (3 / 4 : ℝ) * I) = 0) →
      ∀ τ : ℂ, 0 < τ.im → f τ = 0 := by
  classical
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  choose M hM hper using fun q : SL(2, ℤ) ⧸ Γ => exists_width k ν Γ q.out⁻¹
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < 1 / (4 * 2 ^ |k|) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  refine ⟨m, 8 * ∑ q, M q, fun f hf h0 => ?_⟩
  -- the bound on the half-plane can be halved
  have half : ∀ C : ℝ, (∀ q : SL(2, ℤ) ⧸ Γ, ∀ τ : ℂ, 3 / 4 ≤ τ.im → ‖atCusp k f q.out⁻¹ τ‖ ≤ C) →
      ∀ q : SL(2, ℤ) ⧸ Γ, ∀ τ : ℂ, 3 / 4 ≤ τ.im → ‖atCusp k f q.out⁻¹ τ‖ ≤ C * (1 / 2) := by
    intro C hC q τ hτ
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC q _ hτ)
    refine bound_of_line (hf.differentiableOn_atCusp _) (hC q) (fun x => ?_) hτ
    have hM' : (0 : ℝ) < M q := by exact_mod_cast hM q
    set r : ℝ := x + (-⌊x / M q⌋ : ℤ) * M q with hr
    have hr0 : 0 ≤ r := by
      have := Int.floor_le (x / M q)
      rw [le_div_iff₀ hM'] at this
      rw [hr]; push_cast; linarith
    have hr1 : r ≤ M q := by
      have := Int.lt_floor_add_one (x / M q)
      rw [div_lt_iff₀ hM'] at this
      rw [hr]; push_cast; linarith
    have h1 := hper q f hf (-⌊x / M q⌋) (x + (3 / 4 : ℝ) * I) (by simp)
    have h2 : (x : ℂ) + (3 / 4 : ℝ) * I + ((-⌊x / M q⌋ : ℤ) : ℂ) * (M q : ℂ) =
        (r : ℂ) + (3 / 4 : ℝ) * I := by rw [hr]; push_cast; ring
    rw [← h1, h2]
    have h3 := Nat.floor_le (show 0 ≤ 8 * r by positivity)
    have h4 := Nat.lt_floor_add_one (8 * r)
    set j := ⌊8 * r⌋₊
    have hj : j ≤ 8 * ∑ q, M q := by
      have h5 : (M q : ℝ) ≤ ∑ q, (M q : ℝ) :=
        Finset.single_le_sum (f := fun q => (M q : ℝ)) (fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ q)
      have h6 : (j : ℝ) ≤ ((8 * ∑ q, M q : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h6
    refine (bound_of_order (hf.differentiableOn_atCusp _) (c := (j / 8 : ℝ) + (3 / 4 : ℝ) * I)
      (by simp) (fun τ h1 h2 => hf.bound_strip hC _ h1 h2) (h0 q j hj) ?_).trans ?_
    · have h5 : (r : ℂ) + (3 / 4 : ℝ) * I - ((j / 8 : ℝ) + (3 / 4 : ℝ) * I) =
          ((r - j / 8 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h5, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [lt_div_iff₀ (by positivity)] at hm
      have : 2 ^ |k| * C * 2 * (1 / 2) ^ m = C * (1 / 2) * ((1 / 2) ^ m * (4 * 2 ^ |k|)) := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hm.le
  -- so every form is zero on the half-plane
  have start : ∀ q : SL(2, ℤ) ⧸ Γ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, 3 / 4 ≤ τ.im →
      ‖atCusp k f q.out⁻¹ τ‖ ≤ C := fun q => by
    obtain ⟨L, hL, u, hu, h1⟩ := atCusp_add hf.norm_mult hf.law q.out⁻¹
    obtain ⟨C, Y, h2⟩ := hf.bdd q.out⁻¹
    exact bounded_of_quasiperiodic (hf.differentiableOn_atCusp _).continuousOn hL hu h1
      (by norm_num) h2
  choose C hC0 hC using start
  have h1 : ∀ i : ℕ, ∀ q : SL(2, ℤ) ⧸ Γ, ∀ τ : ℂ, 3 / 4 ≤ τ.im →
      ‖atCusp k f q.out⁻¹ τ‖ ≤ (∑ q, C q) * (1 / 2) ^ i := fun i => by
    induction i with
    | zero =>
      intro q τ hτ
      rw [pow_zero, mul_one]
      exact (hC q τ hτ).trans (Finset.single_le_sum (fun q _ => hC0 q) (Finset.mem_univ q))
    | succ i ih =>
      intro q τ hτ
      rw [pow_succ, ← mul_assoc]
      exact half _ ih q τ hτ
  have h2 : ∀ q : SL(2, ℤ) ⧸ Γ, ∀ τ : ℂ, 3 / 4 ≤ τ.im → ‖atCusp k f q.out⁻¹ τ‖ ≤ 0 :=
    fun q τ hτ => by
      have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (∑ q, C q)
      rw [mul_zero] at h3
      exact ge_of_tendsto' h3 fun i => h1 i q τ hτ
  intro τ hτ
  obtain ⟨B, hB⟩ := ModularGroup.exists_smul_mem_fd ⟨τ, hτ⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hB
  have h4 : (B • (⟨τ, hτ⟩ : UpperHalfPlane)).im = (act B τ).im := by
    rw [← UpperHalfPlane.coe_im, ← act_coe]
  rw [h4] at h3
  have h5 := act_im_pos B hτ
  obtain ⟨q, γ, hγ, hq⟩ := exists_rep Γ B⁻¹
  have h6 := norm_atCusp_mul (k := k) (f := f) B⁻¹ B hτ
  rw [inv_mul_cancel, atCusp_one, hq, hf.norm_atCusp_left hγ _ h5,
    le_antisymm (h2 q _ (by nlinarith)) (norm_nonneg _), mul_zero] at h6
  exact norm_eq_zero.1 h6

/-! ### The theorem -/

/-- **Remark 4.14, the space of modular forms has finite dimension.** For every real weight `k`,
every multiplier of modulus one and every subgroup `Γ` of finite index there are finitely many
modular forms such that every modular form is a linear combination of them on the upper
half-plane. -/
theorem modular_finite (k : ℝ) {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) : ∃ (n : ℕ) (b : Fin n → ℂ → ℂ), (∀ i, IsModular k ν Γ (b i)) ∧
      ∀ v, IsModular k ν Γ v → ∃ c : Fin n → ℂ, ∀ τ : ℂ, 0 < τ.im → v τ = ∑ i, c i * b i τ := by
  classical
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  obtain ⟨m, J, h0⟩ := exists_order k ν Γ
  -- the modular forms, extended by zero
  let V : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {f | IsModular k ν Γ f ∧ ∀ τ : ℂ, ¬ 0 < τ.im → f τ = 0}
      add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, fun τ hτ => by
        simp [hf.2 τ hτ, hg.2 τ hτ]⟩
      zero_mem' := ⟨IsModular.zero hν, fun _ _ => rfl⟩
      smul_mem' := fun c f hf => ⟨hf.1.const_mul c, fun τ hτ => by simp [hf.2 τ hτ]⟩ }
  have hsm : ∀ f ∈ V, ∀ (q : SL(2, ℤ) ⧸ Γ) (j n : ℕ),
      ContDiffAt ℂ n (atCusp k f q.out⁻¹) ((j / 8 : ℝ) + (3 / 4 : ℝ) * I) := fun f hf q j n =>
    ((hf.1.differentiableOn_atCusp q.out⁻¹).contDiffOn isOpen_upperHalfPlaneSet).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds (by
        change 0 < ((j / 8 : ℝ) + (3 / 4 : ℝ) * I : ℂ).im
        simp))
  let Λ : V →ₗ[ℂ] (SL(2, ℤ) ⧸ Γ) × Fin (J + 1) × Fin m → ℂ :=
    { toFun := fun f i => iteratedDeriv i.2.2 (atCusp k f.1 i.1.out⁻¹)
        ((i.2.1 / 8 : ℝ) + (3 / 4 : ℝ) * I)
      map_add' := fun f g => funext fun i => by
        have h1 : atCusp k (f + g).1 i.1.out⁻¹ =
            atCusp k f.1 i.1.out⁻¹ + atCusp k g.1 i.1.out⁻¹ := by
          funext τ; simp [atCusp, mul_add]
        rw [h1]
        exact iteratedDeriv_add (hsm _ f.2 _ _ _) (hsm _ g.2 _ _ _)
      map_smul' := fun c f => funext fun i => by
        have h1 : atCusp k (c • f).1 i.1.out⁻¹ = c • atCusp k f.1 i.1.out⁻¹ := by
          funext τ; simp [atCusp]; ring
        rw [h1]
        exact iteratedDeriv_const_smul (hsm _ f.2 _ _ _) c }
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine Subtype.ext (funext fun τ => ?_)
    by_cases hτ : 0 < τ.im
    · exact h0 f.1 f.2.1 (fun q j hj n hn =>
        congrFun hf (q, ⟨j, by omega⟩, ⟨n, hn⟩)) τ hτ
    · exact f.2.2 τ hτ
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective Λ hinj
  let b := Module.finBasis ℂ V
  refine ⟨_, fun i => (b i).1, fun i => (b i).2.1, fun v hv => ?_⟩
  -- a form is replaced by the function that vanishes outside the upper half-plane
  let u : ℂ → ℂ := fun τ => if 0 < τ.im then v τ else 0
  have hu : ∀ τ : ℂ, 0 < τ.im → u τ = v τ := fun τ hτ => ite_eq_left hτ
  have huV : u ∈ V := by
    refine ⟨⟨hv.holo.congr fun τ hτ => hu τ hτ, hν, fun γ hγ τ hτ => ?_, fun A => ?_⟩, fun τ hτ =>
      ite_eq_right hτ⟩
    · rw [hu _ (act_im_pos γ hτ), hu τ hτ, hv.law γ hγ τ hτ]
    · obtain ⟨C, Y, h1⟩ := hv.bdd A
      refine ⟨C, max Y 1, fun τ hτ => ?_⟩
      have h2 : 0 < τ.im := zero_lt_one.trans_le ((le_max_right _ _).trans hτ)
      rw [atCusp, hu _ (act_im_pos A h2)]
      exact h1 τ ((le_max_left _ _).trans hτ)
  refine ⟨fun i => b.repr ⟨u, huV⟩ i, fun τ hτ => ?_⟩
  have h1 := congrArg (fun f : V => f.1 τ) (b.sum_repr ⟨u, huV⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply] at h1
  rw [← hu τ hτ, ← h1]
  rfl

end ContextShadow
