/-
"Softmax Beyond the Simplex", Section 7: the Gibbs Monge-Ampère equation (Corollary 7.13) and the
direct-sum factorization of its source (Proposition 7.14).

The equation is proved directly at every point of `J₀`, since the formula for the Jacobian holds at
every spectrum; the density argument of the paper is not needed. The maximizers of the source
are found with the inequality `t ≤ exp (t - 1)`, applied to the ratios of the factors to their
values at the maximizer, in place of concavity.
-/
import GibbsChart.DirectSum
import GibbsChart.Frameless
import GibbsChart.Jacobian

namespace GibbsChart

open scoped InnerProductSpace Topology
open Finset Module Filter

/-! ### Two inequalities -/

/-- If `∑ n_k (t_k - 1) ≤ 0` then `∏ t_k^{n_k} ≤ 1`, with equality only if `t_k = 1` whenever
`n_k ≠ 0`. -/
lemma prod_pow_le_one {κ : Type*} (s : Finset κ) {t : κ → ℝ} (n : κ → ℕ) (ht : ∀ k ∈ s, 0 < t k)
    (h : ∑ k ∈ s, (n k : ℝ) * (t k - 1) ≤ 0) :
    ∏ k ∈ s, t k ^ n k ≤ 1 ∧ (∏ k ∈ s, t k ^ n k = 1 → ∀ k ∈ s, n k ≠ 0 → t k = 1) := by
  have h1 : ∀ k ∈ s, t k ^ n k ≤ Real.exp (t k - 1) ^ n k := fun k hk =>
    pow_le_pow_left₀ (ht k hk).le (by linarith [Real.add_one_le_exp (t k - 1)]) _
  have h2 : ∏ k ∈ s, Real.exp (t k - 1) ^ n k ≤ 1 := by
    simp only [← Real.exp_nat_mul, ← Real.exp_sum]
    exact Real.exp_le_one_iff.2 h
  have h3 := Finset.prod_le_prod₀ (fun k hk => (pow_pos (ht k hk) (n k)).le) h1
  refine ⟨h3.trans h2, fun h0 k hk hn => ?_⟩
  by_contra hne
  have h4 : t k ^ n k < Real.exp (t k - 1) ^ n k :=
    pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (sub_ne_zero.2 hne)]) (ht k hk).le hn
  have h5 := prod_lt_prod₀ (fun k hk => pow_pos (ht k hk) (n k)) h1 ⟨k, hk, h4⟩
  linarith

/-- `∑_{i<j} (w_i + w_j) = (r - 1) ∑ w_i`. -/
lemma sum_pair_add {ι : Type*} [Fintype ι] [LinearOrder ι] (w : ι → ℝ) :
    ∑ p : Pair ι, (w p.1.1 + w p.1.2) = (Fintype.card ι - 1) * ∑ i, w i := by
  rw [← sum_ne_eq_sum_pair fun i _ => w i, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const, filter_ne' univ i, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one]

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The source `Src_J(w) = ∏_{i<j} Lm(w_i, w_j)^{d_ij}`, relative to a frame. -/
noncomputable def source (F : Frame J ι) (w : ι → ℝ) : ℝ :=
  ∏ p : Pair ι, Lm (w p.1.1) (w p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2)

omit [FiniteDimensional ℝ J] in
lemma source_pos (F : Frame J ι) {w : ι → ℝ} (hw : ∀ i, 0 < w i) : 0 < source F w :=
  prod_pos fun _ _ => pow_pos (Lm_pos (hw _) (hw _)) _

variable [TraceForm J]

lemma Frame.sum_finrank (F : Frame J ι) :
    ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) = finrank ℝ J - rank J := by
  rw [F.finrank_eq, card_eq_rank F, Nat.add_sub_cancel_left]

/-- Corollary 7.13, the bound `Src_J(w) ≤ 2^{-(n - r)}`. -/
theorem source_le (F : Frame J ι) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) :
    source F w ≤ (1 / 2) ^ (finrank ℝ J - rank J) := by
  rw [← F.sum_finrank, ← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun p _ => (pow_pos (Lm_pos (hw _) (hw _)) _).le) fun p _ =>
    pow_le_pow_left₀ (Lm_pos (hw _) (hw _)).le ?_ _
  have h2 : w p.1.1 + w p.1.2 ≤ 1 := by
    rw [← h1, ← sum_pair p.ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hw i).le
  linarith [(Lm_le_mean (hw p.1.1) (hw p.1.2)).1]

/-- Corollary 7.13, the value `r^{-(n - r)}` at the barycenter. -/
theorem source_barycenter (F : Frame J ι) :
    (source F fun _ => 1 / (rank J : ℝ)) = (1 / rank J) ^ (finrank ℝ J - rank J) := by
  rw [← F.sum_finrank, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun p _ => by rw [Lm_self]

/-- For blocks of a common dimension the barycenter maximizes the source, and it is the only
maximizer if the dimension is positive. -/
lemma source_le_barycenter (F : Frame J ι) {d : ℕ}
    (hd : ∀ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) = d) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) :
    source F w ≤ (1 / rank J) ^ (finrank ℝ J - rank J) ∧
      (source F w = (1 / rank J) ^ (finrank ℝ J - rank J) → d ≠ 0 → ∀ i, w i = 1 / rank J) := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  have hr : (0 : ℝ) < rank J := by
    rw [← card_eq_rank F]; exact_mod_cast Fintype.card_pos
  have h2 : source F w = (1 / rank J) ^ (finrank ℝ J - rank J) *
      ∏ p : Pair ι, (rank J * Lm (w p.1.1) (w p.1.2)) ^ finrank ℝ (F.blk p.1.1 p.1.2) := by
    rw [← F.sum_finrank, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [← mul_pow, ← mul_assoc, one_div, inv_mul_cancel₀ hr.ne', one_mul]
  have hpos : ∀ p ∈ (univ : Finset (Pair ι)), 0 < rank J * Lm (w p.1.1) (w p.1.2) := fun p _ =>
    mul_pos hr (Lm_pos (hw _) (hw _))
  have hmean : ∑ p : Pair ι, (rank J * ((w p.1.1 + w p.1.2) / 2) - 1) = 0 := by
    have h3 : ∀ p : Pair ι, rank J * ((w p.1.1 + w p.1.2) / 2) - 1 =
        rank J / 2 * (w p.1.1 + w p.1.2) - 1 := fun p => by ring
    simp only [h3, sum_sub_distrib, ← mul_sum, sum_pair_add, h1, sum_const, card_univ, card_pair,
      nsmul_eq_mul, mul_one]
    rw [card_eq_rank F, Nat.cast_choose_two]; ring
  have hle : ∀ p : Pair ι, rank J * Lm (w p.1.1) (w p.1.2) - 1 ≤
      rank J * ((w p.1.1 + w p.1.2) / 2) - 1 := fun p =>
    sub_le_sub_right (mul_le_mul_of_nonneg_left (Lm_le_mean (hw _) (hw _)).1 hr.le) _
  have hsum : ∑ p : Pair ι, (finrank ℝ (F.blk p.1.1 p.1.2) : ℝ) *
      (rank J * Lm (w p.1.1) (w p.1.2) - 1) ≤ 0 := by
    simp only [hd, ← mul_sum]
    refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    rw [← hmean]; exact sum_le_sum fun p _ => hle p
  obtain ⟨h3, h4⟩ :=
    prod_pow_le_one univ (fun p : Pair ι => finrank ℝ (F.blk p.1.1 p.1.2)) hpos hsum
  have hc : (0 : ℝ) < (1 / rank J) ^ (finrank ℝ J - rank J) := by positivity
  rw [h2]
  refine ⟨mul_le_of_le_one_right hc.le h3, fun h5 hd0 => ?_⟩
  have h6 := h4 (by
    have : (1 / (rank J : ℝ)) ^ (finrank ℝ J - rank J) * (∏ p : Pair ι,
      (rank J * Lm (w p.1.1) (w p.1.2)) ^ finrank ℝ (F.blk p.1.1 p.1.2) - 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hc.ne'])
  have h7 : ∀ p : Pair ι, w p.1.1 = w p.1.2 := fun p => by
    have h8 : ∀ p ∈ (univ : Finset (Pair ι)), rank J * Lm (w p.1.1) (w p.1.2) - 1 =
        rank J * ((w p.1.1 + w p.1.2) / 2) - 1 := by
      refine (sum_eq_sum_iff_of_le fun p _ => hle p).1 ?_
      rw [hmean]
      exact sum_eq_zero fun p hp => by rw [h6 p hp (by rw [hd]; exact hd0), sub_self]
    have h9 := h8 p (mem_univ p)
    exact (Lm_le_mean (hw _) (hw _)).2.1 (mul_left_cancel₀ hr.ne' (by linarith))
  have h8 : ∀ i j, w i = w j := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · exact h7 ⟨(i, j), h⟩
    · rfl
    · exact (h7 ⟨(j, i), h⟩).symm
  intro i
  rw [sum_congr rfl fun j _ => h8 j i, sum_const, card_univ, card_eq_rank F, nsmul_eq_mul] at h1
  rw [eq_div_iff hr.ne', mul_comm]; exact h1

/-- Corollary 7.13: for a simple carrier the barycenter is the unique maximizer of the source. -/
theorem source_simple (h : IsSimple J) (F : Frame J ι) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) :
    source F w ≤ (1 / rank J) ^ (finrank ℝ J - rank J) ∧
      (source F w = (1 / rank J) ^ (finrank ℝ J - rank J) ↔ ∀ i, w i = 1 / rank J) := by
  by_cases hp : Nonempty (Pair ι)
  · obtain ⟨q⟩ := hp
    have h2 := source_le_barycenter F (d := finrank ℝ (F.blk q.1.1 q.1.2))
      (fun p => (h.finrank_blk F p.ne q.ne).1) hw h1
    refine ⟨h2.1, fun h3 => h2.2 h3 (h.finrank_blk F q.ne q.ne).2.ne', fun h3 => ?_⟩
    rw [← source_barycenter F]; congr 1; exact funext h3
  · rw [not_nonempty_iff] at hp
    have h2 := source_le_barycenter F (d := 0) (fun p => hp.elim p) hw h1
    have hall : ∀ i, w i = 1 / rank J := fun i => by
      have h3 : ∀ j, j = i := fun j => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        exacts [hp.elim ⟨(j, i), h⟩, hp.elim ⟨(i, j), h⟩]
      have h4 : Fintype.card ι = 1 := Fintype.card_eq_one_iff.2 ⟨i, h3⟩
      rw [Fintype.sum_eq_single i fun j hj => absurd (h3 j) hj] at h1
      rw [h1, ← card_eq_rank F, h4]; simp
    refine ⟨h2.1, fun _ => hall, fun _ => ?_⟩
    rw [← source_barycenter F]; congr 1; exact funext hall

variable [Nontrivial J]

/-- Corollary 7.13: the source is identically one exactly for `J ≅ ℝ^r`. The variable `a` runs over
the eigenvalues of the elements that are diagonal in a given frame. -/
theorem source_eq_one_iff (F : Frame J ι) :
    (∀ a : ι → ℝ, source F (weights a) = 1) ↔ IsSimplicial J := by
  have hne := F.nonempty
  have h2 : finrank ℝ J = rank J ↔ IsSimplicial J := (frameless_iff (J := J)).out 2 6
  rw [← h2]
  constructor
  · intro h
    have h3 := source_le F (weights_pos fun _ => 0) (sum_weights _)
    rw [h] at h3
    have h4 := (finrank_J0 J).2.2
    by_contra hne'
    have h5 : finrank ℝ J - rank J ≠ 0 := by omega
    have h6 : (1 / 2 : ℝ) ^ (finrank ℝ J - rank J) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) h5
    linarith
  · intro h a
    have h3 := F.sum_finrank
    rw [h, Nat.sub_self, sum_eq_zero_iff] at h3
    exact prod_eq_one fun p hp => by rw [h3 p hp, pow_zero]

/-! ### The equation -/

variable (J) in
omit [LinearOrder ι] [TraceForm J] [Nontrivial J] in
/-- The rescaled potential `φ_J = r Ψ_J - n log r` on `J₀`. -/
noncomputable def potential (x : J0 J) : ℝ :=
  rank J * logPart J (x : J) - finrank ℝ J * Real.log (rank J)

lemma hasFDerivAt_potential (x : J0 J) :
    HasFDerivAt (potential J)
      ((rank J : ℝ) • (innerSL ℝ (gibbs (x : J))).comp (J0 J).subtypeL) x :=
  (((hasFDerivAt_logPart (x : J)).comp x (J0 J).subtypeL.hasFDerivAt).const_mul
    (rank J : ℝ)).sub_const _

lemma hessian_potential (x v w : J0 J) :
    fderiv ℝ (fderiv ℝ (potential J)) x w v =
      rank J * fderiv ℝ (fderiv ℝ (logPart J)) (x : J) (w : J) (v : J) := by
  have h1 : fderiv ℝ (potential J) =
      fun x : J0 J => (rank J : ℝ) • (innerSL ℝ (gibbs (x : J))).comp (J0 J).subtypeL :=
    funext fun x => (hasFDerivAt_potential x).fderiv
  let T : J →L[ℝ] (J0 J →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (J0 J) J ℝ).flip (J0 J).subtypeL).comp
      (innerSL ℝ : J →L[ℝ] J →L[ℝ] ℝ)
  have h2 : HasFDerivAt (fun x : J0 J => T (gibbs (x : J)))
      (T.comp ((fderiv ℝ gibbs (x : J)).comp (J0 J).subtypeL)) x :=
    T.hasFDerivAt.comp x ((hasFDerivAt_gibbs (x : J)).comp x (J0 J).subtypeL.hasFDerivAt)
  have h3 := h2.const_smul (rank J : ℝ)
  have h4 : (fun x : J0 J => (rank J : ℝ) • (innerSL ℝ (gibbs (x : J))).comp (J0 J).subtypeL) =
      (rank J : ℝ) • fun x : J0 J => T (gibbs (x : J)) := rfl
  rw [h1, h4, h3.fderiv, ← gibbsForm_eq_hessian, gibbsForm, real_inner_comm]; rfl

/-- Corollary 7.13, the Gibbs Monge-Ampère equation: at every `x = ∑ λ_i c_i` in `J₀`,
`det_{J₀} ∇²φ_J(x) = e^{-φ_J(x)} Src_J(w)`. The determinant is taken in an orthonormal basis of `J₀`
for the trace inner product. -/
theorem monge_ampere {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ (J0 J))
    (F : Frame J ι) {a : ι → ℝ} {x : J0 J} (hx : (x : J) = F.diag a) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (potential J)) x (b j) (b i)) =
      Real.exp (-potential J x) * source F (weights a) := by
  have hne := F.nonempty
  have hr : (0 : ℝ) < rank J := by exact_mod_cast rank_pos
  have h1 : (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (potential J)) x (b j) (b i)) =
      (rank J : ℝ) • Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ (logPart J)) (x : J) (b j : J) (b i : J) := by
    ext i j; exact hessian_potential _ _ _
  have hcard : Fintype.card κ = finrank ℝ J - 1 := by
    rw [← finrank_eq_card_basis b.toBasis, (finrank_J0 J).1]
  have hZ := sum_exp_pos a
  have h2 : ∏ i, weights a i = ((∑ i, Real.exp (a i)) ^ rank J)⁻¹ := by
    have h3 : ∑ i, a i = 0 := by rw [← F.tr_diag, ← hx]; exact mem_J0.1 x.2
    simp only [weights, div_eq_inv_mul, prod_mul_distrib, prod_const, card_univ, inv_pow]
    rw [← Real.exp_sum, h3, Real.exp_zero, mul_one, card_eq_rank F]
  have h3 : Real.exp (-potential J x) =
      (rank J : ℝ) ^ finrank ℝ J * ((∑ i, Real.exp (a i)) ^ rank J)⁻¹ := by
    rw [potential, neg_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hr,
      exp_logPart, hx, tr_jexp_diag, div_eq_mul_inv]
  have h4 : 0 < finrank ℝ J := finrank_pos
  rw [h1, Matrix.det_smul, det_hessian_eq, hx, gibbs_jacobian, h2, h3, hcard, source]
  have h5 : (rank J : ℝ) ^ finrank ℝ J = (rank J : ℝ) ^ (finrank ℝ J - 1) * rank J := by
    rw [← pow_succ]; congr 1; omega
  rw [h5]; ring

/-- Corollary 7.13: for `J ≅ ℝ^r` the equation has no source, `det ∇²φ = e^{-φ}`. -/
theorem monge_ampere_free (h : IsSimplicial J) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (J0 J)) (x : J0 J) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (potential J)) x (b j) (b i)) =
      Real.exp (-potential J x) := by
  obtain ⟨F, a, hx⟩ := exists_frame_rank (x : J)
  rw [monge_ampere b F hx, (source_eq_one_iff F).2 h, mul_one]

end GibbsChart
