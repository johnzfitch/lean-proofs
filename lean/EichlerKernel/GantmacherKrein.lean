/-
The theorem of Gantmacher and Krein for a continuous, symmetric, strictly totally positive kernel
on an interval: the eigenvalues are positive and simple, and the `n`-th eigenfunction has exactly
`n` zeros, all of them in the open interval, and changes its sign at each of them.

This is the theorem that "Shadow Tokens: proofs" (Theorem 4.1), "Shadow KV" (Theorem A.3),
"Every Context" (Theorem 5.9) and "Classical Foundations" (Theorem 5.13) quote from the
literature. The proof here is self-contained and uses neither the analyticity of the kernel nor its
positive definiteness. For the square of the operator, the power method gives an eigenfunction for
`σ n` with at most `n` sign changes (`exists_pattern`), and the Schur test for the bordered kernel
shows that at most `q + 1` eigenvalues are `≥ σ n` if there are `q` sign changes
(`Pattern.eq_zero`). So `q = n` and `σ n` is simple. The operator itself has the same
eigenfunctions, and its eigenvalues are positive because the bordered kernel has a sign.

The main statements are for kernels that are continuous and symmetric on the whole plane, as all
the kernels here are. `gantmacher_krein_on` needs these properties only on the square `[a, b]²`.
-/
import EichlerKernel.PowerMethod

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-- `f` has exactly `n` zeros on `[a, b]`, all in `(a, b)`, and its sign on the complement of the
zeros is `±(-1)^(number of zeros to the left)`: it changes at every zero. -/
def HasNodes (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ (S : Finset ℝ) (s' : ℝ), #S = n ∧ (∀ z ∈ S, z ∈ Set.Ioo a b ∧ f z = 0) ∧
    (s' = 1 ∨ s' = -1) ∧ ∀ t ∈ Set.Icc a b, t ∉ S → 0 < s' * sgn S t * f t

section HasNodes

variable {f : ℝ → ℝ} {a b : ℝ} {n : ℕ}

/-- The number of zeros is `n`. -/
theorem HasNodes.ncard_zeros (h : HasNodes f a b n) : {t ∈ Set.Icc a b | f t = 0}.ncard = n := by
  obtain ⟨S, s', hS, h1, -, h2⟩ := h
  have : {t ∈ Set.Icc a b | f t = 0} = S := by
    ext t
    refine ⟨fun ⟨ht, h0⟩ => ?_, fun ht => ⟨Set.Ioo_subset_Icc_self (h1 t ht).1, (h1 t ht).2⟩⟩
    by_contra hn
    have := h2 t ht hn
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  rw [this, Set.ncard_coe_finset, hS]

/-- All zeros are in the open interval. -/
theorem HasNodes.zero_mem (h : HasNodes f a b n) {t : ℝ} (ht : t ∈ Set.Icc a b) (h0 : f t = 0) :
    t ∈ Set.Ioo a b := by
  obtain ⟨S, s', -, h1, -, h2⟩ := h
  by_contra hn
  have := h2 t ht fun hS => hn (h1 t hS).1
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- `f` changes its sign at each of its zeros. -/
theorem HasNodes.sign_change (h : HasNodes f a b n) {z : ℝ} (hz : z ∈ Set.Icc a b) (h0 : f z = 0) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (z - ε) z, ∀ s ∈ Set.Ioo z (z + ε), f t * f s < 0 := by
  have hzm := h.zero_mem hz h0
  obtain ⟨S, s', -, h1, h3, h2⟩ := h
  have hzS : z ∈ S := by
    by_contra hn
    have := h2 z hz hn
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hop : IsOpen (((S.erase z : Finset ℝ) : Set ℝ)ᶜ ∩ Set.Ioo a b) :=
    (S.erase z).finite_toSet.isClosed.isOpen_compl.inter isOpen_Ioo
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop z ⟨by simp, hzm⟩
  refine ⟨ε, hε, fun t ht s hs => ?_⟩
  have hball : ∀ x, x ∈ Set.Ioo (z - ε) (z + ε) → x ∉ S.erase z ∧ x ∈ Set.Icc a b := by
    intro x hx
    have := hb (show x ∈ Metric.ball z ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact ⟨this.1, Set.Ioo_subset_Icc_self this.2⟩
  obtain ⟨ht1, ht2⟩ := hball t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨hs1, hs2⟩ := hball s ⟨by linarith [hs.1], hs.2⟩
  have htS : t ∉ S := fun hS => ht1 (mem_erase.2 ⟨ht.2.ne, hS⟩)
  have hsS : s ∉ S := fun hS => hs1 (mem_erase.2 ⟨hs.1.ne', hS⟩)
  have hf : filter (· < s) S = insert z (filter (· < t) S) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, hxs⟩
      by_cases hxz : x = z
      · exact Or.inl hxz
      · refine Or.inr ⟨hx, ?_⟩
        by_contra! hle
        exact (hball x ⟨by linarith [ht.1], by linarith [hs.2]⟩).1 (mem_erase.2 ⟨hxz, hx⟩)
    · rintro (rfl | ⟨hx, hxt⟩)
      · exact ⟨hzS, hs.1⟩
      · exact ⟨hx, by linarith [ht.2, hs.1]⟩
  have hsg : sgn S s = -sgn S t := by
    rw [sgn, sgn, hf, card_insert_of_notMem (by simp [ht.2.le]), pow_succ]; ring
  have h4 := h2 t ht2 htS
  have h5 := h2 s hs2 hsS
  rw [hsg] at h5
  have h6 := mul_pos h4 h5
  have h7 := sgn_mul_self S t
  have h8 : s' * s' = 1 := by rcases h3 with rfl | rfl <;> norm_num
  have h9 : s' * sgn S t * f t * (s' * -sgn S t * f s) =
      -((s' * s') * (sgn S t * sgn S t) * (f t * f s)) := by ring
  rw [h9, h8, h7] at h6
  linarith

/-- No zeros: the function has constant sign. -/
theorem HasNodes.of_zero (h : HasNodes f a b 0) :
    (∀ t ∈ Set.Icc a b, 0 < f t) ∨ ∀ t ∈ Set.Icc a b, f t < 0 := by
  obtain ⟨S, s', hS, -, h3, h2⟩ := h
  rw [card_eq_zero] at hS
  subst hS
  rcases h3 with rfl | rfl
  · exact Or.inl fun t ht => by simpa [sgn_empty] using h2 t ht (notMem_empty t)
  · exact Or.inr fun t ht => by simpa [sgn_empty] using h2 t ht (notMem_empty t)

/-- A function with `n ≥ 1` nodes takes both signs. -/
theorem HasNodes.exists_neg_pos (h : HasNodes f a b n) (hn : n ≠ 0) :
    ∃ t ∈ Set.Icc a b, ∃ s ∈ Set.Icc a b, f t * f s < 0 := by
  have h1 := h.ncard_zeros
  have h2 : {t ∈ Set.Icc a b | f t = 0}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro e
    rw [e, Set.ncard_empty] at h1
    exact hn h1.symm
  obtain ⟨z, hz, hz0⟩ := h2
  have hzm := h.zero_mem hz hz0
  obtain ⟨ε, hε, h3⟩ := h.sign_change hz hz0
  have h4 : max a (z - ε) < z := max_lt hzm.1 (by linarith)
  have h5 : z < min b (z + ε) := lt_min hzm.2 (by linarith)
  obtain ⟨t, ht1, ht2⟩ := exists_between h4
  obtain ⟨s, hs1, hs2⟩ := exists_between h5
  have h6 := max_lt_iff.1 ht1
  have h7 := lt_min_iff.1 hs2
  exact ⟨t, ⟨h6.1.le, by linarith [hzm.2]⟩, s, ⟨by linarith [hzm.1], h7.1.le⟩,
    h3 t ⟨h6.2, ht2⟩ s ⟨hs1, h7.2⟩⟩

lemma HasNodes.smul (h : HasNodes f a b n) {c : ℝ} (hc : c ≠ 0) :
    HasNodes (fun t => c * f t) a b n := by
  obtain ⟨S, s', hS, h1, h3, h2⟩ := h
  rcases lt_or_gt_of_ne hc with hc | hc
  · refine ⟨S, -s', hS, fun z hz => ⟨(h1 z hz).1, by simp only [(h1 z hz).2, mul_zero]⟩,
      by rcases h3 with rfl | rfl <;> simp, fun t ht htS => ?_⟩
    have := mul_pos (neg_pos.2 hc) (h2 t ht htS)
    calc 0 < _ := this
      _ = _ := by ring
  · refine ⟨S, s', hS, fun z hz => ⟨(h1 z hz).1, by simp only [(h1 z hz).2, mul_zero]⟩, h3,
      fun t ht htS => ?_⟩
    have := mul_pos hc (h2 t ht htS)
    calc 0 < _ := this
      _ = _ := by ring

end HasNodes

variable {μ : Measure ℝ} {a b : ℝ} {K : ℝ → ℝ → ℝ}

section

variable [SFinite μ]

omit [SFinite μ] in
/-- An eigenfunction in the sense of the pointwise equation with a sign pattern has nodes, and its
eigenvalue is positive. -/
lemma Pattern.hasNodes {f : ℝ → ℝ} {S : Finset ℝ} {s' c : ℝ} (hμ : IntervalMeasure μ a b)
    (hK : Continuous (uncurry K)) (h : STP (Set.Icc a b) K) (hf : Continuous f)
    (hp : Pattern f a b S s') (hne : ∃ t ∈ Set.Icc a b, f t ≠ 0)
    (hc : ∀ t ∈ Set.Icc a b, ∫ s, K t s * f s ∂μ = c * f t) : 0 < c ∧ HasNodes f a b #S := by
  have hc0 : 0 < c := by
    obtain ⟨t, ht, hft⟩ := hne
    have htS : t ∉ S := fun hS => hft (hp.mem t hS).2
    have h1 := hp.pos hμ hK h hf ⟨t, ht, hft⟩ hc ht htS
    have h2 := hp.nonneg t ht
    by_contra! h3
    nlinarith
  exact ⟨hc0, S, s', rfl, hp.mem, hp.sign, fun t ht htS =>
    (mul_pos_iff_of_pos_left hc0).1 (hp.pos hμ hK h hf hne hc ht htS)⟩

/-- The theorem of Gantmacher and Krein if the operator is positive. -/
theorem gk_of_nonneg (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
    (he : EigenSeq (intOp μ K) σ ψ) :
    StrictAnti σ ∧ ∀ n, ∃ S s', #S = n ∧ Pattern (efun μ K (σ n) (ψ n)) a b S s' := by
  have hsq := hμ.sqKer hK
  have hsym := intOp_isSymmetric hsq hs
  have hcpt := intOp_isCompact hsq
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => (he.pos i).ne'
  have key : ∀ n, (∀ i < n, σ n < σ i) → σ (n + 1) < σ n ∧
      ∃ S s', #S = n ∧ Pattern (efun μ K (σ n) (ψ n)) a b S s' := by
    intro n hn
    have hex : ∃ N, n ≤ N ∧ σ (N + 1) < σ n := by
      have h1 := (he.tendsto hcpt).eventually (gt_mem_nhds (he.pos n))
      obtain ⟨N, hN, h2⟩ := (h1.and (eventually_ge_atTop (n + 1))).exists
      exact ⟨N - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    classical
    obtain ⟨hnN, hN⟩ := Nat.find_spec hex
    set N := Nat.find hex with hNdef
    have hσN : σ N = σ n := by
      rcases hnN.eq_or_lt with e | hlt
      · rw [← e]
      · refine le_antisymm (he.anti hnN) ?_
        have := Nat.find_min hex (show N - 1 < N by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        by_contra! hc
        exact this ⟨by omega, hc⟩
    obtain ⟨p, hp, hp0, hpi, S, s', hS, hpat⟩ := exists_pattern hμ hK hs h he hnN hσN hN
    set f := efun μ K (σ n) p with hf
    have hfc : Continuous f := continuous_efun hμ hK _ _
    have hfe : ∀ t, ∫ s, K t s * f s ∂μ = σ n * f t := efun_eq hsq (hσ0 n) hp
    have hf0 := efun_ne_zero hsq hμ (hσ0 n) hp hp0
    -- at most `#S + 1` eigenvalues are `≥ σ n`
    have hNS : N ≤ #S := by
      by_contra! hlt
      obtain ⟨x, hx, hx2⟩ := exists_ne_zero_of_linear (n := N + 1) (m := #S + 1) (by omega)
        (Fin.cons (fun j : Fin (N + 1) => ⟪ψ j, p⟫_ℝ) fun (i : Fin #S) (j : Fin (N + 1)) =>
          σ j * efun μ K (σ j) (ψ j) (S.orderEmbOfFin rfl i))
      refine he.sum_ne_zero hx (hpat.eq_zero hμ hK hs h hfc hf0 (he.pos n) (fun t _ => hfe t)
        ?_ ?_ ?_)
      · intro z hz
        obtain ⟨i, rfl⟩ : z ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [S.range_orderEmbOfFin rfl]; exact hz
        have h1 := hx2 i.succ
        simp only [Fin.cons_succ] at h1
        have hKz := hμ.memLp (continuous_right hK (S.orderEmbOfFin rfl i))
        have h2 : ∀ v : Lp ℝ 2 μ, ⟪hKz.toLp _, v⟫_ℝ =
            ∫ r, K (S.orderEmbOfFin rfl i) r * v r ∂μ := by
          intro v
          rw [real_inner_comm, inner_eq_integral, integral_congr_mul hKz.coeFn_toLp v]
          exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)
        rw [← h2, _root_.inner_sum, ← h1]
        refine sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_right, h2, efun]
        have := hσ0 j
        field_simp
      · rw [← inner_efun hsq (hσ0 n) hp, he.inner_sum]
        have h1 := hx2 0
        simpa only [Fin.cons_zero] using h1
      · rw [← hσN]
        exact he.le_inner_map_sum x
    have hNn : N = n := by omega
    rw [hNn] at hN
    refine ⟨hN, ?_⟩
    -- the eigenfunction is a multiple of `ψ n`
    have h1 := he.eq_smul_of_inner_eq hsym hN hpi (by
      rw [hp, real_inner_smul_left, real_inner_self_eq_norm_sq])
    set c := ⟪ψ n, p⟫_ℝ with hc
    have hc0 : c ≠ 0 := by
      intro e; rw [e, zero_smul] at h1; exact hp0 h1
    have h2 : ∀ t, efun μ K (σ n) (ψ n) t = c⁻¹ * f t := by
      intro t
      rw [hf, efun_of_eq_smul _ h1]
      field_simp
    have hS' : #S = n := by omega
    rcases lt_or_gt_of_ne (inv_ne_zero hc0) with hlt | hgt
    · refine ⟨S, -s', hS', fun z hz => ⟨(hpat.mem z hz).1, by rw [h2, (hpat.mem z hz).2, mul_zero]⟩,
        by rcases hpat.sign with e | e <;> simp [e], fun t ht => ?_⟩
      rw [h2]
      have := mul_nonneg (neg_pos.2 hlt).le (hpat.nonneg t ht)
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by ring
    · refine ⟨S, s', hS', fun z hz => ⟨(hpat.mem z hz).1, by rw [h2, (hpat.mem z hz).2, mul_zero]⟩,
        hpat.sign, fun t ht => ?_⟩
      rw [h2]
      have := mul_nonneg hgt.le (hpat.nonneg t ht)
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by ring
  have hall : ∀ n, ∀ i < n, σ n < σ i := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro i hi
      have h1 := (key n ih).1
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1.trans (ih i hi)
      · exact h1
  exact ⟨fun i n hin => hall n i hin, fun n => (key n (hall n)).2⟩

/-- The list of eigenvalues exists, and the theorem holds, for the operator itself. -/
theorem gk_aux (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) :
    ∃ σ ψ, EigenSeq (intOp μ K) σ ψ ∧ StrictAnti σ ∧
      ∀ n, HasNodes (efun μ K (σ n) (ψ n)) a b n := by
  have hsq := hμ.sqKer hK
  have hsym := intOp_isSymmetric hsq hs
  have hK2 := hμ.continuous_compK hK hK
  have hs2 : ∀ t s, compK μ K K t s = compK μ K K s t := fun t s =>
    integral_congr_ae (Eventually.of_forall fun r => by simp only; rw [hs t r, hs r s, mul_comm])
  have h2 := STP.compK hμ h h hK hK
  have hsq2 := hμ.sqKer hK2
  have hT2 : ∀ u, intOp μ (compK μ K K) u = intOp μ K (intOp μ K u) := hμ.intOp_compK hK hK
  have hsymm : ∀ u v, ⟪intOp μ K u, v⟫_ℝ = ⟪u, intOp μ K v⟫_ℝ := fun u v => hsym u v
  obtain ⟨τ, ψ, he⟩ := exists_eigenSeq (intOp_isCompact hsq2) (intOp_isSymmetric hsq2 hs2)
    (fun u => by rw [hT2, hsymm, real_inner_self_eq_norm_sq]; positivity)
    (exists_ne_zero_of_stp hμ hK2 hs2 h2)
  obtain ⟨hτ, hpat⟩ := gk_of_nonneg hμ hK2 hs2 h2 he
  have hsym2 := intOp_isSymmetric hsq2 hs2
  set c : ℕ → ℝ := fun n => ⟪ψ n, intOp μ K (ψ n)⟫_ℝ with hc
  have hψ : ∀ n, intOp μ K (ψ n) = c n • ψ n := fun n =>
    he.eq_smul_of_eigen hsym2 hτ (by rw [hT2, ← hT2 (ψ n), he.eig, map_smul])
  have hcτ : ∀ n, c n ^ 2 = τ n := by
    intro n
    have h1 := he.eig n
    rw [hT2, hψ, map_smul, hψ, smul_smul] at h1
    have h3 := congrArg (fun v => ⟪v, ψ n⟫_ℝ) h1
    simp only [real_inner_smul_left, he.inner_self, mul_one] at h3
    rw [sq, h3]
  have hc0 : ∀ n, c n ≠ 0 := fun n e => by
    have := hcτ n; rw [e, zero_pow two_ne_zero] at this; exact (he.pos n).ne this
  have hτ0 : ∀ n, τ n ≠ 0 := fun n => (he.pos n).ne'
  have hef : ∀ n t, efun μ (compK μ K K) (τ n) (ψ n) t = efun μ K (c n) (ψ n) t := by
    intro n t
    rw [efun, integral_compK hsq (hμ.memLp (continuous_right hK t)),
      ← integral_congr_mul (intOp_ae hsq (ψ n)) (K t), hψ, ← hcτ n]
    have h1 := congrFun (efun_of_eq_smul (K := K) (c n) (rfl : c n • ψ n = c n • ψ n)) t
    have h2 := hc0 n
    rw [← mul_right_inj' h2, ← h1, efun]
    field_simp
  have hkey : ∀ n, 0 < c n ∧ HasNodes (efun μ K (c n) (ψ n)) a b n := by
    intro n
    obtain ⟨S, s', hS, hp⟩ := hpat n
    rw [funext (hef n)] at hp
    have h1 := hp.hasNodes hμ hK h (continuous_efun hμ hK _ _)
      (efun_ne_zero hsq hμ (hc0 n) (hψ n) (he.orth.ne_zero n))
      (fun t _ => efun_eq hsq (hc0 n) (hψ n) t)
    rwa [hS] at h1
  have hanti : StrictAnti c := by
    intro m n hmn
    have := hτ hmn
    rw [← hcτ, ← hcτ] at this
    exact lt_of_pow_lt_pow_left₀ 2 (hkey m).1.le this
  refine ⟨c, ψ, ⟨he.orth, hψ, hanti.antitone, fun n => (hkey n).1, fun n u hu => ?_⟩, hanti,
    fun n => (hkey n).2⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (hkey n).1.le (norm_nonneg _))
  have h1 := he.inner_le hu
  rw [hT2, hsymm, real_inner_self_eq_norm_sq] at h1
  rw [mul_pow, hcτ]
  exact h1

/-- **Theorem of Gantmacher and Krein, existence.** The operator of a continuous, symmetric,
strictly totally positive kernel on `[a, b]` has an infinite list of positive eigenvalues with
orthonormal eigenfunctions. -/
theorem exists_eigenSeq_of_stp (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) :
    ∃ σ ψ, EigenSeq (intOp μ K) σ ψ := by
  obtain ⟨σ, ψ, h1, -⟩ := gk_aux hμ hK hs h
  exact ⟨σ, ψ, h1⟩

/-- **Theorem of Gantmacher and Krein.** For every list `σ, ψ` of eigenvalues and orthonormal
eigenfunctions of the operator: the eigenvalues are strictly decreasing, and the continuous
representative of `ψ n` has exactly `n` zeros in `[a, b]`, all in `(a, b)`, and changes its sign
at each of them. -/
theorem gantmacher_krein (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
    (he : EigenSeq (intOp μ K) σ ψ) :
    StrictAnti σ ∧ ∀ n, HasNodes (efun μ K (σ n) (ψ n)) a b n := by
  obtain ⟨σ', ψ', he', ha, hn⟩ := gk_aux hμ hK hs h
  obtain rfl := he.unique he'
  refine ⟨ha, fun n => ?_⟩
  have hsym := intOp_isSymmetric (hμ.sqKer hK) hs
  have h1 := he'.eq_smul_of_eigen hsym ha (he.eig n)
  set c := ⟪ψ' n, ψ n⟫_ℝ with hc
  have hc0 : c ≠ 0 := by
    intro e; rw [e, zero_smul] at h1; exact he.orth.ne_zero n h1
  rw [efun_of_eq_smul _ h1]
  exact (hn n).smul hc0

/-- Every eigenfunction, for any eigenvalue other than `0`, that has no sign change belongs to the
largest eigenvalue: the others take both signs. -/
theorem eigenvalue_eq_of_constant_sign (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
    (he : EigenSeq (intOp μ K) σ ψ) {l : ℝ} (hl : l ≠ 0) {u : Lp ℝ 2 μ} (hu : u ≠ 0)
    (hu2 : intOp μ K u = l • u)
    (h0 : (∀ t ∈ Set.Icc a b, 0 ≤ efun μ K l u t) ∨ ∀ t ∈ Set.Icc a b, efun μ K l u t ≤ 0) :
    l = σ 0 := by
  have hsq := hμ.sqKer hK
  have hsym := intOp_isSymmetric hsq hs
  obtain ⟨n, rfl⟩ := he.exists_eq (intOp_isCompact hsq) hsym hl hu hu2
  obtain ⟨ha, hn⟩ := gantmacher_krein hμ hK hs h he
  have h1 := he.eq_smul_of_eigen hsym ha hu2
  set c := ⟪ψ n, u⟫_ℝ with hc
  have hc0 : c ≠ 0 := by
    intro e; rw [e, zero_smul] at h1; exact hu h1
  have h3 : HasNodes (efun μ K (σ n) u) a b n := by
    rw [efun_of_eq_smul _ h1]; exact (hn n).smul hc0
  by_contra hne
  have hn0 : n ≠ 0 := by rintro rfl; exact hne rfl
  obtain ⟨t, ht, s, hs', hts⟩ := h3.exists_neg_pos hn0
  rcases h0 with h0 | h0
  · exact absurd (mul_nonneg (h0 t ht) (h0 s hs')) (not_le.2 hts)
  · exact absurd (mul_nonneg_of_nonpos_of_nonpos (h0 t ht) (h0 s hs')) (not_le.2 hts)

end

/-! ### Kernels that are continuous on the square only -/

section ContinuousOn

variable [SFinite μ]

/-- The kernel `K` on the square `[a, b]²`, extended to the plane by its values at the nearest
points of the square. -/
noncomputable def extK (K : ℝ → ℝ → ℝ) (a b t s : ℝ) : ℝ :=
  K (max a (min b t)) (max a (min b s))

lemma clamp_of_mem {t : ℝ} (ht : t ∈ Set.Icc a b) : max a (min b t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

lemma extK_eq {t s : ℝ} (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    extK K a b t s = K t s := by
  rw [extK, clamp_of_mem ht, clamp_of_mem hs]

lemma clamp_mem (h : a ≤ b) (t : ℝ) : max a (min b t) ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma continuous_extK (h : a ≤ b)
    (hK : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b)) :
    Continuous (uncurry (extK K a b)) := by
  have h1 : Continuous fun p : ℝ × ℝ => (max a (min b p.1), max a (min b p.2)) := by fun_prop
  exact hK.comp_continuous h1 fun p => ⟨clamp_mem h p.1, clamp_mem h p.2⟩

lemma STP.extK (h : STP (Set.Icc a b) K) : STP (Set.Icc a b) (extK K a b) := by
  intro n x y hx hy hx1 hy1
  have : kmat (EichlerKernel.extK K a b) x y = kmat K x y := by
    ext i j
    exact extK_eq (hx i) (hy j)
  rw [this]
  exact h n x y hx hy hx1 hy1

omit [SFinite μ] in
lemma ae_extK (hμ : IntervalMeasure μ a b) :
    uncurry (extK K a b) =ᵐ[μ.prod μ] uncurry K := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Set.Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae hμ.ae_mem
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Set.Icc a b :=
    Measure.quasiMeasurePreserving_snd.ae hμ.ae_mem
  filter_upwards [h1, h2] with p hp1 hp2
  exact extK_eq hp1 hp2

omit [SFinite μ] in
/-- A kernel that is continuous on the square `[a, b]²` is square-integrable. -/
lemma IntervalMeasure.sqKer_on (hμ : IntervalMeasure μ a b)
    (hK : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b)) : SqKer μ K :=
  (memLp_congr_ae (ae_extK hμ)).1 (hμ.sqKer (continuous_extK hμ.lt.le hK))

omit [SFinite μ] in
lemma integral_extK (hμ : IntervalMeasure μ a b) (u : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∫ s, extK K a b t s * u s ∂μ = ∫ s, K t s * u s ∂μ :=
  integral_congr_ae (hμ.ae_mem.mono fun s hs => by simp only [extK_eq ht hs])

/-- The kernel and its extension define the same operator. -/
lemma intOp_extK (hμ : IntervalMeasure μ a b)
    (hK : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b)) :
    intOp μ (extK K a b) = intOp μ K := by
  ext u
  filter_upwards [intOp_ae (hμ.sqKer (continuous_extK hμ.lt.le hK)) u, intOp_ae (hμ.sqKer_on hK) u,
    hμ.ae_mem] with t h1 h2 ht
  rw [h1, h2, integral_extK hμ u ht]

lemma HasNodes.congr {f g : ℝ → ℝ} {n : ℕ} (h : HasNodes f a b n)
    (hfg : ∀ t ∈ Set.Icc a b, f t = g t) : HasNodes g a b n := by
  obtain ⟨S, s', hS, h1, h2, h3⟩ := h
  refine ⟨S, s', hS, fun z hz => ⟨(h1 z hz).1, ?_⟩, h2, fun t ht htS => ?_⟩
  · rw [← hfg z (Set.Ioo_subset_Icc_self (h1 z hz).1)]
    exact (h1 z hz).2
  · rw [← hfg t ht]
    exact h3 t ht htS

/-- **Theorem of Gantmacher and Krein for a kernel on the square.** The kernel is continuous,
symmetric and strictly totally positive on `[a, b]²`; nothing is assumed about its values outside
of the square. The operator has an infinite list of positive eigenvalues with orthonormal
eigenfunctions, and for every such list the eigenvalues are strictly decreasing and `ψ n` has
exactly `n` zeros in `[a, b]`, all in `(a, b)`, and changes its sign at each of them. -/
theorem gantmacher_krein_on (hμ : IntervalMeasure μ a b)
    (hK : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hs : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, K t s = K s t) (h : STP (Set.Icc a b) K) :
    (∃ σ ψ, EigenSeq (intOp μ K) σ ψ) ∧ ∀ {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ},
      EigenSeq (intOp μ K) σ ψ →
        StrictAnti σ ∧ ∀ n, HasNodes (efun μ K (σ n) (ψ n)) a b n := by
  have h1 := continuous_extK hμ.lt.le hK
  have h2 : ∀ t s, extK K a b t s = extK K a b s t := fun t s =>
    hs _ (clamp_mem hμ.lt.le t) _ (clamp_mem hμ.lt.le s)
  rw [← intOp_extK hμ hK]
  refine ⟨exists_eigenSeq_of_stp hμ h1 h2 h.extK, fun he => ?_⟩
  obtain ⟨h3, h4⟩ := gantmacher_krein hμ h1 h2 h.extK he
  refine ⟨h3, fun n => (h4 n).congr fun t ht => ?_⟩
  rw [efun, efun, integral_extK hμ _ ht]

end ContinuousOn

end EichlerKernel
