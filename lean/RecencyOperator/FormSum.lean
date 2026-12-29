/-
"Ground-State Absoluteness", Remark 2.9, last part: the energy of an error with a jump is infinite.

The energy of an error `R` as a quadratic form is the sum `∑ λ_n ‖a_n‖²` over its coefficients in
the eigenbasis of `L_k`. The sum is finite exactly if `R` agrees almost everywhere with a function
of `H¹`, that is with an absolutely continuous function whose energy `∫ y^k ‖R'‖² dy` is finite
(`summable_energy_iff`). So it is infinite for a function with a jump (`jump_energy_infinite`), and
for an error that is constant on the interval of each session it is finite only if the error is
constant on the whole interval (`session_energy_iff`).

The paper argues that the expansion of `R` converges in `H¹` if the sum is finite. The proof here
builds the limit directly. In the variable `t = log (y / ε)`, with `β = (k-1)/2`, the function
`v_n' - β v_n` is a multiple of `sin (nπt/L)`, and these functions are a basis. If the sum is
finite, there is a function `G ∈ L²` with the coefficients that `v' - β v` would have, and the
solution `w` of `w' - β w = G` with the right multiple of `v_0` added has the coefficients of `v`.
-/
import RecencyOperator.Truncation

namespace RecencyOperator

open Real Set MeasureTheory Filter Topology

/-! ### In the variable `t` -/

section

variable {β L : ℝ} {v : ℝ → ℝ}

/-- The factor between the coefficient of `v' - β v` on `sin ((n+1)πt/L)` and the coefficient of
`v` on the eigenfunction number `n + 1`. Its square is the eigenvalue. -/
lemma exists_sine_factor (β : ℝ) (hL : 0 < L) (n : ℕ) : ∃ s : ℝ, s ^ 2 = eig β β L (n + 1) ∧
    ∀ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 L →
      ∫ t, (deriv v t - β * v t) * nsin L n t ∂lebI L = s * rcoeff β L v (n + 1) := by
  have hN := integral_mode_sq β hL (Nat.succ_ne_zero n)
  have hN0 := integral_mode_sq_pos β hL (n + 1)
  refine ⟨-(√(2 / L) * freq L (n + 1) * √(∫ s in 0..L, mode β L (n + 1) s ^ 2)), ?_,
    fun v hv => ?_⟩
  · rw [neg_sq, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hN0.le, hN]
    simp only [eig, freq, Nat.succ_eq_add_one]
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have := pi_pos
    field_simp
    ring
  · have e : ∀ t, (deriv v t - β * v t) * nsin L n t =
        √(2 / L) * ((deriv v t - β * v t) * sin (freq L (n + 1) * t)) := fun t => by
      rw [nsin]; ring
    simp_rw [e]
    have h2 := (sqrt_pos.2 hN0).ne'
    rw [integral_const_mul, integral_mul_freq_eq β hL hv n, rcoeff, integral_mul_nmode]
    field_simp

/-- If `G` is square integrable, there is an absolutely continuous `w` with `w' = β w + G`. -/
lemma exists_solution_first (β : ℝ) (hL : 0 < L) {G : ℝ → ℝ} (hG : MemLp G 2 (lebI L)) :
    ∃ w : ℝ → ℝ, AbsolutelyContinuousOnInterval w 0 L ∧
      ∀ᵐ t ∂lebI L, HasDerivAt w (β * w t + G t) t := by
  have hi : IntervalIntegrable (fun s => G s * exp (-β * s)) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact integrable_mul_of_continuous (hG.integrable one_le_two) (by fun_prop)
  have hd : ∀ t, HasDerivAt (fun t => exp (β * t)) (β * exp (β * t)) t := fun t => by
    have := ((hasDerivAt_id t).const_mul β).exp
    convert! this using 1; simp only [id]; ring
  refine ⟨fun t => exp (β * t) * ∫ s in 0..t, G s * exp (-β * s), ?_, ?_⟩
  · exact (ac_of_hasDerivAt hL.le hd (by fun_prop)).mul
      (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp [hL.le]))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hi.ae_hasDerivAt_integral]
      with t h1 h2
    have h3 := h2 (by rw [uIcc_of_le hL.le]; exact Ioc_subset_Icc_self h1) 0 (by simp [hL.le])
    convert! (hd t).mul h3 using 1
    have : exp (β * t) * exp (-β * t) = 1 := by rw [← exp_add]; simp
    linear_combination (-G t) * this

/-- If `∑ λ_n c_n²` is finite for the coefficients `c_n` of `v ∈ L²(0, L)`, then `v` agrees almost
everywhere with an absolutely continuous function whose derivative is square integrable. The
eigenvalues are those for `α = β`, so `λ_0 = 0`. -/
theorem exists_ac_of_summable (hL : 0 < L) (hv : MemLp v 2 (lebI L))
    (hs : Summable fun n => eig β β L n * rcoeff β L v n ^ 2) :
    ∃ w : ℝ → ℝ, AbsolutelyContinuousOnInterval w 0 L ∧
      MemLp (fun t => deriv w t - β * w t) 2 (lebI L) ∧ v =ᵐ[lebI L] w := by
  have hb := isL2Basis_nmode β hL
  have hsin := isL2Basis_nsin hL
  choose s hs2 hsv using exists_sine_factor β hL
  have hpos : ∀ n, 0 < eig β β L (n + 1) := fun n => by
    have h1 := eig_strictMono β β hL (Nat.succ_pos n)
    simpa [eig] using h1
  have hs0 : ∀ n, s n ≠ 0 := fun n h => by
    have := hs2 n
    rw [h] at this
    exact (hpos n).ne (by simpa using this)
  -- the function with the coefficients of `v' - β v`
  obtain ⟨G, hG, hGc⟩ := hsin.exists_coeff (c := fun n => s n * rcoeff β L v (n + 1)) (by
    refine ((summable_nat_add_iff 1).2 hs).congr fun n => ?_
    rw [mul_pow, hs2])
  obtain ⟨w₀, hw, hwd⟩ := exists_solution_first β hL hG
  have hw2 := ac_memLp hL.le hw
  set κ := rcoeff β L v 0 - rcoeff β L w₀ 0 with hκ
  have hn0 : ∀ t, HasDerivAt (nmode β L 0) (β * nmode β L 0 t) t := fun t => by
    have h1 := (hasDerivAt_mode β hL 0 t).div_const (√(∫ s in 0..L, mode β L 0 s ^ 2))
    convert! h1 using 1
    simp only [nmode, mode, dmode]; ring
  have hnac : AbsolutelyContinuousOnInterval (nmode β L 0) 0 L :=
    ac_of_hasDerivAt hL.le hn0 (by fun_prop)
  refine ⟨fun t => w₀ t + κ * nmode β L 0 t, hw.add (hnac.const_mul κ), ?_, ?_⟩
  · refine hG.ae_eq ?_
    filter_upwards [hwd] with t ht
    have h1 : HasDerivAt (fun t => w₀ t + κ * nmode β L 0 t) _ t := ht.add ((hn0 t).const_mul κ)
    rw [h1.deriv]
    ring
  · refine hb.ae_eq hv (hw2.add ((hb.memLp 0).const_mul κ)) fun n => ?_
    change rcoeff β L v n = rcoeff β L (fun t => w₀ t + κ * nmode β L 0 t) n
    rw [rcoeff_add_const_mul hL hw2 (hb.memLp 0), rcoeff_nmode hL]
    cases n with
    | zero => simp [hκ]
    | succ n =>
      have h1 := hsv n w₀ hw
      have h2 : ∫ t, (deriv w₀ t - β * w₀ t) * nsin L n t ∂lebI L =
          ∫ t, G t * nsin L n t ∂lebI L := by
        refine integral_congr_ae ?_
        filter_upwards [hwd] with t ht
        rw [ht.deriv]; ring
      rw [h2, hGc] at h1
      simpa using mul_left_cancel₀ (hs0 n) h1

end

/-! ### The energy as a quadratic form -/

section

variable {k ε Y : ℝ}

/-- If `∑ λ_n ⟨R, φ_n⟩²` is finite, then `R` agrees almost everywhere with a function of the form
domain `H¹`. -/
theorem formDom_of_summable (hε : 0 < ε) (hY : ε < Y) {R : ℝ → ℝ} (hR : MemLp R 2 (muP k ε Y))
    (hs : Summable fun n => lam k (log (Y / ε)) n * pip k ε Y R (phi k ε Y n) ^ 2) :
    ∃ R', FormDom k ε Y R' ∧ R =ᵐ[volume.restrict (Ioc ε Y)] R' := by
  have hL := span_pos hε hY
  have hR2 := hR
  rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc] at hR2
  simp_rw [pip_phi hε hY] at hs
  obtain ⟨w, hw, hwd, he⟩ := exists_ac_of_summable hL hR2 hs
  have hac : AbsolutelyContinuousOnInterval (linv k ε w) ε Y :=
    (ac_rpow hε hY (-shift k)).mul (ac_comp_log hε hY hw)
  refine ⟨linv k ε w, ⟨hac, ?_⟩, ?_⟩
  · have h1 : MemLp (fun y => y * deriv (linv k ε w) y) 2 (muP k ε Y) := by
      rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc]
      refine hwd.ae_eq ?_
      filter_upwards [deriv_liou_ae (k := k) hε hY hac] with t ht
      rw [← ht, liou_linv hε]
    rw [memLp_two_iff_integrable_sq (by fun_prop), integrable_muP hε] at h1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le]
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact weight_eq hε k hy _
  · rw [EventuallyEq, ← ae_muP_iff (k := k) hε, muP_eq hε hY, ae_muOn hε measurableSet_Ioc]
    filter_upwards [he] with t ht
    rw [← liou_linv (k := k) hε w, liou, liou] at ht
    exact mul_left_cancel₀ (rpow_pos_of_pos (dil_pos hε t) _).ne' ht

variable {d : ℕ}

lemma vcoeff_congr (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : R =ᵐ[volume.restrict (Ioc ε Y)] R') (n : ℕ) : vcoeff k ε Y R n = vcoeff k ε Y R' n := by
  rw [vcoeff_eq hε hY, vcoeff_eq hε hY]
  refine integral_congr_ae ((ae_muP_iff hε).2 ?_)
  filter_upwards [h] with y hy
  rw [hy]

lemma lam_nonneg (hε : 0 < ε) (hY : ε < Y) (n : ℕ) : 0 ≤ lam k (log (Y / ε)) n := by
  simpa using (lam_strictMono k (span_pos hε hY)).monotone (Nat.zero_le n)

/-- A function with values in `ℝ^d` whose components lie in the form domain lies in the form
domain. -/
lemma formDom_of_apply (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, FormDom k ε Y fun y => R y i) : FormDom k ε Y R := by
  have hac := ac_of_apply fun i => (h i).ac
  refine ⟨hac, ?_⟩
  obtain ⟨-, h2⟩ := ac_apply hY hac
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le]
  have h3 : Integrable (fun y => ∑ i, y ^ k * ‖deriv (fun y => R y i) y‖ ^ 2)
      (volume.restrict (Ioc ε Y)) := integrable_finsetSum _ fun i _ => by
    have := (h i).int
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at this
  refine h3.congr ?_
  filter_upwards [h2] with y hy
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hy i]

/-- **When the energy is finite as a quadratic form** (Remark 2.9). For an error `R ∈ L²(μ_k)` with
values in `ℝ^d` the sum `∑ λ_n ‖a_n‖²` of the proof of Theorem 2.8, with the coefficient `a_n` of
`R` on the eigenfunction number `n` of `L_k`, is finite exactly if `R` agrees almost everywhere with
a function of `H¹`, that is with an absolutely continuous function of finite energy
`∫ y^k ‖R'‖² dy`. By `hasSum_energy_vec` the sum is then this energy. -/
theorem summable_energy_iff (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : MemLp R 2 (muP k ε Y)) :
    (Summable fun n => lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2) ↔
      ∃ R', FormDom k ε Y R' ∧ R =ᵐ[volume.restrict (Ioc ε Y)] R' := by
  constructor
  · intro hs
    have h1 : ∀ i, ∃ R', FormDom k ε Y R' ∧
        (fun y => R y i) =ᵐ[volume.restrict (Ioc ε Y)] R' := fun i => by
      refine formDom_of_summable hε hY (IsL2Basis.memLp_apply hR i) ?_
      refine hs.of_nonneg_of_le (fun n => mul_nonneg (lam_nonneg hε hY n) (sq_nonneg _)) fun n => ?_
      refine mul_le_mul_of_nonneg_left ?_ (lam_nonneg hε hY n)
      rw [pip_eq hε hY, ← (isL2Basis_phi hε hY).coeff_apply hR, ← vcoeff_eq hε hY,
        ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2
    choose r hr hre using h1
    refine ⟨fun y => WithLp.toLp 2 fun i => r i y, formDom_of_apply hY fun i => ?_, ?_⟩
    · exact hr i
    · filter_upwards [ae_all_iff.2 hre] with y hy
      ext i
      exact hy i
  · rintro ⟨R', h, he⟩
    refine (hasSum_energy_vec hε hY h).summable.congr fun n => ?_
    rw [vcoeff_congr hε hY he]

/-! ### Jumps -/

/-- **The energy of an error with a jump is infinite** (Remark 2.9). If `R` has different limits
from the left and from the right at a point `c` inside the interval, the sum `∑ λ_n ‖a_n‖²` over
its coefficients in the eigenbasis of `L_k` diverges: its partial sums tend to infinity. -/
theorem jump_energy_infinite (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : MemLp R 2 (muP k ε Y)) {c : ℝ} (hc : c ∈ Ioo ε Y) {l₁ l₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : Tendsto R (𝓝[<] c) (𝓝 l₁)) (h2 : Tendsto R (𝓝[>] c) (𝓝 l₂)) (hne : l₁ ≠ l₂) :
    (¬ Summable fun n => lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2) ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N, lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2)
        atTop atTop := by
  have key : ¬ Summable fun n => lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2 := by
    rw [summable_energy_iff hε hY hR]
    rintro ⟨R', h, he⟩
    have hcont : ContinuousAt R' c := by
      have h3 := h.ac.continuousOn
      rw [uIcc_of_le hY.le] at h3
      exact h3.continuousAt (Icc_mem_nhds hc.1 hc.2)
    -- a property that holds almost everywhere holds at points close to `c` on both sides
    have h4 : ∀ {s : Set ℝ}, IsOpen s → (𝓝[s] c).NeBot →
        ∃ᶠ y in 𝓝[s] c, R y = R' y := fun {s} hs hn hev => by
      have h5 : ∀ᶠ y in 𝓝[s] c, y ∈ Ioo ε Y ∩ s := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hc.1 hc.2), self_mem_nhdsWithin]
          with y h6 h7 using ⟨h6, h7⟩
      obtain ⟨u, hu, huc, hus⟩ := mem_nhdsWithin.1 (hev.and h5)
      have h6 : (u ∩ s).Nonempty :=
        hn.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds huc))
          self_mem_nhdsWithin)
      have h7 : 0 < volume (u ∩ s) := (hu.inter hs).measure_pos volume h6
      have h8 : volume.restrict (Ioc ε Y) (u ∩ s) = volume (u ∩ s) :=
        Measure.restrict_eq_self _ fun y hy => Ioo_subset_Ioc_self (hus hy).2.1
      refine h7.ne' (h8 ▸ measure_mono_null (fun y hy => ?_) (ae_iff.1 he))
      exact (hus hy).1
    have h5 : ∀ {s : Set ℝ} {l : EuclideanSpace ℝ (Fin d)}, IsOpen s → (𝓝[s] c).NeBot →
        Tendsto R (𝓝[s] c) (𝓝 l) → l = R' c := fun {s l} hs hn hl => by
      have h6 : Tendsto (fun y => R y - R' y) (𝓝[s] c) (𝓝 (l - R' c)) :=
        hl.sub (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      by_contra hne'
      have h7 := h6.eventually_ne (sub_ne_zero.2 hne')
      exact h4 hs hn (h7.mono fun y hy => sub_ne_zero.1 hy)
    exact hne ((h5 isOpen_Iio inferInstance h1).trans (h5 isOpen_Ioi inferInstance h2).symm)
  exact ⟨key, (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n =>
    mul_nonneg (lam_nonneg hε hY n) (sq_nonneg _)).1 key⟩

/-- Almost every point of an interval that is cut into pieces lies inside a piece. -/
lemma ae_mem_pieces {y : ℕ → ℝ} {N : ℕ} : ∀ᵐ t ∂volume.restrict (Ioc (y 0) (y N)),
    ∃ i < N, t ∈ Ioo (y i) (y (i + 1)) := by
  have h1 : ∀ᵐ t ∂volume.restrict (Ioc (y 0) (y N)), ∀ i, t ≠ y i :=
    ae_all_iff.2 fun i => ae_restrict_of_ae (Measure.ae_ne volume (y i))
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with t h2 h3
  classical
  have h4 : ∃ j, t ≤ y j := ⟨N, h3.2⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find h4 = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
    absurd (h ▸ Nat.find_spec h4) (not_le.2 h3.1)
  have h5 : i + 1 ≤ N := hi ▸ Nat.find_min' h4 h3.2
  refine ⟨i, h5, not_le.1 (Nat.find_min h4 (by omega)), lt_of_le_of_ne ?_ (h2 _)⟩
  exact hi ▸ Nat.find_spec h4

/-- **Errors that are constant on the interval of each session** (Remark 2.9). The interval
`[y_0, y_N]` is cut at `y_0 < y_1 < ⋯ < y_N`, and `R` has the constant value `h_i` between `y_i` and
`y_{i+1}`. Then `R' = 0` away from the points `y_i`, but the sum `∑ λ_n ‖a_n‖²` is finite only if
all values `h_i` are equal. If two of them differ, it is infinite. -/
theorem session_energy_iff {N : ℕ} (hN : N ≠ 0) {y : ℕ → ℝ} (h0 : 0 < y 0)
    (hy : ∀ i < N, y i < y (i + 1)) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℕ → EuclideanSpace ℝ (Fin d)} (hR : ∀ i < N, ∀ t ∈ Ioo (y i) (y (i + 1)), R t = h i) :
    (∀ i < N, ∀ t ∈ Ioo (y i) (y (i + 1)), HasDerivAt R 0 t) ∧
      ((Summable fun n => lam k (log (y N / y 0)) n * ‖vcoeff k (y 0) (y N) R n‖ ^ 2) ↔
        ∀ i < N, h i = h 0) := by
  have hmono : ∀ {i j}, i ≤ j → j ≤ N → y i ≤ y j := fun {i j} hij hj => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hy j (by omega)).le
  have hY : y 0 < y N := (hy 0 (Nat.pos_of_ne_zero hN)).trans_le (hmono (by omega) le_rfl)
  refine ⟨fun i hi t ht => (hasDerivAt_const t (h i)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hR i hi s hs
  -- `R` is a step function
  have hstep : step (fun i : Fin N => y i) (fun i => y (i + 1)) (fun i => h i)
      =ᵐ[muP k (y 0) (y N)] R := by
    refine (ae_muP_iff h0).2 ?_
    filter_upwards [ae_mem_pieces] with t ⟨i, hi, ht⟩
    rw [hR i hi t ht, step, Finset.sum_eq_single (⟨i, hi⟩ : Fin N)]
    · exact indicator_of_mem (show t ∈ Ico (y i) (y (i + 1)) from ⟨ht.1.le, ht.2⟩) _
    · intro j _ hji
      refine indicator_of_notMem (fun hj => ?_) _
      rcases lt_or_gt_of_ne (fun e => hji (Fin.ext e) : (j : ℕ) ≠ i) with h1 | h1
      · linarith [hmono (Nat.succ_le_of_lt h1) hi.le, hj.2, ht.1]
      · linarith [hmono (Nat.succ_le_of_lt h1) j.2.le, hj.1, ht.2]
    · simp
  have hR2 : MemLp R 2 (muP k (y 0) (y N)) := (memLp_step h0 hY _ _ _).ae_eq hstep
  constructor
  · intro hs
    have key : ∀ i, i + 1 < N → h i = h (i + 1) := fun i hi => by
      by_contra hne
      have h1 : y i < y (i + 1) := hy i (by omega)
      have h2 : y (i + 1) < y (i + 1 + 1) := hy (i + 1) hi
      refine (jump_energy_infinite (k := k) h0 hY hR2 (c := y (i + 1))
        ⟨(hmono (Nat.zero_le i) (by omega)).trans_lt h1, h2.trans_le (hmono (by omega) le_rfl)⟩
        ?_ ?_ hne).1 hs
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT h1] with t ht using (hR i (by omega) t ht).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT h2] with t ht using (hR (i + 1) hi t ht).symm
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [← key i hi, ih (by omega)]
  · intro hc
    refine (summable_energy_iff h0 hY hR2).2 ⟨fun _ => h 0, ⟨?_, by simp⟩, ?_⟩
    · exact (LipschitzWith.const (h 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    · filter_upwards [ae_mem_pieces] with t ⟨i, hi, ht⟩
      rw [hR i hi t ht, hc i hi]

end

end RecencyOperator
