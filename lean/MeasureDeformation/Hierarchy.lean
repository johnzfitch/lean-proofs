/-
"The Measure Deformation Bridge", Section 4: the eigenvalues `σ_n(α)` of the family `T_α`.

* Theorem 4.2: order of the eigenvalues and of the fidelities, monotonicity in `α`, the limit
  `L → ∞`.
* `not_equivalent`, `family_not_equivalent`: the operators are not unitarily equivalent
  (Section 3.3).
* Corollary 4.3: the fidelities of `T_PT` are below those of `T_K`.
* Proposition 4.6 for the eigenvalues, and Proposition 4.7 on the gap ratio.
* The part of Corollary 4.9 that is not a computation: at the same `F_0`, the ratio `F_0/F_1` is
  `F_0 + (1 - F_0) σ_0/σ_1`, so it is larger for the operator with the larger gap ratio.

The interval is `[-L, 0]`, that is `[log ε, 0]` with `ε = e^{-L}` and `Y = 1`. For `ε ≥ 1` part
(iii) of the theorem and the corollary are false (`main_iii_fails`, `conservative_fails`). The
eigenvalues come from the library `EichlerKernel`, where the theorem of Gantmacher and Krein is
proved.
-/
import MeasureDeformation.Family
import EichlerKernel.Ratio
import EichlerKernel.Balanced

namespace MeasureDeformation

open MeasureTheory Filter Topology Function
open EichlerKernel (lebI measK measA EigenSeq sigma fid symb)
open scoped InnerProductSpace

variable {k α L lam : ℝ}

/-! ### The eigenvalues -/

/-- `σ_n(α)`: the `n`-th eigenvalue of `T_α` on the interval `[-L, 0]`. -/
noncomputable def sig (k α L : ℝ) (n : ℕ) : ℝ := sigma k α (-L) 0 n

/-- `F_n(α) = σ_n(α) / (σ_n(α) + λ)`. -/
noncomputable def fidel (k α L lam : ℝ) (n : ℕ) : ℝ := sig k α L n / (sig k α L n + lam)

/-- **`sig` is the list of eigenvalues of `T_α`** on `L²([-L,0], e^{-αt}dt)`. There is an
orthonormal sequence of eigenfunctions for it, every other complete list (`EigenSeq`) is equal to
it, and a real number is an eigenvalue exactly when it is one of the `σ_n`. -/
theorem sig_spec (hk : 0 < k) (hL : 0 < L) (α : ℝ) :
    (∃ ψ, EigenSeq (family k α (-L) 0) (sig k α L) ψ) ∧
    (∀ {σ : ℕ → ℝ} {ψ}, EigenSeq (family k α (-L) 0) σ ψ → σ = sig k α L) ∧
    ∀ l : ℝ, (∃ u ≠ 0, family k α (-L) 0 u = l • u) ↔ ∃ n, l = sig k α L n := by
  have hab : -L < 0 := by linarith
  refine ⟨EichlerKernel.exists_eigenSeq_opA hk hab α,
    fun h => (EichlerKernel.opA_hierarchy hk hab h).1, fun l => ?_⟩
  obtain ⟨U, -, hU⟩ := EichlerKernel.opA_unitary k α hab
  rw [show (∃ n, l = sig k α L n) ↔ _ from (EichlerKernel.eigenvalue_iff hk hab α l).symm]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨U u, (map_ne_zero_iff U U.injective).2 hu, by rw [← hU, he, map_smul]⟩
  · rintro ⟨u, hu, he⟩
    refine ⟨U.symm u, (map_ne_zero_iff _ U.symm.injective).2 hu, U.injective ?_⟩
    rw [hU, U.apply_symm_apply, he, map_smul, U.apply_symm_apply]

/-- The eigenvalues of `T_PT` on `L²([log ε, 0], dt)` are `σ_n(0)`, with `L = log(1/ε)`. -/
theorem opImpl_sig (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (lebI (Real.log ε) 0)} (h : EigenSeq (opImpl k (Real.log ε) 0) σ ψ) :
    σ = sig k 0 (Real.log (1 / ε)) := by
  funext n
  rw [EichlerKernel.sigma_unique hk (Real.log_neg hε hε1) h, sig, one_div, Real.log_inv, neg_neg]

/-- The eigenvalues of `T_K` on `L²([ε, 1], y^{k-2}dy)` are `σ_n(1)`, with `L = log(1/ε)`. -/
theorem opTheory_sig (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε 1)} (h : EigenSeq (opTheory k ε 1) σ ψ) :
    σ = sig k 1 (Real.log (1 / ε)) := by
  funext n
  rw [(EichlerKernel.opK_hierarchy hk hε hε1 h).1, sig, one_div, Real.log_inv, neg_neg,
    Real.log_one]

/-! ### Theorem 4.2 -/

/-- **Theorem 4.2(i)**: `σ_0(α) > σ_1(α) > ⋯ > 0`, for every real `α` and every `k > 0`. -/
theorem main_i (hk : 0 < k) (hL : 0 < L) (α : ℝ) :
    StrictAnti (sig k α L) ∧ ∀ n, 0 < sig k α L n :=
  have hab : -L < 0 := by linarith
  ⟨EichlerKernel.sigma_strictAnti hk hab α, EichlerKernel.sigma_pos hk hab α⟩

/-- **Theorem 4.2(ii)**: `F_0(α) > F_1(α) > ⋯`, for every real `α`, `λ > 0` and `k > 0`. -/
theorem main_ii (hk : 0 < k) (hL : 0 < L) (α : ℝ) (hl : 0 < lam) :
    StrictAnti (fidel k α L lam) := EichlerKernel.fidelity_hierarchy hk (by linarith) α hl

/-- **Theorem 4.2(iii)**: `σ_n(α)` is strictly increasing in `α`, on all of `ℝ`. -/
theorem main_iii (hk : 0 < k) (hL : 0 < L) (n : ℕ) : StrictMono fun α => sig k α L n :=
  fun _ _ h => EichlerKernel.sigma_lt_sigma_of_alpha hk (by linarith) le_rfl h n

/-- **Theorem 4.2(iv)**: as `L → ∞` with `n` fixed, `σ_n(0) → σ̂(0) = Γ(k/2)²/Γ(k)`, and
`σ_n(α) → ∞` for every `α > 0`. -/
theorem main_iv (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => sig k 0 L n) atTop (𝓝 (symb k 0)) ∧
      symb k 0 = Real.Gamma (k / 2) ^ 2 / Real.Gamma k ∧
      ∀ α, 0 < α → Tendsto (fun L => sig k α L n) atTop atTop := by
  refine ⟨?_, EichlerKernel.symb_zero k, fun α hα => EichlerKernel.sigma_tendsto_atTop hk hα n⟩
  refine (EichlerKernel.sigma_tendsto_symb hk n).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [sig, EichlerKernel.sigma_zero_eq hk (show -L < 0 by linarith), sub_neg_eq_add, zero_add]

/-- The step in the proof of Theorem 4.2(iv): for every real `α`, `σ_n(α)` does not decrease when
the interval `[-L, 0]` grows. -/
theorem sig_mono_length (hk : 0 < k) (α : ℝ) (n : ℕ) {L' : ℝ} (hL : 0 < L) (h : L ≤ L') :
    sig k α L n ≤ sig k α L' n :=
  EichlerKernel.sigma_le_of_subset hk (by linarith) (by linarith) le_rfl α n

/-- **Theorem 4.2**, as printed: for `α ∈ [0,1]`, `λ > 0`, `k > 1`, on `[-L, 0]`. The statements for
all real `α` and all `k > 0` are `main_i` to `main_iv`. -/
theorem hierarchy_invariance (hk : 1 < k) (hl : 0 < lam) :
    (∀ L, 0 < L → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ n, sig k α L (n + 1) < sig k α L n ∧ 0 < sig k α L n) ∧
      ∀ n, sig k α L (n + 1) / (sig k α L (n + 1) + lam) <
        sig k α L n / (sig k α L n + lam)) ∧
    (∀ L, 0 < L → ∀ n, StrictMonoOn (fun α => sig k α L n) (Set.Icc 0 1)) ∧
    ∀ n, Tendsto (fun L => sig k 0 L n) atTop (𝓝 (Real.Gamma (k / 2) ^ 2 / Real.Gamma k)) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun L => sig k α L n) atTop atTop := by
  have hk0 : 0 < k := by linarith
  refine ⟨fun L hL α _ => ⟨fun n => ⟨(main_i hk0 hL α).1 n.lt_succ_self, (main_i hk0 hL α).2 n⟩,
    fun n => main_ii hk0 hL α hl n.lt_succ_self⟩, fun L hL n => (main_iii hk0 hL n).strictMonoOn _,
    fun n => ⟨?_, fun α hα => (main_iv hk0 n).2.2 α hα.1⟩⟩
  rw [← (main_iv hk0 n).2.1]
  exact (main_iv hk0 n).1

/-- **Theorem 4.2(iii) is not true for every `Y`**; Definition 2.1 takes `Y = 1`. On an interval
`[log ε, log Y]` with `1 ≤ ε` every eigenvalue of `T_α` is strictly decreasing in `α`. -/
theorem main_iii_fails (hk : 0 < k) {ε Y : ℝ} (hε : 1 ≤ ε) (hY : ε < Y) {α β : ℝ} (h : α < β)
    {σ σ' : ℕ → ℝ} {ψ ψ'} (h1 : EigenSeq (family k α (Real.log ε) (Real.log Y)) σ ψ)
    (h2 : EigenSeq (family k β (Real.log ε) (Real.log Y)) σ' ψ') (n : ℕ) : σ' n < σ n := by
  have hab := Real.log_lt_log (one_pos.trans_le hε) hY
  rw [(EichlerKernel.opA_hierarchy hk hab h1).1, (EichlerKernel.opA_hierarchy hk hab h2).1]
  exact EichlerKernel.sigma_lt_sigma_of_alpha' hk hab (Real.log_nonneg hε) h n

/-- For every `Y` the eigenvalues of `T_α` on `[log ε, log Y]` are `Y^{-α} σ_n(α)`, where `σ_n(α)`
belongs to the interval `[-L, 0]` with `L = log(Y/ε)`. For fixed `L` the factor `Y^{-α}` is what
makes the monotonicity in `α` depend on `Y`. -/
theorem family_general (hk : 0 < k) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ} {ψ}
    (h : EigenSeq (family k α (Real.log ε) (Real.log Y)) σ ψ) (n : ℕ) :
    σ n = Y ^ (-α) * sig k α (Real.log (Y / ε)) n := by
  have hY0 := hε.trans hY
  have hL : 0 < Real.log (Y / ε) := Real.log_pos ((one_lt_div hε).2 hY)
  rw [(EichlerKernel.opA_hierarchy hk (Real.log_lt_log hε hY) h).1, sig,
    Real.rpow_def_of_pos hY0, mul_comm (Real.log Y),
    ← EichlerKernel.sigma_translate hk (show -Real.log (Y / ε) < 0 by linarith),
    Real.log_div hY0.ne' hε.ne']
  congr 1 <;> ring

/-! ### Section 3.3 -/

/-- **"Different spectra, so there is no unitary equivalence"** (Section 3.3): the operators `T_α`
and `T_β` with `α ≠ β` are not unitarily equivalent on `[-L, 0]`. -/
theorem family_not_equivalent (hk : 0 < k) (hL : 0 < L) {α β : ℝ} (h : α ≠ β) :
    ¬ ∃ U : Lp ℝ 2 (measA α (-L) 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (measA β (-L) 0),
      ∀ f, U (family k α (-L) 0 f) = family k β (-L) 0 (U f) := by
  rintro ⟨U, hU⟩
  obtain ⟨ψ, hψ⟩ := (sig_spec hk hL β).1
  have h1 := (sig_spec hk hL α).2.1 (hψ.transfer U hU)
  exact h ((main_iii hk hL 0).injective (congrFun h1 0)).symm

/-- Section 3.3 for `T_PT` on `L²([log ε, 0], dt)` and `T_K` on `L²([ε, 1], y^{k-2}dy)`. -/
theorem not_equivalent (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ¬ ∃ U : Lp ℝ 2 (lebI (Real.log ε) 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (measK k ε 1),
      ∀ f, U (opImpl k (Real.log ε) 0 f) = opTheory k ε 1 (U f) := by
  rintro ⟨U, hU⟩
  obtain ⟨ψ, hψ⟩ := EichlerKernel.exists_eigenSeq_opK hk hε hε1
  have h1 := opImpl_sig hk hε hε1 (hψ.transfer U hU)
  rw [opTheory_sig hk hε hε1 hψ] at h1
  have hL : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).2 hε1)
  exact one_ne_zero ((main_iii hk hL 0).injective (congrFun h1 0))

/-! ### Corollary 4.3 -/

/-- **Corollary 4.3**: `F_n(T_PT) ≤ F_n(T_K)`. The inequality is strict. The interval is `[ε, 1]`,
and `σ`, `σ'` are any complete lists of eigenvalues of the two operators. -/
theorem conservative (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hl : 0 < lam)
    {σ σ' : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI (Real.log ε) 0)} {ψ' : ℕ → Lp ℝ 2 (measK k ε 1)}
    (h : EigenSeq (opImpl k (Real.log ε) 0) σ ψ) (h' : EigenSeq (opTheory k ε 1) σ' ψ') (n : ℕ) :
    σ n / (σ n + lam) < σ' n / (σ' n + lam) := by
  have hL : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).2 hε1)
  rw [opImpl_sig hk hε hε1 h, opTheory_sig hk hε hε1 h']
  exact EichlerKernel.fid_lt_fid hl ((main_i hk hL 0).2 n).le (main_iii hk hL n one_pos)

/-- **Corollary 4.3 needs `Y = 1`.** On `[ε, Y]` with `1 ≤ ε` the inequality is the opposite one. -/
theorem conservative_fails (hk : 0 < k) {ε Y : ℝ} (hε : 1 ≤ ε) (hY : ε < Y) (hl : 0 < lam)
    {σ σ' : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI (Real.log ε) (Real.log Y))}
    {ψ' : ℕ → Lp ℝ 2 (measK k ε Y)} (h : EigenSeq (opImpl k (Real.log ε) (Real.log Y)) σ ψ)
    (h' : EigenSeq (opTheory k ε Y) σ' ψ') (n : ℕ) :
    σ' n / (σ' n + lam) < σ n / (σ n + lam) := by
  have hε0 := one_pos.trans_le hε
  have hab := Real.log_lt_log hε0 hY
  rw [EichlerKernel.sigma_unique hk hab h, (EichlerKernel.opK_hierarchy hk hε0 hY h').1]
  exact EichlerKernel.fid_lt_fid hl (EichlerKernel.sigma_pos hk hab 1 n).le
    (EichlerKernel.sigma_lt_sigma_of_alpha' hk hab (Real.log_nonneg hε) one_pos n)

/-! ### Proposition 4.6 -/

/-- **Proposition 4.6, equation (3)**: `σ_n(T_α) = e^{αL} σ_n(T_{-α})` for all `n`, all real `α`,
all `k > 0`. The identity between the operators is `reflect_conj`. -/
theorem reflection (hk : 0 < k) (hL : 0 < L) (α : ℝ) (n : ℕ) :
    sig k α L n = Real.exp (α * L) * sig k (-α) L n := EichlerKernel.sigma_reflect' hk hL α n

/-! ### Proposition 4.7 -/

/-- The gap ratio `ρ_L(α) = σ_0(α)/σ_1(α)` on `[-L, 0]`. -/
noncomputable def rho (k α L : ℝ) : ℝ := sig k α L 0 / sig k α L 1

/-- **Proposition 4.7(i)**: `ρ_L(-α) = ρ_L(α)`. -/
theorem rho_neg (hk : 0 < k) (hL : 0 < L) (α : ℝ) : rho k (-α) L = rho k α L :=
  EichlerKernel.gapRatio_neg hk α hL

/-- **Proposition 4.7(ii)**: `ρ_L(0) → 1` as `L → ∞`, and for every `α ≠ 0` the limit of `ρ_L(α)`
exists and exceeds `1`. -/
theorem rho_tendsto (hk : 0 < k) : Tendsto (fun L => rho k 0 L) atTop (𝓝 1) ∧
    ∀ α, α ≠ 0 → ∃ ρ, 1 < ρ ∧ Tendsto (fun L => rho k α L) atTop (𝓝 ρ) :=
  ⟨EichlerKernel.gapRatio_zero_tendsto hk, fun _ hα => EichlerKernel.gapRatio_tendsto hk hα⟩

/-- **Proposition 4.7, conclusion**: for every `α ≠ 0` the measure amplifies the gap,
`ρ_L(α) > ρ_L(0)`, once `L` is large enough. -/
theorem gap_amplified (hk : 0 < k) (hα : α ≠ 0) : ∃ L₀, ∀ L ≥ L₀, rho k 0 L < rho k α L :=
  eventually_atTop.1 (EichlerKernel.gapRatio_zero_lt hk hα)

/-- `ρ_L(α) > 1` at every length. -/
theorem one_lt_rho (hk : 0 < k) (hL : 0 < L) (α : ℝ) : 1 < rho k α L :=
  EichlerKernel.one_lt_gapRatio hk α hL

/-! ### Corollary 4.9, the part that is not a computation -/

/-- If `σ_0/(σ_0 + λ) = F`, then `F_0/F_1 = F + (1 - F) σ_0/σ_1`. -/
theorem fidelity_ratio {σ₀ σ₁ F : ℝ} (h0 : 0 < σ₀) (h1 : 0 < σ₁) (hl : 0 < lam)
    (hF : σ₀ / (σ₀ + lam) = F) :
    σ₀ / (σ₀ + lam) / (σ₁ / (σ₁ + lam)) = F + (1 - F) * (σ₀ / σ₁) := by
  subst hF
  field_simp
  ring

/-- For every `F` between `0` and `1` there is exactly one `λ > 0` with `F_0(α) = F`. -/
theorem exists_matched {σ₀ F : ℝ} (h0 : 0 < σ₀) (hF : F ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! l : ℝ, 0 < l ∧ σ₀ / (σ₀ + l) = F := by
  have hF0 := hF.1
  refine ⟨σ₀ * (1 - F) / F, ⟨div_pos (mul_pos h0 (sub_pos.2 hF.2)) hF0, by field_simp; ring⟩, ?_⟩
  rintro l ⟨hl, h⟩
  rw [div_eq_iff (by positivity)] at h
  rw [eq_div_iff hF0.ne']
  linarith

/-- **Corollary 4.9, at the same `F_0` the ratio `F_0/F_1` follows the gap ratio.** Let `λ` and `λ'`
be such that `F_0(0) = F_0(α)`, the first fidelity with `λ`, the second with `λ'`. Then `F_0/F_1` is
smaller for `T_PT` than for `T_α` exactly when `ρ_L(0) < ρ_L(α)`. -/
theorem matched_ratio_lt_iff (hk : 0 < k) (hL : 0 < L) (α : ℝ) {lam' : ℝ} (hl : 0 < lam)
    (hl' : 0 < lam') (h : fidel k 0 L lam 0 = fidel k α L lam' 0) :
    fidel k 0 L lam 0 / fidel k 0 L lam 1 < fidel k α L lam' 0 / fidel k α L lam' 1 ↔
      rho k 0 L < rho k α L := by
  have p := (main_i hk hL 0).2
  have q := (main_i hk hL α).2
  have h1 := fidelity_ratio (p 0) (p 1) hl rfl
  have h2 := fidelity_ratio (q 0) (q 1) hl' (F := fidel k 0 L lam 0) h.symm
  have h3 : fidel k 0 L lam 0 < 1 := EichlerKernel.fid_lt_one (p 0) hl
  simp only [fidel] at h1 h2 h3 ⊢
  rw [h1, h2, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (sub_pos.2 h3), rho, rho]

/-- **Corollary 4.9 for long intervals**: for every `α ≠ 0`, in particular `α = 1`, and `L` large
enough, `F_0/F_1` at the same `F_0` is smaller for `T_PT` than for `T_α`. -/
theorem matched_ratio_eventually (hk : 0 < k) (hα : α ≠ 0) :
    ∃ L₀, ∀ L ≥ L₀, ∀ lam lam', 0 < lam → 0 < lam' → fidel k 0 L lam 0 = fidel k α L lam' 0 →
      fidel k 0 L lam 0 / fidel k 0 L lam 1 < fidel k α L lam' 0 / fidel k α L lam' 1 := by
  obtain ⟨L₀, h⟩ := gap_amplified hk hα
  exact ⟨max L₀ 1, fun L hL l l' hl hl' he => (matched_ratio_lt_iff hk
    (one_pos.trans_le ((le_max_right _ _).trans hL)) α hl hl' he).2
      (h L ((le_max_left _ _).trans hL))⟩

/-- **The arithmetic of Corollary 4.9.** If the gap ratios are `2.87` and `6.92` to two decimals, as
in the table of Appendix A, then at `F_0 = 0.92` the ratios `F_0/F_1` are `1.15` and `1.47` to two
decimals, and their quotient is `1.28` to two decimals. The two gap ratios themselves are
`gap_ratios` in the library `KernelCertificates`. -/
theorem matched_ratio_numbers {ρ ρ' : ℝ} (h : |ρ - 2.87| ≤ 0.005) (h' : |ρ' - 6.92| ≤ 0.005) :
    |(0.92 + (1 - 0.92) * ρ) - 1.15| ≤ 0.005 ∧ |(0.92 + (1 - 0.92) * ρ') - 1.47| ≤ 0.005 ∧
      |(0.92 + (1 - 0.92) * ρ') / (0.92 + (1 - 0.92) * ρ) - 1.28| ≤ 0.005 := by
  rw [abs_le] at h h' ⊢
  rw [abs_le]
  have h0 : 0 < 0.92 + (1 - 0.92) * ρ := by linarith [h.1]
  refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ⟨by linarith [h'.1], by linarith [h'.2]⟩, ?_⟩
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h0]; nlinarith [h.2, h'.1]
  · rw [sub_le_iff_le_add, div_le_iff₀ h0]; nlinarith [h.1, h'.2]

end MeasureDeformation
