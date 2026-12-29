/-
"Scoped Spectral Memory", Theorem 3.1(d) and (e): the hierarchy of scopes.

The shadow of level `i` is injected into level `i + 1` by a linear map `J_i`, and the reconstruction
at level `i + 1` is `G_{i+1} = A_{i+1} (x_{i+1} + J_i G_i)`. The first part of the file bounds the
effect of a change of the parent shadow at one level by the factor `κ F_0` and shows that the factor
is reached. The second part multiplies the bounds over the levels, for the full reconstructions and
for shadows that keep only `r_i` modes. The last part states Theorem 3.1(a), (b), (c) at every level
of a hierarchy.
-/
import ScopedMemory.Level

namespace ScopedMemory

open MeasureTheory EichlerKernel Finset Filter
open scoped InnerProductSpace

variable {d : ℕ}

/-! ### One level -/

section

variable (s : Scope)

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma Scope.recon_sub (J : P →L[ℝ] Signal d s) (x x' : Signal d s) (G G' : P) :
    s.recon J x' G' - s.recon J x G = s.vA d (x' - x + J (G' - G)) := by
  rw [recon, recon, ← map_sub, map_sub J]
  congr 1; abel

/-- **Theorem 3.1(e), one level.** The signal is `x + J G` with a linear `J` of norm at most `κ`. If
the injected shadow `G` changes by `δ`, the reconstruction changes by at most `κ F_0 ‖δ‖`. -/
theorem Scope.bounded_influence (J : P →L[ℝ] Signal d s) {κ : ℝ} (hJ : ‖J‖ ≤ κ) (x : Signal d s)
    (G δ : P) : ‖s.recon J x (G + δ) - s.recon J x G‖ ≤ κ * s.F 0 * ‖δ‖ := by
  rw [recon_sub, sub_self, zero_add, add_sub_cancel_left]
  calc ‖s.vA d (J δ)‖ ≤ s.F 0 * ‖J δ‖ := s.norm_vA_le _
    _ ≤ s.F 0 * (κ * ‖δ‖) := mul_le_mul_of_nonneg_left (J.le_of_opNorm_le hJ δ) (s.F_pos 0).le
    _ = κ * s.F 0 * ‖δ‖ := by ring

/-- **Theorem 3.1(e), the bound is attained** when `J δ` is a multiple of `ψ_0`, that is
`(J δ)(t) = ψ_0(t) v` with a fixed `v ∈ ℝ^d`, of norm `κ ‖δ‖`. -/
theorem Scope.influence_attained (J : P →L[ℝ] Signal d s) {κ : ℝ} (x : Signal d s) (G δ : P)
    {v : Vec d} (hv : J δ = tensor v (s.ψ 0)) (hn : ‖J δ‖ = κ * ‖δ‖) :
    ‖s.recon J x (G + δ) - s.recon J x G‖ = κ * s.F 0 * ‖δ‖ := by
  rw [recon_sub, sub_self, zero_add, add_sub_cancel_left, hv, vA_mode, ← hv, norm_smul, hn,
    Real.norm_of_nonneg (s.F_pos 0).le]
  ring

end

/-- **Theorem 3.1(e), the factor `κ F_0` cannot be lowered.** For every `κ ≥ 0` and every `δ ≠ 0`
in the parent space there is an injection of norm `κ` for which a change by `δ` reaches the
bound, whatever `x` and `G` are. -/
theorem Scope.exists_influence_attained {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (hd : d ≠ 0) {κ : ℝ} (hκ : 0 ≤ κ) {δ : P} (hδ : δ ≠ 0) :
    ∃ J : P →L[ℝ] Signal d s, ‖J‖ = κ ∧ ∀ (x : Signal d s) (G : P),
      ‖s.recon J x (G + δ) - s.recon J x G‖ = κ * s.F 0 * ‖δ‖ := by
  have h0 : 0 < ‖δ‖ := norm_pos_iff.2 hδ
  set e : Vec d := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1 with he
  have hen : ‖tensor e (s.ψ 0)‖ = 1 := by rw [norm_tensor, norm_psi, he]; simp
  set J : P →L[ℝ] Signal d s :=
    (innerSL ℝ ((κ * ‖δ‖⁻¹) • δ)).smulRight (tensor e (s.ψ 0)) with hJ
  have hJn : ‖J‖ = κ := by
    rw [hJ, ContinuousLinearMap.norm_smulRight_apply, hen, mul_one, innerSL_apply_norm, norm_smul,
      norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hκ, mul_assoc, inv_mul_cancel₀ h0.ne',
      mul_one]
  have hJδ : J δ = tensor ((κ * ‖δ‖) • e) (s.ψ 0) := by
    refine ext_comp fun i => ?_
    rw [hJ, ContinuousLinearMap.smulRight_apply, map_smul, comp_tensor, comp_tensor, smul_smul]
    congr 1
    rw [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, PiLp.smul_apply,
      smul_eq_mul]
    field_simp
  refine ⟨J, hJn, fun x G => s.influence_attained J x G δ hJδ ?_⟩
  rw [hJδ, norm_tensor, norm_psi, mul_one, norm_smul, he]
  simp [abs_of_nonneg hκ]

/-- **Theorem 3.1(e), the bound for `F_0`.** Whatever the span is,
`F_0 < σ̂(0) / (σ̂(0) + λ) < 1` with `σ̂(0) = Γ(k/2)² / Γ(k)`. -/
theorem Scope.F_zero_lt : s.F 0 < fid (Real.Gamma (s.k / 2) ^ 2 / Real.Gamma s.k) s.lam ∧
    fid (Real.Gamma (s.k / 2) ^ 2 / Real.Gamma s.k) s.lam < 1 := by
  rw [← symb_zero]
  exact fid_zero_lt s.k_pos s.neg_L_lt s.lam_pos 0

end

/-! ### Several levels -/

/-- The shadows `G_a, G_{a+1}, …, G_m` follow the recursion of the hierarchy: the shadow `G_{i+1}`
is the reconstruction at level `i + 1` of the signal `x_{i+1}` of that level plus the injected
shadow `G_i` of the level above. The shadow `G_a` is arbitrary. -/
def IsRun (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (x : ∀ i, Signal d (s i)) (a m : ℕ) (G : ∀ i, Signal d (s i)) : Prop :=
  ∀ i, a ≤ i → i < m → G (i + 1) = (s (i + 1)).recon (J i) (x (i + 1)) (G i)

/-- The same recursion for shadows that keep only the first `r i` modes at level `i`. -/
def IsTruncRun (s : ℕ → Scope) (r : ℕ → ℕ) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (x : ∀ i, Signal d (s i)) (a m : ℕ) (G : ∀ i, Signal d (s i)) : Prop :=
  ∀ i, a ≤ i → i < m → G (i + 1) =
    vtrunc (s (i + 1)).ψ (r (i + 1)) ((s (i + 1)).recon (J i) (x (i + 1)) (G i))

/-- The shadows of a whole hierarchy. The broadest level `0` has no parent, so `G_0 = A_0 x_0`. -/
noncomputable def shadow (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (x : ∀ i, Signal d (s i)) : ∀ i, Signal d (s i)
  | 0 => (s 0).vA d (x 0)
  | i + 1 => (s (i + 1)).recon (J i) (x (i + 1)) (shadow s J x i)

lemma isRun_shadow (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (x : ∀ i, Signal d (s i)) (a m : ℕ) : IsRun s J x a m (shadow s J x) := fun _ _ _ => rfl

/-- **Levels do not interfere** (Section 3.1): the shadow of level `i` depends only on the signals
of the levels `0, …, i`. A change at a finer level does not reach it. -/
theorem shadow_congr (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    {x x' : ∀ i, Signal d (s i)} {i : ℕ} (h : ∀ j ≤ i, x j = x' j) :
    shadow s J x i = shadow s J x' i := by
  induction i with
  | zero => rw [shadow, shadow, h 0 le_rfl]
  | succ i ih => rw [shadow, shadow, h _ le_rfl, ih fun j hj => h j (hj.trans (Nat.le_succ i))]

/-- Factors from level to level multiply. -/
lemma chain_le {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] {D : ∀ i, E i} {c : ℕ → ℝ}
    {a m : ℕ} (ham : a ≤ m) (hc : ∀ i ∈ Icc (a + 1) m, 0 ≤ c i)
    (h : ∀ i, a ≤ i → i < m → ‖D (i + 1)‖ ≤ c (i + 1) * ‖D i‖) :
    ‖D m‖ ≤ (∏ i ∈ Icc (a + 1) m, c i) * ‖D a‖ := by
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [prod_Icc_succ_top (by omega)]
    have h1 := ih (fun i hi => hc i (Icc_subset_Icc le_rfl (Nat.le_succ m) hi))
      fun i h1 h2 => h i h1 (by omega)
    calc ‖D (m + 1)‖ ≤ c (m + 1) * ‖D m‖ := h m hm (Nat.lt_succ_self m)
      _ ≤ c (m + 1) * ((∏ i ∈ Icc (a + 1) m, c i) * ‖D a‖) :=
          mul_le_mul_of_nonneg_left h1 (hc _ (mem_Icc.2 ⟨by omega, le_rfl⟩))
      _ = _ := by ring

section

variable {s : ℕ → Scope} {J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1))}
  {x : ∀ i, Signal d (s i)} {κ : ℕ → ℝ} {a m : ℕ} {G G' : ∀ i, Signal d (s i)}

/-- **Theorem 3.1(e), several levels.** The injection into level `i` has norm at most `κ_i`. If the
shadow `G_{ℓ-1}` injected into level `ℓ = a + 1` changes by `δ`, the reconstruction at level `m`
changes by at most `∏_{i=ℓ}^m κ_i F_0^{(i)} ‖δ‖`. -/
theorem chain_influence (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ κ (i + 1)) (ham : a ≤ m)
    (hG : IsRun s J x a m G) (hG' : IsRun s J x a m G') {δ : Signal d (s a)}
    (hδ : G' a = G a + δ) :
    ‖G' m - G m‖ ≤ (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) * ‖δ‖ := by
  have h1 : δ = G' a - G a := by rw [hδ, add_sub_cancel_left]
  rw [h1]
  refine chain_le (D := fun i => G' i - G i) (c := fun i => κ i * (s i).F 0) ham
    (fun i hi => ?_) fun i h2 h3 => ?_
  · obtain ⟨h2, h3⟩ := mem_Icc.1 hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact mul_nonneg ((norm_nonneg _).trans (hJ j (by omega) (by omega))) ((s _).F_pos 0).le
  · have h4 := (s (i + 1)).bounded_influence (J i) (hJ i h2 h3) (x (i + 1)) (G i) (G' i - G i)
    rwa [add_sub_cancel, ← hG i h2 h3, ← hG' i h2 h3] at h4

/-- The bound for several levels is attained if the injections preserve the identity component. If
the injection into each level `i` maps the content `v` in the identity component of level `i - 1` to
`κ_i` times the same content in the identity component of level `i`, a change `δ(t) = ψ_0(t) v`
arrives at level `m` with the factor `∏ κ_i F_0^{(i)}`. -/
theorem chain_attained {v : Vec d} (hκ : ∀ i, 0 ≤ κ i)
    (hJ : ∀ i, a ≤ i → i < m → J i (tensor v ((s i).ψ 0)) = κ (i + 1) • tensor v ((s (i + 1)).ψ 0))
    (ham : a ≤ m) (hG : IsRun s J x a m G) (hG' : IsRun s J x a m G')
    (hδ : G' a = G a + tensor v ((s a).ψ 0)) :
    ‖G' m - G m‖ =
      (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) * ‖(tensor v ((s a).ψ 0) : Signal d (s a))‖ := by
  have key : G' m - G m = (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) • tensor v ((s m).ψ 0) := by
    induction m, ham using Nat.le_induction with
    | base => simp [hδ]
    | succ m hm ih =>
      have h1 := ih (fun i h1 h2 => hJ i h1 (by omega)) (fun i h1 h2 => hG i h1 (by omega))
        fun i h1 h2 => hG' i h1 (by omega)
      rw [hG m hm (Nat.lt_succ_self m), hG' m hm (Nat.lt_succ_self m), Scope.recon_sub, sub_self,
        zero_add, h1, map_smul, hJ m hm (Nat.lt_succ_self m), map_smul, map_smul, Scope.vA_mode,
        prod_Icc_succ_top (by omega), smul_smul, smul_smul, mul_assoc]
  rw [key, norm_smul, norm_tensor, norm_tensor, Scope.norm_psi, Scope.norm_psi,
    Real.norm_of_nonneg (prod_nonneg fun i _ => mul_nonneg (hκ i) ((s i).F_pos 0).le)]

/-- **The bound for several levels cannot be improved.** For all scopes and all `κ_i ≥ 0` there are
injections, into level `i` of norm at most `κ_i`, and a change `δ ≠ 0` of the shadow of level `a`,
for which the change at every level `m ≥ a` equals `∏_{i=a+1}^m κ_i F_0^{(i)} ‖δ‖`, whatever the
signals are. -/
theorem exists_chain_attained (hd : d ≠ 0) (s : ℕ → Scope) (hκ : ∀ i, 0 ≤ κ i) (a : ℕ) :
    ∃ J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)), (∀ i, ‖J i‖ ≤ κ (i + 1)) ∧
      ∃ δ : Signal d (s a), δ ≠ 0 ∧ ∀ (x G G' : ∀ i, Signal d (s i)) (m : ℕ), a ≤ m →
        IsRun s J x a m G → IsRun s J x a m G' → G' a = G a + δ →
          ‖G' m - G m‖ = (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) * ‖δ‖ := by
  set e : Vec d := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1 with he
  have hen : ∀ i, ‖(tensor e ((s i).ψ 0) : Signal d (s i))‖ = 1 := fun i => by
    rw [norm_tensor, Scope.norm_psi, he]; simp
  refine ⟨fun i => κ (i + 1) •
    (innerSL ℝ (tensor e ((s i).ψ 0))).smulRight (tensor e ((s (i + 1)).ψ 0)), fun i => ?_,
    tensor e ((s a).ψ 0), fun h => ?_, fun x G G' m ham hG hG' hδ => ?_⟩
  · rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, hen, hen, mul_one,
      mul_one, Real.norm_of_nonneg (hκ _)]
  · have := hen a
    rw [h, norm_zero] at this
    exact zero_ne_one this
  · refine chain_attained hκ (fun i _ _ => ?_) ham hG hG' hδ
    rw [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hen, one_pow, one_smul]

/-- **Theorem 3.1(e), several levels, for truncated shadows.** The bound is the same if level `i`
passes on only the first `r_i` modes of its reconstruction. -/
theorem chain_influence_trunc {r : ℕ → ℕ} (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ κ (i + 1))
    (ham : a ≤ m) (hG : IsTruncRun s r J x a m G) (hG' : IsTruncRun s r J x a m G')
    {δ : Signal d (s a)} (hδ : G' a = G a + δ) :
    ‖G' m - G m‖ ≤ (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) * ‖δ‖ := by
  have h1 : δ = G' a - G a := by rw [hδ, add_sub_cancel_left]
  rw [h1]
  refine chain_le (D := fun i => G' i - G i) (c := fun i => κ i * (s i).F 0) ham
    (fun i hi => ?_) fun i h2 h3 => ?_
  · obtain ⟨h2, h3⟩ := mem_Icc.1 hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact mul_nonneg ((norm_nonneg _).trans (hJ j (by omega) (by omega))) ((s _).F_pos 0).le
  · have h4 := (s (i + 1)).bounded_influence (J i) (hJ i h2 h3) (x (i + 1)) (G i) (G' i - G i)
    rw [add_sub_cancel] at h4
    rw [hG i h2 h3, hG' i h2 h3, vtrunc_sub]
    exact (norm_vtrunc_le (s (i + 1)).eigenSeq (s (i + 1)).isCompact (s (i + 1)).injective _
      _).trans h4

/-- **Theorem 3.1(e), a bound that does not depend on the spans**: the product of the factors
`κ_i F_0^{(i)}` is at most `∏ κ_i σ̂_i(0) / (σ̂_i(0) + λ_i)`, where
`σ̂_i(0) = Γ(k_i/2)² / Γ(k_i)`. -/
theorem prod_factor_le (hκ : ∀ i ∈ Icc (a + 1) m, 0 ≤ κ i) :
    ∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0 ≤ ∏ i ∈ Icc (a + 1) m,
      κ i * fid (Real.Gamma ((s i).k / 2) ^ 2 / Real.Gamma (s i).k) (s i).lam :=
  prod_le_prod₀ (fun i hi => mul_nonneg (hκ i hi) ((s i).F_pos 0).le) fun i hi =>
    mul_le_mul_of_nonneg_left (s i).F_zero_lt.1.le (hκ i hi)

/-- The value `σ̂(0)` of the symbol decreases in `k`. -/
lemma symb_zero_le {k k' : ℝ} (hk : 0 < k) (h : k ≤ k') : symb k' 0 ≤ symb k 0 := by
  rw [← integral_ptFun hk, ← integral_ptFun (hk.trans_le h)]
  refine integral_mono (integrable_ptFun (hk.trans_le h)) (integrable_ptFun hk) fun u => ?_
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_le_cosh (u / 2)]) (by linarith)

/-- **Geometric decay** (the remark after Theorem 3.1). If no injection amplifies, `κ_i ≤ 1`, and if
`k_i ≥ k₀ > 0` and `λ_i ≥ λ₀ > 0` at the levels `a + 1, …, m`, a change by `δ` is reduced by the
factor `q = σ̂(0) / (σ̂(0) + λ₀) < 1`, `σ̂(0) = Γ(k₀/2)² / Γ(k₀)`, at each of the `m - a` levels
that it passes, whatever the spans are. -/
theorem geometric_decay {k₀ lam₀ : ℝ} (hk₀ : 0 < k₀) (hl₀ : 0 < lam₀)
    (hk : ∀ i ∈ Icc (a + 1) m, k₀ ≤ (s i).k) (hl : ∀ i ∈ Icc (a + 1) m, lam₀ ≤ (s i).lam)
    (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ 1) (ham : a ≤ m)
    (hG : IsRun s J x a m G) (hG' : IsRun s J x a m G') {δ : Signal d (s a)}
    (hδ : G' a = G a + δ) :
    ‖G' m - G m‖ ≤ fid (Real.Gamma (k₀ / 2) ^ 2 / Real.Gamma k₀) lam₀ ^ (m - a) * ‖δ‖ ∧
      fid (Real.Gamma (k₀ / 2) ^ 2 / Real.Gamma k₀) lam₀ < 1 := by
  rw [← symb_zero]
  refine ⟨(chain_influence (κ := fun _ => 1) hJ ham hG hG' hδ).trans ?_,
    fid_lt_one (symb_pos hk₀ 0) hl₀⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : (Icc (a + 1) m).card = m - a := by rw [Nat.card_Icc]; omega
  rw [← h1, ← prod_const]
  refine prod_le_prod₀ (fun i _ => by simpa using ((s i).F_pos 0).le) fun i hi => ?_
  rw [one_mul]
  have h2 := (s i).F_zero_lt.1.le
  rw [← symb_zero] at h2
  refine h2.trans ((fid_le_fid (s i).lam_pos (symb_pos (s i).k_pos 0).le
    (symb_zero_le hk₀ (hk i hi))).trans ?_)
  rcases (hl i hi).eq_or_lt with h3 | h3
  · rw [h3]
  · exact (fid_lt_fid_lam (symb_pos hk₀ 0) hl₀ h3).le

/-- **Geometric decay for the weights of the paper**, `k_i > 1`. The value `σ̂(0)` is `π` at `k = 1`
and smaller for `k > 1`, so the factor for each level is at most `π / (π + λ₀)`, where `λ₀` is a
lower bound of the `λ_i`. For finitely many levels their minimum is such a bound. -/
theorem geometric_decay_of_one_lt {lam₀ : ℝ} (hl₀ : 0 < lam₀)
    (hk : ∀ i ∈ Icc (a + 1) m, 1 < (s i).k) (hl : ∀ i ∈ Icc (a + 1) m, lam₀ ≤ (s i).lam)
    (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ 1) (ham : a ≤ m)
    (hG : IsRun s J x a m G) (hG' : IsRun s J x a m G') {δ : Signal d (s a)}
    (hδ : G' a = G a + δ) :
    ‖G' m - G m‖ ≤ (Real.pi / (Real.pi + lam₀)) ^ (m - a) * ‖δ‖ := by
  have h := (geometric_decay one_pos hl₀ (fun i hi => (hk i hi).le) hl hJ ham hG hG' hδ).1
  rwa [Real.Gamma_one_half_eq, Real.Gamma_one, div_one, Real.sq_sqrt Real.pi_pos.le, fid] at h

end

/-! ### All levels at once -/

/-- The part of the signal of level `i` that comes from the parent: `J_{i-1} G_{i-1}`, and `0` at
the broadest level. -/
noncomputable def injected {s : ℕ → Scope}
    (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1))) (G : ∀ i, Signal d (s i)) :
    ∀ i, Signal d (s i)
  | 0 => 0
  | i + 1 => J i (G i)

/-- Every level reconstructs its own signal plus the injected part. -/
lemma shadow_eq (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (x : ∀ i, Signal d (s i)) (i : ℕ) :
    shadow s J x i = (s i).vA d (x i + injected J (shadow s J x) i) := by
  cases i with
  | zero => rw [shadow, injected, add_zero]
  | succ i => rfl

/-- **Theorem 3.1(d), all levels at once.** In a hierarchy the level `i` has the parameters `s i`,
the `N i` units `g i j` with the ages `age i j`, and the injection `J`. A hierarchy of depth `D` is
the part `i ≤ D` of the sequence. At every level `i`, with the shadows that the hierarchy itself
produces: the fidelities decrease strictly, (a); every mode of the input is kept with the fidelity
`F_n` of that level, and the coefficient of the input is the Petersson-weighted combination of the
coefficients of the units plus the coefficient of the injected shadow, (a) and (c); truncation to
`r ≥ 1` modes leaves the coefficient on `ψ_0` unchanged, and `ψ_0` has the largest fidelity among
the unit profiles, (b). -/
theorem every_level (s : ℕ → Scope) (J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1)))
    (α : ℕ → ℝ) (age : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (g : ∀ i, ℕ → Signal d (s i))
    {G : ∀ i, Signal d (s i)}
    (hG : G = shadow s J fun i => (s i).combined (α i) (age i) (N i) (g i)) (i : ℕ) :
    StrictAnti (s i).F ∧
      (∀ n, coef ((s i).ψ n) (G i) = (s i).F n •
        (∑ j ∈ range (N i), (s i).weight (α i) (age i) (N i) j • coef ((s i).ψ n) (g i j) +
          coef ((s i).ψ n) (injected J G i))) ∧
      (∀ r, 1 ≤ r → coef ((s i).ψ 0) (vtrunc (s i).ψ r (G i)) = coef ((s i).ψ 0) (G i)) ∧
      ∀ φ : Profile (s i), ‖φ‖ = 1 → φ ≠ (s i).ψ 0 → φ ≠ -(s i).ψ 0 →
        (s i).fidelity φ < (s i).fidelity ((s i).ψ 0) := by
  refine ⟨(s i).fidelity_order, fun n => ?_, fun r hr => ?_, fun φ hφ h1 h2 => ?_⟩
  · subst hG
    nth_rw 1 [shadow_eq]
    rw [Scope.coef_vA, coef_add, Scope.coef_combined]
  · have := (s i).coef_zero_truncation hr (G i)
    rw [coef_sub, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨h3, h4⟩ := (s i).identity_best hφ
    rw [(s i).fidelity_mode]
    exact lt_of_le_of_ne h3 fun h5 => (h4.1 h5).elim h1 h2

end ScopedMemory
