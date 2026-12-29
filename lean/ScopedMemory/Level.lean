/-
"Scoped Spectral Memory", Section 2 and Theorem 3.1(a), (b), (c): one level of the hierarchy.

A scope is given by the weight `k`, the regularization `λ` and the log-recency span `L`. Its signals
are functions on `[-L, 0]` with values in `ℝ^d`, in the variable `t = log y`. The operator `T_PT` is
convolution by `(2 cosh((t-s)/2))^{-k}`, and the reconstruction is `A = T_PT (T_PT + λ)⁻¹`. The
eigenvalues `σ_n`, the eigenfunctions `ψ_n` and the order `σ_0 > σ_1 > ⋯ > 0` come from the library
`EichlerKernel`. This file puts them together with an injected parent shadow and with the Petersson
weights of the units.
-/
import ScopedMemory.Signals
import GroundState.Weights

namespace ScopedMemory

open MeasureTheory EichlerKernel Finset Filter
open scoped InnerProductSpace

/-! ### The scope -/

/-- The parameters `(k, λ, L)` of a scope level. The paper takes `k > 1`; here `k > 0`. -/
structure Scope where
  /-- the weight -/
  k : ℝ
  /-- the regularization -/
  lam : ℝ
  /-- the log-recency span `L = log(Y/ε)` -/
  L : ℝ
  k_pos : 0 < k
  lam_pos : 0 < lam
  L_pos : 0 < L

/-- The scalar profiles of a scope: `L²([-L, 0], dt)`. -/
abbrev Profile (s : Scope) : Type := Lp ℝ 2 (lebI (-s.L) 0)

/-- The signals of a scope: `L²([-L, 0], dt; ℝ^d)`. -/
abbrev Signal (d : ℕ) (s : Scope) : Type := Lp (Vec d) 2 (lebI (-s.L) 0)

variable (s : Scope) {d : ℕ}

lemma Scope.neg_L_lt : -s.L < 0 := neg_lt_zero.2 s.L_pos

/-- The operator `T_PT` of the scope on scalar profiles. -/
noncomputable def Scope.T : Profile s →L[ℝ] Profile s := Top s.k 0 (-s.L) 0

/-- The operator `T_PT` of the scope on signals. -/
noncomputable def Scope.vT (d : ℕ) : Signal d s →L[ℝ] Signal d s := lift s.T

/-- The reconstruction operator `A = T_PT (T_PT + λ)⁻¹` on scalar profiles. -/
noncomputable def Scope.A : Profile s →L[ℝ] Profile s := filterOp s.T s.lam

/-- The reconstruction operator `A = T_PT (T_PT + λ)⁻¹` on signals. -/
noncomputable def Scope.vA (d : ℕ) : Signal d s →L[ℝ] Signal d s := filterOp (s.vT d) s.lam

/-- The eigenvalues `σ_0 > σ_1 > ⋯ > 0` of `T_PT`. -/
noncomputable def Scope.σ (n : ℕ) : ℝ := sigma s.k 0 (-s.L) 0 n

/-- The orthonormal eigenfunctions `ψ_n` of `T_PT`. -/
noncomputable def Scope.ψ (n : ℕ) : Profile s := psi s.k 0 (-s.L) 0 n

/-- The fidelity `F_n = σ_n / (σ_n + λ)`. It is a function of `(k, λ, L)` and `n` only. -/
noncomputable def Scope.F (n : ℕ) : ℝ := fid (s.σ n) s.lam

/-- The fidelity `F(φ) = ∑ F_n ⟨ψ_n, φ⟩²` with which a profile `φ` is reconstructed. -/
noncomputable def Scope.fidelity (φ : Profile s) : ℝ := ∑' n, s.F n * ⟪s.ψ n, φ⟫_ℝ ^ 2

/-- **`T_PT` on signals is given by the integral**
`(T_PT g)(t) = ∫_{-L}^0 (2 cosh((t-s)/2))^{-k} g(s) ds`. -/
theorem Scope.vT_ae (g : Signal d s) : s.vT d g =ᵐ[lebI (-s.L) 0] fun t =>
    ∫ r in Set.Ioc (-s.L) 0, (2 * Real.cosh ((t - r) / 2)) ^ (-s.k) • g r := by
  have h := lift_intOp_ae (sqKer_aKer s.k 0 (-s.L) 0) g
  simp only [aKer_zero] at h
  exact h

/-! ### Facts from the library `EichlerKernel` -/

lemma Scope.eigenSeq : EigenSeq s.T s.σ s.ψ := eigenSeq_sigma s.k_pos s.neg_L_lt 0

lemma Scope.isCompact : IsCompactOperator s.T := Top_isCompact _ _ _ _

lemma Scope.isSymmetric : s.T.IsSymmetric := Top_isSymmetric _ _ _ _

lemma Scope.injective (u : Profile s) (h : s.T u = 0) : u = 0 := Top_injective s.k_pos s.neg_L_lt h

lemma Scope.isUnit : IsUnit (s.T + s.lam • (1 : Profile s →L[ℝ] Profile s)) :=
  s.eigenSeq.isUnit_add s.isCompact s.isSymmetric s.lam_pos

/-- `T_PT + λ` is invertible on signals, so the inverse in the definition of `A` is a true
inverse. -/
theorem Scope.isUnit_vT : IsUnit (s.vT d + s.lam • (1 : Signal d s →L[ℝ] Signal d s)) :=
  (filterOp_lift s.isUnit).1

lemma Scope.vA_eq : s.vA d = lift s.A := (filterOp_lift s.isUnit).2

lemma Scope.F_pos (n : ℕ) : 0 < s.F n := fid_pos (s.eigenSeq.pos n) s.lam_pos

lemma Scope.F_lt_one (n : ℕ) : s.F n < 1 := fid_lt_one (s.eigenSeq.pos n) s.lam_pos

lemma Scope.norm_psi (n : ℕ) : ‖s.ψ n‖ = 1 := s.eigenSeq.orth.1 n

/-- The norm of the reconstruction operator on profiles is `F_0`. -/
lemma Scope.norm_A : ‖s.A‖ = s.F 0 :=
  s.eigenSeq.norm_filterOp s.isCompact s.isSymmetric s.injective s.lam_pos

/-- **The reconstruction operator is a contraction with the factor `F_0`.** -/
theorem Scope.norm_vA_le (g : Signal d s) : ‖s.vA d g‖ ≤ s.F 0 * ‖g‖ := by
  rw [vA_eq, ← norm_A]; exact norm_lift_apply_le _ _

/-- `A (ψ_n v) = F_n ψ_n v`: the content `v` in mode `n` is multiplied by `F_n`. -/
theorem Scope.vA_mode (n : ℕ) (v : Vec d) :
    s.vA d (tensor v (s.ψ n)) = s.F n • tensor v (s.ψ n) := by
  rw [vA_eq, lift_tensor, A, s.eigenSeq.filterOp_apply s.isCompact s.isSymmetric s.lam_pos,
    map_smul]
  rfl

/-- The reconstruction multiplies the coefficient on `ψ_n` by `F_n`. -/
theorem Scope.coef_vA (n : ℕ) (g : Signal d s) :
    coef (s.ψ n) (s.vA d g) = s.F n • coef (s.ψ n) g := by
  rw [vA_eq, A, coef_lift_filterOp s.eigenSeq s.isCompact s.isSymmetric s.lam_pos]
  rfl

/-- The norm of the reconstruction operator on signals is `F_0`. -/
theorem Scope.norm_vA (hd : d ≠ 0) : ‖s.vA d‖ = s.F 0 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (s.F_pos 0).le s.norm_vA_le) ?_
  have h1 := (s.vA d).le_opNorm
    (tensor (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1) (s.ψ 0))
  rw [vA_mode, norm_smul, norm_tensor, norm_psi, Real.norm_of_nonneg (s.F_pos 0).le] at h1
  simpa using h1

/-! ### Theorem 3.1(a) -/

/-- The reconstruction `A (x + J G)` at a level with the signal `x` of its own units and the
injected parent shadow `G`. -/
noncomputable def Scope.recon {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (x : Signal d s) (G : P) : Signal d s := s.vA d (x + J G)

/-- **Theorem 3.1(a), the order**: `F_0 > F_1 > F_2 > ⋯` for every `(k, λ, L)`. -/
theorem Scope.fidelity_order : StrictAnti s.F := fidelity_hierarchy s.k_pos s.neg_L_lt 0 s.lam_pos

/-- **Theorem 3.1(a), independence of the injected shadow.** Whatever the signal `x`, the injection
`J` and the parent shadow `G` are, the coefficient on `ψ_n` of the reconstruction is `F_n` times the
coefficient of the input, with the same number `F_n = F_n(k, λ, L)`. -/
theorem Scope.coef_recon {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (x : Signal d s) (G : P) (n : ℕ) :
    coef (s.ψ n) (s.recon J x G) = s.F n • coef (s.ψ n) (x + J G) := s.coef_vA n _

/-- **Two scopes under one parent** (Section 7.2). With the same parameters and the same injected
shadow, the coefficients of the two reconstructions differ by `F_n` times the difference of the
coefficients of the scopes' own signals `x` and `x'`. -/
theorem Scope.coef_recon_sub {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (x x' : Signal d s) (G : P) (n : ℕ) :
    coef (s.ψ n) (s.recon J x G) - coef (s.ψ n) (s.recon J x' G) =
      s.F n • (coef (s.ψ n) x - coef (s.ψ n) x') := by
  rw [coef_recon, coef_recon, coef_add, coef_add, ← smul_sub, add_sub_add_right_eq_sub]

/-- **Theorem 3.1(a), dependence on `(k, λ, L)` only.** For any interval of length `L` and any
complete list of eigenvalues and eigenfunctions of `T_PT` on it the fidelities are the numbers
`F_n`. -/
theorem Scope.fidelity_unique {a b : ℝ} (hab : b - a = s.L) {σ' : ℕ → ℝ}
    {ψ' : ℕ → Lp ℝ 2 (lebI a b)} (h : EigenSeq (Top s.k 0 a b) σ' ψ') (n : ℕ) :
    fid (σ' n) s.lam = s.F n := by
  have h1 : a < b := by have := s.L_pos; linarith
  rw [sigma_unique s.k_pos h1 h, sigma_zero_eq s.k_pos h1, hab, F, σ,
    sigma_zero_eq s.k_pos s.neg_L_lt, zero_sub, neg_neg]

/-! ### Theorem 3.1(b) -/

/-- **Theorem 3.1(b), truncation.** If `r ≥ 1` modes are retained, the truncation error of a signal
has the coefficient `0` on `ψ_0`. -/
theorem Scope.coef_zero_truncation {r : ℕ} (hr : 1 ≤ r) (g : Signal d s) :
    coef (s.ψ 0) (g - vtrunc s.ψ r g) = 0 := by
  rw [coef_sub, coef_vtrunc s.eigenSeq, ite_eq_left (Nat.lt_of_succ_le hr), sub_self]

/-- The fidelity of a profile is the quadratic form of the reconstruction operator. -/
theorem Scope.fidelity_eq (φ : Profile s) : s.fidelity φ = ⟪s.A φ, φ⟫_ℝ :=
  s.eigenSeq.fidelity_eq s.isCompact s.isSymmetric s.injective s.lam_pos φ

theorem Scope.fidelity_mode (n : ℕ) : s.fidelity (s.ψ n) = s.F n := s.eigenSeq.fidelity_mode n

/-- **Theorem 3.1(b), identity is kept best.** Among all unit profiles `ψ_0` has the largest
fidelity `F_0`, and only `ψ_0` and `-ψ_0` reach it. -/
theorem Scope.identity_best {φ : Profile s} (hφ : ‖φ‖ = 1) :
    s.fidelity φ ≤ s.F 0 ∧ (s.fidelity φ = s.F 0 ↔ φ = s.ψ 0 ∨ φ = -s.ψ 0) :=
  ⟨s.eigenSeq.fidelity_le s.isCompact s.isSymmetric s.injective s.lam_pos hφ,
    s.eigenSeq.fidelity_eq_iff s.isCompact s.isSymmetric s.injective s.lam_pos
      (sigma_strictAnti s.k_pos s.neg_L_lt 0 Nat.zero_lt_one) hφ⟩

/-- `⟨A g, g⟩ = ∑ F_n ‖c_n‖²` for a signal with the coefficients `c_n ∈ ℝ^d`. -/
theorem Scope.hasSum_fidelity (g : Signal d s) :
    HasSum (fun n => s.F n * ‖coef (s.ψ n) g‖ ^ 2) ⟪s.vA d g, g⟫_ℝ := by
  rw [inner_eq_sum, vA_eq]
  simp only [EuclideanSpace.norm_sq_eq, coef_apply, Real.norm_eq_abs, sq_abs, comp_lift, mul_sum]
  exact hasSum_sum fun i _ => s.eigenSeq.hasSum_fidelity s.isCompact s.isSymmetric s.injective
    s.lam_pos (comp i g)

/-- **Theorem 3.1(b) for signals with values in `ℝ^d`.** A unit signal `g` is reconstructed with a
fidelity `⟨A g, g⟩ ≤ F_0`, and with equality only for `g(t) = ψ_0(t) v` with a fixed `v`. -/
theorem Scope.identity_best_signal {g : Signal d s} (hg : ‖g‖ = 1) :
    ⟪s.vA d g, g⟫_ℝ ≤ s.F 0 ∧
      (⟪s.vA d g, g⟫_ℝ = s.F 0 ↔ ∃ v : Vec d, ‖v‖ = 1 ∧ g = tensor v (s.ψ 0)) := by
  have h1 := (hasSum_norm_coef_sq s.eigenSeq s.isCompact s.injective g).mul_left (s.F 0)
  rw [hg, one_pow, mul_one] at h1
  have h2 := s.hasSum_fidelity g
  have h3 : ∀ n, s.F n * ‖coef (s.ψ n) g‖ ^ 2 ≤ s.F 0 * ‖coef (s.ψ n) g‖ ^ 2 := fun n =>
    mul_le_mul_of_nonneg_right (s.fidelity_order.antitone (Nat.zero_le n)) (sq_nonneg _)
  refine ⟨hasSum_le h3 h2 h1, fun he => ?_, ?_⟩
  · rw [he] at h2
    have h4 := h1.sub h2
    rw [sub_self] at h4
    have h5 := (hasSum_zero_iff_of_nonneg fun n => sub_nonneg.2 (h3 n)).1 h4
    have h6 : ∀ n, n ≠ 0 → coef (s.ψ n) g = 0 := by
      intro n hn
      have h7 := congrFun h5 n
      simp only [Pi.zero_apply] at h7
      rw [← sub_mul] at h7
      have h8 := sub_pos.2 (s.fidelity_order (Nat.pos_of_ne_zero hn))
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h7).resolve_left h8.ne'))
    have h7 : g = tensor (coef (s.ψ 0) g) (s.ψ 0) := by
      refine eq_of_coef_eq s.eigenSeq s.isCompact s.injective fun n => ?_
      rw [coef_tensor, s.eigenSeq.inner_eq]
      split_ifs with hn
      · rw [hn, one_smul]
      · rw [h6 n hn, zero_smul]
    refine ⟨_, ?_, h7⟩
    have h8 := congrArg norm h7
    rwa [hg, norm_tensor, norm_psi, mul_one, eq_comm] at h8
  · rintro ⟨v, hv, rfl⟩
    rw [vA_mode, real_inner_smul_left, real_inner_self_eq_norm_sq, hg]
    ring

/-! ### Theorem 3.1(c) -/

/-- The normalized Petersson weight of the unit `j` among `N` units. The recency of a unit is
`y_j = e^{-α (t_now - t_j)}`, `age j` is `t_now - t_j`, and the weight is
`w_j = y_j^{2-k} / ∑_i y_i^{2-k}`. -/
noncomputable def Scope.weight (α : ℝ) (age : ℕ → ℝ) (N j : ℕ) : ℝ :=
  GroundState.weight (fun i => Real.exp (-(α * age i)) ^ (2 - s.k)) N j

/-- The combined signal `∑_j w_j g_j` of the units of a scope. -/
noncomputable def Scope.combined (α : ℝ) (age : ℕ → ℝ) (N : ℕ) (g : ℕ → Signal d s) : Signal d s :=
  ∑ j ∈ range N, s.weight α age N j • g j

lemma Scope.sum_petersson_pos (α : ℝ) (age : ℕ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    0 < ∑ i ∈ range N, Real.exp (-(α * age i)) ^ (2 - s.k) :=
  sum_pos (fun _ _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) (nonempty_range_iff.2 hN)

/-- The weights are positive and add up to `1`. -/
theorem Scope.weight_spec (α : ℝ) (age : ℕ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    (∀ j, 0 < s.weight α age N j) ∧ ∑ j ∈ range N, s.weight α age N j = 1 :=
  ⟨fun _ => div_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) (s.sum_petersson_pos α age hN),
    GroundState.sum_weight (s.sum_petersson_pos α age hN).ne'⟩

/-- **Theorem 3.1(c), linearity.** The coefficients of the combined signal are the
Petersson-weighted combinations of the coefficients of the units,
`c_n^combined = ∑_j w_j c_n^(j)`, for every mode `n`. -/
theorem Scope.coef_combined (α : ℝ) (age : ℕ → ℝ) (N : ℕ) (g : ℕ → Signal d s) (n : ℕ) :
    coef (s.ψ n) (s.combined α age N g) =
      ∑ j ∈ range N, s.weight α age N j • coef (s.ψ n) (g j) := by
  simp only [combined, coef_sum, coef_smul]

end ScopedMemory
