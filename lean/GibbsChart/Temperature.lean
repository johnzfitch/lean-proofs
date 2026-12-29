/-
"Softmax Beyond the Simplex", Section 5: shift invariance characterizes the Gibbs temperature family
(Theorem 5.1), the calibration at the barycenter (Corollary 5.2) and the order-preserving branch
(Corollary 5.3). The first part gives the derivative of `Γ_J` and the gradient of `Ψ_J`.
-/
import GibbsChart.Chart
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.Instances.RealVectorSpace

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {ι : Type*} [Fintype ι]

/-! ### The derivatives of `Ψ_J` and `Γ_J` -/

variable [TraceForm J]

omit [FiniteDimensional ℝ J] in
lemma Frame.inner_e_c (F : Frame J ι) (i : ι) : ⟪(e : J), F.c i⟫_ℝ = 1 := by
  rw [real_inner_comm]; exact (F.prim i).tr

lemma Frame.tr_mult [LinearOrder ι] (F : Frame J ι) (m : ι → ι → ℝ) (h : J) :
    tr (F.mult m h) = ∑ i, m i i * ⟪h, F.c i⟫_ℝ := by
  rw [tr, real_inner_comm, F.inner_mult, sum_eq_zero (s := univ (α := Pair ι)) fun p _ => by
    rw [← F.diag_one, Frame.diag, map_sum]
    simp only [map_smul, F.proj_c p.ne, smul_zero, sum_const_zero, inner_zero_left, mul_zero],
    add_zero]
  exact sum_congr rfl fun i _ => by rw [F.inner_e_c, one_mul]

/-- `tr (D exp_J(x) h) = ⟨exp_J x, h⟩`. -/
lemma tr_fderiv_jexp (x h : J) : tr (fderiv ℝ jexp x h) = ⟪jexp x, h⟫_ℝ := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  have h1 : fderiv ℝ jexp (F.diag a) h = F.mult (fun i j => ddExp (a i) (a j)) h :=
    LinearMap.congr_fun (fderiv_jexp F a) h
  rw [h1, F.tr_mult, jexp_diag, F.inner_diag_right]
  exact sum_congr rfl fun i _ => by rw [ddExp_self, real_inner_comm]

lemma fderiv_jexp_zero : fderiv ℝ (jexp (J := J)) 0 = ContinuousLinearMap.id ℝ J := by
  obtain ⟨n, F, a, h0⟩ := exists_frame (0 : J)
  have h2 : (0 : J) = F.diag fun _ => 0 := by rw [F.diag_const, zero_smul]
  refine ContinuousLinearMap.coe_inj.1 ?_
  rw [h2, fderiv_jexp F]
  refine Eq.trans ?_ F.mult_one
  congr 1; funext i j; rw [ddExp_self, Real.exp_zero]

variable [Nontrivial J]

/-- `∇Ψ_J(x) = Γ_J(x)`, as a Fréchet derivative. -/
theorem hasFDerivAt_logPart (x : J) : HasFDerivAt (logPart J) (innerSL ℝ (gibbs x)) x := by
  have h1 : HasFDerivAt (fun x : J => tr (jexp x))
      ((LinearMap.toContinuousLinearMap (trL J)).comp (fderiv ℝ jexp x)) x :=
    (LinearMap.toContinuousLinearMap (trL J)).hasFDerivAt.comp x (hasFDerivAt_jexp' x)
  have h2 := h1.log (tr_jexp_pos x).ne'
  refine h2.congr_fderiv ?_
  ext h
  change (tr (jexp x))⁻¹ • tr (fderiv ℝ jexp x h) = ⟪gibbs x, h⟫_ℝ
  rw [tr_fderiv_jexp, gibbs, normalize, inner_smul_left]; rfl

/-- The derivative of the Gibbs chart. -/
theorem fderiv_gibbs (x h : J) :
    fderiv ℝ gibbs x h =
      (tr (jexp x))⁻¹ • fderiv ℝ jexp x h - ⟪gibbs x, h⟫_ℝ • gibbs x := by
  have h0 := (tr_jexp_pos x).ne'
  have h1 : HasFDerivAt (fun x : J => tr (jexp x))
      ((LinearMap.toContinuousLinearMap (trL J)).comp (fderiv ℝ jexp x)) x :=
    (LinearMap.toContinuousLinearMap (trL J)).hasFDerivAt.comp x (hasFDerivAt_jexp' x)
  have h5 : HasFDerivAt (fun x : J => (tr (jexp x))⁻¹) _ x :=
    (hasDerivAt_inv h0).comp_hasFDerivAt x h1
  have h2 := h5.fun_smul (hasFDerivAt_jexp' x)
  have h3 : fderiv ℝ (gibbs (J := J)) x h = _ := DFunLike.congr_fun h2.fderiv h
  rw [h3]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  have h4 : ((LinearMap.toContinuousLinearMap (trL J)).comp (fderiv ℝ jexp x)) h =
      ⟪jexp x, h⟫_ℝ := tr_fderiv_jexp x h
  rw [h4, gibbs, normalize, inner_smul_left, smul_smul, sub_eq_add_neg, ← neg_smul, smul_eq_mul]
  congr 2
  simp only [conj_trivial]
  field_simp

lemma hasFDerivAt_gibbs (x : J) : HasFDerivAt (gibbs (J := J)) (fderiv ℝ gibbs x) x :=
  (analyticAt_gibbs x).differentiableAt.hasFDerivAt

omit [TraceForm J] [Nontrivial J] in
@[simp] lemma jexp_zero' : jexp (0 : J) = e := jexp_zero

omit [Nontrivial J] in
lemma gibbs_zero : gibbs (0 : J) = (rank J : ℝ)⁻¹ • e := by
  rw [gibbs, normalize, jexp_zero, tr_e]

/-! ### Theorem 5.1 -/

/-- The separable spectral normalizer `N_{φ,J}(x) = φ_J(x) / tr φ_J(x)`. -/
noncomputable def sepNorm (φ : ℝ → ℝ) (x : J) : J := normalize (jfun φ x)

omit [Nontrivial J] in
lemma sepNorm_diag (φ : ℝ → ℝ) (F : Frame J ι) (a : ι → ℝ) :
    sepNorm φ (F.diag a) = (∑ i, φ (a i))⁻¹ • F.diag fun i => φ (a i) := by
  rw [sepNorm, normalize, jfun_diag, F.tr_diag]

omit [Nontrivial J] in
omit [TraceForm J] in
lemma sepNorm_exp (C : ℝ) (hC : C ≠ 0) (β : ℝ) (x : J) :
    sepNorm (fun s => C * Real.exp (β * s)) x = gibbs (β • x) := by
  rw [gibbs, jexp_eq_jfun, jfun_smul_apply, sepNorm,
    show (fun s => C * Real.exp (β * s)) = C • fun s => Real.exp (β * s) from rfl, jfun_smul,
    normalize, normalize, tr_smul, smul_smul]
  congr 1
  field_simp

omit [Nontrivial J] in
lemma exists_two_indices (hr : 2 ≤ rank J) :
    ∃ (n : ℕ) (_ : Frame J (Fin n)) (i j : Fin n), i ≠ j := by
  obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
  exact ⟨_, F, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩

omit [Nontrivial J] in
/-- Theorem 5.1. Let `J` have rank at least 2 and let `φ : ℝ → ℝ` be continuous and positive. If the
separable normalizer `N_{φ,J}` is invariant under `x ↦ x + a e`, then `φ(s) = C e^{β s}` with
`C > 0`, and `N_{φ,J} = Γ_J(β ·)`. -/
theorem shift_invariance_forces_gibbs (hr : 2 ≤ rank J) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hφ : ∀ s, 0 < φ s) (hinv : ∀ (x : J) (a : ℝ), sepNorm φ (x + a • e) = sepNorm φ x) :
    ∃ C > 0, ∃ β : ℝ, (∀ s, φ s = C * Real.exp (β * s)) ∧
      ∀ x : J, sepNorm φ x = gibbs (β • x) := by
  classical
  obtain ⟨n, F, i, j, hij⟩ := exists_two_indices hr
  have : Nonempty (Fin n) := ⟨i⟩
  -- the ratio identity
  have hratio : ∀ s t a, φ (s + a) * φ t = φ s * φ (t + a) := fun s t a => by
    let u : Fin n → ℝ := fun k => if k = i then s else if k = j then t else 0
    have hS : ∀ v : Fin n → ℝ, 0 < ∑ k, φ (v k) := fun v =>
      sum_pos (fun _ _ => hφ _) univ_nonempty
    have h1 := hinv (F.diag u) a
    rw [← F.diag_const, ← F.diag_add, sepNorm_diag, sepNorm_diag] at h1
    have h2 : ∀ k, (∑ l, φ (u l + a))⁻¹ * φ (u k + a) = (∑ l, φ (u l))⁻¹ * φ (u k) := fun k => by
      have := congrArg (fun y => ⟪y, F.c k⟫_ℝ) h1
      simpa [inner_smul_left, F.inner_diag_c] using this
    have hi := h2 i
    have hj := h2 j
    have ui : u i = s := by simp [u]
    have uj : u j = t := by simp [u, hij.symm]
    rw [ui] at hi; rw [uj] at hj
    have e1 := (hS fun l => u l + a).ne'
    have e2 := (hS u).ne'
    field_simp at hi hj
    have e3 : (∑ l, φ (u l)) * (φ (s + a) * φ t) = (∑ l, φ (u l)) * (φ s * φ (t + a)) := by
      linear_combination φ t * hi - φ s * hj
    exact mul_left_cancel₀ e2 e3
  -- the logarithm is additive and continuous, hence linear
  let g : ℝ →+ ℝ :=
    { toFun := fun s => Real.log (φ s) - Real.log (φ 0)
      map_zero' := sub_self _
      map_add' := fun s a => by
        have h := congrArg Real.log (hratio s 0 a)
        rw [Real.log_mul (hφ _).ne' (hφ _).ne', Real.log_mul (hφ _).ne' (hφ _).ne', zero_add] at h
        linarith }
  have hg : Continuous g := (hc.log fun s => (hφ s).ne').sub continuous_const
  have hlin : ∀ s, g s = g 1 * s := fun s => by
    have := map_real_smul g hg s 1
    simpa [mul_comm] using this
  have hform : ∀ s, φ s = φ 0 * Real.exp (g 1 * s) := fun s => by
    have h : Real.log (φ s) = Real.log (φ 0) + g 1 * s := by
      have : Real.log (φ s) - Real.log (φ 0) = g 1 * s := hlin s
      linarith
    rw [← Real.exp_log (hφ s), h, Real.exp_add, Real.exp_log (hφ 0)]
  refine ⟨φ 0, hφ 0, g 1, hform, fun x => ?_⟩
  rw [← sepNorm_exp (φ 0) (hφ 0).ne' (g 1) x, ← funext hform]

omit [Nontrivial J] in
omit [TraceForm J] in
/-- Theorem 5.1, the converse: every `β` occurs, and the constant `C` is invisible. -/
theorem gibbs_family_shift_invariant (β : ℝ) {C : ℝ} (hC : 0 < C) :
    Continuous (fun s => C * Real.exp (β * s)) ∧ (∀ s, 0 < C * Real.exp (β * s)) ∧
      (∀ x : J, sepNorm (fun s => C * Real.exp (β * s)) x = gibbs (β • x)) ∧
      ∀ (x : J) (a : ℝ), sepNorm (fun s => C * Real.exp (β * s)) (x + a • e) =
        sepNorm (fun s => C * Real.exp (β * s)) x := by
  refine ⟨by fun_prop, fun s => mul_pos hC (Real.exp_pos _), sepNorm_exp C hC.ne' β,
    fun x a => ?_⟩
  rw [sepNorm_exp C hC.ne', sepNorm_exp C hC.ne', smul_add, smul_smul, gibbs_add_smul_e]

/-! ### Corollary 5.2 -/

/-- Corollary 5.2: `DΓ_J(0)[h] = h / r` for `h ∈ J₀`. -/
theorem fderiv_gibbs_zero {h : J} (hh : tr h = 0) :
    fderiv ℝ gibbs (0 : J) h = (1 / rank J : ℝ) • h := by
  rw [fderiv_gibbs, fderiv_jexp_zero, jexp_zero, tr_e, gibbs_zero, inner_smul_left,
    real_inner_comm, show ⟪h, (e : J)⟫_ℝ = 0 from hh, mul_zero, zero_smul, sub_zero, one_div]
  rfl

/-- The curve `t ↦ Γ_J(β t h)` has velocity `(β / r) h` at `t = 0`. -/
lemma hasDerivAt_gibbs_smul (β : ℝ) {h : J} (hh : tr h = 0) :
    HasDerivAt (fun t : ℝ => gibbs (β • t • h)) ((β / rank J : ℝ) • h) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => β • t • h) (β • h) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const h
    rw [one_smul] at h0; exact h0.const_smul β
  have h2 : HasFDerivAt (gibbs (J := J)) (fderiv ℝ gibbs 0) (β • (0 : ℝ) • h) := by
    rw [zero_smul, smul_zero]; exact hasFDerivAt_gibbs 0
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  rw [map_smul, fderiv_gibbs_zero hh, smul_smul, mul_one_div] at h3
  exact h3

/-- Corollary 5.2: `D(Γ_J(β ·))(0)[h] = (β / r) h` for `h ∈ J₀`. -/
theorem fderiv_gibbs_smul_zero (β : ℝ) {h : J} (hh : tr h = 0) :
    fderiv ℝ (fun x : J => gibbs (β • x)) 0 h = (β / rank J : ℝ) • h := by
  have h1 : HasFDerivAt (fun x : J => β • x) (β • ContinuousLinearMap.id ℝ J) 0 :=
    (hasFDerivAt_id (0 : J)).const_smul β
  have h2 : HasFDerivAt (gibbs (J := J)) (fderiv ℝ gibbs 0) (β • (0 : J)) := by
    rw [smul_zero]; exact hasFDerivAt_gibbs 0
  have h3 : HasFDerivAt (fun x : J => gibbs (β • x)) _ 0 := h2.comp (0 : J) h1
  rw [h3.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, fderiv_gibbs_zero hh, smul_smul, mul_one_div]

omit [Nontrivial J] in
lemma nontrivial_of_rank (hr : 2 ≤ rank J) : Nontrivial J := by
  obtain ⟨n, F, i, j, hij⟩ := exists_two_indices hr
  exact ⟨F.c i, 0, (F.prim i).ne_zero⟩

omit [Nontrivial J] in
/-- Corollary 5.2, calibration: a separable normalizer that satisfies the hypotheses of Theorem 5.1
and `D N(0) = (1/r) id` on `J₀` is `Γ_J`. Only the directional derivatives at `0` are used. -/
theorem calibration (hr : 2 ≤ rank J) {φ : ℝ → ℝ} (hc : Continuous φ) (hφ : ∀ s, 0 < φ s)
    (hinv : ∀ (x : J) (a : ℝ), sepNorm φ (x + a • e) = sepNorm φ x)
    (hcal : ∀ h : J, tr h = 0 →
      HasDerivAt (fun t : ℝ => sepNorm φ (t • h)) ((1 / rank J : ℝ) • h) 0) :
    (∃ C > 0, ∀ s, φ s = C * Real.exp s) ∧ ∀ x : J, sepNorm φ x = gibbs x := by
  have := nontrivial_of_rank hr
  obtain ⟨C, hC, β, h1, h2⟩ := shift_invariance_forces_gibbs hr hc hφ hinv
  obtain ⟨n, F, i, j, hij⟩ := exists_two_indices hr
  have htr : tr (F.c i - F.c j) = 0 := by rw [tr_sub, (F.prim i).tr, (F.prim j).tr, sub_self]
  have h3 := hcal _ htr
  simp only [h2] at h3
  have h4 := h3.unique (hasDerivAt_gibbs_smul β htr)
  have h5 := congrArg (fun y => ⟪y, F.c i⟫_ℝ) h4
  simp only [inner_smul_left, inner_sub_left, (F.prim i).inner_self] at h5
  rw [F.inner_c hij.symm] at h5
  have hr0 : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
  have hβ : β = 1 := by
    simp only [conj_trivial, sub_zero, mul_one] at h5
    field_simp at h5; exact h5.symm
  subst hβ
  exact ⟨⟨C, hC, fun s => by rw [h1, one_mul]⟩, fun x => by rw [h2, one_smul]⟩

/-! ### Corollary 5.3 -/

omit [Nontrivial J] in
/-- Corollary 5.3: for `β = 0` the map is constant with value `e / r`. -/
theorem gibbs_smul_zero (x : J) : gibbs ((0 : ℝ) • x) = (rank J : ℝ)⁻¹ • e := by
  rw [zero_smul, gibbs_zero]

omit [Nontrivial J] in
/-- Corollary 5.3: in rank at least 2 the map `Γ_J(β ·)` is nonconstant if and only if `β ≠ 0`, if
and only if it maps `J` onto the open state space. -/
theorem gibbs_smul_surjective_iff (hr : 2 ≤ rank J) (β : ℝ) :
    ((¬ ∃ p : J, ∀ x : J, gibbs (β • x) = p) ↔ β ≠ 0) ∧
      ((Set.range fun x : J => gibbs (β • x)) = stateO J ↔ β ≠ 0) := by
  have := nontrivial_of_rank hr
  obtain ⟨n, F, i, j, hij⟩ := exists_two_indices hr
  have hne : gibbs (F.c i) ≠ gibbs (0 : J) := fun h => by
    obtain ⟨a, ha⟩ := gibbs_eq_iff.1 h.symm
    rw [zero_add] at ha
    have h1 := congrArg (fun y => ⟪y, F.c i⟫_ℝ) ha
    have h2 := congrArg (fun y => ⟪y, F.c j⟫_ℝ) ha
    simp only [inner_smul_left, F.inner_e_c, F.inner_c hij, (F.prim i).inner_self, conj_trivial,
      mul_one] at h1 h2
    rw [← h1] at h2; exact zero_ne_one h2
  have hsurj : β ≠ 0 → (Set.range fun x : J => gibbs (β • x)) = stateO J := fun hβ => by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x => gibbs_mem_stateO _) fun p hp => ?_
    exact ⟨β⁻¹ • gibbsInv p, by
      change gibbs (β • β⁻¹ • gibbsInv p) = p
      rw [smul_smul, mul_inv_cancel₀ hβ, one_smul, gibbs_gibbsInv hp]⟩
  have hconst : β = 0 → ∃ p : J, ∀ x : J, gibbs (β • x) = p := fun h =>
    ⟨_, fun x => by rw [h, gibbs_smul_zero]⟩
  have hnc : (Set.range fun x : J => gibbs (β • x)) = stateO J →
      ¬ ∃ p : J, ∀ x : J, gibbs (β • x) = p := fun h ⟨p, hp⟩ => by
    have h1 : ∀ q ∈ stateO J, q = p := fun q hq => by
      rw [← h] at hq; obtain ⟨x, rfl⟩ := hq; exact hp x
    exact hne ((h1 _ (gibbs_mem_stateO _)).trans (h1 _ (gibbs_mem_stateO _)).symm)
  exact ⟨⟨fun h h0 => h (hconst h0), fun h => hnc (hsurj h)⟩,
    ⟨fun h h0 => hnc h (hconst h0), hsurj⟩⟩

omit [Nontrivial J] in
/-- The weight of `Γ_J(β ∑ λ_k c_k)` on `c_i`. -/
lemma inner_gibbs_smul_c (F : Frame J ι) (β : ℝ) (a : ι → ℝ) (i : ι) :
    ⟪gibbs (β • F.diag a), F.c i⟫_ℝ = Real.exp (β * a i) / ∑ k, Real.exp (β * a k) := by
  rw [← F.diag_smul, gibbs_diag, F.inner_diag_c]; rfl

omit [Nontrivial J] in
/-- Corollary 5.3: `Γ_J(β ·)` strictly preserves the order of the scores if and only if `β > 0`. -/
theorem gibbs_smul_order_iff (hr : 2 ≤ rank J) (β : ℝ) :
    (∀ (n : ℕ) (F : Frame J (Fin n)) (a : Fin n → ℝ) (i j : Fin n), a i < a j →
      ⟪gibbs (β • F.diag a), F.c i⟫_ℝ < ⟪gibbs (β • F.diag a), F.c j⟫_ℝ) ↔ 0 < β := by
  classical
  have key : ∀ {n : ℕ} (F : Frame J (Fin n)) (a : Fin n → ℝ) (i j : Fin n),
      ⟪gibbs (β • F.diag a), F.c i⟫_ℝ < ⟪gibbs (β • F.diag a), F.c j⟫_ℝ ↔
        β * a i < β * a j := fun F a i j => by
    have : Nonempty (Fin _) := ⟨i⟩
    rw [inner_gibbs_smul_c, inner_gibbs_smul_c,
      div_lt_div_iff_of_pos_right (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty),
      Real.exp_lt_exp]
  constructor
  · intro h
    obtain ⟨n, F, i, j, hij⟩ := exists_two_indices hr
    have h1 := (key F _ i j).1 (h n F (fun k => if k = j then 1 else 0) i j (by simp [hij]))
    simpa [hij] using h1
  · intro hβ n F a i j h
    exact (key F a i j).2 (mul_lt_mul_of_pos_left h hβ)

omit [FiniteDimensional ℝ J] [TraceForm J] [Nontrivial J] [EuclideanJordan J]
  [InnerProductSpace ℝ J] [NormedAddCommGroup J] in
/-- Corollary 5.3, on one weight: with at least two eigenvalues, the weight on `c_i` is strictly
increasing in `λ_i` exactly when `β > 0`. -/
theorem weight_strictMono_iff [DecidableEq ι] (β : ℝ) (a : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (StrictMono fun t : ℝ => Real.exp (β * t) /
      ∑ k, Real.exp (β * Function.update a i t k)) ↔ 0 < β := by
  have h1 : ∀ t : ℝ, ∑ k, Real.exp (β * Function.update a i t k) =
      Real.exp (β * t) + ∑ k ∈ univ.erase i, Real.exp (β * a k) := fun t => by
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  have hS : 0 < ∑ k ∈ univ.erase i, Real.exp (β * a k) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨j, mem_erase.2 ⟨hij.symm, mem_univ j⟩⟩
  have key : ∀ s t : ℝ, Real.exp (β * s) / ∑ k, Real.exp (β * Function.update a i s k) <
      Real.exp (β * t) / ∑ k, Real.exp (β * Function.update a i t k) ↔ β * s < β * t :=
    fun s t => by
      have hs := Real.exp_pos (β * s)
      have ht := Real.exp_pos (β * t)
      rw [← Real.exp_lt_exp (x := β * s), h1, h1, div_lt_div_iff₀ (by positivity) (by positivity)]
      constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    have := (key 0 1).1 (h one_pos)
    simpa using this
  · intro hβ s t hst
    exact (key s t).2 (mul_lt_mul_of_pos_left hst hβ)

end GibbsChart
