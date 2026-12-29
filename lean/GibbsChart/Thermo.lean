/-
"Softmax Beyond the Simplex", Section 6: the thermodynamic form (Corollary 6.6) and the
zero-temperature limits (Corollary 6.7).
-/
import GibbsChart.Variational
import GibbsChart.Softmax

namespace GibbsChart

open scoped InnerProductSpace
open Finset Filter Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {ι : Type*} [Fintype ι]

/-! ### Corollary 6.6 -/

section thermo
variable [TraceForm J]

/-- The state `ρ_{β,H} = Γ_J(-β H)`. -/
noncomputable def rho (β : ℝ) (H : J) : J := gibbs (-β • H)

/-- The variance `⟨H∘H, ρ⟩ - ⟨H, ρ⟩²`. -/
noncomputable def variance (ρ H : J) : ℝ := ⟪H ∘ⱼ H, ρ⟫_ℝ - ⟪H, ρ⟫_ℝ ^ 2

/-- The Massieu potential `A(β) = Ψ_J(-β H)`. -/
noncomputable def massieu (H : J) (β : ℝ) : ℝ := logPart J (-β • H)

/-- The Helmholtz free energy `-A(β) / β`. -/
noncomputable def freeEnergy (H : J) (β : ℝ) : ℝ := -β⁻¹ * massieu H β

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma variance_eq {ρ : J} (h : tr ρ = 1) (H : J) :
    variance ρ H = ⟪(H - ⟪H, ρ⟫_ℝ • e) ∘ⱼ (H - ⟪H, ρ⟫_ℝ • e), ρ⟫_ℝ := by
  have h1 : ⟪(e : J), ρ⟫_ℝ = 1 := by rw [real_inner_comm]; exact h
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, e_jmul, jmul_e,
    inner_sub_left, inner_smul_left, h1, conj_trivial, variance]
  ring

/-- The variance in a state is nonnegative. -/
lemma variance_nonneg {ρ : J} (h : ρ ∈ state J) (H : J) : 0 ≤ variance ρ H := by
  rw [variance_eq h.2]; exact inner_nonneg_of_cone (sq_mem_cone _) h.1

variable [Nontrivial J]

/-- Corollary 6.6: `ρ_{β,H}` is the unique maximizer of `S_J(p) - β ⟨H, p⟩` over the closed state
space, for every real `β`. -/
theorem rho_argmax (β : ℝ) (H : J) :
    rho β H ∈ state J ∧ ∀ p ∈ state J,
      entropy p - β * ⟪H, p⟫_ℝ ≤ entropy (rho β H) - β * ⟪H, rho β H⟫_ℝ ∧
      (entropy p - β * ⟪H, p⟫_ℝ = entropy (rho β H) - β * ⟪H, rho β H⟫_ℝ ↔ p = rho β H) := by
  have hρ := gibbs_mem_state (-β • H)
  have h0 := (inner_sub_eta_le (-β • H) hρ).2.2 rfl
  have hr : ∀ p : J, entropy p - β * ⟪H, p⟫_ℝ = ⟪-β • H, p⟫_ℝ - eta p := fun p => by
    rw [inner_smul_left, entropy, conj_trivial]; ring
  refine ⟨hρ, fun p hp => ?_⟩
  rw [hr, hr, rho, h0]
  exact inner_sub_eta_le _ hp

omit [EuclideanJordan J] [FiniteDimensional ℝ J] [TraceForm J] [Nontrivial J] in
lemma hasDerivAt_neg_smul (H : J) (β : ℝ) : HasDerivAt (fun β : ℝ => -β • H) (-H) β := by
  have h : HasDerivAt (fun β : ℝ => -β • H) (-(1 : ℝ) • H) β :=
    (hasDerivAt_id β).neg.smul_const H
  rwa [neg_one_smul] at h

/-- Corollary 6.6: `-A'(β) = ⟨H, ρ_{β,H}⟩`. -/
theorem hasDerivAt_massieu (H : J) (β : ℝ) :
    HasDerivAt (massieu H) (-⟪H, rho β H⟫_ℝ) β := by
  have h := (hasFDerivAt_logPart (-β • H)).comp_hasDerivAt β (hasDerivAt_neg_smul H β)
  refine h.congr_deriv ?_
  change ⟪gibbs (-β • H), -H⟫_ℝ = _
  rw [inner_neg_right, real_inner_comm]; rfl

omit [Nontrivial J] in
/-- `⟨h, DΓ_J(x) h⟩` is the variance of `h` when `x` and `h` are diagonal in one frame. -/
lemma inner_fderiv_gibbs_diag [Nontrivial J] (F : Frame J ι) (a h : ι → ℝ) :
    ⟪F.diag h, fderiv ℝ gibbs (F.diag a) (F.diag h)⟫_ℝ =
      variance (gibbs (F.diag a)) (F.diag h) := by
  classical
  have h1 : fderiv ℝ jexp (F.diag a) (F.diag h) = F.diag fun i => Real.exp (a i) * h i := by
    rw [F.diag_def h, map_sum, F.diag_def fun i => Real.exp (a i) * h i]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, fderiv_jexp_c, smul_smul, mul_comm]
  rw [fderiv_gibbs, h1, inner_sub_right, inner_smul_right, inner_smul_right, variance, F.diag_mul,
    gibbs, normalize, inner_smul_right, inner_smul_left, inner_smul_right, jexp_diag, F.inner_diag,
    F.inner_diag, F.inner_diag, F.inner_diag]
  simp only [conj_trivial]
  have e1 : ∑ i, h i * (Real.exp (a i) * h i) = ∑ i, h i * h i * Real.exp (a i) :=
    sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, Real.exp (a i) * h i = ∑ i, h i * Real.exp (a i) :=
    sum_congr rfl fun i _ => by ring
  rw [e1, e2]; simp only [Pi.mul_apply]; ring

/-- Corollary 6.6: the derivative of `A'(β) = -⟨H, ρ_{β,H}⟩` is the variance of `H`. -/
theorem hasDerivAt_energy (H : J) (β : ℝ) :
    HasDerivAt (fun β => -⟪H, rho β H⟫_ℝ) (variance (rho β H) H) β := by
  have h1 := (hasFDerivAt_gibbs (-β • H)).comp_hasDerivAt β (hasDerivAt_neg_smul H β)
  have h2 : HasDerivAt (fun β => -⟪H, rho β H⟫_ℝ)
      (-⟪H, fderiv ℝ gibbs (-β • H) (-H)⟫_ℝ) β :=
    ((innerSL ℝ H).hasFDerivAt.comp_hasDerivAt β h1).neg
  refine h2.congr_deriv ?_
  obtain ⟨n, F, a, rfl⟩ := exists_frame H
  rw [map_neg, inner_neg_right, neg_neg, rho, ← F.diag_smul, inner_fderiv_gibbs_diag]

/-- Corollary 6.6: `A''(β) = Var_{ρ_{β,H}}(H) ≥ 0`. -/
theorem massieu_second_deriv (H : J) (β : ℝ) :
    deriv (deriv (massieu H)) β = variance (rho β H) H ∧ 0 ≤ variance (rho β H) H := by
  have h : deriv (massieu H) = fun β => -⟪H, rho β H⟫_ℝ :=
    funext fun β => (hasDerivAt_massieu H β).deriv
  exact ⟨by rw [h, (hasDerivAt_energy H β).deriv], variance_nonneg (gibbs_mem_state _) H⟩

/-- Corollary 6.6: `S_J(ρ) = A(β) + β U` with `U = ⟨H, ρ⟩`, and for `β ≠ 0` the free energy is
`F = U - S / β`. -/
theorem entropy_rho (H : J) (β : ℝ) :
    entropy (rho β H) = massieu H β + β * ⟪H, rho β H⟫_ℝ ∧
      (β ≠ 0 → freeEnergy H β = ⟪H, rho β H⟫_ℝ - β⁻¹ * entropy (rho β H)) := by
  have h0 := (inner_sub_eta_le (-β • H) (gibbs_mem_state _)).2.2 rfl
  rw [inner_smul_left, conj_trivial] at h0
  have h1 : entropy (rho β H) = massieu H β + β * ⟪H, rho β H⟫_ℝ := by
    rw [entropy, massieu, rho]; linarith
  refine ⟨h1, fun hβ => ?_⟩
  rw [h1, freeEnergy]; field_simp; ring

/-- Corollary 6.6: for `β ≠ 0` the map `H ↦ ρ_{β,H}` is a real-analytic diffeomorphism from
`J₀ ≅ J / ℝ e` onto the open state space; two energies give the same state exactly when they differ
by a multiple of `e`; and for `β = 0` the state is `e / r`. -/
theorem rho_diffeo :
    (∀ β : ℝ, β ≠ 0 → AnalyticDiffeoOn (rho β) (fun p : J => (-β)⁻¹ • gibbsInv p)
        (J0 J : Set J) (stateO J)) ∧
      (∀ β : ℝ, β ≠ 0 → ∀ H H' : J, rho β H = rho β H' ↔ ∃ a : ℝ, H' = H + a • e) ∧
      ∀ H : J, rho 0 H = (rank J : ℝ)⁻¹ • e := by
  refine ⟨fun β hβ => ?_, fun β hβ H H' => ?_, fun H => ?_⟩
  · have hβ' : -β ≠ 0 := neg_ne_zero.2 hβ
    refine ⟨fun x _ => gibbs_mem_stateO _,
      fun p hp => (J0 J).smul_mem _ (gibbs_diffeo.mapsTo_inv hp), fun x hx => ?_, fun p hp => ?_,
      fun x _ => ?_, fun p hp => ?_⟩
    · change (-β)⁻¹ • gibbsInv (gibbs (-β • x)) = x
      rw [gibbs_diffeo.left_inv ((J0 J).smul_mem _ hx), smul_smul, inv_mul_cancel₀ hβ', one_smul]
    · change gibbs (-β • (-β)⁻¹ • gibbsInv p) = p
      rw [smul_smul, mul_inv_cancel₀ hβ', one_smul, gibbs_gibbsInv hp]
    · exact (analyticAt_gibbs (-β • x)).comp (analyticAt_const.smul analyticAt_id)
    · exact analyticAt_const.smul (analyticAt_gibbsInv hp.1)
  · rw [rho, rho, gibbs_eq_iff]
    constructor
    · rintro ⟨a, h⟩
      refine ⟨(-β)⁻¹ * a, ?_⟩
      have := congrArg (fun y => (-β)⁻¹ • y) h
      simpa [smul_smul, hβ, smul_add] using this
    · rintro ⟨a, rfl⟩
      exact ⟨-β * a, by rw [smul_add, smul_smul]⟩
  · rw [rho, neg_zero, gibbs_smul_zero]

end thermo

/-! ### Corollary 6.7 -/

section zero
variable [TraceForm J]

/-- The largest eigenvalue. -/
noncomputable def eigMax (x : J) : ℝ := sSup {t | t ∈ spec x}

/-- The smallest eigenvalue. -/
noncomputable def eigMin (x : J) : ℝ := sInf {t | t ∈ spec x}

omit [TraceForm J] in
/-- The spectral idempotent of `x` for the number `t`, zero if `t` is not an eigenvalue. -/
noncomputable def specIdem (x : J) (t : ℝ) : J := jfun (fun s => if s = t then 1 else 0) x

omit [TraceForm J] in
lemma specIdem_diag (F : Frame J ι) (a : ι → ℝ) (t : ℝ) :
    specIdem (F.diag a) t = F.diag fun i => if a i = t then 1 else 0 := jfun_diag F a _

omit [TraceForm J] in
lemma isIdem_specIdem (x : J) (t : ℝ) : IsIdem (specIdem x t) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [specIdem_diag, IsIdem, F.diag_mul]
  congr 1; funext i; rw [Pi.mul_apply]; split_ifs <;> simp

lemma isGreatest_eigMax [Nontrivial J] (x : J) : IsGreatest {t | t ∈ spec x} (eigMax x) := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank x
  have : Nonempty (Fin (rank J)) := ⟨⟨0, rank_pos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max a
  have h : IsGreatest {t | t ∈ spec (F.diag a)} (a i) := by
    simp only [spec_diag, Multiset.mem_map, mem_val, mem_univ, true_and]
    exact ⟨⟨i, rfl⟩, fun t ⟨j, hj⟩ => hj ▸ hi j⟩
  rw [eigMax, h.csSup_eq]; exact h

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma Frame.neg_diag (F : Frame J ι) (a : ι → ℝ) : -F.diag a = F.diag (-a) := by
  rw [← neg_one_smul ℝ (F.diag a), ← F.diag_smul, neg_one_smul]

lemma spec_neg (x : J) : spec (-x) = (spec x).map Neg.neg := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [F.neg_diag, spec_diag, spec_diag, Multiset.map_map]; rfl

lemma eigMin_eq [Nontrivial J] (x : J) : eigMin x = -eigMax (-x) := by
  have h := isGreatest_eigMax (-x)
  have h1 : IsLeast {t | t ∈ spec x} (-eigMax (-x)) := by
    simp only [spec_neg, Multiset.mem_map] at h
    constructor
    · obtain ⟨t, ht, h2⟩ := h.1
      rw [← h2, neg_neg]; exact ht
    · intro t ht
      have := h.2 ⟨t, ht, rfl⟩
      linarith
  exact h1.csInf_eq

omit [TraceForm J] in
lemma specIdem_neg (x : J) (t : ℝ) : specIdem (-x) (-t) = specIdem x t := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [F.neg_diag, specIdem_diag, specIdem_diag]
  congr 1; funext i; simp only [Pi.neg_apply, neg_inj]

variable [Nontrivial J]

/-- Corollary 6.7: the exposed face of the largest eigenvalue is the set of states in `V₁(E_max)`,
and the largest eigenvalue is the maximum of `⟨x, p⟩` over the states. -/
theorem face_max (x : J) :
    (∀ p ∈ state J, ⟪x, p⟫_ℝ ≤ eigMax x) ∧
      {p ∈ state J | ⟪x, p⟫_ℝ = eigMax x} = state J ∩ V 1 (specIdem x (eigMax x)) := by
  have hg := isGreatest_eigMax x
  obtain ⟨n, F, a, h⟩ := exists_frame x
  set M := eigMax x with hM
  rw [h] at hg ⊢
  have hle : ∀ i, a i ≤ M := fun i => hg.2 (by simp [spec_diag])
  have key : ∀ p ∈ state J, M - ⟪F.diag a, p⟫_ℝ = ∑ i, (M - a i) * ⟪F.c i, p⟫_ℝ := fun p hp => by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [F.sum_inner, hp.2, mul_one, F.inner_diag_right]
  have hnn : ∀ p ∈ state J, ∀ i ∈ univ, 0 ≤ (M - a i) * ⟪F.c i, p⟫_ℝ := fun p hp i _ =>
    mul_nonneg (sub_nonneg.2 (hle i)) (inner_nonneg_of_cone (F.prim i).mem_cone hp.1)
  refine ⟨fun p hp => ?_, ?_⟩
  · have := sum_nonneg (hnn p hp); rw [← key p hp] at this; linarith
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_V_one]
  refine and_congr_right fun hp => ?_
  set E := specIdem (F.diag a) M with hE
  have hI : IsIdem E := isIdem_specIdem _ _
  have hE' : (e : J) - E = F.diag fun i => if a i = M then 0 else 1 := by
    rw [hE, specIdem_diag, ← F.diag_one, ← F.diag_sub]
    congr 1; funext i
    simp only [Pi.sub_apply]; split_ifs <;> norm_num
  have h1 : ⟪F.diag a, p⟫_ℝ = M ↔ ⟪p, e - E⟫_ℝ = 0 := by
    have e1 : ⟪F.diag a, p⟫_ℝ = M ↔ ∑ i, (M - a i) * ⟪F.c i, p⟫_ℝ = 0 := by
      rw [← key p hp]; constructor <;> intro h <;> linarith
    rw [e1, sum_eq_zero_iff_of_nonneg (hnn p hp), real_inner_comm, hE', F.inner_diag_right,
      sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num)
        (inner_nonneg_of_cone (F.prim i).mem_cone hp.1)]
    refine forall₂_congr fun i _ => ?_
    by_cases hi : a i = M
    · simp [hi]
    · simp [hi, sub_ne_zero.2 (Ne.symm hi)]
  rw [h1]
  constructor
  · intro h2
    have h3 := hI.compl.mul_eq_zero_of_inner hp.1 h2
    rw [map_sub, LinearMap.sub_apply, e_jmul] at h3
    exact (sub_eq_zero.1 h3).symm
  · intro h2
    have h3 : (e - E) ∘ⱼ p = 0 := by rw [map_sub, LinearMap.sub_apply, e_jmul, h2, sub_self]
    rw [real_inner_comm, inner_eq_tr, h3, tr_zero]

omit [Nontrivial J] in
/-- Entropy on the face of an idempotent: among the states in `V₁(E)` the entropy is at most
`log tr E`, with equality only at `E / tr E`. -/
theorem entropy_face_le {E p : J} (hE : IsIdem E) (hp : p ∈ state J) (h : E ∘ⱼ p = p) :
    entropy p ≤ Real.log (tr E) ∧ (entropy p = Real.log (tr E) ↔ p = (tr E)⁻¹ • E) := by
  obtain ⟨n, G, μ, rfl⟩ := exists_frame p
  obtain ⟨h0, h1⟩ := G.diag_mem_state.1 hp
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [map_zero, LinearMap.zero_apply] at h
    have := hp.2
    rw [← h, tr_zero] at this; exact zero_ne_one this
  have hm : 0 < tr E := tr_pos_of_ne_zero hE.mem_cone hE0
  set m := tr E with hmdef
  -- `E_j = ⟨E, d_j⟩` is one where `μ_j ≠ 0`
  have hEj : ∀ j, 0 ≤ ⟪G.c j, E⟫_ℝ := fun j => hE.inner_nonneg (G.prim j).mem_cone
  have hsum : ∑ j, ⟪G.c j, E⟫_ℝ = m := G.sum_inner E
  have h2 : ∀ j, μ j * (1 - ⟪G.c j, E⟫_ℝ) = 0 := by
    have h3 : ⟪G.diag μ, e - E⟫_ℝ = 0 := by
      have : (e - E) ∘ⱼ G.diag μ = 0 := by
        rw [map_sub, LinearMap.sub_apply, e_jmul, h, sub_self]
      rw [real_inner_comm, inner_eq_tr, this, tr_zero]
    rw [G.inner_diag_right] at h3
    have h4 := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h0 j)
      (hE.compl.inner_nonneg (G.prim j).mem_cone)).1 h3
    intro j
    have h5 := h4 j (mem_univ j)
    rwa [inner_sub_right, show ⟪G.c j, (e : J)⟫_ℝ = 1 from (G.prim j).tr] at h5
  have h3 : ∀ j, μ j * ⟪G.c j, E⟫_ℝ = μ j := fun j => by linarith [h2 j]
  have hS : -entropy (G.diag μ) + Real.log m = ∑ j, ⟪G.c j, E⟫_ℝ *
      (μ j * Real.log (μ j) - μ j * Real.log m⁻¹ - μ j + m⁻¹) := by
    have e1 : ∀ j, ⟪G.c j, E⟫_ℝ *
        (μ j * Real.log (μ j) - μ j * Real.log m⁻¹ - μ j + m⁻¹) =
        μ j * Real.log (μ j) + μ j * (Real.log m) - μ j + ⟪G.c j, E⟫_ℝ * m⁻¹ := fun j => by
      rw [Real.log_inv]
      linear_combination (Real.log (μ j) + Real.log m - 1) * h3 j
    rw [entropy, neg_neg, eta_diag]
    simp only [e1, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    rw [h1, hsum, mul_inv_cancel₀ hm.ne']; ring
  have hnn : ∀ j ∈ univ, 0 ≤ ⟪G.c j, E⟫_ℝ *
      (μ j * Real.log (μ j) - μ j * Real.log m⁻¹ - μ j + m⁻¹) := fun j _ =>
    mul_nonneg (hEj j) (klein_scalar (h0 j) (inv_pos.2 hm)).1
  have h4 := sum_nonneg hnn
  rw [← hS] at h4
  refine ⟨by linarith, fun heq => ?_, fun heq => ?_⟩
  · have h5 : ∑ j, ⟪G.c j, E⟫_ℝ *
        (μ j * Real.log (μ j) - μ j * Real.log m⁻¹ - μ j + m⁻¹) = 0 := by rw [← hS, heq]; ring
    have h6 : ∀ j, ⟪G.c j, E⟫_ℝ * (μ j - m⁻¹) ^ 2 = 0 := fun j => by
      rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 h5 j (mem_univ j)) with h7 | h7
      · rw [h7, zero_mul]
      · rw [(klein_scalar (h0 j) (inv_pos.2 hm)).2 h7, sub_self]; ring
    have h8 : ‖G.diag μ - m⁻¹ • E‖ ^ 2 = ∑ j, ⟪G.c j, E⟫_ℝ * (μ j - m⁻¹) ^ 2 := by
      have e2 : ∀ j, ⟪G.c j, E⟫_ℝ * (μ j - m⁻¹) ^ 2 =
          μ j * μ j - 2 * (m⁻¹ * (μ j * ⟪G.c j, E⟫_ℝ)) + m⁻¹ ^ 2 * ⟪G.c j, E⟫_ℝ := fun j => by
        linear_combination μ j * h3 j
      have e3 : ⟪E, E⟫_ℝ = m := by rw [inner_eq_tr, show E ∘ⱼ E = E from hE]
      simp only [e2, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        G.inner_diag, inner_smul_right, G.inner_diag_right, inner_smul_left, inner_smul_right, e3,
        hsum]
      simp only [conj_trivial]; ring
    rw [sum_eq_zero fun j _ => h6 j] at h8
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8))
  · -- the value at `E / m`
    have h5 : ∑ j, ⟪G.c j, E⟫_ℝ *
        (μ j * Real.log (μ j) - μ j * Real.log m⁻¹ - μ j + m⁻¹) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      have h6 : μ j = m⁻¹ * ⟪G.c j, E⟫_ℝ := by
        rw [← G.inner_diag_c μ j, heq, inner_smul_left, real_inner_comm]; rfl
      rcases eq_or_ne (μ j) 0 with h7 | h7
      · rw [h7] at h6
        rcases mul_eq_zero.1 h6.symm with h8 | h8
        · exact absurd h8 (inv_pos.2 hm).ne'
        · rw [h8, zero_mul]
      · have h8 : ⟪G.c j, E⟫_ℝ = 1 := mul_left_cancel₀ h7 (by rw [h3, mul_one])
        rw [h8, mul_one] at h6
        rw [h6]; ring
    rw [← hS] at h5; linarith

/-- Corollary 6.7: the limit `β → +∞`. The states `Γ_J(β x)` converge to `E_max / m_max`, which is
the unique entropy maximizer of the face `F_x⁺`. -/
theorem zero_temperature_max (x : J) :
    Tendsto (fun β : ℝ => gibbs (β • x)) atTop
        (𝓝 ((tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x))) ∧
      (tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x) ∈
        {p ∈ state J | ⟪x, p⟫_ℝ = eigMax x} ∧
      ∀ p ∈ {p ∈ state J | ⟪x, p⟫_ℝ = eigMax x},
        entropy p ≤ entropy ((tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x)) ∧
        (entropy p = entropy ((tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x)) ↔
          p = (tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x)) := by
  have hg := isGreatest_eigMax x
  have hface := (face_max x).2
  obtain ⟨n, F, a, h⟩ := exists_frame x
  set M := eigMax x with hM
  set E := specIdem x M with hE
  have hI : IsIdem E := isIdem_specIdem _ _
  have hle : ∀ i, a i ≤ M := fun i => hg.2 (by rw [h]; simp [spec_diag])
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i = M := by
    have := hg.1; rw [h] at this; simpa [spec_diag] using this
  have hE1 : E = F.diag fun i => if a i = M then 1 else 0 := by rw [hE, h, specIdem_diag]
  have hm : 0 < tr E := by
    rw [hE1, F.tr_diag]
    exact sum_pos' (fun i _ => by split_ifs <;> norm_num) ⟨i₀, mem_univ _, by simp [hi₀]⟩
  have hEs : (tr E)⁻¹ • E ∈ state J :=
    ⟨smul_mem_cone (inv_nonneg.2 hm.le) hI.mem_cone, by rw [tr_smul, inv_mul_cancel₀ hm.ne']⟩
  have hEV : E ∘ⱼ ((tr E)⁻¹ • E) = (tr E)⁻¹ • E := by rw [map_smul, show E ∘ⱼ E = E from hI]
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · have h1 : ∀ β : ℝ, gibbs (β • x) = F.diag fun i =>
        Real.exp (β * (a i - M)) / ∑ l, Real.exp (β * (a l - M)) := fun β => by
      have h2 : β • x = F.diag (fun i => β * (a i - M)) + (β * M) • e := by
        rw [h, ← F.diag_const, ← F.diag_add, ← F.diag_smul]
        congr 1; funext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      rw [h2, gibbs_add_smul_e, gibbs_diag]
    have h3 : (tr E)⁻¹ • E = F.diag fun i => (if a i = M then 1 else 0) /
        ∑ l, (if a l = M then 1 else 0 : ℝ) := by
      rw [hE1, F.tr_diag, ← F.diag_smul]
      congr 1; funext i; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [h3]
    simp only [h1]
    have h4 : ∀ i, Tendsto (fun β : ℝ => Real.exp (β * (a i - M))) atTop
        (𝓝 (if a i = M then 1 else 0)) := fun i => by
      split_ifs with hi
      · simp only [hi, sub_self, mul_zero, Real.exp_zero]; exact tendsto_const_nhds
      · refine Real.tendsto_exp_atBot.comp ?_
        exact tendsto_id.atTop_mul_const_of_neg (sub_neg.2 (lt_of_le_of_ne (hle i) hi))
    have h5 : ∑ l, (if a l = M then 1 else 0 : ℝ) ≠ 0 := by
      rw [← F.tr_diag, ← hE1]; exact hm.ne'
    simp only [Frame.diag]
    exact tendsto_finsetSum _ fun i _ =>
      ((h4 i).div (tendsto_finsetSum _ fun l _ => h4 l) h5).smul_const _
  · rw [hface]; exact ⟨hEs, mem_V_one.2 hEV⟩
  · rw [hface] at hp
    have h1 := entropy_face_le hI hp.1 (mem_V_one.1 hp.2)
    have h2 := (entropy_face_le hI hEs hEV).2.2 rfl
    rw [h2]; exact h1

/-- Corollary 6.7 for the smallest eigenvalue: the exposed face. -/
theorem face_min (x : J) :
    (∀ p ∈ state J, eigMin x ≤ ⟪x, p⟫_ℝ) ∧
      {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x} = state J ∩ V 1 (specIdem x (eigMin x)) := by
  have h := face_max (-x)
  have h1 : specIdem x (eigMin x) = specIdem (-x) (eigMax (-x)) := by
    rw [eigMin_eq, ← specIdem_neg x, neg_neg]
  rw [h1, ← h.2]
  refine ⟨fun p hp => ?_, ?_⟩
  · have := h.1 p hp; rw [inner_neg_left] at this; rw [eigMin_eq]; linarith
  · ext p
    simp only [Set.mem_ofPred_eq, inner_neg_left, eigMin_eq]
    refine and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith

/-- Corollary 6.7: the limit `β → -∞`. -/
theorem zero_temperature_min (x : J) :
    Tendsto (fun β : ℝ => gibbs (β • x)) atBot
        (𝓝 ((tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x))) ∧
      (tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x) ∈
        {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x} ∧
      ∀ p ∈ {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x},
        entropy p ≤ entropy ((tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x)) ∧
        (entropy p = entropy ((tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x)) ↔
          p = (tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x)) := by
  have h := zero_temperature_max (-x)
  have h1 : specIdem x (eigMin x) = specIdem (-x) (eigMax (-x)) := by
    rw [eigMin_eq, ← specIdem_neg x, neg_neg]
  have h2 : {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x} = {p ∈ state J | ⟪-x, p⟫_ℝ = eigMax (-x)} := by
    rw [(face_min x).2, (face_max (-x)).2, h1]
  rw [h1, h2]
  refine ⟨?_, h.2⟩
  have h3 := h.1.comp tendsto_neg_atBot_atTop
  refine h3.congr fun β => ?_
  simp

/-- Corollary 6.7: if `x ∉ ℝ e`, both faces are proper and both limits lie on the boundary, that is,
in the closed state space and not in the open one. -/
theorem zero_temperature_boundary {x : J} (hx : ¬ ∃ a : ℝ, x = a • e) :
    ({p ∈ state J | ⟪x, p⟫_ℝ = eigMax x} ≠ state J ∧
      {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x} ≠ state J) ∧
    (tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x) ∈ state J \ stateO J ∧
    (tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x) ∈ state J \ stateO J := by
  have key : ∀ x : J, (¬ ∃ a : ℝ, x = a • e) →
      {p ∈ state J | ⟪x, p⟫_ℝ = eigMax x} ≠ state J ∧
      (tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x) ∈ state J \ stateO J := by
    intro x hx
    have hf := (face_max x).2
    have hm := (zero_temperature_max x).2.1
    obtain ⟨n, F, a, h⟩ := exists_frame x
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ eigMax x := by
      by_contra h'; push Not at h'
      refine hx ⟨eigMax x, ?_⟩
      rw [← F.diag_const]; conv_lhs => rw [h]
      congr 1; funext i; exact h' i
    have h0 : ⟪specIdem x (eigMax x), F.c i⟫_ℝ = 0 := by
      have h' : specIdem x (eigMax x) = specIdem (F.diag a) (eigMax x) :=
        congrArg (fun y => specIdem y (eigMax x)) h
      rw [h', specIdem_diag, F.inner_diag_c, ite_eq_right hi]
    constructor
    · intro heq
      have h1 : F.c i ∈ state J := ⟨(F.prim i).mem_cone, (F.prim i).tr⟩
      rw [← heq] at h1
      have h2 : ⟪x, F.c i⟫_ℝ = eigMax x := h1.2
      have h3 : ⟪x, F.c i⟫_ℝ = a i := by rw [h, F.inner_diag_c]
      exact hi (h3.symm.trans h2)
    · refine ⟨hm.1, fun h1 => ?_⟩
      have h2 := (mem_ocone_iff_prim.1 h1.1) _ (F.prim i)
      rw [inner_smul_left, h0, mul_zero] at h2
      exact lt_irrefl _ h2
  have hx' : ¬ ∃ a : ℝ, -x = a • e := fun ⟨a, h⟩ => hx ⟨-a, by rw [neg_smul, ← h, neg_neg]⟩
  have h1 : specIdem x (eigMin x) = specIdem (-x) (eigMax (-x)) := by
    rw [eigMin_eq, ← specIdem_neg x, neg_neg]
  have h2 : {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x} = {p ∈ state J | ⟪-x, p⟫_ℝ = eigMax (-x)} := by
    rw [(face_min x).2, (face_max (-x)).2, h1]
  rw [h2, h1]
  exact ⟨⟨(key x hx).1, (key _ hx').1⟩, (key x hx).2, (key _ hx').2⟩

/-- Corollary 6.7: if `x = a e`, both faces are the whole state space and both limits are
`e / r`. -/
theorem zero_temperature_scalar (a : ℝ) :
    {p ∈ state J | ⟪a • (e : J), p⟫_ℝ = eigMax (a • (e : J))} = state J ∧
      {p ∈ state J | ⟪a • (e : J), p⟫_ℝ = eigMin (a • (e : J))} = state J ∧
      (tr (specIdem (a • (e : J)) (eigMax (a • (e : J)))))⁻¹ •
        specIdem (a • (e : J)) (eigMax (a • (e : J))) = (rank J : ℝ)⁻¹ • e ∧
      (tr (specIdem (a • (e : J)) (eigMin (a • (e : J)))))⁻¹ •
        specIdem (a • (e : J)) (eigMin (a • (e : J))) = (rank J : ℝ)⁻¹ • e := by
  have key : ∀ a : ℝ, eigMax (a • (e : J)) = a := fun a => by
    have h := (isGreatest_eigMax (a • (e : J))).1
    obtain ⟨n, F, -⟩ := exists_frame (0 : J)
    rw [← F.diag_const, spec_diag] at h
    simp only [Set.mem_ofPred_eq, Multiset.mem_map, mem_val, mem_univ, true_and] at h
    obtain ⟨-, h⟩ := h
    rw [← F.diag_const]; exact h.symm
  have key' : eigMin (a • (e : J)) = a := by rw [eigMin_eq, ← neg_smul, key, neg_neg]
  have h1 : specIdem (a • (e : J)) a = e := by
    obtain ⟨n, F, -⟩ := exists_frame (0 : J)
    rw [← F.diag_const, specIdem_diag, ← F.diag_one]
    congr 1; funext i; simp
  have h2 : {p ∈ state J | ⟪a • (e : J), p⟫_ℝ = a} = state J := by
    ext p
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have h3 : ⟪p, (e : J)⟫_ℝ = 1 := h.2
    rw [inner_smul_left, real_inner_comm, h3]; simp
  rw [key, key', h1, tr_e]
  exact ⟨h2, h2, rfl, rfl⟩

omit [TraceForm J] [Nontrivial J] [FiniteDimensional ℝ J] [EuclideanJordan J]
  [InnerProductSpace ℝ J] [NormedAddCommGroup J] in
/-- Corollary 6.7 for `ℝⁿ`: as `β → +∞`, softmax of `β x` converges to the uniform distribution on
the set of maximizing coordinates. -/
theorem softmax_limit [Nonempty ι] (x : EuclideanSpace ℝ ι) (m : ℝ) (hm : ∀ i, x i ≤ m)
    (hm' : ∃ i, x i = m) (i : ι) :
    Tendsto (fun β : ℝ => softmax (β • x) i) atTop
      (𝓝 (if x i = m then ((univ.filter fun j => x j = m).card : ℝ)⁻¹ else 0)) := by
  classical
  have h0 : eigMax x = m := by
    refine IsGreatest.csSup_eq ?_
    rw [← stdFrame_diag x, spec_diag]
    simp only [Multiset.mem_map, mem_val, mem_univ, true_and]
    exact ⟨hm', fun t ⟨j, hj⟩ => hj ▸ hm j⟩
  have h1 := (zero_temperature_max x).1
  rw [h0] at h1
  have h2 : specIdem x m = WithLp.toLp 2 fun i => if x i = m then (1 : ℝ) else 0 := by
    conv_lhs => rw [← stdFrame_diag x, specIdem_diag]
    exact stdFrame_diag (WithLp.toLp 2 _)
  have h3 : tr (specIdem x m) = ((univ.filter fun j => x j = m).card : ℝ) := by
    rw [h2, eucl_tr]; simp
  rw [h3, h2] at h1
  have h4 := ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.tendsto _).comp h1
  refine (h4.congr fun β => ?_).trans (le_of_eq ?_)
  · rw [Function.comp_apply, gibbs_eq_softmax]; rfl
  · congr 1
    change ((univ.filter fun j => x j = m).card : ℝ)⁻¹ * (if x i = m then (1 : ℝ) else 0) = _
    split_ifs <;> simp

end zero

end GibbsChart
