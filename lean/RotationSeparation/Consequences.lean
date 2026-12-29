/-
"How many points can a rotation separate?", Propositions 9.1, 9.3, 9.4 and 11.1 for mass
distributions on the turning planes of `H₃(K)`.

Proposition 9.1 follows the paper: `Λ_k(L)` is attained; equality with `B_k(L)` puts the measure on
the points with `sin (θ/2) = σ cos (jπ/m)`, all of which must occur; then the case of equality of
the eigen-angle bound leaves no room for `j = 1`.
-/
import RotationSeparation.Dichotomy

namespace RotationSeparation

open MeasureTheory Polynomial Finset Filter Topology

variable {K : Alg} {S : Set (Pl → ℝ)} {m : Pl → ℝ} {t : Fin 4 → ℝ} {k n : ℕ}

/-! ### `Λ_k(L)` is attained -/

/-- The torus elements with coordinates in `[-4π, 4π]`. -/
def boxTorus (K : Alg) : Set (Fin 4 → ℝ) :=
  torus K ∩ Set.pi Set.univ fun _ => Set.Icc (-(4 * Real.pi)) (4 * Real.pi)

lemma isCompact_boxTorus (K : Alg) : IsCompact (boxTorus K) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).inter_left (isClosed_torus K)

lemma ang_sub_int (w : Pl) (t : Fin 4 → ℝ) (N : Fin 4 → ℤ) :
    ang w t = ang w (fun a => t a - 2 * Real.pi * N a) + 2 * Real.pi * (ipZ (wt w) N : ℤ) := by
  rw [ang, dotR, ang, dotR, ipZ]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- Every torus element has a representative with small coordinates. -/
lemma exists_box_rep (ht : t ∈ torus K) : ∃ t' ∈ boxTorus K,
    ∀ w ∈ planes K, ∃ N : ℤ, ang w t = ang w t' + 2 * Real.pi * N := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set N : Fin 4 → ℤ := fun a => ⌊t a / (2 * Real.pi)⌋ with hN
  have hf : ∀ a, 0 ≤ t a - 2 * Real.pi * N a ∧ t a - 2 * Real.pi * N a ≤ 2 * Real.pi := by
    intro a
    have h1 := Int.floor_le (t a / (2 * Real.pi))
    have h2 := (Int.lt_floor_add_one (t a / (2 * Real.pi))).le
    rw [le_div_iff₀ h2pi] at h1
    rw [div_le_iff₀ h2pi] at h2
    constructor <;> [skip; skip] <;> simp only [hN] <;> linarith
  cases K with
  | C =>
    obtain ⟨h0, h1⟩ := ht
    refine ⟨fun a => t a - 2 * Real.pi * (![0, N 1, N 2, -N 1 - N 2] a : ℤ), ⟨⟨?_, ?_⟩, ?_⟩,
      fun w _ => ⟨_, ang_sub_int w t _⟩⟩
    · simp [h0]
    · simp only [Matrix.cons_val]; push_cast; linear_combination h1
    · intro a _
      have h11 := hf 1
      have h12 := hf 2
      have e3 : t 3 = -t 1 - t 2 := by linarith
      fin_cases a <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Set.mem_Icc]
      · simp [h0, hpi.le]
      · constructor <;> linarith
      · constructor <;> linarith
      · rw [e3]; push_cast; constructor <;> linarith
  | H =>
    have h0 : t 0 = 0 := ht
    refine ⟨fun a => t a - 2 * Real.pi * N a, ⟨?_, fun a _ => ?_⟩,
      fun w _ => ⟨_, ang_sub_int w t _⟩⟩
    · change t 0 - 2 * Real.pi * N 0 = 0
      simp [hN, h0]
    · constructor <;> linarith [(hf a).1, (hf a).2]
  | O =>
    refine ⟨fun a => t a - 2 * Real.pi * N a, ⟨trivial, fun a _ => ?_⟩,
      fun w _ => ⟨_, ang_sub_int w t _⟩⟩
    constructor <;> linarith [(hf a).1, (hf a).2]

/-- The least eigenvalue is the infimum of the quadratic form over the unit vectors. -/
lemma lamMin_eq_iInf {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (hk : 0 < k) :
    lamMin M = ⨅ c : {c : Fin k → ℝ // c ⬝ᵥ c = 1}, c.1 ⬝ᵥ (M.mulVec c.1) := by
  have hne : Nonempty {c : Fin k → ℝ // c ⬝ᵥ c = 1} := ⟨⟨Pi.single ⟨0, hk⟩ 1, by simp⟩⟩
  have hb : ∀ c : {c : Fin k → ℝ // c ⬝ᵥ c = 1}, lamMin M ≤ c.1 ⬝ᵥ (M.mulVec c.1) := fun c => by
    have := lamMin_mul_le hM hk c.1
    rwa [c.2, mul_one] at this
  refine le_antisymm (le_ciInf hb) ?_
  obtain ⟨c, hc0, hc⟩ := exists_lamMin_vec hM hk
  have hcc : 0 < c ⬝ᵥ c := by
    have h0 : 0 ≤ c ⬝ᵥ c := sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne h0 fun h => hc0 (dotProduct_self_eq_zero.1 h.symm)
  set r := (√(c ⬝ᵥ c))⁻¹ with hr
  have hrr : r * r * (c ⬝ᵥ c) = 1 := by
    rw [hr, ← mul_inv, Real.mul_self_sqrt hcc.le, inv_mul_cancel₀ hcc.ne']
  have hu : (r • c) ⬝ᵥ (r • c) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hrr]
  refine (ciInf_le ⟨lamMin M, ?_⟩ ⟨r • c, hu⟩).trans (le_of_eq ?_)
  · rintro _ ⟨c, rfl⟩; exact hb c
  · change (r • c) ⬝ᵥ (M.mulVec (r • c)) = _
    rw [Matrix.mulVec_smul, hc, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    linear_combination lamMin M * hrr

/-- The supremum `Λ_k(L)` is a maximum. -/
theorem MassSet.LamS_attained (hS : MassSet K S) (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) :
    ∃ t ∈ torus K, ∃ m ∈ S, defT K t ≤ L ∧ LamS K S k L = lamMin (toep k (nu m t)) := by
  set A : Set ((Fin 4 → ℝ) × (Pl → ℝ)) := (boxTorus K ∩ {t | defT K t ≤ L}) ×ˢ S with hA
  have hcomp : IsCompact A := ((isCompact_boxTorus K).inter_right
    (isClosed_le (continuous_defT K) continuous_const)).prod hS.compact
  have hne : A.Nonempty := by
    obtain ⟨m, hm⟩ := hS.nonempty
    have hpi := Real.pi_pos
    refine ⟨(0, m), ⟨⟨zero_mem_torus K, fun a _ => ?_⟩, ?_⟩, hm⟩
    · simp only [Pi.zero_apply, Set.mem_Icc]; constructor <;> linarith
    · change defT K 0 ≤ L; rwa [defT_zero]
  have husc : UpperSemicontinuousOn (fun p => lamMin (toep k (nu p.2 p.1))) A := by
    rw [show (fun p : (Fin 4 → ℝ) × (Pl → ℝ) => lamMin (toep k (nu p.2 p.1))) = fun p =>
      ⨅ c : {c : Fin k → ℝ // c ⬝ᵥ c = 1}, c.1 ⬝ᵥ ((toep k (nu p.2 p.1)).mulVec c.1) from
      funext fun p => lamMin_eq_iInf (isHermitian_toep _ _) hk]
    refine upperSemicontinuousOn_ciInf (fun p hp => ?_) fun c => ?_
    · refine ⟨lamMin (toep k (nu p.2 p.1)), ?_⟩
      rintro _ ⟨c, rfl⟩
      have := lamMin_mul_le (isHermitian_toep k (nu p.2 p.1)) hk c.1
      rwa [c.2, mul_one] at this
    · refine ContinuousOn.upperSemicontinuousOn ?_
      have hang := continuous_ang
      have h1 : ∀ w, Continuous fun p : (Fin 4 → ℝ) × (Pl → ℝ) => ang w p.1 :=
        fun w => (hang w).comp continuous_fst
      have : ContinuousOn (fun p : (Fin 4 → ℝ) × (Pl → ℝ) => ∑ i, c.1 i * ∑ j : Fin k,
          ((1 - ∑ w, p.2 w) + ∑ w, p.2 w * Real.cos (((i : ℝ) - j) * ang w p.1)) * c.1 j) A := by
        fun_prop
      refine this.congr fun p hp => ?_
      simp only [dotProduct, Matrix.mulVec, toep_nu_apply (hS.mass p.2 hp.2)]
  obtain ⟨⟨t, m⟩, ⟨⟨⟨ht, hb⟩, hd⟩, hm⟩, hmax⟩ := husc.exists_isMaxOn hne hcomp
  refine ⟨t, ht, m, hm, hd, le_antisymm (hS.LamS_le hL fun t₁ ht₁ m₁ hm₁ hd₁ => ?_)
    (hS.le_LamS hk ht hm hd)⟩
  obtain ⟨t₂, ht₂, hang⟩ := exists_box_rep ht₁
  rw [toep_nu_congr (hS.mass m₁ hm₁) hang]
  exact hmax (a := (t₂, m₁)) ⟨⟨ht₂, by change defT K t₂ ≤ L; rwa [← defT_congr hang]⟩, hm₁⟩

/-! ### Four or more points at a positive defect -/

lemma B_pi_div_two (hn : 1 ≤ n) : B n (Real.pi / 2) = 2 := by
  have hpi := Real.pi_pos
  rw [B, ite_eq_right (by positivity), Real.sin_pi_div_two]
  have h1 : (fun a => (Chebyshev.T ℝ (n : ℤ)).eval (Real.sin a / 1) ^ 2) = fun a =>
      1 / 2 + 1 / 2 * Real.cos (n * Real.pi - (2 * n) * a) := by
    funext a
    rw [div_one, ← Real.cos_pi_div_two_sub, Chebyshev.T_real_cos, Real.cos_sq]
    push_cast
    ring_nf
  have hn' : (2 * n : ℝ) ≠ 0 := by positivity
  rw [h1, avg, intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable
    (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul (fun x => Real.cos x) hn', integral_cos]
  have e1 : Real.sin (n * Real.pi - 2 * n * 0) = 0 := by
    rw [mul_zero, sub_zero]; exact Real.sin_nat_mul_pi n
  have e2 : Real.sin (n * Real.pi - 2 * n * Real.pi) = 0 := by
    rw [show (n : ℝ) * Real.pi - 2 * n * Real.pi = -(n * Real.pi) by ring, Real.sin_neg,
      Real.sin_nat_mul_pi, neg_zero]
  rw [e1, e2]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  norm_num

/-- If the mean of a function `f ≤ 1` is `1`, then `f = 1` at every atom. -/
lemma eq_one_of_integral_eq (hm : IsMass K m) {f : ℝ → ℝ} (h0 : f 0 ≤ 1)
    (h : ∀ w ∈ planes K, f (ang w t) ≤ 1 ∧ f (-ang w t) ≤ 1) (hI : 1 ≤ ∫ x, f x ∂(nu m t)) :
    (1 - ∑ w, m w ≠ 0 → f 0 = 1) ∧ ∀ w, m w ≠ 0 → f (ang w t) = 1 ∧ f (-ang w t) = 1 := by
  rw [integral_nu hm] at hI
  have hr := sub_nonneg.2 hm.sum_le
  have hg : ∀ w, 0 ≤ m w * (1 - (f (ang w t) + f (-ang w t)) / 2) := fun w => by
    by_cases hw : w ∈ planes K
    · exact mul_nonneg (hm.nonneg w) (by linarith [(h w hw).1, (h w hw).2])
    · rw [hm.supp w hw, zero_mul]
  have hs : (1 - ∑ w, m w) * (1 - f 0) + ∑ w, m w * (1 - (f (ang w t) + f (-ang w t)) / 2) ≤ 0 := by
    have e : ∑ w, m w * (1 - (f (ang w t) + f (-ang w t)) / 2) =
        ∑ w, m w - ∑ w, m w / 2 * (f (ang w t) + f (-ang w t)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => by ring
    rw [e]; linarith
  have h1 : 0 ≤ (1 - ∑ w, m w) * (1 - f 0) := mul_nonneg hr (sub_nonneg.2 h0)
  have h2 := sum_nonneg fun w (_ : w ∈ univ) => hg w
  constructor
  · intro hne
    have : (1 - ∑ w, m w) * (1 - f 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  · intro w hw
    have h3 : ∑ w, m w * (1 - (f (ang w t) + f (-ang w t)) / 2) = 0 := by linarith
    have h4 := (sum_eq_zero_iff_of_nonneg fun w _ => hg w).1 h3 w (mem_univ w)
    have hw' : w ∈ planes K := by by_contra hc; exact hw (hm.supp w hc)
    have h5 := h w hw'
    rcases mul_eq_zero.1 h4 with h6 | h6
    · exact absurd h6 hw
    · constructor <;> linarith

/-- If `λ_min` is not `0`, the measure has more atoms than points of the circle in any set of at
most `n` points. -/
lemma lamMin_eq_zero_of_roots (hm : IsMass K m) (F : Finset ℂ) (hF : #F ≤ n)
    (h0 : 1 - ∑ w, m w ≠ 0 → circ 0 ∈ F)
    (h : ∀ w, m w ≠ 0 → circ (ang w t) ∈ F ∧ circ (-ang w t) ∈ F) :
    lamMin (toep (n + 1) (nu m t)) = 0 := by
  have hp := nu_prob hm t
  refine le_antisymm ?_ (lamMin_toep_nonneg _ n.succ_pos)
  set P : ℂ[X] := ∏ z ∈ F, (X - C z) with hP
  have hmon : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg : P.natDegree = #F := by
    rw [hP, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
  have h1 := lamMin_mul_coeff_le (nu_symm m t) (m := n) P (hdeg.le.trans hF)
  have hz : ∀ z ∈ F, P.eval z = 0 := fun z hz => by
    rw [hP, eval_prod]; exact prod_eq_zero hz (by simp)
  have h2 : ∫ x, ‖P.eval (circ x)‖ ^ 2 ∂(nu m t) = 0 := by
    rw [integral_nu hm]
    have e0 : (1 - ∑ w, m w) * ‖P.eval (circ 0)‖ ^ 2 = 0 := by
      by_cases hc : 1 - ∑ w, m w = 0
      · rw [hc, zero_mul]
      · rw [hz _ (h0 hc)]; simp
    rw [e0, zero_add]
    refine sum_eq_zero fun w _ => ?_
    by_cases hc : m w = 0
    · rw [hc]; simp
    · rw [hz _ (h w hc).1, hz _ (h w hc).2]; simp
  have h3 : 1 ≤ ∑ l ∈ range (n + 1), ‖P.coeff l‖ ^ 2 := by
    have h4 := single_le_sum (f := fun l => ‖P.coeff l‖ ^ 2) (fun l _ => by positivity)
      (mem_range.2 (by omega : #F < n + 1))
    have h5 : P.coeff #F = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
    simp only [h5, norm_one, one_pow] at h4
    exact h4
  rw [h2] at h1
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The point of the circle with `sin (θ/2) = σ y`, `|θ| ≤ π`. -/
lemma circ_two_arcsin {σ y x : ℝ} (h1 : |σ * y| ≤ 1) (hx : Real.sin (x / 2) = σ * y)
    (hc : 0 ≤ Real.cos (x / 2)) : circ x = circ (2 * Real.arcsin (σ * y)) := by
  have h2 := abs_le.1 h1
  have e : circ (x / 2) = circ (Real.arcsin (σ * y)) := by
    refine Complex.ext ?_ ?_
    · rw [circ_re, circ_re, Real.cos_arcsin, ← hx, ← Real.cos_sq', Real.sqrt_sq hc]
    · rw [circ_im, circ_im, Real.sin_arcsin h2.1 h2.2, hx]
  rw [show x = x / 2 + x / 2 by ring, circ_add, e, ← circ_add, two_mul]

lemma circ_add_two_pi (x : ℝ) : circ (x + 2 * Real.pi) = circ x := by
  refine Complex.ext ?_ ?_
  · rw [circ_re, circ_re, Real.cos_add_two_pi]
  · rw [circ_im, circ_im, Real.sin_add_two_pi]

lemma neg_mem_chebPts (hn : 1 ≤ n) {y : ℝ} (h : y ∈ chebPts n) : -y ∈ chebPts n := by
  obtain ⟨j, hj, rfl⟩ := mem_chebPts.1 h
  refine mem_chebPts.2 ⟨n - j, Nat.sub_le _ _, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hj, ← Real.cos_pi_sub]; congr 1; field_simp

/-- Equality in the Chebyshev bound needs an atom at every extreme point of `T_m`. -/
lemma exists_atom (hm : IsMass K m) (hn : 1 ≤ n) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2))
    (h0 : φ ≠ 0) (hd : defT K t ≤ Dref K.d φ) (he : B n φ ≤ lamMin (toep (n + 1) (nu m t)))
    {y : ℝ} (hy : y ∈ chebPts n) (hy0 : y ≠ 0) :
    ∃ w ∈ planes K, |Real.sin (ang w t / 2)| = Real.sin φ * |y| := by
  have hσ := sin_pos_of_mem hφ h0
  set σ := Real.sin φ with hσdef
  have hσ1 : σ ≤ 1 := Real.sin_le_one φ
  have hp := nu_prob hm t
  have hsym := nu_symm m t
  have hB : 0 < B n φ := B_pos (lt_of_le_of_ne hφ.1 h0.symm) (by linarith [hφ.2, Real.pi_pos])
  -- the mean of `T_m²` is `1`
  set f : ℝ → ℝ := fun x => (scaledT n σ).eval (Real.sin (x / 2)) ^ 2 with hf
  have hI : 1 ≤ ∫ x, f x ∂(nu m t) := by
    have h1 := lamMin_mul_avg_le hsym (scaledT_mem n σ)
    have h2 := avg_T_pos n hσ.ne'
    rw [B_of_ne h0, ← hσdef, inv_le_iff_one_le_mul₀ h2] at he
    linarith
  have hle : ∀ x, |Real.sin (x / 2)| ≤ σ → f x ≤ 1 := fun x hx => by
    simp only [hf, scaledT_eval]
    refine T_sq_le_one n (abs_le.1 ?_)
    rw [abs_div, abs_of_pos hσ]; exact div_le_one_of_le₀ hx hσ.le
  have hneg : ∀ x, |Real.sin (-x / 2)| = |Real.sin (x / 2)| := fun x => by
    rw [neg_div, Real.sin_neg, abs_neg]
  obtain ⟨ha, hb⟩ := eq_one_of_integral_eq hm (f := f) (hle 0 (by simpa using hσ.le))
    (fun w hw => ⟨hle _ (abs_sin_half_le hφ hd hw), hle _ (by
      rw [hneg]; exact abs_sin_half_le hφ hd hw)⟩) hI
  -- so every atom is at an extreme point
  have hcheb : ∀ x, f x = 1 → ∃ z ∈ chebPts n, Real.sin (x / 2) = σ * z := fun x hx => by
    simp only [hf, scaledT_eval] at hx
    have h2 : |(Chebyshev.T ℝ n).eval (Real.sin (x / 2) / σ)| = 1 := by
      rwa [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    exact ⟨_, mem_chebPts.2 ((Chebyshev.abs_eval_T_real_eq_one_iff (by omega) _).1 h2),
      by field_simp⟩
  by_contra hcon
  push Not at hcon
  -- otherwise at most `n` points carry the measure
  set F : Finset ℂ := ((chebPts n).erase y).image fun z => circ (2 * Real.arcsin (σ * z)) with hF
  have hmem : ∀ x, f x = 1 → |Real.sin (x / 2)| ≠ σ * |y| → circ x ∈ F := by
    intro x hx hxy
    obtain ⟨z, hz, hz2⟩ := hcheb x hx
    have hz1 : |σ * z| ≤ 1 := by rw [← hz2]; exact Real.abs_sin_le_one _
    have hzy : |z| ≠ |y| := fun h => hxy (by rw [hz2, abs_mul, abs_of_pos hσ, h])
    rw [hF, mem_image]
    rcases le_total 0 (Real.cos (x / 2)) with hc | hc
    · exact ⟨z, mem_erase.2 ⟨fun h => hzy (by rw [h]), hz⟩, (circ_two_arcsin hz1 hz2 hc).symm⟩
    · refine ⟨-z, mem_erase.2 ⟨fun h => hzy (by rw [← h, abs_neg]), neg_mem_chebPts hn hz⟩, ?_⟩
      rw [← circ_add_two_pi x]
      refine (circ_two_arcsin (by rwa [mul_neg, abs_neg]) ?_ ?_).symm
      · rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.sin_add_pi, hz2]; ring
      · rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.cos_add_pi]; linarith
  have hcard : #F ≤ n := by
    refine card_image_le.trans ?_
    rw [card_erase_of_mem hy]
    have := card_chebPts_le n; omega
  have hzero := lamMin_eq_zero_of_roots (t := t) hm F hcard (fun hc => hmem 0 (ha hc) (by
      rw [zero_div, Real.sin_zero, abs_zero]
      exact (mul_pos hσ (abs_pos.2 hy0)).ne)) fun w hw => by
    have hw' : w ∈ planes K := by by_contra hc; exact hw (hm.supp w hc)
    exact ⟨hmem _ (hb w hw).1 (hcon w hw'), hmem _ (hb w hw).2 (by
      rw [hneg]; exact hcon w hw')⟩
  rw [hzero] at he
  exact absurd hB (not_lt.2 he)

/-- **Proposition 9.1 (Four or more points at a positive defect)**, for every compact set of mass
distributions: `Λ_k(L) < B_k(L)` for `k = n + 1 ≥ 4` and `L = Δ_φ`, `φ ∈ (0, π/2]`. -/
theorem MassSet.four_plus (hS : MassSet K S) (hn : 3 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc 0 (Real.pi / 2)) : LamS K S (n + 1) (Dref K.d φ) < B n φ := by
  have hpi := Real.pi_pos
  rcases hφ.2.eq_or_lt with rfl | hlt
  · rw [B_pi_div_two (by omega)]
    exact (hS.LamS_le_one n.succ_pos (Dref_nonneg _ _)).trans_lt (by norm_num)
  have hφ' : φ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hφ.1.le, hφ.2⟩
  obtain ⟨t, -, m, hm, hd, he⟩ := hS.LamS_attained n.succ_pos (Dref_nonneg K.d φ)
  have hmass := hS.mass m hm
  rw [he]
  by_contra hcon
  push Not at hcon
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hσ := sin_pos_of_mem hφ' hφ.1.ne'
  -- the atom at `2φ`
  obtain ⟨w₀, hw₀, h₀⟩ := exists_atom hmass (by omega) hφ' hφ.1.ne' hd hcon
    (y := 1) (mem_chebPts.2 ⟨0, by omega, by simp⟩) one_ne_zero
  rw [abs_one, mul_one] at h₀
  -- the atom of `cos (π / n)`
  set c := Real.cos (Real.pi / n) with hc
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : c < 1 := cos_pi_div_lt_one (by omega)
  have hc0 : 1 / 2 ≤ c := by
    rw [hc, ← Real.cos_pi_div_three]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
    exact div_le_div_of_nonneg_left hpi.le (by norm_num) hn3
  obtain ⟨w₁, hw₁, h₁⟩ := exists_atom hmass (by omega) hφ' hφ.1.ne' hd hcon
    (y := c) (mem_chebPts.2 ⟨1, by omega, by simp [hc]⟩) (by linarith)
  rw [abs_of_pos (by linarith : 0 < c)] at h₁
  have h2 := cos_angles_of_defT_eq ⟨hφ.1.le, hlt⟩ hd hw₀ h₀ w₁ hw₁
  have h3 : Real.cos (ang w₁ t) = 1 - 2 * (Real.sin φ ^ 2 * c ^ 2) := by
    have := Real.cos_two_mul' (ang w₁ t / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    have h4 : Real.sin (ang w₁ t / 2) ^ 2 = Real.sin φ ^ 2 * c ^ 2 := by
      rw [← sq_abs, h₁, mul_pow]
    nlinarith [Real.sin_sq_add_cos_sq (ang w₁ t / 2)]
  have hs2 : 0 < Real.sin φ ^ 2 := by positivity
  have hcφ0 : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hlt⟩
  have hcφ1 : Real.cos φ < 1 := by nlinarith [Real.sin_sq_add_cos_sq φ, Real.cos_le_one φ]
  rcases h2 with h2 | h2 | h2
  · have : 0 < Real.sin φ ^ 2 * c ^ 2 := by positivity
    linarith
  · -- `2 (1 + cos φ) c² = 1`
    have h5 : 2 * (1 + Real.cos φ) * c ^ 2 = 1 := by
      have h6 : (1 - Real.cos φ) * (2 * (1 + Real.cos φ) * c ^ 2 - 1) = 0 := by
        rw [Real.sin_sq] at h3; linear_combination h3 - h2
      rcases mul_eq_zero.1 h6 with h | h <;> linarith
    rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5n
    · have : c = 1 / 2 := by rw [hc]; push_cast; exact Real.cos_pi_div_three
      rw [this] at h5; nlinarith
    · have : c ^ 2 = 1 / 2 := by
        rw [hc]; push_cast; rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [this] at h5; linarith
    · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast h5n
      have h7 : Real.cos (Real.pi / 4) < c := by
        rw [hc]
        refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
        exact div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
      have h8 : 1 / 2 < c ^ 2 := by
        have : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
          rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [← this]
        exact pow_lt_pow_left₀ h7 (by rw [Real.cos_pi_div_four]; positivity) two_ne_zero
      nlinarith
  · have h4 : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
      rw [Real.cos_two_mul, Real.sin_sq]; ring
    have h5 : c ^ 2 < 1 := by nlinarith
    have h6 := mul_lt_mul_of_pos_left h5 hs2
    linarith

/-! ### Long orbits -/

/-- **Proposition 9.3 (Long orbits)**: the measure `μ_{u,p}` has at most `3 d + 1` atoms, so
`E_m = 0` for `m ≥ 3 d + 1`. -/
theorem MassSet.long_orbits (hS : MassSet K S) (hn : 3 * K.d + 1 ≤ n) : ES K S n = 0 := by
  obtain ⟨u, -, -, m, hm, he⟩ := hS.ES_attained n
  rw [he]
  set F : Finset ℝ := insert 0 (((planes K).image fun w => ang w u) ∪
    ((planes K).image fun w => -ang w u)) with hF
  refine kappa_eq_zero_of_finset F ?_ ?_
  · have : ∀ᵐ x ∂(nu m u), x ∈ F := by
      refine ae_nu (by simp [hF]) fun w hw => ?_
      have hw' : w ∈ planes K := by by_contra hc; exact hw ((hS.mass m hm).supp w hc)
      simp only [hF, mem_insert, mem_union, mem_image]
      exact ⟨Or.inr (Or.inl ⟨w, hw', rfl⟩), Or.inr (Or.inr ⟨w, hw', rfl⟩)⟩
    rwa [ae_iff] at this
  · refine (card_insert_le _ _).trans ?_
    have h1 := card_union_le ((planes K).image fun w => ang w u)
      ((planes K).image fun w => -ang w u)
    have h2 := card_image_le (s := planes K) (f := fun w => ang w u)
    have h3 := card_image_le (s := planes K) (f := fun w => -ang w u)
    have h4 := card_planes K
    have h5 : K.d = 2 * K.h := rfl
    omega

/-- **Proposition 9.3, the share**: for `k ≥ 3 d + 2 = n` points the limit of `Λ_k / B_k` is
`0`. -/
theorem MassSet.long_orbits_share (hS : MassSet K S) (hk : K.n ≤ k) :
    Tendsto (fun L => LamS K S k L / B (k - 1) (phiL K.d L)) (𝓝[>] 0) (𝓝 0) := by
  have h : K.n = 3 * K.d + 2 := rfl
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have := hS.tendsto_ratio (n := n) (by omega)
  rwa [hS.long_orbits (n := n) (by omega), mul_zero] at this

/-! ### Four orthonormal points -/

/-- **Proposition 9.4 (Four orthonormal points)**: if the Gram matrix of four points is the
identity, `g` has an eigen-angle of absolute value at least `3π/4`, and `Δ(g) ≥ Δ_{3π/8}`. The
masses are those of an arbitrary unit vector of `V`. -/
theorem four_orthonormal (hm : IsMass K m) (h : toep 4 (nu m t) = 1) :
    (∃ w ∈ planes K, 3 * Real.pi / 4 ≤ |rep (ang w t)|) ∧
      Dref K.d (3 * Real.pi / 8) ≤ defT K t := by
  have hpi := Real.pi_pos
  have hr : ∀ j : Fin 4, j ≠ 0 →
      (1 - ∑ w, m w) + ∑ w, m w * Real.cos ((j : ℝ) * ang w t) = 0 := by
    intro j hj
    have := toep_nu_apply hm t j 0
    rw [h, Matrix.one_apply_ne hj] at this
    simpa using this.symm
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  have h3 := hr 3 (by decide)
  have e1 : ((1 : Fin 4) : ℝ) = 1 := by norm_num
  have e2 : ((2 : Fin 4) : ℝ) = 2 := by norm_num
  have e3 : ((3 : Fin 4) : ℝ) = 3 := by norm_num
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  simp only [one_mul] at h1
  set s := √2 / 2 with hs
  have hs2 : s ^ 2 = 1 / 2 := by rw [hs, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by nlinarith
  -- the identity of the paper, with `s = 1/√2`
  set q : ℝ → ℝ := fun c => (c - s) ^ 2 * (c + s) with hq
  have hid : ∀ x : ℝ, q (Real.cos x) = 1 / 4 * Real.cos (3 * x) - s / 2 * Real.cos (2 * x) +
      1 / 4 * Real.cos x := fun x => by
    rw [hq, Real.cos_three_mul, Real.cos_two_mul]
    linear_combination (s - Real.cos x) * hs2
  have hsum : (1 - ∑ w, m w) * q 1 + ∑ w, m w * q (Real.cos (ang w t)) = 0 := by
    have hq1 : q 1 = 1 / 4 - s / 2 + 1 / 4 := by simpa using hid 0
    have : ∑ w, m w * q (Real.cos (ang w t)) = 1 / 4 * ∑ w, m w * Real.cos (3 * ang w t) -
        s / 2 * ∑ w, m w * Real.cos (2 * ang w t) + 1 / 4 * ∑ w, m w * Real.cos (ang w t) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => by rw [hid]; ring
    rw [this, hq1]; linear_combination 1 / 4 * h3 - s / 2 * h2 + 1 / 4 * h1
  -- an atom with `cos θ ≤ -1/√2`
  obtain ⟨w, hw, hcw⟩ : ∃ w ∈ planes K, Real.cos (ang w t) ≤ -s := by
    by_contra hcon
    push Not at hcon
    have hq0 : ∀ w ∈ planes K, 0 ≤ q (Real.cos (ang w t)) := fun w hw =>
      mul_nonneg (sq_nonneg _) (by linarith [hcon w hw])
    have hnn : ∀ w, 0 ≤ m w * q (Real.cos (ang w t)) := fun w => by
      by_cases hw : w ∈ planes K
      · exact mul_nonneg (hm.nonneg w) (hq0 w hw)
      · rw [hm.supp w hw, zero_mul]
    have hq1 : 0 < q 1 := mul_pos (pow_pos (by linarith) 2) (by linarith)
    have h01 := mul_nonneg (sub_nonneg.2 hm.sum_le) hq1.le
    have h02 := sum_nonneg fun w (_ : w ∈ univ) => hnn w
    have h03 : 1 - ∑ w, m w = 0 := by
      have : (1 - ∑ w, m w) * q 1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hq1.ne'
    have h04 : ∑ w, m w * q (Real.cos (ang w t)) = 0 := by linarith
    have h05 : ∀ w, m w * Real.cos (ang w t) = m w * s := by
      intro w
      have := (sum_eq_zero_iff_of_nonneg fun w _ => hnn w).1 h04 w (mem_univ w)
      rcases mul_eq_zero.1 this with h | h
      · rw [h]; simp
      · by_cases hw : w ∈ planes K
        · rcases mul_eq_zero.1 h with h | h
          · rw [show Real.cos (ang w t) = s by linarith [pow_eq_zero_iff two_ne_zero |>.1 h]]
          · linarith [hcon w hw]
        · rw [hm.supp w hw]; simp
    rw [h03, zero_add, sum_congr rfl fun w _ => h05 w, ← sum_mul] at h1
    have : ∑ w, m w = 1 := by linarith
    rw [this] at h1; linarith
  constructor
  · refine ⟨w, hw, ?_⟩
    by_contra hcon
    push Not at hcon
    have h4 : Real.cos (3 * Real.pi / 4) < Real.cos |rep (ang w t)| :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hcon
    rw [Real.cos_abs, cos_rep, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four] at h4
    linarith
  · by_contra hcon
    push Not at hcon
    have h38 : 3 * Real.pi / 8 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, by linarith⟩
    have hrange : defT K t ∈ Set.Icc 0 (Dref K.d (Real.pi / 2)) := ⟨defT_nonneg K t,
      hcon.le.trans ((strictMonoOn_Dref K.d).monotoneOn h38 ⟨by positivity, le_rfl⟩ h38.2)⟩
    obtain ⟨hp, he⟩ := phiL_spec hrange
    have h5 := abs_sin_half_le hp he.ge hw
    have h6 : phiL K.d (defT K t) < 3 * Real.pi / 8 := by
      by_contra hc
      push Not at hc
      have := (strictMonoOn_Dref K.d).monotoneOn h38 hp hc
      rw [he] at this
      linarith
    have h7 : Real.sin (phiL K.d (defT K t)) < Real.sin (3 * Real.pi / 8) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hp.1]) h38.2 h6
    have h8 : Real.sin (ang w t / 2) ^ 2 < Real.sin (3 * Real.pi / 8) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (h5.trans_lt h7) (abs_nonneg _) two_ne_zero
    have h9 : Real.cos (ang w t) = 1 - 2 * Real.sin (ang w t / 2) ^ 2 := by
      have := Real.cos_two_mul' (ang w t / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      nlinarith [Real.sin_sq_add_cos_sq (ang w t / 2)]
    have h10 : -s = 1 - 2 * Real.sin (3 * Real.pi / 8) ^ 2 := by
      have h11 := Real.cos_two_mul' (3 * Real.pi / 8)
      rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four] at h11
      nlinarith [Real.sin_sq_add_cos_sq (3 * Real.pi / 8)]
    linarith

lemma Dref_three_pi_div_eight (d : ℕ) : Dref d (3 * Real.pi / 8) =
    (2 * d * (1 - √(2 - √2) / 2) + 2 * (1 + √2 / 2)) / (3 * d + 2) := by
  have h1 : Real.cos (3 * Real.pi / 8) = √(2 - √2) / 2 := by
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_eight]
  have h2 : Real.cos (2 * (3 * Real.pi / 8)) = -(√2 / 2) := by
    rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  rw [Dref, h1, h2]; ring

/-- **Proposition 9.4, the three values** `0.73543`, `0.59662` and `0.51120` of `Δ_{3π/8}`, each
rounded to five decimals. -/
theorem Dref_three_pi_div_eight_values :
    |Dref 2 (3 * Real.pi / 8) - 0.73543| < 0.000005 ∧
      |Dref 4 (3 * Real.pi / 8) - 0.59662| < 0.000005 ∧
      |Dref 8 (3 * Real.pi / 8) - 0.51120| < 0.000005 := by
  have h1 : (1.414213562 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < (1.414213563 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : (0.76536686 : ℝ) < √(2 - √2) := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have h4 : √(2 - √2) < (0.76536687 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith)
  refine ⟨?_, ?_, ?_⟩ <;> rw [Dref_three_pi_div_eight, abs_lt] <;> push_cast <;>
    constructor <;> norm_num <;> linarith

/-! ### An arbitrary unit vector -/

/-- All distributions of mass over the planes of `K`: those of the unit vectors of `V`. -/
def allMass (K : Alg) : Set (Pl → ℝ) := {m | IsMass K m}

lemma massSet_allMass (K : Alg) : MassSet K (allMass K) where
  mass _ h := h
  nonempty := ⟨0, ⟨fun _ => le_rfl, fun _ _ => rfl, by simp⟩⟩
  compact := by
    have hb : IsCompact (Set.pi Set.univ fun _ : Pl => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hb.of_isClosed_subset ?_ ?_
    · have : allMass K = (⋂ w, {m : Pl → ℝ | 0 ≤ m w}) ∩
          (⋂ w ∈ (planes K : Set Pl)ᶜ, {m : Pl → ℝ | m w = 0}) ∩ {m | ∑ w, m w ≤ 1} := by
        ext m
        simp only [allMass, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          mem_coe]
        exact ⟨fun h => ⟨⟨h.nonneg, h.supp⟩, h.sum_le⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
      rw [this]
      refine ((isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)).inter
        (isClosed_biInter fun w _ => isClosed_eq (continuous_apply w) continuous_const)).inter
        (isClosed_le (by fun_prop) continuous_const)
    · intro m hm w _
      exact ⟨hm.nonneg w, (single_le_sum (fun w _ => hm.nonneg w) (mem_univ w)).trans hm.sum_le⟩

/-- **Proposition 11.1, the constants**: `4^{m-1} E'_m` is `1` for `m = 1, 2, 3` and less than `1`
for `m ≥ 4`. -/
theorem ES_allMass (K : Alg) : ES K (allMass K) 1 = 1 ∧ ES K (allMass K) 2 = 1 / 4 ∧
    ES K (allMass K) 3 = 1 / 16 ∧ ∀ n : ℕ, 4 ≤ n → ES K (allMass K) n < 4 ^ (1 - (n : ℤ)) := by
  have hS := massSet_allMass K
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_, fun n hn => hS.ES_lt hn⟩
  · have := hS.ES_le_four (n := 1) le_rfl
    norm_num at this ⊢; exact this
  · have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have := nu_prob (isMass_pair K h1) om
    refine le_trans (le_of_eq ?_) (hS.le_ES (om_mem K) nsq_om (isMass_pair K h1))
    rw [kappa_one (nu_onUnit nsq_om) (nu_symm _ _), integral_pair_om h1]; norm_num
  · have := hS.ES_le_four (n := 2) (by norm_num)
    norm_num at this ⊢; exact this
  · rw [← kappa_pair_om]
    exact hS.le_ES (om_mem K) nsq_om (isMass_pair K ⟨by norm_num, by norm_num⟩)
  · have := hS.ES_le_four (n := 3) (by norm_num)
    norm_num at this ⊢; exact this
  · rw [← kappa_star_om]
    exact hS.le_ES (om_mem K) nsq_om (isMass_star K)

/-- The least eigenvalue of `[[1, x], [x, 1]]` is `1 - |x|`. -/
lemma lamMin_two {M : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ} (hM : M = !![1, x; x, 1]) :
    lamMin M = 1 - |x| := by
  have hH : M.IsHermitian := by
    rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hq : ∀ c : Fin 2 → ℝ, c ⬝ᵥ (M.mulVec c) = c 0 ^ 2 + c 1 ^ 2 + 2 * x * (c 0 * c 1) :=
    fun c => by
      rw [hM]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have hcc : ∀ c : Fin 2 → ℝ, c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 := fun c => by
    simp only [dotProduct, Fin.sum_univ_two]; ring
  refine le_antisymm ?_ ((le_lamMin_iff hH two_pos).2 fun c => ?_)
  · rcases le_total 0 x with h | h
    · have := lamMin_mul_le hH two_pos ![1, -1]
      rw [hq, hcc] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [abs_of_nonneg h]; linarith
    · have := lamMin_mul_le hH two_pos ![1, 1]
      rw [hq, hcc] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [abs_of_nonpos h]; linarith
  · rw [hq, hcc]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; nlinarith [mul_nonneg h (sq_nonneg (c 0 + c 1))]
    · rw [abs_of_nonpos h]; nlinarith [mul_nonneg (neg_nonneg.2 h) (sq_nonneg (c 0 - c 1))]

/-- The Gram matrix of two points. -/
lemma toep_two (hm : IsMass K m) (t : Fin 4 → ℝ) : toep 2 (nu m t) =
    !![1, (1 - ∑ w, m w) + ∑ w, m w * Real.cos (ang w t);
      (1 - ∑ w, m w) + ∑ w, m w * Real.cos (ang w t), 1] := by
  ext i j
  rw [toep_nu_apply hm]
  fin_cases i <;> fin_cases j <;> simp

/-- **Proposition 11.1, two points**: with an arbitrary unit vector of `V` in place of the
trace-free part of an idempotent, `Λ'_2(L) = min{1, B_2(L)}`. -/
theorem two_points_allMass (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamS K (allMass K) 2 (Dref K.d φ) = min 1 (B 1 φ) := by
  have hpi := Real.pi_pos
  have hS := massSet_allMass K
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  refine le_antisymm (le_min (hS.LamS_le_one (by norm_num) (Dref_nonneg _ _))
    (hS.chebyshev (n := 1) le_rfl hφ)) ?_
  have key : ∀ ψ ∈ Set.Icc 0 (Real.pi / 4), ψ ≤ φ → B 1 ψ ≤ LamS K (allMass K) 2 (Dref K.d φ) := by
    intro ψ hψ h
    have h2 := hS.le_LamS (k := 2) (by norm_num) (tref_mem K ψ) (isMass_pair K h1)
      (L := Dref K.d φ) (by
        rw [defT_tref]
        exact (strictMonoOn_Dref K.d).monotoneOn ⟨hψ.1, by linarith [hψ.2]⟩ hφ h)
    refine le_trans (le_of_eq ?_) h2
    have hc : 0 ≤ Real.cos (2 * ψ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
    rw [lamMin_two (toep_two (isMass_pair K h1) _), sum_massPair, sum_massPair_one,
      (ang_tref ψ).2.2, sub_self, zero_add, one_mul, abs_of_nonneg hc, B_one, Real.cos_two_mul,
      Real.sin_sq]
    ring
  rcases le_total φ (Real.pi / 4) with h | h
  · exact (min_le_right _ _).trans (key φ ⟨hφ.1, h⟩ le_rfl)
  · refine (min_le_left _ _).trans (le_trans ?_ (key (Real.pi / 4) ⟨by positivity, le_rfl⟩ h))
    rw [B_one, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

end RotationSeparation
