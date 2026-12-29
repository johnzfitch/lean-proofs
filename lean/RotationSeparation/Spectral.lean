/-
"How many points can a rotation separate?", the spectral measure `ν` of Definition 2.1 and
Section 8.1 for a distribution `m` of mass over the turning planes, the measure `μ_{u,p}` of
Definition 6.1, and the two suprema `Λ_k(L)` and `E_m` over a set `S` of mass distributions.

The set `S` is a parameter: the masses of the primitive idempotents give the paper's `Λ_k` and
`E_m`, and all distributions of mass `1` give `Λ'_k` and `E'_m` of Proposition 11.1. This file
proves the Chebyshev bound (Theorem 1.3) and the attainment of `E_m` (Lemma 7.3) for every compact
`S`.
-/
import RotationSeparation.Extremal
import RotationSeparation.HalfAngle
import RotationSeparation.Narrow
import RotationSeparation.Weights
import Mathlib.Topology.Semicontinuity.Basic

namespace RotationSeparation

open MeasureTheory Polynomial Finset Filter Topology

/-- A distribution of the squared length `1` of a unit vector of `V` over the turning planes of
`H₃(K)`: `m w` is the squared length in the plane `w`, and the rest, `1 - ∑ m w`, is the squared
length in the fixed plane of trace-free diagonal matrices. -/
structure IsMass (K : Alg) (m : Pl → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ m w
  supp : ∀ w ∉ planes K, m w = 0
  sum_le : ∑ w, m w ≤ 1

/-- The spectral measure: mass `m w / 2` at each of the two angles `± ang w t` of the plane `w`, and
the rest at `0` (Definition 2.1). With `u` in place of `t` it is `μ_{u,p}` of Definition 6.1. -/
noncomputable def nu (m : Pl → ℝ) (t : Fin 4 → ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ∑ w, m w) • Measure.dirac 0 +
    ∑ w, ENNReal.ofReal (m w / 2) • (Measure.dirac (ang w t) + Measure.dirac (-ang w t))

variable {K : Alg} {m : Pl → ℝ} {t u : Fin 4 → ℝ}

lemma integral_nu (hm : IsMass K m) (t : Fin 4 → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(nu m t) =
      (1 - ∑ w, m w) * f 0 + ∑ w, m w / 2 * (f (ang w t) + f (-ang w t)) := by
  have hd : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a => integrable_dirac (by simp)
  have h1 : ∀ w, Integrable f (ENNReal.ofReal (m w / 2) •
      (Measure.dirac (ang w t) + Measure.dirac (-ang w t))) := fun w =>
    ((hd _).add_measure (hd _)).smul_measure ENNReal.ofReal_ne_top
  rw [nu, integral_add_measure ((hd 0).smul_measure ENNReal.ofReal_ne_top)
    (integrable_finsetSum_measure.2 fun w _ => h1 w), integral_smul_measure, integral_dirac,
    integral_finsetSum_measure fun w _ => h1 w,
    ENNReal.toReal_ofReal (sub_nonneg.2 hm.sum_le), smul_eq_mul]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [integral_smul_measure, integral_add_measure (hd _) (hd _), integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by have := hm.nonneg w; positivity), smul_eq_mul]

lemma nu_prob (hm : IsMass K m) (t : Fin 4 → ℝ) : IsProbabilityMeasure (nu m t) := by
  constructor
  rw [nu]
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul, mul_one]
  have h2 : ∀ w, ENNReal.ofReal (m w / 2) * (1 + 1) = ENNReal.ofReal (m w) := fun w => by
    rw [show (1 + 1 : ENNReal) = ENNReal.ofReal 2 by norm_num [ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by have := hm.nonneg w; positivity), div_mul_cancel₀ _ two_ne_zero]
  simp only [h2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => hm.nonneg w,
    ← ENNReal.ofReal_add (sub_nonneg.2 hm.sum_le) (sum_nonneg fun w _ => hm.nonneg w),
    sub_add_cancel, ENNReal.ofReal_one]

/-- What holds at `0` and at all angles that carry mass holds almost everywhere. -/
lemma ae_nu {p : ℝ → Prop} (h0 : p 0) (h : ∀ w, m w ≠ 0 → p (ang w t) ∧ p (-ang w t)) :
    ∀ᵐ x ∂(nu m t), p x := by
  rw [nu, ae_add_measure_iff, ae_finsetSum_measure_iff]
  refine ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact h0) _, fun w _ => ?_⟩
  by_cases hw : m w = 0
  · simp [hw]
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
    exact h w hw

lemma nu_map {f : ℝ → ℝ} (hf : Measurable f) :
    (nu m t).map f = ENNReal.ofReal (1 - ∑ w, m w) • Measure.dirac (f 0) +
      ∑ w, ENNReal.ofReal (m w / 2) •
        (Measure.dirac (f (ang w t)) + Measure.dirac (f (-ang w t))) := by
  have h1 : ∀ (c : ENNReal) (μ : Measure ℝ), (c • μ).map f = c • μ.map f := fun c μ => by
    rw [← Measure.mapₗ_apply_of_measurable hf, map_smul, Measure.mapₗ_apply_of_measurable hf]
  rw [nu, Measure.map_add _ _ hf, h1, Measure.map_dirac' hf]
  congr 1
  rw [← Measure.mapₗ_apply_of_measurable hf, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Measure.mapₗ_apply_of_measurable hf, h1, Measure.map_add _ _ hf, Measure.map_dirac' hf,
    Measure.map_dirac' hf]

lemma nu_symm (m : Pl → ℝ) (t : Fin 4 → ℝ) : IsSymm (nu m t) := by
  rw [IsSymm, nu_map measurable_neg, nu, neg_zero]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [neg_neg, add_comm]

/-- The measure of `p` under `exp(su)` is the image of `μ_{u,p}` under `x ↦ s x`. -/
lemma nu_smul (m : Pl → ℝ) (s : ℝ) (u : Fin 4 → ℝ) : nu m (s • u) = scale (nu m u) s := by
  rw [scale, nu_map (by fun_prop), nu, mul_zero]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [ang_smul, mul_neg]

lemma nu_onUnit (hu : nsq u = 1) : OnUnit (nu m u) := by
  have : ∀ᵐ x ∂(nu m u), x ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ae_nu (by simp) fun w _ => ?_
    have := abs_le.1 (abs_ang_le_one hu w)
    exact ⟨this, by constructor <;> linarith [this.1, this.2]⟩
  rwa [ae_iff] at this

/-! ### The Toeplitz matrix depends on the angles modulo `2π` only -/

lemma toep_nu_apply (hm : IsMass K m) (t : Fin 4 → ℝ) {k : ℕ} (i j : Fin k) :
    toep k (nu m t) i j =
      (1 - ∑ w, m w) + ∑ w, m w * Real.cos (((i : ℝ) - j) * ang w t) := by
  rw [toep, Matrix.of_apply, integral_nu hm]
  rw [mul_zero, Real.cos_zero, mul_one]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [mul_neg, Real.cos_neg]; ring

lemma toep_nu_congr (hm : IsMass K m) {t t' : Fin 4 → ℝ}
    (h : ∀ w ∈ planes K, ∃ N : ℤ, ang w t = ang w t' + 2 * Real.pi * N) (k : ℕ) :
    toep k (nu m t) = toep k (nu m t') := by
  ext i j
  rw [toep_nu_apply hm, toep_nu_apply hm]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ planes K
  · obtain ⟨N, hN⟩ := h w hw
    congr 1
    rw [hN]
    have : ((i : ℝ) - j) * (ang w t' + 2 * Real.pi * N) =
        ((i : ℝ) - j) * ang w t' + ((((i : ℤ) - (j : ℤ)) * N : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  · rw [hm.supp w hw, zero_mul, zero_mul]

lemma defT_congr {t t' : Fin 4 → ℝ}
    (h : ∀ w ∈ planes K, ∃ N : ℤ, ang w t = ang w t' + 2 * Real.pi * N) :
    defT K t = defT K t' := by
  rw [defT_eq, defT_eq]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨N, hN⟩ := h w hw
  rw [cos_of_eq_add hN]

/-- If every angle that carries mass is a multiple of `2π`, the points coincide and the least
eigenvalue is `0`. -/
lemma lamMin_eq_zero_of_cos (hm : IsMass K m) {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ w ∈ planes K, Real.cos (ang w t) = 1) : lamMin (toep k (nu m t)) = 0 := by
  have : toep k (nu m t) = toep k (nu m 0) := by
    refine toep_nu_congr hm (fun w hw => ?_) k
    obtain ⟨N, hN⟩ := (Real.cos_eq_one_iff _).1 (h w hw)
    exact ⟨N, by rw [ang_zero_right, ← hN]; ring⟩
  rw [this]
  have hp := nu_prob hm 0
  refine le_antisymm ?_ (lamMin_toep_nonneg _ (by omega))
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h1 := lamMin_mul_coeff_le (nu_symm m 0) (m := n) (X - C (1 : ℂ))
    ((natDegree_X_sub_C_le _).trans (by omega))
  have h2 : ∫ x, ‖(X - C (1 : ℂ)).eval (circ x)‖ ^ 2 ∂(nu m 0) = 0 := by
    rw [integral_nu hm]
    simp [ang_zero_right, circ_zero]
  have h3 : 1 ≤ ∑ l ∈ range (n + 1), ‖(X - C (1 : ℂ)).coeff l‖ ^ 2 := by
    have := single_le_sum (f := fun l => ‖(X - C (1 : ℂ)).coeff l‖ ^ 2)
      (fun l _ => by positivity) (mem_range.2 (by omega : 1 < n + 1))
    simpa [coeff_X, coeff_C, coeff_one] using this
  rw [h2] at h1
  by_contra hcon
  push Not at hcon
  nlinarith

/-! ### The Chebyshev bound for one pair -/

/-- **Theorem 1.3** for one torus element and one distribution of mass: if `Δ(exp t) ≤ Δ_φ` with
`φ ∈ [0, π/2]`, then `λ_k ≤ B_k`, where `k = n + 1`. -/
theorem lamMin_nu_le_B (hm : IsMass K m) {n : ℕ} (hn : 1 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (h : defT K t ≤ Dref K.d φ) :
    lamMin (toep (n + 1) (nu m t)) ≤ B n φ := by
  have hp := nu_prob hm t
  rcases eq_or_ne φ 0 with rfl | h0
  · rw [B_zero, lamMin_eq_zero_of_cos hm (by omega)]
    intro w hw
    have := abs_sin_half_le hφ h hw
    rw [Real.sin_zero] at this
    have h1 : Real.sin (ang w t / 2) = 0 := abs_nonpos_iff.1 this
    have h2 := Real.cos_two_mul' (ang w t / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    nlinarith [Real.sin_sq_add_cos_sq (ang w t / 2)]
  have hpos : 0 < φ := lt_of_le_of_ne hφ.1 h0.symm
  refine lamMin_le_B (nu_symm m t) hpos (by linarith [hφ.2, Real.pi_pos]) ?_
  refine ae_nu ?_ fun w hw => ?_
  · simpa using (sin_pos_of_mem hφ h0).le
  · have hw' : w ∈ planes K := by by_contra hc; exact hw (hm.supp w hc)
    have := abs_sin_half_le hφ h hw'
    refine ⟨this, ?_⟩
    rwa [neg_div, Real.sin_neg, abs_neg]

/-! ### The suprema -/

/-- A nonempty compact set of mass distributions. -/
structure MassSet (K : Alg) (S : Set (Pl → ℝ)) : Prop where
  mass : ∀ m ∈ S, IsMass K m
  compact : IsCompact S
  nonempty : S.Nonempty

/-- `Λ_k(L)`: the supremum of `λ_k` over the torus elements `exp(t)` with `Δ(exp t) ≤ L` and the
distributions of mass in `S`. -/
noncomputable def LamS (K : Alg) (S : Set (Pl → ℝ)) (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ t ∈ torus K, ∃ m ∈ S, defT K t ≤ L ∧ l = lamMin (toep k (nu m t))}

/-- `E_n = sup κ_n(μ_{u,m})` over the unit vectors `u` of the torus and the distributions in `S`. -/
noncomputable def ES (K : Alg) (S : Set (Pl → ℝ)) (n : ℕ) : ℝ :=
  sSup {r | ∃ u ∈ torus K, ∃ m ∈ S, nsq u = 1 ∧ r = kappa n (nu m u)}

variable {S : Set (Pl → ℝ)} {k n : ℕ} {L : ℝ}

lemma zero_mem_torus (K : Alg) : (0 : Fin 4 → ℝ) ∈ torus K := by
  cases K
  · exact ⟨rfl, by simp⟩
  · rfl
  · trivial

lemma MassSet.lamS_nonempty (hS : MassSet K S) (hL : 0 ≤ L) (k : ℕ) :
    {l | ∃ t ∈ torus K, ∃ m ∈ S, defT K t ≤ L ∧ l = lamMin (toep k (nu m t))}.Nonempty := by
  obtain ⟨m, hm⟩ := hS.nonempty
  exact ⟨_, 0, zero_mem_torus K, m, hm, by rwa [defT_zero], rfl⟩

lemma MassSet.lamS_bdd (hS : MassSet K S) (hk : 0 < k) (L : ℝ) :
    BddAbove {l | ∃ t ∈ torus K, ∃ m ∈ S, defT K t ≤ L ∧ l = lamMin (toep k (nu m t))} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, -, m, hm, -, rfl⟩
  have := nu_prob (hS.mass m hm) t
  exact lamMin_toep_le_one _ hk

lemma MassSet.le_LamS (hS : MassSet K S) (hk : 0 < k) (ht : t ∈ torus K) (hm : m ∈ S)
    (hL : defT K t ≤ L) : lamMin (toep k (nu m t)) ≤ LamS K S k L :=
  le_csSup (hS.lamS_bdd hk L) ⟨t, ht, m, hm, hL, rfl⟩

lemma MassSet.LamS_le (hS : MassSet K S) (hL : 0 ≤ L) {a : ℝ}
    (h : ∀ t ∈ torus K, ∀ m ∈ S, defT K t ≤ L → lamMin (toep k (nu m t)) ≤ a) :
    LamS K S k L ≤ a := by
  refine csSup_le (hS.lamS_nonempty hL k) ?_
  rintro _ ⟨t, ht, m, hm, hd, rfl⟩
  exact h t ht m hm hd

lemma MassSet.LamS_nonneg (hS : MassSet K S) (hk : 0 < k) (hL : 0 ≤ L) : 0 ≤ LamS K S k L := by
  obtain ⟨m, hm⟩ := hS.nonempty
  have := nu_prob (hS.mass m hm) 0
  exact (lamMin_toep_nonneg _ hk).trans
    (hS.le_LamS hk (zero_mem_torus K) hm (by rwa [defT_zero]))

lemma MassSet.LamS_le_one (hS : MassSet K S) (hk : 0 < k) (hL : 0 ≤ L) : LamS K S k L ≤ 1 :=
  hS.LamS_le hL fun t _ m hm _ => by
    have := nu_prob (hS.mass m hm) t
    exact lamMin_toep_le_one _ hk

lemma Dref_nonneg (d : ℕ) (φ : ℝ) : 0 ≤ Dref d φ := by
  unfold Dref
  have h1 := Real.cos_le_one φ
  have h2 := Real.cos_le_one (2 * φ)
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have := mul_nonneg h3 (sub_nonneg.2 h1)
  refine div_nonneg ?_ (by positivity)
  nlinarith

/-- **Theorem 1.3 (Chebyshev bound)** for a compact set `S` of mass distributions, with `k = n + 1`
and `L = Δ_φ`, `φ ∈ [0, π/2]`. -/
theorem MassSet.chebyshev (hS : MassSet K S) (hn : 1 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) : LamS K S (n + 1) (Dref K.d φ) ≤ B n φ :=
  hS.LamS_le (Dref_nonneg _ _) fun _ _ m hm h => lamMin_nu_le_B (hS.mass m hm) hn hφ h

/-! ### Attainment -/

/-- The unit vectors of the torus. -/
def unitTorus (K : Alg) : Set (Fin 4 → ℝ) := {u | u ∈ torus K ∧ nsq u = 1}

lemma isClosed_torus (K : Alg) : IsClosed (torus K) := by
  cases K with
  | C => exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
          (isClosed_eq (by fun_prop) (by fun_prop))
  | H => exact isClosed_eq (by fun_prop) (by fun_prop)
  | O => exact isClosed_univ

lemma isCompact_unitTorus (K : Alg) : IsCompact (unitTorus K) := by
  have hb : IsCompact (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hb.of_isClosed_subset ?_ ?_
  · refine (isClosed_torus K).inter (isClosed_eq ?_ continuous_const)
    unfold nsq; fun_prop
  · rintro u ⟨-, hu⟩ a -
    rw [nsq_eq] at hu
    have h0 : ∀ a, u a ^ 2 ≤ 1 := by
      intro a
      fin_cases a <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h0 a))

/-- The vertex `ω₁₂` as a unit vector of the torus. -/
noncomputable def om : Fin 4 → ℝ := ![0, 1 / 2, -1 / 2, 0]

lemma om_mem (K : Alg) : om ∈ torus K := by
  cases K
  · exact ⟨rfl, by norm_num [om]⟩
  · rfl
  · trivial

lemma nsq_om : nsq om = 1 := by rw [nsq_eq]; simp [om]; norm_num

lemma MassSet.exists_ES (hS : MassSet K S) (n : ℕ) :
    ∃ u ∈ torus K, nsq u = 1 ∧ ∃ m ∈ S, (∀ v ∈ torus K, nsq v = 1 → ∀ m' ∈ S,
      kappa n (nu m' v) ≤ kappa n (nu m u)) := by
  have hcomp : IsCompact (unitTorus K ×ˢ S) := (isCompact_unitTorus K).prod hS.compact
  have hne : (unitTorus K ×ˢ S).Nonempty := by
    obtain ⟨m, hm⟩ := hS.nonempty
    exact ⟨(om, m), ⟨om_mem K, nsq_om⟩, hm⟩
  set F : (Fin 4 → ℝ) × (Pl → ℝ) → ℝ := fun p => kappa n (nu p.2 p.1) with hF
  have hF' : ∀ p, F p = ⨅ q : {q : ℝ[X] // q.Monic ∧ q.natDegree = n},
      ∫ x, q.1.eval x ^ 2 ∂(nu p.2 p.1) := by
    intro p
    rw [hF, iInf]
    refine congrArg sInf (Set.ext fun r => ?_)
    constructor
    · rintro ⟨q, h1, h2, rfl⟩; exact ⟨⟨q, h1, h2⟩, rfl⟩
    · rintro ⟨⟨q, h1, h2⟩, rfl⟩; exact ⟨q, h1, h2, rfl⟩
  have husc : UpperSemicontinuousOn F (unitTorus K ×ˢ S) := by
    rw [show F = fun p => ⨅ q : {q : ℝ[X] // q.Monic ∧ q.natDegree = n},
      ∫ x, q.1.eval x ^ 2 ∂(nu p.2 p.1) from funext hF']
    refine upperSemicontinuousOn_ciInf (fun p _ => ?_) fun q => ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact integral_nonneg fun _ => sq_nonneg _
    · refine ContinuousOn.upperSemicontinuousOn ?_
      have hang := continuous_ang
      have : ContinuousOn (fun p : (Fin 4 → ℝ) × (Pl → ℝ) => (1 - ∑ w, p.2 w) * q.1.eval 0 ^ 2 +
          ∑ w, p.2 w / 2 * (q.1.eval (ang w p.1) ^ 2 + q.1.eval (-ang w p.1) ^ 2))
          (unitTorus K ×ˢ S) := by
        refine Continuous.continuousOn ?_
        have hq := q.1.continuous
        have h1 : ∀ w, Continuous fun p : (Fin 4 → ℝ) × (Pl → ℝ) => q.1.eval (ang w p.1) :=
          fun w => hq.comp ((hang w).comp continuous_fst)
        have h2 : ∀ w, Continuous fun p : (Fin 4 → ℝ) × (Pl → ℝ) => q.1.eval (-ang w p.1) :=
          fun w => hq.comp ((hang w).comp continuous_fst).neg
        fun_prop
      refine this.congr fun p hp => ?_
      exact integral_nu (hS.mass p.2 hp.2) p.1 fun x => q.1.eval x ^ 2
  obtain ⟨p, hp, hmax⟩ := husc.exists_isMaxOn hne hcomp
  exact ⟨p.1, hp.1.1, hp.1.2, p.2, hp.2, fun v hv1 hv2 m' hm' => hmax (a := (v, m'))
    ⟨⟨hv1, hv2⟩, hm'⟩⟩

lemma MassSet.ES_bdd (hS : MassSet K S) (n : ℕ) :
    BddAbove {r | ∃ u ∈ torus K, ∃ m ∈ S, nsq u = 1 ∧ r = kappa n (nu m u)} := by
  obtain ⟨u, -, -, m, -, h⟩ := hS.exists_ES n
  refine ⟨kappa n (nu m u), ?_⟩
  rintro _ ⟨v, hv, m', hm', h1, rfl⟩
  exact h v hv h1 m' hm'

lemma MassSet.le_ES (hS : MassSet K S) (hu : u ∈ torus K) (h1 : nsq u = 1) (hm : m ∈ S) :
    kappa n (nu m u) ≤ ES K S n := le_csSup (hS.ES_bdd n) ⟨u, hu, m, hm, h1, rfl⟩

/-- **Lemma 7.3 (Attainment)**: `E_n` is a maximum. -/
theorem MassSet.ES_attained (hS : MassSet K S) (n : ℕ) :
    ∃ u ∈ torus K, nsq u = 1 ∧ ∃ m ∈ S, ES K S n = kappa n (nu m u) := by
  obtain ⟨u, hu, h1, m, hm, h⟩ := hS.exists_ES n
  refine ⟨u, hu, h1, m, hm, le_antisymm ?_ (hS.le_ES hu h1 hm)⟩
  refine csSup_le ⟨_, u, hu, m, hm, h1, rfl⟩ ?_
  rintro _ ⟨v, hv, m', hm', h2, rfl⟩
  exact h v hv h2 m' hm'

lemma MassSet.ES_le (hS : MassSet K S) {a : ℝ}
    (h : ∀ u ∈ torus K, nsq u = 1 → ∀ m ∈ S, kappa n (nu m u) ≤ a) : ES K S n ≤ a := by
  obtain ⟨u, hu, h1, m, hm, he⟩ := hS.ES_attained n
  rw [he]; exact h u hu h1 m hm

lemma MassSet.ES_nonneg (hS : MassSet K S) (n : ℕ) : 0 ≤ ES K S n := by
  obtain ⟨u, hu, h1, m, hm, he⟩ := hS.ES_attained n
  rw [he]; exact kappa_nonneg _ _

end RotationSeparation
