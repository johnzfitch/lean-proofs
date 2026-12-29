/-
"How many points can a rotation separate?", Section 7 and Proposition 8.6: the constants `E_m` for
a set `S` of mass distributions with the properties of those of the primitive idempotents of
`H₃(K)`, and Theorem 1.5 for `Λ_k` of such a set.

Two proofs differ from the paper's. Proposition 8.6 (`E_1 = 3/4`) is proved there by a calculation
with derivations of the Jordan algebra; here only the masses `3 a_i a_j` of the three blocks are
used, and the bound `∑ m_w ⟨ω, u⟩² ≤ 3/4` is an inequality between real numbers, one case for each
choice of a fastest plane in every block. And the step "the support is one of three point sets" of
Proposition 7.5 uses that a unit vector with `|⟨ω, u⟩| = 1` is `± ω`.
-/
import RotationSeparation.ThreePoints

namespace RotationSeparation

open MeasureTheory Polynomial Finset Filter Topology

variable {K : Alg} {S : Set (Pl → ℝ)} {m : Pl → ℝ} {u : Fin 4 → ℝ}

/-! ### The Chebyshev–Lobatto measures -/

/-- `χ₂ = ¼ δ_{-1} + ½ δ_0 + ¼ δ_1`. -/
noncomputable def chi2 : Measure ℝ :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (-1) + ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 4) • Measure.dirac 1

/-- `χ₃ = ⅙ (δ_{-1} + δ_1) + ⅓ (δ_{-1/2} + δ_{1/2})`. -/
noncomputable def chi3 : Measure ℝ :=
  ENNReal.ofReal (1 / 6) • (Measure.dirac (-1) + Measure.dirac 1) +
    ENNReal.ofReal (1 / 3) • (Measure.dirac (-1 / 2) + Measure.dirac (1 / 2))

lemma integrable_dirac' (f : ℝ → ℝ) (a : ℝ) : Integrable f (Measure.dirac a) :=
  integrable_dirac (by simp)

lemma integral_chi2 (f : ℝ → ℝ) : ∫ x, f x ∂chi2 = f (-1) / 4 + f 0 / 2 + f 1 / 4 := by
  have h : ∀ (c a : ℝ), Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun c a =>
    (integrable_dirac' f a).smul_measure ENNReal.ofReal_ne_top
  rw [chi2, integral_add_measure ((h _ _).add_measure (h _ _)) (h _ _),
    integral_add_measure (h _ _) (h _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  ring

lemma integral_chi3 (f : ℝ → ℝ) :
    ∫ x, f x ∂chi3 = (f (-1) + f 1) / 6 + (f (-1 / 2) + f (1 / 2)) / 3 := by
  have h := integrable_dirac' f
  rw [chi3, integral_add_measure (((h _).add_measure (h _)).smul_measure ENNReal.ofReal_ne_top)
    (((h _).add_measure (h _)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, integral_add_measure (h _) (h _), smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  ring

lemma kappa_congr {μ ν : Measure ℝ} (h : ∀ q : ℝ[X], ∫ x, q.eval x ^ 2 ∂μ = ∫ x, q.eval x ^ 2 ∂ν)
    (n : ℕ) : kappa n μ = kappa n ν := by
  unfold kappa; simp only [h]

lemma eval_quad {q : ℝ[X]} (hq : q.Monic) (h2 : q.natDegree = 2) (x : ℝ) :
    q.eval x = q.coeff 0 + q.coeff 1 * x + x ^ 2 := by
  have h : q.coeff 2 = 1 := by have := hq.coeff_natDegree; rwa [h2] at this
  rw [eval_eq_sum_range, h2, sum_range_succ, sum_range_succ, sum_range_one, h]; ring

lemma eval_cubic {q : ℝ[X]} (hq : q.Monic) (h3 : q.natDegree = 3) (x : ℝ) :
    q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 + x ^ 3 := by
  have h : q.coeff 3 = 1 := by have := hq.coeff_natDegree; rwa [h3] at this
  rw [eval_eq_sum_range, h3, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, h]
  ring

/-- **Lemma 7.2, `χ₂`**: `κ₂(χ₂) = 1/4`. -/
theorem kappa_chi2 : kappa 2 chi2 = 1 / 4 := by
  refine le_antisymm ?_ (le_kappa fun q hq h2 => ?_)
  · have hm : (X ^ 2 - C (1 / 2 : ℝ)).Monic := monic_X_pow_sub_C _ two_ne_zero
    refine (kappa_le hm natDegree_X_pow_sub_C).trans (le_of_eq ?_)
    rw [integral_chi2]; norm_num
  · rw [integral_chi2]
    simp only [eval_quad hq h2]
    nlinarith [sq_nonneg (2 * q.coeff 0 + 1), sq_nonneg (q.coeff 1)]

/-- **Lemma 7.2, `χ₃`**: `κ₃(χ₃) = 1/16`. -/
theorem kappa_chi3 : kappa 3 chi3 = 1 / 16 := by
  refine le_antisymm ?_ (le_kappa fun q hq h3 => ?_)
  · have hd : (C (3 / 4 : ℝ) * X).natDegree < (X ^ 3 : ℝ[X]).natDegree := by
      rw [natDegree_X_pow, natDegree_C_mul (by norm_num), natDegree_X]; norm_num
    have hm : (X ^ 3 - C (3 / 4 : ℝ) * X).Monic :=
      (monic_X_pow 3).sub_of_left (degree_lt_degree hd)
    have hn : (X ^ 3 - C (3 / 4 : ℝ) * X).natDegree = 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_X_pow]
    refine (kappa_le hm hn).trans (le_of_eq ?_)
    rw [integral_chi3]; norm_num
  · rw [integral_chi3]
    simp only [eval_cubic hq h3]
    nlinarith [sq_nonneg (4 * q.coeff 1 + 3), sq_nonneg (q.coeff 0 + q.coeff 2),
      sq_nonneg (4 * q.coeff 0 + q.coeff 2)]

/-! ### Along a vertex -/

lemma ang_om : ang (0, 0) om = -1 / 2 ∧ ang (1, 0) om = -1 / 2 ∧ ang (2, 0) om = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := ang_values om
  rw [h1, h2, h3]
  simp only [om, Matrix.cons_val]
  norm_num

/-- **Example 6.2** for the masses `m (k, 0) = 3 a_i a_j` of an idempotent of `H₃(ℂ)`: along the
vertex `ω₁₂` the measure sits at `0`, `± 1/2` and `± 1`. -/
lemma integral_nu_om (hm : IsMass .C m) (f : ℝ → ℝ) :
    ∫ x, f x ∂(nu m om) = (1 - ∑ w, m w) * f 0 + m (2, 0) / 2 * (f 1 + f (-1)) +
      (m (0, 0) + m (1, 0)) / 2 * (f (1 / 2) + f (-1 / 2)) := by
  have hs : ∀ g : Pl → ℝ, (∀ w ∉ planes .C, g w = 0) →
      ∑ w, g w = g (0, 0) + g (1, 0) + g (2, 0) := by
    intro g hg
    rw [← sum_subset (subset_univ (planes .C)) fun w _ hw => hg w hw, planes_C,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  rw [integral_nu hm, hs (fun w => m w / 2 * (f (ang w om) + f (-ang w om)))
    fun w hw => by rw [hm.supp w hw]; ring, ang_om.1, ang_om.2.1, ang_om.2.2]
  rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num]
  ring

lemma integral_pair_om {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(nu (massPair w) om) = (1 - w) * f 0 + w / 2 * (f 1 + f (-1)) := by
  rw [integral_nu_om (isMass_pair .C hw), sum_massPair_one]
  simp [massPair]

lemma integral_star_om (f : ℝ → ℝ) :
    ∫ x, f x ∂(nu massStar om) = 1 / 6 * (f 1 + f (-1)) + 1 / 3 * (f (1 / 2) + f (-1 / 2)) := by
  rw [integral_nu_om (isMass_star .C), sum_massStar_one]
  simp only [massStar, ↓reduceIte]; ring

lemma kappa_pair_om : kappa 2 (nu (massPair (1 / 2)) om) = 1 / 4 := by
  rw [← kappa_chi2]
  refine kappa_congr (fun q => ?_) 2
  rw [integral_pair_om ⟨by norm_num, by norm_num⟩, integral_chi2]; ring

lemma kappa_star_om : kappa 3 (nu massStar om) = 1 / 16 := by
  rw [← kappa_chi3]
  refine kappa_congr (fun q => ?_) 3
  rw [integral_star_om, integral_chi3]; ring

/-- `κ₁(μ) = ∫ x² dμ` for symmetric `μ` (Example 6.2). -/
theorem kappa_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : OnUnit μ) (hs : IsSymm μ) :
    kappa 1 μ = ∫ x, x ^ 2 ∂μ := by
  refine le_antisymm ?_ (le_kappa fun q hq h1 => ?_)
  · simpa using kappa_le (μ := μ) monic_X natDegree_X
  · have hc : q.coeff 1 = 1 := by have := hq.coeff_natDegree; rwa [h1] at this
    have he : ∀ x, q.eval x ^ 2 = x ^ 2 + 2 * q.coeff 0 * x + q.coeff 0 ^ 2 := fun x => by
      rw [eval_eq_sum_range, h1, sum_range_succ, sum_range_one, hc]; ring
    have h0 : ∫ x, x ∂μ = 0 := by
      have := hs.integral_neg fun x => x
      rw [integral_neg] at this; linarith
    simp only [he]
    rw [integral_add (h.integrable (by fun_prop)) (integrable_const _),
      integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop)),
      integral_const_mul, h0]
    simp only [mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg (q.coeff 0)]

/-! ### `E_1 = 3/4` -/

/-- Three edges of a triangle with the vertex weights `a`. -/
lemma triangle_le {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    b * c * (y + z) ^ 2 + c * a * (z + x) ^ 2 + a * b * (x + y) ^ 2 ≤
      (x ^ 2 + y ^ 2 + z ^ 2) / 2 := by
  have e : ∀ s t : ℝ, (s + t) ^ 2 ≤ 2 * (s ^ 2 + t ^ 2) := fun s t => by
    nlinarith [sq_nonneg (s - t)]
  have h1 := mul_le_mul_of_nonneg_left (e y z) (mul_nonneg hb hc)
  have h2 := mul_le_mul_of_nonneg_left (e z x) (mul_nonneg hc ha)
  have h3 := mul_le_mul_of_nonneg_left (e x y) (mul_nonneg ha hb)
  have q : ∀ s : ℝ, 2 * (s * (1 - s)) ≤ 1 / 2 := fun s => by nlinarith [sq_nonneg (2 * s - 1)]
  have k1 := mul_le_mul_of_nonneg_right (q a) (sq_nonneg x)
  have k2 := mul_le_mul_of_nonneg_right (q b) (sq_nonneg y)
  have k3 := mul_le_mul_of_nonneg_right (q c) (sq_nonneg z)
  have e1 : 1 - a = b + c := by linarith
  have e2 : 1 - b = a + c := by linarith
  have e3 : 1 - c = a + b := by linarith
  rw [e1] at k1; rw [e2] at k2; rw [e3] at k3
  nlinarith

lemma schur_ordered {a b c : ℝ} (hc : 0 ≤ c) (h1 : c ≤ b) (h2 : b ≤ a) :
    0 ≤ a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by
  have e : a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
      (a - b) ^ 2 * (a + b - c) + c * ((a - c) * (b - c)) := by ring
  rw [e]
  have : 0 ≤ a + b - c := by linarith
  have h3 : 0 ≤ (a - c) * (b - c) := mul_nonneg (by linarith) (by linarith)
  positivity

/-- Schur's inequality. -/
lemma schur {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · linarith [schur_ordered ha h1 h2]
  · linarith [schur_ordered ha h1 h2]
  · linarith [schur_ordered ha h3 h2]
  · linarith [schur_ordered hc h3 h1]
  · linarith [schur_ordered hb h1 h3]
  · linarith [schur_ordered hb h2 h3]
  · linarith [schur_ordered hc h2 h1]
  · linarith [schur_ordered hc h2 h1]

/-- Three edges with a common vertex `y`. -/
lemma star_le {a b c x₁ x₂ x₃ y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    b * c * (y + x₁) ^ 2 + c * a * (y + x₂) ^ 2 + a * b * (y + x₃) ^ 2 ≤
      (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + y ^ 2) / 2 := by
  -- `e (y + x)² ≤ x² / 2 + (e + 4 e²) y²` for `0 ≤ e ≤ 1/4`
  have key : ∀ e x : ℝ, 0 ≤ e → e ≤ 1 / 4 →
      e * (y + x) ^ 2 ≤ x ^ 2 / 2 + (e + 4 * e ^ 2) * y ^ 2 := by
    intro e x h0 h1
    have : (x ^ 2 / 2 + (e + 4 * e ^ 2) * y ^ 2) - e * (y + x) ^ 2 =
        (1 / 4 - e) * x ^ 2 + (x / 2 - 2 * e * y) ^ 2 := by ring
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg x), sq_nonneg (x / 2 - 2 * e * y)]
  have q : ∀ s t r : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ r → s + t + r = 1 → s * t ≤ 1 / 4 := fun s t r hs ht hr
      he => by nlinarith [sq_nonneg (s - t), mul_nonneg hs hr, mul_nonneg ht hr, sq_nonneg r]
  have k1 := key (b * c) x₁ (mul_nonneg hb hc) (q b c a hb hc ha (by linarith))
  have k2 := key (c * a) x₂ (mul_nonneg hc ha) (q c a b hc ha hb (by linarith))
  have k3 := key (a * b) x₃ (mul_nonneg ha hb) (q a b c ha hb hc (by linarith))
  -- Schur's inequality bounds `a b c` from below
  have hsum : b * c + 4 * (b * c) ^ 2 + (c * a + 4 * (c * a) ^ 2) + (a * b + 4 * (a * b) ^ 2) ≤
      1 / 2 := by
    set e2 := a * b + b * c + c * a with he2
    set e3 := a * b * c with he3
    have h3 : 0 ≤ e3 := by positivity
    have h22 : 0 ≤ e2 := by positivity
    have hS : 4 * e2 - 1 ≤ 9 * e3 := by
      have hSchur := schur ha hb hc
      have hc' : c = 1 - a - b := by linarith
      have e : a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
          1 - 4 * (a * b + b * c + c * a) + 9 * (a * b * c) := by rw [hc']; ring
      rw [he2, he3]; linarith
    have he : e2 ≤ 1 / 3 := by
      have hc' : c = 1 - a - b := by linarith
      rw [he2]; subst hc'; nlinarith [sq_nonneg (a - b), sq_nonneg (3 * a + 3 * b - 2)]
    have hexp : b * c + 4 * (b * c) ^ 2 + (c * a + 4 * (c * a) ^ 2) +
        (a * b + 4 * (a * b) ^ 2) = e2 + 4 * e2 ^ 2 - 8 * e3 := by
      have hc' : c = 1 - a - b := by linarith
      rw [he2, he3]; subst hc'; ring
    rw [hexp]
    rcases le_total e2 (1 / 4) with h1 | h1
    · nlinarith
    · nlinarith
  have := mul_le_mul_of_nonneg_right hsum (sq_nonneg y)
  linarith

/-- The mean of `⟨ω, u⟩²` over the masses of an idempotent, block by block. -/
lemma sum_mass_ang_le (h0 : ∀ w, 0 ≤ m w) {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h1 : ∑ i, a i = 1) (hb : ∀ k, ∑ s, m (k, s) = 3 * a (k + 1) * a (k + 2)) :
    ∑ w, m w * ang w u ^ 2 ≤ 3 / 4 * nsq u := by
  obtain ⟨h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12⟩ := ang_values u
  rw [Fin.sum_univ_three] at h1
  set x0 := |u 0| with hx0
  set x1 := |u 1| with hx1
  set x2 := |u 2| with hx2
  set x3 := |u 3| with hx3
  have p0 := abs_nonneg (u 0)
  have p1 := abs_nonneg (u 1)
  have p2 := abs_nonneg (u 2)
  have p3 := abs_nonneg (u 3)
  have ea : ∀ x y : ℝ, (x + y) ^ 2 ≤ (|x| + |y|) ^ 2 := fun x y => by
    rw [← sq_abs (x + y)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) 2
  have es : ∀ x y : ℝ, (x - y) ^ 2 ≤ (|x| + |y|) ^ 2 := fun x y => by
    rw [← sq_abs (x - y)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 2
  -- one bound for each block
  have B : ∀ (k : Fin 3) (M : ℝ), (∀ s, ang (k, s) u ^ 2 ≤ M) →
      ∑ s, m (k, s) * ang (k, s) u ^ 2 ≤ 3 * a (k + 1) * a (k + 2) * M := by
    intro k M hM
    rw [← hb k, sum_mul]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hM s) (h0 _)
  have b0 := B 0 (max ((x2 + x3) ^ 2) ((x0 + x1) ^ 2)) (by
    intro s; fin_cases s
    · exact (h_1 ▸ es (u 2) (u 3)).trans (le_max_left _ _)
    · exact (h_4 ▸ ea (u 2) (u 3)).trans (le_max_left _ _)
    · exact (h_7 ▸ es (u 0) (u 1)).trans (le_max_right _ _)
    · exact (h_10 ▸ ea (u 0) (u 1)).trans (le_max_right _ _))
  have b1 := B 1 (max ((x3 + x1) ^ 2) ((x0 + x2) ^ 2)) (by
    intro s; fin_cases s
    · exact (h_2 ▸ es (u 3) (u 1)).trans (le_max_left _ _)
    · exact (h_5 ▸ ea (u 3) (u 1)).trans (le_max_left _ _)
    · exact (h_8 ▸ es (u 0) (u 2)).trans (le_max_right _ _)
    · exact (h_11 ▸ ea (u 0) (u 2)).trans (le_max_right _ _))
  have b2 := B 2 (max ((x1 + x2) ^ 2) ((x0 + x3) ^ 2)) (by
    intro s; fin_cases s
    · exact (h_3 ▸ es (u 1) (u 2)).trans (le_max_left _ _)
    · exact (h_6 ▸ ea (u 1) (u 2)).trans (le_max_left _ _)
    · exact (h_9 ▸ es (u 0) (u 3)).trans (le_max_right _ _)
    · exact (h_12 ▸ ea (u 0) (u 3)).trans (le_max_right _ _))
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have e12 : (1 : Fin 3) + 1 = 2 := rfl
  have e13 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [zero_add, zero_add] at b0
  rw [e12, e13] at b1
  rw [e21, e22] at b2
  refine (add_le_add (add_le_add b0 b1) b2).trans ?_
  have hn : nsq u = 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
    rw [nsq_eq, hx0, hx1, hx2, hx3, sq_abs, sq_abs, sq_abs, sq_abs]
  rw [hn]
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  have z0 := sq_nonneg x0
  have z1 := sq_nonneg x1
  have z2 := sq_nonneg x2
  have z3 := sq_nonneg x3
  rcases max_choice ((x2 + x3) ^ 2) ((x0 + x1) ^ 2) with c0 | c0 <;>
    rcases max_choice ((x3 + x1) ^ 2) ((x0 + x2) ^ 2) with c1 | c1 <;>
    rcases max_choice ((x1 + x2) ^ 2) ((x0 + x3) ^ 2) with c2 | c2 <;>
    rw [c0, c1, c2]
  · linarith [triangle_le (x := x1) (y := x2) (z := x3) a0 a1 a2 h1]
  · linarith [star_le (y := x3) (x₁ := x2) (x₂ := x1) (x₃ := x0) a0 a1 a2 h1]
  · linarith [star_le (y := x2) (x₁ := x3) (x₂ := x0) (x₃ := x1) a0 a1 a2 h1]
  · linarith [triangle_le (x := x0) (y := x3) (z := x2) a0 a1 a2 h1]
  · linarith [star_le (y := x1) (x₁ := x0) (x₂ := x3) (x₃ := x2) a0 a1 a2 h1]
  · linarith [triangle_le (x := x3) (y := x0) (z := x1) a0 a1 a2 h1]
  · linarith [triangle_le (x := x2) (y := x1) (z := x0) a0 a1 a2 h1]
  · linarith [star_le (y := x0) (x₁ := x1) (x₂ := x2) (x₃ := x3) a0 a1 a2 h1]

lemma integral_sq_nu (hm : IsMass K m) (u : Fin 4 → ℝ) :
    ∫ x, x ^ 2 ∂(nu m u) = ∑ w, m w * ang w u ^ 2 := by
  rw [integral_nu hm]
  simp only [neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  exact sum_congr rfl fun w _ => by ring

/-- **Lemma 7.4 and Proposition 8.6 (Two points)**: `E_1 = 3/4`. -/
theorem IdemMass.ES_one (hS : IdemMass K S) : ES K S 1 = 3 / 4 := by
  refine le_antisymm (hS.toMassSet.ES_le fun u hu hu1 m hm => ?_) ?_
  · have hmass := hS.mass m hm
    have := nu_prob hmass u
    obtain ⟨a, ha, h1, hb⟩ := hS.block m hm
    rw [kappa_one (nu_onUnit hu1) (nu_symm m u), integral_sq_nu hmass]
    have := sum_mass_ang_le (u := u) hmass.nonneg ha h1 hb
    rwa [hu1, mul_one] at this
  · have h34 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmass := isMass_pair K h34
    have := nu_prob hmass om
    refine le_trans (le_of_eq ?_) (hS.toMassSet.le_ES (om_mem K) nsq_om
      (hS.pair (3 / 4) ⟨by norm_num, le_rfl⟩))
    rw [kappa_one (nu_onUnit nsq_om) (nu_symm _ _), integral_pair_om h34]
    norm_num

/-! ### The dichotomy -/

/-- `E_m ≤ 4^{1-m}`, for every compact set of mass distributions. -/
theorem MassSet.ES_le_four (hS : MassSet K S) {n : ℕ} (hn : 1 ≤ n) :
    ES K S n ≤ 4 ^ (1 - (n : ℤ)) := hS.ES_le fun u _ hu1 m hm => by
  have := nu_prob (hS.mass m hm) u
  exact kappa_le_four_zpow (nu_onUnit hu1) hn

/-- A unit vector `u` with `|⟨ω, u⟩| = 1` for a weight `ω` is `± ω`. -/
lemma eq_of_ang_eq_one {w : Pl} (hu : nsq u = 1) {ε : ℝ} (hε : ε ^ 2 = 1) (h : ang w u = ε) :
    ∀ a, u a = ε * (wt w a / 2) := by
  have h1 : (∑ a, ((wt w a : ℝ)) ^ 2) = 2 := by
    have : ∀ w : Pl, ∑ a, (wt w a) ^ 2 = 2 := by decide
    exact_mod_cast this w
  have h2 : ∑ a, (u a - ε * (wt w a / 2)) ^ 2 = 0 := by
    have h3 : ∑ a, (wt w a : ℝ) * u a = ε := h
    have h4 : ∑ a, u a ^ 2 = 1 / 2 := by unfold nsq at hu; linarith
    calc ∑ a, (u a - ε * (wt w a / 2)) ^ 2 =
        ∑ a, u a ^ 2 - ε * ∑ a, (wt w a : ℝ) * u a + ε ^ 2 / 4 * ∑ a, (wt w a : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [h1, h3, h4]; linear_combination (-1 / 2 : ℝ) * hε
  intro a
  have := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h2 a (mem_univ a)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- Along a vertex every weight projects to `0`, `± 1/2` or `± 1` (F2). -/
lemma ang_of_ang_eq_one {w : Pl} (hu : nsq u = 1) {ε : ℝ} (hε : ε ^ 2 = 1) (h : ang w u = ε)
    (v : Pl) : ang v u ^ 2 = 0 ∨ ang v u ^ 2 = 1 / 4 ∨ ang v u ^ 2 = 1 := by
  have h1 := eq_of_ang_eq_one hu hε h
  have h2 : ang v u = ε * ((ipZ (wt v) (wt w) : ℤ) / 2) := by
    rw [ang, dotR, ipZ]; push_cast
    simp only [h1]
    rw [sum_div, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have h3 : ∀ v w : Pl, ipZ (wt v) (wt w) = 0 ∨ ipZ (wt v) (wt w) = 1 ∨ ipZ (wt v) (wt w) = -1 ∨
      ipZ (wt v) (wt w) = 2 ∨ ipZ (wt v) (wt w) = -2 := by decide
  rw [h2, mul_pow, hε, one_mul]
  rcases h3 v w with h | h | h | h | h <;> rw [h] <;> norm_num

lemma cos_pi_div_lt_one {n : ℕ} (hn : 2 ≤ n) : Real.cos (Real.pi / n) < 1 := by
  have hpi := Real.pi_pos
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (div_le_self hpi.le (by linarith))
    (by positivity)

lemma half_lt_cos_pi_div {n : ℕ} (hn : 4 ≤ n) : 1 / 2 < Real.cos (Real.pi / n) := by
  have hpi := Real.pi_pos
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.cos_pi_div_three]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
  exact div_lt_div_of_pos_left hpi (by norm_num) (by linarith)

/-- **Proposition 7.5, the strict half**: `E_m < 4^{1-m}` for `m ≥ 4`, for every compact set of
mass distributions. -/
theorem MassSet.ES_lt (hS : MassSet K S) {n : ℕ} (hn : 4 ≤ n) :
    ES K S n < 4 ^ (1 - (n : ℤ)) := by
  refine lt_of_le_of_ne (hS.ES_le_four (by omega)) fun he => ?_
  obtain ⟨u, hu, hu1, m, hm, hk⟩ := hS.ES_attained n
  have hmass := hS.mass m hm
  have := nu_prob hmass u
  have hsupp := support_of_kappa_eq (nu_onUnit hu1) (by omega) (hk.symm.trans he)
  -- every point of the support is `0` or a projection
  have hin : ∀ x ∈ (nu m u).support, x = 0 ∨ ∃ w, m w ≠ 0 ∧ (x = ang w u ∨ x = -ang w u) := by
    set F : Finset ℝ := insert 0 (((univ.filter fun w => m w ≠ 0).image fun w => ang w u) ∪
      ((univ.filter fun w => m w ≠ 0).image fun w => -ang w u)) with hF
    have hsub : (nu m u).support ⊆ (F : Set ℝ) := by
      refine Measure.support_subset_of_isClosed F.finite_toSet.isClosed ?_
      refine ae_nu (p := fun x => x ∈ F) (by simp [hF]) fun w hw => ?_
      simp only [hF, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨Or.inr (Or.inl ⟨w, hw, rfl⟩), Or.inr (Or.inr ⟨w, hw, rfl⟩)⟩
    intro x hx
    have := hsub hx
    simp only [hF, coe_insert, coe_union, Set.mem_insert_iff, Set.mem_union, mem_coe, mem_image,
      mem_filter, mem_univ, true_and] at this
    rcases this with h | ⟨w, hw, h⟩ | ⟨w, hw, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, Or.inl h.symm⟩
    · exact Or.inr ⟨w, hw, Or.inr h.symm⟩
  rw [hsupp] at hin
  -- `1` is in the support, so `u` is a vertex
  obtain ⟨w, ε, hε, hw⟩ : ∃ w, ∃ ε : ℝ, ε ^ 2 = 1 ∧ ang w u = ε := by
    rcases hin 1 ⟨0, by omega, by simp⟩ with h | ⟨w, -, h | h⟩
    · norm_num at h
    · exact ⟨w, 1, by norm_num, h.symm⟩
    · exact ⟨w, -1, by norm_num, by linarith⟩
  -- `cos (π / m)` is in the support
  have h1 := half_lt_cos_pi_div hn
  have h2 := cos_pi_div_lt_one (n := n) (by omega)
  rcases hin (Real.cos (Real.pi / n)) ⟨1, by omega, by simp⟩ with h | ⟨v, -, h⟩
  · linarith
  · have hsq : Real.cos (Real.pi / n) ^ 2 = ang v u ^ 2 := by
      rcases h with h | h <;> rw [h]; ring
    have h3 := ang_of_ang_eq_one hu1 hε hw v
    rw [← hsq] at h3
    rcases h3 with h3 | h3 | h3 <;> nlinarith

lemma IdemMass.ES_two (hS : IdemMass K S) : ES K S 2 = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · have := hS.toMassSet.ES_le_four (n := 2) (by norm_num)
    norm_num at this ⊢; exact this
  · rw [← kappa_pair_om]
    exact hS.toMassSet.le_ES (om_mem K) nsq_om (hS.pair _ ⟨by norm_num, by norm_num⟩)

lemma IdemMass.ES_three (hS : IdemMass K S) : ES K S 3 = 1 / 16 := by
  refine le_antisymm ?_ ?_
  · have := hS.toMassSet.ES_le_four (n := 3) (by norm_num)
    norm_num at this ⊢; exact this
  · rw [← kappa_star_om]
    exact hS.toMassSet.le_ES (om_mem K) nsq_om hS.star

/-- **Proposition 7.5 (Dichotomy)**: `E_m ≤ 4^{1-m}` for every `m ≥ 1`, with equality exactly for
`m = 2` and `m = 3`, and `E_1 = 3/4`. -/
theorem IdemMass.dichotomy (hS : IdemMass K S) :
    (∀ n : ℕ, 1 ≤ n → ES K S n ≤ 4 ^ (1 - (n : ℤ))) ∧
      (∀ n : ℕ, 1 ≤ n → (ES K S n = 4 ^ (1 - (n : ℤ)) ↔ n = 2 ∨ n = 3)) ∧ ES K S 1 = 3 / 4 := by
  refine ⟨fun n hn => hS.toMassSet.ES_le_four hn, fun n hn => ⟨fun h => ?_, ?_⟩, hS.ES_one⟩
  · by_contra hc
    push Not at hc
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · obtain rfl : n = 1 := by omega
      rw [hS.ES_one] at h; norm_num at h
    · exact (hS.toMassSet.ES_lt h4).ne h
  · rintro (rfl | rfl)
    · rw [hS.ES_two]; norm_num
    · rw [hS.ES_three]; norm_num

/-- **Theorem 1.5 (Small defect)**, for `Λ_k` with `k = m + 1`: the limit of `Λ_k(L) / B_k(L)` as
`L → 0` is `4^{m-1} E_m`; it is `3/4` for two points, `1` for three and for four points, and less
than `1` for five or more. -/
theorem IdemMass.small_defect (hS : IdemMass K S) {k : ℕ} (hk : 2 ≤ k) :
    ∃ s, Tendsto (fun L => LamS K S k L / B (k - 1) (phiL K.d L)) (𝓝[>] 0) (𝓝 s) ∧
      (k = 2 → s = 3 / 4) ∧ (k = 3 ∨ k = 4 → s = 1) ∧ (5 ≤ k → s < 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  refine ⟨_, hS.toMassSet.tendsto_ratio (n := n) (by omega), fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain rfl : n = 1 := by omega
    rw [hS.ES_one]; norm_num
  · rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
    · rw [hS.ES_two]; norm_num
    · rw [hS.ES_three]; norm_num
  · have h1 := hS.toMassSet.ES_lt (n := n) (by omega)
    have h2 : (4 : ℝ) ^ (n - 1) * 4 ^ (1 - (n : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      rw [show (n : ℤ) - 1 + (1 - n) = 0 by ring, zpow_zero]
    calc (4 : ℝ) ^ (n - 1) * ES K S n < 4 ^ (n - 1) * 4 ^ (1 - (n : ℤ)) := by gcongr
      _ = 1 := h2

end RotationSeparation
