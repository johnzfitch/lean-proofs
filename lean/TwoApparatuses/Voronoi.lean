/-
"Two Apparatuses", Theorem 6.6 (the smoothed Voronoi identity) and Theorem 6.8 (the broken-lattice
completion principle), for every Mellin-Schwartz function.

The paper shifts a contour and uses the functional equations of the zeta functions. Here the case
of the exponentials `e^{-lt}` comes from Poisson summation (`VoronoiExp.lean`) and Lemma 6.9. Both
sides are linear and pass to dominated limits: the left side because `|Φ(mn/X)| ≤ C X²/(mn)²`, the
right side because `|𝒲Φ(y)| ≤ K C/y²` (`WeylHankel.lean`). The finite sums of exponentials
`e^{-jt}`, `j ≥ 1`, are dense for such limits (`TestFunctions.lean`).
-/
import Mathlib.Analysis.Normed.Group.Tannery
import TwoApparatuses.VoronoiExp
import TwoApparatuses.WeylHankel

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology SchwartzMap
open scoped Real

/-! ### The two double sums -/

/-- The term `sin(2πnθ) Φ(mn/X)`, with `p = (m, n)`, of the sum `S_{θ,Φ}(X)`. -/
noncomputable def lambertTerm (θ X : ℝ) (f : ℝ → ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  (Real.sin (2 * π * p.2 * θ) : ℂ) * f (p.1 * p.2 / X)

/-- The term `g(X m (r+θ)) - g(X m (r+1-θ))`, with `p = (m, r)`, of the dual sum. -/
noncomputable def dualTerm (θ X : ℝ) (g : ℝ → ℂ) (p : ℕ+ × ℕ) : ℂ :=
  g (X * (p.1 * (p.2 + θ))) - g (X * (p.1 * (p.2 + 1 - θ)))

lemma pnat_pos (m : ℕ+) : (0 : ℝ) < m := by exact_mod_cast m.pos

lemma summable_pnat_sq : Summable fun m : ℕ+ => 1 / (m : ℝ) ^ 2 :=
  (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective PNat.coe_injective

lemma summable_lattice : Summable fun p : ℕ+ × ℕ+ => 1 / ((p.1 : ℝ) * p.2) ^ 2 := by
  refine (summable_pnat_sq.mul_of_nonneg summable_pnat_sq (fun _ => by positivity)
    (fun _ => by positivity)).congr fun p => ?_
  rw [mul_pow, one_div_mul_one_div]

lemma summable_dual_lattice {δ : ℝ} (hδ : 0 < δ) :
    Summable fun p : ℕ+ × ℕ => 1 / ((p.1 : ℝ) * (p.2 + δ)) ^ 2 := by
  have h : Summable fun r : ℕ => 1 / ((r : ℝ) + δ) ^ 2 := by
    refine ((Real.summable_one_div_nat_add_rpow δ 2).2 one_lt_two).congr fun r => ?_
    rw [abs_of_pos (by positivity), Real.rpow_two]
  refine (summable_pnat_sq.mul_of_nonneg h (fun _ => by positivity)
    (fun _ => by positivity)).congr fun p => ?_
  rw [mul_pow, one_div_mul_one_div]

variable {θ X : ℝ}

lemma norm_lambertTerm_le (hX : 0 < X) {f : ℝ → ℂ} {K : ℝ}
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ K / t ^ 2) (p : ℕ+ × ℕ+) :
    ‖lambertTerm θ X f p‖ ≤ K * X ^ 2 * (1 / ((p.1 : ℝ) * p.2) ^ 2) := by
  have h1 := pnat_pos p.1
  have h2 := pnat_pos p.2
  rw [lambertTerm, norm_mul, norm_real]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans
    ((hf _ (by positivity)).trans (le_of_eq ?_))
  field_simp

lemma norm_dual_le (hX : 0 < X) {g : ℝ → ℂ} {K δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ t, 0 < t → ‖g t‖ ≤ K / t ^ 2) (p : ℕ+ × ℕ) :
    ‖g (X * (p.1 * (p.2 + δ)))‖ ≤ K / X ^ 2 * (1 / ((p.1 : ℝ) * (p.2 + δ)) ^ 2) := by
  have h1 := pnat_pos p.1
  refine (hg _ (by positivity)).trans (le_of_eq ?_)
  field_simp

lemma norm_dualTerm_le (hX : 0 < X) (h0 : 0 < θ) (h1 : θ < 1) {g : ℝ → ℂ} {K : ℝ}
    (hg : ∀ t, 0 < t → ‖g t‖ ≤ K / t ^ 2) (p : ℕ+ × ℕ) :
    ‖dualTerm θ X g p‖ ≤ K / X ^ 2 * (1 / ((p.1 : ℝ) * (p.2 + θ)) ^ 2) +
      K / X ^ 2 * (1 / ((p.1 : ℝ) * (p.2 + (1 - θ))) ^ 2) := by
  have h2 : 0 < 1 - θ := by linarith
  rw [dualTerm, add_sub_assoc]
  exact (norm_sub_le _ _).trans (add_le_add (norm_dual_le hX h0 hg p) (norm_dual_le hX h2 hg p))

lemma summable_lambertTerm (hX : 0 < X) {f : ℝ → ℂ} {K : ℝ}
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ K / t ^ 2) : Summable (lambertTerm θ X f) :=
  .of_norm_bounded (summable_lattice.mul_left _) (norm_lambertTerm_le hX hf)

lemma summable_dualTerm (hX : 0 < X) (h0 : 0 < θ) (h1 : θ < 1) {g : ℝ → ℂ} {K : ℝ}
    (hg : ∀ t, 0 < t → ‖g t‖ ≤ K / t ^ 2) : Summable (dualTerm θ X g) :=
  .of_norm_bounded (((summable_dual_lattice h0).mul_left _).add
    ((summable_dual_lattice (by linarith : 0 < 1 - θ)).mul_left _)) (norm_dualTerm_le hX h0 h1 hg)

/-! ### Exponentials -/

lemma exp_neg_le_sq {l : ℝ} (hl : 0 < l) {t : ℝ} (ht : 0 < t) :
    Real.exp (-l * t) ≤ 2 / l ^ 2 / t ^ 2 := by
  have h3 := Real.quadratic_le_exp_of_nonneg (mul_pos hl ht).le
  rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_div]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).2 (by nlinarith [mul_pos hl ht])

lemma norm_exp_le_sq {l : ℝ} (hl : 0 < l) (t : ℝ) (ht : 0 < t) :
    ‖exp (-(l : ℂ) * t)‖ ≤ 2 / l ^ 2 / t ^ 2 := by
  have h : (-(l : ℂ) * t) = ((-l * t : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_le_sq hl ht

/-- **Theorem 6.6 for `Φ(t) = e^{-lt}`**, where `𝒲Φ(y) = (2π/l) e^{-4π²y/l}` by Lemma 6.9. -/
theorem voronoi_exp {l : ℝ} (hl : 0 < l) (hX : 0 < X) (h0 : 0 < θ) (h1 : θ < 1) :
    ∑' p, lambertTerm θ X (fun t => exp (-(l : ℂ) * t)) p =
      π * X * (1 / 2 - θ) * (1 / l) - 1 / 4 * Real.cot (π * θ) +
        X / 2 * ∑' p, dualTerm θ X (weylHankel fun t => exp (-(l : ℂ) * t)) p := by
  have hπ := Real.pi_pos
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  set μ : ℝ := l / X with hμ
  have hμ0 : 0 < μ := by positivity
  set c : ℝ := 4 * π ^ 2 / μ with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨-, -, hmain⟩ := lambert_poisson hμ0 h0 h1
  -- the left side
  have hL : ∑' p, lambertTerm θ X (fun t => exp (-(l : ℂ) * t)) p =
      ((∑' m : ℕ+, sineLambert θ μ m : ℝ) : ℂ) := by
    rw [(summable_lambertTerm hX (norm_exp_le_sq hl)).tsum_prod, ofReal_tsum]
    refine tsum_congr fun m => ?_
    rw [sineLambert, ofReal_tsum]
    refine tsum_congr fun n => ?_
    have h2 : -(l : ℂ) * ((m * n / X : ℝ) : ℂ) = ((-(μ * m) * n : ℝ) : ℂ) := by
      rw [hμ]; push_cast; ring
    simp only [lambertTerm]
    rw [h2]
    push_cast
    rfl
  -- the right side
  have hW : ∀ δ : ℝ, 0 < δ → ∀ p : ℕ+ × ℕ,
      weylHankel (fun t => exp (-(l : ℂ) * t)) (X * (p.1 * (p.2 + δ))) =
        ((2 * π / l * Real.exp (-(c * (p.2 + δ)) * p.1) : ℝ) : ℂ) := by
    intro δ hδ p
    have h2 := pnat_pos p.1
    rw [weylHankel_exp (by simpa using hl) (by positivity)]
    push_cast
    congr 2
    rw [hc, hμ]; push_cast; field_simp
  have hD : ∀ p : ℕ+ × ℕ, dualTerm θ X (weylHankel fun t => exp (-(l : ℂ) * t)) p =
      ((2 * π / l * hTerm θ c p.2 p.1 : ℝ) : ℂ) := by
    intro p
    rw [dualTerm, add_sub_assoc, hW θ h0, hW (1 - θ) (by linarith), hTerm, ← ofReal_sub, mul_sub,
      add_sub_assoc]
  have hWle : ∀ t, 0 < t → ‖weylHankel (fun t => exp (-(l : ℂ) * t)) t‖ ≤
      2 * π / l * (2 / (4 * π ^ 2 / l) ^ 2) / t ^ 2 := by
    intro t ht
    have h2 : 2 * (π : ℂ) / l * exp (-4 * π ^ 2 * t / l) =
        ((2 * π / l * Real.exp (-(4 * π ^ 2 / l) * t) : ℝ) : ℂ) := by
      push_cast; congr 2; ring
    rw [weylHankel_exp (by simpa using hl) ht.le, h2, norm_real,
      Real.norm_of_nonneg (by positivity), mul_div_assoc (2 * π / l)]
    exact mul_le_mul_of_nonneg_left (exp_neg_le_sq (by positivity) ht) (by positivity)
  have hS := summable_dualTerm hX h0 h1 hWle
  have hR : ∑' p, dualTerm θ X (weylHankel fun t => exp (-(l : ℂ) * t)) p =
      ((2 * π / l * ∑' k : ℕ+, gFun θ c k : ℝ) : ℂ) := by
    rw [hS.tsum_prod, ← tsum_mul_left, ofReal_tsum]
    refine tsum_congr fun k => ?_
    have hk := pnat_pos k
    simp only [hD]
    have h3 := (hasSum_hTerm θ hc0 hk).tsum_eq
    rw [← ofReal_tsum, tsum_mul_left, h3, gFun_eq θ c hk.ne', abs_of_pos hk]
  rw [← hc] at hmain
  rw [hL, hR, hmain, hμ]
  set S := ∑' k : ℕ+, gFun θ c k
  push_cast
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  field_simp

/-! ### Every Mellin-Schwartz function -/

/-- The identity of Theorem 6.6 for `f`. -/
def VoronoiIdentity (θ X : ℝ) (f : ℝ → ℂ) : Prop :=
  ∑' p, lambertTerm θ X f p =
    π * X * (1 / 2 - θ) * (∫ t in Ioi (0 : ℝ), f t) - 1 / 4 * Real.cot (π * θ) * f 0 +
      X / 2 * ∑' p, dualTerm θ X (weylHankel f) p

lemma DecayBound.norm_le_sq {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) (t : ℝ) (ht : 0 < t) :
    ‖f t‖ ≤ C / t ^ 2 := by
  refine (h.norm_le ht.le).trans ?_
  have h1 : t ^ 2 ≤ (1 + t) ^ 6 :=
    (pow_le_pow_left₀ ht.le (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have := h.nonneg
  gcongr

lemma DecayBound.norm_weylHankel_le_sq {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) (t : ℝ)
    (ht : 0 < t) : ‖weylHankel f t‖ ≤ wConst * C / t ^ 2 := by
  refine (norm_weylHankel_le h ht.le).trans ?_
  have h1 : t ^ 2 ≤ (1 + t) ^ 2 := pow_le_pow_left₀ ht.le (by linarith) 2
  have := mul_nonneg wConst_nonneg h.nonneg
  gcongr

lemma voronoi_sum (hX : 0 < X) (h0 : 0 < θ) (h1 : θ < 1) (s : Finset ℕ) (c : ℕ → ℂ)
    (hs : ∀ j ∈ s, 0 < j) : VoronoiIdentity θ X fun t => ∑ j ∈ s, c j * exp (-(j : ℂ) * t) := by
  have hj : ∀ j ∈ s, (0 : ℝ) < j := fun j hj => by exact_mod_cast hs j hj
  have hre : ∀ j ∈ s, 0 < ((j : ℕ) : ℂ).re := fun j hj' => by simpa using hs j hj'
  set e : ℕ → ℝ → ℂ := fun j t => exp (-(j : ℂ) * t) with he
  have hE : ∀ j ∈ s, ∑' p, lambertTerm θ X (e j) p =
      π * X * (1 / 2 - θ) * (1 / j) - 1 / 4 * Real.cot (π * θ) +
        X / 2 * ∑' p, dualTerm θ X (weylHankel (e j)) p := fun j hj' => by
    simpa [he] using voronoi_exp (hj j hj') hX h0 h1
  have hdec : ∀ j ∈ s, ∀ t : ℝ, 0 < t → ‖weylHankel (e j) t‖ ≤
      2 * π / j * (2 / (4 * π ^ 2 / j) ^ 2) / t ^ 2 := by
    intro j hj' t ht
    have hjp := hj j hj'
    have hπ := Real.pi_pos
    have h2 : 2 * (π : ℂ) / j * exp (-4 * π ^ 2 * t / j) =
        ((2 * π / j * Real.exp (-(4 * π ^ 2 / j) * t) : ℝ) : ℂ) := by
      push_cast; congr 2; ring
    simp only [he]
    rw [weylHankel_exp (hre j hj') ht.le, h2, norm_real,
      Real.norm_of_nonneg (by positivity), mul_div_assoc (2 * π / (j : ℝ))]
    exact mul_le_mul_of_nonneg_left (exp_neg_le_sq (by positivity) ht) (by positivity)
  have hS1 : ∀ j ∈ s, Summable (lambertTerm θ X (e j)) := fun j hj' =>
    summable_lambertTerm hX (by simpa [he] using norm_exp_le_sq (hj j hj'))
  have hS2 : ∀ j ∈ s, Summable (dualTerm θ X (weylHankel (e j))) := fun j hj' =>
    summable_dualTerm hX h0 h1 (hdec j hj')
  have hL : ∑' p, lambertTerm θ X (fun t => ∑ j ∈ s, c j * e j t) p =
      ∑ j ∈ s, c j * ∑' p, lambertTerm θ X (e j) p := by
    have h2 : ∀ p, lambertTerm θ X (fun t => ∑ j ∈ s, c j * e j t) p =
        ∑ j ∈ s, c j * lambertTerm θ X (e j) p := fun p => by
      simp only [lambertTerm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [tsum_congr h2, Summable.tsum_finsetSum fun j hj' => (hS1 j hj').mul_left _]
    exact Finset.sum_congr rfl fun j _ => tsum_mul_left
  have hWs : ∀ y : ℝ, 0 ≤ y → weylHankel (fun t => ∑ j ∈ s, c j * e j t) y =
      ∑ j ∈ s, c j * weylHankel (e j) y := fun y hy => by
    rw [weylHankel_sum s c (fun j => j) hre hy]
    exact Finset.sum_congr rfl fun j hj' => by rw [weylHankel_exp (hre j hj') hy]
  have hR : ∑' p, dualTerm θ X (weylHankel fun t => ∑ j ∈ s, c j * e j t) p =
      ∑ j ∈ s, c j * ∑' p, dualTerm θ X (weylHankel (e j)) p := by
    have h2 : ∀ p, dualTerm θ X (weylHankel fun t => ∑ j ∈ s, c j * e j t) p =
        ∑ j ∈ s, c j * dualTerm θ X (weylHankel (e j)) p := fun p => by
      have h3 := pnat_pos p.1
      have h4 : (0 : ℝ) ≤ (p.2 : ℝ) + 1 - θ := by
        have : (0 : ℝ) ≤ p.2 := p.2.cast_nonneg
        linarith
      simp only [dualTerm]
      rw [hWs _ (by positivity), hWs _ (by positivity), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [tsum_congr h2, Summable.tsum_finsetSum fun j hj' => (hS2 j hj').mul_left _]
    exact Finset.sum_congr rfl fun j _ => tsum_mul_left
  have hI : ∫ t in Ioi (0 : ℝ), ∑ j ∈ s, c j * e j t = ∑ j ∈ s, c j * (1 / j) := by
    rw [integral_finsetSum _ fun j hj' => (integrableOn_exp (hre j hj')).const_mul (c j)]
    refine Finset.sum_congr rfl fun j hj' => ?_
    have h2 : (-((j : ℕ) : ℂ)).re < 0 := by simpa using hs j hj'
    rw [integral_const_mul, integral_exp_mul_complex_Ioi h2]
    simp
  have h00 : ∑ j ∈ s, c j * e j 0 = ∑ j ∈ s, c j := by simp [he]
  rw [VoronoiIdentity, hL, hR, hI, h00, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj' => ?_
  rw [hE j hj']
  ring

lemma voronoi_limit (hX : 0 < X) (h0 : 0 < θ) (h1 : θ < 1) {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {C : ℝ}
    (h : DomLimit C F f) (hF : ∀ n, VoronoiIdentity θ X (F n)) : VoronoiIdentity θ X f := by
  have hL : Tendsto (fun n => ∑' p, lambertTerm θ X (F n) p) atTop
      (𝓝 (∑' p, lambertTerm θ X f p)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_lattice.mul_left (C * X ^ 2)) (fun p => ?_)
      (.of_forall fun n p => norm_lambertTerm_le hX (h.bound n).norm_le_sq p)
    have := pnat_pos p.1
    have := pnat_pos p.2
    exact (h.tendsto _ (by positivity)).const_mul _
  have hR : Tendsto (fun n => ∑' p, dualTerm θ X (weylHankel (F n)) p) atTop
      (𝓝 (∑' p, dualTerm θ X (weylHankel f) p)) := by
    refine tendsto_tsum_of_dominated_convergence
      (((summable_dual_lattice h0).mul_left (wConst * C / X ^ 2)).add
        ((summable_dual_lattice (by linarith : 0 < 1 - θ)).mul_left (wConst * C / X ^ 2)))
      (fun p => ?_)
      (.of_forall fun n p => norm_dualTerm_le hX h0 h1 (h.bound n).norm_weylHankel_le_sq p)
    exact (h.tendsto_weylHankel _).sub (h.tendsto_weylHankel _)
  have hI : Tendsto (fun n => ∫ t in Ioi (0 : ℝ), F n t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => C * (1 / (1 + t) ^ 2))
      (fun n => (h.bound n).cont.aestronglyMeasurable) (integrableOn_wt.const_mul C)
      (fun n => ?_) ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun t (ht : 0 < t) => (h.bound n).norm_le_wt ht.le)
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun t (ht : 0 < t) => h.tendsto t ht.le)
  refine tendsto_nhds_unique (hL.congr fun n => hF n) ?_
  exact ((hI.const_mul _).sub ((h.tendsto 0 le_rfl).const_mul _)).add (hR.const_mul _)

/-- Theorem 6.6 for Schwartz functions on the line. -/
theorem voronoi_schwartz (hX : 0 < X) (h0 : 0 < θ) (h1 : θ < 1) (φ : 𝓢(ℝ, ℂ)) :
    VoronoiIdentity θ X φ :=
  schwartz_induction (P := VoronoiIdentity θ X) (fun s c hs => voronoi_sum hX h0 h1 s c hs)
    (fun _ _ _ h hF => voronoi_limit hX h0 h1 h hF) φ

/-- **Theorem 6.6** (Smoothed Voronoi identity for the Lambert distribution). Let `0 < θ < 1`,
`X > 0`, let `f` be a Mellin-Schwartz function on `(0,∞)` with transform `mellin f`, and let `c` be
its limit at `0+`. Then `Σ_{m,n ≥ 1} sin(2πnθ) f(mn/X)` equals

  `πX(1/2-θ) f̂(1) - (1/4) cot(πθ) c + (X/2) Σ_{m ≥ 1, r ≥ 0} [𝒲f(Xm(r+θ)) - 𝒲f(Xm(r+1-θ))]`,

and both double series converge absolutely. -/
theorem voronoi (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) {f : ℝ → ℂ} (hf : IsMellinSchwartz f)
    {c : ℂ} (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    Summable (fun p : ℕ+ × ℕ+ => (Real.sin (2 * π * p.2 * θ) : ℂ) * f (p.1 * p.2 / X)) ∧
    Summable (fun p : ℕ+ × ℕ => weylHankel f (X * (p.1 * (p.2 + θ))) -
      weylHankel f (X * (p.1 * (p.2 + 1 - θ)))) ∧
    ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * f (p.1 * p.2 / X) =
      π * X * (1 / 2 - θ) * mellin f 1 - 1 / 4 * Real.cot (π * θ) * c +
        X / 2 * ∑' p : ℕ+ × ℕ, (weylHankel f (X * (p.1 * (p.2 + θ))) -
          weylHankel f (X * (p.1 * (p.2 + 1 - θ)))) := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨C, hC⟩ := exists_decayBound φ
  have hd : DecayBound C φ := ⟨φ.smooth 4, hC⟩
  have hW : weylHankel f = weylHankel φ := funext fun y => weylHankel_congr hφ y
  have hT : lambertTerm θ X f = lambertTerm θ X φ := funext fun p => by
    have := pnat_pos p.1
    have := pnat_pos p.2
    rw [lambertTerm, lambertTerm, hφ _ (by positivity)]
  have hc0 : c = φ 0 := by
    have h2 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := (φ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hc (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using (hφ t ht).symm
  have hM : mellin f 1 = ∫ t in Ioi (0 : ℝ), φ t := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [hφ t ht]
  have hS1 : Summable (lambertTerm θ X f) := hT ▸ summable_lambertTerm hX hd.norm_le_sq
  have hS2 : Summable (dualTerm θ X (weylHankel f)) :=
    hW ▸ summable_dualTerm hX h0 h1 hd.norm_weylHankel_le_sq
  refine ⟨hS1, hS2, ?_⟩
  have h3 := voronoi_schwartz hX h0 h1 φ
  rw [VoronoiIdentity, ← hT, ← hW, ← hM, ← hc0] at h3
  exact h3

/-! ### Theorem 6.8 -/

/-- The value of the Lambert distribution `𝔇_θ = Σ_{m,n ≥ 1} sin(2πnθ) δ_{mn}` on `u`. -/
noncomputable def lambertDist (θ : ℝ) (u : ℝ → ℂ) : ℂ :=
  ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * u (p.1 * p.2)

/-- The value of the Hurwitz dual `𝔇_θ^∨ = Σ_{m ≥ 1, r ≥ 0} (δ_{m(r+θ)} - δ_{m(r+1-θ)})` on `u`. -/
noncomputable def hurwitzDual (θ : ℝ) (u : ℝ → ℂ) : ℂ :=
  ∑' p : ℕ+ × ℕ, (u (p.1 * (p.2 + θ)) - u (p.1 * (p.2 + 1 - θ)))

/-- **Theorem 6.8** (Broken-Lattice Completion Principle):
`⟨𝔇_θ, f(·/X)⟩ = 𝓡_{θ,f}(X) + (X/2) ⟨𝔇_θ^∨, (𝒲f)(X·)⟩` for every Mellin-Schwartz `f`, with the
explicit residue term of Theorem 6.6. -/
theorem broken_lattice (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) {f : ℝ → ℂ}
    (hf : IsMellinSchwartz f) {c : ℂ} (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    lambertDist θ (fun t => f (t / X)) =
      (π * X * (1 / 2 - θ) * mellin f 1 - 1 / 4 * Real.cot (π * θ) * c) +
        X / 2 * hurwitzDual θ (fun t => weylHankel f (X * t)) :=
  (voronoi h0 h1 hX hf hc).2.2

end TwoApparatuses
