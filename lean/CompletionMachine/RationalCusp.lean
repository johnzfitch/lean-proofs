/-
Section 11.1. Exponential decay at every rational cusp.
The rational twist is periodic. Each mode in its finite Fourier expansion
reduces by Jacobi inversion to an absolutely bounded shifted Gaussian sum.
-/
import CompletionMachine.ThetaFactor
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

namespace CompletionMachine

open Complex Filter Topology Asymptotics HurwitzZeta HurwitzKernelBounds

noncomputable section

/-- Expand the shifted derivative at a complex argument, retaining the shift
in the linear factor as well as in the Gaussian. -/
theorem hasSum_shiftedTheta (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => ((n : ℂ) + a) * cexp (Real.pi * I * ((n : ℂ) + a) ^ 2 * w))
      (jacobiTheta₂'' a w) := by
  have h := hasSum_jacobiTheta₂_term (a * w) hw
  have h' := hasSum_jacobiTheta₂'_term (a * w) hw
  refine (((h'.div_const (2 * Real.pi * I)).add (h.mul_left (a : ℂ))).mul_left
    (cexp (Real.pi * I * (a : ℂ) ^ 2 * w))).congr_fun fun n => ?_
  rw [jacobiTheta₂'_term, mul_assoc (2 * Real.pi * I),
    mul_div_cancel_left₀ _ two_pi_I_ne_zero, ← add_mul, mul_left_comm, jacobiTheta₂_term,
    ← Complex.exp_add]
  ring_nf

/-- The majorant depends only on the height. Its zero frequency, if present,
has zero coefficient. -/
theorem norm_shiftedTheta_le (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ‖jacobiTheta₂'' a w‖ ≤ F_int 1 a w.im := by
  have h := hasSum_shiftedTheta a hw
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans_eq ?_
  simp only [F_int, Function.Periodic.lift_coe]
  refine tsum_congr fun n => ?_
  have he : ((n : ℂ) + a) = (((n : ℝ) + a : ℝ) : ℂ) := by push_cast; rfl
  rw [he, norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, f_int, pow_one]
  congr 2
  rw [show (Real.pi : ℂ) * I * ↑((n : ℝ) + a) ^ 2 * w =
    ↑(Real.pi * ((n : ℝ) + a) ^ 2) * (I * w) by push_cast; ring, re_ofReal_mul, I_mul_re]
  ring

private lemma inv_distance_tendsto (x M : ℝ) :
    Tendsto (fun z : ℂ => ‖z - x‖⁻¹) (𝓝[sectorNear M x] (x : ℂ)) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have hc : Continuous (fun z : ℂ => ‖z - x‖) := by fun_prop
    simpa using (hc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := sectorNear M x))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro he
      have h := hz.1
      rw [he, ofReal_im] at h
      exact lt_irrefl _ h))

/-- Height after Jacobi inversion centred at x, with the factor 2
from the normalization of the unary theta series. -/
def cuspHeight (x : ℝ) (z : ℂ) : ℝ := (-1 / (2 * (z - x))).im

lemma cuspHeight_eq (x : ℝ) (z : ℂ) :
    cuspHeight x z = z.im / (2 * ‖z - x‖ ^ 2) := by
  unfold cuspHeight
  rw [neg_div, one_div, neg_im, inv_im, normSq_eq_norm_sq, norm_mul, Complex.norm_ofNat]
  simp
  ring

private lemma height_pos_im {x : ℝ} {z : ℂ} (hz : 0 < cuspHeight x z) : 0 < z.im := by
  rw [cuspHeight_eq] at hz
  by_contra! hn
  exact hz.not_ge (div_nonpos_of_nonpos_of_nonneg hn (by positivity))

private lemma inv_height {z : ℂ} {x M : ℝ} (hz : z ∈ sectorNear M x) :
    (2 * (|M| + 1))⁻¹ * ‖z - x‖⁻¹ ≤ cuspHeight x z := by
  have hi := hz.1
  have hs : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro he; rw [he, ofReal_im] at hi; exact lt_irrefl _ hi))
  have hb : ‖z - x‖ ≤ (|M| + 1) * z.im := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, abs_of_pos hi]
    linarith [hz.2, mul_le_mul_of_nonneg_right (le_abs_self M) hi.le]
  rw [cuspHeight_eq]
  field_simp
  nlinarith

/-- The weight factor and exponential in the sector estimate at x. -/
def cuspBound (x δ : ℝ) (z : ℂ) : ℝ :=
  (‖z - x‖⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-δ * ‖z - x‖⁻¹)

/-- Majorant before restricting the approach to a sector. -/
def heightBound (x δ : ℝ) (z : ℂ) : ℝ :=
  (‖z - x‖⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-δ * |cuspHeight x z|)

private lemma heightBound_mono {δ ε : ℝ} (h : δ ≤ ε) (x z) :
    ‖heightBound x ε z‖ ≤ ‖heightBound x δ z‖ := by
  unfold heightBound
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Exponential decay of a single Fourier mode after Jacobi inversion. -/
theorem thetaMode_decay (a x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ (fun z : ℂ => jacobiTheta₂' a (2 * (z - x)))
      =O[comap (cuspHeight x) atTop] heightBound x δ := by
  let w (z : ℂ) := -1 / (2 * (z - x))
  have ht : Tendsto (fun z => (w z).im) (comap (cuspHeight x) atTop) atTop := tendsto_comap
  obtain ⟨p, hp, hO⟩ := isBigO_atTop_F_int_one a
  obtain ⟨C, hC, h⟩ := hO.exists_pos
  refine ⟨p, hp, IsBigO.of_bound (‖(-2 * Real.pi : ℂ)‖ * C) ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually h.bound] with z hw hb
  have hθ : ‖jacobiTheta₂'' a (w z)‖ ≤ C * Real.exp (-p * (w z).im) := by
    refine (norm_shiftedTheta_le a hw).trans ((le_abs_self _).trans ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
    exact hb
  have hi := height_pos_im (x := x) (z := z) hw
  have hs : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro he; rw [he, ofReal_im] at hi; exact lt_irrefl _ hi))
  rw [jacobiTheta₂'_functional_equation', norm_mul, norm_div,
    show (3 / 2 : ℂ) = ↑(3 / 2 : ℝ) by push_cast; rfl, norm_cpow_real,
    norm_mul (-I), norm_neg, norm_I, one_mul, norm_mul (2 : ℂ), Complex.norm_ofNat, div_eq_mul_inv,
    ← Real.inv_rpow (by positivity), heightBound, abs_of_pos (show 0 < cuspHeight x z from hw),
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖(-2 * Real.pi : ℂ)‖ * (‖z - x‖⁻¹) ^ (3 / 2 : ℝ) *
        (C * Real.exp (-p * (w z).im)) := by
      apply mul_le_mul _ hθ (norm_nonneg _) (by positivity)
      gcongr
      linarith
    _ = _ := by unfold cuspHeight w; ring

/-- A finite Fourier expansion of the rational twist, for any period L.
The estimates use the minimum of finitely many strictly positive rates. -/
theorem unaryTheta_periodic_decay {L : ℕ} [NeZero L] (A : ZMod L → ℂ) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ (fun z : ℂ => unaryTheta (fun n => A n) (z - x))
      =O[comap (cuspHeight x) atTop] heightBound x δ := by
  let P (r : ZMod L) (z : ℂ) := thetaPoint L r.val (z - x)
  have hm (r : ZMod L) : ∃ δ : ℝ, 0 < δ ∧
      P r =O[comap (cuspHeight x) atTop] heightBound x δ := by
    simpa only [P, thetaPoint, Int.cast_natCast, ofReal_div, ofReal_natCast] using
      thetaMode_decay ((r.val : ℝ) / L) x
  choose p hp hb using hm
  obtain ⟨r, -, hr⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  let c (i : ZMod L) := (L : ℂ)⁻¹ * ZMod.dft A i
  have H : (∑ i : ZMod L, fun z => c i * P i z)
      =O[comap (cuspHeight x) atTop] heightBound x (p r) := by
    refine IsBigO.sum fun i hi => ?_
    exact ((hb i).trans (isBigO_of_le _ (heightBound_mono (hr i hi) x))).const_mul_left _
  refine ⟨p r, hp r, (H.const_mul_left (2 * Real.pi * I)⁻¹).congr' ?_ .rfl⟩
  have ht : Tendsto (cuspHeight x) (comap (cuspHeight x) atTop) atTop := tendsto_comap
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with z hz
  have hi : 0 < (z - x).im := by simpa using height_pos_im hz
  rw [Finset.sum_apply, ← unaryTheta_dft A hi, inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- Descend a sequence on the integers to its specified period. -/
private lemma periodic_factor {L : ℕ} [NeZero L] {A : ℤ → ℂ}
    (hA : Function.Periodic A (L : ℤ)) :
    ∃ B : ZMod L → ℂ, ∀ n : ℤ, B n = A n := by
  refine ⟨fun r => A r.val, fun n => ?_⟩
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub n ((n : ZMod L).val : ℤ) L).mp
    (by simp)
  have h := hA.int_mul k n
  simp only [Int.cast_id, mul_comm k, ← hk, add_sub_cancel] at h
  exact h

/-- Uniform bound for arbitrary periodic coefficients as the inverted height tends to infinity. -/
theorem unaryTheta_height_decay {f : ℕ} [NeZero f] {A : ℤ → ℂ}
    (hA : Function.Periodic A (f : ℤ)) (x : ℚ) :
    ∃ δ : ℝ, 0 < δ ∧ unaryTheta A =O[comap (cuspHeight x) atTop] heightBound x δ := by
  let : NeZero x.den := ⟨x.den_ne_zero⟩
  obtain ⟨B, hB⟩ := periodic_factor (L := x.den * f) (A := radialSeq A x)
    (radialSeq_period hA x)
  have he : (fun z : ℂ => unaryTheta (fun n => B n) (z - (x : ℝ))) = unaryTheta A := by
    funext z
    unfold unaryTheta
    refine tsum_congr fun n => ?_
    dsimp only
    rw [hB, radialSeq, qSq, qSq, qSq, ← mul_assoc (n : ℂ) (A n),
      mul_assoc ((n : ℂ) * A n), ← Complex.exp_add,
      ← mul_add, add_sub_cancel]
  rw [← he]
  exact unaryTheta_periodic_decay B x

/-- At every rational x, in any fixed sector, the theta series with
periodic coefficients is O(|z-x|^(-3/2) exp(-δ/|z-x|)) for some δ > 0. -/
theorem unaryTheta_rational_decay {f : ℕ} [NeZero f] {A : ℤ → ℂ}
    (hA : Function.Periodic A (f : ℤ)) (x : ℚ) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ unaryTheta A =O[𝓝[sectorNear M x] ((x : ℝ) : ℂ)] cuspBound x δ := by
  let κ := (2 * (|M| + 1))⁻¹
  have hk : 0 < κ := by unfold κ; positivity
  have ht : Tendsto (cuspHeight x) (𝓝[sectorNear M x] ((x : ℝ) : ℂ)) atTop := by
    refine tendsto_atTop_mono' _ ?_ ((inv_distance_tendsto x M).const_mul_atTop hk)
    filter_upwards [self_mem_nhdsWithin] with z hz using inv_height hz
  obtain ⟨p, hp, hO⟩ := unaryTheta_height_decay hA x
  refine ⟨p * κ, by positivity, (hO.mono ht.le_comap).trans (IsBigO.of_bound 1 ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  unfold heightBound cuspBound
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [neg_mul, neg_mul, mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_left ((inv_height hz).trans (le_abs_self _)) hp.le)

/-- Section 11.1, decay at all rational cusps of the unary theta series
attached to a Dirichlet character. Neither primitivity nor oddness is needed. -/
theorem dirichletTheta_rational_decay {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (x : ℚ) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ (unaryTheta fun n => χ n)
      =O[𝓝[sectorNear M x] ((x : ℝ) : ℂ)] cuspBound x δ :=
  unaryTheta_rational_decay (f := f) (by intro n; simp) x M

/-- The unscaled series tends to zero in every sector at every rational cusp. -/
theorem unaryTheta_rational_cusp {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (x : ℚ) (M : ℝ) :
    Tendsto (unaryTheta fun n => χ n) (𝓝[sectorNear M x] ((x : ℝ) : ℂ)) (𝓝 0) := by
  obtain ⟨δ, hδ, hO⟩ := dirichletTheta_rational_decay χ x M
  obtain ⟨C, hC⟩ := hO.bound
  have ht : Tendsto (cuspBound x δ) (𝓝[sectorNear M x] ((x : ℝ) : ℂ)) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) δ hδ).comp (inv_distance_tendsto x M)
  exact squeeze_zero_norm' hC (by simpa using ht.norm.const_mul C)

open MatrixGroups

private lemma transform_im (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    ((g • z : UpperHalfPlane) : ℂ).im = z.im / ‖cocyc g z‖ ^ 2 := by
  have h := ModularGroup.im_smul_eq_div_normSq g z
  rw [Complex.normSq_eq_norm_sq] at h
  exact h

private lemma distance_smul (g : SL(2, ℤ)) (hc : g.1 1 0 ≠ 0)
    {x : ℚ} (hx : x = (g.1 0 0 : ℚ) / g.1 1 0) (z : UpperHalfPlane) :
    ‖((g • z : UpperHalfPlane) : ℂ) - (x : ℝ)‖⁻¹ =
      |(g.1 1 0 : ℝ)| * ‖cocyc g z‖ := by
  have hc' : (g.1 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hd := cocyc_ne_zero g z.im_pos
  have he : ((g • z : UpperHalfPlane) : ℂ) - (x : ℝ) =
      -1 / ((g.1 1 0 : ℂ) * cocyc g z) := by
    rw [coe_smul_eq, hx]
    push_cast
    field_simp
    unfold cocyc
    linear_combination -det_eq g
  rw [he, norm_div, norm_neg, norm_one, one_div, inv_inv, norm_mul, Complex.norm_intCast]

private lemma height_smul (g : SL(2, ℤ)) (hc : g.1 1 0 ≠ 0)
    {x : ℚ} (hx : x = (g.1 0 0 : ℚ) / g.1 1 0) (z : UpperHalfPlane) :
    cuspHeight x (g • z : UpperHalfPlane) = (|(g.1 1 0 : ℝ)| ^ 2 / 2) * z.im := by
  have hd := norm_pos_iff.mpr (cocyc_ne_zero g z.im_pos)
  have he := distance_smul g hc hx z
  rw [cuspHeight_eq, transform_im, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ 2),
    ← inv_pow, he]
  field_simp

/-- Uniform cuspidal decay in every integral change of coordinates, including
infinity. The norm removes the choice of branch for the weight factor.
The filter imposes no bound on the real part. -/
theorem unaryTheta_slash_decay {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (ho : χ.Odd) (g : SL(2, ℤ)) :
    ∃ δ : ℝ, 0 < δ ∧
      (fun z : UpperHalfPlane => ‖unaryTheta (fun n => χ n) (g • z : UpperHalfPlane)‖ /
        ‖cocyc g z‖ ^ (3 / 2 : ℝ)) =O[UpperHalfPlane.atImInfty]
          fun z => Real.exp (-δ * z.im) := by
  have ht : Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty atTop := tendsto_comap
  by_cases hc : g.1 1 0 = 0
  · have h : (g.1 0 0) * (g.1 1 1) = 1 := by
      have hh := g.2
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hh
      exact hh
    have hd : ∀ z : UpperHalfPlane, ‖cocyc g z‖ = 1 := by
      intro z
      rw [cocyc_of_lowerLeft hc, Complex.norm_intCast]
      have hu : IsUnit (g.1 1 1) := isUnit_of_dvd_one ⟨_, h.symm.trans (mul_comm ..)⟩
      rcases Int.isUnit_iff.mp hu with hd | hd <;> simp [hd]
    obtain ⟨C, hC⟩ := unaryTheta_decay (χ := fun n : ℤ => χ n) (chi_int_odd χ ho)
      (fun n => χ.norm_le_one _) 1 one_pos
    refine ⟨2 * Real.pi, by positivity, IsBigO.of_bound C ?_⟩
    filter_upwards [ht.eventually_ge_atTop 1] with z hz
    have hi : ((g • z : UpperHalfPlane) : ℂ).im = z.im := by rw [transform_im, hd, one_pow, div_one]
    rw [hd, Real.one_rpow, div_one, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
    simpa only [hi] using hC _ (hz.trans_eq hi.symm)
  let x : ℚ := (g.1 0 0 : ℚ) / g.1 1 0
  let κ := |(g.1 1 0 : ℝ)| ^ 2 / 2
  have hc' : (g.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hk : 0 < κ := by unfold κ; positivity
  have hm : Tendsto (fun z : UpperHalfPlane => ((g • z : UpperHalfPlane) : ℂ))
      UpperHalfPlane.atImInfty (comap (cuspHeight x) atTop) := by
    rw [tendsto_comap_iff]
    exact (ht.const_mul_atTop hk).congr fun z => (height_smul g hc (x := x) rfl z).symm
  obtain ⟨p, hp, hO⟩ := unaryTheta_height_decay (f := f) (A := fun n => χ n)
    (by intro n; simp) x
  obtain ⟨C, hC⟩ := hO.bound
  refine ⟨p * κ, by positivity, IsBigO.of_bound (C * |(g.1 1 0 : ℝ)| ^ (3 / 2 : ℝ)) ?_⟩
  filter_upwards [hm.eventually hC] with z hz
  have hd := norm_pos_iff.mpr (cocyc_ne_zero g z.im_pos)
  rw [heightBound, distance_smul g hc (x := x) rfl, height_smul g hc (x := x) rfl,
    abs_of_pos (show 0 < κ * z.im from mul_pos hk z.im_pos),
    Real.norm_of_nonneg (by positivity), Real.mul_rpow (abs_nonneg _) hd.le] at hz
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
    div_le_iff₀ (by positivity), neg_mul, mul_assoc p]
  rw [neg_mul p] at hz
  exact hz.trans_eq (by ring)

end
end CompletionMachine
