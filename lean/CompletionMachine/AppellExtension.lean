/-
"Ramanujan's Completion Machine", Definition 2.5 and Remark 2.6: two examples of extensions.

The first is an extension in which the new directions multiply the broken object by a theta constant
of the new lattice, and `d_eff` goes from `1` to `2` (`deff_depends_on_extension_theta`). So the
theta quotient does not see the change of `d_eff`.

The second is the expansion of the denominator of an Appell function into a geometric series, in
the form of Zwegers. The Appell function is an absolutely convergent series over the new lattice
`ℤ²` with the indefinite form `k²/2 + km` (`appell_double_series`), and the walls have on a
maximal negative line the same rank as before (`appellLift_spec`). This is an extension in a wider
sense than that of Definition 2.5: the wall of Appell type becomes a wall of type `sgn`, and there
is a new wall in the new direction. -/
import CompletionMachine.ExtensionExamples

namespace CompletionMachine

open Module Complex

section Theta

/-- `1 + q^n` stays away from `0` for `n ∈ ℤ`. -/
lemma norm_inv_one_add_le {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    ‖(1 + cexp (2 * Real.pi * I * τ * n))⁻¹‖ ≤ (1 - Real.exp (-(2 * Real.pi * τ.im)))⁻¹ ∧
      1 + cexp (2 * Real.pi * I * τ * n) ≠ 0 := by
  set r := Real.exp (-(2 * Real.pi * τ.im)) with hr
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    have := mul_pos Real.two_pi_pos hτ
    linarith
  have hr0 : 0 < r := Real.exp_pos _
  have hn : ‖cexp (2 * Real.pi * I * τ * n)‖ = r ^ n := by
    rw [Complex.norm_exp, hr, ← Real.rpow_intCast, ← Real.exp_mul]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * I * τ * n = ((2 * Real.pi * n : ℝ) : ℂ) * (τ * I) by
      push_cast; ring, re_ofReal_mul, mul_I_re]
    ring
  have key : 1 - r ≤ ‖1 + cexp (2 * Real.pi * I * τ * n)‖ := by
    rcases lt_trichotomy n 0 with h | h | h
    · have h1 : r⁻¹ ≤ r ^ n := by
        rw [← zpow_neg_one]
        exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega)
      have h2 : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
      have h3 := norm_sub_norm_le (cexp (2 * Real.pi * I * τ * n)) (-1)
      rw [hn, norm_neg, norm_one, sub_neg_eq_add, add_comm (cexp _)] at h3
      have h4 : 1 - r ≤ r⁻¹ - 1 := by
        have h5 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
        nlinarith
      linarith
    · subst h
      simp only [Int.cast_zero, mul_zero, Complex.exp_zero]
      norm_num
      linarith
    · have h1 : r ^ n ≤ r := by
        conv_rhs => rw [← zpow_one r]
        exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega)
      have h3 := norm_sub_norm_le (1 : ℂ) (-cexp (2 * Real.pi * I * τ * n))
      rw [norm_neg, hn, norm_one, sub_neg_eq_add] at h3
      linarith
  refine ⟨?_, fun h => ?_⟩
  · rw [norm_inv]
    exact inv_anti₀ (by linarith) key
  · rw [h, norm_zero] at key
    linarith

/-- `∑_n q^{n²}/(1 + q^n) = θ(2τ)/2` with `θ(2τ) = ∑_n q^{n²}`: the terms at `n` and `-n` have the
sum `q^{n²}`. -/
lemma tsum_theta_appell {τ : ℂ} (hτ : 0 < τ.im) :
    (Summable fun n : ℤ => ‖(1 + cexp (2 * Real.pi * I * τ * n))⁻¹ *
      cexp (2 * Real.pi * I * τ * n ^ 2)‖) ∧
    ∑' n : ℤ, (1 + cexp (2 * Real.pi * I * τ * n))⁻¹ * cexp (2 * Real.pi * I * τ * n ^ 2) =
      jacobiTheta (2 * τ) / 2 := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  have he : ∀ n : ℤ, cexp (Real.pi * I * (n : ℂ) ^ 2 * (2 * τ)) =
      cexp (2 * Real.pi * I * τ * n ^ 2) := fun n => by congr 1; ring
  have hn : Summable fun n : ℤ => ‖cexp (2 * Real.pi * I * τ * n ^ 2)‖ := by
    refine ((summable_jacobiTheta₂_term_iff 0 (2 * τ)).2 h2).norm.congr fun n => ?_
    rw [jacobiTheta₂_term, ← he]
    congr 2; ring
  have hs : Summable fun n : ℤ => ‖(1 + cexp (2 * Real.pi * I * τ * n))⁻¹ *
      cexp (2 * Real.pi * I * τ * n ^ 2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hn.mul_left (1 - Real.exp (-(2 * Real.pi * τ.im)))⁻¹)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_inv_one_add_le hτ n).1 (norm_nonneg _)
  refine ⟨hs, ?_⟩
  set v : ℤ → ℂ := fun n => (1 + cexp (2 * Real.pi * I * τ * n))⁻¹ *
    cexp (2 * Real.pi * I * τ * n ^ 2) with hv
  have hsv : Summable v := hs.of_norm
  have hadd : ∀ n : ℤ, v n + v (-n) = cexp (2 * Real.pi * I * τ * n ^ 2) := fun n => by
    have h3 := (norm_inv_one_add_le hτ n).2
    have h4 := (norm_inv_one_add_le hτ (-n)).2
    have h5 : cexp (2 * Real.pi * I * τ * n) * cexp (2 * Real.pi * I * τ * (-n : ℤ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1; push_cast; ring
    have h6 : (1 + cexp (2 * Real.pi * I * τ * n))⁻¹ +
        (1 + cexp (2 * Real.pi * I * τ * (-n : ℤ)))⁻¹ = 1 := by
      rw [inv_add_inv h3 h4, div_eq_one_iff_eq (mul_ne_zero h3 h4)]
      linear_combination -h5
    simp only [hv]
    rw [show (((-n : ℤ) : ℂ)) ^ 2 = (n : ℂ) ^ 2 by push_cast; ring, ← add_mul, h6, one_mul]
  have h3 : ∑' n, v (-n) = ∑' n, v n := (Equiv.neg ℤ).tsum_eq v
  have h4 : ∑' n, (v n + v (-n)) = ∑' n, v n + ∑' n, v (-n) :=
    hsv.tsum_add ((Equiv.neg ℤ).summable_iff.2 hsv)
  have h5 : jacobiTheta (2 * τ) = ∑' n, (v n + v (-n)) :=
    tsum_congr fun n => (he n).trans (hadd n).symm
  rw [h5, h4, h3]; ring

/-- The datum on `ℤ` with `Q(x) = x²`, the wall `x` of type `sgn` and the covector `0` of Appell
type with the parameter `-1`. The second factor of the wall kernel is the constant `1/2`. -/
noncomputable def signDatum : Datum (Fin 2) ℝ := lineDatum ![1, 0] ![.sign, .appell] ![0, -1]

/-- The lift of `signDatum` to `ℤ²` with `Q̃(x, y) = x² + y²` and the walls `x` and `y`. The second
factor of the wall kernel is `1/(1 + q^y)`. -/
noncomputable def signDatumLift : Datum (Fin 2) (ℝ × ℝ) :=
  planeDatum ![1, 0] ![0, 1] ![.sign, .appell] ![0, -1]

/-- The projection `(x, y) ↦ x` makes `signDatumLift` an extension of `signDatum`. -/
noncomputable def signDatumExtension : signDatum.Extension signDatumLift := planeExtension _ _ _ _

/-- An addition to **Remark 2.6**, the same with a stronger form of condition (ii): at the elliptic
variables that are pulled back along the projection, the broken object of the extension is the
product of the broken object of the datum and the theta function `∑ q^{n²}`, which has no zero in
the upper half-plane. The forms are definite and the negative subspaces are the whole spaces. The
broken object of the extension converges absolutely for all `τ` in the upper half-plane and all `z`,
on all cosets `(μ, 0)`, but `d_eff` is `1` for `signDatum` and `2` for `signDatumLift`. -/
theorem deff_depends_on_extension_theta :
    signDatum.neg = ⊤ ∧ signDatumLift.neg = ⊤ ∧
      (∀ (μ : ℝ) τ z, 0 < τ.im → signDatumLift.Converges (μ, 0) τ z) ∧
      (∀ (μ : ℝ) (τ : ℂ) (z : ℝ × ℝ), 0 < τ.im → jacobiTheta (2 * τ) ≠ 0 ∧
        signDatumLift.broken (μ, 0) τ ((z.1, 0), (z.2, 0)) =
          jacobiTheta (2 * τ) * signDatum.broken μ τ z) ∧
      signDatum.wallData.deff = 1 ∧ signDatumLift.wallData.deff = 2 ∧
      ¬ signDatumExtension.SameRank := by
  have hd1 : signDatum.wallData.deff = 1 := deff_lineDatum _ _ _ ⟨0, by simp⟩
  have hd2 : signDatumLift.wallData.deff = 2 := deff_planeDatum _ _ _ _ ⟨0, 1, by simp⟩
  have hk2 : ∀ τ (x : ℝ × ℝ), signDatumLift.kernel τ x =
      ((SignType.sign x.1 : ℝ) : ℂ) * (1 + cexp (2 * Real.pi * I * τ * x.2))⁻¹ := fun τ x => by
    rw [Datum.kernel, Fin.prod_univ_two]
    change wallFactor ((![0, -1] : Fin 2 → ℂ) 0) τ ((![.sign, .appell] : Fin 2 → Decoration) 0)
        (((![1, 0] : Fin 2 → ℤ) 0 : ℝ) * x.1 + ((![0, 1] : Fin 2 → ℤ) 0 : ℝ) * x.2) *
      wallFactor ((![0, -1] : Fin 2 → ℂ) 1) τ ((![.sign, .appell] : Fin 2 → Decoration) 1)
        (((![1, 0] : Fin 2 → ℤ) 1 : ℝ) * x.1 + ((![0, 1] : Fin 2 → ℤ) 1 : ℝ) * x.2) = _
    simp [wallFactor]
  have hk1 : ∀ τ (x : ℝ), signDatum.kernel τ x = ((SignType.sign x : ℝ) : ℂ) * (1 / 2) :=
    fun τ x => by
      rw [Datum.kernel, Fin.prod_univ_two]
      change wallFactor ((![0, -1] : Fin 2 → ℂ) 0) τ ((![.sign, .appell] : Fin 2 → Decoration) 0)
          (((![1, 0] : Fin 2 → ℤ) 0 : ℝ) * x) *
        wallFactor ((![0, -1] : Fin 2 → ℂ) 1) τ ((![.sign, .appell] : Fin 2 → Decoration) 1)
          (((![1, 0] : Fin 2 → ℤ) 1 : ℝ) * x) = _
      simp only [wallFactor, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul,
        Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      norm_num
  have hconv : ∀ (μ : ℝ) τ z, 0 < τ.im → signDatumLift.Converges (μ, 0) τ z := fun μ τ z hτ => by
    refine planeDatum_converges _ _ _ _ hτ z (μ, 0)
      (C := (1 - Real.exp (-(2 * Real.pi * τ.im)))⁻¹) fun x => ?_
    refine (congrArg _ (hk2 τ _)).trans_le ?_
    rw [norm_mul, Prod.fst_add, Prod.snd_add, add_zero]
    have h1 := (norm_inv_one_add_le hτ x.2).1
    have h2 : ‖((SignType.sign ((x.1 : ℝ) + μ) : ℝ) : ℂ)‖ ≤ 1 :=
      norm_wallFactor_le (δ := .sign) ⟨by simp, by simp⟩ 0 0 _
    calc _ ≤ 1 * (1 - Real.exp (-(2 * Real.pi * τ.im)))⁻¹ := by
          refine mul_le_mul h2 ?_ (norm_nonneg _) zero_le_one
          simpa using h1
      _ = _ := one_mul _
  refine ⟨rfl, rfl, hconv, fun μ τ z hτ => ⟨jacobiTheta_ne_zero (by simpa using hτ), ?_⟩, hd1, hd2,
    fun h => ?_⟩
  · obtain ⟨hv, hv'⟩ := tsum_theta_appell hτ
    let u : ℤ → ℂ := fun m => signDatum.term τ z (m + μ)
    let e₁ : ℤ ≃ signDatum.lat := lineEquiv ![1, 0] ![.sign, .appell] ![0, -1]
    let e₂ : ℤ × ℤ ≃ signDatumLift.lat := planeEquiv ![1, 0] ![0, 1] ![.sign, .appell] ![0, -1]
    have he : ∀ x, (e₂ x : ℝ × ℝ) = ((x.1 : ℝ), (x.2 : ℝ)) := fun _ => rfl
    have hterm : ∀ x : ℤ × ℤ, signDatumLift.term τ ((z.1, 0), (z.2, 0)) ((e₂ x : ℝ × ℝ) + (μ, 0)) =
        2 * u x.1 *
          ((1 + cexp (2 * Real.pi * I * τ * x.2))⁻¹ * cexp (2 * Real.pi * I * τ * x.2 ^ 2)) := by
      intro x
      simp only [u]
      rw [he, Datum.term, Datum.term, hk1, hk2]
      simp only [signDatum, signDatumLift, planeDatum_quad, lineDatum_quad, planeDatum_form,
        lineDatum_form, Prod.fst_add, Prod.snd_add, add_zero]
      push_cast
      rw [mul_add (2 * (Real.pi : ℂ) * I * τ), Complex.exp_add]
      simp only [mul_zero, add_zero]
      ring
    have hu : Summable fun m => ‖2 * u m‖ := by
      have h1 := e₂.summable_iff.2 (hconv μ τ ((z.1, 0), (z.2, 0)) hτ)
      have hinj : Function.Injective fun m : ℤ => (m, (0 : ℤ)) := fun m n h => congrArg Prod.fst h
      refine ((h1.comp_injective hinj).mul_left 2).congr fun m => ?_
      change 2 * ‖signDatumLift.term τ ((z.1, 0), (z.2, 0)) _‖ = _
      rw [hterm]
      simp only [Int.cast_zero, mul_zero, Complex.exp_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_one, norm_mul]
      norm_num
      ring
    have h1 : signDatumLift.broken (μ, 0) τ ((z.1, 0), (z.2, 0)) = ∑' x : ℤ × ℤ, 2 * u x.1 *
        ((1 + cexp (2 * Real.pi * I * τ * x.2))⁻¹ * cexp (2 * Real.pi * I * τ * x.2 ^ 2)) := by
      rw [Datum.broken]
      exact (e₂.tsum_eq _).symm.trans (tsum_congr hterm)
    have h2 : signDatum.broken μ τ z = ∑' m, u m := by
      rw [Datum.broken]
      exact (e₁.tsum_eq _).symm
    rw [h1, ← tsum_mul_tsum_of_summable_norm hu hv, hv', tsum_mul_left, h2]
    ring
  · have h3 := signDatumExtension.sameRank_iff.1 h
    omega

end Theta

/-! ### The expansion of an Appell denominator -/

section Appell

/-- The expansion of the Appell factor `1/(1 - w)` into a geometric series, for `|w| ≠ 1`:
`1/(1 - w) = ∑_{m ∈ ℤ} (sgn(m + 1/2) + sgn(1 - |w|))/2 · w^m`. With `w = z q^k` the summand
`w^m = z^m q^{km}` belongs to the lattice vector `(k, m)`. -/
theorem appell_expansion {w : ℂ} (hw : ‖w‖ ≠ 1) :
    HasSum (fun m : ℤ => (((SignType.sign ((m : ℝ) + 1 / 2) : ℝ) +
      (SignType.sign (1 - ‖w‖) : ℝ)) / 2 : ℝ) * w ^ m) (1 - w)⁻¹ := by
  have h1 : ∀ n : ℕ, SignType.sign (((n : ℤ) : ℝ) + 1 / 2) = 1 := fun n =>
    sign_pos (by push_cast; positivity)
  have h2 : ∀ n : ℕ, SignType.sign (((-((n : ℤ) + 1) : ℤ) : ℝ) + 1 / 2) = -1 := fun n =>
    sign_neg (by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast; linarith)
  rcases lt_or_gt_of_ne hw with h | h
  · have h3 : SignType.sign (1 - ‖w‖) = 1 := sign_pos (by linarith)
    rw [← add_zero (1 - w)⁻¹]
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · refine (hasSum_geometric_of_norm_lt_one h).congr_fun fun n => ?_
      rw [h1, h3]; norm_num
    · refine hasSum_zero.congr_fun fun n => ?_
      rw [h2, h3]; norm_num
  · have h3 : SignType.sign (1 - ‖w‖) = -1 := sign_neg (by linarith)
    have hw0 : w ≠ 0 := by rintro rfl; simp at h; linarith
    have hw1 : w - 1 ≠ 0 := fun h' => hw (by rw [sub_eq_zero.1 h', norm_one])
    have h4 : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    rw [← zero_add (1 - w)⁻¹]
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · refine hasSum_zero.congr_fun fun n => ?_
      rw [h1, h3]; norm_num
    · have h5 := (hasSum_geometric_of_norm_lt_one h4).mul_left (-w⁻¹)
      have h6 : -w⁻¹ * (1 - w⁻¹)⁻¹ = (1 - w)⁻¹ := by
        have : 1 - w ≠ 0 := fun h' => hw1 (by linear_combination -h')
        field_simp
        ring
      rw [h6] at h5
      refine h5.congr_fun fun n => ?_
      have h7 : ((((((-1 : SignType) : ℝ) + ((-1 : SignType) : ℝ)) / 2 : ℝ)) : ℂ) = -1 := by
        norm_num
      rw [h2, h3, h7, zpow_neg, ← inv_zpow, zpow_add_one₀ (inv_ne_zero hw0), zpow_natCast]
      ring

/-- The norms of the terms of `appell_expansion` have the sum `1/|1 - |w||`. -/
lemma appell_expansion_norm {w : ℂ} (hw : ‖w‖ ≠ 1) :
    HasSum (fun m : ℤ => ‖((((SignType.sign ((m : ℝ) + 1 / 2) : ℝ) +
      (SignType.sign (1 - ‖w‖) : ℝ)) / 2 : ℝ) : ℂ) * w ^ m‖) |1 - ‖w‖|⁻¹ := by
  have h1 := Complex.hasSum_re (appell_expansion (w := (‖w‖ : ℂ)) (by simpa using hw))
  have h2 : HasSum (fun m : ℤ => ((SignType.sign ((m : ℝ) + 1 / 2) : ℝ) +
      (SignType.sign (1 - ‖w‖) : ℝ)) / 2 * ‖w‖ ^ m) (1 - ‖w‖)⁻¹ := by
    have h3 : ((1 - (‖w‖ : ℂ))⁻¹).re = (1 - ‖w‖)⁻¹ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [h3] at h1
    refine h1.congr_fun fun m => ?_
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
      norm_norm]
  have hs : ∀ m : ℤ, -1 ≤ (SignType.sign ((m : ℝ) + 1 / 2) : ℝ) ∧
      (SignType.sign ((m : ℝ) + 1 / 2) : ℝ) ≤ 1 := fun m => by
    rcases SignType.sign ((m : ℝ) + 1 / 2) with _ | _ | _ <;> norm_num
  have hp : ∀ m : ℤ, 0 ≤ ‖w‖ ^ m := fun m => zpow_nonneg (norm_nonneg w) m
  rcases lt_or_gt_of_ne hw with h | h
  · have h3 : SignType.sign (1 - ‖w‖) = 1 := sign_pos (by linarith)
    rw [abs_of_pos (by linarith : 0 < 1 - ‖w‖)]
    refine h2.congr_fun fun m => ?_
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    rw [h3, SignType.coe_one]; linarith [hs m]
  · have h3 : SignType.sign (1 - ‖w‖) = -1 := sign_neg (by linarith)
    rw [abs_of_neg (by linarith : 1 - ‖w‖ < 0), ← neg_inv]
    refine h2.neg.congr_fun fun m => ?_
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos, neg_mul]
    rw [h3, SignType.coe_neg, SignType.coe_one]; linarith [hs m]

/-- An Appell datum: `Λ = ℤ`, `Q(k) = k²/2`, one wall `k` of Appell type and `V₋ = V`. Its broken
object is an Appell function `∑_k q^{k²/2} e^{2πikv}/(1 - z q^k)`. -/
noncomputable def appellDatum (z : ℂ) : Datum (Fin 1) ℝ where
  lat := Submodule.span ℤ {(1 : ℝ)}
  isLattice := ⟨1, Basis.singleton (Fin 1) ℝ, by congr 1; ext x; simp⟩
  form := LinearMap.mul ℝ ℝ
  form_symm x y := by simp [mul_comm]
  form_nondeg x h := by simpa using h 1
  form_integral x hx y hy := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨m * n, by simp⟩
  neg := ⊤
  wall _ := LinearMap.id
  wall_rational _ x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨m, by simp⟩
  deco _ := .appell
  par _ := z
  level := 2
  level_pos := two_pos
  level_wall _ x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨2 * m, by push_cast; simp⟩

/-- The datum of the expanded Appell function: `Λ̃ = ℤ²` with `Q̃(k, m) = k²/2 + km`, of signature
`(1, 1)`, the walls `k` and `m` of type `sgn`, and the maximal negative subspace `Ṽ₋ = ℝ(1, -1)`. -/
noncomputable def appellLift : Datum (Fin 2) (ℝ × ℝ) where
  lat := (lineDatum (fun _ : Fin 1 => 1) (fun _ => .sign) 0).sum
    (lineDatum (fun _ : Fin 1 => 1) (fun _ => .sign) 0) |>.lat
  isLattice := (lineDatum (fun _ : Fin 1 => 1) (fun _ => .sign) 0).sum
    (lineDatum (fun _ : Fin 1 => 1) (fun _ => .sign) 0) |>.isLattice
  form := (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) +
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) +
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)
  form_symm x y := by
    change x.1 * y.1 + x.1 * y.2 + x.2 * y.1 = y.1 * x.1 + y.1 * x.2 + y.2 * x.1
    ring
  form_nondeg x h := by
    have h1 : x.1 * 0 + x.1 * 1 + x.2 * 0 = 0 := h (0, 1)
    have h2 : x.1 * 1 + x.1 * 0 + x.2 * 1 = 0 := h (1, 0)
    exact Prod.ext (by simpa using h1) (by simp at h1 h2; simpa [h1] using h2)
  form_integral x hx y hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy.1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hy.2
    refine ⟨a * c + a * d + b * c, ?_⟩
    change x.1 * y.1 + x.1 * y.2 + x.2 * y.1 = _
    rw [← ha, ← hb, ← hc, ← hd]
    simp
  neg := Submodule.span ℝ {(1, -1)}
  wall := ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ]
  wall_rational i x hx := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    fin_cases i
    · exact ⟨a, by simp [← ha]⟩
    · exact ⟨b, by simp [← hb]⟩
  deco _ := .sign
  par _ := 0
  level := 2
  level_pos := two_pos
  level_wall i x hx := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    fin_cases i
    · exact ⟨2 * a, by push_cast; simp [← ha]⟩
    · exact ⟨2 * b, by push_cast; simp [← hb]⟩

lemma appellLift_form (x y : ℝ × ℝ) :
    appellLift.form x y = x.1 * y.1 + x.1 * y.2 + x.2 * y.1 := rfl

lemma appellLift_quad (x : ℝ × ℝ) : appellLift.quad x = x.1 ^ 2 / 2 + x.1 * x.2 := by
  rw [Datum.quad, appellLift_form]; ring

/-- The lattices of `appellDatum` and `appellLift` are unimodular, and `2` is a level in the sense
of **Definition 2.1**(v). -/
lemma appell_isLevel (z : ℂ) :
    (∀ μ ∈ (appellDatum z).dualLat, (appellDatum z).IsLevel μ (appellDatum z).level) ∧
      ∀ μ ∈ appellLift.dualLat, appellLift.IsLevel μ appellLift.level := by
  constructor
  · intro μ hμ
    obtain ⟨k, hk⟩ := hμ 1 (Submodule.mem_span_singleton_self 1)
    have hk' : μ = k := (mul_one μ).symm.trans hk
    refine ⟨two_pos, fun x hx => ?_⟩
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [hk', zsmul_one]
    refine ⟨⟨(m + k) ^ 2, ?_⟩, fun i => ⟨2 * (m + k), ?_⟩⟩
    · change ((2 : ℕ) : ℝ) * (((m : ℝ) + k) * (m + k) / 2) = _
      push_cast; ring
    · change ((2 : ℕ) : ℝ) * ((m : ℝ) + k) = _
      push_cast; ring
  · intro μ hμ
    obtain ⟨k, hk⟩ := hμ (0, 1) ⟨zero_mem _, Submodule.mem_span_singleton_self 1⟩
    obtain ⟨l, hl⟩ := hμ (1, 0) ⟨Submodule.mem_span_singleton_self 1, zero_mem _⟩
    rw [appellLift_form] at hk hl
    simp only [mul_one, mul_zero, add_zero, zero_add] at hk hl
    refine ⟨two_pos, fun x hx => ?_⟩
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx.2
    rw [zsmul_one] at hm hn
    have h1 : (x + μ).1 = m + k := by rw [Prod.fst_add, hm, hk]
    have h2 : (x + μ).2 = n + (l - k) := by rw [Prod.snd_add, hn, ← hl, ← hk]; ring
    refine ⟨⟨(m + k) ^ 2 + 2 * (m + k) * (n + (l - k)), ?_⟩, fun i => ?_⟩
    · rw [appellLift_quad, h1, h2]
      change ((2 : ℕ) : ℝ) * _ = _
      push_cast; ring
    · fin_cases i
      · refine ⟨2 * (m + k), ?_⟩
        change ((2 : ℕ) : ℝ) * (x + μ).1 = _
        rw [h1]; push_cast; ring
      · refine ⟨2 * (n + (l - k)), ?_⟩
        change ((2 : ℕ) : ℝ) * (x + μ).2 = _
        rw [h2]; push_cast; ring

/-- An addition to **Remark 2.6**: the expansion of an Appell function. In `appellLift` the exponent
of `q^{k²/2} (z q^k)^m` is `Q̃(k, m)`, the subspace `Ṽ₋` is maximal negative, and the walls have
rank `1` on it, as the wall `k` has on `V₋ = V`. So `d_eff` does not change. The wall of the datum
is `B̃(e, ·)` with the isotropic vector `e = (0, 1)`, and `Ṽ₋` does not contain `V₋`. -/
theorem appellLift_spec (z : ℂ) :
    (∀ x : ℝ × ℝ, appellLift.quad x = (appellDatum z).quad x.1 + x.1 * x.2) ∧
      appellLift.IsMaxNeg appellLift.neg ∧
      (appellDatum z).wallData.deff = 1 ∧ appellLift.wallData.deff = 1 ∧
      (∀ x : ℝ × ℝ, (appellDatum z).wall 0 x.1 = appellLift.form (0, 1) x) ∧
      appellLift.form (0, 1) (0, 1) = 0 ∧
      ¬ ∀ v ∈ (appellDatum z).neg, ((v, 0) : ℝ × ℝ) ∈ appellLift.neg := by
  have hneg : ∀ x ∈ appellLift.neg, ∃ t : ℝ, x = (t, -t) := fun x hx => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨t, by simp⟩
  refine ⟨fun x => ?_, ⟨fun x hx hx0 => ?_, fun U hU hUn => ?_⟩, ?_, ?_, fun x => ?_, ?_,
    fun h => ?_⟩
  · change (x.1 * x.1 + x.1 * x.2 + x.2 * x.1) / 2 = x.1 * x.1 / 2 + x.1 * x.2
    ring
  · obtain ⟨t, rfl⟩ := hneg x hx
    rw [appellLift_form]
    have ht : t ≠ 0 := by rintro rfl; simp at hx0
    have := mul_self_pos.2 ht
    simp only
    linarith
  · refine le_antisymm (fun x hx => ?_) hU
    have hu : ((1, -1) : ℝ × ℝ) ∈ U := hU (Submodule.mem_span_singleton_self _)
    have h1 : ((x.1 + x.2, 0) : ℝ × ℝ) ∈ U := by
      have h2 := U.add_mem hx (U.smul_mem x.2 hu)
      have h3 : x + x.2 • ((1, -1) : ℝ × ℝ) = (x.1 + x.2, 0) := by
        ext <;> simp
      rwa [h3] at h2
    have h2 : x.1 + x.2 = 0 := by
      by_contra hne
      have h3 := hUn _ h1 fun h => hne (congrArg Prod.fst h)
      rw [appellLift_form] at h3
      simp only [mul_zero, zero_mul, add_zero] at h3
      exact absurd (mul_self_pos.2 hne) h3.not_gt
    refine Submodule.mem_span_singleton.2 ⟨x.1, ?_⟩
    ext <;> simp
    linarith
  · refine ((appellDatum z).deff_eq_finrank_neg fun u _ hu => hu 0).trans ?_
    exact (finrank_top ℝ ℝ).trans (finrank_self ℝ)
  · refine (appellLift.deff_eq_finrank_neg fun u hu hu' => ?_).trans ?_
    · obtain ⟨t, rfl⟩ := hneg u hu
      have h1 : t = 0 := hu' 0
      simp [h1]
    · exact finrank_span_singleton (by simp)
  · rw [appellLift_form]
    change x.1 = _
    ring
  · rw [appellLift_form]; ring
  · obtain ⟨t, ht⟩ := hneg _ (h 1 Submodule.mem_top)
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    simp only at h1 h2
    linarith

/-- An addition to **Remark 2.6**: the expanded Appell function. Let `z = e^{2πiu}` with
`k Im τ + Im u ≠ 0` for all `k ∈ ℤ`, that is `|z q^k| ≠ 1`. The Appell function
`∑_k q^{k²/2} e^{2πikv}/(1 - z q^k)` is the absolutely convergent theta series on `Λ̃ = ℤ²` with the
form `Q̃(k, m) = k²/2 + km`, the kernel `(sgn(m + 1/2) + sgn(k Im τ + Im u))/2` and the elliptic
variable `(u, v - u)`. The real and imaginary parts of the elliptic variables are given separately.
-/
theorem appell_double_series {τ u : ℂ} (hτ : 0 < τ.im) (hu : ∀ k : ℤ, k * τ.im + u.im ≠ 0)
    (v : ℝ × ℝ) :
    let K : ℝ × ℝ → ℂ := fun x => (((SignType.sign (x.2 + 1 / 2) : ℝ) +
      (SignType.sign (x.1 * τ.im + u.im) : ℝ)) / 2 : ℝ)
    let w : (ℝ × ℝ) × (ℝ × ℝ) := ((u.re, v.1 - u.re), (u.im, v.2 - u.im))
    (Summable fun x : ℤ × ℤ => ‖appellLift.termWith K τ w (x.1, x.2)‖) ∧
      (appellDatum (cexp (2 * Real.pi * I * u))).Converges 0 τ v ∧
      (appellDatum (cexp (2 * Real.pi * I * u))).broken 0 τ v =
        ∑' x : ℤ × ℤ, appellLift.termWith K τ w (x.1, x.2) := by
  intro K w
  set z := cexp (2 * Real.pi * I * u) with hz
  let W : ℤ → ℂ := fun k => z * cexp (2 * Real.pi * I * τ * (k : ℝ))
  let A : ℤ → ℂ := fun k => (appellDatum z).termWith (fun _ => 1) τ v k
  let G : ℤ × ℤ → ℂ := fun x => appellLift.termWith K τ w (x.1, x.2)
  have hWexp : ∀ k, W k = cexp (2 * Real.pi * I * (u + τ * k)) := fun k => by
    simp only [W, hz]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hWn : ∀ k : ℤ, ‖W k‖ = Real.exp (-(2 * Real.pi * (k * τ.im + u.im))) := fun k => by
    rw [hWexp, Complex.norm_exp]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * I * (u + τ * k) = ((2 * Real.pi : ℝ) : ℂ) * ((u + τ * k) * I) by
      push_cast; ring, re_ofReal_mul, mul_I_re, add_im, ← ofReal_intCast, im_mul_ofReal]
    ring
  have hsgn : ∀ k : ℤ, SignType.sign ((k : ℝ) * τ.im + u.im) = SignType.sign (1 - ‖W k‖) := by
    intro k
    rw [hWn]
    rcases lt_or_gt_of_ne (hu k) with h | h
    · have h1 : 1 < Real.exp (-(2 * Real.pi * (k * τ.im + u.im))) :=
        Real.one_lt_exp_iff.2 (neg_pos.2 (mul_neg_of_pos_of_neg Real.two_pi_pos h))
      rw [sign_neg h, sign_neg (by linarith)]
    · have h1 : Real.exp (-(2 * Real.pi * (k * τ.im + u.im))) < 1 :=
        Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos Real.two_pi_pos h))
      rw [sign_pos h, sign_pos (by linarith)]
  have hW1 : ∀ k, ‖W k‖ ≠ 1 := fun k => by
    rw [hWn, Ne, Real.exp_eq_one_iff, neg_eq_zero]
    exact mul_ne_zero Real.two_pi_pos.ne' (hu k)
  -- the terms of the two series
  have hterm : ∀ k m : ℤ, G (k, m) = A k *
      ((((SignType.sign ((m : ℝ) + 1 / 2) : ℝ) + (SignType.sign (1 - ‖W k‖) : ℝ)) / 2 : ℝ) *
        W k ^ m) := by
    intro k m
    have h1 : cexp (2 * Real.pi * I * τ * ((k : ℝ) ^ 2 / 2 + (k : ℝ) * m : ℝ)) *
        cexp (2 * Real.pi * I * (((k : ℝ) * u.re + (k : ℝ) * (v.1 - u.re) + (m : ℝ) * u.re : ℝ) +
          ((k : ℝ) * u.im + (k : ℝ) * (v.2 - u.im) + (m : ℝ) * u.im : ℝ) * I)) =
        A k * W k ^ m := by
      change _ = 1 * cexp (2 * Real.pi * I * τ * ((k : ℝ) * k / 2 : ℝ)) *
        cexp (2 * Real.pi * I * (((k : ℝ) * v.1 : ℝ) + ((k : ℝ) * v.2 : ℝ) * I)) * W k ^ m
      rw [hWexp, ← Complex.exp_int_mul, one_mul, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination (2 * Real.pi * I * m) * Complex.re_add_im u
    simp only [G]
    rw [Datum.termWith, appellLift_quad, appellLift_form, appellLift_form, mul_assoc]
    simp only [w]
    rw [h1]
    simp only [K, hsgn]
    ring
  have hterm' : ∀ k : ℤ, (appellDatum z).term τ v ((k : ℝ) + 0) = A k * (1 - W k)⁻¹ := by
    intro k
    have h1 : (appellDatum z).kernel τ (k : ℝ) = (1 - W k)⁻¹ := by
      rw [Datum.kernel, Fin.prod_univ_one]; rfl
    change (appellDatum z).term τ v ((k : ℝ) + 0) = (appellDatum z).termWith (fun _ => 1) τ v k * _
    rw [add_zero, Datum.term, h1, Datum.termWith]
    ring
  -- the bounds
  have hA : Summable fun k => ‖A k‖ := by
    refine (summable_gauss (half_pos hτ) 0 (v.2 / 2)).congr fun k => ?_
    simp only [A]
    rw [Datum.norm_termWith, norm_one, one_mul]
    change _ = Real.exp (-(2 * Real.pi) * (τ.im * ((k : ℝ) * k / 2) + (k : ℝ) * v.2))
    congr 1; ring
  obtain ⟨r, hr, hrW⟩ : ∃ r : ℝ, 0 < r ∧ ∀ k, r ≤ |1 - ‖W k‖| := by
    let a := -u.im / τ.im
    have ha : ∀ k : ℤ, (k : ℝ) * τ.im + u.im = -(τ.im * (a - k)) := fun k => by
      simp only [a]; field_simp; ring
    have hδ : 0 < |a - round a| := abs_pos.2 fun h => hu (round a) (by rw [ha, h]; simp)
    have hd : 0 < 2 * Real.pi * (τ.im * |a - round a|) := by positivity
    set d := 2 * Real.pi * (τ.im * |a - round a|) with hddef
    refine ⟨1 - Real.exp (-d), by linarith [Real.exp_lt_one_iff.2 (neg_neg_of_pos hd)], fun k => ?_⟩
    have h1 : d ≤ |2 * Real.pi * (k * τ.im + u.im)| := by
      rw [ha, mul_neg, abs_neg, abs_mul (2 * Real.pi), abs_mul τ.im, abs_of_pos Real.two_pi_pos,
        abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (round_le a k) hτ.le)
        Real.two_pi_pos.le
    rw [hWn]
    rcases le_total 0 (2 * Real.pi * (k * τ.im + u.im)) with h | h
    · rw [abs_of_nonneg h] at h1
      have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
      exact (by linarith : _ ≤ 1 - Real.exp (-(2 * Real.pi * (k * τ.im + u.im)))).trans
        (le_abs_self _)
    · rw [abs_of_nonpos h] at h1
      have h2 := Real.exp_le_exp.2 h1
      have h3 := Real.add_one_le_exp d
      have h4 := Real.add_one_le_exp (-d)
      refine le_trans ?_ (neg_le_abs _)
      linarith
  have hinv : ∀ k, |1 - ‖W k‖|⁻¹ ≤ r⁻¹ := fun k => inv_anti₀ hr (hrW k)
  have hfib : ∀ k, HasSum (fun m => ‖G (k, m)‖) (‖A k‖ * |1 - ‖W k‖|⁻¹) := fun k =>
    ((appell_expansion_norm (hW1 k)).mul_left ‖A k‖).congr_fun fun m => by rw [hterm, norm_mul]
  have hs : Summable fun x => ‖G x‖ := by
    refine (summable_prod_of_nonneg fun x => norm_nonneg (G x)).2
      ⟨fun k => (hfib k).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun m => norm_nonneg _) (fun k => ?_)
      (hA.mul_right r⁻¹)
    exact (hfib k).tsum_eq.trans_le (mul_le_mul_of_nonneg_left (hinv k) (norm_nonneg _))
  let e : ℤ ≃ (appellDatum z).lat := lineEquiv (fun _ : Fin 1 => 1) (fun _ => .sign) 0
  have he : ∀ k, (e k : ℝ) = k := fun _ => rfl
  refine ⟨hs, ?_, ?_⟩
  · refine e.summable_iff.1 (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hA.mul_right r⁻¹))
    rw [Function.comp_apply, he, hterm', norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hinv k)) (norm_nonneg _)
    refine inv_anti₀ (hr.trans_le (hrW k)) ?_
    have h1 := abs_norm_sub_norm_le (1 : ℂ) (W k)
    rwa [norm_one] at h1
  · rw [Datum.broken, ← e.tsum_eq]
    refine Eq.trans ?_ (hs.of_norm.tsum_prod).symm
    refine tsum_congr fun k => ?_
    rw [he, hterm']
    exact (((appell_expansion (hW1 k)).mul_left (A k)).congr_fun fun m => hterm k m).tsum_eq.symm

end Appell

end CompletionMachine
