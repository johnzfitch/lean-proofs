/-
"The Astroid Tower", Proposition 5.2, the logarithmic capacity `(ν-1)/ν` of the `ν`-cusped
hypocycloid and `3/4` of the astroid. The capacity is taken here in the form of Chebyshev's
constant: the infimum of `(max_K |p|)^{1/n}` over the monic polynomials `p` of degree `n ≥ 1`. That
this number is the logarithmic capacity of every compact set is a theorem of Fekete and Szegő, which
is not used. `LogCapacity.lean` proves the value for the logarithmic capacity itself.

Let `c = (ν-1)/ν` and `w(z) = cz + z^{1-ν}/ν`. For a monic polynomial `p` of degree `n` the function
`ζⁿ p(w(1/ζ))` is a polynomial in `ζ` with value `cⁿ` at `0`, so `max_K |p| ≥ cⁿ` by the maximum
principle. For the other inequality let `H_n(w)/cⁿ` be the coefficients of
`1/(1 - (w/c)T + T^ν/(ν-1))`. `H_n` is monic of degree `n`, and for `w` on the hypocycloid the
denominator has no zero in `|T| < 1`, so `|H_n(w)| ≤ cⁿ (n+1)^ν`.
-/
import AstroidTower.Curves
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.PowerSeries.Inverse

namespace AstroidTower

open Complex Filter Topology Set Polynomial

/-- Chebyshev's constant of a set `K` in the plane: the infimum of `(sup_K |p|)^{1/n}` over the
monic polynomials `p` of degree `n ≥ 1`. For compact `K` it is equal to the logarithmic capacity
(Fekete, Szegő; not proved here). -/
noncomputable def chebyshevConstant (K : Set ℂ) : ℝ :=
  sInf {x | ∃ p : ℂ[X], p.Monic ∧ 0 < p.natDegree ∧
    x = (⨆ z : K, ‖p.eval (z : ℂ)‖) ^ (1 / (p.natDegree : ℝ))}

/-! ### The exterior map -/

/-- The identity behind the univalence of the exterior map: if `|u| ≤ 1`, `|v| ≤ 1`, `|uv| < 1` and
`m(u - v) = uv(u^m - v^m)` with `m ≥ 1`, then `u = v`. -/
lemma eq_of_two_mode {m : ℕ} (hm : 1 ≤ m) {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (huv : ‖u * v‖ < 1) (h : m * (u - v) = u * v * (u ^ m - v ^ m)) : u = v := by
  by_contra hne
  have h1 : (m : ℂ) = u * v * ∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i) := by
    refine mul_right_cancel₀ (sub_ne_zero.2 hne) ?_
    rw [h, ← geom_sum₂_mul]; ring
  have h2 : ‖∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i)‖ ≤ m := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hu) (pow_le_one₀ (norm_nonneg _) hv)
      (by positivity) zero_le_one).trans_eq (one_mul 1)
  have h3 := congrArg norm h1
  rw [Complex.norm_natCast, norm_mul] at h3
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : ‖u * v‖ * ‖∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i)‖ ≤ ‖u * v‖ * m :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  nlinarith

/-- `w_ν` in the variable `ζ = 1/z`. -/
lemma laurent_inv {m : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0) :
    laurent (m + 1) ζ⁻¹ = (m + ζ ^ (m + 1)) / (((m : ℂ) + 1) * ζ) := by
  have h : (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) := by push_cast; ring
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [laurent, h, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  push_cast
  field_simp
  ring

/-- The exterior map: `w_ν` is injective on `|z| > 1`. -/
theorem laurent_injOn {ν : ℕ} (hν : 2 ≤ ν) : InjOn (laurent ν) {z | 1 < ‖z‖} := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  intro z hz y hy h
  have hz : 1 < ‖z‖ := hz
  have hy : 1 < ‖y‖ := hy
  have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; linarith
  have hy0 : y ≠ 0 := by rintro rfl; rw [norm_zero] at hy; linarith
  have hzi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hyi : ‖y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hy
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [← inv_inv z, ← inv_inv y, laurent_inv (inv_ne_zero hz0), laurent_inv (inv_ne_zero hy0),
    div_eq_div_iff (mul_ne_zero hm (inv_ne_zero hz0)) (mul_ne_zero hm (inv_ne_zero hy0))] at h
  refine inv_injective (eq_of_two_mode (m := m) (by omega) hzi.le hyi.le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hyi.le).trans_lt hzi
  · refine mul_left_cancel₀ hm ?_
    linear_combination -h

/-- The leading coefficient of the exterior map: `w_ν(z)/z → (ν-1)/ν` as `z → ∞`. -/
theorem laurent_div_tendsto {ν : ℕ} (hν : 2 ≤ ν) :
    Tendsto (fun z => laurent ν z / z) (Bornology.cobounded ℂ) (𝓝 (((ν : ℂ) - 1) / ν)) := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have h1 : Tendsto (fun z : ℂ => ((((m + 1 : ℕ) : ℂ) - 1) + z⁻¹ ^ (m + 1)) / ((m + 1 : ℕ) : ℂ))
      (Bornology.cobounded ℂ) (𝓝 (((((m + 1 : ℕ) : ℂ) - 1) + 0 ^ (m + 1)) / ((m + 1 : ℕ) : ℂ))) :=
    (tendsto_const_nhds.add (tendsto_inv₀_cobounded.pow _)).div_const _
  rw [zero_pow (Nat.succ_ne_zero m), add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Bornology.isBounded_def.1
    (Bornology.isBounded_singleton (x := (0 : ℂ)))] with z hz
  have hz : z ≠ 0 := hz
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  nth_rw 2 [← inv_inv z]
  rw [laurent_inv (inv_ne_zero hz)]
  push_cast
  field_simp
  ring

/-! ### The lower bound -/

lemma lower_bound {ν : ℕ} (hν : 2 ≤ ν) {p : ℂ[X]} (hp : p.Monic) {M : ℝ}
    (hM : ∀ z ∈ hypocycloid ν, ‖p.eval z‖ ≤ M) : (((ν : ℝ) - 1) / ν) ^ p.natDegree ≤ M := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  set n := p.natDegree with hn
  set a : ℂ → ℂ := fun ζ => (m + ζ ^ (m + 1)) / ((m : ℂ) + 1) with ha
  set g : ℂ → ℂ := fun ζ => ∑ k ∈ Finset.range (n + 1), p.coeff k * a ζ ^ k * ζ ^ (n - k) with hg
  have hgd : Differentiable ℂ g := by
    refine Differentiable.fun_sum fun k _ => ?_
    simp only [ha]; fun_prop
  have hval : ∀ ζ : ℂ, ζ ≠ 0 → g ζ = ζ ^ n * p.eval (laurent (m + 1) ζ⁻¹) := by
    intro ζ hζ
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := by have := Finset.mem_range.1 hk; omega
    have e : laurent (m + 1) ζ⁻¹ = a ζ / ζ := by rw [laurent_inv hζ, ha, div_div]
    rw [e, div_pow (a ζ) ζ k, pow_sub₀ ζ hζ hk]
    field_simp
  have h0 : g 0 = (((m + 1 : ℕ) - 1 : ℂ) / ((m + 1 : ℕ) : ℂ)) ^ n := by
    rw [hg]
    simp only
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => ?_]
    · rw [Nat.sub_self, pow_zero, mul_one, zero_add, hn, hp.coeff_natDegree, one_mul]
      simp [ha]
    · have : n - k ≠ 0 := by have := Finset.mem_range.1 hk; omega
      rw [zero_pow this, mul_zero]
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball (f := g) (C := M) hgd.diffContOnCl (fun ζ hζ => ?_)
    (z := 0) (subset_closure (Metric.mem_ball_self one_pos))
  · rw [h0, norm_pow, norm_div] at hb
    have e : ‖((m + 1 : ℕ) : ℂ) - 1‖ = ((m + 1 : ℕ) : ℝ) - 1 := by
      push_cast; rw [add_sub_cancel_right, add_sub_cancel_right, Complex.norm_natCast]
    rwa [e, Complex.norm_natCast] at hb
  · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hζ
    have hζ0 : ζ ≠ 0 := by rintro rfl; rw [norm_zero] at hζ; exact zero_ne_one hζ
    rw [hval ζ hζ0, norm_mul, norm_pow, hζ, one_pow, one_mul]
    refine hM _ ?_
    rw [← laurent_image (Nat.succ_ne_zero m)]
    exact mem_image_of_mem _ (by rw [mem_sphere_zero_iff_norm, norm_inv, hζ, inv_one])

/-! ### The upper bound -/

/-- If the polynomial `P` has `P(0) = 1` and no zero in `|T| < 1`, the coefficients of `1/P` are
bounded by `(n+1)^{deg P}`. -/
lemma coeff_inv_le (d : ℕ) : ∀ (P : ℂ[X]) (f : PowerSeries ℂ), P.natDegree = d → P.coeff 0 = 1 →
    (∀ T, P.eval T = 0 → 1 ≤ ‖T‖) → f * (P : PowerSeries ℂ) = 1 →
    ∀ n, ‖PowerSeries.coeff n f‖ ≤ ((n : ℝ) + 1) ^ d := by
  induction d with
  | zero =>
    intro P f hd h0 _ hf n
    have hP : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_one]
    rw [hP, Polynomial.coe_one, mul_one] at hf
    rw [hf, PowerSeries.coeff_one, pow_zero]
    split_ifs <;> simp
  | succ d ih =>
    intro P f hd h0 hz hf
    obtain ⟨ρ, hρ⟩ := Complex.exists_root (f := P) (Polynomial.natDegree_pos_iff_degree_pos.1
      (by omega))
    have hρ1 : 1 ≤ ‖ρ‖ := hz ρ hρ
    have hρ0 : ρ ≠ 0 := by rintro rfl; rw [norm_zero] at hρ1; linarith
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 hρ
    have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; rw [hQ] at h0; simp at h0
    set Q' : ℂ[X] := C (-ρ) * Q with hQ'
    have hP : P = (1 - C ρ⁻¹ * X) * Q' := by
      rw [hQ, hQ']
      have : (C ρ⁻¹ : ℂ[X]) * C (-ρ) = -1 := by
        rw [← C_mul, mul_neg, inv_mul_cancel₀ hρ0, C_neg, C_1]
      have h2 : (C (-ρ) : ℂ[X]) + C ρ = 0 := by rw [C_neg, neg_add_cancel]
      linear_combination (X * Q) * this - Q * h2
    have hd' : Q'.natDegree = d := by
      rw [hQ', Polynomial.natDegree_C_mul (neg_ne_zero.2 hρ0)]
      rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero ρ) hQ0,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    have h0' : Q'.coeff 0 = 1 := by
      rw [hP, Polynomial.mul_coeff_zero] at h0
      simpa using h0
    have hz' : ∀ T, Q'.eval T = 0 → 1 ≤ ‖T‖ := fun T hT => hz T (by rw [hP, eval_mul, hT, mul_zero])
    set f' : PowerSeries ℂ := f * ((1 - C ρ⁻¹ * X : ℂ[X]) : PowerSeries ℂ) with hf'
    have hf1 : f' * (Q' : PowerSeries ℂ) = 1 := by
      rw [hf', mul_assoc, ← Polynomial.coe_mul, ← hP, hf]
    have hb := ih Q' f' hd' h0' hz' hf1
    have hc0 : PowerSeries.coeff 0 f' = PowerSeries.coeff 0 f := by
      rw [hf', PowerSeries.coeff_mul]; simp
    have hcs : ∀ n, PowerSeries.coeff (n + 1) f =
        PowerSeries.coeff (n + 1) f' + ρ⁻¹ * PowerSeries.coeff n f := by
      intro n
      have e : f' = f - PowerSeries.C ρ⁻¹ * (f * PowerSeries.X) := by
        rw [hf']; push_cast; ring
      rw [e, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]; ring
    have hρi : ‖ρ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hρ1
    intro n
    induction n with
    | zero => rw [← hc0]; simpa using hb 0
    | succ n ihn =>
      rw [hcs]
      have h1 : ‖ρ⁻¹ * PowerSeries.coeff n f‖ ≤ ((n : ℝ) + 1) ^ (d + 1) := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hρi).trans ihn
      have h2 := hb (n + 1)
      push_cast at h2 ⊢
      have h3 : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1 + 1) ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith) d
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ ((n : ℝ) + 1 + 1) ^ d + ((n : ℝ) + 1) ^ (d + 1) := add_le_add h2 h1
        _ = ((n : ℝ) + 1 + 1) ^ d + ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ d := by ring
        _ ≤ ((n : ℝ) + 1 + 1) ^ d + ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) ^ d := by gcongr
        _ = ((n : ℝ) + 1 + 1) ^ (d + 1) := by ring

/-- The scaled Faber-type polynomials: a sequence of monic polynomials with
`H₀ = 1` and `(∑ H_n Tⁿ)(1 - XT + e T^ν) = 1`. -/
lemma exists_polys {ν : ℕ} (hν : 2 ≤ ν) (e : ℂ) : ∃ H : ℕ → ℂ[X],
    (∀ n, (H n).Monic ∧ (H n).natDegree = n) ∧ H 0 = 1 ∧
      ∀ n, H (n + 1) = X * H n - if ν ≤ n + 1 then C e * H (n + 1 - ν) else 0 := by
  set D : PowerSeries ℂ[X] := 1 - PowerSeries.C X * PowerSeries.X +
    PowerSeries.C (C e) * PowerSeries.X ^ ν with hD
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℂ[X]ˣ) : ℂ[X]) := by
    simp [hD, zero_pow (by omega : ν ≠ 0)]
  set F := PowerSeries.invOfUnit D 1 with hF
  have hDF : D * F = 1 := PowerSeries.mul_invOfUnit D 1 hD0
  have h0 : PowerSeries.coeff 0 F = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF, PowerSeries.constantCoeff_invOfUnit]
    simp
  have hrec : ∀ n, PowerSeries.coeff (n + 1) F = X * PowerSeries.coeff n F -
      if ν ≤ n + 1 then C e * PowerSeries.coeff (n + 1 - ν) F else 0 := by
    intro n
    have h1 := congrArg (PowerSeries.coeff (n + 1)) hDF
    have h2 : D * F = F - PowerSeries.C X * (F * PowerSeries.X) +
        PowerSeries.C (C e) * (F * PowerSeries.X ^ ν) := by rw [hD]; ring
    rw [h2, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)] at h1
    split_ifs with h
    · rw [ite_eq_left h] at h1; linear_combination h1
    · rw [ite_eq_right h] at h1; linear_combination h1
  have hmon : ∀ n, (PowerSeries.coeff n F).Monic ∧ (PowerSeries.coeff n F).natDegree = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => rw [h0]; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
      | n + 1 =>
        obtain ⟨h1, h2⟩ := ih n (Nat.lt_succ_self n)
        have h3 : (X * PowerSeries.coeff n F).Monic := Polynomial.monic_X.mul h1
        have h4 : (X * PowerSeries.coeff n F).natDegree = n + 1 := by
          rw [Polynomial.monic_X.natDegree_mul h1, Polynomial.natDegree_X, h2, add_comm]
        have h5 : (if ν ≤ n + 1 then C e * PowerSeries.coeff (n + 1 - ν) F else 0).degree <
            (X * PowerSeries.coeff n F).degree := by
          refine Polynomial.degree_lt_degree ?_
          rw [h4]
          split_ifs with h
          · refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
            rw [(ih (n + 1 - ν) (by omega)).2]; omega
          · rw [Polynomial.natDegree_zero]; omega
        rw [hrec]
        refine ⟨h3.sub_of_left h5, ?_⟩
        rw [Polynomial.natDegree_eq_of_degree_eq
          (Polynomial.degree_sub_eq_left_of_degree_lt h5), h4]
  exact ⟨fun n => PowerSeries.coeff n F, hmon, h0, hrec⟩

lemma upper_bound {ν : ℕ} (hν : 2 ≤ ν) (n : ℕ) : ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧
    ∀ w ∈ hypocycloid ν, ‖p.eval w‖ ≤ (((ν : ℝ) - 1) / ν) ^ n * ((n : ℝ) + 1) ^ ν := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm' : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  set c : ℂ := m / (m + 1) with hc
  have hc0 : c ≠ 0 := div_ne_zero hm hm'
  obtain ⟨H, hH, h0, hrec⟩ := exists_polys hν (c ^ (m + 1) / m)
  refine ⟨H n, (hH n).1, (hH n).2, fun w hw => ?_⟩
  rw [← laurent_image (Nat.succ_ne_zero m)] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; exact zero_ne_one hz
  set w := laurent (m + 1) z with hw
  set P : ℂ[X] := 1 - C (w / c) * X + C (1 / (m : ℂ)) * X ^ (m + 1) with hP
  set f : PowerSeries ℂ := PowerSeries.mk fun k => (H k).eval w / c ^ k with hf
  have hP0 : P.coeff 0 = 1 := by simp [hP]
  have hPd : P.natDegree ≤ m + 1 := by
    rw [hP]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (Polynomial.natDegree_C_mul_X_pow_le _ _))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X]; omega
  have hfP : f * (P : PowerSeries ℂ) = 1 := by
    have h2 : f * (P : PowerSeries ℂ) = f - PowerSeries.C (w / c) * (f * PowerSeries.X) +
        PowerSeries.C (1 / (m : ℂ)) * (f * PowerSeries.X ^ (m + 1)) := by
      rw [hP]; push_cast; ring
    ext k
    rw [h2, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
    match k with
    | 0 =>
      rw [PowerSeries.coeff_zero_mul_X, hf, PowerSeries.coeff_mk, h0]; simp
    | k + 1 =>
      rw [PowerSeries.coeff_succ_mul_X, hf, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hrec k,
        ite_eq_right (Nat.succ_ne_zero k)]
      split_ifs with h
      · rw [PowerSeries.coeff_mk, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
        have e : c ^ (k + 1) = c ^ (k + 1 - (m + 1)) * c ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        have e2 : c ^ (k + 1) = c ^ k * c := pow_succ c k
        have h5 : c ^ (m + 1) / m * (H (k + 1 - (m + 1))).eval w / c ^ (k + 1) =
            1 / m * ((H (k + 1 - (m + 1))).eval w / c ^ (k + 1 - (m + 1))) := by
          rw [e]; field_simp
        rw [sub_div, h5, e2]
        field_simp
        ring
      · rw [sub_zero, eval_mul, eval_X, pow_succ]; field_simp; ring
  have hzero : ∀ T, P.eval T = 0 → 1 ≤ ‖T‖ := by
    intro T hT
    by_contra hlt
    rw [not_le] at hlt
    have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
    have hw' : w = (m + z⁻¹ ^ (m + 1)) / (((m : ℂ) + 1) * z⁻¹) := by
      rw [hw, ← laurent_inv (inv_ne_zero hz0), inv_inv]
    have hT' : 1 - w / c * T + 1 / m * T ^ (m + 1) = 0 := by simpa [hP] using hT
    have h1 : w / c = (m + z⁻¹ ^ (m + 1)) / (m * z⁻¹) := by rw [hw', hc]; field_simp
    rw [h1] at hT'
    have hzi0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have h2 : z⁻¹ = T := by
      refine eq_of_two_mode hm1 hzi.le hlt.le (by rw [norm_mul, hzi, one_mul]; exact hlt) ?_
      generalize z⁻¹ = u at *
      field_simp at hT'
      linear_combination hT'
    rw [← h2, hzi] at hlt
    exact lt_irrefl _ hlt
  have hb := coeff_inv_le P.natDegree P f rfl hP0 hzero hfP n
  rw [hf, PowerSeries.coeff_mk, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 hc0) n)] at hb
  have hcn : ‖c‖ = (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) := by
    have : c = (((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [hc]; push_cast; rw [add_sub_cancel_right]
    rw [this, Complex.norm_real, Real.norm_of_nonneg]
    push_cast; rw [add_sub_cancel_right]; positivity
  rw [hcn] at hb
  refine hb.trans ?_
  rw [mul_comm]
  have hpos : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) := hcn ▸ norm_nonneg c
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hpos n)
  exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hPd

/-! ### The capacity -/

lemma hypocycloid_nonempty (ν : ℕ) : (hypocycloid ν).Nonempty := Set.range_nonempty _

lemma isCompact_hypocycloid {ν : ℕ} (hν : ν ≠ 0) : IsCompact (hypocycloid ν) := by
  rw [← laurent_image hν]
  refine (isCompact_sphere 0 1).image_of_continuousOn ?_
  intro z hz
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [mem_sphere_zero_iff_norm, norm_zero] at hz; exact zero_ne_one hz
  refine ContinuousAt.continuousWithinAt ?_
  exact ((continuousAt_const.mul continuousAt_id).add
    (continuousAt_zpow₀ z _ (Or.inl hz0))).div_const _

/-- **Proposition 5.2**, the capacity: Chebyshev's constant of the `ν`-cusped hypocycloid, `ν ≥ 2`,
is the leading coefficient `(ν-1)/ν` of the exterior map. -/
theorem capacity_hypocycloid {ν : ℕ} (hν : 2 ≤ ν) :
    chebyshevConstant (hypocycloid ν) = ((ν : ℝ) - 1) / ν := by
  have h2 : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  set c : ℝ := ((ν : ℝ) - 1) / ν with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have : Nonempty (hypocycloid ν) := (hypocycloid_nonempty ν).to_subtype
  have hlow : ∀ x ∈ {x | ∃ p : ℂ[X], p.Monic ∧ 0 < p.natDegree ∧
      x = (⨆ z : hypocycloid ν, ‖p.eval (z : ℂ)‖) ^ (1 / (p.natDegree : ℝ))}, c ≤ x := by
    rintro x ⟨p, hp, hd, rfl⟩
    have hbdd : BddAbove (Set.range fun z : hypocycloid ν => ‖p.eval (z : ℂ)‖) := by
      have hν0 : ν ≠ 0 := by omega
      have h := ((isCompact_hypocycloid hν0).image (f := fun z => ‖p.eval z‖)
        (by fun_prop)).bddAbove
      rwa [Set.image_eq_range] at h
    have h1 := lower_bound hν hp fun z hz => le_ciSup hbdd ⟨z, hz⟩
    have hd' : (0 : ℝ) < p.natDegree := by exact_mod_cast hd
    have h3 := Real.rpow_le_rpow (pow_nonneg hc0.le _) h1
      (by positivity : 0 ≤ 1 / (p.natDegree : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, mul_one_div_cancel hd'.ne', Real.rpow_one]
      at h3
  have hup : ∀ n : ℕ, 0 < n →
      chebyshevConstant (hypocycloid ν) ≤ c * ((n : ℝ) + 1) ^ ((ν : ℝ) / (1 * (n + 1) + (-1))) := by
    intro n hn
    obtain ⟨p, hp, hd, hb⟩ := upper_bound hν n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (⨆ z : hypocycloid ν, ‖p.eval (z : ℂ)‖) ≤ c ^ n * ((n : ℝ) + 1) ^ ν :=
      ciSup_le fun z => hb z z.2
    have h3 := Real.rpow_le_rpow (Real.iSup_nonneg fun z => norm_nonneg _) h1
      (by positivity : 0 ≤ 1 / (n : ℝ))
    have e : (c ^ n * ((n : ℝ) + 1) ^ ν) ^ (1 / (n : ℝ)) =
        c * ((n : ℝ) + 1) ^ ((ν : ℝ) / (1 * (n + 1) + (-1))) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c,
        ← Real.rpow_mul hc0.le, mul_one_div_cancel hn'.ne', Real.rpow_one, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 2; rw [one_mul, add_neg_cancel_right]; ring
    rw [e] at h3
    refine (csInf_le ⟨c, hlow⟩ ⟨p, hp, by omega, ?_⟩).trans h3
    rw [hd]
  refine le_antisymm ?_ (le_csInf ?_ hlow)
  · have h1 : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1) ^ ((ν : ℝ) / (1 * (n + 1) + (-1)))) atTop
        (𝓝 (c * 1)) :=
      ((tendsto_rpow_div_mul_add (ν : ℝ) 1 (-1) zero_ne_one).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul c
    rw [mul_one] at h1
    exact ge_of_tendsto h1 ((eventually_gt_atTop 0).mono hup)
  · exact ⟨_, X, Polynomial.monic_X, by simp, rfl⟩

/-- **Proposition 5.2**: the capacity of the astroid is `3/4`. -/
theorem capacity_astroid : chebyshevConstant astroid = 3 / 4 := by
  rw [astroid_eq_hypocycloid, capacity_hypocycloid (by norm_num)]; norm_num

end AstroidTower
