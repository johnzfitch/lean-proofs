/-
"The Substrate" (paper 06 of the shadow series), Section 3.4: the two spectral densities.

* Equations (9) and (10): for `c(s, k) = π 2^{2-2s} Γ(2s-1) / (Γ(s+k/2) Γ(s-k/2))` and `ξ ≠ 0`,
  `1 / |c(½+iξ, k)|² = π⁻¹ ξ sinh 2πξ / (cosh 2πξ + cos πk)`. For `k = 0` this is
  `π⁻¹ ξ tanh πξ` and for `k = 3/2` it is `π⁻¹ ξ tanh 2πξ`, and both increase for `ξ ≥ 0`.
* Equation (11): for `k > 0` the symbol `|Γ(k/2+iξ)|² / Γ(k)` of the kernel is strictly decreasing
  in `|ξ|`. For `k = -1/2` it is not.
* On every bounded interval the eigenvalues of the kernel operator are strictly ordered. They change
  with the interval.

That (10) is the Plancherel density of the Laplacian on the half-plane is quoted in the paper and is
not proved here.
-/
import EichlerKernel.Compare
import EichlerKernel.Spaces
import EichlerKernel.Symbol
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace Substrate

open Complex ComplexConjugate

/-- **Equation (9)**, the function `c(s, k)`. -/
noncomputable def cFun (s : ℂ) (k : ℝ) : ℂ :=
  Real.pi * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) / (Gamma (s + k / 2) * Gamma (s - k / 2))

/-- `|Γ(2iξ)|² = π / (2ξ sinh 2πξ)` for `ξ ≠ 0`. -/
lemma normSq_Gamma_two {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖Gamma (2 * ξ * I)‖ ^ 2 = Real.pi / (2 * ξ * Real.sinh (2 * Real.pi * ξ)) := by
  have hs : (Real.sinh (2 * Real.pi * ξ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero, Real.sinh_eq_zero]
    exact mul_ne_zero (by positivity) hξ
  have hz : (2 * ξ * I : ℂ) ≠ 0 := by simpa using hξ
  have hx : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have h1 : conj (Gamma (2 * ξ * I)) = Gamma (-(2 * ξ * I)) := by
    rw [← Gamma_conj]; congr 1
    simp only [map_mul, conj_ofReal, conj_I, mul_neg, map_ofNat]
  have h2 := Gamma_mul_Gamma_one_sub (2 * ξ * I)
  have h3 : Gamma (1 - 2 * ξ * I) = -(2 * ξ * I) * Gamma (-(2 * ξ * I)) := by
    rw [← Gamma_add_one _ (neg_ne_zero.2 hz)]; congr 1; ring
  have h4 : sin (Real.pi * (2 * ξ * I)) = Real.sinh (2 * Real.pi * ξ) * I := by
    rw [show (Real.pi * (2 * ξ * I) : ℂ) = ((2 * Real.pi * ξ : ℝ) : ℂ) * I by push_cast; ring,
      sin_mul_I, ofReal_sinh]
  rw [h3, h4] at h2
  have h5 : ((‖Gamma (2 * ξ * I)‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi / (2 * ξ * Real.sinh (2 * Real.pi * ξ)) : ℝ) : ℂ) := by
    rw [ofReal_pow, ← mul_conj', h1]
    push_cast at hs ⊢
    rw [ofReal_sinh] at h2
    push_cast at h2
    rw [eq_div_iff (mul_ne_zero hs I_ne_zero)] at h2
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hx) hs)]
    linear_combination h2 + (Gamma (2 * ξ * I) * Gamma (-(2 * ξ * I)) * 2 * ξ *
      sinh (2 * Real.pi * ξ)) * I_sq
  exact_mod_cast h5

/-- `|Γ(½ + k/2 + iξ) Γ(½ - k/2 + iξ)|² = 2π² / (cosh 2πξ + cos πk)`. -/
lemma normSq_Gamma_half (ξ k : ℝ) :
    ‖Gamma (1 / 2 + ξ * I + k / 2) * Gamma (1 / 2 + ξ * I - k / 2)‖ ^ 2 =
      2 * Real.pi ^ 2 / (Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k)) := by
  have c1 : conj (Gamma (1 / 2 + ξ * I + k / 2)) = Gamma (1 - (1 / 2 + ξ * I - k / 2)) := by
    rw [← Gamma_conj]; congr 1
    simp only [map_add, map_mul, conj_ofReal, conj_I, map_div₀, map_ofNat, map_one]
    ring
  have c2 : conj (Gamma (1 / 2 + ξ * I - k / 2)) = Gamma (1 - (1 / 2 + ξ * I + k / 2)) := by
    rw [← Gamma_conj]; congr 1
    simp only [map_add, map_sub, map_mul, conj_ofReal, conj_I, map_div₀, map_ofNat, map_one]
    ring
  have h1 := Gamma_mul_Gamma_one_sub (1 / 2 + ξ * I + k / 2)
  have h2 := Gamma_mul_Gamma_one_sub (1 / 2 + ξ * I - k / 2)
  have h3 : sin (Real.pi * (1 / 2 + ξ * I + k / 2)) * sin (Real.pi * (1 / 2 + ξ * I - k / 2)) =
      (cosh (2 * Real.pi * ξ) + cos (Real.pi * k)) / 2 := by
    have e1 : (Real.pi * (1 / 2 + ξ * I + k / 2) : ℂ) =
        (Real.pi * ξ * I + Real.pi * k / 2) + Real.pi / 2 := by ring
    have e2 : (Real.pi * (1 / 2 + ξ * I - k / 2) : ℂ) =
        (Real.pi * ξ * I - Real.pi * k / 2) + Real.pi / 2 := by ring
    have e3 : cosh (2 * Real.pi * ξ) = cos (2 * (Real.pi * ξ * I)) := by
      rw [show (2 * (Real.pi * ξ * I) : ℂ) = (2 * Real.pi * ξ) * I by ring, cos_mul_I]
    have e4 : cos (Real.pi * k) = cos (2 * (Real.pi * k / 2 : ℂ)) := by congr 1; ring
    rw [e1, e2, sin_add_pi_div_two, sin_add_pi_div_two, e3, e4, cos_two_mul, cos_two_mul,
      cos_add, cos_sub]
    linear_combination (-1 : ℂ) * sin (Real.pi * k / 2) ^ 2 * sin_sq_add_cos_sq (Real.pi * ξ * I)
      + (cos (Real.pi * ξ * I) ^ 2 - 1) * sin_sq_add_cos_sq (Real.pi * k / 2 : ℂ)
  have h5 : ((‖Gamma (1 / 2 + ξ * I + k / 2) * Gamma (1 / 2 + ξ * I - k / 2)‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi ^ 2 / (Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k)) : ℝ) : ℂ) := by
    rw [ofReal_pow, ← mul_conj', map_mul, c1, c2]
    calc _ = (Real.pi / sin (Real.pi * (1 / 2 + ξ * I + k / 2))) *
          (Real.pi / sin (Real.pi * (1 / 2 + ξ * I - k / 2))) := by rw [← h1, ← h2]; ring
      _ = _ := by
        rw [div_mul_div_comm, h3]
        push_cast
        rw [div_div_eq_mul_div]
        ring
  exact_mod_cast h5

/-- **Equation (10).** For `ξ ≠ 0` and every real `k`,
`1 / |c(½+iξ, k)|² = π⁻¹ ξ sinh 2πξ / (cosh 2πξ + cos πk)`. (At `ξ = 0` the factor
`Γ(2s-1)` has a pole.) -/
theorem planch {ξ : ℝ} (hξ : ξ ≠ 0) (k : ℝ) : 1 / ‖cFun (1 / 2 + ξ * I) k‖ ^ 2 =
    1 / Real.pi * (ξ * Real.sinh (2 * Real.pi * ξ) /
      (Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k))) := by
  have h1 : ‖(2 : ℂ) ^ (2 - 2 * (1 / 2 + ξ * I) : ℂ)‖ = 2 := by
    have h := norm_cpow_eq_rpow_re_of_pos (x := 2) two_pos (2 - 2 * (1 / 2 + ξ * I))
    push_cast at h
    rw [h]
    norm_num
  have h2 : (2 * (1 / 2 + ξ * I) - 1 : ℂ) = 2 * ξ * I := by ring
  rw [cFun, h2, norm_div, div_pow, normSq_Gamma_half, norm_mul, norm_mul, mul_pow, mul_pow, h1,
    normSq_Gamma_two hξ, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h3 : Real.sinh (2 * Real.pi * ξ) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero (by positivity) hξ
  have h4 : 0 < Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k) := by
    have h5 := Real.one_lt_cosh.2 (mul_ne_zero (by positivity : 2 * Real.pi ≠ 0) hξ)
    linarith [Real.neg_one_le_cos (Real.pi * k)]
  field_simp

lemma tanh_strictMono : StrictMono Real.tanh := fun a b h => by
  have ha := Real.cosh_pos a
  have hb := Real.cosh_pos b
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_lt_div_iff₀ ha hb]
  have h1 : 0 < Real.sinh (b - a) := Real.sinh_pos_iff.2 (sub_pos.2 h)
  rw [Real.sinh_sub] at h1
  linarith

/-- `π⁻¹ ξ tanh(aξ)` is strictly increasing for `ξ ≥ 0`, if `a > 0`. -/
lemma strictMonoOn_tanh {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun ξ => 1 / Real.pi * (ξ * Real.tanh (a * ξ))) (Set.Ici 0) := by
  intro x hx y hy h
  have h1 : Real.tanh (a * x) < Real.tanh (a * y) := tanh_strictMono (mul_lt_mul_of_pos_left h ha)
  have h2 : 0 ≤ Real.tanh (a * x) := by
    rw [← Real.tanh_zero]; exact tanh_strictMono.monotone (mul_nonneg ha.le hx)
  exact mul_lt_mul_of_pos_left (mul_lt_mul'' h h1 hx h2) (by positivity)

/-- **Section 3.4, `k = 0`.** The density (10) is `π⁻¹ ξ tanh πξ`, and it increases with `ξ`. -/
theorem planch_zero : (∀ ξ : ℝ, ξ ≠ 0 →
    1 / ‖cFun (1 / 2 + ξ * I) 0‖ ^ 2 = 1 / Real.pi * (ξ * Real.tanh (Real.pi * ξ))) ∧
      StrictMonoOn (fun ξ => 1 / Real.pi * (ξ * Real.tanh (Real.pi * ξ))) (Set.Ici 0) := by
  refine ⟨fun ξ hξ => ?_, strictMonoOn_tanh Real.pi_pos⟩
  have h := (Real.cosh_pos (Real.pi * ξ)).ne'
  have h1 : Real.cosh (2 * (Real.pi * ξ)) + 1 = 2 * Real.cosh (Real.pi * ξ) ^ 2 := by
    rw [Real.cosh_two_mul, Real.sinh_sq]; ring
  rw [planch hξ, mul_zero, Real.cos_zero, Real.tanh_eq_sinh_div_cosh, mul_assoc 2, h1,
    Real.sinh_two_mul]
  field_simp

/-- **Section 3.4, `k = 3/2`.** The density (10) is `π⁻¹ ξ tanh 2πξ`, and it increases with
`ξ`. -/
theorem planch_three_halves : (∀ ξ : ℝ, ξ ≠ 0 →
    1 / ‖cFun (1 / 2 + ξ * I) (3 / 2)‖ ^ 2 =
      1 / Real.pi * (ξ * Real.tanh (2 * Real.pi * ξ))) ∧
      StrictMonoOn (fun ξ => 1 / Real.pi * (ξ * Real.tanh (2 * Real.pi * ξ))) (Set.Ici 0) := by
  refine ⟨fun ξ hξ => ?_, strictMonoOn_tanh Real.two_pi_pos⟩
  have h : Real.cos (Real.pi * (3 / 2)) = 0 := by
    rw [show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  rw [planch hξ, h, add_zero, Real.tanh_eq_sinh_div_cosh, mul_div_assoc]

/-! ### Equation (11) -/

/-- **Equation (11)**, the symbol `σ̂(ξ) = |Γ(k/2+iξ)|² / Γ(k)`. -/
noncomputable def symbol (k ξ : ℝ) : ℝ := ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k

/-- **Section 3.4.** For `k > 0` the symbol is positive and strictly decreasing in `|ξ|`. It is the
Fourier transform of the kernel `(2 cosh(u/2))^{-k}`, which is the reconstruction kernel in the
variable `t = log y`. -/
theorem symbol_decreasing {k : ℝ} (hk : 0 < k) :
    (∀ ξ, 0 < symbol k ξ) ∧ (∀ ξ η : ℝ, |ξ| < |η| → symbol k η < symbol k ξ) ∧
      ∀ ξ : ℝ, ∫ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) * exp (-(ξ * u) * I) =
        symbol k ξ :=
  ⟨EichlerKernel.symb_pos hk, fun _ _ h => EichlerKernel.symb_lt_symb hk h,
    EichlerKernel.integral_ptFun_exp hk⟩

/-- The condition `k > 0` in `symbol_decreasing` cannot be dropped.
For `k = -1/2` the symbol (11) is negative and strictly increasing in `|ξ|`, because `Γ(k) < 0`. -/
theorem symbol_neg_weight : (∀ ξ, symbol (-(1 / 2)) ξ < 0) ∧
    ∀ ξ η : ℝ, |ξ| < |η| → symbol (-(1 / 2)) ξ < symbol (-(1 / 2)) η := by
  have g1 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have g2 : Real.Gamma (3 / 2) = -(1 / 4) * Real.Gamma (-(1 / 2)) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    norm_num
    ring
  -- the symbol for `-1/2` in terms of the symbol for `3/2`
  have h : ∀ ξ : ℝ, symbol (-(1 / 2)) ξ = -(1 / 4 * (symbol (3 / 2) ξ / (1 / 16 + ξ ^ 2))) :=
      fun ξ => by
    set z : ℂ := ((-(1 / 2) : ℝ) : ℂ) / 2 + ξ * I with hz
    have hre : z.re = -(1 / 4) := by simp [hz]; norm_num
    have him : z.im = ξ := by simp [hz]
    have hz0 : z ≠ 0 := fun e => by rw [e] at hre; norm_num at hre
    have hn : ‖z‖ ^ 2 = 1 / 16 + ξ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply, hre, him]; ring
    have h1 : (((3 / 2 : ℝ) : ℂ) / 2 + ξ * I) = z + 1 := by rw [hz]; push_cast; ring
    have h2 : (1 / 16 + ξ ^ 2 : ℝ) ≠ 0 := by positivity
    have h3 : Real.Gamma (-(1 / 2)) ≠ 0 := fun e => by rw [e] at g2; simp [g2] at g1
    rw [symbol, symbol, ← hz, h1, Gamma_add_one z hz0, norm_mul, mul_pow, hn, g2]
    field_simp
  obtain ⟨h1, h2, -⟩ := symbol_decreasing (k := 3 / 2) (by norm_num)
  refine ⟨fun ξ => ?_, fun ξ η hξ => ?_⟩
  · have h3 := h1 ξ
    rw [h, neg_lt_zero]
    positivity
  · rw [h, h, neg_lt_neg_iff]
    have h3 := h2 ξ η hξ
    have h4 := (h1 ξ).le
    have h5 : ξ ^ 2 < η ^ 2 := sq_lt_sq.2 hξ
    gcongr

/-- **Section 3.4.** The eigenvalues of the kernel operator are strictly ordered at every scope:
on `L²([a, b], y^{k-2} dy)` the operator with kernel `(y + y')^{-k}` has a list of eigenvalues, and
in every such list, ordered by size and with multiplicity, `σ_0 > σ_1 > ⋯ > 0`. -/
theorem kernel_eigenvalues {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a < b) :
    (∃ σ ψ, EichlerKernel.EigenSeq (EichlerKernel.opK k a b) σ ψ) ∧
      ∀ σ ψ, EichlerKernel.EigenSeq (EichlerKernel.opK k a b) σ ψ →
        StrictAnti σ ∧ ∀ n, 0 < σ n := by
  refine ⟨⟨_, EichlerKernel.exists_eigenSeq_opK hk ha hab⟩, fun σ ψ h => ?_⟩
  obtain ⟨-, h1, h2, -⟩ := EichlerKernel.opK_hierarchy hk ha hab h
  exact ⟨h1, h2⟩

/-- **Sections 3.4 and 5.3.** The eigenvalues of the kernel operator change with the scope: on a
larger interval every `σ_n` is strictly larger. -/
theorem kernel_eigenvalues_lt {k a b a' b' : ℝ} (hk : 0 < k) (ha' : 0 < a') (hab : a < b)
    (h : Set.Icc a b ⊂ Set.Icc a' b') {σ σ' : ℕ → ℝ} {ψ ψ'}
    (hσ : EichlerKernel.EigenSeq (EichlerKernel.opK k a b) σ ψ)
    (hσ' : EichlerKernel.EigenSeq (EichlerKernel.opK k a' b') σ' ψ') (n : ℕ) : σ n < σ' n := by
  obtain ⟨h1, h2⟩ := (Set.Icc_subset_Icc_iff hab.le).1 h.1
  have ha : 0 < a := ha'.trans_le h1
  have hb : 0 < b := ha.trans hab
  rw [(EichlerKernel.opK_hierarchy hk ha hab hσ).1,
    (EichlerKernel.opK_hierarchy hk ha' (h1.trans_lt (hab.trans_le h2)) hσ').1]
  have h3 : Real.log a' ≤ Real.log a := Real.log_le_log ha' h1
  have h4 : Real.log b ≤ Real.log b' := Real.log_le_log hb h2
  refine EichlerKernel.sigma_lt_of_subset hk (Real.log_lt_log ha hab) h3 h4 ?_ 1 n
  refine lt_of_le_of_ne (by linarith) fun h5 => h.2 ?_
  have h6 : a' = a := Real.log_injOn_pos ha' ha (by linarith)
  have h7 : b' = b := Real.log_injOn_pos (hb.trans_le h2) hb (by linarith)
  rw [h6, h7]

/-- **Section 3.4.** The operator with the translation invariant kernel `(2 cosh((t-s)/2))^{-k}` on
`L²([a, b], dt)`, `t = log y`, whose symbol is `σ̂`. Its eigenvalues are strictly ordered, depend
only on the length of the interval, and increase strictly with the length. -/
theorem kernel_eigenvalues_length {k a b : ℝ} (hk : 0 < k) (hab : a < b) :
    (∃ σ ψ, EichlerKernel.EigenSeq (EichlerKernel.Top k 0 a b) σ ψ) ∧
      ∀ σ ψ, EichlerKernel.EigenSeq (EichlerKernel.Top k 0 a b) σ ψ →
        StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
        ∀ a' b' σ' ψ', EichlerKernel.EigenSeq (EichlerKernel.Top k 0 a' b') σ' ψ' →
          (b - a = b' - a' → σ = σ') ∧ (b - a < b' - a' → ∀ n, σ n < σ' n) := by
  refine ⟨EichlerKernel.exists_eigenSeq_Top hk hab 0, fun σ ψ h => ?_⟩
  obtain rfl := EichlerKernel.sigma_unique hk hab h
  refine ⟨EichlerKernel.sigma_strictAnti hk hab 0, h.pos, fun a' b' σ' ψ' h' => ⟨fun e => ?_,
    fun hl => ?_⟩⟩ <;> obtain rfl := EichlerKernel.sigma_unique hk (by linarith) h'
  · funext n
    rw [EichlerKernel.sigma_zero_eq hk hab, e,
      ← EichlerKernel.sigma_zero_eq hk (by linarith)]
  · exact EichlerKernel.sigma_lt_of_length hk hab hl

end Substrate
