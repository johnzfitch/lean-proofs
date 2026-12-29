/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.20, the first statement: the conjugacy class of the compact factor `𝒰(q, K)` in `F₄` is
determined by the angles, and already by the two real numbers `s = x + x̄` and `r = x x̄`.

The numbers `s` and `r` determine `x` up to complex conjugation, hence the eigenvalues `w` of the
factor `W` in `SU(3)` up to conjugation. The complex conjugation of the entries in
`J = H₃(ℂ) ⊕ M₃(ℂ)` is an automorphism of `J` that maps `(W, 1)` to `(W̄, 1)`. As functions of the
pair the two numbers are given by `r = tr 𝒰 - 3s` and
`s = 2 tr((S^{-1/2} q^{1/2}) K^{1/2})`, `S = P(q^{1/2}) K`.
-/
import AlbertPairChannels.RegularityTest

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-! ### The complex conjugation -/

lemma cj_sub (a b : M3) : cj (a - b) = cj a - cj b := by ext i j; simp [cj]
lemma cj_trace (a : M3) : (cj a).trace = conj a.trace := by
  simp [Matrix.trace, cj, Fin.sum_univ_three]

lemma cj_isHermitian {y : M3} (hy : y.IsHermitian) : (cj y).IsHermitian := by
  rw [IsHermitian, conjTranspose_cj, ← cj_conjTranspose, hy]

/-- The complex conjugation of the entries in the coordinates `H₃(ℂ) ⊕ M₃(ℂ)`. -/
noncomputable def kapL : J →ₗ[ℝ] J where
  toFun x := phi (cj (yp x)) + psi (cj (mp x))
  map_add' x y := by
    simp only [map_add, cj_add]; abel
  map_smul' r x := by
    simp only [map_smul, cj_rsmul, smul_add, RingHom.id_apply]

lemma kapL_coord {y : M3} (hy : y.IsHermitian) (m : M3) :
    kapL (phi y + psi m) = phi (cj y) + psi (cj m) := by
  change phi (cj (yp _)) + psi (cj (mp _)) = _
  rw [yp_add_psi hy, mp_add_psi]

lemma kapL_kapL (x : J) : kapL (kapL x) = x := by
  conv_lhs => rw [← phi_add_psi x]
  rw [kapL_coord (yp_herm x), kapL_coord (cj_isHermitian (yp_herm x)), cj_cj, cj_cj, phi_add_psi]

lemma kapL_sq (x : J) : kapL (x * x) = kapL x * kapL x := by
  have hy := yp_herm x
  obtain ⟨y, hy'⟩ : ∃ y, y = yp x := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = mp x := ⟨_, rfl⟩
  have hx : x = phi y + psi m := by rw [hy', hm, phi_add_psi]
  rw [← hy'] at hy
  have hs : (sqY y m).IsHermitian := by
    rw [sqY]
    have h1 : (y * y).IsHermitian := by
      have := herm_mul_conjTranspose y
      rwa [hy.eq] at this
    exact h1.add ((herm_trace_smul (herm_mul_conjTranspose m) herm_one).sub
      (herm_mul_conjTranspose m).transpose)
  have e1 : cj m * (cj m)ᴴ = cj (m * mᴴ) := by
    rw [cj_mul, conjTranspose_cj, cj_conjTranspose]
  rw [hx, sq_eq hy, kapL_coord hs, kapL_coord hy, sq_eq (cj_isHermitian hy)]
  congr 2
  · rw [sqY, sqY, e1, cj_trace, cj_add, cj_mul, cj_sub, cj_smul, cj_one, cj_transpose]; rfl
  · rw [sqM, sqM, cj_sub, cj_mul, cj_sub, cj_smul, cj_one, cj_trace, cj_transpose,
      ← cj_adjugate]
    rfl

/-- The complex conjugation as an automorphism of `J`. -/
noncomputable def kap : F4 := F4.mk kapL kapL kapL_kapL kapL_kapL fun x y => by
  have h1 := kapL_sq (x + y)
  simp only [add_mul, mul_add, map_add, kapL_sq, mul_comm y x, mul_comm (kapL y) (kapL x)] at h1
  have h2 : (2 : ℝ) • kapL (x * y) = (2 : ℝ) • (kapL x * kapL y) := by
    rw [two_smul, two_smul]
    have h3 := sub_eq_zero.2 h1
    rw [← sub_eq_zero, ← h3]; abel
  exact smul_right_injective J two_ne_zero h2

lemma kap_apply (x : J) : kap x = kapL x := rfl

lemma kap_mul_kap : kap * kap = 1 := F4.ext fun x => by
  rw [F4.mul_apply, kap_apply, kap_apply, kapL_kapL]; rfl

/-- The conjugate of a diagonal element. -/
lemma IsTor.conj' {w : Fin 3 → ℂ} (h : IsTor w) : IsTor fun k => conj (w k) := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [Complex.conj_conj, mul_comm]; exact h.1 k
  · rw [← map_mul, ← map_mul, h.2, map_one]

/-- The complex conjugation maps `(diag w, 1)` to `(diag w̄, 1)`. -/
lemma kap_act {w : Fin 3 → ℂ} (h : IsTor w) :
    kap * act (dS w h, 1) * kap⁻¹ = act (dS _ h.conj', 1) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine F4.ext fun x => ?_
  have hy := yp_herm x
  have e1 : ((1 : SU3) : M3)ᴴ = 1 := conjTranspose_one
  have e2 : cj (diagonal w) = diagonal fun k => conj (w k) := by
    ext i j
    by_cases hij : i = j
    · rw [hij]; simp [cj]
    · simp [cj, hij]
  have e3 : cj ((diagonal w : M3)ᴴ) = (diagonal fun k => conj (w k))ᴴ := by
    rw [← e2, conjTranspose_cj, cj_conjTranspose]
  rw [F4.mul_apply, F4.mul_apply]
  conv_lhs => rw [← phi_add_psi x]
  conv_rhs => rw [← phi_add_psi x]
  rw [kap_apply, kap_apply, kapL_coord hy, act_apply, act_apply, yp_add_psi hy, mp_add_psi,
    yp_add_psi (cj_isHermitian hy), mp_add_psi, kapL_coord (herm_conj _ hy), dS_val, dS_val, e1,
    mul_one, mul_one, cj_mul, cj_mul, cj_mul, e2, e3]

/-! ### The class -/

variable {q K q' K' : J} {w w' : Fin 3 → ℂ}

lemma IsTor.prod_X_sub (h : IsTor w) : ∏ k, (Polynomial.X - Polynomial.C (w k)) =
    Polynomial.X ^ 3 - Polynomial.C (sw w) * Polynomial.X ^ 2 +
      Polynomial.C (conj (sw w)) * Polynomial.X - 1 := by
  rw [Fin.prod_univ_three, h.conj_sw, sw_eq, ← Polynomial.C_1, ← h.2]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Two diagonal elements with the same trace are conjugate. -/
lemma conj_of_sw_eq (h : IsTor w) (h' : IsTor w') (e : sw w = sw w') :
    ∃ g : F4, act (dS w' h', 1) = g * act (dS w h, 1) * g⁻¹ := by
  have h1 : IsEig (dS w' h') w := by
    rw [IsEig, dS_val, charpoly_diagonal, h.prod_X_sub, h'.prod_X_sub, e]
  obtain ⟨_, V, hV⟩ := h1.exists_conj
  refine ⟨act (V, 1), ?_⟩
  rw [hV, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  exact Prod.ext rfl (by simp)

/-- Two diagonal elements with the same numbers `s` and `r` are conjugate in `F₄`. -/
lemma conj_of_sr_eq (h : IsTor w) (h' : IsTor w') (hs : sR w = sR w') (hr : rR w = rR w') :
    ∃ g : F4, act (dS w' h', 1) = g * act (dS w h, 1) * g⁻¹ := by
  have h1 : (sw w).re = (sw w').re := by
    have : 2 * (sw w).re = 2 * (sw w').re := hs
    linarith
  have h2 : (sw w).im ^ 2 = (sw w').im ^ 2 := by
    have : Complex.normSq (sw w) = Complex.normSq (sw w') := hr
    rw [Complex.normSq_apply, Complex.normSq_apply, h1] at this
    linear_combination this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact conj_of_sw_eq h h' (Complex.ext h1 h3)
  · have h4 : sw (fun k => conj (w k)) = sw w' := by
      rw [sw, ← map_sum]
      change conj (sw w) = sw w'
      refine Complex.ext (by rw [Complex.conj_re]; exact h1) ?_
      rw [Complex.conj_im, h3, neg_neg]
    obtain ⟨g, hg⟩ := conj_of_sw_eq h.conj' h' h4
    refine ⟨g * kap, ?_⟩
    rw [hg, ← kap_act h]; group

/-- The compact factor is conjugate to `(diag w, 1)`. -/
lemma PolarEig.conj_dS (h : PolarEig q K w) :
    ∃ g : F4, Uc q K = g * act (dS w h.isTor, 1) * g⁻¹ := by
  obtain ⟨g, W, h1, hw⟩ := h.conj
  obtain ⟨ht, V, hV⟩ := hw.exists_conj
  refine ⟨g⁻¹ * act (V, 1), ?_⟩
  have h2 : act (W, 1) = act (V, 1) * act (dS w ht, 1) * (act (V, 1))⁻¹ := by
    rw [hV, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    exact Prod.ext rfl (by simp)
  have h3 : Uc q K = g⁻¹ * act (W, 1) * g := by rw [← h1]; group
  rw [h3, h2]; group

/-- **Corollary 6.20**: the conjugacy class of the compact factor in `F₄` is determined by the
numbers `w_k = e^{2πi t_k}`, and already by the two real numbers `s = x + x̄` and `r = x x̄` for
`x = w₁ + w₂ + w₃`. (The converse holds up to the order and a common complex conjugation of the
`w_k`.) -/
theorem class_of_sr (h : PolarEig q K w) (h' : PolarEig q' K' w') (hs : sR w = sR w')
    (hr : rR w = rR w') : ∃ g : F4, Uc q' K' = g * Uc q K * g⁻¹ := by
  obtain ⟨g₁, h1⟩ := h.conj_dS
  obtain ⟨g₂, h2⟩ := h'.conj_dS
  obtain ⟨g₃, h3⟩ := conj_of_sr_eq h.isTor h'.isTor hs hr
  refine ⟨g₂ * g₃ * g₁⁻¹, ?_⟩
  rw [h2, h3, h1]; group

/-! ### The two numbers as functions of the pair -/

/-- The number `s = x + x̄` as a function of the pair: `2 tr((S^{-1/2} q^{1/2}) K^{1/2})`. -/
noncomputable def sPair (q K : J) : ℝ :=
  2 * tr ((invJ (sqrtJ (starJ q K)) * sqrtJ q) * sqrtJ K)

/-- The number `r = x x̄` as a function of the pair. -/
noncomputable def rPair (q K : J) : ℝ := LinearMap.trace ℝ J (F4.toEnd (Uc q K)) - 3 * sPair q K

lemma sPair_map (g : F4) (q K : J) : sPair (g q) (g K) = sPair q K := by
  rw [sPair, sPair, starJ, starJ, Ps_map, sqrtJ_map, sqrtJ_map, sqrtJ_map, invJ_map, ← F4.map_mul,
    ← F4.map_mul, F4.tr_map]

lemma IsEig.trace {W : SU3} (h : IsEig W w) : (W : M3).trace = sw w := by
  obtain ⟨ht, V, rfl⟩ := h.exists_conj
  have h1 : ((V * dS w ht * V⁻¹ : SU3) : M3) = V * diagonal w * (V : M3)ᴴ := rfl
  rw [h1, trace_mul_comm, ← mul_assoc, V.star_mul, one_mul, trace_diagonal, sw]

theorem PolarEig.sPair_eq (h : PolarEig q K w) : sR w = sPair q K := by
  obtain ⟨g, a, b, s, W, ha, hb, hs, h, hq, hK, hw⟩ := h
  have h2 := (polar_factor ha hb hs W.2.1 h).1
  have hS : starJ (phi (a * a)) (phi (b * b)) = phi (s * s) := by
    rw [starJ, Ps, sqrtJ_phi ha, P_phi ha.1 (posDef_sq hb).1, h2]
  have hd : s.det ≠ 0 := hs.det_pos.ne'
  have hi : invJ (phi s) = phi (s⁻¹) := by
    rw [invJ, sharp_phi hs.1, ← map_smul, Matrix.inv_def, Ring.inverse_eq_inv', ← nrm_phi hs.1]
    congr 1
    ext i j
    simp
  rw [← sPair_map g, hq, hK, sPair, hS, sqrtJ_phi hs, sqrtJ_phi ha, sqrtJ_phi hb, hi,
    phi_mul hs.inv.1 ha.1]
  have h3 : ((1 / 2 : ℝ) • (s⁻¹ * a + a * s⁻¹)).IsHermitian := by
    refine herm_rsmul _ ?_
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, ha.1, hs.inv.1,
      add_comm]
  have h4 : ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (s⁻¹ * a + a * s⁻¹) * b +
      b * ((1 / 2 : ℝ) • (s⁻¹ * a + a * s⁻¹)))).IsHermitian := by
    refine herm_rsmul _ ?_
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, h3, hb.1, add_comm]
  have h5 : s⁻¹ * a * b = W := by
    rw [mul_assoc, h, ← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), one_mul]
  have h6 : (a * s⁻¹ * b).trace = conj (s⁻¹ * a * b).trace := by
    have : (a * s⁻¹ * b).trace = ((s⁻¹ * a * b)ᴴ).trace := by
      rw [conjTranspose_mul, conjTranspose_mul, ha.1, hb.1, hs.inv.1, trace_mul_comm b]
    rw [this, trace_conjTranspose]; rfl
  have h7 : ((sR w : ℝ) : ℂ) = ((2 * tr (phi ((1 / 2 : ℝ) • ((1 / 2 : ℝ) •
      (s⁻¹ * a + a * s⁻¹) * b + b * ((1 / 2 : ℝ) • (s⁻¹ * a + a * s⁻¹))))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, tr_phi h4, sR_eq, ← hw.trace, ← h5, ← h6, trace_smul, trace_add,
      trace_mul_comm b, smul_mul_assoc, trace_smul, add_mul, trace_add, Complex.real_smul,
      Complex.real_smul]
    push_cast; ring
  rw [phi_mul h3 hb.1]
  exact_mod_cast h7

theorem PolarEig.rPair_eq (h : PolarEig q K w) : rR w = rPair q K := by
  rw [rPair, ← h.sPair_eq, (trace_Uc h).1]; ring

end AlbertPairChannels
