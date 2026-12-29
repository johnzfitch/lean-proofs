/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.15: every pair of elements of `J` lies in a copy of `H₃(ℂ)`, and the compact factor of a
pair in the copy.

A pair is moved into the standard copy in three steps: the first element is made diagonal, two of
the three entries of the second are made real, and an automorphism of the octonions, the
conjugation by a cube root of unity, moves the third entry into `ℂ`. This works for every pair, not
only for generic ones. The copy is the set of the fixed points of the second factor of
`SU(3) × SU(3)`; so square roots stay in it, and the compact factor is the element `(W, 1)` of
`SU(3) × SU(3)`, where `W` is the unitary factor of `q^{1/2} K^{1/2}`.
-/
import AlbertPairChannels.ComplexCopy
import AlbertPairChannels.Polar
import AlbertPairChannels.Separation

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-! ### An octonion is moved into `ℂ` -/

lemma sq_left (a x : Oct) : a * (a * x) = (a * a) * x := by
  ext1 <;> ext <;> simp <;> ring

lemma sq_of_re {n : Oct} (h1 : Oct.normSq n = 1) (h2 : n.re = -(1 / 2)) : n * n = star n := by
  rw [Oct.normSq, Quaternion.normSq_def', Quaternion.normSq_def'] at h1
  rw [Oct.re_def] at h2
  ext1 <;> ext <;> simp
  · linear_combination (-1 : ℝ) * h1 + (2 * n.fst.re - 2) * h2
  · linear_combination (2 * n.fst.imI) * h2
  · linear_combination (2 * n.fst.imJ) * h2
  · linear_combination (2 * n.fst.imK) * h2
  · linear_combination (2 * n.snd.re) * h2
  · linear_combination (2 * n.snd.imI) * h2
  · linear_combination (2 * n.snd.imJ) * h2
  · linear_combination (2 * n.snd.imK) * h2

/-- The imaginary unit `i` of `ℂ`. -/
def oi : Oct := Oct.mk ⟨0, 1, 0, 0⟩ 0

lemma normSq_smul' (r : ℝ) (x : Oct) : Oct.normSq (r • x) = r ^ 2 * Oct.normSq x := by
  simp only [Oct.normSq, Oct.fst_smul, Oct.snd_smul, Quaternion.normSq_smul]; ring

/-- For an imaginary unit `x` with `⟨x, i⟩ ≥ 0` there is a cube root of unity `n` with
`n x n̄ = i`. -/
lemma exists_cube_root {x : Oct} (h0 : x.re = 0) (h1 : Oct.normSq x = 1) (h2 : 0 ≤ x.fst.imI) :
    ∃ n : Oct, Oct.normSq n = 1 ∧ n.re = -(1 / 2) ∧ n * x = oi * n := by
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 + 2 * x.fst.imI) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 + 2 * x.fst.imI := by rw [hs]; exact Real.sq_sqrt (by linarith)
  rw [Oct.normSq, Quaternion.normSq_def', Quaternion.normSq_def'] at h1
  rw [Oct.re_def] at h0
  have hpos : (1 + s ^ 2) ≠ 0 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = (ofR s - x) * (ofR s - oi) := ⟨_, rfl⟩
  have m0 : m.re = 1 / 2 * (1 + s ^ 2) := by
    rw [hm]; simp [oi]; linear_combination (1 / 2) * hs2 - s * h0
  have m1 : Oct.normSq m = (1 + s ^ 2) ^ 2 := by
    rw [hm, Oct.normSq_mul]
    have e1 : Oct.normSq (ofR s - x) = 1 + s ^ 2 := by
      simp [Oct.normSq, Quaternion.normSq_def']; linear_combination h1 - (2 * s) * h0
    have e2 : Oct.normSq (ofR s - oi) = 1 + s ^ 2 := by
      simp [Oct.normSq, Quaternion.normSq_def', oi]; ring
    rw [e1, e2]; ring
  have m2 : m * x = oi * m := by
    rw [hm]
    rw [h0] at h1
    ext1 <;> ext <;> simp [oi, h0]
    · linear_combination s * h1
    · linear_combination h1 + (x.fst.imI - 1) * hs2
    · linear_combination x.fst.imJ * hs2
    · linear_combination x.fst.imK * hs2
    · linear_combination x.snd.re * hs2
    · linear_combination x.snd.imI * hs2
    · linear_combination x.snd.imJ * hs2
    · linear_combination x.snd.imK * hs2
  refine ⟨(-(1 + s ^ 2)⁻¹) • m, ?_, ?_, ?_⟩
  · rw [normSq_smul', m1]; field_simp
  · rw [re_smul', m0]; field_simp
  · rw [smul_mul_oct, mul_smul_oct, m2]

lemma ocv_ofR (r : ℝ) : ocv (ofR r) = 0 := by
  funext i; fin_cases i <;> apply Complex.ext <;> simp [ocv]

lemma ocv_oi : ocv oi = 0 := by
  funext i; fin_cases i <;> apply Complex.ext <;> simp [ocv, oi]

/-- An automorphism that acts on each entry, fixes `1` at the first two entries and moves a given
octonion at the third entry into `ℂ`. -/
lemma exists_complex (c : Oct) : ∃ (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsFr f A ∧
    A 0 1 = 1 ∧ A 1 1 = 1 ∧ ocv (A 2 c) = 0 := by
  -- `c` is a combination of `1` and an imaginary unit
  obtain ⟨r, s, x, hx0, hx1, hx2, hc⟩ : ∃ (r s : ℝ) (x : Oct), x.re = 0 ∧ Oct.normSq x = 1 ∧
      0 ≤ x.fst.imI ∧ c = ofR r + s • x := by
    obtain ⟨y, hy⟩ : ∃ y, y = c - ofR c.re := ⟨_, rfl⟩
    have hy0 : y.re = 0 := by rw [hy]; simp
    have hc : c = ofR c.re + y := by rw [hy]; abel
    by_cases h : y = 0
    · refine ⟨c.re, 0, oi, rfl, by simp [Oct.normSq, Quaternion.normSq_def', oi], by simp [oi], ?_⟩
      rw [zero_smul, add_zero]; rw [h, add_zero] at hc; exact hc
    · have h1 : 0 < Oct.normSq y := lt_of_le_of_ne (normSq_nonneg' y)
        fun h2 => h (normSq_eq_zero' h2.symm)
      obtain ⟨t, ht⟩ : ∃ t, t = √(Oct.normSq y) := ⟨_, rfl⟩
      have ht0 : t ≠ 0 := by rw [ht]; exact (Real.sqrt_pos.2 h1).ne'
      have ht2 : t ^ 2 = Oct.normSq y := by rw [ht]; exact Real.sq_sqrt h1.le
      rcases le_total 0 (t⁻¹ * y.fst.imI) with h3 | h3
      · refine ⟨c.re, t, t⁻¹ • y, by rw [re_smul', hy0, mul_zero], ?_, h3, ?_⟩
        · rw [normSq_smul', ← ht2]; field_simp
        · rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]; exact hc
      · refine ⟨c.re, -t, (-t⁻¹) • y, by rw [re_smul', hy0, mul_zero], ?_, ?_, ?_⟩
        · rw [normSq_smul', ← ht2]; field_simp
        · change 0 ≤ -t⁻¹ * y.fst.imI
          linarith
        · rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ ht0, one_smul]; exact hc
  obtain ⟨n, hn, hn0, hn1⟩ := exists_cube_root hx0 hx1 hx2
  have hs : Oct.normSq (star n) = 1 := by rw [normSq_star, hn]
  have hns : n * star n = 1 := by rw [mul_star_self', hn, ofR_one]
  have hsn : star n * n = 1 := by rw [star_mul_self', hn, ofR_one]
  have hsq := sq_of_re hn hn0
  have hsq' : star n * star n = n := by rw [← star_mul, hsq, star_star]
  obtain ⟨f, A, hf, h1, h2, h3⟩ := exists_mult n hn 2
  obtain ⟨g, B, hg, g1, g2, g3⟩ := exists_mult (star n) hs 1
  have e0 : (2 : Fin 3) + 1 = 0 := rfl
  have e1 : (2 : Fin 3) + 2 = 1 := rfl
  have e2 : (1 : Fin 3) + 1 = 2 := rfl
  have e3 : (1 : Fin 3) + 2 = 0 := rfl
  rw [e0] at h2; rw [e1] at h3; rw [e2] at g2; rw [e3] at g3
  refine ⟨f * g, fun k => A k * B k, ⟨fun x k => ?_, fun x k => ?_⟩, ?_, ?_, ?_⟩
  · rw [F4.mul_apply, hf.diag, hg.diag]
  · rw [F4.mul_apply, hf.entry, hg.entry]; rfl
  · rw [LinearEquiv.mul_apply, g3, one_mul_oct, h2, hns]
  · rw [LinearEquiv.mul_apply, g1, star_star, mul_one_oct, h3, hsq, hsn]
  · have key : ∀ z, A 2 (B 2 z) = (n * z) * star n := fun z => by
      rw [g2, h1, sq_left, hsq']
    rw [LinearEquiv.mul_apply, key, hc, mul_add, add_mul, mul_ofR, mul_smul_oct, smul_mul_oct,
      smul_mul_oct, hns, hn1, mul_star_cancel, hn, one_smul, ocv_add, ocv_smul, ocv_smul,
      ← ofR_one, ocv_ofR, ocv_oi, smul_zero, smul_zero, add_zero]

/-! ### Every pair lies in a copy of `H₃(ℂ)` -/

/-- An element lies in the standard copy of `H₃(ℂ)` if its part in `M₃(ℂ)` is zero. -/
lemma eq_phi {x : J} (h : mp x = 0) : x = phi (yp x) := by
  conv_lhs => rw [← phi_add_psi x]
  rw [h, map_zero, add_zero]

lemma mp_diag (d : Fin 3 → ℝ) : mp (diag d) = 0 := by
  funext k; rw [mp_apply, en_diag]
  have := ocv_ofR 0
  rwa [ofR_zero] at this

/-- Every pair of elements of `J` can be moved into the standard copy of `H₃(ℂ)`, the first element
to a diagonal matrix. -/
theorem exists_pair_copy (x y : J) : ∃ g : F4, (∃ d, g x = diag d) ∧ mp (g x) = 0 ∧
    mp (g y) = 0 := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  obtain ⟨f', A, hf', ⟨r, hr⟩, s, hs⟩ := exists_real_pair (g y) 2
  obtain ⟨f, hf⟩ : ∃ f, f = F4.ofAut f' := ⟨_, rfl⟩
  have hfr : IsFr f A := by
    rw [hf]; exact ⟨fun x k => congrFun (hf'.diag x) k, hf'.entry⟩
  have hr' : (f (g y)).en 0 = ofR r := by rw [hf]; exact hr
  have hs' : (f (g y)).en 1 = ofR s := by rw [hf]; exact hs
  obtain ⟨h, B, hh, h0, h1, h2⟩ := exists_complex ((f (g y)).en 2)
  have fixd : ∀ {k : F4} {C : Fin 3 → (Oct ≃ₗ[ℝ] Oct)}, IsFr k C → k (diag d) = diag d := by
    intro k C hk
    refine J.ext (fun i => hk.diag _ i) fun i => ?_
    rw [hk.entry, en_diag, map_zero]
  have hx : (h * f * g) x = diag d := by
    rw [F4.mul_apply, F4.mul_apply, hd, fixd hfr, fixd hh]
  refine ⟨h * f * g, ⟨d, hx⟩, by rw [hx, mp_diag], funext fun k => ?_⟩
  rw [mp_apply, F4.mul_apply, F4.mul_apply, hh.entry]
  have e1 : ∀ r : ℝ, ofR r = r • (1 : Oct) := fun r => by rw [← ofR_one, ofR_smul, mul_one]
  fin_cases k
  · change ocv (B 0 ((f (g y)).en 0)) = 0
    rw [hr', e1, map_smul, h0, ← e1, ocv_ofR]
  · change ocv (B 1 ((f (g y)).en 1)) = 0
    rw [hs', e1, map_smul, h1, ← e1, ocv_ofR]
  · exact h2

/-! ### The copy is the set of the fixed points of the second factor -/

/-- The diagonal matrix with two entries `-1`, as an element of `SU(3)`. -/
noncomputable def sg3 (j : Fin 3) : SU3 := ⟨diagonal fun k => if k = j then 1 else -1, by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · rw [det_diagonal, Fin.prod_univ_three]
    fin_cases j <;> simp⟩

/-- The standard copy of `H₃(ℂ)` is the set of the fixed points of the second factor of
`SU(3) × SU(3)`. -/
theorem mp_eq_zero_iff {x : J} : mp x = 0 ↔ ∀ h : SU3, act (1, h) x = x := by
  constructor
  · intro hx h
    conv_lhs => rw [eq_phi hx]
    rw [act_phi _ _ (yp_herm x)]
    change phi (1 * yp x * (1 : M3)ᴴ) = x
    rw [one_mul, conjTranspose_one, mul_one, ← eq_phi hx]
  · intro h
    have h1 : ∀ j, mp x * ((sg3 j : SU3) : M3)ᴴ = mp x := fun j => by
      have h2 := congrArg mp (h (sg3 j))
      rw [act_apply, mp_add_psi] at h2
      change cj 1 * mp x * _ = _ at h2
      rwa [cj_one, one_mul] at h2
    ext i k
    have h3 := congrFun (congrFun (h1 (k + 1)) i) k
    have h4 : ((sg3 (k + 1) : SU3) : M3)ᴴ = diagonal fun l => if l = k + 1 then 1 else -1 := by
      change (diagonal _)ᴴ = _
      rw [diagonal_conjTranspose]
      congr 1; funext l
      simp only [Pi.star_apply]
      split_ifs <;> simp
    rw [h4, mul_diagonal, ite_eq_right ((by decide : ∀ k : Fin 3, k ≠ k + 1) k), mul_neg_one] at h3
    exact self_eq_neg.1 h3.symm

lemma mp_sqrtJ {x : J} (hx : mp x = 0) : mp (sqrtJ x) = 0 :=
  mp_eq_zero_iff.2 fun h => by rw [← sqrtJ_map, mp_eq_zero_iff.1 hx h]

/-! ### Positive definite matrices -/

lemma normSq_oc (z : ℂ) : (Oct.normSq (oc z 0) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_apply]
  simp [Oct.normSq, Quaternion.normSq_def', oc]; ring

/-- The norm of an element of `H₃(ℂ)` is the determinant. -/
theorem nrm_phi {y : M3} (hy : y.IsHermitian) : (nrm (phi y) : ℂ) = y.det := by
  obtain ⟨a, b, c, u, v, w, rfl⟩ := herm_eq hy
  rw [nrm, det_fin_three]
  have h : ∀ z : Oct, ((z.re : ℝ) : ℂ) = (ocz z + conj (ocz z)) / 2 := fun z => by
    apply Complex.ext <;> simp [ocz]
  simp only [dg_phi, en_phi, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    normSq_oc, h, oc_mul, ocz_oc]
  simp
  ring

/-- The trace of an element of `H₃(ℂ)` is the trace of the matrix. -/
lemma tr_phi {y : M3} (hy : y.IsHermitian) : (tr (phi y) : ℂ) = y.trace := by
  rw [tr_eq, Matrix.trace, Fin.sum_univ_three]
  simp [herm_diag hy]

lemma herm_adjugate {y : M3} (hy : y.IsHermitian) : (adjugate y).IsHermitian := by
  rw [Matrix.IsHermitian, adjugate_conjTranspose, hy.eq]

/-- The adjoint of an element of `H₃(ℂ)` is the adjugate matrix. -/
lemma sharp_phi {y : M3} (hy : y.IsHermitian) : sharp (phi y) = phi (adjugate y) := by
  have h2 : ((tr (phi y) : ℝ) : ℂ) = y.trace := tr_phi hy
  have h3 : ((tr (phi (y * y)) : ℝ) : ℂ) = (y * y).trace := tr_phi (herm_sq hy)
  have h4 : (1 / 2 : ℝ) • (y * y + y * y) = y * y := by module
  have h1 : phi (1 : M3) = 1 := by
    refine J.ext (fun k => by simp) fun k => ?_
    rw [en_phi, en_one, one_apply_ne ((by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k), oc_zero]
  rw [sharp_eq, sig, phi_mul hy hy, h4, adjugate_eq_three, ← h1, ← h2, ← h3, ← map_smul,
    ← map_smul, ← map_sub, ← map_add]
  congr 1
  ext i j
  simp

/-- `phi y` lies in the cone `Ω` if and only if the hermitian matrix `y` is positive definite. -/
theorem phi_mem_Om {y : M3} (hy : y.IsHermitian) : phi y ∈ Om ↔ y.PosDef := by
  constructor
  · intro h
    have h0 : mp (sqrtJ (phi y)) = 0 := mp_sqrtJ (mp_phi y)
    obtain ⟨r, hr⟩ : ∃ r, r = yp (sqrtJ (phi y)) := ⟨_, rfl⟩
    have hrh : r.IsHermitian := by rw [hr]; exact yp_herm _
    have h1 : sqrtJ (phi y) = phi r := by rw [hr]; exact eq_phi h0
    have h2 : r * r = y := by
      have h3 := sqrtJ_mul_self h
      have h4 : (1 / 2 : ℝ) • (r * r + r * r) = r * r := by module
      rw [h1, phi_mul hrh hrh, h4] at h3
      exact phi_injective (herm_sq hrh) hy h3
    have h3 : r.det ≠ 0 := by
      rw [← nrm_phi hrh, ← h1]
      exact_mod_cast (nrm_pos (sqrtJ_mem h)).ne'
    have h4 := (PosDef.one (n := Fin 3) (R := ℂ)).mul_mul_conjTranspose_same (B := r) (by
      exact (vecMul_injective_iff_isUnit (A := r)).2
        ((isUnit_iff_isUnit_det r).2 (isUnit_iff_ne_zero.2 h3)))
    rwa [mul_one, hrh.eq, h2] at h4
  · intro h
    have h1 := h.det_pos
    have h2 := h.trace_pos
    have h3 : 0 < (adjugate y).trace := by
      have h4 := h.inv.trace_pos
      have h5 : adjugate y = y.det • y⁻¹ := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
      rw [h5, trace_smul, smul_eq_mul]
      exact mul_pos h1 h4
    rw [mem_Om_iff_coeff, ← tr_sharp, sharp_phi hy]
    rw [← nrm_phi hy] at h1
    rw [← tr_phi hy] at h2
    rw [← tr_phi (herm_adjugate hy)] at h3
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h1⟩

/-! ### The compact factor of a pair in the copy -/

/-- The square root of `phi (a a)` for a positive definite matrix `a`. -/
lemma sqrtJ_phi {a : M3} (ha : a.PosDef) : sqrtJ (phi (a * a)) = phi a := by
  refine sqrtJ_unique ((phi_mem_Om ha.1).2 ha) ?_
  have h : (1 / 2 : ℝ) • (a * a + a * a) = a * a := by module
  rw [phi_mul ha.1 ha.1, h]

lemma posDef_sq {a : M3} (ha : a.PosDef) : (a * a).PosDef := by
  have h := PosDef.conjTranspose_mul_self a ha.mulVec_injective
  rwa [ha.1.eq] at h

/-- `P(q^{1/2})` in the coordinates of `H₃(ℂ) ⊕ M₃(ℂ)`. -/
lemma Ps_phi {a y : M3} (ha : a.PosDef) (hy : y.IsHermitian) (m : M3) :
    Ps (phi (a * a)) (phi y + psi m) = phi (a * y * a) + psi (cj (adjugate a) * m) := by
  rw [Ps, sqrtJ_phi ha, map_add, P_phi ha.1 hy, P_phi_psi ha.1]

/-- Theorem 6.15(2), first part. Let `q = a²`, `K = b²` with positive definite matrices `a, b` of
`H₃(ℂ)`, and let `a b = s W` be the polar decomposition of `q^{1/2} K^{1/2}`, with `s` positive
definite and `W` unitary. Then `s² = q^{1/2} K q^{1/2}` and `W` has determinant `1`. -/
theorem polar_factor {a b s W : M3} (ha : a.PosDef) (hb : b.PosDef) (hs : s.PosDef)
    (hW : W ∈ unitaryGroup (Fin 3) ℂ) (h : a * b = s * W) :
    s * s = a * (b * b) * a ∧ W ∈ specialUnitaryGroup (Fin 3) ℂ := by
  have hW' : W * Wᴴ = 1 := mem_unitaryGroup_iff.1 hW
  constructor
  · calc s * s = s * W * (s * W)ᴴ := by
          rw [conjTranspose_mul, hs.1.eq, mul_assoc, ← mul_assoc W, hW', one_mul]
      _ = _ := by
          rw [← h, conjTranspose_mul, ha.1.eq, hb.1.eq]; simp only [mul_assoc]
  · refine mem_specialUnitaryGroup_iff.2 ⟨hW, ?_⟩
    have h1 : a.det * b.det = s.det * W.det := by rw [← det_mul, h, det_mul]
    have h2 : W.det * conj W.det = 1 := by
      have := congrArg det hW'
      rwa [det_mul, det_conjTranspose, det_one] at this
    have h3 : ∀ {c : M3}, c.PosDef → ∃ r : ℝ, 0 < r ∧ c.det = r := fun {c} hc => by
      have h4 := hc.det_pos
      rw [← nrm_phi hc.1] at h4 ⊢
      exact ⟨_, by exact_mod_cast h4, rfl⟩
    obtain ⟨r, hr, hr'⟩ := h3 ha
    obtain ⟨t, ht, ht'⟩ := h3 hb
    obtain ⟨u, hu, hu'⟩ := h3 hs
    rw [hr', ht', hu'] at h1
    have h5 : W.det = ((r * t / u : ℝ) : ℂ) := by
      push_cast
      rw [eq_div_iff (by exact_mod_cast hu.ne'), mul_comm]; exact h1.symm
    rw [h5, Complex.conj_ofReal] at h2
    have h6 : (r * t / u) * (r * t / u) = 1 := by exact_mod_cast h2
    have h7 : 0 < r * t / u := by positivity
    have h8 : r * t / u = 1 := by nlinarith
    rw [h5, h8, Complex.ofReal_one]

/-- The unitary factor exists: `q^{1/2} K^{1/2} = s W` with `s` positive definite. -/
lemma exists_polar_factor {a b : M3} (ha : a.PosDef) (hb : b.PosDef) :
    ∃ s W : M3, s.PosDef ∧ W ∈ unitaryGroup (Fin 3) ℂ ∧ a * b = s * W := by
  have h1 : (a * (b * b) * a).PosDef := by
    have h := PosDef.mul_mul_conjTranspose_same (posDef_sq hb) (B := a) (by
      exact (vecMul_injective_iff_isUnit (A := a)).2 ha.isUnit)
    rwa [ha.1.eq] at h
  obtain ⟨s, hs, hs2⟩ : ∃ s : M3, s.PosDef ∧ s * s = a * (b * b) * a := by
    have hO := (phi_mem_Om h1.1).2 h1
    have h0 : mp (sqrtJ (phi (a * (b * b) * a))) = 0 := mp_sqrtJ (mp_phi _)
    have hh := yp_herm (sqrtJ (phi (a * (b * b) * a)))
    refine ⟨_, (phi_mem_Om hh).1 (by rw [← eq_phi h0]; exact sqrtJ_mem hO), ?_⟩
    refine phi_injective (herm_sq hh) h1.1 ?_
    have h : ∀ r : M3, (1 / 2 : ℝ) • (r * r + r * r) = r * r := fun r => by module
    rw [← h, ← phi_mul hh hh, ← eq_phi h0, sqrtJ_mul_self hO]
  have hsd : IsUnit s.det := (isUnit_iff_isUnit_det s).1 hs.isUnit
  refine ⟨s, s⁻¹ * (a * b), hs, ?_, by rw [← mul_assoc, mul_nonsing_inv _ hsd, one_mul]⟩
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    ha.1.eq, hb.1.eq, conjTranspose_nonsing_inv, hs.1.eq]
  calc _ = s⁻¹ * (a * (b * b) * a) * s⁻¹ := by simp only [mul_assoc]
    _ = _ := by
      rw [← hs2, ← mul_assoc, nonsing_inv_mul _ hsd, one_mul, mul_nonsing_inv _ hsd]

/-- Theorem 6.15(2), second part. For a pair `q = a²`, `K = b²` in the copy of `H₃(ℂ)` with the
polar decomposition `q^{1/2} K^{1/2} = a b = s W`, the compact factor is the action of `(W, 1)`:
it is `y ↦ W y W*` on `H₃(ℂ)` and the left multiplication by the conjugate of `W` on the
orthogonal complement `M₃(ℂ)`. -/
theorem Uc_copy {a b s : M3} {W : SU3} (ha : a.PosDef) (hb : b.PosDef) (hs : s.PosDef)
    (h : a * b = s * (W : M3)) : Uc (phi (a * a)) (phi (b * b)) = act (W, 1) := by
  have hq := (phi_mem_Om (posDef_sq ha).1).2 (posDef_sq ha)
  have hK := (phi_mem_Om (posDef_sq hb).1).2 (posDef_sq hb)
  have h2 := (polar_factor ha hb hs W.2.1 h).1
  have hS : starJ (phi (a * a)) (phi (b * b)) = phi (s * s) := by
    rw [starJ, Ps, sqrtJ_phi ha, P_phi ha.1 (posDef_sq hb).1, h2]
  refine F4.ext fun x => ?_
  have key : Ps (phi (s * s)) (Uc (phi (a * a)) (phi (b * b)) x) =
      Ps (phi (s * s)) (act (W, 1) x) := by
    rw [← hS, ← Ps_Ps hq hK, hS]
    have hy := yp_herm x
    conv_lhs => rw [← phi_add_psi x]
    rw [Ps_phi hb hy, Ps_phi ha (by have := herm_conj b hy; rwa [hb.1.eq] at this), act_apply,
      Ps_phi hs (herm_conj _ hy)]
    have e1 : ((1 : SU3) : M3)ᴴ = 1 := conjTranspose_one
    have e2 : b * a = (W : M3)ᴴ * s := by
      have := congrArg conjTranspose h
      rwa [conjTranspose_mul, conjTranspose_mul, ha.1.eq, hb.1.eq, hs.1.eq] at this
    have e3 : adjugate a * adjugate b = adjugate s * (W : M3) := by
      rw [← adjugate_mul_distrib, e2, adjugate_mul_distrib, ← adjugate_conjTranspose,
        W.adjugate_eq, conjTranspose_conjTranspose]
    rw [e1, mul_one]
    congr 2
    · calc _ = (a * b) * yp x * (b * a) := by simp only [mul_assoc]
        _ = _ := by rw [h, e2]; simp only [mul_assoc]
    · rw [← mul_assoc, ← mul_assoc, ← cj_mul, ← cj_mul, e3]
  have hO : phi (s * s) ∈ Om := (phi_mem_Om (posDef_sq hs).1).2 (posDef_sq hs)
  rw [← Pn_Ps hO (Uc _ _ x), key, Pn_Ps hO]

/-- Theorem 6.15 for every pair of `Ω × Ω`, generic or not: up to an automorphism `g` the pair
consists of the squares of two positive definite matrices `a, b` of `H₃(ℂ)`, and the compact factor
is conjugate to the action of `(W, 1)`, where `a b = s W` is the polar decomposition. -/
theorem exists_Uc_copy {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) :
    ∃ (g : F4) (a b s : M3) (W : SU3), a.PosDef ∧ b.PosDef ∧ s.PosDef ∧ a * b = s * (W : M3) ∧
      g q = phi (a * a) ∧ g K = phi (b * b) ∧ g * Uc q K * g⁻¹ = act (W, 1) := by
  obtain ⟨g, -, h1, h2⟩ := exists_pair_copy q K
  have key : ∀ x : J, x ∈ Om → mp (g x) = 0 → ∃ a : M3, a.PosDef ∧ g x = phi (a * a) := by
    intro x hx hm
    have hO : g x ∈ Om := (mem_Om_map g).2 hx
    have h0 := mp_sqrtJ hm
    have hh := yp_herm (sqrtJ (g x))
    refine ⟨_, (phi_mem_Om hh).1 (by rw [← eq_phi h0]; exact sqrtJ_mem hO), ?_⟩
    have h : ∀ r : M3, (1 / 2 : ℝ) • (r * r + r * r) = r * r := fun r => by module
    rw [← h, ← phi_mul hh hh, ← eq_phi h0, sqrtJ_mul_self hO]
  obtain ⟨a, ha, ha'⟩ := key q hq h1
  obtain ⟨b, hb, hb'⟩ := key K hK h2
  obtain ⟨s, W, hs, hW, h⟩ := exists_polar_factor ha hb
  refine ⟨g, a, b, s, ⟨W, (polar_factor ha hb hs hW h).2⟩, ha, hb, hs, h, ha', hb', ?_⟩
  rw [← Uc_map, ha', hb']
  exact Uc_copy ha hb hs h

end AlbertPairChannels
