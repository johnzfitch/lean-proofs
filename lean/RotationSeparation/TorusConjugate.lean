/-
"How many points can a rotation separate?", fact (F1) for `K = 𝕆`: every automorphism of `H₃(𝕆)` is
conjugate to an element `exp(t)` of the torus. The paper cites this for the group `F₄`.

By `FixedPoint.lean` the automorphism may be taken to fix `E₁₁`, `E₂₂` and `E₃₃`. It acts on the
entry `(1,2)` by a rotation of `ℝ⁸`, which turns four planes (`NormalForm.lean`). A rotation of `ℝ⁸`
that moves these planes to the four complex coordinates comes from an automorphism, by the parity
argument of `Triality.lean`. After this conjugation the automorphism agrees with a torus element on
the entry `(1,2)`, and hence up to one sign on the other two entries.
-/
import RotationSeparation.FixedPoint
import RotationSeparation.NormalForm

namespace RotationSeparation

open Quaternion Oct Finset

/-! ### Triples of orthogonal maps come from automorphisms -/

lemma inn_map {F : Oct ≃ₗ[ℝ] Oct} (hF : ∀ x, Oct.normSq (F x) = Oct.normSq x) (x y : Oct) :
    inn (F x) (F y) = inn x y := by
  have h := (isoE F hF).inner_map_map (oE x) (oE y)
  change inner ℝ (oE (F (oE.symm (oE x)))) (oE (F (oE.symm (oE y)))) = _ at h
  rwa [oE.symm_apply_apply, oE.symm_apply_apply, inner_oE, inner_oE] at h

/-- The relation of a triple is invariant under cyclic permutations. -/
lemma tri_cyc {F G H : Oct ≃ₗ[ℝ] Oct} (hF : ∀ x, Oct.normSq (F x) = Oct.normSq x)
    (hH : ∀ x, Oct.normSq (H x) = Oct.normSq x)
    (h : ∀ x y, star (F x * G y) = H (star (x * y))) (x y : Oct) :
    star (G x * H y) = F (star (x * y)) := by
  have hre : ∀ a b c : Oct, inn (star (b * c)) a = inn (star (a * b)) c := fun a b c => by
    rw [← re_star_mul, ← re_star_mul, star_star, star_star, re_mul_assoc, re_mul_comm',
      re_mul_assoc, re_mul_comm']
  refine ext_re fun z => ?_
  obtain ⟨w, hw⟩ := F.surjective (star z)
  have e : ∀ a : Oct, (a * z).re = inn a (F w) := fun a => by
    rw [hw, ← re_mul_star, star_star]
  rw [e, e, hre, h, inn_map hH, inn_map hF]
  exact (hre _ _ _).symm

/-- An orthogonal map of the octonions that belongs to a triple is the action of an automorphism on
the entry `(1,2)`. -/
lemma exists_lift {Q : Oct ≃ₗ[ℝ] Oct} (hT : Q ∈ Tri)
    (hQ : ∀ x, Oct.normSq (Q x) = Oct.normSq x) :
    ∃ (f : AutJ .O) (B : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsDg f B ∧ B 2 = Q := by
  obtain ⟨B, C, h⟩ := hT
  have hmul : ∀ x y : Oct, Oct.normSq (x * y) = Oct.normSq x * Oct.normSq y := normSq_mul
  have hsm : ∀ (r : ℝ) (x : Oct), Oct.normSq (r • x) = r ^ 2 * Oct.normSq x := fun r x => by
    simp only [Oct.normSq, fst_smul, snd_smul, Quaternion.normSq_smul]; ring
  have h1 : Oct.normSq 1 = 1 := by simp [Oct.normSq]
  set l := Oct.normSq (B 1) with hl
  have hC : ∀ x, Oct.normSq (C x) = l * Oct.normSq x := fun x => by
    have := h x 1
    rw [mul_one_oct] at this
    rw [← this, hmul, hQ, mul_comm]
  have hB : ∀ x, Oct.normSq (B x) = l * Oct.normSq x := fun x => by
    have := congrArg Oct.normSq (h 1 x)
    rwa [hmul, hQ, h1, one_mul, one_mul_oct, hC] at this
  have hl0 : 0 < l := by
    refine lt_of_le_of_ne (add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg) ?_
    intro h0
    obtain ⟨x, hx⟩ := B.surjective 1
    have := hB x
    rw [hx, h1, ← h0, zero_mul] at this
    exact one_ne_zero this
  set r := (√l)⁻¹ with hr
  have hr0 : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hl0).ne'
  have hr2 : r ^ 2 * l = 1 := by rw [hr, inv_pow, Real.sq_sqrt hl0.le, inv_mul_cancel₀ hl0.ne']
  let S : Oct ≃ₗ[ℝ] Oct := LinearEquiv.smulOfNeZero ℝ Oct r hr0
  have hS : ∀ x, S x = r • x := fun _ => rfl
  let G : Oct ≃ₗ[ℝ] Oct := S * B
  let H : Oct ≃ₗ[ℝ] Oct := conjL * (S * C) * conjL
  have hG : ∀ x, G x = r • B x := fun _ => rfl
  have hH : ∀ x, H x = star (r • C (star x)) := fun _ => rfl
  have nG : ∀ x, Oct.normSq (G x) = Oct.normSq x := fun x => by
    rw [hG, hsm, hB, ← mul_assoc, hr2, one_mul]
  have nH : ∀ x, Oct.normSq (H x) = Oct.normSq x := fun x => by
    rw [hH, normSq_star, hsm, hC, normSq_star, ← mul_assoc, hr2, one_mul]
  have t1 : ∀ x y, star (Q x * G y) = H (star (x * y)) := fun x y => by
    rw [hG, hH, mul_smul_oct, h, star_star]
  have t2 := tri_cyc hQ nH t1
  have t3 := tri_cyc nG hQ t2
  obtain ⟨f, hf⟩ := exists_of_triple ![G, H, Q]
    (fun k => by fin_cases k; exacts [nG, nH, hQ])
    (fun k => by fin_cases k; exacts [t3, t1, t2])
  exact ⟨f, _, hf, rfl⟩

/-! ### The normal form on the entry `(1,2)` -/

/-- The action of angles `θ` on the four complex coordinates of an octonion. -/
noncomputable def turn (θ : Fin 4 → ℝ) (z : Oct) : Oct := oct fun s => circ (θ s) * cpt s z

lemma tri_or {A : Oct ≃ₗ[ℝ] Oct} (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    A ∈ Tri ∨ conjL * A ∈ Tri := by
  obtain ⟨l, -, hl⟩ := (isoE A hA).reflections_generate_dim
  have h := parity l
  rw [← hl, pull_isoE] at h
  exact h.imp And.right And.right

/-- A rotation of `ℝ⁸` in a triple is conjugate, by a rotation in a triple, to `turn θ`. -/
lemma exists_turn {A : Oct ≃ₗ[ℝ] Oct} (hT : A ∈ Tri)
    (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    ∃ (Q : Oct ≃ₗ[ℝ] Oct) (θ : Fin 4 → ℝ), Q ∈ Tri ∧
      (∀ x, Oct.normSq (Q x) = Oct.normSq x) ∧ ∀ z, A (Q z) = Q (turn θ z) := by
  obtain ⟨e, f, θ, ho, hef⟩ := exists_planes 4 OE (isoE A hA) (by rw [finrank_OE])
    (det_tri hT hA)
  -- the map that sends the complex coordinates to the planes
  let P : Oct →ₗ[ℝ] OE :=
    { toFun := fun z => ∑ s, ((cpt s z).re • e s + (cpt s z).im • f s)
      map_add' := fun x y => by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        rw [cpt_add, Complex.add_re, Complex.add_im]; module
      map_smul' := fun r x => by
        rw [RingHom.id_apply, smul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [cpt_smul, Complex.smul_re, Complex.smul_im]; simp only [smul_eq_mul]; module }
  have hP : ∀ z, P z = ∑ s, ((cpt s z).re • e s + (cpt s z).im • f s) := fun _ => rfl
  have hPn : ∀ z, ‖P z‖ ^ 2 = Oct.normSq z := fun z => by
    have h1 : P z = ∑ i : Fin 4 ⊕ Fin 4,
        Sum.elim (fun s => (cpt s z).re) (fun s => (cpt s z).im) i • Sum.elim e f i := by
      rw [Fintype.sum_sum_type, hP, sum_add_distrib]; rfl
    rw [← real_inner_self_eq_norm_sq, h1, ho.inner_sum, Fintype.sum_sum_type, normSq_eq_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [Complex.normSq_apply]; rfl
  let Q' : Oct →ₗ[ℝ] Oct := oE.symm.toLinearMap ∘ₗ P
  have hoQ : ∀ z, oE (Q' z) = P z := fun z => oE.apply_symm_apply _
  have hQn : ∀ z, Oct.normSq (Q' z) = Oct.normSq z := fun z => by rw [← norm_sq_oE, hoQ, hPn]
  have hinj : Function.Injective Q' := (injective_iff_map_eq_zero Q').2 fun z hz => by
    have h1 := hQn z
    rw [hz] at h1
    have h0 : Oct.normSq 0 = 0 := by simp [Oct.normSq]
    rw [h0, Oct.normSq] at h1
    have e1 := Quaternion.normSq_nonneg (a := z.fst)
    have e2 := Quaternion.normSq_nonneg (a := z.snd)
    exact Oct.ext (Quaternion.normSq_eq_zero.1 (by linarith))
      (Quaternion.normSq_eq_zero.1 (by linarith))
  have : FiniteDimensional ℝ Oct := Module.Finite.equiv oE.symm
  let Q : Oct ≃ₗ[ℝ] Oct := LinearEquiv.ofInjectiveEndo Q' hinj
  have hQQ : ∀ z, Q z = Q' z := fun _ => rfl
  have hAQ : ∀ z, A (Q z) = Q (turn θ z) := fun z => by
    refine oE.injective ?_
    have h1 : oE (A (Q z)) = isoE A hA (P z) := by
      rw [← hoQ]
      change _ = oE (A (oE.symm (oE (Q' z))))
      rw [oE.symm_apply_apply]; rfl
    rw [h1, hQQ, hoQ, hP, hP, map_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [map_add, map_smul, map_smul, (hef s).1, (hef s).2, turn, cpt_oct, Complex.mul_re,
      Complex.mul_im, circ_re, circ_im]
    module
  by_cases hQT : Q ∈ Tri
  · exact ⟨Q, θ, hQT, hQn, hAQ⟩
  -- otherwise the first plane is reflected
  have hQi : ∀ x, Oct.normSq (Q⁻¹ x) = Oct.normSq x := fun x => by
    rw [← hQn (Q⁻¹ x), ← hQQ]
    exact congrArg _ (Q.apply_symm_apply x)
  have hQc : Q * conjL ∈ Tri := by
    have h1 := (tri_or hQi).resolve_left fun h => hQT (by simpa using Tri.inv_mem h)
    have h2 := Tri.inv_mem h1
    rwa [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right conjL_mul_self] at h2
  set n : Oct := oct (Pi.single 0 Complex.I) with hn
  have hn1 : Oct.normSq n = 1 := by simp [hn, normSq_eq_sum, cpt_oct, Fin.sum_univ_four]
  have hn1' : Oct.normSq (star n) = 1 := by rw [normSq_star, hn1]
  set R := negSand n hn1 * conjL with hR
  have hRT : conjL * R ∈ Tri := by
    have h4 : conjL * R = negSand (star n) hn1' := by
      refine LinearEquiv.ext fun x => ?_
      change star (-((n * star x) * n)) = -((star n * x) * star n)
      rw [star_neg, star_mul, star_mul, star_star, flexible]
    rw [h4]; exact negSand_mem _ _
  have hRz : ∀ z, R z = z - (2 * (cpt 0 z).im) • n := fun z => by
    change -((n * star z) * n) = _
    have h1 : inn n z = (cpt 0 z).im := by
      simp [inn, hn, cpt_oct, Fin.sum_univ_four]
    rw [sandwich, h1, hn1, one_smul, neg_sub]
  have hR0 : ∀ z, cpt 0 (R z) = (starRingEnd ℂ) (cpt 0 z) := fun z => by
    rw [hRz, cpt_sub, cpt_smul, hn, cpt_oct]
    refine Complex.ext ?_ ?_
    · simp
    · simp; ring
  have hRs : ∀ s, s ≠ 0 → ∀ z, cpt s (R z) = cpt s z := fun s hs z => by
    rw [hRz, cpt_sub, cpt_smul, hn, cpt_oct, Pi.single_eq_of_ne hs, smul_zero, sub_zero]
  refine ⟨Q * R, Function.update θ 0 (-θ 0), ?_, fun x => ?_, fun z => ?_⟩
  · have h1 : Q * R = Q * conjL * (conjL * R) := by
      rw [mul_assoc, ← mul_assoc conjL, conjL_mul_self, one_mul]
    rw [h1]; exact Tri.mul_mem hQc hRT
  · refine (hQn (R x)).trans ?_
    rw [normSq_eq_sum, normSq_eq_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s = 0
    · rw [hs, hR0, Complex.normSq_conj]
    · rw [hRs s hs]
  · change A (Q (R z)) = Q (R _)
    rw [hAQ]
    congr 1
    have hc : (starRingEnd ℂ) (circ (-θ 0)) = circ (θ 0) := by
      refine Complex.ext ?_ ?_
      · rw [Complex.conj_re, circ_re, circ_re, Real.cos_neg]
      · rw [Complex.conj_im, circ_im, circ_im, Real.sin_neg, neg_neg]
    refine cptE.injective (funext fun s => ?_)
    change cpt s (turn θ (R z)) = cpt s (R (turn _ z))
    by_cases hs : s = 0
    · subst hs
      rw [hR0, turn, turn, cpt_oct, cpt_oct, hR0, Function.update_self, map_mul, hc]
    · rw [hRs s hs, turn, turn, cpt_oct, cpt_oct, hRs s hs, Function.update_of_ne hs]

/-! ### Automorphisms that are the identity on the entry `(1,2)` -/

/-- An octonion that associates with all others from the right is real. -/
lemma real_of_assoc {u : Oct} (h : ∀ x y : Oct, x * (y * u) = (x * y) * u) : u = ofR u.re := by
  have k1 := congrArg Oct.snd (h (Oct.mk ⟨0, 1, 0, 0⟩ 0) (Oct.mk ⟨0, 0, 1, 0⟩ 0))
  have k2 := congrArg Oct.snd (h (Oct.mk ⟨0, 1, 0, 0⟩ 0) (Oct.mk 0 1))
  have k3 := congrArg Oct.snd (h (Oct.mk ⟨0, 0, 1, 0⟩ 0) (Oct.mk 0 1))
  simp only [fst_mul, snd_mul, fst_mk, snd_mk, QuaternionAlgebra.ext_iff] at k1 k2 k3
  simp at k1 k2 k3
  refine Oct.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
    simp <;> linarith [k1.1, k1.2.1, k1.2.2.1, k1.2.2.2]

/-- The torus element that is `1` on the diagonal and on the entry `(1,2)` and `-1` on the entries
`(1,3)` and `(2,3)`. -/
noncomputable def tSign : Fin 4 → ℝ := ![0, Real.pi, Real.pi, 0]

lemma en_torAut (t : Fin 4 → ℝ) (x : H3 .O) (k : Fin 3) (s : Fin 4) :
    cpt s (en (torAut .O t x) k) = circ (ang (k, s) t) * cpt s (en x k) := co_torM t x (k, s)

lemma en_tSign (x : H3 .O) : en (torAut .O tSign x) 0 = -en x 0 ∧
    en (torAut .O tSign x) 1 = -en x 1 ∧ en (torAut .O tSign x) 2 = en x 2 := by
  have hneg : ∀ s (y : Oct), cpt s (-y) = -cpt s y := fun s y => by
    rw [← neg_one_smul ℝ, cpt_smul, neg_one_smul]
  have h1 : ∀ a : ℝ, Real.cos a = -1 → Real.sin a = 0 → circ a = -1 := fun a h1 h2 =>
    Complex.ext (by rw [circ_re, h1]; simp) (by rw [circ_im, h2]; simp)
  have p1 : circ Real.pi = -1 := h1 _ Real.cos_pi Real.sin_pi
  have p2 : circ (-Real.pi) = -1 := h1 _ (by rw [Real.cos_neg, Real.cos_pi])
    (by rw [Real.sin_neg, Real.sin_pi, neg_zero])
  have p3 : circ (Real.pi + Real.pi) = 1 := circ_eq_one_iff.2 ⟨1, by push_cast; ring⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := ang_values tSign
  have e0 : tSign 0 = 0 := rfl
  have e1 : tSign 1 = Real.pi := rfl
  have e2 : tSign 2 = Real.pi := rfl
  have e3 : tSign 3 = 0 := rfl
  simp only [e1, e2, e3, sub_zero, zero_sub, add_zero, zero_add, sub_self] at a1 a2 a3 a4 a5 a6
  simp only [e0, e1, e2, e3, sub_zero, zero_sub, add_zero, zero_add] at a7 a8 a9 a10 a11 a12
  refine ⟨?_, ?_, ?_⟩ <;> refine cptE.injective (funext fun s => ?_)
  · change cpt s (en _ 0) = cpt s (-_)
    rw [en_torAut, hneg]
    fin_cases s
    · change circ (ang (0, 0) tSign) * _ = _; rw [a1, p1, neg_one_mul]
    · change circ (ang (0, 1) tSign) * _ = _; rw [a4, p1, neg_one_mul]
    · change circ (ang (0, 2) tSign) * _ = _; rw [a7, p2, neg_one_mul]
    · change circ (ang (0, 3) tSign) * _ = _; rw [a10, p1, neg_one_mul]
  · change cpt s (en _ 1) = cpt s (-_)
    rw [en_torAut, hneg]
    fin_cases s
    · change circ (ang (1, 0) tSign) * _ = _; rw [a2, p2, neg_one_mul]
    · change circ (ang (1, 1) tSign) * _ = _; rw [a5, p1, neg_one_mul]
    · change circ (ang (1, 2) tSign) * _ = _; rw [a8, p2, neg_one_mul]
    · change circ (ang (1, 3) tSign) * _ = _; rw [a11, p1, neg_one_mul]
  · change cpt s (en _ 2) = cpt s _
    rw [en_torAut]
    fin_cases s
    · change circ (ang (2, 0) tSign) * _ = _; rw [a3, circ_zero, one_mul]
    · change circ (ang (2, 1) tSign) * _ = _; rw [a6, p3, one_mul]
    · change circ (ang (2, 2) tSign) * _ = _; rw [a9, circ_zero, one_mul]
    · change circ (ang (2, 3) tSign) * _ = _; rw [a12, circ_zero, one_mul]

lemma dg_torAut (t : Fin 4 → ℝ) (x : H3 .O) : dg (torAut .O t x).1 = dg x.1 := dg_torM t x

/-- An automorphism that acts on each entry and is the identity on the entry `(1,2)` is the
identity or `exp(tSign)`. -/
lemma eq_one_or_sign {z : AutJ .O} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hz : IsDg z A)
    (h2 : ∀ a, A 2 a = a) : z = 1 ∨ z = torAut .O tSign := by
  have hrel : ∀ x y : Oct, A 1 (star (x * y)) = star (x * A 0 y) := fun x y => by
    have hfo : ∀ o : Fin 3 → Oct, z (lO 0 o) = lO 0 fun k => A k (o k) := fun o =>
      ext_lO (by rw [hz.diag, dg_lO, dg_lO]) fun k => by rw [hz.entry, en_lO, en_lO]
    have h := congrArg (fun w : H3 .O => en w 1) (AutJ.map_Jm z (lO 0 ![y, 0, x]) (lO 0 ![y, 0, x]))
    simp only [hz.entry, hfo, Jm_self_lO, en_lO] at h
    have h' : A 1 (star (x * y)) = star (A 2 x * A 0 y) := by simpa using h
    rw [h', h2]
  have h3 : ∀ y, A 1 (star y) = star (A 0 y) := fun y => by
    have := hrel 1 y; rwa [one_mul_oct, one_mul_oct] at this
  have h4 : ∀ x y, x * A 0 y = A 0 (x * y) := fun x y => star_injective (by rw [← hrel, h3])
  set u := A 0 1 with hu
  have h5 : ∀ x, A 0 x = x * u := fun x => by rw [hu, h4, mul_one_oct]
  have h6 : u = ofR u.re := real_of_assoc fun x y => by rw [← h5, h4, h5]
  have hn : Oct.normSq u = 1 := by
    have h := congrArg (fun w : H3 .O => dg w.1 1) (AutJ.map_Jm z (lO 0 (Pi.single 0 1))
      (lO 0 (Pi.single 0 1)))
    have hfo : ∀ o : Fin 3 → Oct, z (lO 0 o) = lO 0 fun k => A k (o k) := fun o =>
      ext_lO (by rw [hz.diag, dg_lO, dg_lO]) fun k => by rw [hz.entry, en_lO, en_lO]
    simp only [hz.diag, hfo, Jm_self_lO, dg_lO] at h
    have h1 : Oct.normSq 1 = 1 := by simp [Oct.normSq]
    have h0 : Oct.normSq 0 = 0 := by simp [Oct.normSq]
    simp [h1, h0] at h
    exact h.symm
  have h7 : u.re ^ 2 = 1 := by
    rw [h6] at hn; simpa [Oct.normSq, Quaternion.normSq_coe] using hn
  have h8 : ∀ x, A 0 x = u.re • x := fun x => by rw [h5]; nth_rw 1 [h6]; exact mul_ofR _ _
  have h9 : ∀ x, A 1 x = u.re • x := fun x => by
    have := h3 (star x); rwa [star_star, h8, oct_star_smul, star_star] at this
  have h10 : (u.re - 1) * (u.re + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h10 with h | h
  · left
    have e : u.re = 1 := by linarith
    refine Subtype.ext (LinearEquiv.ext fun x => ext_lO (hz.diag x) fun k => ?_)
    change en (z x) k = en x k
    rw [hz.entry]
    fin_cases k
    · exact (h8 _).trans (by rw [e, one_smul])
    · exact (h9 _).trans (by rw [e, one_smul])
    · exact h2 _
  · right
    have e : u.re = -1 := by linarith
    refine Subtype.ext (LinearEquiv.ext fun x => ext_lO ((hz.diag x).trans (dg_torAut _ x).symm)
      fun k => ?_)
    change en (z x) k = en (torAut .O tSign x) k
    obtain ⟨s0, s1, s2⟩ := en_tSign x
    rw [hz.entry]
    fin_cases k
    · exact (h8 _).trans (by rw [e, neg_one_smul]; exact s0.symm)
    · exact (h9 _).trans (by rw [e, neg_one_smul]; exact s1.symm)
    · exact (h2 _).trans s2.symm

/-! ### Every automorphism is conjugate to a torus element -/

/-- **Fact (F1) for `K = 𝕆`**: every automorphism of `H₃(𝕆)` is a rotation in the sense of `IsRot`,
that is, conjugate to an element `exp(t)` of the torus. -/
theorem isRot_O (g : AutJ .O) : IsRot g := by
  obtain ⟨h, A, hA⟩ := exists_conj_diag g
  obtain ⟨Q, θ, hQT, hQ, hAQ⟩ := exists_turn hA.tri.2 hA.tri.1
  obtain ⟨f, B, hB, hBQ⟩ := exists_lift hQT hQ
  set g₂ := f⁻¹ * (h * g * h⁻¹) * f with hg₂
  have hC := (hB.inv.mul hA).mul hB
  rw [← hg₂] at hC
  have hC2 : ∀ a, en (g₂ (X 2 a)) 2 = turn θ a := fun a => by
    rw [hC.entry, en_X]
    change (B 2).symm (A 2 (B 2 a)) = _
    rw [hBQ, hAQ, LinearEquiv.symm_apply_apply]
  set t : Fin 4 → ℝ := ![(θ 2 + θ 3) / 2, (θ 0 + θ 1) / 2, (θ 1 - θ 0) / 2, (θ 3 - θ 2) / 2] with ht
  have hT2 : ∀ a, en (torAut .O t (X 2 a)) 2 = turn θ a := fun a => by
    refine cptE.injective (funext fun s => ?_)
    change cpt s _ = cpt s _
    rw [en_torAut, en_X, turn, cpt_oct]
    congr 2
    obtain ⟨-, -, a3, -, -, a6, -, -, a9, -, -, a12⟩ := ang_values t
    have e0 : t 0 = (θ 2 + θ 3) / 2 := rfl
    have e1 : t 1 = (θ 0 + θ 1) / 2 := rfl
    have e2 : t 2 = (θ 1 - θ 0) / 2 := rfl
    have e3 : t 3 = (θ 3 - θ 2) / 2 := rfl
    fin_cases s
    · exact a3.trans (by rw [e1, e2]; change _ = θ 0; ring)
    · exact a6.trans (by rw [e1, e2]; change _ = θ 1; ring)
    · exact a9.trans (by rw [e0, e3]; change _ = θ 2; ring)
    · exact a12.trans (by rw [e0, e3]; change _ = θ 3; ring)
  -- both fix the three idempotents
  have hTd : ∀ i, torAut .O t (unitD .O i) = unitD .O i := fun i => by
    refine ext_lO (dg_torAut _ _) fun k => ?_
    refine cptE.injective (funext fun s => ?_)
    change cpt s _ = cpt s _
    rw [en_torAut, en_unitD, cpt_zero, mul_zero]
  have hinv : ∀ {f : AutJ .O} {x y : H3 .O}, f x = y → f⁻¹ y = x := fun {f x y} h => by
    rw [← h]; exact AutJ.inv_apply _ _
  set z := (torAut .O t)⁻¹ * g₂ with hz
  have hzd : ∀ i, z (unitD .O i) = unitD .O i := fun i => by
    rw [hz, AutJ.mul_apply, hC.map_unitD, hinv (hTd i)]
  obtain ⟨D, hD⟩ := exists_IsDg hzd
  have hX : ∀ a, torAut .O t (X 2 a) = g₂ (X 2 a) := fun a => by
    rw [map_X hTd, map_X hC.map_unitD, hT2, hC2]
  have hD2 : ∀ a, D 2 a = a := fun a => by
    rw [← en_X 2 a, ← hD.entry, hz, AutJ.mul_apply, hinv (hX a)]
  have hgt : ∃ s, g₂ = torAut .O s := by
    have h1 : g₂ = torAut .O t * z := by rw [hz, mul_inv_cancel_left]
    rcases eq_one_or_sign hD hD2 with h2 | h2
    · exact ⟨t, by rw [h1, h2, mul_one]⟩
    · exact ⟨t + tSign, by rw [h1, h2, torAut_add]⟩
  obtain ⟨s, hs⟩ := hgt
  refine ⟨h⁻¹ * f, s, Set.mem_univ s, ?_⟩
  rw [← hs, hg₂]; group

end RotationSeparation
