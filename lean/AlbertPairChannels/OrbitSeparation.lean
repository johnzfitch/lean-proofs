/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Remark 6.5 and Corollary 6.36: the ten pair words separate the orbits of the pairs whose first
element has three different eigenvalues, in particular of the generic pairs.

Let `p` be diagonal with three different eigenvalues. The words determine the diagonal entries of
`q`, the norms of its three off-diagonal entries, and the real part of the product of the three
entries. An automorphism that fixes the diagonal matrices moves `q` to a normal form that depends
only on these numbers: two entries are real and not negative, and the third one lies in `ℂ` with
an imaginary part that is not negative. So two pairs with the same words lie in one orbit. With
this the fiber of the ten words and the compact factor through a generic pair is the orbit of the
centralizer of the compact factor.
-/
import AlbertPairChannels.CopyConj
import AlbertPairChannels.CombinedFiber

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace ComplexConjugate

/-! ### Automorphisms that preserve the diagonal and the norms of the entries -/

/-- The automorphism `g` preserves the diagonal entries and the norms of the three off-diagonal
entries of every element. -/
structure IsDN (g : F4) : Prop where
  dg : ∀ x k, (g x).dg k = x.dg k
  nsq : ∀ x k, Oct.normSq ((g x).en k) = Oct.normSq (x.en k)

lemma IsDN.mul {f g : F4} (hf : IsDN f) (hg : IsDN g) : IsDN (f * g) :=
  ⟨fun x k => by rw [F4.mul_apply, hf.dg, hg.dg], fun x k => by rw [F4.mul_apply, hf.nsq, hg.nsq]⟩

lemma IsDN.map_diag {g : F4} (hg : IsDN g) (d : Fin 3 → ℝ) : g (diag d) = diag d := by
  refine J.ext (fun k => hg.dg _ k) fun k => ?_
  have h := hg.nsq (diag d) k
  rw [en_diag] at h ⊢
  have h0 : Oct.normSq (0 : Oct) = 0 := by simp [Oct.normSq]
  rw [h0] at h
  exact normSq_eq_zero' h

lemma IsFr.isDN {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) : IsDN f :=
  ⟨h.diag, fun x k => by rw [h.entry, h.normSq_eq]⟩

lemma dg_kap (x : J) (k : Fin 3) : (kap x).dg k = x.dg k := by
  change (phi (cj (yp x)) + psi (cj (mp x))).dg k = x.dg k
  fin_cases k <;> simp [yp, cj]

lemma en_kap (x : J) (k : Fin 3) :
    (kap x).en k = oc (conj (ocz (x.en k))) fun i => conj (ocv (x.en k) i) := by
  change (phi (cj (yp x)) + psi (cj (mp x))).en k = _
  rw [J.en_add, en_phi, en_psi, oc_add, add_zero, zero_add]
  congr 1
  fin_cases k <;> simp [yp, cj]

lemma isDN_kap : IsDN kap := by
  refine ⟨dg_kap, fun x k => ?_⟩
  rw [en_kap, ← inn_self, ← inn_self]
  conv_rhs => rw [← oc_eta (x.en k)]
  rw [inn_oc, inn_oc]
  simp [mul_comm]

lemma ofR_eq_oc (r : ℝ) : ofR r = oc r 0 := by
  ext1 <;> ext <;> simp [oc, ofR]

lemma normSq_ofR (r : ℝ) : Oct.normSq (ofR r) = r ^ 2 := by
  simp [Oct.normSq, ofR, Quaternion.normSq_coe]

/-! ### Real entries that are not negative -/

lemma isFr_one : IsFr 1 fun _ => LinearEquiv.refl ℝ Oct := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- An automorphism that fixes the frame and the entry `i` and makes a real number at the entry
`k` not negative. -/
lemma exists_flip_pair {i k : Fin 3} (hik : k ≠ i) (r : ℝ) :
    ∃ (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsFr f A ∧ (∀ z, A i z = z) ∧
      A k (ofR r) = ofR |r| := by
  rcases le_or_gt 0 r with h | h
  · exact ⟨1, _, isFr_one, fun z => rfl, by rw [abs_of_nonneg h]; rfl⟩
  · obtain ⟨f, A, hf, hA⟩ := exists_sign i
    refine ⟨f, A, hf, fun z => ?_, ?_⟩
    · rw [hA]; simp [sgn]
    · rw [hA, sgn, ite_eq_right hik, abs_of_neg h, ofR_smul]
      norm_num

/-- An automorphism that fixes the frame and makes the entries `j + 1` and `j + 2` real and not
negative. -/
lemma exists_real_nonneg (x : J) (j : Fin 3) :
    ∃ (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsFr f A ∧
      A (j + 1) (x.en (j + 1)) = ofR √(Oct.normSq (x.en (j + 1))) ∧
      A (j + 2) (x.en (j + 2)) = ofR √(Oct.normSq (x.en (j + 2))) := by
  obtain ⟨f', A, hf', ⟨r, hr⟩, s, hs⟩ := exists_real_pair x j
  have hf : IsFr (F4.ofAut f') A := ⟨fun x k => congrFun (hf'.diag x) k, hf'.entry⟩
  have hr' : A (j + 1) (x.en (j + 1)) = ofR r := (hf.entry x (j + 1)).symm.trans hr
  have hs' : A (j + 2) (x.en (j + 2)) = ofR s := (hf.entry x (j + 2)).symm.trans hs
  have n1 : j + 1 ≠ j + 2 := (by decide : ∀ j : Fin 3, j + 1 ≠ j + 2) j
  obtain ⟨f₁, B, hf₁, b1, b2⟩ := exists_flip_pair n1 r
  obtain ⟨f₂, C, hf₂, c1, c2⟩ := exists_flip_pair n1.symm s
  refine ⟨_, _, (hf₂.mul' hf₁).mul' hf, ?_, ?_⟩
  · change C (j + 1) (B (j + 1) (A (j + 1) (x.en (j + 1)))) = _
    rw [← hf.normSq_eq (j + 1), hr', b2, c1, normSq_ofR, Real.sqrt_sq_eq_abs]
  · change C (j + 2) (B (j + 2) (A (j + 2) (x.en (j + 2)))) = _
    rw [← hf.normSq_eq (j + 2), hs', b1, c2, normSq_ofR, Real.sqrt_sq_eq_abs]

/-! ### The normal form -/

/-- The three entries of the normal form of an element with the squared norms `n k` of the entries
and the real part `τ` of the product of the three entries. If the entry `0` or `1` is zero, the
three entries are `√(n k)`. Otherwise the entries `0` and `1` are `√(n 0)` and `√(n 1)`, and the
entry `2` is the complex number with the real part `τ / (√(n 0) √(n 1))`, the norm `√(n 2)` and
an imaginary part that is not negative. -/
noncomputable def nfEn (n : Fin 3 → ℝ) (τ : ℝ) : Fin 3 → Oct :=
  if n 0 = 0 ∨ n 1 = 0 then fun k => ofR √(n k)
  else ![ofR √(n 0), ofR √(n 1),
    oc ⟨τ / (√(n 0) * √(n 1)), √(n 2 - (τ / (√(n 0) * √(n 1))) ^ 2)⟩ 0]

/-- The diagonal entries, the norms of the entries and the determinant give the real part of the
product of the three entries. -/
lemma re_mul_of_nrm {x y : J} (hd : ∀ k, y.dg k = x.dg k)
    (hn : ∀ k, Oct.normSq (y.en k) = Oct.normSq (x.en k)) (h : nrm y = nrm x) :
    ((y.en 0 * y.en 1) * y.en 2).re = ((x.en 0 * x.en 1) * x.en 2).re := by
  rw [nrm, nrm] at h
  simp only [hd, hn] at h
  linarith

lemma normSq_oc' (w : ℂ) : Oct.normSq (oc w 0) = w.re ^ 2 + w.im ^ 2 := by
  simp [Oct.normSq, Quaternion.normSq_def', oc]

lemma map_ofR_of_one {A : Oct ≃ₗ[ℝ] Oct} (h1 : A 1 = 1) (r : ℝ) : A (ofR r) = ofR r := by
  have e : ofR r = r • (1 : Oct) := by rw [← ofR_one, ofR_smul, mul_one]
  rw [e, map_smul, h1]

/-- Every element is moved to its normal form by an automorphism that preserves the diagonal
entries and the norms of the entries. -/
theorem exists_normal_form (x : J) : ∃ g : F4, IsDN g ∧ ∀ k, (g x).en k =
    nfEn (fun k => Oct.normSq (x.en k)) (((x.en 0 * x.en 1) * x.en 2).re) k := by
  have hz : ofR √0 = 0 := by rw [Real.sqrt_zero, ofR_zero]
  by_cases h0 : Oct.normSq (x.en 0) = 0
  · obtain ⟨f, A, hf, a1, a2⟩ := exists_real_nonneg x 0
    refine ⟨f, hf.isDN, fun k => ?_⟩
    rw [nfEn, ite_eq_left (Or.inl h0), hf.entry]
    fin_cases k
    · change A 0 (x.en 0) = ofR √(Oct.normSq (x.en 0))
      rw [h0, hz, normSq_eq_zero' h0, map_zero]
    · exact a1
    · exact a2
  by_cases h1 : Oct.normSq (x.en 1) = 0
  · obtain ⟨f, A, hf, a1, a2⟩ := exists_real_nonneg x 1
    refine ⟨f, hf.isDN, fun k => ?_⟩
    rw [nfEn, ite_eq_left (Or.inr h1), hf.entry]
    fin_cases k
    · exact a2
    · change A 1 (x.en 1) = ofR √(Oct.normSq (x.en 1))
      rw [h1, hz, normSq_eq_zero' h1, map_zero]
    · exact a1
  -- the entries `0` and `1` are not zero
  obtain ⟨f₂, A, hf₂, a0, a1⟩ := exists_real_nonneg x 2
  change A 0 (x.en 0) = ofR √(Oct.normSq (x.en 0)) at a0
  change A 1 (x.en 1) = ofR √(Oct.normSq (x.en 1)) at a1
  obtain ⟨f₃, B, hf₃, b0, b1, b2⟩ := exists_complex (A 2 (x.en 2))
  have hd : IsDN (f₃ * f₂) := hf₃.isDN.mul hf₂.isDN
  set r0 := √(Oct.normSq (x.en 0)) with hr0
  set r1 := √(Oct.normSq (x.en 1)) with hr1
  set w := ocz (B 2 (A 2 (x.en 2))) with hw
  have e0 : ((f₃ * f₂) x).en 0 = ofR r0 := by
    rw [F4.mul_apply, hf₃.entry, hf₂.entry, a0, map_ofR_of_one b0]
  have e1 : ((f₃ * f₂) x).en 1 = ofR r1 := by
    rw [F4.mul_apply, hf₃.entry, hf₂.entry, a1, map_ofR_of_one b1]
  have e2 : ((f₃ * f₂) x).en 2 = oc w 0 := by
    rw [F4.mul_apply, hf₃.entry, hf₂.entry, hw]
    conv_lhs => rw [← oc_eta (B 2 (A 2 (x.en 2))), b2]
  have p0 : 0 < r0 := Real.sqrt_pos.2 (lt_of_le_of_ne (normSq_nonneg' _) (Ne.symm h0))
  have p1 : 0 < r1 := Real.sqrt_pos.2 (lt_of_le_of_ne (normSq_nonneg' _) (Ne.symm h1))
  -- the real part and the norm of `w`
  have hre : r0 * r1 * w.re = ((x.en 0 * x.en 1) * x.en 2).re := by
    rw [← re_mul_of_nrm (y := (f₃ * f₂) x) (hd.dg x) (hd.nsq x) (F4.nrm_map _ _), e0, e1, e2,
      ofR_mul, ofR_smul, ofR_mul, re_smul']
    rfl
  have hns : w.re ^ 2 + w.im ^ 2 = Oct.normSq (x.en 2) := by
    rw [← normSq_oc', ← e2, hd.nsq]
  have hre' : w.re = ((x.en 0 * x.en 1) * x.en 2).re / (r0 * r1) := by
    rw [← hre]; field_simp
  have him : w.im ^ 2 =
      Oct.normSq (x.en 2) - (((x.en 0 * x.en 1) * x.en 2).re / (r0 * r1)) ^ 2 := by
    rw [← hre', ← hns]; ring
  rcases le_or_gt 0 w.im with hi | hi
  · refine ⟨f₃ * f₂, hd, fun k => ?_⟩
    rw [nfEn, ite_eq_right (not_or.2 ⟨h0, h1⟩)]
    fin_cases k
    · exact e0
    · exact e1
    · refine e2.trans ?_
      change oc w 0 = oc ⟨_, _⟩ 0
      rw [← him, Real.sqrt_sq hi, ← hre']
  · refine ⟨kap * (f₃ * f₂), isDN_kap.mul hd, fun k => ?_⟩
    have hc : (fun i => conj ((0 : Fin 3 → ℂ) i)) = 0 := funext fun i => by simp
    rw [nfEn, ite_eq_right (not_or.2 ⟨h0, h1⟩), F4.mul_apply, en_kap]
    fin_cases k
    · change oc (conj (ocz (((f₃ * f₂) x).en 0))) (fun i => conj (ocv (((f₃ * f₂) x).en 0) i)) =
        ofR r0
      rw [e0, ofR_eq_oc, ocz_oc, ocv_oc, hc, Complex.conj_ofReal]
    · change oc (conj (ocz (((f₃ * f₂) x).en 1))) (fun i => conj (ocv (((f₃ * f₂) x).en 1) i)) =
        ofR r1
      rw [e1, ofR_eq_oc, ocz_oc, ocv_oc, hc, Complex.conj_ofReal]
    · change oc (conj (ocz (((f₃ * f₂) x).en 2))) (fun i => conj (ocv (((f₃ * f₂) x).en 2) i)) =
        oc ⟨_, _⟩ 0
      rw [e2, ocz_oc, ocv_oc, hc]
      congr 1
      have h3 : √(w.im ^ 2) = -w.im := by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hi]
      rw [← him, h3, ← hre']
      exact Complex.ext rfl rfl

/-! ### The words of a pair with a diagonal first element -/

lemma inner_diag' (d : Fin 3 → ℝ) (a : J) :
    ⟪diag d, a⟫ = d 0 * a.dg 0 + d 1 * a.dg 1 + d 2 * a.dg 2 := by
  rw [inner_coord]; simp [inn_zero_left, Fin.sum_univ_three]

lemma inner_sharp_diag (d : Fin 3 → ℝ) (a : J) :
    ⟪sharp (diag d), a⟫ = d 1 * d 2 * a.dg 0 + d 2 * d 0 * a.dg 1 + d 0 * d 1 * a.dg 2 := by
  rw [sharp_diag, inner_diag']; rfl

lemma inner_sharp_diag' (d : Fin 3 → ℝ) (a : J) : ⟪sharp a, diag d⟫ =
    d 0 * (a.dg 1 * a.dg 2 - Oct.normSq (a.en 0)) + d 1 * (a.dg 2 * a.dg 0 - Oct.normSq (a.en 1)) +
      d 2 * (a.dg 0 * a.dg 1 - Oct.normSq (a.en 2)) := by
  rw [real_inner_comm, inner_diag', dg_sharp, dg_sharp, dg_sharp]; rfl

lemma inner_sharp_sharp (d : Fin 3 → ℝ) (a : J) : ⟪sharp (diag d), sharp a⟫ =
    d 1 * d 2 * (a.dg 1 * a.dg 2 - Oct.normSq (a.en 0)) +
      d 2 * d 0 * (a.dg 2 * a.dg 0 - Oct.normSq (a.en 1)) +
      d 0 * d 1 * (a.dg 0 * a.dg 1 - Oct.normSq (a.en 2)) := by
  rw [inner_sharp_diag, dg_sharp, dg_sharp, dg_sharp]; rfl

/-- Three numbers with the sum zero and with two more relations for three different `d`. -/
lemma eq_zero_of_three {d : Fin 3 → ℝ} (hd : Function.Injective d) {δ : Fin 3 → ℝ}
    (h1 : δ 0 + δ 1 + δ 2 = 0) (h2 : d 0 * δ 0 + d 1 * δ 1 + d 2 * δ 2 = 0)
    (h3 : d 1 * d 2 * δ 0 + d 2 * d 0 * δ 1 + d 0 * d 1 * δ 2 = 0) (k : Fin 3) : δ k = 0 := by
  have n01 : d 0 - d 1 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have n02 : d 0 - d 2 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have n12 : d 1 - d 2 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have e0 : (d 0 - d 1) * (d 0 - d 2) * δ 0 = 0 := by
    linear_combination (-(d 0 * (d 1 + d 2))) * h1 + d 0 * h2 + h3
  have e1 : (d 0 - d 1) * (d 1 - d 2) * δ 1 = 0 := by
    linear_combination (d 1 * (d 2 + d 0)) * h1 - d 1 * h2 - h3
  have e2 : (d 0 - d 2) * (d 1 - d 2) * δ 2 = 0 := by
    linear_combination (-(d 2 * (d 0 + d 1))) * h1 + d 2 * h2 + h3
  fin_cases k
  · exact (mul_eq_zero.1 e0).resolve_left (mul_ne_zero n01 n02)
  · exact (mul_eq_zero.1 e1).resolve_left (mul_ne_zero n01 n12)
  · exact (mul_eq_zero.1 e2).resolve_left (mul_ne_zero n02 n12)

/-- The ten words separate the pairs with the same diagonal first element with three different
eigenvalues. -/
lemma diag_separate {d : Fin 3 → ℝ} (hd : Function.Injective d) {a a' : J}
    (h : pairWords (diag d, a) = pairWords (diag d, a')) :
    ∃ g : F4, g (diag d) = diag d ∧ g a = a' := by
  have t : tr a = tr a' := congrFun h (Sum.inl 0)
  have s : sig a = sig a' := congrFun h (Sum.inl 1)
  have n : nrm a = nrm a' := congrFun h (Sum.inl 2)
  have i1 : ⟪diag d, a⟫ = ⟪diag d, a'⟫ := congrFun h (Sum.inr 3)
  have i2 : dN (diag d) (diag d) a = dN (diag d) (diag d) a' := congrFun h (Sum.inr 4)
  have i3 : dN (diag d) a a = dN (diag d) a' a' := congrFun h (Sum.inr 5)
  have i4 : ⟪sharp (diag d), sharp a⟫ = ⟪sharp (diag d), sharp a'⟫ := congrFun h (Sum.inr 6)
  rw [inner_diag', inner_diag'] at i1
  rw [dN_left, dN_left, inner_sharp_diag, inner_sharp_diag] at i2
  rw [dN_right, dN_right, inner_sharp_diag', inner_sharp_diag'] at i3
  rw [inner_sharp_sharp, inner_sharp_sharp] at i4
  -- the diagonal entries
  have hdg : ∀ k, a'.dg k = a.dg k := fun k => by
    have := eq_zero_of_three hd (δ := fun k => a'.dg k - a.dg k)
      (by rw [tr_eq, tr_eq] at t; linarith) (by linarith) (by linarith) k
    exact sub_eq_zero.1 this
  -- the norms of the entries
  rw [sig, sig, tr_mul_self, tr_mul_self, ← t] at s
  simp only [Fin.sum_univ_three] at s
  simp only [hdg] at s i3 i4
  have hn : ∀ k, Oct.normSq (a'.en k) = Oct.normSq (a.en k) := fun k => by
    have := eq_zero_of_three hd (δ := fun k => Oct.normSq (a'.en k) - Oct.normSq (a.en k))
      (by linarith) (by linarith) (by linarith) k
    exact sub_eq_zero.1 this
  -- the normal forms
  have hτ := re_mul_of_nrm hdg hn n.symm
  obtain ⟨g, hg, hge⟩ := exists_normal_form a
  obtain ⟨g', hg', hge'⟩ := exists_normal_form a'
  have e : g a = g' a' := by
    refine J.ext (fun k => by rw [hg.dg, hg'.dg, hdg]) fun k => ?_
    rw [hge, hge', hτ]
    simp only [hn]
  refine ⟨g'⁻¹ * g, ?_, ?_⟩
  · rw [F4.mul_apply, hg.map_diag]
    conv_lhs => rw [← hg'.map_diag d]
    exact F4.inv_apply g' _
  · rw [F4.mul_apply, e, F4.inv_apply]

/-! ### The separation of the orbits -/

lemma sig_diag (d : Fin 3 → ℝ) : sig (diag d) = d 0 * d 1 + d 0 * d 2 + d 1 * d 2 := by
  rw [sig, diag_mul_diag, tr_diag, tr_diag]
  simp only [Fin.sum_univ_three, Pi.mul_apply]
  ring

/-- A diagonal element `p` for which `e, p, p²` are linearly independent has three different
eigenvalues. -/
lemma injective_of_indep {d : Fin 3 → ℝ}
    (h : LinearIndependent ℝ ![1, diag d, diag d * diag d]) : Function.Injective d := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, ∀ m : Fin 3, m = i ∨ m = j ∨ m = k :=
    (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ m : Fin 3, m = i ∨ m = j ∨ m = k) i j hne
  have h1 := Fintype.linearIndependent_iff.1 h ![d i * d k, -(d i + d k), 1] (by
    rw [Fin.sum_univ_three]
    change (d i * d k) • (1 : J) + (-(d i + d k)) • diag d + (1 : ℝ) • (diag d * diag d) = 0
    refine J.ext (fun m => ?_) fun m => ?_
    · simp only [J.dg_add, J.dg_smul, J.dg_one, dg_diag, diag_mul_diag, Pi.mul_apply, dg_zero]
      rcases hk m with rfl | rfl | rfl
      · ring
      · rw [← hij]; ring
      · ring
    · simp [diag_mul_diag]) 2
  exact one_ne_zero h1

/-- **Remark 6.5**, for the pairs whose first element has three different eigenvalues: the ten
pair words separate the orbits of `F₄`. If `e, p, p²` are linearly independent and the pairs
`(p, q)` and `(p', q')` have the same ten words, then an automorphism maps `(p, q)` to
`(p', q')`. -/
theorem pairWords_separate {p q p' q' : J} (hp : LinearIndependent ℝ ![1, p, p * p])
    (h : pairWords (p, q) = pairWords (p', q')) : ∃ g : F4, g p = p' ∧ g q = q' := by
  obtain ⟨g₁, d, hd⟩ := exists_diag p
  obtain ⟨g₂, d', hd'⟩ := exists_diag p'
  -- the eigenvalues of `p` are different
  have hinj : Function.Injective d := by
    refine injective_of_indep ?_
    have h1 := (g₁.1.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.2 g₁.1.injective)).2 hp
    convert h1 using 1
    funext i
    fin_cases i
    · exact (F4.map_one g₁).symm
    · exact hd.symm
    · change diag d * diag d = g₁ (p * p)
      rw [F4.map_mul, hd]
  -- `p'` has the same eigenvalues
  have t : tr p = tr p' := congrFun h (Sum.inr 0)
  have s : sig p = sig p' := congrFun h (Sum.inr 1)
  have n : nrm p = nrm p' := congrFun h (Sum.inr 2)
  rw [← F4.tr_map g₁, ← F4.tr_map g₂ p', hd, hd', tr_diag, tr_diag, Fin.sum_univ_three,
    Fin.sum_univ_three] at t
  rw [← F4.sig_map g₁, ← F4.sig_map g₂ p', hd, hd', sig_diag, sig_diag] at s
  rw [← F4.nrm_map g₁, ← F4.nrm_map g₂ p', hd, hd', nrm_diag, nrm_diag, Fin.prod_univ_three,
    Fin.prod_univ_three] at n
  have hroot : ∀ i, ∃ j, d' j = d i := fun i => by
    have h1 : (d i - d' 0) * (d i - d' 1) * (d i - d' 2) =
        (d i - d 0) * (d i - d 1) * (d i - d 2) := by
      linear_combination d i ^ 2 * t - d i * s + n
    have h2 : (d i - d 0) * (d i - d 1) * (d i - d 2) = 0 := by
      fin_cases i <;> simp
    rw [h2] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact ⟨0, (sub_eq_zero.1 h4).symm⟩
      · exact ⟨1, (sub_eq_zero.1 h4).symm⟩
    · exact ⟨2, (sub_eq_zero.1 h3).symm⟩
  choose τ hτ using hroot
  have hτi : Function.Injective τ := fun i j e => hinj (by rw [← hτ i, ← hτ j, e])
  obtain ⟨f, hf⟩ := exists_perm (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi))
  have hd'' : (f * g₂) p' = diag d := by
    rw [F4.mul_apply, hd', hf]
    congr 1
    funext i
    exact hτ i
  -- the diagonal case
  have h2 : pairWords (diag d, g₁ q) = pairWords (diag d, (f * g₂) q') := by
    have e1 : pairWords (g₁ p, g₁ q) = pairWords (p, q) := funext fun i => by
      rcases i with i | i
      exacts [congrFun (w3_map g₁ _) i, congrFun (w7_map g₁ _ _) i]
    have e2 : pairWords ((f * g₂) p', (f * g₂) q') = pairWords (p', q') := funext fun i => by
      rcases i with i | i
      exacts [congrFun (w3_map (f * g₂) _) i, congrFun (w7_map (f * g₂) _ _) i]
    calc pairWords (diag d, g₁ q) = pairWords (g₁ p, g₁ q) := by rw [hd]
      _ = pairWords (p', q') := by rw [e1, h]
      _ = pairWords (diag d, (f * g₂) q') := by rw [← e2, hd'']
  obtain ⟨g, hg1, hg2⟩ := diag_separate hinj h2
  refine ⟨(f * g₂)⁻¹ * g * g₁, ?_, ?_⟩
  · rw [F4.mul_apply, F4.mul_apply, hd, hg1, ← hd'', F4.inv_apply]
  · rw [F4.mul_apply, F4.mul_apply, hg2, F4.inv_apply]

/-- The ten words of the pair `(q, p)` are the ten words of the pair `(p, q)` in another order. -/
lemma pairWords_swap {p q p' q' : J} (h : pairWords (p, q) = pairWords (p', q')) :
    pairWords (q, p) = pairWords (q', p') := by
  have a := fun i => congrFun h (Sum.inl i)
  have b := fun i => congrFun h (Sum.inr i)
  funext i
  rcases i with i | i
  · fin_cases i
    exacts [b 0, b 1, b 2]
  · fin_cases i
    · exact a 0
    · exact a 1
    · exact a 2
    · change ⟪q, p⟫ = ⟪q', p'⟫
      rw [real_inner_comm p q, real_inner_comm p' q']
      exact b 3
    · change dN q q p = dN q' q' p'
      rw [dN_left, dN_left, ← dN_right, ← dN_right]
      exact b 5
    · change dN q p p = dN q' p' p'
      rw [dN_right, dN_right, ← dN_left, ← dN_left]
      exact b 4
    · change ⟪sharp q, sharp p⟫ = ⟪sharp q', sharp p'⟫
      rw [real_inner_comm (sharp p) (sharp q), real_inner_comm (sharp p') (sharp q')]
      exact b 6

/-- **Remark 6.5**, for the pairs whose second element has three different eigenvalues: if
`e, q, q²` are linearly independent and the pairs `(p, q)` and `(p', q')` have the same ten words,
then an automorphism maps `(p, q)` to `(p', q')`. -/
theorem pairWords_separate' {p q p' q' : J} (hq : LinearIndependent ℝ ![1, q, q * q])
    (h : pairWords (p, q) = pairWords (p', q')) : ∃ g : F4, g p = p' ∧ g q = q' := by
  obtain ⟨g, h1, h2⟩ := pairWords_separate hq (pairWords_swap h)
  exact ⟨g, h2, h1⟩

/-- The ten pair words separate the orbit of a pair whose first element has three different
eigenvalues from every other orbit. -/
theorem pairWords_eq_iff {x : J × J} (hx : LinearIndependent ℝ ![1, x.1, x.1 * x.1])
    (x' : J × J) : pairWords x' = pairWords x ↔ ∃ g : F4, x' = (g x.1, g x.2) := by
  constructor
  · intro h
    obtain ⟨g, h1, h2⟩ := pairWords_separate (q := x.2) (p' := x'.1) (q' := x'.2) hx h.symm
    exact ⟨g, Prod.ext h1.symm h2.symm⟩
  · rintro ⟨g, rfl⟩
    funext i
    rcases i with i | i
    exacts [congrFun (w3_map g _) i, congrFun (w7_map g _ _) i]

variable {q K : J}

lemma IsGeneric.indep (h : IsGeneric q K) : LinearIndependent ℝ ![1, q, q * q] := by
  have h1 := h.comp (Fin.castLE (by norm_num : 3 ≤ 9)) (Fin.castLE_injective _)
  convert h1 using 1
  funext i
  fin_cases i <;> rfl

/-- **Remark 6.5** on the generic pairs: a pair has the same ten words as a generic pair `(q, K)`
exactly if it lies in the orbit of `(q, K)`. -/
theorem IsGeneric.pairWords_eq_iff (h : IsGeneric q K) (p : J × J) :
    pairWords p = pairWords (q, K) ↔ ∃ g : F4, p = (g q, g K) :=
  AlbertPairChannels.pairWords_eq_iff (x := (q, K)) h.indep p

/-- **Corollary 6.36**, the fiber of `Φ = (I₁₀, 𝒰)` through a generic pair: a pair has the same
ten invariants and the same compact factor as `(q, K)` exactly if it is `(g q, g K)` for an
automorphism `g` that commutes with `𝒰(q, K)`. With `fiberEquiv` the fiber is the coset space
`Z(𝒰)/H`. -/
theorem combined_fiber_words (h : IsGeneric q K) (p : J × J) :
    (pairWords p = pairWords (q, K) ∧ Uc p.1 p.2 = Uc q K) ↔
      ∃ g ∈ Subgroup.centralizer {Uc q K}, p = (g q, g K) := by
  rw [h.pairWords_eq_iff, combined_fiber]

end AlbertPairChannels
