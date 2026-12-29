/-
"How many points can a rotation separate?", the stabilisers that are used in Lemma 10.3 (Trace at a
fixed overlap) for `K = 𝕆`.

* The automorphisms of `H₃(𝕆)` that fix `E₁₁`, `E₂₂` and `E₃₃` act on the three entries by triples
  of orthogonal maps of the octonions. The triples of multiplications by a unit octonion are
  written down; they suffice to make the entries of a given idempotent real.
* With a rotation in the coordinates `2, 3` this gives the transitivity statements of the proof:
  every idempotent is moved to `r_φ E₁₁` by an automorphism that fixes `E₁₁`.
-/
import RotationSeparation.Reference
import RotationSeparation.Triality

namespace RotationSeparation

open Quaternion Oct Finset

/-! ### Matrices with given entries -/

lemma lit_add (d d' : Fin 3 → ℝ) (o o' : Fin 3 → Oct) :
    lit d o + lit d' o' = lit (d + d') (o + o') := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [lit, ofR_add]

lemma lit_smul (r : ℝ) (d : Fin 3 → ℝ) (o : Fin 3 → Oct) :
    r • lit d o = lit (r • d) (r • o) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [lit, ofR_smul, oct_star_smul]

/-- The element of `H₃(𝕆)` with the diagonal `d` and the entries `o`. -/
noncomputable def lO (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : H3 .O :=
  ⟨lit d o, lit_herm d o, fun _ _ => trivial⟩

/-- The entry opposite to `k`. -/
def en (x : H3 .O) (k : Fin 3) : Oct := x.1 (k + 1) (k + 2)

lemma dg_lO (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : dg (lO d o).1 = d := dg_lit d o
lemma en_lO (d : Fin 3 → ℝ) (o : Fin 3 → Oct) (k : Fin 3) : en (lO d o) k = o k := lit_entry d o k
lemma lO_eq (x : H3 .O) : lO (dg x.1) (en x) = x := Subtype.ext (lit_eq x.2.1)
lemma ext_lO {x y : H3 .O} (h1 : dg x.1 = dg y.1) (h2 : ∀ k, en x k = en y k) : x = y := by
  rw [← lO_eq x, ← lO_eq y, h1, funext h2]
lemma lO_add (d d' : Fin 3 → ℝ) (o o' : Fin 3 → Oct) :
    lO d o + lO d' o' = lO (d + d') (o + o') := Subtype.ext (lit_add d d' o o')
lemma lO_smul (r : ℝ) (d : Fin 3 → ℝ) (o : Fin 3 → Oct) :
    r • lO d o = lO (r • d) (r • o) := Subtype.ext (lit_smul r d o)
lemma en_add (x y : H3 .O) (k : Fin 3) : en (x + y) k = en x k + en y k := rfl
lemma en_smul (r : ℝ) (x : H3 .O) (k : Fin 3) : en (r • x) k = r • en x k := rfl
lemma Jm_self_lO (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : Jm (lO d o) (lO d o) =
    lO (fun k => d k ^ 2 + Oct.normSq (o (k + 1)) + Oct.normSq (o (k + 2)))
      (fun k => (d (k + 1) + d (k + 2)) • o k + star (o (k + 1) * o (k + 2))) :=
  Subtype.ext ((jmul_self _).trans (sq_lit d o))

lemma Jm_polar (x y : H3 .O) :
    Jm x y = (1 / 2 : ℝ) • (Jm (x + y) (x + y) + (-1 : ℝ) • Jm x x + (-1 : ℝ) • Jm y y) := by
  refine Subtype.ext ?_
  change jmul x.1 y.1 = (1 / 2 : ℝ) • (jmul (x.1 + y.1) (x.1 + y.1) + (-1 : ℝ) • jmul x.1 x.1 +
    (-1 : ℝ) • jmul y.1 y.1)
  rw [jmul_self, jmul_self, jmul_self]; exact jmul_polar _ _

/-! ### Automorphisms that act on each entry -/

/-- The automorphism `f` keeps the diagonal and acts on the entry opposite to `k` by `A k`. -/
structure IsDg (f : AutJ .O) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)) : Prop where
  diag : ∀ x, dg (f x).1 = dg x.1
  entry : ∀ x k, en (f x) k = A k (en x k)

lemma IsDg.mul {f g : AutJ .O} {A B : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hf : IsDg f A) (hg : IsDg g B) :
    IsDg (f * g) (fun k => A k * B k) :=
  ⟨fun x => (hf.diag (g x)).trans (hg.diag x),
    fun x k => (hf.entry (g x) k).trans (congrArg (A k) (hg.entry x k))⟩

lemma IsDg.inv {f : AutJ .O} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hf : IsDg f A) :
    IsDg f⁻¹ (fun k => (A k)⁻¹) := by
  constructor
  · intro x; rw [← hf.diag (f⁻¹ x), AutJ.apply_inv]
  · intro x k
    change _ = (A k).symm (en x k)
    rw [LinearEquiv.eq_symm_apply, ← hf.entry, AutJ.apply_inv]

/-- Three orthogonal maps with the relation of a triple define an automorphism of `H₃(𝕆)`. -/
lemma exists_of_triple (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)) (hn : ∀ k x, Oct.normSq (A k x) = Oct.normSq x)
    (ht : ∀ k x y, star (A (k + 1) x * A (k + 2) y) = A k (star (x * y))) :
    ∃ f : AutJ .O, IsDg f A := by
  let M : (Fin 3 → (Oct ≃ₗ[ℝ] Oct)) → H3 .O →ₗ[ℝ] H3 .O := fun A =>
    { toFun := fun x => lO (dg x.1) fun k => A k (en x k)
      map_add' := fun x y => by
        rw [lO_add]
        refine ext_lO ?_ fun k => ?_
        · rw [dg_lO, dg_lO]; exact funext fun i => dg_add _ _ i
        · rw [en_lO, en_lO, en_add, map_add]; rfl
      map_smul' := fun r x => by
        rw [RingHom.id_apply, lO_smul]
        refine ext_lO ?_ fun k => ?_
        · rw [dg_lO, dg_lO]; exact funext fun i => dg_smul _ _ i
        · rw [en_lO, en_lO, en_smul, map_smul]; rfl }
  have hM : ∀ A x, M A x = lO (dg x.1) fun k => A k (en x k) := fun _ _ => rfl
  let e : H3 .O ≃ₗ[ℝ] H3 .O := LinearEquiv.ofLinearMap (M A) (M fun k => (A k).symm)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, hM, hM]
      refine ext_lO (by rw [dg_lO, dg_lO]; rfl) fun k => ?_
      rw [en_lO, en_lO, LinearEquiv.apply_symm_apply]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, hM, hM]
      refine ext_lO (by rw [dg_lO, dg_lO]; rfl) fun k => ?_
      rw [en_lO, en_lO, LinearEquiv.symm_apply_apply]; rfl)
  have hsq : ∀ x, M A (Jm x x) = Jm (M A x) (M A x) := fun x => by
    conv_lhs => rw [← lO_eq x, Jm_self_lO, hM]
    rw [hM, Jm_self_lO]
    refine ext_lO ?_ fun k => ?_
    · rw [dg_lO, dg_lO, dg_lO]; funext k; rw [hn, hn]
    · rw [en_lO, en_lO, en_lO, map_add, map_smul, ht]
  refine ⟨⟨e, fun x y => ?_⟩, fun x => dg_lO _ _, fun x k => en_lO _ _ k⟩
  change M A (Jm x y) = Jm (M A x) (M A y)
  rw [Jm_polar, map_smul, map_add, map_add, map_smul, map_smul, hsq, hsq, hsq, map_add, ← Jm_polar]

/-- The triple of multiplications by a unit octonion `u`: `z ↦ (ū z) ū` on the entry opposite to
`j`, `z ↦ u z` on the next entry and `z ↦ z u` on the last. -/
lemma exists_mult (u : Oct) (hu : Oct.normSq u = 1) (j : Fin 3) :
    ∃ (f : AutJ .O) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsDg f A ∧
      (∀ z, A j z = (star u * z) * star u) ∧ (∀ z, A (j + 1) z = u * z) ∧
      ∀ z, A (j + 2) z = z * u := by
  have hu' : Oct.normSq (star u) = 1 := by rw [normSq_star, hu]
  set S : Oct ≃ₗ[ℝ] Oct := Rm (star u) hu' * Lm (star u) hu' with hS
  have hSa : ∀ z, S z = (star u * z) * star u := fun _ => rfl
  have hLa : ∀ z, Lm u hu z = u * z := fun _ => rfl
  have hRa : ∀ z, Rm u hu z = z * u := fun _ => rfl
  let A : Fin 3 → (Oct ≃ₗ[ℝ] Oct) := fun k =>
    if k = j then S else if k = j + 1 then Lm u hu else Rm u hu
  have n1 : j + 1 ≠ j := (by decide : ∀ k : Fin 3, k + 1 ≠ k) j
  have n2 : j + 2 ≠ j := (by decide : ∀ k : Fin 3, k + 2 ≠ k) j
  have n3 : j + 2 ≠ j + 1 := (by decide : ∀ k : Fin 3, k + 2 ≠ k + 1) j
  have a0 : A j = S := ite_eq_left rfl
  have a1 : A (j + 1) = Lm u hu := (ite_eq_right n1).trans (ite_eq_left rfl)
  have a2 : A (j + 2) = Rm u hu := (ite_eq_right n2).trans (ite_eq_right n3)
  have h3 : ∀ k, k = j ∨ k = j + 1 ∨ k = j + 2 :=
    (by decide : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2) j
  have e1 : j + 1 + 1 = j + 2 := (by decide : ∀ k : Fin 3, k + 1 + 1 = k + 2) j
  have e2 : j + 1 + 2 = j := (by decide : ∀ k : Fin 3, k + 1 + 2 = k) j
  have e3 : j + 2 + 1 = j := (by decide : ∀ k : Fin 3, k + 2 + 1 = k) j
  have e4 : j + 2 + 2 = j + 1 := (by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1) j
  obtain ⟨f, hf⟩ := exists_of_triple A (fun k x => by
    rcases h3 k with rfl | rfl | rfl
    · rw [a0, hSa, normSq_mul, normSq_mul, hu', one_mul, mul_one]
    · rw [a1, hLa, normSq_mul, hu, one_mul]
    · rw [a2, hRa, normSq_mul, hu, mul_one]) (fun k x y => by
    rcases h3 k with rfl | rfl | rfl
    · rw [a0, a1, a2, hSa, hLa, hRa, moufang, star_mul, star_mul, ← flexible]
    · rw [e1, e2, a0, a1, a2, hSa, hLa, hRa, ← moufang_right, mul_star_cancel, hu, one_smul,
        star_mul, star_star]
    · rw [e3, e4, a0, a1, a2, hSa, hLa, hRa, ← moufang_left, star_mul_cancel, hu, one_smul,
        star_mul, star_star])
  exact ⟨f, A, hf, fun z => by rw [a0, hSa], fun z => by rw [a1, hLa], fun z => by rw [a2, hRa]⟩

/-! ### Real entries -/

lemma ofR_one : ofR 1 = 1 := by ext1 <;> simp

/-- A unit octonion that makes `z` real. -/
lemma exists_unit_real (z : Oct) : ∃ u : Oct, Oct.normSq u = 1 ∧ (∃ r, u * z = ofR r) ∧
    (z.re = 0 → z ≠ 0 → u.re = 0) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp [Oct.normSq], ⟨0, by rw [hz, mul_zero, ofR_zero]⟩, fun _ h => absurd hz h⟩
  · have h0 : 0 ≤ Oct.normSq z :=
      add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg
    have h1 : Oct.normSq z ≠ 0 := fun h => hz (by
      have h2 := Quaternion.normSq_nonneg (a := z.fst)
      have h3 := Quaternion.normSq_nonneg (a := z.snd)
      rw [Oct.normSq] at h
      exact Oct.ext (Quaternion.normSq_eq_zero.1 (by linarith))
        (Quaternion.normSq_eq_zero.1 (by linarith)))
    have hs : √(Oct.normSq z) ^ 2 = Oct.normSq z := Real.sq_sqrt h0
    have hs0 : √(Oct.normSq z) ≠ 0 := fun h => h1 (by rw [← hs, h]; norm_num)
    refine ⟨(√(Oct.normSq z))⁻¹ • star z, ?_, ⟨(√(Oct.normSq z))⁻¹ * Oct.normSq z, ?_⟩,
      fun h _ => ?_⟩
    · have : ∀ (r : ℝ) (x : Oct), Oct.normSq (r • x) = r ^ 2 * Oct.normSq x := fun r x => by
        simp only [Oct.normSq, fst_smul, snd_smul, Quaternion.normSq_smul]; ring
      rw [this, normSq_star, inv_pow, hs, inv_mul_cancel₀ h1]
    · rw [smul_mul_oct, star_mul_self', ofR_smul]
    · rw [re_smul_oct, re_star_oct, h, mul_zero]

/-- There is an imaginary unit `v` for which `v y` is imaginary. -/
lemma exists_imag_unit (y : Oct) : ∃ v : Oct, Oct.normSq v = 1 ∧ v.re = 0 ∧ (v * y).re = 0 := by
  obtain ⟨p, q, h1, h2⟩ : ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ p * y.fst.imI + q * y.fst.imJ = 0 := by
    by_cases h : y.fst.imI ^ 2 + y.fst.imJ ^ 2 = 0
    · refine ⟨1, 0, by norm_num, ?_⟩
      have : y.fst.imI = 0 := by nlinarith [sq_nonneg y.fst.imI, sq_nonneg y.fst.imJ]
      rw [this]; ring
    · have h0 : 0 ≤ y.fst.imI ^ 2 + y.fst.imJ ^ 2 := by positivity
      have hs := Real.sq_sqrt h0
      have hs0 : √(y.fst.imI ^ 2 + y.fst.imJ ^ 2) ≠ 0 := fun h' => h (by rw [← hs, h']; norm_num)
      refine ⟨y.fst.imJ / √(y.fst.imI ^ 2 + y.fst.imJ ^ 2),
        -y.fst.imI / √(y.fst.imI ^ 2 + y.fst.imJ ^ 2), ?_, ?_⟩
      · rw [div_pow, div_pow, hs, ← add_div, neg_sq, add_comm, div_self h]
      · field_simp; ring
  refine ⟨Oct.mk ⟨0, p, q, 0⟩ 0, ?_, rfl, ?_⟩
  · simp only [Oct.normSq, fst_mk, snd_mk, Quaternion.normSq_def', map_zero]
    linarith
  · simp only [Oct.re_def, fst_mul, fst_mk, snd_mk, Quaternion.re_sub, Quaternion.re_mul,
      mul_zero, Quaternion.re_zero]
    linarith

lemma star_of_re {v : Oct} (h : v.re = 0) : star v = -v := by
  ext1
  · rw [fst_star, fst_neg, Quaternion.star_eq_neg.2 h]
  · simp

/-- An automorphism that acts on each entry makes two entries real. -/
lemma exists_real_pair (x : H3 .O) (j : Fin 3) :
    ∃ (f : AutJ .O) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsDg f A ∧
      (∃ r, en (f x) (j + 1) = ofR r) ∧ ∃ r, en (f x) (j + 2) = ofR r := by
  have e1 : j + 1 + 1 = j + 2 := (by decide : ∀ k : Fin 3, k + 1 + 1 = k + 2) j
  -- an imaginary unit keeps a real entry real
  have himag : ∀ (y : H3 .O) (v : Oct), Oct.normSq v = 1 → v.re = 0 →
      (∃ r, en y (j + 1) = ofR r) → ∃ (f : AutJ .O) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsDg f A ∧
        (∃ r, en (f y) (j + 1) = ofR r) ∧ en (f y) (j + 2) = v * en y (j + 2) := by
    rintro y v hv hv0 ⟨r, hr⟩
    obtain ⟨f, A, hf, h1, h2, -⟩ := exists_mult v hv (j + 1)
    refine ⟨f, A, hf, ⟨-r, ?_⟩, ?_⟩
    · have h3 : v * star v = 1 := by rw [mul_star_self', hv, ofR_one]
      have h4 : star v * star v = -1 := by
        nth_rw 1 [star_of_re hv0]
        rw [neg_mul, h3]
      have h5 : (-1 : Oct) = ofR (-1) := by ext1 <;> simp
      rw [hf.entry, h1, hr, mul_ofR, smul_mul_oct, h4, h5, ofR_smul, mul_neg_one]
    · rw [← e1, hf.entry, h2]
  obtain ⟨u, hu, ⟨r, hr⟩, -⟩ := exists_unit_real (en x (j + 1))
  obtain ⟨f, A, hf, -, h2, -⟩ := exists_mult u hu j
  have h3 : en (f x) (j + 1) = ofR r := by rw [hf.entry, h2, hr]
  obtain ⟨v, hv, hv0, hv1⟩ := exists_imag_unit (en (f x) (j + 2))
  obtain ⟨g, B, hg, h4, h5⟩ := himag (f x) v hv hv0 ⟨r, h3⟩
  by_cases h0 : en (g (f x)) (j + 2) = 0
  · exact ⟨g * f, _, hg.mul hf, h4, 0, by rw [ofR_zero]; exact h0⟩
  · obtain ⟨w, hw, ⟨s, hs⟩, hw0⟩ := exists_unit_real (en (g (f x)) (j + 2))
    obtain ⟨h, C, hh, h6, h7⟩ := himag (g (f x)) w hw (hw0 (by rw [h5]; exact hv1) h0) h4
    exact ⟨h * (g * f), _, hh.mul (hg.mul hf), h6, s, h7.trans hs⟩

/-- An automorphism that acts on each entry makes a primitive idempotent real:
`f q = v vᵀ` with a unit vector `v` of `ℝ³`. -/
lemma exists_real {q : H3 .O} (hq : IsPrimIdem q) :
    ∃ (f : AutJ .O) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsDg f A ∧
      ∃ v : Fin 3 → ℝ, ∑ i, v i ^ 2 = 1 ∧ f q = vvT .O v := by
  obtain ⟨h0, h1, -⟩ := hq.normSq_entry
  obtain ⟨j, hj⟩ : ∃ j, 0 < dg q.1 j := by
    by_contra hc
    push Not at hc
    have := sum_nonpos fun i (_ : i ∈ univ) => hc i
    rw [h1] at this; linarith
  obtain ⟨f, A, hf, ⟨r, hr⟩, s, hs⟩ := exists_real_pair q j
  refine ⟨f, A, hf, ?_⟩
  have hp := hq.map f
  set p := f q with hpq
  have hd : ∀ i, dg p.1 i = dg q.1 i := fun i => by rw [hpq, hf.diag]
  obtain ⟨-, k1, k2⟩ := hp.normSq_entry
  have k2 : ∀ k, Oct.normSq (en p k) = dg p.1 (k + 1) * dg p.1 (k + 2) := k2
  have k3 : ∀ k, en p k = (dg p.1 (k + 1) + dg p.1 (k + 2)) • en p k +
      star (en p (k + 1) * en p (k + 2)) := fun k => by
    have h := hp.1
    conv_lhs at h => rw [← lO_eq p, Jm_self_lO]
    have := congrArg (fun x => en x k) h
    simp only [en_lO] at this
    exact this.symm
  have hnr : ∀ r, Oct.normSq (ofR r) = r ^ 2 := fun r => by
    simp [Oct.normSq, Quaternion.normSq_coe]
  set d := dg p.1 with hdd
  have hj' : 0 < d j := by rw [hd]; exact hj
  have e : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by
    decide
  obtain ⟨e1, e2, e3, e4⟩ := e j
  have hsum : d j + d (j + 1) + d (j + 2) = 1 := by
    rw [← k1, Fin.sum_univ_three]
    fin_cases j <;> simp <;> ring
  have hr2 : r ^ 2 = d (j + 2) * d j := by
    have := k2 (j + 1); rw [e1, e2] at this; rw [← this, hr, hnr]
  have hs2 : s ^ 2 = d j * d (j + 1) := by
    have := k2 (j + 2); rw [e3, e4] at this; rw [← this, hs, hnr]
  have hj3 : en p j = ofR (r * s / d j) := by
    have h := k3 j
    rw [hr, hs, ofR_mul, ofR_smul, star_ofR] at h
    have h' : (1 - (d (j + 1) + d (j + 2))) • en p j = ofR (r * s) := by
      rw [sub_smul, one_smul]; nth_rw 1 [h]; abel
    rw [show 1 - (d (j + 1) + d (j + 2)) = d j by linarith] at h'
    rw [div_eq_inv_mul, ← ofR_smul, ← h', smul_smul, inv_mul_cancel₀ hj'.ne', one_smul]
  have hq0 : √(d j) ≠ 0 := (Real.sqrt_pos.2 hj').ne'
  have hq2 : √(d j) ^ 2 = d j := Real.sq_sqrt hj'.le
  let v : Fin 3 → ℝ := fun k =>
    if k = j then √(d j) else if k = j + 1 then s / √(d j) else r / √(d j)
  have n1 : j + 1 ≠ j := (by decide : ∀ k : Fin 3, k + 1 ≠ k) j
  have n2 : j + 2 ≠ j := (by decide : ∀ k : Fin 3, k + 2 ≠ k) j
  have n3 : j + 2 ≠ j + 1 := (by decide : ∀ k : Fin 3, k + 2 ≠ k + 1) j
  have a0 : v j = √(d j) := ite_eq_left rfl
  have a1 : v (j + 1) = s / √(d j) := (ite_eq_right n1).trans (ite_eq_left rfl)
  have a2 : v (j + 2) = r / √(d j) := (ite_eq_right n2).trans (ite_eq_right n3)
  have h3 : ∀ k, k = j ∨ k = j + 1 ∨ k = j + 2 :=
    (by decide : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2) j
  have hv : ∀ i, v i ^ 2 = d i := fun i => by
    rcases h3 i with rfl | rfl | rfl
    · rw [a0, hq2]
    · rw [a1, div_pow, hq2, hs2, mul_div_cancel_left₀ _ hj'.ne']
    · rw [a2, div_pow, hq2, hr2, mul_div_cancel_right₀ _ hj'.ne']
  refine ⟨v, by rw [sum_congr rfl fun i _ => hv i]; exact k1, ext_lO ?_ fun k => ?_⟩
  · rw [vvT_val, dg_lit]; exact funext fun i => (hv i).symm
  · have : en (vvT .O v) k = ofR (v (k + 1) * v (k + 2)) := by
      rw [en, vvT_val, lit_entry]
    rw [this]
    rcases h3 k with rfl | rfl | rfl
    · rw [hj3, a1, a2]; congr 1; rw [div_mul_div_comm, ← sq, hq2]; ring
    · rw [hr, e1, e2, a0, a2]; congr 1; field_simp
    · rw [hs, e3, e4, a0, a1]; congr 1; field_simp

/-! ### Rotations in the coordinates `2, 3` and the orbit of `E₁₁` -/

lemma vvT_realM (v : Fin 3 → ℝ) : (vvT .O v).1 = realM (Matrix.vecMulVec v v) := by
  rw [vvT_val]
  refine Matrix.ext fun i j => ?_
  rw [realM, Matrix.map_apply, Matrix.vecMulVec_apply]
  have hs : ∀ a b : ℝ, star (ofR (a * b)) = ofR (b * a) := fun a b => by
    rw [star_ofR, mul_comm]
  fin_cases i <;> fin_cases j
  · exact congrArg ofR (sq _)
  · rfl
  · exact hs _ _
  · exact hs _ _
  · exact congrArg ofR (sq _)
  · rfl
  · rfl
  · exact hs _ _
  · exact congrArg ofR (sq _)

/-- `A (v vᵀ) Aᵀ = (A v)(A v)ᵀ`. -/
lemma conjR_vvT (A : Matrix.orthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    conjR .O A (vvT .O v) = vvT .O (A.1.mulVec v) := by
  refine Subtype.ext ?_
  rw [conjR_apply, vvT_realM, vvT_realM, rotR, realM_mul, realM_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- The rotation of `ℝ³` by the angle `θ` in the coordinates `2, 3`. -/
noncomputable def Smat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, Real.sin θ; 0, -Real.sin θ, Real.cos θ]

/-- `Smat θ` as an element of the orthogonal group. -/
noncomputable def Sorth (θ : ℝ) : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Smat θ, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
    change Smat θ * (Smat θ).transpose = 1
    have h := Real.cos_sq_add_sin_sq θ
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Smat] <;> linarith)⟩

lemma en_unitD (i k : Fin 3) : en (unitD .O i) k = 0 := by
  have h : (unitD .O i).1 = lit (Pi.single i 1) fun _ => oct fun _ => 0 := rfl
  rw [en, h, lit_entry]; exact oct_zero

/-- `E_ii` as a real projection. -/
lemma unitD_eq (i : Fin 3) : unitD .O i = vvT .O (Pi.single i 1) := by
  refine ext_lO ?_ fun k => ?_
  · rw [vvT_val, dg_lit]
    change dg (bld _ _) = _
    rw [dg_bld]; funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · have h3 : (Pi.single i 1 : Fin 3 → ℝ) (k + 1) * (Pi.single i 1 : Fin 3 → ℝ) (k + 2) = 0 := by
      fin_cases i <;> fin_cases k <;> simp
    rw [en_unitD, en, vvT_val, lit_entry, h3, ofR_zero]

lemma IsDg.map_unitD {f : AutJ .O} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hf : IsDg f A) (i : Fin 3) :
    f (unitD .O i) = unitD .O i :=
  ext_lO (hf.diag _) fun k => by rw [hf.entry, en_unitD, map_zero]

/-- The rotation in the coordinates `2, 3` that moves `v` to the plane of the coordinates `1, 2`. -/
lemma exists_Smat (v : Fin 3 → ℝ) :
    ∃ θ, (Smat θ).mulVec v = ![v 0, √(v 1 ^ 2 + v 2 ^ 2), 0] ∧
      v 1 = √(v 1 ^ 2 + v 2 ^ 2) * Real.cos θ := by
  set z : ℂ := ⟨v 1, v 2⟩ with hz
  have h0 : ‖z‖ = √(v 1 ^ 2 + v 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp only [hz]; ring
  have h1 : ‖z‖ * Real.cos z.arg = v 1 := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = v 2 := Complex.norm_mul_sin_arg z
  have h := Real.cos_sq_add_sin_sq z.arg
  refine ⟨z.arg, ?_, by rw [← h0, h1]⟩
  rw [← h0]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · simp [Smat]
  · simp only [Smat, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    rw [← h1, ← h2]; linear_combination ‖z‖ * h
  · simp only [Smat, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    rw [← h1, ← h2]; ring

lemma conjS_unitD (θ : ℝ) : conjR .O (Sorth θ) (unitD .O 0) = unitD .O 0 := by
  rw [unitD_eq, conjR_vvT]
  congr 1
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [Sorth, Smat]

/-- The step "Reduction to `r_φ k`": for a primitive idempotent `q` with `⟨E₁₁, q⟩ = c²`,
`c = cos φ`, an automorphism that fixes `E₁₁` moves `q` to `r_φ E₁₁`. -/
lemma exists_stab {q : H3 .O} (hq : IsPrimIdem q) {φ : ℝ}
    (hφ : φ = Real.arccos √(dg q.1 0)) :
    ∃ k : AutJ .O, k (unitD .O 0) = unitD .O 0 ∧ k q = refRot .O φ (unitD .O 0) := by
  obtain ⟨f, A, hf, v, hv, h⟩ := exists_real hq
  have h0 : dg q.1 0 = v 0 ^ 2 := by
    rw [← hf.diag, h, vvT_val, dg_lit]
  rw [Fin.sum_univ_three] at hv
  -- the first coordinate may be taken nonnegative
  obtain ⟨u, hu0, hu, hu2⟩ : ∃ u : Fin 3 → ℝ, 0 ≤ u 0 ∧ f q = vvT .O u ∧
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    rcases le_total 0 (v 0) with h1 | h1
    · exact ⟨v, h1, h, hv⟩
    · refine ⟨-v, by simpa using h1, h.trans (Subtype.ext ?_), by simpa using hv⟩
      rw [vvT_realM, vvT_realM, Matrix.vecMulVec_neg, Matrix.neg_vecMulVec, neg_neg]
  obtain ⟨θ, hθ, -⟩ := exists_Smat u
  have h3 : dg q.1 0 = u 0 ^ 2 := by rw [← hf.diag, hu, vvT_val, dg_lit]
  have h4 : √(dg q.1 0) = u 0 := by rw [h3, Real.sqrt_sq hu0]
  have h5 : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have hc : Real.cos φ = u 0 := by rw [hφ, h4, Real.cos_arccos (by linarith) h5]
  have hs : Real.sin φ = √(u 1 ^ 2 + u 2 ^ 2) := by
    rw [hφ, h4, Real.sin_arccos]; congr 1; linarith
  refine ⟨conjR .O (Sorth θ) * f, ?_, ?_⟩
  · rw [AutJ.mul_apply, hf.map_unitD, conjS_unitD]
  · rw [AutJ.mul_apply, hu, conjR_vvT, refRot, unitD_eq, conjR_vvT]
    congr 1
    change (Smat θ).mulVec u = (Rmat φ).mulVec _
    rw [hθ, ← hs, ← hc]
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [Rmat]

/-- The automorphisms of `H₃(𝕆)` are transitive on the primitive idempotents. -/
lemma exists_move {p : H3 .O} (hp : IsPrimIdem p) : ∃ h : AutJ .O, h p = unitD .O 0 := by
  obtain ⟨k, -, h⟩ := exists_stab hp rfl
  exact ⟨(refRot .O _)⁻¹ * k, by rw [AutJ.mul_apply, h, AutJ.inv_apply]⟩

/-! ### The automorphisms that fix the three idempotents `E_ii` -/

/-- The matrix with the single entry `a` opposite to `k`. -/
noncomputable def X (k : Fin 3) (a : Oct) : H3 .O := lO 0 (Pi.single k a)

/-- The product with a diagonal matrix. -/
lemma Jm_diag (d : Fin 3 → ℝ) (x : H3 .O) : dg (Jm (lO d 0) x).1 = d * dg x.1 ∧
    ∀ k, en (Jm (lO d 0) x) k = ((d (k + 1) + d (k + 2)) / 2) • en x k := by
  have e : (Jm (lO d 0) x).1 = (1 / 2 : ℝ) • (lit d 0 * lit (dg x.1) (en x) +
      lit (dg x.1) (en x) * lit d 0) := by
    have : lit (dg x.1) (en x) = x.1 := lit_eq x.2.1
    rw [this]; rfl
  constructor
  · funext i
    rw [e, dg_smul, dg_add]
    fin_cases i <;> simp [dg, lit, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro k
    rw [en, e, Matrix.smul_apply, Matrix.add_apply, mul_lit_entry, mul_lit_entry]
    simp only [Pi.zero_apply, smul_zero, star_zero, zero_mul, mul_zero, add_zero, zero_add,
      ← add_smul, smul_smul]
    congr 1; ring

lemma unitD_lO (i : Fin 3) : unitD .O i = lO (Pi.single i 1) 0 :=
  ext_lO (by rw [dg_lO]; exact dg_bld _ _) fun k => by rw [en_unitD, en_lO]; rfl

/-- What an automorphism does to the relation `E_ii ∘ x = r x` if it fixes `E_ii`. -/
lemma fix_rel {f : AutJ .O} {i : Fin 3} (hf : f (unitD .O i) = unitD .O i) {x : H3 .O} {r : ℝ}
    (hx : Jm (unitD .O i) x = r • x) : Jm (unitD .O i) (f x) = r • f x := by
  rw [← AutJ.map_smul, ← hx, AutJ.map_Jm, hf]

/-- The relation `E_ii ∘ x = r x` in coordinates. -/
lemma rel_coord {i : Fin 3} {x : H3 .O} {r : ℝ} (hx : Jm (unitD .O i) x = r • x) :
    (∀ j, (Pi.single i 1 : Fin 3 → ℝ) j * dg x.1 j = r * dg x.1 j) ∧
    ∀ k, (((Pi.single i 1 : Fin 3 → ℝ) (k + 1) + (Pi.single i 1 : Fin 3 → ℝ) (k + 2)) / 2 - r) •
      en x k = 0 := by
  rw [unitD_lO] at hx
  obtain ⟨h1, h2⟩ := Jm_diag (Pi.single i 1) x
  rw [hx] at h1 h2
  refine ⟨fun j => ?_, fun k => ?_⟩
  · have := congrFun h1 j
    rw [Pi.mul_apply] at this
    rw [← this]; exact (dg_smul r x.1 j).symm ▸ rfl
  · rw [sub_smul, ← h2, en_smul, sub_self]

/-- `E_ii ∘ X_k(a)` is `X_k(a) / 2` if `i ≠ k`. -/
lemma X_rel {i k : Fin 3} (h : i ≠ k) (a : Oct) :
    Jm (unitD .O i) (X k a) = (1 / 2 : ℝ) • X k a := by
  rw [unitD_lO]
  obtain ⟨h1, h2⟩ := Jm_diag (Pi.single i 1) (X k a)
  refine ext_lO ?_ fun l => ?_
  · rw [h1, X, dg_lO]
    funext j
    change _ = dg ((1 / 2 : ℝ) • (lO 0 (Pi.single k a)).1) j
    rw [dg_smul, dg_lO]; simp
  · rw [h2, en_smul, X, en_lO]
    by_cases hl : l = k
    · subst hl
      congr 1
      fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | simp
    · rw [Pi.single_eq_of_ne hl, smul_zero, smul_zero]

/-- The elements `X_k(a)` are given by the relations `E_ii ∘ y = y / 2` for `i ≠ k`. -/
lemma X_of_rel {y : H3 .O} {k : Fin 3}
    (h : ∀ i, i ≠ k → Jm (unitD .O i) y = (1 / 2 : ℝ) • y) : y = X k (en y k) := by
  have hr : ∀ i, i ≠ k → _ := fun i hi => rel_coord (h i hi)
  have d0 : ∀ b, dg (X k b).1 = 0 := fun b => dg_lO _ _
  have d1 : ∀ b l, en (X k b) l = (Pi.single k b : Fin 3 → Oct) l := fun b l => en_lO _ _ l
  refine ext_lO ?_ fun l => ?_
  · rw [d0]
    funext j
    obtain ⟨i, hi, hij⟩ : ∃ i, i ≠ k ∧ i ≠ j := (by decide : ∀ k j : Fin 3, ∃ i, i ≠ k ∧ i ≠ j) k j
    have := (hr i hi).1 j
    rw [Pi.single_eq_of_ne hij.symm] at this
    rw [Pi.zero_apply]; linarith
  · rw [d1]
    by_cases hl : l = k
    · subst hl; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl]
      have := (hr l hl).2 l
      have m1 : l + 1 ≠ l := (by decide : ∀ k : Fin 3, k + 1 ≠ k) l
      have m2 : l + 2 ≠ l := (by decide : ∀ k : Fin 3, k + 2 ≠ k) l
      rw [Pi.single_eq_of_ne m1, Pi.single_eq_of_ne m2] at this
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)

/-- An automorphism that fixes the `E_ii` maps `X_k(a)` to some `X_k(b)`. -/
lemma map_X {f : AutJ .O} (hf : ∀ i, f (unitD .O i) = unitD .O i) (k : Fin 3) (a : Oct) :
    f (X k a) = X k (en (f (X k a)) k) :=
  X_of_rel fun i hi => fix_rel (hf i) (X_rel hi a)

lemma X_add (k : Fin 3) (a b : Oct) : X k (a + b) = X k a + X k b := by
  rw [X, X, X, lO_add, zero_add, Pi.single_add]

lemma X_smul (k : Fin 3) (r : ℝ) (a : Oct) : X k (r • a) = r • X k a := by
  rw [X, X, lO_smul, smul_zero, Pi.single_smul]

lemma en_X (k : Fin 3) (a : Oct) : en (X k a) k = a := by rw [X, en_lO, Pi.single_eq_same]

lemma eq_sum_X (x : H3 .O) : x = ∑ i, dg x.1 i • unitD .O i + ∑ k, X k (en x k) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [unitD_lO, lO_smul, X, lO_add]
  refine ext_lO ?_ fun k => ?_
  · rw [dg_lO]; funext i; fin_cases i <;> simp
  · rw [en_lO]; fin_cases k <;> simp

/-- An automorphism that fixes the three idempotents `E_ii` acts on each entry. -/
lemma exists_IsDg {f : AutJ .O} (hf : ∀ i, f (unitD .O i) = unitD .O i) :
    ∃ A : Fin 3 → (Oct ≃ₗ[ℝ] Oct), IsDg f A := by
  have hf' : ∀ i, f⁻¹ (unitD .O i) = unitD .O i := fun i => by
    nth_rw 1 [← hf i]; exact AutJ.inv_apply _ _
  let A : Fin 3 → (Oct ≃ₗ[ℝ] Oct) := fun k =>
    { toFun := fun a => en (f (X k a)) k
      invFun := fun a => en (f⁻¹ (X k a)) k
      map_add' := fun a b => by rw [X_add, AutJ.map_add, en_add]
      map_smul' := fun r a => by rw [X_smul, AutJ.map_smul, en_smul]; rfl
      left_inv := fun a => by
        change en (f⁻¹ (X k (en (f (X k a)) k))) k = a
        rw [← map_X hf, AutJ.inv_apply, en_X]
      right_inv := fun a => by
        change en (f (X k (en (f⁻¹ (X k a)) k))) k = a
        rw [← map_X hf', AutJ.apply_inv, en_X] }
  have hfx : ∀ x : H3 .O, f x = lO (dg x.1) fun k => A k (en x k) := fun x => by
    have h1 : f x = ∑ i, dg x.1 i • unitD .O i + ∑ k, X k (A k (en x k)) := by
      conv_lhs => rw [eq_sum_X x]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      rw [Fin.sum_univ_three]
      simp only [AutJ.map_add, AutJ.map_smul, hf]
      rw [map_X hf, map_X hf 1, map_X hf 2]; rfl
    rw [h1, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [unitD_lO, lO_smul, X, lO_add]
    refine ext_lO ?_ fun k => ?_
    · rw [dg_lO, dg_lO]; funext i; fin_cases i <;> simp
    · rw [en_lO, en_lO]; fin_cases k <;> simp
  exact ⟨A, fun x => by rw [hfx, dg_lO], fun x k => by rw [hfx, en_lO]⟩

/-- The maps by which an automorphism acts on the entries are orthogonal and form a triple. -/
lemma IsDg.tri {f : AutJ .O} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hf : IsDg f A) :
    (∀ x, Oct.normSq (A 2 x) = Oct.normSq x) ∧ A 2 ∈ Tri := by
  have hsq : ∀ o : Fin 3 → Oct, ∀ y : H3 .O, y = lO 0 o → f (Jm y y) = Jm (f y) (f y) :=
    fun o y _ => AutJ.map_Jm f y y
  have hfo : ∀ o : Fin 3 → Oct, f (lO 0 o) = lO 0 fun k => A k (o k) := fun o =>
    ext_lO (by rw [hf.diag, dg_lO, dg_lO]) fun k => by rw [hf.entry, en_lO, en_lO]
  constructor
  · intro x
    have h := congrArg (fun y : H3 .O => dg y.1 0) (hsq (Pi.single 2 x) _ rfl)
    simp only [hf.diag, hfo, Jm_self_lO, dg_lO] at h
    simpa [Oct.normSq] using h.symm
  · refine ⟨A 0, conjL * A 1 * conjL, fun x y => ?_⟩
    have h := congrArg (fun z : H3 .O => en z 1) (hsq ![y, 0, x] _ rfl)
    simp only [hf.entry, hfo, Jm_self_lO, en_lO] at h
    have h' : A 1 (star (x * y)) = star (A 2 x * A 0 y) := by simpa using h
    change _ = star (A 1 (star (x * y)))
    rw [h', star_star]

end RotationSeparation
