/-
"How many points can a rotation separate?", Lemma 10.3 (Trace at a fixed overlap) for `K = 𝕆`, by
the reduction of the paper. An automorphism moves `p` to `E₁₁`, and `Stabilizer.lean` moves `g p` to
`r_φ E₁₁` with `cos φ = c`. So `g` is conjugate to `r_φ k`, where `k` fixes `E₁₁`. Then `r_φ k` maps
the coordinates of the diagonal and of each of the three entries to blocks:

* the diagonal contributes `c² + c² b² + b²`, where `b²` is the second diagonal entry of `k E₂₂`,
  `0 ≤ b ≤ 1`;
* the entries `(2,3)` and `(1,3)` contribute at most `8 c` each;
* the entry `(1,2)` of `k` is `b A` with an orthogonal map `A` of the octonions that belongs to a
  triple, and this block contributes `b (tr A - 2 (1 - c²) Re A(1)) ≤ 6 + 2 c²` by `trace_tri_le`.

The paper gets `det A = 1` from the connectedness of the stabiliser of `E₁₁`. Here it follows from
the fact that `A` belongs to a triple (`det_tri` in `Triality.lean`), so no connectedness is used.
The bound holds for every automorphism of `H₃(𝕆)`.
-/
import RotationSeparation.Stabilizer

namespace RotationSeparation

open Quaternion Oct Finset

/-! ### The trace of a linear map of the octonions -/

lemma oct_add (z z' : Fin 4 → ℂ) : oct (z + z') = oct z + oct z' := rfl

/-- The octonions as four complex numbers. -/
noncomputable def cptE : Oct ≃ₗ[ℝ] (Fin 4 → ℂ) where
  toFun x := fun s => cpt s x
  invFun z := oct z
  map_add' x y := funext fun s => cpt_add s x y
  map_smul' r x := funext fun s => cpt_smul s r x
  left_inv x := oct_cpt x
  right_inv z := funext fun s => cpt_oct s z

lemma trace_oct (f : Oct →ₗ[ℝ] Oct) : LinearMap.trace ℝ Oct f =
    ∑ s, ((cpt s (f (oct (Pi.single s 1)))).re + (cpt s (f (oct (Pi.single s Complex.I)))).im) := by
  set b := (Pi.basis fun _ : Fin 4 => Complex.basisOneI).map cptE.symm with hb
  rw [LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace, Fintype.sum_sigma]
  have hrepr : ∀ x, b.repr x = (Pi.basis fun _ : Fin 4 => Complex.basisOneI).repr (cptE x) :=
    fun x => by rw [hb, Module.Basis.map_repr]; rfl
  refine sum_congr rfl fun w _ => ?_
  have h1 : ∀ s : Fin 2, b ⟨w, s⟩ = oct (Pi.single w (Complex.basisOneI s)) := fun s => by
    rw [hb, Module.Basis.map_apply, Pi.basis_apply]; rfl
  rw [Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, h1,
    Pi.basis_repr, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rfl

/-! ### The automorphisms that fix `E₁₁` -/

lemma X_rel_zero (k : Fin 3) (a : Oct) : Jm (unitD .O k) (X k a) = (0 : ℝ) • X k a := by
  rw [unitD_lO]
  obtain ⟨h1, h2⟩ := Jm_diag (Pi.single k 1) (X k a)
  refine ext_lO ?_ fun l => ?_
  · rw [h1, X, dg_lO]
    funext j
    change _ = dg ((0 : ℝ) • (lO 0 (Pi.single k a)).1) j
    rw [dg_smul, dg_lO]; simp
  · rw [h2, en_smul, X, en_lO]
    by_cases hl : l = k
    · subst hl
      congr 1
      fin_cases l <;> simp
    · rw [Pi.single_eq_of_ne hl, smul_zero, smul_zero]

lemma unitD_rel {i j : Fin 3} (h : i ≠ j) :
    Jm (unitD .O i) (unitD .O j) = (0 : ℝ) • unitD .O j := by
  rw [unitD_lO, unitD_lO]
  obtain ⟨h1, h2⟩ := Jm_diag (Pi.single i 1) (lO (Pi.single j 1) 0)
  refine ext_lO ?_ fun l => ?_
  · rw [h1, dg_lO]
    funext l
    change _ = dg ((0 : ℝ) • (lO (Pi.single j 1) 0).1) l
    rw [dg_smul, dg_lO, zero_mul, Pi.mul_apply]
    by_cases hl : l = i
    · subst hl; rw [Pi.single_eq_of_ne h, mul_zero]
    · rw [Pi.single_eq_of_ne hl, zero_mul]
  · rw [h2, en_smul, en_lO, Pi.zero_apply, smul_zero, smul_zero]

lemma isPrimIdem_unitD (i : Fin 3) : IsPrimIdem (unitD .O i) := by
  rw [unitD_eq]
  refine isPrimIdem_vvT .O ?_
  rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; norm_num) (by simp),
    Pi.single_eq_same, one_pow]

lemma sum_unitD : unitD .O 0 + unitD .O 1 + unitD .O 2 = oneJ .O := by
  have h : oneJ .O = lO (fun _ => 1) 0 := Subtype.ext rfl
  rw [h, unitD_lO, unitD_lO, unitD_lO, lO_add, lO_add]
  refine ext_lO ?_ fun k => ?_
  · rw [dg_lO, dg_lO]; funext i; fin_cases i <;> simp
  · rw [en_lO, en_lO]; simp

/-- The entry `(1,2)` of an automorphism `k` that fixes `E₁₁`: it is `b A`, where `b² ≤ 1` is the
second diagonal entry of `k E₂₂` and `A` is orthogonal and belongs to a triple. -/
lemma exists_block {k : AutJ .O} (hk : k (unitD .O 0) = unitD .O 0) :
    ∃ (b : ℝ) (A : Oct ≃ₗ[ℝ] Oct), 0 ≤ b ∧ b ≤ 1 ∧ dg (k (unitD .O 1)).1 1 = b ^ 2 ∧ A ∈ Tri ∧
      (∀ x, Oct.normSq (A x) = Oct.normSq x) ∧ ∀ a, en (k (X 2 a)) 2 = b • A a := by
  have hq := (isPrimIdem_unitD 1).map k
  have hq0 : dg (k (unitD .O 1)).1 0 = 0 := by
    have := (rel_coord (fix_rel hk (unitD_rel (by decide : (0 : Fin 3) ≠ 1)))).1 0
    rwa [Pi.single_eq_same, one_mul, zero_mul] at this
  obtain ⟨f, A, hf, v, hv, h⟩ := exists_real hq
  have hd : ∀ i, dg (k (unitD .O 1)).1 i = v i ^ 2 := fun i => by
    rw [← hf.diag, h, vvT_val, dg_lit]
  have hv0 : v 0 = 0 := by
    have := hd 0; rw [hq0] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this.symm
  rw [Fin.sum_univ_three, hv0] at hv
  obtain ⟨u, hu1, hu, hu0, hu2, hud⟩ : ∃ u : Fin 3 → ℝ, 0 ≤ u 1 ∧
      f (k (unitD .O 1)) = vvT .O u ∧ u 0 = 0 ∧ u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 1 ^ 2 = v 1 ^ 2 := by
    rcases le_total 0 (v 1) with h1 | h1
    · exact ⟨v, h1, h, hv0, by linarith, rfl⟩
    · refine ⟨-v, by simpa using h1, h.trans (Subtype.ext ?_), by simp [hv0], ?_, by simp⟩
      · rw [vvT_realM, vvT_realM, Matrix.vecMulVec_neg, Matrix.neg_vecMulVec, neg_neg]
      · rw [Pi.neg_apply, Pi.neg_apply, neg_sq, neg_sq]; linarith
  obtain ⟨θ, hθ, hθ1⟩ := exists_Smat u
  rw [hu2, Real.sqrt_one, one_mul] at hθ1
  rw [hu0, hu2, Real.sqrt_one] at hθ
  -- the automorphism that remains fixes the three idempotents
  set k₀ := conjR .O (Sorth θ) * (f * k) with hk₀
  have h0 : k₀ (unitD .O 0) = unitD .O 0 := by
    rw [hk₀, AutJ.mul_apply, AutJ.mul_apply, hk, hf.map_unitD, conjS_unitD]
  have h1 : k₀ (unitD .O 1) = unitD .O 1 := by
    rw [hk₀, AutJ.mul_apply, AutJ.mul_apply, hu, conjR_vvT, unitD_eq]
    congr 1
    refine hθ.trans ?_
    ext i; fin_cases i <;> simp
  have h2 : k₀ (unitD .O 2) = unitD .O 2 := by
    have e : unitD .O 2 = oneJ .O - unitD .O 0 - unitD .O 1 := by rw [← sum_unitD]; abel
    rw [e, AutJ.map_sub, AutJ.map_sub, AutJ.map_one', h0, h1]
  obtain ⟨A₀, hA₀⟩ := exists_IsDg (f := k₀) fun i => by fin_cases i <;> assumption
  have hF : IsDg (f⁻¹ * k₀) (fun i => (A i)⁻¹ * A₀ i) := hf.inv.mul hA₀
  refine ⟨u 1, (A 2)⁻¹ * A₀ 2, hu1, by nlinarith [sq_nonneg (u 2)], by rw [hd, hud], hF.tri.2,
    hF.tri.1, fun a => ?_⟩
  -- the entry `(1,2)` after the inverse rotation
  have hS : conjR .O (Sorth (-θ)) * conjR .O (Sorth θ) = 1 := by
    rw [← conjR_mul]
    have : Sorth (-θ) * Sorth θ = 1 := by
      refine Subtype.ext ?_
      change Smat (-θ) * Smat θ = 1
      have h := Real.cos_sq_add_sin_sq θ
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [Smat] <;> linarith
    rw [this]
    refine Subtype.ext (LinearEquiv.ext fun x => Subtype.ext ?_)
    exact rotR_one x.1
  have hk' : k = f⁻¹ * (conjR .O (Sorth (-θ)) * k₀) := by
    rw [hk₀, ← mul_assoc (conjR .O _), hS, one_mul, inv_mul_cancel_left]
  have hX : k₀ (X 2 a) = X 2 (A₀ 2 a) := by
    rw [map_X (fun i => by fin_cases i <;> assumption), hA₀.entry, en_X]
  rw [hk', AutJ.mul_apply, AutJ.mul_apply, hX, hf.inv.entry]
  have hent : en (conjR .O (Sorth (-θ)) (X 2 (A₀ 2 a))) 2 = Real.cos θ • A₀ 2 a := by
    change rotR (Smat (-θ)) (X 2 (A₀ 2 a)).1 0 1 = _
    have e1 : (X 2 (A₀ 2 a)).1 0 1 = A₀ 2 a := en_X 2 _
    have e2 : (X 2 (A₀ 2 a)).1 0 2 = 0 := by
      have : (X 2 (A₀ 2 a)).1 0 2 = star 0 := rfl
      rw [this, star_zero]
    rw [rotR_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [Smat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one, zero_mul, mul_zero, one_mul, zero_smul, add_zero,
      zero_add, e1, e2, smul_zero, Real.cos_neg]
  rw [hent, map_smul, hθ1]; rfl

/-! ### The blocks of `r_φ k` -/

lemma dg_ofRel {x : H3 .O} (hx : Jm (unitD .O 0) x = (1 / 2 : ℝ) • x) :
    (∀ i, dg x.1 i = 0) ∧ en x 0 = 0 := by
  obtain ⟨h1, h2⟩ := rel_coord hx
  refine ⟨fun i => ?_, ?_⟩
  · have := h1 i
    by_cases hi : i = 0
    · subst hi; rw [Pi.single_eq_same] at this; linarith
    · rw [Pi.single_eq_of_ne hi] at this; linarith
  · have := h2 0
    simp only [zero_add] at this
    rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)

lemma en_ofRel {x : H3 .O} (hx : Jm (unitD .O 0) x = (0 : ℝ) • x) :
    dg x.1 0 = 0 ∧ en x 1 = 0 ∧ en x 2 = 0 := by
  obtain ⟨h1, h2⟩ := rel_coord hx
  refine ⟨?_, ?_, ?_⟩
  · have := h1 0; rw [Pi.single_eq_same] at this; linarith
  · have := h2 1
    rw [Pi.single_eq_of_ne (by decide), show (1 : Fin 3) + 2 = 0 from rfl, Pi.single_eq_same]
      at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  · have := h2 2
    rw [show (2 : Fin 3) + 1 = 0 from rfl, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide)] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)

/-- The coordinate vectors of the entries. -/
noncomputable def P (w : Pl) (ζ : ℂ) : H3 .O := X w.1 (oct (Pi.single w.2 ζ))

lemma cpt_zero (s : Fin 4) : cpt s 0 = 0 := by fin_cases s <;> rfl

lemma unitP_eq (w : planes .O) (ζ : ℂ) : unitP w ζ = P w.1 ζ := by
  have h1 : dg (unitP w ζ).1 = 0 := dg_bld _ _
  have h2 : ∀ v, co v (unitP w ζ).1 = (Pi.single w.1 ζ : Pl → ℂ) v := co_bld _ _
  have h3 : dg (P w.1 ζ).1 = 0 := dg_lO _ _
  have h4 : ∀ v, co v (P w.1 ζ).1 =
      cpt v.2 ((Pi.single w.1.1 (oct (Pi.single w.1.2 ζ)) : Fin 3 → Oct) v.1) := fun v =>
    congrArg (cpt v.2) (en_lO _ _ v.1)
  refine H3.ext_coord (h1.trans h3.symm) fun v => ?_
  rw [h2, h4]
  obtain ⟨⟨l, s⟩, hw⟩ := w
  obtain ⟨k, r⟩ := v
  by_cases hk : k = l
  · subst hk
    rw [Pi.single_eq_same, cpt_oct]
    by_cases hr : r = s
    · subst hr; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne fun h => hr (congrArg Prod.snd h)]
  · rw [Pi.single_eq_of_ne hk, cpt_zero]
    exact Pi.single_eq_of_ne (fun h => hk (congrArg Prod.fst h)) _

lemma normSq_co_le (k : AutJ .O) (w v : Pl) {ζ : ℂ} (hζ : Complex.normSq ζ = 1) :
    Complex.normSq (co v (k (P w ζ)).1) ≤ 1 := by
  have h1 : ip (P w ζ).1 (P w ζ).1 = 2 := by
    have e : ip (P w ζ).1 (P w ζ).1 = tr (Jm (P w ζ) (P w ζ)).1 := rfl
    have hn : Oct.normSq (oct (Pi.single w.2 ζ)) = 1 := by
      rw [normSq_eq_sum, sum_eq_single w.2]
      · rw [cpt_oct, Pi.single_eq_same, hζ]
      · intro s _ hs; rw [cpt_oct, Pi.single_eq_of_ne hs, map_zero]
      · simp
    have hz : Oct.normSq 0 = 0 := by simp [Oct.normSq]
    obtain ⟨l, s⟩ := w
    rw [e, P, X, Jm_self_lO, tr_eq, dg_lO, Fin.sum_univ_three]
    simp only at hn ⊢
    fin_cases l <;> simp [hn, hz] <;> norm_num
  have h2 := AutJ.ip_map k (P w ζ) (P w ζ)
  rw [h1, ip_self] at h2
  have h3 : 0 ≤ ∑ i, dg (k (P w ζ)).1 i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 2 * Complex.normSq (co v (k (P w ζ)).1) ≤
      ∑ w', 2 * Complex.normSq (co w' (k (P w ζ)).1) :=
    single_le_sum (f := fun w' => 2 * Complex.normSq (co w' (k (P w ζ)).1))
      (fun w' _ => mul_nonneg two_pos.le (Complex.normSq_nonneg _)) (mem_univ v)
  linarith

lemma re_le_one {z : ℂ} (h : Complex.normSq z ≤ 1) : z.re ≤ 1 ∧ z.im ≤ 1 := by
  rw [Complex.normSq_apply] at h
  constructor <;> nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

/-- The trace of `r_φ k` for an automorphism `k` of `H₃(𝕆)` that fixes `E₁₁`, `c = cos φ ≥ 0`. -/
lemma trace_block_le {k : AutJ .O} (hk : k (unitD .O 0) = unitD .O 0) {φ : ℝ}
    (hc : 0 ≤ Real.cos φ) : LinearMap.trace ℝ (VJ .O) (onV (refRot .O φ * k)) ≤
      6 + 16 * Real.cos φ + 4 * Real.cos φ ^ 2 := by
  obtain ⟨c, hcd⟩ : ∃ c, Real.cos φ = c := ⟨_, rfl⟩
  have hc1 : c ≤ 1 := by rw [← hcd]; exact Real.cos_le_one φ
  have hsc : Real.sin φ ^ 2 = 1 - c ^ 2 := by rw [← hcd]; exact Real.sin_sq φ
  rw [hcd] at hc ⊢
  set r := refRot .O φ with hr
  have h := trace_J (r * k)
  rw [trace_eq_coords] at h
  obtain ⟨b, A, hb0, hb1, hbd, hAT, hAn, hb⟩ := exists_block hk
  -- the diagonal
  have d0 : dg ((r * k) (unitD .O 0)).1 0 = c ^ 2 := by
    rw [AutJ.mul_apply, hk, (dg_refRot φ _).1, unitD_eq, vvT_bld, dg_bld, co_bld, hcd]
    simp
  have d1 : dg ((r * k) (unitD .O 1)).1 1 = c ^ 2 * b ^ 2 := by
    obtain ⟨e1, -, e2⟩ := en_ofRel (fix_rel hk (unitD_rel (by decide : (0 : Fin 3) ≠ 1)))
    have e3 : co (2, 0) (k (unitD .O 1)).1 = cpt 0 (en (k (unitD .O 1)) 2) := rfl
    have e4 : cpt 0 0 = 0 := rfl
    rw [AutJ.mul_apply, (dg_refRot φ _).2.1, e1, e3, e2, e4, hbd, hcd]
    simp
  have d2 : dg ((r * k) (unitD .O 2)).1 2 = b ^ 2 := by
    rw [AutJ.mul_apply, (dg_refRot φ _).2.2]
    have e1 : k (unitD .O 2) = oneJ .O - unitD .O 0 - k (unitD .O 1) := by
      have e : unitD .O 2 = oneJ .O - unitD .O 0 - unitD .O 1 := by rw [← sum_unitD]; abel
      rw [e, AutJ.map_sub, AutJ.map_sub, AutJ.map_one', hk]
    have e2 := ((isPrimIdem_unitD 1).map k).normSq_entry.2.1
    rw [Fin.sum_univ_three, hbd,
      (en_ofRel (fix_rel hk (unitD_rel (by decide : (0 : Fin 3) ≠ 1)))).1] at e2
    have e3 : dg (k (unitD .O 2)).1 2 = dg (oneJ .O).1 2 - dg (unitD .O 0).1 2 -
        dg (k (unitD .O 1)).1 2 := by rw [e1]; simp [dg]
    have e4 : dg (oneJ .O).1 2 = 1 := by change dg (bld _ _) 2 = 1; rw [dg_bld]
    have e5 : dg (unitD .O 0).1 2 = 0 := by change dg (bld _ _) 2 = 0; rw [dg_bld]; simp
    rw [e3, e4, e5]; linarith
  -- the entries
  set F : Pl → ℝ := fun w => (co w ((r * k) (P w 1)).1).re +
    (co w ((r * k) (P w Complex.I)).1).im with hF
  have hsum : ∑ w : planes .O, ((co w.1 ((r * k).1 (unitP w 1)).1).re +
      (co w.1 ((r * k).1 (unitP w Complex.I)).1).im) = ∑ w, F w := by
    rw [sum_congr rfl fun w _ => by rw [unitP_eq, unitP_eq], sum_coe_sort (planes .O) F, planes_O]
  have n1 : Complex.normSq 1 = 1 := map_one _
  have nI : Complex.normSq Complex.I = 1 := Complex.normSq_I
  -- the blocks of the entries `(2,3)` and `(1,3)`
  have b0 : ∀ s, F (0, s) ≤ 2 * c := fun s => by
    have key : ∀ ζ, co (0, s) ((r * k) (P (0, s) ζ)).1 = c • co (0, s) (k (P (0, s) ζ)).1 := by
      intro ζ
      obtain ⟨-, e, -⟩ := en_ofRel (fix_rel hk (X_rel_zero 0 (oct (Pi.single s ζ))))
      have e1 : ∀ s', co (1, s') (k (P (0, s) ζ)).1 = 0 := fun s' =>
        (congrArg (cpt s') e).trans (cpt_zero s')
      obtain ⟨k1, -, -, k4⟩ := co_refRot φ (k (P (0, s) ζ))
      by_cases hs : s = 0
      · subst hs
        exact k1.trans (by rw [e1, map_zero, smul_zero, zero_add, hcd])
      · exact (k4 s hs).1.trans (by rw [e1, smul_zero, sub_zero, hcd])
    have h1 := (re_le_one (normSq_co_le k (0, s) (0, s) n1)).1
    have h2 := (re_le_one (normSq_co_le k (0, s) (0, s) nI)).2
    rw [hF]; simp only [key, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    nlinarith
  have b1 : ∀ s, F (1, s) ≤ 2 * c := fun s => by
    have key : ∀ ζ, co (1, s) ((r * k) (P (1, s) ζ)).1 = c • co (1, s) (k (P (1, s) ζ)).1 := by
      intro ζ
      obtain ⟨-, e⟩ := dg_ofRel (fix_rel hk
        (X_rel (by decide : (0 : Fin 3) ≠ 1) (oct (Pi.single s ζ))))
      have e1 : ∀ s', co (0, s') (k (P (1, s) ζ)).1 = 0 := fun s' =>
        (congrArg (cpt s') e).trans (cpt_zero s')
      obtain ⟨-, k2, -, k4⟩ := co_refRot φ (k (P (1, s) ζ))
      by_cases hs : s = 0
      · subst hs
        exact k2.trans (by rw [e1, map_zero, smul_zero, sub_zero, hcd])
      · exact (k4 s hs).2.1.trans (by rw [e1, smul_zero, add_zero, hcd])
    have h1 := (re_le_one (normSq_co_le k (1, s) (1, s) n1)).1
    have h2 := (re_le_one (normSq_co_le k (1, s) (1, s) nI)).2
    rw [hF]; simp only [key, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    nlinarith
  -- the block of the entry `(1,2)`
  have b2 : ∑ s, F (2, s) ≤ b * (6 + 2 * c ^ 2) := by
    have hy : ∀ s ζ, co (2, s) (k (P (2, s) ζ)).1 = b • cpt s (A (oct (Pi.single s ζ))) :=
      fun s ζ => (congrArg (cpt s) (hb _)).trans (cpt_smul _ _ _)
    set G : Fin 4 → ℝ := fun s => (cpt s (A (oct (Pi.single s 1)))).re +
      (cpt s (A (oct (Pi.single s Complex.I)))).im with hG
    have h1 : ∀ s, s ≠ 0 → F (2, s) = b * G s := fun s hs => by
      have key : ∀ ζ, co (2, s) ((r * k) (P (2, s) ζ)).1 = b • cpt s (A (oct (Pi.single s ζ))) :=
        fun ζ => ((co_refRot φ (k (P (2, s) ζ))).2.2.2 s hs).2.2.trans (hy s ζ)
      rw [hF, hG]; simp only [key, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    have h2 : F (2, 0) = b * G 0 - 2 * (1 - c ^ 2) * (b * (A 1).re) := by
      have key : ∀ ζ, co (2, 0) ((r * k) (P (2, 0) ζ)).1 =
          c ^ 2 • (b • cpt 0 (A (oct (Pi.single 0 ζ)))) -
            (1 - c ^ 2) • (starRingEnd ℂ) (b • cpt 0 (A (oct (Pi.single 0 ζ)))) := fun ζ => by
        obtain ⟨e, -⟩ := dg_ofRel (fix_rel hk
          (X_rel (by decide : (0 : Fin 3) ≠ 2) (oct (Pi.single 0 ζ))))
        refine (co_refRot φ (k (P (2, 0) ζ))).2.2.1.trans ?_
        have e0 : dg (k (P (2, 0) ζ)).1 0 = 0 := e 0
        have e1 : dg (k (P (2, 0) ζ)).1 1 = 0 := e 1
        rw [e0, e1, hy, hcd, hsc, sub_zero, mul_zero, Complex.ofReal_zero, zero_add]
      have e1 : oct (Pi.single 0 1) = 1 := by
        refine Oct.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
          simp [oct]
      have e2 : (A 1).re = (cpt 0 (A (oct (Pi.single 0 1)))).re := by rw [e1]; rfl
      rw [hF, hG, e2]
      simp only [key, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, Complex.conj_re, Complex.conj_im]
      ring
    have h3 : ∑ s, F (2, s) = b * ∑ s, G s - 2 * (1 - c ^ 2) * (b * (A 1).re) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four, h2, h1 1 (by decide), h1 2 (by decide),
        h1 3 (by decide)]; ring
    have h4 : ∑ s, G s ≤ 6 + 2 * (A 1).re := by
      have := trace_tri_le hAT hAn
      rw [trace_oct] at this; exact this
    have h5 : (A 1).re ≤ 1 := by
      have e := hAn 1
      have e1 : Oct.normSq 1 = 1 := by simp [Oct.normSq]
      rw [e1, normSq_eq_sum] at e
      have e2 := single_le_sum (f := fun s => Complex.normSq (cpt s (A 1)))
        (fun s _ => Complex.normSq_nonneg _) (mem_univ 0)
      rw [e] at e2
      exact (re_le_one e2).1
    rw [h3]
    have h6 := mul_le_mul_of_nonneg_left h4 hb0
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hb0 (sq_nonneg c))
    nlinarith
  have hF1 : ∑ w, F w ≤ 16 * c + b * (6 + 2 * c ^ 2) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin 4))) => b0 s
    have h2 := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin 4))) => b1 s
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
    push_cast at h1 h2
    linarith
  have hd : ∑ i, dg ((r * k).1 (unitD .O i)).1 i = c ^ 2 + c ^ 2 * b ^ 2 + b ^ 2 := by
    rw [Fin.sum_univ_three]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) d0 d1) d2
  simp only [LinearEquiv.coe_coe] at h
  rw [hd, hsum] at h
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg c, mul_nonneg (sub_nonneg.2 hb1) (sq_nonneg c)]

lemma dg_eq_ip (q : H3 .O) : ip (unitD .O 0).1 q.1 = dg q.1 0 := by
  have h1 : dg (unitD .O 0).1 = Pi.single 0 1 := dg_bld _ _
  have h2 : ∀ w, co w (unitD .O 0).1 = 0 := fun w => co_bld _ _ w
  rw [ip_eq (unitD .O 0).2.1 q.2.1, h1, Fin.sum_univ_three]
  simp [h2]

/-- **Lemma 10.3 (Trace at a fixed overlap)** for `K = 𝕆`, for every automorphism `g` of `H₃(𝕆)`:
with `c = ⟨p, g p⟩^{1/2}`, `0 ≤ c ≤ 1` and `tr(g|_V) ≤ d - 2 + 2 d c + 4 c²`. -/
theorem trace_at_overlap_O (g : AutJ .O) {p : H3 .O} (hp : IsPrimIdem p) :
    0 ≤ ip p.1 (g p).1 ∧ √(ip p.1 (g p).1) ≤ 1 ∧
      LinearMap.trace ℝ (VJ .O) (onV g) ≤
        Alg.O.d - 2 + 2 * Alg.O.d * √(ip p.1 (g p).1) + 4 * √(ip p.1 (g p).1) ^ 2 := by
  obtain ⟨h, hh⟩ := exists_move hp
  set q := h (g p) with hqd
  have hq : IsPrimIdem q := (hp.map g).map h
  have h1 : ip p.1 (g p).1 = dg q.1 0 := by
    rw [← AutJ.ip_map h, hh, dg_eq_ip]
  obtain ⟨h2, h3, -⟩ := hq.normSq_entry
  have h4 : dg q.1 0 ≤ 1 := by rw [← h3]; exact single_le_sum (fun i _ => h2 i) (mem_univ 0)
  have h5 : √(dg q.1 0) ≤ 1 := Real.sqrt_le_one.2 h4
  obtain ⟨k, hk, hkq⟩ := exists_stab hq rfl
  set φ := Real.arccos √(dg q.1 0) with hφ
  have hc : Real.cos φ = √(dg q.1 0) :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg (dg q.1 0)]) h5
  -- `g` is conjugate to `r_φ k₁` with an automorphism `k₁` that fixes `E₁₁`
  set k₁ := (refRot .O φ)⁻¹ * (k * (h * g * h⁻¹) * k⁻¹) with hk₁
  have hfix : k₁ (unitD .O 0) = unitD .O 0 := by
    have e1 : k⁻¹ (unitD .O 0) = unitD .O 0 := by nth_rw 1 [← hk]; exact AutJ.inv_apply _ _
    have e2 : h⁻¹ (unitD .O 0) = p := by rw [← hh]; exact AutJ.inv_apply _ _
    simp only [hk₁, AutJ.mul_apply]
    rw [e1, e2, ← hqd, hkq, AutJ.inv_apply]
  have htr : LinearMap.trace ℝ (VJ .O) (onV g) =
      LinearMap.trace ℝ (VJ .O) (onV (refRot .O φ * k₁)) := by
    rw [hk₁, mul_inv_cancel_left, trace_onV, trace_onV, defectJ_conj, defectJ_conj]
  refine ⟨h1 ▸ h2 0, h1 ▸ h5, ?_⟩
  rw [h1, htr, ← hc]
  refine (trace_block_le hfix (hc ▸ Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  have : ((Alg.O.d : ℕ) : ℝ) = 8 := by norm_num [Alg.d, Alg.h]
  rw [this]; ring

end RotationSeparation
