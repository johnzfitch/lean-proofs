/-
"How many points can a rotation separate?", fact (F1) for `K = 𝕆`, first part: every automorphism
of `H₃(𝕆)` fixes three orthogonal primitive idempotents, so that it is conjugate to one that fixes
`E₁₁`, `E₂₂` and `E₃₃`.

Let `p` be a primitive idempotent for which `⟨p, g p⟩` is largest. After a conjugation `p = E₁₁`
and `g E₁₁ = r_φ E₁₁`. If `0 < φ < π/2`, the derivative of `⟨q, g q⟩` along `q = r_ψ E₁₁` at `ψ = 0`
shows that `k = r_φ⁻¹ g` fixes `E₁₂ + E₂₁`, hence `E₃₃`, and `g` fixes `E₃₃`. The same argument
among the idempotents that are orthogonal to `E₃₃` gives the other two; there `k` acts on the entry
`(1,2)` by a rotation of `ℝ⁸` that fixes `1`, and so it fixes an imaginary unit.
-/
import RotationSeparation.OctonionTrace

namespace RotationSeparation

open Quaternion Oct Finset

/-! ### The inner product of `H₃(𝕆)` in coordinates -/

lemma ip_en (x y : H3 .O) :
    ip x.1 y.1 = ∑ i, dg x.1 i * dg y.1 i + 2 * ∑ k, inn (en x k) (en y k) := by
  rw [ip_eq x.2.1 y.2.1, Fintype.sum_prod_type]; rfl

lemma ip_add_left (x y z : H3 .O) : ip (x + y).1 z.1 = ip x.1 z.1 + ip y.1 z.1 := by
  have h : (x + y).1 = x.1 + y.1 := rfl
  rw [ip, ip, ip, ← tr_add, jmul, jmul, jmul, ← smul_add, h, add_mul, mul_add]
  congr 2; abel

lemma ip_smul_left (r : ℝ) (x z : H3 .O) : ip (r • x).1 z.1 = r * ip x.1 z.1 := by
  have h1 : ∀ k, inn (r • en x k) (en z k) = r * inn (en x k) (en z k) := fun k => by
    rw [← re_mul_star, ← re_mul_star, smul_mul_oct, re_smul_oct]
  have h2 : dg (r • x).1 = fun i => r * dg x.1 i := funext fun i => dg_smul r x.1 i
  rw [ip_en, ip_en, h2]
  simp only [en_smul, h1, Fin.sum_univ_three]; ring

lemma ip_symm (x z : H3 .O) : ip x.1 z.1 = ip z.1 x.1 := by rw [ip, ip, jmul_comm]
lemma ip_add_right (x y z : H3 .O) : ip z.1 (x + y).1 = ip z.1 x.1 + ip z.1 y.1 := by
  rw [ip_symm, ip_add_left, ip_symm x, ip_symm y]
lemma ip_smul_right (r : ℝ) (x z : H3 .O) : ip z.1 (r • x).1 = r * ip z.1 x.1 := by
  rw [ip_symm, ip_smul_left, ip_symm x]

lemma dg_unitD (i : Fin 3) : dg (unitD .O i).1 = Pi.single i 1 := dg_bld _ _

lemma ip_unitD (i : Fin 3) (x : H3 .O) : ip (unitD .O i).1 x.1 = dg x.1 i := by
  have h : ∀ y, inn 0 y = 0 := fun y => by rw [← re_mul_star, zero_mul]; rfl
  rw [ip_en, dg_unitD]
  simp [en_unitD, h, Pi.single_apply]

lemma ip_X (k : Fin 3) (a : Oct) (x : H3 .O) : ip (X k a).1 x.1 = 2 * inn a (en x k) := by
  have h : ∀ y, inn 0 y = 0 := fun y => by rw [← re_mul_star, zero_mul]; rfl
  have h1 : dg (X k a).1 = 0 := dg_lO _ _
  have h2 : ∀ l, en (X k a) l = (Pi.single k a : Fin 3 → Oct) l := en_lO _ _
  rw [ip_en, h1, sum_eq_zero fun i _ => by simp, zero_add, sum_eq_single k]
  · rw [en_X]
  · intro l _ hl; rw [h2, Pi.single_eq_of_ne hl, h]
  · simp

/-- Two vectors `x`, `y` with `⟨x, x⟩ = ⟨y, y⟩ ≤ ⟨x, y⟩` agree. -/
lemma eq_of_ip {x y : H3 .O} (h : ip y.1 y.1 = ip x.1 x.1) (h2 : ip x.1 x.1 ≤ ip x.1 y.1) :
    y = x := by
  have h3 : ip (y + (-1 : ℝ) • x).1 (y + (-1 : ℝ) • x).1 ≤ 0 := by
    rw [ip_add_left, ip_add_right, ip_add_right, ip_smul_left, ip_smul_left, ip_smul_right,
      ip_smul_right, ip_symm y x]; linarith
  rw [ip_en] at h3
  have h4 : ∀ a, 0 ≤ inn a a := fun a => by
    rw [inn_self]; exact add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg
  have h5 : ∀ a, inn a a = 0 → a = 0 := fun a ha => by
    rw [inn_self, Oct.normSq] at ha
    have e1 := Quaternion.normSq_nonneg (a := a.fst)
    have e2 := Quaternion.normSq_nonneg (a := a.snd)
    exact Oct.ext (Quaternion.normSq_eq_zero.1 (by linarith))
      (Quaternion.normSq_eq_zero.1 (by linarith))
  set z := y + (-1 : ℝ) • x with hz
  have h6 : 0 ≤ ∑ i, dg z.1 i * dg z.1 i := sum_nonneg fun _ _ => mul_self_nonneg _
  have h7 : 0 ≤ ∑ k, inn (en z k) (en z k) := sum_nonneg fun _ _ => h4 _
  have h8 : ∀ i, dg z.1 i = 0 := fun i => mul_self_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 (by linarith) i (mem_univ i))
  have h9 : ∀ k, en z k = 0 := fun k => h5 _
    ((sum_eq_zero_iff_of_nonneg fun _ _ => h4 _).1 (by linarith) k (mem_univ k))
  have h10 : z = 0 := ext_lO (funext h8) h9
  rw [hz, neg_one_smul, ← sub_eq_add_neg] at h10
  exact sub_eq_zero.1 h10

/-! ### The reference rotation in these coordinates -/

lemma refRot_vvT (φ : ℝ) (v : Fin 3 → ℝ) : refRot .O φ (vvT .O v) = vvT .O ![
    Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1, v 2] := by
  rw [refRot, conjR_vvT]
  congr 1
  change (Rmat φ).mulVec v = _
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [Rmat]; ring

/-- `v vᵀ` for `v = (x, y, z)`. -/
lemma vvT_eq (x y z : ℝ) : vvT .O ![x, y, z] = x ^ 2 • unitD .O 0 + y ^ 2 • unitD .O 1 +
    z ^ 2 • unitD .O 2 + (y * z) • X 0 1 + (z * x) • X 1 1 + (x * y) • X 2 1 := by
  simp only [unitD_lO, X, lO_smul, lO_add]
  refine ext_lO ?_ fun k => ?_
  · rw [vvT_val, dg_lit, dg_lO]; funext i; fin_cases i <;> simp
  · rw [en, vvT_val, lit_entry, en_lO, ← ofR_one]
    fin_cases k <;> simp [ofR_smul]

lemma refRot_unitD_zero (φ : ℝ) : refRot .O φ (unitD .O 0) = Real.cos φ ^ 2 • unitD .O 0 +
    Real.sin φ ^ 2 • unitD .O 1 + (Real.cos φ * Real.sin φ) • X 2 1 := by
  rw [unitD_eq, refRot_vvT]
  set e : Fin 3 → ℝ := Pi.single 0 1 with he
  have h : (![Real.cos φ * e 0 - Real.sin φ * e 1, Real.sin φ * e 0 + Real.cos φ * e 1, e 2] :
      Fin 3 → ℝ) = ![Real.cos φ, Real.sin φ, 0] := by
    ext i; fin_cases i <;> simp [he]
  rw [h, vvT_eq, ← unitD_eq]; simp

lemma refRot_unitD_two (φ : ℝ) : refRot .O φ (unitD .O 2) = unitD .O 2 := by
  rw [unitD_eq, refRot_vvT]
  congr 1
  ext i; fin_cases i <;> simp

lemma refRot_inv (φ : ℝ) : (refRot .O φ)⁻¹ = refRot .O (-φ) := by
  rw [inv_eq_iff_mul_eq_one, ← refRot_add, add_neg_cancel, refRot_zero]

lemma ip_move (g : AutJ .O) (x y : H3 .O) : ip x.1 (g y).1 = ip (g⁻¹ x).1 y.1 := by
  rw [← AutJ.ip_map g (g⁻¹ x), AutJ.apply_inv]

/-! ### The first variation -/

/-- A polynomial without constant term that is nowhere positive has no linear term. -/
lemma linear_zero {L a b c : ℝ} (h : ∀ t : ℝ, L * t + a * t ^ 2 + b * t ^ 3 + c * t ^ 4 ≤ 0) :
    L = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => L * t + a * t ^ 2 + b * t ^ 3 + c * t ^ 4) L 0 := by
    have e := ((((hasDerivAt_id (0 : ℝ)).const_mul L).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul a)).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul b)).add
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul c)
    refine (e.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have h2 : IsLocalMax (fun t : ℝ => L * t + a * t ^ 2 + b * t ^ 3 + c * t ^ 4) 0 :=
    Filter.Eventually.of_forall fun t => by simpa using h t
  exact h2.hasDerivAt_eq_zero h1

/-- If `⟨q, g q⟩` is largest at `q = E₁₁` among the `q = r_ψ E₁₁`, its derivative there is `0`. -/
lemma first_variation {g : AutJ .O} (hmax : ∀ q : H3 .O, IsPrimIdem q → dg q.1 2 = 0 →
      ip q.1 (g q).1 ≤ ip (unitD .O 0).1 (g (unitD .O 0)).1) :
    ip (X 2 1).1 (g (unitD .O 0)).1 + ip (unitD .O 0).1 (g (X 2 1)).1 = 0 := by
  set a := unitD .O 0
  set b := unitD .O 1
  set y := X 2 1
  set A := ip a.1 (g a).1
  refine linear_zero (a := ip a.1 (g b).1 + ip b.1 (g a).1 + ip y.1 (g y).1 - 2 * A)
    (b := ip y.1 (g b).1 + ip b.1 (g y).1) (c := ip b.1 (g b).1 - A) fun t => ?_
  have hs : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hs2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hs.le
  have hs0 : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  set s := √(1 + t ^ 2)
  have hq : IsPrimIdem (vvT .O ![1 / s, t / s, 0]) := by
    refine isPrimIdem_vvT .O ?_
    rw [Fin.sum_univ_three]
    change (1 / s) ^ 2 + (t / s) ^ 2 + 0 ^ 2 = 1
    field_simp; linarith
  have h2 : dg (vvT .O ![1 / s, t / s, 0]).1 2 = 0 := by rw [vvT_val, dg_lit]; simp
  have h3 := hmax _ hq h2
  have e : vvT .O ![1 / s, t / s, 0] = (1 / s ^ 2) • (a + t • y + t ^ 2 • b) := by
    rw [vvT_eq, smul_add, smul_add, smul_smul, smul_smul]
    have e1 : 1 / s * (t / s) = 1 / s ^ 2 * t := by field_simp
    have e2 : (t / s) ^ 2 = 1 / s ^ 2 * t ^ 2 := by field_simp
    rw [e1, e2, one_div_pow]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, mul_zero,
      zero_mul, add_zero]
    abel
  rw [e, AutJ.map_smul, ip_smul_left, ip_smul_right, AutJ.map_add, AutJ.map_add, AutJ.map_smul,
    AutJ.map_smul, hs2] at h3
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right] at h3
  rw [← mul_assoc, ← sq, one_div_pow, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h3
  linarith

/-- The first variation for `g = r_φ k`, where `k` fixes `E₁₁`: if `cos φ sin φ ≠ 0`, `k` fixes
`E₁₂ + E₂₁`. -/
lemma fix_X_of_max {k : AutJ .O} (hk : k (unitD .O 0) = unitD .O 0) {φ : ℝ}
    (hφ : Real.cos φ * Real.sin φ ≠ 0) (hmax : ∀ q : H3 .O, IsPrimIdem q → dg q.1 2 = 0 →
      ip q.1 ((refRot .O φ * k) q).1 ≤ ip (unitD .O 0).1 ((refRot .O φ * k) (unitD .O 0)).1) :
    k (X 2 1) = X 2 1 := by
  have h := first_variation hmax
  have h0 := (dg_ofRel (fix_rel hk (X_rel (by decide : (0 : Fin 3) ≠ 2) 1))).1
  have hY : ip (X 2 1).1 (X 2 1).1 = 2 := by
    rw [ip_X, en_X, inn_self]; simp [Oct.normSq]
  have hu : ∀ i, ip (X 2 1).1 (unitD .O i).1 = 0 := fun i => by
    rw [ip_symm, ip_unitD]; exact congrFun (dg_lO _ _) i
  rw [AutJ.mul_apply, AutJ.mul_apply, hk, ip_move _ (unitD .O 0), refRot_inv, refRot_unitD_zero,
    refRot_unitD_zero] at h
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_unitD, h0, hu, hY,
    Real.cos_neg, Real.sin_neg] at h
  refine eq_of_ip (AutJ.ip_map _ _ _) (le_of_eq ?_)
  rw [hY]
  have h1 : Real.cos φ * Real.sin φ * (2 - ip (X 2 1).1 (k (X 2 1)).1) = 0 := by linarith
  linarith [(mul_eq_zero.1 h1).resolve_left hφ]

/-- An automorphism that fixes `E₁₂ + E₂₁` fixes `E₃₃`. -/
lemma fix_of_X {k : AutJ .O} (h : k (X 2 1) = X 2 1) :
    k (unitD .O 2) = unitD .O 2 := by
  have h1 : Jm (X 2 1) (X 2 1) = oneJ .O - unitD .O 2 := by
    rw [← sum_unitD, add_sub_cancel_right, X, Jm_self_lO, unitD_lO, unitD_lO, lO_add]
    refine ext_lO ?_ fun k => ?_
    · rw [dg_lO, dg_lO]; funext i; fin_cases i <;> simp [Oct.normSq]
    · rw [en_lO, en_lO]; fin_cases k <;> simp
  have h2 := AutJ.map_Jm k (X 2 1) (X 2 1)
  rw [h, h1, AutJ.map_sub, AutJ.map_one'] at h2
  exact sub_right_injective h2

/-! ### A fixed idempotent -/

lemma continuous_aut (g : AutJ .O) : Continuous fun x => g x :=
  (g.1 : H3 .O →ₗ[ℝ] H3 .O).continuous_of_finiteDimensional

lemma continuous_dg (i : Fin 3) : Continuous fun x : H3 .O => dg x.1 i := by
  let f : H3 .O →ₗ[ℝ] (Fin 3 → ℝ) × (planes .O → ℂ) := (coordEquiv .O).toLinearMap
  exact (continuous_apply i).comp (_root_.continuous_fst.comp f.continuous_of_finiteDimensional)

lemma continuous_ip_aut (g : AutJ .O) : Continuous fun x : H3 .O => ip x.1 (g x).1 := by
  have h : ∀ x : H3 .O, ip x.1 (g x).1 = ∑ i, dg x.1 i * dg (g x).1 i +
      2 * ∑ w, (co w x.1 * (starRingEnd ℂ) (co w (g x).1)).re := fun x => ip_eq x.2.1 (g x).2.1
  simp only [h]
  have hg := continuous_aut g
  refine (continuous_finsetSum _ fun i _ => (continuous_dg i).mul ((continuous_dg i).comp hg)).add
    (continuous_const.mul (continuous_finsetSum _ fun w _ => Complex.continuous_re.comp ?_))
  exact (continuous_co w).mul (Complex.continuous_conj.comp ((continuous_co w).comp hg))

lemma refRot_X_one (φ : ℝ) (x : H3 .O) (h : en x 0 = 0) :
    ip (X 1 1).1 (refRot .O φ x).1 = Real.cos φ * ip (X 1 1).1 x.1 := by
  have h1 : ∀ y : H3 .O, ip (X 1 1).1 y.1 = 2 * (co (1, 0) y.1).re := fun y => by
    rw [ip_X, ← re_star_mul, star_one_oct, one_mul_oct]; rfl
  have h2 : co (0, 0) x.1 = 0 := (congrArg (cpt 0) h).trans (cpt_zero 0)
  rw [h1, h1, (co_refRot φ x).2.1, h2, map_zero, smul_zero, sub_zero, Complex.smul_re, smul_eq_mul]
  ring

/-- Every automorphism of `H₃(𝕆)` fixes a primitive idempotent. -/
theorem exists_fixed (g : AutJ .O) : ∃ p : H3 .O, IsPrimIdem p ∧ g p = p := by
  obtain ⟨p, hp, hmax⟩ := (isCompact_primIdem .O).exists_isMaxOn ⟨_, isPrimIdem_unitD 0⟩
    (continuous_ip_aut g).continuousOn
  have hmax : ∀ q, IsPrimIdem q → ip q.1 (g q).1 ≤ ip p.1 (g p).1 := fun q hq => hmax hq
  -- `p` is moved to `E₁₁` and `g E₁₁` to `r_φ E₁₁`
  obtain ⟨h, hh⟩ := exists_move hp
  obtain ⟨k₁, hk₁, h1⟩ := exists_stab ((hp.map g).map h) rfl
  set φ := Real.arccos √(dg (h (g p)).1 0) with hφ
  set u := k₁ * h with hu
  have hup : u p = unitD .O 0 := by rw [hu, AutJ.mul_apply, hh, hk₁]
  have hup' : u⁻¹ (unitD .O 0) = p := by rw [← hup, AutJ.inv_apply]
  set g₂ := u * g * u⁻¹ with hg₂
  have hg0 : g₂ (unitD .O 0) = refRot .O φ (unitD .O 0) := by
    rw [hg₂, AutJ.mul_apply, AutJ.mul_apply, hup', hu, AutJ.mul_apply, h1]
  have hm2 : ∀ q : H3 .O, IsPrimIdem q →
      ip q.1 (g₂ q).1 ≤ ip (unitD .O 0).1 (g₂ (unitD .O 0)).1 := fun q hq => by
    have e : ∀ x : H3 .O, ip x.1 (g₂ x).1 = ip (u⁻¹ x).1 (g (u⁻¹ x)).1 := fun x => by
      rw [hg₂, AutJ.mul_apply, AutJ.mul_apply, ip_move]
    rw [e, e, hup']
    exact hmax _ (hq.map _)
  -- it is enough to find an idempotent that is fixed by `g₂`
  suffices h2 : ∃ q : H3 .O, IsPrimIdem q ∧ g₂ q = q by
    obtain ⟨q, hq, h3⟩ := h2
    refine ⟨u⁻¹ q, hq.map _, ?_⟩
    have h4 := congrArg (fun x => u⁻¹ x) h3
    simp only [hg₂, AutJ.mul_apply, AutJ.inv_apply] at h4
    exact h4
  set k := (refRot .O φ)⁻¹ * g₂ with hk
  have hk0 : k (unitD .O 0) = unitD .O 0 := by rw [hk, AutJ.mul_apply, hg0, AutJ.inv_apply]
  have hgk : g₂ = refRot .O φ * k := by rw [hk, mul_inv_cancel_left]
  have hcs := Real.cos_sq_add_sin_sq φ
  by_cases hs : Real.cos φ * Real.sin φ = 0
  · rcases mul_eq_zero.1 hs with hc | hc
    · -- `φ = π/2` cannot occur
      exfalso
      have hv : ip (unitD .O 0).1 (g₂ (unitD .O 0)).1 = 0 := by
        rw [hg0, refRot_unitD_zero, hc, ip_unitD]
        have : dg (X 2 1).1 = 0 := dg_lO _ _
        rw [← ip_unitD, ip_add_right, ip_add_right, ip_smul_right, ip_smul_right, ip_smul_right,
          ip_unitD, ip_unitD, ip_unitD, this, dg_unitD, dg_unitD]
        simp
      have hq : ∀ e : ℝ, e ^ 2 = 1 → ip ((unitD .O 0 + unitD .O 2 + e • X 1 1)).1
          (g₂ (unitD .O 0 + unitD .O 2 + e • X 1 1)).1 ≤ 0 := fun e he => by
        have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h3 : IsPrimIdem (vvT .O ![1 / √2, 0, e / √2]) := by
          refine isPrimIdem_vvT .O ?_
          rw [Fin.sum_univ_three]
          change (1 / √2) ^ 2 + 0 ^ 2 + (e / √2) ^ 2 = 1
          rw [div_pow, div_pow, h2, he]; norm_num
        have h4 : unitD .O 0 + unitD .O 2 + e • X 1 1 =
            (2 : ℝ) • vvT .O ![1 / √2, 0, e / √2] := by
          have h5 : e / √2 * (1 / √2) = 1 / 2 * e := by
            rw [div_mul_div_comm, ← sq, h2]; ring
          rw [vvT_eq, div_pow, div_pow, h2, he, h5, one_pow]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, mul_zero,
            zero_mul, add_zero, smul_add, smul_smul]
          have h6 : 2 * (1 / 2 * e) = e := by ring
          rw [h6, mul_one_div_cancel two_ne_zero, one_smul, one_smul]
        have h6 := hm2 _ h3
        rw [hv] at h6
        rw [h4, AutJ.map_smul, ip_smul_left, ip_smul_right]; linarith
      have h1 := hq 1 (by norm_num)
      have h2 := hq (-1) (by norm_num)
      have h3 : unitD .O 0 + unitD .O 2 = oneJ .O - unitD .O 1 := by rw [← sum_unitD]; abel
      set U := unitD .O 0 + unitD .O 2
      simp only [AutJ.map_add, AutJ.map_smul, ip_add_left, ip_add_right, ip_smul_left,
        ip_smul_right] at h1 h2
      have h4 : 1 ≤ ip U.1 (g₂ U).1 := by
        have e1 : dg (g₂ (unitD .O 1)).1 0 + dg (g₂ (unitD .O 1)).1 1 +
            dg (g₂ (unitD .O 1)).1 2 = 1 := by
          have := ((isPrimIdem_unitD 1).map g₂).normSq_entry.2.1
          rwa [Fin.sum_univ_three] at this
        have e2 : 0 ≤ dg (g₂ (unitD .O 1)).1 1 := ((isPrimIdem_unitD 1).map g₂).normSq_entry.1 1
        have e3 : ∀ i, dg (oneJ .O).1 i = 1 := fun i => by change dg (bld _ _) i = 1; rw [dg_bld]
        have e4 : g₂ U = oneJ .O - g₂ (unitD .O 1) := by rw [h3, AutJ.map_sub, AutJ.map_one']
        have e5 : ∀ i, dg (g₂ U).1 i = 1 - dg (g₂ (unitD .O 1)).1 i := fun i => by
          rw [e4, ← e3 i]; simp [dg]
        change 1 ≤ ip (unitD .O 0 + unitD .O 2).1 (g₂ U).1
        rw [ip_add_left, ip_unitD, ip_unitD, e5, e5]; linarith
      have h5 : ip (X 1 1).1 (g₂ (X 1 1)).1 = 0 := by
        rw [hgk, AutJ.mul_apply, refRot_X_one, hc, zero_mul]
        exact (dg_ofRel (fix_rel hk0 (X_rel (by decide : (0 : Fin 3) ≠ 1) 1))).2
      rw [h5] at h1 h2
      linarith
    · -- `φ = 0`
      refine ⟨_, isPrimIdem_unitD 0, ?_⟩
      have hc1 : Real.cos φ ^ 2 = 1 := by rw [hc] at hcs; linarith
      rw [hg0, refRot_unitD_zero, hc, hc1]; simp
  · refine ⟨_, isPrimIdem_unitD 2, ?_⟩
    have h2 := fix_X_of_max hk0 hs (by rw [← hgk]; exact fun q hq _ => hm2 q hq)
    rw [hgk, AutJ.mul_apply, fix_of_X h2, refRot_unitD_two]

/-! ### Three fixed idempotents -/

/-- The automorphisms that fix `E₃₃` are transitive on the idempotents orthogonal to `E₃₃`. -/
lemma exists_stab_three {q : H3 .O} (hq : IsPrimIdem q) (h : dg q.1 2 = 0) :
    ∃ (f : AutJ .O) (θ : ℝ), f (unitD .O 0) = unitD .O 0 ∧ f (unitD .O 2) = unitD .O 2 ∧
      f q = refRot .O θ (unitD .O 0) := by
  obtain ⟨f, A, hf, v, hv, h1⟩ := exists_real hq
  have h2 : v 2 = 0 := by
    have : dg q.1 2 = v 2 ^ 2 := by rw [← hf.diag, h1, vvT_val, dg_lit]
    rw [h] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this.symm
  rw [Fin.sum_univ_three, h2] at hv
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have h0 : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]; simp only [hz]; linarith
  have e1 : Real.cos z.arg = v 0 := by
    have := Complex.norm_mul_cos_arg z; rwa [h0, one_mul] at this
  have e2 : Real.sin z.arg = v 1 := by
    have := Complex.norm_mul_sin_arg z; rwa [h0, one_mul] at this
  refine ⟨f, z.arg, hf.map_unitD 0, hf.map_unitD 2, ?_⟩
  rw [h1, refRot_unitD_zero, e1, e2]
  have h3 : v = ![v 0, v 1, 0] := by ext i; fin_cases i <;> simp [h2]
  conv_lhs => rw [h3]
  rw [vvT_eq]; simp

lemma fix_all {f : AutJ .O} (h0 : f (unitD .O 0) = unitD .O 0)
    (h2 : f (unitD .O 2) = unitD .O 2) : ∀ i, f (unitD .O i) = unitD .O i := by
  have h1 : f (unitD .O 1) = unitD .O 1 := by
    have e : unitD .O 1 = oneJ .O - unitD .O 0 - unitD .O 2 := by rw [← sum_unitD]; abel
    rw [e, AutJ.map_sub, AutJ.map_sub, AutJ.map_one', h0, h2]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The rotation of `ℝ⁸` in a triple that fixes `1` fixes an imaginary unit. -/
lemma exists_imag_fixed {A : Oct ≃ₗ[ℝ] Oct} (hT : A ∈ Tri)
    (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) (h1 : A 1 = 1) :
    ∃ v : Oct, Oct.normSq v = 1 ∧ v.re = 0 ∧ A v = v := by
  -- `x ↦ A x̄` has the determinant `-1`
  set M := A * conjL with hM
  have hn : ∀ x, Oct.normSq (M x) = Oct.normSq x := fun x => (hA _).trans (normSq_star x)
  have hMT : M ∉ Tri := fun h => conjL_not_mem (by
    have := Tri.mul_mem (Tri.inv_mem hT) h
    rwa [hM, inv_mul_cancel_left] at this)
  have hdet : LinearMap.det (isoE M hn).toLinearMap = -1 := by
    obtain ⟨l, -, hl⟩ := (isoE M hn).reflections_generate_dim
    have h := parity l
    rw [← hl, pull_isoE] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h hMT
    · exact h
  obtain ⟨z, h0, h2⟩ := exists_neg_eigen _ hdet
  obtain ⟨v, rfl⟩ := oE.surjective z
  have hv0 : v ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have h3 : A (star v) = -v := by
    have e : oE (M (oE.symm (oE v))) = -oE v := h2
    rw [oE.symm_apply_apply, ← map_neg] at e
    exact oE.injective e
  -- `A` keeps the real part
  have hre : ∀ x, (A x).re = x.re := fun x => by
    have e1 : ∀ y : Oct, Oct.normSq (1 + y) = 1 + 2 * y.re + Oct.normSq y := fun y => by
      simp only [Oct.normSq, Quaternion.normSq_def', fst_add, snd_add, fst_one, snd_one,
        Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
        zero_add, Oct.re_def]
      ring
    have e2 := hA (1 + x)
    rw [map_add, h1, e1, e1, hA] at e2; linarith
  have hv1 : v.re = 0 := by
    have e := hre (star v)
    rw [h3, re_star_oct] at e
    have : (-v).re = -v.re := by simp
    linarith
  rw [star_of_re hv1, map_neg, neg_inj] at h3
  have hp : 0 < Oct.normSq v := by
    refine lt_of_le_of_ne (add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg) fun h => ?_
    rw [Oct.normSq] at h
    have e1 := Quaternion.normSq_nonneg (a := v.fst)
    have e2 := Quaternion.normSq_nonneg (a := v.snd)
    exact hv0 (Oct.ext (Quaternion.normSq_eq_zero.1 (by linarith))
      (Quaternion.normSq_eq_zero.1 (by linarith)))
  refine ⟨(√(Oct.normSq v))⁻¹ • v, ?_, ?_, by rw [map_smul, h3]⟩
  · have : ∀ (r : ℝ) (x : Oct), Oct.normSq (r • x) = r ^ 2 * Oct.normSq x := fun r x => by
      simp only [Oct.normSq, fst_smul, snd_smul, Quaternion.normSq_smul]; ring
    rw [this, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [re_smul_oct, hv1, mul_zero]

/-- The idempotent with the diagonal `(1/2, 1/2, 0)` and the entry `w`, `|w| = 1/2`, at `(1,2)`. -/
lemma isPrimIdem_half {w : Oct} (hw : Oct.normSq w = 1 / 4) :
    IsPrimIdem (lO ![1 / 2, 1 / 2, 0] (Pi.single 2 w)) := by
  have hz : Oct.normSq 0 = 0 := by simp [Oct.normSq]
  refine ⟨?_, trace_eq_one_iff.2 ?_⟩
  · rw [Jm_self_lO]
    refine ext_lO ?_ fun k => ?_
    · rw [dg_lO, dg_lO]; funext i
      fin_cases i <;> simp [hw, hz] <;> norm_num
    · rw [en_lO, en_lO]
      have h : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
      fin_cases k <;> simp [h]
  · rw [tr_eq, dg_lO, Fin.sum_univ_three]; simp; norm_num

/-- An automorphism of `H₃(𝕆)` that fixes `E₃₃` fixes an idempotent orthogonal to `E₃₃`. -/
lemma exists_fixed_two {g : AutJ .O} (hg : g (unitD .O 2) = unitD .O 2) :
    ∃ q : H3 .O, IsPrimIdem q ∧ dg q.1 2 = 0 ∧ g q = q := by
  have hd0 : dg (unitD .O 0).1 2 = 0 := by rw [dg_unitD]; simp
  have hcomp : IsCompact {q : H3 .O | IsPrimIdem q ∧ dg q.1 2 = 0} :=
    (isCompact_primIdem .O).inter_right (isClosed_eq (continuous_dg 2) continuous_const)
  obtain ⟨p, ⟨hp, hp2⟩, hmax⟩ := hcomp.exists_isMaxOn ⟨_, isPrimIdem_unitD 0, hd0⟩
    (continuous_ip_aut g).continuousOn
  have hmax : ∀ q : H3 .O, IsPrimIdem q → dg q.1 2 = 0 → ip q.1 (g q).1 ≤ ip p.1 (g p).1 :=
    fun q hq h => hmax ⟨hq, h⟩
  -- an automorphism that fixes `E₃₃` keeps the last diagonal entry
  have hkeep : ∀ f : AutJ .O, f (unitD .O 2) = unitD .O 2 → ∀ x, dg (f x).1 2 = dg x.1 2 :=
    fun f hf x => by
      have h1 : f⁻¹ (unitD .O 2) = unitD .O 2 := by nth_rw 1 [← hf]; exact AutJ.inv_apply _ _
      rw [← ip_unitD, ← ip_unitD, ip_move, h1]
  have hinv : ∀ {f : AutJ .O} {x : H3 .O}, f x = x → f⁻¹ x = x := fun {f x} h => by
    nth_rw 1 [← h]; exact AutJ.inv_apply _ _
  obtain ⟨f₁, θ₁, -, h12, h1⟩ := exists_stab_three hp hp2
  set f₂ := (refRot .O θ₁)⁻¹ * f₁ with hf₂
  have h21 : f₂ p = unitD .O 0 := by rw [hf₂, AutJ.mul_apply, h1, AutJ.inv_apply]
  have h22 : f₂ (unitD .O 2) = unitD .O 2 := by
    rw [hf₂, AutJ.mul_apply, h12, refRot_inv, refRot_unitD_two]
  obtain ⟨f₃, θ, h30, h32, h3⟩ := exists_stab_three ((hp.map g).map f₂)
    (by rw [hkeep _ h22, hkeep _ hg, hp2])
  set u := f₃ * f₂ with hu
  have hu2 : u (unitD .O 2) = unitD .O 2 := by rw [hu, AutJ.mul_apply, h22, h32]
  have hup : u p = unitD .O 0 := by rw [hu, AutJ.mul_apply, h21, h30]
  have hup' : u⁻¹ (unitD .O 0) = p := by rw [← hup, AutJ.inv_apply]
  set g₂ := u * g * u⁻¹ with hg₂
  have hg0 : g₂ (unitD .O 0) = refRot .O θ (unitD .O 0) := by
    rw [hg₂, AutJ.mul_apply, AutJ.mul_apply, hup', hu, AutJ.mul_apply, h3]
  have hg2 : g₂ (unitD .O 2) = unitD .O 2 := by
    rw [hg₂, AutJ.mul_apply, AutJ.mul_apply, hinv hu2, hg, hu2]
  have hm2 : ∀ q : H3 .O, IsPrimIdem q → dg q.1 2 = 0 →
      ip q.1 (g₂ q).1 ≤ ip (unitD .O 0).1 (g₂ (unitD .O 0)).1 := fun q hq hq2 => by
    have e : ∀ x : H3 .O, ip x.1 (g₂ x).1 = ip (u⁻¹ x).1 (g (u⁻¹ x)).1 := fun x => by
      rw [hg₂, AutJ.mul_apply, AutJ.mul_apply, ip_move]
    rw [e, e, hup']
    exact hmax _ (hq.map _) (by rw [hkeep _ (hinv hu2), hq2])
  suffices h2 : ∃ q : H3 .O, IsPrimIdem q ∧ dg q.1 2 = 0 ∧ g₂ q = q by
    obtain ⟨q, hq, hq2, h3⟩ := h2
    refine ⟨u⁻¹ q, hq.map _, by rw [hkeep _ (hinv hu2), hq2], ?_⟩
    have h4 := congrArg (fun x => u⁻¹ x) h3
    simp only [hg₂, AutJ.mul_apply, AutJ.inv_apply] at h4
    exact h4
  set k := (refRot .O θ)⁻¹ * g₂ with hk
  have hk0 : k (unitD .O 0) = unitD .O 0 := by rw [hk, AutJ.mul_apply, hg0, AutJ.inv_apply]
  have hk2 : k (unitD .O 2) = unitD .O 2 := by
    rw [hk, AutJ.mul_apply, hg2, refRot_inv, refRot_unitD_two]
  have hgk : g₂ = refRot .O θ * k := by rw [hk, mul_inv_cancel_left]
  have hcs := Real.cos_sq_add_sin_sq θ
  by_cases hs : Real.sin θ = 0
  · refine ⟨_, isPrimIdem_unitD 0, hd0, ?_⟩
    have hc1 : Real.cos θ ^ 2 = 1 := by rw [hs] at hcs; linarith
    rw [hg0, refRot_unitD_zero, hs, hc1]; simp
  -- `k` fixes `E₁₂ + E₂₁`
  have hY : k (X 2 1) = X 2 1 := by
    by_cases hc : Real.cos θ = 0
    · have hv : ip (unitD .O 0).1 (g₂ (unitD .O 0)).1 = 0 := by
        have : dg (X 2 1).1 = 0 := dg_lO _ _
        rw [hg0, refRot_unitD_zero, hc, ip_add_right, ip_add_right, ip_smul_right,
          ip_smul_right, ip_smul_right, ip_unitD, ip_unitD, ip_unitD, this, dg_unitD, dg_unitD]
        simp
      have hU : g₂ (unitD .O 0 + unitD .O 1) = unitD .O 0 + unitD .O 1 := by
        have h1 : unitD .O 0 + unitD .O 1 = oneJ .O - unitD .O 2 := by rw [← sum_unitD]; abel
        rw [h1, AutJ.map_sub, AutJ.map_one', hg2]
      have hU2 : ip (unitD .O 0 + unitD .O 1).1 (unitD .O 0 + unitD .O 1).1 = 2 := by
        rw [ip_add_left, ip_add_right, ip_add_right, ip_unitD, ip_unitD, ip_unitD, ip_unitD,
          dg_unitD, dg_unitD]
        simp; norm_num
      have hq : ∀ e : ℝ, e ^ 2 = 1 → ip ((unitD .O 0 + unitD .O 1 + e • X 2 1)).1
          (g₂ (unitD .O 0 + unitD .O 1 + e • X 2 1)).1 ≤ 0 := fun e he => by
        have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h3 : IsPrimIdem (vvT .O ![1 / √2, e / √2, 0]) := by
          refine isPrimIdem_vvT .O ?_
          rw [Fin.sum_univ_three]
          change (1 / √2) ^ 2 + (e / √2) ^ 2 + 0 ^ 2 = 1
          rw [div_pow, div_pow, h2, he]; norm_num
        have h4 : unitD .O 0 + unitD .O 1 + e • X 2 1 =
            (2 : ℝ) • vvT .O ![1 / √2, e / √2, 0] := by
          have h5 : 1 / √2 * (e / √2) = 1 / 2 * e := by
            rw [div_mul_div_comm, ← sq, h2]; ring
          rw [vvT_eq, div_pow, div_pow, h2, he, h5, one_pow]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, mul_zero,
            zero_mul, add_zero, smul_add, smul_smul]
          have h6 : 2 * (1 / 2 * e) = e := by ring
          rw [h6, mul_one_div_cancel two_ne_zero, one_smul, one_smul]
        have h6 := hm2 _ h3 (by rw [vvT_val, dg_lit]; simp)
        rw [hv] at h6
        rw [h4, AutJ.map_smul, ip_smul_left, ip_smul_right]; linarith
      have h1 := hq 1 (by norm_num)
      have h2 := hq (-1) (by norm_num)
      set U := unitD .O 0 + unitD .O 1
      simp only [AutJ.map_add, AutJ.map_smul, ip_add_left, ip_add_right, ip_smul_left,
        ip_smul_right] at h1 h2
      rw [hU, hU2] at h1 h2
      have h3 : ∀ y : H3 .O, ip (X 2 1).1 y.1 = 2 * (co (2, 0) y.1).re := fun y => by
        rw [ip_X, ← re_star_mul, star_one_oct, one_mul_oct]; rfl
      have h4 : ip (X 2 1).1 (g₂ (X 2 1)).1 = -ip (X 2 1).1 (k (X 2 1)).1 := by
        have hs1 : Real.sin θ ^ 2 = 1 := by rw [hc] at hcs; linarith
        rw [h3, h3, hgk, AutJ.mul_apply, (co_refRot θ _).2.2.1, hc, hs1]
        simp
      have h5 : ip (X 2 1).1 (X 2 1).1 = 2 := by rw [ip_X, en_X, inn_self]; simp [Oct.normSq]
      exact eq_of_ip (AutJ.ip_map _ _ _) (by rw [h5]; linarith)
    · exact fix_X_of_max hk0 (mul_ne_zero hc hs) (by rw [← hgk]; exact hm2)
  -- `k` fixes the three idempotents, and it fixes an imaginary unit of the entry `(1,2)`
  have hk3 := fix_all hk0 hk2
  obtain ⟨A, hA⟩ := exists_IsDg hk3
  have hkX : ∀ a, k (X 2 a) = X 2 (A 2 a) := fun a => by
    rw [map_X hk3, hA.entry, en_X]
  have hA1 : A 2 1 = 1 := by
    have := congrArg (fun x => en x 2) hY
    simpa only [hkX, en_X] using this
  obtain ⟨v, hv, hv0, hv1⟩ := exists_imag_fixed hA.tri.2 hA.tri.1 hA1
  have hrX : refRot .O θ (X 2 v) = X 2 v := by
    have e : (X 2 v).1 = X12 v := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [X, lO, lit, X12, ofR_zero]
    refine Subtype.ext ?_
    rw [refRot_apply, e]; exact (refRot_fixed θ).2 v hv0
  have hqe : (1 / 2 : ℝ) • (unitD .O 0 + unitD .O 1 + X 2 v) =
      lO ![1 / 2, 1 / 2, 0] (Pi.single 2 ((1 / 2 : ℝ) • v)) := by
    rw [unitD_lO, unitD_lO, X, lO_add, lO_add, lO_smul]
    refine ext_lO ?_ fun k => ?_
    · rw [dg_lO, dg_lO]; funext i; fin_cases i <;> simp
    · rw [en_lO, en_lO]; fin_cases k <;> simp
  refine ⟨(1 / 2 : ℝ) • (unitD .O 0 + unitD .O 1 + X 2 v), ?_, ?_, ?_⟩
  · have hn : Oct.normSq ((1 / 2 : ℝ) • v) = 1 / 4 := by
      have : ∀ (r : ℝ) (x : Oct), Oct.normSq (r • x) = r ^ 2 * Oct.normSq x := fun r x => by
        simp only [Oct.normSq, fst_smul, snd_smul, Quaternion.normSq_smul]; ring
      rw [this, hv]; norm_num
    rw [hqe]; exact isPrimIdem_half hn
  · rw [hqe, dg_lO]; simp
  · have h1 : unitD .O 0 + unitD .O 1 = oneJ .O - unitD .O 2 := by rw [← sum_unitD]; abel
    rw [hgk, AutJ.mul_apply, AutJ.map_smul, AutJ.map_smul, AutJ.map_add, AutJ.map_add, hkX, hv1,
      hrX, h1, AutJ.map_sub, AutJ.map_sub, AutJ.map_one', AutJ.map_one', hk2, refRot_unitD_two]

/-- **Every automorphism of `H₃(𝕆)` is conjugate to one that fixes `E₁₁`, `E₂₂` and `E₃₃`.** -/
theorem exists_conj_diag (g : AutJ .O) : ∃ (h : AutJ .O) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)),
    IsDg (h * g * h⁻¹) A := by
  have hinv : ∀ {f : AutJ .O} {x y : H3 .O}, f x = y → f⁻¹ y = x := fun {f x y} h => by
    rw [← h]; exact AutJ.inv_apply _ _
  obtain ⟨p, hp, h1⟩ := exists_fixed g
  obtain ⟨u, hu⟩ := exists_move hp
  obtain ⟨w, hw⟩ := exists_move (isPrimIdem_unitD 2)
  set h₁ := w⁻¹ * u with hh₁
  have e1 : h₁ p = unitD .O 2 := by rw [hh₁, AutJ.mul_apply, hu, hinv hw]
  set g₁ := h₁ * g * h₁⁻¹ with hg₁
  have e2 : g₁ (unitD .O 2) = unitD .O 2 := by
    rw [hg₁, AutJ.mul_apply, AutJ.mul_apply, hinv e1, h1, e1]
  obtain ⟨q, hq, hq2, h2⟩ := exists_fixed_two e2
  obtain ⟨f, θ, -, h3, h4⟩ := exists_stab_three hq hq2
  set h₂ := (refRot .O θ)⁻¹ * f with hh₂
  have e3 : h₂ q = unitD .O 0 := by rw [hh₂, AutJ.mul_apply, h4, AutJ.inv_apply]
  have e4 : h₂ (unitD .O 2) = unitD .O 2 := by
    rw [hh₂, AutJ.mul_apply, h3, refRot_inv, refRot_unitD_two]
  have e5 : h₂ * h₁ * g * (h₂ * h₁)⁻¹ = h₂ * g₁ * h₂⁻¹ := by rw [hg₁]; group
  set g₂ := h₂ * g₁ * h₂⁻¹ with hg₂
  have k0 : g₂ (unitD .O 0) = unitD .O 0 := by
    rw [hg₂, AutJ.mul_apply, AutJ.mul_apply, hinv e3, h2, e3]
  have k2 : g₂ (unitD .O 2) = unitD .O 2 := by
    rw [hg₂, AutJ.mul_apply, AutJ.mul_apply, hinv e4, e2, e4]
  obtain ⟨A, hA⟩ := exists_IsDg (fix_all k0 k2)
  exact ⟨h₂ * h₁, A, by rw [e5]; exact hA⟩

end RotationSeparation
