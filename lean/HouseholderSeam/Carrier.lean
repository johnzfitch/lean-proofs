/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 7.1, the clause on the
carrier: `F₄ = Aut H₃(𝕆)` acts irreducibly on the trace-free part `𝒥°`, of dimension `26`, and
the square of a family of invariant quadratic forms on it is `c(y) (tr x²)²` with `c(y) > 0`.

The algebra `H₃(𝕆)`, its automorphism group and the transitivity of this group on the primitive
idempotents come from the library `RotationSeparation`. The paper cites the irreducibility. The
proof here: an invariant subspace `W ≠ 0` contains an element with `x₁₁ ≠ 0`, since the primitive
idempotents separate the points of `H₃(𝕆)`. The mean of `x` over the diagonal signs and the exchange
of the coordinates `2, 3` is a multiple of `E₁₁ - I/3`. So `W` contains `p - I/3` for every
primitive idempotent `p`, and these elements span `𝒥°`.
-/
import HouseholderSeam.Quartic
import RotationSeparation.FixedPoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace HouseholderSeam

open Matrix RotationSeparation

/-! ### The idempotents separate the points -/

/-- The idempotent with `0` at the place `k` of the diagonal, `1/2` at the other two places, and the
entry `w`, `|w| = 1/2`, opposite to `k`. -/
lemma isPrimIdem_half' (k : Fin 3) {w : Oct} (hw : Oct.normSq w = 1 / 4) :
    IsPrimIdem (lO (fun i => if i = k then 0 else 1 / 2) (Pi.single k w)) := by
  have hz : Oct.normSq 0 = 0 := by simp [Oct.normSq]
  have h : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  refine ⟨?_, trace_eq_one_iff.2 ?_⟩
  · rw [Jm_self_lO]
    refine ext_lO ?_ fun l => ?_
    · rw [dg_lO, dg_lO]; funext i
      fin_cases k <;> fin_cases i <;> simp [hw, hz] <;> norm_num
    · rw [en_lO, en_lO]
      fin_cases k <;> fin_cases l <;> simp [h]
  · rw [tr_eq, dg_lO, Fin.sum_univ_three]
    fin_cases k <;> simp [h]

lemma isPrimIdem_unitD (i : Fin 3) : IsPrimIdem (unitD .O i) := by
  rw [unitD_eq]
  exact isPrimIdem_vvT _ (by simp [Pi.single_apply])

lemma ip_nonneg (x : H3 .O) : 0 ≤ ip x.1 x.1 := by
  rw [ip_self]
  exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Finset.sum_nonneg fun w _ => mul_nonneg zero_le_two (Complex.normSq_nonneg _))

lemma eq_zero_of_coord {x : H3 .O} (h1 : ∀ i, dg x.1 i = 0) (h2 : ∀ k, en x k = 0) : x = 0 := by
  have h : (0 : H3 .O) = lO 0 0 := by
    have := lO_smul 0 0 0
    rwa [zero_smul, zero_smul, zero_smul] at this
  rw [h]
  exact ext_lO (by rw [dg_lO]; exact funext h1) fun k => by rw [en_lO]; exact h2 k

lemma normSq_nonneg' (a : Oct) : 0 ≤ Oct.normSq a :=
  add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg

lemma eq_zero_of_normSq {a : Oct} (h : Oct.normSq a = 0) : a = 0 := by
  have h1 := (add_eq_zero_iff_of_nonneg (Quaternion.normSq_nonneg (a := a.fst))
    (Quaternion.normSq_nonneg (a := a.snd))).1 h
  exact Oct.ext (Quaternion.normSq_eq_zero.1 h1.1) (Quaternion.normSq_eq_zero.1 h1.2)

lemma eq_zero_of_ip_self {x : H3 .O} (h : ip x.1 x.1 = 0) : x = 0 := by
  rw [ip_en] at h
  simp only [inn_self, Fin.sum_univ_three] at h
  have h0 := normSq_nonneg' (en x 0)
  have h1 := normSq_nonneg' (en x 1)
  have h2 := normSq_nonneg' (en x 2)
  refine eq_zero_of_coord (fun i => ?_) fun k => eq_zero_of_normSq ?_
  · fin_cases i <;> (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; nlinarith)
  · fin_cases k <;> (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; nlinarith)

/-- An element of `H₃(𝕆)` that is orthogonal to all primitive idempotents is `0`. -/
theorem eq_zero_of_ip_idem {x : H3 .O} (h : ∀ p : H3 .O, IsPrimIdem p → ip p.1 x.1 = 0) :
    x = 0 := by
  have h1 : ∀ i, dg x.1 i = 0 := fun i => by
    rw [← ip_unitD]; exact h _ (isPrimIdem_unitD i)
  refine eq_zero_of_coord h1 fun k => ?_
  by_contra hne
  have hp : 0 < Oct.normSq (en x k) :=
    lt_of_le_of_ne (normSq_nonneg' _) fun h => hne (eq_zero_of_normSq h.symm)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 * √(Oct.normSq (en x k)))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; have := Real.sqrt_pos.2 hp; positivity
  have hw : Oct.normSq (r • en x k) = 1 / 4 := by
    have h2 : Oct.normSq (r • en x k) = r ^ 2 * Oct.normSq (en x k) := by
      simp only [Oct.normSq, Oct.fst_smul, Oct.snd_smul, Quaternion.normSq_smul]; ring
    rw [h2, hr, inv_pow, mul_pow, Real.sq_sqrt hp.le]
    field_simp; norm_num
  have h3 := h _ (isPrimIdem_half' k hw)
  have h4 : ∀ y, inn 0 y = 0 := fun y => by rw [← re_mul_star, zero_mul]; rfl
  have h5 : inn (r • en x k) (en x k) = r * Oct.normSq (en x k) := by
    rw [← re_mul_star, smul_mul_oct, re_smul_oct, re_mul_star, inn_self]
  rw [ip_en] at h3
  simp only [h1, mul_zero, Finset.sum_const_zero, zero_add, en_lO] at h3
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl, h4])
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, h5] at h3
  have := mul_pos hr0 hp
  linarith

/-! ### Diagonal signs and the exchange of two coordinates -/

/-- The diagonal matrix with the signs `s`, as an orthogonal matrix. -/
def signO (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1) : orthogonalGroup (Fin 3) ℝ :=
  ⟨diagonal s, (mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext hs))⟩

lemma conjR_signO (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1) (x : H3 .O) :
    dg (conjR .O (signO s hs) x).1 = dg x.1 ∧
      ∀ k, en (conjR .O (signO s hs) x) k = (s (k + 1) * s (k + 2)) • en x k := by
  have h : ∀ i j, (conjR .O (signO s hs) x).1 i j = (s i * s j) • x.1 i j := fun i j => by
    rw [conjR_apply, rotR_apply]
    change ∑ b, ∑ a, (diagonal s i a * diagonal s j b) • x.1 a b = _
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i, diagonal_apply_eq, diagonal_apply_eq]
    · intro a _ ha; rw [diagonal_apply_ne' _ ha, zero_mul, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h
    · intro b _ hb
      exact Finset.sum_eq_zero fun a _ => by rw [diagonal_apply_ne' _ hb, mul_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ j) h
  refine ⟨funext fun i => ?_, fun k => h _ _⟩
  rw [dg, h, hs, one_smul]; rfl

/-- The exchange of the coordinates `2` and `3`, as an orthogonal matrix. -/
def swapO : orthogonalGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, 0, 1; 0, 1, 0], (mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
    ext i j
    rw [mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp)⟩

lemma dg_swapO (x : H3 .O) :
    dg (conjR .O swapO x).1 = ![dg x.1 0, dg x.1 2, dg x.1 1] := by
  funext i
  rw [dg, conjR_apply, rotR_apply]
  simp only [Fin.sum_univ_three, swapO]
  fin_cases i <;> simp [dg]

lemma en_swapO (d : Fin 3 → ℝ) (k : Fin 3) : en (conjR .O swapO (lO d 0)) k = 0 := by
  have h : ∀ i j, i ≠ j → (lO d 0).1 i j = 0 := fun i j hij => by
    change lit d 0 i j = 0
    fin_cases i <;> fin_cases j <;> simp [lit] at hij ⊢
  rw [en, conjR_apply, rotR_apply]
  simp only [Fin.sum_univ_three, swapO]
  fin_cases k <;> simp [h]

/-! ### Irreducibility -/

/-- The trace-free part `p - I/3` of a primitive idempotent, as an element of `𝒥°`. -/
noncomputable def trFree (p : H3 .O) (hp : IsPrimIdem p) : VJ .O :=
  ⟨p - (1 / 3 : ℝ) • oneJ .O, by
    rw [mem_VJ]
    have h : (p - (1 / 3 : ℝ) • oneJ .O).1 = p.1 + (-(1 / 3) : ℝ) • (oneJ .O).1 := by
      rw [neg_smul, ← sub_eq_add_neg]; rfl
    rw [h, tr_add, tr_smul, tr_oneJ, trace_eq_one_iff.1 hp.2]; norm_num⟩

lemma ip_oneJ (x : H3 .O) : ip x.1 (oneJ .O).1 = tr x.1 := by
  have h := one_Jm x
  rw [ip_symm]
  change tr (Jm (oneJ .O) x).1 = _
  rw [h]

/-- A vector of `𝒥°` that is orthogonal to `p - I/3` for every primitive idempotent `p` is `0`. -/
lemma eq_zero_of_ip_trFree {y : VJ .O} (h : ∀ p hp, ip (trFree p hp).1.1 y.1.1 = 0) : y = 0 := by
  refine Subtype.ext (eq_zero_of_ip_idem fun p hp => ?_)
  have h1 := h p hp
  have h2 : (trFree p hp).1 + (1 / 3 : ℝ) • oneJ .O = p := sub_add_cancel _ _
  rw [← h2, ip_add_left, h1, ip_smul_left, ip_symm, ip_oneJ, mem_VJ.1 y.2, mul_zero, add_zero]

/-- Orthonormal coordinates on `𝒥°` for the trace form `⟨x, y⟩ = tr (x ∘ y)`. -/
theorem exists_coord :
    ∃ e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ), ∀ x y : VJ .O, ip x.1.1 y.1.1 = e x ⬝ᵥ e y := by
  let c : InnerProductSpace.Core ℝ (VJ .O) :=
    { inner := fun x y => ip x.1.1 y.1.1
      conj_inner_symm := fun x y => ip_symm _ _
      re_inner_nonneg := fun x => ip_nonneg _
      add_left := fun x y z => ip_add_left _ _ _
      smul_left := fun x y r => ip_smul_left _ _ _
      definite := fun x h => Subtype.ext (eq_zero_of_ip_self h) }
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  let b := (stdOrthonormalBasis ℝ (VJ .O)).reindex (finCongr (finrank_VJ .O : _ = 26))
  refine ⟨b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin 26 → ℝ)), fun x y => ?_⟩
  have h : ip x.1.1 y.1.1 = inner ℝ x y := rfl
  rw [h, ← b.repr.inner_map_map x y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- A subspace of `𝒥°` that contains `p - I/3` for every primitive idempotent `p` is `𝒥°`. -/
lemma eq_top_of_trFree_mem {W : Submodule ℝ (VJ .O)} (h : ∀ p hp, trFree p hp ∈ W) : W = ⊤ := by
  by_contra hW
  obtain ⟨f, hf, hWf⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  obtain ⟨e, he⟩ := exists_coord
  obtain ⟨z, hz⟩ : ∃ z : Fin 26 → ℝ, ∀ w, f (e.symm w) = z ⬝ᵥ w := by
    refine ⟨(dotProductEquiv ℝ (Fin 26)).symm (f ∘ₗ e.symm.toLinearMap), fun w => ?_⟩
    have := LinearMap.congr_fun ((dotProductEquiv ℝ (Fin 26)).apply_symm_apply
      (f ∘ₗ e.symm.toLinearMap)) w
    exact this.symm
  have h0 : e.symm z = 0 := eq_zero_of_ip_trFree fun p hp => by
    rw [he, e.apply_symm_apply, dotProduct_comm, ← hz, e.symm_apply_apply]
    exact hWf (h p hp)
  have hz0 : z = 0 := by
    rw [← e.apply_symm_apply z, h0, map_zero]
  exact hf (LinearMap.ext fun x => by
    rw [← e.symm_apply_apply x, hz, hz0, zero_dotProduct]; rfl)

/-- `F₄ = Aut H₃(𝕆)` acts irreducibly on the trace-free part `𝒥°` of `H₃(𝕆)`. -/
theorem carrier_irreducible (W : Submodule ℝ (VJ .O))
    (hW : ∀ g : AutJ .O, ∀ w ∈ W, onV g w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- an element of `W` with `x₁₁ ≠ 0`
  obtain ⟨p, hp, hxp⟩ : ∃ p : H3 .O, IsPrimIdem p ∧ ip p.1 x.1.1 ≠ 0 := by
    by_contra! h
    exact hx0 (Subtype.ext (eq_zero_of_ip_idem h))
  obtain ⟨g, hg⟩ := exists_move hp
  obtain ⟨y, hy⟩ : ∃ y : VJ .O, y = onV g x := ⟨_, rfl⟩
  have hyW : y ∈ W := hy ▸ hW g x hx
  have hy0 : dg y.1.1 0 ≠ 0 := by
    rw [← ip_unitD, ← hg, hy, onV_apply, AutJ.ip_map]; exact hxp
  -- the mean over the diagonal signs
  have hs1 : ∀ i, (![1, -1, -1] : Fin 3 → ℝ) i * ![1, -1, -1] i = 1 := by
    intro i; fin_cases i <;> simp
  have hs2 : ∀ i, (![-1, 1, -1] : Fin 3 → ℝ) i * ![-1, 1, -1] i = 1 := by
    intro i; fin_cases i <;> simp
  have hs3 : ∀ i, (![-1, -1, 1] : Fin 3 → ℝ) i * ![-1, -1, 1] i = 1 := by
    intro i; fin_cases i <;> simp
  obtain ⟨z, hz⟩ : ∃ z : VJ .O, z = y + onV (conjR .O (signO _ hs1)) y +
    onV (conjR .O (signO _ hs2)) y + onV (conjR .O (signO _ hs3)) y := ⟨_, rfl⟩
  have hzW : z ∈ W := hz ▸ W.add_mem (W.add_mem (W.add_mem hyW (hW _ _ hyW)) (hW _ _ hyW))
    (hW _ _ hyW)
  have hz1 : z.1 = lO ((4 : ℝ) • dg y.1.1) 0 := by
    refine ext_lO ?_ fun k => ?_
    · have h : z.1 = y.1 + conjR .O (signO _ hs1) y.1 + conjR .O (signO _ hs2) y.1 +
        conjR .O (signO _ hs3) y.1 := congrArg Subtype.val hz
      rw [dg_lO, h]; funext i
      change dg (y.1.1 + (conjR .O (signO _ hs1) y.1).1 + (conjR .O (signO _ hs2) y.1).1 +
        (conjR .O (signO _ hs3) y.1).1) i = 4 * dg y.1.1 i
      rw [dg_add, dg_add, dg_add, (conjR_signO _ hs1 _).1, (conjR_signO _ hs2 _).1,
        (conjR_signO _ hs3 _).1]
      ring
    · have h : z.1 = y.1 + conjR .O (signO _ hs1) y.1 + conjR .O (signO _ hs2) y.1 +
        conjR .O (signO _ hs3) y.1 := congrArg Subtype.val hz
      rw [en_lO, h, en_add, en_add, en_add, (conjR_signO _ hs1 _).2, (conjR_signO _ hs2 _).2,
        (conjR_signO _ hs3 _).2]
      fin_cases k <;> simp
  -- the exchange of the coordinates `2, 3`
  have htr : dg y.1.1 0 + dg y.1.1 1 + dg y.1.1 2 = 0 := by
    have := mem_VJ.1 y.2
    rwa [tr_eq, Fin.sum_univ_three] at this
  have hE : (12 * dg y.1.1 0) • trFree (unitD .O 0) (isPrimIdem_unitD 0) =
      z + onV (conjR .O swapO) z := by
    refine Subtype.ext ?_
    change (12 * dg y.1.1 0) • (unitD .O 0 - (1 / 3 : ℝ) • oneJ .O) = z.1 + conjR .O swapO z.1
    have h1 : oneJ .O = lO 1 0 := by
      refine ext_lO ?_ fun k => ?_
      · rw [dg_lO]; exact dg_bld _ _
      · have h : (oneJ .O).1 = lit (fun _ => 1) fun _ => oct fun _ => 0 := rfl
        rw [en_lO, en, h, lit_entry]; exact oct_zero
    have h2 : conjR .O swapO z.1 = lO ![dg z.1.1 0, dg z.1.1 2, dg z.1.1 1] 0 := by
      refine ext_lO (by rw [dg_lO, dg_swapO]) fun k => ?_
      rw [en_lO, hz1, en_swapO]; rfl
    have h3 : (unitD .O 0 - (1 / 3 : ℝ) • oneJ .O) =
        unitD .O 0 + (-(1 / 3) : ℝ) • oneJ .O := by rw [neg_smul, ← sub_eq_add_neg]
    have hd : dg z.1.1 = (4 : ℝ) • dg y.1.1 := by rw [hz1, dg_lO]
    rw [h2, hd, hz1, h3, h1, unitD_lO, lO_smul, lO_add, lO_smul, lO_add]
    refine ext_lO ?_ fun k => ?_
    · rw [dg_lO, dg_lO]; funext i
      fin_cases i <;> simp <;> linarith
    · rw [en_lO, en_lO]; simp
  have hEW : trFree (unitD .O 0) (isPrimIdem_unitD 0) ∈ W := by
    have h1 := W.smul_mem (12 * dg y.1.1 0)⁻¹ (hE ▸ W.add_mem hzW (hW _ _ hzW))
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hy0), one_smul] at h1
  -- transitivity on the idempotents
  refine eq_top_of_trFree_mem fun q hq => ?_
  obtain ⟨h, hh⟩ := exists_move hq
  have h1 := hW h⁻¹ _ hEW
  convert h1 using 1
  refine Subtype.ext ?_
  change q - (1 / 3 : ℝ) • oneJ .O = h⁻¹ (unitD .O 0 - (1 / 3 : ℝ) • oneJ .O)
  rw [AutJ.map_sub, AutJ.map_smul, AutJ.map_one', ← hh, AutJ.inv_apply]

/-! ### The normal form -/

/-- The group `F₄` in orthonormal coordinates of `𝒥°`, a subgroup of `O(26)`. -/
def carrierGroup (e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ)) : Subgroup (orthogonalGroup (Fin 26) ℝ) where
  carrier := {A | ∃ g : AutJ .O, ∀ x, A.1 *ᵥ e x = e (onV g x)}
  one_mem' := ⟨1, fun x => one_mulVec _⟩
  mul_mem' := by
    rintro A B ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g * h, fun x => ?_⟩
    change (A.1 * B.1) *ᵥ e x = _
    rw [← mulVec_mulVec, hh, hg]; rfl
  inv_mem' := by
    rintro A ⟨g, hg⟩
    refine ⟨g⁻¹, fun x => ?_⟩
    have h1 : x = onV g (onV g⁻¹ x) := Subtype.ext (AutJ.apply_inv g x.1).symm
    conv_lhs => rw [h1, ← hg]
    have h2 : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    rw [mulVec_mulVec, h2, one_mulVec]

/-- Every automorphism of `H₃(𝕆)` gives an element of `carrierGroup e`. -/
lemma exists_mem_carrierGroup {e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ)}
    (he : ∀ x y : VJ .O, ip x.1.1 y.1.1 = e x ⬝ᵥ e y) (g : AutJ .O) :
    ∃ A ∈ carrierGroup e, ∀ x, A.1 *ᵥ e x = e (onV g x) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 26) (Fin 26) ℝ, ∀ x, M *ᵥ e x = e (onV g x) := by
    refine ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ onV g ∘ₗ e.symm.toLinearMap), fun x => ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    change e (onV g (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have h1 : ∀ v w, (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ w := fun v w => by
    rw [← e.apply_symm_apply v, ← e.apply_symm_apply w, hM, hM, ← he, ← he, onV_apply, onV_apply,
      AutJ.ip_map]
  have h2 : Mᵀ * M = 1 := by
    ext i j
    have h3 := h1 (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct] at h3
    rw [mul_apply, one_apply, ← Pi.single_apply]
    exact h3.trans (by rw [Pi.single_comm])
  exact ⟨⟨M, (mem_orthogonalGroup_iff' (Fin 26) ℝ).2 h2⟩, ⟨g, hM⟩, hM⟩

/-- `F₄` acts irreducibly on `ℝ^26`, in every system of orthonormal coordinates of `𝒥°`. -/
theorem carrierGroup_irreducible {e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ)}
    (he : ∀ x y : VJ .O, ip x.1.1 y.1.1 = e x ⬝ᵥ e y) : ActsIrreducibly (carrierGroup e) := by
  intro W hW
  have h := carrier_irreducible (W.comap e.toLinearMap) fun g w hw => by
    obtain ⟨A, hA, h⟩ := exists_mem_carrierGroup he g
    change e (onV g w) ∈ W
    rw [← h]; exact hW A hA _ hw
  refine h.imp (fun h => ?_) fun h => ?_
  · refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have h1 : e.symm w ∈ W.comap e.toLinearMap := by
      change e (e.symm w) ∈ W; rwa [e.apply_symm_apply]
    rw [h, Submodule.mem_bot] at h1
    rw [← e.apply_symm_apply w, h1, map_zero]
  · refine Submodule.eq_top_iff'.2 fun w => ?_
    have h1 : e.symm w ∈ W.comap e.toLinearMap := h ▸ Submodule.mem_top
    change e (e.symm w) ∈ W at h1
    rwa [e.apply_symm_apply] at h1

/-- **Proposition 7.1** on the carrier, `G = F₄` acting on `𝒥°`, `m = 26`: if `S(·, y)` is a family
of nonzero quadratic forms on the trace-free part of `H₃(𝕆)` that are invariant under all
automorphisms, then `S² = c(y) (tr x²)²` with `c(y) > 0`, and the zero locus is `x = 0`. Here
`ip x x = tr (x ∘ x)` is the square of the norm of `x`. -/
theorem quartic_normal_form_carrier {Y : Type*} (S : Y → QuadraticForm ℝ (VJ .O))
    (h0 : ∀ y, S y ≠ 0) (hS : ∀ y (g : AutJ .O) x, S y (onV g x) = S y x) :
    ∃ c : Y → ℝ, (∀ y, 0 < c y) ∧ (∀ y x, S y x ^ 2 = c y * ip x.1.1 x.1.1 ^ 2) ∧
      ∀ y x, S y x ^ 2 = 0 ↔ x = 0 := by
  obtain ⟨e, he⟩ := exists_coord
  have hSe : ∀ y x, (S y).comp e.symm.toLinearMap (e x) = S y x := fun y x => by
    rw [QuadraticMap.comp_apply]
    exact congrArg (S y) (e.symm_apply_apply x)
  obtain ⟨c, hc, h1, h2⟩ := quartic_normal_form (carrierGroup_irreducible he)
    (fun y => (S y).comp e.symm.toLinearMap)
    (fun y h => h0 y (QuadraticMap.ext fun x => by rw [← hSe, h]; rfl))
    (fun y A hA u => by
      obtain ⟨g, hg⟩ := hA
      obtain ⟨x, rfl⟩ := e.surjective u
      rw [hg, hSe, hSe, hS])
  refine ⟨c, hc, fun y x => ?_, fun y x => ?_⟩
  · have h3 : ∑ i, e x i ^ 2 = ip x.1.1 x.1.1 := by
      rw [he]; exact Finset.sum_congr rfl fun i _ => pow_two _
    rw [← hSe, h1, h3]
  · rw [← hSe, h2]; exact e.map_eq_zero_iff

end HouseholderSeam
