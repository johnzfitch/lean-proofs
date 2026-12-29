/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.15(4): any two Jordan subalgebras of `J` with the unit `e` that are isomorphic to
`H₃(ℂ)` are conjugate under `F₄`.

Let `χ : Herm3 → J` be a copy of `H₃(ℂ)`. The images of the three diagonal matrix units form a
Jordan frame, and an automorphism moves it to the diagonal frame. Then `χ` maps the three
off-diagonal places of a hermitian matrix into the three entries of `J`, by three isometries
`ℂ → 𝕆` with the relation of a triple. An automorphism that fixes the frame makes them unital; then
they are one homomorphism `ℂ → 𝕆`, and a last automorphism moves the image of `i` to `±i`. The sign
is removed by the complex conjugation `kap`. So for every copy there is an automorphism `g` with
`g (χ y) = phi y`, and the compact factor of a pair in any copy is given by the formula of the
standard copy.
-/
import AlbertPairChannels.CopyIso
import AlbertPairChannels.ClassAngles
import AlbertPairChannels.FrameForms

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-! ### The hermitian matrix of an element of the standard copy -/

/-- The hermitian matrix of an element of `J`. On the standard copy this is the inverse of
`phi`. -/
noncomputable def back : J →ₗ[ℝ] Herm3 := yp.codRestrict Herm3 yp_herm

lemma back_phi (y : Herm3) : back (phi (y : M3)) = y := Subtype.ext (yp_phi y.2)

lemma phi_back {x : J} (hx : mp x = 0) : phi (back x : M3) = x := (eq_phi hx).symm

lemma back_one : back 1 = hone := by
  rw [← phi_one]; exact back_phi hone

lemma back_mul {x y : J} (hx : mp x = 0) (hy : mp y = 0) :
    back (x * y) = hmul (back x) (back y) := by
  have h := isCopy_phi.map_mul (back x) (back y)
  change phi (hmul (back x) (back y) : M3) = phi (back x : M3) * phi (back y : M3) at h
  rw [phi_back hx, phi_back hy] at h
  rw [← h, back_phi]

lemma ocv_zero : ocv 0 = 0 := by
  have := ocv_ofR 0
  rwa [ofR_zero] at this

lemma mp_E (i : Fin 3) : mp (E i) = 0 := mp_diag _

lemma mp_cell (k : Fin 3) (z : ℂ) : mp (cell k (oc z 0)) = 0 := by
  funext i
  rw [mp_apply, en_cell]
  split_ifs
  · rw [ocv_oc]; rfl
  · rw [ocv_zero]; rfl

/-! ### Products of the matrix units -/

lemma E_mul_cell_self (k : Fin 3) (a : Oct) : E k * cell k a = 0 := by
  refine J.ext (fun j => ?_) fun j => ?_
  · rw [E, dg_diag_mul, dg_cell, mul_zero, dg_zero]
  · rw [E, en_diag_mul, en_cell, en_zero]
    fin_cases k <;> fin_cases j <;> simp

lemma E_mul_cell_of_ne {i k : Fin 3} (h : i ≠ k) (a : Oct) :
    E i * cell k a = (1 / 2 : ℝ) • cell k a := by
  refine J.ext (fun j => ?_) fun j => ?_
  · rw [E, dg_diag_mul, J.dg_smul, dg_cell, mul_zero, mul_zero]
  · rw [E, en_diag_mul, J.en_smul, en_cell]
    fin_cases i <;> fin_cases k <;> fin_cases j <;> simp at h ⊢

lemma cell_mul_self (k : Fin 3) (a : Oct) :
    cell k a * cell k a = Oct.normSq a • (E (k + 1) + E (k + 2)) := by
  refine J.ext (fun j => ?_) fun j => ?_
  · rw [dg_mul, J.dg_smul, J.dg_add, dg_E, dg_E, dg_cell, inn_self, inn_self]
    fin_cases k <;> fin_cases j <;> simp [en_cell, Oct.normSq]
  · rw [en_mul, J.en_smul, J.en_add, en_E, en_E]
    fin_cases k <;> fin_cases j <;> simp [en_cell]

/-! ### The frame of a copy -/

section
variable {χ : Herm3 →ₗ[ℝ] J}

lemma IsCopy.back_mul (h : IsCopy χ) {x y : J} (hx : mp x = 0) (hy : mp y = 0) :
    χ (back (x * y)) = χ (back x) * χ (back y) := by
  rw [AlbertPairChannels.back_mul hx hy, h.map_mul]

/-- The composition of a copy with an automorphism is a copy. -/
lemma IsCopy.comp (h : IsCopy χ) (g : F4) : IsCopy ((g.1 : J →ₗ[ℝ] J) ∘ₗ χ) where
  map_one := by
    change g (χ hone) = 1
    rw [h.map_one, F4.map_one]
  map_mul x y := by
    change g (χ (hmul x y)) = g (χ x) * g (χ y)
    rw [h.map_mul, F4.map_mul]

lemma one_le_tr_idem {p : J} (h : p * p = p) (h0 : p ≠ 0) : 1 ≤ tr p := by
  obtain ⟨g, hg⟩ := exists_idem h
  rw [← F4.tr_map g]
  rcases hg with h1 | h1 | h1 | h1
  · exact absurd (F4.injective g (h1.trans (F4.map_zero g).symm)) h0
  · rw [h1, tr_E]
  · rw [h1, map_sub, tr_one, tr_E]; norm_num
  · rw [h1, tr_one]; norm_num

/-- The images of the diagonal matrix units form a Jordan frame. -/
lemma IsCopy.isFrame (h : IsCopy χ) : IsFrame fun i => χ (back (E i)) := by
  have hid : ∀ i, χ (back (E i)) * χ (back (E i)) = χ (back (E i)) := fun i => by
    rw [← h.back_mul (mp_E i) (mp_E i), E_mul_self]
  have hor : ∀ i j, i ≠ j → χ (back (E i)) * χ (back (E j)) = 0 := fun i j hij => by
    rw [← h.back_mul (mp_E i) (mp_E j), E_mul_E hij, map_zero, map_zero]
  have hsum : ∑ i, χ (back (E i)) = 1 := by
    rw [← map_sum, ← map_sum, sum_E, back_one, h.map_one]
  -- if one of the three vanishes, then all do
  have hz : ∀ i, χ (back (E i)) = 0 → χ (back (E (i + 2))) = 0 := fun i hi => by
    have hne : i ≠ i + 1 := (by decide : ∀ i : Fin 3, i ≠ i + 1) i
    have e1 : i + 1 + 1 = i + 2 := (by decide : ∀ i : Fin 3, i + 1 + 1 = i + 2) i
    have e2 : i + 1 + 2 = i := (by decide : ∀ i : Fin 3, i + 1 + 2 = i) i
    have h1 := h.back_mul (mp_E i) (mp_cell (i + 1) 1)
    rw [E_mul_cell_of_ne hne, hi, zero_mul, map_smul, map_smul] at h1
    have h2 : χ (back (cell (i + 1) (oc 1 0))) = 0 := by
      have := congrArg (fun x : J => (2 : ℝ) • x) h1
      simpa [smul_smul] using this
    have h3 := h.back_mul (mp_cell (i + 1) 1) (mp_cell (i + 1) 1)
    rw [h2, zero_mul, cell_mul_self, e1, e2, map_smul, map_smul, map_add, map_add, hi,
      add_zero] at h3
    have h4 : Oct.normSq (oc 1 0) = 1 := by
      have := normSq_oc 1
      rw [one_mul, _root_.map_one] at this
      exact_mod_cast this
    rwa [h4, one_smul] at h3
  have hne : ∀ i, χ (back (E i)) ≠ 0 := fun i hi => by
    have h2 := hz i hi
    have h1 := hz (i + 2) h2
    have e : i + 2 + 2 = i + 1 := (by decide : ∀ i : Fin 3, i + 2 + 2 = i + 1) i
    rw [e] at h1
    have h3 : ∑ j, χ (back (E j)) = 0 := by
      have h4 : ∀ j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 :=
        (by decide : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2) i
      refine sum_eq_zero fun j _ => ?_
      rcases h4 j with rfl | rfl | rfl
      · exact hi
      · exact h1
      · exact h2
    rw [hsum] at h3
    have := congrArg tr h3
    rw [tr_one, map_zero] at this
    norm_num at this
  have htr : ∀ i, tr (χ (back (E i))) = 1 := fun i => by
    have h1 := fun j => one_le_tr_idem (hid j) (hne j)
    have h2 := congrArg tr hsum
    rw [map_sum, tr_one, Fin.sum_univ_three] at h2
    have h3 := h1 0
    have h4 := h1 1
    have h5 := h1 2
    fin_cases i
    · change tr (χ (back (E 0))) = 1; linarith
    · change tr (χ (back (E 1))) = 1; linarith
    · change tr (χ (back (E 2))) = 1; linarith
  exact ⟨fun i => isPrimitive_iff.2 ⟨hid i, htr i⟩, hor, hsum⟩

end

/-! ### The entry maps of a copy with the diagonal frame -/

/-- The inclusion `z ↦ (z, 0)` of `ℂ` in the octonions. -/
noncomputable def ocL : ℂ →ₗ[ℝ] Oct where
  toFun z := oc z 0
  map_add' z w := by rw [oc_add, add_zero]
  map_smul' r z := by rw [RingHom.id_apply, oc_smul, smul_zero]

/-- The entry maps of a copy `χ`: `ent χ k z` is the entry `k` of the image of the hermitian matrix
with the entry `z` at the place opposite to `k`. -/
noncomputable def ent (χ : Herm3 →ₗ[ℝ] J) (k : Fin 3) : ℂ →ₗ[ℝ] Oct :=
  enL k ∘ₗ χ ∘ₗ back ∘ₗ cellL k ∘ₗ ocL

/-- An element of the Peirce space of the places `k + 1`, `k + 2` has one entry. -/
lemma eq_cell {k : Fin 3} {x : J} (h0 : E k * x = 0) (h1 : E (k + 1) * x = (1 / 2 : ℝ) • x)
    (h2 : E (k + 2) * x = (1 / 2 : ℝ) • x) : x = cell k (x.en k) := by
  have a := fun j => congrArg (fun y : J => y.dg j) h0
  have b := fun j => congrArg (fun y : J => y.dg j) h1
  have c := fun j => congrArg (fun y : J => y.dg j) h2
  have d := fun j => congrArg (fun y : J => y.en j) h0
  simp only [E, dg_diag_mul, en_diag_mul, J.dg_smul, dg_zero, en_zero] at a b c d
  have h3 : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 :=
    (by decide : ∀ k j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2) k
  refine J.ext (fun j => ?_) fun j => ?_
  · rw [dg_cell]
    rcases h3 j with rfl | rfl | rfl
    · have := a j
      rwa [Pi.single_eq_same, one_mul] at this
    · have := b (k + 1)
      rw [Pi.single_eq_same, one_mul] at this
      linarith
    · have := c (k + 2)
      rw [Pi.single_eq_same, one_mul] at this
      linarith
  · rw [en_cell]
    split_ifs with hj
    · rw [hj]
    · have e : ∀ k : Fin 3, k + 1 + 1 ≠ k ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 ≠ k := by
        decide
      obtain ⟨e1, e2, e3, e4⟩ := e k
      rcases h3 j with rfl | rfl | rfl
      · exact absurd rfl hj
      · have := d (k + 1)
        rw [e2, Pi.single_eq_of_ne e1, Pi.single_eq_same] at this
        exact (smul_eq_zero.1 this).resolve_left (by norm_num)
      · have := d (k + 2)
        rw [e3, Pi.single_eq_of_ne e4, Pi.single_eq_same] at this
        exact (smul_eq_zero.1 this).resolve_left (by norm_num)

lemma star_oc_mul (z w : ℂ) : star (oc z 0 * oc w 0) = oc (conj (z * w)) 0 := by
  rw [oc_mul, star_oc]
  congr 1
  · simp
  · funext i; simp

lemma oc_re_im (z : ℂ) : z.re • (1 : Oct) + z.im • oc Complex.I 0 = oc z 0 := by
  ext1 <;> ext <;> simp [oc]

lemma oc_re_im' (z : ℂ) : z.re • (1 : Oct) + z.im • oc (-Complex.I) 0 = oc (conj z) 0 := by
  ext1 <;> ext <;> simp [oc]

section
variable {χ : Herm3 →ₗ[ℝ] J}

/-- A copy with the diagonal frame maps the off-diagonal places to the entries. -/
lemma IsCopy.apply_cell (h : IsCopy χ) (hE : ∀ i, χ (back (E i)) = E i) (k : Fin 3) (z : ℂ) :
    χ (back (cell k (oc z 0))) = cell k (ent χ k z) := by
  have n1 : k + 1 ≠ k := (by decide : ∀ k : Fin 3, k + 1 ≠ k) k
  have n2 : k + 2 ≠ k := (by decide : ∀ k : Fin 3, k + 2 ≠ k) k
  refine eq_cell ?_ ?_ ?_
  · rw [← hE k, ← h.back_mul (mp_E k) (mp_cell k z), E_mul_cell_self, map_zero, map_zero]
  · conv_lhs => rw [← hE (k + 1)]
    rw [← h.back_mul (mp_E _) (mp_cell k z), E_mul_cell_of_ne n1, map_smul, map_smul]
  · conv_lhs => rw [← hE (k + 2)]
    rw [← h.back_mul (mp_E _) (mp_cell k z), E_mul_cell_of_ne n2, map_smul, map_smul]

/-- The entry maps are isometries. -/
lemma IsCopy.normSq_ent (h : IsCopy χ) (hE : ∀ i, χ (back (E i)) = E i) (k : Fin 3) (z : ℂ) :
    Oct.normSq (ent χ k z) = Oct.normSq (oc z 0) := by
  have h3 := h.back_mul (mp_cell k z) (mp_cell k z)
  rw [h.apply_cell hE, cell_mul_self, cell_mul_self, map_smul, map_smul, map_add, map_add, hE,
    hE] at h3
  have h4 := congrArg (fun y : J => y.dg (k + 1)) h3
  simp only [J.dg_smul, J.dg_add, dg_E, ite_true] at h4
  rw [ite_eq_right ((by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k)] at h4
  linarith

/-- The entry maps form a triple. -/
lemma IsCopy.ent_mul (h : IsCopy χ) (hE : ∀ i, χ (back (E i)) = E i) (k : Fin 3) (z w : ℂ) :
    star (ent χ k z * ent χ (k + 1) w) = ent χ (k + 2) (conj (z * w)) := by
  have h3 := h.back_mul (mp_cell k z) (mp_cell (k + 1) w)
  rw [cell_mul_cell, h.apply_cell hE, h.apply_cell hE, cell_mul_cell, map_smul, map_smul,
    star_oc_mul, h.apply_cell hE] at h3
  have h4 := congrArg (fun y : J => y.en (k + 2)) h3
  simp only [J.en_smul, en_cell_self] at h4
  exact (smul_right_injective Oct (by norm_num : (1 / 2 : ℝ) ≠ 0) h4).symm

/-- A copy with the diagonal frame is given by its entry maps. -/
lemma IsCopy.apply_eq (h : IsCopy χ) (hE : ∀ i, χ (back (E i)) = E i) (y : Herm3) :
    χ y = J.mk (fun i => ((y : M3) i i).re) fun k => ent χ k ((y : M3) (k + 1) (k + 2)) := by
  have e : phi (y : M3) = ∑ i, ((y : M3) i i).re • E i +
      ∑ k, cell k (oc ((y : M3) (k + 1) (k + 2)) 0) := by
    refine J.ext (fun j => ?_) fun j => ?_
    · fin_cases j <;> simp [Fin.sum_univ_three, dg_E]
    · fin_cases j <;> simp [Fin.sum_univ_three, en_cell]
  conv_lhs => rw [← back_phi y, e]
  simp only [map_add, map_sum, map_smul, hE, h.apply_cell hE]
  refine J.ext (fun j => ?_) fun j => ?_
  · fin_cases j <;> simp [Fin.sum_univ_three, dg_E]
  · fin_cases j <;> simp [Fin.sum_univ_three, en_cell]

/-- If two of the entry maps are unital, then the three entry maps are one map
`z ↦ re z + im z · x` with an imaginary unit `x`. -/
lemma IsCopy.ent_unital (h : IsCopy χ) (hE : ∀ i, χ (back (E i)) = E i) (h1 : ent χ 1 1 = 1)
    (h2 : ent χ 2 1 = 1) : ∃ x : Oct, star x = -x ∧ Oct.normSq x = 1 ∧
      ∀ k z, ent χ k z = z.re • (1 : Oct) + z.im • x := by
  have m := h.ent_mul hE
  have h0 : ent χ 0 1 = 1 := by
    have := m 1 1 1
    change star (ent χ 1 1 * ent χ 2 1) = ent χ 0 (conj (1 * 1)) at this
    rw [h1, h2, mul_one_oct, star_one_oct, mul_one, _root_.map_one] at this
    exact this.symm
  have hu : ∀ k, ent χ k 1 = 1 := fun k => by
    fin_cases k
    exacts [h0, h1, h2]
  have hA : ∀ k z, star (ent χ k z) = ent χ (k + 2) (conj z) := fun k z => by
    have := m k z 1
    rwa [hu, mul_one_oct, mul_one] at this
  have hB : ∀ k w, star (ent χ (k + 1) w) = ent χ (k + 2) (conj w) := fun k w => by
    have := m k 1 w
    rwa [hu, one_mul_oct, one_mul] at this
  have hC : ∀ k z, ent χ (k + 1) z = ent χ k z := fun k z =>
    star_injective ((hB k z).trans (hA k z).symm)
  have hD : ∀ k z, ent χ k z = ent χ 0 z := fun k z => by
    fin_cases k
    · rfl
    · exact hC 0 z
    · exact (hC 1 z).trans (hC 0 z)
  refine ⟨ent χ 0 Complex.I, ?_, ?_, fun k z => ?_⟩
  · rw [hA 0 Complex.I, hD, Complex.conj_I, map_neg]
  · rw [h.normSq_ent hE]
    have := normSq_oc Complex.I
    rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg] at this
    exact_mod_cast this
  · rw [hD]
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, hu]

end

/-! ### Automorphisms that fix the frame -/

lemma IsFr.mul' {f g : F4} {A B : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hf : IsFr f A) (hg : IsFr g B) :
    IsFr (f * g) fun k => A k * B k :=
  ⟨fun x k => by rw [F4.mul_apply, hf.diag, hg.diag],
    fun x k => by rw [F4.mul_apply, hf.entry, hg.entry]; rfl⟩

lemma IsFr.normSq_eq {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) (k : Fin 3)
    (a : Oct) : Oct.normSq (A k a) = Oct.normSq a := by
  rw [← inn_self, h.inn_eq, inn_self]

/-- Two unit octonions at the entries `1` and `2` are moved to `1` by an automorphism that fixes
the frame. -/
lemma exists_unit_pair {p q : Oct} (hp : Oct.normSq p = 1) (hq : Oct.normSq q = 1) :
    ∃ (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsFr f A ∧ A 1 p = 1 ∧ A 2 q = 1 := by
  obtain ⟨f', A, hf', ⟨r, hr⟩, s, hs⟩ := exists_real_pair (J.mk 0 ![0, p, q]) 0
  have hf : IsFr (F4.ofAut f') A := ⟨fun x k => congrFun (hf'.diag x) k, hf'.entry⟩
  have hr' : A 1 p = ofR r := by
    have := hf.entry (J.mk 0 ![0, p, q]) 1
    rw [en_mk] at this
    exact this.symm.trans hr
  have hs' : A 2 q = ofR s := by
    have := hf.entry (J.mk 0 ![0, p, q]) 2
    rw [en_mk] at this
    exact this.symm.trans hs
  have hnr : ∀ r, Oct.normSq (ofR r) = r ^ 2 := fun r => by
    simp [Oct.normSq, ofR, Quaternion.normSq_coe]
  have hpm : ∀ r : ℝ, r ^ 2 = 1 → r = 1 ∨ r = -1 := fun r h => by
    have : (r - 1) * (r + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hr2 : r = 1 ∨ r = -1 := hpm r (by rw [← hnr, ← hr', hf.normSq_eq, hp])
  have hs2 : s = 1 ∨ s = -1 := hpm s (by rw [← hnr, ← hs', hf.normSq_eq, hq])
  have hm : ofR (-1) = -(1 : Oct) := by ext1 <;> simp [ofR]
  rcases hr2 with rfl | rfl <;> rcases hs2 with rfl | rfl
  · exact ⟨_, A, hf, by rw [hr', ofR_one], by rw [hs', ofR_one]⟩
  · obtain ⟨g, B, hg, hB⟩ := exists_sign 1
    refine ⟨_, _, hg.mul' hf, ?_, ?_⟩
    · change B 1 (A 1 p) = 1
      rw [hB, hr', ofR_one]; simp [sgn]
    · change B 2 (A 2 q) = 1
      rw [hB, hs', hm]; simp [sgn]
  · obtain ⟨g, B, hg, hB⟩ := exists_sign 2
    refine ⟨_, _, hg.mul' hf, ?_, ?_⟩
    · change B 1 (A 1 p) = 1
      rw [hB, hr', hm]; simp [sgn]
    · change B 2 (A 2 q) = 1
      rw [hB, hs', ofR_one]; simp [sgn]
  · obtain ⟨g, B, hg, hB⟩ := exists_sign 0
    refine ⟨_, _, hg.mul' hf, ?_, ?_⟩
    · change B 1 (A 1 p) = 1
      rw [hB, hr', hm]; simp [sgn]
    · change B 2 (A 2 q) = 1
      rw [hB, hs', hm]; simp [sgn]

/-- The complex conjugation on the standard copy. -/
lemma kap_phi {y : M3} (hy : y.IsHermitian) : kap (phi y) = phi (cj y) := by
  have h := kapL_coord hy 0
  rw [map_zero, add_zero] at h
  rw [kap_apply, h]
  have : cj 0 = 0 := by ext i j; simp [cj]
  rw [this, map_zero, add_zero]

/-! ### The conjugacy of the copies -/

section
variable {χ χ' : Herm3 →ₗ[ℝ] J}

lemma IsCopy.comp_frame (hE : ∀ i, χ (back (E i)) = E i) {f : F4}
    {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hf : IsFr f A) (i : Fin 3) :
    ((f.1 : J →ₗ[ℝ] J) ∘ₗ χ) (back (E i)) = E i := by
  change f (χ (back (E i))) = E i
  rw [hE, hf.map_E]

lemma comp_ent {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hf : IsFr f A) (k : Fin 3) (z : ℂ) :
    ent ((f.1 : J →ₗ[ℝ] J) ∘ₗ χ) k z = A k (ent χ k z) := hf.entry _ k

/-- **Theorem 6.15**(4), the conjugacy of the copies: every copy `χ` of `H₃(ℂ)` in `J`, that is
every linear map of the hermitian `3 × 3` matrices to `J` that preserves the unit and the Jordan
product, is moved to the standard copy by an automorphism of `J`: `g (χ y) = phi y` for all `y`. -/
theorem IsCopy.exists_conj (h : IsCopy χ) : ∃ g : F4, ∀ y : Herm3, g (χ y) = phi (y : M3) := by
  -- the frame
  obtain ⟨g₁, hg₁⟩ := frame_conj h.isFrame
  have c₁ := h.comp g₁
  have E₁ : ∀ i, ((g₁.1 : J →ₗ[ℝ] J) ∘ₗ χ) (back (E i)) = E i := hg₁
  -- two unital entry maps
  have n1 : ∀ k, Oct.normSq (ent ((g₁.1 : J →ₗ[ℝ] J) ∘ₗ χ) k 1) = 1 := fun k => by
    rw [c₁.normSq_ent E₁]
    have := normSq_oc 1
    rw [one_mul, _root_.map_one] at this
    exact_mod_cast this
  obtain ⟨f₂, A, hf₂, a1, a2⟩ := exists_unit_pair (n1 1) (n1 2)
  have c₂ := c₁.comp f₂
  have E₂ := IsCopy.comp_frame E₁ hf₂
  obtain ⟨x, hx1, hx2, hx⟩ := c₂.ent_unital E₂ ((comp_ent hf₂ 1 1).trans a1)
    ((comp_ent hf₂ 2 1).trans a2)
  -- the image of `i` is moved into `ℂ`
  obtain ⟨f₃, B, hf₃, b0, b1, b2⟩ := exists_complex x
  have b3 : B 2 1 = 1 := by
    have := hf₃.mul_eq 0 1 1
    rw [b0] at this
    change star (1 * B 1 1) = B 2 (star (1 * 1)) at this
    rw [b1, mul_one_oct, star_one_oct] at this
    exact this.symm
  have c₃ := c₂.comp f₃
  have E₃ := IsCopy.comp_frame E₂ hf₃
  have u1 : ∀ k, ent ((f₂.1 : J →ₗ[ℝ] J) ∘ₗ (g₁.1 : J →ₗ[ℝ] J) ∘ₗ χ) k 1 = 1 := fun k => by
    rw [hx]; simp
  obtain ⟨x', hx1', hx2', hx'⟩ := c₃.ent_unital E₃
    ((comp_ent hf₃ 1 1).trans (by rw [u1, b1])) ((comp_ent hf₃ 2 1).trans (by rw [u1, b3]))
  have e1 : x' = B 2 x := by
    have h1 := hx' 2 Complex.I
    have h2 := hx 2 Complex.I
    rw [comp_ent hf₃, h2] at h1
    simpa using h1.symm
  have e2 : x' = oc (ocz x') 0 := by
    conv_lhs => rw [← oc_eta x']
    rw [e1, b2]
  have e3 : conj (ocz x') = -ocz x' := by
    have := congrArg ocz hx1'
    rw [e2, star_oc, oc_neg, ocz_oc, ocz_oc] at this
    exact this
  have e4 : ocz x' * conj (ocz x') = 1 := by
    rw [← normSq_oc, ← e2, hx2', Complex.ofReal_one]
  have e5 : ocz x' = Complex.I ∨ ocz x' = -Complex.I := by
    rw [e3] at e4
    have : (ocz x' - Complex.I) * (ocz x' + Complex.I) = 0 := by
      linear_combination (-1 : ℂ) * e4 - Complex.I_mul_I
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have key := c₃.apply_eq E₃
  rcases e5 with h5 | h5
  · refine ⟨f₃ * f₂ * g₁, fun y => (key y).trans ?_⟩
    simp only [hx']
    rw [e2, h5]
    simp only [oc_re_im]
    rfl
  · refine ⟨kap * f₃ * f₂ * g₁, fun y => ?_⟩
    have h6 : (f₃ * f₂ * g₁) (χ y) = phi (cj (y : M3)) := by
      refine (key y).trans ?_
      simp only [hx']
      rw [e2, h5]
      simp only [oc_re_im']
      refine J.ext (fun i => ?_) fun k => ?_
      · simp [cj]
      · simp [cj]
    change kap ((f₃ * f₂ * g₁) (χ y)) = _
    rw [h6, kap_phi (cj_isHermitian y.2), cj_cj]

/-- **Theorem 6.15**(4): any two copies of `H₃(ℂ)` in `J` are conjugate under `F₄`, as maps. -/
theorem IsCopy.conj (h : IsCopy χ) (h' : IsCopy χ') : ∃ g : F4, ∀ y : Herm3, g (χ y) = χ' y := by
  obtain ⟨g, hg⟩ := h.exists_conj
  obtain ⟨g', hg'⟩ := h'.exists_conj
  exact ⟨g'⁻¹ * g, fun y => by rw [F4.mul_apply, hg, ← hg', F4.inv_apply]⟩

/-- A copy of `H₃(ℂ)` is injective. So its image is a subalgebra that is isomorphic to `H₃(ℂ)`. -/
theorem IsCopy.injective (h : IsCopy χ) : Function.Injective χ := by
  obtain ⟨g, hg⟩ := h.exists_conj
  intro y y' e
  have h1 := congrArg g e
  rw [hg, hg] at h1
  exact Subtype.ext (phi_injective y.2 y'.2 h1)

/-- The image of a copy is moved onto the standard copy `HC` by an automorphism. -/
theorem IsCopy.range_conj (h : IsCopy χ) :
    ∃ g : F4, ∀ x, x ∈ LinearMap.range χ ↔ g x ∈ HC := by
  obtain ⟨g, hg⟩ := h.exists_conj
  refine ⟨g, fun x => ⟨?_, fun hx => ⟨back (g x), F4.injective g ?_⟩⟩⟩
  · rintro ⟨y, rfl⟩
    rw [hg]
    exact phi_mem_HC _
  · rw [hg, phi_back (mem_HC.1 hx)]

end

/-- **Theorem 6.15**(4): any two Jordan subalgebras of `J` with the unit `e` that are isomorphic
to `H₃(ℂ)` are conjugate under `F₄`. Such a subalgebra is a subspace `B` with a linear isomorphism
of the hermitian `3 × 3` matrices onto `B` that preserves the unit and the Jordan product. -/
theorem copy_conj {B B' : Submodule ℝ J} (χ : Herm3 ≃ₗ[ℝ] B)
    (hχ : IsCopy (B.subtype ∘ₗ χ.toLinearMap)) (χ' : Herm3 ≃ₗ[ℝ] B')
    (hχ' : IsCopy (B'.subtype ∘ₗ χ'.toLinearMap)) : ∃ g : F4, ∀ x, x ∈ B ↔ g x ∈ B' := by
  obtain ⟨g, hg⟩ := hχ.conj hχ'
  have hg' : ∀ y, g (χ y : J) = (χ' y : J) := hg
  refine ⟨g, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨y, hy⟩ := χ.surjective ⟨x, hx⟩
    have h1 : g x = (χ' y : J) := by rw [← hg', hy]
    rw [h1]
    exact (χ' y).2
  · obtain ⟨y, hy⟩ := χ'.surjective ⟨g x, hx⟩
    have h1 : g (χ y : J) = g x := by rw [hg', hy]
    rw [← F4.injective g h1]
    exact (χ y).2

/-- **Theorem 6.15**(4): every pair of elements of `J`, generic or not, lies in a Jordan subalgebra
with the unit `e` that is isomorphic to `H₃(ℂ)`. -/
theorem exists_copy_mem (q K : J) : ∃ χ : Herm3 →ₗ[ℝ] J, IsCopy χ ∧
    q ∈ LinearMap.range χ ∧ K ∈ LinearMap.range χ := by
  obtain ⟨g, -, h1, h2⟩ := exists_pair_copy q K
  refine ⟨((g⁻¹ : F4).1 : J →ₗ[ℝ] J) ∘ₗ phi ∘ₗ Herm3.subtype, isCopy_phi.comp g⁻¹,
    ⟨back (g q), ?_⟩, ⟨back (g K), ?_⟩⟩
  · change g⁻¹ (phi (back (g q) : M3)) = q
    rw [phi_back h1, F4.inv_apply]
  · change g⁻¹ (phi (back (g K) : M3)) = K
    rw [phi_back h2, F4.inv_apply]

/-- A positive definite matrix is the square of a positive definite matrix. -/
lemma exists_posDef_sqrt {y : M3} (hy : y.PosDef) : ∃ c : M3, c.PosDef ∧ c * c = y := by
  have hO := (phi_mem_Om hy.1).2 hy
  have h0 : mp (sqrtJ (phi y)) = 0 := mp_sqrtJ (mp_phi _)
  have hh := yp_herm (sqrtJ (phi y))
  refine ⟨_, (phi_mem_Om hh).1 (by rw [← eq_phi h0]; exact sqrtJ_mem hO), ?_⟩
  refine phi_injective (herm_sq hh) hy.1 ?_
  have h : ∀ r : M3, (1 / 2 : ℝ) • (r * r + r * r) = r * r := fun r => by module
  rw [← h, ← phi_mul hh hh, ← eq_phi h0, sqrtJ_mul_self hO]

section
variable {χ : Herm3 →ₗ[ℝ] J}

/-- **Theorem 6.15**(4), the compact factor in an arbitrary copy. Let `q, K ∈ Ω` lie in the image
of a copy `χ` of `H₃(ℂ)`. Then `q = χ(a²)` and `K = χ(b²)` with positive definite matrices `a, b`,
and with the polar decomposition `a b = s W` the automorphism `g` that moves `χ` to the standard
copy conjugates `𝒰(q, K)` to the action `(y, m) ↦ (W y W*, conj(W) m)` of `(W, 1)` on
`J = H₃(ℂ) ⊕ M₃(ℂ)`. -/
theorem IsCopy.Uc_conj (h : IsCopy χ) {q K : J} (hq : q ∈ Om) (hK : K ∈ Om)
    (hq' : q ∈ LinearMap.range χ) (hK' : K ∈ LinearMap.range χ) :
    ∃ (g : F4) (a b s : Herm3) (W : SU3), (∀ y : Herm3, g (χ y) = phi (y : M3)) ∧
      (a : M3).PosDef ∧ (b : M3).PosDef ∧ (s : M3).PosDef ∧ (a : M3) * b = (s : M3) * W ∧
      q = χ (hsq a) ∧ K = χ (hsq b) ∧ g * Uc q K * g⁻¹ = act (W, 1) := by
  obtain ⟨g, hg⟩ := h.exists_conj
  have key : ∀ x ∈ Om, x ∈ LinearMap.range χ →
      ∃ a : Herm3, (a : M3).PosDef ∧ x = χ (hsq a) := by
    rintro x hx ⟨y, rfl⟩
    have h1 : phi (y : M3) ∈ Om := by rw [← hg]; exact (mem_Om_map g).2 hx
    obtain ⟨c, hc, hc2⟩ := exists_posDef_sqrt ((phi_mem_Om y.2).1 h1)
    exact ⟨⟨c, hc.1⟩, hc, congrArg χ (Subtype.ext hc2.symm)⟩
  obtain ⟨a, ha, rfl⟩ := key q hq hq'
  obtain ⟨b, hb, rfl⟩ := key K hK hK'
  obtain ⟨s, W, hs, hW, hp⟩ := exists_polar_factor ha hb
  refine ⟨g, a, b, ⟨s, hs.1⟩, ⟨W, (polar_factor ha hb hs hW hp).2⟩, hg, ha, hb, hs, hp, rfl, rfl,
    ?_⟩
  rw [← Uc_map, hg, hg]
  exact Uc_copy ha hb hs hp

/-- **Theorem 6.15**(4): the eigenvalues `w` of the unitary factor `W` may be computed in any copy
of `H₃(ℂ)` that contains the pair. So the characteristic polynomial of `𝒰(q, K)` is given by
`polar_charpoly` with these `w`. -/
theorem IsCopy.polarEig (h : IsCopy χ) {a b s : Herm3} {W : SU3} (ha : (a : M3).PosDef)
    (hb : (b : M3).PosDef) (hs : (s : M3).PosDef) (hp : (a : M3) * b = (s : M3) * W)
    {w : Fin 3 → ℂ} (hw : IsEig W w) : PolarEig (χ (hsq a)) (χ (hsq b)) w := by
  obtain ⟨g, hg⟩ := h.exists_conj
  exact ⟨g, a, b, s, W, ha, hb, hs, hp, hg _, hg _, hw⟩

end

end AlbertPairChannels
