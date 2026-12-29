/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.22 (every automorphism fixes a Jordan frame) and Corollary 6.8 (the rank of the difference
of two automorphisms is at most `24`).

The paper derives Theorem 6.22 from the conjugacy of the maximal tori of a compact connected Lie
group (Proposition 6.21). Here it comes from the elementary proof in `RotationSeparation` that every
automorphism of `H₃(𝕆)` is conjugate to an element of the explicit torus of dimension four.
-/
import AlbertPairChannels.ClassSpectra
import AlbertPairChannels.PolarSpectrum
import AlbertPairChannels.Frames
import RotationSeparation.TorusConjugate

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace ComplexConjugate

/-! ### A fixed frame -/

/-- **Theorem 6.22**: every automorphism of `J` fixes the three idempotents of a Jordan frame. -/
theorem exists_fixed_frame (g : F4) : ∃ c : Fin 3 → J, IsFrame c ∧ ∀ i, g (c i) = c i := by
  obtain ⟨h, A, hA⟩ := exists_conj_diag (F4.toAut g)
  have h1 : ∀ i, F4.ofAut h (g ((F4.ofAut h)⁻¹ (E i))) = E i := fun i => by
    refine J.ext (fun k => ?_) fun k => ?_
    · exact congrFun (hA.diag (E i)) k
    · refine (hA.entry (E i) k).trans ?_
      have h2 : RotationSeparation.en (E i) k = 0 := en_mk _ _ k
      have h3 : (E i).en k = 0 := h2
      rw [h2, h3, _root_.map_zero]
  exact ⟨fun i => (F4.ofAut h)⁻¹ (E i), isFrame_E.map _, fun i =>
    F4.injective (F4.ofAut h) (by rw [h1, F4.apply_inv])⟩

/-- The fixed space of an automorphism. -/
noncomputable def fixJ (g : F4) : Submodule ℝ J := LinearMap.ker (F4.toEnd g - 1)

lemma mem_fixJ {g : F4} {x : J} : x ∈ fixJ g ↔ g x = x := by
  rw [fixJ, LinearMap.mem_ker]; exact sub_eq_zero

/-- **Theorem 6.22**: the fixed space of an automorphism is a subalgebra that contains `e`. -/
theorem fixJ_subalgebra (g : F4) : 1 ∈ fixJ g ∧ ∀ x ∈ fixJ g, ∀ y ∈ fixJ g, x * y ∈ fixJ g := by
  refine ⟨mem_fixJ.2 (F4.map_one g), fun x hx y hy => ?_⟩
  rw [mem_fixJ] at *
  rw [F4.map_mul, hx, hy]

/-! ### The torus -/

/-- The coordinates of `J = ℝ³ ⊕ ℂ¹²` in which the torus is diagonal. -/
noncomputable def torE : J ≃ₗ[ℝ] (Fin 3 → ℝ) × (Pl → ℂ) where
  toFun x := (x.dg, fun p => cpt p.2 (x.en p.1))
  map_add' x y := Prod.ext (funext fun i => J.dg_add x y i) (funext fun p => cpt_add _ _ _)
  map_smul' r x := Prod.ext (funext fun i => J.dg_smul r x i) (funext fun p => cpt_smul _ _ _)
  invFun m := J.mk m.1 fun k => oct fun s => m.2 (k, s)
  left_inv x := J.ext (fun k => congrFun (dg_mk _ _) k) fun k => (en_mk _ _ k).trans (oct_cpt _)
  right_inv m := by
    refine Prod.ext (dg_mk _ _) (funext fun p => ?_)
    change cpt p.2 ((J.mk m.1 fun k => oct fun s => m.2 (k, s)).en p.1) = _
    rw [en_mk, cpt_oct]

/-- The element of the torus with the angles `t`, as an automorphism of `J`. -/
noncomputable def torF (t : Fin 4 → ℝ) : F4 := F4.ofAut (torAut .O t)

/-- In the coordinates the torus multiplies the twelve complex entries by `e^{i α(t)}`, where `α`
runs through the twelve linear forms `ang p`. -/
lemma torF_eq (t : Fin 4 → ℝ) : F4.toEnd (torF t) =
    torE.symm.conj (LinearMap.prodMap LinearMap.id (mulV fun p => circ (ang p t))) := by
  refine LinearMap.ext fun x => torE.injective ?_
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm]
  exact Prod.ext (dg_torAut t x) (funext fun p => en_torAut t x p.1 p.2)

/-- Every automorphism is conjugate to an element of the torus. -/
theorem exists_torF (g : F4) : ∃ (h : F4) (t : Fin 4 → ℝ), g = h * torF t * h⁻¹ := by
  obtain ⟨h, t, -, e⟩ := isRot_O (F4.toAut g)
  exact ⟨F4.ofAut h, t, F4.ext fun x => congrArg (fun f : AutJ .O => f x) e⟩

lemma finrank_fixJ_conj (g h : F4) :
    Module.finrank ℝ (fixJ (h * g * h⁻¹)) = Module.finrank ℝ (fixJ g) := by
  have e : F4.toEnd (h * g * h⁻¹) = h.1.conj (F4.toEnd g) := rfl
  rw [fixJ, e]
  exact finrank_ker_conj h.1 (F4.toEnd g)

lemma circ_eq_one_iff (a : ℝ) : circ a = 1 ↔ ∃ n : ℤ, a = 2 * Real.pi * n := by
  rw [← circ_zero, circ_eq_iff]
  exact exists_congr fun n => by rw [zero_add]

/-- **Corollary 6.8**, the dimension of the fixed space. The `24` short roots of `F₄` are the forms
`±α` with `α = ang p`, `p` in the set `Pl` of twelve indices, that is `±t_i ± t_j`, `i < j`. For an
automorphism `g` that is conjugate to the torus element with the angles `t` the dimension of the
fixed space is `3` plus the number of short roots with a value in `2πℤ`; the number is counted here
as twice the number of the forms `α`. (The paper normalizes the angles so that the condition is
`α(t) ∈ ℤ`.) -/
theorem finrank_fix_roots {g h : F4} {t : Fin 4 → ℝ} (e : g = h * torF t * h⁻¹) :
    Module.finrank ℝ (fixJ g) =
      3 + 2 * Nat.card {p : Pl // ∃ n : ℤ, ang p t = 2 * Real.pi * n} := by
  classical
  rw [e, finrank_fixJ_conj, fixJ, torF_eq]
  refine (finrank_ker_conj torE.symm _).trans ?_
  rw [finrank_fix_id_prodMap, Module.finrank_fin_fun, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [circ_eq_one_iff]

/-- **Theorem 6.22**: the fixed space of every automorphism has dimension at least three. -/
theorem three_le_finrank_fixJ (g : F4) : 3 ≤ Module.finrank ℝ (fixJ g) := by
  obtain ⟨h, t, e⟩ := exists_torF g
  rw [finrank_fix_roots e]; omega

/-! ### The difference of two automorphisms -/

/-- **Corollary 6.8**: `ker(U₁ - U₂)` is the fixed space of `U₂⁻¹ U₁`. -/
theorem ker_sub_eq (U₁ U₂ : F4) :
    LinearMap.ker (F4.toEnd U₁ - F4.toEnd U₂) = fixJ (U₂⁻¹ * U₁) := by
  ext x
  rw [mem_fixJ, LinearMap.mem_ker, F4.mul_apply]
  constructor
  · intro h
    have h1 : U₁ x = U₂ x := sub_eq_zero.1 h
    rw [h1, F4.inv_apply]
  · intro h
    have h1 := congrArg U₂ h
    rw [F4.apply_inv] at h1
    exact sub_eq_zero.2 h1

lemma rank_sub_add (U₁ U₂ : F4) :
    Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) +
      Module.finrank ℝ (fixJ (U₂⁻¹ * U₁)) = 27 := by
  rw [← ker_sub_eq, LinearMap.finrank_range_add_finrank_ker, finrank_J]

/-- **Corollary 6.8**: the difference of two automorphisms has rank at most `24`, with equality
exactly if the fixed space of `U₂⁻¹ U₁` has dimension three. -/
theorem rank_sub_le (U₁ U₂ : F4) :
    Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) ≤ 24 ∧
      (Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) = 24 ↔
        Module.finrank ℝ (fixJ (U₂⁻¹ * U₁)) = 3) := by
  have h1 := rank_sub_add U₁ U₂
  have h2 := three_le_finrank_fixJ (U₂⁻¹ * U₁)
  omega

/-- **Corollary 6.8**, the criterion with the short roots: the rank is `24` exactly if no short root
has a value in `2πℤ` on the torus angles `t` of `U₂⁻¹ U₁`. -/
theorem rank_sub_eq_iff_roots {U₁ U₂ h : F4} {t : Fin 4 → ℝ}
    (e : U₂⁻¹ * U₁ = h * torF t * h⁻¹) :
    Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) = 24 ↔
      ∀ p : Pl, ¬ ∃ n : ℤ, ang p t = 2 * Real.pi * n := by
  rw [(rank_sub_le U₁ U₂).2, finrank_fix_roots e]
  constructor
  · intro h1 p hp
    have h2 : Nat.card {p : Pl // ∃ n : ℤ, ang p t = 2 * Real.pi * n} = 0 := by omega
    rcases Nat.card_eq_zero.1 h2 with h3 | h3
    · exact h3.false ⟨p, hp⟩
    · exact h3.not_finite (Finite.of_injective _ Subtype.val_injective)
  · intro h1
    have : IsEmpty {p : Pl // ∃ n : ℤ, ang p t = 2 * Real.pi * n} := ⟨fun p => h1 p.1 p.2⟩
    rw [Nat.card_of_isEmpty]

/-- **Corollary 6.8**, the case where `U₂⁻¹ U₁` is conjugate to an element `(W, 1)` of the
complementary `SU(3)`: the rank is `24` exactly if the eigenvalues `w_k = e^{2πi t_k}` of `W` are
different from each other and from `1`, that is `t_k ∉ ℤ` and `t_i - t_j ∉ ℤ`. -/
theorem rank_sub_eq_iff_SU3 {U₁ U₂ h : F4} {W : SU3} {w : Fin 3 → ℂ} (hw : IsEig W w)
    (e : U₂⁻¹ * U₁ = h * act (W, 1) * h⁻¹) :
    Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) = 24 ↔
      (∀ k, w k ≠ 1) ∧ ∀ i j, i ≠ j → w i ≠ w j := by
  rw [(rank_sub_le U₁ U₂).2, e, finrank_fixJ_conj, fixJ,
    hw.hasSpec.finrank_fix fun k => hw.isTor.1 k, ← ne_ratio_iff]
  constructor
  · intro h2
    have h3 : #{k | w (k + 1) = w (k + 2)} = 0 := by omega
    have h4 : #{k | w k = 1} = 0 := by omega
    rw [card_eq_zero, filter_eq_empty_iff] at h3 h4
    exact ⟨fun k => h4 (mem_univ k), fun k => h3 (mem_univ k)⟩
  · rintro ⟨h2, h3⟩
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h2 k),
      card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h3 k)]

end AlbertPairChannels
