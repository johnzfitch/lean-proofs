/-
"Albert 27", Section 8 (Propositions 8.1 to 8.4): the cubic state in the Heisenberg algebra.

For an eiconal algebra `E` on `V` with an orthonormal basis `e_i`, the Heisenberg vertex algebra of
`(V, B)` is the Fock space of `Fock.lean`, and

  `W_d = ⅙ Σ c(e_i,e_j,e_l) a^i_{-1}a^j_{-1}a^l_{-1}|0⟩`.

We prove that `W_d` is an invariant primary state of weight three, that the modes `a_1` recover the
form and the product, and that the isometries fixing `W_d` are the automorphisms of the algebra. The
invariant states of weight three are in `InvariantStates.lean`.

A vertex algebra automorphism that fixes `ω` is replaced by its restriction to the generating
fields: a linear automorphism of the Fock space that fixes the vacuum, commutes with `L_0` and
carries the modes of a state of weight one to the modes of its image.
-/
import Albert27.InvariantRing
import Albert27.Primary
import EiconalAlgebra.BaseChange

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open MvPolynomial (C constantCoeff)
open TensorProduct

noncomputable section

/-! ### The conformal vector -/

section Conformal

variable {k W ι : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W] [Fintype ι]
  (b : Basis ι k W)

/-- The conformal vector `ω = ½ Σ (a^i_{-1})²|0⟩`. -/
def conformalVector : Fock ι k := (2 : k)⁻¹ • ∑ i, mode b (-1) (b i) (mode b (-1) (b i) 1)

variable {b} [DecidableEq ι] {q : LinearMap.BilinForm k W}
  (hb : ∀ i j, q (b i) (b j) = if i = j then 1 else 0)

include hb

lemma mode_conformalVector {n : ℤ} (hn : 0 < n) (x : W) :
    mode b n x (conformalVector b) = if n = 1 then mode b (-1) x 1 else 0 := by
  have h : ∀ i, mode b n x (mode b (-1) (b i) (mode b (-1) (b i) (1 : Fock ι k))) =
      if n = 1 then (2 : k) • q x (b i) • mode b (-1) (b i) 1 else 0 := fun i => by
    rw [mode_comm hb, mode_mode_vac hb hn, map_smul]
    by_cases h : n = 1
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (by norm_num), ite_eq_left rfl, Int.cast_one, one_mul,
        two_smul]
    · have h' : ¬n + -1 = 0 := by omega
      simp only [h, h', ite_false, zero_smul, add_zero]
  rw [conformalVector, map_smul, map_sum]
  simp only [h]
  split_ifs
  · rw [← Finset.smul_sum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have := sum_coord hb ((mode b (-1)).flip (1 : Fock ι k)) x
    simpa only [LinearMap.flip_apply] using this
  · rw [Finset.sum_const_zero, smul_zero]

/-- `L_n ω` for `n ≥ 0`: the conformal vector has weight 2, `L_1 ω = 0`, and `L_2 ω = (c/2)|0⟩` for
the central charge `c = dim W`. -/
theorem vir_conformalVector {n : ℤ} (hn : 0 ≤ n) :
    vir b n (conformalVector b) = if n = 0 then (2 : k) • conformalVector b else
      if n = 2 then ((Fintype.card ι : k) / 2) • 1 else 0 := by
  have h : ∀ i, vir b n (mode b (-1) (b i) (mode b (-1) (b i) (1 : Fock ι k))) =
      if n = 0 then (2 : k) • mode b (-1) (b i) (mode b (-1) (b i) 1) else
        if n = 2 then 1 else 0 := fun i => by
    rw [vir_comm hb, vir_comm hb, vir_vac (by omega), map_zero, zero_sub]
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | h2
    · rw [ite_eq_left rfl, add_zero, map_neg, map_smul]
      push_cast; module
    · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), show (-1 : ℤ) + 1 = 0 by norm_num,
        mode_zero, mode_zero, smul_zero, neg_zero, map_zero, sub_zero]
    · rw [ite_eq_right (by omega), mode_vac b (by omega : 0 ≤ -1 + n), smul_zero, neg_zero,
        map_zero, zero_sub, mode_mode_vac hb (by omega), hb, ite_eq_left rfl]
      by_cases h3 : n = 2
      · subst h3
        rw [ite_eq_left (by norm_num), ite_eq_left rfl]
        push_cast; module
      · rw [ite_eq_right (by omega), ite_eq_right h3, zero_smul, smul_zero, neg_zero]
  rw [conformalVector, map_smul, map_sum]
  simp only [h]
  split_ifs
  · rw [← Finset.smul_sum, smul_comm]
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, div_eq_inv_mul]
  · rw [Finset.sum_const_zero, smul_zero]

/-- `∂T = L_{-1}ω = Σ a^i_{-2}a^i_{-1}|0⟩`. -/
lemma vir_neg_one_conformalVector : vir b (-1) (conformalVector b) = state b 0 ((2 : k) • q) 0 := by
  have h : ∀ i, vir b (-1) (mode b (-1) (b i) (mode b (-1) (b i) (1 : Fock ι k))) =
      (2 : k) • mode b (-2) (b i) (mode b (-1) (b i) 1) := fun i => by
    rw [vir_comm hb, vir_comm hb, vir_vac le_rfl, map_zero, zero_sub,
      show (-1 : ℤ) + -1 = -2 by norm_num, map_neg, map_smul, mode_comm hb (-1) (-2),
      ite_eq_right (by norm_num), zero_smul, add_zero]
    push_cast; module
  have e1 : quadSt b (-2) q = ∑ i, mode b (-2) (b i) (mode b (-1) (b i) (1 : Fock ι k)) := by
    simp only [quadSt, hb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have e2 : cubSt b (0 : W →ₗ[k] W →ₗ[k] W →ₗ[k] k) = 0 := by
    simp only [cubSt, LinearMap.zero_apply, zero_smul, Finset.sum_const_zero]
  have e3 : linSt b (-3) (0 : W →ₗ[k] k) = 0 := by
    simp only [linSt, LinearMap.zero_apply, zero_smul, Finset.sum_const_zero]
  rw [conformalVector, map_smul, map_sum, state, quadSt_smul, e1, e2, e3]
  simp only [h, ← Finset.smul_sum]
  module

end Conformal

/-! ### Automorphisms of the Heisenberg algebra that fix the conformal vector -/

section Automorphisms

variable {k W ι : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W] [Fintype ι]
  {b : Basis ι k W}

/-- A state of weight one is `a_{-1}(x)|0⟩` for a vector `x`. -/
lemma exists_of_weight_one [DecidableEq ι] {q : LinearMap.BilinForm k W}
    (hb : ∀ i j, q (b i) (b j) = if i = j then 1 else 0) {p : Fock ι k} (h : vir b 0 p = p) :
    ∃ x, p = mode b (-1) x 1 := by
  have h1 : vir b 0 p = ((1 : ℤ) : k) • p := by rw [h, Int.cast_one, one_smul]
  have hc : ∀ x, mode b 1 x p = vacCoeff ι k (mode b 1 x p) • (1 : Fock ι k) := fun x => by
    have hw := weight_mode hb h1 1 x
    rw [show (1 : ℤ) - 1 = 0 by norm_num, Int.cast_zero, zero_smul] at hw
    conv_lhs => rw [eq_const_of_weight_zero b hw, MvPolynomial.constantCoeff_eq]
    rw [MvPolynomial.smul_eq_C_mul, mul_one]; rfl
  refine ⟨∑ i, vacCoeff ι k (mode b 1 (b i) p) • b i, ?_⟩
  rw [← sub_eq_zero]
  have h0 : vir b 0 (1 : Fock ι k) = ((0 : ℤ) : k) • 1 := by
    rw [vir_vac (by norm_num), Int.cast_zero, zero_smul]
  refine eq_zero_of_modes b (m := 1) one_ne_zero ?_ fun n hn x => ?_
  · rw [map_sub, h1, weight_mode hb h0, smul_sub]; norm_num
  · rcases (by omega : n = 1 ∨ 1 < n) with rfl | hn1
    · rw [map_sub, mode_mode_vac hb one_pos, ite_eq_left rfl, hc, ← sub_smul]
      have : vacCoeff ι k (mode b 1 x p) = q x (∑ i, vacCoeff ι k (mode b 1 (b i) p) • b i) := by
        have := sum_coord hb (vacCoeff ι k ∘ₗ (mode b 1).flip p) x
        rw [LinearMap.comp_apply, LinearMap.flip_apply] at this
        rw [← this, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
      rw [this, sub_self, zero_smul]
    · rw [map_sub, mode_mode_vac hb hn, ite_eq_right (by omega), zero_smul, sub_zero]
      exact eq_zero_of_neg_weight b (by omega) (weight_mode hb h1 n x)

omit [CharZero k] [Fintype ι] in
/-- Two linear maps of the Fock space that agree on the vacuum and intertwine the modes in the same
way agree. -/
lemma fock_ext {Φ Ψ : Fock ι k →ₗ[k] Fock ι k} {g : W → W} (h1 : Φ 1 = Ψ 1)
    (hΦ : ∀ n x p, Φ (mode b n x p) = mode b n (g x) (Φ p))
    (hΨ : ∀ n x p, Ψ (mode b n x p) = mode b n (g x) (Ψ p)) : Φ = Ψ := by
  refine LinearMap.ext fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C a => rw [← mul_one (C a), ← MvPolynomial.smul_eq_C_mul, map_smul, map_smul, h1]
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | mul_X p v hp =>
    have e1 : p * MvPolynomial.X v = mode b (-(v.2 : ℤ) - 1) (b v.1) p := by
      rw [mode_neg_basis, mul_comm]
    rw [e1, hΦ, hΨ, hp]

/-- The first clause of Proposition 8.3. The automorphisms `Φ` of the Heisenberg algebra that fix
the vacuum and commute with `L_0` are the isometries of `(W, q)`. That `Φ` is an automorphism is
expressed on the generating fields: the modes of a state `u = a_{-1}(x)|0⟩` of weight one go to the
modes of `Φu`. Such a `Φ` fixes `ω`. -/
theorem heisenberg_automorphisms [DecidableEq ι] {q : LinearMap.BilinForm k W}
    (hb : ∀ i j, q (b i) (b j) = if i = j then 1 else 0) :
    (∀ Φ : Fock ι k ≃ₗ[k] Fock ι k, Φ 1 = 1 → (∀ p, Φ (vir b 0 p) = vir b 0 (Φ p)) →
      (∀ x y, Φ (mode b (-1) x 1) = mode b (-1) y 1 →
        ∀ n p, Φ (mode b n x p) = mode b n y (Φ p)) →
      ∃! g : W ≃ₗ[k] W, (∀ x y, q (g x) (g y) = q x y) ∧ ∀ p, Φ p = fockMap b g.toLinearMap p) ∧
    ∀ g : W ≃ₗ[k] W, (∀ x y, q (g x) (g y) = q x y) →
      Function.Bijective (fockMap b g.toLinearMap) ∧ fockMap b g.toLinearMap 1 = 1 ∧
      fockMap b g.toLinearMap (conformalVector b) = conformalVector b ∧
      (∀ n p, -1 ≤ n → fockMap b g.toLinearMap (vir b n p) =
        vir b n (fockMap b g.toLinearMap p)) ∧
      ∀ n x p, fockMap b g.toLinearMap (mode b n x p) =
        mode b n (g x) (fockMap b g.toLinearMap p) := by
  have inj : ∀ x y, mode b (-1) x (1 : Fock ι k) = mode b (-1) y 1 → x = y := fun x y h => by
    have h2 : ∀ i, q (b i) x = q (b i) y := fun i => by
      have h3 := congrArg (mode b 1 (b i)) h
      rw [mode_mode_vac hb one_pos, mode_mode_vac hb one_pos, ite_eq_left rfl, ite_eq_left rfl]
        at h3
      exact smul_left_injective k (one_ne_zero (α := Fock ι k)) h3
    have h4 : ∀ z, q z x = q z y := fun z => by
      have := b.ext (f₁ := q.flip x) (f₂ := q.flip y) h2
      exact LinearMap.congr_fun this z
    have h5 : ∀ z (i : ι), q (b i) z = b.repr z i := fun z i => by
      conv_lhs => rw [← b.sum_repr z, map_sum]
      simp only [map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    refine b.repr.injective (Finsupp.ext fun i => ?_)
    rw [← h5, ← h5, h4]
  have w1 : ∀ x, vir b 0 (mode b (-1) x (1 : Fock ι k)) = mode b (-1) x 1 := fun x => by
    rw [vir_comm hb, vir_vac (by norm_num), map_zero, zero_sub, add_zero]
    push_cast; module
  have back : ∀ g : W ≃ₗ[k] W, (∀ x y, q (g x) (g y) = q x y) →
      Function.Bijective (fockMap b g.toLinearMap) := fun g hg => by
    have hg' : ∀ x y, q (g.symm x) (g.symm y) = q x y := fun x y => by
      rw [← hg, g.apply_symm_apply, g.apply_symm_apply]
    have key : ∀ g h : W ≃ₗ[k] W, (∀ x y, q (g x) (g y) = q x y) → (∀ x y, q (h x) (h y) = q x y) →
        (∀ x, g (h x) = x) → ∀ p, fockMap b g.toLinearMap (fockMap b h.toLinearMap p) = p :=
      fun g h hg hh hgh p => by
        have := fock_ext (b := b) (g := id)
          (Φ := (fockMap b g.toLinearMap).toLinearMap ∘ₗ (fockMap b h.toLinearMap).toLinearMap)
          (Ψ := LinearMap.id) (by simp) (fun n x p => by
            simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
            rw [fockMap_mode hb (g := h.toLinearMap) hh, fockMap_mode hb (g := g.toLinearMap) hg]
            congr 2
            exact hgh x) fun _ _ _ => rfl
        exact LinearMap.congr_fun this p
    exact ⟨Function.LeftInverse.injective (key g.symm g hg' hg g.symm_apply_apply),
      Function.RightInverse.surjective (key g g.symm hg hg' g.apply_symm_apply)⟩
  refine ⟨fun Φ h1 h0 hΦ => ?_, fun g hg => ⟨back g hg, map_one _, ?_, fun n p hn =>
    fockMap_vir hb (g := g.toLinearMap) hg hn p, fockMap_mode hb (g := g.toLinearMap) hg⟩⟩
  · have hex : ∀ x, ∃ y, Φ (mode b (-1) x 1) = mode b (-1) y 1 := fun x =>
      exists_of_weight_one hb (by rw [← h0, w1])
    choose f hf using hex
    have hiso : ∀ x y, q (f x) (f y) = q x y := fun x y => by
      have h3 := hΦ x (f x) (hf x) 1 (mode b (-1) y 1)
      rw [hf, mode_mode_vac hb one_pos, mode_mode_vac hb one_pos, ite_eq_left rfl, ite_eq_left rfl,
        map_smul, h1] at h3
      exact (smul_left_injective k (one_ne_zero (α := Fock ι k)) h3).symm
    let g₀ : W →ₗ[k] W :=
      { toFun := f
        map_add' := fun x y => inj _ _ (by
          rw [← hf, map_add, LinearMap.add_apply, map_add, hf, hf, map_add, LinearMap.add_apply])
        map_smul' := fun a x => inj _ _ (by
          rw [← hf, map_smul, LinearMap.smul_apply, map_smul, hf, RingHom.id_apply, map_smul,
            LinearMap.smul_apply]) }
    have hbij : Function.Bijective g₀ := by
      constructor
      · intro x y hxy
        refine inj _ _ (Φ.injective ?_)
        rw [hf, hf]
        exact congrArg (fun z => mode b (-1) z (1 : Fock ι k)) hxy
      · intro y
        obtain ⟨x, hx⟩ := exists_of_weight_one hb (p := Φ.symm (mode b (-1) y 1))
          (Φ.injective (by rw [h0, Φ.apply_symm_apply, w1]))
        refine ⟨x, inj _ _ ?_⟩
        change mode b (-1) (f x) 1 = _
        rw [← hf, ← hx, Φ.apply_symm_apply]
    refine ⟨LinearEquiv.ofBijective g₀ hbij, ⟨hiso, fun p => ?_⟩, ?_⟩
    · have := fock_ext (b := b) (g := f) (Φ := Φ.toLinearMap)
        (Ψ := (fockMap b g₀).toLinearMap) (by simp [h1]) (fun n x p => hΦ x (f x) (hf x) n p)
        fun n x p => fockMap_mode hb (g := g₀) hiso n x p
      exact LinearMap.congr_fun this p
    · rintro g ⟨-, hg⟩
      refine LinearEquiv.ext fun x => inj _ _ ?_
      change mode b (-1) (g x) 1 = mode b (-1) (f x) 1
      rw [← hf, hg]
      have := fockMap_neg (b := b) g.toLinearMap 0 x
      rw [show (-((0 : ℕ) : ℤ) - 1) = -1 by norm_num] at this
      exact this.symm
  · have key : ∀ p r : Fock ι k, (∀ x n, 0 < n → mode b n x p = mode b n x r) →
        vir b 0 p = (2 : k) • p → vir b 0 r = (2 : k) • r → p = r := fun p r h hp hr => by
      rw [← sub_eq_zero]
      refine eq_zero_of_modes b (m := 2) two_ne_zero (by
        rw [map_sub, hp, hr, ← smul_sub, Int.cast_ofNat]) fun n hn x => ?_
      rw [map_sub, h x n hn, sub_self]
    have hw : vir b 0 (conformalVector b) = (2 : k) • conformalVector b := by
      rw [vir_conformalVector hb le_rfl, ite_eq_left rfl]
    refine key _ _ (fun x n hn => ?_) ?_ hw
    · obtain ⟨y, rfl⟩ := g.surjective x
      have h2 := fockMap_mode hb (g := g.toLinearMap) hg n y (conformalVector b)
      rw [mode_conformalVector hb hn] at h2
      change _ = mode b n (g y) _ at h2
      rw [← h2, mode_conformalVector hb hn]
      split_ifs
      · have := fockMap_neg (b := b) g.toLinearMap 0 y
        rw [show (-((0 : ℕ) : ℤ) - 1) = -1 by norm_num] at this
        exact this
      · rw [map_zero]
    · rw [← fockMap_vir hb (g := g.toLinearMap) hg (by norm_num), hw, map_smul]

end Automorphisms

/-! ### The cubic state -/

section Cubic

variable {k V ι : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [Fintype ι]

/-- The state `W_d = ⅙ Σ c(e_i,e_j,e_l) a^i_{-1}a^j_{-1}a^l_{-1}|0⟩`. -/
def cubicState (E : EiconalAlgebra k V) (b : Basis ι k V) : Fock ι k :=
  (6 : k)⁻¹ • ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) •
    mode b (-1) (b i) (mode b (-1) (b j) (mode b (-1) (b l) 1))

variable {E : EiconalAlgebra k V} {b : Basis ι k V}

omit [CharZero k] in
lemma cubicState_eq : cubicState E b = state b E.cTri 0 0 := by
  have e1 : quadSt b (-2) (0 : V →ₗ[k] V →ₗ[k] k) = 0 := by
    simp only [quadSt, LinearMap.zero_apply, zero_smul, Finset.sum_const_zero]
  have e2 : linSt b (-3) (0 : V →ₗ[k] k) = 0 := by
    simp only [linSt, LinearMap.zero_apply, zero_smul, Finset.sum_const_zero]
  rw [state, e1, e2, smul_zero, smul_zero, add_zero, add_zero]
  rfl

omit [CharZero k] in
lemma cTri_symm (x y z : V) : E.cTri x y z = E.cTri y x z ∧ E.cTri x y z = E.cTri x z y := by
  simp only [cTri_apply]
  exact ⟨E.c_swap x y z, E.c_swap' x y z⟩

variable [DecidableEq ι] (hb : ∀ i j, E.B (b i) (b j) = if i = j then 1 else 0)

include hb

omit [CharZero k] in
lemma contr_cTri [FiniteDimensional k V] (h0 : ∀ x, LinearMap.trace k V (E.L x) = 0) :
    contr b E.cTri = 0 := by
  ext x
  rw [contr, LinearMap.sum_apply, LinearMap.zero_apply, ← h0 x, LinearMap.trace_eq_matrix_trace k b,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h5 : ∀ z, b.repr z i = E.B z (b i) := fun z => by
    conv_rhs => rw [← b.sum_repr z, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h5, (cTri_symm (E := E) (b i) (b i) x).2,
    (cTri_symm (E := E) (b i) x (b i)).1]
  rfl

/-- **Proposition 8.1**. If all multiplications have trace 0, then `W_d` is a primary state of
weight three, and it is fixed by the automorphisms of the algebra. The space has the central charge
`dim V`, which is 26 for the Albert carrier. -/
theorem cubic_primary [FiniteDimensional k V] (h0 : ∀ x, LinearMap.trace k V (E.L x) = 0) :
    vir b 0 (cubicState E b) = (3 : k) • cubicState E b ∧
      (∀ n : ℤ, 1 ≤ n → vir b n (cubicState E b) = 0) ∧
      (∀ g ∈ Aut E, fockMap b g.toLinearMap (cubicState E b) = cubicState E b) ∧
      vir b 2 (conformalVector b) = ((finrank k V : k) / 2) • 1 := by
  have hs1 := fun x y z => (cTri_symm (E := E) x y z).1
  have hs2 := fun x y z => (cTri_symm (E := E) x y z).2
  have hw : vir b 0 (cubicState E b) = (3 : k) • cubicState E b := by
    rw [cubicState_eq]; exact vir_zero_state hb _ _ _
  refine ⟨hw, fun n hn => ?_, fun g hg => ?_, ?_⟩
  · have := (primary_iff hb hs1 hs2 0 0 0 0).2 ⟨fun x y => by simp, fun x => by simp, fun x => by
      rw [contr_cTri hb h0]; simp⟩ n hn
    rw [virB_apply, zero_mul, zero_smul, sub_zero] at this
    rw [cubicState_eq, this]
  · refine (fockMap_eq_iff hb (Aut.form hg) hw).2 ?_
    obtain ⟨e1, e2, e3⟩ := tens_state hb hs1 hs2 0 0
    rw [cubicState_eq, e1, e2, e3]
    exact ⟨fun x y z => Aut.tensor hg x y z, fun _ _ => rfl, fun _ => rfl⟩
  · rw [vir_conformalVector hb (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl,
      Module.finrank_eq_card_basis b]

/-- **Proposition 8.2**. `a_1(x)a_{-1}(y)|0⟩ = B(x,y)|0⟩` and `a_1(y)a_1(x)W_d = a_{-1}(x⋆y)|0⟩`.
Hence the state `W_d` determines the product. -/
theorem operator_products :
    (∀ x y, mode b 1 x (mode b (-1) y (1 : Fock ι k)) = E.B x y • 1) ∧
      (∀ x y, mode b 1 y (mode b 1 x (cubicState E b)) = mode b (-1) (E.mul x y) 1) ∧
      ∀ E' : EiconalAlgebra k V, E'.B = E.B → cubicState E' b = cubicState E b →
        E'.mul = E.mul := by
  have key : ∀ E' : EiconalAlgebra k V, E'.B = E.B → ∀ x y,
      mode b 1 y (mode b 1 x (cubicState E' b)) = mode b (-1) (E'.mul x y) 1 :=
    fun E' hE' x y => by
      have hb' : ∀ i j, E'.B (b i) (b j) = if i = j then 1 else 0 := by rw [hE']; exact hb
      have e1 : cubicState E' b = (6 : k)⁻¹ • cubSt b E'.cTri := rfl
      rw [e1, map_smul, mode_cubSt hb (fun x y z => (cTri_symm (E := E') x y z).1)
        (fun x y z => (cTri_symm (E := E') x y z).2) one_pos, ite_eq_left rfl, map_smul, map_smul,
        mode_quadSt hb one_pos, ite_eq_left (by norm_num), ite_eq_left rfl, Int.cast_one, one_smul]
      have e2 : (E'.cTri x).flip = E'.cTri x := by
        ext u v; exact ((cTri_symm (E := E') x u v).2).symm
      have e3 : linSt b (-1) (E'.cTri x y) = mode b (-1) (E'.mul x y) 1 :=
        sum_coord hb' ((mode b (-1)).flip (1 : Fock ι k)) (E'.mul x y)
      rw [e2, e3]
      module
  refine ⟨fun x y => ?_, key E rfl, fun E' hE' h => ?_⟩
  · rw [mode_mode_vac hb one_pos, ite_eq_left rfl]
  · ext x y
    have h1 := key E' hE' x y
    rw [h, key E rfl x y] at h1
    refine b.repr.injective (Finsupp.ext fun i => ?_)
    have h2 := congrArg (mode b 1 (b i)) h1
    rw [mode_mode_vac hb one_pos, mode_mode_vac hb one_pos, ite_eq_left rfl, ite_eq_left rfl] at h2
    have h3 := smul_left_injective k (one_ne_zero (α := Fock ι k)) h2
    have h5 : ∀ z, b.repr z i = E.B (b i) z := fun z => by
      conv_rhs => rw [← b.sum_repr z, map_sum]
      simp only [map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [h5, h5]
    exact h3.symm

/-- **Proposition 8.3**, second clause. An isometry of `(V, B)` fixes `W_d` if and only if it is an
automorphism of the algebra. The field is arbitrary of characteristic 0: over `ℂ` this is the
stabilizer `F₄(ℂ)` in `O(V_ℂ, q)`, and over `ℝ` the compact group. -/
theorem cubic_stabilizer {g : V ≃ₗ[k] V} (hg : ∀ x y, E.B (g x) (g y) = E.B x y) :
    fockMap b g.toLinearMap (cubicState E b) = cubicState E b ↔ g ∈ Aut E := by
  have hs1 := fun x y z => (cTri_symm (E := E) x y z).1
  have hs2 := fun x y z => (cTri_symm (E := E) x y z).2
  have hw : vir b 0 (cubicState E b) = (3 : k) • cubicState E b := by
    rw [cubicState_eq]; exact vir_zero_state hb _ _ _
  rw [fockMap_eq_iff hb hg hw]
  obtain ⟨e1, e2, e3⟩ := tens_state hb hs1 hs2 0 0
  rw [cubicState_eq, e1, e2, e3]
  constructor
  · rintro ⟨h, -⟩
    refine ⟨hg, fun x y => ?_⟩
    refine b.repr.injective (Finsupp.ext fun i => ?_)
    have h5 : ∀ z, b.repr z i = E.B z (b i) := fun z => by
      conv_rhs => rw [← b.sum_repr z, map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h5, h5]
    have h6 := h x y (g.symm (b i))
    rw [g.apply_symm_apply] at h6
    have h7 := hg (E.mul x y) (g.symm (b i))
    rw [g.apply_symm_apply] at h7
    exact h7.trans h6.symm
  · exact fun h => ⟨fun x y z => Aut.tensor h x y z, fun _ _ => rfl, fun _ => rfl⟩

end Cubic

end

end Albert27
