/-
"The Triple Coincidence at c = 26", Theorems 8.3 and 8.4, for `V = J₀ ⊗ ℂ`.

The Heisenberg vertex algebra `H_V` is modelled by the polynomials in the variables
`X (i, p) = a^i_{-p-1}` over `ℂ`, where `i` runs through an orthonormal basis of `J₀`, with the
products `u_(n) v` that the normal ordering formula gives (`Fock.lean`). The group `F₄` acts by
substitutions (`act`). A current is `a_x = ∑ ⟨x, e_i⟩ a^i` (`cur`), for real `x`; all the formulas
are linear in `x`.

`heisenberg_cubic` is Theorem 8.3 (i) and (ii), `ope_current` and `ope_cross` are (iii), and
`triple_from_ope` is (iv) with an explicit formula. `canonical_lift` is the equality
`⟨W_d⟩ = H_V^{F₄}` of Theorem 8.4, and `fixed_simple` says that this algebra is simple.
-/
import TripleCoincidence.Conformal
import TripleCoincidence.Lift
import TripleCoincidence.Simple
import TripleCoincidence.Peirce

namespace TripleCoincidence

open MvPolynomial Matrix AlbertPairChannels

/-! ### Products of a current with a state -/

section general

variable {ι k : Type*} [Field k]

lemma nprod_X (n : ℤ) (i : ι) (v : Fock ι k) : nprod n (X (i, 0)) v = mode i n v := by
  rw [nprod_apply, coeff_Y_X]; congr 2; ring

variable [Fintype ι]

/-- `W_(n) v` for a state `v` that is linear in the variables `X (i, 0)`. -/
lemma nprod_cubic_linear [CharZero k] {d : ι → ι → ι → k}
    (h1 : ∀ i j l, d i j l = d j i l) (h2 : ∀ i j l, d i j l = d i l j) (r : ι → k) :
    let v : Fock ι k := ∑ i, r i • X (i, 0)
    let q : Fock ι k := (2⁻¹ : k) • ∑ i, ∑ j, (∑ l, d i j l * r l) • (X (i, 0) * X (j, 0))
    nprod 1 (cubicState d) v = q ∧ nprod 0 (cubicState d) v = trans ι k q ∧
      ∀ n, 2 ≤ n → nprod n (cubicState d) v = 0 := by
  classical
  intro v q
  have hv : Low v := Low.sum fun i => (low_X i).smul _
  have hd : ∀ i, pderiv (i, 0) v = C (r i) := fun i => by
    simp only [v, _root_.map_sum, Derivation.map_smul, pderiv_X_ite, and_true, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [smul_eq_C_mul, mul_one]
  have hq : ∀ F : ι → ι → Fock ι k, ∑ i, ∑ j, ∑ l, d i j l • (F i j * C (r l)) =
      ∑ i, ∑ j, (∑ l, d i j l * r l) • F i j := fun F => by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul, mul_comm (F i j), ← smul_eq_C_mul]
  have hr : ∀ N : ℤ, (Y (cubicState d) v).coeff N = (6⁻¹ : k) • ∑ i, ∑ j, ∑ l, d i j l •
      (Y (X (i, 0) * (X (j, 0) * X (l, 0))) v).coeff N := fun N => by
    rw [cubicState]
    simp only [_root_.map_sum, LinearMap.sum_apply, HahnSeries.coeff_sum, _root_.map_smul,
      LinearMap.smul_apply, HahnSeries.coeff_smul, Finset.smul_sum, smul_smul]
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · rw [(nprod_cubic h1 h2 hv).1]
    simp only [hd, pderiv_C, mul_zero, smul_zero, Finset.sum_const_zero, add_zero, ← mul_assoc]
    rw [hq fun i j => X (i, 0) * X (j, 0)]
  · have h3 : ∀ S : Fock ι k, (6⁻¹ : k) • (S + S + S) = (2⁻¹ : k) • S := fun S => by
      rw [show S + S + S = (3 : k) • S by module, smul_smul]; norm_num
    have h4 : ∀ (i j : ι) (w : Fock ι k), (cre (i, 0) * (cre (j, 0) * HahnSeries.C w)).coeff 1 =
        (X (i, 0) * X (j, 1) + X (i, 1) * X (j, 0)) * w := fun i j w => by
      rw [coeff_cre_mul (i, 0) _ 1 (K := 2) fun m _ => ((reg_C w).mul _) _ (by omega),
        Finset.sum_range_succ, Finset.sum_range_one,
        coeff_cre_mul (j, 0) _ _ (K := 2) fun m _ => coeff_C' w _ (by push_cast; omega),
        Finset.sum_range_succ, Finset.sum_range_one, coeff_C' w _ (by norm_num),
        show ((1 : ℤ) - (0 : ℕ) - (1 : ℕ)) = 0 by norm_num, coeff_C_zero',
        show ((1 : ℤ) - (1 : ℕ)) = 0 by norm_num, ((reg_C w)).coeff_zero, coeff_C_zero']
      simp
      ring
    have h5 : ∀ i j l, (Y (X (i, 0) * (X (j, 0) * X (l, 0))) v).coeff (-0 - 1) =
        ((X (i, 0) * X (j, 1) + X (i, 1) * X (j, 0)) * C (r l) +
          (X (i, 0) * X (l, 1) + X (i, 1) * X (l, 0)) * C (r j)) +
          (X (j, 0) * X (l, 1) + X (j, 1) * X (l, 0)) * C (r i) := fun i j l => by
      rw [Y_three hv]
      simp only [hd, pderiv_C, _root_.map_zero, mul_zero, add_zero, HahnSeries.coeff_add,
        coeff_z]
      rw [(((reg_C v).mul _).mul _).mul _ _ (by norm_num), zero_add,
        show (-0 - 1 + 2 : ℤ) = 1 by norm_num, h4, h4, h4]
    rw [nprod_apply, hr]
    simp only [h5, smul_add, Finset.sum_add_distrib]
    have s1 := sum_sym h1 h2 fun i j l => (X (j, 0) * X (l, 1) + X (j, 1) * X (l, 0)) * C (r i)
    have s3 : ∑ i, ∑ j, ∑ l, d i j l •
          ((X (i, 0) * X (l, 1) + X (i, 1) * X (l, 0)) * C (r j) : Fock ι k) =
        ∑ i, ∑ j, ∑ l, d i j l • ((X (j, 0) * X (l, 1) + X (j, 1) * X (l, 0)) * C (r i)) := s1.2
    rw [s3, s1.1]
    rw [← smul_add, ← smul_add, h3, ← s1.1, hq fun i j => X (i, 0) * X (j, 1) + X (i, 1) * X (j, 0),
      Derivation.map_smul, _root_.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.map_smul, Derivation.leibniz, trans, mkDerivation_X, mkDerivation_X]
    simp only [Nat.cast_zero, zero_add, one_smul, smul_eq_mul]
    rw [mul_comm (X (j, 0))]
  · rw [nprod_apply, hr]
    have h5 : ∀ i j l, (Y (X (i, 0) * (X (j, 0) * X (l, 0))) v).coeff (-n - 1) = 0 := by
      intro i j l
      rw [Y_three hv]
      simp only [hd, pderiv_C, _root_.map_zero, mul_zero, add_zero, HahnSeries.coeff_add,
        coeff_z]
      rw [(((reg_C v).mul _).mul _).mul _ _ (by omega), ((reg_C _).mul _).mul _ _ (by omega),
        ((reg_C _).mul _).mul _ _ (by omega), ((reg_C _).mul _).mul _ _ (by omega)]
      simp
    simp only [h5, smul_zero, Finset.sum_const_zero]

/-- `(∑ r_i X_i) (1) ((1/2) ∑ s_{mn} X_m X_n) = ∑ (∑ r_i s_{in}) X_n` for symmetric `s`. -/
lemma nprod_linear_quadratic [CharZero k] (r : ι → k) {s : ι → ι → k} (hs : ∀ i j, s i j = s j i) :
    nprod 1 (∑ i, r i • X (i, 0) : Fock ι k)
      ((2⁻¹ : k) • ∑ m, ∑ n, s m n • (X (m, 0) * X (n, 0))) =
      ∑ n, (∑ i, r i * s i n) • X (n, 0) := by
  classical
  have h1 : ∀ i, nprod 1 (X (i, 0)) ((2⁻¹ : k) • ∑ m, ∑ n, s m n • (X (m, 0) * X (n, 0)) :
      Fock ι k) = ∑ n, s i n • X (n, 0) := fun i => by
    have h2 : ∀ m n, pderiv (i, 0) (s m n • (X (m, 0) * X (n, 0)) : Fock ι k) =
        (if m = i then s i n • X (n, 0) else 0) + if n = i then s i m • X (m, 0) else 0 :=
      fun m n => by
      rw [Derivation.map_smul, Derivation.leibniz, pderiv_X_ite, pderiv_X_ite]
      simp only [and_true, smul_eq_mul, mul_ite, mul_one, mul_zero, smul_add, smul_ite, smul_zero]
      rw [add_comm]
      congr 1
      · split_ifs with h
        · rw [h]
        · rfl
      · split_ifs with h
        · rw [h, hs]
        · rfl
    rw [nprod_X, mode_of_nonneg i (by norm_num), show (1 - 1 : ℤ).toNat = 0 from rfl,
      Derivation.map_smul, _root_.map_sum]
    simp only [_root_.map_sum, h2, Finset.sum_add_distrib]
    have e2 : ∀ S : Fock ι k, ((1 : ℤ) : k) • (2⁻¹ : k) • (S + S) = S := fun S => by
      rw [show S + S = (2 : k) • S by module, smul_smul, smul_smul]; norm_num
    conv_rhs => rw [← e2 (∑ n, s i n • X (n, 0))]
    congr 3
    · simp [Finset.sum_ite_irrel]
    · simp
  rw [_root_.map_sum, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun i _ => (LinearMap.map_smul₂ (nprod 1) (r i) (X (i, 0)) _).trans
    (congrArg (r i • ·) (h1 i))]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => (Finset.sum_smul ..).symm

end general

/-! ### The states and the action of `F₄` -/

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)

/-- The cubic state `W_d = (1/6) d_{ijl} a^i a^j a^l` over `ℂ`. -/
noncomputable def Wd : Fock ι ℂ := cubicState fun i j l => (dJ e i j l : ℂ)

/-- The current `a_x = ∑ ⟨x, e_i⟩ a^i`. -/
noncomputable def cur (x : V) : Fock ι ℂ := ∑ i, ((inner ℝ x (e i) : ℝ) : ℂ) • X (i, 0)

lemma cx_W : cx (cubicState (dJ e)) = Wd e := map_cubicState _ _

omit [Fintype ι] in
lemma cx_smul (r : ℝ) (a : Fock ι ℝ) : cx (r • a) = (r : ℂ) • cx a := map_smul_poly _ r a

lemma cur_add (x y : V) : cur e (x + y) = cur e x + cur e y := by
  simp only [cur, inner_add_left, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

lemma cur_smul (r : ℝ) (x : V) : cur e (r • x) = (r : ℂ) • cur e x := by
  simp only [cur, real_inner_smul_left, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

lemma cur_injective : Function.Injective (cur e) := fun x y h => by
  classical
  refine InnerProductSpace.ext_inner_right_basis e.toBasis fun i => ?_
  have h1 := congrArg (fun f => pderiv (i, 0) f) h
  simp only [cur, _root_.map_sum, Derivation.map_smul, pderiv_X_ite, and_true, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [smul_eq_C_mul, smul_eq_C_mul, mul_one, mul_one] at h1
  rw [OrthonormalBasis.coe_toBasis]
  exact Complex.ofReal_injective (C_injective _ _ h1)

section act

variable [DecidableEq ι]

/-- The action of `g ∈ F₄` on the states, by automorphisms of the algebra of polynomials with
`a_x ↦ a_{g x}`. -/
noncomputable def act (g : F4) : Fock ι ℂ →ₐ[ℂ] Fock ι ℂ :=
  rot ((matF e g).map (algebraMap ℝ ℂ))

/-- The subspace `H_V^{F₄}` of the states that `F₄` fixes. -/
noncomputable def fixF : Submodule ℂ (Fock ι ℂ) := fixedBy (cxMat (grpF e))

lemma mem_fixF {v : Fock ι ℂ} : v ∈ fixF e ↔ ∀ g : F4, act e g v = v := by
  constructor
  · exact fun h g => h _ ⟨_, ⟨g, rfl⟩, rfl⟩
  · rintro h _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact h g

lemma matF_apply (g : F4) (i j : ι) : matF e g i j = inner ℝ (e i) (F4.onV g (e j)) := by
  rw [matF, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]; rfl

/-- `g a_x = a_{g x}`. -/
theorem act_cur (g : F4) (x : V) : act e g (cur e x) = cur e (F4.onV g x) := by
  rw [cur, _root_.map_sum, cur]
  simp only [_root_.map_smul, act, rot_X, Finset.smul_sum, smul_smul, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h1 : inner ℝ (F4.onV g x) (e j) = ∑ i, inner ℝ x (e i) * matF e g j i := by
    conv_lhs => rw [← e.sum_repr x, _root_.map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_smul_left, OrthonormalBasis.repr_apply_apply, matF_apply,
      real_inner_comm x, real_inner_comm (F4.onV g (e i))]
  rw [h1, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul]; rfl

lemma cx_orthogonal : ∀ g ∈ cxMat (grpF e), gᵀ * g = 1 := by
  rintro _ ⟨g, hg, rfl⟩
  rw [← Matrix.transpose_map, ← Matrix.map_mul, grpF_orthogonal e g hg,
    Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]

/-- `F₄` acts by automorphisms of the products `u_(n) v`. -/
theorem act_nprod (g : F4) (n : ℤ) (u v : Fock ι ℂ) :
    act e g (nprod n u v) = nprod n (act e g u) (act e g v) :=
  (nprod_rot (cx_orthogonal e _ ⟨_, ⟨g, rfl⟩, rfl⟩) n u v).symm

end act

/-! ### Theorem 8.3 -/

lemma dC_swap (i j l : ι) : (dJ e i j l : ℂ) = dJ e j i l := by rw [dJ_swap]
lemma dC_swap' (i j l : ι) : (dJ e i j l : ℂ) = dJ e i l j := by rw [dJ_swap']

/-- **Theorem 8.3** (i) and (ii). The products of `T` with itself are those of a conformal vector of
central charge 26: `T_(3) T = (26/2) 1`, `T_(2) T = 0`, `T_(1) T = 2 T`, `T_(0) T = ∂T` and
`T_(m) T = 0` for `m ≥ 4`. The state `W_d` is fixed by `F₄`, and it is primary of weight 3:
`T_(1) W = 3 W`, `T_(0) W = ∂W` and `T_(m) W = 0` for `m ≥ 2`. -/
theorem heisenberg_cubic [DecidableEq ι] :
    (nprod 3 (stateT ι ℂ) (stateT ι ℂ) = (26 / 2 : ℂ) • 1 ∧
      nprod 2 (stateT ι ℂ) (stateT ι ℂ) = 0 ∧
      nprod 1 (stateT ι ℂ) (stateT ι ℂ) = (2 : ℂ) • stateT ι ℂ ∧
      nprod 0 (stateT ι ℂ) (stateT ι ℂ) = trans ι ℂ (stateT ι ℂ) ∧
      ∀ m, 4 ≤ m → nprod m (stateT ι ℂ) (stateT ι ℂ) = 0) ∧
    (∀ g : F4, act e g (Wd e) = Wd e) ∧
    nprod 1 (stateT ι ℂ) (Wd e) = (3 : ℂ) • Wd e ∧
    nprod 0 (stateT ι ℂ) (Wd e) = trans ι ℂ (Wd e) ∧
    ∀ m, 2 ≤ m → nprod m (stateT ι ℂ) (Wd e) = 0 := by
  have h := T_conformal (ι := ι) (k := ℂ)
  rw [card_basis e] at h
  refine ⟨by exact_mod_cast h, fun g => ?_, cubic_primary (dC_swap e) (dC_swap' e) fun i => ?_⟩
  · have h1 : cubicState (dJ e) ∈ fixedBy (grpF e) := by
      rw [← canonical_lift_real]; exact subset_generated _ rfl
    rw [← cx_W, act, cx, rot_map, h1 _ ⟨g, rfl⟩]
  · rw [← Complex.ofReal_sum, dJ_trace, Complex.ofReal_zero]

/-- The operator product of two currents: `a_x(z) a_y(w) ~ ⟨x, y⟩ (z - w)^{-2}`. -/
theorem ope_currents (x y : V) (n : ℤ) (hn : 0 ≤ n) :
    nprod n (cur e x) (cur e y) = if n = 1 then ((inner ℝ x y : ℝ) : ℂ) • 1 else 0 := by
  classical
  have h1 : ∀ i, nprod n (X (i, 0)) (cur e y) =
      if n = 1 then ((inner ℝ y (e i) : ℝ) : ℂ) • 1 else 0 := fun i => by
    rw [nprod_X, mode_of_nonneg i hn, cur, _root_.map_sum]
    simp only [Derivation.map_smul, pderiv_X_ite, smul_ite, smul_zero]
    split_ifs with h
    · subst h; simp
    · by_cases h0 : n = 0
      · rw [h0, Int.cast_zero, zero_smul]
      · have : ¬(0 = (n - 1).toNat) := by omega
        simp only [this, and_false, ite_false, Finset.sum_const_zero, smul_zero]
  conv_lhs => rw [cur]
  rw [_root_.map_sum, LinearMap.sum_apply]
  simp only [_root_.map_smul, LinearMap.smul_apply, h1]
  split_ifs with h
  · simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [← e.sum_inner_mul_inner x y, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, real_inner_comm y]
  · simp

/-- **Theorem 8.3** (iii), the first product:
`W_d(z) a_y(w) ~ (1/2) d(y, e_i, e_j) :a^i a^j:(z) (z - w)^{-2}`. In terms of the products, with
`q_y = (1/2) d(e_i, e_j, y) a^i a^j`, this is `W_(1) a_y = q_y`, `W_(0) a_y = ∂q_y`, and
`W_(n) a_y = 0` for `n ≥ 2`. -/
theorem ope_current (y : V) :
    let q : Fock ι ℂ :=
      (2⁻¹ : ℂ) • ∑ i, ∑ j, ((dForm (e i) (e j) y : ℝ) : ℂ) • (X (i, 0) * X (j, 0))
    nprod 1 (Wd e) (cur e y) = q ∧ nprod 0 (Wd e) (cur e y) = trans ι ℂ q ∧
      ∀ n, 2 ≤ n → nprod n (Wd e) (cur e y) = 0 := by
  classical
  have h := nprod_cubic_linear (dC_swap e) (dC_swap' e) fun i => ((inner ℝ y (e i) : ℝ) : ℂ)
  have h1 : ∀ i j, ∑ l, (dJ e i j l : ℂ) * ((inner ℝ y (e l) : ℝ) : ℂ) =
      ((dForm (e i) (e j) y : ℝ) : ℂ) := fun i j => by
    conv_rhs => rw [← e.sum_repr y, _root_.map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply, real_inner_comm, dJ,
      Complex.ofReal_mul, mul_comm]
  simp only [h1] at h
  exact h

/-- The cross product `x × y = 2 (x ∘ y - (1/3) tr(x ∘ y) 1)` on `J₀`. -/
noncomputable def crossV (x y : V) : V := (2 : ℝ) • pi0 ((x : J) * (y : J))

lemma coe_crossV (x y : V) :
    (crossV x y : J) = (2 : ℝ) • ((x : J) * y - (tr ((x : J) * y) / 3) • (1 : J)) := rfl

/-- `⟨x × y, z⟩ = d(x, y, z)`, the definition of `x × y` in Theorem 8.3 (iii). -/
theorem inner_crossV (x y z : V) : inner ℝ (crossV x y) z = dForm x y z := by
  rw [crossV, real_inner_smul_left, dForm_eq, dV, vm_eq]

/-- **Theorem 8.3** (iii), the second product: `a_x (1) (W_(1) a_y) = a_{x × y}`. -/
theorem ope_cross (x y : V) :
    nprod 1 (cur e x) (nprod 1 (Wd e) (cur e y)) = cur e (crossV x y) := by
  rw [(ope_current e y).1]
  refine (nprod_linear_quadratic _ fun i j => by rw [d_swap]).trans ?_
  rw [cur]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_crossV]
  congr 1
  conv_rhs => rw [← e.sum_repr x, _root_.map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    OrthonormalBasis.repr_apply_apply, real_inner_comm x, d_swap' (e i) y]

/-- The product of two states `u`, `v` that is given by iterated operator products with `W_d`:
`u_(1) (W_(1) v)`. On currents it is `a_x, a_y ↦ a_{x × y}` (`ope_cross`). -/
noncomputable def star (u v : Fock ι ℂ) : Fock ι ℂ := nprod 1 u (nprod 1 (Wd e) v)

lemma coe_mul_eq (x y : V) :
    (x : J) * y = (2⁻¹ : ℝ) • (crossV x y : J) + (inner ℝ x y / 3 : ℝ) • (1 : J) := by
  have h : tr ((x : J) * y) = inner ℝ x y := (inner_eq _ _).symm
  rw [coe_crossV, h]
  module

/-- The triple product of traceless elements in terms of `x × y` and the trace form. -/
theorem triple_eq (x y z : V) : triple (x : J) (y : J) (z : J) =
    (4⁻¹ : ℝ) • ((crossV (crossV x y) z + crossV x (crossV y z) - crossV y (crossV x z) : V) : J) +
      (3⁻¹ : ℝ) • ((inner ℝ x y • z + inner ℝ y z • x - inner ℝ x z • y : V) : J) +
      (dForm x y z / 6) • (1 : J) := by
  have h1 : ∀ (u v w : V), (u : J) * v * w = (4⁻¹ : ℝ) • (crossV (crossV u v) w : J) +
      (dForm u v w / 6) • (1 : J) + (inner ℝ u v / 3 : ℝ) • (w : J) := fun u v w => by
    rw [coe_mul_eq u v, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, coe_mul_eq, inner_crossV]
    module
  have h2 : ∀ u v w : V, crossV u (crossV v w) = crossV (crossV v w) u := fun u v w => by
    rw [crossV, mul_comm]; rfl
  rw [triple, h1 x y z, mul_comm (x : J), h1 y z x, mul_comm (y : J), h1 x z y, h2, h2,
    ← d_rot x y z, d_swap' x z y]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
  module

/-- **Theorem 8.3** (iv): the triple product `{x, y, z} = (x ∘ y) ∘ z + x ∘ (y ∘ z) - y ∘ (x ∘ z)`
on `J₀` from iterated operator products of `W_d` and the currents. Its traceless part `t` is given
by `a_t = (1/4) ((a_x ⋆ a_y) ⋆ a_z + a_x ⋆ (a_y ⋆ a_z) - a_y ⋆ (a_x ⋆ a_z))
  + (1/3) (⟨x, y⟩ a_z + ⟨y, z⟩ a_x - ⟨x, z⟩ a_y)`,
where `u ⋆ v = u_(1) (W_(1) v)`, and its trace by `(1/2) a_x (1) (a_y ⋆ a_z) = (tr {x, y, z}) 1`.
The scalar products are the products `a_x (1) a_y = ⟨x, y⟩ 1` (`ope_currents`). -/
theorem triple_from_ope (x y z : V) :
    cur e (pi0 (triple (x : J) (y : J) (z : J))) =
        (4⁻¹ : ℂ) • (star e (star e (cur e x) (cur e y)) (cur e z) +
          star e (cur e x) (star e (cur e y) (cur e z)) -
            star e (cur e y) (star e (cur e x) (cur e z))) +
          (3⁻¹ : ℂ) • (nprod 1 (cur e x) (cur e y) * cur e z +
            nprod 1 (cur e y) (cur e z) * cur e x - nprod 1 (cur e x) (cur e z) * cur e y) ∧
      (2⁻¹ : ℂ) • nprod 1 (cur e x) (star e (cur e y) (cur e z)) =
        ((tr (triple (x : J) (y : J) (z : J)) : ℝ) : ℂ) • 1 := by
  have h1 : ∀ x y, star e (cur e x) (cur e y) = cur e (crossV x y) := ope_cross e
  have h2 : ∀ x y, nprod 1 (cur e x) (cur e y) = ((inner ℝ x y : ℝ) : ℂ) • 1 := fun x y => by
    rw [ope_currents e x y 1 (by norm_num), ite_eq_left rfl]
  have h3 : ∀ x y : V, cur e (x - y) = cur e x - cur e y := fun x y => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ y, cur_add, cur_smul]
    push_cast; module
  constructor
  · rw [triple_eq, _root_.map_add, _root_.map_add, _root_.map_smul, _root_.map_smul,
      _root_.map_smul, pi0_one, pi0_coe, pi0_coe, smul_zero, add_zero]
    simp only [h1, h2, h3, cur_add, cur_smul, smul_mul_assoc, one_mul]
    push_cast; rfl
  · rw [h1, h2, smul_smul, triple_eq, _root_.map_add, _root_.map_add, _root_.map_smul,
      _root_.map_smul, _root_.map_smul, tr_coe, tr_coe, tr_one, real_inner_comm, inner_crossV,
      ← d_rot]
    congr 1
    simp only [smul_eq_mul]
    push_cast; ring

/-! ### Theorem 8.4 -/

/-- **Theorem 8.4**: the vertex subalgebra generated by the cubic state `W_d` is the algebra
`H_V^{F₄}` of the states that are fixed by `F₄`. -/
theorem canonical_lift [DecidableEq ι] : generated {Wd e} = fixF e := by
  rw [← cx_W]
  exact complex_generated (grpF_orthogonal e) (canonical_lift_real e)

/-- **Theorem 8.4**, Step 1 of the proof, with the constants of the paper: `W_(3) W = (28/3) T`,
`W_(1) W = (1/6) (x₁ · x₁)² + (14/3) x₁ · x₃`, `T_(-1) T = (1/4) (x₁ · x₁)² + x₁ · x₃` and
`W_(1) W - (2/3) T_(-1) T = 4 x₁ · x₃`. -/
theorem step_one : nprod 3 (Wd e) (Wd e) = (28 / 3 : ℂ) • stateT ι ℂ ∧
    nprod 1 (Wd e) (Wd e) = (6⁻¹ : ℂ) • dot ι ℂ 0 0 ^ 2 + (14 / 3 : ℂ) • dot ι ℂ 2 0 ∧
    nprod (-1) (stateT ι ℂ) (stateT ι ℂ) = (4⁻¹ : ℂ) • dot ι ℂ 0 0 ^ 2 + dot ι ℂ 2 0 ∧
    nprod 1 (Wd e) (Wd e) - (2 / 3 : ℂ) • nprod (-1) (stateT ι ℂ) (stateT ι ℂ) =
      (4 : ℂ) • dot ι ℂ 2 0 := by
  have h1 : nprod 1 (Wd e) (Wd e) =
      (6⁻¹ : ℂ) • dot ι ℂ 0 0 ^ 2 + (14 / 3 : ℂ) • dot ι ℂ 2 0 := by
    rw [← cx_W, cx, nprod_map, nprod_one_J, _root_.map_add, map_smul_poly, map_smul_poly,
      _root_.map_pow, map_dot, map_dot]
    norm_num
  refine ⟨?_, h1, nprod_T_T, ?_⟩
  · rw [← cx_W, cx, nprod_map, nprod_three_J, map_smul_poly, map_stateT]
    norm_num
  · rw [h1, nprod_T_T]
    module

variable [DecidableEq ι]

lemma fixF_isVertexSubalgebra : IsVertexSubalgebra (fixF e) :=
  fixed_isVertexSubalgebra (cx_orthogonal e)

/-- The states `x_p · x_q` are fixed. -/
lemma dot_mem_fixF (p q : ℕ) : dot ι ℂ p q ∈ fixF e := by
  have hU := fixF_isVertexSubalgebra e
  have hW : Wd e ∈ fixF e := (mem_fixF e).2 (heisenberg_cubic e).2.1
  have h := step_one e
  have hT : stateT ι ℂ ∈ fixF e := by
    have := hU.nprod_mem _ hW _ hW 3
    rw [h.1] at this
    exact ((fixF e).smul_mem_iff (by norm_num)).1 this
  have hD : dot ι ℂ 0 0 ∈ fixF e := ((fixF e).smul_mem_iff (by norm_num)).1 hT
  have hQ : dot ι ℂ 2 0 ∈ fixF e := by
    have := (fixF e).sub_mem (hU.nprod_mem _ hW _ hW 1)
      ((fixF e).smul_mem (2 / 3 : ℂ) (hU.nprod_mem _ hT _ hT (-1)))
    rw [h.2.2.2] at this
    exact ((fixF e).smul_mem_iff (by norm_num)).1 this
  exact dot_mem _ hD (fun v hv => hU.nprod_mem _ hD v hv 0)
    (fun v hv => hU.nprod_mem _ hQ v hv 1) p q

/-- **Theorem 8.4**: `H_V^{F₄}` contains `T`. Its central charge is therefore that of `H_V`, by
`heisenberg_cubic`. -/
theorem T_mem_fixF : stateT ι ℂ ∈ fixF e := (fixF e).smul_mem _ (dot_mem_fixF e 0 0)

/-- **Theorem 8.4**: `H_V^{F₄}` is simple. A subspace `I` of it with `u_(n) v ∈ I` for all states
`u` of the algebra, all `v ∈ I` and all `n` is `0` or the whole algebra. -/
theorem fixed_simple {I : Submodule ℂ (Fock ι ℂ)} (hIU : I ≤ fixF e)
    (hI : ∀ u ∈ fixF e, ∀ v ∈ I, ∀ n, nprod n u v ∈ I) : I = ⊥ ∨ I = fixF e := by
  refine simple_of_dot (fixF_isVertexSubalgebra e) (dot_mem_fixF e) (fun a b h => ?_) hIU hI
  obtain ⟨ha, hb⟩ := fixed_re_im.1 h
  have := fixed_re_im.2 ⟨ha, (fixedBy (grpF e)).neg_mem hb⟩
  rwa [_root_.map_neg, smul_neg, ← sub_eq_add_neg] at this

end TripleCoincidence
