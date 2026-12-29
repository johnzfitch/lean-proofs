/-
"Albert 27", Section 8 and Appendix B: primary states of weight three, and invariant states.

With the notation of `WeightThree.lean`: we compute `L_n^η (state t β μ)` for `n ≥ 1` and find that
`state t β μ` is primary if and only if

* `β(x,y) + β(y,x) = 2η t(e,x,y)`,
* `μ(x) = η β(x,e)`,
* `½ Σ_i t(e_i,e_i,x) + μ(x) = 3η β(e,x)`.

Every state of weight three is `state t β μ` for the tensors read off from it. An isometry `g` of
`(W, q)` acts on the Fock space by the substitution `a_n(x) ↦ a_n(gx)`, and a state of weight three
is fixed by `g` if and only if its three tensors are.
-/
import Albert27.WeightThree

namespace Albert27

open Module (Basis)
open MvPolynomial

noncomputable section

variable {k W ι : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W] [Fintype ι]
  {b : Basis ι k W}

omit [CharZero k] in
lemma linSt_nonneg {n : ℤ} (hn : 0 ≤ n) (μ : W →ₗ[k] k) : linSt b n μ = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [mode_vac b hn, smul_zero]

omit [CharZero k] in
lemma linSt_sub (m : ℤ) (μ ν : W →ₗ[k] k) : linSt b m (μ - ν) = linSt b m μ - linSt b m ν := by
  simp only [linSt, LinearMap.sub_apply, sub_smul, Finset.sum_sub_distrib]

omit [CharZero k] in
lemma quadSt_sub (m : ℤ) (β γ : W →ₗ[k] W →ₗ[k] k) :
    quadSt b m (β - γ) = quadSt b m β - quadSt b m γ := by
  simp only [quadSt, LinearMap.sub_apply, sub_smul, Finset.sum_sub_distrib]

variable [DecidableEq ι] {q : LinearMap.BilinForm k W}
  (hb : ∀ i j, q (b i) (b j) = if i = j then 1 else 0)

include hb

omit [CharZero k] in
lemma quadSt_pos {n : ℤ} (hn : 0 < n) (β : W →ₗ[k] W →ₗ[k] k) :
    quadSt b n β = if n = 1 then (∑ i, β (b i) (b i)) • (1 : Fock ι k) else 0 := by
  simp only [quadSt, mode_mode_vac hb hn, hb]
  split_ifs
  · simp only [ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_smul]
  · simp only [zero_smul, smul_zero, Finset.sum_const_zero]

/-! ### The primary condition -/

section Primary

variable {t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (h1 : ∀ x y z, t x y z = t y x z)
  (h2 : ∀ x y z, t x y z = t x z y) (β : W →ₗ[k] W →ₗ[k] k) (μ : W →ₗ[k] k) (e : W) (η : k)

include h1 h2

lemma virB_one : virB b e η 1 (state b t β μ) =
    quadSt b (-1) (β - η • t e) + linSt b (-2) (μ - η • β.flip e) := by
  rw [virB_apply, state]
  simp only [map_add, map_smul]
  rw [vir_cubSt hb h1 h2 le_rfl, vir_quadSt hb le_rfl, vir_linSt hb (by norm_num),
    mode_cubSt hb h1 h2 one_pos, mode_quadSt hb one_pos, mode_linSt hb one_pos,
    ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left rfl,
    ite_eq_right (by norm_num), quadSt_sub, linSt_sub, quadSt_smul, linSt_smul,
    show (-2 : ℤ) + 1 = -1 by norm_num, show (-3 : ℤ) + 1 = -2 by norm_num]
  push_cast
  module

lemma virB_two : virB b e η 2 (state b t β μ) =
    linSt b (-1) ((2 : k)⁻¹ • contr b t + μ - (3 * η) • β e) := by
  have h0 : quadSt b 0 β = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [mode_zero, smul_zero]
  rw [virB_apply, state]
  simp only [map_add, map_smul]
  rw [vir_cubSt hb h1 h2 one_le_two, vir_quadSt hb one_le_two, vir_linSt hb (by norm_num),
    mode_cubSt hb h1 h2 two_pos, mode_quadSt hb two_pos, mode_linSt hb two_pos,
    ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), linSt_sub, linSt_add, linSt_smul,
    linSt_smul, show (-2 : ℤ) + 2 = 0 by norm_num, show (-3 : ℤ) + 2 = -1 by norm_num, h0]
  push_cast
  module

lemma virB_three : virB b e η 3 (state b t β μ) =
    ((∑ i, β (b i) (b i)) - 4 * η * μ e) • (1 : Fock ι k) := by
  rw [virB_apply, state]
  simp only [map_add, map_smul]
  rw [vir_cubSt hb h1 h2 (by norm_num), vir_quadSt hb (by norm_num), vir_linSt hb (by norm_num),
    mode_cubSt hb h1 h2 three_pos, mode_quadSt hb three_pos, mode_linSt hb three_pos,
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left (by norm_num), show (-2 : ℤ) + 3 = 1 by norm_num,
    show (-3 : ℤ) + 3 = 0 by norm_num, linSt_nonneg le_rfl, quadSt_pos hb one_pos,
    ite_eq_left rfl]
  push_cast
  module

lemma virB_big {n : ℤ} (hn : 4 ≤ n) : virB b e η n (state b t β μ) = 0 := by
  have hn' : 0 < n := by omega
  rw [virB_apply, state]
  simp only [map_add, map_smul]
  rw [vir_cubSt hb h1 h2 (by omega), vir_quadSt hb (by omega), vir_linSt hb (by omega),
    mode_cubSt hb h1 h2 hn', mode_quadSt hb hn', mode_linSt hb hn',
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), linSt_nonneg (by omega),
    quadSt_pos hb (by omega), ite_eq_right (by omega)]
  simp only [smul_zero, add_zero, sub_zero]

omit h1 h2 [CharZero k] in
/-- `Σ γ_{ij} a^i_{-1}a^j_{-1}|0⟩ = 0` for an alternating `γ`. -/
lemma quadSt_alt [CharZero k] {γ : W →ₗ[k] W →ₗ[k] k} (h : ∀ x y, γ x y + γ y x = 0) :
    quadSt b (-1) γ = 0 := by
  have e1 : quadSt b (-1) γ = -quadSt b (-1) γ := by
    conv_lhs => rw [quadSt, Finset.sum_comm]
    rw [quadSt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mode_comm hb, ite_eq_right (by norm_num), zero_smul, add_zero,
      eq_neg_of_add_eq_zero_left (h (b j) (b i)), neg_smul]
  have e2 : (2 : k) • quadSt b (-1) γ = 0 := by
    rw [two_smul]; nth_rewrite 1 [e1]; exact neg_add_cancel _
  exact (smul_eq_zero.1 e2).resolve_left two_ne_zero

omit h1 h2 in
lemma linSt_eq_zero_iff {ν : W →ₗ[k] k} : linSt b (-1) ν = 0 ↔ ν = 0 := by
  constructor
  · intro h
    ext x
    have h3 := congrArg (mode b 1 x) h
    rw [mode_linSt hb one_pos, ite_eq_left (by norm_num), map_zero, Int.cast_one, one_mul] at h3
    exact (smul_eq_zero.1 h3).resolve_right one_ne_zero
  · rintro rfl
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.zero_apply, zero_smul]

omit h1 h2 in
lemma quad_lin_eq_zero_iff {γ : W →ₗ[k] W →ₗ[k] k} {ν : W →ₗ[k] k} :
    quadSt b (-1) γ + linSt b (-2) ν = 0 ↔ (∀ x y, γ x y + γ y x = 0) ∧ ν = 0 := by
  constructor
  · intro h
    have hν : ν = 0 := by
      ext x
      have h3 := congrArg (mode b 2 x) h
      rw [map_add, mode_quadSt hb two_pos, mode_linSt hb two_pos, ite_eq_right (by norm_num),
        ite_eq_right (by norm_num), ite_eq_left (by norm_num), map_zero, zero_add, zero_add] at h3
      have h4 := (smul_eq_zero.1 h3).resolve_right one_ne_zero
      exact (mul_eq_zero.1 h4).resolve_left (by norm_num)
    refine ⟨fun x y => ?_, hν⟩
    have h0 : linSt b (-2) ν = 0 := by
      rw [hν]; exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.zero_apply, zero_smul]
    rw [h0, add_zero] at h
    have h3 := congrArg (fun p => mode b 1 y (mode b 1 x p)) h
    simp only [map_zero] at h3
    rw [mode_quadSt hb one_pos, ite_eq_left (by norm_num), ite_eq_left rfl, map_add, map_smul,
      mode_linSt hb one_pos, mode_linSt hb one_pos, ite_eq_left (by norm_num),
      ite_eq_left (by norm_num), Int.cast_one, one_mul, one_mul, one_smul, ← add_smul] at h3
    exact (smul_eq_zero.1 h3).resolve_right one_ne_zero
  · rintro ⟨h, rfl⟩
    rw [quadSt_alt hb h, zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.zero_apply, zero_smul]

/-- The state with the tensors `t`, `β`, `μ` is annihilated by all `L_n^η`, `n ≥ 1`, if and only if
the tensors satisfy three linear equations. The conditions for `n ≥ 3` follow from those for
`n = 1, 2`. -/
theorem primary_iff : (∀ n : ℤ, 1 ≤ n → virB b e η n (state b t β μ) = 0) ↔
    (∀ x y, β x y + β y x = 2 * (η * t e x y)) ∧ (∀ x, μ x = η * β x e) ∧
      ∀ x, 2⁻¹ * contr b t x + μ x = 3 * η * β e x := by
  have k1 : virB b e η 1 (state b t β μ) = 0 ↔
      (∀ x y, β x y + β y x = 2 * (η * t e x y)) ∧ ∀ x, μ x = η * β x e := by
    rw [virB_one hb h1 h2, quad_lin_eq_zero_iff hb]
    refine and_congr (forall_congr' fun x => forall_congr' fun y => ?_) ⟨fun h x => ?_, fun h => ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [h2 e y x]
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    · have := LinearMap.congr_fun h x
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply,
        LinearMap.zero_apply] at this
      linear_combination this
    · ext x
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply,
        LinearMap.zero_apply]
      linear_combination h x
  have k2 : virB b e η 2 (state b t β μ) = 0 ↔
      ∀ x, 2⁻¹ * contr b t x + μ x = 3 * η * β e x := by
    rw [virB_two hb h1 h2, linSt_eq_zero_iff hb, LinearMap.ext_iff]
    refine forall_congr' fun x => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply]
    exact sub_eq_zero
  constructor
  · intro h
    obtain ⟨a1, a2⟩ := k1.1 (h 1 le_rfl)
    exact ⟨a1, a2, k2.1 (h 2 one_le_two)⟩
  · rintro ⟨a1, a2, a3⟩ n hn
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn'
    · exact k1.2 ⟨a1, a2⟩
    · exact k2.2 a3
    · rw [virB_three hb h1 h2]
      have e1 : ∑ i, β (b i) (b i) = η * contr b t e := by
        rw [contr, LinearMap.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h3 := a1 (b i) (b i)
        have h4 : t e (b i) (b i) = t (b i) (b i) e := by rw [h1, h2]
        rw [h4] at h3
        linear_combination (1 / 2 : k) * h3
      have h3 := a3 e
      have h4 := a2 e
      rw [e1, show η * contr b t e - 4 * η * μ e = 0 by
        linear_combination (2 * η) * h3 - (6 * η) * h4, zero_smul]
    · exact virB_big hb h1 h2 β μ e η hn'

end Primary

/-! ### The tensors of a state -/

section Tensors

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
/-- The coefficient of the vacuum. -/
def vacCoeff (ι k : Type*) [Field k] : Fock ι k →ₗ[k] k := lcoeff k 0

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
lemma vacCoeff_one : vacCoeff ι k 1 = 1 := by
  change AddMonoidAlgebra.coeff (1 : Fock ι k) 0 = 1
  exact AddMonoidAlgebra.coeff_one_zero

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
variable (b) in
/-- The linear form `x ↦ a_3(x)p`. -/
def tensL (p : Fock ι k) : W →ₗ[k] k := vacCoeff ι k ∘ₗ (mode b 3).flip p

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
variable (b) in
/-- The bilinear form `(x, y) ↦ a_2(x)a_1(y)p`. -/
def tensB (p : Fock ι k) : W →ₗ[k] W →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => vacCoeff ι k (mode b 2 x (mode b 1 y p)))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
variable (b) in
/-- The trilinear form `(x, y, z) ↦ a_1(x)a_1(y)a_1(z)p`. -/
def tensT (p : Fock ι k) : W →ₗ[k] W →ₗ[k] W →ₗ[k] k where
  toFun x := LinearMap.mk₂ k (fun y z => vacCoeff ι k (mode b 1 x (mode b 1 y (mode b 1 z p))))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
lemma tensL_apply (p : Fock ι k) (x : W) : tensL b p x = vacCoeff ι k (mode b 3 x p) := rfl

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
lemma tensB_apply (p : Fock ι k) (x y : W) :
    tensB b p x y = vacCoeff ι k (mode b 2 x (mode b 1 y p)) := rfl

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
lemma tensT_apply (p : Fock ι k) (x y z : W) :
    tensT b p x y z = vacCoeff ι k (mode b 1 x (mode b 1 y (mode b 1 z p))) := rfl

omit [CharZero k] [Fintype ι] in
lemma tensT_symm (p : Fock ι k) (x y z : W) :
    tensT b p x y z = tensT b p y x z ∧ tensT b p x y z = tensT b p x z y := by
  simp only [tensT_apply]
  constructor
  · rw [mode_comm hb 1 1 x y, ite_eq_right (by norm_num), zero_smul, add_zero]
  · rw [mode_comm hb 1 1 y z, ite_eq_right (by norm_num), zero_smul, add_zero]

lemma tens_state {t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k} (h1 : ∀ x y z, t x y z = t y x z)
    (h2 : ∀ x y z, t x y z = t x z y) (β : W →ₗ[k] W →ₗ[k] k) (μ : W →ₗ[k] k) :
    tensT b (state b t β μ) = t ∧ tensB b (state b t β μ) = β ∧ tensL b (state b t β μ) = μ := by
  have e1 : ∀ x, mode b 1 x (state b t β μ) =
      (2 : k)⁻¹ • quadSt b (-1) (t x) + (2 : k)⁻¹ • linSt b (-2) (β.flip x) := fun x => by
    rw [state]
    simp only [map_add, map_smul]
    rw [mode_cubSt hb h1 h2 one_pos, mode_quadSt hb one_pos, mode_linSt hb one_pos,
      ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num)]
    module
  refine ⟨?_, ?_, ?_⟩
  · ext x y z
    rw [tensT_apply, e1]
    simp only [map_add, map_smul]
    rw [mode_quadSt hb one_pos, mode_linSt hb one_pos, ite_eq_left (by norm_num), ite_eq_left rfl,
      ite_eq_right (by norm_num)]
    simp only [map_add, map_smul, map_zero]
    rw [mode_linSt hb one_pos, mode_linSt hb one_pos, ite_eq_left (by norm_num),
      ite_eq_left (by norm_num)]
    simp only [map_smul, vacCoeff_one, LinearMap.flip_apply, smul_eq_mul]
    rw [h2 z x y, h1 z y x, h2 y z x, h1 y x z]
    push_cast
    ring
  · ext x y
    rw [tensB_apply, e1]
    simp only [map_add, map_smul]
    rw [mode_quadSt hb two_pos, mode_linSt hb two_pos, ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp only [map_add, map_smul, map_zero, vacCoeff_one, LinearMap.flip_apply, smul_eq_mul]
    push_cast
    ring
  · ext x
    rw [tensL_apply, state]
    simp only [map_add, map_smul]
    rw [mode_cubSt hb h1 h2 three_pos, mode_quadSt hb three_pos, mode_linSt hb three_pos,
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left (by norm_num)]
    simp only [map_add, map_smul, map_zero, vacCoeff_one, smul_eq_mul]
    push_cast
    ring

lemma weight_mode {p : Fock ι k} {w : ℤ} (h : vir b 0 p = (w : k) • p) (m : ℤ) (x : W) :
    vir b 0 (mode b m x p) = ((w - m : ℤ) : k) • mode b m x p := by
  rw [vir_comm hb, h, map_smul, add_zero]
  push_cast; module

/-- `state t β μ` has weight three. -/
lemma vir_zero_state (t : W →ₗ[k] W →ₗ[k] W →ₗ[k] k) (β : W →ₗ[k] W →ₗ[k] k) (μ : W →ₗ[k] k) :
    vir b 0 (state b t β μ) = (3 : k) • state b t β μ := by
  have h0 : vir b 0 (1 : Fock ι k) = ((0 : ℤ) : k) • 1 := by
    rw [vir_vac (by norm_num), Int.cast_zero, zero_smul]
  have e1 : ∀ x y z, vir b 0 (mode b (-1) x (mode b (-1) y (mode b (-1) z (1 : Fock ι k)))) =
      (3 : k) • mode b (-1) x (mode b (-1) y (mode b (-1) z (1 : Fock ι k))) := fun x y z => by
    rw [weight_mode hb (weight_mode hb (weight_mode hb h0 _ _) _ _) _ _]
    norm_num
  have e2 : ∀ x y, vir b 0 (mode b (-2) x (mode b (-1) y (1 : Fock ι k))) =
      (3 : k) • mode b (-2) x (mode b (-1) y (1 : Fock ι k)) := fun x y => by
    rw [weight_mode hb (weight_mode hb h0 _ _) _ _]
    norm_num
  have e3 : ∀ x, vir b 0 (mode b (-3) x (1 : Fock ι k)) = (3 : k) • mode b (-3) x (1 : Fock ι k) :=
    fun x => by
      rw [weight_mode hb h0 _ _]
      norm_num
  have f1 : vir b 0 (cubSt b t) = (3 : k) • cubSt b t := by
    simp only [cubSt, map_sum, map_smul, e1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => smul_comm _ _ _
  have f2 : vir b 0 (quadSt b (-2) β) = (3 : k) • quadSt b (-2) β := by
    simp only [quadSt, map_sum, map_smul, e2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have f3 : vir b 0 (linSt b (-3) μ) = (3 : k) • linSt b (-3) μ := by
    simp only [linSt, map_sum, map_smul, e3, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [state, map_add, map_add, map_smul, map_smul, map_smul, f1, f2, f3, smul_add, smul_add,
    smul_comm (3 : k), smul_comm (3 : k) (2 : k)⁻¹, smul_comm (3 : k) (3 : k)⁻¹]

/-- A state of weight three whose three tensors vanish is 0. -/
lemma eq_zero_of_tens {p : Fock ι k} (h : vir b 0 p = (3 : k) • p) (hT : tensT b p = 0)
    (hB : tensB b p = 0) (hL : tensL b p = 0) : p = 0 := by
  have h3 : vir b 0 p = ((3 : ℤ) : k) • p := by rw [h]; norm_num
  have const : ∀ r : Fock ι k, vir b 0 r = ((0 : ℤ) : k) • r → vacCoeff ι k r = 0 → r = 0 :=
    fun r hr hv => by
      rw [Int.cast_zero, zero_smul] at hr
      rw [eq_const_of_weight_zero b hr, constantCoeff_eq]
      change C (vacCoeff ι k r) = 0
      rw [hv, C_0]
  have s1 : ∀ y z, mode b 1 y (mode b 1 z p) = 0 := fun y z => by
    have hw := weight_mode hb (weight_mode hb h3 1 z) 1 y
    refine eq_zero_of_modes b (m := 1) one_ne_zero (by rw [hw]; norm_num) fun n hn x => ?_
    have hw' := weight_mode hb hw n x
    rcases eq_or_lt_of_le (Int.add_one_le_iff.2 hn) with hn1 | hn1
    · obtain rfl : n = 1 := by omega
      exact const _ hw' (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hT x) y) z)
    · exact eq_zero_of_neg_weight b (by omega) hw'
  have s2 : ∀ z, mode b 1 z p = 0 := fun z => by
    have hw := weight_mode hb h3 1 z
    refine eq_zero_of_modes b (m := 2) two_ne_zero (by rw [hw]; norm_num) fun n hn x => ?_
    have hw' := weight_mode hb hw n x
    rcases (by omega : n = 1 ∨ n = 2 ∨ 2 < n) with rfl | rfl | hn1
    · exact s1 x z
    · exact const _ hw' (LinearMap.congr_fun (LinearMap.congr_fun hB x) z)
    · exact eq_zero_of_neg_weight b (by omega) hw'
  refine eq_zero_of_modes b (m := 3) three_ne_zero h3 fun n hn x => ?_
  have hw := weight_mode hb h3 n x
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 3 < n) with rfl | rfl | rfl | hn1
  · exact s2 x
  · refine eq_zero_of_modes b (m := 1) one_ne_zero (by rw [hw]; norm_num) fun m hm y => ?_
    rcases (by omega : m = 1 ∨ 1 < m) with rfl | hm1
    · rw [mode_comm hb, s2, map_zero, ite_eq_right (by norm_num), zero_smul, add_zero]
    · exact eq_zero_of_neg_weight b (by omega) (weight_mode hb hw m y)
  · exact const _ hw (LinearMap.congr_fun hL x)
  · exact eq_zero_of_neg_weight b (by omega) hw

/-- Every state of weight three is `state t β μ` for its three tensors. -/
theorem eq_state {p : Fock ι k} (h : vir b 0 p = (3 : k) • p) :
    p = state b (tensT b p) (tensB b p) (tensL b p) := by
  obtain ⟨e1, e2, e3⟩ := tens_state hb (fun x y z => (tensT_symm hb p x y z).1)
    (fun x y z => (tensT_symm hb p x y z).2) (tensB b p) (tensL b p)
  rw [← sub_eq_zero]
  refine eq_zero_of_tens hb (by rw [map_sub, vir_zero_state hb, h, smul_sub]) ?_ ?_ ?_
  · ext x y z
    rw [tensT_apply]
    simp only [map_sub]
    rw [← tensT_apply, ← tensT_apply, e1, sub_self, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · ext x y
    rw [tensB_apply]
    simp only [map_sub]
    rw [← tensB_apply, ← tensB_apply, e2, sub_self, LinearMap.zero_apply, LinearMap.zero_apply]
  · ext x
    rw [tensL_apply]
    simp only [map_sub]
    rw [← tensL_apply, ← tensL_apply, e3, sub_self, LinearMap.zero_apply]

end Tensors

/-! ### The action of isometries -/

section Isometries

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
variable (b) in
/-- The substitution `a_n(x) ↦ a_n(gx)` on the Fock space. -/
def fockMap (g : W →ₗ[k] W) : Fock ι k →ₐ[k] Fock ι k :=
  aeval fun v => mode b (-(v.2 : ℤ) - 1) (g (b v.1)) 1

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
/-- A negative mode is the multiplication by its value on the vacuum. -/
lemma mode_neg_mul (m : ℕ) (x : W) (p : Fock ι k) :
    mode b (-(m : ℤ) - 1) x p = mode b (-(m : ℤ) - 1) x 1 * p := by
  induction x using basis_induction b with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, add_mul]
  | hsmul a x hx => rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_mul_assoc]
  | hb i => rw [mode_neg_basis, mode_neg_basis, mul_one]

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
lemma fockMap_neg (g : W →ₗ[k] W) (m : ℕ) (x : W) :
    fockMap b g (mode b (-(m : ℤ) - 1) x 1) = mode b (-(m : ℤ) - 1) (g x) 1 := by
  induction x using basis_induction b with
  | h0 => simp
  | hadd x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, map_add, LinearMap.add_apply]
  | hsmul a x hx =>
    rw [map_smul, LinearMap.smul_apply, map_smul, hx, map_smul, map_smul, LinearMap.smul_apply]
  | hb i => rw [mode_neg_basis, mul_one, fockMap, aeval_X]

omit [CharZero k] [Fintype ι] in
/-- An isometry `g` of `(W, q)` acts on the Fock space with `g a_n(x) g⁻¹ = a_n(gx)`. -/
theorem fockMap_mode {g : W →ₗ[k] W} (hg : ∀ x y, q (g x) (g y) = q x y) (n : ℤ) (x : W)
    (p : Fock ι k) : fockMap b g (mode b n x p) = mode b n (g x) (fockMap b g p) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [mode_neg_mul, map_mul, fockMap_neg, mode_neg_mul m (g x) (fockMap b g p)]
  · rw [mode_zero, mode_zero, map_zero]
  · induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← mul_one (C a), ← smul_eq_C_mul]
      simp only [map_smul, map_one, mode_vac b hn.le, map_zero, smul_zero]
    | add p r hp hr => simp only [map_add, hp, hr]
    | mul_X p v hp =>
      have e1 : (X v : Fock ι k) = mode b (-(v.2 : ℤ) - 1) (b v.1) 1 := by
        rw [mode_neg_basis, mul_one]
      rw [mode_pos_mul b hn, map_add, map_mul, map_mul, map_mul, mode_pos_mul b hn, hp, e1,
        fockMap_neg, mode_comm hb n, mode_comm hb n, mode_vac b hn.le, mode_vac b hn.le, hg]
      simp only [map_zero, zero_add, map_smul, map_one]

/-- An isometry of `(W, q)` commutes with the Virasoro modes `L_n`, `n ≥ -1`. -/
theorem fockMap_vir {g : W →ₗ[k] W} (hg : ∀ x y, q (g x) (g y) = q x y) {n : ℤ} (hn : -1 ≤ n)
    (p : Fock ι k) : fockMap b g (vir b n p) = vir b n (fockMap b g p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul]
    simp only [map_smul, map_one, vir_vac hn, map_zero, smul_zero]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p v hp =>
    have e1 : p * X v = mode b (-(v.2 : ℤ) - 1) (b v.1) p := by rw [mode_neg_basis, mul_comm]
    rw [e1, vir_comm hb, map_sub, fockMap_mode hb hg, map_smul, fockMap_mode hb hg, hp,
      fockMap_mode hb hg, vir_comm hb]

omit hb [CharZero k] [Fintype ι] [DecidableEq ι] in
lemma vacCoeff_fockMap (g : W →ₗ[k] W) (p : Fock ι k) :
    vacCoeff ι k (fockMap b g p) = vacCoeff ι k p := by
  have h0 : ∀ (m : ℕ) (x : W), constantCoeff (mode b (-(m : ℤ) - 1) x (1 : Fock ι k)) = 0 :=
    fun m x => by
      induction x using basis_induction b with
      | h0 => simp
      | hadd x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_zero]
      | hsmul a x hx =>
        rw [map_smul, LinearMap.smul_apply, smul_eq_C_mul, map_mul, hx, mul_zero]
      | hb i => rw [mode_neg_basis, mul_one, constantCoeff_X]
  have h : (constantCoeff : Fock ι k →+* k).comp (fockMap b g : Fock ι k →+* Fock ι k) =
      constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · change constantCoeff (fockMap b g (C a)) = _
      rw [fockMap, aeval_C]; rfl
    · change constantCoeff (fockMap b g (X v)) = _
      rw [fockMap, aeval_X, h0, constantCoeff_X]
  exact RingHom.congr_fun h p

omit [CharZero k] [Fintype ι] in
/-- The tensors of `gp` are the transported tensors of `p`. -/
lemma tens_fockMap {g : W →ₗ[k] W} (hg : ∀ x y, q (g x) (g y) = q x y) (p : Fock ι k) :
    (∀ x y z, tensT b (fockMap b g p) (g x) (g y) (g z) = tensT b p x y z) ∧
    (∀ x y, tensB b (fockMap b g p) (g x) (g y) = tensB b p x y) ∧
    ∀ x, tensL b (fockMap b g p) (g x) = tensL b p x := by
  refine ⟨fun x y z => ?_, fun x y => ?_, fun x => ?_⟩
  · simp only [tensT_apply, ← fockMap_mode hb hg, vacCoeff_fockMap]
  · simp only [tensB_apply, ← fockMap_mode hb hg, vacCoeff_fockMap]
  · simp only [tensL_apply, ← fockMap_mode hb hg, vacCoeff_fockMap]

/-- A state of weight three is fixed by an invertible isometry `g` if and only if its tensors are
invariant under `g`. -/
theorem fockMap_eq_iff {g : W ≃ₗ[k] W} (hg : ∀ x y, q (g x) (g y) = q x y) {p : Fock ι k}
    (h : vir b 0 p = (3 : k) • p) : fockMap b g.toLinearMap p = p ↔
      (∀ x y z, tensT b p (g x) (g y) (g z) = tensT b p x y z) ∧
      (∀ x y, tensB b p (g x) (g y) = tensB b p x y) ∧ ∀ x, tensL b p (g x) = tensL b p x := by
  obtain ⟨h1, h2, h3⟩ := tens_fockMap hb (g := g.toLinearMap) hg p
  constructor
  · intro hp
    rw [hp] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨a1, a2, a3⟩
    have hw : vir b 0 (fockMap b g.toLinearMap p) = (3 : k) • fockMap b g.toLinearMap p := by
      rw [← fockMap_vir hb hg (by norm_num), h, map_smul]
    have e1 : tensT b (fockMap b g.toLinearMap p) = tensT b p := by
      ext x y z
      rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, ← g.apply_symm_apply z, a1]
      exact h1 _ _ _
    have e2 : tensB b (fockMap b g.toLinearMap p) = tensB b p := by
      ext x y
      rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, a2]
      exact h2 _ _
    have e3 : tensL b (fockMap b g.toLinearMap p) = tensL b p := by
      ext x
      rw [← g.apply_symm_apply x, a3]
      exact h3 _
    rw [eq_state hb hw, e1, e2, e3, ← eq_state hb h]

end Isometries

end

end Albert27
