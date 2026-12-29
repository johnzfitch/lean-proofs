/-
"The Weight-Four Datum", Section 2.3: preparations for the commutant (4). This file describes `𝔣₄`
relative to the idempotent `E₀ = diag(1, 0, 0)`.

`W9` is the nine-dimensional space of the traceless elements of the `2 × 2` block of the places 1
and 2. The `D_{a,b}` with `a, b` in `W9` kill `E₀` and act on `W9` as infinitesimal rotations
(`dd_W9`); with the `D_{E₀, x}`, `x` in the other two places, they span `𝔣₄` (`ext_block`). A
bilinear form on `𝔣₄` that is invariant under the derivations killing `E₀` is a multiple of the root
form on the first block (`so9_form`): apply `D_{a,e}` with a unit vector `e` that is orthogonal to
all vectors in question. An octonion that associates with all others is real (`oct_nucleus`).
-/
import WeightFourDatum.Vanishing
import WeightFourDatum.UnitOctonions

namespace WeightFourDatum

noncomputable section

open Albert

attribute [local instance 100] LieRing.ofAssociativeRing

section

open Quaternion

open Oct in
/-- An octonion `κ` with `(w u) κ = w (u κ)` for all `w, u` is real. -/
lemma oct_nucleus {κ : Oct} (h : ∀ w u : Oct, (w * u) * κ = w * (u * κ)) :
    κ = κ.1.re • (1 : Oct) := by
  have h1 := congrArg Prod.snd (h (Oct.mk ⟨0, 1, 0, 0⟩ 0) (Oct.mk ⟨0, 0, 1, 0⟩ 0))
  have h2 := congrArg Prod.snd (h (Oct.mk 0 1) (Oct.mk ⟨0, 1, 0, 0⟩ 0))
  have h3 := congrArg Prod.snd (h (Oct.mk 0 1) (Oct.mk ⟨0, 0, 1, 0⟩ 0))
  simp only [mul_fst, mul_snd, mk_fst, mk_snd] at h1 h2 h3
  have a0 := congrArg (fun x : ℍ[ℝ] => x.re) h1
  have a1 := congrArg (fun x : ℍ[ℝ] => x.imI) h1
  have a2 := congrArg (fun x : ℍ[ℝ] => x.imJ) h1
  have a3 := congrArg (fun x : ℍ[ℝ] => x.imK) h1
  have b2 := congrArg (fun x : ℍ[ℝ] => x.imJ) h2
  have b3 := congrArg (fun x : ℍ[ℝ] => x.imK) h2
  have c3 := congrArg (fun x : ℍ[ℝ] => x.imK) h3
  simp at a0 a1 a2 a3 b2 b3 c3
  refine Oct.ext ?_ ?_ <;> ext <;> simp [smul_fst, smul_snd, one_fst, one_snd] <;> linarith

/-- If `B(conj(w u)) = conj(w A(u))` for all `w, u`, then `A = B` is a real multiple of the
identity. -/
lemma oct_scalar {A B : Oct →ₗ[ℝ] Oct} (h : ∀ w u, B (star (w * u)) = star (w * A u)) :
    ∃ k : ℝ, (∀ u, A u = k • u) ∧ ∀ u, B u = k • u := by
  have h1 : ∀ u, B (star u) = star (A u) := fun u => by simpa using h 1 u
  have h2 : ∀ w u, A (w * u) = w * A u := fun w u => by
    rw [← star_star (A (w * u)), ← h1, h, star_star]
  have h3 : ∀ w, A w = w * A 1 := fun w => by simpa using h2 w 1
  have h4 := oct_nucleus (κ := A 1) fun w u => by rw [← h3, h2, h3 u]
  have h5 : ∀ u, A u = (A 1).1.re • u := fun u => by
    rw [h3, h4]
    simp [Oct.smul_fst, Oct.one_fst]
  exact ⟨_, h5, fun u => by rw [← star_star u, h1, h5, StarModule.star_smul, star_trivial]⟩

end

/-! ### The nine-dimensional space -/

/-- The traceless elements of the `2 × 2` block of the places 1 and 2: a space of dimension 9. -/
def W9 : Submodule ℝ Albert where
  carrier := {x | x.d 0 = 0 ∧ x.d 2 = -x.d 1 ∧ x.o 1 = 0 ∧ x.o 2 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨h1, h2, h3, h4⟩ := hx
    obtain ⟨k1, k2, k3, k4⟩ := hy
    simp only [Set.mem_ofPred_eq, add_d, add_o, h1, h2, h3, h4, k1, k2, k3, k4, add_zero, true_and,
      and_true]
    ring
  zero_mem' := by simp
  smul_mem' r x hx := by
    obtain ⟨h1, h2, h3, h4⟩ := hx
    simp only [Set.mem_ofPred_eq, smul_d, smul_o, h1, h2, h3, h4, smul_zero, mul_zero, true_and,
      and_true]
    ring

lemma mem_W9 {x : Albert} : x ∈ W9 ↔ x.d 0 = 0 ∧ x.d 2 = -x.d 1 ∧ x.o 1 = 0 ∧ x.o 2 = 0 := Iff.rfl

lemma off_mem_W9 (w : Oct) : off 0 w ∈ W9 := by simp [mem_W9]

/-- `δ = diag(0, 1, -1)`. -/
def del9 : Albert := diag ![0, 1, -1]

lemma del9_mem : del9 ∈ W9 := by simp [mem_W9, del9]

/-- `a ∘ b = ½ T(a, b) (E₁ + E₂)` on the space `W9`. -/
lemma W9_mul {a b : Albert} (ha : a ∈ W9) (hb : b ∈ W9) :
    a * b = (2⁻¹ * inner ℝ a b : ℝ) • (E 1 + E 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨k1, k2, k3, k4⟩ := hb
  ext1 k <;> fin_cases k <;>
    simp [mul_d, mul_o, inner_def, Fin.sum_univ_three, h1, h2, h3, h4, k1, k2, k3, k4]
  all_goals ring

lemma E12_mul {a : Albert} (ha : a ∈ W9) : (E 1 + E 2) * a = a := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  ext1 k <;> fin_cases k <;> simp [mul_d, mul_o, h1, h2, h3, h4]
  module

lemma E0_mul_W9 {a : Albert} (ha : a ∈ W9) : E 0 * a = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  ext1 k <;> fin_cases k <;> simp [mul_d, mul_o, h1, h2, h3, h4]

/-- `D_{a,b} c = ½ (T(b, c) a - T(a, c) b)` on the space `W9`. -/
lemma dd_W9 {a b c : Albert} (ha : a ∈ W9) (hb : b ∈ W9) (hc : c ∈ W9) :
    ev (dd a b) c = (2⁻¹ : ℝ) • ((inner ℝ b c : ℝ) • a - (inner ℝ a c : ℝ) • b) := by
  rw [ev_dd_apply, W9_mul hb hc, W9_mul ha hc, mul_smul_comm, mul_smul_comm, mul_comm a,
    mul_comm b, E12_mul ha, E12_mul hb]
  module

/-- `D_{a,b}` kills `E₀` for `a, b` in `W9`. -/
lemma dd_W9_E0 {a b : Albert} (ha : a ∈ W9) (hb : b ∈ W9) : ev (dd a b) (E 0) = 0 := by
  rw [ev_dd_apply, mul_comm b (E 0), mul_comm a (E 0), E0_mul_W9 ha, E0_mul_W9 hb, mul_zero,
    mul_zero, sub_zero]

lemma inner_dd_W9 {a b c d : Albert} (hb : b ∈ W9) (hc : c ∈ W9) (hd : d ∈ W9) :
    (inner ℝ (dd a b) (dd c d) : ℝ) =
      4⁻¹ * (inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c) := by
  rw [inner_dd, dd_W9 hc hd hb, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_smul_right, real_inner_comm b, real_inner_comm b]
  ring

/-- For four elements of `W9` there is a unit vector in `W9` that is orthogonal to them. -/
lemma exists_unit (f : Fin 4 → Albert) :
    ∃ e ∈ W9, (inner ℝ e e : ℝ) = 1 ∧ ∀ i, (inner ℝ (f i) e : ℝ) = 0 := by
  let φ : Oct →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.pi fun i => innerₗ Albert (f i) ∘ₗ off 0
  obtain ⟨w, hw, h0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by rw [Oct.finrank_eq]; simp))
  have hn : ‖off 0 w‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    exact h0 (by simpa using congrArg (fun x => Albert.o x 0) h)
  refine ⟨‖off 0 w‖⁻¹ • off 0 w, W9.smul_mem _ (off_mem_W9 w), ?_, fun i => ?_⟩
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    field_simp
  · have h1 : (inner ℝ (f i) (off 0 w) : ℝ) = 0 := congrFun hw i
    rw [inner_smul_right, h1, mul_zero]

/-! ### Invariant forms on `𝔰𝔬(9)` -/

section so9

variable {S : f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ}
  (hS : ∀ Z X Y : f4, ev Z (E 0) = 0 → S ⁅Z, X⁆ Y + S X ⁅Z, Y⁆ = 0)

include hS

lemma so9_one {a b c d e : Albert} (ha : a ∈ W9) (hb : b ∈ W9) (hc : c ∈ W9) (hd : d ∈ W9)
    (he : e ∈ W9) (h1 : (inner ℝ e e : ℝ) = 1) (hae : (inner ℝ a e : ℝ) = 0)
    (hbe : (inner ℝ b e : ℝ) = 0) (hce : (inner ℝ c e : ℝ) = 0) (hde : (inner ℝ d e : ℝ) = 0) :
    S (dd a b) (dd c d) =
      inner ℝ a c * S (dd e b) (dd e d) - inner ℝ a d * S (dd e b) (dd e c) := by
  have h := hS (dd a e) (dd e b) (dd c d) (dd_W9_E0 ha he)
  rw [lie_dd, lie_dd, dd_W9 ha he he, dd_W9 ha he hb, dd_W9 ha he hc, dd_W9 ha he hd, h1, hae,
    real_inner_comm b e, hbe, real_inner_comm c e, hce, real_inner_comm d e, hde] at h
  simp only [map_add, map_smul, LinearMap.smul_apply, dd_self, zero_smul, one_smul, sub_zero,
    zero_sub, smul_eq_mul, map_neg, LinearMap.neg_apply, smul_zero, neg_zero, add_zero] at h
  rw [dd_swap e c, map_neg] at h
  linarith

lemma so9_two {b d e e' : Albert} (hb : b ∈ W9) (hd : d ∈ W9) (he : e ∈ W9) (he' : e' ∈ W9)
    (h1 : (inner ℝ e' e' : ℝ) = 1) (hbe : (inner ℝ b e : ℝ) = 0) (hee : (inner ℝ e e' : ℝ) = 0)
    (hbe' : (inner ℝ b e' : ℝ) = 0) (hde' : (inner ℝ d e' : ℝ) = 0) :
    S (dd e b) (dd e d) = inner ℝ b d * S (dd e e') (dd e e') := by
  have h := hS (dd b e') (dd e e') (dd e d) (dd_W9_E0 hb he')
  rw [lie_dd, lie_dd, dd_W9 hb he' he, dd_W9 hb he' he', dd_W9 hb he' hd, h1, hbe,
    real_inner_comm e e', hee, hbe', real_inner_comm d e', hde'] at h
  simp only [map_smul, LinearMap.smul_apply, zero_smul, one_smul, sub_zero, zero_sub, smul_eq_mul,
    map_neg, map_zero, smul_zero, LinearMap.zero_apply, zero_add] at h
  linarith

/-- A bilinear form on `𝔣₄` that is invariant under the derivations that kill `E₀` is a multiple of
the root form on the `D_{a,b}` with `a, b` in `W9`. -/
lemma so9_form : ∃ k : ℝ, ∀ a ∈ W9, ∀ b ∈ W9, ∀ c ∈ W9, ∀ d ∈ W9,
    S (dd a b) (dd c d) = k * inner ℝ (dd a b) (dd c d) := by
  have hsw : ∀ a b, S (dd a b) (dd a b) = S (dd b a) (dd b a) := fun a b => by
    rw [dd_swap b a]; simp
  -- the value on a pair does not depend on the second vector
  have h1 : ∀ e ∈ W9, ∀ b ∈ W9, ∀ b' ∈ W9, (inner ℝ b b : ℝ) = 1 → (inner ℝ b' b' : ℝ) = 1 →
      (inner ℝ b e : ℝ) = 0 → (inner ℝ b' e : ℝ) = 0 →
      S (dd e b) (dd e b) = S (dd e b') (dd e b') := fun e he b hb b' hb' n n' o o' => by
    obtain ⟨f, hf, nf, hf0⟩ := exists_unit ![e, b, b', 0]
    have e0 : (inner ℝ e f : ℝ) = 0 := hf0 0
    have e1 : (inner ℝ b f : ℝ) = 0 := hf0 1
    have e2 : (inner ℝ b' f : ℝ) = 0 := hf0 2
    rw [so9_two hS hb hb he hf nf o e0 e1 e1, so9_two hS hb' hb' he hf nf o' e0 e2 e2, n, n']
  obtain ⟨u, hu, nu, -⟩ := exists_unit 0
  obtain ⟨v, hv, nv, hv0⟩ := exists_unit ![u, 0, 0, 0]
  have uv : (inner ℝ u v : ℝ) = 0 := hv0 0
  have h2 : ∀ e ∈ W9, ∀ b ∈ W9, (inner ℝ e e : ℝ) = 1 → (inner ℝ b b : ℝ) = 1 →
      (inner ℝ b e : ℝ) = 0 → S (dd e b) (dd e b) = S (dd u v) (dd u v) :=
    fun e he b hb n n' o => by
      obtain ⟨f, hf, nf, hf0⟩ := exists_unit ![e, u, 0, 0]
      have e0 : (inner ℝ e f : ℝ) = 0 := hf0 0
      have e1 : (inner ℝ u f : ℝ) = 0 := hf0 1
      rw [h1 e he b hb f hf n' nf o (by rwa [real_inner_comm]), hsw e f,
        h1 f hf e he u hu n nu e0 e1, hsw f u, h1 u hu f hf v hv nf nv (by rwa [real_inner_comm])
          (by rwa [real_inner_comm])]
  refine ⟨4 * S (dd u v) (dd u v), fun a ha b hb c hc d hd => ?_⟩
  obtain ⟨e, he, ne, he0⟩ := exists_unit ![a, b, c, d]
  have e0 : (inner ℝ a e : ℝ) = 0 := he0 0
  have e1 : (inner ℝ b e : ℝ) = 0 := he0 1
  have e2 : (inner ℝ c e : ℝ) = 0 := he0 2
  have e3 : (inner ℝ d e : ℝ) = 0 := he0 3
  have h3 : ∀ x ∈ W9, (inner ℝ x e : ℝ) = 0 →
      S (dd e b) (dd e x) = inner ℝ b x * S (dd u v) (dd u v) := fun x hx ox => by
    obtain ⟨f, hf, nf, hf0⟩ := exists_unit ![e, b, x, 0]
    have g0 : (inner ℝ e f : ℝ) = 0 := hf0 0
    have g1 : (inner ℝ b f : ℝ) = 0 := hf0 1
    have g2 : (inner ℝ x f : ℝ) = 0 := hf0 2
    rw [so9_two hS hb hx he hf nf e1 g0 g1 g2, h2 e he f hf ne nf (by rwa [real_inner_comm])]
  rw [so9_one hS ha hb hc hd he ne e0 e1 e2 e3, h3 d hd e3, h3 c hc e2, inner_dd_W9 hb hc hd]
  ring

end so9

/-! ### The other block -/

/-- The off-diagonal entry in place `i`. -/
def entry (i : Fin 3) : Albert →ₗ[ℝ] Oct where
  toFun x := x.o i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma entry_apply (i : Fin 3) (x : Albert) : entry i x = x.o i := rfl

lemma del9_mul_off (u : Oct) :
    del9 * off 1 u = -((2⁻¹ : ℝ) • off 1 u) ∧ del9 * off 2 u = (2⁻¹ : ℝ) • off 2 u := by
  constructor
  · rw [del9, diag_mul_off]; simp
  · rw [del9, diag_mul_off]; simp

lemma off_zero_mul (w u : Oct) : off 0 w * off 1 u = (2⁻¹ : ℝ) • off 2 (star (w * u)) ∧
    off 0 w * off 2 u = (2⁻¹ : ℝ) • off 1 (star (u * w)) :=
  ⟨off_mul_off_succ 0 w u, by rw [mul_comm]; exact off_mul_off_succ 2 u w⟩

lemma dd_E0_off (i : Fin 3) (hi : i ≠ 0) (u : Oct) :
    ev (dd (E 0) (off i u)) (E 0) = -((4⁻¹ : ℝ) • off i u) := by
  have h : E 0 * off i u = (2⁻¹ : ℝ) • off i u := by rw [E_mul_off, ite_eq_right hi.symm]
  rw [ev_dd_apply, mul_comm (off i u) (E 0), h, mul_smul_comm, h, E_mul_E, ite_eq_left rfl,
    mul_comm (off i u), h]
  module

/-- `D_{δ, w}` maps the entry in place 1 to the entry in place 2, and back. -/
lemma dd_del9_off (w u : Oct) :
    ev (dd del9 (off 0 w)) (off 1 u) = (2⁻¹ : ℝ) • off 2 (star (w * u)) ∧
      ev (dd del9 (off 0 w)) (off 2 u) = -((2⁻¹ : ℝ) • off 1 (star (u * w))) := by
  constructor
  · rw [ev_dd_apply, (off_zero_mul w u).1, mul_smul_comm, (del9_mul_off _).2, (del9_mul_off _).1,
      mul_neg, mul_smul_comm, (off_zero_mul w u).1]
    module
  · rw [ev_dd_apply, (off_zero_mul w u).2, mul_smul_comm, (del9_mul_off _).2, (del9_mul_off _).1,
      mul_smul_comm, (off_zero_mul w u).2]
    module

/-- A derivation that is orthogonal to all `D_{a,b}` with `a, b` in `W9` and to all `D_{E₀, x}` with
`x` in the places 1 and 2 is zero. -/
lemma eq_zero_of_block {X : f4} (h1 : ∀ a ∈ W9, ∀ b ∈ W9, (inner ℝ (dd a b) X : ℝ) = 0)
    (h2 : ∀ u, (inner ℝ (dd (E 0) (off 1 u)) X : ℝ) = 0)
    (h3 : ∀ u, (inner ℝ (dd (E 0) (off 2 u)) X : ℝ) = 0) : X = 0 := by
  have o_eq : ∀ {y : Oct}, (∀ u, (inner ℝ u y : ℝ) = 0) → y = 0 := fun h =>
    inner_self_eq_zero.1 (h _)
  -- `X E₀ = 0`
  have hE : ev X (E 0) = 0 := by
    set y := ev X (E 0) with hy
    have e1 : y = (2 : ℝ) • (E 0 * y) := by
      have h := ev_mul X (E 0) (E 0)
      rw [E_mul_E, ite_eq_left rfl, ← hy, mul_comm y] at h
      rw [two_smul]; exact h
    have e2 : ∀ i u, (inner ℝ (dd (E 0) (off i u)) X : ℝ) = 0 → (inner ℝ u (y.o i) : ℝ) = 0 :=
      fun i u h => by
        have h4 : (inner ℝ (off i u) y : ℝ) = 0 := by
          rw [hy, inner_ev, dd_swap, inner_neg_left, h]; ring
        rw [inner_off_left] at h4
        linarith
    have o1 : y.o 1 = 0 := o_eq fun u => e2 1 u (h2 u)
    have o2 : y.o 2 = 0 := o_eq fun u => e2 2 u (h3 u)
    have d0 := congrArg (fun x => Albert.d x 0) e1
    have d1 := congrArg (fun x => Albert.d x 1) e1
    have d2 := congrArg (fun x => Albert.d x 2) e1
    have o0 := congrArg (fun x => Albert.o x 0) e1
    simp [mul_d, mul_o] at d0 d1 d2 o0
    have d0' : y.d 0 = 0 := by linarith
    ext1 i <;> fin_cases i <;> simp [d0', d1, d2, o0, o1, o2]
  have hE' : ∀ a, ev X (E 0 * a) = E 0 * ev X a := fun a => by
    rw [ev_mul, hE, zero_mul, zero_add]
  -- `X = 0` on `W9`
  have hW : ∀ a ∈ W9, ev X a = 0 := fun a ha => by
    have e1 := hE' a
    rw [E0_mul_W9 ha, map_zero] at e1
    have e2 := tr_ev X a
    have hm : ev X a ∈ W9 := by
      have d0 := congrArg (fun x => Albert.d x 0) e1
      have o1 := congrArg (fun x => Albert.o x 1) e1
      have o2 := congrArg (fun x => Albert.o x 2) e1
      rw [tr_apply, Fin.sum_univ_three] at e2
      simp [mul_d, mul_o] at d0 o1 o2
      exact ⟨d0.symm, by linarith, (smul_eq_zero.1 o1.symm).resolve_left (by norm_num),
        (smul_eq_zero.1 o2.symm).resolve_left (by norm_num)⟩
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    rw [inner_ev, h1 _ hm _ ha, mul_zero]
  have hW' : ∀ a ∈ W9, ∀ x, ev X (a * x) = a * ev X x := fun a ha x => by
    rw [ev_mul, hW a ha, zero_mul, zero_add]
  -- `X` on the places 1 and 2
  have h4 : ∀ i u, i ≠ 0 → ev X (off i u) = off 1 ((ev X (off i u)).o 1) +
      off 2 ((ev X (off i u)).o 2) := fun i u hi => by
    have e1 := hE' (off i u)
    rw [E_mul_off, ite_eq_right hi.symm, map_smul] at e1
    set y := ev X (off i u)
    have d0 := congrArg (fun x => Albert.d x 0) e1
    have d1 := congrArg (fun x => Albert.d x 1) e1
    have d2 := congrArg (fun x => Albert.d x 2) e1
    have o0 := congrArg (fun x => Albert.o x 0) e1
    simp [mul_d, mul_o] at d0 d1 d2 o0
    have d0' : y.d 0 = 0 := by linarith
    ext1 i <;> fin_cases i <;> simp [d0', d1, d2, o0]
  have h5 : ∀ u, ev X (off 1 u) = off 1 ((ev X (off 1 u)).o 1) := fun u => by
    have e1 := hW' _ del9_mem (off 1 u)
    rw [(del9_mul_off u).1, map_neg, map_smul] at e1
    have e2 : -((2⁻¹ : ℝ) • (ev X (off 1 u)).o 2) = (2⁻¹ : ℝ) • (ev X (off 1 u)).o 2 := by
      simpa [mul_o, del9] using congrArg (fun x => Albert.o x 2) e1
    have e3 : (ev X (off 1 u)).o 2 = 0 := by
      linear_combination (norm := module) (-1 : ℝ) • e2
    conv_lhs => rw [h4 1 u (by decide), e3, map_zero, add_zero]
  have h6 : ∀ u, ev X (off 2 u) = off 2 ((ev X (off 2 u)).o 2) := fun u => by
    have e1 := hW' _ del9_mem (off 2 u)
    rw [(del9_mul_off u).2, map_smul] at e1
    have e2 : (2⁻¹ : ℝ) • (ev X (off 2 u)).o 1 = -((2⁻¹ : ℝ) • (ev X (off 2 u)).o 1) := by
      simpa [mul_o, del9] using congrArg (fun x => Albert.o x 1) e1
    have e3 : (ev X (off 2 u)).o 1 = 0 := by
      linear_combination (norm := module) e2
    conv_lhs => rw [h4 2 u (by decide), e3, map_zero, zero_add]
  obtain ⟨k, hA, hB⟩ := oct_scalar (A := entry 1 ∘ₗ ev X ∘ₗ off 1) (B := entry 2 ∘ₗ ev X ∘ₗ off 2)
    fun w u => by
      have e1 := hW' _ (off_mem_W9 w) (off 1 u)
      rw [(off_zero_mul w u).1, map_smul, h5, (off_zero_mul w _).1] at e1
      have e2 := congrArg (fun x => (2 : ℝ) • Albert.o x 2) e1
      simpa [smul_smul] using e2
  have hk : k = 0 := by
    have e1 := ev_skew_self X (off 1 1)
    have e2 : (ev X (off 1 1)).o 1 = k • 1 := hA 1
    rw [h5, e2, inner_off_off, ite_eq_left rfl, inner_smul_right, Oct.inner_one_one] at e1
    linarith
  refine ev_injective (LinearMap.ext fun x => ?_)
  have e1 : ev X (E 1 + E 2) = 0 := by
    have h := ev_one X
    rwa [← sum_E, Fin.sum_univ_three, add_assoc, map_add, hE, zero_add] at h
  have e2 : ev X (E 1 - E 2) = 0 := by
    have h := hW _ del9_mem
    rwa [show del9 = E 1 - E 2 by ext1 i <;> fin_cases i <;> simp [del9]] at h
  have e3 : ev X (E 1) = 0 := by
    have h : E 1 = (2⁻¹ : ℝ) • ((E 1 + E 2) + (E 1 - E 2)) := by module
    rw [h, map_smul, map_add, e1, e2]; simp
  have e4 : ev X (E 2) = 0 := by rwa [map_sub, e3, zero_sub, neg_eq_zero] at e2
  have e5 : (ev X (off 1 (x.o 1))).o 1 = k • x.o 1 := hA _
  have e6 : (ev X (off 2 (x.o 2))).o 2 = k • x.o 2 := hB _
  rw [eq_sum x, map_add, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [map_add, map_smul, hE, e3, e4, hW _ (off_mem_W9 _)]
  rw [h5, h6, e5, e6, hk]
  simp

/-- A linear map on `𝔣₄` is determined by its values on the `D_{a,b}` with `a, b` in `W9` and on the
`D_{E₀, x}` with `x` in the places 1 and 2. -/
lemma ext_block {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : f4 →ₗ[ℝ] M}
    (h1 : ∀ a ∈ W9, ∀ b ∈ W9, f (dd a b) = g (dd a b))
    (h2 : ∀ u, f (dd (E 0) (off 1 u)) = g (dd (E 0) (off 1 u)))
    (h3 : ∀ u, f (dd (E 0) (off 2 u)) = g (dd (E 0) (off 2 u))) : f = g := by
  have h : LinearMap.eqLocus f g = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro X hX
    have h4 : ∀ Y, f Y = g Y → (inner ℝ Y X : ℝ) = 0 := fun Y hY =>
      (Submodule.mem_orthogonal _ _).1 hX Y hY
    exact eq_zero_of_block (fun a ha b hb => h4 _ (h1 a ha b hb)) (fun u => h4 _ (h2 u))
      fun u => h4 _ (h3 u)
  exact LinearMap.eqLocus_eq_top.1 h

end

end WeightFourDatum
