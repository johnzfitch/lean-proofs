/-
"The Shadow Line", Definitions 1.2 and 2.1: the solvable group `AN` of `SU(1,n)`, `n = m + 2`, and
the Heisenberg group on a horosphere.

The element with the parameters `(τ, β, b)` acts on `ℂ^{1,n}` by the linear map `an τ β b` of
`ShadowLine/Equidistant.lean`. `AN m` is the group of these parameters, and `an_mul` shows that the
product of the group is the composition of the maps. `AN` acts simply transitively on `ℂHⁿ`
(`an_simply_transitive`). The elements with `τ = 0` form the Heisenberg group `heis m`; its centre
is the line `β = 0`, and the commutator of `(β, b)` and `(β', b')` is `2 Im⟨β, β'⟩` on this line. It
acts simply transitively on every horosphere centred at `p_∞` (`heis_simply_transitive`).
The elements with `Re β₀ = 0` form the subgroup whose orbits are the hypersurfaces `M_r`
(`Mr_orbit`). Both subgroups are closed (`isClosed_subgroups`).
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Commutator.Basic
import ShadowLine.Equidistant

namespace ShadowLine

open Complex ComplexConjugate
open scoped commutatorElement

variable {m : ℕ}

/-! ### The group `AN` -/

/-- The elements of `an` are linear maps. -/
theorem an_linear (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ) (c c' : ℂ) (z w : Fin (m + 2 + 1) → ℂ) :
    an τ β b (c • z + c' • w) = c • an τ β b z + c' • an τ β b w := by
  obtain ⟨U, Z, W, rfl⟩ := siegel_surj z
  obtain ⟨U', Z', W', rfl⟩ := siegel_surj w
  have hadd : ∀ (U U' W W' : ℂ) (Z Z' : Fin (m + 1) → ℂ),
      siegel U Z W + siegel U' Z' W' = siegel (U + U') (Z + Z') (W + W') := fun U U' W W' Z Z' => by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · simp only [siegel, Pi.add_apply, Fin.cons_zero]; ring
    · simp only [siegel, Pi.add_apply, Fin.cons_zero, Fin.cons_succ]; ring
    · simp only [siegel, Pi.add_apply, Fin.cons_succ]
  rw [siegel_smul, siegel_smul, hadd, an_siegel, an_siegel, an_siegel, siegel_smul, siegel_smul,
    hadd, hip_add_right, hip_smul_right, hip_smul_right]
  congr 1
  · ring
  · rw [smul_add, smul_add, smul_smul, smul_smul]; module
  · ring

lemma nsq_add (a b : Fin (m + 1) → ℂ) : nsq (a + b) = nsq a + nsq b + 2 * (hip b a).re := by
  have h1 : (nsq (a + b) : ℂ) = nsq a + nsq b + (2 * (hip b a).re : ℝ) := by
    rw [← add_conj, hip_conj, ← hip_self (a + b), hip_add_left, hip_add_right, hip_add_right,
      hip_self, hip_self]
    ring
  exact_mod_cast h1

lemma nsq_ofReal_smul (r : ℝ) (a : Fin (m + 1) → ℂ) : nsq ((r : ℂ) • a) = r ^ 2 * nsq a := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, mul_pow, Finset.mul_sum,
    Real.norm_eq_abs, sq_abs]

lemma an_smul (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ) (c : ℂ) (z : Fin (m + 2 + 1) → ℂ) :
    an τ β b (c • z) = c • an τ β b z := by
  simpa using an_linear τ β b c 0 z 0

/-- The group `AN` of `SU(1,n)`, `n = m + 2`: the dilation by `e^τ` and the Heisenberg translation
by `(β, b)`. -/
@[ext] structure AN (m : ℕ) where
  /-- the logarithm of the dilation -/
  τ : ℝ
  /-- the part of the translation in `ℂ^{n-1}` -/
  β : Fin (m + 1) → ℂ
  /-- the part of the translation in the centre -/
  b : ℝ

namespace AN

lemma hip_zero_left (a : Fin (m + 1) → ℂ) : hip 0 a = 0 := by simp [hip]
lemma hip_zero_right (a : Fin (m + 1) → ℂ) : hip a 0 = 0 := by simp [hip]

noncomputable instance : Mul (AN m) :=
  ⟨fun g h => ⟨g.τ + h.τ, (Real.exp g.τ : ℂ) • h.β + g.β,
    Real.exp g.τ ^ 2 * h.b + g.b + (hip g.β ((Real.exp g.τ : ℂ) • h.β)).im⟩⟩

instance : One (AN m) := ⟨⟨0, 0, 0⟩⟩

noncomputable instance : Inv (AN m) :=
  ⟨fun g => ⟨-g.τ, (-Real.exp (-g.τ) : ℂ) • g.β, -(Real.exp (-g.τ) ^ 2 * g.b)⟩⟩

lemma mul_def (g h : AN m) : g * h = ⟨g.τ + h.τ, (Real.exp g.τ : ℂ) • h.β + g.β,
    Real.exp g.τ ^ 2 * h.b + g.b + (hip g.β ((Real.exp g.τ : ℂ) • h.β)).im⟩ := rfl
lemma one_def : (1 : AN m) = ⟨0, 0, 0⟩ := rfl
lemma inv_def (g : AN m) :
    g⁻¹ = ⟨-g.τ, (-Real.exp (-g.τ) : ℂ) • g.β, -(Real.exp (-g.τ) ^ 2 * g.b)⟩ := rfl

lemma hip_self_im (a : Fin (m + 1) → ℂ) : (hip a a).im = 0 := by rw [hip_self, ofReal_im]

noncomputable instance : Group (AN m) := Group.ofLeftAxioms
  (fun g h k => by
    simp only [mul_def, hip_add_left, hip_add_right, hip_smul_left, hip_smul_right, conj_ofReal,
      add_im, im_ofReal_mul]
    refine AN.ext (add_assoc _ _ _) ?_ ?_
    · change _ • _ + (_ • _ + _) = _ • (_ • _ + _) + _
      rw [Real.exp_add]; push_cast; module
    · change Real.exp (g.τ + h.τ) ^ 2 * k.b + _ + _ = _
      rw [Real.exp_add]
      push_cast
      simp only [mul_assoc]
      ring)
  (fun g => by
    simp only [mul_def, one_def, hip_zero_left, Real.exp_zero, ofReal_one, one_smul, zero_add,
      add_zero, one_pow, one_mul, zero_im])
  (fun g => by
    simp only [mul_def, inv_def, one_def, hip_smul_left, hip_smul_right]
    refine AN.ext (neg_add_cancel _) ?_ ?_
    · change (Real.exp (-g.τ) : ℂ) • g.β + (-Real.exp (-g.τ) : ℂ) • g.β = 0
      module
    · change Real.exp (-g.τ) ^ 2 * g.b + -(Real.exp (-g.τ) ^ 2 * g.b) + _ = 0
      rw [hip_self, ← ofReal_neg, conj_ofReal, ← ofReal_mul, ← ofReal_mul, ofReal_im]
      ring)

end AN

/-- The action of an element of `AN` on `ℂ^{1,n}`. -/
noncomputable def AN.act (g : AN m) (z : Fin (m + 2 + 1) → ℂ) : Fin (m + 2 + 1) → ℂ :=
  an g.τ g.β g.b z

/-- The product in `AN m` is the composition of the maps, on all vectors. -/
theorem an_mul (g h : AN m) (z : Fin (m + 2 + 1) → ℂ) : (g * h).act z = g.act (h.act z) := by
  obtain ⟨U, Z, W, rfl⟩ := siegel_surj z
  obtain ⟨τ, β, b⟩ := g
  obtain ⟨τ', β', b'⟩ := h
  have hC : (Real.exp (-τ) : ℂ) * Real.exp τ = 1 := by exact_mod_cast exp_neg_mul τ
  have hn : nsq ((Real.exp τ : ℂ) • β' + β) = Real.exp τ ^ 2 * nsq β' + nsq β +
      2 * (hip β ((Real.exp τ : ℂ) • β')).re := by rw [nsq_add, nsq_ofReal_smul]
  have hh := re_add_im (hip β ((Real.exp τ : ℂ) • β'))
  have hE : Real.exp (-(τ + τ')) = Real.exp (-τ) * Real.exp (-τ') := by
    rw [neg_add, Real.exp_add]
  rw [hip_smul_right] at hh hn
  simp only [AN.act, AN.mul_def, an_siegel, hE, hn, hip_add_left, hip_add_right, hip_smul_left,
    hip_smul_right, conj_ofReal, Real.exp_add]
  congr 1
  · push_cast at hh hC ⊢
    linear_combination exp (-τ) * exp (-τ') * W * hh +
      exp (-τ') * W * (exp τ * nsq β' / 2 + exp τ * b' * I + hip β β') * hC
  · rw [smul_add, smul_smul, show ((Real.exp (-τ) * Real.exp (-τ') : ℝ) : ℂ) * W * Real.exp τ =
      Real.exp (-τ') * W by push_cast at hC ⊢; linear_combination exp (-τ') * W * hC]
    push_cast; module
  · push_cast; ring

/-! ### Simple transitivity -/

/-- `AN` acts by isometries. -/
theorem AN.act_form (g : AN m) (z w : Fin (m + 2 + 1) → ℂ) :
    form (g.act z) (g.act w) = form z w := an_form g.τ g.β g.b z w

lemma form_unit_smul {n : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (z w : Fin (n + 1) → ℂ) :
    form (c • z) (c • w) = form z w := by
  rw [form_smul_left, form_smul_right, ← mul_assoc, conj_mul', hc]; simp

lemma AN.act_smul (g : AN m) (c : ℂ) (z : Fin (m + 2 + 1) → ℂ) : g.act (c • z) = c • g.act z :=
  an_smul g.τ g.β g.b c z

lemma AN.act_one (z : Fin (m + 2 + 1) → ℂ) : (1 : AN m).act z = z := by
  obtain ⟨U, Z, W, rfl⟩ := siegel_surj z
  simp [AN.act, AN.one_def, an_siegel, AN.hip_zero_left, nsq]

/-- The point with the coordinates `(τ, β, b)` is the image of the base point. -/
lemma AN.act_base (g : AN m) : g.act (lift 0 0 0) = lift g.τ g.β g.b := by
  rw [AN.act, an_lift, smul_zero, AN.hip_zero_right, zero_add, zero_add, mul_zero, zero_add,
    zero_im, add_zero]

/-- **Definition 1.2**: `AN` acts simply transitively on `ℂHⁿ`. For two points there is one and only
one element that maps the first to the second. -/
theorem an_simply_transitive {z w : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1)
    (hw : form w w = -1) : ∃! g : AN m, ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act z := by
  obtain ⟨a, t, ζ, v, ha, rfl⟩ := exists_coords hz
  obtain ⟨a', t', ζ', v', ha', rfl⟩ := exists_coords hw
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
  have e1 : ∀ (g : AN m), g.act (a • lift t ζ v) = a • (g * ⟨t, ζ, v⟩ : AN m).act (lift 0 0 0) :=
    fun g => by rw [AN.act_smul, an_mul, AN.act_base ⟨t, ζ, v⟩]
  refine ⟨⟨t', ζ', v'⟩ * (⟨t, ζ, v⟩ : AN m)⁻¹, ⟨a' * a⁻¹, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_inv, ha, ha', inv_one, one_mul]
  · rw [e1, inv_mul_cancel_right, AN.act_base, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
  · rintro g ⟨c, hc, h⟩
    rw [e1, AN.act_base, smul_smul] at h
    obtain ⟨h1, h2, h3⟩ := coords_unique ha' (by rw [norm_mul, hc, ha, one_mul]) h
    rw [eq_mul_inv_iff_mul_eq]
    exact AN.ext h1.symm h2.symm h3.symm

/-! ### The Heisenberg group -/

/-- **Definition 2.1**: the Heisenberg group `H_{n-1}`, the subgroup `τ = 0` of `AN`. -/
def heis (m : ℕ) : Subgroup (AN m) where
  carrier := {g | g.τ = 0}
  one_mem' := rfl
  mul_mem' hg hh := (congrArg₂ (· + ·) hg hh).trans (add_zero 0)
  inv_mem' hg := (congrArg Neg.neg hg).trans neg_zero

lemma mem_heis {g : AN m} : g ∈ heis m ↔ g.τ = 0 := Iff.rfl

/-- The law of the Heisenberg group on `ℂ^{n-1} × ℝ`:
`(β, b)(β', b') = (β + β', b + b' + Im⟨β, β'⟩)`. -/
theorem heis_mul (β β' : Fin (m + 1) → ℂ) (b b' : ℝ) :
    (⟨0, β, b⟩ * ⟨0, β', b'⟩ : AN m) = ⟨0, β + β', b + b' + (hip β β').im⟩ := by
  rw [AN.mul_def]
  simp only [Real.exp_zero, ofReal_one, one_smul, one_pow, one_mul, zero_add]
  rw [add_comm β', add_comm b']

/-- The commutator of `(β, b)` and `(β', b')` is `2 Im⟨β, β'⟩` in the centre. -/
theorem heis_commutator (β β' : Fin (m + 1) → ℂ) (b b' : ℝ) :
    ⁅(⟨0, β, b⟩ : AN m), (⟨0, β', b'⟩ : AN m)⁆ = (⟨0, 0, 2 * (hip β β').im⟩ : AN m) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  simp only [heis_mul]
  have h : (hip β' β).im = -(hip β β').im := by rw [← hip_conj, conj_im]
  refine AN.ext rfl ?_ ?_
  · change β + β' = 0 + β' + β; abel
  · change b + b' + _ = 2 * _ + b' + _ + b + (hip (0 + β') β).im
    rw [AN.hip_zero_left, zero_add, h, zero_im]; ring

/-- The centre of the Heisenberg group is the line `β = 0`. So the group is not commutative. -/
theorem heis_center {g : AN m} (hg : g ∈ heis m) :
    (∀ h ∈ heis m, g * h = h * g) ↔ g.β = 0 := by
  obtain ⟨τ, β, b⟩ := g
  obtain rfl : τ = 0 := hg
  have key : ∀ (β' : Fin (m + 1) → ℂ) (b' : ℝ),
      (⟨0, β, b⟩ * ⟨0, β', b'⟩ : AN m) = ⟨0, β', b'⟩ * ⟨0, β, b⟩ ↔ (hip β β').im = 0 :=
    fun β' b' => by
      have h : (hip β' β).im = -(hip β β').im := by rw [← hip_conj, conj_im]
      rw [heis_mul, heis_mul, AN.mk.injEq, h]
      constructor
      · rintro ⟨-, -, h1⟩; linarith
      · intro h1; exact ⟨rfl, add_comm _ _, by rw [h1]; ring⟩
  constructor
  · intro h
    have h1 := (key (I • β) 0).1 (h _ rfl)
    rw [hip_smul_right, hip_self, I_mul_im, ofReal_re] at h1
    change β = 0
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖β j‖).1 h1
    exact funext fun j => by simpa using h2 j (Finset.mem_univ j)
  · rintro (rfl : β = 0) ⟨τ', β', b'⟩ (rfl : τ' = 0)
    exact (key β' b').2 (by rw [AN.hip_zero_left, zero_im])

/-- **Definition 2.1**, **Lemma 3.1 (3)**: a horosphere carries the structure of the Heisenberg
group. The horosphere through `z` centred at `p_∞` is the orbit of `z` under the group, and the
group acts simply transitively on it. -/
theorem heis_simply_transitive {h : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : z ∈ horosphere pInf h) :
    (∀ g ∈ heis m, ∀ c : ℂ, ‖c‖ = 1 → c • g.act z ∈ horosphere pInf h) ∧
      ∀ w ∈ horosphere pInf h, ∃! g : AN m, g ∈ heis m ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act z := by
  have hs : ∀ (c : ℂ) (w : Fin (m + 2 + 1) → ℂ), ‖c‖ = 1 →
      (c • w ∈ horosphere pInf h ↔ w ∈ horosphere pInf h) := fun c w hc => by
    simp only [horosphere, Set.mem_ofPred_eq, form_unit_smul hc]
    rw [form_smul_right, norm_mul, hc, one_mul]
  obtain ⟨a, t, ζ, v, ha, rfl⟩ := exists_coords hz.1
  have ht := (mem_horosphere_iff t ζ v h).1 ((hs a _ ha).1 hz)
  refine ⟨fun g hg c hc => ?_, fun w hw => ?_⟩
  · rw [hs c _ hc, AN.act_smul, hs a _ ha, AN.act, an_lift, mem_horosphere_iff, mem_heis.1 hg,
      add_zero, ht]
  · obtain ⟨g, ⟨c, hc, h1⟩, h2⟩ := an_simply_transitive hz.1 hw.1
    refine ⟨g, ⟨?_, c, hc, h1⟩, fun g' hg' => h2 g' hg'.2⟩
    rw [h1, hs c _ hc, AN.act_smul, hs a _ ha, AN.act, an_lift, mem_horosphere_iff] at hw
    rw [mem_heis]; linarith

/-! ### The subgroup of `M_r` -/

/-- **Definition 1.2**: the subgroup `Re β₀ = 0` of `AN`, of codimension one. -/
def codimOne (m : ℕ) : Subgroup (AN m) where
  carrier := {g | (g.β 0).re = 0}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by
    change ((Real.exp g.τ : ℂ) * h.β 0 + g.β 0).re = 0
    rw [add_re, re_ofReal_mul, show (h.β 0).re = 0 from hh, show (g.β 0).re = 0 from hg]; ring
  inv_mem' {g} hg := by
    change ((-Real.exp (-g.τ) : ℂ) * g.β 0).re = 0
    rw [← ofReal_neg, re_ofReal_mul, show (g.β 0).re = 0 from hg, mul_zero]

lemma mem_codimOne {g : AN m} : g ∈ codimOne m ↔ (g.β 0).re = 0 := Iff.rfl

/-- The topology of `AN` is the one of the parameters. -/
noncomputable instance : TopologicalSpace (AN m) :=
  .induced (fun g => (g.τ, g.β, g.b)) inferInstance

/-- The two subgroups are closed. -/
theorem isClosed_subgroups :
    IsClosed (heis m : Set (AN m)) ∧ IsClosed (codimOne m : Set (AN m)) := by
  have h : Continuous fun g : AN m => (g.τ, g.β, g.b) := continuous_induced_dom
  have h1 : Continuous fun g : AN m => g.β := continuous_fst.comp (continuous_snd.comp h)
  exact ⟨isClosed_eq (continuous_fst.comp h) continuous_const,
    isClosed_eq (continuous_re.comp ((continuous_apply 0).comp h1)) continuous_const⟩

/-- **Definition 1.2**: `M_r` is the orbit of each of its points under the closed subgroup
`codimOne m`. -/
theorem Mr_orbit {r : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : z ∈ Mr m r) (w : Fin (m + 2 + 1) → ℂ) :
    w ∈ Mr m r ↔ ∃ g ∈ codimOne m, ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act z := by
  obtain ⟨a, t, ζ, v, ha, rfl, h0⟩ := hz
  constructor
  · intro hw
    obtain ⟨a', t', ζ', v', ha', rfl, h1⟩ := hw
    obtain ⟨g, ⟨c, hc, h2⟩, -⟩ := an_simply_transitive (z := a • lift t ζ v)
      (w := a' • lift t' ζ' v') (by rw [form_unit_smul ha, lift_point])
      (by rw [form_unit_smul ha', lift_point])
    refine ⟨g, ?_, c, hc, h2⟩
    rw [AN.act_smul, smul_smul, AN.act, an_lift] at h2
    obtain ⟨h3, h4, -⟩ := coords_unique ha' (by rw [norm_mul, hc, ha, one_mul]) h2
    rw [h3, h4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_re, re_ofReal_mul, h0,
      Real.exp_add] at h1
    rw [mem_codimOne]
    linear_combination h1
  · rintro ⟨g, hg, c, hc, rfl⟩
    refine ⟨c * a, _, _, _, by rw [norm_mul, hc, ha, one_mul],
      by rw [AN.act_smul, smul_smul, AN.act, an_lift], ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_re, re_ofReal_mul, h0, mem_codimOne.1 hg,
      Real.exp_add]
    ring

end ShadowLine
