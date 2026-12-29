/-
"Eiconal Algebras in Dimension Twenty-Six", Lemma 4.1 and Remark 4.1: for `dim V ≥ 2` the algebra
`J = ke ⊕ V` has generic degree exactly three, and `Tr`, `S`, `N` are its generic invariants.

The degree of an element is the dimension of the span of its powers, and the generic degree is the
largest degree of an element; over an infinite field this is the degree of the generic minimal
polynomial. The paper derives a contradiction from a generic minimal polynomial of degree two. Here
the assumption is only that `x⋆x` is a multiple of `x` for every `x`: then `x⋆x = τ(x) x` and
`B(x, y) = 6 τ(x) τ(y)`, and the form would have rank at most one.
-/
import EiconalAlgebra.CubicNorm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace EiconalAlgebra

open Module (finrank)

/-! ### Generic degree -/

/-- The powers `1, z, z z, z (z z), …` of an element of a unital nonassociative algebra. -/
def pw {A : Type*} [NonAssocRing A] (z : A) : ℕ → A
  | 0 => 1
  | n + 1 => z * pw z n

/-- The degree of an element: the dimension of the span of its powers. -/
noncomputable def elementDegree (k : Type*) {A : Type*} [Field k] [NonAssocRing A] [Module k A]
    (z : A) : ℕ := finrank k (Submodule.span k (Set.range (pw z)))

/-- The generic degree: the largest degree of an element. Over an infinite field it is the degree
of the generic minimal polynomial. -/
noncomputable def genericDegree (k A : Type*) [Field k] [NonAssocRing A] [Module k A] : ℕ :=
  sSup (Set.range (elementDegree k (A := A)))

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

/-! ### The rank argument -/

/-- `x⋆x` and `x` are proportional, written with the form `B`. -/
def Par (E : EiconalAlgebra k V) (x : V) : Prop :=
  ∀ u v, E.B (E.mul x x) u * E.B x v = E.B (E.mul x x) v * E.B x u

omit [CharZero k] in
lemma Par.exists (hB : E.B.Nondegenerate) {x : V} (hx : x ≠ 0) (h : Par E x) :
    ∃ t : k, E.mul x x = t • x := by
  have : ∃ v, E.B x v ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hx (hB.1 x h0)
  obtain ⟨v, hv⟩ := this
  refine ⟨E.B (E.mul x x) v / E.B x v, MetricAlgebra.eq_of_form hB fun u => ?_⟩
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hv]
  exact h u v

omit [CharZero k] in
lemma par_of_smul {x : V} {t : k} (h : E.mul x x = t • x) : Par E x := by
  intro u v; rw [h]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- If `x⋆x` were a multiple of `x` for every `x`, then `B` would have rank at most one. -/
lemma not_forall_par [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V) :
    ¬ ∀ x, Par E x := by
  intro h
  have h1 : ∀ x, ∃ t : k, E.mul x x = t • x ∧ E.B x x = 6 * t ^ 2 := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx], by simp [hx]⟩
    · obtain ⟨t, ht⟩ := (h x).exists hB hx
      refine ⟨t, ht, ?_⟩
      have h3 := E.eiconal x
      rw [ht, map_smul, ht, smul_smul] at h3
      have h4 := smul_left_injective k hx h3
      linear_combination -6 * h4
  choose τ hτ hs using h1
  -- additivity on independent pairs
  have hadd : ∀ x y, LinearIndependent k ![x, y] → E.B x y = 6 * τ x * τ y := by
    intro x y hxy
    have e1 := hτ (x + y)
    have e2 := hτ (x - y)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hτ x, hτ y,
      E.comm y x] at e1 e2
    rw [LinearIndependent.pair_iff] at hxy
    have e3 := hxy (2 * τ x - τ (x + y) - τ (x - y)) (2 * τ y - τ (x + y) + τ (x - y)) (by
      linear_combination (norm := module) e1 + e2)
    have e4 := hs (x + y)
    have e5 : τ (x + y) = τ x + τ y := by linear_combination (-(1 : k) / 2) * (e3.1 + e3.2)
    rw [e5] at e4
    simp only [map_add, LinearMap.add_apply, hs x, hs y, E.symm y x] at e4
    linear_combination e4 / 2
  have hform : ∀ x y, x ≠ 0 → E.B x y = 6 * τ x * τ y := by
    intro x y hx
    by_cases hxy : LinearIndependent k ![x, y]
    · exact hadd x y hxy
    · rw [LinearIndependent.pair_iff' hx] at hxy
      push Not at hxy
      obtain ⟨a, rfl⟩ := hxy
      have e : τ (a • x) • (a • x) = (a ^ 2 * τ x) • x := by
        rw [← hτ]; simp only [map_smul, LinearMap.smul_apply, hτ x]; module
      rw [map_smul, smul_eq_mul, hs]
      by_cases ha : a = 0
      · have : τ (0 : V) = 0 := by
          have := hs 0
          simpa using this
        simp [ha, this]
      · rw [smul_smul] at e
        have e' := smul_left_injective k hx e
        have : τ (a • x) = a * τ x := by
          refine mul_right_cancel₀ ha ?_
          linear_combination e'
        rw [this]; ring
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h2
  have hf' : LinearIndependent k ![f 0, f 1] := by
    convert hf using 1; ext i; fin_cases i <;> rfl
  have h0 : f 0 ≠ 0 := hf.ne_zero 0
  have h1 : f 1 ≠ 0 := hf.ne_zero 1
  by_cases hc : τ (f 0) = 0
  · exact h0 (hB.1 _ fun y => by rw [hform _ y h0, hc]; ring)
  · rw [LinearIndependent.pair_iff] at hf'
    have := hf' (τ (f 1)) (-τ (f 0)) (hB.1 _ fun y => by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hform _ y h0, hform _ y h1]
      ring)
    exact hc (neg_eq_zero.1 this.2)

/-- For `dim V ≥ 2` some `x` in `V` is linearly independent of `x⋆x`. -/
theorem exists_independent [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) : ∃ x : V, LinearIndependent k ![x, E.mul x x] := by
  by_contra h
  push Not at h
  refine not_forall_par hB h2 fun x => ?_
  by_cases hx : x = 0
  · subst hx; intro u v; simp
  · have := h x
    rw [LinearIndependent.pair_iff' hx] at this
    push Not at this
    obtain ⟨a, ha⟩ := this
    exact par_of_smul ha.symm

/-! ### Lemma 4.1 -/

/-- For `dim V ≥ 2` there is `z` in `J` with `1, z, z∘z` linearly independent. -/
theorem exists_independent_powers [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) : ∃ z : E.J, LinearIndependent k ![1, z, z * z] := by
  obtain ⟨x, hx⟩ := exists_independent hB h2
  refine ⟨J.ofV E x, ?_⟩
  rw [LinearIndependent.pair_iff] at hx
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h1 := congrArg J.im hg
  have h3 := congrArg J.re hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, J.add_im, J.smul_im,
    J.one_im, J.ofV_im, J.mul_im, J.ofV_re, zero_smul, zero_add, smul_zero, J.zero_im, J.add_re,
    J.smul_re, J.one_re, J.mul_re, J.zero_re, mul_zero, add_zero] at h1 h3
  obtain ⟨h4, h5⟩ := hx _ _ h1
  rw [h5] at h3
  intro i
  fin_cases i
  · simpa using h3
  · exact h4
  · exact h5

omit [CharZero k] in
lemma pw_mem_span [NeZero (6 : k)] (z : E.J) (n : ℕ) :
    pw z n ∈ Submodule.span k (Set.range ![1, z, z * z]) := by
  have m0 : (1 : E.J) ∈ Submodule.span k (Set.range ![1, z, z * z]) :=
    Submodule.subset_span ⟨0, rfl⟩
  have m1 : z ∈ Submodule.span k (Set.range ![1, z, z * z]) := Submodule.subset_span ⟨1, rfl⟩
  have m2 : z * z ∈ Submodule.span k (Set.range ![1, z, z * z]) :=
    Submodule.subset_span ⟨2, rfl⟩
  have m3 : z * (z * z) ∈ Submodule.span k (Set.range ![1, z, z * z]) := by
    have h : z * (z * z) = E.tr z • (z * z) - E.quadTrace z • z + E.norm z • 1 := by
      have := E.cayley_hamilton z
      linear_combination (norm := module) this
    rw [h]
    exact add_mem (sub_mem (Submodule.smul_mem _ _ m2) (Submodule.smul_mem _ _ m1))
      (Submodule.smul_mem _ _ m0)
  induction n with
  | zero => exact m0
  | succ n ih =>
    change z * pw z n ∈ _
    refine Submodule.span_induction (p := fun w _ => z * w ∈ _) ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa using m1
      · exact m2
      · exact m3
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro a b _ hb; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb

/-- Lemma 4.1 (Degree exactly three): for a nondegenerate eiconal algebra with `dim V ≥ 2` the
unitization `J` has generic degree `3`. -/
theorem genericDegree_eq_three [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) : genericDegree k E.J = 3 := by
  have hle : ∀ z : E.J, elementDegree k z ≤ 3 := by
    intro z
    have h1 : Submodule.span k (Set.range (pw z)) ≤
        Submodule.span k (Set.range ![1, z, z * z]) := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact pw_mem_span z n
    refine (Submodule.finrank_mono h1).trans ?_
    exact (finrank_range_le_card (R := k) ![1, z, z * z]).trans_eq (Fintype.card_fin 3)
  obtain ⟨z, hz⟩ := exists_independent_powers hB h2
  have hz3 : 3 ≤ elementDegree k z := by
    have h1 : Submodule.span k (Set.range ![1, z, z * z]) ≤
        Submodule.span k (Set.range (pw z)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, by simp [pw]⟩
      · exact Submodule.subset_span ⟨2, by simp [pw]⟩
    have h3 := Submodule.finrank_mono h1
    rwa [finrank_span_eq_card hz, Fintype.card_fin] at h3
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨z, rfl⟩; exact hle z
  · exact hz3.trans (le_csSup ⟨3, by rintro _ ⟨z, rfl⟩; exact hle z⟩ ⟨z, rfl⟩)

/-- If a linear form `d` has `d(z) z²` in the span of `1` and `z` for every `z`, then `d = 0`. -/
lemma linear_form_eq_zero [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) (d : E.J →ₗ[k] k) (h : ∀ z : E.J, ∃ a b : k,
      d z • (z * z) = a • z + b • 1) : d = 0 := by
  have hpar : ∀ z : E.J, d z ≠ 0 → Par E z.im := by
    intro z hz
    obtain ⟨a, b, hab⟩ := h z
    have h1 := congrArg J.im hab
    simp only [J.smul_im, J.mul_im, J.add_im, J.one_im, smul_zero, add_zero] at h1
    refine par_of_smul (t := a / d z - 2 * z.re) ?_
    refine smul_right_injective V hz ?_
    simp only [smul_smul, mul_sub, mul_div_cancel₀ _ hz]
    linear_combination (norm := module) h1
  by_contra hd
  refine not_forall_par hB h2 fun x => ?_
  by_cases h1 : d 1 = 0
  · -- `d` does not vanish on `V`
    have hu : ∃ u : V, d (J.ofV E u) ≠ 0 := by
      by_contra hu
      push Not at hu
      apply hd
      ext z
      rw [J.eq_add z, map_add, map_smul, h1, hu]; simp
    obtain ⟨u, hu⟩ := hu
    by_cases hx : d (J.ofV E x) = 0
    · have hP : ∀ t : k, t ≠ 0 → Par E (x + t • u) := fun t ht => by
        refine hpar (J.ofV E (x + t • u)) ?_
        rw [map_add, map_add, hx, map_smul, map_smul, zero_add]
        exact smul_ne_zero ht hu
      intro v w
      have p1 := hP 1 one_ne_zero v w
      have p2 := hP (-1) (by norm_num) v w
      have p3 := hP 2 two_ne_zero v w
      have p4 := hP (-2) (by norm_num) v w
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        at p1 p2 p3 p4
      linear_combination (1 / 6 : k) * (4 * (p1 + p2) - (p3 + p4))
    · exact hpar _ hx
  · have := hpar (((1 - d (J.ofV E x)) / d 1) • 1 + J.ofV E x) (by
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1]; norm_num)
    simpa using this

/-- Lemma 4.1, the consequence: `Tr`, `S` and `N` are the coefficients of the generic minimal
polynomial. If a linear form `t`, a quadratic form `s` and a cubic form `n(z,z,z)` satisfy
`z³ - t(z) z² + s(z) z - n(z) e = 0` for all `z`, then `t = Tr`, `s = S` and `n = N`. -/
theorem generic_invariants_unique [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) (t : E.J →ₗ[k] k) (s : QuadraticForm k E.J)
    (n : E.J →ₗ[k] E.J →ₗ[k] E.J →ₗ[k] k) (hn : ∀ x y z, n x y z = n y x z)
    (hn' : ∀ x y z, n x y z = n x z y)
    (h : ∀ z : E.J, z * (z * z) - t z • (z * z) + s z • z - n z z z • 1 = 0) :
    t = E.tr ∧ (∀ z, s z = E.quadTrace z) ∧ ∀ z, n z z z = E.norm z := by
  have h0 : E.tr - t = 0 := linear_form_eq_zero hB h2 _ fun z =>
    ⟨E.quadTrace z - s z, n z z z - E.norm z, by
      have h1 := E.cayley_hamilton z
      have h3 := h z
      rw [LinearMap.sub_apply]
      linear_combination (norm := module) h3 - h1⟩
  have ht : t = E.tr := (sub_eq_zero.1 h0).symm
  have key : ∀ z : E.J, z.im ≠ 0 → s z = E.quadTrace z ∧ n z z z = E.norm z := by
    intro z hz
    have h1 := E.cayley_hamilton z
    have h3 := h z
    rw [ht] at h3
    have h4 : (s z - E.quadTrace z) • z = (n z z z - E.norm z) • (1 : E.J) := by
      linear_combination (norm := module) h3 - h1
    have h5 := congrArg J.im h4
    simp only [J.smul_im, J.one_im, smul_zero] at h5
    have h6 := (smul_eq_zero.1 h5).resolve_right hz
    rw [h6, zero_smul] at h4
    have h7 := congrArg J.re h4
    simp only [J.smul_re, J.one_re, J.zero_re, mul_one] at h7
    exact ⟨sub_eq_zero.1 h6, (sub_eq_zero.1 h7.symm)⟩
  have hV : 0 < finrank k V := by omega
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 hV
  have hall : ∀ z : E.J, s z = E.quadTrace z ∧ n z z z = E.norm z := by
    intro z
    by_cases hz : z.im = 0
    · have hw : ∀ c : k, c ≠ 0 → (z + c • J.ofV E x).im ≠ 0 := fun c hc => by
        simpa [hz] using ⟨hc, hx⟩
      have k0 := key (J.ofV E x) hx
      have k1 := key _ (hw 1 one_ne_zero)
      have k2 := key _ (hw (-1) (by norm_num))
      have k3 := key _ (hw 2 two_ne_zero)
      have k4 := key _ (hw (-2) (by norm_num))
      constructor
      · have p1 := QuadraticMap.map_add s z ((1 : k) • J.ofV E x)
        have p2 := QuadraticMap.map_add s z ((-1 : k) • J.ofV E x)
        rw [QuadraticMap.polar_smul_right, QuadraticMap.map_smul, k1.1, k0.1] at p1
        rw [QuadraticMap.polar_smul_right, QuadraticMap.map_smul, k2.1, k0.1] at p2
        simp only [quadTrace, J.add_re, J.add_im, J.smul_re, J.smul_im, J.ofV_re, J.ofV_im, hz,
          zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_zero, add_zero] at p1 p2 ⊢
        simp only [map_zero, mul_zero, sub_zero]
        linear_combination (-(1 : k) / 2) * (p1 + p2)
      · have f : ∀ c : k, n (z + c • J.ofV E x) (z + c • J.ofV E x) (z + c • J.ofV E x) =
            n z z z + 3 * c * n z z (J.ofV E x) + 3 * c ^ 2 * n (J.ofV E x) (J.ofV E x) z +
              c ^ 3 * n (J.ofV E x) (J.ofV E x) (J.ofV E x) := by
          intro c
          have e1 : n z (J.ofV E x) z = n z z (J.ofV E x) := hn' _ _ _
          have e2 : n (J.ofV E x) z z = n z z (J.ofV E x) := by rw [hn, e1]
          have e3 : n (J.ofV E x) z (J.ofV E x) = n (J.ofV E x) (J.ofV E x) z := hn' _ _ _
          have e4 : n z (J.ofV E x) (J.ofV E x) = n (J.ofV E x) (J.ofV E x) z := by rw [hn, e3]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            e1, e2, e3, e4]
          ring
        have q1 := k1.2
        have q2 := k2.2
        have q3 := k3.2
        have q4 := k4.2
        rw [f] at q1 q2 q3 q4
        simp only [norm, MetricAlgebra.C_def, J.add_re, J.add_im, J.smul_re, J.smul_im,
          J.ofV_re, J.ofV_im, hz, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
          mul_zero, add_zero] at q1 q2 q3 q4 ⊢
        simp only [map_zero, mul_zero, sub_zero]
        linear_combination (1 / 6 : k) * (4 * (q1 + q2) - (q3 + q4))
    · exact key z hz
  exact ⟨ht, fun z => (hall z).1, fun z => (hall z).2⟩

/-! ### Remark 4.1: dimension one -/

/-- Remark 4.1: on a line `V = kv` with `B(v,v) = s` and `v⋆v = μ v`, (E) forces `μ² = s/6`. -/
theorem one_dim (E : EiconalAlgebra k V) {v : V} (hv : v ≠ 0) {μ : k} (h : E.mul v v = μ • v) :
    μ ^ 2 = E.B v v / 6 := by
  have h1 := E.eiconal v
  rw [h, map_smul, h, smul_smul] at h1
  have h2 := smul_left_injective k hv h1
  linear_combination h2

/-- The one-dimensional example of Remark 4.1: `V = k`, `B(x,y) = 6xy`, `x⋆y = xy`. -/
def line (k : Type*) [Field k] [CharZero k] : EiconalAlgebra k k where
  B := (6 : k) • LinearMap.mul k k
  mul := LinearMap.mul k k
  symm x y := by simp [mul_comm]
  comm x y := by simp [mul_comm]
  assoc_form x y z := by simp [mul_assoc]
  eiconal x := by simp; ring

/-- Remark 4.1: the norm of this example is `a³ - 3ab² + 2b³ = (a-b)² (a+2b)`. -/
theorem line_norm (a b : k) : (line k).norm ⟨a, b⟩ = a ^ 3 - 3 * a * b ^ 2 + 2 * b ^ 3 ∧
    (line k).norm ⟨a, b⟩ = (a - b) ^ 2 * (a + 2 * b) := by
  have h : (line k).norm ⟨a, b⟩ = a ^ 3 - 3 * a * b ^ 2 + 2 * b ^ 3 := by
    simp only [norm, MetricAlgebra.C_def, line, LinearMap.smul_apply, LinearMap.mul_apply',
      smul_eq_mul]
    ring
  exact ⟨h, by rw [h]; ring⟩

/-- Remark 4.1: the unitization of this example is `k × k`. -/
def lineEquiv (k : Type*) [Field k] [CharZero k] : (line k).J ≃ₗ[k] k × k where
  toFun z := (z.re + 2 * z.im, z.re - z.im)
  map_add' z w := by ext <;> simp <;> ring
  map_smul' a z := by ext <;> simp <;> ring
  invFun p := ⟨(p.1 + 2 * p.2) / 3, (p.1 - p.2) / 3⟩
  left_inv z := by ext <;> simp only <;> ring
  right_inv p := by ext <;> simp only <;> ring

theorem lineEquiv_mul (z w : (line k).J) :
    lineEquiv k (z * w) = lineEquiv k z * lineEquiv k w := by
  have h1 : (z * w).re = z.re * w.re + 3⁻¹ * (6 * (z.im * w.im)) := rfl
  have h2 : (z * w).im = z.re * w.im + w.re * z.im + z.im * w.im := rfl
  ext
  · change (z * w).re + 2 * (z * w).im = (z.re + 2 * z.im) * (w.re + 2 * w.im)
    rw [h1, h2]; ring
  · change (z * w).re - (z * w).im = (z.re - z.im) * (w.re - w.im)
    rw [h1, h2]; ring

end EiconalAlgebra
