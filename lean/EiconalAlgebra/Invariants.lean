/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 10.7 (i), irreducibility, and Proposition 9.1.
If `ρ = 0` and `n ≥ 3` then `Der(J)` acts irreducibly on `V`, also over an algebraic closure, and
the invariant bilinear forms and the invariant symmetric trilinear forms on `V` are the multiples
of `B` and of `c`. If `ρ ≠ 0` the invariant symmetric bilinear forms have dimension two.

The paper proves irreducibility by complete reducibility, and the invariant forms by the
restriction theorem for `F₄`. Here both come from the idempotent vectors `w` over an algebraically
closed field. For `a, b` in `V_{-1}(w)` the derivation `δ_{a,b}` kills `w`, is `½ a∧b` on
`V_{-1}(w)`, and its square is a nonzero scalar on `V_½(w)` when `a ⊥ b` are not isotropic. This
separates `w` from its orthogonal complement.
-/
import EiconalAlgebra.Peirce
import EiconalAlgebra.TraceVector
import EiconalAlgebra.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra
open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

/-! ### The derivations `δ_{a,b}` at an idempotent vector -/

section Idem

variable {w : V} (hw : IsIdem E w)

include hw

/-- `δ_{w,v} w = -(9/4) v` for `v` in `V_½(w)`. -/
lemma IsIdem.delta_half {v : V} (hv : v ∈ half E w) : E.delta w v w = -((9 / 4 : k) • v) := by
  rw [delta_apply, E.comm v w, mem_half.1 hv, map_smul, mem_half.1 hv, hw.2, E.comm v w,
    mem_half.1 hv, E.symm v w, hw.form_half hv, hw.form]
  module

variable {a b : V} (ha : a ∈ neg E w) (hb : b ∈ neg E w)

include ha hb

/-- `δ_{a,b}` kills `w` for `a, b` in `V_{-1}(w)`. -/
lemma IsIdem.delta_self : E.delta a b w = 0 := by
  rw [delta_apply, E.comm b w, E.comm a w, mem_neg.1 ha, mem_neg.1 hb, map_neg, map_neg,
    E.comm b a, E.symm b w, E.symm a w, hw.form_neg ha, hw.form_neg hb]
  module

/-- `δ_{a,b} = ½ a∧b` on `V_{-1}(w)` for `a, b` in `V_{-1}(w)`. -/
lemma IsIdem.delta_neg {m : V} (hm : m ∈ neg E w) :
    E.delta a b m = (2⁻¹ : k) • (E.B b m • a - E.B a m • b) := by
  rw [delta_apply, hw.neg_mul_neg hb hm, hw.neg_mul_neg ha hm, map_neg, map_neg, map_smul,
    map_smul, E.comm a w, E.comm b w, mem_neg.1 ha, mem_neg.1 hb]
  module

/-- `δ_{a,b} v = 2 a⋆(b⋆v) - ¼B(a,b) v` on `V_½(w)` for `a, b` in `V_{-1}(w)`. -/
lemma IsIdem.delta_on_half {v : V} (hv : v ∈ half E w) :
    E.delta a b v = (2 : k) • E.mul a (E.mul b v) - (4⁻¹ * E.B a b) • v := by
  have h := hw.neg_anticomm ha hb hv
  rw [delta_apply, E.symm b v, E.symm a v, form_half_neg hv ha, form_half_neg hv hb]
  linear_combination (norm := module) -h

/-- For orthogonal `a, b` in `V_{-1}(w)`, `δ_{a,b}² = -(1/16) B(a,a) B(b,b)` on `V_½(w)`. -/
lemma IsIdem.delta_sq_half (hab : E.B a b = 0) {v : V} (hv : v ∈ half E w) :
    E.delta a b (E.delta a b v) = -((16⁻¹ * (E.B a a * E.B b b)) • v) := by
  have h1 : E.delta a b v = (2 : k) • E.mul a (E.mul b v) := by
    rw [hw.delta_on_half ha hb hv, hab, mul_zero, zero_smul, sub_zero]
  have m1 : E.mul b v ∈ half E w := by rw [E.comm]; exact hw.half_mul_neg hv hb
  have m2 : E.mul a (E.mul b v) ∈ half E w := by rw [E.comm]; exact hw.half_mul_neg m1 ha
  have h2 : E.delta a b (E.mul a (E.mul b v)) =
      (2 : k) • E.mul a (E.mul b (E.mul a (E.mul b v))) := by
    rw [hw.delta_on_half ha hb m2, hab, mul_zero, zero_smul, sub_zero]
  have h3 := hw.neg_anticomm ha hb m1
  rw [hab, mul_zero, zero_smul, hw.neg_sq_mul hb hv, map_smul] at h3
  have h4 : E.mul b (E.mul a (E.mul b v)) = -((8⁻¹ * E.B b b) • E.mul a v) := by
    linear_combination (norm := module) h3
  rw [h1, map_smul, h2, h4, map_neg, map_smul, hw.neg_sq_mul ha hv]
  module

omit ha hb in
/-- Two orthogonal nonisotropic vectors in `V_{-1}(w)`, if its dimension is at least two. -/
lemma IsIdem.exists_pair [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (hd : 2 ≤ finrank k (neg E w)) :
    ∃ a ∈ neg E w, ∃ b ∈ neg E w, E.B a a ≠ 0 ∧ E.B b b ≠ 0 ∧ E.B a b = 0 := by
  have g : Good E (neg E w) := fun x hx h => hw.neg_nondeg hB hx h
  obtain ⟨a, ha, haa⟩ := g.exists_ne (by omega)
  have h := finrank_inf_ker (E := E) (neg E w) a
  obtain ⟨b, hb, hbb⟩ := (g.inf_ker ha haa).exists_ne (by omega)
  exact ⟨a, ha, b, hb.1, haa, hbb, hb.2⟩

omit ha hb in
/-- The vectors killed by all `δ_{a,b}`, for `a, b` in `V_{-1}(w)`, are the multiples of `w`. -/
lemma IsIdem.eq_smul_of_delta [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (hd : 2 ≤ finrank k (neg E w)) {u : V}
    (h : ∀ a ∈ neg E w, ∀ b ∈ neg E w, E.delta a b u = 0) : u = (E.B w u / 6) • w := by
  obtain ⟨v, hv, m, hm, hu⟩ := hw.decomp u
  obtain ⟨a, ha, b, hb, haa, hbb, hab⟩ := hw.exists_pair hB hd
  have e : ∀ {a b}, a ∈ neg E w → b ∈ neg E w → E.delta a b v + E.delta a b m = 0 := by
    intro a b ha hb
    have h1 := h a ha b hb
    rw [hu, map_add, map_add, map_smul, hw.delta_self ha hb, smul_zero, zero_add] at h1
    exact h1
  -- the component in `V_½(w)`
  have hvm : ∀ {a b}, a ∈ neg E w → b ∈ neg E w → E.delta a b v ∈ half E w := by
    intro a b ha hb
    rw [hw.delta_on_half ha hb hv]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hv)
    rw [E.comm]
    refine hw.half_mul_neg ?_ ha
    rw [E.comm]
    exact hw.half_mul_neg hv hb
  have hmm : ∀ {a b}, a ∈ neg E w → b ∈ neg E w → E.delta a b m ∈ neg E w := by
    intro a b ha hb
    rw [hw.delta_neg ha hb hm]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hb))
  have e1 : ∀ {a b}, a ∈ neg E w → b ∈ neg E w → E.delta a b v = 0 ∧ E.delta a b m = 0 := by
    intro a b ha hb
    have h1 := mem_half.1 (hvm ha hb)
    have h2 := mem_neg.1 (hmm ha hb)
    have h3 := e ha hb
    have h4 : E.delta a b v = -E.delta a b m := eq_neg_of_add_eq_zero_left h3
    rw [h4, map_neg, h2] at h1
    have h5 : (3 / 2 : k) • E.delta a b m = 0 := by linear_combination (norm := module) h1
    have h6 := (smul_eq_zero.1 h5).resolve_left (by norm_num)
    exact ⟨by rw [h4, h6, neg_zero], h6⟩
  have hv0 : v = 0 := by
    have h1 := hw.delta_sq_half ha hb hab hv
    rw [(e1 ha hb).1, map_zero, eq_comm, neg_eq_zero] at h1
    exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero haa hbb))
  -- the component in `V_{-1}(w)`
  have hm0 : m = 0 := by
    refine hw.neg_nondeg hB hm fun y hy => ?_
    have h2 : ∀ {a b}, a ∈ neg E w → b ∈ neg E w → E.B b m • a = E.B a m • b := by
      intro a b ha hb
      have h1 := (e1 ha hb).2
      rw [hw.delta_neg ha hb hm] at h1
      exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))
    have h3 : E.B a m = 0 := by
      have h1 := congrArg (E.B b) (h2 ha hb)
      rw [map_smul, map_smul, E.symm b a, hab, smul_zero, smul_eq_mul, zero_eq_mul] at h1
      exact h1.resolve_right hbb
    have h4 := h2 ha hy
    rw [h3, zero_smul] at h4
    rw [E.symm]
    exact (smul_eq_zero.1 h4).resolve_right (by rintro rfl; simp at haa)
  rw [hv0, hm0, add_zero, add_zero] at hu
  exact hu

end Idem

/-- A subspace is invariant if every `δ_{x,y}` maps it to itself. The `δ_{x,y}` span `Der(J)`, by
Theorem 8.1 (iii). -/
def Inv (E : EiconalAlgebra k V) (U : Submodule k V) : Prop :=
  ∀ x y, ∀ u ∈ U, E.delta x y u ∈ U

/-- An invariant subspace that is not orthogonal to an idempotent vector contains it. -/
lemma Inv.mem [FiniteDimensional k V] (hB : E.B.Nondegenerate) {U : Submodule k V}
    (hU : Inv E U) {w : V} (hw : IsIdem E w) (hd : 2 ≤ finrank k (neg E w)) {u : V} (hu : u ∈ U)
    (h : E.B w u ≠ 0) : w ∈ U := by
  obtain ⟨v, hv, m, hm, hu'⟩ := hw.decomp u
  obtain ⟨a, ha, b, hb, haa, hbb, hab⟩ := hw.exists_pair hB hd
  -- remove the component in `V_½(w)`
  let c : k := 16⁻¹ * (E.B a a * E.B b b)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero haa hbb)
  have hDm : ∀ {m}, m ∈ neg E w → E.delta a b m ∈ neg E w := by
    intro m hm
    rw [hw.delta_neg ha hb hm]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hb))
  let m' := c • m + E.delta a b (E.delta a b m)
  have hm' : m' ∈ neg E w := Submodule.add_mem _ (Submodule.smul_mem _ _ hm) (hDm (hDm hm))
  have h1 : (c * (E.B w u / 6)) • w + m' ∈ U := by
    have h2 : E.delta a b (E.delta a b u) + c • u ∈ U :=
      U.add_mem (hU _ _ _ (hU _ _ _ hu)) (U.smul_mem _ hu)
    have h3 : E.delta a b (E.delta a b u) = -(c • v) + E.delta a b (E.delta a b m) := by
      conv_lhs => rw [hu']
      simp only [map_add, map_smul, hw.delta_self ha hb, smul_zero, zero_add,
        hw.delta_sq_half ha hb hab hv, c]
    rw [h3] at h2
    have h4 : -(c • v) + E.delta a b (E.delta a b m) + c • u =
        (c * (E.B w u / 6)) • w + m' := by
      conv_lhs => rw [hu']
      simp only [m']
      module
    rwa [h4] at h2
  -- the vectors `B(d,m')c - B(c,m')d` lie in `U`
  have h2 : ∀ {t : k} {m1 : V}, t • w + m1 ∈ U → m1 ∈ neg E w → ∀ c ∈ neg E w, ∀ d ∈ neg E w,
      E.B d m1 • c - E.B c m1 • d ∈ U := by
    intro t m1 hm1 hm2 c hc d hd
    have h3 := hU c d _ hm1
    rw [map_add, map_smul, hw.delta_self hc hd, smul_zero, zero_add, hw.delta_neg hc hd hm2] at h3
    have h4 := U.smul_mem (2 : k) h3
    rwa [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul] at h4
  have h3 : m' ∈ U := by
    by_cases h4 : E.B m' m' = 0
    · -- `m'` isotropic
      by_cases h5 : m' = 0
      · rw [h5]; exact U.zero_mem
      obtain ⟨d, hd, hdm⟩ : ∃ d ∈ neg E w, E.B d m' ≠ 0 := by
        by_contra h6
        push Not at h6
        exact h5 (hw.neg_nondeg hB hm' fun y hy => by rw [E.symm]; exact h6 y hy)
      have h6 := h2 h1 hm' m' hm' d hd
      rw [h4, zero_smul, sub_zero] at h6
      exact (U.smul_mem_iff hdm).1 h6
    · -- `m'` nonisotropic
      have g : Good E (neg E w) := fun x hx h => hw.neg_nondeg hB hx h
      have h5 := finrank_inf_ker (E := E) (neg E w) m'
      obtain ⟨d, hd, hdd⟩ := (g.inf_ker hm' h4).exists_ne (by omega)
      have hmd : E.B m' d = 0 := hd.2
      have h6 := h2 h1 hm' d hd.1 m' hm'
      rw [E.symm d m', hmd, zero_smul, sub_zero] at h6
      have h7 := (U.smul_mem_iff h4).1 h6
      have h8 := h2 (t := 0) (m1 := d) (by rw [zero_smul, zero_add]; exact h7) hd.1 m' hm' d hd.1
      rw [hmd, zero_smul, sub_zero] at h8
      exact (U.smul_mem_iff hdd).1 h8
  have h4 := U.sub_mem h1 h3
  rw [add_sub_cancel_right] at h4
  exact (U.smul_mem_iff (mul_ne_zero hc (div_ne_zero h (by norm_num)))).1 h4

section Closed

variable [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)

include h0 in
/-- For `ρ = 0` and `n ≥ 3`, `dim V_{-1}(w) = (n+1)/3 ≥ 2`. -/
lemma IsIdem.two_le_neg {w : V} (hw : IsIdem E w) (hn : 3 ≤ finrank k V) :
    2 ≤ finrank k (neg E w) := by
  have h1 := hw.finrank_neg_rho hB h0
  omega

variable [IsAlgClosed k]

include h0 in
/-- The idempotent vectors span `V`: only `0` is orthogonal to all of them. -/
lemma eq_zero_of_idem {u : V} (h : ∀ w, IsIdem E w → E.B w u = 0) : u = 0 := by
  by_contra hu
  have hn : 0 < finrank k V := (Module.finrank_pos_iff_exists_ne_zero (R := k)).2 ⟨u, hu⟩
  have h1 : ∀ w, IsIdem E w → ∀ y ∈ neg E w, E.B y u = 0 := by
    intro w hw
    have h2 : ∀ y ∈ neg E w, E.B y y ≠ 0 → E.B y u = 0 := by
      intro y hy hyy
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (9 / 2 / E.B y y) (n := 2) (by norm_num)
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at ht
        exact ht.elim (by norm_num) hyy
      have h3 : E.B (t • y) (t • y) = 9 / 2 := by
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← sq, ht, div_mul_cancel₀ _ hyy]
      have h4 := h _ (frameOf hw ((neg E w).smul_mem t hy) h3).hb
      have h5 := h _ hw
      change E.B (-((2⁻¹ : k) • w) + t • y) u = 0 at h4
      simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, h5, smul_eq_mul] at h4
      exact (mul_eq_zero.1 (show t * E.B y u = 0 by linear_combination h4)).resolve_left ht0
    intro y hy
    by_cases hyy : E.B y y = 0
    · have hd : 0 < finrank k (neg E w) := by have := hw.finrank_neg_rho hB h0; omega
      obtain ⟨z, hz, hzz⟩ := Good.exists_ne (fun x hx h => hw.neg_nondeg hB hx h) hd
      by_cases h3 : E.B (y + z) (y + z) = 0
      · have h4 := h2 (y - z) ((neg E w).sub_mem hy hz) (by
          intro h5
          simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hyy] at h3 h5
          exact hzz (by linear_combination (1 / 2 : k) * h3 + (1 / 2 : k) * h5))
        have h5 := h2 z hz hzz
        rw [map_sub, LinearMap.sub_apply, h5, sub_zero] at h4
        exact h4
      · have h4 := h2 _ ((neg E w).add_mem hy hz) h3
        have h5 := h2 z hz hzz
        rw [map_add, LinearMap.add_apply, h5, add_zero] at h4
        exact h4
    · exact h2 y hy hyy
  obtain ⟨f⟩ := exists_frame hB h0 hn
  refine hu (E.toMetricAlgebra.eq_zero hB fun x => ?_)
  rw [E.symm]
  obtain ⟨s, t, x1, hx1, x2, hx2, x3, hx3, rfl⟩ := f.decomp x
  have e1 := h1 _ f.hc x1 (f.U_le_neg hx1)
  have e2 := h1 _ f.ha x2 (f.rot.U_le_neg hx2)
  have e3 := h1 _ f.hb x3 (f.rot.rot.U_le_neg hx3)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, e1, e2, e3, h _ f.ha, h _ f.hb, h _ f.hc]
  simp

include h0 in
/-- Theorem 10.7 (i), irreducibility over an algebraically closed field: if `ρ = 0` and `n ≥ 3`,
the only invariant subspaces of `V` are `0` and `V`. -/
theorem Inv.eq_bot_or_top_of_closed (hn : 3 ≤ finrank k V) {U : Submodule k V} (hU : Inv E U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hU0 : U = ⊥
  · exact .inl hU0
  refine .inr ?_
  obtain ⟨u, hu, hu0⟩ := U.exists_mem_ne_zero_of_ne_bot hU0
  obtain ⟨w, hw, hwu⟩ : ∃ w, IsIdem E w ∧ E.B w u ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (eq_zero_of_idem hB h0 h)
  have hwU := hU.mem hB hw (hw.two_le_neg hB h0 hn) hu hwu
  obtain ⟨f, rfl⟩ := hw.exists_frame hB h0
  have hbU := hU.mem hB f.hb (f.hb.two_le_neg hB h0 hn) hwU
    (by rw [E.symm, f.form_ab]; norm_num)
  have hhalf : ∀ {w}, IsIdem E w → w ∈ U → half E w ≤ U := by
    intro w hw hwU v hv
    have h := hU w v w hwU
    rw [hw.delta_half hv, U.neg_mem_iff] at h
    exact (U.smul_mem_iff (by norm_num)).1 h
  have hcU : f.c ∈ U := by
    rw [f.c_eq]; exact U.sub_mem (U.neg_mem hwU) hbU
  rw [eq_top_iff]
  rintro x -
  obtain ⟨s, t, x1, hx1, x2, hx2, x3, hx3, rfl⟩ := f.decomp x
  exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ hwU)
    (U.smul_mem _ (U.sub_mem hbU hcU))) (hhalf f.ha hwU hx1.1)) (hhalf f.hb hbU hx2.1))
    (hhalf f.hc hcU hx3.1)

end Closed

/-! ### Invariant products over an algebraically closed field -/

section Product

variable [FiniteDimensional k V]

omit [FiniteDimensional k V] in
/-- An isotropic vector is half the sum of two nonisotropic ones. -/
lemma exists_shift {y z : V} (hy : E.B y y = 0) (hz : E.B z z ≠ 0) :
    ∃ t : k, E.B (y + t • z) (y + t • z) ≠ 0 ∧ E.B (y - t • z) (y - t • z) ≠ 0 := by
  have h : ∀ t : k, E.B (y + t • z) (y + t • z) = t * (2 * E.B y z + t * E.B z z) ∧
      E.B (y - t • z) (y - t • z) = t * (-2 * E.B y z + t * E.B z z) := by
    intro t
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hy, E.symm z y]
    constructor <;> ring
  by_cases hb : E.B y z = 0
  · refine ⟨1, ?_, ?_⟩
    · rw [(h 1).1, hb]; simpa using hz
    · rw [(h 1).2, hb]; simpa using hz
  · have ht : 4 * E.B y z / E.B z z * E.B z z = 4 * E.B y z := div_mul_cancel₀ _ hz
    have ht0 : 4 * E.B y z / E.B z z ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hb) hz
    refine ⟨4 * E.B y z / E.B z z, ?_, ?_⟩
    · rw [(h _).1, ht]
      refine mul_ne_zero ht0 fun h1 => hb ?_
      linear_combination (1 / 6 : k) * h1
    · rw [(h _).2, ht]
      refine mul_ne_zero ht0 fun h1 => hb ?_
      linear_combination (1 / 2 : k) * h1

variable [IsAlgClosed k] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V)

include h0 hn in
/-- Over an algebraically closed field, with `ρ = 0` and `n ≥ 3`, every commutative invariant
product `m` for which `B` is associative is a multiple of `⋆`. -/
theorem product_of_closed (m : V →ₗ[k] V →ₗ[k] V) (hcomm : ∀ x y, m x y = m y x)
    (hassoc : ∀ x y z, E.B (m x y) z = E.B x (m y z))
    (hinv : ∀ a b x y, E.delta a b (m x y) = m (E.delta a b x) y + m x (E.delta a b y)) :
    ∃ μ : k, ∀ x y, m x y = μ • E.mul x y := by
  -- `m(w,w) = ν(w) w` for idempotent vectors
  let ν : V → k := fun w => E.B w (m w w) / 6
  have hν : ∀ {w}, IsIdem E w → m w w = ν w • w := fun {w} hw =>
    hw.eq_smul_of_delta hB (hw.two_le_neg hB h0 hn) fun a ha b hb => by
      rw [hinv, hw.delta_self ha hb, map_zero, map_zero, LinearMap.zero_apply, add_zero]
  -- `ν` is constant on a frame
  have hf1 : ∀ f : Frame E, ν f.b = ν f.c := by
    intro f
    have h1 := hν f.hc
    have h2 : E.B (m f.a f.a) f.b = E.B f.a (m f.a f.b) := hassoc _ _ _
    rw [f.c_eq] at h1
    simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hν f.ha, hν f.hb,
      hcomm f.b f.a] at h1
    have h3 : (2 : k) • m f.a f.b = ν f.c • (-f.a - f.b) - ν f.a • f.a - ν f.b • f.b := by
      rw [f.c_eq]
      linear_combination (norm := module) h1
    have h4 := congrArg (E.B f.a) h3
    simp only [map_sub, map_neg, map_smul, smul_eq_mul, f.ha.form, f.form_ab, ← h2, hν f.ha,
      LinearMap.smul_apply] at h4
    linear_combination (-(1 / 3) : k) * h4
  have hf2 : ∀ f : Frame E, ν f.c = ν f.a := fun f => hf1 f.rot
  obtain ⟨f0⟩ := exists_frame hB h0 (by omega)
  let μ := ν f0.a
  let G : V →ₗ[k] V →ₗ[k] V := m - μ • E.mul
  have hG : ∀ x y, G x y = m x y - μ • E.mul x y := fun x y => rfl
  have Gcomm : ∀ x y, G x y = G y x := fun x y => by rw [hG, hG, hcomm, E.comm]
  have Gw : ∀ {w}, IsIdem E w → ν w = μ → G w w = 0 := fun {w} hw h => by
    rw [hG, hν hw, hw.2, h, sub_self]
  -- a property that passes from nonisotropic vectors of `V_{-1}(w)` to all of it
  have scale : ∀ {w y}, y ∈ neg E w → E.B y y ≠ 0 → ∃ t : k, t ≠ 0 ∧ t • y ∈ neg E w ∧
      E.B (t • y) (t • y) = 9 / 2 := by
    intro w y hy hyy
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (9 / 2 / E.B y y) (n := 2) (by norm_num)
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at ht
      exact ht.elim (by norm_num) hyy
    refine ⟨t, ht0, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, ht, div_mul_cancel₀ _ hyy]
  have ext : ∀ {w}, IsIdem E w → ∀ g : V →ₗ[k] V,
      (∀ y ∈ neg E w, E.B y y = 9 / 2 → g y = 0) → ∀ y ∈ neg E w, g y = 0 := by
    intro w hw g hg y hy
    have h1 : ∀ y ∈ neg E w, E.B y y ≠ 0 → g y = 0 := by
      intro y hy hyy
      obtain ⟨t, ht0, ht1, ht2⟩ := scale hy hyy
      have h2 := hg _ ht1 ht2
      rw [map_smul] at h2
      exact (smul_eq_zero.1 h2).resolve_left ht0
    by_cases hyy : E.B y y = 0
    · have hd := hw.two_le_neg hB h0 hn
      obtain ⟨z, hz, hzz⟩ := Good.exists_ne (fun x hx h => hw.neg_nondeg hB hx h)
        (by omega : 0 < finrank k (neg E w))
      obtain ⟨t, ht1, ht2⟩ := exists_shift hyy hzz
      have e1 := h1 _ (Submodule.add_mem _ hy (Submodule.smul_mem _ t hz)) ht1
      have e2 := h1 _ (Submodule.sub_mem _ hy (Submodule.smul_mem _ t hz)) ht2
      rw [map_add] at e1
      rw [map_sub] at e2
      have e3 : (2 : k) • g y = 0 := by linear_combination (norm := module) e1 + e2
      exact (smul_eq_zero.1 e3).resolve_left two_ne_zero
    · exact h1 y hy hyy
  -- `G(w,y) = 0` for `y` in `V_{-1}(w)`
  have G1 : ∀ {w}, IsIdem E w → ν w = μ → ∀ y ∈ neg E w, G w y = 0 := by
    intro w hw hμ
    refine ext hw (G w) fun y hy hyy => ?_
    let f := frameOf hw hy hyy
    have e1 : ν f.c = μ := (hf2 f).trans hμ
    have e2 : ν f.b = μ := (hf1 f).trans e1
    have h1 : G (-((2⁻¹ : k) • w) + y) (-((2⁻¹ : k) • w) + y) = 0 := Gw f.hb e2
    have h2 : G (-((2⁻¹ : k) • w) - y) (-((2⁻¹ : k) • w) - y) = 0 := Gw f.hc e1
    simp only [map_add, map_sub, map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, Gw hw hμ, Gcomm y w] at h1 h2
    linear_combination (norm := module) (2⁻¹ : k) • h2 - (2⁻¹ : k) • h1
  have mem_sub : ∀ f : Frame E, f.b - f.c ∈ neg E f.a := by
    intro f
    have hac : E.mul f.a f.c = f.b := by rw [E.comm]; exact f.rot.rot.mul_ab
    rw [mem_neg, map_sub, f.mul_ab, hac, neg_sub]
  -- `G(w,x) = 0` for the vectors of a frame
  have G2 : ∀ f : Frame E, ν f.a = μ → ∀ x, G f.a x = 0 := by
    intro f hμ x
    have hc : ν f.c = μ := (hf2 f).trans hμ
    have hb : ν f.b = μ := (hf1 f).trans hc
    have hsum : ∀ y, G f.a y + G f.b y + G f.c y = 0 := fun y => by
      rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, f.sum, map_zero,
        LinearMap.zero_apply]
    have g1 : ∀ v ∈ neg E f.a, G f.a v = 0 := G1 f.ha hμ
    -- polarization of `G(y,y) = 0`
    have g0 : ∀ {w}, IsIdem E w → ν w = μ → ∀ y ∈ neg E w, ∀ z ∈ neg E w, G y z = 0 := by
      intro w hw hw'
      have h1 : ∀ y ∈ neg E w, E.B y y = 9 / 2 → G y y = 0 := by
        intro y hy hyy
        let f := frameOf hw hy hyy
        have e1 : ν f.c = μ := (hf2 f).trans hw'
        have e2 : ν f.b = μ := (hf1 f).trans e1
        have h1 : G (-((2⁻¹ : k) • w) + y) (-((2⁻¹ : k) • w) + y) = 0 := Gw f.hb e2
        simp only [map_add, map_neg, map_smul, LinearMap.add_apply,
          LinearMap.neg_apply, LinearMap.smul_apply, Gw hw hw', Gcomm y w, G1 hw hw' y hy] at h1
        linear_combination (norm := module) h1
      have h2 : ∀ y ∈ neg E w, G y y = 0 := by
        have h3 : ∀ y ∈ neg E w, E.B y y ≠ 0 → G y y = 0 := by
          intro y hy hyy
          obtain ⟨t, ht0, ht1, ht2⟩ := scale hy hyy
          have h2 := h1 _ ht1 ht2
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul] at h2
          exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero ht0 ht0)
        intro y hy
        by_cases hyy : E.B y y = 0
        · have hd := hw.two_le_neg hB h0 hn
          obtain ⟨z, hz, hzz⟩ := Good.exists_ne (fun x hx h => hw.neg_nondeg hB hx h)
            (by omega : 0 < finrank k (neg E w))
          obtain ⟨t, ht1, ht2⟩ := exists_shift hyy hzz
          have e1 := h3 _ (Submodule.add_mem _ hy (Submodule.smul_mem _ t hz)) ht1
          have e2 := h3 _ (Submodule.sub_mem _ hy (Submodule.smul_mem _ t hz)) ht2
          simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, h3 z hz hzz] at e1 e2
          have e3 : (2 : k) • G y y = 0 := by linear_combination (norm := module) e1 + e2
          exact (smul_eq_zero.1 e3).resolve_left two_ne_zero
        · exact h3 y hy hyy
      intro y hy z hz
      have h4 := h2 _ (Submodule.add_mem _ hy hz)
      simp only [map_add, LinearMap.add_apply, h2 y hy, h2 z hz, Gcomm z y] at h4
      have e3 : (2 : k) • G y z = 0 := by linear_combination (norm := module) h4
      exact (smul_eq_zero.1 e3).resolve_left two_ne_zero
    obtain ⟨s, t, x1, hx1, x2, hx2, x3, hx3, rfl⟩ := f.decomp x
    have e1 : G f.a x1 = 0 := by
      have h1 := g0 f.hc hc _ (mem_sub f.rot.rot) _ (f.U_le_neg hx1)
      have h2 := G1 f.hc hc _ (f.U_le_neg hx1)
      have h3 := hsum x1
      change G (f.a - f.b) x1 = 0 at h1
      rw [map_sub, LinearMap.sub_apply] at h1
      rw [h2] at h3
      have e3 : (2 : k) • G f.a x1 = 0 := by linear_combination (norm := module) h1 + h3
      exact (smul_eq_zero.1 e3).resolve_left two_ne_zero
    have e2 : G f.a x3 = 0 := by
      have h1 := g0 f.hb hb _ (mem_sub f.rot) _ (f.rot.rot.U_le_neg hx3)
      have h2 : G f.b x3 = 0 := G1 f.hb hb _ (f.rot.rot.U_le_neg hx3)
      have h3 := hsum x3
      change G (f.c - f.a) x3 = 0 at h1
      rw [map_sub, LinearMap.sub_apply] at h1
      rw [h2] at h3
      have e3 : (2 : k) • G f.a x3 = 0 := by linear_combination (norm := module) h3 - h1
      exact (smul_eq_zero.1 e3).resolve_left two_ne_zero
    rw [map_add, map_add, map_add, map_add, map_smul, map_smul, Gw f.ha hμ,
      g1 _ (mem_sub f), g1 _ (f.rot.U_le_neg hx2), e1, e2]
    simp
  -- `G(y,x) = 0` for `y` in `V_{-1}(w)`
  have G3 : ∀ {w}, IsIdem E w → ν w = μ → ∀ y ∈ neg E w, ∀ x, G y x = 0 := by
    intro w hw hμ y hy x
    refine ext hw (G.flip x) (fun y hy hyy => ?_) y hy
    let f := frameOf hw hy hyy
    have e1 : ν f.c = μ := (hf2 f).trans hμ
    have e2 : ν f.b = μ := (hf1 f).trans e1
    have h1 : G (-((2⁻¹ : k) • w) + y) x = 0 := G2 f.rot e2 x
    have h2 : G w x = 0 := G2 f hμ x
    rw [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, h2, smul_zero, neg_zero, zero_add] at h1
    exact h1
  refine ⟨μ, fun x y => ?_⟩
  have hc : ν f0.c = μ := hf2 f0
  have hb : ν f0.b = μ := (hf1 f0).trans hc
  rw [← sub_eq_zero, ← hG]
  obtain ⟨s, t, x1, hx1, x2, hx2, x3, hx3, rfl⟩ := f0.decomp x
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, G2 f0 rfl,
    G3 f0.ha rfl _ (mem_sub f0), G3 f0.hc hc _ (f0.U_le_neg hx1),
    G3 f0.ha rfl _ (f0.rot.U_le_neg hx2), G3 f0.hb hb _ (f0.rot.rot.U_le_neg hx3), smul_zero,
    add_zero]

end Product

/-! ### Descent to the ground field -/

section Descent

variable [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
  (hn : 3 ≤ finrank k V) (K : Type*) [Field K] [Algebra k K]

omit [CharZero k] [FiniteDimensional k V] in
lemma delta_add_left (E : MetricAlgebra k V) (x x' y : V) :
    E.delta (x + x') y = E.delta x y + E.delta x' y := by
  ext z
  simp only [LinearMap.add_apply, delta_apply, map_add]
  module

omit [CharZero k] [FiniteDimensional k V] in
lemma delta_add_right (E : MetricAlgebra k V) (x y y' : V) :
    E.delta x (y + y') = E.delta x y + E.delta x y' := by
  ext z
  simp only [LinearMap.add_apply, delta_apply, map_add]
  module

omit [FiniteDimensional k V] in
/-- `δ_{a⊗x, b⊗y} = ab · (δ_{x,y})_K`. -/
lemma baseChange_delta (a b : K) (x y : V) : (E.baseChange K).delta (a ⊗ₜ x) (b ⊗ₜ y) =
    (a * b) • (E.delta x y).baseChange K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h3 : (3 : K)⁻¹ = algebraMap k K (3⁻¹) := by rw [map_inv₀, map_ofNat]
  ext z
  change (E.baseChange K).delta (a ⊗ₜ x) (b ⊗ₜ y) (1 ⊗ₜ z) =
    (a * b) • (E.delta x y).baseChange K (1 ⊗ₜ z)
  rw [LinearMap.baseChange_tmul, delta_apply, delta_apply, baseChange_mul_tmul,
    baseChange_mul_tmul, baseChange_mul_tmul, baseChange_mul_tmul, baseChange_B_tmul,
    baseChange_B_tmul, ← Algebra.smul_def, ← Algebra.smul_def, h3]
  simp only [tmul_add, tmul_sub, tmul_smul, smul_add, smul_sub, smul_tmul', smul_eq_mul, mul_one,
    algebraMap_smul, mul_smul_comm, smul_mul_assoc]
  rw [mul_comm b a]

omit [FiniteDimensional k V] in
/-- A subspace that is invariant under the extensions of the `δ_{x,y}` is invariant. -/
lemma inv_of_baseChange {U : Submodule K (K ⊗[k] V)}
    (h : ∀ x y, ∀ u ∈ U, (E.delta x y).baseChange K u ∈ U) : Inv (E.baseChange K) U := by
  intro x y u hu
  induction x with
  | add x x' hx hx' => rw [delta_add_left]; exact U.add_mem hx hx'
  | tmul a x =>
  induction y with
  | add x x' hx hx' => rw [delta_add_right]; exact U.add_mem hx hx'
  | tmul b y => rw [baseChange_delta]; exact U.smul_mem _ (h x y u hu)

omit [FiniteDimensional k V] in
/-- The extension of an invariant subspace is invariant. -/
lemma Inv.baseChange {U : Submodule k V} (hU : Inv E U) :
    Inv (E.baseChange K) (U.baseChange K) := by
  refine inv_of_baseChange K fun x y u hu => ?_
  rw [Submodule.baseChange_eq_span] at hu ⊢
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, hv, rfl⟩ := hu
    refine Submodule.subset_span ⟨E.delta x y v, hU x y v hv, ?_⟩
    simp
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu

include h0 hn in
/-- Theorem 10.7 (i), irreducibility: if `ρ = 0` and `n ≥ 3`, the only subspaces of `V` invariant
under all `δ_{x,y}` are `0` and `V`. -/
theorem Inv.eq_bot_or_top {U : Submodule k V} (hU : Inv E U) : U = ⊥ ∨ U = ⊤ := by
  let K := AlgebraicClosure k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h := (hU.baseChange K).eq_bot_or_top_of_closed (baseChange_nondegenerate K hB)
    (baseChange_rho_eq_zero K hB h0) (by rw [finrank_baseChange]; exact hn)
  rcases h with h | h
  · exact .inl (Submodule.baseChange_injective (A := K)
      (h.trans (Submodule.baseChange_bot K).symm))
  · exact .inr (Submodule.baseChange_injective (A := K)
      (h.trans (Submodule.baseChange_top K).symm))

include h0 hn in
/-- Theorem 10.7 (i), irreducibility: if `ρ = 0` and `n ≥ 3` then `V` is an irreducible module
over the Lie algebra `ker D_c = Der(J)`. -/
theorem irreducible : LieModule.IsIrreducible k E.kerDefect V := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  have hU : Inv E (N : Submodule k V) := fun x y u hu =>
    N.lie_mem (x := (⟨E.delta x y, delta_mem_kerDefect hB x y⟩ : E.kerDefect)) hu
  rcases hU.eq_bot_or_top hB h0 hn with h | h
  · exact absurd ((LieSubmodule.toSubmodule_eq_bot N).1 h) hN
  · exact (LieSubmodule.toSubmodule_eq_top N).1 h

include h0 hn in
/-- Theorem 10.7 (i), irreducibility "also over `k̄`": for every extension field `K` of `k`, the
only subspaces of `K ⊗ V` invariant under the extensions of the elements of `ker D_c = Der(J)` are
`0` and `K ⊗ V`. -/
theorem irreducible_baseChange {U : Submodule K (K ⊗[k] V)}
    (h : ∀ A ∈ E.kerDefect, ∀ u ∈ U, A.baseChange K u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact (inv_of_baseChange K fun x y u hu => h _ (delta_mem_kerDefect hB x y) u hu).eq_bot_or_top
    (baseChange_nondegenerate K hB) (baseChange_rho_eq_zero K hB h0)
    (by rw [finrank_baseChange]; exact hn)

include hB in
omit [CharZero k] [FiniteDimensional k V] in
/-- There are vectors with `B(x,y) = 1`, if `n ≥ 1`. -/
lemma exists_form_one [Nontrivial V] : ∃ x y, E.B x y = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨y, hy⟩ : ∃ y, E.B x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (hB.1 x h)
  exact ⟨x, (E.B x y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩

include h0 hn in
/-- An endomorphism of `V` that commutes with all `δ_{x,y}` is a scalar, if `ρ = 0` and
`n ≥ 3`. -/
theorem schur (T : Module.End k V) (hT : ∀ x y z, T (E.delta x y z) = E.delta x y (T z)) :
    ∃ t : k, ∀ x, T x = t • x := by
  let K := AlgebraicClosure k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have : Nontrivial (K ⊗[k] V) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [finrank_baseChange]; omega)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T.baseChange K)
  have hU : Inv (E.baseChange K) (Module.End.eigenspace (T.baseChange K) μ) := by
    refine inv_of_baseChange K fun x y u hu => ?_
    have hc : (T.baseChange K) ∘ₗ (E.delta x y).baseChange K =
        (E.delta x y).baseChange K ∘ₗ T.baseChange K := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      congr 1
      ext z
      exact hT x y z
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    have h := LinearMap.congr_fun hc u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hu, map_smul] at h
    exact h
  have h1 := (hU.eq_bot_or_top_of_closed (baseChange_nondegenerate K hB)
    (baseChange_rho_eq_zero K hB h0) (by rw [finrank_baseChange]; exact hn)).resolve_left hμ
  have h2 : ∀ x y, algebraMap k K (E.B (T x) y) = μ * algebraMap k K (E.B x y) := by
    intro x y
    have h3 : (1 : K) ⊗ₜ[k] x ∈ Module.End.eigenspace (T.baseChange K) μ := h1 ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, LinearMap.baseChange_tmul] at h3
    have h4 := congrArg (fun v => (E.baseChange K).B v (1 ⊗ₜ y)) h3
    simpa using h4
  obtain ⟨x0, y0, h3⟩ := exists_form_one hB
  have h4 : μ = algebraMap k K (E.B (T x0) y0) := by rw [h2, h3, map_one, mul_one]
  refine ⟨E.B (T x0) y0, fun x => E.eq_of_form hB fun y => ?_⟩
  apply (algebraMap k K).injective
  rw [h2, h4, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]

include h0 hn in
/-- If `ρ = 0` and `n ≥ 3`, every commutative invariant product `m` for which `B` is associative is
a multiple of `⋆`. -/
theorem product_unique (m : V →ₗ[k] V →ₗ[k] V) (hcomm : ∀ x y, m x y = m y x)
    (hassoc : ∀ x y z, E.B (m x y) z = E.B x (m y z))
    (hinv : ∀ a b x y, E.delta a b (m x y) = m (E.delta a b x) y + m x (E.delta a b y)) :
    ∃ μ : k, ∀ x y, m x y = μ • E.mul x y := by
  let K := AlgebraicClosure k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let mK : K ⊗[k] V →ₗ[K] K ⊗[k] V →ₗ[K] K ⊗[k] V := LinearMap.BilinMap.baseChange K m
  have hmK : ∀ (a b : K) (x y : V), mK (a ⊗ₜ x) (b ⊗ₜ y) = (a * b) ⊗ₜ m x y :=
    fun a b x y => rfl
  obtain ⟨μ, hμ⟩ := product_of_closed (baseChange_nondegenerate K hB)
    (baseChange_rho_eq_zero K hB h0) (by rw [finrank_baseChange]; exact hn) mK
    (LinearMap.BilinMap.baseChange_isSymm hcomm)
    (by
      intro x y z
      induction x with
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | tmul a x =>
      induction y with
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | tmul b y =>
      induction z with
      | add x x' hx hx' => simp only [map_add, hx, hx']
      | tmul c z => simp [hmK, hassoc, mul_assoc])
    (by
      intro a b x y
      induction a with
      | add a a' ha ha' =>
        simp only [delta_add_left, LinearMap.add_apply, map_add, ha, ha']; abel
      | tmul r a =>
      induction b with
      | add b b' hb hb' =>
        simp only [delta_add_right, LinearMap.add_apply, map_add, hb, hb']; abel
      | tmul s b =>
      rw [baseChange_delta]
      induction x with
      | add x x' hx hx' =>
        simp only [map_add, LinearMap.add_apply, hx, hx']; abel
      | tmul t x =>
      induction y with
      | add y y' hy hy' => simp only [map_add, hy, hy']; abel
      | tmul u y =>
        simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, hmK, hinv, tmul_add,
          smul_tmul', smul_eq_mul]
        rw [smul_add, smul_tmul', smul_tmul', smul_eq_mul, ← mul_assoc,
          show t * (r * s * u) = r * s * t * u by ring])
  have h2 : ∀ x y z, algebraMap k K (E.B (m x y) z) = μ * algebraMap k K (E.c x y z) := by
    intro x y z
    have h3 := congrArg (fun v => (E.baseChange K).B v (1 ⊗ₜ z)) (hμ (1 ⊗ₜ x) (1 ⊗ₜ y))
    simpa [hmK, MetricAlgebra.c] using h3
  by_cases hc : ∀ x y z, E.c x y z = 0
  · refine ⟨0, fun x y => E.eq_of_form hB fun z => ?_⟩
    apply (algebraMap k K).injective
    rw [h2, hc, zero_smul]
    simp
  · push Not at hc
    obtain ⟨x0, y0, z0, h3⟩ := hc
    have h4 : μ = algebraMap k K (E.B (m x0 y0) z0 / E.c x0 y0 z0) := by
      rw [map_div₀, h2, mul_div_cancel_right₀]
      exact fun h => h3 ((algebraMap k K).injective (h.trans (map_zero _).symm))
    refine ⟨E.B (m x0 y0) z0 / E.c x0 y0 z0, fun x y => E.eq_of_form hB fun z => ?_⟩
    apply (algebraMap k K).injective
    rw [h2, h4, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
    rfl

end Descent

end EiconalAlgebra
