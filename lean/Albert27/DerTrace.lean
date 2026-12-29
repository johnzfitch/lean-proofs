/-
"Albert 27", Section 9: a trace identity for derivations that singles out dimension 26.

The paper uses for Theorem 9.9 that the adjoint module 52 does not occur in the tensor product of 52
and 26. What the computation needs is the identity `Tr(L_z A A') = 0` for `z` in `V` and derivations
`A`, `A'` of the carrier of dimension 26. We prove it directly.

For an idempotent vector `w` and `n = dim V` we find

  `Tr(L_w D_{w,v} A) = ((26-n)/48) B(Aw, v)` for `v` in the eigenspace of `L_w` for 1/2,
  `Tr(L_w D_{a,b} H) = ((n-26)/24) B(Ha, b)` for `a`, `b` in the eigenspace for -1 and `Hw = 0`.

Both vanish for `n = 26`. In that dimension the derivations `D_{w,v}` and `D_{a,b}` span, and the
idempotent vectors span `V`. The identity fails in the dimensions 5, 8 and 14. It is equivalent to
`Σ D_{A e_i, z * e_i} = 0`.
-/
import Albert27.Contractions
import Albert27.PeirceAt
import Albert27.TraceForm

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open LinearMap (trace)

attribute [local instance 100] LieRing.ofAssociativeRing

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-! ### Traces of products of multiplications with one derivation -/

omit hE in
lemma trace_rank_one [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] ℝ) (x : V) :
    trace ℝ V (f.smulRight x) = f x := LinearMap.trace_smulRight f x

/-- `Tr(L_x L_y) = ((n+2)/12) B(x,y)`. -/
lemma IsCarrier.trace_mul_mul (x y : V) :
    trace ℝ V (E.L x * E.L y) = ((finrank ℝ V : ℝ) + 2) / 12 * E.B x y := by
  obtain ⟨b, hb⟩ := hE.exists_onb
  have h := congrArg (fun z => E.B z y) (contr_two hE hb x)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [hb.trace, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  change E.B (E.mul x (E.mul y (b i))) (b i) = E.B (E.mul (b i) (E.mul x (b i))) y
  rw [E.mul_adj x, E.mul_adj (b i), E.comm (b i) y, E.symm]

/-- The trace of a multiplication times a derivation vanishes. -/
lemma IsCarrier.trace_mul_der (x : V) {A : Module.End ℝ V} (hA : A ∈ E.kerDefect) :
    trace ℝ V (E.L x * A) = 0 := by
  have := hE.finite
  have h := trace_adjoint (β := E.B) E.symm hE.pos (T := E.L x * A) (T' := -(A * E.L x))
    fun u v => by
      change E.B (E.mul x (A u)) v = E.B u (-(A (E.mul x v)))
      rw [E.comm, E.assoc_form, der_skew hA, map_neg]
  have h1 := LinearMap.trace_mul_comm ℝ (E.L x) A
  rw [map_neg] at h
  linarith

/-- `Tr(L_x L_y A) = -((n+2)/24) B(x, Ay)` for a derivation `A`. -/
lemma IsCarrier.trace_two_der (x y : V) {A : Module.End ℝ V} (hA : A ∈ E.kerDefect) :
    trace ℝ V (E.L x * E.L y * A) = -(((finrank ℝ V : ℝ) + 2) / 24 * E.B x (A y)) := by
  have := hE.finite
  have h := trace_adjoint (β := E.B) E.symm hE.pos (T := E.L x * E.L y * A)
    (T' := -(A * E.L y * E.L x)) fun u v => by
      change E.B (E.mul x (E.mul y (A u))) v = E.B u (-(A (E.mul y (E.mul x v))))
      rw [E.comm, E.assoc_form, E.comm y, E.assoc_form, der_skew hA, map_neg]
  have h1 : A * E.L y * E.L x = E.L y * A * E.L x + E.L (A y) * E.L x := by
    refine LinearMap.ext fun u => ?_
    change A (E.mul y (E.mul x u)) = E.mul y (A (E.mul x u)) + E.mul (A y) (E.mul x u)
    rw [der_mul hE.nondeg hA, add_comm]
  have h2 : trace ℝ V (E.L y * A * E.L x) = trace ℝ V (E.L x * E.L y * A) := by
    rw [LinearMap.trace_mul_comm, mul_assoc]
  rw [map_neg, h1, map_add, h2, hE.trace_mul_mul, E.symm] at h
  linarith

/-- Reversing three multiplications changes the sign of the trace against a derivation. -/
lemma IsCarrier.trace_three_der (x y z : V) {A : Module.End ℝ V} (hA : A ∈ E.kerDefect) :
    trace ℝ V (E.L x * E.L y * E.L z * A) = -trace ℝ V (E.L z * E.L y * E.L x * A) := by
  have := hE.finite
  have h := trace_adjoint (β := E.B) E.symm hE.pos (T := E.L x * E.L y * E.L z * A)
    (T' := -(A * (E.L z * E.L y * E.L x))) fun u v => by
      change E.B (E.mul x (E.mul y (E.mul z (A u)))) v =
        E.B u (-(A (E.mul z (E.mul y (E.mul x v)))))
      rw [E.comm, E.assoc_form, E.comm y, E.assoc_form, E.comm z, E.assoc_form, der_skew hA,
        map_neg]
  rw [h, map_neg, LinearMap.trace_mul_comm]

omit hE in
lemma delta_eq (x y : V) : E.delta x y = E.L x * E.L y - E.L y * E.L x +
    (3⁻¹ : ℝ) • ((E.B y).smulRight x - (E.B x).smulRight y) := rfl

omit hE in
lemma smulRight_mul (f : V →ₗ[ℝ] ℝ) (x : V) (A : Module.End ℝ V) :
    f.smulRight x * A = (f ∘ₗ A).smulRight x := rfl

omit hE in
lemma mul_smulRight (f : V →ₗ[ℝ] ℝ) (x : V) (A : Module.End ℝ V) :
    A * f.smulRight x = f.smulRight (A x) :=
  LinearMap.ext fun u => A.map_smul (f u) x

/-- `Tr(D_{x,y} A) = ((n+10)/12) B(Ax, y)` for a derivation `A`. -/
theorem IsCarrier.trace_delta_der (x y : V) {A : Module.End ℝ V} (hA : A ∈ E.kerDefect) :
    trace ℝ V (E.delta x y * A) = ((finrank ℝ V : ℝ) + 10) / 12 * E.B (A x) y := by
  have := hE.finite
  rw [delta_eq, add_mul, sub_mul, smul_mul_assoc, sub_mul, smulRight_mul, smulRight_mul, map_add,
    map_sub, map_smul, map_sub, trace_rank_one, trace_rank_one, hE.trace_two_der x y hA,
    hE.trace_two_der y x hA, LinearMap.comp_apply, LinearMap.comp_apply, smul_eq_mul,
    ← neg_eq_iff_eq_neg.2 (der_skew hA x y), E.symm y (A x)]
  ring

/-! ### The two values at an idempotent vector -/

section Idem

variable {w : V} (hw : IsIdem E w)

include hw

omit hE in
/-- `L_w² = ½(1 - L_w) + ⅙ w ⊗ w`. -/
lemma idem_sq : E.L w * E.L w =
    (2⁻¹ : ℝ) • (1 - E.L w) + (6⁻¹ : ℝ) • (E.B w).smulRight w := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
  change E.mul w (E.mul w x) = (2⁻¹ : ℝ) • (x - E.mul w x) + (6⁻¹ : ℝ) • E.B w x • w
  have hB : E.B w x = E.B w x := rfl
  generalize E.B w x = c at hx hB ⊢
  rw [hx]
  simp only [map_add, map_smul, hw.2, mem_half.1 hu, mem_neg.1 hv, map_neg]
  module

omit hE in
/-- `D_{w,a} = 0` for `a` in the eigenspace of `L_w` for -1. -/
lemma delta_idem_neg {a : V} (ha : a ∈ neg E w) : E.delta w a = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
  have h1 : E.delta w a w = 0 := by
    rw [delta_apply, hw.2, E.comm a w, mem_neg.1 ha, map_neg, mem_neg.1 ha, hw.form, E.symm a w,
      hw.form_neg ha]
    module
  have h2 : E.delta w a u = 0 := by
    have m1 : E.mul a u ∈ half E w := by rw [E.comm]; exact hw.half_mul_neg hu ha
    rw [delta_apply, mem_half.1 m1, mem_half.1 hu, map_smul, E.symm a u, form_half_neg hu ha,
      hw.form_half hu]
    module
  have h3 : E.delta w a v = 0 := by
    rw [delta_apply, mem_neg.1 hv, hw.neg_mul_neg ha hv, map_neg, map_neg, map_smul, hw.2,
      hw.neg_mul_neg ha hv, hw.form_neg hv]
    module
  rw [hx, map_add, map_add, map_smul, h1, h2, h3, smul_zero, add_zero, add_zero,
    LinearMap.zero_apply]

omit hE in
/-- `L_w L_a = ½ L_a + ¼ a ⊗ w - (1/12) w ⊗ a` for `a` in the eigenspace for -1. -/
lemma idem_mul_neg {a : V} (ha : a ∈ neg E w) : E.L w * E.L a = (2⁻¹ : ℝ) • E.L a +
    (4⁻¹ : ℝ) • (E.B w).smulRight a - (12⁻¹ : ℝ) • (E.B a).smulRight w := by
  refine LinearMap.ext fun u => ?_
  have h1 := LinearMap.congr_fun (delta_idem_neg hw ha) u
  rw [delta_apply, LinearMap.zero_apply] at h1
  have h2 := eiconal_polarized (E := E) w a u
  rw [mem_neg.1 ha, map_neg, LinearMap.neg_apply, hw.form_neg ha, E.comm (E.mul a u) w,
    E.comm (E.mul u w) a, E.comm u w, E.symm u w] at h2
  change E.mul w (E.mul a u) = (2⁻¹ : ℝ) • E.mul a u + (4⁻¹ : ℝ) • E.B w u • a -
    (12⁻¹ : ℝ) • E.B a u • w
  linear_combination (norm := module) (2⁻¹ : ℝ) • h1 + (2⁻¹ : ℝ) • h2

/-- `Tr(L_w D_{w,v} A) = ((26-n)/48) B(Aw, v)` for `v` in the eigenspace of `L_w` for 1/2 and a
derivation `A`. -/
theorem IsCarrier.trace_idem_half {v : V} (hv : v ∈ half E w) {A : Module.End ℝ V}
    (hA : A ∈ E.kerDefect) : trace ℝ V (E.L w * E.delta w v * A) =
      (26 - (finrank ℝ V : ℝ)) / 48 * E.B (A w) v := by
  have := hE.finite
  have hAw : E.B w (A v) = -E.B (A w) v := by rw [der_skew hA, neg_neg]
  have t1 : trace ℝ V (E.L w * E.L v * E.L w * A) = 0 := by
    have := hE.trace_three_der w v w hA
    linarith
  have t2 : trace ℝ V (E.L w * E.L w * E.L v * A) =
      ((finrank ℝ V : ℝ) + 2) / 48 * E.B w (A v) + 12⁻¹ * E.B (A w) v := by
    rw [idem_sq hw, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, sub_mul, sub_mul, one_mul, smulRight_mul, smulRight_mul, map_add, map_smul,
      map_smul, map_sub, trace_rank_one, hE.trace_mul_der v hA, hE.trace_two_der w v hA]
    have e : E.B w (E.mul v (A w)) = 2⁻¹ * E.B (A w) v := by
      rw [← E.assoc_form, mem_half.1 hv, map_smul, LinearMap.smul_apply, smul_eq_mul, E.symm v]
    change (2⁻¹ : ℝ) • (0 - -((finrank ℝ V + 2) / 24 * E.B w (A v))) +
      (6⁻¹ : ℝ) • E.B w (E.mul v (A w)) = _
    rw [e, smul_eq_mul, smul_eq_mul]
    ring
  have t3 : trace ℝ V (E.L w * ((E.B v).smulRight w - (E.B w).smulRight v) * A) =
      3 / 2 * E.B (A w) v := by
    rw [mul_sub, sub_mul, mul_smulRight, mul_smulRight, smulRight_mul, smulRight_mul, map_sub,
      trace_rank_one, trace_rank_one]
    change E.B v (A (E.mul w w)) - E.B w (A (E.mul w v)) = _
    rw [hw.2, mem_half.1 hv, map_smul, map_smul, hAw, E.symm v, smul_eq_mul]
    ring
  rw [delta_eq, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, add_mul, sub_mul, mul_smul_comm,
    smul_mul_assoc, map_add, map_sub, map_smul, t1, t2, t3, hAw, smul_eq_mul]
  ring

/-- `Tr(L_w D_{a,b} H) = ((n-26)/24) B(Ha, b)` for `a`, `b` in the eigenspace of `L_w` for -1 and a
derivation `H` with `Hw = 0`. -/
theorem IsCarrier.trace_idem_neg {a c : V} (ha : a ∈ neg E w) (hc : c ∈ neg E w)
    {H : Module.End ℝ V} (hH : H ∈ E.kerDefect) (h0 : H w = 0) :
    trace ℝ V (E.L w * E.delta a c * H) =
      ((finrank ℝ V : ℝ) - 26) / 24 * E.B (H a) c := by
  have := hE.finite
  have key : ∀ {a c : V}, a ∈ neg E w → c ∈ neg E w → trace ℝ V (E.L w * E.L a * E.L c * H) =
      -((finrank ℝ V : ℝ) + 2) / 48 * E.B a (H c) - 4⁻¹ * E.B c (H a) := fun {a c} ha hc => by
    rw [idem_mul_neg hw ha, sub_mul, sub_mul, add_mul, add_mul]
    simp only [smul_mul_assoc]
    rw [smulRight_mul, smulRight_mul, smulRight_mul, smulRight_mul, map_sub, map_add, map_smul,
      map_smul, map_smul, trace_rank_one, trace_rank_one, hE.trace_two_der a c hH]
    change (2⁻¹ : ℝ) • -((finrank ℝ V + 2) / 24 * E.B a (H c)) +
      (4⁻¹ : ℝ) • E.B w (E.mul c (H a)) - (12⁻¹ : ℝ) • E.B a (E.mul c (H w)) = _
    rw [h0, map_zero, map_zero, ← E.assoc_form, mem_neg.1 hc, map_neg, LinearMap.neg_apply]
    simp only [smul_eq_mul]
    ring
  have t3 : trace ℝ V (E.L w * ((E.B c).smulRight a - (E.B a).smulRight c) * H) =
      -(2 * E.B (H a) c) := by
    rw [mul_sub, sub_mul, mul_smulRight, mul_smulRight, smulRight_mul, smulRight_mul, map_sub,
      trace_rank_one, trace_rank_one]
    change E.B c (H (E.mul w a)) - E.B a (H (E.mul w c)) = _
    rw [mem_neg.1 ha, mem_neg.1 hc, map_neg, map_neg, map_neg, map_neg, E.symm c, der_skew hH]
    ring
  have hs : E.B a (H c) = -E.B (H a) c := by rw [der_skew hH, neg_neg]
  have hs' : E.B c (H a) = E.B (H a) c := E.symm _ _
  rw [delta_eq, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, add_mul, sub_mul, mul_smul_comm,
    smul_mul_assoc, map_add, map_sub, map_smul, key ha hc, key hc ha, t3, hs, hs', smul_eq_mul]
  ring

end Idem

/-! ### The trace identity in dimension 26 -/

/-- In dimension 26 a derivation that kills `w` is a sum of inner derivations `D_{a,b}` with `a`,
`b` in the eigenspace of `L_w` for -1. -/
lemma IsCarrier.isotropy_eq_sum (hn : finrank ℝ V = 26) {w : V} (hw : IsIdem E w)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V} (hb : IsONB E b)
    {H : Module.End ℝ V} (hH : H ∈ E.kerDefect) (h0 : H w = 0) :
    H = ∑ i, E.delta (H (negProj E w (b i))) (negProj E w (b i)) := by
  have := hE.finite
  have hP := hw.negProj_isProj
  have hHn : ∀ y ∈ neg E w, H y ∈ neg E w := fun y hy => by
    have h := der_mul hE.nondeg hH w y
    rw [h0, map_zero, LinearMap.zero_apply, zero_add, mem_neg.1 hy, map_neg] at h
    rw [mem_neg, ← h]
  have hsym : ∀ x y, E.B (negProj E w x) y = E.B x (negProj E w y) := fun x y => by
    simp only [negProj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smulRight_apply, Module.End.one_apply, map_add, map_sub, map_smul, smul_eq_mul]
    change _ * (E.B x y - 2 * E.B (E.mul w x) y) + _ * (E.B w x * E.B w y) =
      _ * (E.B x y - 2 * E.B x (E.mul w y)) + _ * (E.B w y * E.B x w)
    rw [E.comm w x, E.assoc_form, E.symm x w]
    ring
  set K := ∑ i, E.delta (H (negProj E w (b i))) (negProj E w (b i)) with hK
  have hKd : K ∈ E.kerDefect := sum_mem fun i _ => delta_mem_kerDefect hE.nondeg _ _
  have hK0 : K w = 0 := by
    rw [hK, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => hw.delta_self (hHn _ (hP.map_mem _)) (hP.map_mem _)
  have hKn : ∀ y ∈ neg E w, K y = H y := fun y hy => by
    rw [hK, LinearMap.sum_apply]
    have h1 : ∀ i, E.delta (H (negProj E w (b i))) (negProj E w (b i)) y =
        (2⁻¹ : ℝ) • (E.B y (b i) • H (negProj E w (b i))) +
          (2⁻¹ : ℝ) • (E.B (H y) (b i) • negProj E w (b i)) := fun i => by
      rw [hw.delta_neg (hHn _ (hP.map_mem _)) (hP.map_mem _) hy, der_skew hH, hsym, hsym,
        hP.map_id y hy, hP.map_id (H y) (hHn y hy), E.symm (b i) y, E.symm (b i) (H y)]
      module
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, sum_form_map hb (negProj E w) (H y), hP.map_id _ (hHn y hy)]
    have h2 := sum_form_map hb (H ∘ₗ negProj E w) y
    simp only [LinearMap.comp_apply] at h2
    rw [h2, hP.map_id y hy]
    module
  obtain ⟨φ, h1, -, h2⟩ := hE.isotropy_idem hw
  have h3 : (⟨H, hH, fun x hx => by rw [hx, h0]⟩ : isotropy E {w}) =
      ⟨K, hKd, fun x hx => by rw [hx, hK0]⟩ := (h2 hn).1.1 (by
    refine Subtype.ext (LinearMap.ext fun y => Subtype.ext ?_)
    rw [h1, h1]
    exact (hKn y y.2).symm)
  exact congrArg Subtype.val h3

/-- **The trace identity.** For the carrier of dimension 26, `Tr(L_z A A') = 0` for all `z` and all
derivations `A`, `A'`. -/
theorem IsCarrier.trace_mul_der_der (hn : finrank ℝ V = 26) (z : V) {A A' : Module.End ℝ V}
    (hA : A ∈ E.kerDefect) (hA' : A' ∈ E.kerDefect) : trace ℝ V (E.L z * A * A') = 0 := by
  have := hE.finite
  have hn' : (finrank ℝ V : ℝ) = 26 := by rw [hn]; norm_num
  have swap : ∀ (z : V) {A A' : Module.End ℝ V}, A ∈ E.kerDefect → A' ∈ E.kerDefect →
      trace ℝ V (E.L z * A * A') = trace ℝ V (E.L z * A' * A) := fun z {A A'} hA hA' => by
    rw [trace_adjoint (β := E.B) E.symm hE.pos (T := E.L z * A * A') (T' := A' * A * E.L z)
      fun u v => by
        change E.B (E.mul z (A (A' u))) v = E.B u (A' (A (E.mul z v)))
        rw [E.comm, E.assoc_form, der_skew hA, der_skew hA', neg_neg], LinearMap.trace_mul_comm,
      ← mul_assoc]
  have idem : ∀ w, IsIdem E w → ∀ {A A' : Module.End ℝ V}, A ∈ E.kerDefect → A' ∈ E.kerDefect →
      trace ℝ V (E.L w * A * A') = 0 := fun w hw {A A'} hA hA' => by
    obtain ⟨b, hb⟩ := hE.exists_onb
    have half0 : ∀ {A A' : Module.End ℝ V}, A ∈ E.kerDefect → A' ∈ E.kerDefect →
        trace ℝ V (E.L w * E.delta w (A w) * A') = 0 := fun {A A'} hA hA' => by
      rw [hE.trace_idem_half hw (der_half hE.nondeg hA hw) hA', hn']; norm_num
    have split : ∀ {A : Module.End ℝ V}, A ∈ E.kerDefect → ∃ H ∈ E.kerDefect, H w = 0 ∧
        A = (-(4 / 9) : ℝ) • E.delta w (A w) + H := fun {A} hA => by
      refine ⟨A - (-(4 / 9) : ℝ) • E.delta w (A w), sub_mem hA (E.kerDefect.smul_mem _
        (delta_mem_kerDefect hE.nondeg _ _)), ?_, by abel⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hw.delta_half (der_half hE.nondeg hA hw)]
      module
    have reduce : ∀ {A A' : Module.End ℝ V}, A ∈ E.kerDefect → A' ∈ E.kerDefect → A w = 0 →
        A' w = 0 → trace ℝ V (E.L w * A * A') = 0 := fun {A A'} hA hA' h0 h0' => by
      have hAn : ∀ y ∈ neg E w, A y ∈ neg E w := fun y hy => by
        have h := der_mul hE.nondeg hA w y
        rw [h0, map_zero, LinearMap.zero_apply, zero_add, mem_neg.1 hy, map_neg] at h
        rw [mem_neg, ← h]
      rw [hE.isotropy_eq_sum hn hw hb hA h0, Finset.mul_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hE.trace_idem_neg hw (hAn _ (hw.negProj_isProj.map_mem _)) (hw.negProj_isProj.map_mem _)
        hA' h0', hn']
      norm_num
    obtain ⟨H, hH, h0, hAH⟩ := split hA
    obtain ⟨H', hH', h0', hAH'⟩ := split hA'
    rw [hAH, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_add, map_smul, half0 hA hA',
      smul_zero, zero_add, swap w hH hA', hAH', mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      map_add, map_smul, half0 hA' hH, smul_zero, zero_add, reduce hH' hH h0' h0]
  have hz : z ∈ Submodule.span ℝ {w | IsIdem E w} := by rw [hE.span_idem]; trivial
  induction hz using Submodule.span_induction with
  | mem w hw => exact idem w hw hA hA'
  | zero => rw [show E.L 0 = 0 from map_zero E.mul, zero_mul, zero_mul, map_zero]
  | add x y _ _ hx hy =>
    rw [show E.L (x + y) = E.L x + E.L y from map_add E.mul x y, add_mul, add_mul, map_add, hx, hy,
      add_zero]
  | smul r x _ hx =>
    rw [show E.L (r • x) = r • E.L x from map_smul E.mul r x, smul_mul_assoc, smul_mul_assoc,
      map_smul, hx, smul_zero]

/-- For the carrier of dimension 26, `Σ D_{A e_i, z * e_i} = 0` for every derivation `A` and every
`z`. This is the vanishing of the map `52 ⊗ 26 → 52` in question. -/
theorem IsCarrier.sum_delta_der (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ V} (hb : IsONB E b) (z : V) {A : Module.End ℝ V} (hA : A ∈ E.kerDefect) :
    ∑ i, E.delta (A (b i)) (E.mul z (b i)) = 0 := by
  have := hE.finite
  set S := ∑ i, E.delta (A (b i)) (E.mul z (b i)) with hS
  have hSd : S ∈ E.kerDefect := sum_mem fun i _ => delta_mem_kerDefect hE.nondeg _ _
  by_contra h0
  have h1 := trace_sq_neg (β := E.B) E.symm hE.pos (der_skew hSd) h0
  have h2 : trace ℝ V (S * S) = 0 := by
    have h5 : ∀ T : Module.End ℝ V, trace ℝ V (S * T) =
        ∑ i, trace ℝ V (E.delta (A (b i)) (E.mul z (b i)) * T) := fun T => by
      rw [hS, Finset.sum_mul, map_sum]
    rw [h5, Finset.sum_congr rfl fun i _ => hE.trace_delta_der _ _ hSd, ← Finset.mul_sum]
    have h3 := hE.trace_mul_der_der hn z hSd hA
    rw [hb.trace] at h3
    have h4 : ∀ i, E.B (S (A (b i))) (E.mul z (b i)) = E.B ((E.L z * S * A) (b i)) (b i) :=
      fun i => by
        change _ = E.B (E.mul z (S (A (b i)))) (b i)
        rw [E.comm z (S _), E.assoc_form]
    rw [Finset.sum_congr rfl fun i _ => h4 i, h3, mul_zero]
  linarith

end Real

end Albert27
