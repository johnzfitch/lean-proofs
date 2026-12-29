/-
"Identity-Protected Recency Transport", Section 3: the space `H²(a, b; E)`, Green's identity and
the solutions of `-u'' + ρ² u = f`.

The paper works on the interval `(0, L)`. Theorem 5.1 needs `(-L₁, L₂)`, so the interval is `(a, b)`
here. The fibre `E` is any finite-dimensional complex inner product space. For `E = ℂ` these are
the scalar statements of the paper.

`cosh (ρ t)` and `sinh (ρ t) / ρ` are the solutions of `u'' = ρ² u`. The second one is `t` for
`ρ = 0`, so that no value of the spectral parameter has to be excluded.
-/
import RecencyTransport.AbsCont
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space

namespace RecencyTransport

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The space `H²` and the boundary maps -/

/-- `u ∈ H²(a, b; E)`. The function `u` comes with its derivative `u'` on `[a, b]`, one-sided at the
ends. The derivative is absolutely continuous, and `u''`, which exists almost everywhere, is square
integrable. -/
structure H2 (a b : ℝ) (u u' : ℝ → E) : Prop where
  hasDeriv : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t
  ac : AbsolutelyContinuousOnInterval u' a b
  sq : MemLp (deriv u') 2 (iv a b)

/-- `S_max u = -u'' + α² u`. It is defined almost everywhere on `[a, b]`. -/
noncomputable def sch (α : ℝ) (u u' : ℝ → E) (t : ℝ) : E := -deriv u' t + (α : ℂ) ^ 2 • u t

/-- The space `ℂ² ⊗ E` of boundary values: pairs of vectors of `E`. For `E = ℂ` it is `ℂ²`. -/
abbrev Bd (E : Type*) [NormedAddCommGroup E] : Type _ := PiLp 2 fun _ : Fin 2 => E

/-- The pair `(x, y)` as an element of `ℂ² ⊗ E`. -/
def pair (x y : E) : Bd E := WithLp.toLp 2 ![x, y]

omit [InnerProductSpace ℂ E] in
@[simp] lemma pair_zero (x y : E) : pair x y 0 = x := rfl
omit [InnerProductSpace ℂ E] in
@[simp] lemma pair_one (x y : E) : pair x y 1 = y := rfl

omit [InnerProductSpace ℂ E] in
lemma pair_ext {p q : Bd E} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

lemma inner_bd (p q : Bd E) : inner ℂ p q = inner ℂ (p 0) (q 0) + inner ℂ (p 1) (q 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]

/-- `Γ₀ u = (u(a), u(b))`. -/
def bv0 (a b : ℝ) (u : ℝ → E) : Bd E := pair (u a) (u b)

/-- `Γ₁ u = (u'(a), -u'(b))`. -/
def bv1 (a b : ℝ) (u' : ℝ → E) : Bd E := pair (u' a) (-u' b)

variable [FiniteDimensional ℂ E] {a b : ℝ} {u u' v v' : ℝ → E}

/-- A function with a continuous derivative on `[a, b]` is absolutely continuous. -/
lemma ac_of_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hab : a ≤ b)
    {f f' : ℝ → F} (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ContinuousOn f' (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := C.toNNReal) ?_
  rw [uIcc_of_le hab]
  refine (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hf fun t ht => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC t ht).trans (Real.le_coe_toNNReal C)

lemma ac_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hab : a ≤ b)
    {f f' : ℝ → F} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    AbsolutelyContinuousOnInterval f a b :=
  ac_of_hasDerivWithinAt hab (fun t _ => (hf t).hasDerivWithinAt) hf'.continuousOn

/-- A continuous function on `[a, b]` that vanishes almost everywhere is zero. -/
lemma eqOn_zero_of_ae {F : Type*} [NormedAddCommGroup F] (hab : a < b) {f : ℝ → F}
    (hf : ContinuousOn f (Icc a b)) (h : ∀ᵐ t ∂iv a b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  have h1 : f =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne h1 hf continuousOn_const

omit [FiniteDimensional ℂ E] in
/-- The product of two square-integrable functions is integrable, and the integral is the inner
product of their classes. -/
lemma integrable_inner_of_memLp {f g : ℝ → E} (hf : MemLp f 2 (iv a b)) (hg : MemLp g 2 (iv a b)) :
    Integrable (fun t => (inner ℂ (f t) (g t) : ℂ)) (iv a b) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2]

omit [FiniteDimensional ℂ E] in
lemma inner_toLp {f g : ℝ → E} (hf : MemLp f 2 (iv a b)) (hg : MemLp g 2 (iv a b)) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ t, (inner ℂ (f t) (g t) : ℂ) ∂iv a b := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2]

lemma memLp_of_continuousOn {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {f : ℝ → F} (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (iv a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

namespace H2

omit [FiniteDimensional ℂ E] in
lemma continuousOn (h : H2 a b u u') : ContinuousOn u (Icc a b) :=
  fun t ht => (h.hasDeriv t ht).continuousWithinAt

omit [FiniteDimensional ℂ E] in
lemma continuousOn' (hab : a ≤ b) (h : H2 a b u u') : ContinuousOn u' (Icc a b) := by
  simpa [uIcc_of_le hab] using h.ac.continuousOn

omit [FiniteDimensional ℂ E] in
lemma ac_fun (hab : a ≤ b) (h : H2 a b u u') : AbsolutelyContinuousOnInterval u a b :=
  ac_of_hasDerivWithinAt hab h.hasDeriv (h.continuousOn' hab)

omit [FiniteDimensional ℂ E] in
lemma ae_hasDerivAt (h : H2 a b u u') : ∀ᵐ t ∂iv a b, HasDerivAt u (u' t) t := by
  filter_upwards [ae_iv_mem_Ioo a b] with t ht
  exact (h.hasDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma ae_hasDerivAt' (hab : a ≤ b) (h : H2 a b u u') :
    ∀ᵐ t ∂iv a b, HasDerivAt u' (deriv u' t) t := ac_hasDerivAt hab h.ac

lemma memLp (h : H2 a b u u') : MemLp u 2 (iv a b) := memLp_of_continuousOn h.continuousOn

lemma memLp_sch (h : H2 a b u u') (α : ℝ) : MemLp (sch α u u') 2 (iv a b) :=
  h.sq.neg.add (h.memLp.const_smul ((α : ℂ) ^ 2))

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
lemma _root_.RecencyTransport.iv_eq_zero (hab : b ≤ a) : iv a b = 0 := by
  rw [iv, Ioc_eq_empty (not_lt.2 hab), Measure.restrict_empty]

/-- `H²` is a linear space. -/
lemma add_smul (h : H2 a b u u') (h2 : H2 a b v v') (c : ℂ) :
    H2 a b (fun t => u t + c • v t) (fun t => u' t + c • v' t) where
  hasDeriv t ht := (h.hasDeriv t ht).add ((h2.hasDeriv t ht).const_smul c)
  ac := h.ac.add (h2.ac.const_smul c)
  sq := by
    rcases le_total b a with hab | hab
    · rw [iv_eq_zero hab]; exact memLp_measure_zero
    refine (h.sq.add (h2.sq.const_smul c)).ae_eq ?_
    filter_upwards [h.ae_hasDerivAt' hab, h2.ae_hasDerivAt' hab] with t h3 h4
    exact (h3.add (h4.const_smul c)).deriv.symm

lemma sch_add_smul (h : H2 a b u u') (h2 : H2 a b v v') (α : ℝ) (c : ℂ) :
    ∀ᵐ t ∂iv a b, sch α (fun t => u t + c • v t) (fun t => u' t + c • v' t) t =
      sch α u u' t + c • sch α v v' t := by
  rcases le_total b a with hab | hab
  · rw [iv_eq_zero hab]; simp
  filter_upwards [h.ae_hasDerivAt' hab, h2.ae_hasDerivAt' hab] with t h3 h4
  have := (h3.add (h4.const_smul c)).deriv
  simp only [sch]
  rw [show deriv (fun t => u' t + c • v' t) t = deriv u' t + c • deriv v' t from this]
  module

/-- A linear map of the fibre maps `H²` to `H²`. -/
lemma map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (hab : a ≤ b)
    (Q : E →L[ℂ] F) (h : H2 a b u u') :
    H2 a b (fun t => Q (u t)) (fun t => Q (u' t)) where
  hasDeriv t ht :=
    (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.hasDeriv t ht)
  ac := ac_clm (Q.restrictScalars ℝ) h.ac
  sq := by
    refine (Q.comp_memLp' h.sq).ae_eq ?_
    filter_upwards [ac_deriv_clm hab (Q.restrictScalars ℝ) h.ac] with t ht
    exact ht.symm

lemma sch_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (hab : a ≤ b)
    (Q : E →L[ℂ] F) (h : H2 a b u u') (α : ℝ) :
    ∀ᵐ t ∂iv a b, sch α (fun t => Q (u t)) (fun t => Q (u' t)) t = Q (sch α u u' t) := by
  filter_upwards [ac_deriv_clm hab (Q.restrictScalars ℝ) h.ac] with t ht
  have ht' : deriv (fun t => Q (u' t)) t = Q (deriv u' t) := ht
  simp only [sch, ht', map_add, map_neg, map_smul]

omit [FiniteDimensional ℂ E] in
/-- Two functions of `H²` that agree almost everywhere agree on `[a, b]`, with their
derivatives. -/
lemma ext (hab : a < b) (h : H2 a b u u') (h2 : H2 a b v v') (he : u =ᵐ[iv a b] v) :
    (∀ t ∈ Icc a b, u t = v t) ∧ (∀ t ∈ Icc a b, u' t = v' t) ∧
      ∀ α, sch α u u' =ᵐ[iv a b] sch α v v' := by
  have h1 : ∀ t ∈ Icc a b, u t = v t := fun t ht => sub_eq_zero.1 <|
    eqOn_zero_of_ae hab (h.continuousOn.sub h2.continuousOn)
      (he.mono fun t ht => by simp [ht]) t ht
  have h3 : ∀ t ∈ Icc a b, u' t = v' t := fun t ht =>
    (uniqueDiffOn_Icc hab t ht).eq_deriv _ (h.hasDeriv t ht)
      ((h2.hasDeriv t ht).congr h1 (h1 t ht))
  refine ⟨h1, h3, fun α => ?_⟩
  filter_upwards [ae_iv_mem_Ioo a b] with t ht
  have h4 : u' =ᶠ[nhds t] v' := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using h3 s hs
  rw [sch, sch, h4.deriv_eq, h1 t (Ioo_subset_Icc_self ht)]

end H2

/-- **Lemma 3.2**, Green's identity for the maximal operator:
`⟨S u, v⟩ - ⟨u, S v⟩ = ⟨Γ₁ u, Γ₀ v⟩ - ⟨Γ₀ u, Γ₁ v⟩`. -/
theorem H2.green (hab : a ≤ b) (h : H2 a b u u') (h2 : H2 a b v v') (α : ℝ) :
    ∫ t, inner ℂ (sch α u u' t) (v t) ∂iv a b - ∫ t, inner ℂ (u t) (sch α v v' t) ∂iv a b =
      inner ℂ (bv1 a b u') (bv0 a b v) - inner ℂ (bv0 a b u) (bv1 a b v') := by
  have e1 := ac_integral_inner hab h.ac (h2.ac_fun hab)
  have e2 := ac_integral_inner hab (h.ac_fun hab) h2.ac
  rw [← integral_sub (integrable_inner_of_memLp (h.memLp_sch α) h2.memLp)
    (integrable_inner_of_memLp h.memLp (h2.memLp_sch α))]
  have m' : MemLp u' 2 (iv a b) := memLp_of_continuousOn (h.continuousOn' hab)
  have m2' : MemLp v' 2 (iv a b) := memLp_of_continuousOn (h2.continuousOn' hab)
  have hd : deriv u =ᵐ[iv a b] u' := h.ae_hasDerivAt.mono fun t ht => ht.deriv
  have hd2 : deriv v =ᵐ[iv a b] v' := h2.ae_hasDerivAt.mono fun t ht => ht.deriv
  have i1 : Integrable (fun t => inner ℂ (u' t) (deriv v t) + inner ℂ (deriv u' t) (v t))
      (iv a b) :=
    (integrable_inner_of_memLp m' (m2'.ae_eq hd2.symm)).add
      (integrable_inner_of_memLp h.sq h2.memLp)
  have i2 : Integrable (fun t => inner ℂ (u t) (deriv v' t) + inner ℂ (deriv u t) (v' t))
      (iv a b) :=
    (integrable_inner_of_memLp h.memLp h2.sq).add
      (integrable_inner_of_memLp (m'.ae_eq hd.symm) m2')
  have e3 : ∫ t, (inner ℂ (sch α u u' t) (v t) - inner ℂ (u t) (sch α v v' t)) ∂iv a b =
      ∫ t, (inner ℂ (u t) (deriv v' t) + inner ℂ (deriv u t) (v' t)) ∂iv a b -
      ∫ t, (inner ℂ (u' t) (deriv v t) + inner ℂ (deriv u' t) (v t)) ∂iv a b := by
    rw [← integral_sub i2 i1]
    refine integral_congr_ae ?_
    filter_upwards [hd, hd2] with t h3 h4
    simp only [sch, h3, h4, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal]
    ring
  rw [e3, e1, e2]
  simp only [inner_bd, bv0, bv1, pair_zero, pair_one, inner_neg_left, inner_neg_right]
  ring

/-- **Lemma 3.2**, the boundary maps are onto: any values of `u` and `u'` at the two ends are
attained, by a cubic polynomial. -/
theorem H2.traces_surjective (hab : a < b) (p q : Bd E) :
    ∃ u u', H2 a b u u' ∧ bv0 a b u = p ∧ bv1 a b u' = q := by
  set L : ℂ := ((b - a : ℝ) : ℂ) with hL
  have hL0 : L ≠ 0 := by rw [hL]; exact_mod_cast (sub_pos.2 hab).ne'
  set c : E := (L ^ 2)⁻¹ • ((3 : ℂ) • (p 1 - p 0) - L • ((2 : ℂ) • q 0 - q 1)) with hc
  set d : E := (L ^ 3)⁻¹ • (-(2 : ℂ) • (p 1 - p 0) + L • (q 0 - q 1)) with hd
  set s : ℝ → ℂ := fun t => ((t - a : ℝ) : ℂ) with hs
  have ds : ∀ t, HasDerivAt s 1 t := fun t => ((hasDerivAt_id t).sub_const a).ofReal_comp
  have h1 : ∀ t, HasDerivAt (fun t => p 0 + s t • q 0 + s t ^ 2 • c + s t ^ 3 • d)
      (q 0 + (2 * s t) • c + (3 * s t ^ 2) • d) t := fun t => by
    have := ((((ds t).smul_const (q 0)).const_add (p 0)).add
      (((ds t).pow 2).smul_const c)).add (((ds t).pow 3).smul_const d)
    refine this.congr_deriv ?_
    simp
  have h2 : ∀ t, HasDerivAt (fun t => q 0 + (2 * s t) • c + (3 * s t ^ 2) • d)
      ((2 : ℂ) • c + (6 * s t) • d) t := fun t => by
    have := ((((ds t).const_mul 2).smul_const c).const_add (q 0)).add
      ((((ds t).pow 2).const_mul 3).smul_const d)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, mul_one, Nat.add_one_sub_one, pow_one]
    congr 2; ring
  have cs : Continuous s := Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
  refine ⟨_, _, ⟨fun t _ => (h1 t).hasDerivWithinAt, ac_of_hasDerivAt hab.le h2 (by fun_prop), ?_⟩,
    ?_, ?_⟩
  · rw [show deriv _ = _ from funext fun t => (h2 t).deriv]
    exact memLp_of_continuousOn (by fun_prop)
  · have hb : s b = L := rfl
    have ha : s a = 0 := by simp [hs]
    refine pair_ext ?_ ?_
    · simp [bv0, ha]
    · simp only [bv0, pair_one, hb, hc, hd]
      match_scalars <;> field_simp <;> ring
  · have hb : s b = L := rfl
    have ha : s a = 0 := by simp [hs]
    refine pair_ext ?_ ?_
    · simp [bv1, ha]
    · simp only [bv1, pair_one, hb, hc, hd]
      match_scalars <;> field_simp <;> ring

namespace H2

omit [FiniteDimensional ℂ E] in
/-- `-u'' + α² u` depends only on the class of `u` in `L²`. -/
lemma sch_congr (h : H2 a b u u') (h2 : H2 a b v v') (he : u =ᵐ[iv a b] v) (α : ℝ) :
    sch α u u' =ᵐ[iv a b] sch α v v' := by
  rcases lt_or_ge a b with hab | hab
  · exact (h.ext hab h2 he).2.2 α
  · rw [iv_eq_zero hab, ae_zero]; exact Filter.eventually_bot

end H2

end RecencyTransport
