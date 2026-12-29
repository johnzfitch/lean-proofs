/-
"The Substrate" (paper 06 of the shadow series), Section 4: scopes as nested intervals on the
imaginary axis, and the dilations.

* Definition 4.1 with equations (12) and (13): a scope with horizon `T_s` is a segment of the
  imaginary axis of hyperbolic length `T_s`, and larger horizons give larger segments. The paper has
  the present at `y = 1`, so its segment is `{iy : e^{-T_s} ≤ y ≤ 1}`. Here the smallest recency is
  `1`, and the segment is `{iy : 1 ≤ y ≤ e^{T_s}}`. The dilation by `e^{T_s}` carries the interval
  of the paper to this one, and `y ↦ 1/y` does so for all scopes at once and keeps the inclusions.
* Section 4.3 with equation (14): `(V_c u)(y) = c^{-(k-1)/2} u(y / c)` is a unitary map from
  `L²(X, dμ_k)` onto `L²(cX, dμ_k)` that carries `L_k` on `X` to `L_k` on `cX`, domains included.
  Two intervals of the same hyperbolic length have the same eigenvalues.
-/
import Substrate.Operator
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

namespace Substrate

open RecencyOperator Real Set MeasureTheory

/-! ### Definition 4.1 -/

/-- The point `iy` of the upper half-plane, `y > 0`. -/
noncomputable def axisPoint (y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨y * Complex.I, by simpa⟩

/-- The recency axis `{iy : y > 0}` in the upper half-plane. -/
def recencyAxis : Set UpperHalfPlane := {τ | ∃ y, ∃ hy : 0 < y, τ = axisPoint y hy}

/-- An interval of the recency axis as a segment `{iy : a ≤ y ≤ b}` in the upper half-plane. -/
def Interval.segment (X : Interval) : Set UpperHalfPlane :=
  {τ | ∃ y ∈ Icc X.a X.b, ∃ hy : 0 < y, τ = axisPoint y hy}

/-- **Definition 4.1.** The interval `[1, e^T]` of a scope with recency horizon `T > 0`. The paper
writes the scope as `[e^{-T}, 1]`, and the dilation by `e^T` carries that interval to this one. -/
noncomputable def scope (T : ℝ) (hT : 0 < T) : Interval :=
  ⟨1, exp T, one_pos, one_lt_exp_iff.2 hT⟩

/-- Equation (12), after the dilation by `e^{T_s}`: the segment is `{iy : 1 ≤ y ≤ e^{T_s}}`. -/
lemma mem_scope_segment {T : ℝ} (hT : 0 < T) {τ : UpperHalfPlane} :
    τ ∈ (scope T hT).segment ↔ ∃ y : ℝ, 1 ≤ y ∧ y ≤ exp T ∧ (τ : ℂ) = y * Complex.I := by
  constructor
  · rintro ⟨y, hy, hy0, rfl⟩
    exact ⟨y, hy.1, hy.2, rfl⟩
  · rintro ⟨y, h1, h2, h3⟩
    exact ⟨y, ⟨h1, h2⟩, one_pos.trans_le h1, UpperHalfPlane.ext h3⟩

/-- On the imaginary axis `t = log y` is the hyperbolic arc length: the distance of `iy` and `iy'`
is `|log y - log y'|`. -/
theorem dist_axisPoint {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    dist (axisPoint y hy) (axisPoint y' hy') = |log y - log y'| := by
  have h1 : ∀ (z : ℝ) (hz : 0 < z), (axisPoint z hz).re = 0 ∧ (axisPoint z hz).im = z := fun z hz =>
    ⟨by change (z * Complex.I).re = 0; simp, by change (z * Complex.I).im = z; simp⟩
  rw [UpperHalfPlane.dist_of_re_eq (by rw [(h1 _ _).1, (h1 _ _).1]), (h1 _ _).2, (h1 _ _).2,
    Real.dist_eq]

/-- The number `T = log (b / a)` is the hyperbolic distance of the ends of the segment. -/
theorem dist_ends (X : Interval) :
    dist (axisPoint X.a X.pos) (axisPoint X.b X.pos_b) = X.len := by
  rw [dist_axisPoint, abs_sub_comm, ← log_div X.pos_b.ne' X.pos.ne']
  exact abs_of_pos X.len_pos

/-- The scope with horizon `T` has hyperbolic length `T`. -/
@[simp] lemma len_scope {T : ℝ} (hT : 0 < T) : (scope T hT).len = T := by
  simp [scope, Interval.len]

lemma segment_subset {X Y : Interval} : X.segment ⊆ Y.segment ↔ X ≤ Y := by
  constructor
  · intro h y hy
    have hy0 : 0 < y := X.pos.trans_le hy.1
    obtain ⟨z, hz, hz0, h1⟩ := h ⟨y, hy, hy0, rfl⟩
    have h2 := congrArg UpperHalfPlane.im h1
    have h3 : ∀ (z : ℝ) (hz : 0 < z), (axisPoint z hz).im = z := fun z hz => by
      change (z * Complex.I).im = z; simp
    rw [h3, h3] at h2
    rw [h2]; exact hz
  · rintro h _ ⟨y, hy, hy0, rfl⟩
    exact ⟨y, h hy, hy0, rfl⟩

lemma scope_lt_scope {T T' : ℝ} (hT : 0 < T) (h : T < T') :
    scope T hT < scope T' (hT.trans h) := by
  refine lt_of_le_of_ne (Interval.le_iff.2 ⟨le_rfl, (exp_lt_exp.2 h).le⟩) fun h1 => ?_
  exact (exp_lt_exp.2 h).ne (congrArg Interval.b h1)

/-- **Definition 4.1, equation (13).** Horizons `T_layer < T_gen < T_sess < T_xsess` give strict
inclusions of the segments, all of them in the recency axis. -/
theorem scopes_nested {T₁ T₂ T₃ T₄ : ℝ} (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (h₃₄ : T₃ < T₄) :
    (scope T₁ h₁).segment ⊂ (scope T₂ (h₁.trans h₁₂)).segment ∧
      (scope T₂ (h₁.trans h₁₂)).segment ⊂ (scope T₃ ((h₁.trans h₁₂).trans h₂₃)).segment ∧
      (scope T₃ ((h₁.trans h₁₂).trans h₂₃)).segment ⊂
        (scope T₄ (((h₁.trans h₁₂).trans h₂₃).trans h₃₄)).segment ∧
      (scope T₄ (((h₁.trans h₁₂).trans h₂₃).trans h₃₄)).segment ⊂ recencyAxis := by
  have key : ∀ {X Y : Interval}, X < Y → X.segment ⊂ Y.segment := fun {X Y} h =>
    ⟨segment_subset.2 h.le, fun h1 => h.not_ge (segment_subset.1 h1)⟩
  refine ⟨key (scope_lt_scope _ h₁₂), key (scope_lt_scope _ h₂₃), key (scope_lt_scope _ h₃₄),
    ?_, fun h => ?_⟩
  · rintro _ ⟨y, -, hy0, rfl⟩
    exact ⟨y, hy0, rfl⟩
  · have h4 := ((h₁.trans h₁₂).trans h₂₃).trans h₃₄
    have h5 : (scope T₄ h4).segment ⊂ (scope (T₄ + 1) (h4.trans (lt_add_one _))).segment :=
      key (scope_lt_scope _ (lt_add_one _))
    refine h5.2 fun τ hτ => h ?_
    obtain ⟨y, -, hy0, rfl⟩ := hτ
    exact ⟨y, hy0, rfl⟩

/-! ### Dilations -/

/-- The dilated interval `cX = [ca, cb]`, `c > 0`. -/
def Interval.scale (X : Interval) (c : ℝ) (hc : 0 < c) : Interval :=
  ⟨c * X.a, c * X.b, mul_pos hc X.pos, mul_lt_mul_of_pos_left X.lt hc⟩

section

variable {k c : ℝ} {X : Interval} (hc : 0 < c)

@[simp] lemma len_scale : (X.scale c hc).len = X.len := by
  simp only [Interval.len, Interval.scale]
  rw [mul_div_mul_left _ _ hc.ne']

include hc in
lemma dilate_congr {f g : ℝ → ℝ} (h : f =ᵐ[mu k X] g) :
    dilate k c f =ᵐ[mu k (X.scale c hc)] dilate k c g := by
  refine ae_mu.2 ((liou_ae_iff (k := k) (X.scale c hc).pos (X.scale c hc).lt).1 ?_)
  have h1 := (liou_ae_iff (k := k) X.pos X.lt).2 (ae_mu.1 h)
  have h2 : log ((X.scale c hc).b / (X.scale c hc).a) = log (X.b / X.a) := len_scale hc
  rw [h2]
  change liou k (c * X.a) (dilate k c f) =ᵐ[_] liou k (c * X.a) (dilate k c g)
  rwa [liou_dilate hc X.pos, liou_dilate hc X.pos]

lemma memLp_scale {u : ℝ → ℝ} :
    MemLp (dilate k c u) 2 (mu k (X.scale c hc)) ↔ MemLp u 2 (mu k X) :=
  memLp_dilate hc X.pos X.lt

/-- `V_c` as a linear isometry. -/
noncomputable def dilateIsometry (k : ℝ) (X : Interval) :
    L2 k X →ₗᵢ[ℝ] L2 k (X.scale c hc) where
  toFun v := ((memLp_scale hc).2 (Lp.memLp v)).toLp (dilate k c v)
  map_add' v w := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    refine (dilate_congr hc (Lp.coeFn_add v w)).trans (.of_forall fun y => ?_)
    simp only [dilate, Pi.add_apply, mul_add]
  map_smul' r v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    refine (dilate_congr hc (Lp.coeFn_smul r v)).trans (.of_forall fun y => ?_)
    simp only [dilate, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' v := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change inner ℝ (((memLp_scale hc).2 (Lp.memLp v)).toLp (dilate k c v))
      (((memLp_scale hc).2 (Lp.memLp v)).toLp (dilate k c v)) = _
    rw [inner_eq, inner_eq, pip_congr ((memLp_scale hc).2 (Lp.memLp v)).coeFn_toLp
      ((memLp_scale hc).2 (Lp.memLp v)).coeFn_toLp]
    exact (RecencyOperator.dilation (k := k) hc X.pos X.lt).1 v v

/-- **Equation (14).** The dilation `(V_c u)(y) = c^{-(k-1)/2} u(y / c)` as a unitary map from
`L²(X, y^{k-2} dy)` onto `L²(cX, y^{k-2} dy)`. -/
noncomputable def V (k : ℝ) (X : Interval) : L2 k X ≃ₗᵢ[ℝ] L2 k (X.scale c hc) :=
  LinearIsometryEquiv.ofSurjective (dilateIsometry hc k X) fun w => by
    have hw : MemLp (dilate k c⁻¹ w) 2 (mu k X) := by
      refine (memLp_scale hc).1 ?_
      rw [dilate_inv hc]
      exact Lp.memLp w
    refine ⟨hw.toLp _, Lp.ext ?_⟩
    refine (((memLp_scale hc).2 (Lp.memLp (hw.toLp _))).coeFn_toLp).trans ?_
    exact (dilate_congr hc hw.coeFn_toLp).trans (.of_eq (dilate_inv hc _))

/-- The formula of equation (14). -/
theorem V_ae (v : L2 k X) :
    V hc k X v =ᵐ[mu k (X.scale c hc)] fun y => c ^ (-((k - 1) / 2)) * v (y / c) :=
  ((memLp_scale hc).2 (Lp.memLp v)).coeFn_toLp

lemma recencyDom_scale {u u' : ℝ → ℝ} :
    RecencyDom k (X.scale c hc).a (X.scale c hc).b (dilate k c u) (fun y => dilate k c u' y / c) ↔
      RecencyDom k X.a X.b u u' := (RecencyOperator.dilation (k := k) hc X.pos X.lt).2.1 u u'

lemma mem_domain_V {v : L2 k X} :
    V hc k X v ∈ (Lk k (X.scale c hc)).domain ↔ v ∈ (Lk k X).domain := by
  constructor
  · rintro ⟨w, w', h, he⟩
    have e1 : dilate k c (dilate k c⁻¹ w) = w := dilate_inv hc w
    have e2 : (fun y => dilate k c (fun z => c * dilate k c⁻¹ w' z) y / c) = w' := by
      funext y
      have h1 := congrFun (dilate_inv (k := k) hc w') y
      rw [← h1]
      simp only [dilate]
      field_simp
    refine ⟨dilate k c⁻¹ w, fun z => c * dilate k c⁻¹ w' z, (recencyDom_scale hc).1 ?_, ?_⟩
    · rw [e1, e2]; exact h
    · have h1 := (V_ae hc v).symm.trans he
      have h2 := dilate_congr (k := k) (X := (X.scale c hc)) (inv_pos.2 hc) h1
      have h3 : (X.scale c hc).scale c⁻¹ (inv_pos.2 hc) = X := by
        ext <;> simp only [Interval.scale] <;> field_simp
      rw [h3] at h2
      refine Filter.EventuallyEq.trans (.of_eq ?_) h2
      have h4 := dilate_inv (k := k) (inv_pos.2 hc) v
      rw [inv_inv] at h4
      exact h4.symm
  · rintro ⟨u, u', h, he⟩
    exact ⟨_, _, (recencyDom_scale hc).2 h, (V_ae hc v).trans (dilate_congr hc he)⟩

lemma Lk_V (v : (Lk k X).domain) (w : (Lk k (X.scale c hc)).domain)
    (h : (w : L2 k (X.scale c hc)) = V hc k X v) : Lk k (X.scale c hc) w = V hc k X (Lk k X v) := by
  obtain ⟨u, u', h1, h2⟩ := v.2
  have h3 : (w : L2 k (X.scale c hc)) =ᵐ[mu k (X.scale c hc)] dilate k c u := by
    rw [h]; exact (V_ae hc _).trans (dilate_congr hc h2)
  have h4 := Lk_ae w ((recencyDom_scale hc).2 h1) h3
  have h5 := (RecencyOperator.dilation (k := k) hc X.pos X.lt).2.2.1 u u' h1
  have h6 := (V_ae hc (Lk k X v)).trans (dilate_congr hc (Lk_ae v h1 h2))
  refine Lp.ext (h4.trans (Filter.EventuallyEq.trans ?_ h6.symm))
  exact (ae_mu (k := k) (X := X.scale c hc)).2 h5

/-- **Section 4.3, covariance under `A`.** `V_c` carries `L_k` on `X` to `L_k` on `cX`. It maps the
domain onto the domain, so it preserves the Neumann conditions, and `L_k V_c v = V_c L_k v`. -/
theorem dilation (k : ℝ) (X : Interval) :
    (∀ v, V hc k X v ∈ (Lk k (X.scale c hc)).domain ↔ v ∈ (Lk k X).domain) ∧
      ∀ v (h : v ∈ (Lk k X).domain) (h' : V hc k X v ∈ (Lk k (X.scale c hc)).domain),
        Lk k (X.scale c hc) ⟨V hc k X v, h'⟩ = V hc k X (Lk k X ⟨v, h⟩) := by
  exact ⟨fun v => mem_domain_V hc, fun v h h' => Lk_V hc ⟨v, h⟩ ⟨V hc k X v, h'⟩ rfl⟩

/-- Intervals of the same hyperbolic length are carried into each other by a dilation. -/
lemma exists_scale {X Y : Interval} (h : X.len = Y.len) :
    ∃ c, ∃ hc : 0 < c, Y = X.scale c hc := by
  have hX := X.pos
  have hY := Y.pos
  refine ⟨Y.a / X.a, div_pos hY hX, Interval.ext ?_ ?_⟩
  · simp only [Interval.scale]; field_simp
  · have h1 : X.b / X.a = Y.b / Y.a :=
      log_injOn_pos (div_pos X.pos_b hX) (div_pos Y.pos_b hY) h
    simp only [Interval.scale]
    rw [div_eq_div_iff hX.ne' hY.ne'] at h1
    field_simp
    linarith

/-- **Section 4.3.** "Intervals of the same hyperbolic length therefore have the same spectrum":
there is a unitary map that carries `L_k` on `X` to `L_k` on `Y`, and `λ_n(X) = λ_n(Y)` for
every `n`. -/
theorem same_length (k : ℝ) {X Y : Interval} (h : X.len = Y.len) :
    (∃ U : L2 k X ≃ₗᵢ[ℝ] L2 k Y, (∀ v, U v ∈ (Lk k Y).domain ↔ v ∈ (Lk k X).domain) ∧
      ∀ v (h : v ∈ (Lk k X).domain) (h' : U v ∈ (Lk k Y).domain),
        Lk k Y ⟨U v, h'⟩ = U (Lk k X ⟨v, h⟩)) ∧ eigval k X = eigval k Y := by
  refine ⟨?_, by rw [eigval_eq_lam, eigval_eq_lam, h]⟩
  obtain ⟨c, hc, rfl⟩ := exists_scale h
  exact ⟨V hc k X, dilation hc k X⟩

end

end Substrate
