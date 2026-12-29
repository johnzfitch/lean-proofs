/-
The hyperbolic space of a real inner product space `E`, for Proposition 5.1 of "A Mapping Calculus
for the Hyperbolic Atlas".

`Hyp E` is the sheet `{(t, x) : t² - ‖x‖² = 1, t > 0}` in `ℝ × E`, with the distance
`cosh d(p, q) = t_p t_q - ⟪x_p, x_q⟫`. For `E = ℝⁿ` this is `ℍⁿ_ℝ`, and for `E = ℓ²` it is the
completion that the proposition speaks of. The file proves the triangle inequality, that `Hyp E` is
homeomorphic to `E`, that it is complete if `E` is, and that a linear isometry `E → F` gives an
isometry `Hyp E → Hyp F`. For `E = ℝ²` the space is isometric to the upper half plane of Mathlib.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arcosh

namespace AtlasMapping

open Filter Topology Real
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The Lorentz form `t s - ⟪x, y⟫` on `ℝ × E`, which is `-Q`. -/
noncomputable def lor (u v : ℝ × E) : ℝ := u.1 * v.1 - ⟪u.2, v.2⟫

/-- The hyperbolic space of `E`: the sheet `t > 0` of `{t² - ‖x‖² = 1}`. -/
@[ext] structure Hyp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the coordinate `t` -/
  time : ℝ
  /-- the coordinate `x` -/
  space : E
  pos : 0 < time
  eq_one : time ^ 2 - ‖space‖ ^ 2 = 1

namespace Hyp

/-- The point as a vector of `ℝ × E`. -/
def vec (p : Hyp E) : ℝ × E := (p.time, p.space)

/-- The form `B(p, q) = t_p t_q - ⟪x_p, x_q⟫`. -/
noncomputable def B (p q : Hyp E) : ℝ := lor p.vec q.vec

theorem B_eq (p q : Hyp E) : B p q = p.time * q.time - ⟪p.space, q.space⟫ := rfl

theorem B_comm (p q : Hyp E) : B p q = B q p := by
  rw [B_eq, B_eq, real_inner_comm, mul_comm]

theorem time_sq (p : Hyp E) : p.time ^ 2 = 1 + ‖p.space‖ ^ 2 := by linarith [p.eq_one]

theorem B_self (p : Hyp E) : B p p = 1 := by
  rw [B_eq, real_inner_self_eq_norm_sq, ← p.eq_one]
  ring

/-- `‖x_p - x_q‖² = (t_p - t_q)² + 2 (B(p, q) - 1)`. -/
theorem norm_sub_sq (p q : Hyp E) :
    ‖p.space - q.space‖ ^ 2 = (p.time - q.time) ^ 2 + 2 * (B p q - 1) := by
  rw [norm_sub_sq_real, B_eq]
  linarith [p.eq_one, q.eq_one]

theorem one_le_B (p q : Hyp E) : 1 ≤ B p q := by
  have h1 : ⟪p.space, q.space⟫ ≤ ‖p.space‖ * ‖q.space‖ := real_inner_le_norm _ _
  have h2 : 1 + ‖p.space‖ * ‖q.space‖ ≤ p.time * q.time := by
    refine abs_le_of_sq_le_sq' ?_ (mul_pos p.pos q.pos).le |>.2
    rw [mul_pow, time_sq, time_sq]
    nlinarith [sq_nonneg (‖p.space‖ - ‖q.space‖)]
  rw [B_eq]
  linarith

theorem B_eq_one_iff (p q : Hyp E) : B p q = 1 ↔ p = q := by
  constructor
  · intro h
    have h1 := real_inner_mul_inner_self_le p.space q.space
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    have h2 : p.time * q.time = 1 + ⟪p.space, q.space⟫ := by rw [B_eq] at h; linarith
    have h3 : (p.time * q.time) ^ 2 = (1 + ⟪p.space, q.space⟫) ^ 2 := by rw [h2]
    rw [mul_pow, time_sq, time_sq] at h3
    have h4 : ‖p.space - q.space‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      nlinarith
    have h5 : p.space = q.space := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
    refine Hyp.ext ?_ h5
    have h6 : p.time ^ 2 = q.time ^ 2 := by rw [time_sq, time_sq, h5]
    exact (pow_left_inj₀ p.pos.le q.pos.le two_ne_zero).1 h6
  · rintro rfl
    exact B_self p

/-- On the orthogonal complement of a point `q` the Lorentz form is negative semidefinite. -/
theorem lor_self_nonpos (q : Hyp E) {w : ℝ × E} (hw : lor w q.vec = 0) : lor w w ≤ 0 := by
  have h1 : w.1 * q.time = ⟪w.2, q.space⟫ := by
    have : w.1 * q.time - ⟪w.2, q.space⟫ = 0 := hw
    linarith
  have h2 := real_inner_mul_inner_self_le w.2 q.space
  rw [← h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  have h3 := time_sq q
  have h4 : w.1 ^ 2 * q.time ^ 2 ≤ ‖w.2‖ ^ 2 * q.time ^ 2 := by
    nlinarith [sq_nonneg ‖w.2‖]
  have h5 := le_of_mul_le_mul_right h4 (pow_pos q.pos 2)
  rw [lor, real_inner_self_eq_norm_sq]
  nlinarith

theorem lor_add_smul (u v : ℝ × E) (s : ℝ) :
    lor (u + s • v) (u + s • v) = lor v v * (s * s) + 2 * lor u v * s + lor u u := by
  simp only [lor, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, smul_eq_mul, RCLike.conj_to_real,
    real_inner_comm u.2 v.2]
  ring

/-- The Cauchy–Schwarz inequality on the orthogonal complement of a point. -/
theorem lor_sq_le (q : Hyp E) {u v : ℝ × E} (hu : lor u q.vec = 0) (hv : lor v q.vec = 0) :
    lor u v ^ 2 ≤ lor u u * lor v v := by
  have h := discrim_le_zero (a := -lor v v) (b := -(2 * lor u v)) (c := -lor u u) fun s => by
    have h1 : lor (u + s • v) q.vec = 0 := by
      have : lor (u + s • v) q.vec = lor u q.vec + s * lor v q.vec := by
        simp only [lor, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, inner_add_left,
          inner_smul_left, smul_eq_mul, RCLike.conj_to_real]
        ring
      rw [this, hu, hv]
      ring
    have h2 := lor_self_nonpos q h1
    rw [lor_add_smul] at h2
    linarith
  rw [discrim] at h
  linarith

/-- The inequality behind the triangle inequality. -/
theorem B_le (p q r : Hyp E) :
    B p r ≤ B p q * B q r + √(B p q ^ 2 - 1) * √(B q r ^ 2 - 1) := by
  have hq := q.eq_one
  have hself : lor q.vec q.vec = 1 := B_self q
  have hsub (a b : ℝ × E) (s t : ℝ) : lor (a - s • q.vec) (b - t • q.vec) =
      lor a b - t * lor a q.vec - s * lor b q.vec + s * t := by
    have h1 : lor (a - s • q.vec) (b - t • q.vec) =
        lor a b - t * lor a q.vec - s * lor q.vec b + s * t * lor q.vec q.vec := by
      simp only [lor, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub, Prod.smul_snd, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, smul_eq_mul, RCLike.conj_to_real]
      ring
    have h2 : lor q.vec b = lor b q.vec := by rw [lor, lor, real_inner_comm, mul_comm]
    rw [h1, h2, hself, mul_one]
  have horth (a : Hyp E) : lor (a.vec - B a q • q.vec) q.vec = 0 := by
    have := hsub a.vec q.vec (B a q) 0
    rw [zero_smul, sub_zero, hself] at this
    rw [this, B]
    ring
  have h := lor_sq_le q (horth p) (horth r)
  rw [hsub, hsub, hsub] at h
  have e1 : lor p.vec p.vec = 1 := B_self p
  have e2 : lor r.vec r.vec = 1 := B_self r
  have e3 : lor p.vec q.vec = B p q := rfl
  have e4 : lor r.vec q.vec = B q r := B_comm r q
  have e5 : lor p.vec r.vec = B p r := rfl
  rw [B_comm r q, e1, e2, e3, e4, e5] at h
  have h1 : 0 ≤ B p q ^ 2 - 1 := by nlinarith [one_le_B p q]
  have h3 : B p r - B p q * B q r ≤ √((B p q ^ 2 - 1) * (B q r ^ 2 - 1)) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  rw [Real.sqrt_mul h1] at h3
  linarith

noncomputable instance : MetricSpace (Hyp E) where
  dist p q := arcosh (B p q)
  dist_self p := by rw [B_self, arcosh_zero]
  dist_comm p q := by rw [B_comm]
  dist_triangle p q r := by
    have h1 := arcosh_nonneg (one_le_B p q)
    have h2 := arcosh_nonneg (one_le_B q r)
    rw [← arcosh_cosh (add_nonneg h1 h2), arcosh_le_arcosh (by linarith [one_le_B p r])
      (cosh_pos _), cosh_add, cosh_arcosh (one_le_B p q), cosh_arcosh (one_le_B q r),
      sinh_arcosh (one_le_B p q), sinh_arcosh (one_le_B q r)]
    exact B_le p q r
  eq_of_dist_eq_zero {p q} h := (B_eq_one_iff p q).1 ((arcosh_eq_zero_iff (one_le_B p q)).1 h)

theorem dist_eq (p q : Hyp E) : dist p q = arcosh (B p q) := rfl

end Hyp

/-- `cosh d(p, q) = t_p t_q - ⟪x_p, x_q⟫`. -/
theorem Hyp.cosh_dist (p q : Hyp E) : cosh (dist p q) = p.time * q.time - ⟪p.space, q.space⟫ := by
  rw [dist_eq, cosh_arcosh (one_le_B p q), B_eq]

namespace Hyp

theorem isometry_iff {X : Type*} [PseudoMetricSpace X] {f : X → Hyp E} :
    Isometry f ↔ ∀ x y, B (f x) (f y) = cosh (dist x y) := by
  rw [isometry_iff_dist_eq]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [dist_eq]
  constructor
  · intro h
    rw [← h, cosh_arcosh (one_le_B _ _)]
  · intro h
    rw [h, arcosh_cosh dist_nonneg]

/-! ### Isometric embeddings -/

/-- The map `Hyp E → Hyp F` of a linear isometry `E → F`. -/
def map (f : E →ₗᵢ[ℝ] F) (p : Hyp E) : Hyp F :=
  ⟨p.time, f p.space, p.pos, by rw [f.norm_map, p.eq_one]⟩

theorem B_map (f : E →ₗᵢ[ℝ] F) (p q : Hyp E) : B (map f p) (map f q) = B p q := by
  rw [B_eq, B_eq]
  change _ - ⟪f p.space, f q.space⟫ = _
  rw [f.inner_map_map]
  rfl

end Hyp

/-- A linear isometry `E → F` gives an isometric embedding `Hyp E → Hyp F`. -/
theorem Hyp.map_isometry (f : E →ₗᵢ[ℝ] F) : Isometry (map f) :=
  isometry_iff.2 fun p q => by rw [B_map, dist_eq, cosh_arcosh (one_le_B p q)]

namespace Hyp

/-! ### The topology -/

/-- The point of `Hyp E` over `x`: `(√(1 + ‖x‖²), x)`. -/
noncomputable def ofSpace (x : E) : Hyp E :=
  ⟨√(1 + ‖x‖ ^ 2), x, by positivity, by rw [Real.sq_sqrt (by positivity)]; ring⟩

theorem ofSpace_space (p : Hyp E) : ofSpace p.space = p := by
  refine Hyp.ext ?_ rfl
  change √(1 + ‖p.space‖ ^ 2) = p.time
  rw [← time_sq, Real.sqrt_sq p.pos.le]

theorem map_ofSpace (f : E →ₗᵢ[ℝ] F) (x : E) : map f (ofSpace x) = ofSpace (f x) := by
  refine Hyp.ext ?_ rfl
  change √(1 + ‖x‖ ^ 2) = √(1 + ‖f x‖ ^ 2)
  rw [f.norm_map]

theorem tendsto_iff {α : Type*} {l : Filter α} {u : α → Hyp E} {p : Hyp E} :
    Tendsto u l (𝓝 p) ↔ Tendsto (fun a => B (u a) p) l (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  constructor
  · intro h
    have h1 := (continuous_cosh.tendsto 0).comp h
    rw [cosh_zero] at h1
    refine h1.congr fun a => ?_
    rw [Function.comp_apply, dist_eq, cosh_arcosh (one_le_B _ _)]
  · intro h
    have h1 : Tendsto (fun a => B (u a) p) l (𝓝[Set.Ici 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun a => one_le_B _ _⟩
    have h2 := (continuousOn_arcosh 1 (Set.mem_Ici.2 le_rfl)).tendsto.comp h1
    rw [arcosh_zero] at h2
    exact h2

theorem continuous_ofSpace : Continuous (ofSpace (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff]
  have h : Continuous fun y : E => √(1 + ‖y‖ ^ 2) * √(1 + ‖x‖ ^ 2) - ⟪y, x⟫ := by fun_prop
  have h1 := h.tendsto x
  have h2 : √(1 + ‖x‖ ^ 2) * √(1 + ‖x‖ ^ 2) - ⟪x, x⟫ = 1 := B_self (ofSpace x)
  rw [h2] at h1
  exact h1

/-- `t_p = B(p, o)` for the base point `o = (1, 0)`. -/
theorem time_eq (p : Hyp E) : p.time = cosh (dist p (ofSpace 0)) := by
  rw [cosh_dist]
  change _ = p.time * √(1 + ‖(0 : E)‖ ^ 2) - ⟪p.space, 0⟫
  simp

theorem continuous_time : Continuous (time (E := E)) := by
  have : time (E := E) = fun p => cosh (dist p (ofSpace 0)) := funext time_eq
  rw [this]
  fun_prop

theorem norm_sub_sq_dist (p q : Hyp E) :
    ‖p.space - q.space‖ ^ 2 = (p.time - q.time) ^ 2 + 2 * (cosh (dist p q) - 1) := by
  rw [norm_sub_sq, dist_eq, cosh_arcosh (one_le_B p q)]

theorem continuous_space : Continuous (space (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : Continuous fun q : Hyp E => √((q.time - p.time) ^ 2 + 2 * (cosh (dist q p) - 1)) := by
    have := continuous_time (E := E)
    fun_prop
  have h1 := h.tendsto p
  rw [dist_self, cosh_zero, sub_self, sub_self] at h1
  have h2 : (fun q : Hyp E => ‖q.space - p.space‖) =
      fun q => √((q.time - p.time) ^ 2 + 2 * (cosh (dist q p) - 1)) := by
    funext q
    rw [← norm_sub_sq_dist, Real.sqrt_sq (norm_nonneg _)]
  rw [h2]
  simpa using h1

/-- `Hyp E` is homeomorphic to `E` by `(t, x) ↦ x`. So the metric defines the usual topology. -/
noncomputable def homeo : E ≃ₜ Hyp E where
  toFun := ofSpace
  invFun := space
  left_inv _ := rfl
  right_inv := ofSpace_space
  continuous_toFun := continuous_ofSpace
  continuous_invFun := continuous_space

/-- If the range of `E → F` is dense, so is the range of `Hyp E → Hyp F`. -/
theorem denseRange_map (f : E →ₗᵢ[ℝ] F) (hf : DenseRange f) : DenseRange (map f) := by
  have h1 : DenseRange (ofSpace ∘ f) :=
    (homeo (E := F)).surjective.denseRange.comp hf continuous_ofSpace
  refine h1.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨ofSpace x, map_ofSpace f x⟩

/-- The hyperbolic space of a Hilbert space is complete. -/
instance [CompleteSpace E] : CompleteSpace (Hyp E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : CauchySeq fun n => dist (u n) (ofSpace 0) :=
    (uniformContinuous_id.dist uniformContinuous_const).comp_cauchySeq hu
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete h1
  have h2 : CauchySeq fun n => (u n).time := by
    have h3 := ((continuous_cosh.tendsto r).comp hr).cauchySeq
    have h4 : (fun n => (u n).time) = cosh ∘ fun n => dist (u n) (ofSpace 0) :=
      funext fun n => time_eq _
    rwa [h4]
  have h3 : CauchySeq fun n => (u n).space := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hu h2 ⊢
    have h4 : Tendsto (fun n : ℕ × ℕ => √(dist (u n.1).time (u n.2).time ^ 2 +
        2 * (cosh (dist (u n.1) (u n.2)) - 1))) atTop (𝓝 √(0 ^ 2 + 2 * (cosh 0 - 1))) :=
      (((h2.pow 2).add ((((continuous_cosh.tendsto 0).comp hu).sub_const 1).const_mul 2))).sqrt
    rw [cosh_zero, sub_self, mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_zero] at h4
    refine h4.congr fun n => ?_
    rw [Real.dist_eq, sq_abs, ← norm_sub_sq_dist, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h3
  refine ⟨ofSpace x, ?_⟩
  refine ((continuous_ofSpace.tendsto x).comp hx).congr fun n => ?_
  exact ofSpace_space _

/-! ### Reflections -/

/-- "The fixed locus of a reflection": the points of `Hyp E` with `⟪x, e⟫ = 0` are the fixed points
of the isometry `(t, x) ↦ (t, x - 2 ⟪x, e⟫ e)`, for a unit vector `e`. -/
theorem fixed_reflection {e : E} (p : Hyp E) :
    map ((ℝ ∙ e)ᗮ.reflection.toLinearIsometry) p = p ↔ ⟪e, p.space⟫ = 0 := by
  have h1 : map ((ℝ ∙ e)ᗮ.reflection.toLinearIsometry) p = p ↔
      (ℝ ∙ e)ᗮ.reflection p.space = p.space :=
    ⟨fun h => congrArg space h, fun h => Hyp.ext rfl h⟩
  rw [h1, Submodule.reflection_eq_self_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]

end Hyp

/-- "The geodesic symmetry at the base point" of Proposition 4.1. The isometry `(t, x) ↦ (t, -x)`,
which is `N1²`, fixes the base point `o = (1, 0)`, and `o` is the midpoint of `p` and its image. -/
theorem Hyp.geodesic_symmetry (p : Hyp E) :
    let σ : Hyp E → Hyp E := map (LinearIsometryEquiv.neg ℝ).toLinearIsometry
    σ (ofSpace 0) = ofSpace 0 ∧ dist (ofSpace 0) (σ p) = dist p (ofSpace 0) ∧
      dist p (σ p) = dist p (ofSpace 0) + dist (ofSpace 0) (σ p) := by
  intro σ
  have h0 : σ (ofSpace 0) = ofSpace 0 := by
    change map _ _ = _
    rw [map_ofSpace]
    congr 1
    exact map_zero _
  have h1 : dist (ofSpace 0) (σ p) = dist p (ofSpace 0) := by
    rw [dist_comm]
    conv_lhs => rw [← h0]
    exact (map_isometry _).dist_eq _ _
  refine ⟨h0, h1, ?_⟩
  have h2 : cosh (dist p (σ p)) = cosh (2 * dist p (ofSpace 0)) := by
    have h3 : (σ p).space = -p.space := rfl
    have h4 : (σ p).time = p.time := rfl
    rw [cosh_two_mul, sinh_sq, ← time_eq, cosh_dist, h3, h4, inner_neg_right,
      real_inner_self_eq_norm_sq]
    linarith [p.eq_one]
  rw [h1, ← two_mul]
  have h5 : 0 ≤ 2 * dist p (ofSpace 0) := by positivity
  rw [← arcosh_cosh dist_nonneg, h2, arcosh_cosh h5]

/-! ### Comparison with the upper half plane -/

section UpperHalfPlane

open UpperHalfPlane

/-- The point of `ℍ²` that belongs to `x + i y`:
`((x² + y² + 1) / 2y, (x / y, (x² + y² - 1) / 2y))`. -/
noncomputable def ofUpperHalfPlane (z : UpperHalfPlane) : Hyp (EuclideanSpace ℝ (Fin 2)) where
  time := (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)
  space := !₂[z.re / z.im, (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)]
  pos := by
    have := z.im_pos
    positivity
  eq_one := by
    have := z.im_pos.ne'
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-- The metric of `Hyp ℝ²` is the metric of curvature `-1` that Mathlib has on the upper half
plane. -/
theorem ofUpperHalfPlane_isometry : Isometry ofUpperHalfPlane := by
  rw [Hyp.isometry_iff]
  intro z w
  have hz := z.im_pos.ne'
  have hw := w.im_pos.ne'
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq_re_im, Real.sq_sqrt (by positivity), Hyp.B_eq,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [ofUpperHalfPlane, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring

theorem ofUpperHalfPlane_surjective : Function.Surjective ofUpperHalfPlane := by
  intro p
  have h := p.eq_one
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  set a := p.space 0
  set b := p.space 1
  have h1 : 0 < p.time - b :=
    sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 p.pos.le (by nlinarith [sq_nonneg a]))
  refine ⟨⟨⟨a / (p.time - b), 1 / (p.time - b)⟩, by positivity⟩, Hyp.ext ?_ ?_⟩
  · change ((a / (p.time - b)) ^ 2 + (1 / (p.time - b)) ^ 2 + 1) / (2 * (1 / (p.time - b))) = _
    field_simp
    linear_combination -h
  · ext i
    fin_cases i
    · change a / (p.time - b) / (1 / (p.time - b)) = a
      field_simp
    · change ((a / (p.time - b)) ^ 2 + (1 / (p.time - b)) ^ 2 - 1) / (2 * (1 / (p.time - b))) = b
      field_simp
      linear_combination -h

/-- `Hyp ℝ²` and the upper half plane of Mathlib are isometric. -/
noncomputable def upperHalfPlaneEquiv : UpperHalfPlane ≃ᵢ Hyp (EuclideanSpace ℝ (Fin 2)) :=
  IsometryEquiv.mk (Equiv.ofBijective ofUpperHalfPlane
    ⟨ofUpperHalfPlane_isometry.injective, ofUpperHalfPlane_surjective⟩) ofUpperHalfPlane_isometry

end UpperHalfPlane

end AtlasMapping
