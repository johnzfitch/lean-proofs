/-
"The Weight-Four Datum", Theorem H.2: for linearly independent `a, b, c` in `V`, `𝒪(a, b, c)` is not
zero and at least one eighth of `‖𝒪(a, b, c)‖²` lies in the **273**. The bound is attained, and no
`a ∧ b ∧ c ≠ 0` lies in the sum of the channels **1053** and **1274** of `Λ³V`.

As in the paper, `a` is chosen on the unit sphere of the span so that `T(a ∘ a, a)` is maximal
(`exists_good_basis`), the triple is moved into the good frame (`exists_frame`), and `M₀ - 2 M₁` is
estimated there (`moments_nonneg`).
-/
import WeightFourDatum.Frame
import WeightFourDatum.Domain
import WeightFourDatum.Witness
import WeightFourDatum.UnitOctonions
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace WeightFourDatum

noncomputable section

open Albert
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### A good basis of the span -/

lemma continuous_mul_self : Continuous fun x : Albert => x * x := by
  let C : Albert →L[ℝ] Albert →L[ℝ] Albert := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (L : Albert →ₗ[ℝ] Module.End ℝ Albert))
  have h : (fun x : Albert => x * x) = fun x => C x x := rfl
  rw [h]
  fun_prop

/-- At a maximum `x` of `T(x ∘ x, x)` on a unit sphere the derivative in the directions
orthogonal to `x` is zero. -/
lemma inner_sq_eq_zero {x y : Albert}
    (hmax : ∀ s t : ℝ, s ^ 2 + t ^ 2 = 1 →
      (inner ℝ ((s • x + t • y) * (s • x + t • y)) (s • x + t • y) : ℝ) ≤ inner ℝ (x * x) x) :
    (inner ℝ (x * x) y : ℝ) = 0 := by
  let f : ℝ → ℝ := fun θ => Real.cos θ ^ 3 * inner ℝ (x * x) x +
    3 * (Real.cos θ ^ 2 * Real.sin θ * inner ℝ (x * x) y) +
    3 * (Real.cos θ * Real.sin θ ^ 2 * inner ℝ (y * y) x) + Real.sin θ ^ 3 * inner ℝ (y * y) y
  have hf : ∀ θ, f θ = inner ℝ
      ((Real.cos θ • x + Real.sin θ • y) * (Real.cos θ • x + Real.sin θ • y))
      (Real.cos θ • x + Real.sin θ • y) := fun θ => by
    have h1 : (inner ℝ (x * y) x : ℝ) = inner ℝ (x * x) y := by
      rw [inner_mul x y x, real_inner_comm]
    have h2 : (inner ℝ (x * y) y : ℝ) = inner ℝ (y * y) x := by
      rw [mul_comm x y, inner_mul y x y, real_inner_comm]
    simp only [f, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm y x, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2]
    ring
  have hm : IsLocalMax f 0 := Filter.Eventually.of_forall fun θ => by
    rw [hf θ, hf 0]
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    exact hmax _ _ (Real.cos_sq_add_sin_sq θ)
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have hd := ((((hc.pow 3).mul_const (inner ℝ (x * x) x : ℝ)).add
    ((((hc.pow 2).mul hs).mul_const (inner ℝ (x * x) y : ℝ)).const_mul 3)).add
    (((hc.mul (hs.pow 2)).mul_const (inner ℝ (y * y) x : ℝ)).const_mul 3)).add
    ((hs.pow 3).mul_const (inner ℝ (y * y) y : ℝ))
  have h0 := hm.hasDerivAt_eq_zero hd
  simpa using h0

/-- Two alternating maps in three variables on a 3-dimensional space differ by a factor. -/
lemma alternating_eq_smul {P M : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup M]
    [Module ℝ M] (F : P [⋀^Fin 3]→ₗ[ℝ] M) (e : Module.Basis (Fin 3) ℝ P) (v : Fin 3 → P) :
    F v = e.det v • F e := by
  have h : F = (LinearMap.toSpanSingleton ℝ M (F e)).compAlternatingMap e.det :=
    Module.Basis.ext_alternating e fun v hv => by
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
      have h1 : (fun i => e (v i)) = e ∘ σ := rfl
      rw [h1, LinearMap.compAlternatingMap_apply, AlternatingMap.map_perm, AlternatingMap.map_perm,
        Module.Basis.det_self]
      simp
  conv_lhs => rw [h]
  rfl

/-- A linearly independent triple spans a space with an orthonormal basis `e` such that
`T(e₀ ∘ e₀, e₁) = T(e₀ ∘ e₀, e₂) = 0`, and `a ∧ b ∧ c` is a multiple of `e₀ ∧ e₁ ∧ e₂`. -/
theorem exists_good_basis {a b c : V} (h : LinearIndependent ℝ ![a, b, c]) :
    ∃ (e : Fin 3 → V) (r : ℝ), r ≠ 0 ∧ Orthonormal ℝ e ∧
      (inner ℝ ((e 0 : Albert) * e 0) (e 1 : Albert) : ℝ) = 0 ∧
      (inner ℝ ((e 0 : Albert) * e 0) (e 2 : Albert) : ℝ) = 0 ∧
      wedge a b c = r • wedge (e 0) (e 1) (e 2) := by
  let P : Submodule ℝ V := Submodule.span ℝ (Set.range ![a, b, c])
  let B : Module.Basis (Fin 3) ℝ P := Module.Basis.span h
  have hP : finrank ℝ P = Fintype.card (Fin 3) := Module.finrank_eq_card_basis B
  have : Nontrivial P := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hP]; simp)
  let f : P → ℝ := fun x => inner ℝ (((x : V) : Albert) * (x : V)) ((x : V) : Albert)
  have hf : Continuous f := by
    have h1 : Continuous fun x : P => ((x : V) : Albert) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_mul_self.comp h1).inner h1
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : P) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hf.continuousOn
  have hx1 : ‖x‖ = 1 := by simpa using hx
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hP
    (v := fun _ => x) (s := {0}) (by
      refine ⟨fun _ => hx1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩)
  have he0 : e 0 = x := he 0 rfl
  have key : ∀ i, i ≠ 0 →
      (inner ℝ (((e 0 : V) : Albert) * (e 0 : V)) ((e i : V) : Albert) : ℝ) = 0 := fun i hi => by
    refine inner_sq_eq_zero fun s t hst => ?_
    have h1 : s • e 0 + t • e i ∈ Metric.sphere (0 : P) 1 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_self_eq_one, e.orthonormal.2 hi, e.orthonormal.2 (Ne.symm hi)]
      linarith
    have h2 := hmax h1
    rw [he0]
    rw [he0] at h2
    exact h2
  let F : P [⋀^Fin 3]→ₗ[ℝ] ⋀[ℝ]^3 V := (exteriorPower.ιMulti ℝ 3).compLinearMap P.subtype
  refine ⟨fun i => e i, e.toBasis.det B, (e.toBasis.isUnit_det B).ne_zero,
    e.orthonormal.comp_linearIsometry P.subtypeₗᵢ, key 1 (by decide), key 2 (by decide), ?_⟩
  have h1 := alternating_eq_smul F e.toBasis B
  have h2 : F B = wedge a b c := congrArg (exteriorPower.ιMulti ℝ 3) (funext fun i => by
    have : ((B i : P) : V) = ![a, b, c] i := Module.Basis.coe_span_apply h i
    exact this)
  have h3 : F e.toBasis = wedge (e 0) (e 1) (e 2) :=
    congrArg (exteriorPower.ιMulti ℝ 3) (funext fun i => by
      change ((e.toBasis i : P) : V) = _
      rw [e.coe_toBasis]; fin_cases i <;> rfl)
  rw [← h2, h1, h3]

/-! ### Theorem H.2 -/

lemma off_eq {x : Fin 3 → Oct} {k : Fin 3} (h : ∀ i, i ≠ k → x i = 0) :
    Albert.mk 0 x = off k (x k) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change x i = (off k (x k)).o i
  rw [off_o]
  rcases eq_or_ne i k with rfl | hi
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hi, h i hi]

lemma curv_off (k : Fin 3) (v w : Oct) :
    curv (off k v) (off k w) = 2 * (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2) := by
  have ne : k + 1 ≠ k + 2 := (ne_three k).2.2
  have h : (inner ℝ (E (k + 1) + E (k + 2)) (E (k + 1) + E (k + 2)) : ℝ) = 2 := by
    simp only [inner_add_left, inner_add_right, inner_E_E, ite_true, ne, ne.symm, ite_false]
    norm_num
  rw [curv, off_mul_off_self, off_mul_off_self, off_mul_off_self]
  simp only [real_inner_smul_left, real_inner_smul_right, h]
  ring

/-- In the good frame the three derivations are not all zero. -/
lemma frame_ne_zero {α : Fin 3 → ℝ} {x y : Fin 3 → Oct} (hα : α 0 + α 1 + α 2 = 0)
    (ha : diag α ≠ 0) (hb : (inner ℝ (Albert.mk 0 x) (Albert.mk 0 x) : ℝ) = 1)
    (hc : (inner ℝ (Albert.mk 0 y) (Albert.mk 0 y) : ℝ) = 1)
    (hbc : (inner ℝ (Albert.mk 0 x) (Albert.mk 0 y) : ℝ) = 0)
    (h1 : dd (diag α) (Albert.mk 0 x) = 0) (h2 : dd (diag α) (Albert.mk 0 y) = 0)
    (h3 : dd (Albert.mk 0 x) (Albert.mk 0 y) = 0) : False := by
  have hz : ∀ z : Fin 3 → Oct, dd (diag α) (Albert.mk 0 z) = 0 → ∀ i, del α i = 0 ∨ z i = 0 :=
    fun z hz i => by
      have h := congrArg (fun u : Albert => u.o i) (ev_diag_self α z)
      rw [hz, map_zero, LinearMap.zero_apply] at h
      have h' : (-(del α i ^ 2)) • z i = 0 := h.symm
      rcases smul_eq_zero.1 h' with h' | h'
      · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 (neg_eq_zero.1 h'))
      · exact Or.inr h'
  obtain ⟨k, hk⟩ : ∃ k, ∀ i, i ≠ k → del α i ≠ 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨i, -, hi⟩ := hne 0
    obtain ⟨j, hj, hj'⟩ := hne i
    refine ha ?_
    have hs : ∀ l, α l + α (l + 1) + α (l + 2) = 0 := fun l => by
      rw [← hα, ← Fin.sum_univ_three, sum_three l]
    have hd : ∀ l, del α l = 0 → del α (l + 1) = 0 → α = 0 := fun l e1 e2 => by
      simp only [del, add_one_one, add_one_two] at e1 e2
      have e3 := hs l
      funext m
      obtain rfl | rfl | rfl := cases_three m l
      · change _ = (0 : ℝ); linarith
      · change _ = (0 : ℝ); linarith
      · change _ = (0 : ℝ); linarith
    have : α = 0 := by
      obtain rfl | rfl | rfl := cases_three j i
      · exact absurd rfl hj
      · exact hd i hi hj'
      · refine hd (i + 2) hj' ?_
        rw [add_two_one]; exact hi
    rw [this, map_zero]
  rw [off_eq fun i hi => (hz x h1 i).resolve_left (hk i hi)] at hb hbc h3
  rw [off_eq fun i hi => (hz y h2 i).resolve_left (hk i hi)] at hc hbc h3
  have h4 := inner_dd_self (off k (x k)) (off k (y k))
  rw [h3, inner_zero_left, curv_off] at h4
  rw [inner_off_off, ite_eq_left rfl] at hb hc hbc
  have h5 : (inner ℝ (x k) (x k) : ℝ) = 1 / 2 := by linarith
  have h6 : (inner ℝ (y k) (y k) : ℝ) = 1 / 2 := by linarith
  have h7 : (inner ℝ (x k) (y k) : ℝ) = 0 := by linarith
  rw [h5, h6, h7] at h4
  norm_num at h4

/-- Theorem H.2 for the good basis. -/
lemma eighth_frame {e : Fin 3 → V} (he : Orthonormal ℝ e)
    (h1 : (inner ℝ ((e 0 : Albert) * e 0) (e 1 : Albert) : ℝ) = 0)
    (h2 : (inner ℝ ((e 0 : Albert) * e 0) (e 2 : Albert) : ℝ) = 0) :
    Ob (e 0) (e 1) (e 2) ≠ 0 ∧ 0 ≤ ‖Ob (e 0) (e 1) (e 2)‖ ^ 2 -
      2 * inner ℝ (Ob (e 0) (e 1) (e 2)) (cross (Ob (e 0) (e 1) (e 2))) := by
  have n : ∀ i, (inner ℝ (e i) (e i) : ℝ) = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, he.1 i, one_pow]
  have n0 : ((e 0 : V) : Albert) ≠ 0 := fun h => by
    have h' : e 0 = 0 := Subtype.ext h
    have := n 0
    rw [h', inner_zero_left] at this
    exact zero_ne_one this
  have o : ∀ i j, i ≠ j → (inner ℝ (e i) (e j) : ℝ) = 0 := fun i j h => he.2 h
  obtain ⟨g, hg, α, x, y, hα, ga, gb, gc⟩ := exists_frame n0 (V.tr_eq _) (V.tr_eq _) (V.tr_eq _)
    (o 0 1 (by decide)) (o 0 2 (by decide)) h1 h2
  constructor
  · intro h0
    have h3 := norm_Ob_sq (e 0) (e 1) (e 2)
    rw [h0, norm_zero, n, n, n, o 2 0 (by decide), o 0 1 (by decide), o 1 2 (by decide)] at h3
    have p : ∀ X : f4, 0 ≤ (inner ℝ X X : ℝ) := fun X => real_inner_self_nonneg
    have q1 := p (dd (e 0 : Albert) (e 1))
    have q2 := p (dd (e 1 : Albert) (e 2))
    have q3 := p (dd (e 2 : Albert) (e 0))
    have key : ∀ u v u' v' : Albert, g u = u' → g v = v' →
        (inner ℝ (dd u v) (dd u v) : ℝ) = 0 → dd u' v' = 0 := by
      rintro u v _ _ rfl rfl h
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_dd_self, curv, ← hg.map_mul, ← hg.map_mul,
        ← hg.map_mul, hg.inner_map, hg.inner_map, ← curv, ← inner_dd_self]
      exact h
    refine frame_ne_zero hα ?_ ?_ ?_ ?_ (key _ _ _ _ ga gb (by linarith))
      (by rw [dd_swap (Albert.mk 0 y) (diag α), key _ _ _ _ gc ga (by linarith), neg_zero])
      (key _ _ _ _ gb gc (by linarith))
    · rw [← ga]; exact fun h => n0 (hg.injective (by rw [h, map_zero]))
    · rw [← gb, hg.inner_map]; exact n 1
    · rw [← gc, hg.inner_map]; exact n 2
    · rw [← gb, ← gc, hg.inner_map]; exact o 1 2 (by decide)
  · rw [norm_Ob_eq, moment_Ob_eq, ← M0A_map hg, ← M1A_map hg, ga, gb, gc]
    exact moments_nonneg α x y hα

/-- Theorem H.2: let `a, b, c` in `V` be linearly independent. Then `𝒪(a, b, c) ≠ 0`, the moments
satisfy `η = M₁/M₀ ≤ ½`, and `w₂₇₃ ≥ M₀/8`. -/
theorem eighth (a b c : V) (h : LinearIndependent ℝ ![a, b, c]) :
    Ob a b c ≠ 0 ∧ inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2 ≤ 1 / 2 ∧
      1 / 8 * ‖Ob a b c‖ ^ 2 ≤ w273 (Ob a b c) := by
  obtain ⟨e, r, hr, he, h1, h2, h3⟩ := exists_good_basis h
  obtain ⟨h4, h5⟩ := eighth_frame he h1 h2
  have h6 : Ob a b c = r • Ob (e 0) (e 1) (e 2) := by
    rw [← ObL_wedge, h3, map_smul, ObL_wedge]
  have h7 : Ob a b c ≠ 0 := by rw [h6]; exact smul_ne_zero hr h4
  have h8 : 0 < ‖Ob a b c‖ ^ 2 := by positivity
  have h9 : 0 ≤ ‖Ob a b c‖ ^ 2 - 2 * inner ℝ (Ob a b c) (cross (Ob a b c)) := by
    rw [h6, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    have := mul_nonneg (sq_nonneg r) h5
    linarith
  have h10 : inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ h8]; linarith
  refine ⟨h7, h10, ?_⟩
  have h11 := (weights_Ob a b c h7).1
  rw [div_eq_iff h8.ne'] at h11
  rw [h11]
  refine mul_le_mul_of_nonneg_right ?_ h8.le
  linarith

/-- The equivalence in Theorem H.2: `η ≤ ½` if and only if `w₂₇₃ ≥ M₀/8`. -/
theorem eighth_iff (a b c : V) (h : Ob a b c ≠ 0) :
    inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2 ≤ 1 / 2 ↔
      1 / 8 * ‖Ob a b c‖ ^ 2 ≤ w273 (Ob a b c) := by
  have h8 : 0 < ‖Ob a b c‖ ^ 2 := by positivity
  have h11 := (weights_Ob a b c h).1
  rw [← le_div_iff₀ h8, h11]
  constructor <;> intro h' <;> linarith

/-- Theorem H.2, last statement: no `a ∧ b ∧ c` with linearly independent `a, b, c` lies in the sum
of the channels **1053** and **1274** of `Λ³V`. -/
theorem grassmannian (a b c : V) (h : LinearIndependent ℝ ![a, b, c]) :
    wedge a b c ∉ La1053 ⊔ La1274 := by
  intro hm
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hm
  rw [← ker_ObL, LinearMap.mem_ker] at hv
  have h1 : Ob a b c ∈ Ch1053 := by
    rw [← ObL_wedge, ← huv, map_add, hv, add_zero, ← map_ObL_channels.2.1]
    exact ⟨u, hu, rfl⟩
  have h2 : Pi273 (Ob a b c) = 0 := by
    have := isProj_Pi1053.map_id _ h1
    rw [← this, ← Module.End.mul_apply, projectors.2.2.2.2.2.2.2.2.1, LinearMap.zero_apply]
  obtain ⟨h3, -, h4⟩ := eighth a b c h
  rw [w273, h2, norm_zero] at h4
  have h5 : 0 < ‖Ob a b c‖ ^ 2 := by positivity
  linarith

/-! ### Sharpness -/

/-- The unit octonion used for the sharp triple. -/
def uo : Oct := Oct.u 1

/-- `a = diag(1, 1, -2)`. -/
def sa : V := ⟨diag ![1, 1, -2], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp; norm_num⟩

/-- `b` with zero diagonal and the entries `1, 1, 2`. -/
def sb : V := ⟨Albert.mk 0 ![1, 1, (2 : ℝ) • 1], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

/-- `c` with zero diagonal and the entries `u, u, 2u`. -/
def sc : V := ⟨Albert.mk 0 ![uo, uo, (2 : ℝ) • uo], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

lemma Oct.u_zero : Oct.u 0 = 1 := rfl

lemma sharp_moments : M0A sa sb sc = 2 * M1A sa sb sc := by
  have h := formula_seven ![1, 1, -2] ![1, 1, (2 : ℝ) • 1] ![uo, uo, (2 : ℝ) • uo] (by
    simp; norm_num)
  have hu : (inner ℝ uo uo : ℝ) = 1 := by rw [uo, Oct.inner_u_u]; simp
  have h1u : (inner ℝ (1 : Oct) uo : ℝ) = 0 := by
    have h1 : (1 : Oct) = Oct.u 0 := Oct.u_zero.symm
    rw [h1, uo, Oct.inner_u_u]; simp
  have h1 := Oct.inner_one_one
  simp only [Fin.sum_univ_three, del, nsq, sip, zip, zero_add, Fin.isValue,
    show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl, Matrix.cons_val,
    real_inner_smul_left, real_inner_smul_right, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, hu, h1u, h1] at h
  norm_num at h
  exact sub_eq_zero.1 h

/-- Theorem H.2, sharpness: for the linearly independent triple `a = diag(1, 1, -2)`, `b` with the
entries `1, 1, 2` and `c = b u` one has `M₀ = 2 M₁`, that is `w₂₇₃ = M₀/8`. -/
theorem eighth_sharp : LinearIndependent ℝ ![sa, sb, sc] ∧
    ‖Ob sa sb sc‖ ^ 2 = 2 * inner ℝ (Ob sa sb sc) (cross (Ob sa sb sc)) ∧
    w273 (Ob sa sb sc) = 1 / 8 * ‖Ob sa sb sc‖ ^ 2 := by
  have h1 : LinearIndependent ℝ ![sa, sb, sc] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hg' : g 0 • (sa : Albert) + g 1 • (sb : Albert) + g 2 • (sc : Albert) = 0 :=
      congrArg Subtype.val hg
    have e1 : g 0 * 1 + g 1 * 0 + g 2 * 0 = 0 := congrArg (fun x : Albert => x.d 0) hg'
    have e2 : g 0 • (0 : Oct) + g 1 • (1 : Oct) + g 2 • uo = 0 :=
      congrArg (fun x : Albert => x.o 0) hg'
    have e3 := congrArg (fun x : Oct => (inner ℝ (Oct.u 0) x : ℝ)) e2
    have e4 := congrArg (fun x : Oct => (inner ℝ uo x : ℝ)) e2
    rw [uo, ← Oct.u_zero] at e3 e4
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      Oct.inner_u_u] at e3 e4
    norm_num at e1 e3 e4
    intro i
    fin_cases i
    · exact e1
    · exact e3
    · exact e4
  have h2 : ‖Ob sa sb sc‖ ^ 2 = 2 * inner ℝ (Ob sa sb sc) (cross (Ob sa sb sc)) := by
    rw [norm_Ob_eq, moment_Ob_eq, sharp_moments]
  refine ⟨h1, h2, ?_⟩
  have h3 := (eighth _ _ _ h1).1
  have h8 : 0 < ‖Ob sa sb sc‖ ^ 2 := by positivity
  have h4 := (weights_Ob _ _ _ h3).1
  have h5 : inner ℝ (Ob sa sb sc) (cross (Ob sa sb sc)) / ‖Ob sa sb sc‖ ^ 2 = 1 / 2 := by
    rw [div_eq_iff h8.ne']; linarith
  rw [h5, div_eq_iff h8.ne'] at h4
  rw [h4]; norm_num

/-! ### The witness in the channels of `Λ³V` -/

lemma inner_Om_comm (x y : ⋀[ℝ]^3 V) : (inner ℝ x (Om y) : ℝ) = inner ℝ y (Om x) := by
  have h : ∀ x y : ⋀[ℝ]^3 V, (inner ℝ x (Om y) : ℝ) = -4 * inner ℝ (ObL x) (ObL y) :=
    fun x y => by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, adjoint_ObL_comp,
        LinearMap.smul_apply, real_inner_smul_right]
      ring
  rw [h, h, real_inner_comm]

/-- Appendix H, after Proposition H.1: for the witness `‖a ∧ b ∧ c‖² = 8`, and its components in
the channels **273**, **1053**, **1274** of `Λ³V` have the squared norms `3/4`, `15/4`, `7/2`. -/
theorem witness_split : ‖wedge wa wb wc‖ ^ 2 = 8 ∧ ∀ x ∈ La273, ∀ y ∈ La1053, ∀ z ∈ La1274,
    x + y + z = wedge wa wb wc → ‖x‖ ^ 2 = 3 / 4 ∧ ‖y‖ ^ 2 = 15 / 4 ∧ ‖z‖ ^ 2 = 7 / 2 := by
  have h0 : ‖wedge wa wb wc‖ ^ 2 = 8 := by
    obtain ⟨⟨i1, i2, i3, -⟩, j1, j2, j3, -⟩ := inner_table
    rw [← real_inner_self_eq_norm_sq, inner_wedge, real_inner_comm wa wb, real_inner_comm wb wc,
      real_inner_comm wc wa, i1, i2, i3, j1, j2, j3]
    norm_num
  refine ⟨h0, fun x hx y hy z hz h => ?_⟩
  have e1 : ObL x ∈ Ch273 := by rw [← map_ObL_channels.1]; exact ⟨x, hx, rfl⟩
  have e2 : ObL y ∈ Ch1053 := by rw [← map_ObL_channels.2.1]; exact ⟨y, hy, rfl⟩
  have e3 : ObL z = 0 := by rw [← ker_ObL] at hz; exact hz
  have e4 : Ob wa wb wc = ObL x + ObL y := by
    rw [← ObL_wedge, ← h, map_add, map_add, e3, add_zero]
  have p1 := isProj_Pi273.map_id _ e1
  have p2 := isProj_Pi1053.map_id _ e2
  have p3 : Pi273 (ObL y) = 0 := by
    rw [← p2, ← Module.End.mul_apply, projectors.2.2.2.2.2.2.2.2.1, LinearMap.zero_apply]
  have p4 : Pi1053 (ObL x) = 0 := by
    rw [← p1, ← Module.End.mul_apply, projectors.2.2.2.2.2.2.2.2.2, LinearMap.zero_apply]
  obtain ⟨w1, w2⟩ := witness_weights
  rw [w273, e4, map_add, p1, p3, add_zero, (norm_ObL_channels x).1 hx] at w1
  rw [w1053, e4, map_add, p2, p4, zero_add, (norm_ObL_channels y).2.1 hy] at w2
  have o1 := inner_Om_comm x y
  have o2 := inner_Om_comm x z
  have o3 := inner_Om_comm y z
  rw [mem_La273.1 hx] at o1 o2
  rw [mem_La1053.1 hy] at o1 o3
  rw [mem_La1274.1 hz, inner_zero_right, real_inner_smul_right, real_inner_comm] at o2 o3
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm x y] at o1
  have h1 : ‖x + y + z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_comm x y, real_inner_comm x z, real_inner_comm y z]
    linarith
  rw [h, h0] at h1
  refine ⟨by linarith, by linarith, by linarith⟩

end

end WeightFourDatum
