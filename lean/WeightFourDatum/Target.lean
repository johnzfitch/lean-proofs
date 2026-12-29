/-
"The Weight-Four Datum", Sections 2.3 and 3: the space `𝔣₄ ⊗ V`, the absorption map
`q(X ⊗ c) = X c`, the cross operator `Δ` of (5), and its minimal cubic
`(Δ + 9)(Δ + 3)(Δ - 1) = 0` (Lemma 3.2).

The paper takes the cubic from the decomposition of `𝔣₄ ⊗ V` into irreducibles and their Casimir
values. Here it is proved for the operator itself. The main step is `cross_quadratic`,
`(Δ + 3)(Δ - 1) = 5 q* q`. It says that for derivations `X`, `Y` and traceless `d`, `u`

  `½ tr(X Y (L_d L_u - L_{d ∘ u})) + ½ T(Y d, X u) - ¾ ⟨X, Y⟩ T(d, u) = ¼ T(X d, Y u)`

(`bil_identity`). The part antisymmetric in `d`, `u` follows from `⟨D_{d,u}, Z⟩ = ½ T(d, Z u)`. The
symmetric part is quadratic in `d`, and an automorphism moves `d` to a diagonal element, where it is
`diag_identity`. With `q q* = 12` and `Δ q* = -9 q*` the cubic follows.
-/
import WeightFourDatum.Automorphisms
import WeightFourDatum.DiagonalIdentity
import Mathlib.Analysis.InnerProductSpace.TensorProduct

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The quadratic identity -/

/-- For traceless `x` and all derivations `X`, `Y`,
`2 tr(X Y (L_x² - L_{x²})) + T(Y x, X x) = 3 ⟨X, Y⟩_rt T(x, x)`. -/
theorem quad_identity (X Y : f4) (x : Albert) (hx : tr x = 0) :
    2 * trace ℝ Albert (ev X * ev Y * (L x * L x - L (x * x))) + inner ℝ (ev Y x) (ev X x) =
      3 * inner ℝ X Y * inner ℝ x x := by
  obtain ⟨g, hg, d, hd⟩ := exists_diag x
  obtain ⟨h, hh, hhg, hgh⟩ := hg.exists_inv
  let G : Module.End ℝ Albert := (g : Albert →ₗ[ℝ] Albert)
  let H : Module.End ℝ Albert := (h : Albert →ₗ[ℝ] Albert)
  have hHG : H * G = 1 := LinearMap.ext hhg
  have hc : ∀ Z : f4, G * ev Z * H ∈ f4 := fun Z y z => by
    change g (ev Z (h (y * z))) = g (ev Z (h y)) * z + y * g (ev Z (h z))
    rw [hh.map_mul, ev_mul, map_add, hg.map_mul, hg.map_mul, hgh, hgh]
  let c : f4 → f4 := fun Z => ⟨G * ev Z * H, hc Z⟩
  have hcv : ∀ Z, ev (c Z) = G * ev Z * H := fun _ => rfl
  have hcx : ∀ Z, ev (c Z) (g x) = g (ev Z x) := fun Z => by
    change g (ev Z (h (g x))) = _
    rw [hhg]
  have hL : ∀ y, L (g y) = G * L y * H := fun y => LinearMap.ext fun z => by
    change g y * z = g (y * h z)
    rw [hg.map_mul, hgh]
  have hm : ∀ A B : Module.End ℝ Albert, (G * A * H) * (G * B * H) = G * (A * B) * H :=
      fun A B => by
    calc (G * A * H) * (G * B * H) = G * A * (H * G) * B * H := by simp only [mul_assoc]
      _ = G * (A * B) * H := by rw [hHG, mul_one]; simp only [mul_assoc]
  have ht : ∀ A : Module.End ℝ Albert, trace ℝ Albert (G * A * H) = trace ℝ Albert A := fun A => by
    rw [trace_mul_comm, ← mul_assoc, hHG, one_mul]
  have hs : ∀ A B : Module.End ℝ Albert, G * A * H - G * B * H = G * (A - B) * H := fun A B => by
    rw [mul_sub, sub_mul]
  have hXY : (inner ℝ (c X) (c Y) : ℝ) = inner ℝ X Y := by
    rw [inner_f4, inner_f4, hcv, hcv, hm, ht]
  have h0 : tr (diag d) = 0 := by rw [← hd, hg.tr_map, hx]
  have h1 := diag_identity (c X) (c Y) d h0
  rw [← hd, hXY, hcx, hcx, hg.inner_map, hg.inner_map, ← hg.map_mul, hL, hL, hcv, hcv, hm, hm, hs,
    hm, ht] at h1
  exact h1

/-- `tr(X Y Z)` for a derivation `Z = D_{d,u}`. -/
lemma trace_mul_mul_dd (X Y : f4) (d u : Albert) :
    trace ℝ Albert (ev X * ev Y * ev (dd d u)) =
      3 * 2⁻¹ * (inner ℝ (ev X d) (ev Y u) - inner ℝ (ev Y d) (ev X u)) := by
  have h1 : trace ℝ Albert (ev X * ev Y * ev (dd d u)) =
      -trace ℝ Albert (ev Y * ev X * ev (dd d u)) := by
    have h : trace ℝ Albert (ev X * ev Y * ev (dd d u)) =
        trace ℝ Albert (-(ev (dd d u) * (ev Y * ev X))) := trace_eq_of_adjoint fun x y => by
      simp only [Module.End.mul_apply, LinearMap.neg_apply, inner_neg_right, ev_skew, neg_neg]
    rw [h, map_neg, trace_mul_comm]
  have h2 := inner_f4 ⁅X, Y⁆ (dd d u)
  rw [ev_lie, sub_mul, map_sub] at h2
  rw [real_inner_comm, inner_dd, ev_lie_apply, inner_sub_right] at h2
  have h3 := ev_skew X d (ev Y u)
  have h4 := ev_skew Y d (ev X u)
  linarith

/-- The identity behind `cross_quadratic`. -/
theorem bil_identity (X Y : f4) (d u : Albert) (hd : tr d = 0) (hu : tr u = 0) :
    2⁻¹ * trace ℝ Albert (ev X * ev Y * (L d * L u - L (d * u))) +
      2⁻¹ * inner ℝ (ev Y d) (ev X u) - 3 * 4⁻¹ * (inner ℝ X Y * inner ℝ d u) =
        4⁻¹ * inner ℝ (ev X d) (ev Y u) := by
  have h1 := quad_identity X Y (d + u) (by rw [map_add, hd, hu, add_zero])
  have h2 := quad_identity X Y d hd
  have h3 := quad_identity X Y u hu
  have h4 := trace_mul_mul_dd X Y d u
  rw [ev_dd] at h4
  simp only [map_add, mul_add, add_mul, mul_sub, map_sub, inner_add_left, inner_add_right,
    mul_comm u d, real_inner_comm d u, real_inner_comm (ev X d) (ev Y u)] at h1 h2 h3 h4 ⊢
  linarith

/-! ### The space `𝔣₄ ⊗ V` -/

/-- The traceless part `V` of the Albert algebra. -/
abbrev V : Submodule ℝ Albert := LinearMap.ker tr

lemma V.tr_eq (c : V) : tr (c : Albert) = 0 := c.2

/-- A derivation as a map from the Albert algebra to its traceless part. -/
def act : f4 →ₗ[ℝ] Albert →ₗ[ℝ] V where
  toFun X := LinearMap.codRestrict V (ev X) (tr_ev X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coe_act (X : f4) (x : Albert) : (act X x : Albert) = ev X x := rfl

/-- The action of a derivation on `V`. -/
def actV : f4 →ₗ[ℝ] Module.End ℝ V where
  toFun X := act X ∘ₗ V.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma actV_apply (X : f4) (c : V) : actV X c = act X c := rfl

/-- The space `𝔣₄ ⊗ V`, with the inner product `⟨X ⊗ c, Y ⊗ d⟩ = ⟨X, Y⟩_rt T(c, d)`. -/
abbrev T : Type := f4 ⊗[ℝ] V

/-- The absorption map `q(X ⊗ c) = X c`. -/
def q : T →ₗ[ℝ] V := TensorProduct.lift actV

@[simp] lemma q_tmul (X : f4) (c : V) : q (X ⊗ₜ c) = act X c := rfl

/-- The cross operator (5), `Δ = -∑_C ad T_C ⊗ T_C` over an orthonormal basis `T_C` of `𝔣₄`. -/
def cross : Module.End ℝ T :=
  -∑ c, TensorProduct.map (LieAlgebra.ad ℝ f4 (stdOrthonormalBasis ℝ f4 c))
    (actV (stdOrthonormalBasis ℝ f4 c))

lemma inner_act (X : f4) (x : Albert) (c : V) :
    (inner ℝ (act X x) c : ℝ) = inner ℝ (ev X x) (c : Albert) := rfl

/-- `⟨Δ(X ⊗ d), Y ⊗ u⟩ = T(Y d, X u) - T(X d, Y u)`, for the sum over any orthonormal basis. -/
lemma inner_cross_sum {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) (X Y : f4) (d u : V) :
    (inner ℝ ((-∑ c, TensorProduct.map (LieAlgebra.ad ℝ f4 (t c)) (actV (t c)))
      (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u) : ℝ) =
      inner ℝ (ev Y d) (ev X (u : Albert)) - inner ℝ (ev X d) (ev Y (u : Albert)) := by
  have h : ∀ c, (inner ℝ (TensorProduct.map (LieAlgebra.ad ℝ f4 (t c)) (actV (t c))
      (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u) : ℝ) =
      2 * (inner ℝ ⁅X, Y⁆ (t c) * inner ℝ (dd u d) (t c)) := fun c => by
    rw [TensorProduct.map_tmul, TensorProduct.inner_tmul, LieAlgebra.ad_apply, inner_lie,
      actV_apply, inner_act, real_inner_comm, real_inner_comm (u : Albert), inner_ev]
    ring
  rw [LinearMap.neg_apply, LinearMap.sum_apply, inner_neg_left, sum_inner,
    Finset.sum_congr rfl fun c _ => h c, ← Finset.mul_sum, sum_inner_mul_inner', real_inner_comm,
    inner_dd, ev_lie_apply, inner_sub_right]
  have h1 := ev_skew X (u : Albert) (ev Y d)
  have h2 := ev_skew Y (u : Albert) (ev X d)
  rw [real_inner_comm] at h1 h2
  linarith

lemma inner_cross (X Y : f4) (d u : V) :
    (inner ℝ (cross (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u) : ℝ) =
      inner ℝ (ev Y d) (ev X (u : Albert)) - inner ℝ (ev X d) (ev Y (u : Albert)) :=
  inner_cross_sum _ X Y d u

/-- Two maps on `𝔣₄ ⊗ V` with the same matrix entries between pure tensors are equal. -/
lemma ext_T {f g : Module.End ℝ T} (h : ∀ (X Y : f4) (d u : V),
    (inner ℝ (f (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u) : ℝ) = inner ℝ (g (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u)) : f = g :=
  TensorProduct.ext' fun X d => TensorProduct.ext_iff_inner_right.2 fun Y u => h X Y d u

/-- The cross operator does not depend on the orthonormal basis. -/
theorem cross_eq {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) :
    cross = -∑ c, TensorProduct.map (LieAlgebra.ad ℝ f4 (t c)) (actV (t c)) :=
  ext_T fun X Y d u => by rw [inner_cross, inner_cross_sum]

/-- `q* q`. -/
def qq : Module.End ℝ T := LinearMap.adjoint q ∘ₗ q

lemma inner_qq (X Y : f4) (d u : V) : (inner ℝ (qq (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u) : ℝ) =
    inner ℝ (ev X d) (ev Y (u : Albert)) := by
  rw [qq, LinearMap.comp_apply, LinearMap.adjoint_inner_left]; rfl

/-- `N = ½ (Δ + q* q)`; its matrix entries are `½ T(Y d, X u)`. -/
def crossN : Module.End ℝ T := (2⁻¹ : ℝ) • (cross + qq)

lemma inner_crossN (X Y : f4) (d u : V) : (inner ℝ (crossN (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u) : ℝ) =
    2⁻¹ * inner ℝ (ev Y d) (ev X (u : Albert)) := by
  rw [crossN, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left, inner_add_left,
    inner_cross, inner_qq]
  ring

/-- `N(X ⊗ d) = ∑ᵢ D_{d, eᵢ} ⊗ X eᵢ`. -/
lemma crossN_tmul {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Albert) (X : f4) (d : V) :
    crossN (X ⊗ₜ[ℝ] d) = ∑ i, dd d (e i) ⊗ₜ[ℝ] act X (e i) := by
  refine TensorProduct.ext_iff_inner_right.2 fun Y u => ?_
  have h : ∀ i, (inner ℝ (dd (d : Albert) (e i) ⊗ₜ[ℝ] act X (e i)) (Y ⊗ₜ[ℝ] u) : ℝ) =
      2⁻¹ * (inner ℝ (ev Y d) (e i) * inner ℝ (ev X (u : Albert)) (e i)) := fun i => by
    rw [TensorProduct.inner_tmul, inner_dd, inner_act, ev_skew X, ev_skew Y,
      real_inner_comm (ev X (u : Albert))]
    ring
  rw [inner_crossN, sum_inner, Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum,
    sum_inner_mul_inner']

/-- A map with symmetric matrix entries is symmetric. -/
lemma isSymmetric_of_tmul {f : Module.End ℝ T} (h : ∀ (X Y : f4) (d u : V),
    (inner ℝ (f (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u) : ℝ) = inner ℝ (X ⊗ₜ[ℝ] d) (f (Y ⊗ₜ[ℝ] u))) :
    f.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff']
  exact ext_T fun X Y d u => by rw [LinearMap.adjoint_inner_left, h]

lemma crossN_symm : crossN.IsSymmetric := isSymmetric_of_tmul fun X Y d u => by
  rw [inner_crossN, real_inner_comm (crossN _), inner_crossN, real_inner_comm]

lemma cross_symm : cross.IsSymmetric := isSymmetric_of_tmul fun X Y d u => by
  rw [inner_cross, real_inner_comm (cross _), inner_cross, real_inner_comm,
    real_inner_comm (ev X d)]

lemma crossN_sq : crossN * crossN + crossN - (3 * 4⁻¹ : ℝ) • 1 = (4⁻¹ : ℝ) • qq := by
  refine ext_T fun X Y d u => ?_
  let e := unitBasis Oct.stdBasis
  have h : (inner ℝ (crossN (crossN (X ⊗ₜ[ℝ] d))) (Y ⊗ₜ[ℝ] u) : ℝ) = 2⁻¹ *
      trace ℝ Albert (ev X * ev Y * (L (d : Albert) * L (u : Albert) - L ((d : Albert) * u))) := by
    rw [crossN_symm, crossN_tmul e Y, inner_sum, trace_mul_comm, trace_eq_sum_inner _ e,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_crossN, coe_act, ev_dd_apply, inner_sub_left, inner_mul, inner_mul_left,
      inner_mul_left, mul_comm (u : Albert) d, ← inner_sub_right]
    rfl
  have h1 := bil_identity X Y d u d.2 u.2
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, inner_sub_left, inner_add_left, real_inner_smul_left, h, inner_crossN,
    inner_qq, TensorProduct.inner_tmul]
  rw [← h1]
  rfl

/-- `q q* = 12`, the first half of (3). -/
theorem q_adjoint_q : q ∘ₗ LinearMap.adjoint q = (12 : ℝ) • LinearMap.id := by
  let t := stdOrthonormalBasis ℝ f4
  have h : ∀ c : V, LinearMap.adjoint q c = -∑ i, t i ⊗ₜ[ℝ] act (t i) c := fun c => by
    refine TensorProduct.ext_iff_inner_right.2 fun X d => ?_
    have h1 : ∀ i, (inner ℝ (t i ⊗ₜ[ℝ] act (t i) (c : Albert)) (X ⊗ₜ[ℝ] d) : ℝ) =
        2 * (inner ℝ X (t i) * inner ℝ (dd (d : Albert) c) (t i)) := fun i => by
      rw [TensorProduct.inner_tmul, inner_act, real_inner_comm X, real_inner_comm (d : Albert),
        inner_ev]
      ring
    rw [LinearMap.adjoint_inner_left, inner_neg_left, sum_inner,
      Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, sum_inner_mul_inner',
      real_inner_comm (dd _ _) X, inner_dd, q_tmul, real_inner_comm, inner_act]
    have h2 := ev_skew X d c
    linarith
  refine LinearMap.ext fun c => Subtype.ext ?_
  have h1 := sum_ev_ev_apply t (c : Albert)
  rw [c.2, mul_zero, zero_smul, add_zero] at h1
  rw [LinearMap.comp_apply, h, map_neg, map_sum]
  simp only [q_tmul, NegMemClass.coe_neg, AddSubmonoidClass.coe_finsetSum, coe_act, h1]
  simp

theorem q_surjective : Function.Surjective q := fun c =>
  ⟨(12 : ℝ)⁻¹ • LinearMap.adjoint q c, by
    have h := LinearMap.congr_fun q_adjoint_q c
    rw [LinearMap.comp_apply] at h
    rw [map_smul, h, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    norm_num⟩

lemma qq_mul_qq : qq * qq = (12 : ℝ) • qq := by
  have h : qq * qq = LinearMap.adjoint q ∘ₗ (q ∘ₗ LinearMap.adjoint q) ∘ₗ q := rfl
  rw [h, q_adjoint_q, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul]; rfl

/-- `q Δ = -9 q`. -/
theorem q_cross : q ∘ₗ cross = (-9 : ℝ) • q := by
  refine TensorProduct.ext' fun X d => ?_
  let t := stdOrthonormalBasis ℝ f4
  refine Subtype.ext ?_
  have h1 : (q (cross (X ⊗ₜ[ℝ] d)) : Albert) =
      -∑ c, (ev (t c) (ev X (ev (t c) d)) - ev X (ev (t c) (ev (t c) d))) := by
    rw [cross, LinearMap.neg_apply, LinearMap.sum_apply, map_neg, map_sum, NegMemClass.coe_neg,
      AddSubmonoidClass.coe_finsetSum]
    rfl
  have h2 : ∀ c, (2 : ℝ) • ev (t c) (ev X (ev (t c) d)) = ev (t c) (ev (t c) (ev X d)) +
      ev X (ev (t c) (ev (t c) d)) - ev ⁅t c, ⁅t c, X⁆⁆ d := fun c => by
    simp only [ev_lie_apply, map_sub]; module
  have h3 : (2 : ℝ) • ∑ c, ev (t c) (ev X (ev (t c) d)) = (-6 : ℝ) • ev X d := by
    rw [Finset.smul_sum, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, sum_ev_ev_apply, ← map_sum, sum_ev_ev_apply, tr_ev, d.2,
      ← LinearMap.sum_apply, ← map_sum, sum_lie_lie]
    simp only [mul_zero, zero_smul, add_zero, map_smul, map_neg, LinearMap.neg_apply,
      LinearMap.smul_apply]
    module
  rw [LinearMap.comp_apply, h1, Finset.sum_sub_distrib, ← map_sum, sum_ev_ev_apply, d.2]
  simp only [mul_zero, zero_smul, add_zero, map_smul, LinearMap.smul_apply, q_tmul,
    SetLike.val_smul, coe_act]
  linear_combination (norm := module) (-2⁻¹ : ℝ) • h3

lemma qq_mul_cross : qq * cross = (-9 : ℝ) • qq := by
  have h : qq * cross = LinearMap.adjoint q ∘ₗ (q ∘ₗ cross) := rfl
  rw [h, q_cross, LinearMap.comp_smul]; rfl

lemma cross_mul_qq : cross * qq = (-9 : ℝ) • qq := by
  have hq : qq.IsSymmetric := isSymmetric_of_tmul fun X Y d u => by
    rw [inner_qq, real_inner_comm (qq _), inner_qq, real_inner_comm]
  refine ext_T fun X Y d u => ?_
  have h := LinearMap.congr_fun qq_mul_cross (Y ⊗ₜ[ℝ] u)
  rw [Module.End.mul_apply] at h
  rw [Module.End.mul_apply, cross_symm, hq, h, LinearMap.smul_apply, LinearMap.smul_apply,
    inner_smul_left, inner_smul_right, hq]
  rfl

/-- `(Δ + 3)(Δ - 1) = 5 q* q`. -/
theorem cross_quadratic : (cross + (3 : ℝ) • 1) * (cross - 1) = (5 : ℝ) • qq := by
  have h := crossN_sq
  rw [crossN, smul_mul_smul_comm, mul_add, add_mul, add_mul, qq_mul_qq, qq_mul_cross,
    cross_mul_qq] at h
  have h1 : (cross + (3 : ℝ) • 1) * (cross - 1) = cross * cross + (2 : ℝ) • cross -
      (3 : ℝ) • 1 := by
    simp only [mul_sub, add_mul, mul_one, smul_mul_assoc, one_mul]; module
  rw [h1]
  linear_combination (norm := module) (4 : ℝ) • h

/-- Lemma 3.2, the minimal cubic of the cross operator: `(Δ + 9)(Δ + 3)(Δ - 1) = 0`. -/
theorem cross_cubic : (cross + (9 : ℝ) • 1) * (cross + (3 : ℝ) • 1) * (cross - 1) = 0 := by
  rw [mul_assoc, cross_quadratic, mul_smul_comm, add_mul, cross_mul_qq, smul_mul_assoc, one_mul]
  module

end

end WeightFourDatum
