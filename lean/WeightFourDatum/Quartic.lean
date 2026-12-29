/-
"The Weight-Four Datum", Section 2.2, for Lemma 2.2: two identities for traces of products of
derivations of the Albert algebra.

The first (`trace_casimir`) is
`tr(X Y ∑_C T_C M T_C) - 2 tr(Y X M) + tr(X Y M) = 3 ⟨X, Y⟩ tr M`, a contraction of `bil_identity`.
It gives `tr(X Y L_a) = 0` for traceless `a` (`trace_ev_ev_L`).

The second is `12 tr Z⁴ = (tr Z²)²` for a derivation `Z` (`quartic`). Here
`tr(Z² ∑_C T_C Z² T_C)` is computed in two ways, by the first identity and by
`∑_C T_C M T_C = 2 ∑ⱼ (L_{eⱼ} L_{M eⱼ} - L_{eⱼ ∘ M eⱼ})` (`cas_eq`). The sums that come up are
found from
`z⁴ L_x = L_x z⁴ + 4 L_{z x} z³ + 6 L_{z² x} z² + 4 L_{z³ x} z + L_{z⁴ x}`.
-/
import WeightFourDatum.Target

namespace WeightFourDatum

noncomputable section

open Albert
open LinearMap (trace)

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (e : OrthonormalBasis ι ℝ Albert)
  (t : OrthonormalBasis κ ℝ f4)

/-- `∑_C T_C M T_C` for an endomorphism `M` of the Albert algebra. -/
def cas (M : Module.End ℝ Albert) : Module.End ℝ Albert := ∑ c, ev (t c) * M * ev (t c)

lemma cas_eq (M : Module.End ℝ Albert) :
    cas t M = (2 : ℝ) • ∑ j, (L (e j) * L (M (e j)) - L (e j * M (e j))) := by
  refine LinearMap.ext fun a => ext_inner_right ℝ fun b => ?_
  have h1 : ∀ c, (inner ℝ ((ev (t c) * M * ev (t c)) a) b : ℝ) =
      -∑ j, inner ℝ (e j) (ev (t c) a) * inner ℝ (M (e j)) (ev (t c) b) := fun c => by
    have h : M (ev (t c) a) = ∑ j, (inner ℝ (e j) (ev (t c) a) : ℝ) • M (e j) := by
      conv_lhs => rw [← e.sum_repr (ev (t c) a), map_sum]
      simp only [map_smul, e.repr_apply_apply]
    rw [Module.End.mul_apply, Module.End.mul_apply, ev_skew, h, sum_inner]
    simp only [real_inner_smul_left]
  rw [cas, LinearMap.sum_apply, sum_inner, Finset.sum_congr rfl fun c _ => h1 c,
    Finset.sum_neg_distrib, Finset.sum_comm]
  simp only [sum_inner_ev_mul, inner_dd_dd]
  rw [LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_left, sum_inner, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : (inner ℝ (e j * (M (e j) * a)) b : ℝ) = inner ℝ (e j * b) (a * M (e j)) := by
    rw [inner_mul, real_inner_comm, mul_comm a]
  have h3 : (inner ℝ (e j * M (e j) * a) b : ℝ) = inner ℝ (e j * M (e j)) (a * b) := by
    rw [mul_comm _ a, inner_mul]
  rw [LinearMap.sub_apply, inner_sub_left, Module.End.mul_apply, L_apply, L_apply, L_apply, h2, h3]
  ring

/-- The identity `bil_identity` holds as soon as one of the two elements is traceless. -/
lemma bil_identity' (X Y : f4) (d u : Albert) (hu : tr u = 0) :
    2⁻¹ * trace ℝ Albert (ev X * ev Y * (L d * L u - L (d * u))) +
      2⁻¹ * inner ℝ (ev Y d) (ev X u) - 3 * 4⁻¹ * (inner ℝ X Y * inner ℝ d u) =
        4⁻¹ * inner ℝ (ev X d) (ev Y u) := by
  have h := bil_identity X Y (d - (3⁻¹ * tr d) • 1) u (by
    rw [map_sub, map_smul, tr_one, smul_eq_mul]; ring) hu
  have h1 : L (d - (3⁻¹ * tr d) • 1) * L u - L ((d - (3⁻¹ * tr d) • 1) * u) =
      L d * L u - L (d * u) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, L_apply, sub_mul, smul_mul_assoc, one_mul]
    abel
  rw [h1, map_sub, map_sub, map_smul, map_smul, ev_one, ev_one, smul_zero, sub_zero, sub_zero,
    inner_sub_left, real_inner_smul_left, inner_one, hu, mul_zero, sub_zero] at h
  exact h

/-- `tr(X Y ∑_C T_C M T_C) - 2 tr(Y X M) + tr(X Y M) = 3 ⟨X, Y⟩ tr M` for an endomorphism `M` with
traceless values. -/
theorem trace_casimir (X Y : f4) (M : Module.End ℝ Albert) (hM : ∀ x, tr (M x) = 0) :
    trace ℝ Albert (ev X * ev Y * cas t M) - 2 * trace ℝ Albert (ev Y * ev X * M) +
      trace ℝ Albert (ev X * ev Y * M) = 3 * inner ℝ X Y * trace ℝ Albert M := by
  let e := unitBasis Oct.stdBasis
  have h := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
    bil_identity' X Y (e j) (M (e j)) (hM _)
  have h1 : ∀ Z W : f4, ∑ j, (inner ℝ (ev Z (e j)) (ev W (M (e j))) : ℝ) =
      -trace ℝ Albert (ev Z * ev W * M) := fun Z W => by
    rw [LinearMap.trace_eq_sum_inner _ e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [ev_skew]; rfl
  have h2 : ∑ j, (inner ℝ (e j) (M (e j)) : ℝ) = trace ℝ Albert M :=
    (LinearMap.trace_eq_sum_inner _ e).symm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1, h2, ← map_sum,
    ← Finset.mul_sum] at h
  rw [cas_eq e t, mul_smul_comm, map_smul, smul_eq_mul]
  linarith

/-! ### Consequences for one derivation -/

/-- `∑_C T_C Z T_C = -3 Z`. -/
lemma cas_ev (Z : f4) : cas t (ev Z) = (-3 : ℝ) • ev Z := by
  refine LinearMap.ext fun x => ?_
  have h2 : ∀ c, (2 : ℝ) • ev (t c) (ev Z (ev (t c) x)) = ev (t c) (ev (t c) (ev Z x)) +
      ev Z (ev (t c) (ev (t c) x)) - ev ⁅t c, ⁅t c, Z⁆⁆ x := fun c => by
    simp only [ev_lie_apply, map_sub]; module
  have h3 : (2 : ℝ) • ∑ c, ev (t c) (ev Z (ev (t c) x)) = (-6 : ℝ) • ev Z x := by
    rw [Finset.smul_sum, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, sum_ev_ev_apply, ← map_sum, sum_ev_ev_apply, tr_ev,
      ← LinearMap.sum_apply, ← map_sum, sum_lie_lie]
    simp only [mul_zero, zero_smul, add_zero, map_smul, map_neg, LinearMap.neg_apply, map_add,
      LinearMap.smul_apply, ev_one, smul_zero]
    module
  have h4 : cas t (ev Z) x = ∑ c, ev (t c) (ev Z (ev (t c) x)) := by
    rw [cas, LinearMap.sum_apply]; rfl
  rw [h4, LinearMap.smul_apply]
  linear_combination (norm := module) (2⁻¹ : ℝ) • h3

/-- `∑_C X T_C T_C = -12 X` for a derivation `X`. -/
lemma ev_mul_casimir (X : f4) : ev X * ∑ c, ev (t c) * ev (t c) = (-12 : ℝ) • ev X := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply]
  simp only [Module.End.mul_apply, sum_ev_ev_apply, map_add, map_smul, ev_one, smul_zero, add_zero,
    LinearMap.smul_apply]

lemma casimir_mul_ev (X : f4) : (∑ c, ev (t c) * ev (t c)) * ev X = (-12 : ℝ) • ev X := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply]
  simp only [Module.End.mul_apply, sum_ev_ev_apply, tr_ev, mul_zero, zero_smul, add_zero,
    LinearMap.smul_apply]

/-- `2 ∑_C T_C L_a T_C = (∑ T_C T_C) L_a + L_a (∑ T_C T_C) + 12 L_a` for a traceless `a`. -/
lemma cas_L (a : Albert) (ha : tr a = 0) : (2 : ℝ) • cas t (L a) =
    (∑ c, ev (t c) * ev (t c)) * L a + L a * (∑ c, ev (t c) * ev (t c)) + (12 : ℝ) • L a := by
  have h : ∀ c, (2 : ℝ) • (ev (t c) * L a * ev (t c)) = ev (t c) * ev (t c) * L a +
      L a * (ev (t c) * ev (t c)) - L (ev (t c) (ev (t c) a)) := fun c => by
    have h1 := ev_mul_L (t c) a
    have h2 := ev_mul_L (t c) (ev (t c) a)
    have h3 : ev (t c) * ev (t c) * L a = ev (t c) * (ev (t c) * L a) := mul_assoc _ _ _
    rw [h3, h1, mul_add, h2, add_mul, ← mul_assoc, h1, add_mul, mul_assoc]
    module
  rw [cas, Finset.smul_sum, Finset.sum_congr rfl fun c _ => h c, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← map_sum, sum_ev_ev_apply, ha, Finset.sum_mul, Finset.mul_sum,
    mul_zero, zero_smul, add_zero, map_smul]
  module

/-- `tr(X Y M) = tr(Y X M)` for a symmetric `M`. -/
lemma trace_ev_comm (X Y : f4) {M : Module.End ℝ Albert}
    (hM : ∀ x y, (inner ℝ (M x) y : ℝ) = inner ℝ x (M y)) :
    trace ℝ Albert (ev X * ev Y * M) = trace ℝ Albert (ev Y * ev X * M) := by
  have h : trace ℝ Albert (ev X * ev Y * M) = trace ℝ Albert (M * (ev Y * ev X)) :=
    trace_eq_of_adjoint fun x y => by
      simp only [Module.End.mul_apply, ev_skew, neg_neg, hM]
  rw [h, LinearMap.trace_mul_comm]

/-- `tr(X Y L_a) = 0` for derivations `X`, `Y` and a traceless `a`. -/
theorem trace_ev_ev_L (X Y : f4) (a : Albert) (ha : tr a = 0) :
    trace ℝ Albert (ev X * ev Y * L a) = 0 := by
  let t := stdOrthonormalBasis ℝ f4
  let R1 : Module.End ℝ Albert := LinearMap.toSpanSingleton ℝ Albert a ∘ₗ tr
  let R2 : Module.End ℝ Albert := LinearMap.toSpanSingleton ℝ Albert 1 ∘ₗ innerₗ Albert a
  have r1 : ∀ x, R1 x = tr x • a := fun _ => rfl
  have r2 : ∀ x, R2 x = (inner ℝ a x : ℝ) • (1 : Albert) := fun _ => rfl
  let M : Module.End ℝ Albert := L a - (3⁻¹ : ℝ) • R1 - (3⁻¹ : ℝ) • R2
  have hMx : ∀ x, M x = a * x - (3⁻¹ : ℝ) • (tr x • a) - (3⁻¹ : ℝ) • ((inner ℝ a x : ℝ) • 1) :=
    fun _ => rfl
  have hMt : ∀ x, tr (M x) = 0 := fun x => by
    rw [hMx, map_sub, map_sub, ← inner_eq_tr, map_smul, map_smul, map_smul, map_smul, ha, tr_one]
    simp only [smul_eq_mul]; ring
  have t1 : ∀ Z W : f4, trace ℝ Albert (ev Z * ev W * M) = trace ℝ Albert (ev Z * ev W * L a) :=
    fun Z W => by
      have h1 : ev Z * ev W * R2 = 0 := LinearMap.ext fun x => by
        rw [Module.End.mul_apply, Module.End.mul_apply, r2, map_smul, ev_one, smul_zero, map_zero]
        rfl
      have h2 : trace ℝ Albert (ev Z * ev W * R1) = 0 := by
        have h3 : ev Z * ev W * R1 =
          LinearMap.toSpanSingleton ℝ Albert (ev Z (ev W a)) ∘ₗ tr := LinearMap.ext fun x => by
            rw [Module.End.mul_apply, Module.End.mul_apply, r1, map_smul, map_smul]; rfl
        rw [h3, LinearMap.trace_comp_comm']
        have h4 : (tr : Albert →ₗ[ℝ] ℝ) ∘ₗ LinearMap.toSpanSingleton ℝ Albert (ev Z (ev W a)) = 0 :=
          LinearMap.ext fun r => by
            rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, tr_ev, smul_zero]
            rfl
        rw [h4, map_zero]
      rw [mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, h1, smul_zero, sub_zero, map_sub,
        map_smul, h2, smul_zero, sub_zero]
  have t2 : cas t M = cas t (L a) := Finset.sum_congr rfl fun c _ => LinearMap.ext fun x => by
    change ev (t c) (M (ev (t c) x)) = ev (t c) (a * ev (t c) x)
    rw [hMx, tr_ev, zero_smul, smul_zero, sub_zero, map_sub, map_smul, map_smul, ev_one, smul_zero,
      smul_zero, sub_zero]
  have t3 : trace ℝ Albert M = 0 := by
    have h1 : trace ℝ Albert R1 = tr a := by
      rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (.singleton Unit ℝ)]; simp
    have h2 : trace ℝ Albert R2 = tr a := by
      rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (.singleton Unit ℝ)]
      simp [← inner_one, real_inner_comm]
    rw [map_sub, map_sub, map_smul, map_smul, h1, h2, trace_L, ha]; simp
  have hsym : ∀ x y, (inner ℝ (L a x) y : ℝ) = inner ℝ x (L a y) := fun x y => inner_mul a x y
  have h := trace_casimir t X Y M hMt
  have h5 := congrArg (fun A => trace ℝ Albert (ev X * ev Y * A)) (cas_L t a ha)
  have h6 : ev X * ev Y * ((∑ c, ev (t c) * ev (t c)) * L a) = (-12 : ℝ) • (ev X * ev Y * L a) := by
    rw [← mul_assoc, mul_assoc (ev X) (ev Y), ev_mul_casimir, mul_smul_comm, smul_mul_assoc]
  have h7 : trace ℝ Albert (ev X * ev Y * (L a * ∑ c, ev (t c) * ev (t c))) =
      -12 * trace ℝ Albert (ev X * ev Y * L a) := by
    rw [← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, ← mul_assoc, casimir_mul_ev,
      smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, h6, h7] at h5
  rw [t1, t1, t2, t3, mul_zero, ← trace_ev_comm X Y hsym] at h
  linarith

/-- `z⁴ L_x = L_x z⁴ + 4 L_{z x} z³ + 6 L_{z² x} z² + 4 L_{z³ x} z + L_{z⁴ x}`. -/
lemma pow_four_mul_L (Z : f4) (x : Albert) : ev Z * (ev Z * (ev Z * (ev Z * L x))) =
    L x * (ev Z * (ev Z * (ev Z * ev Z))) + (4 : ℝ) • (L (ev Z x) * (ev Z * (ev Z * ev Z))) +
      (6 : ℝ) • (L (ev Z (ev Z x)) * (ev Z * ev Z)) + (4 : ℝ) • (L (ev Z (ev Z (ev Z x))) * ev Z) +
        L (ev Z (ev Z (ev Z (ev Z x)))) := by
  have h : ∀ (y : Albert) (A : Module.End ℝ Albert),
      ev Z * (L y * A) = L (ev Z y) * A + L y * (ev Z * A) := fun y A => by
    rw [← mul_assoc, ev_mul_L, add_mul, mul_assoc]
  simp only [ev_mul_L, mul_add, h]
  module

/-- `∑ tr(L_{eⱼ} L_{Z² eⱼ} Z²) = 3/2 tr Z⁴`. -/
lemma sum_trace_two (Z : f4) :
    ∑ j, trace ℝ Albert (L (e j) * (L (ev Z (ev Z (e j))) * (ev Z * ev Z))) =
      3 / 2 * trace ℝ Albert (ev Z * (ev Z * (ev Z * ev Z))) := by
  have h : ∀ j, trace ℝ Albert (L (e j) * (ev Z * (ev Z * (ev Z * (ev Z * L (e j)))))) =
      trace ℝ Albert (L (e j) * (L (e j) * (ev Z * (ev Z * (ev Z * ev Z))))) := fun j => by
    have h' : L (e j) * (ev Z * (ev Z * (ev Z * (ev Z * L (e j))))) =
        L (e j) * (ev Z * (ev Z * (ev Z * ev Z))) * L (e j) := by simp only [mul_assoc]
    rw [h', LinearMap.trace_mul_comm]
  have h1 : ∑ j, trace ℝ Albert (L (e j) * (L (ev Z (e j)) * (ev Z * (ev Z * ev Z)))) =
      -(3 / 2) * trace ℝ Albert (ev Z * (ev Z * (ev Z * ev Z))) := by
    have h2 := cas_eq e (stdOrthonormalBasis ℝ f4) (ev Z)
    rw [cas_ev, Finset.sum_sub_distrib, ← map_sum, sum_mul_ev, map_zero, sub_zero] at h2
    have h3 : ∑ j, L (e j) * L (ev Z (e j)) = (-(3 / 2) : ℝ) • ev Z := by
      linear_combination (norm := module) (-(2⁻¹ : ℝ)) • h2
    rw [← map_sum]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, h3]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]
  have h2 : ∑ j, trace ℝ Albert (L (e j) * (L (ev Z (ev Z (ev Z (e j)))) * ev Z)) =
      -(3 / 2) * trace ℝ Albert (ev Z * (ev Z * (ev Z * ev Z))) := by
    rw [LinearMap.trace_eq_sum_inner _ e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_L_L_ev, inner_dd, real_inner_comm, ev_skew]
    simp only [Module.End.mul_apply]
    ring
  have h3 : ∑ j, trace ℝ Albert (L (e j) * L (ev Z (ev Z (ev Z (ev Z (e j)))))) =
      3 * trace ℝ Albert (ev Z * (ev Z * (ev Z * ev Z))) := by
    rw [LinearMap.trace_eq_sum_inner _ e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_L_mul_L, tr_ev, mul_zero, mul_zero, add_zero]
    rfl
  have h4 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h j
  simp only [pow_four_mul_L, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3] at h4
  linarith

/-- `12 tr Z⁴ = (tr Z²)²` for a derivation `Z` of the Albert algebra. -/
theorem quartic (Z : f4) : 12 * trace ℝ Albert (ev Z * (ev Z * (ev Z * ev Z))) =
    trace ℝ Albert (ev Z * ev Z) ^ 2 := by
  let e := unitBasis Oct.stdBasis
  let t := stdOrthonormalBasis ℝ f4
  have h1 := trace_casimir t Z Z (ev Z * ev Z) fun x => tr_ev Z _
  have h2 := cas_eq e t (ev Z * ev Z)
  set w := ∑ j, e j * (ev Z * ev Z) (e j) with hw
  have hw1 : tr w = trace ℝ Albert (ev Z * ev Z) := by
    rw [hw, map_sum, LinearMap.trace_eq_sum_inner _ e]
    exact Finset.sum_congr rfl fun j _ => (inner_eq_tr _ _).symm
  have h3 : trace ℝ Albert (ev Z * ev Z * L w) = 3⁻¹ * trace ℝ Albert (ev Z * ev Z) ^ 2 := by
    have h4 := trace_ev_ev_L Z Z (w - (3⁻¹ * tr w) • 1) (by
      rw [map_sub, map_smul, tr_one, smul_eq_mul]; ring)
    have h5 : L (1 : Albert) = 1 := LinearMap.ext fun x => one_mul x
    rw [map_sub, map_smul, h5, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul,
      hw1] at h4
    linarith
  have h4 : trace ℝ Albert (ev Z * ev Z * cas t (ev Z * ev Z)) =
      3 * trace ℝ Albert (ev Z * (ev Z * (ev Z * ev Z))) -
        2 * (3⁻¹ * trace ℝ Albert (ev Z * ev Z) ^ 2) := by
    have h5 := sum_trace_two e Z
    rw [h2, Finset.sum_sub_distrib, ← map_sum, ← hw, mul_smul_comm, mul_sub, map_smul, map_sub, h3,
      LinearMap.trace_mul_comm, Finset.sum_mul, map_sum]
    simp only [mul_assoc, Module.End.mul_apply]
    rw [h5, smul_eq_mul]
    ring
  have h5 := inner_f4 Z Z
  rw [h4, h5] at h1
  simp only [mul_assoc] at h1
  linarith

/-! ### The polarized quartic identity -/

/-- The bilinear part of the quartic identity:
`12 (2 tr(Z² A B) + 2 tr(Z² B A) + 2 tr(Z A Z B)) = 2 tr Z² tr(A B) + 4 tr(Z A) tr(Z B)`. -/
lemma quartic_polar (Z A B : f4) :
    12 * (2 * trace ℝ Albert (ev Z * ev Z * (ev A * ev B)) +
        2 * trace ℝ Albert (ev Z * ev Z * (ev B * ev A)) +
        2 * trace ℝ Albert (ev Z * ev A * (ev Z * ev B))) =
      2 * (trace ℝ Albert (ev Z * ev Z) * trace ℝ Albert (ev A * ev B)) +
        4 * (trace ℝ Albert (ev Z * ev A) * trace ℝ Albert (ev Z * ev B)) := by
  have key : ∀ A : f4, 12 * (4 * trace ℝ Albert (ev Z * ev Z * (ev A * ev A)) +
      2 * trace ℝ Albert (ev Z * ev A * (ev Z * ev A))) =
      2 * (trace ℝ Albert (ev Z * ev Z) * trace ℝ Albert (ev A * ev A)) +
        4 * trace ℝ Albert (ev Z * ev A) ^ 2 := fun A => by
    have h1 := quartic (Z + A)
    have h2 := quartic (Z - A)
    have h3 := quartic Z
    have h4 := quartic A
    have c1 : trace ℝ Albert (ev A * ev Z) = trace ℝ Albert (ev Z * ev A) :=
      LinearMap.trace_mul_comm _ _ _
    have c2 : trace ℝ Albert (ev A * (ev Z * (ev Z * ev A))) =
        trace ℝ Albert (ev Z * (ev Z * (ev A * ev A))) := by
      rw [LinearMap.trace_mul_comm]; simp only [mul_assoc]
    have c3 : trace ℝ Albert (ev Z * (ev A * (ev A * ev Z))) =
        trace ℝ Albert (ev Z * (ev Z * (ev A * ev A))) := by
      have h : ev Z * (ev A * (ev A * ev Z)) = ev Z * ev A * ev A * ev Z := by
        simp only [mul_assoc]
      rw [h, LinearMap.trace_mul_comm]; simp only [mul_assoc]
    have c4 : trace ℝ Albert (ev A * (ev A * (ev Z * ev Z))) =
        trace ℝ Albert (ev Z * (ev Z * (ev A * ev A))) := by
      rw [← mul_assoc, LinearMap.trace_mul_comm]; simp only [mul_assoc]
    have c5 : trace ℝ Albert (ev A * (ev Z * (ev A * ev Z))) =
        trace ℝ Albert (ev Z * (ev A * (ev Z * ev A))) := by
      rw [LinearMap.trace_mul_comm]; simp only [mul_assoc]
    simp only [map_add, map_sub, mul_add, add_mul, mul_sub, sub_mul, c1, c2, c3, c4, c5] at h1 h2
    simp only [mul_assoc]
    linarith
  have h1 := key (A + B)
  have h2 := key A
  have h3 := key B
  have c1 : trace ℝ Albert (ev B * ev A) = trace ℝ Albert (ev A * ev B) :=
    LinearMap.trace_mul_comm _ _ _
  have c2 : trace ℝ Albert (ev Z * ev B * (ev Z * ev A)) =
      trace ℝ Albert (ev Z * ev A * (ev Z * ev B)) := LinearMap.trace_mul_comm _ _ _
  simp only [map_add, mul_add, add_mul, c1, c2] at h1
  linarith

end

end

end WeightFourDatum
