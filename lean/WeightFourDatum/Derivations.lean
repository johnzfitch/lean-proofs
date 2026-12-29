/-
"The Weight-Four Datum", Sections 2.1 and 3, Proposition 3.1 (i) and the normalization of the
invariant form: `𝔣₄` is the Lie algebra of derivations of the Albert algebra, with the root form
`⟨D, E⟩_rt = -tr(DE)/6`. A derivation kills `1` and the trace and is skew for the trace form.

The basic identity is `⟨D_{a,b}, E⟩_rt = ½ T(a, E b)` (`inner_dd`). It gives
`‖D_{a,b}‖² = ½ (T(a², b²) - ‖a ∘ b‖²)`, it shows that the `D_{a,b}` span `𝔣₄`, and by a trace it
gives `dim 𝔣₄ = 52`.
-/
import WeightFourDatum.Units

namespace WeightFourDatum

noncomputable section

open LinearMap (trace)
open Albert

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra `𝔣₄ = Der(J)` of derivations of the Albert algebra. -/
def f4 : LieSubalgebra ℝ (Module.End ℝ Albert) where
  carrier := {D | ∀ x y, D (x * y) = D x * y + x * D y}
  add_mem' {D D'} h h' x y := by
    simp only [LinearMap.add_apply, h x y, h' x y, add_mul, mul_add]; abel
  zero_mem' x y := by simp
  smul_mem' a D h x y := by
    simp only [LinearMap.smul_apply, h x y, smul_add, smul_mul_assoc, mul_smul_comm]
  lie_mem' {D D'} h h' x y := by
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, h x y, h' x y, map_add,
      h _ _, h' _ _, sub_mul, mul_sub]
    abel

lemma mem_f4 {D : Module.End ℝ Albert} : D ∈ f4 ↔ ∀ x y, D (x * y) = D x * y + x * D y := Iff.rfl

theorem D_mem_f4 (x y : Albert) : D x y ∈ f4 := D_mul x y

/-- The value of a derivation. -/
def ev : f4 →ₗ[ℝ] Module.End ℝ Albert := f4.toSubmodule.subtype

lemma ev_injective : Function.Injective ev := Subtype.val_injective

lemma ev_mul (X : f4) (x y : Albert) : ev X (x * y) = ev X x * y + x * ev X y := X.2 x y

lemma ev_lie (X Y : f4) : ev ⁅X, Y⁆ = ev X * ev Y - ev Y * ev X := rfl

lemma ev_lie_apply (X Y : f4) (x : Albert) : ev ⁅X, Y⁆ x = ev X (ev Y x) - ev Y (ev X x) := rfl

/-- A derivation kills the unit. -/
lemma ev_one (X : f4) : ev X 1 = 0 := by
  have h := ev_mul X 1 1
  rw [one_mul, one_mul, mul_one] at h
  exact left_eq_add.1 h

/-- `[X, L_x] = L_{X x}`. -/
lemma ev_mul_L (X : f4) (x : Albert) : ev X * L x = L (ev X x) + L x * ev X := by
  exact LinearMap.ext fun y => ev_mul X x y

/-- The values of a derivation have trace zero, since `9 tr (X x) = tr [X, L_x]`. -/
lemma tr_ev (X : f4) (x : Albert) : tr (ev X x) = 0 := by
  have h := congrArg (trace ℝ Albert) (ev_mul_L X x)
  rw [map_add, LinearMap.trace_mul_comm, trace_L] at h
  linarith

/-- Derivations are skew for the trace form. -/
lemma ev_skew (X : f4) (x y : Albert) : (inner ℝ (ev X x) y : ℝ) = -inner ℝ x (ev X y) := by
  have h := tr_ev X (x * y)
  rw [ev_mul, map_add, ← inner_eq_tr, ← inner_eq_tr] at h
  linarith

lemma ev_skew_self (X : f4) (x : Albert) : (inner ℝ x (ev X x) : ℝ) = 0 := by
  have h := ev_skew X x x
  rw [real_inner_comm] at h
  linarith

/-! ### The root form -/

/-- `⟨X, Y⟩_rt = -tr(XY)/6`. -/
def rt (X Y : f4) : ℝ := -(6⁻¹ * trace ℝ Albert (ev X * ev Y))

lemma rt_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Albert) (X Y : f4) :
    rt X Y = 6⁻¹ * ∑ i, inner ℝ (ev X (e i)) (ev Y (e i)) := by
  rw [rt, LinearMap.trace_eq_sum_inner _ e, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [Module.End.mul_apply, ev_skew X])

/-- The root form as an inner product. -/
@[instance_reducible] def f4.core : InnerProductSpace.Core ℝ f4 where
  inner := rt
  conj_inner_symm X Y := by
    change rt Y X = rt X Y
    rw [rt, rt, LinearMap.trace_mul_comm]
  re_inner_nonneg X := by
    change 0 ≤ rt X X
    rw [rt_eq_sum (unitBasis Oct.stdBasis)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => real_inner_self_nonneg)
  add_left X Y Z := by
    change rt (X + Y) Z = rt X Z + rt Y Z
    simp only [rt, map_add, add_mul]; ring
  smul_left X Y r := by
    change rt (r • X) Y = r * rt X Y
    simp only [rt, map_smul, smul_mul_assoc, smul_eq_mul]; ring
  definite X h := by
    change rt X X = 0 at h
    rw [rt_eq_sum (unitBasis Oct.stdBasis)] at h
    have h1 := (mul_eq_zero.1 h).resolve_left (by norm_num)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg] at h1
    refine ev_injective ?_
    rw [map_zero]
    exact (unitBasis Oct.stdBasis).toBasis.ext fun i => by
      rw [OrthonormalBasis.coe_toBasis]
      exact inner_self_eq_zero.1 (h1 i (Finset.mem_univ i))

instance : NormedAddCommGroup f4 :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ f4 _ _ _ f4.core
instance : InnerProductSpace ℝ f4 := InnerProductSpace.ofCore f4.core.toCore

instance : FiniteDimensional ℝ f4 := inferInstanceAs (FiniteDimensional ℝ f4.toSubmodule)

/-- The inner product of `𝔣₄` is the root form `-tr(XY)/6`. -/
theorem inner_f4 (X Y : f4) : (inner ℝ X Y : ℝ) = -(6⁻¹ * trace ℝ Albert (ev X * ev Y)) := rfl

lemma inner_f4_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Albert) (X Y : f4) :
    (inner ℝ X Y : ℝ) = 6⁻¹ * ∑ i, inner ℝ (ev X (e i)) (ev Y (e i)) := rt_eq_sum e X Y

/-- The root form is invariant. -/
lemma inner_lie (X Y Z : f4) : (inner ℝ ⁅X, Y⁆ Z : ℝ) = inner ℝ X ⁅Y, Z⁆ := by
  rw [inner_f4, inner_f4, ev_lie, ev_lie, sub_mul, mul_sub, map_sub, map_sub, mul_assoc,
    mul_assoc, ← LinearMap.trace_mul_comm _ (ev X * ev Z), mul_assoc]

/-! ### The derivations `D_{a,b}` -/

/-- `D_{a,b}` as an element of `𝔣₄`. -/
def dd : Albert →ₗ[ℝ] Albert →ₗ[ℝ] f4 :=
  LinearMap.mk₂ ℝ (fun a b => (⟨D a b, D_mem_f4 a b⟩ : f4))
    (fun _ _ _ => Subtype.ext (D_add_left _ _ _)) (fun _ _ _ => Subtype.ext (D_smul_left _ _ _))
    (fun _ _ _ => Subtype.ext (D_add_right _ _ _)) (fun _ _ _ => Subtype.ext (D_smul_right _ _ _))

lemma ev_dd (a b : Albert) : ev (dd a b) = L a * L b - L b * L a := rfl

lemma ev_dd_apply (a b c : Albert) : ev (dd a b) c = a * (b * c) - b * (a * c) := rfl

lemma dd_self (a : Albert) : dd a a = 0 := Subtype.ext (D_self a)

lemma dd_swap (a b : Albert) : dd b a = -dd a b := Subtype.ext (D_swap a b)

lemma dd_one (a : Albert) : dd a 1 = 0 := by
  refine ev_injective (LinearMap.ext fun x => ?_)
  rw [ev_dd_apply, map_zero, one_mul, one_mul, sub_self, LinearMap.zero_apply]

lemma lie_dd (X : f4) (a b : Albert) : ⁅X, dd a b⁆ = dd (ev X a) b + dd a (ev X b) := by
  refine ev_injective (LinearMap.ext fun x => ?_)
  rw [ev_lie_apply, map_add, LinearMap.add_apply]
  simp only [ev_dd_apply, map_sub, ev_mul, mul_add]
  abel

/-- `⟨D_{a,b}, X⟩_rt = ½ T(a, X b)`. -/
theorem inner_dd (a b : Albert) (X : f4) :
    (inner ℝ (dd a b) X : ℝ) = 2⁻¹ * inner ℝ a (ev X b) := by
  have h1 : trace ℝ Albert ((L a * L b - L b * L a) * ev X) = -(3 * inner ℝ a (ev X b)) := by
    have h2 : (L a * L b - L b * L a) * ev X =
        L a * (L b * ev X) - L b * (L a * ev X) := by rw [sub_mul, mul_assoc, mul_assoc]
    have h3 : trace ℝ Albert (L b * (L a * ev X)) = trace ℝ Albert (L a * (ev X * L b)) := by
      rw [LinearMap.trace_mul_comm, mul_assoc]
    rw [h2, map_sub, h3, ev_mul_L, mul_add, map_add, trace_L_mul_L, tr_ev]
    ring
  rw [inner_f4, ev_dd, h1]
  ring

/-- `‖D_{a,b}‖²_rt = ½ 𝒜(a, b)` with `𝒜(a, b) = T(a², b²) - ‖a ∘ b‖²`. -/
def curv (a b : Albert) : ℝ := inner ℝ (a * a) (b * b) - inner ℝ (a * b) (a * b)

theorem inner_dd_dd (a b c d : Albert) : (inner ℝ (dd a b) (dd c d) : ℝ) =
    2⁻¹ * (inner ℝ (a * c) (b * d) - inner ℝ (a * d) (b * c)) := by
  rw [inner_dd, ev_dd_apply, inner_sub_right, ← inner_mul c a, ← inner_mul d a, mul_comm c a,
    mul_comm d a, mul_comm d b, mul_comm c b]

theorem inner_dd_self (a b : Albert) : (inner ℝ (dd a b) (dd a b) : ℝ) = 2⁻¹ * curv a b := by
  rw [inner_dd_dd, curv, mul_comm b a]

/-- Proposition 3.1 (i): the derivations `D_{a,b}` span `𝔣₄`. -/
theorem span_dd : Submodule.span ℝ (Set.range fun p : Albert × Albert => dd p.1 p.2) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro X hX
  refine ev_injective (LinearMap.ext fun b => ?_)
  rw [map_zero, LinearMap.zero_apply]
  refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
  have h := (Submodule.mem_orthogonal _ _).1 hX (dd (ev X b) b)
    (Submodule.subset_span ⟨(_, _), rfl⟩)
  rw [inner_dd] at h
  linarith

/-! ### Traces over an orthonormal basis -/

section Basis

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (e : OrthonormalBasis ι ℝ Albert)
  (t : OrthonormalBasis κ ℝ f4)

lemma sum_inner_mul_inner' {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : OrthonormalBasis ι ℝ F) (x y : F) :
    ∑ i, (inner ℝ x (e i) : ℝ) * inner ℝ y (e i) = inner ℝ x y := by
  rw [← e.sum_inner_mul_inner x y]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm y]

/-- `T(x, X y) = 2 ⟨D_{x,y}, X⟩_rt`. -/
lemma inner_ev (x y : Albert) (X : f4) : (inner ℝ x (ev X y) : ℝ) = 2 * inner ℝ (dd x y) X := by
  rw [inner_dd]; ring

/-- `∑_C T(x, T_C y) T(z, T_C w) = 4 ⟨D_{x,y}, D_{z,w}⟩`. -/
lemma sum_inner_ev_mul (x y z w : Albert) :
    ∑ c, (inner ℝ x (ev (t c) y) : ℝ) * inner ℝ z (ev (t c) w) =
      4 * inner ℝ (dd x y) (dd z w) := by
  rw [← sum_inner_mul_inner' t, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [inner_ev, inner_ev]; ring

lemma sum_dd_dd (x y : Albert) : ∑ i, (inner ℝ (dd (e i) x) (dd (e i) y) : ℝ) =
    3 * inner ℝ x y - tr x * tr y := by
  simp only [inner_dd_dd, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have h : ∀ i, (inner ℝ (e i * y) (x * e i) : ℝ) = inner ℝ (e i * (e i * x)) y := fun i => by
    rw [inner_mul, real_inner_comm, mul_comm x]
  rw [← sum_inner, sum_mul_self, Finset.sum_congr rfl fun i _ => h i, ← sum_inner, sum_mul_mul,
    inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_one, inner_one,
    ← inner_eq_tr]
  simp only [RCLike.conj_to_real]
  ring

/-- The Casimir sum on the Albert algebra, `∑_C ⟨T_C x, T_C y⟩ = 12 T(x, y) - 4 tr x tr y`; on the
traceless part it is `12`. -/
theorem sum_ev_ev (x y : Albert) :
    ∑ c, (inner ℝ (ev (t c) x) (ev (t c) y) : ℝ) = 12 * inner ℝ x y - 4 * (tr x * tr y) := by
  let e := unitBasis Oct.stdBasis
  have h : ∀ c, (inner ℝ (ev (t c) x) (ev (t c) y) : ℝ) =
      ∑ i, inner ℝ (e i) (ev (t c) x) * inner ℝ (e i) (ev (t c) y) := fun c => by
    rw [← sum_inner_mul_inner' e]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, real_inner_comm (e i)]
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_comm]
  simp only [sum_inner_ev_mul, ← Finset.mul_sum, sum_dd_dd]
  ring

lemma sum_ev_ev_apply (x : Albert) :
    ∑ c, ev (t c) (ev (t c) x) = (-12 : ℝ) • x + (4 * tr x) • (1 : Albert) := by
  refine ext_inner_right ℝ fun y => ?_
  have h : ∀ c, (inner ℝ (ev (t c) (ev (t c) x)) y : ℝ) =
      -inner ℝ (ev (t c) x) (ev (t c) y) := fun c => ev_skew _ _ _
  rw [sum_inner, Finset.sum_congr rfl fun c _ => h c, Finset.sum_neg_distrib, sum_ev_ev,
    inner_add_left, inner_smul_left, inner_smul_left, inner_one]
  simp only [RCLike.conj_to_real]
  ring

/-- `dim 𝔣₄ = 52`. -/
theorem finrank_f4 : Module.finrank ℝ f4 = 52 := by
  let e := unitBasis Oct.stdBasis
  let t := stdOrthonormalBasis ℝ f4
  have h1 : (Module.finrank ℝ f4 : ℝ) = ∑ c, inner ℝ (t c) (t c) := by
    simp
  have h2 : ∑ c, (inner ℝ (t c) (t c) : ℝ) = 52 := by
    simp only [inner_f4_eq_sum e, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_ev_ev, inner_self_eq_one, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_one,
      sum_inner_mul_inner']
    rw [inner_one, tr_one, Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  exact_mod_cast h1.trans h2

/-- A map and its transpose have the same trace. -/
lemma trace_eq_of_adjoint {f g : Module.End ℝ Albert}
    (h : ∀ x y, (inner ℝ (f x) y : ℝ) = inner ℝ x (g y)) :
    trace ℝ Albert f = trace ℝ Albert g := by
  let e := unitBasis Oct.stdBasis
  rw [LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e]
  exact Finset.sum_congr rfl fun i _ => by rw [← h, real_inner_comm]

/-- `tr (L_b L_a X) = 3 ⟨D_{a,b}, X⟩_rt`. -/
lemma trace_L_L_ev (a b : Albert) (X : f4) :
    trace ℝ Albert (L b * (L a * ev X)) = 3 * inner ℝ (dd a b) X := by
  have h1 : trace ℝ Albert (L a * (L b * ev X)) = -trace ℝ Albert (L b * (L a * ev X)) := by
    have h : trace ℝ Albert (L a * (L b * ev X)) = trace ℝ Albert (-(ev X * (L b * L a))) :=
      trace_eq_of_adjoint fun x y => by
        simp only [Module.End.mul_apply, LinearMap.neg_apply, L_apply, inner_neg_right, inner_mul,
          ev_skew]
    rw [h, map_neg, LinearMap.trace_mul_comm, mul_assoc]
  have h2 := inner_f4 (dd a b) X
  rw [ev_dd, sub_mul, map_sub, mul_assoc, mul_assoc, h1] at h2
  linarith

/-- `∑ eᵢ ∘ X eᵢ = 0`. -/
lemma sum_mul_ev (X : f4) : ∑ i, e i * ev X (e i) = 0 := by
  have h : ev X (∑ i, e i * e i) = (2 : ℝ) • ∑ i, e i * ev X (e i) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ev_mul, mul_comm (ev X (e i)), two_smul]
  rw [sum_mul_self, map_smul, ev_one, smul_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left two_ne_zero

lemma sum_dd_ev_ev (a b : Albert) : ∑ c, dd (ev (t c) a) (ev (t c) b) = (3 : ℝ) • dd a b := by
  refine ext_inner_right ℝ fun X => ?_
  let e := unitBasis Oct.stdBasis
  have h : ∀ c, (inner ℝ (dd (ev (t c) a) (ev (t c) b)) X : ℝ) =
      -(2⁻¹ * ∑ i, inner ℝ (e i) (ev (t c) a) * inner ℝ (ev X (e i)) (ev (t c) b)) := fun c => by
    rw [inner_dd, ← sum_inner_mul_inner' e, ← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [real_inner_comm, real_inner_comm (e i), ev_skew]
    ring
  rw [sum_inner, Finset.sum_congr rfl fun c _ => h c, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  simp only [sum_inner_ev_mul, ← Finset.mul_sum, inner_dd_dd, Finset.sum_sub_distrib]
  rw [← sum_inner, sum_mul_ev, inner_zero_left, inner_smul_left, RCLike.conj_to_real,
    ← trace_L_L_ev, LinearMap.trace_eq_sum_inner _ e]
  have h2 : ∀ i, (inner ℝ (e i * b) (a * ev X (e i)) : ℝ) =
      inner ℝ (e i) ((L b * (L a * ev X)) (e i)) := fun i => by
    rw [mul_comm, inner_mul]; rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  ring

/-- The Casimir sum on `𝔣₄`: `∑_C ad T_C ad T_C = -18`, so `C₂(𝔣₄) = 18 = 2 h^∨`. -/
theorem sum_lie_lie (X : f4) : ∑ c, ⁅t c, ⁅t c, X⁆⁆ = -((18 : ℝ) • X) := by
  have hX : X ∈ Submodule.span ℝ (Set.range fun p : Albert × Albert => dd p.1 p.2) := by
    rw [span_dd]; trivial
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    have h : ∀ c, ⁅t c, ⁅t c, dd a b⁆⁆ = dd (ev (t c) (ev (t c) a)) b +
        (2 : ℝ) • dd (ev (t c) a) (ev (t c) b) + dd a (ev (t c) (ev (t c) b)) := fun c => by
      rw [lie_dd, lie_add, lie_dd, lie_dd]; module
    simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum, sum_dd_ev_ev, ← map_sum,
      ← LinearMap.sum_apply, sum_ev_ev_apply]
    rw [map_add, map_add, LinearMap.add_apply, map_smul, map_smul, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, dd_one, dd_swap b 1, dd_one]
    module
  | zero => simp
  | add x y _ _ hx hy => simp only [lie_add, Finset.sum_add_distrib, hx, hy, smul_add, neg_add]
  | smul r x _ hx =>
    simp only [lie_smul, ← Finset.smul_sum, hx, smul_neg, smul_comm r]

/-- The root form is `-1/18` of the Killing form: `tr(ad X ad Y) = -18 ⟨X, Y⟩_rt`. -/
theorem killing (X Y : f4) :
    trace ℝ f4 (LieAlgebra.ad ℝ f4 X * LieAlgebra.ad ℝ f4 Y) = -(18 * inner ℝ X Y) := by
  let t := stdOrthonormalBasis ℝ f4
  rw [LinearMap.trace_eq_sum_inner _ t]
  have h : ∀ c, (inner ℝ (t c) ((LieAlgebra.ad ℝ f4 X * LieAlgebra.ad ℝ f4 Y) (t c)) : ℝ) =
      inner ℝ ⁅t c, ⁅t c, X⁆⁆ Y := fun c => by
    rw [Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← inner_lie, ← inner_lie,
      ← lie_skew, inner_neg_left, inner_lie, ← lie_skew, inner_neg_right, neg_neg,
      real_inner_comm]
  rw [Finset.sum_congr rfl fun c _ => h c, ← sum_inner, sum_lie_lie, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real]

end Basis

end

end WeightFourDatum
