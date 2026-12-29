/-
"Albert 27", Sections 9 and 10 (Theorems 9.9, 10.2, 10.3): the cubic in the affine algebra of the
curvature envelope.

For a carrier `E` the Lie algebra `Der ⊕ V` has the affine algebra with the modes `X_n(x)`, `x` in
`V`, and `J_n(A)`, `A` a derivation. A `VacuumModule` is a module with a vector `|0⟩` that is killed
by the modes with `n ≥ 0`. The universal affine vertex algebra `V^k(e₆)` and its quotients are
examples, with `ℓ = k/2`. So an identity between states that is proved here for all vacuum modules
holds in them. `V^k(e₆)` is constructed in `UniversalE6.lean`.

The cubic is `Ŵ = ⅙ Σ c(e_i,e_j,e_l) X_{-1}(e_i)X_{-1}(e_j)X_{-1}(e_l)|0⟩`. We compute all its
nonnegative modes. The formula for `X_1(x)Ŵ` uses only the contractions of `Contractions.lean`. The
paper gets the vanishing of the other modes from the decomposition of tensor products of `F₄`; here
`J_1(A)Ŵ = 0` comes from the trace identity of `DerTrace.lean`, and the others from symmetry.
-/
import Albert27.DerTrace

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open LinearMap (trace)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ### Sums against the cubic tensor -/

section Sums

variable {V M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]
  {ι : Type*} [Fintype ι]

/-- `Σ c(e_i,e_j,e_l) f(e_i,e_j,e_l)`. -/
def cSum (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) (f : V → V → V → M) : M :=
  ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) • f (b i) (b j) (b l)

variable {E : EiconalAlgebra ℝ V} {b : Basis ι ℝ V}

lemma cSum_swap (f : V → V → V → M) : cSum E b f = cSum E b fun u v w => f v u w := by
  rw [cSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [E.c_swap]

lemma cSum_swap' (f : V → V → V → M) : cSum E b f = cSum E b fun u v w => f u w v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [E.c_swap']

lemma cSum_add (f g : V → V → V → M) :
    cSum E b (fun u v w => f u v w + g u v w) = cSum E b f + cSum E b g := by
  simp only [cSum, smul_add, Finset.sum_add_distrib]

lemma cSum_zero : cSum E b (fun _ _ _ => (0 : M)) = 0 := by
  simp only [cSum, smul_zero, Finset.sum_const_zero]

lemma cSum_map {M' : Type*} [AddCommGroup M'] [Module ℝ M'] (T : M →ₗ[ℝ] M') (f : V → V → V → M) :
    T (cSum E b f) = cSum E b fun u v w => T (f u v w) := by
  simp only [cSum, map_sum, map_smul]

lemma cSum_alt {f : V → V → V → M} (h : ∀ u v w, f u v w = -f v u w) : cSum E b f = 0 := by
  have h1 : cSum E b f = -cSum E b f := by
    conv_lhs => rw [cSum_swap]
    simp only [cSum, ← Finset.sum_neg_distrib, ← smul_neg, ← h]
  have h2 : (2 : ℝ) • cSum E b f = 0 := by
    rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable [DecidableEq ι] (hb : IsONB E b)

include hb

/-- The sum over the last index replaces it by the product of the first two. -/
lemma cSum_last {f : V → V → V → M} (h : ∀ u v, IsLinearMap ℝ (f u v)) :
    cSum E b f = ∑ i, ∑ j, f (b i) (b j) (E.mul (b i) (b j)) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    sum_form_map hb ((h (b i) (b j)).mk') (E.mul (b i) (b j))

/-- The sum over the middle index replaces it by the product of the other two. -/
lemma cSum_mid {f : V → V → V → M} (h : ∀ u w, IsLinearMap ℝ fun v => f u v w) :
    cSum E b f = ∑ i, ∑ l, f (b i) (E.mul (b i) (b l)) (b l) := by
  rw [cSum_swap', cSum_last hb h]

/-- Moving a linear map to the other side in `Σ g(Ae_i, e_i)`. -/
lemma sum_move {g : V → V → M} (h1 : ∀ v, IsLinearMap ℝ fun u => g u v)
    (h2 : ∀ u, IsLinearMap ℝ (g u)) {A A' : Module.End ℝ V}
    (h : ∀ x y, E.B (A x) y = E.B x (A' y)) : ∑ i, g (A (b i)) (b i) = ∑ i, g (b i) (A' (b i)) :=
  hb.sum_adj h (LinearMap.mk₂ ℝ g (fun x y z => (h1 z).map_add x y)
    (fun a x y => (h1 y).map_smul a x) (fun x y z => (h2 x).map_add y z)
    fun a x y => (h2 x).map_smul a y)

end Sums

/-! ### Vacuum modules -/

section Modules

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- The derivation `D_{x,y}`, bilinear in `x` and `y`. -/
def innerDer (hE : IsCarrier E) : V →ₗ[ℝ] V →ₗ[ℝ] E.kerDefect :=
  LinearMap.mk₂ ℝ (fun x y => ⟨E.delta x y, delta_mem_kerDefect hE.nondeg x y⟩)
    (fun x x' y => Subtype.ext (delta_add_left _ x x' y))
    (fun a x y => Subtype.ext (by
      change E.delta (a • x) y = a • E.delta x y
      ext z; simp only [delta_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; module))
    (fun x y y' => Subtype.ext (delta_add_right _ x y y'))
    (fun a x y => Subtype.ext (by
      change E.delta x (a • y) = a • E.delta x y
      ext z; simp only [delta_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; module))

lemma innerDer_coe (hE : IsCarrier E) (x y : V) :
    (innerDer hE x y : Module.End ℝ V) = E.delta x y := rfl

lemma innerDer_swap (hE : IsCarrier E) (x y : V) : innerDer hE y x = -innerDer hE x y :=
  Subtype.ext (E.delta_swap x y)

/-- A module of the affine algebra of `Der ⊕ V` with a vacuum vector. The brackets are
`[X_m(x), X_n(y)] = J_{m+n}(D_{x,y}) + mℓ B(x,y) δ_{m+n,0}`, `[J_m(A), X_n(x)] = X_{m+n}(Ax)` and
`[J_m(A), J_n(A')] = J_{m+n}([A,A']) + mℓ (12/(n+10)) Tr_V(AA') δ_{m+n,0}`. For the carrier of
dimension 26 this is the affine algebra of `e₆` at the level `k = 2ℓ`: by Lemma 9.7 the invariant
form with long roots of squared length 2 is `½B` on `V`. The coefficient in the third bracket is
forced by the Jacobi identity, because `Tr(D_{x,y}A) = ((n+10)/12) B(Ax,y)` (`trace_delta_der`).
The coefficients are in a field `K` that contains `ℝ`, such as `ℂ`. The labels `x` and `A` are real;
the extension to `K ⊗ V` is linear. -/
structure VacuumModule (hE : IsCarrier E) (K M : Type*) [Field K] [Algebra ℝ K] [AddCommGroup M]
    [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] (ℓ : K) where
  /-- The modes of `V`. -/
  X : ℤ → V →ₗ[ℝ] Module.End K M
  /-- The modes of the derivations. -/
  J : ℤ → E.kerDefect →ₗ[ℝ] Module.End K M
  /-- The vacuum. -/
  vac : M
  comm_X_X : ∀ m n x y u, X m x (X n y u) = X n y (X m x u) + J (m + n) (innerDer hE x y) u +
    if m + n = 0 then ((m : K) * ℓ) • E.B x y • u else 0
  comm_J_X : ∀ m n (A : E.kerDefect) x u, J m A (X n x u) =
    X n x (J m A u) + X (m + n) ((A : Module.End ℝ V) x) u
  comm_J_J : ∀ m n (A A' : E.kerDefect) u, J m A (J n A' u) =
    J n A' (J m A u) + J (m + n) ⁅A, A'⁆ u + if m + n = 0 then ((m : K) * ℓ) •
      (12 / ((finrank ℝ V : ℝ) + 10) * trace ℝ V ((A : Module.End ℝ V) * A')) • u else 0
  X_vac : ∀ n, 0 ≤ n → ∀ x, X n x vac = 0
  J_vac : ∀ n, 0 ≤ n → ∀ A, J n A vac = 0

section VacuumModuleDecls

variable {hE : IsCarrier E} {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M]
  [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {ℓ : K} (S : VacuumModule hE K M ℓ)

/-! ### Modes on two and three factors -/

/-- `X_{-1}(v)X_{-1}(w)|0⟩`. -/
def VacuumModule.two (v w : V) : M := S.X (-1) v (S.X (-1) w S.vac)

/-- `X_{-1}(u)X_{-1}(v)X_{-1}(w)|0⟩`. -/
def VacuumModule.three (u v w : V) : M := S.X (-1) u (S.two v w)

lemma VacuumModule.lin_apply (n : ℤ) (u : M) : IsLinearMap ℝ fun x => S.X n x u :=
  ⟨fun x y => by rw [map_add, LinearMap.add_apply],
    fun a x => by rw [map_smul, LinearMap.smul_apply]⟩

lemma VacuumModule.lin_J (n : ℤ) (u : M) : IsLinearMap ℝ fun A => S.J n A u :=
  ⟨fun x y => by rw [map_add, LinearMap.add_apply],
    fun a x => by rw [map_smul, LinearMap.smul_apply]⟩

lemma VacuumModule.lin_right (T : Module.End K M) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f : W → M}
    (h : IsLinearMap ℝ f) : IsLinearMap ℝ fun x => T (f x) :=
  ⟨fun x y => by rw [h.map_add, map_add],
    fun a x => by rw [h.map_smul, LinearMap.map_smul_of_tower]⟩

lemma VacuumModule.lin_comp {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W']
    [Module ℝ W']
    {f : W → M} (h : IsLinearMap ℝ f) (T : W' →ₗ[ℝ] W) : IsLinearMap ℝ fun x => f (T x) :=
  ⟨fun x y => by rw [map_add, h.map_add], fun a x => by rw [map_smul, h.map_smul]⟩

lemma VacuumModule.two_left (w : V) : IsLinearMap ℝ fun v => S.two v w := S.lin_apply _ _

lemma VacuumModule.two_right (v : V) : IsLinearMap ℝ (S.two v) := lin_right _ (S.lin_apply _ _)

lemma VacuumModule.three_one (v w : V) : IsLinearMap ℝ fun u => S.three u v w := S.lin_apply _ _

lemma VacuumModule.three_two (u w : V) : IsLinearMap ℝ fun v => S.three u v w :=
  lin_right _ (S.two_left _)

lemma VacuumModule.three_three (u v : V) : IsLinearMap ℝ (S.three u v) := lin_right _
    (S.two_right _)

lemma VacuumModule.J_one {n : ℤ} (hn : 0 ≤ n) (A : E.kerDefect) (w : V) :
    S.J n A (S.X (-1) w S.vac) = S.X (n + -1) ((A : Module.End ℝ V) w) S.vac := by
  rw [S.comm_J_X, S.J_vac n hn, map_zero, zero_add]

lemma VacuumModule.J_one_pos {n : ℤ} (hn : 1 ≤ n) (A : E.kerDefect) (w : V) :
    S.J n A (S.X (-1) w S.vac) = 0 := by
  rw [S.J_one (by omega), S.X_vac _ (by omega)]

lemma VacuumModule.X_one {n : ℤ} (hn : 1 ≤ n) (x w : V) : S.X n x (S.X (-1) w S.vac) =
    if n = 1 then ℓ • E.B x w • S.vac else 0 := by
  rw [S.comm_X_X, S.X_vac n (by omega), S.J_vac _ (by omega), map_zero, zero_add, zero_add]
  by_cases h : n = 1
  · subst h; rw [ite_eq_left (by norm_num), ite_eq_left rfl, Int.cast_one, one_mul]
  · rw [ite_eq_right (by omega), ite_eq_right h]

lemma VacuumModule.X_zero_one (x w : V) :
    S.X 0 x (S.X (-1) w S.vac) = S.J (-1) (innerDer hE x w) S.vac := by
  rw [S.comm_X_X, S.X_vac 0 le_rfl, map_zero, zero_add, ite_eq_right (by norm_num), add_zero,
    zero_add]

lemma VacuumModule.J_zero_two (A : E.kerDefect) (v w : V) : S.J 0 A (S.two v w) =
    S.two ((A : Module.End ℝ V) v) w + S.two v ((A : Module.End ℝ V) w) := by
  rw [two, S.comm_J_X, S.J_one le_rfl, zero_add, add_comm]; rfl

lemma VacuumModule.J_one_two (A : E.kerDefect) (v w : V) : S.J 1 A (S.two v w) =
    S.J (-1) (innerDer hE ((A : Module.End ℝ V) v) w) S.vac := by
  rw [two, S.comm_J_X, S.J_one_pos le_rfl, map_zero, zero_add, add_neg_cancel, S.X_zero_one]

lemma VacuumModule.J_big_two {n : ℤ} (hn : 2 ≤ n) (A : E.kerDefect) (v w : V) : S.J n A
    (S.two v w) =
    if n = 2 then ℓ • E.B ((A : Module.End ℝ V) v) w • S.vac else 0 := by
  rw [two, S.comm_J_X, S.J_one_pos (by omega), map_zero, zero_add, S.X_one (by omega)]
  by_cases h : n = 2
  · subst h; rw [ite_eq_left (by norm_num), ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- The formula in the proof of Theorem 9.9 for `X_1(y)X_{-1}(u)X_{-1}(v)|0⟩`. -/
lemma VacuumModule.X_one_two (x v w : V) : S.X 1 x (S.two v w) = S.X (-1) (E.delta x v w) S.vac +
    ℓ • E.B x v • S.X (-1) w S.vac + ℓ • E.B x w • S.X (-1) v S.vac := by
  rw [two, S.comm_X_X, S.X_one le_rfl, add_neg_cancel, S.J_one le_rfl, ite_eq_left rfl,
    ite_eq_left rfl, map_smul, LinearMap.map_smul_of_tower, Int.cast_one, one_mul, zero_add,
    innerDer_coe]
  abel

lemma VacuumModule.X_two_two (x v w : V) : S.X 2 x (S.two v w) = 0 := by
  rw [two, S.comm_X_X, S.X_one one_le_two, ite_eq_right (by norm_num), map_zero, zero_add,
    S.J_one_pos (by norm_num), ite_eq_right (by norm_num), zero_add]

lemma VacuumModule.X_big_two {n : ℤ} (hn : 2 ≤ n) (x v w : V) : S.X n x (S.two v w) = 0 := by
  rw [two, S.comm_X_X, S.X_one (by omega), ite_eq_right (by omega), map_zero, zero_add,
    S.J_one_pos (by omega), ite_eq_right (by omega), zero_add]

lemma VacuumModule.X_zero_two (x v w : V) : S.X 0 x (S.two v w) = S.X (-2) (E.delta x v w) S.vac +
    S.X (-1) w (S.J (-1) (innerDer hE x v) S.vac) +
      S.X (-1) v (S.J (-1) (innerDer hE x w) S.vac) := by
  rw [two, S.comm_X_X, S.X_zero_one, ite_eq_right (by norm_num), add_zero, zero_add, S.comm_J_X,
    show (-1 : ℤ) + -1 = -2 by norm_num, innerDer_coe]
  abel

/-! ### The cubic -/

variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ V)

/-- `Ŵ = ⅙ Σ c(e_i,e_j,e_l) X_{-1}(e_i)X_{-1}(e_j)X_{-1}(e_l)|0⟩`. -/
def VacuumModule.cubic : M := (6 : ℝ)⁻¹ • cSum E b S.three

/-- `Σ_j X_{-1}(x * e_j)X_{-1}(e_j)|0⟩`. -/
def VacuumModule.pairSum (x : V) : M := ∑ j, S.two (E.mul x (b j)) (b j)

variable {b}

lemma VacuumModule.map_cubic (T : Module.End K M) :
    T (S.cubic b) = (6 : ℝ)⁻¹ • cSum E b fun u v w => T (S.three u v w) := by
  rw [cubic, LinearMap.map_smul_of_tower]
  congr 1
  exact cSum_map (T.restrictScalars ℝ) _

variable [DecidableEq ι] (hb : IsONB E b)

include hb

omit [DecidableEq ι] hb in
/-- **Theorem 9.9 (i)**, the independence of the order of the modes. The commutators of the modes
cancel in the sum, because `c` is symmetric and `D` is alternating. -/
theorem VacuumModule.cubic_order :
    (∀ (l : ι) (u : M), ∑ i, ∑ j, E.c (b i) (b j) (b l) •
      (S.X (-1) (b i) (S.X (-1) (b j) u) - S.X (-1) (b j) (S.X (-1) (b i) u)) = 0) ∧
    cSum E b S.three = cSum E b (fun u v w => S.three v u w) ∧
    cSum E b S.three = cSum E b (fun u v w => S.three u w v) ∧
    cSum E b S.three = cSum E b (fun u v w => S.three v w u) ∧
    cSum E b S.three = cSum E b (fun u v w => S.three w u v) ∧
    cSum E b S.three = cSum E b (fun u v w => S.three w v u) := by
  refine ⟨fun l u => ?_, cSum_swap _, cSum_swap' _, ?_, ?_, ?_⟩
  · have h1 : ∑ i, ∑ j, E.c (b i) (b j) (b l) •
        (S.X (-1) (b i) (S.X (-1) (b j) u) - S.X (-1) (b j) (S.X (-1) (b i) u)) =
        -∑ i, ∑ j, E.c (b i) (b j) (b l) •
        (S.X (-1) (b i) (S.X (-1) (b j) u) - S.X (-1) (b j) (S.X (-1) (b i) u)) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [MetricAlgebra.c, MetricAlgebra.c, E.comm (b j)]
      module
    have h2 : (2 : ℝ) • ∑ i, ∑ j, E.c (b i) (b j) (b l) •
        (S.X (-1) (b i) (S.X (-1) (b j) u) - S.X (-1) (b j) (S.X (-1) (b i) u)) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · rw [cSum_swap', cSum_swap]
  · rw [cSum_swap, cSum_swap']
  · rw [cSum_swap, cSum_swap', cSum_swap]

/-- **Theorem 9.9 (iii)**, first formula, for every carrier: `X_1(x)Ŵ` is
`(ℓ/2 + (n-2)/16) Σ_j X_{-1}(x * e_j)X_{-1}(e_j)|0⟩`. -/
theorem VacuumModule.X_one_cubic (x : V) : S.X 1 x (S.cubic b) =
    (ℓ / 2 + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 16)) • S.pairSum b x := by
  have := hE.finite
  -- the three terms with a derivation
  have hc : ∀ l, ∑ i, E.delta x (b i) (E.mul (b i) (b l)) =
      (((finrank ℝ V : ℝ) - 2) / 8) • E.mul x (b l) := fun l => by
    have := contr_der_two hE hb (b l) x
    rw [E.comm (b l) x] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [E.comm]
  have sym : ∑ j, S.two (b j) (E.mul x (b j)) = S.pairSum b x :=
    (sum_move hb (g := S.two) S.two_left S.two_right (A := E.L x) (A' := E.L x)
      (E.mul_adj x)).symm
  have a1 : cSum E b (fun u v w => S.two (E.delta x u v) w) =
      (((finrank ℝ V : ℝ) - 2) / 8) • S.pairSum b x := by
    rw [cSum_mid hb fun u w => lin_comp (S.two_left w) (E.delta x u), Finset.sum_comm, pairSum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← (S.two_left (b l)).map_smul, ← hc l]
    exact (map_sum ((S.two_left (b l)).mk') _ _).symm
  have a2 : cSum E b (fun u v w => S.two v (E.delta x u w)) =
      (((finrank ℝ V : ℝ) - 2) / 8) • S.pairSum b x := by
    rw [cSum_last hb fun u v => lin_comp (S.two_right v) (E.delta x u), Finset.sum_comm, ← sym,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (S.two_right (b j)).map_smul, ← hc j]
    exact (map_sum ((S.two_right (b j)).mk') _ _).symm
  have a3 : cSum E b (fun u v w => S.two u (E.delta x v w)) =
      (((finrank ℝ V : ℝ) - 2) / 8) • S.pairSum b x := by rw [cSum_swap, a2]
  -- the three central terms
  have hx : ∀ j l, ∑ i, E.B x (b i) * E.c (b i) (b j) (b l) = E.B (E.mul x (b j)) (b l) :=
    fun j l => by
      have := sum_form_map hb ((E.B.flip (b l)) ∘ₗ E.mul.flip (b j)) x
      exact this
  have c1 : cSum E b (fun u v w => ℓ • E.B x u • S.two v w) = ℓ • S.pairSum b x := by
    have h1 : cSum E b (fun u v w => ℓ • E.B x u • S.two v w) =
        ℓ • ∑ j, ∑ l, ∑ i, (E.B x (b i) * E.c (b i) (b j) (b l)) • S.two (b j) (b l) := by
      rw [cSum, Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm (E.c _ _ _) ℓ, smul_smul, mul_comm]
    rw [h1, ← sym]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Eq.trans ?_ (sum_form_map hb ((S.two_right (b j)).mk') (E.mul x (b j)))
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul, hx]
    rfl
  have c2 : cSum E b (fun u v w => ℓ • E.B x v • S.two u w) = ℓ • S.pairSum b x := by
    rw [cSum_swap, c1]
  have c3 : cSum E b (fun u v w => ℓ • E.B x w • S.two u v) = ℓ • S.pairSum b x := by
    rw [cSum_swap', c2]
  have key : ∀ u v w, S.X 1 x (S.three u v w) = S.two (E.delta x u v) w +
      S.two v (E.delta x u w) + ℓ • E.B x u • S.two v w + S.two u (E.delta x v w) +
        ℓ • E.B x v • S.two u w + ℓ • E.B x w • S.two u v := fun u v w => by
    rw [three, S.comm_X_X, S.X_one_two, add_neg_cancel, S.J_zero_two, ite_eq_left rfl]
    simp only [map_add, map_smul, LinearMap.map_smul_of_tower, Int.cast_one, one_mul,
      innerDer_coe, two]
    abel
  rw [S.map_cubic]
  simp only [key]
  rw [cSum_add, cSum_add, cSum_add, cSum_add, cSum_add, a1, a2, a3, c1, c2, c3]
  have hK : ∀ (r : ℝ) (m : M), r • m = algebraMap ℝ K r • m := fun r m =>
    (algebraMap_smul K r m).symm
  have h2 : (2 : K) ≠ 0 := by
    have := (map_ne_zero (algebraMap ℝ K)).2 (two_ne_zero (α := ℝ))
    rwa [map_ofNat] at this
  have h6 : (6 : K) ≠ 0 := by
    have := (map_ne_zero (algebraMap ℝ K)).2 (by norm_num : (6 : ℝ) ≠ 0)
    rwa [map_ofNat] at this
  simp only [hK, ← add_smul, smul_smul]
  congr 1
  have e : ((finrank ℝ V : ℝ) - 2) / 16 = 2⁻¹ * (((finrank ℝ V : ℝ) - 2) / 8) := by ring
  rw [e, map_mul, map_inv₀, map_inv₀, map_ofNat, map_ofNat]
  field_simp
  ring

/-- The second step of Theorem 9.9 (iii), for every carrier. -/
theorem VacuumModule.X_one_pairSum (x y : V) : S.X 1 y (S.pairSum b x) =
    (2 * ℓ + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 8)) •
      S.X (-1) (E.mul x y) S.vac := by
  have := hE.finite
  have h1 : ∑ j, S.X (-1) (E.delta y (E.mul x (b j)) (b j)) S.vac =
      (((finrank ℝ V : ℝ) - 2) / 8) • S.X (-1) (E.mul x y) S.vac := by
    rw [← (S.lin_apply (-1) S.vac).map_smul, ← contr_der_three hE hb x y]
    exact (map_sum ((S.lin_apply (-1) S.vac).mk') _ _).symm
  have h2 : ∑ j, E.B y (E.mul x (b j)) • S.X (-1) (b j) S.vac = S.X (-1) (E.mul x y) S.vac := by
    refine Eq.trans ?_ (sum_form_map hb ((S.lin_apply (-1) S.vac).mk') (E.mul x y))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [E.mul_adj x y]; rfl
  have h3 : ∑ j, E.B y (b j) • S.X (-1) (E.mul x (b j)) S.vac = S.X (-1) (E.mul x y) S.vac :=
    sum_form_map hb ((S.lin_apply (-1) S.vac).mk' ∘ₗ E.mul x) y
  rw [pairSum, map_sum]
  simp only [S.X_one_two]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h1, h2,
    h3, ← algebraMap_smul K (((finrank ℝ V : ℝ) - 2) / 8), ← add_smul, ← add_smul]
  congr 1
  ring

/-- **Theorem 9.9 (iii)**, second formula, for every carrier. -/
theorem VacuumModule.X_one_X_one_cubic (x y : V) : S.X 1 y (S.X 1 x (S.cubic b)) =
    ((ℓ / 2 + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 16)) *
      (2 * ℓ + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 8))) •
        S.X (-1) (E.mul x y) S.vac := by
  rw [S.X_one_cubic hb, map_smul, S.X_one_pairSum hb, smul_smul]

/-! ### The other nonnegative modes -/

/-- `Ŵ` is invariant under the zero modes of the derivations. -/
theorem VacuumModule.J_zero_cubic (A : E.kerDefect) : S.J 0 A (S.cubic b) = 0 := by
  have hsk : ∀ x y, E.B ((A : Module.End ℝ V) x) y = E.B x ((-(A : Module.End ℝ V)) y) :=
    fun x y => by rw [der_skew A.2, LinearMap.neg_apply, map_neg]
  have key : ∀ u v w, S.J 0 A (S.three u v w) = S.three ((A : Module.End ℝ V) u) v w +
      S.three u ((A : Module.End ℝ V) v) w + S.three u v ((A : Module.End ℝ V) w) :=
    fun u v w => by
      rw [three, S.comm_J_X, S.J_zero_two, zero_add, map_add]
      simp only [three]
      abel
  have inv : ∀ u v w, E.c ((A : Module.End ℝ V) u) v w + E.c u ((A : Module.End ℝ V) v) w +
      E.c u v ((A : Module.End ℝ V) w) = 0 := fun u v w => by
    simp only [MetricAlgebra.c]
    rw [← neg_eq_iff_eq_neg.2 (der_skew A.2 (E.mul u v) w), der_mul hE.nondeg A.2, map_add,
      LinearMap.add_apply]
    ring
  have m1 : cSum E b (fun u v w => S.three ((A : Module.End ℝ V) u) v w) =
      ∑ i, ∑ j, ∑ l, (-E.c ((A : Module.End ℝ V) (b i)) (b j) (b l)) •
        S.three (b i) (b j) (b l) := by
    rw [cSum, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := sum_move hb (g := fun u v => E.c v (b j) (b l) • S.three u (b j) (b l))
      (fun v => ⟨fun x y => by rw [(S.three_one _ _).map_add, smul_add], fun a x => by
        rw [(S.three_one _ _).map_smul, smul_comm]⟩)
      (fun u => ⟨fun x y => by
        simp only [MetricAlgebra.c, map_add, LinearMap.add_apply, add_smul], fun a x => by
        simp only [MetricAlgebra.c, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]⟩) hsk
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [MetricAlgebra.c, LinearMap.neg_apply, map_neg]
  have m2 : cSum E b (fun u v w => S.three u ((A : Module.End ℝ V) v) w) =
      ∑ i, ∑ j, ∑ l, (-E.c (b i) ((A : Module.End ℝ V) (b j)) (b l)) •
        S.three (b i) (b j) (b l) := by
    rw [cSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := sum_move hb (g := fun u v => E.c (b i) v (b l) • S.three (b i) u (b l))
      (fun v => ⟨fun x y => by rw [(S.three_two _ _).map_add, smul_add], fun a x => by
        rw [(S.three_two _ _).map_smul, smul_comm]⟩)
      (fun u => ⟨fun x y => by
        simp only [MetricAlgebra.c, map_add, LinearMap.add_apply, add_smul], fun a x => by
        simp only [MetricAlgebra.c, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]⟩) hsk
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [MetricAlgebra.c, LinearMap.neg_apply, map_neg]
  have m3 : cSum E b (fun u v w => S.three u v ((A : Module.End ℝ V) w)) =
      ∑ i, ∑ j, ∑ l, (-E.c (b i) (b j) ((A : Module.End ℝ V) (b l))) •
        S.three (b i) (b j) (b l) := by
    rw [cSum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h := sum_move hb (g := fun u v => E.c (b i) (b j) v • S.three (b i) (b j) u)
      (fun v => ⟨fun x y => by rw [(S.three_three _ _).map_add, smul_add], fun a x => by
        rw [(S.three_three _ _).map_smul, smul_comm]⟩)
      (fun u => ⟨fun x y => by
        simp only [MetricAlgebra.c, map_add, add_smul], fun a x => by
        simp only [MetricAlgebra.c, map_smul, smul_eq_mul, mul_smul]⟩) hsk
    rw [h]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [MetricAlgebra.c, LinearMap.neg_apply, map_neg]
  rw [S.map_cubic]
  simp only [key]
  rw [cSum_add, cSum_add, m1, m2, m3]
  simp only [← Finset.sum_add_distrib, ← add_smul]
  rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_,
    smul_zero]
  rw [show -E.c ((A : Module.End ℝ V) (b i)) (b j) (b l) +
      -E.c (b i) ((A : Module.End ℝ V) (b j)) (b l) +
      -E.c (b i) (b j) ((A : Module.End ℝ V) (b l)) = 0 by linarith [inv (b i) (b j) (b l)],
    zero_smul]

/-- `J_1(A)Ŵ = 0` in dimension 26. This is where the trace identity is used. -/
theorem VacuumModule.J_one_cubic (hn : finrank ℝ V = 26) (A : E.kerDefect) : S.J 1 A
    (S.cubic b) = 0 := by
  have hz : ∀ l, ∑ i, innerDer hE ((A : Module.End ℝ V) (b i)) (E.mul (b i) (b l)) = 0 :=
    fun l => Subtype.ext (by
      refine Eq.trans ?_ (hE.sum_delta_der hn hb (b l) A.2)
      simp only [AddSubmonoidClass.coe_finsetSum, innerDer_coe]
      exact Finset.sum_congr rfl fun i _ => by rw [E.comm])
  have linR : ∀ (w u : V), IsLinearMap ℝ fun v => S.X (-1) w (S.J (-1) (innerDer hE u v) S.vac) :=
    fun w u => lin_right _ (lin_comp (S.lin_J (-1) S.vac) (innerDer hE u))
  -- the terms `X_{-1}(w) J_{-1}(D_{Au,v})|0⟩`
  have p1 : cSum E b (fun u v w =>
      S.X (-1) w (S.J (-1) (innerDer hE ((A : Module.End ℝ V) u) v) S.vac)) = 0 := by
    rw [cSum_mid hb fun u w => linR w _, Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := map_sum ((S.X (-1) (b l)).restrictScalars ℝ ∘ₗ (S.lin_J (-1) S.vac).mk')
      (fun i => innerDer hE ((A : Module.End ℝ V) (b i)) (E.mul (b i) (b l))) Finset.univ
    rw [hz, map_zero] at h
    exact h.symm
  have p2 : cSum E b (fun u v w =>
      S.X (-1) v (S.J (-1) (innerDer hE ((A : Module.End ℝ V) u) w) S.vac)) = 0 := by
    rw [cSum_swap', p1]
  have p3 : cSum E b (fun u v w =>
      S.X (-1) u (S.J (-1) (innerDer hE ((A : Module.End ℝ V) v) w) S.vac)) = 0 := by
    rw [cSum_swap, p2]
  have p4 : cSum E b (fun u v w =>
      S.X (-2) (E.delta ((A : Module.End ℝ V) u) v w) S.vac) = 0 := by
    have lin : ∀ u w, IsLinearMap ℝ fun v =>
        S.X (-2) (E.delta ((A : Module.End ℝ V) u) v w) S.vac := fun u w =>
      ⟨fun x y => by rw [delta_add_right, LinearMap.add_apply, map_add, LinearMap.add_apply],
        fun a x => by
          have : E.delta ((A : Module.End ℝ V) u) (a • x) w =
              a • E.delta ((A : Module.End ℝ V) u) x w := by
            simp only [delta_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; module
          rw [this, map_smul, LinearMap.smul_apply]⟩
    rw [cSum_mid hb lin, Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := map_sum ((S.lin_apply (-2) S.vac).mk')
      (fun i => E.delta ((A : Module.End ℝ V) (b i)) (E.mul (b i) (b l)) (b l)) Finset.univ
    have h' := LinearMap.congr_fun (hE.sum_delta_der hn hb (b l) A.2) (b l)
    simp only [LinearMap.sum_apply, LinearMap.zero_apply] at h'
    simp only [E.comm (b _) (b l)] at h
    rw [h', map_zero] at h
    simp only [E.comm (b _) (b l)]
    exact h.symm
  have key : ∀ u v w, S.J 1 A (S.three u v w) =
      S.X (-2) (E.delta ((A : Module.End ℝ V) u) v w) S.vac +
      S.X (-1) w (S.J (-1) (innerDer hE ((A : Module.End ℝ V) u) v) S.vac) +
      S.X (-1) v (S.J (-1) (innerDer hE ((A : Module.End ℝ V) u) w) S.vac) +
      S.X (-1) u (S.J (-1) (innerDer hE ((A : Module.End ℝ V) v) w) S.vac) := fun u v w => by
    rw [three, S.comm_J_X, S.J_one_two, add_neg_cancel, S.X_zero_two]
    abel
  rw [S.map_cubic]
  simp only [key]
  rw [cSum_add, cSum_add, cSum_add, p1, p2, p3, p4, add_zero, add_zero, add_zero, smul_zero]

/-- `J_2(A)Ŵ = 0` in dimension 26. -/
theorem VacuumModule.J_two_cubic (hn : finrank ℝ V = 26) (A : E.kerDefect) : S.J 2 A
    (S.cubic b) = 0 := by
  have hsk : ∀ x y, E.B ((A : Module.End ℝ V) x) y = E.B x ((-(A : Module.End ℝ V)) y) :=
    fun x y => by rw [der_skew A.2, LinearMap.neg_apply, map_neg]
  have hm : ∑ i, E.mul ((A : Module.End ℝ V) (b i)) (b i) = 0 := by
    have h1 := hb.sum_adj hsk E.mul
    have h2 : ∑ i, E.mul (b i) ((-(A : Module.End ℝ V)) (b i)) =
        -∑ i, E.mul ((A : Module.End ℝ V) (b i)) (b i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.neg_apply, map_neg, E.comm]
    rw [h2] at h1
    have h3 : (2 : ℝ) • ∑ i, E.mul ((A : Module.End ℝ V) (b i)) (b i) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  -- the central terms
  have c1 : cSum E b (fun u v w =>
      ℓ • E.B ((A : Module.End ℝ V) u) v • S.X (-1) w S.vac) = 0 := by
    have lin : ∀ u w, IsLinearMap ℝ fun v =>
        ℓ • E.B ((A : Module.End ℝ V) u) v • S.X (-1) w S.vac := fun u w =>
      ⟨fun x y => by rw [map_add, add_smul, smul_add], fun a x => by
        rw [map_smul, smul_eq_mul, mul_smul, smul_comm ℓ a]⟩
    rw [cSum_mid hb lin, Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_smul]
    have h : ∑ i, E.B ((A : Module.End ℝ V) (b i)) (E.mul (b i) (b l)) =
        E.B (∑ i, E.mul ((A : Module.End ℝ V) (b i)) (b i)) (b l) := by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (E.assoc_form _ _ _).symm
    rw [h, hm, map_zero, LinearMap.zero_apply, zero_smul, smul_zero]
  have c2 : cSum E b (fun u v w =>
      ℓ • E.B ((A : Module.End ℝ V) u) w • S.X (-1) v S.vac) = 0 := by rw [cSum_swap', c1]
  have c3 : cSum E b (fun u v w =>
      ℓ • E.B ((A : Module.End ℝ V) v) w • S.X (-1) u S.vac) = 0 := by rw [cSum_swap, c2]
  have p4 : cSum E b (fun u v w =>
      S.X (-1) (E.delta ((A : Module.End ℝ V) u) v w) S.vac) = 0 := by
    have lin : ∀ u w, IsLinearMap ℝ fun v =>
        S.X (-1) (E.delta ((A : Module.End ℝ V) u) v w) S.vac := fun u w =>
      ⟨fun x y => by rw [delta_add_right, LinearMap.add_apply, map_add, LinearMap.add_apply],
        fun a x => by
          have : E.delta ((A : Module.End ℝ V) u) (a • x) w =
              a • E.delta ((A : Module.End ℝ V) u) x w := by
            simp only [delta_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; module
          rw [this, map_smul, LinearMap.smul_apply]⟩
    rw [cSum_mid hb lin, Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := map_sum ((S.lin_apply (-1) S.vac).mk')
      (fun i => E.delta ((A : Module.End ℝ V) (b i)) (E.mul (b i) (b l)) (b l)) Finset.univ
    have h' := LinearMap.congr_fun (hE.sum_delta_der hn hb (b l) A.2) (b l)
    simp only [LinearMap.sum_apply, LinearMap.zero_apply] at h'
    simp only [E.comm (b _) (b l)] at h
    rw [h', map_zero] at h
    simp only [E.comm (b _) (b l)]
    exact h.symm
  have key : ∀ u v w, S.J 2 A (S.three u v w) =
      S.X (-1) (E.delta ((A : Module.End ℝ V) u) v w) S.vac +
      ℓ • E.B ((A : Module.End ℝ V) u) v • S.X (-1) w S.vac +
      ℓ • E.B ((A : Module.End ℝ V) u) w • S.X (-1) v S.vac +
      ℓ • E.B ((A : Module.End ℝ V) v) w • S.X (-1) u S.vac := fun u v w => by
    rw [three, S.comm_J_X, S.J_big_two le_rfl, ite_eq_left rfl,
      show (2 : ℤ) + -1 = 1 by norm_num, S.X_one_two, map_smul, LinearMap.map_smul_of_tower]
    abel
  rw [S.map_cubic]
  simp only [key]
  rw [cSum_add, cSum_add, cSum_add, c1, c2, c3, p4, add_zero, add_zero, add_zero, smul_zero]

omit [DecidableEq ι] hb in
/-- `J_n(A)Ŵ = 0` for `n ≥ 3`, by the weight. -/
theorem VacuumModule.J_big_cubic {n : ℤ} (hn : 3 ≤ n) (A : E.kerDefect) : S.J n A
    (S.cubic b) = 0 := by
  have key : ∀ u v w, S.J n A (S.three u v w) = 0 := fun u v w => by
    rw [three, S.comm_J_X, S.J_big_two (by omega), ite_eq_right (by omega), map_zero, zero_add,
      S.X_big_two (by omega)]
  rw [S.map_cubic]
  simp only [key]
  rw [cSum_zero, smul_zero]

/-- `X_2(x)Ŵ = 0` for every carrier. -/
theorem VacuumModule.X_two_cubic (x : V) : S.X 2 x (S.cubic b) = 0 := by
  have := hE.finite
  have hc : ∀ l, ∑ i, E.delta x (b i) (E.mul (b i) (b l)) =
      (((finrank ℝ V : ℝ) - 2) / 8) • E.mul x (b l) := fun l => by
    have := contr_der_two hE hb (b l) x
    rw [E.comm (b l) x] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [E.comm]
  let g : V → V → M := fun u v => S.J (-1) (innerDer hE u v) S.vac
  have g1 : ∀ v, IsLinearMap ℝ fun u => g u v := fun v =>
    lin_comp (S.lin_J (-1) S.vac) ((innerDer hE).flip v)
  have g2 : ∀ u, IsLinearMap ℝ (g u) := fun u => lin_comp (S.lin_J (-1) S.vac) (innerDer hE u)
  have hs : ∑ l, g (E.mul x (b l)) (b l) = 0 := by
    have h1 := sum_move hb g1 g2 (A := E.L x) (A' := E.L x) (E.mul_adj x)
    have h2 : ∑ l, g (b l) (E.L x (b l)) = -∑ l, g (E.L x (b l)) (b l) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      change S.J (-1) (innerDer hE _ _) S.vac = -S.J (-1) (innerDer hE _ _) S.vac
      rw [innerDer_swap, map_neg, LinearMap.neg_apply]
    rw [h2] at h1
    have h3 : (2 : ℝ) • ∑ l, g (E.L x (b l)) (b l) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have key : ∀ u v w, S.X 2 x (S.three u v w) = g (E.delta x u v) w := fun u v w => by
    rw [three, S.comm_X_X, S.X_two_two, map_zero, zero_add, ite_eq_right (by norm_num), add_zero,
      show (2 : ℤ) + -1 = 1 by norm_num, S.J_one_two, innerDer_coe]
  rw [S.map_cubic]
  simp only [key]
  rw [cSum_mid hb fun u w => lin_comp (g1 w) (E.delta x u), Finset.sum_comm]
  have h : ∀ l, ∑ i, g (E.delta x (b i) (E.mul (b i) (b l))) (b l) =
      (((finrank ℝ V : ℝ) - 2) / 8) • g (E.mul x (b l)) (b l) := fun l => by
    rw [← (g1 (b l)).map_smul, ← hc l]
    exact (map_sum ((g1 (b l)).mk') _ _).symm
  rw [Finset.sum_congr rfl fun l _ => h l, ← Finset.smul_sum, hs, smul_zero, smul_zero]

/-- `X_3(x)Ŵ = 0` for every carrier. -/
theorem VacuumModule.X_three_cubic (x : V) : S.X 3 x (S.cubic b) = 0 := by
  have := hE.finite
  have hc : ∀ l, ∑ i, E.delta x (b i) (E.mul (b i) (b l)) =
      (((finrank ℝ V : ℝ) - 2) / 8) • E.mul x (b l) := fun l => by
    have := contr_der_two hE hb (b l) x
    rw [E.comm (b l) x] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [E.comm]
  have key : ∀ u v w, S.X 3 x (S.three u v w) = ℓ • E.B (E.delta x u v) w • S.vac :=
    fun u v w => by
      rw [three, S.comm_X_X, S.X_big_two (by norm_num), map_zero, zero_add,
        ite_eq_right (by norm_num), add_zero, show (3 : ℤ) + -1 = 2 by norm_num,
        S.J_big_two le_rfl, ite_eq_left rfl, innerDer_coe]
  have lin : ∀ u w, IsLinearMap ℝ fun v => ℓ • E.B (E.delta x u v) w • S.vac := fun u w =>
    ⟨fun y z => by rw [map_add, map_add, LinearMap.add_apply, add_smul, smul_add], fun a y => by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_comm ℓ a]⟩
  rw [S.map_cubic]
  simp only [key]
  rw [cSum_mid hb lin, Finset.sum_comm]
  have h : ∀ l, ∑ i, ℓ • E.B (E.delta x (b i) (E.mul (b i) (b l))) (b l) • S.vac =
      ℓ • (((finrank ℝ V : ℝ) - 2) / 8 * E.B (E.L x (b l)) (b l)) • S.vac := fun l => by
    rw [← Finset.smul_sum, ← Finset.sum_smul, ← LinearMap.sum_apply, ← map_sum, hc, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => h l, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.mul_sum,
    ← hb.trace, hE.trace_zero, mul_zero, zero_smul, smul_zero, smul_zero]

omit [DecidableEq ι] hb in
/-- `X_n(x)Ŵ = 0` for `n ≥ 4`, by the weight. -/
theorem VacuumModule.X_big_cubic {n : ℤ} (hn : 4 ≤ n) (x : V) : S.X n x (S.cubic b) = 0 := by
  have key : ∀ u v w, S.X n x (S.three u v w) = 0 := fun u v w => by
    rw [three, S.comm_X_X, S.X_big_two (by omega), map_zero, zero_add, ite_eq_right (by omega),
      add_zero, S.J_big_two (by omega), ite_eq_right (by omega)]
  rw [S.map_cubic]
  simp only [key]
  rw [cSum_zero, smul_zero]

end VacuumModuleDecls

end Modules

end

end Albert27
