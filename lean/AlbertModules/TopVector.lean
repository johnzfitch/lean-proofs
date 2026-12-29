/-
"Eiconal Algebras in Dimension Twenty-Six", Section 9, and "The Weight-Four Datum", Section 2: the
tools for the irreducibility of modules over the Lie algebra of type `F₄`.

The Lie algebra is spanned by the operators `δ(x, y)` on `V`. A module `W` is given by a linear map
`φ` that takes the `δ(x, y)` to operators on `W` and respects their commutators. The Casimir
operator of `W` is `-⅔ ∑ δ(eᵢ, eⱼ) δ(eⁱ, eʲ)` for dual bases of `V`, in the normalization with the
value `12` on `V`. If `V` has a split basis, a vector `u` that is killed by all `δ(vₚ, v_q)` with
positive weight is called a top vector, and on a top vector of weight `μ` the Casimir operator is
`(μ + 2ρ, μ)` (`casimir_top`). Over an algebraically closed field every stable subspace `N ≠ 0`
contains a top vector that is a weight vector (`exists_top`). So if `W` is spanned by weight vectors
and the Casimir operator is a number `c` on `N`, then `N` contains a weight vector whose weight `μ`
has `(μ + 2ρ, μ) = c`; if there is only one such vector `v` up to factors, then `v ∈ N`
(`mem_of_scan`). This replaces the theorem of the highest weight and complete reducibility.
-/
import AlbertModules.Weights
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank End)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ### Modules and the Casimir operator -/

/-- `φ` respects the commutators of the operators `δ(x, y)`, so that `W` is a module over the Lie
algebra that they span. -/
def IsRep (E : EiconalAlgebra K V) (φ : End K V →ₗ[K] End K W) : Prop :=
  ∀ x y z w, φ (E.delta x y * E.delta z w - E.delta z w * E.delta x y) =
    φ (E.delta x y) * φ (E.delta z w) - φ (E.delta z w) * φ (E.delta x y)

/-- `N` is stable under the operators `δ(x, y)`. -/
def Stable (E : EiconalAlgebra K V) (φ : End K V →ₗ[K] End K W) (N : Submodule K W) : Prop :=
  ∀ x y, ∀ u ∈ N, φ (E.delta x y) u ∈ N

/-- `δ` as a bilinear map. -/
noncomputable def deltaL (E : EiconalAlgebra K V) : V →ₗ[K] V →ₗ[K] End K V :=
  LinearMap.mk₂ K E.delta (fun _ _ _ => by ext; simp [delta_apply]; module)
    (fun _ _ _ => by ext; simp [delta_apply]; module)
    (fun _ _ _ => by ext; simp [delta_apply]; module)
    (fun _ _ _ => by ext; simp [delta_apply]; module)

@[simp] lemma deltaL_apply (E : EiconalAlgebra K V) (x y : V) : deltaL E x y = E.delta x y := rfl

/-- The sum `∑ δ(eᵢ, eⱼ) δ(eⁱ, eʲ)` on `W` for a basis of `V` and its dual basis. -/
noncomputable def casSum {ι : Type*} [Fintype ι] [DecidableEq ι] {E : EiconalAlgebra K V}
    (hB : E.B.Nondegenerate) (e : Basis ι K V) (φ : End K V →ₗ[K] End K W) : End K W :=
  ∑ i, ∑ j, φ (E.delta (e i) (e j)) *
    φ (E.delta (E.B.dualBasis hB e i) (E.B.dualBasis hB e j))

lemma casSum_indep {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {E : EiconalAlgebra K V} (hB : E.B.Nondegenerate) (e : Basis ι K V) (e' : Basis κ K V)
    (φ : End K V →ₗ[K] End K W) : casSum hB e φ = casSum hB e' φ := by
  let D : V →ₗ[K] V →ₗ[K] End K W := (deltaL E).compr₂ φ
  have h1 : ∀ x y, ∑ j, D x (e j) * D y (E.B.dualBasis hB e j) =
      ∑ j, D x (e' j) * D y (E.B.dualBasis hB e' j) := fun x y =>
    sum_indep hB e e' ((LinearMap.mul K (End K W)).compl₁₂ (D x) (D y))
  have h2 := sum_indep hB e e' (∑ j, (LinearMap.mul K (End K W)).compl₁₂ (D.flip (e' j))
    (D.flip (E.B.dualBasis hB e' j)))
  simp only [LinearMap.sum_apply] at h2
  refine (Finset.sum_congr rfl fun i _ => h1 (e i) (E.B.dualBasis hB e i)).trans ?_
  exact h2

variable [FiniteDimensional K V]

/-- The Casimir operator `-⅔ ∑ δ(eᵢ, eⱼ) δ(eⁱ, eʲ)` of a module, written with a fixed basis of `V`.
By `casimir_eq` every basis gives the same operator. -/
noncomputable def casimir {E : EiconalAlgebra K V} (hB : E.B.Nondegenerate)
    (φ : End K V →ₗ[K] End K W) : End K W :=
  (-(2 / 3) : K) • casSum hB (Module.finBasis K V) φ

lemma casimir_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {E : EiconalAlgebra K V}
    (hB : E.B.Nondegenerate) (e : Basis ι K V) (φ : End K V →ₗ[K] End K W) :
    casimir hB φ = (-(2 / 3) : K) • casSum hB e φ := by
  rw [casimir, casSum_indep hB (Module.finBasis K V) e]

/-- The Casimir operator depends on the operators `φ(δ(x, y))` only. -/
lemma casimir_congr {E : EiconalAlgebra K V} (hB : E.B.Nondegenerate)
    {φ φ' : End K V →ₗ[K] End K W} (h : ∀ x y, φ (E.delta x y) = φ' (E.delta x y)) :
    casimir hB φ = casimir hB φ' := by
  simp only [casimir, casSum, h]

/-! ### Weight vectors and top vectors -/

omit [FiniteDimensional K V] in
/-- `u` is killed by all `δ(vₚ, v_q)` with positive weight. -/
def IsTop (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V) (φ : End K V →ₗ[K] End K W)
    (u : W) : Prop :=
  ∀ p q : Fin 26, 0 < ht2 p q → φ (E.delta (b p) (b q)) u = 0

omit [FiniteDimensional K V] in
/-- `u` has the weight `w`, in doubled coordinates: `Hⱼ u = ½ wⱼ u`. -/
def IsWeight (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V) (φ : End K V →ₗ[K] End K W)
    (w : Fin 4 → ℤ) (u : W) : Prop :=
  ∀ j : Fin 4, φ (cartan E b j) u = ((w j : K) / 2) • u

/-- The number `4 (μ + 2ρ, μ)` for the weight `μ` with the doubled coordinates `w`. -/
def casN (w : Fin 4 → ℤ) : ℤ := ∑ j, (w j * w j + 2 * weylVec j * w j)

lemma sumZ_eq (n : ℕ) (f : ℕ → ℤ) : sumZ n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih, sumZ, sumZ, List.range_succ]; simp

omit [FiniteDimensional K V] in
/-- A bilinear map vanishes on two combinations if it vanishes on their terms. -/
lemma bilin_eval_eq_zero (F : V →ₗ[K] V →ₗ[K] W) (v : ℕ → V) {l l' : Comb}
    (h : ∀ x ∈ l, ∀ y ∈ l', F (v x.1) (v y.1) = 0) :
    F (Comb.eval K v l) (Comb.eval K v l') = 0 := by
  have h0 : ∀ (l : Comb), Comb.eval K (fun _ => (0 : W)) l = 0 := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [Comb.eval_cons, ih, smul_zero, add_zero]
  have h1 := Comb.map_eval (F.flip (Comb.eval K v l')) v l
  rw [LinearMap.flip_apply] at h1
  rw [h1, Comb.eval_congr (w := fun _ => 0) l fun x hx => ?_, h0]
  rw [LinearMap.flip_apply, Comb.map_eval, Comb.eval_congr (w := fun _ => 0) l' (h x hx), h0]

variable [CharZero K] {E : EiconalAlgebra K V} {b : Basis (Fin 26) K V}

omit [FiniteDimensional K V] in
lemma isWeight_sum {φ : End K V →ₗ[K] End K W} {u : W} {w : Fin 4 → ℤ}
    (hw : IsWeight E b φ w u) (a : Fin 4 → ℤ) :
    φ (∑ j : Fin 4, (a j : K) • cartan E b j) u = (((∑ j, a j * w j : ℤ) : K) / 2) • u := by
  rw [map_sum, LinearMap.sum_apply, Int.cast_sum, Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, hw j, smul_smul, Int.cast_mul]
  congr 1; ring

variable (h : IsSplitBasis E.toMetricAlgebra b) (hB : E.B.Nondegenerate)

include h hB in
/-- The Casimir operator on a top vector of weight `μ` is `(μ + 2ρ, μ)`. -/
theorem casimir_top {φ : End K V →ₗ[K] End K W} (hφ : IsRep E φ) {u : W} (hu : IsTop E b φ u)
    {w : Fin 4 → ℤ} (hw : IsWeight E b φ w u) :
    casimir hB φ u = ((casN w : K) / 4) • u := by
  let F : V →ₗ[K] V →ₗ[K] W := (deltaL E).compr₂ (LinearMap.applyₗ u ∘ₗ φ)
  have hF : ∀ x y, F x y = φ (E.delta x y) u := fun x y => rfl
  let C : ℕ → ℕ → Fin 4 → ℤ := fun p q j => Comb.coef (cart (dual p) (dual q)) j
  -- the terms with positive weight
  have pos : ∀ p q : Fin 26, 0 < ht2 p q → φ (E.delta (b p) (b q))
      (φ (E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q)) u) =
      φ (E.delta (b p) (b q) * E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) -
        E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) * E.delta (b p) (b q)) u :=
    fun p q hpq => by
      rw [hφ, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hu p q hpq, map_zero,
        sub_zero]
  -- the terms with negative weight
  have neg : ∀ p q : Fin 26, ht2 p q < 0 →
      φ (E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q)) u = 0 := fun p q hpq => by
    have h1 : F (Comb.eval K (ext b) (dual p)) (Comb.eval K (ext b) (dual q)) = 0 := by
      refine bilin_eval_eq_zero F (ext b) fun x hx y hy => ?_
      have hx1 := List.all_eq_true.1 (allB_iff.1 dual_wt_check p p.2) x hx
      have hy1 := List.all_eq_true.1 (allB_iff.1 dual_wt_check q q.2) y hy
      rw [Bool.and_eq_true, Nat.blt_eq] at hx1 hy1
      have e : ∀ {m n : ℕ}, isOpp m n = true → ∀ j < 4, wt m j + wt n j = 0 := fun hmn j hj =>
        eq_of_beq (allB_iff.1 hmn j hj)
      have h2 : 0 < ht2 x.1 y.1 := by
        have a0 := e hx1.1 0 (by omega)
        have a1 := e hx1.1 1 (by omega)
        have a2 := e hx1.1 2 (by omega)
        have a3 := e hx1.1 3 (by omega)
        have c0 := e hy1.1 0 (by omega)
        have c1 := e hy1.1 1 (by omega)
        have c2 := e hy1.1 2 (by omega)
        have c3 := e hy1.1 3 (by omega)
        simp only [ht2, ht] at hpq ⊢
        omega
      have h3 := hu ⟨x.1, hx1.2⟩ ⟨y.1, hy1.2⟩ h2
      rwa [← ext_coe, ← ext_coe] at h3
    rw [← hF, h.dualBasis_eq hB, h.dualBasis_eq hB, map_smul, map_smul, LinearMap.smul_apply, h1,
      smul_zero, smul_zero]
  -- the terms with weight zero
  have zer : ∀ p q : Fin 26, isOpp p q = true → φ (E.delta (b p) (b q))
      (φ (E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q)) u) =
      ((576 : K)⁻¹ * ((∑ i, ∑ j, w i * w j * (gram p q * wt p i * C p q j) : ℤ) : K)) • u :=
    fun p q hpq => by
      have h0 := allB_iff.1 (allB_iff.1 dual_opp_check p p.2) q q.2
      rw [hpq, Bool.cond_true] at h0
      have h1 : φ (E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q)) u =
          ((72 : K)⁻¹ * ((∑ j, C p q j * w j : ℤ) : K)) • u := by
        have h2 := delta_eval h _ _ h0
        have h3 : ∀ x ∈ cart (dual p) (dual q), x.1 < 4 := fun x hx => by
          simp only [cart, List.mem_flatMap, List.mem_map, List.mem_range] at hx
          obtain ⟨_, _, _, _, j, hj, rfl⟩ := hx
          exact hj
        rw [eval_eq_sum _ 4 h3] at h2
        rw [← hF, h.dualBasis_eq hB, h.dualBasis_eq hB, map_smul, map_smul, LinearMap.smul_apply,
          hF, h2, map_smul, LinearMap.smul_apply, isWeight_sum hw fun j => C p q j, smul_smul,
          smul_smul, smul_smul]
        congr 1; push_cast; ring
      rw [h1, map_smul, delta_opp h p q hpq, map_smul, LinearMap.smul_apply,
        isWeight_sum hw (wtV p), smul_smul, smul_smul]
      congr 1
      have h4 : (∑ i, ∑ j, w i * w j * (gram p q * wt p i * C p q j) : ℤ) =
          gram p q * (∑ i, wtV p i * w i) * ∑ j, C p q j * w j := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [wtV]; ring
      rw [h4]; push_cast; ring
  have all : ∀ p q : Fin 26, φ (E.delta (b p) (b q))
      (φ (E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q)) u) =
      φ (if 0 < ht2 p q then
        E.delta (b p) (b q) * E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) -
        E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) * E.delta (b p) (b q) else 0) u +
      ((576 : K)⁻¹ * ((∑ i, ∑ j, w i * w j * (bif isOpp p q then
        gram p q * wt p i * C p q j else 0) : ℤ) : K)) • u := fun p q => by
    rcases lt_trichotomy (ht2 p q) 0 with hpq | hpq | hpq
    · have h1 : isOpp p q = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have e := fun j hj => eq_of_beq (allB_iff.1 hc j hj)
        have a0 := e 0 (by omega)
        have a1 := e 1 (by omega)
        have a2 := e 2 (by omega)
        have a3 := e 3 (by omega)
        simp only [ht2, ht] at hpq
        omega
      rw [neg p q hpq, ite_eq_right hpq.not_gt, h1]; simp
    · have h1 := allB_iff.1 (allB_iff.1 ht_check p p.2) q q.2
      rw [hpq, beq_self_eq_true, Bool.cond_true] at h1
      rw [zer p q h1, ite_eq_right (by omega), h1]; simp
    · have h1 : isOpp p q = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have e := fun j hj => eq_of_beq (allB_iff.1 hc j hj)
        have a0 := e 0 (by omega)
        have a1 := e 1 (by omega)
        have a2 := e 2 (by omega)
        have a3 := e 3 (by omega)
        simp only [ht2, ht] at hpq
        omega
      rw [pos p q hpq, ite_eq_left hpq, h1]; simp
  have hz : (∑ p : Fin 26, ∑ q : Fin 26, ∑ i, ∑ j, w i * w j * (bif isOpp p q then
      gram p q * wt p i * C p q j else 0) : ℤ) = -216 * ∑ i, w i * w i := by
    have h1 : ∀ i j : Fin 4, (∑ p : Fin 26, ∑ q : Fin 26, (bif isOpp p q then
        gram p q * wt p i * C p q j else 0) : ℤ) = if i = j then -216 else 0 := fun i j => by
      have h2 := eq_of_beq (allB_iff.1 (allB_iff.1 zero_check i i.2) j j.2)
      rw [sumZ_eq] at h2
      simp only [sumZ_eq] at h2
      rw [h2]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · have h3 : ((i : ℕ) == (j : ℕ)) = false := by simpa [Fin.val_inj] using hij
        rw [h3, ite_eq_right hij]; rfl
    calc _ = ∑ i, ∑ j, w i * w j * ∑ p : Fin 26, ∑ q : Fin 26, (bif isOpp p q then
          gram p q * wt p i * C p q j else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by
          simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hs := congrArg (fun T => φ T u) (sum_commutator h hB)
  simp only [map_sum, LinearMap.sum_apply] at hs
  rw [map_smul, LinearMap.smul_apply] at hs
  rw [isWeight_sum hw fun j => weylVec j] at hs
  rw [casimir_eq hB b, LinearMap.smul_apply, casSum]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, all, Finset.sum_add_distrib, hs,
    ← Finset.sum_smul, ← Finset.mul_sum, ← Int.cast_sum, hz]
  rw [smul_smul, ← add_smul, smul_smul]
  congr 1
  rw [casN, Finset.sum_add_distrib]
  have h5 : (∑ j : Fin 4, 2 * weylVec j * w j : ℤ) = 2 * ∑ j : Fin 4, weylVec j * w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h5]
  push_cast
  ring

/-! ### The existence of top vectors -/

omit [FiniteDimensional K V] [CharZero K] in
/-- An eigenvector in the span of eigenvectors `sᵢ` with the eigenvalues `tᵢ` lies in the span of
those with the same eigenvalue. -/
lemma mem_span_of_eigen {ι : Type*} {T : End K W} {s : ι → W} {t : ι → K}
    (hs : ∀ i, T (s i) = t i • s i) {u : W} (hu : u ∈ Submodule.span K (Set.range s)) {c : K}
    (hc : T u = c • u) : u ∈ Submodule.span K (s '' {i | t i = c}) := by
  have h1 : Set.range s = s '' {i | t i = c} ∪ s '' {i | t i ≠ c} := by
    rw [← Set.image_union, ← Set.image_univ]
    congr 1; ext i; simp [em]
  rw [h1, Submodule.span_union, Submodule.mem_sup] at hu
  obtain ⟨x, hx, y, hy, rfl⟩ := hu
  have hx' : x ∈ T.eigenspace c := by
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hs, hi]
  have hy' : y ∈ ⨆ d ≠ c, T.eigenspace d := by
    refine Submodule.span_le.2 ?_ hy
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem (t i) (Submodule.mem_iSup_of_mem hi
      (Module.End.mem_eigenspace_iff.2 (hs i)))
  have hy'' : y ∈ T.eigenspace c := by
    have h2 := Module.End.mem_eigenspace_iff.2 hc
    have h3 := sub_mem h2 hx'
    rwa [add_sub_cancel_left] at h3
  have h4 := Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep c) y hy'' hy'
  rw [h4, add_zero]; exact hx

lemma hgt_injective {w w' : Fin 4 → ℤ} (hw : ∀ j, |w j| ≤ 31) (hw' : ∀ j, |w' j| ≤ 31)
    (h : hgt w = hgt w') : w = w' := by
  have a0 := abs_le.1 (hw 0); have a1 := abs_le.1 (hw 1)
  have a2 := abs_le.1 (hw 2); have a3 := abs_le.1 (hw 3)
  have b0 := abs_le.1 (hw' 0); have b1 := abs_le.1 (hw' 1)
  have b2 := abs_le.1 (hw' 2); have b3 := abs_le.1 (hw' 3)
  simp only [hgt] at h
  have e3 : w 3 = w' 3 := by omega
  have e2 : w 2 = w' 2 := by omega
  have e1 : w 1 = w' 1 := by omega
  have e0 : w 0 = w' 0 := by omega
  ext j; fin_cases j <;> assumption

omit [FiniteDimensional K V] in
include h hB in
/-- `δ(vₚ, v_q)` raises the weight by the weights of `vₚ` and `v_q`. -/
lemma cartan_delta {φ : End K V →ₗ[K] End K W} (hφ : IsRep E φ) (j : Fin 4) (p q : Fin 26)
    (u : W) : φ (cartan E b j) (φ (E.delta (b p) (b q)) u) =
      φ (E.delta (b p) (b q)) (φ (cartan E b j) u) +
        (((wtV p + wtV q) j : K) / 2) • φ (E.delta (b p) (b q)) u := by
  have h1 : φ (cartan E b j * E.delta (b p) (b q) - E.delta (b p) (b q) * cartan E b j) =
      φ (cartan E b j) * φ (E.delta (b p) (b q)) - φ (E.delta (b p) (b q)) * φ (cartan E b j) := by
    have h2 := hφ (ext b (cartanData.getD j (0, 0, 0)).1) (ext b (cartanData.getD j (0, 0, 0)).2.1)
      (b p) (b q)
    rw [cartan, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, h2, map_smul, smul_mul_assoc,
      mul_smul_comm, smul_sub]
  have h3 : cartan E b j * E.delta (b p) (b q) - E.delta (b p) (b q) * cartan E b j =
      (((wtV p + wtV q) j : K) / 2) • E.delta (b p) (b q) := by
    have h4 : cartan E b j ∈ E.kerDefect := E.kerDefect.smul_mem _ (delta_mem_kerDefect hB _ _)
    rw [mul_delta hB h4, cartan_apply h, cartan_apply h]
    ext z
    simp only [delta_apply, map_smul, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      Pi.add_apply]
    push_cast
    module
  rw [h3, map_smul] at h1
  have h5 := LinearMap.congr_fun h1 u
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply] at h5
  rw [h5, add_sub_cancel]

omit [FiniteDimensional K V] in
include h hB in
/-- Over an algebraically closed field a stable subspace `N ≠ 0` of a module that is spanned by
weight vectors contains a top vector that is a weight vector. Its weight is the weight of one of the
spanning vectors, and it is a combination of the spanning vectors with this weight. -/
theorem exists_top [IsAlgClosed K] {φ : End K V →ₗ[K] End K W} (hφ : IsRep E φ) {ι : Type*}
    [Finite ι] {s : ι → W} {w : ι → Fin 4 → ℤ} (hs : ∀ i, IsWeight E b φ (w i) (s i))
    (hbd : ∀ i j, |w i j| ≤ 31) {N : Submodule K W} (hN : N ≠ ⊥) (hst : Stable E φ N)
    (hNs : N ≤ Submodule.span K (Set.range s)) :
    ∃ u ∈ N, u ≠ 0 ∧ IsTop E b φ u ∧ ∃ i₀, IsWeight E b φ (w i₀) u ∧
      u ∈ Submodule.span K (s '' {i | w i = w i₀}) := by
  let e : Fin 4 → K := ![524288, 8192, 128, 2]
  let T : End K W := ∑ j, e j • φ (cartan E b j)
  have hT : ∀ {w : Fin 4 → ℤ} {u : W}, IsWeight E b φ w u → T u = (hgt w : K) • u := fun hw => by
    change (∑ j, e j • φ (cartan E b j)) _ = _
    rw [LinearMap.sum_apply, Fin.sum_univ_four]
    simp only [LinearMap.smul_apply]
    rw [hw 0, hw 1, hw 2, hw 3, hgt]
    simp only [e, Matrix.cons_val]
    push_cast
    module
  have hTE : ∀ (p q : Fin 26) (u : W), T (φ (E.delta (b p) (b q)) u) =
      φ (E.delta (b p) (b q)) (T u) + ((ht2 p q : ℤ) : K) • φ (E.delta (b p) (b q)) u :=
    fun p q u => by
      simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, cartan_delta h hB hφ, map_sum,
        map_smul, smul_add, Finset.sum_add_distrib]
      congr 1
      rw [ht2_eq, hgt]
      simp only [Fin.sum_univ_four, e, Matrix.cons_val]
      push_cast
      module
  have hTN : ∀ u ∈ N, T u ∈ N := fun u hu => by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply]
    refine N.sum_mem fun j _ => N.smul_mem _ ?_
    rw [cartan, map_smul]
    exact N.smul_mem _ (hst _ _ u hu)
  have hsT : ∀ i, T (s i) = ((hgt (w i) : ℤ) : K) • s i := fun i => hT (hs i)
  have key : ∀ (c : K) (u : W), u ∈ N → u ≠ 0 → T u = c • u → ∃ i, c = ((hgt (w i) : ℤ) : K) := by
    intro c u huN hu hc
    have h1 := mem_span_of_eigen hsT (hNs huN) hc
    by_contra hcon
    push Not at hcon
    have h2 : {i | ((hgt (w i) : ℤ) : K) = c} = ∅ := by
      ext i; simpa using fun h => hcon i h.symm
    rw [h2, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    exact hu h1
  let P : Set ℤ := {c | ∃ u ∈ N, u ≠ 0 ∧ T u = (c : K) • u}
  have hfin : P.Finite := by
    refine (Set.finite_range fun i => hgt (w i)).subset ?_
    rintro c ⟨u, huN, hu, hc⟩
    obtain ⟨i, hi⟩ := key _ u huN hu hc
    exact ⟨i, by exact_mod_cast hi.symm⟩
  have hne : P.Nonempty := by
    have h1 : Nontrivial N := (Submodule.nontrivial_iff_ne_bot).2 hN
    have h2 : FiniteDimensional K (Submodule.span K (Set.range s)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range s)
    have h3 : FiniteDimensional K N := Submodule.finiteDimensional_of_le hNs
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hTN)
    obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
    have h4 : T (u : W) = c • (u : W) := congrArg Subtype.val hu.apply_eq_smul
    have h5 : (u : W) ≠ 0 := fun h0 => hu.2 (Subtype.ext h0)
    obtain ⟨i, hi⟩ := key c u u.2 h5 h4
    exact ⟨hgt (w i), u, u.2, h5, by rw [h4, hi]⟩
  obtain ⟨c, ⟨u, huN, hu, hc⟩, hmax⟩ := Set.exists_max_image P id hfin hne
  obtain ⟨i₀, hi₀⟩ := key _ u huN hu hc
  have hc0 : c = hgt (w i₀) := by exact_mod_cast hi₀
  have h6 : u ∈ Submodule.span K (s '' {i | w i = w i₀}) := by
    refine Submodule.span_mono (Set.image_mono ?_) (mem_span_of_eigen hsT (hNs huN) hc)
    intro i hi
    refine hgt_injective (hbd i) (hbd i₀) ?_
    rw [Set.mem_ofPred_eq, hc0] at hi
    exact_mod_cast hi
  refine ⟨u, huN, hu, fun p q hpq => ?_, i₀, fun j => ?_, h6⟩
  · by_contra hne
    have h7 := hmax (c + ht2 p q) ⟨φ (E.delta (b p) (b q)) u, hst _ _ u huN, hne, by
      rw [hTE, hc, map_smul, ← add_smul]; push_cast; rfl⟩
    simp only [id] at h7; omega
  · have h8 : Submodule.span K (s '' {i | w i = w i₀}) ≤
        (φ (cartan E b j)).eigenspace ((w i₀ j : K) / 2) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hs i j, hi]
    exact Module.End.mem_eigenspace_iff.1 (h8 h6)

include h in
/-- Let a module be spanned by weight vectors `sᵢ`, and let `v` be a vector such that all `sᵢ` whose
weight `μ` has `(μ + 2ρ, μ) = c` are multiples of `v`. Then every stable subspace `N ≠ 0` on which
the Casimir operator is `c` contains `v`, and `v` is not zero. -/
theorem mem_of_scan [IsAlgClosed K] {φ : End K V →ₗ[K] End K W} (hφ : IsRep E φ) {ι : Type*}
    [Finite ι] {s : ι → W} {w : ι → Fin 4 → ℤ} (hs : ∀ i, IsWeight E b φ (w i) (s i))
    (hbd : ∀ i j, |w i j| ≤ 31) {N : Submodule K W} (hN : N ≠ ⊥) (hst : Stable E φ N)
    (hNs : N ≤ Submodule.span K (Set.range s)) {c : ℤ} (hc : ∀ u ∈ N, casimir hB φ u = (c : K) • u)
    {v : W} (hv : ∀ i, casN (w i) = 4 * c → s i ∈ Submodule.span K {v}) :
    v ∈ N ∧ v ≠ 0 := by
  obtain ⟨u, huN, hu, htop, i₀, hw, hu'⟩ := exists_top h hB hφ hs hbd hN hst hNs
  have h1 := casimir_top h hB hφ htop hw
  rw [hc u huN] at h1
  have h2 : (c : K) = (casN (w i₀) : K) / 4 := smul_left_injective K hu h1
  have h3 : casN (w i₀) = 4 * c := by
    have h4 : (4 : K) ≠ 0 := by norm_num
    rw [eq_div_iff h4] at h2
    have h5 : ((casN (w i₀) : ℤ) : K) = ((4 * c : ℤ) : K) := by push_cast; rw [← h2]; ring
    exact_mod_cast h5
  have h6 : u ∈ Submodule.span K {v} := by
    refine Submodule.span_le.2 ?_ hu'
    rintro _ ⟨i, hi, rfl⟩
    refine hv i ?_
    rw [Set.mem_ofPred_eq] at hi
    rw [hi, h3]
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h6
  have ha : a ≠ 0 := fun h0 => hu (by rw [h0, zero_smul])
  have h7 := N.smul_mem a⁻¹ huN
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h7
  exact ⟨h7, fun h0 => hu (by rw [h0, smul_zero])⟩

/-! ### Scans of the weights -/

omit [CharZero K] [FiniteDimensional K V] in
/-- The subspace `S` lies in the span of weight vectors, and all of them whose weight `μ` has
`(μ + 2ρ, μ) = c` are multiples of `v`. The bound for the weights is technical. -/
def IsScan (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V) (φ : End K V →ₗ[K] End K W)
    (S : Submodule K W) (c : ℤ) (v : W) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (s : ι → W) (w : ι → Fin 4 → ℤ),
    (∀ i, IsWeight E b φ (w i) (s i)) ∧ S ≤ Submodule.span K (Set.range s) ∧
      (∀ i j, |w i j| ≤ 31) ∧ ∀ i, casN (w i) = 4 * c → s i ∈ Submodule.span K {v}

include h in
/-- Every stable subspace `N ≠ 0` of `S` on which the Casimir operator is `c` contains `v`. -/
theorem IsScan.mem [IsAlgClosed K] {φ : End K V →ₗ[K] End K W} {S : Submodule K W} {c : ℤ} {v : W}
    (hs : IsScan E b φ S c v) (hφ : IsRep E φ) {N : Submodule K W} (hNS : N ≤ S) (hN : N ≠ ⊥)
    (hst : Stable E φ N) (hc : ∀ u ∈ N, casimir hB φ u = (c : K) • u) : v ∈ N ∧ v ≠ 0 := by
  obtain ⟨ι, _, s, w, h1, h2, h3, h4⟩ := hs
  exact mem_of_scan h hB hφ h1 h3 hN hst (hNS.trans h2) hc h4

include h in
/-- Every top vector of a stable subspace `S` on which the Casimir operator is `c` is a multiple of
`v`. -/
theorem IsScan.mem_span [FiniteDimensional K W] {φ : End K V →ₗ[K] End K W} {S : Submodule K W}
    {c : ℤ} {v : W} (hs : IsScan E b φ S c v) (hφ : IsRep E φ) (hst : Stable E φ S)
    (hc : ∀ u ∈ S, casimir hB φ u = (c : K) • u) {u : W} (huS : u ∈ S) (hu : IsTop E b φ u) :
    u ∈ Submodule.span K {v} := by
  obtain ⟨ι, _, s, w, h1, h2, h3, h4⟩ := hs
  let e : Fin 4 → K := ![524288, 8192, 128, 2]
  let T : End K W := ∑ j, e j • φ (cartan E b j)
  have hT : ∀ {w : Fin 4 → ℤ} {u : W}, IsWeight E b φ w u → T u = (hgt w : K) • u := fun hw => by
    change (∑ j, e j • φ (cartan E b j)) _ = _
    rw [LinearMap.sum_apply, Fin.sum_univ_four]
    simp only [LinearMap.smul_apply]
    rw [hw 0, hw 1, hw 2, hw 3, hgt]
    simp only [e, Matrix.cons_val]
    push_cast
    module
  let P : Submodule K W :=
    { carrier := {u | u ∈ S ∧ IsTop E b φ u}
      add_mem' := fun hx hy => ⟨S.add_mem hx.1 hy.1, fun p q hpq => by
        rw [map_add, hx.2 p q hpq, hy.2 p q hpq, add_zero]⟩
      zero_mem' := ⟨S.zero_mem, fun p q _ => map_zero _⟩
      smul_mem' := fun a x hx => ⟨S.smul_mem a hx.1, fun p q hpq => by
        rw [map_smul, hx.2 p q hpq, smul_zero]⟩ }
  have hP : ∀ x ∈ P, T x ∈ P := fun x hx => by
    have hx' : T x = ∑ j, e j • φ (cartan E b j) x := by
      simp only [T, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [hx']
    refine P.sum_mem fun j _ => P.smul_mem _ ⟨?_, fun p q hpq => ?_⟩
    · rw [cartan, map_smul]
      exact S.smul_mem _ (hst _ _ x hx.1)
    · have h5 := cartan_delta h hB hφ j p q x
      rw [hx.2 p q hpq, map_zero, smul_zero, add_zero] at h5
      exact h5.symm
  have hsT : ∀ i, T (s i) = ((hgt (w i) : ℤ) : K) • s i := fun i => hT (h1 i)
  have h5 : P ≤ ⨆ μ, T.genEigenspace μ 1 := fun x hx => by
    refine (Submodule.span_le.2 ?_ : Submodule.span K (Set.range s) ≤ _) (h2 hx.1)
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (hsT i))
  have h6 := Submodule.inf_iSup_genEigenspace hP 1
  rw [inf_eq_left.2 h5] at h6
  have h7 : P ≤ Submodule.span K {v} := by
    rw [h6]
    refine iSup_le fun μ x hx => ?_
    rcases eq_or_ne x 0 with h0 | h0
    · rw [h0]; exact Submodule.zero_mem _
    have h8 : T x = μ • x := Module.End.mem_eigenspace_iff.1 hx.2
    have h9 := mem_span_of_eigen hsT (h2 hx.1.1) h8
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, ((hgt (w i₀) : ℤ) : K) = μ := by
      by_contra hcon
      push Not at hcon
      have h10 : {i | ((hgt (w i) : ℤ) : K) = μ} = ∅ := by
        ext i; simpa using hcon i
      rw [h10, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h9
      exact h0 h9
    have h10 : ∀ i, ((hgt (w i) : ℤ) : K) = μ → w i = w i₀ := fun i hi =>
      hgt_injective (h3 i) (h3 i₀) (by rw [← hi₀] at hi; exact_mod_cast hi)
    have h11 : IsWeight E b φ (w i₀) x := fun j => by
      have h12 : Submodule.span K (s '' {i | ((hgt (w i) : ℤ) : K) = μ}) ≤
          (φ (cartan E b j)).eigenspace ((w i₀ j : K) / 2) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, h1 i j, h10 i hi]
      exact Module.End.mem_eigenspace_iff.1 (h12 h9)
    have h12 := casimir_top h hB hφ hx.1.2 h11
    rw [hc x hx.1.1] at h12
    have h13 : casN (w i₀) = 4 * c := by
      have h14 : (c : K) = (casN (w i₀) : K) / 4 := smul_left_injective K h0 h12
      rw [eq_div_iff (by norm_num : (4 : K) ≠ 0)] at h14
      have h15 : ((casN (w i₀) : ℤ) : K) = ((4 * c : ℤ) : K) := by push_cast; rw [← h14]; ring
      exact_mod_cast h15
    refine Submodule.span_le.2 ?_ h9
    rintro _ ⟨i, hi, rfl⟩
    exact h4 i (by rw [h10 i hi, h13])
  exact h7 ⟨huS, hu⟩

end AlbertModules
