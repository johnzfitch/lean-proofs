/-
The coefficients of a commuting differential operator are smooth.

If `L = ∑_{j ≤ N} c_j D^j` satisfies the kernel identity of `DiffOperators.lean` and `c_j` is `j`
times continuously differentiable, which is what the formal adjoint needs, then every `c_j` is
infinitely differentiable: `N + 1` values of `y` give a linear system for `c_0(x), …, c_N(x)` with
smooth coefficients, and its determinant is not zero, since a combination of `g, g', …, g^{(N)}`
has at most `N` zeros.
-/
import EichlerKernel.DiffOperators
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace EichlerKernel

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff Polynomial

variable {k a b : ℝ} {N : ℕ} {c : ℕ → ℝ → ℝ}

/-! ### The coefficients are smooth -/

lemma iteratedDeriv_mul_ptFun {u : ℝ → ℝ} {j : ℕ} {x y : ℝ} (hu : ContDiffAt ℝ j u y) :
    (-1) ^ j * iteratedDeriv j (fun s => u s * ptFun k (x - s)) y = ∑ i ∈ range (j + 1),
      (-1) ^ i * j.choose i * iteratedDeriv i u y * iteratedDeriv (j - i) (ptFun k) (x - y) := by
  have h0 : ContDiffAt ℝ j (fun s => ptFun k (x - s)) y :=
    ((contDiff_ptFun k).comp (contDiff_const.sub contDiff_id)).contDiffAt
  rw [iteratedDeriv_fun_mul hu h0, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h1 := congrFun (iteratedDeriv_comp_const_sub (j - i) (ptFun k) x) y
  have h2 : (-1 : ℝ) ^ j = (-1) ^ i * (-1) ^ (j - i) := by
    rw [← pow_add]; congr 1; have := mem_range.1 hi; omega
  have h3 : (-1 : ℝ) ^ (j - i) * (-1) ^ (j - i) = 1 := by rw [← mul_pow]; simp
  rw [show iteratedDeriv (j - i) (fun s => ptFun k (x - s)) y = _ from h1, h2, smul_eq_mul]
  linear_combination (-1) ^ i * (j.choose i : ℝ) * iteratedDeriv i u y *
    iteratedDeriv (j - i) (ptFun k) (x - y) * h3

/-- The kernel identity with the derivatives of the products written out. -/
lemma KerId.expand (h : KerId N k a b c) (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b))
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    ∑ j ∈ range (N + 1), c j x * iteratedDeriv j (ptFun k) (x - y) =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1),
        (-1) ^ i * j.choose i * iteratedDeriv i (c j) y *
          iteratedDeriv (j - i) (ptFun k) (x - y) := by
  rw [h x hx y hy]
  exact sum_congr rfl fun j hj => iteratedDeriv_mul_ptFun
    ((hc j (Nat.lt_succ_iff.1 (mem_range.1 hj))).contDiffAt (isOpen_Ioo.mem_nhds hy))

/-- `∑_{j ≤ N} v_j g^{(j)}` has at most `N` zeros, unless `v = 0`. -/
lemma eq_zero_of_sum_iteratedDeriv (hk : 0 < k) {v : ℕ → ℝ} {z : Fin (N + 1) → ℝ}
    (hz : Function.Injective z)
    (h : ∀ l, ∑ j ∈ range (N + 1), v j * iteratedDeriv j (ptFun k) (z l) = 0) :
    ∀ j ≤ N, v j = 0 := by
  set p : ℝ[X] := ∑ j ∈ range (N + 1), Polynomial.C (v j) * tPoly k j with hp
  have h1 : p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun l => Real.tanh (z l / 2)) (fun l m hlm => hz ?_) (fun l => ?_) ?_
    · have := Real.tanh_injective hlm
      linarith
    · have h2 := h l
      simp only [iteratedDeriv_ptFun] at h2
      have h3 : ptFun k (z l) * p.eval (Real.tanh (z l / 2)) = 0 := by
        rw [← h2, hp, Polynomial.eval_finsetSum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
      exact (mul_eq_zero.1 h3).resolve_left (ptFun_pos _ _).ne'
    · rw [Fintype.card_fin]
      refine Nat.lt_succ_iff.2 (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_tPoly_le k j).trans
        (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  intro j hj
  exact sum_tPoly_eq_zero hk h1 j (Nat.lt_succ_iff.2 hj)

lemma contDiffAt_det {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {x : ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun x => M x i j) x) : ContDiffAt ℝ ∞ (fun x => (M x).det) x := by
  simp only [Matrix.det_apply]
  exact ContDiffAt.sum fun σ _ => (contDiffAt_prod fun i _ => h _ _).const_smul _

lemma exists_distinct (hab : a < b) (N : ℕ) :
    ∃ y : Fin (N + 1) → ℝ, (∀ l, y l ∈ Set.Ioo a b) ∧ Function.Injective y := by
  obtain ⟨e⟩ : Nonempty (Fin (N + 1) ↪ Set.Ioo a b) := by
    have : Infinite (Set.Ioo a b) := (Set.Ioo_infinite hab).to_subtype
    exact ⟨Function.Embedding.trans ⟨Fin.val, Fin.val_injective⟩ (Infinite.natEmbedding _)⟩
  exact ⟨fun l => e l, fun l => (e l).2, fun l m hlm => e.injective (Subtype.ext hlm)⟩

/-- **Coefficients of a commuting operator are smooth.** If `c_j` is `j` times continuously
differentiable, the kernel identity makes every `c_j` infinitely differentiable. -/
theorem KerId.smooth (hk : 0 < k) (hab : a < b) (h : KerId N k a b c)
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) :
    ∀ j ≤ N, ContDiffOn ℝ ∞ (c j) (Set.Ioo a b) := by
  obtain ⟨y, hy, hinj⟩ := exists_distinct hab N
  let M : ℝ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun x => Matrix.of fun l j =>
    iteratedDeriv j (ptFun k) (x - y l)
  let v : ℝ → Fin (N + 1) → ℝ := fun x l => ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1),
    (-1) ^ i * j.choose i * iteratedDeriv i (c j) (y l) *
      iteratedDeriv (j - i) (ptFun k) (x - y l)
  have hg : ∀ (j : ℕ) (l : ℝ) (x : ℝ),
      ContDiffAt ℝ ∞ (fun x => iteratedDeriv j (ptFun k) (x - l)) x := fun j l x => by
    have h1 : ContDiff ℝ ∞ (iteratedDeriv j (ptFun k)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv j (contDiff_ptFun k)
    exact (h1.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hdet : ∀ x, (M x).det ≠ 0 := fun x h0 => by
    obtain ⟨w, hw, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hw (funext fun j => ?_)
    have h2 := eq_zero_of_sum_iteratedDeriv hk (N := N)
      (v := fun j => if h : j < N + 1 then w ⟨j, h⟩ else 0) (z := fun l => x - y l)
      (fun l m hlm => hinj (by simpa using hlm)) (fun l => ?_) j (Nat.lt_succ_iff.1 j.2)
    · simp only [j.2, dite_true] at h2
      exact h2
    · have h3 := congrFun h1 l
      rw [Matrix.mulVec, dotProduct] at h3
      rw [← Fin.sum_univ_eq_sum_range fun j => (if h : j < N + 1 then w ⟨j, h⟩ else 0) *
        iteratedDeriv j (ptFun k) (x - y l)]
      rw [← show _ = (0 : ℝ) from h3]
      refine sum_congr rfl fun j _ => ?_
      simp only [j.2, dite_true, M, Matrix.of_apply]
      ring
  have hM : ∀ x ∈ Set.Ioo a b, (M x).mulVec (fun j => c j x) = v x := fun x hx => by
    funext l
    have h1 := h.expand hc hx (hy l)
    rw [← Fin.sum_univ_eq_sum_range fun j => c j x * iteratedDeriv j (ptFun k) (x - y l)] at h1
    rw [Matrix.mulVec, dotProduct, ← show _ = v x l from h1]
    exact sum_congr rfl fun j _ => by simp [M, mul_comm]
  have hcr : ∀ x ∈ Set.Ioo a b, ∀ j : Fin (N + 1),
      c j x = ((M x).updateCol j (v x)).det / (M x).det := fun x hx j => by
    rw [← Matrix.cramer_apply, ← hM x hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [hdet x]
  intro j hj
  refine ContDiffOn.congr (f := fun x => ((M x).updateCol ⟨j, Nat.lt_succ_iff.2 hj⟩ (v x)).det /
    (M x).det) (fun x _ => ContDiffAt.contDiffWithinAt ?_)
    fun x hx => hcr x hx ⟨j, Nat.lt_succ_iff.2 hj⟩
  refine ContDiffAt.div (contDiffAt_det fun l m => ?_) (contDiffAt_det fun l m => ?_) (hdet x)
  · by_cases hm : m = ⟨j, Nat.lt_succ_iff.2 hj⟩
    · subst hm
      simp only [Matrix.updateCol_self]
      exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun i _ => contDiffAt_const.mul (hg _ _ _)
    · simp only [Matrix.updateCol_ne hm]
      exact hg _ _ _
  · exact hg _ _ _

end EichlerKernel
