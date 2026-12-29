/-
Tool for the split model of the Albert algebra: combinations of finitely many vectors with integer
coefficients, given as lists, and a test for their equality that the kernel can evaluate.
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

namespace AlbertModules

/-- A combination `∑ c vₘ` with integer coefficients, as the list of the pairs `(m, c)`. -/
abbrev Comb : Type := List (ℕ × ℤ)

namespace Comb

/-- The coefficient of `vₘ`. -/
def coef (l : Comb) (m : ℕ) : ℤ := l.foldr (fun x s => bif x.1 == m then x.2 + s else s) 0

/-- The test for a combination that is zero. -/
def isZero (l : Comb) : Bool := l.all fun x => coef l x.1 == 0

/-- The combination multiplied by an integer. -/
def scale (c : ℤ) (l : Comb) : Comb := l.map fun x => (x.1, c * x.2)

/-- The test for two equal combinations. -/
def same (l l' : Comb) : Bool := isZero (l ++ scale (-1) l')

/-- `l` with the combination `f m` in place of `vₘ`. -/
def bind (l : Comb) (f : ℕ → Comb) : Comb := l.flatMap fun x => scale x.2 (f x.1)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The value `∑ c vₘ` of a combination. -/
def eval (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (v : ℕ → V) : Comb → V
  | [] => 0
  | x :: l => (x.2 : K) • v x.1 + eval K v l

@[simp] lemma eval_nil (v : ℕ → V) : eval K v [] = 0 := rfl

lemma eval_cons (v : ℕ → V) (x : ℕ × ℤ) (l : Comb) :
    eval K v (x :: l) = (x.2 : K) • v x.1 + eval K v l := rfl

lemma eval_append (v : ℕ → V) (l l' : Comb) :
    eval K v (l ++ l') = eval K v l + eval K v l' := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.cons_append, eval_cons, eval_cons, ih, add_assoc]

lemma eval_scale (v : ℕ → V) (c : ℤ) (l : Comb) : eval K v (scale c l) = (c : K) • eval K v l := by
  induction l with
  | nil => simp [scale]
  | cons x l ih =>
    rw [scale, List.map_cons, eval_cons, eval_cons, smul_add, ← ih, scale, smul_smul, Int.cast_mul]

lemma eval_bind (v : ℕ → V) (l : Comb) (f : ℕ → Comb) :
    eval K v (bind l f) = eval K (fun m => eval K v (f m)) l := by
  induction l with
  | nil => simp [bind]
  | cons x l ih => rw [bind, List.flatMap_cons, eval_append, eval_scale, eval_cons, ← ih, bind]

lemma map_eval {W : Type*} [AddCommGroup W] [Module K W] (g : V →ₗ[K] W) (v : ℕ → V) (l : Comb) :
    g (eval K v l) = eval K (fun m => g (v m)) l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [eval_cons, eval_cons, map_add, map_smul, ih]

lemma eval_congr {v w : ℕ → V} (l : Comb) (h : ∀ x ∈ l, v x.1 = w x.1) :
    eval K v l = eval K w l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [eval_cons, eval_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

lemma eval_smul (a : K) (v : ℕ → V) (l : Comb) :
    eval K (fun m => a • v m) l = a • eval K v l :=
  (map_eval (a • (LinearMap.id : V →ₗ[K] V)) v l).symm

/-- The combination as a function with finite support. -/
noncomputable def toFinsupp (l : Comb) : ℕ →₀ ℤ :=
  l.foldr (fun x s => Finsupp.single x.1 x.2 + s) 0

lemma toFinsupp_cons (x : ℕ × ℤ) (l : Comb) :
    toFinsupp (x :: l) = Finsupp.single x.1 x.2 + toFinsupp l := rfl

lemma toFinsupp_apply (l : Comb) (m : ℕ) : toFinsupp l m = coef l m := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [toFinsupp_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases h : x.1 = m <;> simp [coef, h]

lemma coef_eq_zero {l : Comb} {m : ℕ} (h : ∀ x ∈ l, x.1 ≠ m) : coef l m = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 := ih fun y hy => h y (by simp [hy])
    have h2 := h x (by simp)
    rw [coef] at h1 ⊢
    rw [List.foldr_cons, h1]
    simp [h2]

lemma toFinsupp_eq_zero {l : Comb} (h : isZero l = true) : toFinsupp l = 0 := by
  ext m
  rw [toFinsupp_apply, Finsupp.zero_apply]
  rw [isZero, List.all_eq_true] at h
  by_cases hm : ∃ x ∈ l, x.1 = m
  · obtain ⟨x, hx, rfl⟩ := hm
    simpa using h x hx
  · push Not at hm
    exact coef_eq_zero hm

lemma eval_eq (v : ℕ → V) (l : Comb) :
    eval K v l = (toFinsupp l).sum fun m c => (c : K) • v m := by
  induction l with
  | nil => simp [toFinsupp]
  | cons x l ih =>
    rw [toFinsupp_cons, Finsupp.sum_add_index' (by simp) (by intros; rw [Int.cast_add, add_smul]),
      Finsupp.sum_single_index (by simp), eval_cons, ih]

/-- The test `isZero` is sound. -/
lemma eval_eq_zero (v : ℕ → V) {l : Comb} (h : isZero l = true) : eval K v l = 0 := by
  rw [eval_eq, toFinsupp_eq_zero h, Finsupp.sum_zero_index]

/-- The test `same` is sound. -/
lemma eval_eq_of_same (v : ℕ → V) {l l' : Comb} (h : same l l' = true) :
    eval K v l = eval K v l' := by
  have h1 := eval_eq_zero (K := K) v h
  rw [eval_append, eval_scale] at h1
  rw [← sub_eq_zero, ← h1]
  push_cast
  rw [neg_one_smul, sub_eq_add_neg]

end Comb

end AlbertModules
