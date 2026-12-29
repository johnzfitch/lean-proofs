/-
No differential operator of any finite order commutes with `T_PT` for `k ≠ 1`.

This extends `NoCommuting.lean`, which has a shorter proof for order at most two, to every finite
order. The question is from "Every Context Casts a Shadow", Section 8.8, item (iv), and
"Ramanujan's Completion Machine", Remark 16.23. The operators that satisfy the kernel identity
`L_x K(x, y) = L*_y K(x, y)` form a vector space `V`. It has finite dimension, since the values of
the coefficients and their derivatives at `N + 1` points determine `L`. It is stable under
`L ↦ L'`, the derivative of all coefficients, since the kernel depends on `x - y` only. If `L' ≠ 0`
for some `L` in `V`, then `L ↦ L'` has an eigenvector among the derivatives. So `V` contains either
`e^{lx} P(D)` with `l ≠ 0`, or `x P(D) + Q(D)`, with `P ≠ 0`. For these the kernel identity at a
fixed `y` says that `(1 - e^{-lz}) g(z)`, or `z g(z)`, with `g(z) = (2cosh(z/2))^{-k}`, solves an
equation with constant coefficients. By `ConstantCoefficients.lean` this is impossible for `k ≠ 1`.
So all coefficients are constant, and `EndConditions.lean` applies.
-/
import EichlerKernel.ConstantCoefficients
import EichlerKernel.NoCommuting
import EichlerKernel.WeightedCommuting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace EichlerKernel

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff

variable {k a b : ℝ} {N : ℕ}

/-! ### Complex coefficients -/

/-- The kernel identity, written out, for complex coefficients. -/
def KerIdC (N : ℕ) (k a b : ℝ) (c : ℕ → ℝ → ℂ) : Prop :=
  ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
    ∑ j ∈ range (N + 1), c j x * ((iteratedDeriv j (ptFun k) (x - y) : ℝ) : ℂ) =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : ℂ) *
        iteratedDeriv i (c j) y * ((iteratedDeriv (j - i) (ptFun k) (x - y) : ℝ) : ℂ)

lemma contDiffAt_Ioo {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo a b)) {y : ℝ}
    (hy : y ∈ Set.Ioo a b) (i : ℕ) : ContDiffAt ℝ i f y :=
  (hf.contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le (by exact_mod_cast le_top)

/-- The coefficients of all operators of order at most `N` that satisfy the kernel identity,
extended by zero outside `(a, b)`. -/
def solSpace (N : ℕ) (k a b : ℝ) : Submodule ℂ (ℕ → ℝ → ℂ) where
  carrier := {c | (∀ j x, ¬(j ≤ N ∧ x ∈ Set.Ioo a b) → c j x = 0) ∧
    (∀ j, ContDiffOn ℝ ∞ (c j) (Set.Ioo a b)) ∧ KerIdC N k a b c}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, fun j => contDiffOn_const, fun x _ y _ => ?_⟩
    simp
  add_mem' := by
    rintro c d ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨fun j x h => by simp [h1 j x h, h4 j x h], fun j => (h2 j).add (h5 j),
      fun x hx y hy => ?_⟩
    have h7 : ∀ i j, iteratedDeriv i (c j + d j) y =
        iteratedDeriv i (c j) y + iteratedDeriv i (d j) y := fun i j =>
      iteratedDeriv_add (contDiffAt_Ioo (h2 j) hy i) (contDiffAt_Ioo (h5 j) hy i)
    simp only [h7, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
    rw [h3 x hx y hy, h6 x hx y hy]
  smul_mem' := by
    rintro r c ⟨h1, h2, h3⟩
    refine ⟨fun j x h => by simp [h1 j x h], fun j => (h2 j).const_smul r, fun x hx y hy => ?_⟩
    have h7 : ∀ i j, iteratedDeriv i (r • c j) y = r * iteratedDeriv i (c j) y := fun i j =>
      iteratedDeriv_const_smul_field r (c j)
    have h8 := congrArg (r * ·) (h3 x hx y hy)
    simp only [mul_sum] at h8
    simp only [h7, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans (sum_congr rfl fun j _ => by ring) (h8.trans (sum_congr rfl fun j _ =>
      sum_congr rfl fun i _ => by ring))

/-- The derivatives of the coefficients, extended by zero. -/
noncomputable def dCoef (a b : ℝ) (c : ℕ → ℝ → ℂ) (j : ℕ) : ℝ → ℂ :=
  (Set.Ioo a b).indicator (deriv (c j))

lemma dCoef_eqOn (c : ℕ → ℝ → ℂ) (j : ℕ) : Set.EqOn (dCoef a b c j) (deriv (c j)) (Set.Ioo a b) :=
  fun _ hx => Set.indicator_of_mem hx _

lemma iteratedDeriv_dCoef (c : ℕ → ℝ → ℂ) (i j : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo a b) :
    iteratedDeriv i (dCoef a b c j) y = iteratedDeriv (i + 1) (c j) y := by
  rw [iteratedDeriv_succ']
  exact (dCoef_eqOn c j).iteratedDeriv_of_isOpen isOpen_Ioo i hy

lemma hasDerivAt_iteratedDeriv_Ioo {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo a b)) (i : ℕ)
    {y : ℝ} (hy : y ∈ Set.Ioo a b) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f y) y := by
  rw [iteratedDeriv_succ]
  have h1 : DifferentiableOn ℝ (iteratedDerivWithin i f (Set.Ioo a b)) (Set.Ioo a b) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast WithTop.coe_lt_top _)
      isOpen_Ioo.uniqueDiffOn
  have h2 : DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo a b) :=
    h1.congr fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
  exact (h2.differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt

/-- The derivatives of the coefficients satisfy the kernel identity: apply `∂_x + ∂_y`. -/
lemma dCoef_mem {c : ℕ → ℝ → ℂ} (hc : c ∈ solSpace N k a b) :
    dCoef a b c ∈ solSpace N k a b := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun j x h => ?_, fun j => ?_, fun x hx y hy => ?_⟩
  · by_cases hx : x ∈ Set.Ioo a b
    · have hj : c j = fun _ => 0 := funext fun t => h1 j t fun h4 => h ⟨h4.1, hx⟩
      rw [dCoef_eqOn c j hx, hj, deriv_const]
    · exact Set.indicator_of_notMem hx _
  · exact ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 (h2 j)).2.congr (dCoef_eqOn c j)
  · set z := x - y with hz
    have hy' : x - z = y := by rw [hz]; ring
    let φ : ℝ → ℂ := fun s => ∑ j ∈ range (N + 1), c j s * ((iteratedDeriv j (ptFun k) z : ℝ) : ℂ) -
      ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : ℂ) *
        iteratedDeriv i (c j) (s - z) * ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ)
    have h4 : HasDerivAt φ (∑ j ∈ range (N + 1), iteratedDeriv 1 (c j) x *
        ((iteratedDeriv j (ptFun k) z : ℝ) : ℂ) -
      ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : ℂ) *
        iteratedDeriv (i + 1) (c j) y * ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ)) x := by
      refine HasDerivAt.sub (HasDerivAt.fun_sum fun j _ => ?_)
        (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_)
      · have := hasDerivAt_iteratedDeriv_Ioo (h2 j) 0 hx
        rw [iteratedDeriv_zero] at this
        exact this.mul_const _
      · have h5 := hasDerivAt_iteratedDeriv_Ioo (h2 j) i hy
        rw [← hy'] at h5
        have h6 := h5.comp_sub_const x z
        rw [hy'] at h6
        exact (h6.const_mul _).mul_const _
    have h5 : φ =ᶠ[𝓝 x] fun _ => 0 := by
      have h6 : ∀ᶠ s in 𝓝 x, s - z ∈ Set.Ioo a b :=
        (by fun_prop : Continuous fun s : ℝ => s - z).continuousAt.eventually_mem
          (isOpen_Ioo.mem_nhds (by rw [hy']; exact hy))
      filter_upwards [h6, isOpen_Ioo.mem_nhds hx] with s h7 h8
      have := h3 s h8 (s - z) h7
      rw [show s - (s - z) = z by ring] at this
      exact sub_eq_zero.2 this
    have h6 := h4.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h5)
    simp only [iteratedDeriv_dCoef c _ _ hy]
    rw [← sub_eq_zero.1 h6]
    exact sum_congr rfl fun j _ => by rw [dCoef_eqOn c j hx, iteratedDeriv_one]

/-- Differentiation of the coefficients as a linear map of the space of solutions. -/
noncomputable def dLin (N : ℕ) (k a b : ℝ) : solSpace N k a b →ₗ[ℂ] solSpace N k a b where
  toFun c := ⟨dCoef a b c.1, dCoef_mem c.2⟩
  map_add' c d := by
    refine Subtype.ext (funext fun j => funext fun x => ?_)
    by_cases hx : x ∈ Set.Ioo a b
    · have h1 := (hasDerivAt_iteratedDeriv_Ioo (c.2.2.1 j) 0 hx).differentiableAt
      have h2 := (hasDerivAt_iteratedDeriv_Ioo (d.2.2.1 j) 0 hx).differentiableAt
      rw [iteratedDeriv_zero] at h1 h2
      change dCoef a b (c.1 + d.1) j x = dCoef a b c.1 j x + dCoef a b d.1 j x
      rw [dCoef_eqOn _ j hx, dCoef_eqOn _ j hx, dCoef_eqOn _ j hx]
      exact deriv_add h1 h2
    · change dCoef a b (c.1 + d.1) j x = dCoef a b c.1 j x + dCoef a b d.1 j x
      simp only [dCoef, Set.indicator_of_notMem hx, add_zero]
  map_smul' r c := by
    refine Subtype.ext (funext fun j => funext fun x => ?_)
    change dCoef a b (r • c.1) j x = r * dCoef a b c.1 j x
    by_cases hx : x ∈ Set.Ioo a b
    · rw [dCoef_eqOn _ j hx, dCoef_eqOn _ j hx]
      have := iteratedDeriv_const_smul_field (n := 1) (x := x) r (c.1 j)
      rw [iteratedDeriv_one, iteratedDeriv_one] at this
      exact this
    · simp only [dCoef, Set.indicator_of_notMem hx, mul_zero]

/-- **The solutions form a finite-dimensional space**: the derivatives of the coefficients at
`N + 1` points `y` determine the right side of the kernel identity, and this determines the
coefficients. -/
theorem finiteDimensional_solSpace (hk : 0 < k) (hab : a < b) :
    FiniteDimensional ℂ (solSpace N k a b) := by
  obtain ⟨y, hy, hinj⟩ := exists_distinct hab N
  let ev : solSpace N k a b →ₗ[ℂ] (Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ℂ) :=
    { toFun := fun c l j i => iteratedDeriv i (c.1 j) (y l)
      map_add' := fun c d => by
        funext l j i
        exact iteratedDeriv_add (contDiffAt_Ioo (c.2.2.1 j) (hy l) i)
          (contDiffAt_Ioo (d.2.2.1 j) (hy l) i)
      map_smul' := fun r c => by
        funext l j i
        exact iteratedDeriv_const_smul_field r (c.1 j) }
  refine FiniteDimensional.of_injective ev ((injective_iff_map_eq_zero ev).2 fun c hc => ?_)
  refine Subtype.ext (funext fun j => funext fun x => ?_)
  by_cases h : j ≤ N ∧ x ∈ Set.Ioo a b
  · obtain ⟨hj, hx⟩ := h
    have h1 : ∀ l, ∑ j ∈ range (N + 1),
        c.1 j x * ((iteratedDeriv j (ptFun k) (x - y l) : ℝ) : ℂ) = 0 := fun l => by
      rw [c.2.2.2 x hx (y l) (hy l)]
      refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
      have hj1 := mem_range.1 hj
      have hi1 := mem_range.1 hi
      have h2 : iteratedDeriv i (c.1 j) (y l) = 0 :=
        congrFun (congrFun (congrFun hc l) ⟨j, hj1⟩) ⟨i, by omega⟩
      rw [h2]; ring
    have hinj' : Function.Injective fun l => x - y l := fun l m hlm => hinj (by simpa using hlm)
    refine Complex.ext ?_ ?_
    · refine eq_zero_of_sum_iteratedDeriv hk (v := fun j => (c.1 j x).re) hinj' (fun l => ?_) j hj
      have := congrArg Complex.re (h1 l)
      simpa only [Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] using this
    · refine eq_zero_of_sum_iteratedDeriv hk (v := fun j => (c.1 j x).im) hinj' (fun l => ?_) j hj
      have := congrArg Complex.im (h1 l)
      simpa only [Complex.im_sum, Complex.im_mul_ofReal, Complex.zero_im] using this
  · exact c.2.1 j x h

/-! ### The two special solutions -/

/-- The form of `no_ode` in which the last coefficient may vanish. -/
lemma no_ode' (hk : 0 < k) (hk1 : k ≠ 1) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ((Real.pi : ℂ) * Complex.I) ≠ 0 ∨ deriv f ((Real.pi : ℂ) * Complex.I) ≠ 0)
    {C : ℕ → ℂ} (hC : ∃ j ≤ N, C j ≠ 0) {l m : ℝ} (hlm : l < m)
    (h : ∀ x ∈ Set.Ioo l m, ∑ j ∈ range (N + 1),
      C j * iteratedDeriv j (fun t : ℝ => f t * ptC k t) x = 0) : False := by
  classical
  obtain ⟨j, hj, hCj⟩ := hC
  have h1 : C (Nat.findGreatest (fun j => C j ≠ 0) N) ≠ 0 :=
    Nat.findGreatest_spec (P := fun j => C j ≠ 0) hj hCj
  refine no_ode hk hk1 hf hf0 h1 hlm fun x hx => ?_
  refine Eq.trans ?_ (h x hx)
  refine sum_subset (range_subset_range.2 (Nat.succ_le_succ (Nat.findGreatest_le N)))
    fun i hi hi' => ?_
  have h2 : C i = 0 := by
    by_contra h3
    exact Nat.findGreatest_is_greatest (P := fun j => C j ≠ 0) (n := N) (k := i)
      (by simpa using hi') (Nat.lt_succ_iff.1 (mem_range.1 hi)) h3
  rw [h2, zero_mul]

lemma iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo a b)) (i : ℕ) {y : ℝ}
    (hy : y ∈ Set.Ioo a b) :
    iteratedDeriv i (fun t => (f t : ℂ)) y = ((iteratedDeriv i f y : ℝ) : ℂ) := by
  induction i generalizing y with
  | zero => simp
  | succ i ih =>
    have h1 : iteratedDeriv i (fun t => (f t : ℂ)) =ᶠ[𝓝 y]
        fun t => ((iteratedDeriv i f t : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht using ih ht
    have h2 : DifferentiableAt ℝ (iteratedDeriv i f) y := by
      have h3 : DifferentiableOn ℝ (iteratedDerivWithin i f (Set.Ioo a b)) (Set.Ioo a b) :=
        hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast WithTop.coe_lt_top _)
          isOpen_Ioo.uniqueDiffOn
      exact (h3.congr fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
        ).differentiableAt (isOpen_Ioo.mem_nhds hy)
    rw [iteratedDeriv_succ, h1.deriv_eq, iteratedDeriv_succ]
    exact h2.hasDerivAt.ofReal_comp.deriv

lemma iteratedDeriv_ptC (k : ℝ) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun t : ℝ => ptC k t) x = ((iteratedDeriv i (ptFun k) x : ℝ) : ℂ) := by
  simp only [ptC_ofReal]
  exact iteratedDeriv_ofReal (a := x - 1) (b := x + 1) (contDiff_ptFun k).contDiffOn i
    ⟨by linarith, by linarith⟩

lemma iteratedDeriv_mul_ptC {f : ℂ → ℂ} (hf : Differentiable ℂ f) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ => f t * ptC k t) x = ∑ i ∈ range (j + 1),
      (j.choose i : ℂ) * iteratedDeriv i f x * ((iteratedDeriv (j - i) (ptFun k) x : ℝ) : ℂ) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => f t :=
    (hf.contDiff (n := ∞)).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun t : ℝ => ptC k t := by
    simp only [ptC_ofReal]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_ptFun k)
  rw [iteratedDeriv_fun_mul (h1.contDiffAt.of_le (by exact_mod_cast le_top))
    (h2.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_restrict hf.differentiableOn, iteratedDeriv_ptC]

/-- There is no solution `L = e^{lx} P(D)` with `l ≠ 0`. -/
lemma no_exp_solution (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {v : ℕ → ℝ → ℂ}
    (hv : v ∈ solSpace N k a b) (hv0 : v ≠ 0) {l : ℂ} (hl : l ≠ 0)
    (h : ∀ j, ∀ x ∈ Set.Ioo a b, deriv (v j) x = l * v j x) : False := by
  obtain ⟨m, hm⟩ := exists_between hab
  have h1 : ∀ i j, ∀ x ∈ Set.Ioo a b, iteratedDeriv i (v j) x = l ^ i * v j x := by
    intro i j
    induction i with
    | zero => simp
    | succ i ih =>
      intro x hx
      have h2 : iteratedDeriv i (v j) =ᶠ[𝓝 x] fun t => l ^ i * v j t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using ih t ht
      rw [iteratedDeriv_succ, h2.deriv_eq, deriv_const_mul_field, h j x hx, pow_succ]
      ring
  have h2 : ∀ j, ∀ x ∈ Set.Ioo a b, v j x = Complex.exp (l * ((x - m : ℝ) : ℂ)) * v j m := by
    intro j
    have h3 : ∀ x ∈ Set.Ioo a b, HasDerivAt
        (fun x : ℝ => Complex.exp (-l * ((x - m : ℝ) : ℂ)) * v j x) 0 x := fun x hx => by
      have h4 : HasDerivAt (fun x : ℝ => Complex.exp (-l * ((x - m : ℝ) : ℂ)))
          (Complex.exp (-l * ((x - m : ℝ) : ℂ)) * (-l)) x := by
        have h5 : HasDerivAt (fun x : ℝ => -l * ((x - m : ℝ) : ℂ)) (-l) x := by
          simpa using (((hasDerivAt_id x).sub_const m).ofReal_comp).const_mul (-l)
        exact h5.cexp
      have h5 := (hasDerivAt_iteratedDeriv_Ioo (hv.2.1 j) 0 hx)
      rw [iteratedDeriv_zero, zero_add, iteratedDeriv_one, h j x hx] at h5
      refine (h4.mul h5).congr_deriv ?_
      ring
    obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (h3 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (h3 x hx).deriv)
    intro x hx
    have h4 := hA x hx
    have h5 := hA m hm
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h5
    rw [h5, ← h4, ← mul_assoc, ← Complex.exp_add]
    simp
  have hC : ∃ j ≤ N, v j m ≠ 0 := by
    by_contra! h3
    refine hv0 (funext fun j => funext fun x => ?_)
    by_cases hx : j ≤ N ∧ x ∈ Set.Ioo a b
    · rw [h2 j x hx.2, h3 j hx.1, mul_zero]; rfl
    · exact hv.1 j x hx
  have hf : Differentiable ℂ fun z : ℂ => 1 - Complex.exp (-l * z) := by fun_prop
  have hE : Differentiable ℂ fun z : ℂ => Complex.exp (-l * z) := by fun_prop
  refine no_ode' hk hk1 hf ?_ hC (l := a - m) (m := b - m) (by linarith) fun z hz => ?_
  · refine or_iff_not_imp_left.2 fun _ => ?_
    have h3 : HasDerivAt (fun z : ℂ => 1 - Complex.exp (-l * z))
        (l * Complex.exp (-l * ((Real.pi : ℂ) * Complex.I))) ((Real.pi : ℂ) * Complex.I) := by
      have h4 : HasDerivAt (fun z : ℂ => -l * z) (-l) ((Real.pi : ℂ) * Complex.I) := by
        simpa using (hasDerivAt_id ((Real.pi : ℂ) * Complex.I)).const_mul (-l)
      refine (h4.cexp.const_sub 1).congr_deriv ?_
      ring
    rw [h3.deriv]
    exact mul_ne_zero hl (Complex.exp_ne_zero _)
  · have hx : z + m ∈ Set.Ioo a b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h3 := hv.2.2 (z + m) hx m hm
    rw [add_sub_cancel_right] at h3
    have h4 : ∀ j, iteratedDeriv j (fun t : ℝ => (1 - Complex.exp (-l * t)) * ptC k t) z =
        ((iteratedDeriv j (ptFun k) z : ℝ) : ℂ) - ∑ i ∈ range (j + 1), (j.choose i : ℂ) *
          ((-l) ^ i * Complex.exp (-l * z)) * ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ) := by
      intro j
      have h5 : ContDiff ℝ ∞ fun t : ℝ => ptC k t := by
        simp only [ptC_ofReal]
        exact Complex.ofRealCLM.contDiff.comp (contDiff_ptFun k)
      have h6 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (-l * t) :=
        (hE.contDiff (n := ∞)).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff
      simp only [sub_mul, one_mul]
      rw [iteratedDeriv_fun_sub (h5.contDiffAt.of_le (by exact_mod_cast le_top))
        ((h6.mul h5).contDiffAt.of_le (by exact_mod_cast le_top)), iteratedDeriv_ptC,
        iteratedDeriv_mul_ptC hE]
      simp only [iteratedDeriv_cexp_const_mul]
    simp only [h4, mul_sub, sum_sub_distrib]
    simp only [h1 _ _ m hm, h2 _ (z + m) hx, add_sub_cancel_right] at h3
    have h5 := congrArg (Complex.exp (-l * z) * ·) h3
    simp only [mul_sum] at h5 ⊢
    have h6 : Complex.exp (-l * z) * Complex.exp (l * z) = 1 := by
      rw [← Complex.exp_add]; simp
    have h7 : ∑ j ∈ range (N + 1), v j m * ((iteratedDeriv j (ptFun k) z : ℝ) : ℂ) =
        ∑ j ∈ range (N + 1), Complex.exp (-l * z) * (Complex.exp (l * z) * v j m *
          ((iteratedDeriv j (ptFun k) z : ℝ) : ℂ)) :=
      sum_congr rfl fun j _ => by
        linear_combination -(v j m * ((iteratedDeriv j (ptFun k) z : ℝ) : ℂ)) * h6
    rw [h7, h5, ← sum_sub_distrib]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_sub_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [neg_pow l i]
    ring

/-- There is no solution `L = x P(D) + Q(D)` with `P ≠ 0`. -/
lemma no_linear_solution (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {v w : ℕ → ℝ → ℂ}
    (hv : v ∈ solSpace N k a b) (hw : w ∈ solSpace N k a b) (hv0 : v ≠ 0)
    (h : ∀ j, ∀ x ∈ Set.Ioo a b, deriv (v j) x = 0)
    (h' : ∀ j, ∀ x ∈ Set.Ioo a b, deriv (w j) x = v j x) : False := by
  obtain ⟨m, hm⟩ := exists_between hab
  have h1 : ∀ j, ∀ x ∈ Set.Ioo a b, v j x = v j m := fun j => by
    obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      ((hv.2.1 j).differentiableOn (by simp)) (h j)
    exact fun x hx => (hA x hx).trans (hA m hm).symm
  have h2 : ∀ j, ∀ x ∈ Set.Ioo a b, w j x = w j m + ((x - m : ℝ) : ℂ) * v j m := fun j => by
    have h3 : ∀ x ∈ Set.Ioo a b, HasDerivAt
        (fun x : ℝ => w j x - ((x - m : ℝ) : ℂ) * v j m) 0 x := fun x hx => by
      have h4 : HasDerivAt (fun x : ℝ => ((x - m : ℝ) : ℂ) * v j m) (v j m) x := by
        simpa using (((hasDerivAt_id x).sub_const m).ofReal_comp).mul_const (v j m)
      have h5 := (hasDerivAt_iteratedDeriv_Ioo (hw.2.1 j) 0 hx)
      rw [iteratedDeriv_zero, zero_add, iteratedDeriv_one, h' j x hx, h1 j x hx] at h5
      exact (h5.sub h4).congr_deriv (sub_self _)
    obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (h3 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (h3 x hx).deriv)
    intro x hx
    have h4 := hA x hx
    have h5 := hA m hm
    simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero] at h5
    rw [h5, ← h4]; ring
  have hC : ∃ j ≤ N, v j m ≠ 0 := by
    by_contra! h3
    refine hv0 (funext fun j => funext fun x => ?_)
    by_cases hx : j ≤ N ∧ x ∈ Set.Ioo a b
    · rw [h1 j x hx.2, h3 j hx.1]; rfl
    · exact hv.1 j x hx
  have h3 : ∀ j, iteratedDeriv 1 (w j) m = v j m := fun j => by
    rw [iteratedDeriv_one, h' j m hm]
  have h4 : ∀ i j, iteratedDeriv (i + 2) (w j) m = 0 := fun i j => by
    have h5 : deriv (w j) =ᶠ[𝓝 m] fun _ => v j m := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
      rw [h' j x hx, h1 j x hx]
    rw [iteratedDeriv_succ', h5.iteratedDeriv_eq]
    simp [iteratedDeriv_const]
  refine no_ode' hk hk1 differentiable_id (Or.inl ?_) hC (l := a - m) (m := b - m) (by linarith)
    fun z hz => ?_
  · exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  · have hx : z + m ∈ Set.Ioo a b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h5 := hw.2.2 (z + m) hx m hm
    simp only [add_sub_cancel_right, h2 _ (z + m) hx] at h5
    have h6 : ∀ i j, (-1) ^ i * iteratedDeriv i (w j) m + v j m * iteratedDeriv i id (z : ℂ) =
        if i = 0 then w j m + z * v j m else 0 := fun i j => by
      rcases i with _ | _ | i
      · simp; ring
      · simp [iteratedDeriv_one, h' j m hm]
      · rw [h4, iteratedDeriv_id]; simp
    have h7 : ∀ j ∈ range (N + 1),
        (w j m + z * v j m) * ((iteratedDeriv j (ptFun k) z : ℝ) : ℂ) = ∑ i ∈ range (j + 1),
          ((-1) ^ i * (j.choose i : ℂ) * iteratedDeriv i (w j) m *
            ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ) + v j m * ((j.choose i : ℂ) *
              iteratedDeriv i id (z : ℂ) * ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ))) :=
      fun j _ => by
        have h8 : ∀ i ∈ range (j + 1), ((-1) ^ i * (j.choose i : ℂ) * iteratedDeriv i (w j) m *
            ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ) + v j m * ((j.choose i : ℂ) *
              iteratedDeriv i id (z : ℂ) * ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ))) =
            (if i = 0 then w j m + z * v j m else 0) * (j.choose i : ℂ) *
              ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ) := fun i _ => by
          rw [← h6 i j]; ring
        rw [sum_congr rfl h8, sum_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro hi; simp at hi
    rw [sum_congr rfl h7] at h5
    simp only [sum_add_distrib, ← mul_sum] at h5
    have h8 : ∀ j, iteratedDeriv j (fun t : ℝ => id (t : ℂ) * ptC k t) z = ∑ i ∈ range (j + 1),
      (j.choose i : ℂ) * iteratedDeriv i id (z : ℂ) *
        ((iteratedDeriv (j - i) (ptFun k) z : ℝ) : ℂ) :=
      fun j => iteratedDeriv_mul_ptC differentiable_id j z
    simp only [h8]
    linear_combination h5

/-- **Every solution of the kernel identity has constant coefficients if `k ≠ 1`.** -/
theorem dCoef_eq_zero (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {c : ℕ → ℝ → ℂ}
    (hc : c ∈ solSpace N k a b) : dCoef a b c = 0 := by
  by_contra hne
  have := finiteDimensional_solSpace (N := N) hk hab
  let R := LinearMap.range (dLin N k a b)
  have hR : Nontrivial R := ⟨⟨dLin N k a b ⟨c, hc⟩, LinearMap.mem_range_self _ _⟩, 0, fun h =>
    hne (congrArg Subtype.val (congrArg Subtype.val h))⟩
  let f : Module.End ℂ R := (dLin N k a b).restrict (p := R) (q := R)
    fun x _ => LinearMap.mem_range_self _ x
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  obtain ⟨w, hw⟩ := v.2
  have h1 : dCoef a b v.1.1 = l • v.1.1 :=
    congrArg Subtype.val (congrArg Subtype.val hv.apply_eq_smul)
  have h2 : dCoef a b w.1 = v.1.1 := congrArg Subtype.val hw
  have hv0 : v.1.1 ≠ 0 := fun h => hv.2 (Subtype.ext (Subtype.ext h))
  have h3 : ∀ j, ∀ x ∈ Set.Ioo a b, deriv (v.1.1 j) x = l * v.1.1 j x := fun j x hx => by
    rw [← dCoef_eqOn _ j hx, h1]; rfl
  by_cases hl0 : l = 0
  · refine no_linear_solution hk hk1 hab v.1.2 w.2 hv0 (fun j x hx => ?_) fun j x hx => ?_
    · rw [h3 j x hx, hl0, zero_mul]
    · rw [← dCoef_eqOn _ j hx, h2]
  · exact no_exp_solution hk hk1 hab v.1.2 hv0 hl0 h3

/-! ### Operators of any finite order -/

/-- For `k ≠ 1` the kernel identity makes all coefficients constant. -/
theorem KerId.const (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {c : ℕ → ℝ → ℝ}
    (h : KerId N k a b c) (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) :
    ∃ C : ℕ → ℝ, ∀ j ≤ N, ∀ x ∈ Set.Ioo a b, c j x = C j := by
  classical
  have hs := h.smooth hk hab hc
  let d : ℕ → ℝ → ℂ := fun j x => if j ≤ N ∧ x ∈ Set.Ioo a b then (c j x : ℂ) else 0
  have h1 : ∀ j ≤ N, Set.EqOn (d j) (fun x => (c j x : ℂ)) (Set.Ioo a b) := fun j hj x hx =>
    ite_eq_left ⟨hj, hx⟩
  have hd : d ∈ solSpace N k a b := by
    refine ⟨fun j x h2 => ite_eq_right h2, fun j => ?_, fun x hx y hy => ?_⟩
    · by_cases hj : j ≤ N
      · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hs j hj)).congr (h1 j hj)
      · exact (contDiffOn_const (c := (0 : ℂ))).congr fun x _ => ite_eq_right fun h2 => hj h2.1
    · have h2 := congrArg (fun r : ℝ => (r : ℂ)) (h.expand hc hx hy)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_natCast] at h2
      refine Eq.trans (sum_congr rfl fun j hj => ?_) (h2.trans (sum_congr rfl fun j hj =>
        sum_congr rfl fun i _ => ?_))
      · rw [h1 j (Nat.lt_succ_iff.1 (mem_range.1 hj)) hx]
      · have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
        rw [(h1 j hj').iteratedDeriv_of_isOpen isOpen_Ioo i hy,
          iteratedDeriv_ofReal (hs j hj') i hy]
  have h2 := dCoef_eq_zero hk hk1 hab hd
  obtain ⟨m, hm⟩ := exists_between hab
  refine ⟨fun j => c j m, fun j hj => ?_⟩
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    ((hd.2.1 j).differentiableOn (by simp)) fun x hx => by
      rw [← dCoef_eqOn d j hx, h2]; rfl
  intro x hx
  have h3 := (hA x hx).trans (hA m hm).symm
  rw [h1 j hj hx, h1 j hj hm] at h3
  exact Complex.ofReal_injective h3

/-- **A differential operator of any finite order that commutes with `T` has constant coefficients
if `k ≠ 1`.** `T` is the truncated operator with the kernel `(2cosh((x-s)/2))^{-k}` on `[a, b]`, the
operator is `L f = ∑_{j ≤ N} c_j f^{(j)}` with real coefficients `c_j` of class `C^j` on `(a, b)`,
and `L T f = T L f` is asked for smooth functions with compact support in `(a, b)` only. -/
theorem const_of_commute (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {c : ℕ → ℝ → ℝ}
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b))
    (h : ∀ f, IsTest a b f → ∀ x ∈ Set.Ioo a b,
      diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) :
    ∃ C : ℕ → ℝ, ∀ j ≤ N, ∀ x ∈ Set.Ioo a b, c j x = C j :=
  (kerId_of_commute hc h).const hk hk1 hab hc

/-- **For `k ≠ 1` no differential operator of positive order commutes with `T`, whatever the
domain.** Let `D` be any set of functions that contains the test functions of `(a, b)` and is mapped
into itself by `T`. If `L = ∑_{j ≤ N} c_j D^j` satisfies `L T f = T L f` on `(a, b)` for all `f` in
`D`, then `L` is multiplication by a constant. This answers the question of "Every Context Casts a
Shadow", Section 8.8, item (iv), and of "Ramanujan's Completion Machine", Remark 16.23, for
differential operators of finite order with real coefficients `c_j` of class `C^j`. For order two it
is known from the classification of Grabovsky and Hovsepyan, arXiv:2107.03016. For a weighted
kernel there is a commuting operator, see `slOp_commute`. -/
theorem no_commuting (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {c : ℕ → ℝ → ℝ}
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) {D : Set (ℝ → ℝ)}
    (hD : ∀ f, IsTest a b f → f ∈ D) (hT : ∀ f ∈ D, Tint k a b f ∈ D)
    (h : ∀ f ∈ D, ∀ x ∈ Set.Ioo a b,
      diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioo a b, c 0 x = C ∧ ∀ j, 1 ≤ j → j ≤ N → c j x = 0 := by
  obtain ⟨C, hC⟩ := const_of_commute hk hk1 hab hc fun f hf => h f (hD f hf)
  have h1 := scalar_of_const hk hab hC hD hT h
  exact ⟨C 0, fun x hx => ⟨hC 0 (Nat.zero_le N) x hx, fun j hj hj' => by
    rw [hC j hj' x hx, h1 j hj hj']⟩⟩

/-- **A commuting differential operator exists only for `k = 1`.** For `k > 0` there is an operator
of positive finite order, with real coefficients `c_j` of class `C^j` on `(a, b)`, that commutes
with `T` on all smooth functions if and only if `k = 1`. -/
theorem exists_commuting_iff (hk : 0 < k) (hab : a < b) :
    (∃ (N : ℕ) (c : ℕ → ℝ → ℝ), (∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) ∧
      (∃ j, 1 ≤ j ∧ j ≤ N ∧ ∃ x ∈ Set.Ioo a b, c j x ≠ 0) ∧
      ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ Set.Ioo a b,
        diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) ↔ k = 1 := by
  constructor
  · rintro ⟨N, c, hc, ⟨j, hj, hjN, x, hx, hne⟩, h⟩
    by_contra hk1
    obtain ⟨C, hC⟩ := no_commuting hk hk1 hab hc (D := {f | ContDiff ℝ ∞ f})
      (fun _ hf => hf.smooth)
      (fun f hf => contDiff_Tint
        ((show ContDiff ℝ ∞ f from hf).continuous.intervalIntegrable a b)) h
    exact hne ((hC x hx).2 j hj hjN)
  · rintro rfl
    have hsl : ∀ f : ℝ → ℝ, diffOp2 (rho a b) (fun t => -2 * Real.sinh (2 * t - a - b))
        (fun t => -(3 / 4) * Real.cosh (2 * t - a - b)) f = slOp 1 a b f := fun f => by
      funext t; simp only [diffOp2, slOp]; ring
    obtain ⟨m, hm⟩ := exists_between hab
    refine ⟨2, coef2 (rho a b) (fun t => -2 * Real.sinh (2 * t - a - b))
      (fun t => -(3 / 4) * Real.cosh (2 * t - a - b)), fun j hj => ?_,
      ⟨2, by norm_num, le_rfl, m, hm, (rho_pos hm).ne'⟩, fun f hf x _ => ?_⟩
    · interval_cases j
      · exact (by fun_prop : ContDiff ℝ _ fun t => -(3 / 4) * Real.cosh (2 * t - a - b)).contDiffOn
      · exact (by fun_prop : ContDiff ℝ _ fun t => -2 * Real.sinh (2 * t - a - b)).contDiffOn
      · exact (by unfold rho; fun_prop : ContDiff ℝ _ (rho a b)).contDiffOn
    · rw [diffOp_coef2, diffOp_coef2, hsl, hsl]
      have hf2 : ContDiff ℝ 2 f := by exact_mod_cast contDiff_infty.1 hf 2
      exact gaillac_gautier hab hf2.contDiffOn x

end EichlerKernel
