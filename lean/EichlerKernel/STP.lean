/-
Strict total positivity of the kernels of the shadow series: "Shadow Tokens: proofs", proof of
Theorem 4.1, Step 2, and the same step in the other papers.

The proof is the paper's. Andréief's identity (`andreief`) writes a determinant of integrals as an
integral of a product of two determinants. It is stated over the whole space with the factor `n!`
instead of over the ordered chamber. The paper says that `det[e^{-y_i s_l}]` has the sign
`(-1)^{m(m-1)/2}`; the only thing needed is that this sign does not depend on the `y_i`, and that
follows because the determinant does not vanish on the convex set of increasing tuples. The formula
over the ordered chamber and the sign are in `Determinants.lean`.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Pi

namespace EichlerKernel

open MeasureTheory Finset Set

/-- The matrix `K(x_i, y_j)`. -/
def kmat (K : ℝ → ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => K (x i) (y j)

/-- Strict total positivity on a set `S`: every determinant `det K(x_i, y_j)` with increasing
rows and columns from `S` is positive. -/
def STP (S : Set ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → StrictMono x → StrictMono y →
    0 < (kmat K x y).det

lemma STP.mono {S S' : Set ℝ} {K : ℝ → ℝ → ℝ} (h : STP S K) (hS : S' ⊆ S) : STP S' K :=
  fun n x y hx hy => h n x y (fun i => hS (hx i)) fun i => hS (hy i)

/-- A strictly totally positive kernel is positive. -/
lemma STP.pos {S : Set ℝ} {K : ℝ → ℝ → ℝ} (h : STP S K) {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) :
    0 < K t s := by
  have := h 1 (fun _ => t) (fun _ => s) (fun _ => ht) (fun _ => hs) (Subsingleton.strictMono _)
    (Subsingleton.strictMono _)
  simpa [kmat] using this

/-- Positive factors and increasing substitutions preserve strict total positivity. -/
lemma STP.comp {S S' : Set ℝ} {K : ℝ → ℝ → ℝ} (h : STP S K) {φ u v : ℝ → ℝ} (hφ : StrictMono φ)
    (hS : ∀ t ∈ S', φ t ∈ S) (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 < v t) :
    STP S' fun t s => u t * K (φ t) (φ s) * v s := by
  intro n x y hx hy hx1 hy1
  have e : kmat (fun t s => u t * K (φ t) (φ s) * v s) x y =
      Matrix.of fun i j => v (y j) * (Matrix.of fun i j => u (x i) *
        kmat K (φ ∘ x) (φ ∘ y) i j) i j := by
    ext i j; simp [kmat]; ring
  rw [e, Matrix.det_mul_row, Matrix.det_mul_column]
  exact mul_pos (prod_pos fun i _ => hv _) (mul_pos (prod_pos fun i _ => hu _)
    (h n _ _ (fun i => hS _ (hx i)) (fun i => hS _ (hy i)) (hφ.comp hx1) (hφ.comp hy1)))

/-- The determinant of a strictly totally positive kernel cannot have a combination of its columns
that vanishes at as many points: `∑ c_j K(·, y_j)` with `n` terms has at most `n - 1` zeros. -/
lemma STP.eq_zero {S : Set ℝ} {K : ℝ → ℝ → ℝ} (h : STP S K) {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (hx1 : StrictMono x) (hy1 : StrictMono y)
    {c : Fin n → ℝ} (hc : ∀ i, ∑ j, c j * K (x i) (y j) = 0) : c = 0 := by
  by_contra hne
  refine (h n x y hx hy hx1 hy1).ne' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hne, ?_⟩)
  funext i
  simpa [kmat, Matrix.mulVec, dotProduct, mul_comm] using hc i

/-! ### Andréief's identity -/

section Andreief

variable {n : ℕ} {ν : Measure ℝ}

/-- **Andréief's identity**, over all of `ℝⁿ`:
`n! · det[∫ f_i g_j dν] = ∫ det[f_i(s_l)] det[g_j(s_l)] dν(s_1)⋯dν(s_n)`. -/
theorem andreief [SigmaFinite ν] (f g : Fin n → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun s => f i s * g j s) ν) :
    Integrable (fun s : Fin n → ℝ => (Matrix.of fun i l => f i (s l)).det *
        (Matrix.of fun j l => g j (s l)).det) (Measure.pi fun _ => ν) ∧
      ∫ s : Fin n → ℝ, (Matrix.of fun i l => f i (s l)).det * (Matrix.of fun j l => g j (s l)).det
        ∂(Measure.pi fun _ => ν) =
      (n.factorial : ℝ) * (Matrix.of fun i j => ∫ s, f i s * g j s ∂ν).det := by
  have e : ∀ s : Fin n → ℝ, (Matrix.of fun i l => f i (s l)).det *
      (Matrix.of fun j l => g j (s l)).det = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ l, (f (σ l) (s l) * g (τ l) (s l)) := by
    intro s
    rw [Matrix.det_apply', Matrix.det_apply', sum_mul_sum]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply, prod_mul_distrib]; ring
  have hi : ∀ σ τ : Equiv.Perm (Fin n), Integrable (fun s : Fin n → ℝ =>
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ l, (f (σ l) (s l) * g (τ l) (s l))) (Measure.pi fun _ => ν) := fun σ τ =>
    (Integrable.fintype_prod (f := fun l x => f (σ l) x * g (τ l) x)
      fun l => h (σ l) (τ l)).const_mul _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi σ τ, ?_⟩
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi σ τ]
  have key : ∀ σ : Equiv.Perm (Fin n), ∫ s : Fin n → ℝ, ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ l, (f (σ l) (s l) * g (τ l) (s l)) ∂(Measure.pi fun _ => ν) =
      (Matrix.of fun i j => ∫ s, f i s * g j s ∂ν).det := by
    intro σ
    set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∫ s, f i s * g j s ∂ν with hA
    rw [integral_finsetSum _ fun τ _ => hi σ τ]
    have h1 : ∀ τ : Equiv.Perm (Fin n), ∫ s : Fin n → ℝ,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ l, (f (σ l) (s l) * g (τ l) (s l)) ∂(Measure.pi fun _ => ν) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ l, (A.submatrix σ id).transpose (τ l) l) := by
      intro τ
      rw [integral_const_mul, integral_fintype_prod_eq_prod (fun l x => f (σ l) x * g (τ l) x)]
      simp [hA, mul_assoc]
    simp_rw [h1]
    rw [← mul_sum, ← Matrix.det_apply', Matrix.det_transpose, Matrix.det_permute, ← mul_assoc,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [sum_congr rfl fun σ _ => key σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- The product of two determinants does not depend on the order of the points, so if it is
positive for increasing points of `U` it is nonnegative for all points of `U`. -/
lemma det_mul_det_nonneg {U : Set ℝ} (f g : Fin n → ℝ → ℝ)
    (hp : ∀ s : Fin n → ℝ, (∀ l, s l ∈ U) → StrictMono s →
      0 < (Matrix.of fun i l => f i (s l)).det * (Matrix.of fun j l => g j (s l)).det)
    (s : Fin n → ℝ) (hs : ∀ l, s l ∈ U) :
    0 ≤ (Matrix.of fun i l => f i (s l)).det * (Matrix.of fun j l => g j (s l)).det := by
  by_cases hi : Function.Injective s
  · set σ := Tuple.sort s
    have hm : StrictMono (s ∘ σ) :=
      (Tuple.monotone_sort s).strictMono_of_injective (hi.comp σ.injective)
    have h1 := hp (s ∘ σ) (fun l => hs _) hm
    have e : ∀ f : Fin n → ℝ → ℝ, (Matrix.of fun i l => f i ((s ∘ σ) l)).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of fun i l => f i (s l)).det := fun f =>
      Matrix.det_permute' σ (Matrix.of fun i l => f i (s l))
    rw [e f, e g] at h1
    have h2 : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    nlinarith
  · simp only [Function.Injective, not_forall] at hi
    obtain ⟨a, b, hab, hne⟩ := hi
    rw [Matrix.det_zero_of_column_eq (M := Matrix.of fun i l => f i (s l)) hne
      fun k => by simp [hab], zero_mul]

/-- The determinant of the integrals `∫ f_i g_j dν` is positive if the product of the determinants
`det[f_i(s_l)]` and `det[g_j(s_l)]` is positive for increasing points. The measure `ν` lives on `U`
and charges `n` sets that lie one after the other. -/
theorem det_integral_pos [SigmaFinite ν] {U : Set ℝ} (hU : ∀ᵐ s ∂ν, s ∈ U)
    (f g : Fin n → ℝ → ℝ) (h : ∀ i j, Integrable (fun s => f i s * g j s) ν)
    (hp : ∀ s : Fin n → ℝ, (∀ l, s l ∈ U) → StrictMono s →
      0 < (Matrix.of fun i l => f i (s l)).det * (Matrix.of fun j l => g j (s l)).det)
    (J : Fin n → Set ℝ) (hJ : ∀ l, J l ⊆ U) (hJ0 : ∀ l, ν (J l) ≠ 0)
    (hJ1 : ∀ l m, l < m → ∀ x ∈ J l, ∀ y ∈ J m, x < y) :
    0 < (Matrix.of fun i j => ∫ s, f i s * g j s ∂ν).det := by
  obtain ⟨h1, h2⟩ := andreief f g h
  have h3 : 0 < ∫ s : Fin n → ℝ, (Matrix.of fun i l => f i (s l)).det *
      (Matrix.of fun j l => g j (s l)).det ∂(Measure.pi fun _ => ν) := by
    rw [integral_pos_iff_support_of_nonneg_ae ?_ h1]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Set.pi univ J) ?_)
      · rw [Measure.pi_pi]
        exact pos_iff_ne_zero.2 (prod_ne_zero_iff.2 fun l _ => hJ0 l)
      · intro s hs
        have hs1 : ∀ l, s l ∈ J l := fun l => hs l (mem_univ l)
        exact (hp s (fun l => hJ l (hs1 l)) fun l m hlm => hJ1 l m hlm _ (hs1 l) _ (hs1 m)).ne'
    · have : ∀ᵐ s : Fin n → ℝ ∂(Measure.pi fun _ => ν), ∀ l, s l ∈ U := by
        rw [ae_all_iff]
        exact fun l => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => ν) (i := l)).eventually hU
      filter_upwards [this] with s hs using det_mul_det_nonneg f g hp s hs
  rw [h2] at h3
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h3

end Andreief

/-- Consecutive intervals inside `(c, d)`. -/
lemma exists_consecutive {c d : ℝ} (hcd : c < d) (n : ℕ) :
    ∃ p : Fin n → ℝ, ∃ δ > 0, (∀ l, c ≤ p l ∧ p l + δ ≤ d) ∧
      ∀ l m, l < m → ∀ x ∈ Ioo (p l) (p l + δ), ∀ y ∈ Ioo (p m) (p m + δ), x < y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 0, 1, one_pos, fun l => l.elim0, fun l => l.elim0⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < (d - c) / n := div_pos (sub_pos.2 hcd) hn'
  refine ⟨fun l => c + l * ((d - c) / n), (d - c) / n, hd, fun l => ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ (l : ℝ) * ((d - c) / n) := by positivity
    linarith
  · have h1 : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast l.2
    have h2 := mul_le_mul_of_nonneg_right h1 hd.le
    rw [mul_div_cancel₀ _ hn'.ne'] at h2
    linarith
  · intro l m hlm x hx y hy
    have h1 : ((l : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast hlm
    have h2 := mul_le_mul_of_nonneg_right h1 hd.le
    have := hx.2
    have := hy.1
    linarith

/-! ### Sums of exponentials -/

/-- `∑ c_l e^{-x s_l}` with `n` different exponents and `n` zeros is zero. -/
lemma exp_sum_eq_zero : ∀ (n : ℕ) (s : Fin n → ℝ), StrictMono s → ∀ (c x : Fin n → ℝ),
    StrictMono x → (∀ i, ∑ l, c l * Real.exp (-(x i * s l)) = 0) → c = 0 := by
  intro n
  induction n with
  | zero => intro s _ c x _ _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro s hs c x hx h
    set L := s (Fin.last n)
    let F : ℝ → ℝ := fun t => ∑ l, c l * Real.exp (t * (L - s l))
    have hF : ∀ i, F (x i) = 0 := by
      intro i
      have : F (x i) = Real.exp (x i * L) * ∑ l, c l * Real.exp (-(x i * s l)) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rw [this, h i, mul_zero]
    let F' : ℝ → ℝ := fun t => ∑ l, c l * (Real.exp (t * (L - s l)) * (L - s l))
    have hd : ∀ t, HasDerivAt F (F' t) t := by
      intro t
      refine HasDerivAt.fun_sum fun l _ => HasDerivAt.const_mul _ ?_
      simpa using ((hasDerivAt_id t).mul_const (L - s l)).exp
    have hz : ∀ i : Fin n, ∃ t ∈ Ioo (x i.castSucc) (x i.succ), F' t = 0 := fun i =>
      exists_hasDerivAt_eq_zero (hx i.castSucc_lt_succ)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) (by rw [hF, hF]) fun t _ => hd t
    choose y hy hy0 using hz
    have hym : StrictMono y := by
      intro i j hij
      have h1 : i.succ ≤ j.castSucc := by
        rw [Fin.le_def]; simpa using hij
      exact ((hy i).2.trans_le (hx.monotone h1)).trans (hy j).1
    have h2 := ih (s ∘ Fin.castSucc) (hs.comp Fin.strictMono_castSucc)
      (fun l => c l.castSucc * (L - s l.castSucc)) y hym fun i => by
        have h3 := hy0 i
        simp only [F', Fin.sum_univ_castSucc, L, sub_self, mul_zero, add_zero] at h3
        have h4 : ∑ l : Fin n, c l.castSucc * (L - s l.castSucc) *
            Real.exp (-(y i * s l.castSucc)) = Real.exp (-(y i * L)) *
              ∑ l : Fin n, c l.castSucc * (Real.exp (y i * (L - s l.castSucc)) *
                (L - s l.castSucc)) := by
          rw [mul_sum]
          refine sum_congr rfl fun l _ => ?_
          have : Real.exp (-(y i * s l.castSucc)) =
              Real.exp (-(y i * L)) * Real.exp (y i * (L - s l.castSucc)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
        simp only [Function.comp_apply]
        rw [h4, h3, mul_zero]
    have h3 : ∀ l : Fin n, c l.castSucc = 0 := by
      intro l
      have := congrFun h2 l
      simp only [Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_right (sub_ne_zero.2 (hs (Fin.castSucc_lt_last l)).ne')
    have h4 : c (Fin.last n) = 0 := by
      have := h 0
      rw [Fin.sum_univ_castSucc] at this
      simp only [h3, zero_mul, sum_const_zero, zero_add, mul_eq_zero] at this
      exact this.resolve_right (Real.exp_pos _).ne'
    funext l
    refine Fin.lastCases h4 (fun l => h3 l) l

/-- For fixed increasing `s` the determinant `det[e^{-x_i s_l}]` has the same sign for all
increasing `x`. -/
lemma exp_det_mul_pos {n : ℕ} {s x y : Fin n → ℝ} (hs : StrictMono s) (hx : StrictMono x)
    (hy : StrictMono y) : 0 < (Matrix.of fun i l => Real.exp (-(x i * s l))).det *
      (Matrix.of fun j l => Real.exp (-(y j * s l))).det := by
  let D : (Fin n → ℝ) → ℝ := fun x => (Matrix.of fun i l => Real.exp (-(x i * s l))).det
  have hD : Continuous D := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun l => ?_)
    simp only [Matrix.of_apply]
    fun_prop
  have h0 : ∀ x : Fin n → ℝ, StrictMono x → D x ≠ 0 := by
    intro x hx h
    obtain ⟨c, hc, hc2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hc (exp_sum_eq_zero n s hs c x hx fun i => ?_)
    have := congrFun hc2 i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have hC : IsPreconnected {x : Fin n → ℝ | StrictMono x} := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab i j hij => ?_
    have h1 : x i < x j := hx hij
    have h2 : y i < y j := hy hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab; subst hab; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left h2.le hb]
  have key : ∀ x y : Fin n → ℝ, StrictMono x → StrictMono y → D x < 0 → ¬ 0 < D y := by
    intro x y hx hy h1 h2
    obtain ⟨z, hz, hz0⟩ := hC.intermediate_value hx hy hD.continuousOn ⟨h1.le, h2.le⟩
    exact h0 z hz hz0
  rcases (h0 x hx).lt_or_gt with h1 | h1 <;> rcases (h0 y hy).lt_or_gt with h2 | h2
  · exact mul_pos_of_neg_of_neg h1 h2
  · exact absurd h2 (key x y hx hy h1)
  · exact absurd h1 (key y x hy hx h2)
  · exact mul_pos h1 h2

/-! ### The Eichler kernel -/

/-- `(y + y')^{-k} = Γ(k)⁻¹ ∫₀^∞ r^{k-1} e^{-yr} e^{-y'r} dr`. -/
lemma laplace {k : ℝ} (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    ∫ r in Ioi (0 : ℝ), r ^ (k - 1) * Real.exp (-(z * r)) = Real.Gamma k * z ^ (-k) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hk hz, one_div, Real.inv_rpow hz.le,
    Real.rpow_neg hz.le, mul_comm]

lemma laplace_integrable {k : ℝ} (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun r : ℝ => r ^ (k - 1) * Real.exp (-(z * r))) (Ioi 0) := by
  by_contra h
  have h1 := laplace hk hz
  rw [integral_undef h] at h1
  have := mul_pos (Real.Gamma_pos_of_pos hk) (Real.rpow_pos_of_pos hz (-k))
  linarith

/-- **The Eichler kernel `(y + y')^{-k}` is strictly totally positive on `(0, ∞)`**, for every
`k > 0`. -/
theorem stp_eichler {k : ℝ} (hk : 0 < k) : STP (Ioi 0) fun y y' => (y + y') ^ (-k) := by
  intro n x y hx hy hx1 hy1
  have hpos : ∀ i j, 0 < x i + y j := fun i j => add_pos (hx i) (hy j)
  have e : ∀ i j, ∀ r : ℝ, Real.exp (-(x i * r)) * (r ^ (k - 1) * Real.exp (-(y j * r))) =
      r ^ (k - 1) * Real.exp (-((x i + y j) * r)) := by
    intro i j r
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  obtain ⟨p, δ, hδ, hp, hp2⟩ := exists_consecutive (zero_lt_one' ℝ) n
  have h1 := det_integral_pos (ν := volume.restrict (Ioi (0 : ℝ))) (U := Ioi 0)
    (ae_restrict_mem measurableSet_Ioi) (fun i r => Real.exp (-(x i * r)))
    (fun j r => r ^ (k - 1) * Real.exp (-(y j * r)))
    (fun i j => by simp_rw [e]; exact laplace_integrable hk (hpos i j)) ?_
    (fun l => Ioo (p l) (p l + δ)) (fun l r hr => lt_of_le_of_lt (hp l).1 hr.1) (fun l => ?_) hp2
  · simp_rw [e, laplace hk (hpos _ _)] at h1
    have h2 := Matrix.det_smul (kmat (fun y y' : ℝ => (y + y') ^ (-k)) x y) (Real.Gamma k)
    have h3 : (Matrix.of fun i j => Real.Gamma k * (x i + y j) ^ (-k)) =
        Real.Gamma k • kmat (fun y y' : ℝ => (y + y') ^ (-k)) x y := by
      ext i j; simp [kmat]
    rw [h3, h2] at h1
    exact (mul_pos_iff_of_pos_left (pow_pos (Real.Gamma_pos_of_pos hk) _)).1 h1
  · intro s hs hs1
    have h2 : (Matrix.of fun j l => s l ^ (k - 1) * Real.exp (-(y j * s l))).det =
        (∏ l, s l ^ (k - 1)) * (Matrix.of fun j l => Real.exp (-(y j * s l))).det :=
      Matrix.det_mul_row _ (Matrix.of fun j l => Real.exp (-(y j * s l)))
    rw [h2, mul_left_comm]
    exact mul_pos (prod_pos fun l _ => Real.rpow_pos_of_pos (hs l) _) (exp_det_mul_pos hs1 hx1 hy1)
  · have h2 : Ioo (p l) (p l + δ) ⊆ Ioi 0 := fun r hr => lt_of_le_of_lt (hp l).1 hr.1
    rw [Measure.restrict_apply' measurableSet_Ioi, inter_eq_self_of_subset_left h2,
      Real.volume_Ioo]
    simpa using hδ

end EichlerKernel
