/-
"Beyond the Communication Map", Section 5: Definition 5.1, Proposition 5.1, Remark 5.1, and the part
of Corollary 4.3 on the Gibbs coordinates and the metric.

The metric (3) is written with the spectral idempotents `E_a` of the base point `ξ`, so that it
makes sense for repeated eigenvalues: with `w_a = e^a / tr e^ξ` for an eigenvalue `a` of `ξ`,

  spectral energy  `∑_a w_a tr(E_a h E_a h) - (∑_a w_a tr(E_a h))²`,
  frame energy     `∑_{a ≠ b} L(w_a, w_b) tr(E_a h E_b h)`,

with `L` the logarithmic mean. `hessian_frame` shows that the sum is the expression (3) of the paper
in every eigenbasis of `ξ`, and `energies_simple` that the two parts agree one by one when the
spectrum is simple.
-/
import CommunicationTransport.PairOperator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {ξ h x x' U : Matrix n n ℝ}

/-! ### The metric (3) -/

/-- The logarithmic mean, with `L(a, a) = a`. -/
noncomputable def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

lemma logMean_self (a : ℝ) : logMean a a = a := by simp [logMean]

lemma logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b := by
  rw [logMean]
  split_ifs with hab
  · exact ha
  · rcases lt_or_gt_of_ne hab with h | h
    · exact div_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (Real.log_lt_log ha h))
    · exact div_pos (sub_pos.2 h) (sub_pos.2 (Real.log_lt_log hb h))

/-- The softmax weight `w_a = e^a / tr e^ξ` of the value `a`. -/
noncomputable def weight (ξ : Matrix n n ℝ) (a : ℝ) : ℝ := Real.exp a / trace (cfc Real.exp ξ)

/-- The softmax covariance term of (3). -/
noncomputable def spectralEnergy (ξ h : Matrix n n ℝ) : ℝ :=
  ∑ a ∈ spec ξ, weight ξ a * trace (specProj ξ a * h * specProj ξ a * h) -
    (∑ a ∈ spec ξ, weight ξ a * trace (specProj ξ a * h)) ^ 2

/-- The logarithmic-mean term of (3), summed over the ordered pairs of different eigenvalues. -/
noncomputable def frameEnergy (ξ h : Matrix n n ℝ) : ℝ :=
  ∑ a ∈ spec ξ, ∑ b ∈ (spec ξ).erase a,
    logMean (weight ξ a) (weight ξ b) * trace (specProj ξ a * h * specProj ξ b * h)

/-- The Hessian metric `g_ξ(h, h)`. -/
noncomputable def hessian (ξ h : Matrix n n ℝ) : ℝ := spectralEnergy ξ h + frameEnergy ξ h

lemma trace_frame (hU : Uᵀ * U = 1) (d : n → ℝ) : trace (U * diagonal d * Uᵀ) = ∑ i, d i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

/-- In a frame the weights are the softmax of the eigenvalues. -/
lemma weight_frame (hU : Uᵀ * U = 1) (l : n → ℝ) (a : ℝ) :
    weight (U * diagonal l * Uᵀ) a = Real.exp a / ∑ k, Real.exp (l k) := by
  rw [weight, cfc_frame hU, trace_frame hU]

lemma weight_pos [Nonempty n] (hξ : ξᵀ = ξ) (a : ℝ) : 0 < weight ξ a := by
  obtain ⟨U, l, hU, rfl⟩ := exists_frame hξ
  rw [weight_frame hU]
  exact div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

/-- The energy of a zero displacement is zero. -/
lemma energy_zero (ξ : Matrix n n ℝ) : spectralEnergy ξ 0 = 0 ∧ frameEnergy ξ 0 = 0 := by
  simp [spectralEnergy, frameEnergy]

lemma trace_blocks_frame (c d : n → ℝ) (h : Matrix n n ℝ) :
    trace (U * diagonal c * Uᵀ * h * (U * diagonal d * Uᵀ) * h) =
      ∑ i, ∑ j, c i * d j * ((Uᵀ * h * U) i j * (Uᵀ * h * U) j i) := by
  have h1 : trace (U * diagonal c * Uᵀ * h * (U * diagonal d * Uᵀ) * h) =
      trace (diagonal c * (Uᵀ * h * U) * (diagonal d * (Uᵀ * h * U))) := by
    calc _ = trace (U * (diagonal c * (Uᵀ * h * U) * diagonal d * (Uᵀ * h))) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1, trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, diagonal_mul]; ring

lemma trace_proj_frame (c : n → ℝ) (h : Matrix n n ℝ) :
    trace (U * diagonal c * Uᵀ * h) = ∑ i, c i * (Uᵀ * h * U) i i := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_assoc, diagonal_mul]

/-- The energies in an eigenbasis `U` of `ξ = U diag(l) Uᵀ`, with `H = Uᵀ h U`: the pairs `(i, j)`
with equal eigenvalues belong to the spectral energy, the others to the frame energy. -/
theorem energies_frame (hU : Uᵀ * U = 1) (l : n → ℝ) (h : Matrix n n ℝ) :
    let w : n → ℝ := fun i => Real.exp (l i) / ∑ k, Real.exp (l k)
    let H := Uᵀ * h * U
    spectralEnergy (U * diagonal l * Uᵀ) h =
        ∑ i, ∑ j, (if l i = l j then w i * (H i j * H j i) else 0) - (∑ i, w i * H i i) ^ 2 ∧
    frameEnergy (U * diagonal l * Uᵀ) h =
      ∑ i, ∑ j, if l i = l j then 0 else logMean (w i) (w j) * (H i j * H j i) := by
  intro w H
  have key : ∀ f : ℝ → ℝ → ℝ,
      ∑ a ∈ univ.image l, ∑ b ∈ univ.image l, f a b *
        trace (specProj (U * diagonal l * Uᵀ) a * h * specProj (U * diagonal l * Uᵀ) b * h) =
      ∑ i, ∑ j, f (l i) (l j) * (H i j * H j i) := by
    intro f
    simp_rw [specProj_frame hU, trace_blocks_frame]
    have e1 : ∀ a b, f a b * ∑ i, ∑ j, (if l i = a then (1 : ℝ) else 0) *
        (if l j = b then 1 else 0) * ((Uᵀ * h * U) i j * (Uᵀ * h * U) j i) =
        ∑ i, ∑ j, if l i = a then (if l j = b then f (l i) (l j) * (H i j * H j i) else 0)
          else 0 := by
      intro a b
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : l i = a <;> by_cases h2 : l j = b <;> simp [h1, h2, H]
    simp_rw [e1]
    have e2 : ∀ a, ∑ b ∈ univ.image l, ∑ i, ∑ j,
        (if l i = a then (if l j = b then f (l i) (l j) * (H i j * H j i) else 0) else 0) =
        ∑ i, ∑ j, if l i = a then f (l i) (l j) * (H i j * H j i) else 0 := by
      intro a
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : l i = a
      · simp [h1]
      · simp [h1]
    simp_rw [e2]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp
  have hsplit : ∀ f : ℝ → ℝ → ℝ, ∑ a ∈ univ.image l, f a a *
      trace (specProj (U * diagonal l * Uᵀ) a * h * specProj (U * diagonal l * Uᵀ) a * h) =
      ∑ i, ∑ j, if l i = l j then f (l i) (l i) * (H i j * H j i) else 0 := by
    intro f
    have h1 := key fun a b => if a = b then f a a else 0
    simp only [ite_mul, zero_mul, sum_ite_eq] at h1
    rw [← h1]
    exact sum_congr rfl fun a ha => by simp [ha]
  constructor
  · rw [spectralEnergy, spec_frame hU]
    congr 1
    · simp_rw [weight_frame hU]
      exact hsplit fun a _ => Real.exp a / ∑ k, Real.exp (l k)
    · congr 1
      simp_rw [weight_frame hU, specProj_frame hU, trace_proj_frame, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp [w, H]
  · rw [frameEnergy, spec_frame hU]
    have h1 := key fun a b => if a = b then 0 else
      logMean (Real.exp a / ∑ k, Real.exp (l k)) (Real.exp b / ∑ k, Real.exp (l k))
    simp only [ite_mul, zero_mul] at h1
    rw [← h1]
    refine sum_congr rfl fun a ha => ?_
    simp_rw [weight_frame hU]
    rw [← add_sum_erase _ _ ha, ite_eq_left rfl, zero_add]
    exact sum_congr rfl fun b hb => by rw [ite_eq_right (ne_of_mem_erase hb).symm]

/-- The Peirce component `h_ij` in the frame `U`: the symmetric matrix with the entries `H_ij` at
`(i, j)` and `(j, i)`, `H = Uᵀ h U`, turned back by `U`. -/
noncomputable def peirceEdge (U h : Matrix n n ℝ) (i j : n) : Matrix n n ℝ :=
  U * ((Uᵀ * h * U) i j • (single i j 1 + single j i 1)) * Uᵀ

/-- `‖h_ij‖² = 2 H_ij²` in the trace form, for `i ≠ j`. -/
lemma trace_peirceEdge (hU : Uᵀ * U = 1) {i j : n} (hij : i ≠ j) :
    trace (peirceEdge U h i j * peirceEdge U h i j) = 2 * (Uᵀ * h * U) i j ^ 2 := by
  have h1 : (single i j (1 : ℝ) + single j i 1) * (single i j 1 + single j i 1) =
      single i i 1 + single j j 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp [single_mul_single_of_ne, hij, hij.symm]
  rw [peirceEdge]
  set c := (Uᵀ * h * U) i j
  calc _ = trace (U * ((c • (single i j (1 : ℝ) + single j i 1)) * (Uᵀ * U) *
        (c • (single i j (1 : ℝ) + single j i 1))) * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = trace ((c * c) • (single i i (1 : ℝ) + single j j 1)) := by
        rw [hU, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1]
    _ = _ := by rw [trace_smul, trace_add]; simp; ring

lemma logMean_comm (a b : ℝ) : logMean a b = logMean b a := by
  rw [logMean, logMean]
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub b a, ← neg_sub (Real.log b),
      neg_div_neg_eq]

omit [DecidableEq n] in
/-- A sum over all ordered pairs of a symmetric array: the diagonal and twice the pairs `i < j`. -/
lemma sum_symm_pairs [LinearOrder n] {F : n → n → ℝ} (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = ∑ i, F i i + ∑ i, ∑ j ∈ univ.filter (i < ·), 2 * F i j := by
  have h1 : ∀ i, ∑ j, F i j =
      F i i + ∑ j, (if i < j then F i j else 0) + ∑ j, if j < i then F i j else 0 := by
    intro i
    have h2 : F i i = ∑ j, if j = i then F i j else 0 := by simp
    rw [h2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', h.not_gt]
    · simp [h]
    · simp [h, h.ne, h.not_gt]
  simp_rw [h1, sum_add_distrib]
  have h3 : ∑ i, ∑ j, (if j < i then F i j else 0) = ∑ i, ∑ j, if i < j then F i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hF]
  rw [h3, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- Equation (3) in an arbitrary eigenbasis of `ξ`, also for repeated eigenvalues:
`g_ξ(h, h) = ∑ w_i h_i² - (∑ w_i h_i)² + ∑_{i<j} L(w_i, w_j) ‖h_ij‖²`. -/
theorem hessian_frame [LinearOrder n] (hU : Uᵀ * U = 1) (l : n → ℝ) (hh : hᵀ = h) :
    let w : n → ℝ := fun i => Real.exp (l i) / ∑ k, Real.exp (l k)
    let H := Uᵀ * h * U
    hessian (U * diagonal l * Uᵀ) h = (∑ i, w i * H i i ^ 2 - (∑ i, w i * H i i) ^ 2) +
      ∑ i, ∑ j ∈ univ.filter (i < ·), logMean (w i) (w j) *
        trace (peirceEdge U h i j * peirceEdge U h i j) := by
  intro w H
  have hH : ∀ i j, H i j = H j i := by
    have : Hᵀ = H := by simp [H, hh, Matrix.mul_assoc]
    exact fun i j => congrFun (congrFun this j) i
  rw [hessian, (energies_frame hU l h).1, (energies_frame hU l h).2, sub_add_eq_add_sub,
    ← sum_add_distrib]
  have h1 : ∀ i, ((∑ j, if l i = l j then w i * (H i j * H j i) else 0) +
      ∑ j, if l i = l j then 0 else logMean (w i) (w j) * (H i j * H j i)) =
        ∑ j, logMean (w i) (w j) * (H i j * H j i) := by
    intro i
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : l i = l j
    · have : w i = w j := by simp only [w, hij]
      simp only [hij, ite_true, add_zero, this, logMean_self]
    · simp [hij]
  rw [sum_congr rfl fun i _ => h1 i,
    sum_symm_pairs fun i j => by rw [logMean_comm, mul_comm (H i j)], add_sub_right_comm]
  congr 1
  · simp only [logMean_self, sq]
    rfl
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [trace_peirceEdge hU (mem_filter.1 hj).2.ne, hH j i]; ring

/-- For a simple spectrum the two energies are the two braces of (3). -/
theorem energies_simple [LinearOrder n] (hU : Uᵀ * U = 1) {l : n → ℝ} (hl : Function.Injective l)
    (hh : hᵀ = h) :
    let w : n → ℝ := fun i => Real.exp (l i) / ∑ k, Real.exp (l k)
    let H := Uᵀ * h * U
    spectralEnergy (U * diagonal l * Uᵀ) h = ∑ i, w i * H i i ^ 2 - (∑ i, w i * H i i) ^ 2 ∧
    frameEnergy (U * diagonal l * Uᵀ) h = ∑ i, ∑ j ∈ univ.filter (i < ·),
      logMean (w i) (w j) * trace (peirceEdge U h i j * peirceEdge U h i j) := by
  intro w H
  have h1 : spectralEnergy (U * diagonal l * Uᵀ) h =
      ∑ i, w i * H i i ^ 2 - (∑ i, w i * H i i) ^ 2 := by
    rw [(energies_frame hU l h).1]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [hl.eq_iff, sum_ite_eq, mem_univ, ite_true, sq]
    rfl
  refine ⟨h1, ?_⟩
  have h2 := hessian_frame hU l hh
  rw [hessian, h1] at h2
  exact add_left_cancel h2

/-! ### The Gibbs coordinates of a state -/

/-- Definition 5.1: `log(x + ρe)` centered to trace zero. -/
noncomputable def gibbsCoord (ρ : ℝ) (x : Matrix n n ℝ) : Matrix n n ℝ :=
  cfc Real.log (x + ρ • (1 : Matrix n n ℝ)) -
    (trace (cfc Real.log (x + ρ • (1 : Matrix n n ℝ))) / Fintype.card n) • 1

/-- Definition 5.1: the displacement `h = ξ' - ξ`. -/
noncomputable def displacement (ρ : ℝ) (x x' : Matrix n n ℝ) : Matrix n n ℝ :=
  gibbsCoord ρ x' - gibbsCoord ρ x

/-- Definition 5.1: the baseline Hessian-metric energy `g_ξ(h, h)`. Its two parts are
`spectralEnergy` and `frameEnergy` at the same arguments. -/
noncomputable def baselineEnergy (ρ : ℝ) (x x' : Matrix n n ℝ) : ℝ :=
  hessian (gibbsCoord ρ x) (displacement ρ x x')

lemma one_frame (hU : Uᵀ * U = 1) : (1 : Matrix n n ℝ) = U * diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
  rw [diagonal_one, Matrix.mul_one, mul_eq_one_comm.1 hU]

lemma add_frame (c d : n → ℝ) : U * diagonal c * Uᵀ + U * diagonal d * Uᵀ =
    U * diagonal (fun i => c i + d i) * Uᵀ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma sub_frame (c d : n → ℝ) : U * diagonal c * Uᵀ - U * diagonal d * Uᵀ =
    U * diagonal (fun i => c i - d i) * Uᵀ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

lemma ridge_frame (hU : Uᵀ * U = 1) (d : n → ℝ) (ρ : ℝ) :
    U * diagonal d * Uᵀ + ρ • (1 : Matrix n n ℝ) = U * diagonal (fun i => d i + ρ) * Uᵀ := by
  rw [one_frame hU, smul_frame, add_frame]; simp

/-- The Gibbs coordinates in a frame: the centered logarithms of the ridged eigenvalues. -/
lemma gibbsCoord_frame (hU : Uᵀ * U = 1) (d : n → ℝ) (ρ : ℝ) :
    gibbsCoord ρ (U * diagonal d * Uᵀ) = U * diagonal (fun i =>
      Real.log (d i + ρ) - (∑ k, Real.log (d k + ρ)) / Fintype.card n) * Uᵀ := by
  rw [gibbsCoord, ridge_frame hU, cfc_frame hU, trace_frame hU]
  have h1 : ∀ c : ℝ, c • (1 : Matrix n n ℝ) = U * diagonal (fun _ => c) * Uᵀ := by
    intro c
    rw [one_frame hU, smul_frame]; simp
  rw [h1, sub_frame]

lemma gibbsCoord_transpose (hx : xᵀ = x) (ρ : ℝ) : (gibbsCoord ρ x)ᵀ = gibbsCoord ρ x := by
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hx
  rw [gibbsCoord_frame hU, frame_transpose]

/-- `ξ` is centered to trace zero. -/
lemma trace_gibbsCoord [Nonempty n] (ρ : ℝ) (x : Matrix n n ℝ) : trace (gibbsCoord ρ x) = 0 := by
  rw [gibbsCoord, trace_sub, trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀, sub_self]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The softmax weights of `ξ` are the ridged eigenvalues, normalized to sum one: `ξ` is the
coordinate of the state `(x + ρe)/tr(x + ρe)` in the Gibbs chart. -/
theorem weight_gibbsCoord (hU : Uᵀ * U = 1) {d : n → ℝ} {ρ : ℝ} (hd : ∀ i, 0 < d i + ρ) (i : n) :
    weight (gibbsCoord ρ (U * diagonal d * Uᵀ))
      (Real.log (d i + ρ) - (∑ k, Real.log (d k + ρ)) / Fintype.card n) =
        (d i + ρ) / ∑ k, (d k + ρ) := by
  rw [gibbsCoord_frame hU, weight_frame hU]
  simp only [Real.exp_sub, Real.exp_log (hd _), ← sum_div]
  rw [div_div_div_cancel_right₀ (Real.exp_pos _).ne']

/-- `ξ` and `ξ'` commute exactly when the ridged states do. -/
lemma commute_gibbsCoord_iff (hx : x.PosSemidef) (hx' : x'.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    Commute (gibbsCoord ρ x) (gibbsCoord ρ x') ↔
      Commute (x + ρ • (1 : Matrix n n ℝ)) (x' + ρ • (1 : Matrix n n ℝ)) := by
  -- the ridged state is a function of `ξ`
  have key : ∀ {y : Matrix n n ℝ}, y.PosSemidef → ∃ f : ℝ → ℝ,
      y + ρ • (1 : Matrix n n ℝ) = cfc f (gibbsCoord ρ y) := by
    intro y hy
    obtain ⟨U, d, hU, rfl⟩ := exists_frame (transpose_of_posSemidef hy)
    have hd : ∀ i, 0 < d i + ρ := by
      have h1 := posDef_conj (posDef_ridge hy hρ) ((isUnit_transpose U).2
        (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 hU)))
      have h2 : Uᵀ * (U * diagonal d * Uᵀ + ρ • (1 : Matrix n n ℝ)) * Uᵀᵀ =
          diagonal fun i => d i + ρ := by
        rw [ridge_frame hU, transpose_transpose]
        calc _ = (Uᵀ * U) * diagonal (fun i => d i + ρ) * (Uᵀ * U) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      rw [h2] at h1
      exact posDef_diagonal_iff.1 h1
    refine ⟨fun t => Real.exp (t + (∑ k, Real.log (d k + ρ)) / Fintype.card n), ?_⟩
    rw [ridge_frame hU, gibbsCoord_frame hU, cfc_frame hU]
    simp [Real.exp_log (hd _)]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := key hx
    obtain ⟨g, hg⟩ := key hx'
    rw [hf, hg]
    exact ((h.cfc_real f).symm.cfc_real g).symm
  · intro h
    have h1 := ((h.cfc_real Real.log).symm.cfc_real Real.log).symm
    rw [gibbsCoord, gibbsCoord]
    refine Commute.sub_left (Commute.sub_right h1 ?_) ?_
    · exact (Commute.one_right _).smul_right _
    · exact (Commute.one_left _).smul_left _

omit [DecidableEq n] in
/-- Adding a multiple of the unit does not change which states commute. -/
lemma commute_ridge_iff [DecidableEq n] {ρ : ℝ} :
    Commute (x + ρ • (1 : Matrix n n ℝ)) (x' + ρ • (1 : Matrix n n ℝ)) ↔ Commute x x' := by
  have h1 : ∀ y : Matrix n n ℝ, Commute y (ρ • (1 : Matrix n n ℝ)) :=
    fun y => (Commute.one_right y).smul_right ρ
  constructor
  · intro h
    have h2 := (h.sub_left ((h1 (x' + ρ • 1)).symm)).sub_right
      ((h1 (x + ρ • 1 - ρ • 1)))
    simpa using h2
  · intro h
    exact (h.add_left (h1 x').symm).add_right (h1 _)

/-! ### Proposition 5.1(i) -/

section Vertical

open scoped Matrix.Norms.Elementwise

variable {m : Type*} [Fintype m]

omit [Fintype n] [DecidableEq n] in
/-- The differential of `π(M) = M Mᵀ` at `M` in the direction `B` is `B Mᵀ + M Bᵀ`. -/
theorem hasDerivAt_writerGram [Finite n] (M B : Matrix n m ℝ) :
    HasDerivAt (fun t : ℝ => writerGram (M + t • B)) (B * Mᵀ + M * Bᵀ) 0 := by
  have := Fintype.ofFinite n
  have h1 : (fun t : ℝ => writerGram (M + t • B)) =
      fun t : ℝ => M * Mᵀ + t • (B * Mᵀ + M * Bᵀ) + (t * t) • (B * Bᵀ) := by
    ext1 t
    rw [writerGram, transpose_add, transpose_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]
    abel
  have h2 := (((hasDerivAt_id (0 : ℝ)).smul_const (B * Mᵀ + M * Bᵀ)).const_add (M * Mᵀ)).add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const (B * Bᵀ))
  have h3 : (1 : ℝ) • (B * Mᵀ + M * Bᵀ) + (1 * id (0 : ℝ) + id (0 : ℝ) * 1) • (B * Bᵀ) =
      B * Mᵀ + M * Bᵀ := by simp
  rw [h3] at h2
  rw [h1]
  exact h2

omit [Fintype n] [DecidableEq n] in
/-- Proposition 5.1(i): for skew `A` the direction `M A` is vertical,
`dπ_M(M A) = M (A + Aᵀ) Mᵀ = 0`. -/
theorem vertical [Finite n] (M : Matrix n m ℝ) {A : Matrix m m ℝ} (hA : Aᵀ = -A) :
    M * A * Mᵀ + M * (M * A)ᵀ = M * (A + Aᵀ) * Mᵀ ∧
    HasDerivAt (fun t : ℝ => writerGram (M + t • (M * A))) 0 0 := by
  have h1 : M * A * Mᵀ + M * (M * A)ᵀ = M * (A + Aᵀ) * Mᵀ := by
    rw [transpose_mul, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  refine ⟨h1, ?_⟩
  have h2 := hasDerivAt_writerGram M (M * A)
  rwa [h1, hA, add_neg_cancel, Matrix.mul_zero, Matrix.zero_mul] at h2

end Vertical

/-- An unchanged state has displacement zero and both energies zero. -/
theorem energy_self (ρ : ℝ) (x : Matrix n n ℝ) : displacement ρ x x = 0 ∧
    spectralEnergy (gibbsCoord ρ x) (displacement ρ x x) = 0 ∧
    frameEnergy (gibbsCoord ρ x) (displacement ρ x x) = 0 := by
  have h1 : displacement ρ x x = 0 := sub_self _
  rw [h1]; exact ⟨rfl, energy_zero _⟩

/-- Corollary 4.3, the Gibbs coordinates and the metric, and the finite form of Proposition 5.1(i):
under `M_w ↦ M_w R` and `M_r ↦ R' M_r` with orthogonal `R`, `R'` the Gibbs coordinates of the two
Gram states are unchanged, and with them the Hessian at these states. For the writer the
displacement and both energies are zero. -/
theorem energy_gram_invariance (ρ : ℝ) {R R' : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ)
    (hR' : R' ∈ orthogonalGroup n ℝ) (Mr M : Matrix n n ℝ) :
    gibbsCoord ρ (state (writerGram (M * R))) = gibbsCoord ρ (state (writerGram M)) ∧
    gibbsCoord ρ (state (readerGram (R' * Mr))) = gibbsCoord ρ (state (readerGram Mr)) ∧
    hessian (gibbsCoord ρ (state (writerGram (M * R)))) =
      hessian (gibbsCoord ρ (state (writerGram M))) ∧
    hessian (gibbsCoord ρ (state (readerGram (R' * Mr)))) =
      hessian (gibbsCoord ρ (state (readerGram Mr))) ∧
    displacement ρ (state (writerGram M)) (state (writerGram (M * R))) = 0 ∧
    spectralEnergy (gibbsCoord ρ (state (writerGram M)))
      (displacement ρ (state (writerGram M)) (state (writerGram (M * R)))) = 0 ∧
    frameEnergy (gibbsCoord ρ (state (writerGram M)))
      (displacement ρ (state (writerGram M)) (state (writerGram (M * R)))) = 0 := by
  obtain ⟨h1, h2, -⟩ := gram_invariance hR hR' Mr M
  rw [h1, h2]
  exact ⟨rfl, rfl, rfl, rfl, energy_self _ _⟩

/-- Proposition 5.1(i), the sign flip: `x' = x`, so `h = 0` and both energies are zero. -/
theorem energy_sign_flip (ρ : ℝ) (M : Matrix n n ℝ) : writerGram (-M) = writerGram M ∧
    displacement ρ (writerGram M) (writerGram (-M)) = 0 ∧
    spectralEnergy (gibbsCoord ρ (writerGram M))
      (displacement ρ (writerGram M) (writerGram (-M))) = 0 ∧
    frameEnergy (gibbsCoord ρ (writerGram M))
      (displacement ρ (writerGram M) (writerGram (-M))) = 0 := by
  have h1 : writerGram (-M) = writerGram M := by simp [writerGram]
  rw [h1]
  exact ⟨rfl, energy_self _ _⟩

/-! ### Proposition 5.1(ii) -/

/-- Two states with a common frame: the frame energy is zero, and the spectral energy is the softmax
covariance of the change `δ` of the log-spectrum. -/
theorem energy_common_frame [Nonempty n] (hU : Uᵀ * U = 1) {c d : n → ℝ} {ρ : ℝ}
    (hc : ∀ i, 0 < c i + ρ) :
    let w : n → ℝ := fun i => (c i + ρ) / ∑ k, (c k + ρ)
    let δ : n → ℝ := fun i => Real.log (d i + ρ) - Real.log (c i + ρ)
    frameEnergy (gibbsCoord ρ (U * diagonal c * Uᵀ))
      (displacement ρ (U * diagonal c * Uᵀ) (U * diagonal d * Uᵀ)) = 0 ∧
    spectralEnergy (gibbsCoord ρ (U * diagonal c * Uᵀ))
      (displacement ρ (U * diagonal c * Uᵀ) (U * diagonal d * Uᵀ)) =
        ∑ i, w i * δ i ^ 2 - (∑ i, w i * δ i) ^ 2 := by
  intro w δ
  set mc := (∑ k, Real.log (c k + ρ)) / Fintype.card n
  set md := (∑ k, Real.log (d k + ρ)) / Fintype.card n
  have hξ := gibbsCoord_frame hU c ρ
  have hh : displacement ρ (U * diagonal c * Uᵀ) (U * diagonal d * Uᵀ) =
      U * diagonal (fun i => δ i - (md - mc)) * Uᵀ := by
    rw [displacement, gibbsCoord_frame hU, gibbsCoord_frame hU, sub_frame]
    congr 3 with i
    simp only [δ]; ring
  have hH : Uᵀ * (U * diagonal (fun i => δ i - (md - mc)) * Uᵀ) * U =
      diagonal fun i => δ i - (md - mc) := by
    calc _ = (Uᵀ * U) * diagonal (fun i => δ i - (md - mc)) * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hw : ∀ i, Real.exp (Real.log (c i + ρ) - mc) / ∑ k, Real.exp (Real.log (c k + ρ) - mc) =
      w i := by
    intro i
    simp only [Real.exp_sub, Real.exp_log (hc _), ← sum_div]
    rw [div_div_div_cancel_right₀ (Real.exp_pos _).ne']
  have hsum : ∑ i, w i = 1 := by
    rw [← sum_div]
    exact div_self (sum_pos (fun i _ => hc i) univ_nonempty).ne'
  have h0 : ∀ i j, i ≠ j → (diagonal (fun i => δ i - (md - mc)) : Matrix n n ℝ) i j = 0 :=
    fun i j hij => diagonal_apply_ne _ hij
  rw [hξ, hh, (energies_frame hU _ _).1, (energies_frame hU _ _).2, hH]
  constructor
  · refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [h0 i j hij]
  · have e1 : ∀ i, (∑ j, if Real.log (c i + ρ) - mc = Real.log (c j + ρ) - mc then
        (Real.exp (Real.log (c i + ρ) - mc) / ∑ k, Real.exp (Real.log (c k + ρ) - mc)) *
          ((diagonal (fun i => δ i - (md - mc)) : Matrix n n ℝ) i j *
            (diagonal (fun i => δ i - (md - mc)) : Matrix n n ℝ) j i) else 0) =
        w i * (δ i - (md - mc)) ^ 2 := by
      intro i
      rw [sum_eq_single i]
      · rw [ite_eq_left rfl, hw, diagonal_apply_eq, sq]
      · intro j _ hij
        rw [h0 i j hij.symm, zero_mul, mul_zero, ite_self]
      · simp
    have e4 : ∀ i, (Real.exp (Real.log (c i + ρ) - mc) / ∑ k, Real.exp (Real.log (c k + ρ) - mc)) *
        (diagonal (fun i => δ i - (md - mc)) : Matrix n n ℝ) i i = w i * (δ i - (md - mc)) :=
      fun i => by rw [hw, diagonal_apply_eq]
    refine (congrArg₂ (fun a b => a - b ^ 2) (sum_congr rfl fun i _ => e1 i)
      (sum_congr rfl fun i _ => e4 i)).trans ?_
    set t := md - mc
    have e2 : ∑ i, w i * (δ i - t) ^ 2 =
        ∑ i, w i * δ i ^ 2 - 2 * t * ∑ i, w i * δ i + t ^ 2 * ∑ i, w i := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, w i * (δ i - t) = ∑ i, w i * δ i - t * ∑ i, w i := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e2, e3, hsum]; ring

/-- Proposition 5.1(ii): an intervention `M = U Σ Vᵀ ↦ M' = U Σ' Vᵀ` that replaces the singular
values and keeps the singular vectors has frame energy zero, and its spectral energy is the softmax
covariance of the log-spectrum change `δ_i = log(σ'_i² + ρ) - log(σ_i² + ρ)`. -/
theorem horizontal_spectral [Nonempty n] {U V : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ σ' : n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let x := writerGram (U * diagonal σ * Vᵀ)
    let x' := writerGram (U * diagonal σ' * Vᵀ)
    let w : n → ℝ := fun i => (σ i ^ 2 + ρ) / ∑ k, (σ k ^ 2 + ρ)
    let δ : n → ℝ := fun i => Real.log (σ' i ^ 2 + ρ) - Real.log (σ i ^ 2 + ρ)
    frameEnergy (gibbsCoord ρ x) (displacement ρ x x') = 0 ∧
    spectralEnergy (gibbsCoord ρ x) (displacement ρ x x') =
      ∑ i, w i * δ i ^ 2 - (∑ i, w i * δ i) ^ 2 := by
  have h1 : ∀ τ : n → ℝ,
      writerGram (U * diagonal τ * Vᵀ) = U * diagonal (fun i => τ i ^ 2) * Uᵀ := by
    intro τ
    rw [writerGram, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    calc _ = U * diagonal τ * (Vᵀ * V) * diagonal τ * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hV, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
        simp only [sq]
  simp only [h1]
  exact energy_common_frame hU fun i => by positivity

/-! ### Proposition 5.1(iii) -/

/-- The frame energy is nonnegative, and it is positive exactly when `h` has a nonzero off-diagonal
block for the spectral idempotents of `ξ`. -/
theorem frameEnergy_pos_iff (hξ : ξᵀ = ξ) (hh : hᵀ = h) : 0 ≤ frameEnergy ξ h ∧
    (0 < frameEnergy ξ h ↔ ∃ a ∈ spec ξ, ∃ b ∈ spec ξ, a ≠ b ∧
      specProj ξ a * h * specProj ξ b ≠ 0) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h1 : spec ξ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro a ha
      exact (specProj_eq_zero_iff hξ a).1 (Subsingleton.elim _ _) ha
    simp [frameEnergy, h1]
  have hterm : ∀ a b, trace (specProj ξ a * h * specProj ξ b * h) =
      trace (specProj ξ a * h * specProj ξ b * (specProj ξ a * h * specProj ξ b)ᵀ) := by
    intro a b
    rw [transpose_mul, transpose_mul, specProj_transpose hξ, specProj_transpose hξ, hh]
    calc _ = trace (specProj ξ a * specProj ξ a * h * (specProj ξ b * specProj ξ b) * h) := by
          rw [specProj_mul_self hξ, specProj_mul_self hξ]
      _ = trace (specProj ξ a * (specProj ξ a * h * (specProj ξ b * specProj ξ b) * h)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hnn : ∀ a b, 0 ≤ logMean (weight ξ a) (weight ξ b) *
      trace (specProj ξ a * h * specProj ξ b * h) := by
    intro a b
    refine mul_nonneg (logMean_pos (weight_pos hξ a) (weight_pos hξ b)).le ?_
    rw [hterm, trace_mul_transpose_self]; positivity
  refine ⟨sum_nonneg fun a _ => sum_nonneg fun b _ => hnn a b, ?_⟩
  rw [frameEnergy, sum_pos_iff_of_nonneg fun a _ => sum_nonneg fun b _ => hnn a b]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [sum_pos_iff_of_nonneg fun b _ => hnn a b]
  refine exists_congr fun b => ?_
  rw [mem_erase, and_assoc, and_left_comm, and_congr_right_iff]
  intro _
  rw [ne_comm, and_congr_right_iff]
  intro _
  rw [mul_pos_iff_of_pos_left (logMean_pos (weight_pos hξ a) (weight_pos hξ b)), hterm,
    lt_iff_le_and_ne, and_iff_right (by rw [trace_mul_transpose_self]; positivity), ne_comm, Ne,
    trace_mul_transpose_self_eq_zero]

/-- Proposition 5.1(iii): for states `x`, `x'` in the closed cone and `ρ > 0` the frame energy is
positive exactly when the displacement has a nonzero off-diagonal block, equivalently when the
ridged states `x + ρe` and `x' + ρe` fail to commute. -/
theorem horizontal_frame (hx : x.PosSemidef) (hx' : x'.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    (0 < frameEnergy (gibbsCoord ρ x) (displacement ρ x x') ↔
      ∃ a ∈ spec (gibbsCoord ρ x), ∃ b ∈ spec (gibbsCoord ρ x), a ≠ b ∧
        specProj (gibbsCoord ρ x) a * displacement ρ x x' * specProj (gibbsCoord ρ x) b ≠ 0) ∧
    (0 < frameEnergy (gibbsCoord ρ x) (displacement ρ x x') ↔
      ¬Commute (x + ρ • (1 : Matrix n n ℝ)) (x' + ρ • (1 : Matrix n n ℝ))) ∧
    (0 < frameEnergy (gibbsCoord ρ x) (displacement ρ x x') ↔ ¬Commute x x') := by
  have h1 := gibbsCoord_transpose (transpose_of_posSemidef hx) ρ
  have h2 := gibbsCoord_transpose (transpose_of_posSemidef hx') ρ
  have h3 : (displacement ρ x x')ᵀ = displacement ρ x x' := by
    rw [displacement, transpose_sub, h1, h2]
  have h4 := (frameEnergy_pos_iff h1 h3).2
  have h5 : 0 < frameEnergy (gibbsCoord ρ x) (displacement ρ x x') ↔
      ¬Commute (x + ρ • (1 : Matrix n n ℝ)) (x' + ρ • (1 : Matrix n n ℝ)) := by
    rw [h4, ← commute_gibbsCoord_iff hx hx' hρ]
    have h6 : Commute (gibbsCoord ρ x) (gibbsCoord ρ x') ↔
        Commute (gibbsCoord ρ x) (displacement ρ x x') := by
      rw [displacement]
      exact ⟨fun h => h.sub_right (Commute.refl _), fun h => by
        simpa using h.add_right (Commute.refl (gibbsCoord ρ x))⟩
    rw [h6, commute_iff_blocks h1]
    push Not
    rfl
  exact ⟨h4, h5, h5.trans (not_congr commute_ridge_iff)⟩

/-- Proposition 5.1(iii) for a Peirce compression `H ↦ E' H E'`: positive frame energy exactly when
`H` and `E' H E'` do not commute. -/
theorem compression_frameEnergy {H E' : Matrix n n ℝ} (hH : H.PosSemidef) (hE : E'ᵀ = E') {ρ : ℝ}
    (hρ : 0 < ρ) :
    0 < frameEnergy (gibbsCoord ρ H) (displacement ρ H (E' * H * E')) ↔
      ¬Commute H (E' * H * E') :=
  (horizontal_frame hH (posSemidef_conj_symm hH hE) hρ).2.2

/-! ### Remark 5.1 -/

/-- Remark 5.1: `H = diag(1, 0, 0)` and `E' = I - v vᵀ` for a unit vector `v` in the zero
eigenspace. `E'` commutes with `H` and the compression leaves `H` unchanged, so both energies are
zero, but `E'` is none of the coarse spectral projectors `0`, `E_1`, `E_0`, `E_1 + E_0 = I`. -/
theorem commutant_example {v : Fin 3 → ℝ} (hv0 : v 0 = 0) (hv : v ⬝ᵥ v = 1) (ρ : ℝ) :
    let H : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 0, 0]
    let E' : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec v v
    H *ᵥ v = 0 ∧ E' * E' = E' ∧ E'ᵀ = E' ∧ Commute E' H ∧ E' * H * E' = H ∧
    spectralEnergy (gibbsCoord ρ H) (displacement ρ H (E' * H * E')) = 0 ∧
    frameEnergy (gibbsCoord ρ H) (displacement ρ H (E' * H * E')) = 0 ∧
    E' ≠ 0 ∧ E' ≠ specProj H 1 ∧ E' ≠ specProj H 0 ∧ E' ≠ 1 := by
  intro H E'
  have hHv : H *ᵥ v = 0 := by
    ext i; fin_cases i <;> simp [H, mulVec_diagonal, hv0]
  have hHvv : H * vecMulVec v v = 0 := by rw [mul_vecMulVec, hHv, zero_vecMulVec]
  have hvt : (vecMulVec v v)ᵀ = vecMulVec v v := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  have hvvH : vecMulVec v v * H = 0 := by
    have := congrArg transpose hHvv
    rwa [transpose_mul, hvt, transpose_zero, show Hᵀ = H from diagonal_transpose _] at this
  have hvv : vecMulVec v v * vecMulVec v v = vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, hv, one_smul]
  have h1 : E' * H = H := by rw [Matrix.sub_mul, Matrix.one_mul, hvvH, sub_zero]
  have h2 : H * E' = H := by rw [Matrix.mul_sub, Matrix.mul_one, hHvv, sub_zero]
  have h3 : E' * H * E' = H := by rw [h1, h2]
  have h4 : E' * E' = E' := by
    simp only [E', Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hvv]; simp
  -- traces: `tr E' = 2`, `tr E_1 = 1`
  have ht : trace E' = 2 := by
    rw [trace_sub, trace_one, trace_vecMulVec, hv]; norm_num
  have hframe : H = 1 * diagonal ![1, 0, 0] * 1ᵀ := by simp [H]
  have hp : ∀ γ, specProj H γ =
      diagonal fun i => if (![1, 0, 0] : Fin 3 → ℝ) i = γ then 1 else 0 := by
    intro γ; rw [hframe, specProj_frame (by simp)]; simp
  rw [h3]
  refine ⟨hHv, h4, by rw [transpose_sub, transpose_one, hvt], h1.trans h2.symm, rfl,
    (energy_self ρ H).2.1, (energy_self ρ H).2.2, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · rw [h] at ht; simp at ht
  · rw [h, hp, trace_diagonal, Fin.sum_univ_three] at ht
    norm_num at ht
  · -- `E'` acts as the identity on the first basis vector, `E_0` kills it
    have h5 := congrFun (congrFun h 0) 0
    rw [hp] at h5
    simp [E', vecMulVec_apply, hv0] at h5
  · have h5 : vecMulVec v v = 0 := by simpa [E'] using h
    have h6 := congrArg trace h5
    rw [trace_vecMulVec, hv] at h6; simp at h6

end CommunicationTransport
