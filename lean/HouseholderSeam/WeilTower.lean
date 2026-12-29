/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 8.2, third sentence,
and Remark 3.1: the `μ₄` edge phase is the `√det` step of the tower `μ₈ → μ₄ → μ₂` of squarings,
and the generator `e^{iπ/4}` of the top group is the Weil index.

The file gives the sentence four exact readings and proves them.

* Roots of unity. `e^{iπ/4}` is a primitive 8th root of unity, its square is `i` and its fourth
  power is `-1`. Squaring maps `μ₈` onto `μ₄` and `μ₄` onto `μ₂`, and two numbers have the same
  square exactly if they agree up to sign (`weil_tower_squarings`). Every edge phase `ζ_{ij}(x)`
  lies in `μ₄`, its square is the transition sign `det g_{ij}(x)`, and it is an even power of
  `e^{iπ/4}` (`EdgeLift.ζ_mem_tower`).
* The metaplectic group. Over the quarter turn in the plane `(p_i, q_i)` there is exactly one
  element `Mp.quarter i` with the value `e^{iπ/4}` at the base point. It has order `8`, its square
  is the edge lift `(ρ(g), i)` of the reflection `g` in the `i`-th coordinate, and its fourth power
  is the central element `ε`. For `r = 1` every edge lift `(ρ(g_{ij}), ζ_{ij})` is an even power
  of it (`EdgeLift.toMpCochain_eq_quarter_pow`).
* The Fourier transform. For `r = 1` the Fourier transform sends the Gaussian `e^{iπZx²}` to
  `e^{iπ/4} φ(Z)⁻¹ e^{iπ(-1/Z)t²}`, where `(S, φ) = Mp.quarter ()` and `S : Z ↦ -1/Z` is the
  quarter turn (`fourier_gaussian_quarter`). So this element acts on the Gaussians as
  `e^{-iπ/4}` times the Fourier transform.
* The Weil index. As `Z → 1` the last formula gives the Fourier transform of `e^{iπx²}` as
  `e^{iπ/4} e^{-iπt²}` (`tendsto_fourier_weilIndex`), which is the definition of the Weil index
  of the character `e^{iπx²}`. The Fresnel integral `∫ e^{2πi a x²} dx` is `e^{iπ/4} / √(2a)`
  (`tendsto_fresnel`).
-/
import HouseholderSeam.MetaplecticCover
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

namespace HouseholderSeam

noncomputable section

open Matrix Complex Set Topology Filter
open scoped Real FourierTransform

/-- The Weil index `e^{iπ/4}` of Remark 3.1 and Corollary 8.2. -/
def weilIndex : ℂ := exp (π / 4 * I)

/-- **Remark 3.1**: squaring the Weil index gives `i`. -/
lemma weilIndex_sq : weilIndex ^ 2 = I := by
  rw [weilIndex, ← Complex.exp_nat_mul]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  congr 1; push_cast; ring

/-- **Remark 3.1**: squaring again gives `-1`. -/
lemma weilIndex_pow_four : weilIndex ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, weilIndex_sq, I_sq]

/-- **Remark 3.1**: `e^{iπ/4}` is a primitive 8th root of unity, a generator of `μ₈`. -/
lemma isPrimitiveRoot_weilIndex : IsPrimitiveRoot weilIndex 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : (2 * π * I / (8 : ℕ) : ℂ) = π / 4 * I := by push_cast; ring
  rwa [e] at h

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### The element over the quarter turn -/

/-- The reflection in the `i`-th coordinate, `diag(1, …, -1, …, 1)`. -/
def coordRefl (i : n) : Matrix n n ℝ := diagonal (Function.update 1 i (-1))

lemma coordRefl_mul_self (i : n) : coordRefl i * coordRefl i = 1 := by
  rw [coordRefl, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Function.update_of_ne h]

lemma det_coordRefl (i : n) : (coordRefl i).det = -1 := by
  rw [coordRefl, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp

lemma coordRefl_mem (i : n) : coordRefl i ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff, coordRefl, diagonal_transpose]; exact coordRefl_mul_self i

/-- The quarter turn in the coordinate plane `(p_i, q_i)`. For `r = 1` it is the matrix with the
rows `(0, -1)` and `(1, 0)`, which acts on the upper half plane by `Z ↦ -1/Z`. -/
def quarterTurn (i : n) : symplecticGroup n ℝ := rot i (-(π / 2))

lemma quarterTurn_coe (i : n) : (quarterTurn i).1 =
    fromBlocks (diagonal (Function.update 1 i 0)) (diagonal (Function.update 0 i (-1)))
      (diagonal (Function.update 0 i 1)) (diagonal (Function.update 1 i 0)) := by
  change rotMat i (-(π / 2)) = _
  rw [rotMat, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, diagonal_neg]
  congr 2
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Function.update_of_ne h]

/-- The square of the quarter turn is `ρ` of the reflection in the `i`-th coordinate. -/
lemma quarterTurn_mul_self (i : n) : (quarterTurn i * quarterTurn i).1 = rhoMat (coordRefl i) := by
  rw [Submonoid.coe_mul, quarterTurn_coe, fromBlocks_multiply, rhoMat, coordRefl]
  simp only [diagonal_mul_diagonal, diagonal_add]
  have h : ∀ f g : n → ℝ, (∀ j, f j = g j) → diagonal f = diagonal g := fun f g h =>
    congrArg _ (funext h)
  congr 1
  · refine h _ _ fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  · rw [← diagonal_zero]
    refine h _ _ fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  · rw [← diagonal_zero]
    refine h _ _ fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  · refine h _ _ fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]

/-- A symplectic matrix with the blocks `A, B, -B, A` fixes the base point `iI` of the half
space. -/
lemma act_basePt {M : symplecticGroup n ℝ} (h1 : M.1.toBlocks₂₂ = M.1.toBlocks₁₁)
    (h2 : M.1.toBlocks₂₁ = -M.1.toBlocks₁₂) : act M (basePt n) = basePt n := by
  have hb : (basePt n).1 = I • (1 : Matrix n n ℂ) := rfl
  have e1 : (cx M).toBlocks₂₂ = (cx M).toBlocks₁₁ := by
    ext a b; exact congrArg ofReal (congrFun (congrFun h1 a) b)
  have e2 : (cx M).toBlocks₂₁ = -(cx M).toBlocks₁₂ := by
    ext a b
    have := congrArg ofReal (congrFun (congrFun h2 a) b)
    simpa [cx, toBlocks₂₁, toBlocks₁₂] using this
  have h : num M (basePt n) = I • den M (basePt n) := by
    rw [num, den, hb, e1, e2]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_add, smul_neg, smul_smul, I_mul_I, neg_smul,
      one_smul, neg_neg]
    exact add_comm _ _
  apply Subtype.ext
  change num M (basePt n) * (den M (basePt n))⁻¹ = (basePt n).1
  rw [h, Matrix.smul_mul, mul_nonsing_inv _ (isUnit_den M (basePt n).2), hb]

/-- The rotations fix the base point. -/
lemma act_rot (i : n) (θ : ℝ) : act (rot i θ) (basePt n) = basePt n := by
  refine act_basePt ?_ ?_
  · change (rotMat i θ).toBlocks₂₂ = (rotMat i θ).toBlocks₁₁
    rw [rotMat, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₁]
  · change (rotMat i θ).toBlocks₂₁ = -(rotMat i θ).toBlocks₁₂
    rw [rotMat, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₁₂]

/-- The value at the base point is multiplicative on the elements over the stabilizer of the base
point. -/
lemma Mp.val_mul (x : Mp n) {y : Mp n} (h : act y.M (basePt n) = basePt n) :
    (x * y).val = x.val * y.val := by
  rw [val, mul_φ, h]; rfl

lemma Mp.eps_mul_val (x : Mp n) : (eps * x).val = -x.val := by
  rw [val, mul_φ]
  change (-1 : ℂ) * x.φ (basePt n) = -x.φ (basePt n)
  rw [neg_one_mul]

/-- Over the quarter turn there is exactly one element of `Mp(2r, ℝ)` with the value `e^{iπ/4}` at
the base point. -/
theorem Mp.existsUnique_quarter (i : n) :
    ∃! w : Mp n, w.M = quarterTurn i ∧ w.val = weilIndex := by
  obtain ⟨x, hx⟩ := Mp.proj_surjective (quarterTurn i)
  have hx' : x.M = quarterTurn i := hx
  have h1 : x.val ^ 2 = weilIndex ^ 2 := by
    have e : -((-(π / 2) : ℝ) : ℂ) * I = π / 2 * I := by push_cast; ring
    rw [Mp.val, x.sq, hx', quarterTurn, den_rot, weilIndex_sq, e, Complex.exp_pi_div_two_mul_I]
  have key : ∃ w : Mp n, w.M = quarterTurn i ∧ w.val = weilIndex := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact ⟨x, hx', h⟩
    · exact ⟨Mp.eps * x, by rw [Mp.mul_M, hx']; exact one_mul _, by
        rw [Mp.eps_mul_val, h, neg_neg]⟩
  obtain ⟨w, hw, hv⟩ := key
  refine ⟨w, ⟨hw, hv⟩, fun y hy => ?_⟩
  rcases Mp.eq_or_eq_eps_mul (x := y) (y := w) (hy.1.trans hw.symm) with h | h
  · exact h
  · have h2 := hy.2
    rw [h, Mp.eps_mul_val, hv] at h2
    have h3 : weilIndex = 0 := by linear_combination -(1 / 2 : ℂ) * h2
    exact absurd h3 (Complex.exp_ne_zero _)

/-- The element of `Mp(2r, ℝ)` over the quarter turn with the value `e^{iπ/4}` at the base
point. -/
def Mp.quarter (i : n) : Mp n := (Mp.existsUnique_quarter i).choose

lemma Mp.quarter_M (i : n) : (Mp.quarter i).M = quarterTurn i :=
  (Mp.existsUnique_quarter i).choose_spec.1.1

lemma Mp.quarter_val (i : n) : (Mp.quarter i).val = weilIndex :=
  (Mp.existsUnique_quarter i).choose_spec.1.2

/-- The value of the `k`-th power at the base point is `e^{ikπ/4}`. -/
lemma Mp.quarter_pow_val (i : n) (k : ℕ) : (Mp.quarter i ^ k).val = weilIndex ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Mp.val_mul _ (by rw [Mp.quarter_M]; exact act_rot i _), ih,
      Mp.quarter_val]

lemma Mp.hat_one_one : (Mp.hat 1 1 : Mp n) = 1 := by
  refine Mp.ext' (Subtype.ext ?_) fun Z => ?_
  · rw [Mp.hat_M (one_mem _) (by simp)]; exact fromBlocks_one
  · rw [Mp.hat_φ (one_mem _) (by simp)]; rfl

/-- `(i^k)² = det(g^k)` for the reflection `g` in the `i`-th coordinate. -/
lemma I_pow_sq (i : n) (k : ℕ) : (I ^ k) ^ 2 = (((coordRefl i ^ k).det : ℝ) : ℂ) := by
  rw [det_pow, det_coordRefl, ← pow_mul, mul_comm, pow_mul, I_sq]; push_cast; rfl

/-- The even powers of the element over the quarter turn are the elements `(ρ(g), ζ)` for the
powers `g` of the reflection in the `i`-th coordinate, with `ζ = i^k`. -/
theorem Mp.quarter_pow_two_mul (i : n) (k : ℕ) :
    Mp.quarter i ^ (2 * k) = Mp.hat (coordRefl i ^ k) (I ^ k) := by
  have h2 : Mp.quarter i ^ 2 = Mp.hat (coordRefl i) I := by
    have h : (Mp.quarter i ^ 2).M.1 = rhoMat (coordRefl i) := by
      rw [pow_two, Mp.mul_M, Mp.quarter_M]; exact quarterTurn_mul_self i
    rw [Mp.eq_hat (coordRefl_mem i) h, Mp.quarter_pow_val, weilIndex_sq]
  induction k with
  | zero => rw [mul_zero, pow_zero, pow_zero, pow_zero, Mp.hat_one_one]
  | succ k ih =>
    rw [mul_add, mul_one, pow_add, ih, h2, Mp.hat_mul (pow_mem (coordRefl_mem i) k)
      (I_pow_sq i k) (coordRefl_mem i) (by rw [I_sq, det_coordRefl]; push_cast; rfl),
      ← pow_succ, ← pow_succ]

/-- The fourth power of the element over the quarter turn is the central element `ε`. -/
theorem Mp.quarter_pow_four (i : n) : Mp.quarter i ^ 4 = Mp.eps := by
  rw [show 4 = 2 * 2 from rfl, Mp.quarter_pow_two_mul, pow_two, coordRefl_mul_self, I_sq,
    Mp.eps_eq_hat]

/-- The eighth power of the element over the quarter turn is `1`. -/
theorem Mp.quarter_pow_eight (i : n) : Mp.quarter i ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, Mp.quarter_pow_four, pow_two, Mp.eps_mul_self]

/-- The element over the quarter turn has order `8`: it generates a copy of `μ₈` in
`Mp(2r, ℝ)`. -/
theorem Mp.orderOf_quarter (i : n) : orderOf (Mp.quarter i) = 8 := by
  refine orderOf_eq_prime_pow (p := 2) (n := 2) ?_ (Mp.quarter_pow_eight i)
  change ¬Mp.quarter i ^ 4 = 1
  rw [Mp.quarter_pow_four]; exact Mp.eps_ne_one

/-! ### The tower -/

/-- `μ₈` consists of the powers of the Weil index. -/
theorem pow_eight_eq_one_iff_weilIndex {z : ℂ} : z ^ 8 = 1 ↔ ∃ k < 8, z = weilIndex ^ k := by
  constructor
  · intro h
    obtain ⟨k, hk, h1⟩ := isPrimitiveRoot_weilIndex.eq_pow_of_pow_eq_one h
    exact ⟨k, hk, h1.symm⟩
  · rintro ⟨k, -, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_weilIndex.pow_eq_one, one_pow]

/-- `μ₄` consists of the even powers of the Weil index. -/
theorem pow_four_eq_one_iff_weilIndex {z : ℂ} : z ^ 4 = 1 ↔ ∃ k < 4, z = weilIndex ^ (2 * k) := by
  constructor
  · intro h
    obtain ⟨k, hk, h1⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one h
    exact ⟨k, hk, by rw [pow_mul, weilIndex_sq, h1]⟩
  · rintro ⟨k, -, rfl⟩
    rw [pow_mul, weilIndex_sq, ← pow_mul, mul_comm, pow_mul, I_pow_four, one_pow]

/-- **Corollary 8.2**, the tower `μ₈ → μ₄ → μ₂`: squaring maps `μ₈` into `μ₄` and onto it, it
maps `μ₄` into `μ₂` and onto it, and two numbers have the same square exactly if they agree up to
the sign. So each of the two maps is onto with kernel `μ₂`. -/
theorem weil_tower_squarings :
    (∀ z : ℂ, z ^ 8 = 1 → (z ^ 2) ^ 4 = 1) ∧
    (∀ y : ℂ, y ^ 4 = 1 → ∃ z : ℂ, z ^ 8 = 1 ∧ z ^ 2 = y) ∧
    (∀ z : ℂ, z ^ 4 = 1 → (z ^ 2) ^ 2 = 1) ∧
    (∀ y : ℂ, y ^ 2 = 1 → ∃ z : ℂ, z ^ 4 = 1 ∧ z ^ 2 = y) ∧
    ∀ z z' : ℂ, z ^ 2 = z' ^ 2 ↔ z = z' ∨ z = -z' := by
  have h : ∀ y : ℂ, ∃ z : ℂ, z ^ 2 = y := fun y =>
    ⟨y ^ (((2 : ℕ) : ℂ)⁻¹), cpow_nat_inv_pow y two_ne_zero⟩
  refine ⟨fun z hz => by rw [← pow_mul]; exact hz, fun y hy => ?_,
    fun z hz => by rw [← pow_mul]; exact hz, fun y hy => ?_, fun z z' => sq_eq_sq_iff_eq_or_eq_neg⟩
  · obtain ⟨z, rfl⟩ := h y
    exact ⟨z, by rw [← pow_mul] at hy; exact hy, rfl⟩
  · obtain ⟨z, rfl⟩ := h y
    exact ⟨z, by rw [← pow_mul] at hy; exact hy, rfl⟩

/-! ### The edge phase -/

section EdgePhase

universe u

variable {X : Type u} [TopologicalSpace X]

/-- **Corollary 8.2**, "the `μ₄` edge phase is the `√det` rung": every edge phase `ζ_{ij}(x)` lies
in the middle group `μ₄`, the squaring `μ₄ → μ₂` sends it to the transition sign `det g_{ij}(x)`,
and it is an even power of the Weil index. Where the transition sign is `-1` it is `i` or `-i`,
an element of order `4`. -/
theorem EdgeLift.ζ_mem_tower {T : OBundle X n} (e : EdgeLift T) {i j : T.ι} {x : X}
    (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    e.ζ i j x ^ 4 = 1 ∧ e.ζ i j x ^ 2 = ((T.g i j x).det : ℂ) ∧
      ((T.g i j x).det : ℂ) ^ 2 = 1 ∧ (∃ k < 4, e.ζ i j x = weilIndex ^ (2 * k)) ∧
      ((T.g i j x).det = -1 → e.ζ i j x = weilIndex ^ 2 ∨ e.ζ i j x = weilIndex ^ 6) := by
  have h4 := e.pow_four hi hj
  have h2 := e.sq i j x hi hj
  refine ⟨h4, h2, by rw [← h2, ← pow_mul]; exact h4, pow_four_eq_one_iff_weilIndex.1 h4,
    fun hd => ?_⟩
  rw [hd, ofReal_neg, ofReal_one, ← I_sq] at h2
  rw [show 6 = 2 * 3 from rfl, pow_mul, weilIndex_sq, I_pow_three]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h2

/-- A matrix with one row and one column is determined by its determinant. -/
lemma eq_of_det_eq_unit {A B : Matrix Unit Unit ℝ} (h : A.det = B.det) : A = B := by
  ext a b
  rw [det_unique, det_unique] at h
  exact h

/-- **Corollary 8.2**, for `r = 1`: the lift `(ρ(g_{ij}), ζ_{ij})` of a transition function to
`Mp(2, ℝ)` is an even power of the element over the quarter turn whose value is the Weil index. The
exponent is `2k` with `ζ_{ij} = i^k`. -/
theorem EdgeLift.toMpCochain_eq_quarter_pow {T : OBundle X Unit} (e : EdgeLift T) {i j : T.ι}
    {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    e.toMpCochain.m i j x = Mp.quarter () ^ (2 * (e.expo i j x).val) := by
  have h : T.g i j x = coordRefl () ^ (e.expo i j x).val := by
    refine eq_of_det_eq_unit (ofReal_injective ?_)
    rw [← I_pow_sq, ← i4, e.i4_expo hi hj, e.sq i j x hi hj]
  rw [Mp.quarter_pow_two_mul, ← h, ← i4, e.i4_expo hi hj]
  rfl

end EdgePhase

/-! ### The Weil index -/

/-- `(-i)^{-1/2} = e^{iπ/4}` for the principal branch. -/
lemma neg_I_cpow_half : 1 / (-I : ℂ) ^ (1 / 2 : ℂ) = weilIndex := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_neg_I, one_div, ← Complex.exp_neg,
    weilIndex]
  congr 1; ring

/-- **Corollary 8.2** and **Remark 3.1**, "the Weil index `e^{iπ/4}`": the Fourier transform of
the character `e^{iπx²}` is `e^{iπ/4} e^{-iπt²}`. The function `e^{iπx²}` is not integrable, so
the statement is for the limit `ε → 0+` of the Fourier transforms of `e^{-π(ε - i)x²}`. -/
theorem tendsto_fourier_weilIndex (t : ℝ) :
    Tendsto (fun ε : ℝ => 𝓕 (fun x : ℝ => cexp (-π * (ε - I) * x ^ 2)) t) (𝓝[>] 0)
      (𝓝 (weilIndex * cexp (-π * I * t ^ 2))) := by
  have hI : (-I : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; right; simp
  have h0 : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  have hc : ContinuousAt (fun b : ℂ => 1 / b ^ (1 / 2 : ℂ) * cexp (-π / b * t ^ 2)) (-I) := by
    refine (continuousAt_const.div (continuousAt_cpow_const hI) ?_).mul
      ((continuousAt_const.div continuousAt_id h0).mul continuousAt_const).cexp
    rw [cpow_def_of_ne_zero h0]; exact Complex.exp_ne_zero _
  have hε : Tendsto (fun ε : ℝ => (ε : ℂ) - I) (𝓝[>] 0) (𝓝 (-I)) := by
    have h : Tendsto (fun ε : ℝ => (ε : ℂ) - I) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) - I)) :=
      (continuous_ofReal.tendsto 0).sub_const I
    rw [ofReal_zero, zero_sub] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hv : 1 / (-I : ℂ) ^ (1 / 2 : ℂ) * cexp (-π / -I * t ^ 2) =
      weilIndex * cexp (-π * I * t ^ 2) := by
    rw [neg_I_cpow_half, neg_div_neg_eq, div_eq_mul_inv, inv_I]
    congr 2; ring
  rw [← hv]
  refine (hc.tendsto.comp hε).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hb : 0 < ((ε : ℂ) - I).re := by simpa using hε
  exact (congrFun (fourier_gaussian_pi hb) t).symm

/-! ### The Fourier transform of the Gaussians, `r = 1` -/

/-- The entry `Z` of a point of the half space for `r = 1`. -/
def entry (Z : siegel Unit) : ℂ := Z.1 () ()

/-- The entry is a continuous function on the half space. -/
lemma continuous_entry : Continuous entry :=
  (continuous_apply ()).comp ((continuous_apply ()).comp continuous_subtype_val)

/-- For `r = 1` the half space is the upper half plane. -/
lemma entry_im_pos (Z : siegel Unit) : 0 < (entry Z).im := by
  have h := (mem_siegel_iff.1 Z.2).2 (fun _ => 1) (fun h => one_ne_zero (congrFun h ()))
  simpa [dotProduct, mulVec, entry] using h

lemma entry_basePt : entry (basePt Unit) = I := by
  change (I • (1 : Matrix Unit Unit ℂ)) () () = I
  simp

lemma quarterTurn_val (i : n) : (quarterTurn i).1 = rotMat i (-(π / 2)) := rfl

lemma den_quarterTurn (Z : siegel Unit) : den (quarterTurn ()) Z.1 () () = entry Z := by
  simp [den, cx, quarterTurn_val, rotMat, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, entry]

lemma num_quarterTurn (Z : siegel Unit) : num (quarterTurn ()) Z.1 () () = -1 := by
  simp [num, cx, quarterTurn_val, rotMat, toBlocks₁₁, toBlocks₁₂, Matrix.mul_apply]

lemma entry_ne_zero (Z : siegel Unit) : entry Z ≠ 0 := fun h => by
  have h1 := entry_im_pos Z
  rw [h, zero_im] at h1
  exact lt_irrefl _ h1

/-- The quarter turn acts on the upper half plane by `Z ↦ -1/Z`. -/
lemma entry_act_quarterTurn (Z : siegel Unit) : entry (act (quarterTurn ()) Z) = -1 / entry Z := by
  have h : (act (quarterTurn ()) Z).1 * den (quarterTurn ()) Z.1 = num (quarterTurn ()) Z.1 :=
    (num_eq (quarterTurn ()) Z.2).symm
  have h1 := congrFun (congrFun h ()) ()
  rw [Matrix.mul_apply, Fintype.sum_unique, den_quarterTurn, num_quarterTurn] at h1
  rw [eq_div_iff (entry_ne_zero Z)]
  exact h1

lemma weilIndex_ne_zero : weilIndex ≠ 0 := Complex.exp_ne_zero _

/-- For `r = 1` the element over the quarter turn is `(S, φ)` with `φ(Z) = e^{iπ/4} (-iZ)^{1/2}`,
where the square root is the principal branch on the right half plane. -/
theorem Mp.quarter_φ (Z : siegel Unit) :
    (Mp.quarter ()).φ Z = weilIndex * (-I * entry Z) ^ (1 / 2 : ℂ) := by
  have hre : ∀ Z : siegel Unit, 0 < (-I * entry Z).re := fun Z => by simpa using entry_im_pos Z
  have hne : ∀ Z : siegel Unit, (-I * entry Z) ^ (1 / 2 : ℂ) ≠ 0 := fun Z => by
    rw [cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (entry_ne_zero Z))]
    exact Complex.exp_ne_zero _
  have hg : Continuous fun Z : siegel Unit => weilIndex * (-I * entry Z) ^ (1 / 2 : ℂ) :=
    continuous_const.mul ((continuous_const.mul continuous_entry).cpow continuous_const
      fun Z => mem_slitPlane_iff.2 (Or.inl (hre Z)))
  refine isPreconnected_univ.eq_of_sq_eq (Mp.quarter ()).φ.continuous.continuousOn
    hg.continuousOn (fun Z _ => ?_) (fun {Z} _ => mul_ne_zero weilIndex_ne_zero (hne Z))
    (mem_univ (basePt Unit)) ?_ (mem_univ Z)
  · have e : (1 / 2 : ℂ) = (((2 : ℕ) : ℂ))⁻¹ := by norm_num
    change (Mp.quarter ()).φ Z ^ 2 = (weilIndex * (-I * entry Z) ^ (1 / 2 : ℂ)) ^ 2
    rw [(Mp.quarter ()).sq, Mp.quarter_M, (det_unique _).trans (den_quarterTurn Z), mul_pow,
      weilIndex_sq, e, cpow_nat_inv_pow _ two_ne_zero, ← mul_assoc, mul_neg, I_mul_I, neg_neg,
      one_mul]
  · change (Mp.quarter ()).val = _
    rw [Mp.quarter_val, entry_basePt, neg_mul, I_mul_I, neg_neg, one_cpow, mul_one]

/-- **Corollary 8.2**, the Weil index and the element over the quarter turn, for `r = 1`: the
Fourier transform of the Gaussian `e^{iπZx²}`, `Z` in the upper half plane, is
`e^{iπ/4} φ(Z)⁻¹ e^{iπ(S·Z)t²}`, where `S` is the quarter turn `Z ↦ -1/Z` and `(S, φ)` is the
element of `Mp(2, ℝ)` over it with `φ(i) = e^{iπ/4}`. -/
theorem fourier_gaussian_quarter (Z : siegel Unit) (t : ℝ) :
    𝓕 (fun x : ℝ => cexp (π * I * entry Z * x ^ 2)) t =
      weilIndex * ((Mp.quarter ()).φ Z)⁻¹ *
        cexp (π * I * entry (act (quarterTurn ()) Z) * t ^ 2) := by
  have hz := entry_ne_zero Z
  have hre : 0 < (-I * entry Z).re := by simpa using entry_im_pos Z
  have e : (fun x : ℝ => cexp (π * I * entry Z * x ^ 2)) =
      fun x : ℝ => cexp (-π * (-I * entry Z) * x ^ 2) := by
    funext x; congr 1; ring
  rw [e, congrFun (fourier_gaussian_pi hre) t, Mp.quarter_φ, entry_act_quarterTurn, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ weilIndex_ne_zero, one_mul, one_div]
  congr 3
  have h : π * I * (-1 / entry Z) * (-I * entry Z) = π * (I * I) * (entry Z / entry Z) := by ring
  rw [div_eq_iff (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz), h, div_self hz, I_mul_I]
  ring

/-- `(ri)^{1/2} = √r e^{iπ/4}` for `r > 0` and the principal branch. -/
lemma ofReal_mul_I_cpow_half {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) * I) ^ (1 / 2 : ℂ) = √r * weilIndex := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') I_ne_zero),
    log_ofReal_mul hr I_ne_zero, log_I, add_mul, Complex.exp_add, weilIndex]
  congr 1
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ofReal_exp]; congr 1; push_cast; ring
  · congr 1; ring

/-- The Fresnel integral: `∫ e^{2πi a x²} dx = e^{iπ/4} / √(2a)` for `a > 0`, as the limit
`ε → 0+` of the integrals of `e^{-(ε - 2πi a)x²}`. For `a = n` this is the value
`e^{iπ/4} / √(2n)` that the bibliography of the paper quotes for the `μ₈` symbol of the Atlas. -/
theorem tendsto_fresnel {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, cexp (-(ε - 2 * π * a * I) * x ^ 2)) (𝓝[>] 0)
      (𝓝 (weilIndex / √(2 * a))) := by
  have hr : 0 < (2 * a)⁻¹ := inv_pos.2 (by positivity)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have h0 : -(2 * π * a * I : ℂ) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) ha') I_ne_zero)
  have hq : (π : ℂ) / -(2 * π * a * I) = (((2 * a)⁻¹ : ℝ) : ℂ) * I := by
    rw [div_eq_iff h0]; push_cast; field_simp; rw [I_sq]; ring
  have hc : ContinuousAt (fun b : ℂ => (π / b) ^ (1 / 2 : ℂ)) (-(2 * π * a * I)) := by
    refine (continuousAt_const.div continuousAt_id h0).cpow continuousAt_const ?_
    change (π : ℂ) / -(2 * π * a * I) ∈ slitPlane
    rw [hq, mem_slitPlane_iff]; right
    rw [im_ofReal_mul, I_im, mul_one]; exact hr.ne'
  have hε : Tendsto (fun ε : ℝ => (ε : ℂ) - 2 * π * a * I) (𝓝[>] 0) (𝓝 (-(2 * π * a * I))) := by
    have h : Tendsto (fun ε : ℝ => (ε : ℂ) - 2 * π * a * I) (𝓝 0)
        (𝓝 (((0 : ℝ) : ℂ) - 2 * π * a * I)) := (continuous_ofReal.tendsto 0).sub_const _
    rw [ofReal_zero, zero_sub] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hv : (π / -(2 * π * a * I) : ℂ) ^ (1 / 2 : ℂ) = weilIndex / √(2 * a) := by
    rw [hq, ofReal_mul_I_cpow_half hr, Real.sqrt_inv, ofReal_inv, mul_comm, div_eq_mul_inv]
  rw [← hv]
  refine (hc.tendsto.comp hε).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hb : 0 < ((ε : ℂ) - 2 * π * a * I).re := by simpa using hε
  exact (integral_gaussian_complex hb).symm

/-! ### Summary -/

section Summary

universe u

variable {X : Type u} [TopologicalSpace X]

/-- **Corollary 8.2**, third sentence, for `r = 1`. Let `ζ` be a choice of square roots of the
transition signs of a line bundle, and let `x` lie in `U_i ∩ U_j`. Then:

* `e^{iπ/4}` is a primitive 8th root of unity with square `i` and fourth power `-1`;
* the edge phase `ζ_{ij}(x)` lies in `μ₄`, its square is the transition sign `det g_{ij}(x)`, which
  lies in `μ₂`, and `ζ_{ij}(x)` is an even power of `e^{iπ/4}`;
* the element `Mp.quarter ()` of `Mp(2, ℝ)` over the quarter turn has the value `e^{iπ/4}` at the
  base point and the order `8`, and its fourth power is the central element `ε`;
* the lift `(ρ(g_{ij}(x)), ζ_{ij}(x))` is an even power of this element, and its value at the base
  point is `ζ_{ij}(x)`. -/
theorem edge_phase_weil_tower {T : OBundle X Unit} (e : EdgeLift T) {i j : T.ι} {x : X}
    (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    IsPrimitiveRoot weilIndex 8 ∧ weilIndex ^ 2 = I ∧ weilIndex ^ 4 = -1 ∧
    e.ζ i j x ^ 4 = 1 ∧ e.ζ i j x ^ 2 = ((T.g i j x).det : ℂ) ∧
    ((T.g i j x).det : ℂ) ^ 2 = 1 ∧ (∃ k < 4, e.ζ i j x = weilIndex ^ (2 * k)) ∧
    (Mp.quarter ()).M = quarterTurn () ∧ (Mp.quarter ()).val = weilIndex ∧
    orderOf (Mp.quarter ()) = 8 ∧ Mp.quarter () ^ 4 = Mp.eps ∧
    e.toMpCochain.m i j x = Mp.quarter () ^ (2 * (e.expo i j x).val) ∧
    (e.toMpCochain.m i j x).val = e.ζ i j x := by
  obtain ⟨h1, h2, h3, h4, -⟩ := e.ζ_mem_tower hi hj
  exact ⟨isPrimitiveRoot_weilIndex, weilIndex_sq, weilIndex_pow_four, h1, h2, h3, h4,
    Mp.quarter_M (), Mp.quarter_val (), Mp.orderOf_quarter (), Mp.quarter_pow_four (),
    e.toMpCochain_eq_quarter_pow hi hj, Mp.hat_val (T.orth i j x hi hj) (e.sq i j x hi hj)⟩

end Summary

end

end HouseholderSeam
