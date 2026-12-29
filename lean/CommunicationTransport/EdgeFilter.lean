/-
"Beyond the Communication Map", Lemma 4.2: the first-order form of the intrinsic rotation, and
equation (6).

For `K = diag(κ) > 0` and `q = I + εh` the rotation `Q(ε)` is analytic near `ε = 0`, so that
`Q(ε) = I + εΩ + O(ε²)` with `Ω = Q'(0)`. The derivative is found as in the paper, by matching the
first order of `S^{1/2} Q = q^{1/2} K^{1/2}`. That `Q(ε)` is analytic is used but not proved in the
paper; here it comes from the inverse function theorem for `X ↦ X²` at a positive definite `X`.
-/
import CommunicationTransport.PolarLift
import CommunicationTransport.Singular
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CommunicationTransport

open Matrix Finset Filter Topology Asymptotics
open scoped MatrixOrder Matrix.Norms.L2Operator ContDiff

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The square root is analytic at a positive definite matrix -/

omit [DecidableEq n] in
/-- For positive definite `Z` the equation `Z Y + Y Z = 0` has only the solution `Y = 0`. -/
lemma sylvester_injective {Z Y : Matrix n n ℝ} (hZ : Z.PosDef) (h : Z * Y + Y * Z = 0) : Y = 0 := by
  classical
  obtain ⟨U, d, hU, hd⟩ := exists_frame (transpose_of_posDef hZ)
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hd0 : ∀ i, 0 < d i := by
    have h1 := posDef_conj hZ ((isUnit_transpose U).2 (IsUnit.of_mul_eq_one _ hU'))
    have h2 : Uᵀ * Z * Uᵀᵀ = diagonal d := by
      rw [hd, transpose_transpose]
      calc _ = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    rw [h2] at h1
    exact posDef_diagonal_iff.1 h1
  have h1 : diagonal d * (Uᵀ * Y * U) + (Uᵀ * Y * U) * diagonal d = 0 := by
    have e1 : Uᵀ * (Z * Y) * U = diagonal d * (Uᵀ * Y * U) := by
      rw [hd]
      calc _ = (Uᵀ * U) * diagonal d * (Uᵀ * Y * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.one_mul]
    have e2 : Uᵀ * (Y * Z) * U = (Uᵀ * Y * U) * diagonal d := by
      rw [hd]
      calc _ = (Uᵀ * Y * U) * diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one]
    rw [← e1, ← e2, ← Matrix.add_mul, ← Matrix.mul_add, h, Matrix.mul_zero, Matrix.zero_mul]
  have h2 : Uᵀ * Y * U = 0 := by
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply] at h3
    have h4 : (d i + d j) * (Uᵀ * Y * U) i j = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left (add_pos (hd0 i) (hd0 j)).ne'
  calc Y = (U * Uᵀ) * Y * (U * Uᵀ) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᵀ * Y * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]

/-- The derivative `Y ↦ Z Y + Y Z` of `X ↦ X²` at a positive definite `Z`, as an isomorphism. -/
noncomputable def sylvester (Z : Matrix n n ℝ) (hZ : Z.PosDef) : Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ :=
  (LinearEquiv.ofInjectiveEndo
    ((LinearMap.mulLeft ℝ Z + LinearMap.mulRight ℝ Z : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ))
    ((injective_iff_map_eq_zero _).2 fun _ hY => sylvester_injective hZ hY)).toContinuousLinearEquiv

lemma sylvester_apply {Z : Matrix n n ℝ} (hZ : Z.PosDef) (Y : Matrix n n ℝ) :
    sylvester Z hZ Y = Z * Y + Y * Z := rfl

/-- If `A(ε)` is analytic at `0` with positive definite `A(0)` and positive semidefinite `A(ε)`,
then `A(ε)^{1/2}` is analytic at `0`. -/
theorem contDiffAt_root {A : ℝ → Matrix n n ℝ} (hA : ContDiffAt ℝ ω A 0) (h0 : (A 0).PosDef)
    (hpos : ∀ᶠ ε in 𝓝 0, (A ε).PosSemidef) : ContDiffAt ℝ ω (fun ε => root (A ε)) 0 := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.complete ℝ _
  set Z := root (A 0) with hZdef
  have hZ : Z.PosDef := root_posDef h0
  have hZZ : Z * Z = A 0 := root_mul_root h0.posSemidef
  have hf : ContDiffAt ℝ ω (fun X : Matrix n n ℝ => X * X) Z :=
    (contDiff_id.mul contDiff_id).contDiffAt
  have hf' : HasFDerivAt (fun X : Matrix n n ℝ => X * X)
      (sylvester Z hZ : Matrix n n ℝ →L[ℝ] Matrix n n ℝ) Z := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) Z).mul' (hasFDerivAt_id (𝕜 := ℝ) Z)
    refine h1.congr_fderiv ?_
    ext1 Y
    simp [sylvester_apply]
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hf' hω with hg
  have hgA : ContDiffAt ℝ ω (fun ε => g (A ε)) 0 := by
    have h1 : ContDiffAt ℝ ω g (A 0) := by rw [← hZZ]; exact hf.to_localInverse hf' hω
    exact h1.comp 0 hA
  refine hgA.congr_of_eventuallyEq ?_
  -- near `ε = 0` the root is close to `Z`, where `g` inverts the square
  have h2 : Tendsto (fun ε => root (A ε)) (𝓝 0) (𝓝 Z) :=
    (continuousOn_root (A 0) h0.posSemidef).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hA.continuousAt, hpos⟩)
  have h3 : ∀ᶠ X in 𝓝 Z, g (X * X) = X :=
    (hf.hasStrictFDerivAt' hf' hω).eventually_left_inverse
  filter_upwards [h2.eventually h3, hpos] with ε h4 h5
  rw [root_mul_root h5] at h4
  exact h4.symm

/-- Second-order Taylor estimate for an analytic function of one variable. -/
lemma isBigO_sq_of_contDiffAt {f : ℝ → ℝ} {f' : ℝ} (hf : ContDiffAt ℝ ω f 0)
    (hf' : HasDerivAt f f' 0) : (fun ε => f ε - f 0 - ε * f') =O[𝓝 0] fun ε => ε ^ 2 := by
  obtain ⟨p, hp⟩ := hf.analyticAt
  have h1 := hp.isBigO_sub_partialSum_pow 2
  have h2 : (fun y : ℝ => ‖y‖ ^ 2) = fun y => ‖y ^ 2‖ := by ext y; rw [norm_pow]
  rw [h2] at h1
  refine (isBigO_norm_right.1 h1).congr_left fun ε => ?_
  have h3 : p.coeff 1 = f' := by rw [← hf'.deriv]; exact hp.deriv.symm
  rw [zero_add, FormalMultilinearSeries.partialSum, sum_range_succ, sum_range_one,
    hp.coeff_zero, FormalMultilinearSeries.apply_eq_pow_smul_coeff, h3]
  simp; ring

/-! ### Equation (6) -/

/-- Equation (6), the spectral contrast filter `α_ij = ½ tanh((log κ_i - log κ_j)/4)`. -/
noncomputable def contrast (a b : ℝ) : ℝ := 1 / 2 * Real.tanh ((Real.log a - Real.log b) / 4)

/-- Equation (6): `(√κ_i - √κ_j) / (2 (√κ_i + √κ_j)) = ½ tanh((log κ_i - log κ_j)/4)`. -/
theorem contrast_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    contrast a b = (√a - √b) / (2 * (√a + √b)) := by
  set u := (Real.log a - Real.log b) / 4 with hu
  have ha' : √a = Real.exp (Real.log a / 2) := by
    rw [Real.exp_half, Real.exp_log ha]
  have hb' : √b = Real.exp (Real.log b / 2) := by
    rw [Real.exp_half, Real.exp_log hb]
  set m := Real.exp ((Real.log a + Real.log b) / 4) with hm
  have e1 : √a = m * Real.exp u := by rw [ha', hm, hu, ← Real.exp_add]; ring_nf
  have e2 : √b = m * Real.exp (-u) := by rw [hb', hm, hu, ← Real.exp_add]; ring_nf
  have hm0 : m ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Real.exp u + Real.exp (-u) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  rw [contrast, ← hu, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, e1, e2]
  field_simp

/-- The kernel of the filter: `α_ij = 0` exactly on the edges without spectral contrast. -/
theorem contrast_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : contrast a b = 0 ↔ a = b := by
  have h1 : 0 < 2 * (√a + √b) := by
    have := Real.sqrt_pos.2 ha; have := Real.sqrt_pos.2 hb; positivity
  rw [contrast_eq ha hb, div_eq_zero_iff, or_iff_left h1.ne', sub_eq_zero,
    Real.sqrt_inj ha.le hb.le]

lemma contrast_neg (a b : ℝ) : contrast b a = -contrast a b := by
  rw [contrast, contrast, ← mul_neg, ← Real.tanh_neg]; congr 2; ring

/-! ### Lemma 4.2 -/

variable {h : Matrix n n ℝ} {κ : n → ℝ}

omit [Fintype n] in
/-- `I + εh` is positive definite for small `ε`. -/
lemma eventually_posDef [Finite n] (hh : hᵀ = h) : ∀ᶠ ε : ℝ in 𝓝 0, (1 + ε • h).PosDef := by
  have := Fintype.ofFinite n
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hh
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, 0 < 1 + ε * d i := by
    refine Filter.eventually_all.2 fun i => ?_
    have h2 : Tendsto (fun ε : ℝ => 1 + ε * d i) (𝓝 0) (𝓝 (1 + 0 * d i)) := by
      exact (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    exact h2.eventually (lt_mem_nhds (by simp))
  filter_upwards [h1] with ε hε
  have h3 : 1 + ε • (U * diagonal d * Uᵀ) = U * diagonal (fun i => 1 + ε * d i) * Uᵀ := by
    have h4 : diagonal (fun i => 1 + ε * d i) = 1 + ε • diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [h4, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU', Matrix.mul_smul, Matrix.smul_mul]
  rw [h3]
  exact posDef_conj (posDef_diagonal_iff.2 hε) (IsUnit.of_mul_eq_one _ hU')

omit [DecidableEq n] in
lemma root_diagonal [DecidableEq n] (hκ : ∀ i, 0 < κ i) :
    root (diagonal κ) = diagonal fun i => √(κ i) := by
  refine root_eq (posSemidef_diagonal_iff.2 fun i => Real.sqrt_nonneg _) ?_
  rw [diagonal_mul_diagonal]
  simp only [Real.mul_self_sqrt (hκ _).le]

/-- The entry `(i, j)` as a continuous linear functional. -/
noncomputable def entryL (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

omit [Fintype n] [DecidableEq n] in
lemma hasDerivAt_entry [Finite n] {F : ℝ → Matrix n n ℝ} {F' : Matrix n n ℝ}
    (hF : HasDerivAt F F' 0) (i j : n) : HasDerivAt (fun ε => F ε i j) (F' i j) 0 := by
  have := Fintype.ofFinite n
  classical
  exact (entryL i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF

/-- `Q(ε)` is analytic at `ε = 0`, and its derivative is `-α_ij h_ij`. -/
lemma polarQ_deriv (hκ : ∀ i, 0 < κ i) (hh : hᵀ = h) :
    ContDiffAt ℝ ω (fun ε : ℝ => polarQ (1 + ε • h) (diagonal κ)) 0 ∧
    HasDerivAt (fun ε : ℝ => polarQ (1 + ε • h) (diagonal κ))
      (Matrix.of fun i j => -contrast (κ i) (κ j) * h i j) 0 := by
  have hK : (diagonal κ).PosDef := posDef_diagonal_iff.2 hκ
  have hpd := eventually_posDef hh
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.complete ℝ _
  set A : ℝ → Matrix n n ℝ := fun ε => root (1 + ε • h)
  set Z : ℝ → Matrix n n ℝ := fun ε => root (interaction (1 + ε • h) (diagonal κ))
  set Q : ℝ → Matrix n n ℝ := fun ε => polarQ (1 + ε • h) (diagonal κ)
  have hA0 : A 0 = 1 := by simp only [A, zero_smul, add_zero, root_one]
  have hS0 : interaction (1 + (0 : ℝ) • h) (diagonal κ) = diagonal κ := by
    simp [interaction, root_one]
  have hZ0 : Z 0 = diagonal fun i => √(κ i) := by
    change root (interaction (1 + (0 : ℝ) • h) (diagonal κ)) = _
    rw [hS0, root_diagonal hκ]
  have hQ0 : Q 0 = 1 := by
    refine (polarQ_eq_one_iff (by simpa using PosDef.one) hK).2 ?_
    simp
  -- the three curves are analytic
  have cA : ContDiffAt ℝ ω A 0 := by
    refine contDiffAt_root ?_ (by simpa using PosDef.one) (hpd.mono fun _ h => h.posSemidef)
    exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have cZ : ContDiffAt ℝ ω Z 0 := by
    refine contDiffAt_root ?_ (by rw [hS0]; exact hK)
      (Eventually.of_forall fun ε => interaction_posSemidef hK.posSemidef)
    exact (cA.mul contDiffAt_const).mul cA
  have cQ : ContDiffAt ℝ ω Q 0 := by
    have h1 : ContDiffAt ℝ ω (fun ε => (Z ε)⁻¹) 0 := by
      obtain ⟨u, hu⟩ : IsUnit (Z 0) := by
        change IsUnit (root _); rw [hS0]; exact (root_posDef hK).isUnit
      have h2 := contDiffAt_ringInverse (n := ω) ℝ u
      rw [hu] at h2
      have h3 := h2.comp 0 cZ
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
      exact nonsing_inv_eq_ringInverse _
    exact (h1.mul cA).mul contDiffAt_const
  refine ⟨cQ, ?_⟩
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨A', dA⟩ : ∃ A', HasDerivAt A A' 0 := ⟨_, (cA.differentiableAt hω).hasDerivAt⟩
  obtain ⟨Z', dZ⟩ : ∃ Z', HasDerivAt Z Z' 0 := ⟨_, (cZ.differentiableAt hω).hasDerivAt⟩
  obtain ⟨Q', dQ⟩ : ∃ Q', HasDerivAt Q Q' 0 := ⟨_, (cQ.differentiableAt hω).hasDerivAt⟩
  -- `A² = I + εh` gives `A' = h/2`
  have eA : A' + A' = h := by
    have h1 := dA.mul dA
    rw [hA0, Matrix.mul_one, Matrix.one_mul] at h1
    have h2 : HasDerivAt (fun ε : ℝ => 1 + ε • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add 1
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hpd] with ε hε using root_mul_root hε.posSemidef
  -- `Z Q = A K^{1/2}`
  have eZ : Z' + Z 0 * Q' = A' * diagonal fun i => √(κ i) := by
    have h1 := dZ.mul dQ
    rw [hQ0, Matrix.mul_one] at h1
    refine h1.unique ((dA.mul_const _).congr_of_eventuallyEq ?_)
    filter_upwards [hpd] with ε hε
    have := root_mul_polarQ hε hK
    rwa [root_diagonal hκ] at this
  -- `Q` is orthogonal and `Z` is symmetric
  have eQ : ∀ i j, Q' i j + Q' j i = 0 := by
    intro i j
    have h1 : HasDerivAt (fun ε => ∑ k, Q ε i k * Q ε j k) (∑ k, (Q' i k * Q 0 j k +
        Q 0 i k * Q' j k)) 0 :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_entry dQ i k).mul (hasDerivAt_entry dQ j k)
    have h2 : (fun ε => ∑ k, Q ε i k * Q ε j k) =ᶠ[𝓝 0] fun _ => (1 : Matrix n n ℝ) i j := by
      filter_upwards [hpd] with ε hε
      have h3 := (mem_orthogonalGroup_iff _ _).1 (polarQ_mem hε hK)
      have h4 := congrFun (congrFun h3 i) j
      rwa [Matrix.mul_apply] at h4
    have h5 := h1.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq h2)
    rw [hQ0] at h5
    simpa [one_apply, sum_add_distrib] using h5
  have eZs : ∀ i j, Z' i j = Z' j i := by
    intro i j
    refine (hasDerivAt_entry dZ i j).unique ((hasDerivAt_entry dZ j i).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun ε => congrFun (congrFun (root_transpose _) j) i
  -- the entrywise equations of the paper's proof
  have hent : ∀ i j, Z' i j + √(κ i) * Q' i j = h i j * √(κ j) / 2 := by
    intro i j
    have h1 := congrFun (congrFun eZ i) j
    rw [hZ0, Matrix.add_apply, diagonal_mul, mul_diagonal] at h1
    have h2 := congrFun (congrFun eA i) j
    rw [Matrix.add_apply] at h2
    rw [h1, ← h2]; ring
  have hQ' : Q' = Matrix.of fun i j => -contrast (κ i) (κ j) * h i j := by
    ext i j
    rw [of_apply, contrast_eq (hκ i) (hκ j)]
    have hi := Real.sqrt_pos.2 (hκ i)
    have hj := Real.sqrt_pos.2 (hκ j)
    have h1 := hent i j
    have h2 := hent j i
    have h3 : h j i = h i j := congrFun (congrFun hh i) j
    have h4 : Q' j i = -Q' i j := by linarith [eQ i j]
    rw [h4, h3, ← eZs i j] at h2
    have h5 : (√(κ i) + √(κ j)) * Q' i j = h i j * (√(κ j) - √(κ i)) / 2 := by linarith
    have h6 : √(κ i) + √(κ j) ≠ 0 := (add_pos hi hj).ne'
    field_simp
    linarith
  rw [← hQ']
  exact dQ

/-- Lemma 4.2, the intrinsic rotation. For `K = diag(κ)` positive definite and `q = I + εh` with
symmetric `h`, `Q(ε) = I + εΩ + O(ε²)` with the skew matrix `Ω_ij = -α_ij(K) h_ij`, `Ω_ii = 0`. The
expansion is stated for every entry, together with the derivative at `ε = 0`. -/
theorem edge_filter (hκ : ∀ i, 0 < κ i) (hh : hᵀ = h) :
    let Ω : Matrix n n ℝ := Matrix.of fun i j => -contrast (κ i) (κ j) * h i j
    Ωᵀ = -Ω ∧ (∀ i, Ω i i = 0) ∧
    (∀ i j, HasDerivAt (fun ε : ℝ => polarQ (1 + ε • h) (diagonal κ) i j) (Ω i j) 0) ∧
    ∀ i j, (fun ε : ℝ => polarQ (1 + ε • h) (diagonal κ) i j -
      ((1 : Matrix n n ℝ) i j + ε * Ω i j)) =O[𝓝 0] fun ε => ε ^ 2 := by
  intro Ω
  obtain ⟨h1, h2⟩ := polarQ_deriv hκ hh
  have h0 : polarQ (1 + (0 : ℝ) • h) (diagonal κ) = 1 := by
    refine (polarQ_eq_one_iff (by simpa using PosDef.one) (posDef_diagonal_iff.2 hκ)).2 ?_
    simp
  refine ⟨?_, fun i => ?_, fun i j => hasDerivAt_entry h2 i j, fun i j => ?_⟩
  · ext i j
    change -contrast (κ j) (κ i) * h j i = -(-contrast (κ i) (κ j) * h i j)
    rw [contrast_neg, show h j i = h i j from congrFun (congrFun hh i) j]; ring
  · change -contrast (κ i) (κ i) * h i i = 0
    simp [contrast]
  · have h3 : ContDiffAt ℝ ω (fun ε : ℝ => polarQ (1 + ε • h) (diagonal κ) i j) 0 :=
      (entryL i j).contDiff.contDiffAt.comp (0 : ℝ) h1
    refine (isBigO_sq_of_contDiffAt h3 (hasDerivAt_entry h2 i j)).congr_left fun ε => ?_
    rw [h0]; change _ - _ - ε * Ω i j = _; ring

/-- Lemma 4.2, the trace: `tr S(ε) = tr K + ε ∑ κ_i h_ii`. There is no remainder. -/
theorem trace_first_order (hh : hᵀ = h) (κ : n → ℝ) : ∀ᶠ ε : ℝ in 𝓝 0,
    trace (interaction (1 + ε • h) (diagonal κ)) = trace (diagonal κ) + ε * ∑ i, κ i * h i i := by
  filter_upwards [eventually_posDef hh] with ε hε
  rw [trace_interaction hε.posSemidef, Matrix.add_mul, Matrix.one_mul, trace_add, Matrix.smul_mul,
    trace_smul, smul_eq_mul, trace_mul_comm h]
  congr 2
  exact sum_congr rfl fun i _ => by rw [diag_apply, diagonal_mul]

/-- Lemma 4.2, last sentence: a diagonal perturbation leaves `Q = I`, and a perturbation with zero
diagonal leaves `tr S`. Both hold exactly for small `ε`, not only to first order. -/
theorem registers_split (hκ : ∀ i, 0 < κ i) (hh : hᵀ = h) :
    ((∀ i j, i ≠ j → h i j = 0) →
      ∀ᶠ ε : ℝ in 𝓝 0, polarQ (1 + ε • h) (diagonal κ) = 1) ∧
    ((∀ i, h i i = 0) →
      ∀ᶠ ε : ℝ in 𝓝 0, trace (interaction (1 + ε • h) (diagonal κ)) = trace (diagonal κ)) := by
  constructor
  · intro hd
    filter_upwards [eventually_posDef hh] with ε hε
    refine (polarQ_eq_one_iff hε (posDef_diagonal_iff.2 hκ)).2 ?_
    have h1 : h = diagonal fun i => h i i := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [diagonal_apply_ne _ hij, hd i j hij]
    rw [h1]
    exact (Commute.one_left _).add_left ((commute_diagonal _ _).smul_left ε)
  · intro hd
    filter_upwards [trace_first_order hh κ] with ε hε
    rw [hε]; simp [hd]

end CommunicationTransport
