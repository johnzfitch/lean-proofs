/-
"Reading the Residual", the coupled iteration: Lemma 2.2, the gain formula (5), the fixed points
and the slope at the origin of Section 3.3, and Remark 3.1.

The lemma is proved as in the paper: every iterate commutes with `S`, and `Y_k = (S/L) Z_k` follows
by induction. In Remark 3.1 the derivative of `F(P) = P (a I + b P)²` is computed at a general `P`
and evaluated on `u vᵀ`, where `u` is a right and `v` a left eigenvector of `P`.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ReadingTheResidual

open Finset Filter Topology Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The coupled iteration -/

/-- The pair `(Y_k, Z_k)` of the coupled scheme (6): `Y₀ = S/L`, `Z₀ = I`, and with
`P_k = Z_k Y_k`, `Q_k = a_k I + b_k P_k` the next pair is `(Y_k Q_k, Q_k Z_k)`. -/
noncomputable def coupled (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) :
    ℕ → Matrix n n ℝ × Matrix n n ℝ
  | 0 => (L⁻¹ • S, 1)
  | k + 1 =>
    ((coupled S L a b k).1 * (a k • 1 + b k • ((coupled S L a b k).2 * (coupled S L a b k).1)),
      (a k • 1 + b k • ((coupled S L a b k).2 * (coupled S L a b k).1)) * (coupled S L a b k).2)

/-- `Y_k` of (6). -/
noncomputable def iterY (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  (coupled S L a b k).1

/-- `Z_k` of (6). -/
noncomputable def iterZ (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  (coupled S L a b k).2

/-- `P_k = Z_k Y_k`. -/
noncomputable def iterP (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  iterZ S L a b k * iterY S L a b k

/-- `Q_k = a_k I + b_k P_k`. -/
noncomputable def iterQ (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  a k • 1 + b k • iterP S L a b k

/-- `W_k = Z_k / √L`. -/
noncomputable def iterW (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  (√L)⁻¹ • iterZ S L a b k

section Lemma

variable (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ)

lemma iterY_zero : iterY S L a b 0 = L⁻¹ • S := rfl

lemma iterZ_zero : iterZ S L a b 0 = 1 := rfl

lemma iterY_succ : iterY S L a b (k + 1) = iterY S L a b k * iterQ S L a b k := rfl

lemma iterZ_succ : iterZ S L a b (k + 1) = iterQ S L a b k * iterZ S L a b k := rfl

/-- `Y_k = (S/L) Z_k`, together with the fact that `Z_k` commutes with `S`. -/
lemma iterY_eq_and_commute :
    iterY S L a b k = (L⁻¹ • S) * iterZ S L a b k ∧ Commute S (iterZ S L a b k) := by
  induction k with
  | zero => exact ⟨by rw [iterY_zero, iterZ_zero, mul_one], by rw [iterZ_zero]; exact .one_right S⟩
  | succ k ih =>
    obtain ⟨hY, hZ⟩ := ih
    have hP : Commute (iterZ S L a b k) (iterP S L a b k) := by
      rw [iterP, hY]
      exact (Commute.refl _).mul_right ((hZ.symm.smul_right _).mul_right (Commute.refl _))
    have hQ : Commute (iterZ S L a b k) (iterQ S L a b k) := by
      rw [iterQ]
      exact ((Commute.one_right _).smul_right _).add_right (hP.smul_right _)
    have hSP : Commute S (iterP S L a b k) := by
      rw [iterP, hY]
      exact hZ.mul_right (((Commute.refl S).smul_right _).mul_right hZ)
    have hSQ : Commute S (iterQ S L a b k) := by
      rw [iterQ]
      exact ((Commute.one_right _).smul_right _).add_right (hSP.smul_right _)
    refine ⟨?_, ?_⟩
    · rw [iterY_succ, iterZ_succ, hY, mul_assoc, hQ.eq]
    · rw [iterZ_succ]
      exact hSQ.mul_right hZ

/-- Lemma 2.2, first part: `Y_k = (S/L) Z_k` for every `k`. -/
theorem iterY_eq : iterY S L a b k = (L⁻¹ • S) * iterZ S L a b k :=
  (iterY_eq_and_commute S L a b k).1

/-- Every `Z_k` commutes with `S`. -/
lemma commute_iterZ : Commute S (iterZ S L a b k) := (iterY_eq_and_commute S L a b k).2

lemma commute_iterP : Commute S (iterP S L a b k) := by
  rw [iterP, iterY_eq]
  exact (commute_iterZ S L a b k).mul_right
    (((Commute.refl S).smul_right _).mul_right (commute_iterZ S L a b k))

lemma commute_iterZ_iterP : Commute (iterZ S L a b k) (iterP S L a b k) := by
  rw [iterP, iterY_eq]
  exact (Commute.refl _).mul_right
    (((commute_iterZ S L a b k).symm.smul_right _).mul_right (Commute.refl _))

lemma commute_iterZ_iterQ : Commute (iterZ S L a b k) (iterQ S L a b k) := by
  rw [iterQ]
  exact ((Commute.one_right _).smul_right _).add_right
    ((commute_iterZ_iterP S L a b k).smul_right _)

lemma commute_iterP_iterQ : Commute (iterP S L a b k) (iterQ S L a b k) := by
  rw [iterQ]
  exact ((Commute.one_right _).smul_right _).add_right ((Commute.refl _).smul_right _)

/-- Lemma 2.2, second part: the working variable `P_k` is the residual `W_k S W_k`. The normaliser
`L` is positive, which the paper needs for `√L`. -/
theorem iterP_eq_residual (hL : 0 < L) :
    iterP S L a b k = iterW S L a b k * S * iterW S L a b k := by
  have h : (√L)⁻¹ * (√L)⁻¹ = L⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hL.le]
  rw [iterP, iterY_eq, iterW]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h, mul_assoc]

/-- Lemma 2.2, third part: `P_{k+1} = P_k Q_k²`. -/
theorem iterP_succ : iterP S L a b (k + 1) = iterP S L a b k * iterQ S L a b k ^ 2 := by
  calc iterP S L a b (k + 1)
      = iterQ S L a b k * iterP S L a b k * iterQ S L a b k := by
        rw [iterP, iterY_succ, iterZ_succ, iterP]; simp only [mul_assoc]
    _ = iterP S L a b k * iterQ S L a b k ^ 2 := by
        rw [← (commute_iterP_iterQ S L a b k).eq, mul_assoc, sq]

end Lemma

/-! ### One step as a map on matrices and on eigenvalues -/

/-- The map `F(P) = P (a I + b P)²` of one step, on matrices. -/
noncomputable def step (a b : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ := P * (a • 1 + b • P) ^ 2

/-- The scalar map `f(p) = p (a + b p)²` of one step. -/
def scalarStep (a b p : ℝ) : ℝ := p * (a + b * p) ^ 2

/-- The second identity of Lemma 2.2, with the step written as a map. -/
theorem iterP_succ_eq_step (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    iterP S L a b (k + 1) = step (a k) (b k) (iterP S L a b k) := iterP_succ S L a b k

/-- An eigenvector of `P` is an eigenvector of the next iterate, and its eigenvalue moves by the
scalar map `p ↦ p (a + b p)²` (the text after Lemma 2.2). -/
theorem step_mulVec (a b : ℝ) {P : Matrix n n ℝ} {v : n → ℝ} {p : ℝ} (h : P *ᵥ v = p • v) :
    step a b P *ᵥ v = scalarStep a b p • v := by
  have h1 : (a • 1 + b • P) *ᵥ v = (a + b * p) • v := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, h, smul_smul, ← add_smul]
  rw [step, sq, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_smul, h1, mulVec_smul, mulVec_smul, h,
    smul_smul, smul_smul, scalarStep]
  congr 1; ring

open scoped Matrix.Norms.L2Operator in
/-- For a symmetric `P` the step is the scalar map applied to the spectrum. -/
theorem step_eq_cfc (a b : ℝ) {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    step a b P = cfc (scalarStep a b) P := by
  have hP' : IsSelfAdjoint P := hP
  have h1 : cfc (fun p : ℝ => a + b * p) P = a • 1 + b • P := by
    rw [cfc_const_add a (fun p => b * p) P, cfc_const_mul_id b P, Algebra.algebraMap_eq_smul_one]
  have h2 := cfc_mul (fun p : ℝ => p) (fun p => (a + b * p) ^ 2) P
  rw [cfc_pow (fun p : ℝ => a + b * p) 2 P, h1, cfc_id' ℝ P] at h2
  exact h2.symm

lemma isHermitian_step (a b : ℝ) {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    (step a b P).IsHermitian := by
  have h1 : (a • 1 + b • P).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all a)).add (hP.smul (IsSelfAdjoint.all b))
  have h2 : Commute P ((a • 1 + b • P) ^ 2) :=
    (((Commute.one_right _).smul_right _).add_right ((Commute.refl P).smul_right _)).pow_right 2
  exact (IsSelfAdjoint.commute_iff hP (IsSelfAdjoint.pow h1 2)).1 h2

lemma isHermitian_iterP {S : Matrix n n ℝ} (hS : S.IsHermitian) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    (iterP S L a b k).IsHermitian := by
  induction k with
  | zero =>
    rw [iterP, iterY_zero, iterZ_zero, one_mul]
    exact hS.smul (IsSelfAdjoint.all _)
  | succ k ih => rw [iterP_succ_eq_step]; exact isHermitian_step _ _ ih

open scoped Matrix.Norms.L2Operator in
/-- "Every eigenvalue of `P` evolves independently under the scalar map": the spectrum of
`P_{k+1}` is the image of the spectrum of `P_k`. -/
theorem spectrum_iterP_succ {S : Matrix n n ℝ} (hS : S.IsHermitian) (L : ℝ) (a b : ℕ → ℝ)
    (k : ℕ) : spectrum ℝ (iterP S L a b (k + 1)) =
      scalarStep (a k) (b k) '' spectrum ℝ (iterP S L a b k) := by
  have h : IsSelfAdjoint (iterP S L a b k) := isHermitian_iterP hS L a b k
  rw [iterP_succ_eq_step, step_eq_cfc _ _ (isHermitian_iterP hS L a b k)]
  exact cfc_map_spectrum (scalarStep (a k) (b k)) (iterP S L a b k)
    (hf := by unfold scalarStep; fun_prop)

/-! ### Fixed points -/

/-- Section 3.3: `P = I` is a fixed point of the step iff `(a + b)² = 1`. -/
theorem step_one_iff [Nonempty n] (a b : ℝ) :
    step a b (1 : Matrix n n ℝ) = 1 ↔ (a + b) ^ 2 = 1 := by
  have h : step a b (1 : Matrix n n ℝ) = ((a + b) ^ 2) • (1 : Matrix n n ℝ) := by
    rw [step, one_mul, ← add_smul, smul_pow, one_pow]
  rw [h]
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  simpa using congrFun (congrFun h i) i

/-- Section 3.3: the condition is `a + b = ±1`, not `a + b = 1`. -/
theorem step_one_iff' [Nonempty n] (a b : ℝ) :
    step a b (1 : Matrix n n ℝ) = 1 ↔ a + b = 1 ∨ a + b = -1 := by
  rw [step_one_iff, _root_.sq_eq_one_iff]

/-- The classical step `(3/2, -1/2)` squares the error to leading order:
`F(I + E) = I - (3/4) E² + (1/4) E³`. -/
theorem step_classical (E : Matrix n n ℝ) :
    step (3 / 2) (-1 / 2) (1 + E) = 1 - (3 / 4 : ℝ) • E ^ 2 + (1 / 4 : ℝ) • E ^ 3 := by
  have h : (3 / 2 : ℝ) • (1 : Matrix n n ℝ) + (-1 / 2 : ℝ) • (1 + E) = 1 - (1 / 2 : ℝ) • E := by
    rw [smul_add]; module
  rw [step, h]
  simp only [pow_succ, pow_zero, one_mul, mul_sub, sub_mul, add_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, mul_assoc]
  module

/-! ### The gain in log coordinates -/

/-- `d log f / d log p`, the derivative of `t ↦ log f(e^t)` at `t = log p`. -/
noncomputable def logGain (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  deriv (fun t => Real.log (f (Real.exp t))) (Real.log p)

/-- `d log f / d log p = p f'(p) / f(p)`. -/
theorem logGain_eq {f : ℝ → ℝ} {f' p : ℝ} (hp : 0 < p) (hf : HasDerivAt f f' p) (h0 : f p ≠ 0) :
    logGain f p = p * f' / f p := by
  have h1 : HasDerivAt (fun t => f (Real.exp t)) (f' * p) (Real.log p) := by
    have h := Real.hasDerivAt_exp (Real.log p)
    rw [Real.exp_log hp] at h
    exact HasDerivAt.comp (Real.log p) (by rwa [Real.exp_log hp]) h
  have h2 := h1.log (by rwa [Real.exp_log hp])
  rw [logGain, h2.deriv, Real.exp_log hp, mul_comm]

lemma hasDerivAt_scalarStep (a b p : ℝ) :
    HasDerivAt (scalarStep a b) ((a + b * p) * (a + 3 * b * p)) p := by
  have h : HasDerivAt (fun x => a + b * x) b p := by
    simpa using ((hasDerivAt_id p).const_mul b).const_add a
  exact ((hasDerivAt_id p).mul (h.pow 2)).congr_deriv (by simp; ring)

/-- Remark 3.1: the gain of one step at an eigenvalue `p` is `(a + 3bp)/(a + bp)`. -/
theorem logGain_scalarStep {a b p : ℝ} (hp : 0 < p) (h : a + b * p ≠ 0) :
    logGain (scalarStep a b) p = (a + 3 * b * p) / (a + b * p) := by
  rw [logGain_eq hp (hasDerivAt_scalarStep a b p) (mul_ne_zero hp.ne' (pow_ne_zero 2 h)),
    scalarStep]
  have := hp.ne'
  field_simp

/-- The classical Newton-Schulz map `f(p) = p (3 - p)² / 4`. -/
noncomputable def schulz (p : ℝ) : ℝ := 1 / 4 * p * (3 - p) ^ 2

lemma schulz_eq : schulz = scalarStep (3 / 2) (-1 / 2) := by
  ext p; rw [schulz, scalarStep]; ring

/-- Equation (5): the gain of the classical step is `3 (1 - p) / (3 - p)`. -/
theorem logGain_schulz {p : ℝ} (hp : 0 < p) (h3 : p ≠ 3) :
    logGain schulz p = 3 * (1 - p) / (3 - p) := by
  have h : 3 - p ≠ 0 := sub_ne_zero.2 h3.symm
  have h' : 3 / 2 + -1 / 2 * p ≠ 0 := fun h0 => h (by linarith)
  rw [schulz_eq, logGain_scalarStep hp h', div_eq_div_iff h' h]
  ring

/-- "which tends to 1 as `p ↓ 0`". -/
theorem tendsto_logGain_schulz : Tendsto (logGain schulz) (𝓝[>] 0) (𝓝 1) := by
  have h1 : ContinuousAt (fun p : ℝ => 3 * (1 - p) / (3 - p)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h2 : Tendsto (fun p : ℝ => 3 * (1 - p) / (3 - p)) (𝓝[>] 0) (𝓝 1) := by
    have := h1.tendsto
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h2.congr' ?_
  have h3 : Set.Ioo (0 : ℝ) 3 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [h3] with p hp
  exact (logGain_schulz hp.1 hp.2.ne).symm

/-- The gain of the classical step decreases on `(0, 3)`. -/
theorem logGain_schulz_strictAntiOn : StrictAntiOn (logGain schulz) (Set.Ioo 0 3) := by
  intro p hp q hq hpq
  have hp3 : 0 < 3 - p := by linarith [hp.2]
  have hq3 : 0 < 3 - q := by linarith [hq.2]
  rw [logGain_schulz hp.1 hp.2.ne, logGain_schulz hq.1 hq.2.ne, div_lt_div_iff₀ hq3 hp3]
  nlinarith

/-- "and first reaches 1/2 at `p = 3/5` exactly": the gain is `1/2` there and larger before. -/
theorem logGain_schulz_half :
    logGain schulz (3 / 5) = 1 / 2 ∧ ∀ p, 0 < p → p < 3 / 5 → 1 / 2 < logGain schulz p := by
  have h : logGain schulz (3 / 5) = 1 / 2 := by
    rw [logGain_schulz (by norm_num) (by norm_num)]; norm_num
  refine ⟨h, fun p hp hp' => ?_⟩
  rw [← h]
  exact logGain_schulz_strictAntiOn ⟨hp, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp'

/-! ### The composite of several steps -/

/-- The eigenvalue after `k` steps, `p₀ = p` and `p_{k+1} = p_k (a_k + b_k p_k)²`; as a function
of `p` it is the composite `f_{k-1} ∘ ⋯ ∘ f_0`. -/
def orbit (a b : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | k + 1 => scalarStep (a k) (b k) (orbit a b p k)

/-- The composite of the steps `k, …, k + N - 1`. -/
def compositeFrom (a b : ℕ → ℝ) (k N : ℕ) (p : ℝ) : ℝ :=
  orbit (fun j => a (k + j)) (fun j => b (k + j)) p N

lemma compositeFrom_orbit (a b : ℕ → ℝ) (k N : ℕ) (p : ℝ) :
    compositeFrom a b k N (orbit a b p k) = orbit a b p (k + N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [compositeFrom, orbit, ← compositeFrom, ih, ← add_assoc, orbit]

/-- Every eigenvalue of `P_k` is the orbit of an eigenvalue of `P₀ = S/L`: if `v` is an eigenvector
of `S/L` for `p`, it is an eigenvector of `P_k` for `p_k`. -/
theorem iterP_mulVec (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) {v : n → ℝ} {p : ℝ}
    (h : (L⁻¹ • S) *ᵥ v = p • v) (k : ℕ) : iterP S L a b k *ᵥ v = orbit a b p k • v := by
  induction k with
  | zero => rwa [iterP, iterZ_zero, iterY_zero, one_mul]
  | succ k ih => rw [iterP_succ_eq_step, step_mulVec _ _ ih, orbit]

/-- All eigenvalues of `P_k` are the orbits of those of `P₀ = S/L`. -/
theorem spectrum_iterP {S : Matrix n n ℝ} (hS : S.IsHermitian) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    spectrum ℝ (iterP S L a b k) = (fun p => orbit a b p k) '' spectrum ℝ (L⁻¹ • S) := by
  induction k with
  | zero => simp [iterP, iterZ_zero, iterY_zero, orbit]
  | succ k ih => rw [spectrum_iterP_succ hS, ih, Set.image_image]; rfl

lemma hasDerivAt_orbit (a b : ℕ → ℝ) (p : ℝ) (N : ℕ) :
    HasDerivAt (fun x => orbit a b x N)
      (∏ j ∈ range N, (a j + b j * orbit a b p j) * (a j + 3 * b j * orbit a b p j)) p := by
  induction N with
  | zero => simpa [orbit] using hasDerivAt_id' p
  | succ N ih =>
    rw [prod_range_succ, mul_comm]
    exact (hasDerivAt_scalarStep (a N) (b N) (orbit a b p N)).comp p ih

/-- Section 3.3: the slope at the origin of the composite is `∏ a_k²`. -/
theorem deriv_orbit_zero (a b : ℕ → ℝ) (N : ℕ) :
    deriv (fun x => orbit a b x N) 0 = ∏ j ∈ range N, a j ^ 2 := by
  have h0 : ∀ j, orbit a b 0 j = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [orbit, ih, scalarStep, zero_mul]
  rw [(hasDerivAt_orbit a b 0 N).deriv]
  exact prod_congr rfl fun j _ => by rw [h0]; ring

/-- Remark 3.1: `Λ_k = ∏_{j ≥ k} (a_j + 3 b_j p_j)/(a_j + b_j p_j)` is the gain, in log
coordinates, with which a perturbation of the eigenvalue `p_k` reaches the output of the steps
`k, …, k + N - 1`. -/
theorem logGain_composite (a b : ℕ → ℝ) {p : ℝ} (k N : ℕ) (hp : 0 < orbit a b p k)
    (h : ∀ j ∈ range N, a (k + j) + b (k + j) * orbit a b p (k + j) ≠ 0) :
    logGain (compositeFrom a b k N) (orbit a b p k) =
      ∏ j ∈ range N, (a (k + j) + 3 * b (k + j) * orbit a b p (k + j)) /
        (a (k + j) + b (k + j) * orbit a b p (k + j)) := by
  have hd : HasDerivAt (compositeFrom a b k N) _ (orbit a b p k) :=
    hasDerivAt_orbit (fun j => a (k + j)) (fun j => b (k + j)) (orbit a b p k) N
  have hc : ∀ j, orbit (fun j => a (k + j)) (fun j => b (k + j)) (orbit a b p k) j =
      orbit a b p (k + j) := fun j => compositeFrom_orbit a b k j p
  simp only [hc] at hd
  have hv : ∀ M ≤ N, orbit a b p (k + M) =
      orbit a b p k * ∏ j ∈ range M, (a (k + j) + b (k + j) * orbit a b p (k + j)) ^ 2 := by
    intro M hM
    induction M with
    | zero => simp
    | succ M ih =>
      rw [prod_range_succ, ← mul_assoc, ← ih (by omega), ← add_assoc, orbit, scalarStep]
  have hne : ∏ j ∈ range N, (a (k + j) + b (k + j) * orbit a b p (k + j)) ≠ 0 :=
    prod_ne_zero_iff.2 h
  have hN : compositeFrom a b k N (orbit a b p k) ≠ 0 := by
    rw [compositeFrom_orbit, hv N le_rfl, prod_pow]
    exact mul_ne_zero hp.ne' (pow_ne_zero 2 hne)
  rw [logGain_eq hp hd hN, compositeFrom_orbit, hv N le_rfl, prod_mul_distrib, prod_pow,
    prod_div_distrib]
  have := hp.ne'
  field_simp

/-! ### The Fréchet derivative of a step -/

/-- The multiplier `μ(p, q) = a² + 2ab(p + q) + b²(p² + pq + q²)` of Remark 3.1. -/
def multiplier (a b p q : ℝ) : ℝ :=
  a ^ 2 + 2 * a * b * (p + q) + b ^ 2 * (p ^ 2 + p * q + q ^ 2)

/-- The derivative of `F(P) = P (a I + b P)²` as a linear map of the perturbation `H`. -/
noncomputable def stepDeriv (a b : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun H := H * (a • 1 + b • P) ^ 2 +
    P * ((b • H) * (a • 1 + b • P) + (a • 1 + b • P) * (b • H))
  map_add' H K := by simp only [add_mul, mul_add, smul_add]; abel
  map_smul' c H := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, RingHom.id_apply, smul_comm b c]
    rw [← smul_add c, mul_smul_comm]

section Frechet

open scoped Matrix.Norms.L2Operator

/-- `stepDeriv` is the Fréchet derivative of the step. -/
theorem hasFDerivAt_step (a b : ℝ) (P : Matrix n n ℝ) :
    HasFDerivAt (step a b) (LinearMap.toContinuousLinearMap (stepDeriv a b P)) P := by
  have h1 : HasFDerivAt (fun X : Matrix n n ℝ => a • 1 + b • X)
      (b • ContinuousLinearMap.id ℝ (Matrix n n ℝ)) P :=
    ((hasFDerivAt_id P).const_smul b).const_add _
  have h2 := (hasFDerivAt_id P).mul' (h1.mul' h1)
  have h3 : step a b = fun X : Matrix n n ℝ => X * ((a • 1 + b • X) * (a • 1 + b • X)) := by
    ext1 X; rw [step, sq]
  rw [h3]
  refine h2.congr_fderiv ?_
  ext1 H
  simp only [LinearMap.coe_toContinuousLinearMap', stepDeriv, LinearMap.coe_mk, AddHom.coe_mk, sq,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul, id_eq,
    ContinuousLinearMap.coe_id', Pi.mul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [add_comm, add_comm (b • H * _)]

/-- Remark 3.1: the derivative acts diagonally on the modes `E_{ij} = u_i u_jᵀ`. If `P u = p u` and
`vᵀ P = q vᵀ`, the derivative of the step at `P` multiplies `u vᵀ` by `μ(p, q)`. -/
theorem fderiv_step_mode (a b : ℝ) {P : Matrix n n ℝ} {u v : n → ℝ} {p q : ℝ}
    (hu : P *ᵥ u = p • u) (hv : v ᵥ* P = q • v) :
    fderiv ℝ (step a b) P (vecMulVec u v) = multiplier a b p q • vecMulVec u v := by
  have hl : P * vecMulVec u v = p • vecMulVec u v := by
    rw [mul_vecMulVec, hu, smul_vecMulVec]
  have hr : vecMulVec u v * P = q • vecMulVec u v := by
    rw [vecMulVec_mul, hv, vecMulVec_smul]
  have hQr : vecMulVec u v * (a • 1 + b • P) = (a + b * q) • vecMulVec u v := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, hr, smul_smul, ← add_smul]
  have hQl : (a • 1 + b • P) * vecMulVec u v = (a + b * p) • vecMulVec u v := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hl, smul_smul, ← add_smul]
  rw [(hasFDerivAt_step a b P).fderiv]
  simp only [LinearMap.coe_toContinuousLinearMap', stepDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sq, ← mul_assoc, hQr, smul_mul_assoc, hQr, smul_mul_assoc, hQr, mul_smul_comm, hQl]
  simp only [smul_smul, ← add_smul, mul_smul_comm, hl]
  congr 1
  rw [multiplier]; ring

/-- Remark 3.1 for a symmetric `P` with its orthonormal eigenbasis `u_i` and eigenvalues `p_i`:
the mode `u_i u_jᵀ` is multiplied by `μ(p_i, p_j)`. -/
theorem fderiv_step_eigenbasis (a b : ℝ) {P : Matrix n n ℝ} (hP : P.IsHermitian) (i j : n) :
    fderiv ℝ (step a b) P (vecMulVec (hP.eigenvectorBasis i) (hP.eigenvectorBasis j)) =
      multiplier a b (hP.eigenvalues i) (hP.eigenvalues j) •
        vecMulVec (hP.eigenvectorBasis i) (hP.eigenvectorBasis j) := by
  refine fderiv_step_mode a b (hP.mulVec_eigenvectorBasis i) ?_
  have h : Pᵀ = P := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hP.eq
  rw [← mulVec_transpose, h]
  exact hP.mulVec_eigenvectorBasis j

end Frechet

/-- Remark 3.1, "the scalar law is the case `i = j` in log coordinates":
`p μ(p, p) / f(p) = (a + 3bp)/(a + bp)`. -/
theorem multiplier_self {a b p : ℝ} (hp : 0 < p) (h : a + b * p ≠ 0) :
    p * multiplier a b p p / scalarStep a b p = (a + 3 * b * p) / (a + b * p) ∧
      multiplier a b p p = deriv (scalarStep a b) p := by
  constructor
  · rw [scalarStep, div_eq_div_iff (mul_ne_zero hp.ne' (pow_ne_zero 2 h)) h, multiplier]
    ring
  · rw [(hasDerivAt_scalarStep a b p).deriv, multiplier]; ring

end ReadingTheResidual
