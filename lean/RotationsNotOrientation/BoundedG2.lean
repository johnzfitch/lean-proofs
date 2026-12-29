/-
"Rotation Maps and Copying", Proposition 3.3(b): the bounded relative position maps of the 3-form
`φ`.

By `bounded_relative` it is enough to look at one chunk, where the generator `X` is a derivation of
`φ`. The paper uses that a bounded one-parameter subgroup of `G₂` lies in a maximal torus. The
proof here finds the torus by linear algebra. The equations of a derivation force `X` to be skew,
so `X n = 0` for a unit vector `n`. The map `u ↦ n × X u` is symmetric. Two unit eigenvectors `v₁`,
`v₂` of it, the second orthogonal to `n`, `v₁`, `n × v₁`, give `X v_i = ρ_i n × v_i`, and
`n, v₁, v₂` generate a frame of `ℝ⁷` that is the image of the standard one under an element of
`G₂`. In this frame `X` is the generator of the standard torus.
-/
import RotationsNotOrientation.Bounded
import RotationsNotOrientation.FrameG2
import RotationsNotOrientation.Splitting
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RotationsNotOrientation

open NormedSpace Matrix

/-! ### Derivations of `φ` are skew -/

/-- The matrix entries of a derivation of `φ`: `a_{ij} + a_{ji} = 0`. -/
lemma skew_of_derivation {a : Fin 7 → Fin 7 → ℝ}
    (h : ∀ i j k : Fin 7, phi (fun r => a r i) (Pi.single j 1) (Pi.single k 1) +
      phi (Pi.single i 1) (fun r => a r j) (Pi.single k 1) +
      phi (Pi.single i 1) (Pi.single j 1) (fun r => a r k) = 0) (i j : Fin 7) :
    a i j + a j i = 0 := by
  have h012 : a 4 0 - a 6 1 + a 3 2 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 1 2
  have h013 : a 0 0 + a 1 1 + a 3 3 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 1 3
  have h014 : -a 2 0 - a 5 1 + a 3 4 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 1 4
  have h015 : a 6 0 + a 4 1 + a 3 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 1 5
  have h016 : -a 5 0 + a 2 1 + a 3 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 1 6
  have h023 : a 5 0 + a 1 2 + a 6 3 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 2 3
  have h024 : a 1 0 - a 5 2 + a 6 4 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 2 4
  have h025 : -a 3 0 + a 4 2 + a 6 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 2 5
  have h026 : a 0 0 + a 2 2 + a 6 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 2 6
  have h034 : a 6 0 - a 5 3 - a 1 4 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 3 4
  have h035 : a 2 0 + a 4 3 - a 1 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 3 5
  have h036 : -a 4 0 + a 2 3 - a 1 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 3 6
  have h045 : a 0 0 + a 4 4 + a 5 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 4 5
  have h046 : a 3 0 + a 2 4 + a 5 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 4 6
  have h056 : a 1 0 + a 2 5 - a 4 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 0 5 6
  have h123 : a 5 1 - a 0 2 + a 4 3 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 2 3
  have h124 : a 1 1 + a 2 2 + a 4 4 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 2 4
  have h125 : -a 3 1 - a 6 2 + a 4 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 2 5
  have h126 : a 0 1 + a 5 2 + a 4 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 2 6
  have h134 : a 6 1 + a 2 3 + a 0 4 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 3 4
  have h135 : a 2 1 - a 6 3 + a 0 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 3 5
  have h136 : -a 4 1 + a 5 3 + a 0 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 3 6
  have h145 : a 0 1 - a 6 4 - a 2 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 4 5
  have h146 : a 3 1 + a 5 4 - a 2 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 4 6
  have h156 : a 1 1 + a 5 5 + a 6 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 1 5 6
  have h234 : a 6 2 - a 1 3 + a 5 4 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 2 3 4
  have h235 : a 2 2 + a 3 3 + a 5 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 2 3 5
  have h236 : -a 4 2 - a 0 3 + a 5 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 2 3 6
  have h245 : a 0 2 + a 3 4 + a 1 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 2 4 5
  have h246 : a 3 2 - a 0 4 + a 1 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 2 4 6
  have h256 : a 1 2 - a 0 5 - a 3 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 2 5 6
  have h345 : a 0 3 - a 2 4 + a 6 5 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 3 4 5
  have h346 : a 3 3 + a 4 4 + a 6 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 3 4 6
  have h356 : a 1 3 + a 4 5 + a 2 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 3 5 6
  have h456 : a 1 4 - a 3 5 + a 0 6 = 0 := by simpa [phi_eq, sub_eq_add_neg] using h 4 5 6
  have s00 : a 0 0 + a 0 0 = 0 := by
    linear_combination 2 / 3 * (h013 + h026 + h045) - 1 / 3 * (h124 + h156 + h235 + h346)
  have s01 : a 0 1 + a 1 0 = 0 := by linear_combination 1 / 2 * (h024 + h056 + h126 + h145)
  have s02 : a 0 2 + a 2 0 = 0 := by linear_combination 1 / 2 * (-h014 + h035 - h123 + h245)
  have s03 : a 0 3 + a 3 0 = 0 := by linear_combination 1 / 2 * (-h025 + h046 - h236 + h345)
  have s04 : a 0 4 + a 4 0 = 0 := by linear_combination 1 / 2 * (h012 - h036 + h134 - h246)
  have s05 : a 0 5 + a 5 0 = 0 := by linear_combination 1 / 2 * (-h016 + h023 + h135 - h256)
  have s06 : a 0 6 + a 6 0 = 0 := by linear_combination 1 / 2 * (h015 + h034 + h136 + h456)
  have s11 : a 1 1 + a 1 1 = 0 := by
    linear_combination 2 / 3 * (h013 + h124 + h156) - 1 / 3 * (h026 + h045 + h235 + h346)
  have s12 : a 1 2 + a 2 1 = 0 := by linear_combination 1 / 2 * (h016 + h023 + h135 + h256)
  have s13 : a 1 3 + a 3 1 = 0 := by linear_combination 1 / 2 * (-h125 + h146 - h234 + h356)
  have s14 : a 1 4 + a 4 1 = 0 := by linear_combination 1 / 2 * (h015 - h034 - h136 + h456)
  have s15 : a 1 5 + a 5 1 = 0 := by linear_combination 1 / 2 * (-h014 - h035 + h123 + h245)
  have s16 : a 1 6 + a 6 1 = 0 := by linear_combination 1 / 2 * (-h012 - h036 + h134 + h246)
  have s22 : a 2 2 + a 2 2 = 0 := by
    linear_combination 2 / 3 * (h026 + h124 + h235) - 1 / 3 * (h013 + h045 + h156 + h346)
  have s23 : a 2 3 + a 3 2 = 0 := by linear_combination 1 / 2 * (h012 + h036 + h134 + h246)
  have s24 : a 2 4 + a 4 2 = 0 := by linear_combination 1 / 2 * (h025 + h046 - h236 - h345)
  have s25 : a 2 5 + a 5 2 = 0 := by linear_combination 1 / 2 * (-h024 + h056 + h126 - h145)
  have s26 : a 2 6 + a 6 2 = 0 := by linear_combination 1 / 2 * (-h125 - h146 + h234 + h356)
  have s33 : a 3 3 + a 3 3 = 0 := by
    linear_combination 2 / 3 * (h013 + h235 + h346) - 1 / 3 * (h026 + h045 + h124 + h156)
  have s34 : a 3 4 + a 4 3 = 0 := by linear_combination 1 / 2 * (h014 + h035 + h123 + h245)
  have s35 : a 3 5 + a 5 3 = 0 := by linear_combination 1 / 2 * (h015 - h034 + h136 - h456)
  have s36 : a 3 6 + a 6 3 = 0 := by linear_combination 1 / 2 * (h016 + h023 - h135 - h256)
  have s44 : a 4 4 + a 4 4 = 0 := by
    linear_combination 2 / 3 * (h045 + h124 + h346) - 1 / 3 * (h013 + h026 + h156 + h235)
  have s45 : a 4 5 + a 5 4 = 0 := by linear_combination 1 / 2 * (h125 + h146 + h234 + h356)
  have s46 : a 4 6 + a 6 4 = 0 := by linear_combination 1 / 2 * (h024 - h056 + h126 - h145)
  have s55 : a 5 5 + a 5 5 = 0 := by
    linear_combination 2 / 3 * (h045 + h156 + h235) - 1 / 3 * (h013 + h026 + h124 + h346)
  have s56 : a 5 6 + a 6 5 = 0 := by linear_combination 1 / 2 * (h025 + h046 + h236 + h345)
  have s66 : a 6 6 + a 6 6 = 0 := by
    linear_combination 2 / 3 * (h026 + h156 + h346) - 1 / 3 * (h013 + h045 + h124 + h235)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | assumption
    | rwa [add_comm]

section OneChunk

variable {X : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)}

lemma derivation_skew (h : ∀ u v w, phi (X u) v w + phi u (X v) w + phi u v (X w) = 0)
    (u v : Fin 7 → ℝ) : X u ⬝ᵥ v = -(u ⬝ᵥ X v) := by
  set M := LinearMap.toMatrix' (X : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ)) with hM
  have hXM : ∀ u, X u = M *ᵥ u := fun u => by
    rw [hM, ← toLin'_apply, toLin'_toMatrix']; rfl
  have h1 : Mᵀ = -M := by
    ext i j
    have := skew_of_derivation (a := M) (fun i j k => by
      have := h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
      simp only [hXM, mulVec_single_one] at this
      exact this) i j
    rw [transpose_apply, Matrix.neg_apply]; linarith
  rw [hXM, hXM, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h1, neg_mulVec,
    neg_dotProduct, dotProduct_comm]

/-- `X(u × v) = Xu × v + u × Xv`. -/
lemma derivation_cross (h : ∀ u v w, phi (X u) v w + phi u (X v) w + phi u v (X w) = 0)
    (u v : Fin 7 → ℝ) : X (cross7 u v) = cross7 (X u) v + cross7 u (X v) := by
  refine dotProduct_eq _ _ fun w => ?_
  have h1 := h u v w
  simp only [phi_eq_cross7] at h1
  rw [derivation_skew h, add_dotProduct]
  linarith

/-- A skew map of `ℝ⁷` has a unit vector in its kernel. -/
lemma exists_unit_ker (h : ∀ u v, X u ⬝ᵥ v = -(u ⬝ᵥ X v)) :
    ∃ n : Fin 7 → ℝ, n ⬝ᵥ n = 1 ∧ X n = 0 := by
  set M := LinearMap.toMatrix' (X : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ)) with hM
  have hXM : ∀ u, X u = M *ᵥ u := fun u => by
    rw [hM, ← toLin'_apply, toLin'_toMatrix']; rfl
  have h1 : Mᵀ = -M := by
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    simp only [hXM, mulVec_single_one, dotProduct_single_one, single_one_dotProduct,
      col_apply] at this
    rw [transpose_apply, Matrix.neg_apply]; exact this
  have h2 : M.det = 0 := by
    have := det_transpose M
    rw [h1, det_neg, Fintype.card_fin] at this
    linarith
  obtain ⟨v, hv, h3⟩ := exists_mulVec_eq_zero_iff.2 h2
  have hv' : 0 < v ⬝ᵥ v := by
    have h4 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact lt_of_le_of_ne h4 (Ne.symm fun h5 => hv (dotProduct_self_eq_zero.1 h5))
  refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ?_, by rw [map_smul, hXM, h3, smul_zero]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hv'.le, inv_mul_cancel₀ hv'.ne']

/-- A symmetric map has a unit eigenvector in every nonzero invariant subspace. -/
lemma exists_unit_eigenvector {n : ℕ} (S : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hS : ∀ u v, S u ⬝ᵥ v = u ⬝ᵥ S v) (W : Submodule ℝ (Fin n → ℝ)) (hW : ∀ w ∈ W, S w ∈ W)
    (hne : ∃ w ∈ W, w ≠ 0) : ∃ v ∈ W, v ⬝ᵥ v = 1 ∧ ∃ μ : ℝ, S v = μ • v := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hin : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = e x ⬝ᵥ e y := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  set S' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.symm.toLinearMap ∘ₗ S ∘ₗ e.toLinearMap with hS'
  have eS : ∀ x, e (S' x) = S (e x) := fun x => by simp [hS']
  set W' := W.comap e.toLinearMap
  have hsym : S'.IsSymmetric := fun x y => by rw [hin, hin, eS, eS, hS]
  have hinv : ∀ x ∈ W', S' x ∈ W' := fun x hx => by
    change e (S' x) ∈ W
    rw [eS]; exact hW _ hx
  have hsym' := hsym.restrict_invariant hinv
  obtain ⟨w, hw, hw0⟩ := hne
  have : Nontrivial W' := ⟨⟨⟨e.symm w, by change e (e.symm w) ∈ W; simpa⟩, 0, fun h => hw0 (by
    have := congrArg (fun x : W' => e x.1) h
    simpa using this)⟩⟩
  obtain ⟨μ, x, hx⟩ : ∃ μ : ℝ, ∃ x, Module.End.HasEigenvector (S'.restrict hinv) μ x :=
    ⟨_, hsym'.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector⟩
  have h1 := hx.apply_eq_smul
  have h0 : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have h2 := congrArg (fun x : W' => e x.1) h1
  simp only [LinearMap.coe_restrict_apply, Submodule.coe_smul, map_smul, eS] at h2
  have h3 : 0 < e x.1 ⬝ᵥ e x.1 := by
    rw [← hin]; exact real_inner_self_pos.2 h0
  refine ⟨(√(e x.1 ⬝ᵥ e x.1))⁻¹ • e x.1, W.smul_mem _ x.2, ?_, μ, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h3.le, inv_mul_cancel₀ h3.ne']
  · rw [map_smul, h2, smul_comm]

/-! ### The torus of a derivation -/

/-- Fewer than seven vectors of `ℝ⁷` have a common nonzero orthogonal vector. -/
lemma exists_orthogonal {k : ℕ} (hk : k < 7) (a : Fin k → Fin 7 → ℝ) :
    ∃ v : Fin 7 → ℝ, v ≠ 0 ∧ ∀ i, a i ⬝ᵥ v = 0 := by
  have h : LinearMap.ker (Matrix.of a).mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨v, h0, fun i => congrFun (LinearMap.mem_ker.1 hv) i⟩

/-- The generator of the rotation of the three planes at the rates `ρ₁`, `ρ₂`, `ρ₃`. -/
def gen7 (ρ : Fin 3 → ℝ) (v : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![0, -ρ 0 * v 3, -ρ 1 * v 6, ρ 0 * v 1, -ρ 2 * v 5, ρ 2 * v 4, ρ 1 * v 2]

lemma hasDerivAt_torus7 (ρ : Fin 3 → ℝ) (w : Fin 7 → ℝ) (t : ℝ) (i : Fin 7) :
    HasDerivAt (fun t => (torus7 (fun k => ρ k * t) *ᵥ w) i)
      (gen7 ρ (torus7 (fun k => ρ k * t) *ᵥ w) i) t := by
  have hlin : ∀ k, HasDerivAt (fun s : ℝ => ρ k * s) (ρ k * 1) t := fun k =>
    (hasDerivAt_id t).const_mul (ρ k)
  have hc : ∀ k, HasDerivAt (fun s => Real.cos (ρ k * s)) (-Real.sin (ρ k * t) * (ρ k * 1)) t :=
    fun k => (hlin k).cos
  have hs : ∀ k, HasDerivAt (fun s => Real.sin (ρ k * s)) (Real.cos (ρ k * t) * (ρ k * 1)) t :=
    fun k => (hlin k).sin
  have h1 : ∀ k a b, HasDerivAt (fun s => Real.cos (ρ k * s) * a - Real.sin (ρ k * s) * b)
      (-ρ k * (Real.sin (ρ k * t) * a + Real.cos (ρ k * t) * b)) t := fun k a b => by
    convert ((hc k).mul_const a).sub ((hs k).mul_const b) using 1; ring
  have h2 : ∀ k a b, HasDerivAt (fun s => Real.sin (ρ k * s) * a + Real.cos (ρ k * s) * b)
      (ρ k * (Real.cos (ρ k * t) * a - Real.sin (ρ k * t) * b)) t := fun k a b => by
    convert ((hs k).mul_const a).add ((hc k).mul_const b) using 1; ring
  simp only [torus7_mulVec, gen7]
  fin_cases i
  exacts [hasDerivAt_const _ _, h1 0 _ _, h1 1 _ _, h2 0 _ _, h1 2 _ _, h2 2 _ _, h2 1 _ _]

/-- One chunk: a derivation `X` of `φ` is the generator of a rotation of three planes, in a basis
that is the image of the standard one under an element of `G₂`. -/
theorem exists_conj_torus7 (h : ∀ u v w, phi (X u) v w + phi u (X v) w + phi u v (X w) = 0) :
    ∃ P ∈ G2, ∃ ρ : Fin 3 → ℝ, ρ 0 + ρ 1 + ρ 2 = 0 ∧ ∀ t u,
      exp (t • X) u = P.1 *ᵥ (torus7 (fun k => ρ k * t) *ᵥ (P⁻¹.1 *ᵥ u)) := by
  have hsk := derivation_skew h
  obtain ⟨n, hn, hXn⟩ := exists_unit_ker hsk
  have hXc : ∀ v, X (cross7 n v) = cross7 n (X v) := fun v => by
    rw [derivation_cross h, hXn, cross7_zero_left, zero_add]
  have hnX : ∀ v, n ⬝ᵥ X v = 0 := fun v => by
    have := hsk n v
    rw [hXn, zero_dotProduct] at this; linarith
  -- the symmetric map `v ↦ n × X v`
  set S : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := crossL n ∘ₗ (X : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ))
  have hSv : ∀ v, S v = cross7 n (X v) := fun v => rfl
  have hS : ∀ u v, S u ⬝ᵥ v = u ⬝ᵥ S v := fun u v => by
    have h1 := h n u v
    rw [hXn, phi_eq_cross7, phi_eq_cross7, phi_eq_cross7, cross7_zero_left, zero_dotProduct,
      zero_add] at h1
    have h2 : cross7 n u ⬝ᵥ X v = -(cross7 n (X v) ⬝ᵥ u) := by
      rw [cross7_dot_cyclic n u, cross7_anti (X v) u, neg_dotProduct, cross7_dot_cyclic n (X v)]
    rw [hSv, hSv, dotProduct_comm u]; linarith
  have hnS : ∀ v, n ⬝ᵥ S v = 0 := fun v => by rw [dotProduct_comm, hSv, cross7_dot_left]
  have hSX : ∀ {v : Fin 7 → ℝ} {μ : ℝ}, S v = μ • v → X v = (-μ) • cross7 n v := by
    intro v μ hv
    have h1 : cross7 n (S v) = μ • cross7 n v := by
      rw [hv]; exact map_smul (crossL n) μ v
    rw [hSv, cross7_cross7, hnX, hn] at h1
    linear_combination (norm := module) -h1
  have hinvariant : ∀ {k : ℕ} (a : Fin k → Fin 7 → ℝ) (b : Fin k → ℝ),
      (∀ i, S (a i) = b i • a i) → ∀ v, (∀ i, a i ⬝ᵥ v = 0) → ∀ i, a i ⬝ᵥ S v = 0 :=
    fun a b hab v hv i => by rw [← hS, hab, smul_dotProduct, hv, smul_zero]
  have key : ∀ {k : ℕ} (_ : k < 7) (a : Fin k → Fin 7 → ℝ) (b : Fin k → ℝ),
      (∀ i, S (a i) = b i • a i) →
      ∃ v, (∀ i, a i ⬝ᵥ v = 0) ∧ v ⬝ᵥ v = 1 ∧ ∃ μ : ℝ, S v = μ • v := fun hk a b hab => by
    let W : Submodule ℝ (Fin 7 → ℝ) := LinearMap.ker (Matrix.of a).mulVecLin
    have hW : ∀ v, v ∈ W ↔ ∀ i, a i ⬝ᵥ v = 0 := fun v =>
      ⟨fun hv i => congrFun (LinearMap.mem_ker.1 hv) i, fun hv => LinearMap.mem_ker.2 (funext hv)⟩
    obtain ⟨w, hw, hw'⟩ := exists_orthogonal hk a
    obtain ⟨v, hv, h1, h2⟩ := exists_unit_eigenvector S hS W
      (fun v hv => (hW _).2 (hinvariant a b hab v ((hW v).1 hv))) ⟨w, (hW w).2 hw', hw⟩
    exact ⟨v, (hW v).1 hv, h1, h2⟩
  have hSn : S n = (0 : ℝ) • n := by rw [hSv, hXn, cross7_zero_right, zero_smul]
  obtain ⟨a, ha', ha, μ, hμ⟩ := key (k := 1) (by norm_num) ![n] ![0] fun i => by
    fin_cases i; exact hSn
  have hna : n ⬝ᵥ a = 0 := ha' 0
  have hSna : S (cross7 n a) = μ • cross7 n a := by
    rw [hSv, hXc, ← hSv, hμ]; exact map_smul (crossL n) μ a
  obtain ⟨b, hb', hb, ν, hν⟩ := key (k := 3) (by norm_num) ![n, a, cross7 n a] ![0, μ, μ]
    fun i => by
      fin_cases i
      exacts [hSn, hμ, hSna]
  have hnb : n ⬝ᵥ b = 0 := hb' 0
  have hab : a ⬝ᵥ b = 0 := hb' 1
  have hnab : cross7 n a ⬝ᵥ b = 0 := hb' 2
  obtain ⟨P, hP, hPf⟩ := exists_G2_frame hn ha hb hna hnb hab hnab
  have hf := (isFrame7_frame7 hn ha hb hna hnb hab hnab).1
  refine ⟨P, hP, ![-μ, -ν, μ + ν], by simp only [cons_val]; ring, fun t u => ?_⟩
  set ρ : Fin 3 → ℝ := ![-μ, -ν, μ + ν] with hρ
  -- the action of `X` on the frame
  have hXa := hSX hμ
  have hXb := hSX hν
  have f3 : ∀ {v : Fin 7 → ℝ} {r : ℝ}, X v = r • cross7 n v → n ⬝ᵥ v = 0 →
      X (cross7 n v) = (-r) • v := fun {v r} hv hnv => by
      have : cross7 n (r • cross7 n v) = r • cross7 n (cross7 n v) := map_smul (crossL n) r _
      rw [hXc, hv, this, cross7_cross7, hnv, hn]; module
  have p2 : cross7 b (cross7 n a) = cross7 n (cross7 a b) := (hf 2).1
  have p5 : cross7 (cross7 n b) a = cross7 n (cross7 a b) := (hf 5).2.1
  have hnc : n ⬝ᵥ cross7 a b = 0 := by rw [dotProduct_comm, ← cross7_dot_cyclic, hnab]
  have hXc' : X (cross7 a b) = (μ + ν) • cross7 n (cross7 a b) := by
    have e1 : cross7 ((-μ) • cross7 n a) b = (-μ) • cross7 (cross7 n a) b := by
      simp only [← crossL_apply, map_smul, LinearMap.smul_apply]
    have e2 : cross7 a ((-ν) • cross7 n b) = (-ν) • cross7 a (cross7 n b) :=
      map_smul (crossL a) _ _
    rw [derivation_cross h, hXa, hXb, e1, e2, cross7_anti b, cross7_anti (cross7 n b) a, p2, p5]
    module
  have hX : ∀ v : Fin 7 → ℝ, X (P.1 *ᵥ v) = P.1 *ᵥ gen7 ρ v := fun v => by
    rw [hPf, hPf]
    simp only [Fin.sum_univ_seven, map_add, map_smul, frame7, gen7, hρ, cons_val, hXn, hXa, hXb,
      f3 hXa hna, f3 hXb hnb, hXc', f3 hXc' hnc]
    module
  have hd : ∀ t, HasDerivAt
      (fun t => P.1 *ᵥ (torus7 (fun k => ρ k * t) *ᵥ (P⁻¹.1 *ᵥ u)))
      (X (P.1 *ᵥ (torus7 (fun k => ρ k * t) *ᵥ (P⁻¹.1 *ᵥ u)))) t := fun t => by
    rw [hX]
    simp only [hPf]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_torus7 ρ (P⁻¹.1 *ᵥ u) t i).smul_const _
  have h4 := eq_exp_apply hd t
  rw [h4]
  have h0 : (fun k => ρ k * 0) = (0 : Fin 3 → ℝ) := by ext k; simp
  rw [h0, torus7_zero_angle, one_mulVec, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mulVec]

end OneChunk

/-! ### Proposition 3.3(b) -/

variable {m : ℕ}

/-- The one-parameter group that rotates, on the chunk `c`, the images under `P_c` of the planes
`(e₁, e₃)`, `(e₂, e₆)`, `(e₄, e₅)` at the rates `ρ_c 1`, `ρ_c 2`, `ρ_c 3`, and fixes `P_c e₀`. -/
noncomputable def torusGroup (P : Fin m → GL (Fin 7) ℝ) (ρ : Fin m → Fin 3 → ℝ) :
    OnePar (Chunked m 7) :=
  conjGroup P (fun c t => torus7 fun k => ρ c k * t)
    (fun c => by
      have h0 : (fun k => ρ c k * 0) = (0 : Fin 3 → ℝ) := by ext k; simp
      rw [h0, torus7_zero_angle])
    (fun c s t => by
      rw [← torus7_add]; congr 1; ext k; simp [mul_add])
    fun c => continuous_torus7.comp
      (continuous_pi fun k => continuous_const.mul continuous_id)

lemma torusGroup_apply (P : Fin m → GL (Fin 7) ℝ) (ρ : Fin m → Fin 3 → ℝ) (t : ℝ)
    (x : Chunked m 7) (c : Fin m) : torusGroup P ρ t x c =
      (P c).1 *ᵥ (torus7 (fun k => ρ c k * t) *ᵥ ((P c)⁻¹.1 *ᵥ x c)) :=
  conjGroup_apply ..

lemma torusGroup_bounded (P : Fin m → GL (Fin 7) ℝ) (ρ : Fin m → Fin 3 → ℝ) :
    BoundedMap (torusGroup P ρ) :=
  conjGroup_bounded _ _ _ _ _ fun _ _ => abs_torus7_le _

lemma torusGroup_stab {P : Fin m → GL (Fin 7) ℝ} {ρ : Fin m → Fin 3 → ℝ} (hP : ∀ c, P c ∈ G2)
    (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) (t : ℝ) :
    (torusGroup P ρ t, torusGroup P ρ t, torusGroup P ρ t) ∈ Stab (phiForm m) := by
  intro x y z
  simp only [chunkSum_apply, phiT_apply, torusGroup_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mem_G2.1 (hP c), phi_torus7 (by linear_combination t * hρ c),
    mem_G2.1 (G2.inv_mem (hP c))]

/-- **Proposition 3.3(b)**. Continuous position maps `A`, `B`, `C` for `∑_c φ_c` are relative and
bounded if and only if all three are the same map, and on each chunk this map is the conjugate, by
an element `P_c` of `G₂`, of the rotation of the planes `(e₁, e₃)`, `(e₂, e₆)`, `(e₄, e₅)` at rates
`ρ₁`, `ρ₂`, `ρ₃` with `ρ₁ + ρ₂ + ρ₃ = 0`, which fixes `e₀`. These rotations form a maximal torus of
`G₂`, see `torus7_centralizer`. -/
theorem phi_bounded_iff (A B C : OnePar (Chunked m 7)) :
    (IsRelative (phiForm m) A B C ∧ BoundedMap A ∧ BoundedMap B ∧ BoundedMap C) ↔
      ∃ (P : Fin m → GL (Fin 7) ℝ) (ρ : Fin m → Fin 3 → ℝ),
        (∀ c, P c ∈ G2) ∧ (∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) ∧
        A = torusGroup P ρ ∧ B = torusGroup P ρ ∧ C = torusGroup P ρ := by
  constructor
  · rintro ⟨hr, hA, hB, hC⟩
    obtain ⟨hABC, X, -, hX', hAX⟩ := bounded_relative isCrossForm_phi A B C hr hA hB hC
    choose P hP ρ hρ hE using fun c => exists_conj_torus7 (hX' c)
    have hA' : A = torusGroup P ρ := by
      ext1 t; ext1 x; funext c
      rw [hAX, hE, torusGroup_apply]
    refine ⟨P, ρ, hP, hρ, hA', ?_, ?_⟩
    · ext1 t; rw [(hABC t).1, hA']
    · ext1 t; rw [(hABC t).2, hA']
  · rintro ⟨P, ρ, hP, hρ, rfl, rfl, rfl⟩
    exact ⟨(relative_iff_stab _ _ _ _).2 (torusGroup_stab hP hρ), torusGroup_bounded P ρ,
      torusGroup_bounded P ρ, torusGroup_bounded P ρ⟩

/-- **Proposition 3.3(b)**, the seventh axis: a bounded relative map fixes the axis `P_c e₀` of
every chunk at all positions. -/
theorem phi_blind_axis (A B C : OnePar (Chunked m 7)) (hr : IsRelative (phiForm m) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) (c : Fin m) :
    ∃ n : Fin 7 → ℝ, n ≠ 0 ∧ ∀ t, A t (single c n) = single c n := by
  obtain ⟨P, ρ, -, -, rfl, -, -⟩ := (phi_bounded_iff A B C).1 ⟨hr, hA, hB, hC⟩
  refine ⟨(P c).1 *ᵥ Pi.single 0 1, fun h => ?_, fun t => ?_⟩
  · have h1 := congrArg ((P c)⁻¹.1 *ᵥ ·) h
    simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      mulVec_zero] at h1
    simpa using congrFun h1 0
  · funext d
    rw [torusGroup_apply]
    by_cases hd : d = c
    · subst hd
      rw [single_same, mulVec_mulVec (Pi.single 0 1), ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mulVec, torus7_mulVec]
      congr 1
      ext i; fin_cases i <;> simp
    · rw [single_ne hd]; simp

end RotationsNotOrientation
