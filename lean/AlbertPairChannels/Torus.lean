/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6.5: the maximal torus of `SU(3)`.

Every element of `SU(3)` is conjugate in `SU(3)` to a diagonal matrix, and the diagonal entries
can be put in any order. So a matrix `W` in `SU(3)` with the eigenvalues `w₁, w₂, w₃` (the roots of
its characteristic polynomial) is `V diag(w₁, w₂, w₃) V*` with `V` in `SU(3)`. The diagonal form of
a unitary matrix is taken from the library `RotationSeparation`.
-/
import AlbertPairChannels.ComplexCopy
import RotationSeparation.Unitary
import RotationSeparation.TwoPoints
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset
open Matrix
open scoped ComplexConjugate Quaternion

/-- The diagonal entries of an element of the diagonal torus of `SU(3)`. -/
def IsTor (w : Fin 3 → ℂ) : Prop := (∀ k, w k * conj (w k) = 1) ∧ w 0 * w 1 * w 2 = 1

/-- The diagonal element of `SU(3)`. -/
def dS (w : Fin 3 → ℂ) (h : IsTor w) : SU3 := ⟨diagonal w, by
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext h.1)
  · rw [det_diagonal, Fin.prod_univ_three, h.2]⟩

lemma dS_val (w : Fin 3 → ℂ) (h : IsTor w) : (dS w h : M3) = diagonal w := rfl

lemma IsTor.ne_zero {w : Fin 3 → ℂ} (h : IsTor w) (k : Fin 3) : w k ≠ 0 := fun h0 => by
  have := h.1 k; rw [h0, zero_mul] at this; exact zero_ne_one this

/-- A complex number of modulus one has a cube root of modulus one. -/
lemma exists_cbrt {z : ℂ} (hz : z * conj z = 1) : ∃ c : ℂ, c * conj c = 1 ∧ c ^ 3 = z := by
  have h1 : ‖z‖ = 1 := by
    have : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← hz, Complex.mul_conj']; push_cast; rfl
    have h2 : ‖z‖ ^ 2 = 1 := by exact_mod_cast this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h2
  refine ⟨Complex.exp ((z.arg / 3 : ℝ) * Complex.I), ?_, ?_⟩
  · rw [Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; norm_num
  · rw [← Complex.exp_nat_mul]
    have h2 := Complex.norm_mul_exp_arg_mul_I z
    rw [h1, Complex.ofReal_one, one_mul] at h2
    conv_rhs => rw [← h2]
    congr 1; push_cast; ring

/-- Every element of `SU(3)` is conjugate in `SU(3)` to a diagonal matrix. -/
theorem exists_diag_SU3 (W : SU3) : ∃ (V : SU3) (w : Fin 3 → ℂ) (h : IsTor w),
    W = V * dS w h * V⁻¹ := by
  have hinj : Function.Injective (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) := fun a b h => by
    have h1 := congrArg (fun q : ℍ[ℝ] => (q.re, q.imI)) h
    simp only [Quaternion.coe_ofComplex, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Prod.mk.injEq] at h1
    exact Complex.ext h1.1 h1.2
  obtain ⟨V', hV', θ, h1, -⟩ := adU_conj_diag (K := .C) (by decide)
    (isUn_C_iff.2 ⟨W, W.2.1, rfl⟩)
  obtain ⟨V, hV, rfl⟩ := isUn_C_iff.1 hV'
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℂ, w = fun j => ⟨Real.cos (θ j), Real.sin (θ j)⟩ := ⟨_, rfl⟩
  have h2 : (W : M3) = V * diagonal w * Vᴴ := by
    refine Matrix.ext fun i j => hinj ?_
    have h3 := congrFun (congrFun h1 i) j
    have h4 : (diagonal fun j => uq (θ j)) =
        (diagonal w).map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) := by
      rw [diagonal_map (map_zero _)]
      congr 1; funext j
      rw [hw]; rfl
    have h5 : (V.map fun z => (z : ℍ[ℝ]))ᴴ = Vᴴ.map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) := by
      refine Matrix.ext fun i j => ?_
      rw [conjTranspose_apply, map_apply, map_apply, conjTranspose_apply]
      ext <;> simp
    rw [h4, h5] at h3
    change _ = (V.map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) * _ * _ : M3H) i j at h3
    rw [← Matrix.map_mul, ← Matrix.map_mul] at h3
    exact h3
  have hw1 : ∀ k, w k * conj (w k) = 1 := fun k => by
    rw [hw, Complex.mul_conj, Complex.normSq_mk]
    norm_cast
    rw [← Real.cos_sq_add_sin_sq (θ k)]; ring
  have hVs : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  have hVs' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  have hdV : V.det * conj V.det = 1 := by
    have := congrArg Matrix.det hVs
    rwa [det_mul, det_conjTranspose, det_one] at this
  have hw2 : w 0 * w 1 * w 2 = 1 := by
    have := congrArg Matrix.det h2
    rw [det_mul, det_mul, det_conjTranspose, det_diagonal, Fin.prod_univ_three] at this
    have h3 : (W : M3).det = 1 := W.det_eq
    rw [h3] at this
    have h4 : star V.det = conj V.det := rfl
    rw [h4] at this
    linear_combination -(w 0 * w 1 * w 2) * hdV - this
  obtain ⟨c, hc, hc3⟩ := exists_cbrt (z := conj V.det)
    (by rw [Complex.conj_conj, mul_comm]; exact hdV)
  have hU : c • V ∈ specialUnitaryGroup (Fin 3) ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm, hVs]
      change (c * conj c) • _ = _
      rw [hc, one_smul]
    · rw [det_smul, Fintype.card_fin, hc3, mul_comm]; exact hdV
  refine ⟨⟨c • V, hU⟩, w, ⟨hw1, hw2⟩, Subtype.ext ?_⟩
  change (W : M3) = (c • V) * diagonal w * (c • V)ᴴ
  rw [conjTranspose_smul, smul_mul_assoc, smul_mul_smul_comm, h2]
  change _ = (c * conj c) • _
  rw [hc, one_smul]

/-- `w₁, w₂, w₃` are the eigenvalues of `W`: the roots of its characteristic polynomial. -/
def IsEig (W : SU3) (w : Fin 3 → ℂ) : Prop :=
  (W : M3).charpoly = ∏ k, (Polynomial.X - Polynomial.C (w k))

lemma isEig_conj (V : SU3) (w : Fin 3 → ℂ) (h : IsTor w) : IsEig (V * dS w h * V⁻¹) w := by
  have h1 : ((V * dS w h * V⁻¹ : SU3) : M3) = V * diagonal w * (V : M3)ᴴ := rfl
  rw [IsEig, h1, mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, V.star_mul, mul_one,
    charpoly_diagonal]

/-- The permutation matrix, with the sign that makes it an element of `SU(3)`. -/
noncomputable def permS (σ : Equiv.Perm (Fin 3)) : SU3 :=
  ⟨((σ.sign : ℤ) : ℂ) • σ.permMatrix ℂ, by
    have hs : (((σ.sign : ℤ) : ℂ)) * ((σ.sign : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> rw [h] <;> simp
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm, conjTranspose_permMatrix,
        ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
      have : star ((σ.sign : ℤ) : ℂ) = ((σ.sign : ℤ) : ℂ) := star_intCast _
      rw [this, hs, one_smul]
    · rw [det_smul, det_permutation, Fintype.card_fin, pow_succ, pow_two, hs, one_mul]; exact hs⟩

lemma permS_conj (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → ℂ) (h : IsTor w) :
    ((permS σ * dS w h * (permS σ)⁻¹ : SU3) : M3) = diagonal (w ∘ σ) := by
  have hs : (((σ.sign : ℤ) : ℂ)) * ((σ.sign : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> rw [h] <;> simp
  have h1 : ((permS σ * dS w h * (permS σ)⁻¹ : SU3) : M3) =
      (((σ.sign : ℤ) : ℂ) • σ.permMatrix ℂ) * diagonal w *
        (((σ.sign : ℤ) : ℂ) • σ.permMatrix ℂ)ᴴ := rfl
  rw [h1, conjTranspose_smul, smul_mul_assoc, smul_mul_smul_comm, conjTranspose_permMatrix]
  have : star ((σ.sign : ℤ) : ℂ) = ((σ.sign : ℤ) : ℂ) := star_intCast _
  have h2 : σ.permMatrix ℂ * diagonal w = diagonal (w ∘ σ) * σ.permMatrix ℂ := by
    ext i j
    rw [mul_diagonal, diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    by_cases hij : σ i = j
    · subst hij; simp [Equiv.toPEquiv]
    · have h3 : ¬ (j ∈ σ.toPEquiv i) := fun h => hij (by simpa [Equiv.toPEquiv] using h)
      rw [ite_eq_right h3, zero_mul, mul_zero]
  rw [this, hs, one_smul, h2, mul_assoc, ← permMatrix_mul, inv_mul_cancel, permMatrix_one,
    mul_one]

/-- Two families with the same characteristic polynomial differ by a permutation. -/
lemma exists_perm_of_prod_eq {w w' : Fin 3 → ℂ}
    (h : ∏ k, (Polynomial.X - Polynomial.C (w k)) = ∏ k, (Polynomial.X - Polynomial.C (w' k))) :
    ∃ σ : Equiv.Perm (Fin 3), w = w' ∘ σ := by
  classical
  have h1 : ∀ u : Fin 3 → ℂ, (∏ k, (Polynomial.X - Polynomial.C (u k))).roots =
      univ.val.map u := fun u => by
    have h2 := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map u)
    rwa [Multiset.map_map] at h2
  have h2 : univ.val.map w = univ.val.map w' := by rw [← h1, ← h1, h]
  have h3 : ∀ z, Fintype.card {k // w k = z} = Fintype.card {k // w' k = z} := fun z => by
    have h4 := congrArg (Multiset.count z) h2
    rw [Multiset.count_map, Multiset.count_map] at h4
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def]
    simpa only [Finset.filter_val, eq_comm] using h4
  let e : ∀ z, {k // w k = z} ≃ {k // w' k = z} := fun z => Fintype.equivOfCardEq (h3 z)
  refine ⟨(Equiv.sigmaFiberEquiv w).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv w')), funext fun k => ?_⟩
  exact (e (w k) ⟨k, rfl⟩).2.symm

/-- A matrix of `SU(3)` with the eigenvalues `w` is conjugate in `SU(3)` to `diag w`. -/
theorem IsEig.exists_conj {W : SU3} {w : Fin 3 → ℂ} (hw : IsEig W w) :
    ∃ (h : IsTor w) (V : SU3), W = V * dS w h * V⁻¹ := by
  obtain ⟨V, w', h', e⟩ := exists_diag_SU3 W
  have h1 := isEig_conj V w' h'
  rw [← e, IsEig, hw] at h1
  obtain ⟨σ, rfl⟩ := exists_perm_of_prod_eq h1
  have h2 := permS_conj σ w' h'
  have h : IsTor (w' ∘ σ) := by
    refine ⟨fun k => h'.1 _, ?_⟩
    have h3 : ((permS σ * dS w' h' * (permS σ)⁻¹ : SU3) : M3).det = 1 := SU3.det_eq _
    rwa [h2, det_diagonal, Fin.prod_univ_three] at h3
  have h4 : permS σ * dS w' h' * (permS σ)⁻¹ = dS (w' ∘ σ) h := Subtype.ext h2
  refine ⟨h, V * (permS σ)⁻¹, ?_⟩
  rw [← h4, e]; group

lemma IsEig.isTor {W : SU3} {w : Fin 3 → ℂ} (hw : IsEig W w) : IsTor w := hw.exists_conj.1

lemma exists_isEig (W : SU3) : ∃ w, IsTor w ∧ IsEig W w := by
  obtain ⟨V, w, h, e⟩ := exists_diag_SU3 W
  exact ⟨w, h, e ▸ isEig_conj V w h⟩

/-! ### Angles -/

/-- The point `(e^{2πi t₁}, e^{2πi t₂}, e^{2πi t₃})`. -/
noncomputable def tor (t : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun k => Complex.exp ((2 * Real.pi * t k : ℝ) * Complex.I)

lemma tor_mul_conj (t : Fin 3 → ℝ) (k : Fin 3) : tor t k * conj (tor t k) = 1 := by
  rw [tor, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; norm_num

lemma tor_prod (t : Fin 3 → ℝ) : tor t 0 * tor t 1 * tor t 2 =
    Complex.exp ((2 * Real.pi * (t 0 + t 1 + t 2) : ℝ) * Complex.I) := by
  simp only [tor]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `e^{2πi r} = 1` exactly for the integers `r`. -/
lemma exp_eq_one_iff_int (r : ℝ) :
    Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) = 1 ↔ ∃ n : ℤ, r = n := by
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  constructor
  · intro h
    have h1 : ((2 * Real.pi * r : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [h]; push_cast; ring
    have h2 : 2 * Real.pi * r = n * (2 * Real.pi) := by exact_mod_cast h1
    have h3 : 2 * Real.pi ≠ 0 := by positivity
    apply mul_left_cancel₀ h3
    rw [h2]; ring
  · rintro rfl; push_cast; ring

lemma isTor_tor_iff (t : Fin 3 → ℝ) : IsTor (tor t) ↔ ∃ n : ℤ, t 0 + t 1 + t 2 = n := by
  rw [IsTor, tor_prod, exp_eq_one_iff_int]
  exact ⟨fun h => h.2, fun h => ⟨tor_mul_conj t, h⟩⟩

/-- The angles of a point of the torus can be chosen with sum zero. -/
lemma IsTor.exists_angles {w : Fin 3 → ℂ} (h : IsTor w) :
    ∃ t : Fin 3 → ℝ, t 0 + t 1 + t 2 = 0 ∧ w = tor t := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have h1 : ∀ k, w k = Complex.exp ((2 * Real.pi * ((w k).arg / (2 * Real.pi)) : ℝ) *
      Complex.I) := fun k => by
    have h2 : ‖w k‖ = 1 := by
      have : ((‖w k‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← h.1 k, Complex.mul_conj']; push_cast; rfl
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)
    have h3 := Complex.norm_mul_exp_arg_mul_I (w k)
    rw [h2, Complex.ofReal_one, one_mul] at h3
    rw [mul_div_cancel₀ _ hp, h3]
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, u = fun k => (w k).arg / (2 * Real.pi) := ⟨_, rfl⟩
  have h2 : w = tor u := funext fun k => by rw [h1 k, hu]; rfl
  obtain ⟨n, hn⟩ := (isTor_tor_iff u).1 (h2 ▸ h)
  refine ⟨![u 0, u 1, u 2 - n], ?_, ?_⟩
  · change u 0 + u 1 + (u 2 - n) = 0
    linarith
  · rw [h2]
    funext k
    fin_cases k
    · rfl
    · rfl
    · change Complex.exp _ = Complex.exp ((2 * Real.pi * (u 2 - n) : ℝ) * Complex.I)
      have h3 := (exp_eq_one_iff_int (n : ℝ)).2 ⟨n, rfl⟩
      have h4 : ((2 * Real.pi * (u 2 - n) : ℝ) : ℂ) * Complex.I =
          (2 * Real.pi * u 2 : ℝ) * Complex.I - (2 * Real.pi * (n : ℝ) : ℝ) * Complex.I := by
        push_cast; ring
      rw [h4, Complex.exp_sub, h3, div_one]
      rfl

/-- `SU(3)` is path connected: `V diag(e^{2πi s t}) V*`, `0 ≤ s ≤ 1`, is a path from `1`. -/
theorem pathConnected_SU3 : PathConnectedSpace SU3 := by
  have h : ∀ W : SU3, Joined 1 W := fun W => by
    obtain ⟨V, w, h, rfl⟩ := exists_diag_SU3 W
    obtain ⟨t, ht, rfl⟩ := h.exists_angles
    have h1 : ∀ s : ℝ, IsTor (tor (s • t)) := fun s => (isTor_tor_iff _).2 ⟨0, by
      change s * t 0 + s * t 1 + s * t 2 = _
      rw [← mul_add, ← mul_add, ht]; simp⟩
    have hc : Continuous fun s : unitInterval => V * dS (tor ((s : ℝ) • t)) (h1 s) * V⁻¹ := by
      refine (continuous_const.mul (Continuous.subtype_mk ?_ _)).mul continuous_const
      refine Continuous.matrix_diagonal (continuous_pi fun k => ?_)
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_subtype_val.smul continuous_const))).mul continuous_const)
    refine ⟨⟨⟨_, hc⟩, ?_, ?_⟩⟩
    · have h2 : dS (tor ((0 : ℝ) • t)) (h1 0) = 1 := Subtype.ext (by
        rw [dS_val, zero_smul]
        change diagonal (fun k => Complex.exp _) = (1 : M3)
        simp)
      change V * dS (tor ((0 : ℝ) • t)) (h1 0) * V⁻¹ = 1
      rw [h2]; group
    · change V * dS (tor ((1 : ℝ) • t)) (h1 1) * V⁻¹ = _
      congr 2
      exact Subtype.ext (by rw [dS_val, dS_val, one_smul])
  exact ⟨⟨1⟩, fun a b => (h a).symm.trans (h b)⟩

end AlbertPairChannels
