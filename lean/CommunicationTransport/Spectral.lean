/-
"Beyond the Communication Map", the spectral idempotents of a symmetric matrix.

`spec q` is the finite set of eigenvalues of `q`, and `specProj q γ` is the spectral idempotent of
the eigenvalue `γ`, the coarse idempotent `E_a` of Theorem 4.1(b): the function that is `1` at `γ`
and `0` elsewhere, applied to `q`. No eigenbasis is chosen. For computations the file also gives the
functional calculus in a diagonalizing orthogonal matrix.
-/
import CommunicationTransport.SquareRoot
import Mathlib.LinearAlgebra.Lagrange

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {q K U : Matrix n n ℝ}

/-! ### The functional calculus in a frame -/

lemma spectrum_frame (hU : Uᵀ * U = 1) (d : n → ℝ) :
    spectrum ℝ (U * diagonal d * Uᵀ) = Set.range d := by
  obtain ⟨u, rfl⟩ : IsUnit U := IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 hU)
  have hinv : (u : Matrix n n ℝ)ᵀ = ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := by
    rw [← Units.mul_right_inj u, mul_eq_one_comm.1 hU, Units.mul_inv]
  rw [hinv, spectrum.units_conjugate, spectrum_diagonal]

/-- In an orthonormal frame, a function of a matrix is taken on the diagonal entries. -/
lemma cfc_frame (hU : Uᵀ * U = 1) (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (U * diagonal d * Uᵀ) = U * diagonal (fun i => f (d i)) * Uᵀ := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hsa : IsSelfAdjoint (U * diagonal d * Uᵀ) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.mul_assoc]
  have key : ∀ p : Polynomial ℝ, Polynomial.aeval (U * diagonal d * Uᵀ) p =
      U * diagonal (fun i => p.eval (d i)) * Uᵀ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add, hp, hr, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      simp
    | monomial k a =>
      rw [Polynomial.aeval_monomial]
      have hpow : ∀ k : ℕ, (U * diagonal d * Uᵀ) ^ k = U * diagonal (fun i => d i ^ k) * Uᵀ := by
        intro k
        induction k with
        | zero => simp [hU']
        | succ k ih =>
          rw [pow_succ, ih]
          calc U * diagonal (fun i => d i ^ k) * Uᵀ * (U * diagonal d * Uᵀ)
              = U * diagonal (fun i => d i ^ k) * (Uᵀ * U) * diagonal d * Uᵀ := by
                simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
                simp [pow_succ]
      rw [hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
        ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases h : i = j <;> simp [diagonal, h]
  set p := Lagrange.interpolate (univ.image d) id f
  have h1 : ∀ i, p.eval (d i) = f (d i) := fun i =>
    Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn
      (mem_image_of_mem d (mem_univ i))
  have h2 : cfc f (U * diagonal d * Uᵀ) = cfc p.eval (U * diagonal d * Uᵀ) := by
    refine cfc_congr fun x hx => ?_
    rw [spectrum_frame hU] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h1 i).symm
  rw [h2, cfc_polynomial p _ hsa, key]
  simp only [h1]

/-- The spectral theorem: a symmetric matrix is diagonal in some orthonormal frame. -/
lemma exists_frame (hq : qᵀ = q) : ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ * U = 1 ∧
    q = U * diagonal d * Uᵀ := by
  have hq' : q.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  refine ⟨hq'.eigenvectorUnitary, hq'.eigenvalues, ?_, ?_⟩
  · have := (mem_unitaryGroup_iff').1 hq'.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have h := hq'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    exact h

lemma frame_mul (hU : Uᵀ * U = 1) (c d : n → ℝ) :
    U * diagonal c * Uᵀ * (U * diagonal d * Uᵀ) = U * diagonal (fun i => c i * d i) * Uᵀ := by
  calc U * diagonal c * Uᵀ * (U * diagonal d * Uᵀ)
      = U * diagonal c * (Uᵀ * U) * diagonal d * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

lemma frame_transpose (d : n → ℝ) : (U * diagonal d * Uᵀ)ᵀ = U * diagonal d * Uᵀ := by
  simp [Matrix.mul_assoc]

lemma smul_frame (c : ℝ) (d : n → ℝ) :
    c • (U * diagonal d * Uᵀ) = U * diagonal (fun i => c * d i) * Uᵀ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl

lemma frame_zero : U * diagonal (fun _ => (0 : ℝ)) * Uᵀ = 0 := by simp

/-! ### Spectral idempotents -/

/-- The finite set of eigenvalues of a real matrix. -/
noncomputable def spec (q : Matrix n n ℝ) : Finset ℝ := (finite_real_spectrum (A := q)).toFinset

lemma mem_spec {x : ℝ} : x ∈ spec q ↔ x ∈ spectrum ℝ q := by simp [spec]

lemma spec_frame (hU : Uᵀ * U = 1) (d : n → ℝ) : spec (U * diagonal d * Uᵀ) = univ.image d := by
  ext x; simp [mem_spec, spectrum_frame hU]

/-- The spectral idempotent of the symmetric matrix `q` for the value `γ`: the orthogonal projector
onto the eigenspace. It is `0` if `γ` is not an eigenvalue. -/
noncomputable def specProj (q : Matrix n n ℝ) (γ : ℝ) : Matrix n n ℝ :=
  cfc (fun x : ℝ => if x = γ then 1 else 0) q

lemma specProj_frame (hU : Uᵀ * U = 1) (d : n → ℝ) (γ : ℝ) :
    specProj (U * diagonal d * Uᵀ) γ = U * diagonal (fun i => if d i = γ then 1 else 0) * Uᵀ :=
  cfc_frame hU _ d

lemma specProj_transpose (hq : qᵀ = q) (γ : ℝ) : (specProj q γ)ᵀ = specProj q γ := by
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hq
  rw [specProj_frame hU, frame_transpose]

lemma specProj_mul_self (hq : qᵀ = q) (γ : ℝ) : specProj q γ * specProj q γ = specProj q γ := by
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hq
  rw [specProj_frame hU, frame_mul hU]
  simp only [mul_ite, mul_one, mul_zero]
  congr 3 with i
  by_cases h : d i = γ <;> simp [h]

lemma specProj_mul_of_ne (hq : qᵀ = q) {a b : ℝ} (h : a ≠ b) : specProj q a * specProj q b = 0 := by
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hq
  rw [specProj_frame hU, specProj_frame hU, frame_mul hU]
  have : (fun i => (if d i = a then (1 : ℝ) else 0) * if d i = b then 1 else 0) = fun _ => 0 := by
    ext i
    by_cases h1 : d i = a
    · simp [h1, h]
    · simp [h1]
  rw [this, frame_zero]

/-- Every function of `q` is a combination of the spectral idempotents. -/
lemma cfc_eq_sum (hq : qᵀ = q) (f : ℝ → ℝ) : cfc f q = ∑ γ ∈ spec q, f γ • specProj q γ := by
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hq
  rw [cfc_frame hU, spec_frame hU]
  simp_rw [specProj_frame hU, smul_frame]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The spectral idempotents of `q` sum to the unit. -/
lemma sum_specProj (hq : qᵀ = q) : ∑ γ ∈ spec q, specProj q γ = 1 := by
  have h := cfc_eq_sum hq (fun _ => 1)
  simp only [one_smul] at h
  rw [← h]
  exact cfc_const_one ℝ q hq

/-- `q = ∑ γ E_γ`. -/
lemma sum_smul_specProj (hq : qᵀ = q) : ∑ γ ∈ spec q, γ • specProj q γ = q := by
  rw [← cfc_eq_sum hq (fun x => x)]
  exact cfc_id' ℝ q hq

lemma mul_specProj (hq : qᵀ = q) (γ : ℝ) : q * specProj q γ = γ • specProj q γ := by
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hq
  rw [specProj_frame hU, frame_mul hU, smul_frame]
  congr 3 with i
  by_cases h : d i = γ <;> simp [h]

lemma specProj_mul (hq : qᵀ = q) (γ : ℝ) : specProj q γ * q = γ • specProj q γ := by
  have h := congrArg transpose (mul_specProj hq γ)
  rwa [transpose_mul, transpose_smul, specProj_transpose hq, hq] at h

lemma specProj_eq_zero_iff (hq : qᵀ = q) (γ : ℝ) : specProj q γ = 0 ↔ γ ∉ spec q := by
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hq
  rw [specProj_frame hU, spec_frame hU]
  constructor
  · intro h hγ
    obtain ⟨i, -, hi⟩ := mem_image.1 hγ
    have h1 : Uᵀ * (U * diagonal (fun i => if d i = γ then (1 : ℝ) else 0) * Uᵀ) * U =
        diagonal (fun i => if d i = γ then (1 : ℝ) else 0) := by
      calc _ = (Uᵀ * U) * diagonal (fun i => if d i = γ then (1 : ℝ) else 0) * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    rw [h] at h1
    have h2 := congrFun (congrFun h1 i) i
    simp [hi] at h2
  · intro h
    have : (fun i => if d i = γ then (1 : ℝ) else 0) = fun _ => 0 := by
      ext i
      exact ite_eq_right fun h' => h (mem_image.2 ⟨i, mem_univ i, h'⟩)
    rw [this, frame_zero]

/-- The image of `E_γ` is the eigenspace of `γ`. -/
lemma specProj_mulVec_eq_iff (hq : qᵀ = q) (γ : ℝ) (v : n → ℝ) :
    specProj q γ *ᵥ v = v ↔ q *ᵥ v = γ • v := by
  constructor
  · intro h
    rw [← h, mulVec_mulVec, mul_specProj hq, smul_mulVec]
  · intro h
    have h1 : ∀ x ≠ γ, specProj q x *ᵥ v = 0 := by
      intro x hx
      have h2 : specProj q x *ᵥ (q *ᵥ v) = x • specProj q x *ᵥ v := by
        rw [mulVec_mulVec, specProj_mul hq, smul_mulVec]
      rw [h, mulVec_smul] at h2
      have h3 : (γ - x) • specProj q x *ᵥ v = 0 := by rw [sub_smul, h2, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hx.symm)
    have h4 : (1 : Matrix n n ℝ) *ᵥ v = specProj q γ *ᵥ v := by
      rw [← sum_specProj hq, Matrix.sum_mulVec]
      by_cases hγ : γ ∈ spec q
      · exact sum_eq_single_of_mem γ hγ fun x _ hx => h1 x hx
      · have h0 := (specProj_eq_zero_iff hq γ).2 hγ
        rw [h0, zero_mulVec]
        exact sum_eq_zero fun x hx => h1 x fun h => hγ (h ▸ hx)
    rw [← h4, one_mulVec]

lemma commute_specProj (h : Commute q K) (γ : ℝ) : Commute (specProj q γ) K :=
  h.cfc_real _

/-- The decomposition of a matrix into its blocks for the spectral idempotents of `q`. -/
lemma sum_blocks (hq : qᵀ = q) (K : Matrix n n ℝ) :
    ∑ a ∈ spec q, ∑ b ∈ spec q, specProj q a * K * specProj q b = K := by
  simp_rw [← Matrix.mul_sum, sum_specProj hq, Matrix.mul_one, ← Matrix.sum_mul, sum_specProj hq,
    Matrix.one_mul]

/-- `K` commutes with `q` exactly when its off-diagonal blocks for the spectral idempotents of `q`
vanish. -/
theorem commute_iff_blocks (hq : qᵀ = q) :
    Commute q K ↔ ∀ a ∈ spec q, ∀ b ∈ spec q, a ≠ b → specProj q a * K * specProj q b = 0 := by
  constructor
  · intro h a _ b _ hab
    rw [(commute_specProj h a).eq, Matrix.mul_assoc, specProj_mul_of_ne hq hab, Matrix.mul_zero]
  · intro h
    have h1 : K = ∑ a ∈ spec q, specProj q a * K * specProj q a := by
      conv_lhs => rw [← sum_blocks hq K]
      refine sum_congr rfl fun a ha => ?_
      exact sum_eq_single_of_mem a ha fun b hb hba => h a ha b hb hba.symm
    rw [h1]
    refine Commute.sum_right _ _ _ fun a _ => ?_
    rw [Commute, SemiconjBy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_specProj hq,
      Matrix.mul_assoc _ _ q, specProj_mul hq, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

end CommunicationTransport
