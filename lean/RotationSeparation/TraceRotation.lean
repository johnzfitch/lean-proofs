/-
"How many points can a rotation separate?", a step of Lemma 10.3 (Trace at a fixed overlap):
`tr (I - Q) ≥ 2 (1 - ⟨y, Q y⟩)` for a rotation `Q` of a Euclidean space and a unit vector `y`.

The paper splits the space into planes that `Q` turns. Here the symmetric part `T` of `I - Q` is
diagonalised. Its largest eigenvalue has multiplicity at least `2`, or is `0`: a simple eigenvector
`v` would satisfy `Q v = - v`, and then `Q` times the reflection in `v` has the determinant `-1`
and so the eigenvalue `-1` once more.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

namespace RotationSeparation

open Module Finset InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An orthogonal map with the determinant `-1` has the eigenvalue `-1`. -/
lemma exists_neg_eigen (M : E ≃ₗᵢ[ℝ] E) (h : LinearMap.det M.toLinearMap = -1) :
    ∃ z : E, z ≠ 0 ∧ M z = -z := by
  set b := stdOrthonormalBasis ℝ E
  set f : E →ₗ[ℝ] E := M.toLinearMap with hf
  have h1 : (LinearMap.id + f) = f ∘ₗ (LinearMap.adjoint (LinearMap.id + f)) := by
    refine LinearMap.ext fun x => ?_
    refine ext_inner_right ℝ fun y => ?_
    obtain ⟨y, rfl⟩ := M.surjective y
    change inner ℝ (x + M x) (M y) = inner ℝ (M (LinearMap.adjoint (LinearMap.id + f) x)) (M y)
    rw [M.inner_map_map, LinearMap.adjoint_inner_left]
    change _ = inner ℝ x (y + M y)
    rw [inner_add_left, inner_add_right, M.inner_map_map]; ring
  have h2 : LinearMap.det (LinearMap.adjoint (LinearMap.id + f)) =
      LinearMap.det (LinearMap.id + f) := by
    rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
      LinearMap.toMatrix_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.det_transpose]
  have h3 : LinearMap.det (LinearMap.id + f) = 0 := by
    have := congrArg LinearMap.det h1
    rw [LinearMap.det_comp, h2, h] at this
    linarith
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h3).ne'
  refine ⟨z, h0, ?_⟩
  have : z + M z = 0 := hz
  exact (neg_eq_of_add_eq_zero_right this).symm

/-- `tr (I - Q) ≥ 2 (1 - ⟨y, Q y⟩)` for `Q ∈ SO(E)` and a unit vector `y`. -/
theorem trace_rotation_le (A : E ≃ₗᵢ[ℝ] E) (hdet : LinearMap.det A.toLinearMap = 1) {y : E}
    (hy : ‖y‖ = 1) :
    2 * (1 - inner ℝ y (A y)) ≤ finrank ℝ E - LinearMap.trace ℝ E A.toLinearMap := by
  set f : E →ₗ[ℝ] E := A.toLinearMap with hf
  set g : E →ₗ[ℝ] E := A.symm.toLinearMap with hg
  have hfa : ∀ x, f x = A x := fun _ => rfl
  have hga : ∀ x, g x = A.symm x := fun _ => rfl
  set T : E →ₗ[ℝ] E := (2 : ℝ) • LinearMap.id - (f + g) with hT
  have hTa : ∀ x, T x = (2 : ℝ) • x - (A x + A.symm x) := fun _ => rfl
  have hin : ∀ x z, inner ℝ (A.symm x) z = inner ℝ x (A z) := fun x z => by
    rw [← A.inner_map_map (A.symm x), A.apply_symm_apply]
  have hin' : ∀ x z, inner ℝ x (A.symm z) = inner ℝ (A x) z := fun x z => by
    rw [← A.inner_map_map x, A.apply_symm_apply]
  have hsym : T.IsSymmetric := fun x z => by
    rw [hTa, hTa, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hin, hin',
      real_inner_smul_left, real_inner_smul_right]; ring
  have hq : ∀ x, inner ℝ x (T x) = 2 * (‖x‖ ^ 2 - inner ℝ x (A x)) := fun x => by
    rw [hTa, inner_sub_right, inner_add_right, hin', real_inner_smul_right, real_inner_comm x (A x),
      real_inner_self_eq_norm_sq]; ring
  have hcomm : ∀ x, T (A x) = A (T x) := fun x => by
    rw [hTa, hTa, A.map_sub, A.map_add, A.map_smul, A.symm_apply_apply, A.apply_symm_apply]
  set b := hsym.eigenvectorBasis rfl with hb
  set l := hsym.eigenvalues rfl with hl
  have hTb : ∀ i, T (b i) = l i • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  have hnb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hli : ∀ i, l i = 2 * (1 - inner ℝ (b i) (A (b i))) := fun i => by
    have := hq (b i)
    rw [hTb, real_inner_smul_right, real_inner_self_eq_norm_sq, hnb] at this
    linarith
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    have := real_inner_le_norm (b i) (A (b i))
    rw [A.norm_map, hnb] at this
    rw [hli]; linarith
  have hsum : ∑ i, l i = 2 * (finrank ℝ E - LinearMap.trace ℝ E f) := by
    rw [LinearMap.trace_eq_sum_inner f b, sum_congr rfl fun i _ => hli i, ← mul_sum,
      sum_sub_distrib]
    simp [hfa]
  have hne : Nonempty (Fin (finrank ℝ E)) := by
    refine Fin.pos_iff_nonempty.1 (finrank_pos_iff_exists_ne_zero.2 ⟨y, ?_⟩)
    intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  obtain ⟨i, hi⟩ := Finite.exists_max l
  -- the value at `y` is at most the largest eigenvalue
  have hy1 : 2 * (1 - inner ℝ y (A y)) ≤ l i := by
    have h1 := hq y
    rw [hy, one_pow] at h1
    rw [← h1]
    have h2 : inner ℝ y (T y) = ∑ j, l j * inner ℝ (b j) y ^ 2 := by
      rw [← b.sum_inner_mul_inner y (T y)]
      refine sum_congr rfl fun j _ => ?_
      rw [← hsym (b j) y, hTb, real_inner_smul_left, real_inner_comm y (b j)]; ring
    have h3 : ∑ j, inner ℝ (b j) y ^ 2 = 1 := by
      have := b.sum_sq_norm_inner_right y
      rw [hy, one_pow] at this
      rw [← this]
      exact sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [h2, ← mul_one (l i), ← h3, mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)
  -- the largest eigenvalue counts twice
  have key : 2 * l i ≤ ∑ j, l j := by
    by_cases hex : ∃ j, j ≠ i ∧ l j = l i
    · obtain ⟨j, hji, hj⟩ := hex
      have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset _))
        (f := l) fun k _ _ => hl0 k
      rw [sum_pair hji.symm, hj] at h1; linarith
    · push Not at hex
      -- `A` maps the eigenline to itself
      have h1 : ∀ x, T x = l i • x → x = inner ℝ (b i) x • b i := fun x hx => by
        have h2 : ∀ j, j ≠ i → inner ℝ (b j) x = 0 := fun j hj => by
          have h3 : l j * inner ℝ (b j) x = l i * inner ℝ (b j) x := by
            rw [← real_inner_smul_left, ← hTb, hsym, hx, real_inner_smul_right]
          have h4 := hex j hj
          have h5 : (l j - l i) * inner ℝ (b j) x = 0 := by linarith
          exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 h4)
        conv_lhs => rw [← b.sum_repr' x]
        exact sum_eq_single i (fun j _ hj => by rw [h2 j hj, zero_smul]) (by simp)
      have h2 := h1 (A (b i)) (by rw [hcomm, hTb, A.map_smul])
      set c := inner ℝ (b i) (A (b i)) with hc
      have h3 : c ^ 2 = 1 := by
        have := congrArg norm h2
        rw [A.norm_map, norm_smul, hnb, mul_one, Real.norm_eq_abs] at this
        rw [← sq_abs, ← this]; norm_num
      have h4 : (c - 1) * (c + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · have h6 : l i = 0 := by rw [hli]; linarith
        rw [h6, mul_zero]; exact sum_nonneg fun j _ => hl0 j
      · exfalso
        have hc1 : c = -1 := by linarith
        rw [hc1, neg_one_smul] at h2
        set R := (Submodule.span ℝ {b i})ᗮ.reflection with hR
        have hRb : R (b i) = -b i :=
          Submodule.reflection_orthogonalComplement_singleton_eq_neg (b i)
        have hRd : LinearMap.det R.toLinearMap = -1 := by
          rw [hR, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
            finrank_span_singleton (b.toBasis.ne_zero i |> fun h => by simpa using h), pow_one]
        have hMd : LinearMap.det (R.trans A).toLinearMap = -1 := by
          have : (R.trans A).toLinearMap = A.toLinearMap ∘ₗ R.toLinearMap := rfl
          rw [this, LinearMap.det_comp, hdet, hRd, one_mul]
        obtain ⟨z, hz0, hz⟩ := exists_neg_eigen _ hMd
        have hz : A (R z) = -z := hz
        have h6 : inner ℝ (b i) z = 0 := by
          have := (A.inner_map_map (R (b i)) (R z)).trans (R.inner_map_map (b i) z)
          rw [hRb, map_neg A, h2, neg_neg, hz, inner_neg_right] at this
          linarith
        have h7 : R z = z := by
          rw [hR, Submodule.reflection_eq_self_iff,
            Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact h6
        rw [h7] at hz
        have h8 : A.symm z = -z := by rw [A.symm_apply_eq, map_neg A, hz, neg_neg]
        have h9 := h1 z (by
          rw [hTa, hz, h8, hli, ← hc, hc1]; module)
        rw [h6, zero_smul] at h9
        exact hz0 h9
  rw [hsum] at key
  linarith

end RotationSeparation
