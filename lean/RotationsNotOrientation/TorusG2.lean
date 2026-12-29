/-
"Rotation Maps and Copying", Proposition 3.3(b): the rotations of the three planes by angles with
sum zero form a maximal torus of `G₂`.

An element of `G₂` that commutes with the half turns `(0, π, -π)` and `(π, 0, -π)` preserves the
axis `e₀` and the three planes, since these are the joint eigenspaces. Commuting with quarter turns
makes it a complex number `z_k` on every plane. The equations for `φ` give `z₁ z₂ z₃ = 1` and
`s |z_k|² = 1`, where `s` is the factor on the axis, so `s = 1` and `|z_k| = 1`.
-/
import RotationsNotOrientation.Splitting

namespace RotationsNotOrientation

open Matrix Complex

lemma torus7_pi_one : torus7 ![0, Real.pi, -Real.pi] = diagonal ![1, 1, -1, 1, -1, -1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [torus7]

lemma torus7_pi_two : torus7 ![Real.pi, 0, -Real.pi] = diagonal ![1, -1, 1, -1, -1, -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [torus7]

/-- The torus is its own centralizer in `G₂`: an element of `G₂` that commutes with all rotations
of the three planes by angles with sum zero is itself such a rotation. So these rotations form a
maximal connected abelian subgroup, a maximal torus, of `G₂`. -/
theorem torus7_centralizer {g : GL (Fin 7) ℝ} (hg : g ∈ G2)
    (hc : ∀ θ : Fin 3 → ℝ, θ 0 + θ 1 + θ 2 = 0 → g.1 * torus7 θ = torus7 θ * g.1) :
    ∃ θ : Fin 3 → ℝ, θ 0 + θ 1 + θ 2 = 0 ∧ g.1 = torus7 θ := by
  set M := g.1 with hM
  have h1 := hc ![0, Real.pi, -Real.pi] (by simp)
  have h2 := hc ![Real.pi, 0, -Real.pi] (by simp)
  rw [torus7_pi_one] at h1
  rw [torus7_pi_two] at h2
  -- the entries outside the four blocks vanish
  have hz : ∀ i j : Fin 7, ((![1, 1, -1, 1, -1, -1, -1] : Fin 7 → ℤ) i ≠
      (![1, 1, -1, 1, -1, -1, -1] : Fin 7 → ℤ) j ∨ (![1, -1, 1, -1, -1, -1, 1] : Fin 7 → ℤ) i ≠
      (![1, -1, 1, -1, -1, -1, 1] : Fin 7 → ℤ) j) → M i j = 0 := by
    intro i j hij
    have e1 := congrFun (congrFun h1 i) j
    have e2 := congrFun (congrFun h2 i) j
    rw [mul_diagonal, diagonal_mul] at e1 e2
    fin_cases i <;> fin_cases j <;> simp at hij e1 e2 ⊢ <;> linarith
  have q1 := hc ![Real.pi / 2, Real.pi / 2, -Real.pi] (by simp)
  have q2 := hc ![0, Real.pi / 2, -(Real.pi / 2)] (by simp)
  have a1 : M 3 3 = M 1 1 ∧ M 1 3 = -M 3 1 := by
    constructor
    · simpa [torus7, Matrix.mul_apply, Fin.sum_univ_seven] using (congrFun (congrFun q1 1) 3).symm
    · simpa [torus7, Matrix.mul_apply, Fin.sum_univ_seven] using congrFun (congrFun q1 1) 1
  have a2 : M 6 6 = M 2 2 ∧ M 2 6 = -M 6 2 := by
    constructor
    · simpa [torus7, Matrix.mul_apply, Fin.sum_univ_seven] using (congrFun (congrFun q1 2) 6).symm
    · simpa [torus7, Matrix.mul_apply, Fin.sum_univ_seven] using congrFun (congrFun q1 2) 2
  have a3 : M 5 5 = M 4 4 ∧ M 4 5 = -M 5 4 := by
    constructor
    · simpa [torus7, Matrix.mul_apply, Fin.sum_univ_seven] using (congrFun (congrFun q2 4) 5).symm
    · have : -M 4 5 = M 5 4 := by
        simpa [torus7, Matrix.mul_apply, Fin.sum_univ_seven] using congrFun (congrFun q2 4) 4
      linarith
  have key : ∀ i j k, phi (fun r => M r i) (fun r => M r j) (fun r => M r k) =
      phi (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) := fun i j k => by
    have := mem_G2.1 hg (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
    simp only [mulVec_single_one] at this
    exact this
  have hx : ∀ x : Fin 7 → ℝ, M *ᵥ x = ![M 0 0 * x 0, M 1 1 * x 1 - M 3 1 * x 3,
      M 2 2 * x 2 - M 6 2 * x 6, M 3 1 * x 1 + M 1 1 * x 3, M 4 4 * x 4 - M 5 4 * x 5,
      M 5 4 * x 4 + M 4 4 * x 5, M 6 2 * x 2 + M 2 2 * x 6] := fun x => by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_seven, hz, a1, a2, a3, sub_eq_add_neg]
  have n1 : M 0 0 * (M 1 1 * M 1 1 + M 3 1 * M 3 1) = 1 := by
    have := key 0 1 3
    simp [phi_eq, hz, a1] at this
    linear_combination this
  have n2 : M 0 0 * (M 2 2 * M 2 2 + M 6 2 * M 6 2) = 1 := by
    have := key 0 2 6
    simp [phi_eq, hz, a2] at this
    linear_combination this
  have n3 : M 0 0 * (M 4 4 * M 4 4 + M 5 4 * M 5 4) = 1 := by
    have := key 0 4 5
    simp [phi_eq, hz, a3] at this
    linear_combination this
  have r1 : (M 1 1 * M 2 2 - M 3 1 * M 6 2) * M 4 4 -
      (M 1 1 * M 6 2 + M 3 1 * M 2 2) * M 5 4 = 1 := by
    have := key 1 2 4
    simp [phi_eq, hz] at this
    linear_combination this
  have r2 : (M 1 1 * M 2 2 - M 3 1 * M 6 2) * M 5 4 +
      (M 1 1 * M 6 2 + M 3 1 * M 2 2) * M 4 4 = 0 := by
    have := key 1 2 5
    simp [phi_eq, hz, a3] at this
    linear_combination -this
  set s := M 0 0
  set z1 : ℂ := M 1 1 + I * M 3 1
  set z2 : ℂ := M 2 2 + I * M 6 2
  set z3 : ℂ := M 4 4 + I * M 5 4
  have hprod : z1 * z2 * z3 = 1 := by
    apply Complex.ext
    · simp [z1, z2, z3]; linear_combination r1
    · simp [z1, z2, z3]; linear_combination r2
  have m1 : s * normSq z1 = 1 := by simp [normSq_apply, z1, n1]
  have m2 : s * normSq z2 = 1 := by simp [normSq_apply, z2, n2]
  have m3 : s * normSq z3 = 1 := by simp [normSq_apply, z3, n3]
  have m4 : normSq z1 * normSq z2 * normSq z3 = 1 := by
    rw [← map_mul, ← map_mul, hprod, map_one]
  have hs : s = 1 := by
    have h3 : s ^ 3 = 1 := by
      calc s ^ 3 = s ^ 3 * (normSq z1 * normSq z2 * normSq z3) := by rw [m4, mul_one]
        _ = (s * normSq z1) * (s * normSq z2) * (s * normSq z3) := by ring
        _ = 1 := by rw [m1, m2, m3]; norm_num
    nlinarith [sq_nonneg (s + 1), sq_nonneg (s + 1 / 2)]
  have norm1 : ∀ {z : ℂ}, s * normSq z = 1 → exp (arg z * I) = z := fun {z} hz => by
    rw [hs, one_mul, normSq_eq_norm_sq] at hz
    have h5 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    have := norm_mul_exp_arg_mul_I z
    rwa [h5, ofReal_one, one_mul] at this
  have e1 := norm1 m1
  have e2 := norm1 m2
  have e3 : exp ((-(arg z1 + arg z2) : ℝ) * I) = z3 := by
    have h12 : z1 * z2 ≠ 0 := left_ne_zero_of_mul (hprod ▸ one_ne_zero)
    refine mul_left_cancel₀ h12 ?_
    rw [hprod, ← e1, ← e2, ← exp_add, ← exp_add, ← exp_zero, e1, e2]
    congr 1; push_cast; ring
  refine ⟨![arg z1, arg z2, -(arg z1 + arg z2)], by simp, ?_⟩
  refine Matrix.ext_of_mulVec_single fun i => ?_
  refine ext_zc ?_ fun k => ?_
  · rw [torus7_zero, hx]; simp [hs]
  · rw [zc_torus7, mul_comm I, hx]
    fin_cases k
    · change _ = exp (arg z1 * I) * _
      rw [e1]
      apply Complex.ext <;> simp [zc, z1]; ring
    · change _ = exp (arg z2 * I) * _
      rw [e2]
      apply Complex.ext <;> simp [zc, z2]; ring
    · change _ = exp ((-(arg z1 + arg z2) : ℝ) * I) * _
      rw [e3]
      apply Complex.ext <;> simp [zc, z3]; ring

end RotationsNotOrientation
