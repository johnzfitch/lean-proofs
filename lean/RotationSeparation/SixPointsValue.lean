/-
"How many points can a rotation separate?", Proposition 10.1 (Six points on `H₃(ℂ)`):
`E_5(ℂ) = 27/12500`, attained at a direction with `cos 6ψ = 1/125`, so that six points reach the
share `1728/3125` of the Chebyshev bound.

The upper bound is in `SixPoints.lean`. Here the value is attained by the direction at the angle
`ψ = arccos(1/125) / 6` from a vertex and the idempotent with the diagonal `aᵢ = 2 / (9 - 5 xᵢ²)`,
which is the diagonal `(4/5) / (13/5 - cos 2θᵢ)` of the paper, `xᵢ = cos θᵢ`.
-/
import RotationSeparation.SixPoints

namespace RotationSeparation

open Finset MeasureTheory Polynomial Filter Topology

/-- The unit vector of the torus plane of `H₃(ℂ)` at the angle `ψ` from the vertex `ω₁₂`: its
projections on `ω₂₃`, `ω₃₁`, `ω₁₂` are `cos (ψ - 2π/3)`, `cos (ψ + 2π/3)`, `cos ψ`. -/
noncomputable def dirC (ψ : ℝ) : Fin 4 → ℝ :=
  ![0, (Real.cos ψ - Real.cos (ψ + 2 * Real.pi / 3)) / 3,
    (Real.cos (ψ - 2 * Real.pi / 3) - Real.cos ψ) / 3,
    (Real.cos (ψ + 2 * Real.pi / 3) - Real.cos (ψ - 2 * Real.pi / 3)) / 3]

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 ∧
    Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor <;> ring

lemma dirC_spec (ψ : ℝ) : dirC ψ ∈ torus .C ∧ nsq (dirC ψ) = 1 ∧
    ang (0, 0) (dirC ψ) = Real.cos (ψ - 2 * Real.pi / 3) ∧
    ang (1, 0) (dirC ψ) = Real.cos (ψ + 2 * Real.pi / 3) ∧ ang (2, 0) (dirC ψ) = Real.cos ψ := by
  obtain ⟨h1, h2⟩ := cos_two_pi_div_three
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := Real.sin_sq_add_cos_sq ψ
  have e1 : Real.cos (ψ - 2 * Real.pi / 3) = -Real.cos ψ / 2 + √3 / 2 * Real.sin ψ := by
    rw [Real.cos_sub, h1, h2]; ring
  have e2 : Real.cos (ψ + 2 * Real.pi / 3) = -Real.cos ψ / 2 - √3 / 2 * Real.sin ψ := by
    rw [Real.cos_add, h1, h2]; ring
  obtain ⟨k1, k2, k3, -⟩ := ang_values (dirC ψ)
  rw [k1, k2, k3, nsq_eq]
  simp only [dirC, Matrix.cons_val]
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val]; ring
  · rw [e1, e2]; linear_combination h4 + (Real.sin ψ ^ 2 / 3) * h3
  · rw [e1, e2]; ring
  · rw [e1, e2]; ring
  · rw [e1, e2]; ring

/-- `x₁ x₂ x₃ = cos 3ψ / 4`. -/
lemma dirC_prod (ψ : ℝ) : Real.cos (ψ - 2 * Real.pi / 3) * Real.cos (ψ + 2 * Real.pi / 3) *
    Real.cos ψ = Real.cos (3 * ψ) / 4 := by
  obtain ⟨h1, h2⟩ := cos_two_pi_div_three
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_sub, Real.cos_add, h1, h2, Real.cos_three_mul]
  have h4 : Real.sin ψ ^ 2 = 1 - Real.cos ψ ^ 2 := Real.sin_sq ψ
  linear_combination (-Real.sin ψ ^ 2 * Real.cos ψ / 4) * h3 - (3 / 4 * Real.cos ψ) * h4

/-- The lower bound in the Cauchy–Schwarz inequality for the values of an odd quintic. -/
lemma quintic_lower {x y z a b c E R : ℝ} (hs : x + y + z = 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hE : E = x * y * z * ((y - z) * (z - x) * (x - y)))
    (hR : R = (y - z) ^ 2 * a + (z - x) ^ 2 * b + (x - y) ^ 2 * c) (hRpos : 0 < R) (A B : ℝ) :
    3 * (a * b * c) * E ^ 2 / R ≤ 3 * b * c * (quintic A B).eval x ^ 2 +
      3 * c * a * (quintic A B).eval y ^ 2 + 3 * a * b * (quintic A B).eval z ^ 2 := by
  have hrel := quintic_relation hs A B
  rw [← hE] at hrel
  set p := (quintic A B).eval x
  set q := (quintic A B).eval y
  set r := (quintic A B).eval z
  have h1 : 0 ≤ 3 * b * c * (p + E * (y - z) * a / R) ^ 2 +
      3 * c * a * (q + E * (z - x) * b / R) ^ 2 + 3 * a * b * (r + E * (x - y) * c / R) ^ 2 := by
    positivity
  have h2 : 3 * b * c * (p + E * (y - z) * a / R) ^ 2 +
      3 * c * a * (q + E * (z - x) * b / R) ^ 2 + 3 * a * b * (r + E * (x - y) * c / R) ^ 2 =
      3 * b * c * p ^ 2 + 3 * c * a * q ^ 2 + 3 * a * b * r ^ 2 +
        6 * (a * b * c) * E / R * ((y - z) * p + (z - x) * q + (x - y) * r) +
        3 * (a * b * c) * E ^ 2 / R ^ 2 *
          ((y - z) ^ 2 * a + (z - x) ^ 2 * b + (x - y) ^ 2 * c) := by
    field_simp; ring
  have h3 : 6 * (a * b * c) * E / R * -E + 3 * (a * b * c) * E ^ 2 / R ^ 2 * R =
      -(3 * (a * b * c) * E ^ 2 / R) := by field_simp; ring
  rw [h2, hrel, ← hR] at h1
  linarith

/-- The extremal pair of Proposition 10.1. -/
lemma kappa_five_attained {ψ : ℝ} (hψ : Real.cos (6 * ψ) = 1 / 125) :
    ∃ p : H3 .C, IsPrimIdem p ∧
      27 / 12500 ≤ kappa 5 (nu (massV (xhat p)) (dirC ψ)) := by
  obtain ⟨hu, hu1, e1, e2, e3⟩ := dirC_spec ψ
  obtain ⟨hs, hq⟩ := projections hu hu1
  have hprod : (ang (0, 0) (dirC ψ) * ang (1, 0) (dirC ψ) * ang (2, 0) (dirC ψ)) ^ 2 =
      63 / 2000 := by
    rw [e1, e2, e3, dirC_prod]
    have h6 : Real.cos (6 * ψ) = 2 * Real.cos (3 * ψ) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [hψ] at h6
    linear_combination (-1 / 32) * h6
  have h1 : ∀ w, ang w (dirC ψ) ^ 2 ≤ 1 := fun w => by
    have := sq_ang_le_nsq w (dirC ψ); rwa [hu1] at this
  have hx := h1 (0, 0)
  have hy := h1 (1, 0)
  have hz := h1 (2, 0)
  set x := ang (0, 0) (dirC ψ) with hxd
  set y := ang (1, 0) (dirC ψ) with hyd
  set z := ang (2, 0) (dirC ψ) with hzd
  obtain ⟨d1, d2, d3, s2, hED⟩ := projection_facts hs hq
  have hx' : (9 : ℝ) - 5 * x ^ 2 ≠ 0 := by linarith
  have hy' : (9 : ℝ) - 5 * y ^ 2 ≠ 0 := by linarith
  have hz' : (9 : ℝ) - 5 * z ^ 2 ≠ 0 := by linarith
  have hx0 : 0 < 9 - 5 * x ^ 2 := by linarith
  have hy0 : 0 < 9 - 5 * y ^ 2 := by linarith
  have hz0 : 0 < 9 - 5 * z ^ 2 := by linarith
  set a : Fin 3 → ℝ := ![2 / (9 - 5 * x ^ 2), 2 / (9 - 5 * y ^ 2), 2 / (9 - 5 * z ^ 2)] with ha
  have a0 : a 0 = 2 / (9 - 5 * x ^ 2) := rfl
  have a1 : a 1 = 2 / (9 - 5 * y ^ 2) := rfl
  have a2 : a 2 = 2 / (9 - 5 * z ^ 2) := rfl
  have hprod2 : (9 - 5 * x ^ 2) * (9 - 5 * y ^ 2) * (9 - 5 * z ^ 2) = 1953 / 8 := by
    linear_combination (-405) * hq + 225 * s2 - 125 * hprod
  have hsym2 : (9 - 5 * y ^ 2) * (9 - 5 * z ^ 2) + (9 - 5 * z ^ 2) * (9 - 5 * x ^ 2) +
      (9 - 5 * x ^ 2) * (9 - 5 * y ^ 2) = 1953 / 16 := by
    linear_combination (-90) * hq + 25 * s2
  have hsum : a 0 + a 1 + a 2 = 1 := by
    rw [a0, a1, a2]
    have : 2 / (9 - 5 * x ^ 2) + 2 / (9 - 5 * y ^ 2) + 2 / (9 - 5 * z ^ 2) =
        2 * ((9 - 5 * y ^ 2) * (9 - 5 * z ^ 2) + (9 - 5 * z ^ 2) * (9 - 5 * x ^ 2) +
          (9 - 5 * x ^ 2) * (9 - 5 * y ^ 2)) /
          ((9 - 5 * x ^ 2) * (9 - 5 * y ^ 2) * (9 - 5 * z ^ 2)) := by field_simp
    rw [this, hsym2, hprod2]; norm_num
  have h0 : ∀ i, 0 ≤ a i := by
    intro i; fin_cases i
    · change 0 ≤ a 0; rw [a0]; positivity
    · change 0 ≤ a 1; rw [a1]; positivity
    · change 0 ≤ a 2; rw [a2]; positivity
  have hP : a 0 * a 1 * a 2 = 64 / 1953 := by
    have : a 0 * a 1 * a 2 = 8 / ((9 - 5 * x ^ 2) * (9 - 5 * y ^ 2) * (9 - 5 * z ^ 2)) := by
      rw [a0, a1, a2]; field_simp; norm_num
    rw [this, hprod2]; norm_num
  have hlin : ∀ {X b : ℝ}, b * (9 - 5 * X) = 2 → (3 - 3 * X) * b = 6 / 5 - 12 / 5 * b :=
    fun {X b} h => by linear_combination (3 / 5) * h
  have hR : (y - z) ^ 2 * a 0 + (z - x) ^ 2 * a 1 + (x - y) ^ 2 * a 2 = 6 / 5 := by
    have r0 : (3 - 3 * x ^ 2) * a 0 = 6 / 5 - 12 / 5 * a 0 :=
      hlin (by rw [a0]; exact div_mul_cancel₀ _ hx')
    have r1 : (3 - 3 * y ^ 2) * a 1 = 6 / 5 - 12 / 5 * a 1 :=
      hlin (by rw [a1]; exact div_mul_cancel₀ _ hy')
    have r2 : (3 - 3 * z ^ 2) * a 2 = 6 / 5 - 12 / 5 * a 2 :=
      hlin (by rw [a2]; exact div_mul_cancel₀ _ hz')
    rw [d1, d2, d3, r0, r1, r2]; linarith
  obtain ⟨p, hp, hm⟩ := massC_mem h0 hsum
  refine ⟨p, hp, ?_⟩
  rw [hm]
  refine le_kappa fun q hq5 hd => ?_
  obtain ⟨A, B, hAB⟩ := integral_ge_odd h0 hsum (dirC ψ) hq5 hd
  refine le_trans ?_ hAB
  rw [integral_quintic h0 hsum]
  refine le_trans (le_of_eq ?_) (quintic_lower hs (h0 0) (h0 1) (h0 2) rfl hR.symm
    (by norm_num) A B)
  rw [hED, hP, hprod]; norm_num

/-- **Proposition 10.1 (Six points on `H₃(ℂ)`)**: `E_5(ℂ) = 27/12500`. -/
theorem E_five : EJ .C 5 = 27 / 12500 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hu1, p, hp, h⟩ := EJ_attained .C 5
    obtain ⟨a, h0, h1, hm⟩ := idemMass_C ⟨p, hp, rfl⟩
    rw [h, hm]; exact kappa_five_le h0 h1 hu hu1
  · set ψ := Real.arccos (1 / 125) / 6 with hψ
    have h1 : Real.cos (6 * ψ) = 1 / 125 := by
      rw [hψ, mul_div_cancel₀ _ (by norm_num)]
      exact Real.cos_arccos (by norm_num) (by norm_num)
    obtain ⟨p, hp, h⟩ := kappa_five_attained h1
    obtain ⟨hu, hu1, -⟩ := dirC_spec ψ
    rw [EJ_eq]
    exact h.trans ((idemMass_isIdemMass .C).toMassSet.le_ES hu hu1 ⟨p, hp, rfl⟩)

/-- **Proposition 10.1**, the direction: for every `ψ` with `cos 6ψ = 1/125` the unit vector
`u = dirC ψ` of the torus plane, whose projection on the vertex `ω₁₂` is `cos ψ`, and a primitive
idempotent `p` of `H₃(ℂ)` attain `E_5(ℂ) = κ_5(μ_{u,p})`. -/
theorem E_five_attained {ψ : ℝ} (hψ : Real.cos (6 * ψ) = 1 / 125) :
    dirC ψ ∈ torus .C ∧ nsq (dirC ψ) = 1 ∧ ang (2, 0) (dirC ψ) = Real.cos ψ ∧
    ∃ p : H3 .C, IsPrimIdem p ∧ EJ .C 5 = kappa 5 (nu (massV (xhat p)) (dirC ψ)) := by
  obtain ⟨p, hp, h⟩ := kappa_five_attained hψ
  obtain ⟨hu, hu1, -, -, hu2⟩ := dirC_spec ψ
  refine ⟨hu, hu1, hu2, p, hp, le_antisymm (by rw [E_five]; exact h) ?_⟩
  rw [EJ_eq]
  exact (idemMass_isIdemMass .C).toMassSet.le_ES hu hu1 ⟨p, hp, rfl⟩

/-- Proposition 10.1: the share of the Chebyshev bound that six points reach on `H₃(ℂ)` is
`4⁴ E_5(ℂ) = 1728/3125 = 0.55296`. -/
theorem share_six : Tendsto (fun L => LamJ .C 6 L / B 5 (phiL 2 L)) (𝓝[>] 0)
    (𝓝 (1728 / 3125)) ∧ (1728 / 3125 : ℝ) = 0.55296 := by
  refine ⟨?_, by norm_num⟩
  have h := small_defect_ratio .C (n := 5) (by norm_num)
  rw [E_five] at h
  have e : (4 : ℝ) ^ (5 - 1) * (27 / 12500) = 1728 / 3125 := by norm_num
  rwa [e] at h

end RotationSeparation
