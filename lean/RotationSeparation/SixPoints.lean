/-
"How many points can a rotation separate?", Proposition 10.1 (Six points on `H₃(ℂ)`), the upper
bound `E_5(ℂ) ≤ 27/12500`. The value is attained: see `SixPointsValue.lean`.

The projections `x₁, x₂, x₃` of the direction satisfy `∑ x = 0`, `∑ x² = 3/2`. As in the paper, the
values of an odd monic quintic at them are arbitrary up to one linear relation, here
`∑ dᵢ q(xᵢ) = - e D` with `dᵢ = x_j - x_k`, `e = x₁ x₂ x₃`, `D = d₁ d₂ d₃`; the Cauchy–Schwarz
inequality gives `κ_5 = 3 a₁ a₂ a₃ e² D² / ∑ dᵢ² aᵢ`. Where the paper maximises over `a` and then
over `C = cos 6ψ`, the inequality of the arithmetic and geometric means and one polynomial
inequality in two variables are used; the latter has an explicit certificate.
-/
import RotationSeparation.Main

namespace RotationSeparation

open Finset MeasureTheory Polynomial Filter Topology

/-! ### The polynomial inequality -/

/-- `12500 (1 - C²) X² ≤ 512 N` for `N = 4 Y³ - 3 Y - C`, `Y = 1 + X`. -/
lemma six_certificate {X C : ℝ} (hX : 0 ≤ X) (hC2 : C ≤ 1) :
    12500 * (1 - C ^ 2) * X ^ 2 ≤ 512 * (4 * (1 + X) ^ 3 - 3 * (1 + X) - C) := by
  rcases le_total X (1 / 10) with h | h
  · have h1 : 512 * (4 * (1 + X) ^ 3 - 3 * (1 + X) - C) - 12500 * (1 - C ^ 2) * X ^ 2 =
        X * (2048 * X ^ 2 + 6144 * X + 4608) + (1 - C) * (512 - 12500 * X ^ 2 * (1 + C)) := by
      ring
    have h2 : 12500 * X ^ 2 * (1 + C) ≤ 250 := by nlinarith
    have h3 : 0 ≤ X * (2048 * X ^ 2 + 6144 * X + 4608) := by positivity
    have h4 : 0 ≤ (1 - C) * (512 - 12500 * X ^ 2 * (1 + C)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have h1 : X ^ 2 * (512 * (4 * (1 + X) ^ 3 - 3 * (1 + X) - C) - 12500 * (1 - C ^ 2) * X ^ 2) =
        12500 * (X ^ 2 * C - 64 / 3125) ^ 2 +
          4 / 3125 * (5 * X - 8) ^ 2 * (64000 * X ^ 3 + 6175 * X ^ 2 - 80 * X - 64) := by ring
    have h2 : 0 ≤ 64000 * X ^ 3 + 6175 * X ^ 2 - 80 * X - 64 := by
      have h3 : 0 ≤ X - 1 / 10 := by linarith
      nlinarith [mul_nonneg h3 (sq_nonneg X), mul_nonneg h3 hX]
    have h3 : 0 ≤ X ^ 2 *
        (512 * (4 * (1 + X) ^ 3 - 3 * (1 + X) - C) - 12500 * (1 - C ^ 2) * X ^ 2) := by
      rw [h1]; positivity
    have h4 := nonneg_of_mul_nonneg_right h3 (by positivity)
    linarith

/-! ### Integrals of quintics -/

/-- The odd quintic `X⁵ + A X³ + B X`. -/
noncomputable def quintic (A B : ℝ) : ℝ[X] := X ^ 5 + C A * X ^ 3 + C B * X

lemma quintic_monic (A B : ℝ) : (quintic A B).Monic := by unfold quintic; monicity!
lemma quintic_natDegree (A B : ℝ) : (quintic A B).natDegree = 5 := by
  unfold quintic; compute_degree!
lemma quintic_eval (A B x : ℝ) : (quintic A B).eval x = x ^ 5 + A * x ^ 3 + B * x := by
  simp [quintic]

/-- The masses `3 a_j a_k` on the three planes of `H₃(ℂ)`. -/
def massC (a : Fin 3 → ℝ) : Pl → ℝ := fun w => if w.2 = 0 then 3 * a (w.1 + 1) * a (w.1 + 2) else 0

lemma sum_massC (a : Fin 3 → ℝ) (f : Pl → ℝ) : ∑ w, massC a w * f w =
    3 * a 1 * a 2 * f (0, 0) + 3 * a 2 * a 0 * f (1, 0) + 3 * a 0 * a 1 * f (2, 0) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, massC]
  simp

lemma isMass_massC {a : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : a 0 + a 1 + a 2 = 1) :
    IsMass .C (massC a) where
  nonneg w := by
    unfold massC; split
    · have := h0 (w.1 + 1); have := h0 (w.1 + 2); positivity
    · exact le_rfl
  supp w hw := by
    refine ite_eq_right fun h => hw ?_
    obtain ⟨k, s⟩ := w
    simp only at h; rw [h]; exact mem_planes_zero _ k
  sum_le := by
    have := sum_massC a fun _ => 1
    simp only [mul_one] at this
    rw [this]
    have h2 : a 2 = 1 - a 0 - a 1 := by linarith
    rw [h2]; nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 + a 1 - 2 / 3)]

/-- For `K = ℂ` the masses of an idempotent are those of its diagonal. -/
lemma idemMass_C {m : Pl → ℝ} (hm : m ∈ idemMass .C) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) ∧ a 0 + a 1 + a 2 = 1 ∧ m = massC a := by
  have hS := idemMass_isIdemMass .C
  obtain ⟨a, h0, h1, h2⟩ := hS.block m hm
  rw [Fin.sum_univ_three] at h1
  refine ⟨a, h0, h1, funext fun w => ?_⟩
  obtain ⟨k, s⟩ := w
  have h3 := (hS.toMassSet.mass m hm).supp
  have h4 : ∀ s : Fin 4, s ≠ 0 → m (k, s) = 0 := fun s hs => h3 _ fun h => hs (by
    have h5 := mem_planes.1 h
    have h6 : s.val < 1 := h5
    exact Fin.ext (by omega))
  unfold massC
  split
  · rename_i h; simp only at h; subst h
    rw [← h2 k, sum_eq_single 0 (fun s _ hs => h4 s hs) (by simp)]
  · rename_i h; exact h4 s h

/-- The measure of the masses `massC a`: Definition 2.1 for an idempotent with the diagonal `a`. -/
lemma nu_massC {a : Fin 3 → ℝ} (h1 : a 0 + a 1 + a 2 = 1) (t : Fin 4 → ℝ) :
    nu (massC a) t = ENNReal.ofReal (3 / 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) - 1 / 2) •
        Measure.dirac 0 +
      (ENNReal.ofReal (3 * a 0 * a 1 / 2) •
          (Measure.dirac (t 1 - t 2) + Measure.dirac (t 2 - t 1)) +
        ENNReal.ofReal (3 * a 0 * a 2 / 2) •
          (Measure.dirac (t 1 - t 3) + Measure.dirac (t 3 - t 1)) +
        ENNReal.ofReal (3 * a 1 * a 2 / 2) •
          (Measure.dirac (t 2 - t 3) + Measure.dirac (t 3 - t 2))) := by
  obtain ⟨e1, e2, e3, -⟩ := ang_values t
  have hm : ∑ w, massC a w = 3 * a 1 * a 2 + 3 * a 2 * a 0 + 3 * a 0 * a 1 := by
    simpa using sum_massC a fun _ => 1
  have hc : 1 - ∑ w, massC a w = 3 / 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) - 1 / 2 := by
    rw [hm]; linear_combination (-3 / 2 * (a 0 + a 1 + a 2 + 1)) * h1
  rw [nu, hc]
  congr 1
  rw [← sum_subset (subset_univ (planes .C)) fun w _ hw => ?_, planes_C, sum_insert (by decide),
    sum_insert (by decide), sum_singleton, e1, e2, e3, neg_sub, neg_sub, neg_sub]
  · have m0 : massC a (0, 0) = 3 * a 1 * a 2 := rfl
    have m1 : massC a (1, 0) = 3 * a 0 * a 2 := by
      change 3 * a 2 * a 0 = _; ring
    have m2 : massC a (2, 0) = 3 * a 0 * a 1 := rfl
    rw [m0, m1, m2, add_comm (Measure.dirac (t 3 - t 1))]
    abel
  · have : massC a w = 0 := by
      refine ite_eq_right fun h => hw ?_
      obtain ⟨k, s⟩ := w
      simp only at h; rw [h]; exact mem_planes_zero .C k
    simp [this]

lemma massC_mem {a : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : a 0 + a 1 + a 2 = 1) :
    ∃ p : H3 .C, IsPrimIdem p ∧ massV (xhat p) = massC a := by
  refine ⟨vvT .C fun i => √(a i), isPrimIdem_vvT _ ?_, funext fun w => ?_⟩
  · simp only [Real.sq_sqrt (h0 _), Fin.sum_univ_three]; exact h1
  · rw [massV_vvT, massC, Real.sq_sqrt (h0 _), Real.sq_sqrt (h0 _)]

lemma integral_quintic {a : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : a 0 + a 1 + a 2 = 1)
    (u : Fin 4 → ℝ) (A B : ℝ) : ∫ x, (quintic A B).eval x ^ 2 ∂(nu (massC a) u) =
      3 * a 1 * a 2 * (quintic A B).eval (ang (0, 0) u) ^ 2 +
      3 * a 2 * a 0 * (quintic A B).eval (ang (1, 0) u) ^ 2 +
      3 * a 0 * a 1 * (quintic A B).eval (ang (2, 0) u) ^ 2 := by
  rw [integral_nu (isMass_massC h0 h1), ← sum_massC a fun w => (quintic A B).eval (ang w u) ^ 2]
  have h2 : (quintic A B).eval 0 = 0 := by rw [quintic_eval]; ring
  rw [h2]
  have h3 : ∀ w, massC a w / 2 * ((quintic A B).eval (ang w u) ^ 2 +
      (quintic A B).eval (-ang w u) ^ 2) = massC a w * (quintic A B).eval (ang w u) ^ 2 :=
    fun w => by rw [quintic_eval, quintic_eval]; ring
  rw [sum_congr rfl fun w _ => h3 w]; ring

/-- The odd part of a monic quintic does not increase the integral. -/
lemma integral_ge_odd {a : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : a 0 + a 1 + a 2 = 1)
    (u : Fin 4 → ℝ) {q : ℝ[X]} (hq : q.Monic) (h5 : q.natDegree = 5) :
    ∃ A B : ℝ, ∫ x, (quintic A B).eval x ^ 2 ∂(nu (massC a) u) ≤
      ∫ x, q.eval x ^ 2 ∂(nu (massC a) u) := by
  have hm := isMass_massC h0 h1
  refine ⟨q.coeff 3, q.coeff 1, ?_⟩
  have h2 : ∀ x, q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 + q.coeff 3 * x ^ 3 +
      q.coeff 4 * x ^ 4 + x ^ 5 := fun x => by
    have h : q.coeff 5 = 1 := by have := hq.coeff_natDegree; rwa [h5] at this
    rw [eval_eq_sum_range, h5, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_one, h]
    ring
  rw [integral_nu hm, integral_nu hm]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith [hm.sum_le]))
    (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by linarith [hm.nonneg w]))
  · rw [quintic_eval]; norm_num; positivity
  · rw [quintic_eval, quintic_eval, h2, h2]
    nlinarith [sq_nonneg (q.coeff 0 + q.coeff 2 * ang w u ^ 2 + q.coeff 4 * ang w u ^ 4)]

/-! ### The formula for `κ_5` -/

section formula

variable {x y z : ℝ}

/-- `∑ dᵢ q(xᵢ) = - e D`. -/
lemma quintic_relation (hs : x + y + z = 0) (A B : ℝ) :
    (y - z) * (quintic A B).eval x + (z - x) * (quintic A B).eval y +
      (x - y) * (quintic A B).eval z =
      -(x * y * z * ((y - z) * (z - x) * (x - y))) := by
  have hz : z = -x - y := by linarith
  simp only [quintic_eval]
  rw [hz]; ring

/-- An odd monic quintic with prescribed values, up to the relation above. -/
lemma exists_quintic (hs : x + y + z = 0) (he : x * y * z ≠ 0)
    (hD : (y - z) * (z - x) * (x - y) ≠ 0) {r s t : ℝ}
    (hr : (y - z) * r + (z - x) * s + (x - y) * t =
      -(x * y * z * ((y - z) * (z - x) * (x - y)))) :
    ∃ A B : ℝ, (quintic A B).eval x = r ∧ (quintic A B).eval y = s ∧ (quintic A B).eval z = t := by
  have hx : x ≠ 0 := fun h => he (by rw [h]; ring)
  have hy : y ≠ 0 := fun h => he (by rw [h]; ring)
  have hz : z ≠ 0 := fun h => he (by rw [h]; ring)
  have hxy : x - y ≠ 0 := fun h => hD (by rw [h]; ring)
  have hxy2 : x ^ 2 - y ^ 2 ≠ 0 := by
    rw [show x ^ 2 - y ^ 2 = -(x - y) * z by rw [show z = -x - y by linarith]; ring]
    exact mul_ne_zero (neg_ne_zero.2 hxy) hz
  set A := ((r - x ^ 5) / x - (s - y ^ 5) / y) / (x ^ 2 - y ^ 2) with hA
  set B := (r - x ^ 5) / x - A * x ^ 2 with hB
  have e1 : (quintic A B).eval x = r := by
    rw [quintic_eval, hB]; field_simp; ring
  have e2 : (quintic A B).eval y = s := by
    have h1 : A * (x ^ 2 - y ^ 2) = (r - x ^ 5) / x - (s - y ^ 5) / y := by
      rw [hA]; field_simp
    have h2 : A * y ^ 2 + B = (s - y ^ 5) / y := by rw [hB]; linarith
    have h3 : (A * y ^ 2 + B) * y = s - y ^ 5 := by rw [h2]; field_simp
    rw [quintic_eval]; linarith
  refine ⟨A, B, e1, e2, ?_⟩
  have h := quintic_relation hs A B
  rw [e1, e2, ← hr] at h
  have h4 : (x - y) * ((quintic A B).eval z - t) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hxy)

end formula

/-! ### The upper bound -/

/-- `x₀ + x₁ + x₂ = 0` and `x₀² + x₁² + x₂² = 3/2` for a unit vector of the plane. -/
lemma projections {u : Fin 4 → ℝ} (hu : u ∈ torus .C) (h1 : nsq u = 1) :
    ang (0, 0) u + ang (1, 0) u + ang (2, 0) u = 0 ∧
      ang (0, 0) u ^ 2 + ang (1, 0) u ^ 2 + ang (2, 0) u ^ 2 = 3 / 2 := by
  obtain ⟨e1, e2, e3, -⟩ := ang_values u
  obtain ⟨h0, hs⟩ := hu
  rw [nsq_eq, h0] at h1
  rw [e1, e2, e3]
  refine ⟨by ring, ?_⟩
  have h3 : u 3 = -u 1 - u 2 := by linarith
  rw [h3] at h1 ⊢; nlinarith

/-- The inequality of the arithmetic and geometric means for three numbers. -/
lemma means {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : p + q + r = 3 * s) :
    p * q * r ≤ s ^ 3 := by
  have h1 : 27 * (s ^ 3 - p * q * r) = (p + q + r) ^ 3 - 27 * (p * q * r) := by rw [h]; ring
  have h2 : (p + q + r) ^ 3 - 27 * (p * q * r) = (p + q + r) * ((p - q) ^ 2 + (q - r) ^ 2 +
      (r - p) ^ 2) / 2 + 3 * (p * (q - r) ^ 2 + q * (r - p) ^ 2 + r * (p - q) ^ 2) := by ring
  have h3 : 0 ≤ (p + q + r) ^ 3 - 27 * (p * q * r) := by rw [h2]; positivity
  linarith

/-- The squares of the differences, and the symmetric functions of the projections. -/
lemma projection_facts {x y z : ℝ} (hs : x + y + z = 0) (hq : x ^ 2 + y ^ 2 + z ^ 2 = 3 / 2) :
    (y - z) ^ 2 = 3 - 3 * x ^ 2 ∧ (z - x) ^ 2 = 3 - 3 * y ^ 2 ∧ (x - y) ^ 2 = 3 - 3 * z ^ 2 ∧
      x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 = 9 / 16 ∧
      (x * y * z * ((y - z) * (z - x) * (x - y))) ^ 2 =
        27 / 1024 * (1 - (32 * (x * y * z) ^ 2 - 1) ^ 2) := by
  have hz : z = -x - y := by linarith
  have hq' : x ^ 2 + y ^ 2 + x * y = 3 / 4 := by rw [hz] at hq; linear_combination hq / 2
  have d1 : (y - z) ^ 2 = 3 - 3 * x ^ 2 := by rw [hz]; linear_combination 4 * hq'
  have d2 : (z - x) ^ 2 = 3 - 3 * y ^ 2 := by rw [hz]; linear_combination 4 * hq'
  have d3 : (x - y) ^ 2 = 3 - 3 * z ^ 2 := by rw [hz]; linear_combination 4 * hq'
  have s2 : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 = 9 / 16 := by
    have : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 = (x ^ 2 + y ^ 2 + x * y) ^ 2 := by
      rw [hz]; ring
    rw [this, hq']; norm_num
  refine ⟨d1, d2, d3, s2, ?_⟩
  have h2 : (x * y * z * ((y - z) * (z - x) * (x - y))) ^ 2 =
      (x * y * z) ^ 2 * ((y - z) ^ 2 * (z - x) ^ 2 * (x - y) ^ 2) := by ring
  have h3 : (y - z) ^ 2 * (z - x) ^ 2 * (x - y) ^ 2 =
      27 * (1 / 16 - (x * y * z) ^ 2) := by
    rw [d1, d2, d3]; linear_combination (-27) * hq + 27 * s2
  rw [h2, h3]; ring

lemma six_final {S C P : ℝ} (hS : 0 < S) (hC2 : C ≤ 1) (hP : 0 ≤ P)
    (h : P * ((4 * (1 + 2 * S) ^ 3 - 3 * (1 + 2 * S) - C) / 4) ≤ S ^ 3) :
    3 * P * (27 / 1024 * (1 - C ^ 2)) ≤ 27 / 12500 * (3 / 2 * S) := by
  have h7 := six_certificate (X := 2 * S) (by linarith) hC2
  have h8 := mul_le_mul_of_nonneg_right h7 hP
  have h9 : S ^ 2 * (12500 * (1 - C ^ 2) * P) ≤ S ^ 2 * (512 * S) := by
    have e1 : 12500 * (1 - C ^ 2) * (2 * S) ^ 2 * P = 4 * (S ^ 2 * (12500 * (1 - C ^ 2) * P)) := by
      ring
    have e2 : 512 * (4 * (1 + 2 * S) ^ 3 - 3 * (1 + 2 * S) - C) * P =
        2048 * (P * ((4 * (1 + 2 * S) ^ 3 - 3 * (1 + 2 * S) - C) / 4)) := by ring
    have e3 : S ^ 2 * (512 * S) = 512 * S ^ 3 := by ring
    rw [e1, e2] at h8
    rw [e3]; linarith
  have h10 := le_of_mul_le_mul_left h9 (by positivity)
  linarith

lemma kappa_five_le_aux {x y z a b c : ℝ} (hs : x + y + z = 0)
    (hq : x ^ 2 + y ^ 2 + z ^ 2 = 3 / 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a + b + c = 1) (hD : (y - z) * (z - x) * (x - y) ≠ 0) :
    3 * (a * b * c) * (x * y * z * ((y - z) * (z - x) * (x - y))) ^ 2 ≤
      27 / 12500 * ((y - z) ^ 2 * a + (z - x) ^ 2 * b + (x - y) ^ 2 * c) := by
  obtain ⟨d1, d2, d3, s2, hED⟩ := projection_facts hs hq
  set C := 32 * (x * y * z) ^ 2 - 1 with hC
  set S := a * (2 - 2 * x ^ 2) + b * (2 - 2 * y ^ 2) + c * (2 - 2 * z ^ 2) with hS
  have hx1 : 0 < 1 - x ^ 2 := by
    have : 0 < (y - z) ^ 2 := by
      have : y - z ≠ 0 := fun h => hD (by rw [h]; ring)
      positivity
    linarith
  have hy1 : 0 < 1 - y ^ 2 := by
    have : 0 < (z - x) ^ 2 := by
      have : z - x ≠ 0 := fun h => hD (by rw [h]; ring)
      positivity
    linarith
  have hz1 : 0 < 1 - z ^ 2 := by
    have : 0 < (x - y) ^ 2 := by
      have : x - y ≠ 0 := fun h => hD (by rw [h]; ring)
      positivity
    linarith
  have hSpos : 0 < S := by
    by_contra h
    have t1 : 0 ≤ a * (2 - 2 * x ^ 2) := mul_nonneg ha (by linarith)
    have t2 : 0 ≤ b * (2 - 2 * y ^ 2) := mul_nonneg hb (by linarith)
    have t3 : 0 ≤ c * (2 - 2 * z ^ 2) := mul_nonneg hc (by linarith)
    have t4 : a * (2 - 2 * x ^ 2) = 0 := by linarith
    have t5 : b * (2 - 2 * y ^ 2) = 0 := by linarith
    have t6 : c * (2 - 2 * z ^ 2) = 0 := by linarith
    have a0 : a = 0 := (mul_eq_zero.1 t4).resolve_right (by linarith)
    have b0 : b = 0 := (mul_eq_zero.1 t5).resolve_right (by linarith)
    have c0 : c = 0 := (mul_eq_zero.1 t6).resolve_right (by linarith)
    linarith
  have hprod : ∀ Y : ℝ, (Y - (2 * x ^ 2 - 1)) * (Y - (2 * y ^ 2 - 1)) * (Y - (2 * z ^ 2 - 1)) =
      (4 * Y ^ 3 - 3 * Y - C) / 4 := fun Y => by
    rw [hC]
    linear_combination (-2 * (Y + 1) ^ 2) * hq + (4 * (Y + 1)) * s2
  have hC2 : C ≤ 1 := by
    have : 0 ≤ 1 - C ^ 2 := by
      have := sq_nonneg (x * y * z * ((y - z) * (z - x) * (x - y)))
      rw [hED] at this; linarith
    nlinarith
  -- the inequality of the means
  set T := 1 + 2 * S with hT
  have g1 : 0 ≤ a * (T - (2 * x ^ 2 - 1)) := mul_nonneg ha (by linarith)
  have g2 : 0 ≤ b * (T - (2 * y ^ 2 - 1)) := mul_nonneg hb (by linarith)
  have g3 : 0 ≤ c * (T - (2 * z ^ 2 - 1)) := mul_nonneg hc (by linarith)
  have gsum : a * (T - (2 * x ^ 2 - 1)) + b * (T - (2 * y ^ 2 - 1)) +
      c * (T - (2 * z ^ 2 - 1)) = 3 * S := by
    rw [hT]
    have : S = 2 * (a + b + c) - 2 * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) := by rw [hS]; ring
    linear_combination (2 * S - 2) * h1 - this + 2 * h1
  have h5 := means g1 g2 g3 gsum
  have h6 : a * (T - (2 * x ^ 2 - 1)) * (b * (T - (2 * y ^ 2 - 1))) *
      (c * (T - (2 * z ^ 2 - 1))) = a * b * c * ((4 * T ^ 3 - 3 * T - C) / 4) := by
    rw [← hprod T]; ring
  rw [h6] at h5
  have hR : (y - z) ^ 2 * a + (z - x) ^ 2 * b + (x - y) ^ 2 * c = 3 / 2 * S := by
    rw [d1, d2, d3, hS]; ring
  rw [hED, hR]
  exact six_final hSpos hC2 (mul_nonneg (mul_nonneg ha hb) hc) h5

lemma kappa_five_le {a : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : a 0 + a 1 + a 2 = 1)
    {u : Fin 4 → ℝ} (hu : u ∈ torus .C) (hu1 : nsq u = 1) :
    kappa 5 (nu (massC a) u) ≤ 27 / 12500 := by
  obtain ⟨hs, hq⟩ := projections hu hu1
  have hle : ∀ A B : ℝ, kappa 5 (nu (massC a) u) ≤ _ := fun A B =>
    kappa_le (μ := nu (massC a) u) (quintic_monic A B) (quintic_natDegree A B)
  simp only [integral_quintic h0 h1] at hle
  set x := ang (0, 0) u
  set y := ang (1, 0) u
  set z := ang (2, 0) u
  -- a quintic that vanishes at all points when two of the numbers `0, |x|, |y|, |z|` agree
  have hdeg : ∀ p r : ℝ, x * (x ^ 2 - p) * (x ^ 2 - r) = 0 → y * (y ^ 2 - p) * (y ^ 2 - r) = 0 →
      z * (z ^ 2 - p) * (z ^ 2 - r) = 0 → kappa 5 (nu (massC a) u) ≤ 27 / 12500 := by
    intro p r e1 e2 e3
    refine (hle (-(p + r)) (p * r)).trans ?_
    have h : ∀ w, (quintic (-(p + r)) (p * r)).eval w = w * (w ^ 2 - p) * (w ^ 2 - r) := fun w => by
      rw [quintic_eval]; ring
    rw [h, h, h, e1, e2, e3]; norm_num
  by_cases he : x * y * z = 0
  · rcases mul_eq_zero.1 he with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hdeg (y ^ 2) (z ^ 2) (by rw [h]; ring) (by ring) (by ring)
      · exact hdeg (x ^ 2) (z ^ 2) (by ring) (by rw [h]; ring) (by ring)
    · exact hdeg (x ^ 2) (y ^ 2) (by ring) (by ring) (by rw [h]; ring)
  by_cases hD : (y - z) * (z - x) * (x - y) = 0
  · rcases mul_eq_zero.1 hD with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hdeg (x ^ 2) (y ^ 2) (by ring) (by ring) (by rw [sub_eq_zero.1 h]; ring)
      · exact hdeg (x ^ 2) (y ^ 2) (by ring) (by ring) (by rw [sub_eq_zero.1 h]; ring)
    · exact hdeg (y ^ 2) (z ^ 2) (by rw [sub_eq_zero.1 h]; ring) (by ring) (by ring)
  have haux := kappa_five_le_aux hs hq (h0 0) (h0 1) (h0 2) h1 hD
  set R := (y - z) ^ 2 * a 0 + (z - x) ^ 2 * a 1 + (x - y) ^ 2 * a 2 with hR
  set E := x * y * z * ((y - z) * (z - x) * (x - y)) with hE
  have hRpos : 0 < R := by
    have d1 : y - z ≠ 0 := fun h => hD (by rw [h]; ring)
    have d2 : z - x ≠ 0 := fun h => hD (by rw [h]; ring)
    have d3 : x - y ≠ 0 := fun h => hD (by rw [h]; ring)
    have p0 := h0 0
    have p1 := h0 1
    have p2 := h0 2
    have h3 : 0 < a 0 ∨ 0 < a 1 ∨ 0 < a 2 := by
      by_contra h; push Not at h; linarith [h.1, h.2.1, h.2.2]
    rcases h3 with h | h | h <;> positivity
  obtain ⟨A, B, e1, e2, e3⟩ := exists_quintic (r := -E * (y - z) * a 0 / R)
    (s := -E * (z - x) * a 1 / R) (t := -E * (x - y) * a 2 / R) hs he hD (by
      field_simp; rw [hR]; ring)
  refine (hle A B).trans ?_
  rw [e1, e2, e3]
  have h4 : 3 * a 1 * a 2 * (-E * (y - z) * a 0 / R) ^ 2 +
      3 * a 2 * a 0 * (-E * (z - x) * a 1 / R) ^ 2 +
      3 * a 0 * a 1 * (-E * (x - y) * a 2 / R) ^ 2 = 3 * (a 0 * a 1 * a 2) * E ^ 2 / R := by
    field_simp; rw [hR]; ring
  rw [h4, div_le_iff₀ hRpos]
  exact haux

end RotationSeparation
