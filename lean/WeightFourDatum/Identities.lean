/-
"The Weight-Four Datum", formulas from Section 2.1 and Appendix E that are not needed for the
theorems: `D_{x,y} z = ¼ [[x, y], z]` for real symmetric matrices, and its failure for octonion
matrices; the normalization `T(x × y, z) = 6 d_N(x, y, z)` of the Freudenthal product; the identity
`x * (x * x) = ⅙ ‖x‖² x` for the traceless product, and the curvature form.
-/
import WeightFourDatum.Cyclic
import WeightFourDatum.MatrixModel
import WeightFourDatum.UnitOctonions

namespace WeightFourDatum

noncomputable section

open Albert

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The associative locus -/

/-- The element of the Albert algebra with a given real symmetric matrix. Only the diagonal and the
places `(1,2)`, `(2,0)`, `(0,1)` are used. -/
def ofReal3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Albert :=
  Albert.mk (fun i => M i i) fun i => M (i + 1) (i + 2) • 1

/-- For a symmetric `M` the hermitian octonion matrix of `ofReal3 M` is `M`. -/
lemma toMatrix_ofReal3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    toMatrix (ofReal3 M) = M.map fun r => r • (1 : Oct) := by
  have h : ∀ i j, M i j = M j i := fun i j => (hM.apply i j).symm
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, ofReal3, Matrix.map_apply, h 1 0, h 0 2, h 2 1]

lemma ofReal3_mul {M N : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (hN : N.IsSymm) :
    ofReal3 M * ofReal3 N = ofReal3 ((2⁻¹ : ℝ) • (M * N + N * M)) := by
  have h : ∀ i j, M i j = M j i := fun i j => (hM.apply i j).symm
  have h' : ∀ i j, N i j = N j i := fun i j => (hN.apply i j).symm
  have h1 : (inner ℝ (1 : Oct) 1 : ℝ) = 1 := Oct.inner_one_one
  have h2 : ‖(1 : Oct)‖ = 1 := by rw [norm_eq_sqrt_real_inner, h1, Real.sqrt_one]
  ext1 i
  · fin_cases i <;>
      simp [mul_d, ofReal3, Matrix.mul_apply, Fin.sum_univ_three, real_inner_smul_left,
        real_inner_smul_right, h2, h 1 0, h 0 2, h 2 1, h' 1 0, h' 0 2, h' 2 1]
    all_goals ring
  · fin_cases i <;>
      simp [mul_o, ofReal3, Matrix.mul_apply, Fin.sum_univ_three, h 1 0, h 0 2, h 2 1, h' 1 0,
        h' 0 2, h' 2 1]
    all_goals module

/-- Section 2.1: on real symmetric matrices, `D_{x,y} z = ¼ [[x, y], z]`. -/
theorem dd_real {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hC : C.IsSymm) : ev (dd (ofReal3 A) (ofReal3 B)) (ofReal3 C) =
      ofReal3 ((4⁻¹ : ℝ) • ((A * B - B * A) * C - C * (A * B - B * A))) := by
  have h : ∀ {M N : Matrix (Fin 3) (Fin 3) ℝ}, M.IsSymm → N.IsSymm →
      ((2⁻¹ : ℝ) • (M * N + N * M)).IsSymm := fun {M N} hM hN => by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, hM.eq, hN.eq, add_comm]
  rw [ev_dd_apply, ofReal3_mul hB hC, ofReal3_mul hA hC, ofReal3_mul hA (h hB hC),
    ofReal3_mul hB (h hA hC)]
  have hs : ∀ M N, ofReal3 M - ofReal3 N = ofReal3 (M - N) := fun M N => by
    ext1 i
    · rfl
    · simp [ofReal3, sub_smul]
  rw [hs]
  congr 1
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  module

/-- Section 2.1: the formula `D_{x,y} z = ¼ [[x, y], z]`, with the products of octonion matrices, is
false on the Albert algebra. -/
theorem dd_ne_commutator : ∃ x y z : Albert, toMatrix (ev (dd x y) z) ≠
    (4⁻¹ : ℝ) • ((toMatrix x * toMatrix y - toMatrix y * toMatrix x) * toMatrix z -
      toMatrix z * (toMatrix x * toMatrix y - toMatrix y * toMatrix x)) := by
  refine ⟨off 0 (Oct.u 1), off 0 (Oct.u 2), off 1 (Oct.u 4), fun h => ?_⟩
  have h1 := congrFun (congrFun h 2) 0
  have h2 := congrArg (fun x : Oct => x.2.imK) h1
  simp [toMatrix, ev_dd_apply, mul_o, Oct.u] at h2
  have s1 : ∀ x y : Oct, (x - y).1 = x.1 - y.1 := fun _ _ => rfl
  have s2 : ∀ x y : Oct, (x - y).2 = x.2 - y.2 := fun _ _ => rfl
  simp [Oct.mk_fst, Oct.mk_snd, Oct.mul_fst, Oct.mul_snd, Oct.star_fst, Oct.star_snd,
    Oct.smul_snd, s1, s2] at h2
  norm_num at h2

/-! ### The Freudenthal product -/

/-- The traceless product `x * y = (x ∘ y)°` of the paper. -/
def star0 (x y : Albert) : Albert := x * y - (3⁻¹ * tr (x * y)) • 1

/-- The polarization of the cubic norm: `d_N(x, x, x) = N(x)`. -/
def dN (x y z : Albert) : ℝ := 6⁻¹ * (norm3 (x + y + z) - norm3 (x + y) - norm3 (y + z) -
  norm3 (x + z) + norm3 x + norm3 y + norm3 z)

lemma dN_self (x : Albert) : dN x x x = norm3 x := by
  have h : ∀ r : ℝ, norm3 (r • x) = r ^ 3 * norm3 x := fun r => by
    simp only [norm3, map_smul, smul_mul_assoc, mul_smul_comm, real_inner_smul_left,
      real_inner_smul_right, smul_eq_mul]; ring
  have h2 : x + x = (2 : ℝ) • x := (two_smul ℝ x).symm
  have h3 : (2 : ℝ) • x + x = (3 : ℝ) • x := by module
  rw [dN, h2, h3, h, h]; ring

/-- Section 2.1: `T(x × y, z) = 6 d_N(x, y, z)` for `x × y = 2 (x ∘ y)°` on `V`. -/
theorem freudenthal (x y z : V) :
    (inner ℝ ((2 : ℝ) • star0 x y) (z : Albert) : ℝ) = 6 * dN x y z := by
  have h1 : ∀ a b c : Albert, (inner ℝ a (b * c) : ℝ) = inner ℝ (b * c) a := fun a b c =>
    real_inner_comm _ _
  have h2 : ∀ a b c : Albert, (inner ℝ (a * b) c : ℝ) = inner ℝ (a * c) b := fun a b c => by
    rw [inner_mul, real_inner_comm]
  have hx := x.2
  have hy := y.2
  have hz := z.2
  rw [LinearMap.mem_ker] at hx hy hz
  rw [star0, real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_one, hz, dN]
  simp only [norm3, map_add, hx, hy, hz, add_mul, mul_add, inner_add_left, inner_add_right, h1]
  rw [mul_comm (y : Albert) x, mul_comm (z : Albert) x, mul_comm (z : Albert) y]
  rw [h2 (x : Albert) z y, h2 (y : Albert) z x, mul_comm (y : Albert) x]
  ring

/-! ### Appendix E -/

/-- Appendix E: `x * (x * x) = ⅙ ‖x‖² x` for traceless `x`. -/
theorem star0_cube (x : V) : star0 x (star0 x x) = (6⁻¹ * ‖x‖ ^ 2 : ℝ) • (x : Albert) := by
  have hx : tr (x : Albert) = 0 := x.2
  have h1 : (inner ℝ (x : Albert) (x : Albert) : ℝ) = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have h2 : tr ((x : Albert) * x) = ‖x‖ ^ 2 := by rw [← inner_eq_tr, h1]
  have h3 := Albert.cubic (x : Albert)
  rw [hx, h1] at h3
  have h4 : (x : Albert) * star0 x x =
      (6⁻¹ * ‖x‖ ^ 2 : ℝ) • (x : Albert) + norm3 (x : Albert) • 1 := by
    rw [star0, mul_sub, h3, h2, mul_smul_comm, mul_one]; module
  rw [star0, h4, map_add, map_smul, map_smul, hx, tr_one]
  simp only [smul_eq_mul]
  module

/-- Appendix E, the polarization:
`a*(b*c) + b*(c*a) + c*(a*b) = ⅙ (⟨a,b⟩ c + ⟨b,c⟩ a + ⟨c,a⟩ b)`. -/
theorem star0_polar (a b c : V) : star0 a (star0 b c) + star0 b (star0 c a) + star0 c (star0 a b) =
    (6⁻¹ : ℝ) • ((inner ℝ a b : ℝ) • (c : Albert) + (inner ℝ b c : ℝ) • (a : Albert) +
      (inner ℝ c a : ℝ) • (b : Albert)) := by
  have h1 : ∀ x y z : V, star0 x (star0 y z) = (x : Albert) * (y * z) -
      (3⁻¹ * inner ℝ (y : Albert) z : ℝ) • (x : Albert) -
      (3⁻¹ * tr ((x : Albert) * (y * z))) • 1 := fun x y z => by
    have hx : tr (x : Albert) = 0 := x.2
    simp only [star0, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, hx, smul_zero, sub_zero,
      inner_eq_tr]
  have ha : tr (a : Albert) = 0 := a.2
  have hb : tr (b : Albert) = 0 := b.2
  have hc : tr (c : Albert) = 0 := c.2
  have h2 := cubic_polar (a : Albert) b c
  rw [ha, hb, hc] at h2
  have h3 := congrArg tr h2
  simp only [map_add, map_sub, map_smul, ha, hb, hc, tr_one, smul_eq_mul] at h3
  rw [h1, h1, h1]
  change _ = (6⁻¹ : ℝ) • ((inner ℝ (a : Albert) b : ℝ) • (c : Albert) +
    (inner ℝ (b : Albert) c : ℝ) • (a : Albert) + (inner ℝ (c : Albert) a : ℝ) • (b : Albert))
  have h4 : tr ((a : Albert) * (b * c)) + tr ((b : Albert) * (c * a)) +
      tr ((c : Albert) * (a * b)) = 3 * inner ℝ (a : Albert) (b * c) := by linarith
  have h5 : (3⁻¹ * tr ((a : Albert) * (b * c)) + 3⁻¹ * tr ((b : Albert) * (c * a)) +
      3⁻¹ * tr ((c : Albert) * (a * b))) • (1 : Albert) =
      (inner ℝ (a : Albert) (b * c) : ℝ) • (1 : Albert) := by
    congr 1; linarith
  linear_combination (norm := module) h2 - h5

/-- Appendix E: the curvature form
`⟨D_{a,b} c, d⟩ = ⟨a*d, b*c⟩ - ⟨b*d, a*c⟩ + ⅓ (⟨b,c⟩⟨a,d⟩ - ⟨a,c⟩⟨b,d⟩)`. -/
theorem curvature_form (a b c d : V) : (inner ℝ (ev (dd (a : Albert) b) c) (d : Albert) : ℝ) =
    inner ℝ (star0 a d) (star0 b c) - inner ℝ (star0 b d) (star0 a c) +
      3⁻¹ * (inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d) := by
  have h1 : ∀ x y u v : Albert, (inner ℝ (star0 x y) (star0 u v) : ℝ) =
      inner ℝ (x * y) (u * v) - 3⁻¹ * (inner ℝ x y * inner ℝ u v) := fun x y u v => by
    have e : ∀ w : Albert, (inner ℝ w 1 : ℝ) = tr w := fun w => by
      rw [real_inner_comm, inner_one]
    simp only [star0, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_one, e, map_smul, tr_one, inner_eq_tr x y, inner_eq_tr u v, smul_eq_mul]
    ring
  have h2 : ∀ x y z w : Albert, (inner ℝ (x * (y * z)) w : ℝ) = inner ℝ (x * w) (y * z) :=
    fun x y z w => by rw [inner_mul, real_inner_comm]
  rw [h1, h1, ev_dd_apply, inner_sub_left, h2, h2]
  change _ = _ + 3⁻¹ * (inner ℝ (b : Albert) c * inner ℝ (a : Albert) d -
    inner ℝ (a : Albert) c * inner ℝ (b : Albert) d)
  ring

end

end WeightFourDatum
