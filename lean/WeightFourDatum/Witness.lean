/-
"The Weight-Four Datum", the explicit triples: the moments of Theorem 5.5, the witnesses of
Example 6.1 and the hook energies of Theorem 7.2.

All vectors lie in `H₃(ℝ)`. A symmetric real matrix is written `rl d x` with its diagonal `d` and
its entries `x` in the places `(1,2)`, `(2,0)`, `(0,1)`, counted from 0 (`toMatrix_rl`).
-/
import WeightFourDatum.Rayleigh
import WeightFourDatum.Hook
import WeightFourDatum.MatrixModel

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The symmetric real matrix with diagonal `d` and entries `x` in the places `(1,2)`, `(2,0)`,
`(0,1)`. -/
def rl (d x : Fin 3 → ℝ) : Albert := Albert.mk d fun i => x i • 1

lemma norm_one_oct : ‖(1 : Oct)‖ = 1 := by
  rw [@norm_eq_sqrt_real_inner Oct, Oct.inner_one_one, Real.sqrt_one]

lemma toMatrix_rl (d x : Fin 3 → ℝ) : toMatrix (rl d x) =
    !![d 0 • 1, x 2 • 1, x 1 • 1; x 2 • 1, d 1 • 1, x 0 • 1; x 1 • 1, x 0 • 1, d 2 • 1] := by
  simp [Albert.toMatrix, rl]

lemma rl_mul (d x e y : Fin 3 → ℝ) : rl d x * rl e y =
    rl ![d 0 * e 0 + x 1 * y 1 + x 2 * y 2, d 1 * e 1 + x 2 * y 2 + x 0 * y 0,
      d 2 * e 2 + x 0 * y 0 + x 1 * y 1]
      ![2⁻¹ * ((d 1 + d 2) * y 0 + (e 1 + e 2) * x 0 + (x 1 * y 2 + y 1 * x 2)),
        2⁻¹ * ((d 2 + d 0) * y 1 + (e 2 + e 0) * x 1 + (x 2 * y 0 + y 2 * x 0)),
        2⁻¹ * ((d 0 + d 1) * y 2 + (e 0 + e 1) * x 2 + (x 0 * y 1 + y 0 * x 1))] := by
  ext1 i
  · fin_cases i <;> simp [mul_d, rl, inner_smul_left, inner_smul_right, norm_one_oct, mul_comm]
  · fin_cases i <;> simp only [mul_o, rl, mk_d, mk_o, smul_mul_smul_comm, one_mul, star_add,
      star_smul, star_one, star_trivial] <;> simp <;> module

lemma rl_sub (d x e y : Fin 3 → ℝ) : rl d x - rl e y = rl (d - e) (x - y) := by
  ext1 i
  · rfl
  · simp only [rl, sub_o, mk_o, Pi.sub_apply, sub_smul]

lemma rl_inner (d x e y : Fin 3 → ℝ) : (inner ℝ (rl d x) (rl e y) : ℝ) =
    d 0 * e 0 + d 1 * e 1 + d 2 * e 2 + 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by
  rw [inner_def, Fin.sum_univ_three]
  simp [rl, inner_smul_left, inner_smul_right, norm_one_oct]
  ring

lemma rl_tr (d x : Fin 3 → ℝ) : tr (rl d x) = d 0 + d 1 + d 2 := by
  rw [tr_apply, Fin.sum_univ_three]; rfl

/-- `D_{x,y} z` for real symmetric matrices. -/
lemma ev_rl (d x e y f z : Fin 3 → ℝ) : ev (dd (rl d x) (rl e y)) (rl f z) =
    rl d x * (rl e y * rl f z) - rl e y * (rl d x * rl f z) := ev_dd_apply ..

/-- `a = diag(1, -1, 0)`. -/
def wa : V := ⟨rl ![1, -1, 0] ![0, 0, 0], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

/-- `b = E₁₂ + E₂₁`. -/
def wb : V := ⟨rl ![0, 0, 0] ![0, 0, 1], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

/-- `c = E₁₃ + E₃₁`. -/
def wc : V := ⟨rl ![0, 0, 0] ![0, 1, 0], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

/-- `diag(1, 1, -2)`. -/
def wd : V := ⟨rl ![1, 1, -2] ![0, 0, 0], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

/-- The matrices of the witnesses. -/
theorem toMatrix_witness : toMatrix wa = !![1, 0, 0; 0, -1, 0; 0, 0, 0] ∧
    toMatrix wb = !![0, 1, 0; 1, 0, 0; 0, 0, 0] ∧ toMatrix wc = !![0, 0, 1; 0, 0, 0; 1, 0, 0] ∧
      toMatrix wd = !![1, 0, 0; 0, 1, 0; 0, 0, -2] := by
  have h : (2 : ℝ) • (1 : Oct) = 2 := by rw [two_smul, one_add_one_eq_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wa, wb, wc, wd, toMatrix_rl, h]

/-- `h = E₂₃ + E₃₂`. -/
def wh : V := ⟨rl ![0, 0, 0] ![1, 0, 0], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

/-- `k = diag(1, 0, -1)`. -/
def wk : V := ⟨rl ![1, 0, -1] ![0, 0, 0], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

lemma rl_smul (r : ℝ) (d x : Fin 3 → ℝ) : r • rl d x = rl (r • d) (r • x) := by
  ext1 i
  · rfl
  · simp only [rl, smul_o, mk_o, Pi.smul_apply, smul_smul, smul_eq_mul]

lemma act_eq {a b c d : V} (h : (a : Albert) * (b * c) - b * (a * c) = (d : Albert)) :
    act (dd (a : Albert) b) c = d := Subtype.ext (by rw [coe_act, ev_dd_apply, h])

/-- The nine values `Dᵢ vⱼ` for the witness, and `D_{a,b} diag(1, 1, -2) = 0`. -/
lemma act_table :
    (act (dd (wa : Albert) wb) wa = (-1 : ℝ) • wb ∧ act (dd (wa : Albert) wb) wb = (1 : ℝ) • wa ∧
      act (dd (wa : Albert) wb) wc = (-2⁻¹ : ℝ) • wh) ∧
    (act (dd (wb : Albert) wc) wa = (4⁻¹ : ℝ) • wh ∧
      act (dd (wb : Albert) wc) wb = (-4⁻¹ : ℝ) • wc ∧
      act (dd (wb : Albert) wc) wc = (4⁻¹ : ℝ) • wb) ∧
    (act (dd (wc : Albert) wa) wa = (4⁻¹ : ℝ) • wc ∧
      act (dd (wc : Albert) wa) wb = (4⁻¹ : ℝ) • wh ∧
      act (dd (wc : Albert) wa) wc = (-2⁻¹ : ℝ) • wk) ∧
    act (dd (wa : Albert) wb) wd = (0 : ℝ) • wh := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> refine act_eq ?_ <;>
    rw [Submodule.coe_smul] <;> simp only [wa, wb, wc, wd, wh, wk, rl_mul, rl_sub, rl_smul] <;>
    refine congrArg₂ rl ?_ ?_ <;> funext i <;> fin_cases i <;> norm_num

/-- The inner products of the vectors `a, b, c, diag(1, 1, -2), h, k` that are used. -/
lemma inner_table : ((inner ℝ wa wa : ℝ) = 2 ∧ (inner ℝ wb wb : ℝ) = 2 ∧ (inner ℝ wc wc : ℝ) = 2 ∧
      (inner ℝ wd wd : ℝ) = 6 ∧ (inner ℝ wh wh : ℝ) = 2) ∧
    (inner ℝ wa wb : ℝ) = 0 ∧ (inner ℝ wb wc : ℝ) = 0 ∧ (inner ℝ wc wa : ℝ) = 0 ∧
      (inner ℝ wa wk : ℝ) = 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> refine (rl_inner _ _ _ _).trans ?_ <;> norm_num

/-- `‖D_{a,b}‖² = 1` and `‖D_{b,c}‖² = ‖D_{c,a}‖² = ¼`. -/
lemma norm_table : (inner ℝ (dd (wa : Albert) wb) (dd (wa : Albert) wb) : ℝ) = 1 ∧
    (inner ℝ (dd (wb : Albert) wc) (dd (wb : Albert) wc) : ℝ) = 1 / 4 ∧
    (inner ℝ (dd (wc : Albert) wa) (dd (wc : Albert) wa) : ℝ) = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [inner_dd_dd] <;> simp only [wa, wb, wc, rl_mul, rl_inner] <;>
    norm_num

/-- Theorem 5.5, the witness: `M₀ = 3` and `M₁ = -3/2`. -/
theorem witness_moments : ‖Ob wa wb wc‖ ^ 2 = 3 ∧
    (inner ℝ (Ob wa wb wc) (cross (Ob wa wb wc)) : ℝ) = -3 / 2 := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, -⟩ := act_table
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, j1, j2, j3, j4⟩ := inner_table
  obtain ⟨n1, n2, n3⟩ := norm_table
  constructor
  · rw [norm_Ob_sq, i1, i2, i3, j1, j2, j3, n1, n2, n3]; norm_num
  · rw [moment_Ob, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    simp only [real_inner_smul_left, real_inner_smul_right, i2, i3, i5, j4]
    norm_num

/-- Theorem 5.5, the witness: `w₂₇₃ = 9/8` and `w₁₀₅₃ = 15/8`. -/
theorem witness_weights : w273 (Ob wa wb wc) = 9 / 8 ∧ w1053 (Ob wa wb wc) = 15 / 8 := by
  obtain ⟨h0, h1⟩ := witness_moments
  have h2 := w_sum (Ob wa wb wc)
  have h3 := moment (Ob wa wb wc)
  have h4 : w26 (Ob wa wb wc) = 0 := by rw [w26_eq_q, q_Ob, norm_zero]; norm_num
  rw [h0, h4] at h2
  rw [h1, h4] at h3
  constructor <;> linarith

/-! ### Example 6.1 -/

lemma curv_witness : curv wa wb = 2 := by
  have h := inner_dd_self (wa : Albert) wb
  rw [norm_table.1] at h
  linarith

lemma ray_of {a b c h : V} {r x y z : ℝ} (h1 : act (dd (a : Albert) b) c = r • h)
    (hh : (inner ℝ h h : ℝ) = x) (hc : (inner ℝ c c : ℝ) = y) (hab : curv a b = z) :
    ray a b c = 2 * (r ^ 2 * x) / (z * y) := by
  rw [ray, h1, hab, norm_smul, mul_pow, ← real_inner_self_eq_norm_sq h, hh,
    ← real_inner_self_eq_norm_sq c, hc, Real.norm_eq_abs, sq_abs]

/-- Example 6.1, the Rayleigh ratios: `r = 1` for `c = a`, `r = 0` for `c = diag(1, 1, -2)` and
`r = ¼` for `c = E₁₃ + E₃₁`. -/
theorem example_ray : ray wa wb wa = 1 ∧ ray wa wb wd = 0 ∧ ray wa wb wc = 1 / 4 := by
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, -⟩ := inner_table
  refine ⟨?_, ?_, ?_⟩
  · rw [ray_of act_table.1.1 i2 i1 curv_witness]; norm_num
  · rw [ray_of act_table.2.2.2 i5 i4 curv_witness]; norm_num
  · rw [ray_of act_table.1.2.2 i5 i3 curv_witness]; norm_num

lemma ne_zero_of_inner {c : V} {x : ℝ} (h : (inner ℝ c c : ℝ) = x) (hx : x ≠ 0) : c ≠ 0 := by
  rintro rfl; rw [inner_zero_left] at h; exact hx h.symm

/-- Example 6.1, the weights `(1/12, 1/24, 7/8)`, `(0, 1/4, 3/4)` and `w₂₇₃/M₀ = 19/96`. -/
theorem example_weights :
    (w26 (dd (wa : Albert) wb ⊗ₜ[ℝ] wa) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wa‖ ^ 2 = 1 / 12 ∧
      w273 (dd (wa : Albert) wb ⊗ₜ[ℝ] wa) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wa‖ ^ 2 = 1 / 24 ∧
      w1053 (dd (wa : Albert) wb ⊗ₜ[ℝ] wa) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wa‖ ^ 2 = 7 / 8) ∧
    (w26 (dd (wa : Albert) wb ⊗ₜ[ℝ] wd) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wd‖ ^ 2 = 0 ∧
      w273 (dd (wa : Albert) wb ⊗ₜ[ℝ] wd) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wd‖ ^ 2 = 1 / 4 ∧
      w1053 (dd (wa : Albert) wb ⊗ₜ[ℝ] wd) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wd‖ ^ 2 = 3 / 4) ∧
    w273 (dd (wa : Albert) wb ⊗ₜ[ℝ] wc) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wc‖ ^ 2 = 19 / 96 := by
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, -⟩ := inner_table
  obtain ⟨r1, r2, r3⟩ := example_ray
  have h0 : curv wa wb ≠ 0 := by rw [curv_witness]; norm_num
  obtain ⟨-, ⟨a1, a2, a3⟩, -⟩ := rayleigh wa wb wa h0 (ne_zero_of_inner i1 (by norm_num))
  obtain ⟨-, ⟨b1, b2, b3⟩, -⟩ := rayleigh wa wb wd h0 (ne_zero_of_inner i4 (by norm_num))
  obtain ⟨-, ⟨c1, c2, c3⟩, -⟩ := rayleigh wa wb wc h0 (ne_zero_of_inner i3 (by norm_num))
  rw [r1] at a1 a2 a3
  rw [r2] at b1 b2 b3
  rw [r3] at c2
  refine ⟨⟨a1, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [a2]; norm_num
  · rw [a3]; norm_num
  · rw [b1]; norm_num
  · rw [b2]; norm_num
  · rw [b3]; norm_num
  · rw [c2]; norm_num

/-! ### The hook energies of Theorem 7.2 -/

/-- The energy identity (6) in the proof of Theorem 7.2: for `O = B₁ + B₂ + B₃`,
`Hᵢ = Bᵢ - ⅓ O` and a linear map `Π`, `∑ᵢ ‖Π Hᵢ‖² = ∑ᵢ ‖Π Bᵢ‖² - ⅓ ‖Π O‖²`. -/
theorem energy_identity {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : E →ₗ[ℝ] F) (B : Fin 3 → E) :
    ∑ i, ‖P (B i - (3⁻¹ : ℝ) • ∑ j, B j)‖ ^ 2 =
      ∑ i, ‖P (B i)‖ ^ 2 - 3⁻¹ * ‖P (∑ j, B j)‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, Fin.sum_univ_three, map_sub, map_add, map_smul,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (P (B 0)) (P (B 1)), real_inner_comm (P (B 0)) (P (B 2)),
    real_inner_comm (P (B 1)) (P (B 2))]
  ring

/-- The three cyclic placements `D_{a,b} ⊗ c`, `D_{b,c} ⊗ a`, `D_{c,a} ⊗ b` of the witness. -/
def Bpl : Fin 3 → T :=
  ![dd (wa : Albert) wb ⊗ₜ[ℝ] wc, dd (wb : Albert) wc ⊗ₜ[ℝ] wa, dd (wc : Albert) wa ⊗ₜ[ℝ] wb]

lemma sum_Bpl : ∑ i, Bpl i = Ob wa wb wc := by rw [Fin.sum_univ_three]; rfl

/-- The hook representatives `Hᵢ = Bᵢ - ⅓ 𝒪` are values of the hook part. -/
theorem Hpl_mem (i : Fin 3) :
    Bpl i - (3⁻¹ : ℝ) • Ob wa wb wc ∈ LinearMap.range Bhook := by
  fin_cases i
  · exact ⟨wedge2 wa wb ⊗ₜ[ℝ] wc, Bhook_tmul _ _ _⟩
  · exact ⟨wedge2 wb wc ⊗ₜ[ℝ] wa, by rw [Bhook_tmul, Ob_rotate]; rfl⟩
  · exact ⟨wedge2 wc wa ⊗ₜ[ℝ] wb, by rw [Bhook_tmul, Ob_rotate, Ob_rotate]; rfl⟩

/-- Masses and weights of the three placements: each has `r = ¼`, and `M₀` is `2`, `½`, `½`. -/
lemma placements : (‖Bpl 0‖ ^ 2 = 2 ∧ ‖Bpl 1‖ ^ 2 = 1 / 2 ∧ ‖Bpl 2‖ ^ 2 = 1 / 2) ∧
    ray wa wb wc = 1 / 4 ∧ ray wb wc wa = 1 / 4 ∧ ray wc wa wb = 1 / 4 := by
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, -⟩ := inner_table
  obtain ⟨n1, n2, n3⟩ := norm_table
  have h1 := inner_dd_self (wb : Albert) wc
  have h2 := inner_dd_self (wc : Albert) wa
  rw [n2] at h1
  rw [n3] at h2
  have hn : ∀ (X : f4) (c : V), ‖X ⊗ₜ[ℝ] c‖ ^ 2 = inner ℝ X X * inner ℝ c c := fun X c => by
    rw [TensorProduct.norm_tmul, mul_pow, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  refine ⟨⟨?_, ?_, ?_⟩, example_ray.2.2, ?_, ?_⟩
  · refine (hn _ _).trans ?_; rw [n1, i3]; norm_num
  · refine (hn _ _).trans ?_; rw [n2, i1]; norm_num
  · refine (hn _ _).trans ?_; rw [n3, i2]; norm_num
  · rw [ray_of act_table.2.1.1 i5 i1 (z := 1 / 2) (by linarith)]; norm_num
  · rw [ray_of act_table.2.2.1.2.1 i5 i2 (z := 1 / 2) (by linarith)]; norm_num

/-- Theorem 7.2, the energies of the hook part on the witness:
`∑ᵢ ‖Π_R Hᵢ‖² = 1/16, 7/32, 55/32` for `R = 26, 273, 1053`. -/
theorem hook_energies : ∑ i, w26 (Bpl i - (3⁻¹ : ℝ) • Ob wa wb wc) = 1 / 16 ∧
    ∑ i, w273 (Bpl i - (3⁻¹ : ℝ) • Ob wa wb wc) = 7 / 32 ∧
    ∑ i, w1053 (Bpl i - (3⁻¹ : ℝ) • Ob wa wb wc) = 55 / 32 := by
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, -⟩ := inner_table
  obtain ⟨n1, n2, n3⟩ := norm_table
  obtain ⟨⟨m1, m2, m3⟩, r1, r2, r3⟩ := placements
  have h1 := inner_dd_self (wb : Albert) wc
  have h2 := inner_dd_self (wc : Albert) wa
  rw [n2] at h1
  rw [n3] at h2
  have key : ∀ (a b c : V) (M : ℝ), curv a b ≠ 0 → c ≠ 0 → ray a b c = 1 / 4 →
      ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 = M → 0 < M →
      w26 (dd (a : Albert) b ⊗ₜ[ℝ] c) = M / 48 ∧ w273 (dd (a : Albert) b ⊗ₜ[ℝ] c) = 19 * M / 96 ∧
        w1053 (dd (a : Albert) b ⊗ₜ[ℝ] c) = 25 * M / 32 := fun a b c M hab hc hr hM h0 => by
    obtain ⟨-, ⟨a1, a2, a3⟩, -⟩ := rayleigh a b c hab hc
    rw [hr, hM, div_eq_iff h0.ne'] at a1 a2 a3
    rw [a1, a2, a3]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  obtain ⟨a1, a2, a3⟩ := key wa wb wc 2 (by rw [curv_witness]; norm_num)
    (ne_zero_of_inner i3 (by norm_num)) r1 m1 (by norm_num)
  obtain ⟨b1, b2, b3⟩ := key wb wc wa (1 / 2) (fun h => by rw [h] at h1; norm_num at h1)
    (ne_zero_of_inner i1 (by norm_num)) r2 m2 (by norm_num)
  obtain ⟨c1, c2, c3⟩ := key wc wa wb (1 / 2) (fun h => by rw [h] at h2; norm_num at h2)
    (ne_zero_of_inner i2 (by norm_num)) r3 m3 (by norm_num)
  have h26 : w26 (Ob wa wb wc) = 0 := by rw [w26_eq_q, q_Ob, norm_zero]; norm_num
  have e1 := energy_identity Pi26 Bpl
  have e2 := energy_identity Pi273 Bpl
  have e3 := energy_identity Pi1053 Bpl
  rw [sum_Bpl] at e1 e2 e3
  refine ⟨e1.trans ?_, e2.trans ?_, e3.trans ?_⟩
  · rw [Fin.sum_univ_three]
    change w26 _ + w26 _ + w26 _ - 3⁻¹ * w26 _ = _
    rw [h26]
    change w26 (dd (wa : Albert) wb ⊗ₜ[ℝ] wc) + w26 (dd (wb : Albert) wc ⊗ₜ[ℝ] wa) +
      w26 (dd (wc : Albert) wa ⊗ₜ[ℝ] wb) - _ = _
    rw [a1, b1, c1]; norm_num
  · rw [Fin.sum_univ_three]
    change w273 (dd (wa : Albert) wb ⊗ₜ[ℝ] wc) + w273 (dd (wb : Albert) wc ⊗ₜ[ℝ] wa) +
      w273 (dd (wc : Albert) wa ⊗ₜ[ℝ] wb) - 3⁻¹ * w273 (Ob wa wb wc) = _
    rw [a2, b2, c2, witness_weights.1]; norm_num
  · rw [Fin.sum_univ_three]
    change w1053 (dd (wa : Albert) wb ⊗ₜ[ℝ] wc) + w1053 (dd (wb : Albert) wc ⊗ₜ[ℝ] wa) +
      w1053 (dd (wc : Albert) wa ⊗ₜ[ℝ] wb) - 3⁻¹ * w1053 (Ob wa wb wc) = _
    rw [a3, b3, c3, witness_weights.2]; norm_num

end

end WeightFourDatum
