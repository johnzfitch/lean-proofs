/-
"Three Models, One Forcing", Section 2, Theorem 5.9 and Theorem 7.3(2): the lowest-weight
representation `D_k`, `k = m/2`, in half-integral weight, and its place in the principal series.

`D_k` is the space of holomorphic functions on the upper half-plane with
`∫ |F|² y^{k-2} dx dy < ∞`. The slash action is a right action. Replacing `g` by its inverse gives a
left action with the `K̃`-types `-k, -k-2, …`. The paper uses the anti-automorphism over
`(a,b;c,d) ↦ (d,b;c,a)`, which is the inverse composed with the automorphism
`g ↦ diag(1,-1) g diag(1,-1)`. It fixes `k̃(θ)`, so the types are `k, k+2, …`.

The `K̃`-finite vectors of `D_k` are the combinations of the functions
`F_j(z) = ((z-i)/(z+i))^j (z+i)^{-k}`, `j ≥ 0`: in the disc coordinate `w = (z-i)/(z+i)` a function
of a fixed `K̃`-type is a monomial, by its Taylor expansion at `w = 0`. The map to the principal
series takes the boundary value of `F` at the point `∞`. It commutes with the group, and sends `F_j`
to the vector of `K̃`-type `k + 2j` of `π_{k/2,k}`.
-/
import ThreeModels.Reducible
import ThreeModels.SlashAction
import ThreeModels.MatrixCoefficient
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups Manifold

/-- The point `i` of the upper half-plane. -/
local notation "𝐢" => UpperHalfPlane.I

/-! ### The automorphism `diag(1,-1) g diag(1,-1)` -/

/-- The reflection `τ ↦ -conj τ` of the upper half-plane. -/
noncomputable def refl (τ : ℍ) : ℍ := ⟨-conj (τ : ℂ), by simpa using τ.im_pos⟩

lemma coe_refl (τ : ℍ) : ((refl τ : ℍ) : ℂ) = -conj (τ : ℂ) := rfl

/-- The matrix `diag(1,-1) γ diag(1,-1) = (a, -b; -c, d)`. -/
noncomputable def flipMat (γ : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]; linarith⟩

lemma flipMat_mul (γ δ : SL(2, ℝ)) : flipMat (γ * δ) = flipMat γ * flipMat δ := by
  refine Subtype.ext ?_
  change !![(γ * δ) 0 0, -(γ * δ) 0 1; -(γ * δ) 1 0, (γ * δ) 1 1] =
    !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] * !![δ 0 0, -δ 0 1; -δ 1 0, δ 1 1]
  rw [Matrix.mul_fin_two]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma jac_flipMat (γ : SL(2, ℝ)) (τ : ℍ) : jac (flipMat γ) τ = conj (jac γ (refl τ)) := by
  change ((-γ 1 0 : ℝ) : ℂ) * τ + (γ 1 1 : ℝ) = _
  simp only [jac, coe_refl, map_add, map_mul, map_neg, conj_ofReal, conj_conj]
  push_cast; ring

lemma flipMat_act (γ : SL(2, ℝ)) (τ : ℍ) : refl (flipMat γ • τ) = γ • refl τ := by
  ext
  rw [coe_refl, coe_act, coe_act, jac_flipMat, map_div₀, conj_conj, ← neg_div]
  congr 1
  change -conj (((γ 0 0 : ℝ) : ℂ) * τ + ((-γ 0 1 : ℝ) : ℂ)) = _
  simp only [coe_refl, map_add, map_mul, conj_ofReal]
  push_cast; ring

/-- The automorphism `g ↦ diag(1,-1) g diag(1,-1)` of `Mp₂(ℝ)`. The square root of the image is
`τ ↦ conj (r(-conj τ))`. -/
noncomputable def Mp.flip : Mp →* Mp where
  toFun g := ⟨flipMat g.mat, fun τ => conj (g.root (refl τ)), by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h := UpperHalfPlane.mdifferentiable_iff.1 g.holo
    intro z hz
    have hz : 0 < z.im := hz
    have hz' : 0 < (-conj z).im := by simpa using hz
    have h1 : DifferentiableAt ℂ (g.root ∘ ofComplex) (-conj z) :=
      (h _ hz').differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz')
    have h2 : DifferentiableAt ℂ (fun w => (g.root ∘ ofComplex) (-w)) (conj z) :=
      h1.comp (conj z) differentiableAt_id.neg
    have h3 := h2.conj_conj
    rw [conj_conj] at h3
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    have hw : 0 < w.im := hw
    simp only [Function.comp_apply]
    congr 2
    ext
    rw [coe_refl, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos (by simpa using hw)],
    fun τ => by rw [← map_pow, g.sq, jac_flipMat]⟩
  map_one' := by
    refine Mp.ext ?_ (by funext τ; simp)
    refine Subtype.ext ?_
    change !![((1 : SL(2, ℝ)) 0 0 : ℝ), -(1 : SL(2, ℝ)) 0 1; -(1 : SL(2, ℝ)) 1 0,
      (1 : SL(2, ℝ)) 1 1] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    refine Mp.ext (flipMat_mul _ _) ?_
    funext τ
    simp only [root_mul, map_mul, flipMat_act]

lemma Mp.flip_root (g : Mp) (τ : ℍ) : (Mp.flip g).root τ = conj (g.root (refl τ)) := rfl

lemma refl_I : refl 𝐢 = 𝐢 := by ext; rw [coe_refl, coe_I]; simp

lemma flip_act_I (g : Mp) : (Mp.flip g).mat • 𝐢 = refl (g.mat • 𝐢) := by
  have h : ∀ τ, refl (refl τ) = τ := fun τ => by ext; simp [coe_refl]
  have h1 := flipMat_act g.mat 𝐢
  rw [refl_I] at h1
  rw [← h1, h]; rfl

lemma Mp.flip_kUp (θ : ℝ) : Mp.flip (Mp.kUp θ) = Mp.kUp (-θ) := by
  refine Mp.ext_I ?_ ?_
  · rw [flip_act_I, Mp.kUp_act, Mp.kUp_act, refl_I]
  · rw [Mp.flip_root, refl_I, Mp.root_kUp_I, Mp.root_kUp_I, ← exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_div₀, conj_ofReal, conj_I, map_ofNat]
    push_cast; ring

lemma Mp.flip_nUp (x : ℝ) : Mp.flip (Mp.nUp x) = Mp.nUp (-x) := by
  refine Mp.ext_I ?_ ?_
  · rw [flip_act_I]
    ext
    rw [coe_refl, Mp.nUp_act, Mp.nUp_act, coe_I]
    simp only [map_add, conj_I, conj_ofReal]
    push_cast; ring
  · rw [Mp.flip_root, Mp.root_nUp, Mp.root_nUp, map_one]

lemma Mp.flip_aUp {y : ℝ} (hy : 0 < y) : Mp.flip (Mp.aUp y hy) = Mp.aUp y hy := by
  refine Mp.ext_I ?_ ?_
  · rw [flip_act_I]
    ext
    rw [coe_refl, Mp.aUp_act, coe_I]
    simp only [map_mul, conj_I, conj_ofReal]
    ring
  · rw [Mp.flip_root, Mp.root_aUp, Mp.root_aUp, conj_ofReal]

/-! ### The left action on functions on the upper half-plane -/

/-- The left action of `Mp₂(ℝ)` in weight `m/2` (Section 2.3): `g · F = F | flip(g)⁻¹`. -/
noncomputable def lrep (m : ℤ) (g : Mp) (F : ℍ → ℂ) : ℍ → ℂ := slash m (Mp.flip g)⁻¹ F

lemma lrep_one (m : ℤ) (F : ℍ → ℂ) : lrep m 1 F = F := by rw [lrep, map_one, inv_one, slash_one]

theorem lrep_mul (m : ℤ) (g h : Mp) (F : ℍ → ℂ) : lrep m (g * h) F = lrep m g (lrep m h F) := by
  rw [lrep, map_mul, mul_inv_rev, slash_mul]; rfl

lemma slash_add (m : ℤ) (g : Mp) (F G : ℍ → ℂ) :
    slash m g (F + G) = slash m g F + slash m g G := by
  funext τ; simp only [slash, Pi.add_apply]; ring

lemma slash_smul (m : ℤ) (g : Mp) (c : ℂ) (F : ℍ → ℂ) :
    slash m g (c • F) = c • slash m g F := by
  funext τ; simp only [slash, Pi.smul_apply, smul_eq_mul]; ring

lemma lrep_kUp (m : ℤ) (θ : ℝ) (F : ℍ → ℂ) : lrep m (Mp.kUp θ) F = slash m (Mp.kUp θ) F := by
  have h : (Mp.flip (Mp.kUp θ))⁻¹ = Mp.kUp θ := by
    rw [Mp.flip_kUp, inv_eq_iff_mul_eq_one, ← Mp.kUp_add, neg_add_cancel]
    exact Mp.ext_I (by rw [Mp.kUp_act]; simp) (by rw [Mp.root_kUp_I]; simp)
  rw [lrep, h]

lemma lrep_nUp (m : ℤ) (x : ℝ) (F : ℍ → ℂ) (τ : ℍ) :
    lrep m (Mp.nUp x) F τ = F ((Mp.nUp x).mat • τ) := by
  have h : (Mp.flip (Mp.nUp x))⁻¹ = Mp.nUp x := by
    rw [Mp.flip_nUp, inv_eq_iff_mul_eq_one, ← Mp.nUp_add, neg_add_cancel]
    exact Mp.ext_I (by ext; rw [Mp.nUp_act]; simp) (by simp)
  rw [lrep, h, slash, Mp.root_nUp, one_zpow, one_mul]

lemma lrep_aUp (m : ℤ) {y : ℝ} (hy : 0 < y) (F : ℍ → ℂ) (τ : ℍ) :
    lrep m (Mp.aUp y hy) F τ = ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ^ m *
      F ((Mp.aUp y⁻¹ (inv_pos.2 hy)).mat • τ) := by
  have h : (Mp.flip (Mp.aUp y hy))⁻¹ = Mp.aUp y⁻¹ (inv_pos.2 hy) := by
    rw [Mp.flip_aUp, inv_eq_iff_mul_eq_one]
    have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    refine Mp.ext_I ?_ ?_
    · ext
      rw [Mp.mat_mul, mul_smul, Mp.aUp_act, Mp.aUp_act, Mp.mat_one, one_smul]
      push_cast; field_simp
    · rw [Mp.root_mul, Mp.root_aUp, Mp.root_aUp, ← ofReal_mul,
        ← Real.mul_rpow hy.le (by positivity), mul_inv_cancel₀ hy.ne', Real.one_rpow, Mp.root_one,
        ofReal_one]
  rw [lrep, h, slash, Mp.root_aUp, Real.inv_rpow hy.le, ofReal_inv, inv_zpow, zpow_neg, inv_inv]

/-! ### The functions `F_j` -/

/-- The square root `(τ+i)^{1/2}`, principal branch. -/
noncomputable def qrt (τ : ℍ) : ℂ := ((τ : ℂ) + I) ^ (1 / 2 : ℂ)

/-- The disc coordinate `(τ-i)/(τ+i)`. -/
noncomputable def disc (τ : ℍ) : ℂ := ((τ : ℂ) - I) / (τ + I)

/-- `F_j(τ) = ((τ-i)/(τ+i))^j (τ+i)^{-m/2}`. -/
noncomputable def lowV (m : ℤ) (j : ℕ) (τ : ℍ) : ℂ := disc τ ^ j * qrt τ ^ (-m)

lemma add_I_ne (τ : ℍ) : (τ : ℂ) + I ≠ 0 := fun h => by
  have h1 := congrArg im h
  simp at h1
  linarith [τ.im_pos]

lemma add_I_mem (τ : ℍ) : (τ : ℂ) + I ∈ slitPlane := Or.inr (by
  have := τ.im_pos
  simp; linarith)

lemma qrt_sq (τ : ℍ) : qrt τ ^ 2 = τ + I := by
  rw [qrt, ← cpow_nat_mul]; norm_num

lemma qrt_ne (τ : ℍ) : qrt τ ≠ 0 := fun h => add_I_ne τ (by rw [← qrt_sq, h]; ring)

lemma mdiff_qrt : MDiff qrt := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z : ℂ => (z + I) ^ (1 / 2 : ℂ)) {z | 0 < z.im} := by
    intro z hz
    exact ((differentiableAt_id.add_const I).cpow_const
      (add_I_mem ⟨z, hz⟩)).differentiableWithinAt
  refine h.congr fun z hz => ?_
  simp only [Function.comp_apply, qrt]
  rw [ofComplex_apply_of_im_pos hz]

/-- `k_θτ + i = e^{-iθ} (τ+i)/j(k_θ,τ)`. -/
lemma kUp_add_I (θ : ℝ) (τ : ℍ) : (((Mp.kUp θ).mat • τ : ℍ) : ℂ) + I =
    exp (-(θ : ℂ) * I) * (τ + I) / (Mp.kUp θ).root τ ^ 2 := by
  have h := jac_ne_zero (Mp.kUp θ).mat τ
  rw [(Mp.kUp θ).sq, coe_act, div_add' _ _ _ h]
  congr 1
  change ((Real.cos θ : ℝ) : ℂ) * τ + (Real.sin θ : ℝ) + I * jac (Mp.kMat θ) τ = _
  rw [Mp.jac_kMat, exp_mul_I, cos_neg, sin_neg, ofReal_cos, ofReal_sin]
  linear_combination (sin θ : ℂ) * I_sq

/-- `k_θτ - i = e^{iθ} (τ-i)/j(k_θ,τ)`. -/
lemma kUp_sub_I (θ : ℝ) (τ : ℍ) : (((Mp.kUp θ).mat • τ : ℍ) : ℂ) - I =
    exp ((θ : ℂ) * I) * (τ - I) / (Mp.kUp θ).root τ ^ 2 := by
  have h := jac_ne_zero (Mp.kUp θ).mat τ
  rw [(Mp.kUp θ).sq, coe_act, div_sub' h]
  congr 1
  change ((Real.cos θ : ℝ) : ℂ) * τ + (Real.sin θ : ℝ) - jac (Mp.kMat θ) τ * I = _
  rw [Mp.jac_kMat, exp_mul_I, ofReal_cos, ofReal_sin]
  linear_combination (sin θ : ℂ) * I_sq

lemma disc_kUp (θ : ℝ) (τ : ℍ) :
    disc ((Mp.kUp θ).mat • τ) = exp (((2 * θ : ℝ) : ℂ) * I) * disc τ := by
  have h1 := (Mp.kUp θ).root_ne_zero τ
  have h2 := add_I_ne τ
  have h3 : exp (((2 * θ : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) / exp (-(θ : ℂ) * I) := by
    rw [← exp_sub]; congr 1; push_cast; ring
  have h4 := exp_ne_zero (-(θ : ℂ) * I)
  rw [disc, disc, kUp_add_I, kUp_sub_I, h3]
  field_simp

/-- The square root `(τ+i)^{1/2}` transforms under `k̃(θ)` with the character `e^{-iθ/2}`. -/
lemma qrt_kUp (θ : ℝ) (τ : ℍ) :
    (Mp.kUp θ).root τ * qrt ((Mp.kUp θ).mat • τ) = exp (-(θ / 2 : ℂ) * I) * qrt τ := by
  have hs : ∀ τ, ((Mp.kUp θ).root τ * qrt ((Mp.kUp θ).mat • τ)) ^ 2 =
      (exp (-(θ / 2 : ℂ) * I) * qrt τ) ^ 2 := by
    intro τ
    have h1 := (Mp.kUp θ).root_ne_zero τ
    have h2 : exp (-(θ / 2 : ℂ) * I) ^ 2 = exp (-(θ : ℂ) * I) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, qrt_sq, qrt_sq, kUp_add_I, h2]
    field_simp
  have m1 : MDiff fun τ => (Mp.kUp θ).root τ * qrt ((Mp.kUp θ).mat • τ) :=
    (Mp.kUp θ).holo.mul (mdiff_qrt.comp (mdiff_act _))
  have m2 : MDiff fun τ => exp (-(θ / 2 : ℂ) * I) * qrt τ := mdiff_qrt.const_smul _
  have h1 : (fun τ => (Mp.kUp θ).root τ * qrt ((Mp.kUp θ).mat • τ) -
      exp (-(θ / 2 : ℂ) * I) * qrt τ) * (fun τ => (Mp.kUp θ).root τ * qrt ((Mp.kUp θ).mat • τ) +
      exp (-(θ / 2 : ℂ) * I) * qrt τ) = 0 := by
    funext τ
    simp only [Pi.mul_apply, Pi.zero_apply]
    linear_combination hs τ
  rcases (UpperHalfPlane.mul_eq_zero_iff (m1.sub m2) (m1.add m2)).1 h1 with h2 | h2
  · exact sub_eq_zero.1 (congrFun h2 τ)
  · exfalso
    have h3 := congrFun h2 𝐢
    simp only [Pi.add_apply, Pi.zero_apply, Mp.kUp_act, Mp.root_kUp_I] at h3
    have h4 := mul_ne_zero (exp_ne_zero (-(θ / 2 : ℂ) * I)) (qrt_ne 𝐢)
    exact h4 (by linear_combination h3 / 2)

/-- `F_j` has `K̃`-type `m/2 + 2j`. -/
theorem lrep_kUp_lowV (m : ℤ) (j : ℕ) (θ : ℝ) :
    lrep m (Mp.kUp θ) (lowV m j) = exp ((((m + 4 * j : ℤ) / 2 : ℝ) : ℂ) * θ * I) • lowV m j := by
  funext τ
  have h1 := qrt_kUp θ τ
  have h2 := (Mp.kUp θ).root_ne_zero τ
  have h3 : (Mp.kUp θ).root τ ^ (-m) * qrt ((Mp.kUp θ).mat • τ) ^ (-m) =
      exp (((m / 2 : ℝ) : ℂ) * θ * I) * qrt τ ^ (-m) := by
    rw [← mul_zpow, h1, mul_zpow, ← exp_int_mul]
    congr 2; push_cast; ring
  rw [lrep_kUp, slash, lowV, disc_kUp, Pi.smul_apply, smul_eq_mul, lowV, mul_pow, ← exp_nat_mul]
  have h4 : exp ((((m + 4 * j : ℤ) / 2 : ℝ) : ℂ) * θ * I) =
      exp (((m / 2 : ℝ) : ℂ) * θ * I) * exp ((j : ℂ) * (((2 * θ : ℝ) : ℂ) * I)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [h4]
  linear_combination exp ((j : ℂ) * (((2 * θ : ℝ) : ℂ) * I)) * disc τ ^ j * h3

/-- **The left action by inverses** (Section 2.3). If one replaces `γ̃` by `γ̃^{-1}` in the slash
action, `k̃(θ)` acts by `F ↦ F | k̃(θ)^{-1}`, and `F_j` has the `K̃`-type `-(m/2 + 2j)`. The
automorphism `flip` in the definition of `lrep` changes the sign. -/
theorem slash_inv_kUp_lowV (m : ℤ) (j : ℕ) (θ : ℝ) :
    slash m (Mp.kUp θ)⁻¹ (lowV m j) =
      exp (-(((m + 4 * j : ℤ) / 2 : ℝ) : ℂ) * θ * I) • lowV m j := by
  have h1 : (Mp.kUp θ)⁻¹ = (Mp.flip (Mp.kUp (-θ)))⁻¹ := by rw [Mp.flip_kUp, neg_neg]
  have h2 := lrep_kUp_lowV m j (-θ)
  rw [lrep, ← h1] at h2
  rw [h2]
  congr 2; push_cast; ring

/-- For a half-integer `k = m/2`, `m` odd, the types `k + 2ℤ` and `-k + 2ℤ` have no element in
common. -/
theorem neg_type_not_mem {m : ℤ} (hm : Odd m) : ¬ ∃ j : ℤ, -(m / 2 : ℝ) = m / 2 + 2 * j := by
  rintro ⟨j, h⟩
  obtain ⟨l, rfl⟩ := hm
  have h1 : -(2 * l + 1) = 2 * j := by
    have : (-(2 * l + 1) : ℝ) = 2 * j := by push_cast at h; linarith
    exact_mod_cast this
  omega

/-! ### Boundary values at `∞` -/

/-- The filter of the neighbourhoods of the boundary point `∞` in the upper half-plane:
`|τ| → ∞`. -/
noncomputable def infH : Filter ℍ := comap ((↑) : ℍ → ℂ) (cocompact ℂ)

/-- `v` is the boundary value of `F` in weight `m/2`, as a function on `Mp₂(ℝ)`:
`v(g) = lim τ^{m/2} (g·F)(τ)` as `|τ| → ∞` in the upper half-plane. -/
def HasBval (m : ℤ) (F : ℍ → ℂ) (v : Mp → ℂ) : Prop :=
  ∀ g, Tendsto (fun τ : ℍ => ((τ : ℂ) ^ (1 / 2 : ℂ)) ^ m * lrep m g F τ) infH (𝓝 (v g))

lemma tendsto_infH {α : Type*} {l : Filter α} {f : α → ℍ} :
    Tendsto f l infH ↔ Tendsto (fun a => ‖(f a : ℂ)‖) l atTop := by
  rw [infH, tendsto_comap_iff, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  rfl

lemma tendsto_norm_infH : Tendsto (fun τ : ℍ => ‖(τ : ℂ)‖) infH atTop :=
  tendsto_infH.1 tendsto_id

instance : NeBot infH := by
  have h : Tendsto (fun n : ℕ => (⟨((n + 1 : ℝ) : ℂ) * I, by
      rw [im_ofReal_mul, I_im]; positivity⟩ : ℍ)) atTop infH := by
    rw [tendsto_infH]
    refine (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  exact (map_neBot (f := atTop)).mono h

lemma HasBval.unique {m : ℤ} {F : ℍ → ℂ} {v w : Mp → ℂ} (h1 : HasBval m F v)
    (h2 : HasBval m F w) : v = w := funext fun g => tendsto_nhds_unique (h1 g) (h2 g)

/-- **The boundary value map commutes with the group**: the boundary value of `h · F` is the right
translate of the boundary value of `F`. -/
theorem HasBval.lrep {m : ℤ} {F : ℍ → ℂ} {v : Mp → ℂ} (h : HasBval m F v) (h' : Mp) :
    HasBval m (lrep m h' F) fun g => v (g * h') := by
  intro g
  have := h (g * h')
  rwa [lrep_mul] at this

lemma HasBval.add {m : ℤ} {F G : ℍ → ℂ} {v w : Mp → ℂ} (h1 : HasBval m F v)
    (h2 : HasBval m G w) : HasBval m (F + G) (v + w) := by
  intro g
  refine ((h1 g).add (h2 g)).congr fun τ => ?_
  simp only [ThreeModels.lrep, slash_add, Pi.add_apply]; ring

lemma HasBval.smul {m : ℤ} {F : ℍ → ℂ} {v : Mp → ℂ} (c : ℂ) (h : HasBval m F v) :
    HasBval m (c • F) (c • v) := by
  intro g
  refine ((h g).const_mul c).congr fun τ => ?_
  simp only [ThreeModels.lrep, slash_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma sqrt_re_im {z : ℂ} (hz : 0 < z.im) :
    0 < (z ^ (1 / 2 : ℂ)).re ∧ 0 < (z ^ (1 / 2 : ℂ)).im := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : 0 < arg z := by
    rcases (arg_nonneg_iff.2 hz.le).lt_or_eq with h | h
    · exact h
    · exact absurd (arg_eq_zero_iff.1 h.symm).2 hz.ne'
  have h2 := arg_le_pi z
  have h3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h4 : 0 < ‖z‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _
  have h5 : arg z ≠ Real.pi := fun h => by
    rw [arg_eq_pi_iff] at h; exact hz.ne' h.2
  have h6 : arg z < Real.pi := lt_of_le_of_ne h2 h5
  rw [h3, cpow_ofReal_re, cpow_ofReal_im]
  exact ⟨mul_pos h4 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
    mul_pos h4 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩

/-- For `a`, `b` in the upper half-plane `a^{1/2}/b^{1/2} = (a/b)^{1/2}`. -/
lemma sqrt_div {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    a ^ (1 / 2 : ℂ) / b ^ (1 / 2 : ℂ) = (a / b) ^ (1 / 2 : ℂ) := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  obtain ⟨h1, h2⟩ := sqrt_re_im ha
  obtain ⟨h3, h4⟩ := sqrt_re_im hb
  have h5 : 0 < (a ^ (1 / 2 : ℂ) / b ^ (1 / 2 : ℂ)).re := by
    rw [div_re, ← add_div]
    refine div_pos (by positivity) (normSq_pos.2 fun h => ?_)
    rw [h] at h3; simp at h3
  have h6 : (a ^ (1 / 2 : ℂ) / b ^ (1 / 2 : ℂ)) ^ 2 = a / b := by
    rw [div_pow, ← cpow_nat_mul, ← cpow_nat_mul]; norm_num
  have h7 := sq_cpow_two_inv h5
  rw [h6] at h7
  rw [← h7]; norm_num

end ThreeModels
