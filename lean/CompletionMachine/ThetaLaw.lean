/-
"Ramanujan's Completion Machine", Section 11, equations (14) and (15): the transformation law of the
unary theta series `Θ_χ(z) = ∑ n χ(n) q^{n²}` and of `θ(z) = ∑ q^{n²}` under `Γ₀(4f²)`. The paper
quotes it from Shimura.

The proof starts with the theta function in two variables `ϑ(v, 2z) = ∑ q^{n²} e^{2πinv}`. Its law
under `Γ₀(4)` is checked on generators, for `(1 0; 4 1)` with the functional equation of Mathlib.
The derivative of the law at `v = r/f` shows that a matrix `(a b; c d)` of `Γ₀(4f²)` permutes the
series `∑ n e^{2πirn/f} q^{n²}` by `r ↦ dr`, up to the factor `(θ(γz)/θ(z)) (cz + d)`. The finite
Fourier transform of `χ` writes `Θ_χ` as a combination of them. The character can be imprimitive.

`θ(z)` is Mathlib's `jacobiTheta (2 * z)`.
-/
import CompletionMachine.HalfLattice
import CompletionMachine.ThetaConstants
import Mathlib.Analysis.Fourier.ZMod

namespace CompletionMachine

open Complex Matrix ModularGroup CongruenceSubgroup MatrixGroups

/-! ### The law of the theta function in two variables -/

/-- The factor `cz + d` of the matrix `γ = (a b; c d)`. -/
def cocyc (g : SL(2, ℤ)) (z : ℂ) : ℂ := (g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ)

lemma coe_smul_eq (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    ((g • z : UpperHalfPlane) : ℂ) = ((g.1 0 0 : ℂ) * z + (g.1 0 1 : ℂ)) / cocyc g z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [cocyc]

lemma cocyc_ne_zero (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) : cocyc g z ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [cocyc, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im, add_re,
    mul_re, sub_zero, zero_re] at h1 h2
  have hc : g.1 1 0 = 0 := by
    have := (mul_eq_zero.1 h1).resolve_right hz.ne'
    exact_mod_cast this
  have hd : g.1 1 1 = 0 := by
    rw [hc] at h2; simpa using h2
  have := g.2
  rw [det_fin_two, hc, hd] at this
  simp at this

lemma det_eq (g : SL(2, ℤ)) : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have := g.2
  rw [det_fin_two] at this
  exact_mod_cast this

lemma cocyc_mul (g h : SL(2, ℤ)) (z : UpperHalfPlane) :
    cocyc (g * h) z = cocyc g (h • z : UpperHalfPlane) * cocyc h z := by
  have h0 := cocyc_ne_zero h z.im_pos
  rw [cocyc, cocyc, coe_smul_eq, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, add_mul, mul_div_assoc', div_mul_cancel₀ _ h0, cocyc]
  push_cast; ring

/-- The transformation law of `ϑ(v, 2z) = ∑ q^{n²} e^{2πinv}` under a matrix `γ = (a b; c d)`:
`ϑ(v, 2γz) = j e^{πi c(cz+d)v²/2} ϑ((cz+d)v, 2z)` with `j² = (-1/d)(cz+d)`. -/
def ThetaLaw (g : SL(2, ℤ)) : Prop := ∀ z : UpperHalfPlane, ∃ j : ℂ,
  j ^ 2 = (ZMod.χ₄ (g.1 1 1 : ZMod 4) : ℂ) * cocyc g z ∧
    ∀ v : ℂ, jacobiTheta₂ v (2 * (g • z : UpperHalfPlane)) =
      j * cexp (Real.pi * I * (g.1 1 0 * cocyc g z * v ^ 2 / 2)) *
        jacobiTheta₂ (cocyc g z * v) (2 * z)

lemma jacobiTheta₂_add_two_mul (v τ : ℂ) (n : ℤ) :
    jacobiTheta₂ v (τ + 2 * n) = jacobiTheta₂ v τ := by
  refine tsum_congr fun m => ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m ^ 2 * n, by push_cast; ring⟩

lemma thetaLaw_neg_one : ThetaLaw (-1) := fun z => by
  have hc : ((-1 : SL(2, ℤ)).1 1 0 : ℤ) = 0 := by simp
  have hd : ((-1 : SL(2, ℤ)).1 1 1 : ℤ) = -1 := by simp
  refine ⟨1, ?_, fun v => ?_⟩
  · rw [cocyc, hc, hd]
    have : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := by decide
    rw [this]; simp
  · have h1 : ((-1 : SL(2, ℤ)) • z : UpperHalfPlane) = z := by
      ext; rw [coe_smul_eq, cocyc, hc, hd]; simp
    rw [h1, cocyc, hc, hd]
    simp

lemma thetaLaw_T (n : ℤ) : ThetaLaw (T ^ n) := fun z => by
  have hc : ((T ^ n : SL(2, ℤ)).1 1 0 : ℤ) = 0 := by rw [coe_T_zpow]; simp
  have hd : ((T ^ n : SL(2, ℤ)).1 1 1 : ℤ) = 1 := by rw [coe_T_zpow]; simp
  refine ⟨1, ?_, fun v => ?_⟩
  · rw [cocyc, hc, hd]; simp
  · rw [coe_T_zpow_smul_eq, cocyc, hc, hd, mul_add, jacobiTheta₂_add_two_mul]
    simp

lemma thetaLaw_lowerFour (n : ℤ) : ThetaLaw (lowerFour ^ n) := fun z => by
  have hc : ((lowerFour ^ n : SL(2, ℤ)).1 1 0 : ℤ) = 4 * n := by rw [lowerFour_zpow]; simp
  have hd : ((lowerFour ^ n : SL(2, ℤ)).1 1 1 : ℤ) = 1 := by rw [lowerFour_zpow]; simp
  have ha : ((lowerFour ^ n : SL(2, ℤ)).1 0 0 : ℤ) = 1 := by rw [lowerFour_zpow]; simp
  have hb : ((lowerFour ^ n : SL(2, ℤ)).1 0 1 : ℤ) = 0 := by rw [lowerFour_zpow]; simp
  have hm := cocyc_ne_zero (lowerFour ^ n) z.im_pos
  set m := cocyc (lowerFour ^ n) z with hmdef
  have hm' : m = 4 * n * z + 1 := by rw [hmdef, cocyc, hc, hd]; push_cast; ring
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  set τ : ℂ := 2 * z with hτ
  have hτ0 : τ ≠ 0 := mul_ne_zero two_ne_zero hz0
  set σ : ℂ := 2 * ((lowerFour ^ n • z : UpperHalfPlane) : ℂ) with hσ
  have hσ' : σ = τ / m := by
    rw [hσ, coe_smul_eq, ha, hb, ← hmdef, hτ]; push_cast; ring
  have hσ0 : σ ≠ 0 := by rw [hσ']; exact div_ne_zero hτ0 hm
  have hroot : ∀ w : ℂ, w ≠ 0 →
      (-I * w) ^ (1 / 2 : ℂ) ≠ 0 ∧ ((-I * w) ^ (1 / 2 : ℂ)) ^ 2 = -I * w := fun w hw => by
    refine ⟨fun h => ?_, ?_⟩
    · rw [cpow_eq_zero_iff] at h
      exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw h.1
    · rw [← cpow_nat_mul]; norm_num
  obtain ⟨rτ, hrτ⟩ := hroot τ hτ0
  obtain ⟨rσ, hrσ⟩ := hroot σ hσ0
  refine ⟨(-I * τ) ^ (1 / 2 : ℂ) / (-I * σ) ^ (1 / 2 : ℂ), ?_, fun v => ?_⟩
  · rw [div_pow, hrτ, hrσ, hd, hσ']
    have : I ≠ 0 := I_ne_zero
    simp only [Int.cast_one, map_one, one_mul]
    field_simp
  · have e1 : -1 / σ = -1 / τ + 2 * ((-n : ℤ) : ℂ) := by
      rw [hσ', hm', hτ]; push_cast; field_simp; ring
    have e2 : m * v / τ = v / σ := by rw [hσ']; field_simp
    rw [jacobiTheta₂_functional_equation v σ, e1, jacobiTheta₂_add_two_mul,
      jacobiTheta₂_functional_equation (m * v) τ, e2]
    have e3 : cexp (-Real.pi * I * v ^ 2 / σ) =
        cexp (Real.pi * I * ((lowerFour ^ n : SL(2, ℤ)).1 1 0 * m * v ^ 2 / 2)) *
          cexp (-Real.pi * I * (m * v) ^ 2 / τ) := by
      rw [← Complex.exp_add, hc, hσ']
      congr 1
      have : (n : ℂ) = (m - 1) / (2 * τ) := by rw [hm', hτ]; field_simp; ring
      push_cast
      rw [this]; field_simp; ring
    rw [e3]
    field_simp

lemma ThetaLaw.mul {g h : SL(2, ℤ)} (hg4 : g ∈ Gamma0 4) (hg : ThetaLaw g) (hh : ThetaLaw h) :
    ThetaLaw (g * h) := fun z => by
  obtain ⟨j, hj, h1⟩ := hg (h • z)
  obtain ⟨i, hi, h2⟩ := hh z
  refine ⟨j * i, ?_, fun v => ?_⟩
  · have hd : (((g * h).1 1 1 : ℤ) : ZMod 4) = (g.1 1 1 : ZMod 4) * (h.1 1 1 : ZMod 4) := by
      have h4 : ((g.1 1 0 : ℤ) : ZMod 4) = 0 := Gamma0_mem.1 hg4
      rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      rw [h4]; ring
    rw [mul_pow, hj, hi, cocyc_mul, hd, map_mul]
    push_cast; ring
  · rw [mul_smul, h1, h2, cocyc_mul]
    have hc : ((g * h).1 1 0 : ℂ) * cocyc h z =
        g.1 1 0 + h.1 1 0 * (cocyc g (h • z : UpperHalfPlane) * cocyc h z) := by
      rw [← cocyc_mul]
      simp only [cocyc, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      linear_combination (g.1 1 0 : ℂ) * det_eq h
    have e : cexp (Real.pi * I * ((g * h).1 1 0 *
          (cocyc g (h • z : UpperHalfPlane) * cocyc h z) * v ^ 2 / 2)) =
        cexp (Real.pi * I * (g.1 1 0 * cocyc g (h • z : UpperHalfPlane) * v ^ 2 / 2)) *
          cexp (Real.pi * I * (h.1 1 0 * cocyc h z *
            (cocyc g (h • z : UpperHalfPlane) * v) ^ 2 / 2)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination Real.pi * I * v ^ 2 / 2 * cocyc g (h • z : UpperHalfPlane) * hc
    rw [e, show cocyc g (h • z : UpperHalfPlane) * cocyc h z * v =
      cocyc h z * (cocyc g (h • z : UpperHalfPlane) * v) by ring]
    ring

/-- The transformation law of `ϑ(v, 2z)` under `Γ₀(4)`. -/
theorem thetaLaw : ∀ g ∈ Gamma0 4, ThetaLaw g :=
  Gamma0_four_induction thetaLaw_neg_one thetaLaw_T thetaLaw_lowerFour
    fun _ hg _ _ h1 h2 => h1.mul hg h2

/-! ### The law for the derivative at the points of finite order -/

/-- `ϑ(v + kτ, τ)` for an integer `k`. -/
lemma jacobiTheta₂_add_int_mul (v τ : ℂ) (k : ℤ) :
    jacobiTheta₂ (v + k * τ) τ =
      cexp (-(Real.pi * I * (k ^ 2 * τ + 2 * k * v))) * jacobiTheta₂ v τ := by
  rw [jacobiTheta₂, jacobiTheta₂, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq
    fun n => cexp (-(Real.pi * I * (k ^ 2 * τ + 2 * k * v))) * jacobiTheta₂_term n v τ]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_add, Equiv.coe_addRight]
  congr 1; push_cast; ring

/-- `ϑ'(v + kτ, τ)` for an integer `k`. -/
lemma jacobiTheta₂'_add_int_mul (v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (k : ℤ) :
    jacobiTheta₂' (v + k * τ) τ = cexp (-(Real.pi * I * (k ^ 2 * τ + 2 * k * v))) *
      (jacobiTheta₂' v τ - 2 * Real.pi * I * k * jacobiTheta₂ v τ) := by
  have h1 := (hasDerivAt_jacobiTheta₂_fst (v + k * τ) hτ).comp_add_const v (k * τ)
  have h2 : HasDerivAt (fun w => cexp (-(Real.pi * I * (k ^ 2 * τ + 2 * k * w))))
      (cexp (-(Real.pi * I * (k ^ 2 * τ + 2 * k * v))) * -(2 * Real.pi * I * k)) v := by
    have : HasDerivAt (fun w : ℂ => -(Real.pi * I * (k ^ 2 * τ + 2 * k * w)))
        (-(2 * Real.pi * I * k)) v := by
      have := (((hasDerivAt_id v).const_mul (2 * k : ℂ)).const_add
        (k ^ 2 * τ)).const_mul (Real.pi * I : ℂ) |>.neg
      exact this.congr_deriv (by ring)
    exact this.cexp
  have h3 := h2.mul (hasDerivAt_jacobiTheta₂_fst v hτ)
  have h4 : (fun w => jacobiTheta₂ (w + k * τ) τ) = (fun w =>
      cexp (-(Real.pi * I * (k ^ 2 * τ + 2 * k * w)))) * fun w => jacobiTheta₂ w τ :=
    funext fun w => jacobiTheta₂_add_int_mul w τ k
  rw [h4] at h1
  rw [h1.unique h3]; ring

/-- The derivative `ϑ'(a/f, 2z) = 2πi ∑ n e^{2πian/f} q^{n²}`. -/
noncomputable def thetaPoint (f : ℕ) (a : ℤ) (z : ℂ) : ℂ := jacobiTheta₂' (a / f) (2 * z)

lemma Gamma0_four_of_level {f : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 (4 * f ^ 2)) :
    g ∈ Gamma0 4 := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hg)
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd _ 4, hc]
  exact ⟨f ^ 2 * c, by push_cast; ring⟩

/-- At level `4f` the torsion derivative acquires a quadratic phase.
This phase detects the obstruction to lowering the level of the unary theta series. -/
theorem thetaPoint_smul_phase {f : ℕ} [NeZero f] {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4)
    (c r : ℤ) (hc : g.1 1 0 = 4 * f * c) (z : UpperHalfPlane) :
    thetaPoint f r (g • z : UpperHalfPlane) =
      jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z) * cocyc g z *
        thetaPoint f (g.1 1 1 * r) z *
        ZMod.stdAddChar ((-(g.1 1 1 * c * r ^ 2) : ℤ) : ZMod f) := by
  have hf := NeZero.pos f
  have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hf.ne'
  obtain ⟨j, -, hj⟩ := thetaLaw g hg z
  have h2z : 0 < (2 * (z : ℂ)).im := by
    have := z.im_pos; simpa using this
  have h2g : 0 < (2 * ((g • z : UpperHalfPlane) : ℂ)).im := by
    have := (g • z : UpperHalfPlane).im_pos; simpa using this
  have hj' : jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z) = j := by
    rw [div_eq_iff (jacobiTheta_ne_zero h2z), jacobiTheta_eq_jacobiTheta₂,
      jacobiTheta_eq_jacobiTheta₂, hj 0]
    simp
  rw [hj']
  set m := cocyc g z with hm
  -- the derivative of the law at `v = r/f`
  have h1 := hasDerivAt_jacobiTheta₂_fst (r / f : ℂ) h2g
  have h2 : HasDerivAt (fun v : ℂ => j * cexp (Real.pi * I * (g.1 1 0 * m * v ^ 2 / 2)))
      (j * (cexp (Real.pi * I * (g.1 1 0 * m * (r / f : ℂ) ^ 2 / 2)) *
        (Real.pi * I * (g.1 1 0 * m * (r / f : ℂ))))) (r / f : ℂ) := by
    refine HasDerivAt.const_mul j (HasDerivAt.cexp ?_)
    have := (((hasDerivAt_pow 2 (r / f : ℂ)).const_mul (g.1 1 0 * m : ℂ)).div_const 2).const_mul
      (Real.pi * I : ℂ)
    convert this using 1; push_cast; ring
  have h3 : HasDerivAt (fun v : ℂ => jacobiTheta₂ (m * v) (2 * z))
      (jacobiTheta₂' (m * (r / f)) (2 * z) * m) (r / f : ℂ) :=
    (hasDerivAt_jacobiTheta₂_fst (m * (r / f : ℂ)) h2z).comp (r / f : ℂ) (hasDerivAt_const_mul m)
  have h4 := h2.mul h3
  have h5 : (fun v => jacobiTheta₂ v (2 * (g • z : UpperHalfPlane))) =
      (fun v : ℂ => j * cexp (Real.pi * I * (g.1 1 0 * m * v ^ 2 / 2))) *
        fun v : ℂ => jacobiTheta₂ (m * v) (2 * z) := funext hj
  rw [h5] at h1
  have h6 := h1.unique h4
  -- `(cz+d) r/f = dr/f + k (2z)`
  set k : ℤ := 2 * c * r with hk
  have hcC : (g.1 1 0 : ℂ) = 4 * f * c := by rw [hc]; push_cast; ring
  have e1 : m * (r / f : ℂ) = ((g.1 1 1 * r : ℤ) : ℂ) / f + k * (2 * z) := by
    rw [hm, cocyc, hcC, hk]; push_cast; field_simp; ring
  have e2 : cexp (Real.pi * I * (g.1 1 0 * m * (r / f : ℂ) ^ 2 / 2)) *
      cexp (-(Real.pi * I * (k ^ 2 * (2 * z) + 2 * k * (((g.1 1 1 * r : ℤ) : ℂ) / f)))) =
        ZMod.stdAddChar ((-(g.1 1 1 * c * r ^ 2) : ℤ) : ZMod f) := by
    rw [← Complex.exp_add, ZMod.stdAddChar_coe]
    congr 1
    rw [hm, cocyc, hcC, hk]; push_cast; field_simp; ring
  rw [thetaPoint, thetaPoint, h6, e1, jacobiTheta₂_add_int_mul, jacobiTheta₂'_add_int_mul _ h2z]
  have e3 : (g.1 1 0 : ℂ) * (r / f) = 2 * k := by rw [hcC, hk]; push_cast; field_simp; ring
  linear_combination (j * m * jacobiTheta₂' (((g.1 1 1 * r : ℤ) : ℂ) / f) (2 * z)) * e2 +
    (j * m * Real.pi * I * jacobiTheta₂ (((g.1 1 1 * r : ℤ) : ℂ) / f) (2 * z) *
      cexp (Real.pi * I * (g.1 1 0 * m * (r / f : ℂ) ^ 2 / 2)) *
      cexp (-(Real.pi * I * (k ^ 2 * (2 * z) + 2 * k * (((g.1 1 1 * r : ℤ) : ℂ) / f))))) * e3

/-- For `γ = (a b; c d) ∈ Γ₀(4f²)` the values at the points `r/f` are permuted by `r ↦ dr`:
`ϑ'(r/f, 2γz) = (θ(γz)/θ(z)) (cz+d) ϑ'(dr/f, 2z)`. -/
theorem thetaPoint_smul {f : ℕ} (hf : 0 < f) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 (4 * f ^ 2)) (r : ℤ)
    (z : UpperHalfPlane) :
    thetaPoint f r (g • z : UpperHalfPlane) =
      jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z) * cocyc g z *
        thetaPoint f (g.1 1 1 * r) z := by
  let : NeZero f := ⟨hf.ne'⟩
  obtain ⟨c, hc⟩ : ((4 * f ^ 2 : ℕ) : ℤ) ∣ g.1 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hg)
  rw [thetaPoint_smul_phase (Gamma0_four_of_level hg) (f * c) r (by rw [hc]; push_cast; ring)]
  simp

/-! ### The unary theta series -/

lemma unaryTheta_dft {f : ℕ} [NeZero f] (χ : ZMod f → ℂ) {z : ℂ} (hz : 0 < z.im) :
    2 * Real.pi * I * unaryTheta (fun n => χ n) z =
      ∑ a : ZMod f, (f : ℂ)⁻¹ * ZMod.dft χ a * thetaPoint f a.val z := by
  have h2z : 0 < (2 * z).im := by simpa using hz
  have h1 : ∀ n : ℤ, χ (n : ZMod f) =
      ∑ a : ZMod f, (f : ℂ)⁻¹ * ZMod.dft χ a * cexp (2 * Real.pi * I * n * (a.val / f)) := by
    intro n
    have h := congrFun (ZMod.dft.symm_apply_apply (χ : ZMod f → ℂ)) (n : ZMod f)
    rw [ZMod.invDFT_apply] at h
    rw [← h, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : ZMod.stdAddChar (a * (n : ZMod f)) = cexp (2 * Real.pi * I * n * (a.val / f)) := by
      have h3 : a * (n : ZMod f) = ((a.val * n : ℤ) : ZMod f) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h3, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [h2, smul_eq_mul]; ring
  have h3 : ∀ a : ZMod f, (f : ℂ)⁻¹ * ZMod.dft χ a * thetaPoint f a.val z = ∑' n : ℤ,
      (f : ℂ)⁻¹ * ZMod.dft χ a * jacobiTheta₂'_term n (a.val / f) (2 * z) := fun a => by
    rw [tsum_mul_left]; rfl
  rw [Finset.sum_congr rfl fun a _ => h3 a, ← Summable.tsum_finsetSum fun a _ =>
    ((summable_jacobiTheta₂'_term_iff _ _).2 h2z).mul_left _, unaryTheta, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [h1 n, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [jacobiTheta₂'_term, jacobiTheta₂_term, Complex.exp_add, qSq,
    show Real.pi * I * (n : ℂ) ^ 2 * (2 * z) = 2 * Real.pi * I * (n : ℂ) ^ 2 * z by ring]
  ring

lemma unaryTheta_eq_sum {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) {z : ℂ} (hz : 0 < z.im) :
    2 * Real.pi * I * unaryTheta (fun n => χ n) z =
      ∑ a : ZMod f, (f : ℂ)⁻¹ * ZMod.dft χ a * thetaPoint f a.val z :=
  unaryTheta_dft χ hz

lemma thetaPoint_congr {f : ℕ} (hf : 0 < f) {a b : ℤ} (h : (a : ZMod f) = b) (z : ℂ) :
    thetaPoint f a z = thetaPoint f b z := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a f).1 h.symm
  have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hf.ne'
  have h1 : (a / f : ℂ) = b / f + k := by
    have : (a : ℂ) = b + f * k := by
      have := congrArg (Int.cast (R := ℂ)) hk
      push_cast at this; linear_combination this
    rw [this]; field_simp
  rw [thetaPoint, thetaPoint, h1]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂'_term, jacobiTheta₂'_term, jacobiTheta₂_term, jacobiTheta₂_term]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n * k, by push_cast; ring⟩

/-- **Section 11**, equation (15): for `γ = (a b; c d) ∈ Γ₀(4f²)` and a Dirichlet character `χ`
modulo `f`, `Θ_χ(γz) = χ(d) (θ(γz)/θ(z)) (cz + d) Θ_χ(z)`. -/
theorem unaryTheta_smul {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
      χ (g.1 1 1 : ZMod f) * (jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)) *
        cocyc g z * unaryTheta (fun n => χ n) z := by
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  -- `d` is a unit modulo `f`
  have hunit : (g.1 1 1 : ZMod f) * (g.1 0 0 : ZMod f) = 1 := by
    have hc : ((g.1 1 0 : ℤ) : ZMod f) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine dvd_trans ?_ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hg))
      exact ⟨4 * f, by push_cast; ring⟩
    have := g.2
    rw [det_fin_two] at this
    have := congrArg (Int.cast (R := ZMod f)) this
    push_cast at this
    rw [hc, mul_zero, sub_zero, mul_comm] at this
    exact this
  set u : (ZMod f)ˣ := ⟨g.1 1 1, g.1 0 0, hunit, by rw [mul_comm]; exact hunit⟩ with hu
  have hdft : ∀ b : ZMod f, ZMod.dft χ (u⁻¹.val * b) = χ (g.1 1 1 : ZMod f) * ZMod.dft χ b := by
    intro b
    rw [← ZMod.dft_comp_unitMul]
    have : (fun j => χ (u.val * j)) = fun j => χ (g.1 1 1 : ZMod f) * χ j :=
      funext fun j => by rw [map_mul]
    rw [this, ZMod.dft_const_mul]
  have h0 : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  refine mul_left_cancel₀ h0 ?_
  rw [unaryTheta_eq_sum χ (g • z).im_pos]
  set j := jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)
  have h1 : ∀ a : ZMod f, (f : ℂ)⁻¹ * ZMod.dft χ a * thetaPoint f a.val (g • z : UpperHalfPlane) =
      j * cocyc g z * ((f : ℂ)⁻¹ * ZMod.dft χ a * thetaPoint f (u.val * a).val z) := fun a => by
    rw [thetaPoint_smul hf hg, thetaPoint_congr hf (b := (u.val * a).val) (by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])]
    ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum]
  have h2 : ∑ a : ZMod f, (f : ℂ)⁻¹ * ZMod.dft χ a * thetaPoint f (u.val * a).val z =
      ∑ b : ZMod f, (f : ℂ)⁻¹ * ZMod.dft χ (u⁻¹.val * b) * thetaPoint f b.val z := by
    refine Fintype.sum_equiv u.mulLeft _ _ fun a => ?_
    rw [Units.mulLeft_apply, ← mul_assoc, Units.inv_mul, one_mul]
  rw [h2, show 2 * (Real.pi : ℂ) * I * (χ (g.1 1 1 : ZMod f) * j * cocyc g z *
    unaryTheta (fun n => χ n) z) = χ (g.1 1 1 : ZMod f) * j * cocyc g z *
      (2 * Real.pi * I * unaryTheta (fun n => χ n) z) by ring, unaryTheta_eq_sum χ z.im_pos,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hdft]; ring

/-- **Section 11**, equation (14), second relation: `(θ(γz)/θ(z))² = (-1/d)(cz + d)` for
`γ = (a b; c d) ∈ Γ₀(4)`, where `θ(z) = ∑ q^{n²}`. -/
theorem theta_quotient_sq {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4) (z : UpperHalfPlane) :
    (jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)) ^ 2 =
      (ZMod.χ₄ (g.1 1 1 : ZMod 4) : ℂ) * cocyc g z := by
  obtain ⟨j, h1, h2⟩ := thetaLaw g hg z
  have h2z : 0 < (2 * (z : ℂ)).im := by
    have := z.im_pos; simpa using this
  rw [← h1, jacobiTheta_eq_jacobiTheta₂, h2 0]
  congr 1
  rw [div_eq_iff (jacobiTheta_ne_zero h2z), jacobiTheta_eq_jacobiTheta₂]
  simp
/-- **Section 11**, equation (14), first relation: for `γ = (a b; c d) ∈ Γ₀(4f²)`,
`Θ_χ(γz) = χ(d) (-1/d) (θ(γz)/θ(z))³ Θ_χ(z)`. -/
theorem unaryTheta_smul_cube {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
      χ (g.1 1 1 : ZMod f) * (ZMod.χ₄ (g.1 1 1 : ZMod 4) : ℂ) *
        (jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)) ^ 3 *
          unaryTheta (fun n => χ n) z := by
  have hg4 := Gamma0_four_of_level hg
  have h1 := theta_quotient_sq hg4 z
  have h2 : (ZMod.χ₄ (g.1 1 1 : ZMod 4) : ℂ) ^ 2 = 1 := by
    have h3 : (g.1 1 1 : ZMod 4) * (g.1 0 0 : ZMod 4) = 1 := by
      have hc : ((g.1 1 0 : ℤ) : ZMod 4) = 0 := Gamma0_mem.1 hg4
      have := g.2
      rw [det_fin_two] at this
      have := congrArg (Int.cast (R := ZMod 4)) this
      push_cast at this
      rw [hc, mul_zero, sub_zero, mul_comm] at this
      exact this
    have h4 : ∀ x y : ZMod 4, x * y = 1 → ZMod.χ₄ x ^ 2 = 1 := by decide
    exact_mod_cast h4 _ _ h3
  rw [unaryTheta_smul χ hg z, pow_succ _ 2, h1]
  linear_combination -(χ (g.1 1 1 : ZMod f) *
    (jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)) * cocyc g z *
      unaryTheta (fun n => χ n) z) * h2

end CompletionMachine
