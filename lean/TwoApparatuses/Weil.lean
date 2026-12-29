/-
"Two Apparatuses", Theorem 3.2(ii): the oscillator (Weil) representation `ω` of the metaplectic
group on `L²(ℝ)`, for `h > 0`; the case `h < 0` is in `ShaleWeil.lean`.

The metaplectic group is the group `Mp` of the library `ThreeModels`: pairs of a matrix
`γ = (a b; c d)` in `SL₂(ℝ)` and a holomorphic square root `j̃` of `j(γ,τ) = cτ + d` on the upper
half-plane. The paper takes the existence of `ω` from the literature (Stone-von Neumann and the
Maslov cocycle). Here `ω` is constructed on the Gaussians `γ(τ,w)(t) = e^{-(ia/2) τ̄ t² + wt}`,
`a = 2πh`, by
  `ω(γ̃) γ(τ,w) = conj(j̃(τ))⁻¹ e^{-(ic/2a) w²/j̄} γ(γτ, w/j̄)`, `j̄ = conj(cτ + d)`.
This rule is multiplicative in `γ̃` and preserves all inner products of Gaussians, so it extends to
unitary operators. The operators satisfy `ω(γ̃) ρ(u) = ρ(γ·u) ω(γ̃)` for the action of `SL₂(ℝ)` on
the Heisenberg group. Uniqueness follows from Schur's lemma and the fact that `Mp` is perfect.
-/
import TwoApparatuses.Heisenberg
import ThreeModels.Metaplectic

namespace TwoApparatuses

open Complex MeasureTheory Filter Topology ComplexConjugate MatrixGroups ThreeModels
open scoped Real InnerProductSpace UpperHalfPlane

variable {a : ℝ}

lemma sl_det (γ : SL(2, ℝ)) : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

lemma conj_jac (γ : SL(2, ℝ)) (τ : ℍ) : conj (jac γ τ) = γ 1 0 * conj (τ : ℂ) + γ 1 1 := by
  rw [jac, map_add, map_mul, conj_ofReal, conj_ofReal]

lemma conj_jac_ne_zero (γ : SL(2, ℝ)) (τ : ℍ) : conj (jac γ τ) ≠ 0 :=
  (map_ne_zero _).2 (jac_ne_zero γ τ)

lemma conj_act (γ : SL(2, ℝ)) (τ : ℍ) : conj ((γ • τ : ℍ) : ℂ) =
    (γ 0 0 * conj (τ : ℂ) + γ 0 1) / conj (jac γ τ) := by
  rw [coe_act, map_div₀, map_add, map_mul, conj_ofReal, conj_ofReal]

/-! ### Invariance of the inner products -/

lemma qb_act (g : SL(2, ℝ)) (τ τ' : ℍ) :
    qb a (g • τ) (g • τ') = qb a τ τ' / (jac g τ * conj (jac g τ')) := by
  have h1 := jac_ne_zero g τ
  have h2 := conj_jac_ne_zero g τ'
  have h3 := sl_det g
  rw [qb, qb, coe_act, conj_act, div_sub_div _ _ h1 h2, ← mul_div_assoc]
  congr 1
  rw [conj_jac, jac]
  linear_combination -(I * a / 2) * ((τ : ℂ) - conj (τ' : ℂ)) * h3

lemma sq_cpow_half (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  rw [← cpow_nat_mul]; norm_num

lemma pi_div_qb_re_pos (ha : 0 < a) (τ τ' : ℍ) : 0 < ((π : ℂ) / qb a τ τ').re := by
  have h := qb_re_pos ha τ τ'
  rw [div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  have := normSq_pos.2 (qb_ne_zero ha τ τ')
  have := Real.pi_pos
  positivity

lemma qb_self (τ : ℍ) : qb a τ τ = ((a * τ.im : ℝ) : ℂ) := by
  have h : (τ : ℂ) - conj (τ : ℂ) = (2 * τ.im : ℝ) * I := by
    rw [sub_conj]; rfl
  rw [qb, h]
  push_cast
  linear_combination (-(a * τ.im) : ℂ) * I_sq

/-- The square roots in the inner products transform by the square root of the automorphy factor.
Both sides have the same square and are continuous on the connected space `ℍ × ℍ`, and both are
positive on the diagonal. -/
lemma root_qb (ha : 0 < a) (g : Mp) (τ τ' : ℍ) :
    ((π : ℂ) / qb a (g.mat • τ) (g.mat • τ')) ^ (1 / 2 : ℂ) =
      g.root τ * conj (g.root τ') * ((π : ℂ) / qb a τ τ') ^ (1 / 2 : ℂ) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℍ × ℍ → ℂ, ∀ p, Q p = ((π : ℂ) / qb a p.1 p.2) ^ (1 / 2 : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have cQ : Continuous Q := by
    rw [funext hQ]
    have h1 : Continuous fun p : ℍ × ℍ => (π : ℂ) / qb a p.1 p.2 := by
      refine continuous_const.div ?_ fun p => qb_ne_zero ha _ _
      unfold qb
      exact continuous_const.mul ((UpperHalfPlane.continuous_coe.comp continuous_fst).sub
        (continuous_conj.comp (UpperHalfPlane.continuous_coe.comp continuous_snd)))
    exact h1.cpow continuous_const fun p =>
      mem_slitPlane_iff.2 (Or.inl (pi_div_qb_re_pos ha p.1 p.2))
  have hne : ∀ p, Q p ≠ 0 := fun p h => by
    have h1 := sq_cpow_half ((π : ℂ) / qb a p.1 p.2)
    rw [← hQ, h] at h1
    have h2 := pi_div_qb_re_pos ha p.1 p.2
    rw [← h1] at h2; simp at h2
  have cg : Continuous fun τ : ℍ => g.mat • τ := (mdiff_act g.mat).continuous
  have cr : Continuous g.root := g.holo.continuous
  have h2 : Continuous fun p : ℍ × ℍ => (g.mat • p.1, g.mat • p.2) :=
    (cg.comp continuous_fst).prodMk (cg.comp continuous_snd)
  have c1 : Continuous fun p : ℍ × ℍ => Q (g.mat • p.1, g.mat • p.2) := cQ.comp h2
  have h3 : Continuous fun p : ℍ × ℍ => g.root p.1 := cr.comp continuous_fst
  have h4 : Continuous fun p : ℍ × ℍ => conj (g.root p.2) :=
    continuous_conj.comp (cr.comp continuous_snd)
  have c2 : Continuous fun p : ℍ × ℍ => g.root p.1 * conj (g.root p.2) * Q p :=
    (h3.mul h4).mul cQ
  have key := isPreconnected_univ.eq_or_eq_neg_of_sq_eq c1.continuousOn c2.continuousOn
    (fun p _ => by
      simp only [Pi.pow_apply]
      rw [hQ, hQ, sq_cpow_half, mul_pow, mul_pow, sq_cpow_half, g.sq, ← map_pow, g.sq, qb_act]
      have h1 := jac_ne_zero g.mat p.1
      have h2 := conj_jac_ne_zero g.mat p.2
      have h3 := qb_ne_zero ha p.1 p.2
      field_simp)
    (fun {p} _ => mul_ne_zero (mul_ne_zero (g.root_ne_zero _)
      ((map_ne_zero _).2 (g.root_ne_zero _))) (hne _))
  rcases key with h | h
  · have h1 := h (Set.mem_univ (τ, τ'))
    simp only [hQ] at h1
    exact h1
  · exfalso
    have h1 := h (Set.mem_univ (τ, τ))
    simp only [Pi.neg_apply, hQ] at h1
    have hr : ∀ σ : ℍ, ((π : ℂ) / qb a σ σ) ^ (1 / 2 : ℂ) =
        ((π / (a * σ.im)) ^ (1 / 2 : ℝ) : ℝ) := fun σ => by
      have := σ.im_pos
      rw [qb_self, ofReal_cpow (by positivity)]
      push_cast; rfl
    rw [hr, hr, mul_conj, ← ofReal_mul, ← ofReal_neg, ofReal_inj] at h1
    have p1 := τ.im_pos
    have p2 := (g.mat • τ).im_pos
    have p3 := normSq_pos.2 (g.root_ne_zero τ)
    have h2 : 0 < (π / (a * (g.mat • τ).im)) ^ (1 / 2 : ℝ) := by positivity
    have h3 : 0 < normSq (g.root τ) * (π / (a * τ.im)) ^ (1 / 2 : ℝ) := by positivity
    linarith

/-- The scalar `conj(j̃(τ))⁻¹ e^{-(ic/2a) w²/conj(cτ+d)}`. -/
noncomputable def wsc (a : ℝ) (g : Mp) (τ : ℍ) (w : ℂ) : ℂ :=
  (conj (g.root τ))⁻¹ * exp (-(I * (g.mat 1 0 : ℝ) / (2 * a)) * w ^ 2 / conj (jac g.mat τ))

/-- The image of the Gaussian `γ(τ,w)` under `ω(g)`. -/
noncomputable def wvec (ha : 0 < a) (g : Mp) (p : ℍ × ℂ) : L2R :=
  wsc a g p.1 p.2 • gvec ha (g.mat • p.1) (p.2 / conj (jac g.mat p.1))

/-- The rule preserves the inner products of Gaussians. -/
lemma inner_wvec (ha : 0 < a) (g : Mp) (p q : ℍ × ℂ) :
    ⟪wvec ha g p, wvec ha g q⟫_ℂ = ⟪gvec ha p.1 p.2, gvec ha q.1 q.2⟫_ℂ := by
  obtain ⟨τ, w⟩ := p
  obtain ⟨τ', w'⟩ := q
  have h1 := jac_ne_zero g.mat τ
  have h2 := conj_jac_ne_zero g.mat τ'
  have h3 := qb_ne_zero ha τ τ'
  have r1 := g.root_ne_zero τ
  have r2 : conj (g.root τ') ≠ 0 := (map_ne_zero _).2 (g.root_ne_zero τ')
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [wvec, inner_smul_left, inner_smul_right, inner_gvec]
  rw [root_qb ha]
  simp only [qb_act, wsc, map_mul, map_inv₀, conj_conj]
  have e : conj (exp (-(I * (g.mat 1 0 : ℝ) / (2 * a)) * w ^ 2 / conj (jac g.mat τ))) *
      exp (-(I * (g.mat 1 0 : ℝ) / (2 * a)) * w' ^ 2 / conj (jac g.mat τ')) *
      exp ((conj (w / conj (jac g.mat τ)) + w' / conj (jac g.mat τ')) ^ 2 /
        (4 * (qb a τ τ' / (jac g.mat τ * conj (jac g.mat τ'))))) =
      exp ((conj w + w') ^ 2 / (4 * qb a τ τ')) := by
    rw [← exp_conj, ← exp_add, ← exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_pow, conj_I, conj_ofReal, conj_conj, map_ofNat]
    have h4 : (g.mat 1 0 : ℂ) * (4 * qb a τ τ') = -(2 * a * I) *
        (jac g.mat τ - conj (jac g.mat τ')) := by
      rw [conj_jac, jac, qb]; ring
    generalize jac g.mat τ = J at *
    generalize conj (jac g.mat τ') = J' at *
    generalize qb a τ τ' = b at *
    field_simp
    linear_combination (I * (conj w ^ 2 * J' - w' ^ 2 * J)) * h4 -
      (2 * a * (J - J') * (conj w ^ 2 * J' - w' ^ 2 * J)) * I_sq
  rw [← e]
  field_simp

/-! ### Extension to `L²(ℝ)` -/

/-- Finite linear combinations with equal Gram matrices have equal norms. -/
lemma norm_linearCombination_eq {ι H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {u : ι → H} {v : ι → H'}
    (h : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) (x : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ u x‖ = ‖Finsupp.linearCombination ℂ v x‖ := by
  have h1 : ⟪Finsupp.linearCombination ℂ u x, Finsupp.linearCombination ℂ u x⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ v x, Finsupp.linearCombination ℂ v x⟫_ℂ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      inner_smul_left, inner_smul_right, h]
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1]

lemma denseRange_gvec (ha : 0 < a) :
    DenseRange (Finsupp.linearCombination ℂ fun p : ℍ × ℂ => gvec ha p.1 p.2) := by
  have h : (Set.range (Finsupp.linearCombination ℂ fun p : ℍ × ℂ => gvec ha p.1 p.2)) =
      (Submodule.span ℂ (Set.range fun p : ℍ × ℂ => gvec ha p.1 p.2) : Set L2R) := by
    rw [← Finsupp.range_linearCombination]; rfl
  rw [DenseRange, h]
  refine (dense_gvec_I ha).mono (Submodule.span_mono ?_)
  rintro _ ⟨w, rfl⟩
  exact ⟨(UpperHalfPlane.I, w), rfl⟩

/-- The isometry `ω(g)`. -/
noncomputable def weilIsom (ha : 0 < a) (g : Mp) : L2R →ₗᵢ[ℂ] L2R :=
  (Finsupp.linearCombination ℂ (wvec ha g)).extendOfIsometry (denseRange_gvec ha)
    (norm_linearCombination_eq (inner_wvec ha g))

lemma weilIsom_gvec (ha : 0 < a) (g : Mp) (τ : ℍ) (w : ℂ) : weilIsom ha g (gvec ha τ w) =
    wsc a g τ w • gvec ha (g.mat • τ) (w / conj (jac g.mat τ)) := by
  have h := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ (wvec ha g))
    (denseRange_gvec ha) (norm_linearCombination_eq (inner_wvec ha g))
    (Finsupp.single (τ, w) 1)
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h
  exact h

lemma ext_isom (ha : 0 < a) {T S : L2R →ₗᵢ[ℂ] L2R}
    (h : ∀ w, T (gvec ha UpperHalfPlane.I w) = S (gvec ha UpperHalfPlane.I w)) : T = S := by
  have h1 := ext_gvec ha (T := T.toContinuousLinearMap) (S := S.toContinuousLinearMap) h
  ext1 f
  exact congrArg (fun L : L2R →L[ℂ] L2R => L f) h1

/-- The cocycle relation of the scalars. -/
lemma wsc_mul (ha : 0 < a) (g h : Mp) (τ : ℍ) (w : ℂ) : wsc a (g * h) τ w =
    wsc a h τ w * wsc a g (h.mat • τ) (w / conj (jac h.mat τ)) := by
  have h1 := conj_jac_ne_zero h.mat τ
  have h2 := conj_jac_ne_zero g.mat (h.mat • τ)
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h3 := sl_det h.mat
  simp only [wsc, Mp.root_mul, Mp.mat_mul, jac_mul, map_mul, mul_inv]
  have e : exp (-(I * ((g.mat * h.mat) 1 0 : ℝ) / (2 * a)) * w ^ 2 /
      (conj (jac g.mat (h.mat • τ)) * conj (jac h.mat τ))) =
      exp (-(I * (h.mat 1 0 : ℝ) / (2 * a)) * w ^ 2 / conj (jac h.mat τ)) *
      exp (-(I * (g.mat 1 0 : ℝ) / (2 * a)) * (w / conj (jac h.mat τ)) ^ 2 /
        conj (jac g.mat (h.mat • τ))) := by
    rw [← exp_add]
    congr 1
    have h4 : ((g.mat * h.mat) 1 0 : ℝ) =
        ((g.mat 1 0 * h.mat 0 0 + g.mat 1 1 * h.mat 1 0 : ℝ) : ℝ) := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have h5 : (((g.mat * h.mat) 1 0 : ℝ) : ℂ) * conj (jac h.mat τ) =
        h.mat 1 0 * (conj (jac g.mat (h.mat • τ)) * conj (jac h.mat τ)) + g.mat 1 0 := by
      have h6 : conj (jac g.mat (h.mat • τ)) * conj (jac h.mat τ) =
          g.mat 1 0 * (h.mat 0 0 * conj (τ : ℂ) + h.mat 0 1) + g.mat 1 1 * conj (jac h.mat τ) := by
        rw [conj_jac g.mat, conj_act]; field_simp
      rw [h4, h6, conj_jac]
      push_cast
      linear_combination (g.mat 1 0 : ℂ) * h3
    generalize conj (jac h.mat τ) = J at *
    generalize conj (jac g.mat (h.mat • τ)) = J' at *
    field_simp
    linear_combination (-w ^ 2 : ℂ) * h5
  rw [e]
  ring

/-- `ω` as a homomorphism to the isometries of `L²(ℝ)`. -/
noncomputable def weilHom (ha : 0 < a) : Mp →* (L2R →ₗᵢ[ℂ] L2R) where
  toFun := weilIsom ha
  map_one' := ext_isom ha fun w => by
    rw [weilIsom_gvec]
    simp [wsc, jac_one]
  map_mul' g h := ext_isom ha fun w => by
    rw [LinearIsometry.coe_mul, Function.comp_apply, weilIsom_gvec, weilIsom_gvec, map_smul,
      weilIsom_gvec, smul_smul (wsc a h _ w), wsc_mul ha, Mp.mat_mul, mul_smul g.mat h.mat, jac_mul,
      map_mul, div_div, mul_comm (conj (jac h.mat UpperHalfPlane.I))]

/-- **Theorem 3.2(ii)**, `h > 0`: the oscillator representation `ω : Mp → U(L²(ℝ))`, `a = 2πh`. -/
noncomputable def weil (ha : 0 < a) : Mp →* (L2R ≃ₗᵢ[ℂ] L2R) := unitaryOfHom (weilHom ha)

/-- The oscillator representation on Gaussians. -/
theorem weil_gvec (ha : 0 < a) (g : Mp) (τ : ℍ) (w : ℂ) : weil ha g (gvec ha τ w) =
    ((conj (g.root τ))⁻¹ *
      exp (-(I * (g.mat 1 0 : ℝ) / (2 * a)) * w ^ 2 / conj (jac g.mat τ))) •
      gvec ha (g.mat • τ) (w / conj (jac g.mat τ)) := weilIsom_gvec ha g τ w

/-! ### The action on the Heisenberg group and covariance -/

/-- The action of `SL₂(ℝ)` on `H₃(ℝ)` by the automorphisms with `Q ↦ aQ + cP`, `P ↦ bQ + dP`,
`Z ↦ Z`. -/
noncomputable instance : MulDistribMulAction SL(2, ℝ) Heis where
  smul γ u := ⟨γ 1 1 * u.x + γ 1 0 * u.y, γ 0 1 * u.x + γ 0 0 * u.y, u.z⟩
  one_smul u := by
    change (⟨_, _, _⟩ : Heis) = u
    ext <;> simp
  mul_smul γ δ u := by
    change (⟨_, _, _⟩ : Heis) = ⟨_, _, _⟩
    ext
    · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, HSMul.hSMul,
        SMul.smul]
      ring
    · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, HSMul.hSMul,
        SMul.smul]
      ring
    · rfl
  smul_one γ := by
    change (⟨_, _, _⟩ : Heis) = 1
    ext <;> simp
  smul_mul γ u v := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    change (⟨_, _, _⟩ : Heis) = ⟨_, _, _⟩
    ext
    · simp only [Heis.mul_x, Heis.mul_y, HSMul.hSMul, SMul.smul]; ring
    · simp only [Heis.mul_x, Heis.mul_y, HSMul.hSMul, SMul.smul]; ring
    · simp only [Heis.mul_z, HSMul.hSMul, SMul.smul]
      linear_combination (-(u.x * v.y - u.y * v.x) / 2) * h

lemma smul_x (γ : SL(2, ℝ)) (u : Heis) : (γ • u).x = γ 1 1 * u.x + γ 1 0 * u.y := rfl
lemma smul_y (γ : SL(2, ℝ)) (u : Heis) : (γ • u).y = γ 0 1 * u.x + γ 0 0 * u.y := rfl
lemma smul_z (γ : SL(2, ℝ)) (u : Heis) : (γ • u).z = u.z := rfl

/-- **Theorem 3.2(ii), covariance**: `ω(g) ρ_h(u) = ρ_h(g·u) ω(g)`. This says that `ω(g)`
intertwines `ρ_h` with the representation obtained from the action of `SL₂(ℝ)` on `H₃(ℝ)`. -/
theorem weil_schr (ha : 0 < a) (g : Mp) (u : Heis) (f : L2R) :
    weil ha g (schr a u f) = schr a (g.mat • u) (weil ha g f) := by
  have key : (weilHom ha g).comp (schrHom a u) = (schrHom a (g.mat • u)).comp (weilHom ha g) := by
    refine ext_isom ha fun w => ?_
    change weil ha g (schr a u (gvec ha UpperHalfPlane.I w)) =
      schr a (g.mat • u) (weil ha g (gvec ha UpperHalfPlane.I w))
    generalize UpperHalfPlane.I = τ
    have h1 := conj_jac_ne_zero g.mat τ
    have h2 := sl_det g.mat
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [schr_gvec, map_smul, weil_gvec, weil_gvec, map_smul, schr_gvec, smul_smul, smul_smul,
      conj_act]
    have e1 : (w + I * a * u.y - I * a * conj (τ : ℂ) * u.x) / conj (jac g.mat τ) =
        w / conj (jac g.mat τ) + I * a * (g.mat • u).y - I * a * ((g.mat 0 0 * conj (τ : ℂ) +
          g.mat 0 1) / conj (jac g.mat τ)) * (g.mat • u).x := by
      rw [smul_x, smul_y]
      field_simp
      rw [conj_jac]
      push_cast
      linear_combination (-(I * a * (u.y - conj (τ : ℂ) * u.x)) : ℂ) * h2
    rw [e1]
    congr 1
    generalize (conj (g.root τ))⁻¹ = R
    rw [mul_left_comm _ R, mul_assoc R, ← exp_add, ← exp_add]
    congr 2
    rw [smul_x, smul_y, smul_z]
    have h3 : conj (jac g.mat τ) = g.mat 1 0 * conj (τ : ℂ) + g.mat 1 1 := conj_jac _ _
    generalize conj (jac g.mat τ) = J at *
    field_simp
    rw [h3]
    push_cast
    linear_combination (I * a ^ 2 * (conj (τ : ℂ) * u.x - u.y) *
        (g.mat 1 0 * u.y + g.mat 1 1 * u.x)) * h2 -
      (a * g.mat 1 0 * (conj (τ : ℂ) * u.x - u.y) *
        (I * conj (τ : ℂ) * a * u.x - I * a * u.y - 2 * w)) * I_sq
  exact congrArg (fun T : L2R →ₗᵢ[ℂ] L2R => T f) key

end TwoApparatuses
