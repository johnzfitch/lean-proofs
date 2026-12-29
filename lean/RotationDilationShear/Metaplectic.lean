/-
"Rotation, Dilation, Shear", Section 1, the sentence "For the rest of this note we work in the
`SL₂` shadow; the metaplectic lift is parallel": what the lift to `Mp₂(ℝ)` is, and that the two
orders of transport around a small rectangle agree for the lifts iff they agree in `SL₂(ℝ)`.

`Mp₂` is the group of pairs `(g, φ)` with `g ∈ SL₂(ℝ)` and a continuous square root `φ` of `cz + d`
on the upper half plane (`phi_sq`); it is the case `n = 1` of the group in the library
`HouseholderSeam`. The projection `Mp₂ → SL₂(ℝ)` is a covering map of degree two and a homomorphism
with the kernel `{1, ε}`. The file proves:

* `exists_lift_subgroup`, `liftExp`: a one-parameter subgroup of `SL₂(ℝ)` has exactly one continuous
  lift that starts at `1`, and the lift is a one-parameter subgroup of `Mp₂`. For the generators the
  lifts are computed (`liftExp_D`, `liftExp_S`, `liftExp_R`). The lift of the rotation is `ε ≠ 1` at
  `2π` and `1` at `4π` (`liftExp_R_turn`);
* `exists_lift_frame`: a frame on a simply connected surface lifts to `Mp₂`, and the lift is unique
  after its value at one point;
* `lifts_commute_step`, `lifts_commute_iff`: for constant velocities `X` and `Y` two lifted steps of
  any length commute iff the steps commute in `SL₂(ℝ)`, and all of them commute iff `[X, Y] = 0`;
* `transports_lift`: near every point the transports along `n` and along `ℓ` lift, and the two
  orders around a small rectangle agree in `Mp₂` iff they agree in `SL₂(ℝ)`.
-/
import HouseholderSeam.MetaplecticCover
import Mathlib.Topology.Algebra.Group.Matrix
import RotationDilationShear.Scalar

namespace RotationDilationShear

open Matrix NormedSpace Set Filter Topology HouseholderSeam

noncomputable section

/-! ### The group `Mp₂` over `SL₂(ℝ)` -/

/-- The group `SL₂(ℝ)`. -/
abbrev SL₂ : Type := SpecialLinearGroup (Fin 2) ℝ

/-- The metaplectic double cover of `SL₂(ℝ)`. -/
abbrev Mp₂ : Type := Mp Unit

/-- The two coordinates. -/
def coords : Fin 2 ≃ Unit ⊕ Unit where
  toFun := ![.inl (), .inr ()]
  invFun := Sum.elim (fun _ => 0) (fun _ => 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases i with ⟨⟩ | ⟨⟩ <;> rfl

/-- `Sp(2, ℝ) = SL₂(ℝ)`, as topological groups. -/
def spSL : symplecticGroup Unit ℝ ≃* SL₂ where
  toFun M := ⟨M.1.submatrix coords coords, by
    rw [det_submatrix_equiv_self]; exact SymplecticGroup.det_eq_one M.2⟩
  invFun g := ⟨g.1.submatrix coords.symm coords.symm, (mem_symplectic_unit_iff _).2 (by
    rw [det_submatrix_equiv_self, g.2])⟩
  left_inv M := Subtype.ext (by simp)
  right_inv g := Subtype.ext (by simp)
  map_mul' M N := Subtype.ext (by
    change (M.1 * N.1).submatrix coords coords = _
    rw [← submatrix_mul_equiv _ _ _ coords]; rfl)

/-- `spSL` as a homeomorphism. -/
def spSLHomeo : symplecticGroup Unit ℝ ≃ₜ SL₂ where
  toEquiv := spSL.toEquiv
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.matrix_submatrix _ _) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.matrix_submatrix _ _) _

/-- The projection `Mp₂ → SL₂(ℝ)`. -/
def proj₂ : Mp₂ →* SL₂ := spSL.toMonoidHom.comp Mp.proj

/-- The projection is a covering map. -/
theorem isCoveringMap_proj₂ : IsCoveringMap proj₂ := by
  have h : IsCoveringMap (spSLHomeo ∘ (Mp.proj : Mp₂ → symplecticGroup Unit ℝ)) := fun g => by
    have h := (Mp.isCoveringMap_proj (spSLHomeo.symm g)).homeomorph_comp spSLHomeo
    rw [Homeomorph.apply_symm_apply] at h
    exact h.to_isEvenlyCovered_preimage
  exact h

lemma continuous_proj₂ : Continuous proj₂ := isCoveringMap_proj₂.continuous

/-- The kernel of the projection is `{1, ε}`, so the cover has degree two. -/
theorem proj₂_eq_one_iff (x : Mp₂) : proj₂ x = 1 ↔ x = 1 ∨ x = Mp.eps :=
  (map_eq_one_iff spSL spSL.injective).trans (Mp.proj_eq_one_iff x)

lemma proj₂_val (x : Mp₂) : (proj₂ x).1 = x.M.1.submatrix coords coords := rfl

/-- The second component of an element of `Mp₂` is a square root of `cz + d`. -/
theorem phi_sq (x : Mp₂) (Z : siegel Unit) :
    x.φ Z ^ 2 = ((proj₂ x).1 1 0 : ℂ) * Z.1 () () + ((proj₂ x).1 1 1 : ℂ) := by
  rw [x.sq, det_unique, proj₂_val]
  simp [den, cx, Matrix.mul_apply, toBlocks₂₁, toBlocks₂₂, coords]

/-! ### One-parameter subgroups -/

/-- A continuous one-parameter subgroup `γ` of `SL₂(ℝ)` has exactly one continuous lift to `Mp₂`
that starts at `1`, and the lift is a one-parameter subgroup. -/
theorem exists_lift_subgroup {γ : ℝ → SL₂} (hγ : Continuous γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) :
    ∃ Γ : C(ℝ, Mp₂), Γ 0 = 1 ∧ (∀ t, proj₂ (Γ t) = γ t) ∧ (∀ s t, Γ (s + t) = Γ s * Γ t) ∧
      ∀ Γ' : C(ℝ, Mp₂), Γ' 0 = 1 → (∀ t, proj₂ (Γ' t) = γ t) → Γ' = Γ := by
  obtain ⟨Γ, ⟨h1, h2⟩, h3⟩ := isCoveringMap_proj₂.existsUnique_continuousMap_lifts ⟨γ, hγ⟩ 0 1
    (by rw [map_one]; exact h0.symm)
  have h2' : ∀ t, proj₂ (Γ t) = γ t := fun t => congrFun h2 t
  refine ⟨Γ, h1, h2', fun s t => ?_, fun Γ' h4 h5 => h3 Γ' ⟨h4, funext h5⟩⟩
  have h6 : (fun t => Γ (s + t)) = fun t => Γ s * Γ t :=
    isCoveringMap_proj₂.eq_of_comp_eq (by fun_prop) (continuous_const.mul Γ.continuous)
      (funext fun t => by simp only [Function.comp_apply, map_mul, h2', hadd]) 0
      (by simp only [add_zero, h1, mul_one])
  exact congrFun h6 t

open scoped Matrix.Norms.Operator

/-- The derivative of the determinant along a solution of `P' = P W` with `tr W = 0` is zero. -/
lemma hasDerivAt_det {P : ℝ → Mat} {W : Mat} {s : ℝ} (h : HasDerivAt P (P s * W) s)
    (hW : W.trace = 0) : HasDerivAt (fun s => (P s).det) 0 s := by
  have he : ∀ i j, HasDerivAt (fun s => P s i j) ((P s * W) i j) s := fun i j =>
    (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt s h
  have h1 := ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have h2 : (P s * W) 0 0 * P s 1 1 + P s 0 0 * (P s * W) 1 1 -
      ((P s * W) 0 1 * P s 1 0 + P s 0 1 * (P s * W) 1 0) = 0 := by
    rw [trace_fin_two] at hW
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (P s 0 0 * P s 1 1 - P s 0 1 * P s 1 0) * hW
  rw [h2] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => det_fin_two _)

/-- `det exp(tX) = 1` for `tr X = 0`. -/
lemma det_exp_smul {X : Mat} (hX : X.trace = 0) (t : ℝ) : (exp (t • X)).det = 1 := by
  have h : ∀ s : ℝ, HasDerivAt (fun s => (exp (s • X)).det) 0 s := fun s =>
    hasDerivAt_det (hasDerivAt_exp_smul_const (𝕂 := ℝ) X s) hX
  have h1 := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  rw [h1, zero_smul, exp_zero, det_one]

/-- `exp(tX)` as an element of `SL₂(ℝ)`, for `X` of trace zero. -/
def expSL (X : Mat) (hX : X.trace = 0) (t : ℝ) : SL₂ := ⟨exp (t • X), det_exp_smul hX t⟩

lemma exists_liftExp (X : Mat) (hX : X.trace = 0) :
    ∃ Γ : C(ℝ, Mp₂), Γ 0 = 1 ∧ (∀ t, proj₂ (Γ t) = expSL X hX t) ∧
      (∀ s t, Γ (s + t) = Γ s * Γ t) ∧
      ∀ Γ' : C(ℝ, Mp₂), Γ' 0 = 1 → (∀ t, proj₂ (Γ' t) = expSL X hX t) → Γ' = Γ :=
  exists_lift_subgroup (Continuous.subtype_mk (continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X s).continuousAt) _)
    (Subtype.ext (by change exp ((0 : ℝ) • X) = 1; rw [zero_smul, exp_zero]))
    fun s t => Subtype.ext (by
      change exp ((s + t) • X) = exp (s • X) * exp (t • X)
      rw [add_smul]
      exact exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t))

/-- The lift of the one-parameter subgroup `exp(tX)` to `Mp₂`. -/
def liftExp (X : Mat) (hX : X.trace = 0) : C(ℝ, Mp₂) := (exists_liftExp X hX).choose

section

variable {X Y : Mat} {hX : X.trace = 0} {hY : Y.trace = 0}

lemma liftExp_zero : liftExp X hX 0 = 1 := (exists_liftExp X hX).choose_spec.1

/-- The lift of `exp(tX)` lies over `exp(tX)`. -/
theorem proj₂_liftExp (t : ℝ) : (proj₂ (liftExp X hX t)).1 = exp (t • X) :=
  congrArg Subtype.val ((exists_liftExp X hX).choose_spec.2.1 t)

/-- The lift is a one-parameter subgroup. -/
theorem liftExp_add (s t : ℝ) : liftExp X hX (s + t) = liftExp X hX s * liftExp X hX t :=
  (exists_liftExp X hX).choose_spec.2.2.1 s t

/-- The square roots of `cz + d` of the lift are determined by continuity in `t`: a continuous
function `f` with `f(0) = 1` and `f(t)² = c_t z + d_t` is `φ_t(z)`. -/
lemma liftExp_phi (Z : siegel Unit) {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0 = 1)
    (h : ∀ t, f t ^ 2 = (exp (t • X) 1 0 : ℂ) * Z.1 () () + (exp (t • X) 1 1 : ℂ)) (t : ℝ) :
    (liftExp X hX t).φ Z = f t := by
  have h1 : ∀ t, (liftExp X hX t).φ Z ^ 2 = f t ^ 2 := fun t => by
    rw [phi_sq, h, proj₂_liftExp]
  have h2 : ∀ t, f t ≠ 0 := fun t ht => (liftExp X hX t).ne_zero Z
    (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h1, ht, zero_pow two_ne_zero]))
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq (f := fun t => (liftExp X hX t).φ Z) (g := f)
    ((Mp.continuous_eval Z).comp (liftExp X hX).continuous).continuousOn hf.continuousOn
    (fun t _ => h1 t) (fun {t} _ => h2 t) with h3 | h3
  · exact h3 (mem_univ t)
  · have h4 : (liftExp X hX 0).φ Z = -f 0 := h3 (mem_univ 0)
    rw [liftExp_zero, h0, Mp.one_φ] at h4
    norm_num at h4

end

lemma trace_R : R.trace = 0 := by simp [R, trace_fin_two]
lemma trace_D : D.trace = 0 := by simp [D, trace_fin_two]
lemma trace_S : S.trace = 0 := by simp [S, trace_fin_two]

/-- The lift of the dilation `exp(tD) = diag(e^t, e^{-t})` is `(exp(tD), e^{-t/2})`. -/
theorem liftExp_D (t : ℝ) (Z : siegel Unit) :
    (liftExp D trace_D t).φ Z = (Real.exp (-t / 2) : ℂ) :=
  liftExp_phi Z (f := fun t => (Real.exp (-t / 2) : ℂ)) (by fun_prop) (by simp) (fun t => by
    rw [exp_D, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    simp only [of_apply, cons_val_one, cons_val_zero, Complex.ofReal_zero, zero_mul, zero_add]
    congr 2; push_cast; ring) t

/-- The lift of the shear `exp(tS)` is `(exp(tS), 1)`. -/
theorem liftExp_S (t : ℝ) (Z : siegel Unit) : (liftExp S trace_S t).φ Z = 1 :=
  liftExp_phi Z (f := fun _ => 1) continuous_const rfl (fun t => by rw [exp_S]; simp) t

/-- The lift of the rotation `exp(tR)` has the value `e^{-it/2}` at the point `z = i`. -/
theorem liftExp_R (t : ℝ) :
    (liftExp R trace_R t).φ (basePt Unit) = Complex.exp (-(t / 2) * Complex.I) :=
  liftExp_phi _ (f := fun t : ℝ => Complex.exp (-(t / 2) * Complex.I)) (by fun_prop) (by simp)
    (fun t => by
      have h : (basePt Unit).1 () () = Complex.I := by simp [basePt]
      rw [exp_R, h, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * (-(t / 2) * Complex.I) = (-t : ℝ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp only [of_apply, cons_val_one, cons_val_zero]
      push_cast; ring) t

/-- **A full turn**: the lift of the rotation by the angle `2π` is `ε ≠ 1`, and the lift of the
rotation by `4π` is `1`. So the rotation has the period `2π` in `SL₂(ℝ)` and the period `4π` in
`Mp₂`; this is where half-integer weights enter. -/
theorem liftExp_R_turn : liftExp R trace_R (2 * Real.pi) = Mp.eps ∧
    (Mp.eps : Mp₂) ≠ 1 ∧ liftExp R trace_R (4 * Real.pi) = 1 := by
  have h1 : proj₂ (liftExp R trace_R (2 * Real.pi)) = 1 := Subtype.ext (by
    rw [proj₂_liftExp, exp_R, Real.cos_two_pi, Real.sin_two_pi, neg_zero]
    exact one_fin_two.symm)
  have h2 : liftExp R trace_R (2 * Real.pi) = Mp.eps := by
    refine ((proj₂_eq_one_iff _).1 h1).resolve_left fun h => ?_
    have h3 := liftExp_R (2 * Real.pi)
    rw [h, Mp.one_φ, show (-(((2 * Real.pi : ℝ) : ℂ) / 2) * Complex.I) =
      -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I] at h3
    norm_num at h3
  exact ⟨h2, Mp.eps_ne_one, by
    rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, liftExp_add, h2, Mp.eps_mul_self]⟩

/-! ### Frames and transports -/

/-- **The metaplectic lift of a frame**: on a simply connected, locally path connected surface `M` a
continuous frame `U : M → SL₂(ℝ)` lifts to a continuous frame with values in `Mp₂`, and the lift is
determined by its value at one point. -/
theorem exists_lift_frame {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] (U : C(M, SL₂)) (m₀ : M) (x₀ : Mp₂) (h : proj₂ x₀ = U m₀) :
    ∃! U' : C(M, Mp₂), U' m₀ = x₀ ∧ ∀ m, proj₂ (U' m) = U m := by
  obtain ⟨U', ⟨h1, h2⟩, h3⟩ :=
    isCoveringMap_proj₂.existsUnique_continuousMap_lifts U m₀ x₀ h
  exact ⟨U', ⟨h1, fun m => congrFun h2 m⟩, fun V hV => h3 V ⟨hV.1, funext hV.2⟩⟩

/-- Two `2 × 2` matrices that commute with a matrix `g` commute with each other, unless `g` is a
multiple of the identity. -/
lemma commute_of_commute {g X Y : Mat} (hX : g * X = X * g) (hY : g * Y = Y * g) :
    (∃ c : ℝ, g = c • (1 : Mat)) ∨ X * Y = Y * X := by
  have e : ∀ {A : Mat}, g * A = A * g → g 0 1 * A 1 0 = A 0 1 * g 1 0 ∧
      g 0 1 * (A 0 0 - A 1 1) = A 0 1 * (g 0 0 - g 1 1) ∧
      g 1 0 * (A 0 0 - A 1 1) = A 1 0 * (g 0 0 - g 1 1) := fun {A} hA => by
    have h1 := congrFun (congrFun hA 0) 0
    have h2 := congrFun (congrFun hA 0) 1
    have h3 := congrFun (congrFun hA 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination -h2, by linear_combination h3⟩
  obtain ⟨x1, x2, x3⟩ := e hX
  obtain ⟨y1, y2, y3⟩ := e hY
  by_cases hg : g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 - g 1 1 = 0
  · obtain ⟨h1, h2, h3⟩ := hg
    refine Or.inl ⟨g 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2]
    linarith
  · right
    have c : X 0 1 * Y 1 0 = Y 0 1 * X 1 0 ∧ X 0 1 * (Y 0 0 - Y 1 1) = Y 0 1 * (X 0 0 - X 1 1) ∧
        X 1 0 * (Y 0 0 - Y 1 1) = Y 1 0 * (X 0 0 - X 1 1) := by
      by_cases h1 : g 0 1 = 0
      · by_cases h2 : g 1 0 = 0
        · have h3 : g 0 0 - g 1 1 ≠ 0 := fun h3 => hg ⟨h1, h2, h3⟩
          have z : X 0 1 = 0 ∧ X 1 0 = 0 ∧ Y 0 1 = 0 ∧ Y 1 0 = 0 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_right h3
            exacts [by rw [← x2, h1, zero_mul], by rw [← x3, h2, zero_mul],
              by rw [← y2, h1, zero_mul], by rw [← y3, h2, zero_mul]]
          simp [z]
        · have z : X 0 1 = 0 ∧ Y 0 1 = 0 := by
            constructor <;> refine (mul_eq_zero.1 ?_).resolve_right h2
            exacts [by rw [← x1, h1, zero_mul], by rw [← y1, h1, zero_mul]]
          refine ⟨by simp [z], by simp [z], mul_left_cancel₀ h2 ?_⟩
          linear_combination X 1 0 * y3 - Y 1 0 * x3
      · have c2 : X 0 1 * (Y 0 0 - Y 1 1) = Y 0 1 * (X 0 0 - X 1 1) :=
          mul_left_cancel₀ h1 (by linear_combination X 0 1 * y2 - Y 0 1 * x2)
        refine ⟨mul_left_cancel₀ h1 ?_, c2, mul_left_cancel₀ h1 ?_⟩
        · linear_combination X 0 1 * y1 - Y 0 1 * x1
        · linear_combination (Y 0 0 - Y 1 1) * x1 - (X 0 0 - X 1 1) * y1 + g 1 0 * c2
    obtain ⟨c1, c2, c3⟩ := c
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination c1
    · linear_combination -c2
    · linear_combination c3
    · linear_combination -c1

/-- An element of `Mp₂` commutes with a lifted one-parameter subgroup if the projections commute:
both products are continuous lifts of the same path, and they agree at `0`. -/
lemma mul_liftExp_comm {Y : Mat} (hY : Y.trace = 0) {x : Mp₂}
    (h : ∀ t : ℝ, (proj₂ x).1 * exp (t • Y) = exp (t • Y) * (proj₂ x).1) (t : ℝ) :
    x * liftExp Y hY t = liftExp Y hY t * x := by
  have h1 : (fun t => x * liftExp Y hY t) = fun t => liftExp Y hY t * x :=
    isCoveringMap_proj₂.eq_of_comp_eq (continuous_const.mul (liftExp Y hY).continuous)
      ((liftExp Y hY).continuous.mul continuous_const)
      (funext fun t => Subtype.ext (by
        have h2 := h t
        rw [← proj₂_liftExp (hX := hY)] at h2
        simp only [Function.comp_apply, map_mul]; exact h2)) 0
      (by simp only [liftExp_zero, mul_one, one_mul])
  exact congrFun h1 t

/-- For velocities `X` and `Y` that do not depend on the position and for steps `s` and `t` of any
length, the lifted steps commute iff the steps commute in `SL₂(ℝ)`. If `exp(sX)` is not `±1`, then a
matrix that commutes with it commutes with `X`, so the whole paths commute. -/
theorem lifts_commute_step {X Y : Mat} (hX : X.trace = 0) (hY : Y.trace = 0) (s t : ℝ) :
    liftExp X hX s * liftExp Y hY t = liftExp Y hY t * liftExp X hX s ↔
      exp (s • X) * exp (t • Y) = exp (t • Y) * exp (s • X) := by
  constructor
  · intro h
    have h1 := congrArg (fun x => (proj₂ x).1) h
    simp only [map_mul] at h1
    rw [← proj₂_liftExp (hX := hX), ← proj₂_liftExp (hX := hY)]
    exact h1
  · intro h
    have h1 : exp (s • X) * X = X * exp (s • X) := ((Commute.refl X).smul_left s).exp_left
    rcases commute_of_commute h1 h with ⟨c, hc⟩ | h2
    · refine mul_liftExp_comm hY (fun u => ?_) t
      rw [proj₂_liftExp, hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · refine (mul_liftExp_comm hX (fun u => ?_) s).symm
      rw [proj₂_liftExp]
      exact (((show Commute X (exp (t • Y)) from h2).smul_left u).exp_left).symm

/-- For velocities `X` and `Y` that do not depend on the position, the lifted transports along `n`
and `ℓ` commute iff the transports in `SL₂(ℝ)` commute, and this is the case iff the curvature
`[X, Y]` is zero. -/
theorem lifts_commute_iff {X Y : Mat} (hX : X.trace = 0) (hY : Y.trace = 0) :
    ((∀ s t, liftExp X hX s * liftExp Y hY t = liftExp Y hY t * liftExp X hX s) ↔
      ∀ s t : ℝ, exp (s • X) * exp (t • Y) = exp (t • Y) * exp (s • X)) ∧
    ((∀ s t : ℝ, exp (s • X) * exp (t • Y) = exp (t • Y) * exp (s • X)) ↔ ⁅X, Y⁆ = 0) := by
  refine ⟨forall₂_congr (lifts_commute_step hX hY), fun h => ?_, fun h s t => ?_⟩
  · have h1 := (transports_const X Y (0 : ℝ × ℝ)).commutation_diagnostic contDiffAt_const
      contDiffAt_const
    rw [curvature_const] at h1
    refine h1.2 (Asymptotics.IsLittleO.congr_left (Asymptotics.isLittleO_zero _ _) fun q => ?_)
    simp only [viaN, viaL]
    rw [h, sub_self]
  · have h1 : Commute X Y := sub_eq_zero.1 h
    exact (((h1.smul_left s).smul_right t).exp)

/-- The determinant of a transport is one, if the velocities have trace zero: the transport has
values in `SL₂(ℝ)`. -/
theorem IsTransport.det_eq_one {W : ℝ × ℝ → Mat} {P : ℝ → ℝ → Mat} (h : IsTransport W P)
    (hW : ∀ q, (W q).trace = 0) : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), (P q.1 q.2).det = 1 := by
  obtain ⟨r, hr, H⟩ := exists_box (h.init.and h.deriv)
  refine eventually_of_box hr fun s t hs ht => ?_
  have h0 : |(0 : ℝ)| ≤ r := by rw [abs_zero]; exact hr.le
  have h1 := norm_le_of_deriv_bound (f := fun s => (P s t).det - 1) (f' := fun _ => 0) (K := 0)
    (c := 0) hr.le le_rfl le_rfl (by simp) (by simp [(H 0 t h0 ht).1])
    (fun s hs => (hasDerivAt_det (H s t hs ht).2 (hW _)).sub_const 1) (by simp) s hs
  simpa [sub_eq_zero] using h1

/-- A matrix of determinant one as an element of `SL₂(ℝ)`; for other matrices the value is `1`. -/
def toSL (A : Mat) : SL₂ := if h : A.det = 1 then ⟨A, h⟩ else 1

lemma toSL_coe {A : Mat} (h : A.det = 1) : (toSL A).1 = A :=
  congrArg Subtype.val (dite_eq_left h : toSL A = ⟨A, h⟩)

lemma continuousOn_toSL : ContinuousOn toSL {A : Mat | A.det = 1} :=
  IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr fun _ hA => toSL_coe hA)

/-- The projection has a continuous section near `1` with the value `1` at `1`. -/
lemma exists_section_one : ∃ N : Set SL₂, IsOpen N ∧ 1 ∈ N ∧ ∃ σ : SL₂ → Mp₂, ContinuousOn σ N ∧
    σ 1 = 1 ∧ ∀ g ∈ N, proj₂ (σ g) = g := by
  obtain ⟨N, hN, h1, s, hs, h⟩ := Mp.exists_local_section (1 : symplecticGroup Unit ℝ)
  have hc : Continuous fun g : SL₂ => spSL.symm g := spSLHomeo.symm.continuous
  have h2 : proj₂ (s 1) = 1 := (congrArg spSL (h 1 h1)).trans (map_one _)
  refine ⟨(fun g => spSL.symm g) ⁻¹' N, hN.preimage hc, by
    change spSL.symm 1 ∈ N; rw [map_one]; exact h1, fun g => (s 1)⁻¹ * s (spSL.symm g),
    continuousOn_const.mul (hs.comp hc.continuousOn fun _ hg => hg), ?_, fun g hg => ?_⟩
  · beta_reduce; rw [map_one, inv_mul_cancel]
  · rw [map_mul, map_inv, h2, inv_one, one_mul]
    exact (congrArg spSL (h _ hg)).trans (spSL.apply_symm_apply g)

/-- **"The metaplectic lift is parallel"**. Let `A` and `B` be the transports along `n` and along
`ℓ` near a point, for velocities of trace zero that are continuous at the point. On a small box
around the point they have lifts `A'` and `B'` to `Mp₂`: every step `ε ↦ A'(ε, η)` and
`η ↦ B'(ε, η)` is continuous and starts at `1` and lies over the step of `A` and of `B`. The two
orders around the rectangle with the sides `ε` and `η` agree in `Mp₂` iff they agree in `SL₂(ℝ)`. -/
theorem transports_lift {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ} {A B : ℝ → ℝ → Mat}
    (h : Transports Vn Vl p A B) (hn : ContinuousAt Vn p) (hl : ContinuousAt Vl p)
    (tn : ∀ q, (Vn q).trace = 0) (tl : ∀ q, (Vl q).trace = 0) :
    ∃ r > 0, ∃ A' B' : ℝ → ℝ → Mp₂, (∀ ε η, |ε| ≤ r → |η| ≤ r →
        (proj₂ (A' ε η)).1 = A ε η ∧ (proj₂ (B' ε η)).1 = B ε η) ∧
      (∀ η, |η| ≤ r → A' 0 η = 1 ∧ ContinuousOn (fun ε => A' ε η) (Icc (-r) r)) ∧
      (∀ ε, |ε| ≤ r → B' ε 0 = 1 ∧ ContinuousOn (fun η => B' ε η) (Icc (-r) r)) ∧
      ∀ ε η, |ε| ≤ r → |η| ≤ r →
        (A' ε 0 * B' ε η = B' 0 η * A' ε η ↔ viaN A B (ε, η) = viaL A B (ε, η)) := by
  have : T2Space Mp₂ := .of_injective_continuous (f := fun x : Mp₂ => (x.M, x.φ))
    (fun _ _ h => Mp.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    Mp.isInducing_pair.continuous
  obtain ⟨N, hN, h1N, σ, hσ, hσ1, hσp⟩ := exists_section_one
  have hswap : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_swap (X := ℝ) (Y := ℝ)).tendsto 0
  have cA : Tendsto (fun q : ℝ × ℝ => A q.1 q.2) (𝓝 0) (𝓝 1) := by
    refine h.along_n.tendsto_one ?_
    have h1 : ContinuousAt (fun q : ℝ × ℝ => p + q) 0 := by fun_prop
    exact ContinuousAt.comp (g := Vn) (by simpa using hn) h1
  have cB : Tendsto (fun q : ℝ × ℝ => B q.1 q.2) (𝓝 0) (𝓝 1) := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => p + q.swap) 0 := by fun_prop
    exact (h.along_l.tendsto_one (ContinuousAt.comp (g := Vl) (by simpa using hl) h1)).comp hswap
  have dA := h.along_n.det_eq_one fun q => tn _
  have dB := hswap.eventually (h.along_l.det_eq_one fun q => tl _)
  -- the sections of the transports tend to `1`
  have key : ∀ {P : ℝ × ℝ → Mat}, Tendsto P (𝓝 0) (𝓝 1) → (∀ᶠ q in 𝓝 0, (P q).det = 1) →
      (∀ᶠ q in 𝓝 (0 : ℝ × ℝ), toSL (P q) ∈ N) ∧
        Tendsto (fun q => σ (toSL (P q))) (𝓝 0) (𝓝 1) := fun {P} hP hd => by
    have h1 : Tendsto (fun q => toSL (P q)) (𝓝 0) (𝓝 1) := by
      refine IsInducing.subtypeVal.tendsto_nhds_iff.2 ?_
      exact hP.congr' (hd.mono fun q hq => (toSL_coe hq).symm)
    refine ⟨h1.eventually (hN.mem_nhds h1N), ?_⟩
    have h2 := (hσ.continuousAt (hN.mem_nhds h1N)).tendsto
    rw [hσ1] at h2
    exact h2.comp h1
  obtain ⟨nA, tA⟩ := key cA dA
  obtain ⟨nB, tB⟩ := key cB dB
  have hleft : Tendsto (fun q : ℝ × ℝ => ((q.1, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => ((q.1, 0) : ℝ × ℝ)).tendsto' _ _ rfl
  have hright : Tendsto (fun q : ℝ × ℝ => ((0, q.2) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => ((0, q.2) : ℝ × ℝ)).tendsto' _ _ rfl
  -- the lifted holonomy is near `1`, so it is not `ε`
  have hol : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), σ (toSL (A q.1 0)) * σ (toSL (B q.1 q.2)) *
      (σ (toSL (B 0 q.2)) * σ (toSL (A q.1 q.2)))⁻¹ ≠ Mp.eps := by
    have h1 := (((tA.comp hleft).mul tB).mul ((tB.comp hright).mul tA).inv)
    rw [mul_one, inv_one, mul_one] at h1
    exact h1.eventually (isOpen_ne.mem_nhds Mp.eps_ne_one.symm)
  obtain ⟨r, hr, H⟩ := exists_box ((dA.and dB).and ((nA.and nB).and (hol.and
    ((h.along_n.init.and h.along_n.deriv).and (hswap.eventually
      (h.along_l.init.and h.along_l.deriv))))))
  have h0 : |(0 : ℝ)| ≤ r := by rw [abs_zero]; exact hr.le
  have pA : ∀ ε η, |ε| ≤ r → |η| ≤ r → (proj₂ (σ (toSL (A ε η)))).1 = A ε η := fun ε η hε hη =>
    (congrArg Subtype.val (hσp _ (H ε η hε hη).2.1.1)).trans (toSL_coe (H ε η hε hη).1.1)
  have pB : ∀ ε η, |ε| ≤ r → |η| ≤ r → (proj₂ (σ (toSL (B ε η)))).1 = B ε η := fun ε η hε hη =>
    (congrArg Subtype.val (hσp _ (H ε η hε hη).2.1.2)).trans (toSL_coe (H ε η hε hη).1.2)
  have h1' : toSL 1 = 1 := Subtype.ext (toSL_coe det_one)
  refine ⟨r, hr, fun ε η => σ (toSL (A ε η)), fun ε η => σ (toSL (B ε η)),
    fun ε η hε hη => ⟨pA ε η hε hη, pB ε η hε hη⟩, fun η hη => ⟨?_, ?_⟩, fun ε hε => ⟨?_, ?_⟩,
    fun ε η hε hη => ?_⟩
  · have h2 : A 0 η = 1 := (H 0 η h0 hη).2.2.2.1.1
    beta_reduce; rw [h2, h1', hσ1]
  · refine hσ.comp (continuousOn_toSL.comp (fun ε hε => ?_) fun ε hε => ?_) fun ε hε => ?_
    · exact (H ε η (abs_le.2 hε) hη).2.2.2.1.2.continuousAt.continuousWithinAt
    · exact (H ε η (abs_le.2 hε) hη).1.1
    · exact (H ε η (abs_le.2 hε) hη).2.1.1
  · have h2 : B ε 0 = 1 := (H ε 0 hε h0).2.2.2.2.1
    beta_reduce; rw [h2, h1', hσ1]
  · refine hσ.comp (continuousOn_toSL.comp (fun η hη => ?_) fun η hη => ?_) fun η hη => ?_
    · exact (H ε η hε (abs_le.2 hη)).2.2.2.2.2.continuousAt.continuousWithinAt
    · exact (H ε η hε (abs_le.2 hη)).1.2
    · exact (H ε η hε (abs_le.2 hη)).2.1.2
  · have e1 : (proj₂ (σ (toSL (A ε 0)) * σ (toSL (B ε η)))).1 = viaN A B (ε, η) :=
      (congrArg Subtype.val (map_mul proj₂ _ _)).trans
        (congrArg₂ (· * ·) (pA ε 0 hε h0) (pB ε η hε hη))
    have e2 : (proj₂ (σ (toSL (B 0 η)) * σ (toSL (A ε η)))).1 = viaL A B (ε, η) :=
      (congrArg Subtype.val (map_mul proj₂ _ _)).trans
        (congrArg₂ (· * ·) (pB 0 η h0 hη) (pA ε η hε hη))
    constructor
    · intro h2
      rw [← e1, ← e2]; exact congrArg (fun x => (proj₂ x).1) h2
    · intro h2
      have h3 : proj₂ (σ (toSL (A ε 0)) * σ (toSL (B ε η)) *
          (σ (toSL (B 0 η)) * σ (toSL (A ε η)))⁻¹) = 1 := by
        rw [map_mul, map_inv, mul_inv_eq_one]
        exact Subtype.ext (e1.trans (h2.trans e2.symm))
      exact mul_inv_eq_one.1 (((proj₂_eq_one_iff _).1 h3).resolve_right (H ε η hε hη).2.2.1)

end

/-! Theorem 6.1 and the expansion in its proof have names in the namespace `Transports`. They can
also be used without this prefix. -/

export Transports (holonomy_isLittleO commutation_diagnostic)

end RotationDilationShear
