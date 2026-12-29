# The Substrate: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`the-substrate`](https://github.com/johnzfitch/the-substrate). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Equation (1), the Möbius action

`g τ = (aτ + b)/(cτ + d)`. The action of `SL(2, ℝ)` on the upper half-plane is transitive. `moebius g` is the formula as a map on complex numbers, and `coe_smul_eq` says that it is Mathlib's action.

```lean
-- Laplacian.lean
noncomputable def cocycle (g : SL(2, ℝ)) (τ : ℂ) : ℂ := g 1 0 * τ + g 1 1

noncomputable def moebius (g : SL(2, ℝ)) (τ : ℂ) : ℂ := (g 0 0 * τ + g 0 1) / cocycle g τ

theorem coe_smul_eq (g : SL(2, ℝ)) (τ : UpperHalfPlane) :
    ((g • τ : UpperHalfPlane) : ℂ) = moebius g τ
```

```lean
-- Homogeneous.lean
theorem transitive (τ τ' : ℍ) : ∃ g : SL(2, ℝ), g • τ = τ'
```

## Equation (2), the stabilizer of `i`

`Stab(i) = SO(2)`, the rotation matrices with `θ ∈ [0, 2π)`.

```lean
-- Homogeneous.lean
noncomputable def rot (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![cos θ, sin θ; -sin θ, cos θ], by simp [Matrix.det_fin_two, ← sq]⟩

theorem stabilizer_I (g : SL(2, ℝ)) :
    g ∈ MulAction.stabilizer SL(2, ℝ) I ↔ ∃ θ ∈ Ico 0 (2 * π), g = rot θ
```

## Equation (3), the half-plane as a homogeneous space

`ℍ ≅ SL(2, ℝ)/SO(2)`: `g SO(2) ↦ g i` is a homeomorphism that commutes with the action. (`I` is the point `i` of `ℍ`, and `≃ₜ` is a homeomorphism.)

```lean
-- Homogeneous.lean
theorem homogeneous : ∃ e : SL(2, ℝ) ⧸ MulAction.stabilizer SL(2, ℝ) I ≃ₜ ℍ,
    (∀ g : SL(2, ℝ), e (QuotientGroup.mk g) = g • I) ∧
      ∀ (g : SL(2, ℝ)) (x : SL(2, ℝ) ⧸ MulAction.stabilizer SL(2, ℝ) I), e (g • x) = g • e x
```

## Equation (4), the Iwasawa decomposition

Every `g ∈ SL(2, ℝ)` factors uniquely as `g = nak`. `N` acts by `τ ↦ τ + b`, `A` by `τ ↦ a² τ`, `K` fixes `i` and acts as hyperbolic rotation about `i`, and the orbit of `i` under `A` is the imaginary axis. (`rot_rotation`: the rotation matrix with the angle `θ` preserves the distance to `i`, and its derivative at `i` is `e^{2iθ}`.)

```lean
-- Homogeneous.lean
def nMat (b : ℝ) : SL(2, ℝ) := ⟨!![1, b; 0, 1], by simp⟩

noncomputable def aMat (a : ℝ) (ha : 0 < a) : SL(2, ℝ) :=
  ⟨!![a, 0; 0, a⁻¹], by simp [ha.ne']⟩

theorem iwasawa (g : SL(2, ℝ)) :
    ∃! p : ℝ × {a : ℝ // 0 < a} × Ico 0 (2 * π),
      g = nMat p.1 * aMat p.2.1 p.2.1.2 * rot p.2.2

theorem nMat_smul (b : ℝ) (τ : ℍ) : ((nMat b • τ : ℍ) : ℂ) = τ + b

theorem aMat_smul {a : ℝ} (ha : 0 < a) (τ : ℍ) :
    ((aMat a ha • τ : ℍ) : ℂ) = (a : ℂ) ^ 2 * τ

theorem rot_smul (θ : ℝ) : rot θ • I = I

theorem rot_rotation (θ : ℝ) : rot θ • I = I ∧ (∀ τ : ℍ, dist (rot θ • τ) I = dist τ I) ∧
    HasDerivAt (moebius (rot θ)) (Complex.exp (2 * θ * Complex.I)) Complex.I

theorem orbit_I : {τ : ℍ | ∃ a, ∃ ha : 0 < a, τ = aMat a ha • I} = recencyAxis
```

## Section 2.2, the arc length `t = log y`

The imaginary axis is parameterized by the hyperbolic arc length `t = log y`.

```lean
-- Scopes.lean
noncomputable def axisPoint (y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨y * Complex.I, by simpa⟩

def recencyAxis : Set UpperHalfPlane := {τ | ∃ y, ∃ hy : 0 < y, τ = axisPoint y hy}

theorem dist_axisPoint {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    dist (axisPoint y hy) (axisPoint y' hy') = |log y - log y'|
```

## Sections 2.3 and 8.2, the characters of `SO(2)`

Half-integer characters of the stabilizer `SO(2)` exist only on the double cover. In Lean: `SO(2)` has a character with `χ(rot θ) = e^{ikθ}` exactly when `k` is an integer.

```lean
-- Homogeneous.lean
theorem character_iff (k : ℝ) : (∃ χ : MulAction.stabilizer SL(2, ℝ) I →* ℂ,
    ∀ g : MulAction.stabilizer SL(2, ℝ) I, ∀ θ : ℝ, (g : SL(2, ℝ)) = rot θ →
      χ g = Complex.exp (Complex.I * k * θ)) ↔ ∃ n : ℤ, k = n
```

## Section 2.4, (F1)

Any operator that arises from the centre of the enveloping algebra commutes with the `SL(2, ℝ)`-action. `rhoU k z` is the operator of `z` on the smooth functions of weight `k`, and the condition `∀ X, z * inc X = inc X * z` says that `z` is in the centre (`inc` is defined in the entry on equation (6), `rhoU` and `lieDer` in the entries on Section 3.2). `lap_poly_equivariance` is the statement for the polynomials in `Δ_k`. The last theorem shows that the centre is needed: the operator of `E` is `∂/∂x`, and it does not commute with the dilation `τ ↦ 4τ`.

```lean
-- Center.lean
def adLie (g : SL(2, ℝ)) : Sl2 →ₗ⁅ℝ⁆ Sl2 where
  toFun X := ⟨g.1 * X.1 * (g⁻¹).1, LinearMap.mem_ker.2 (by
    have hX : X.1.trace = 0 := X.2
    rw [Matrix.traceLinearMap_apply, Matrix.trace_mul_comm, ← mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mul, hX])⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp)
  map_lie' {X Y} := Subtype.ext (by
    have h : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [LieAlgebra.SpecialLinear.sl_bracket, mul_sub, sub_mul]
    congr 1
    · calc _ = g.1 * X.1 * 1 * Y.1 * (g⁻¹).1 := by noncomm_ring
        _ = _ := by rw [← h]; noncomm_ring
    · calc _ = g.1 * Y.1 * 1 * X.1 * (g⁻¹).1 := by noncomm_ring
        _ = _ := by rw [← h]; noncomm_ring)

noncomputable def adU (g : SL(2, ℝ)) : Usl2 →ₐ[ℝ] Usl2 :=
  UniversalEnvelopingAlgebra.lift ℝ
    ((UniversalEnvelopingAlgebra.ι ℝ : Sl2 →ₗ⁅ℝ⁆ Usl2).comp (adLie g))

theorem adU_center {z : Usl2} (hz : ∀ X, z * inc X = inc X * z) (g : SL(2, ℝ)) : adU g z = z

noncomputable def slashS (k : ℝ) (g : SL(2, ℝ)) : Module.End ℝ Smooth where
  toFun f := ⟨slashFun k g f.1,
    (contDiffOn_slash k g f.2.1).congr fun _ h => slashFun_apply k g _ h,
    fun _ h => indicator_of_notMem h _⟩
  map_add' f h := Smooth.ext_on fun τ hτ => by
    change slashFun k g (f.1 + h.1) τ = slashFun k g f.1 τ + slashFun k g h.1 τ
    rw [slashFun_apply k g _ hτ, slashFun_apply k g _ hτ, slashFun_apply k g _ hτ, slash, slash,
      slash, ← mul_add]; rfl
  map_smul' c f := Smooth.ext_on fun τ hτ => by
    change slashFun k g (c • f.1) τ = c • slashFun k g f.1 τ
    rw [slashFun_apply k g _ hτ, slashFun_apply k g _ hτ, slash, slash, ← mul_smul_comm]; rfl

theorem rhoU_slashS (k : ℝ) (g : SL(2, ℝ)) (u : Usl2) :
    rhoU k u * slashS k g = slashS k g * rhoU k (adU g u)

theorem center_equivariance (k : ℝ) {z : Usl2} (hz : ∀ X, z * inc X = inc X * z) (g : SL(2, ℝ))
    (f : Smooth) : rhoU k z (slashS k g f) = slashS k g (rhoU k z f)

theorem lap_poly_equivariance (k : ℝ) (p : Polynomial ℂ) (g : SL(2, ℝ)) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f halfPlane) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    p.sum (fun m c => c * (lap k)^[m] (slash k g f) τ) =
      slash k g (fun z => p.sum fun m c => c * (lap k)^[m] f z) τ
```

```lean
-- Descent.lean
theorem lieDer_not_equivariant (k : ℝ) : (∀ f τ, lieDer k Sl2.E f τ = dx f τ) ∧
    ∃ (g : SL(2, ℝ)) (f : ℂ → ℂ), ContDiff ℝ ∞ f ∧ ∀ τ ∈ halfPlane,
      lieDer k Sl2.E (slash k g f) τ ≠ slash k g (lieDer k Sl2.E f) τ
```

## Section 2.4, (F3), and Section 8.1, transport to `gX`

`g` carries functions on `X` to functions on `gX`, and an equivariant operator on `X` to the same operator on `gX`. In Lean this is proved for `Δ_k` and an open set `U = gX`. For `L_k` and the dilations see equation (14).

```lean
-- Laplacian.lean
theorem equivariance_on (k : ℝ) (g : SL(2, ℝ)) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f U) {τ : ℂ} (hτ : τ ∈ halfPlane) (hg : moebius g τ ∈ U) :
    lap k (slash k g f) τ = slash k g (lap k f) τ
```

## Section 2.4, (F2)

The only nonempty `SL(2, ℝ)`-invariant subset of `ℍ` is `ℍ`. The imaginary axis is invariant under `A` and not under `SL(2, ℝ)`. A horocyclic neighbourhood of the cusp at `i∞` is invariant under `N`. A bounded interval on the imaginary axis is invariant under no nontrivial dilation.

```lean
-- Homogeneous.lean
theorem invariant_eq_univ {S : Set ℍ} (hS : S.Nonempty) (h : ∀ g : SL(2, ℝ), g • S = S) :
    S = univ

theorem axis_invariant : (∀ a, ∀ ha : 0 < a, aMat a ha • recencyAxis = recencyAxis) ∧
    ¬ ∀ g : SL(2, ℝ), g • recencyAxis = recencyAxis

theorem horocyclic_invariant (h b : ℝ) : nMat b • {τ : ℍ | h < τ.im} = {τ : ℍ | h < τ.im}

theorem segment_invariant (X : Interval) {a : ℝ} (ha : 0 < a) :
    aMat a ha • X.segment = X.segment ↔ a = 1
```

## Equation (5), the Lie algebra

The matrices `H, E, F` and `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`.

```lean
-- Casimir.lean
abbrev Sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

def mk (a b c : ℝ) : Sl2 :=
  ⟨!![a, b; c, -a], LinearMap.mem_ker.2 (by simp [Matrix.trace_fin_two])⟩

def H : Sl2 := mk 1 0 0

def E : Sl2 := mk 0 1 0

def F : Sl2 := mk 0 0 1

theorem Sl2.relations :
    (H.1 = !![1, 0; 0, -1] ∧ E.1 = !![0, 1; 0, 0] ∧ F.1 = !![0, 0; 1, 0]) ∧
      ⁅H, E⁆ = (2 : ℝ) • E ∧ ⁅H, F⁆ = -(2 : ℝ) • F ∧ ⁅E, F⁆ = H
```

## Equation (6), the Casimir element

`𝒞 = ½H² + EF + FE` satisfies `[𝒞, X] = 0` for all `X`, and up to a scalar and an additive constant it is the only element of degree 2 that does. `degTwo` is the space of the elements of degree at most two. `casimir_ne_const` says that `𝒞` is not a constant.

```lean
-- Casimir.lean
abbrev Usl2 := UniversalEnvelopingAlgebra ℝ Sl2

noncomputable def inc : Sl2 →ₗ[ℝ] Usl2 := (UniversalEnvelopingAlgebra.ι ℝ : Sl2 →ₗ⁅ℝ⁆ Usl2)

noncomputable def casimir : Usl2 :=
  (1 / 2 : ℝ) • inc H ^ 2 + inc E * inc F + inc F * inc E

theorem casimir_comm_basis :
    casimir * inc H = inc H * casimir ∧ casimir * inc E = inc E * casimir ∧
      casimir * inc F = inc F * casimir

theorem casimir_central :
    (∀ X, casimir * inc X = inc X * casimir) ∧ ∀ z : Usl2, casimir * z = z * casimir

noncomputable def degTwo : Submodule ℝ Usl2 :=
  Submodule.span ℝ ({1} ∪ Set.range inc ∪ Set.range fun p : Sl2 × Sl2 => inc p.1 * inc p.2)

lemma casimir_mem : casimir ∈ degTwo

theorem casimir_ne_const (b : ℝ) : casimir ≠ b • 1

theorem casimir_unique {z : Usl2} : (z ∈ degTwo ∧ ∀ X, z * inc X = inc X * z) ↔
    ∃ a b : ℝ, z = a • casimir + b • 1
```

## Section 3.2, the action on functions of weight `k`

`(f|_k g)(τ) = (cτ + d)^{-k} f(gτ)`. For integer `k` this is Mathlib's action on modular forms, and it is an action of the group. For `k = 3/2` the maps `f ↦ f|_k g` are not an action of `SL(2, ℝ)`, which is why the paper reads `SL(2, ℝ)` as its double cover for a half-integer `k`.

```lean
-- Laplacian.lean
noncomputable def slash (k : ℝ) (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  cocycle g τ ^ (-(k : ℂ)) * f (moebius g τ)

theorem slash_eq_modularForm (k : ℤ) (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : UpperHalfPlane) :
    slash k g f τ =
      ((fun z : UpperHalfPlane => f z) ∣[k] (Matrix.SpecialLinearGroup.toGL g)) τ

theorem slash_mul (k : ℤ) (g h : SL(2, ℝ)) (f : ℂ → ℂ) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    slash k h (slash k g f) τ = slash k (g * h) f τ

theorem slash_neg_one (f : ℂ → ℂ) (τ : ℂ) : (-1 : SL(2, ℝ)) * -1 = 1 ∧
    slash (3 / 2) (-1) (slash (3 / 2) (-1) f) τ = -f τ
```

## Section 3.2, the Casimir element as a differential operator

Each element of the Lie algebra acts by a first-order differential operator, and on functions of weight `k` one has `𝒞 = -2Δ_k + k(k-2)/2`. `lieDer k X` is the derivative of `f|_k exp(tX)` at `t = 0`, `rho k` is the representation `X ↦ -lieDer k X` on the smooth functions on the half-plane, and `rhoU k` is its extension to the enveloping algebra.

```lean
-- Descent.lean
noncomputable def field (X : Sl2) (τ : ℂ) : ℂ := X.1 0 1 + 2 * X.1 0 0 * τ - X.1 1 0 * τ ^ 2

noncomputable def weight (X : Sl2) (τ : ℂ) : ℂ := X.1 1 0 * τ - X.1 0 0

noncomputable def lieDer (k : ℝ) (X : Sl2) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  fderiv ℝ f τ (field X τ) - k * weight X τ * f τ

noncomputable def expCurve (X : Sl2) (t : ℝ) : SL(2, ℝ) :=
  ⟨NormedSpace.exp (t • X.1), det_exp_eq_one X t⟩

theorem hasDerivAt_slash (k : ℝ) (X : Sl2) {g : ℝ → SL(2, ℝ)} (h0 : g 0 = 1)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (X.1 i j) 0) {f : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℝ f τ) :
    HasDerivAt (fun t => slash k (g t) f τ) (lieDer k X f τ) 0

theorem hasDerivAt_slash_exp (k : ℝ) (X : Sl2) {f : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℝ f τ) :
    HasDerivAt (fun t => slash k (expCurve X t) f τ) (lieDer k X f τ) 0

theorem casimir_descent (k : ℝ) {f : ℂ → ℂ} {τ : ℂ} (hf : ContDiffAt ℝ 2 f τ) :
    1 / 2 * lieDer k Sl2.H (lieDer k Sl2.H f) τ + lieDer k Sl2.E (lieDer k Sl2.F f) τ +
      lieDer k Sl2.F (lieDer k Sl2.E f) τ = -2 * lap k f τ + k * (k - 2) / 2 * f τ

def Smooth : Submodule ℝ (ℂ → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ f halfPlane ∧ ∀ τ, τ ∉ halfPlane → f τ = 0}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun τ h => by rw [Pi.add_apply, hf.2 τ h, hg.2 τ h, add_zero]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun τ h => by rw [Pi.smul_apply, hf.2 τ h, smul_zero]⟩

noncomputable def actFun (k : ℝ) (X : Sl2) (f : ℂ → ℂ) : ℂ → ℂ :=
  halfPlane.indicator fun τ => -lieDer k X f τ

noncomputable def actS (k : ℝ) (X : Sl2) : Module.End ℝ Smooth where
  toFun f := ⟨actFun k X f.1,
    ((contDiffOn_lieDer k X f.2.1).neg).congr fun _ h => actFun_apply k X _ h,
    fun _ h => indicator_of_notMem h _⟩
  map_add' f g := Smooth.ext_on fun τ hτ => by
    change actFun k X (f.1 + g.1) τ = actFun k X f.1 τ + actFun k X g.1 τ
    rw [actFun_apply k X _ hτ, actFun_apply k X _ hτ, actFun_apply k X _ hτ, ← neg_add,
      lieDer_add k X (Smooth.differentiableAt f hτ) (Smooth.differentiableAt g hτ)]
  map_smul' c f := Smooth.ext_on fun τ hτ => by
    change actFun k X (c • f.1) τ = c • actFun k X f.1 τ
    rw [actFun_apply k X _ hτ, actFun_apply k X _ hτ, smul_neg,
      lieDer_smul k X c (Smooth.differentiableAt f hτ)]

noncomputable def rho (k : ℝ) : Sl2 →ₗ⁅ℝ⁆ Module.End ℝ Smooth where
  toFun := actS k
  map_add' X Y := LinearMap.ext fun f => Smooth.ext_on fun τ hτ => by
    change _ = (actS k X f).1 τ + (actS k Y f).1 τ
    have h1 : field (X + Y) τ = field X τ + field Y τ := by simp [field]; ring
    have h2 : weight (X + Y) τ = weight X τ + weight Y τ := by simp [weight]; ring
    rw [actS_apply k _ f hτ, actS_apply k _ f hτ, actS_apply k _ f hτ, lieDer, lieDer, lieDer, h1,
      h2, map_add]
    ring
  map_smul' c X := LinearMap.ext fun f => Smooth.ext_on fun τ hτ => by
    change _ = c • (actS k X f).1 τ
    have h1 : field (c • X) τ = c • field X τ := by simp [field]; ring
    have h2 : weight (c • X) τ = c • weight X τ := by simp [weight]; ring
    rw [actS_apply k _ f hτ, actS_apply k _ f hτ, lieDer, lieDer, h1, h2, map_smul, real_smul,
      real_smul, real_smul]
    ring
  map_lie' {X Y} := LinearMap.ext fun f => Smooth.ext_on fun τ hτ => by
    change _ = (actS k X (actS k Y f)).1 τ - (actS k Y (actS k X f)).1 τ
    rw [actS_apply k _ f hτ, actS_actS k X Y f hτ, actS_actS k Y X f hτ,
      lieDer_lie k X Y (Smooth.contDiffAt_two f hτ)]

noncomputable def rhoU (k : ℝ) : Usl2 →ₐ[ℝ] Module.End ℝ Smooth :=
  UniversalEnvelopingAlgebra.lift ℝ (rho k)

theorem rhoU_casimir (k : ℝ) (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    (rhoU k casimir f).1 τ = -2 * lap k f.1 τ + k * (k - 2) / 2 * f.1 τ
```

## Equation (7), the hyperbolic Laplacian of weight `k`

`Δ_k = -y²(∂_x² + ∂_y²) + iky(∂_x + i∂_y)`. On functions of `y` alone it is `-y²∂_y² - ky∂_y`, the recency operator. `dx` and `dy` are the partial derivatives. `lap_eq_hypLaplacian` identifies `Δ_k` with the operator of the same name in the library `RecencyOperator`.

```lean
-- Wirtinger.lean
def halfPlane : Set ℂ := {τ | 0 < τ.im}

noncomputable def dx (f : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ f τ 1

noncomputable def dy (f : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ f τ I
```

```lean
-- Laplacian.lean
noncomputable def lap (k : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(τ.im : ℂ) ^ 2 * (dx (dx f) τ + dy (dy f) τ) + I * k * τ.im * (dx f τ + I * dy f τ)

theorem lap_of_im {k y : ℝ} (hy : 0 < y) {u u' : ℝ → ℝ} {u'' : ℝ}
    (hu : ∀ᶠ z in 𝓝 y, HasDerivAt u (u' z) z) (hu' : HasDerivAt u' u'' y) (x : ℝ) :
    lap k (fun τ => (u τ.im : ℂ)) (x + y * I) = ((-y ^ 2 * u'' - k * y * u' y : ℝ) : ℂ) ∧
      -y ^ 2 * u'' - k * y * u' y = RecencyOperator.recencyOp k u' y

theorem lap_eq_hypLaplacian (k : ℝ) {f : ℂ → ℂ} {x y : ℝ} (h : ContDiffAt ℝ 2 f (x + y * I)) :
    lap k f (x + y * I) = RecencyOperator.hypLaplacian k (fun x y => f (x + y * I)) x y
```

## Proposition 3.1, Casimir equivariance

`Δ_k` commutes with the `SL(2, ℝ)`-action on weight-`k` functions: `Δ_k(f|_k g) = (Δ_k f)|_k g`. `lap_factor` is the statement for any holomorphic function `J` in the place of `(cτ + d)^{-k}` that has the right derivative. `lap_comm_lieDer` is the statement for the Lie algebra, with the paper's proof: `𝒞` is central. `lap_equivariance_of_center` is the statement for the group and smooth functions with the paper's proof: `Ad(g) 𝒞 = 𝒞`.

```lean
-- Laplacian.lean
theorem casimir_equivariance (k : ℝ) (g : SL(2, ℝ)) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f halfPlane) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    lap k (slash k g f) τ = slash k g (lap k f) τ

theorem lap_factor (k : ℝ) (g : SL(2, ℝ)) {J f : ℂ → ℂ}
    (hJ : ∀ τ ∈ halfPlane, HasDerivAt J (-(k * g 1 0 / cocycle g τ) * J τ) τ) {τ : ℂ}
    (hτ : τ ∈ halfPlane) (hf : ContDiffAt ℝ 2 f (moebius g τ)) :
    lap k (fun z => J z * f (moebius g z)) τ = J τ * lap k f (moebius g τ)
```

```lean
-- Descent.lean
theorem lap_comm_lieDer (k : ℝ) (X : Sl2) (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    lap k (lieDer k X f.1) τ = lieDer k X (lap k f.1) τ
```

```lean
-- Center.lean
theorem lap_equivariance_of_center (k : ℝ) (g : SL(2, ℝ)) (f : Smooth) {τ : ℂ}
    (hτ : τ ∈ halfPlane) : lap k (slash k g f.1) τ = slash k g (lap k f.1) τ
```

## Equation (8), the Liouville form

`L_k = -∂_t² + V_0`, `V_0 = (k-1)²/4`, in the variable `t = log y` and for `v = y^{(k-1)/2} u`. `liou k 1 u` is `v`, and `linv k 1` is the inverse map.

```lean
-- Matryoshka.lean
noncomputable def V0 (k : ℝ) : ℝ := (k - 1) ^ 2 / 4
```

```lean
-- ../RecencyOperator/Liouville.lean
noncomputable def recencyOp (k : ℝ) (u' : ℝ → ℝ) (y : ℝ) : ℝ :=
  -y ^ (2 - k) * deriv (fun z => z ^ k * u' z) y

noncomputable def liou (k a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := dil a t ^ shift k * f (dil a t)

noncomputable def linv (k a : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := y ^ (-shift k) * g (log (y / a))
```

```lean
-- Coherence.lean
theorem liouville_form (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) :
    liou k 1 (recencyOp k (deriv (linv k 1 g))) t = -deriv (deriv g) t + V0 k * g t
```

## Section 3.3, the spectrum on the whole axis

On the whole axis the spectrum of (8) is `[V_0, ∞)`. The operator `axisOp k` on `L²(ℝ)` is defined with the Fourier transform, and `axisOp_schwartz` says that it is `f ↦ -f'' + V_0 f` on Schwartz functions.

```lean
-- WholeAxis.lean
noncomputable abbrev L2R := Lp (α := ℝ) ℂ 2 volume

noncomputable def Fou : L2R ≃ₗᵢ[ℂ] L2R := Lp.fourierTransformₗᵢ ℝ ℂ

noncomputable def mult (k ξ : ℝ) : ℝ := (2 * π * ξ) ^ 2 + V0 k

def multDom (k : ℝ) : Submodule ℂ L2R where
  carrier := {v | MemLp (fun ξ => (mult k ξ : ℂ) * v ξ) 2 volume}
  add_mem' {v w} hv hw := by
    refine (MemLp.add hv hw).ae_eq ?_
    filter_upwards [Lp.coeFn_add v w] with ξ h1
    rw [h1]; simp [mul_add]
  zero_mem' := by
    refine (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 volume).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1
    rw [h1]; simp
  smul_mem' c v hv := by
    refine (MemLp.const_smul hv c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c v] with ξ h1
    rw [h1]; simp [mul_left_comm]

noncomputable def multOp (k : ℝ) : multDom k →ₗ[ℂ] L2R where
  toFun v := MemLp.toLp (fun ξ => (mult k ξ : ℂ) * v.1 ξ) v.2
  map_add' v w := toLp_mul_add (m := fun ξ => (mult k ξ : ℂ)) (v + w).2 v.2 w.2
  map_smul' c v := toLp_mul_smul (m := fun ξ => (mult k ξ : ℂ)) c (c • v).2 v.2

noncomputable def axisOp (k : ℝ) : L2R →ₗ.[ℂ] L2R where
  domain := (multDom k).comap (Fou : L2R →ₗ[ℂ] L2R)
  toFun := (Fou.symm : L2R →ₗ[ℂ] L2R) ∘ₗ multOp k ∘ₗ
    ((Fou : L2R →ₗ[ℂ] L2R).restrict fun _ h => h)

theorem axisOp_schwartz (k : ℝ) (f : 𝓢(ℝ, ℂ)) {v : L2R} (hv : v =ᵐ[volume] f) :
    ∃ h : v ∈ (axisOp k).domain,
      axisOp k ⟨v, h⟩ =ᵐ[volume] fun t => -deriv (deriv f) t + V0 k * f t

def InResolvent (A : L2R →ₗ.[ℂ] L2R) (z : ℂ) : Prop :=
  ∃ R : L2R →L[ℂ] L2R, (∀ g, ∃ h : R g ∈ A.domain, A ⟨R g, h⟩ - z • R g = g) ∧
    ∀ f : A.domain, R (A f - z • (f : L2R)) = f

theorem axis_spectrum (k : ℝ) (z : ℂ) :
    ¬ InResolvent (axisOp k) z ↔ ∃ l : ℝ, V0 k ≤ l ∧ z = l
```

## Section 3.3, the Roelcke identity

`V_0 + λ_0^Roelcke = 1/4`, with `λ_0^Roelcke = (k/2)(1 - k/2)`.

```lean
-- Coherence.lean
theorem roelcke (k : ℝ) : V0 k + k / 2 * (1 - k / 2) = 1 / 4
```

## Equations (9) and (10), the Plancherel density

For `c(s, k) = π 2^{2-2s} Γ(2s-1)/(Γ(s+k/2) Γ(s-k/2))` one has `|c(½+iξ, k)|^{-2} = π⁻¹ ξ sinh 2πξ/(cosh 2πξ + cos πk)`. At `k = 0` this is `π⁻¹ ξ tanh πξ`, at `k = 3/2` it is `π⁻¹ ξ tanh 2πξ`, and both increase with `ξ`.

```lean
-- Plancherel.lean
noncomputable def cFun (s : ℂ) (k : ℝ) : ℂ :=
  Real.pi * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) / (Gamma (s + k / 2) * Gamma (s - k / 2))

theorem planch {ξ : ℝ} (hξ : ξ ≠ 0) (k : ℝ) : 1 / ‖cFun (1 / 2 + ξ * I) k‖ ^ 2 =
    1 / Real.pi * (ξ * Real.sinh (2 * Real.pi * ξ) /
      (Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k)))

theorem planch_zero : (∀ ξ : ℝ, ξ ≠ 0 →
    1 / ‖cFun (1 / 2 + ξ * I) 0‖ ^ 2 = 1 / Real.pi * (ξ * Real.tanh (Real.pi * ξ))) ∧
      StrictMonoOn (fun ξ => 1 / Real.pi * (ξ * Real.tanh (Real.pi * ξ))) (Set.Ici 0)

theorem planch_three_halves : (∀ ξ : ℝ, ξ ≠ 0 →
    1 / ‖cFun (1 / 2 + ξ * I) (3 / 2)‖ ^ 2 =
      1 / Real.pi * (ξ * Real.tanh (2 * Real.pi * ξ))) ∧
      StrictMonoOn (fun ξ => 1 / Real.pi * (ξ * Real.tanh (2 * Real.pi * ξ))) (Set.Ici 0)
```

## Section 3.4, the Plancherel formula at `k = 0`

The continuous spectrum of `Δ_k` on `L²(ℍ)` has the Plancherel density `|c(½+iξ, k)|^{-2}`. In Lean this is proved for `k = 0` and the functions that depend only on the distance from `i`. `selberg f` is `(𝒮f)(ξ) = ∫ f(cosh d(z, i)) y^{1/2+iξ} dx dy/y²`. `planchMeasure` is the measure on `(0, ∞)` for which `MeasureDeformation.radialPlancherel`, the extension of `𝒮` to the square integrable functions of `cosh d(z, i)`, is unitary. That `𝒮` takes `Δ_0` to the multiplication by `1/4 + ξ²` is `selberg_radLap` in `MeasureDeformation`. For other `k`, and for all of `L²(ℍ)`, the density is not part of the library.

```lean
-- ../MeasureDeformation/Abel.lean
noncomputable def selberg (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ z : ℍ, f (Real.cosh (dist z UpperHalfPlane.I)) * (z.im : ℂ) ^ (1 / 2 + ξ * Complex.I)
```

```lean
-- ../MeasureDeformation/RadialL2.lean
noncomputable def planchMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun ξ =>
    ENNReal.ofReal (1 / (2 * Real.pi) * (ξ * Real.tanh (Real.pi * ξ)))
```

```lean
-- MehlerFock.lean
theorem radial_inversion_planch (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 1 = (1 / 4 : ℝ) * ∫ ξ : ℝ, selberg f ξ *
      ((1 / ‖cFun (1 / 2 + ξ * Complex.I) 0‖ ^ 2 : ℝ) : ℂ)

theorem radial_plancherel_planch (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z : ℍ, ‖f (Real.cosh (dist z UpperHalfPlane.I))‖ ^ 2 =
      1 / 4 * ∫ ξ : ℝ, ‖selberg f ξ‖ ^ 2 * (1 / ‖cFun (1 / 2 + ξ * Complex.I) 0‖ ^ 2)

theorem planchMeasure_eq_planch :
    planchMeasure = (volume.restrict (Ioi 0)).withDensity fun ξ : ℝ =>
      ENNReal.ofReal (1 / 2 * (1 / ‖cFun (1 / 2 + ξ * Complex.I) 0‖ ^ 2))
```

## Equation (11), the symbol of the kernel

`σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` is the symbol of the kernel on the recency axis, and for `k > 0` it is strictly decreasing in `|ξ|`. `symbol_neg_weight` shows that the condition is needed: for `k = -1/2` the symbol is strictly increasing in `|ξ|`.

```lean
-- Plancherel.lean
noncomputable def symbol (k ξ : ℝ) : ℝ := ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k

theorem symbol_decreasing {k : ℝ} (hk : 0 < k) :
    (∀ ξ, 0 < symbol k ξ) ∧ (∀ ξ η : ℝ, |ξ| < |η| → symbol k η < symbol k ξ) ∧
      ∀ ξ : ℝ, ∫ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) * exp (-(ξ * u) * I) =
        symbol k ξ

theorem symbol_neg_weight : (∀ ξ, symbol (-(1 / 2)) ξ < 0) ∧
    ∀ ξ η : ℝ, |ξ| < |η| → symbol (-(1 / 2)) ξ < symbol (-(1 / 2)) η
```

## Section 3.4, the eigenvalues of the kernel operator

For `k > 0` the eigenvalues of the kernel operator are strictly ordered at every scope, and their values depend on the length of the scope. `opK k a b` is the operator with the kernel `(y + y')^{-k}` on `L²([a, b], y^{k-2} dy)`, and `Top k 0 a b` is the operator with the kernel `(2cosh((t-s)/2))^{-k}` on `L²([a, b], dt)`. `EigenSeq T σ ψ` says that `σ` is the complete list of the eigenvalues, in decreasing order and with multiplicity, and that `ψ` is an orthonormal sequence of eigenfunctions. The definitions are in the library `EichlerKernel`; `intOp μ K` is the integral operator with the kernel `K` on `L²(μ)`.

```lean
-- ../EichlerKernel/Spectral.lean
structure EigenSeq (T : H →L[ℝ] H) (σ : ℕ → ℝ) (ψ : ℕ → H) : Prop where
  orth : Orthonormal ℝ ψ
  eig : ∀ n, T (ψ n) = σ n • ψ n
  anti : Antitone σ
  pos : ∀ n, 0 < σ n
  norm_le : ∀ n u, (∀ i < n, ⟪ψ i, u⟫_ℝ = 0) → ‖T u‖ ≤ σ n * ‖u‖
```

```lean
-- ../EichlerKernel/Kernel.lean
noncomputable def ptKer (k t s : ℝ) : ℝ := (2 * Real.cosh ((t - s) / 2)) ^ (-k)

noncomputable def aKer (k α t s : ℝ) : ℝ :=
  Real.exp (-α * t / 2) * ptKer k t s * Real.exp (-α * s / 2)

noncomputable def Top (k α a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) :=
  intOp (lebI a b) (aKer k α)
```

```lean
-- ../EichlerKernel/Spaces.lean
noncomputable def measK (k ε Y : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc ε Y)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

noncomputable def kerK (k y y' : ℝ) : ℝ := (y + y') ^ (-k)

noncomputable def opK (k ε Y : ℝ) [SFinite (measK k ε Y)] :
    Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y) := intOp (measK k ε Y) (kerK k)
```

```lean
-- Plancherel.lean
theorem kernel_eigenvalues {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a < b) :
    (∃ σ ψ, EichlerKernel.EigenSeq (EichlerKernel.opK k a b) σ ψ) ∧
      ∀ σ ψ, EichlerKernel.EigenSeq (EichlerKernel.opK k a b) σ ψ →
        StrictAnti σ ∧ ∀ n, 0 < σ n

theorem kernel_eigenvalues_lt {k a b a' b' : ℝ} (hk : 0 < k) (ha' : 0 < a') (hab : a < b)
    (h : Set.Icc a b ⊂ Set.Icc a' b') {σ σ' : ℕ → ℝ} {ψ ψ'}
    (hσ : EichlerKernel.EigenSeq (EichlerKernel.opK k a b) σ ψ)
    (hσ' : EichlerKernel.EigenSeq (EichlerKernel.opK k a' b') σ' ψ') (n : ℕ) : σ n < σ' n

theorem kernel_eigenvalues_length {k a b : ℝ} (hk : 0 < k) (hab : a < b) :
    (∃ σ ψ, EichlerKernel.EigenSeq (EichlerKernel.Top k 0 a b) σ ψ) ∧
      ∀ σ ψ, EichlerKernel.EigenSeq (EichlerKernel.Top k 0 a b) σ ψ →
        StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
        ∀ a' b' σ' ψ', EichlerKernel.EigenSeq (EichlerKernel.Top k 0 a' b') σ' ψ' →
          (b - a = b' - a' → σ = σ') ∧ (b - a < b' - a' → ∀ n, σ n < σ' n)
```

## Definition 4.1 and equations (12) and (13), nested intervals

For a scope with recency horizon `T > 0`, `X = {iy : e^{-T} ≤ y ≤ 1}`, a segment of hyperbolic length `T`. In Lean the scope is `[1, e^T]`: the dilation by `e^T` carries the interval of the paper to it, and `y ↦ 1/y` carries all scopes at once and keeps the inclusions. Horizons `T_layer < T_gen < T_sess < T_xsess` give strict inclusions. A bounded interval `[a, b]` of the recency axis is an `Interval`, and `X ≤ Y` means `X ⊆ Y`.

```lean
-- Operator.lean
@[ext] structure Interval where
  /-- the left end -/
  a : ℝ
  /-- the right end -/
  b : ℝ
  pos : 0 < a
  lt : a < b

def set (X : Interval) : Set ℝ := Icc X.a X.b

noncomputable def len (X : Interval) : ℝ := log (X.b / X.a)
```

```lean
-- Scopes.lean
def Interval.segment (X : Interval) : Set UpperHalfPlane :=
  {τ | ∃ y ∈ Icc X.a X.b, ∃ hy : 0 < y, τ = axisPoint y hy}

noncomputable def scope (T : ℝ) (hT : 0 < T) : Interval :=
  ⟨1, exp T, one_pos, one_lt_exp_iff.2 hT⟩

lemma mem_scope_segment {T : ℝ} (hT : 0 < T) {τ : UpperHalfPlane} :
    τ ∈ (scope T hT).segment ↔ ∃ y : ℝ, 1 ≤ y ∧ y ≤ exp T ∧ (τ : ℂ) = y * Complex.I

@[simp] lemma len_scope {T : ℝ} (hT : 0 < T) : (scope T hT).len = T

theorem dist_ends (X : Interval) :
    dist (axisPoint X.a X.pos) (axisPoint X.b X.pos_b) = X.len

theorem scopes_nested {T₁ T₂ T₃ T₄ : ℝ} (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (h₃₄ : T₃ < T₄) :
    (scope T₁ h₁).segment ⊂ (scope T₂ (h₁.trans h₁₂)).segment ∧
      (scope T₂ (h₁.trans h₁₂)).segment ⊂ (scope T₃ ((h₁.trans h₁₂).trans h₂₃)).segment ∧
      (scope T₃ ((h₁.trans h₁₂).trans h₂₃)).segment ⊂
        (scope T₄ (((h₁.trans h₁₂).trans h₂₃).trans h₃₄)).segment ∧
      (scope T₄ (((h₁.trans h₁₂).trans h₂₃).trans h₃₄)).segment ⊂ recencyAxis
```

## Equation (14) and Section 4.3, covariance under `A`

`(V_c u)(y) = c^{-(k-1)/2} u(y/c)` is unitary from `L²(X, y^{k-2} dy)` to `L²(cX, y^{k-2} dy)`. It preserves the Neumann condition and intertwines `L_k` on `X` with `L_k` on `cX`. Intervals of the same hyperbolic length have the same spectrum. (`≃ₗᵢ` is a surjective linear isometry.)

```lean
-- Scopes.lean
def Interval.scale (X : Interval) (c : ℝ) (hc : 0 < c) : Interval :=
  ⟨c * X.a, c * X.b, mul_pos hc X.pos, mul_lt_mul_of_pos_left X.lt hc⟩

-- assumes hc : 0 < c
noncomputable def V (k : ℝ) (X : Interval) : L2 k X ≃ₗᵢ[ℝ] L2 k (X.scale c hc) :=
  LinearIsometryEquiv.ofSurjective (dilateIsometry hc k X) fun w => by
    have hw : MemLp (dilate k c⁻¹ w) 2 (mu k X) := by
      refine (memLp_scale hc).1 ?_
      rw [dilate_inv hc]
      exact Lp.memLp w
    refine ⟨hw.toLp _, Lp.ext ?_⟩
    refine (((memLp_scale hc).2 (Lp.memLp (hw.toLp _))).coeFn_toLp).trans ?_
    exact (dilate_congr hc hw.coeFn_toLp).trans (.of_eq (dilate_inv hc _))

-- assumes hc : 0 < c
theorem V_ae (v : L2 k X) :
    V hc k X v =ᵐ[mu k (X.scale c hc)] fun y => c ^ (-((k - 1) / 2)) * v (y / c)

theorem dilation (k : ℝ) (X : Interval) :
    (∀ v, V hc k X v ∈ (Lk k (X.scale c hc)).domain ↔ v ∈ (Lk k X).domain) ∧
      ∀ v (h : v ∈ (Lk k X).domain) (h' : V hc k X v ∈ (Lk k (X.scale c hc)).domain),
        Lk k (X.scale c hc) ⟨V hc k X v, h'⟩ = V hc k X (Lk k X ⟨v, h⟩)

theorem same_length (k : ℝ) {X Y : Interval} (h : X.len = Y.len) :
    (∃ U : L2 k X ≃ₗᵢ[ℝ] L2 k Y, (∀ v, U v ∈ (Lk k Y).domain ↔ v ∈ (Lk k X).domain) ∧
      ∀ v (h : v ∈ (Lk k X).domain) (h' : U v ∈ (Lk k Y).domain),
        Lk k Y ⟨U v, h'⟩ = U (Lk k X ⟨v, h⟩)) ∧ eigval k X = eigval k Y
```

## Equation (15), the operator `L_k` on an interval

`L_k u = -y^{2-k}(y^k u')'` on `L²(X, dμ_k)`, `dμ_k = y^{k-2} dy`, with `u'(a) = u'(b) = 0`. `RecencyDom k a b u u'` says that `u` is in the domain and that `u'` is its derivative. `Lk k X` is the operator on the Hilbert space (`→ₗ.` is a linear map defined on a subspace).

```lean
-- ../RecencyOperator/Liouville.lean
noncomputable def muOn (k : ℝ) (S : Set ℝ) : Measure ℝ :=
  (volume.restrict S).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))
```

```lean
-- ../RecencyOperator/Domain.lean
noncomputable abbrev muP (k ε Y : ℝ) : Measure ℝ := muOn k (Ioc ε Y)

structure RecencyDom (k ε Y : ℝ) (u u' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ y ∈ Icc ε Y, HasDerivWithinAt u (u' y) (Icc ε Y) y
  ac : AbsolutelyContinuousOnInterval (fun y => y ^ k * u' y) ε Y
  sq : MemLp (recencyOp k u') 2 (muP k ε Y)
  left : u' ε = 0
  right : u' Y = 0
```

```lean
-- Operator.lean
noncomputable abbrev mu (k : ℝ) (X : Interval) : Measure ℝ := muP k X.a X.b

abbrev L2 (k : ℝ) (X : Interval) : Type := Lp ℝ 2 (mu k X)

def dom (k : ℝ) (X : Interval) : Submodule ℝ (L2 k X) where
  carrier := {v | ∃ u u', RecencyDom k X.a X.b u u' ∧ v =ᵐ[mu k X] u}
  zero_mem' := by
    obtain ⟨u', h, -⟩ := isGround_const (k := k) X.pos X.lt 0
    exact ⟨_, u', h, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro v w ⟨u, u', h, he⟩ ⟨u2, u2', h2, he2⟩
    refine ⟨_, _, h.add_const_mul X.pos X.lt h2 1, ?_⟩
    filter_upwards [Lp.coeFn_add v w, he, he2] with y h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5, one_mul]
  smul_mem' := by
    rintro c v ⟨u, u', h, he⟩
    obtain ⟨w', h0, -⟩ := isGround_const (k := k) X.pos X.lt 0
    refine ⟨_, _, h0.add_const_mul X.pos X.lt h c, ?_⟩
    filter_upwards [Lp.coeFn_smul c v, he] with y h3 h4
    rw [h3, Pi.smul_apply, h4, smul_eq_mul, zero_add]

noncomputable def Lk (k : ℝ) (X : Interval) : L2 k X →ₗ.[ℝ] L2 k X where
  domain := dom k X
  toFun :=
    { toFun := opFun k X
      map_add' := fun v w => by
        obtain ⟨u, u', h, he⟩ := v.2
        obtain ⟨u2, u2', h2, he2⟩ := w.2
        refine Lp.ext ?_
        have h3 := opFun_ae (v + w) (h.add_const_mul X.pos X.lt h2 1) (by
          filter_upwards [Lp.coeFn_add v.1 w.1, he, he2] with y h3 h4 h5
          rw [Submodule.coe_add, h3, Pi.add_apply, h4, h5, one_mul])
        filter_upwards [h3, Lp.coeFn_add (opFun k X v) (opFun k X w), opFun_ae v h he,
          opFun_ae w h2 he2, ae_mu.2 (recencyOp_add_const_mul X.lt h h2 1)] with y h4 h5 h6 h7 h8
        rw [h4, h5, Pi.add_apply, h6, h7, h8, one_mul]
      map_smul' := fun c v => by
        obtain ⟨u, u', h, he⟩ := v.2
        obtain ⟨w', h0, hw⟩ := isGround_const (k := k) X.pos X.lt 0
        refine Lp.ext ?_
        have h3 := opFun_ae (c • v) (h0.add_const_mul X.pos X.lt h c) (by
          filter_upwards [Lp.coeFn_smul c v.1, he] with y h3 h4
          rw [Submodule.coe_smul, h3, Pi.smul_apply, h4, smul_eq_mul, zero_add])
        filter_upwards [h3, Lp.coeFn_smul c (opFun k X v), opFun_ae v h he, ae_mu.2 hw,
          ae_mu.2 (recencyOp_add_const_mul X.lt h0 h c)] with y h4 h5 h6 h7 h8
        rw [h4, RingHom.id_apply, h5, Pi.smul_apply, h6, h8, h7, smul_eq_mul, zero_add] }

theorem Lk_ae (v : (Lk k X).domain) {u u' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u')
    (he : v.1 =ᵐ[mu k X] u) : Lk k X v =ᵐ[mu k X] recencyOp k u'
```

## Section 5.1, self-adjointness and discrete spectrum

`L_k` on `X` is self-adjoint with discrete spectrum `λ_0(X) < λ_1(X) < ⋯`. `P_0(X)` is the spectral projection onto the eigenspace at `λ_0(X)`. In Lean: `L_k` equals its adjoint; there is exactly one increasing list of all eigenvalues; there is an orthonormal basis of eigenfunctions; for every other `λ` the operator `L_k - λ` has a bounded inverse.

```lean
-- Operator.lean
theorem Lk_isSelfAdjoint (k : ℝ) (X : Interval) : IsSelfAdjoint (Lk k X)

def eigenspace (k : ℝ) (X : Interval) (l : ℝ) : Submodule ℝ (L2 k X) where
  carrier := {v | ∃ h : v ∈ (Lk k X).domain, Lk k X ⟨v, h⟩ = l • v}
  zero_mem' := ⟨zero_mem _, by rw [smul_zero]; exact (Lk k X).map_zero⟩
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨add_mem h1 h3, by rw [smul_add, ← h2, ← h4, ← LinearPMap.map_add]; rfl⟩
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    exact ⟨Submodule.smul_mem _ c h1, by rw [smul_comm, ← h2, ← LinearPMap.map_smul]; rfl⟩

theorem existsUnique_eigenvalues (k : ℝ) (X : Interval) :
    ∃! l : ℕ → ℝ, StrictMono l ∧ ∀ r, eigenspace k X r ≠ ⊥ ↔ ∃ n, l n = r

noncomputable def eigval (k : ℝ) (X : Interval) : ℕ → ℝ :=
  (existsUnique_eigenvalues k X).choose

theorem finrank_eigenspace (k : ℝ) (X : Interval) (n : ℕ) :
    Module.finrank ℝ (eigenspace k X (eigval k X n)) = 1

theorem exists_eigenbasis (k : ℝ) (X : Interval) :
    ∃ b : HilbertBasis ℕ ℝ (L2 k X), ∀ n, b n ∈ eigenspace k X (eigval k X n)

theorem Lk_resolvent (k : ℝ) (X : Interval) {l : ℝ} (hl : ∀ n, eigval k X n ≠ l) :
    ∃ R : L2 k X →L[ℝ] L2 k X,
      (∀ f, ∃ h : R f ∈ (Lk k X).domain, Lk k X ⟨R f, h⟩ - l • R f = f) ∧
        ∀ v : (Lk k X).domain, R (Lk k X v - l • (v : L2 k X)) = v

noncomputable def P0 (k : ℝ) (X : Interval) : L2 k X →L[ℝ] L2 k X :=
  (eigenspace k X (eigval k X 0)).starProjection
```

## Section 5.1, the conditions in the variable `t`

In the coordinate `t = log y` and for `v = y^{(k-1)/2} u` the operator is (8), and the Neumann conditions in `y` become the Robin conditions `v' = ((k-1)/2) v`. With Neumann conditions on `v` in the variable `t` the lowest eigenvalue would be `V_0`. `RobinDom β L v v'` is the domain of `-∂²` on `[0, L]` with the conditions `v' = β v` at both ends, and `dliou` is the derivative of `v` in terms of `u` and `u'`.

```lean
-- ../RecencyOperator/Robin.lean
structure RobinDom (β L : ℝ) (v v' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ t ∈ Icc 0 L, HasDerivWithinAt v (v' t) (Icc 0 L) t
  ac : AbsolutelyContinuousOnInterval v' 0 L
  sq : MemLp (deriv v') 2 (lebI L)
  left : v' 0 = β * v 0
  right : v' L = β * v L
```

```lean
-- ../RecencyOperator/Domain.lean
noncomputable def dliou (k a : ℝ) (u u' : ℝ → ℝ) (t : ℝ) : ℝ :=
  dil a t ^ shift k * (shift k * u (dil a t) + dil a t * u' (dil a t))
```

```lean
-- Coherence.lean
theorem robin_conditions (k : ℝ) (X : Interval) (u u' : ℝ → ℝ) :
    (RecencyDom k X.a X.b u u' ↔
      RobinDom ((k - 1) / 2) X.len (liou k X.a u) (dliou k X.a u u')) ∧
      (RecencyDom k X.a X.b u u' → ∀ᵐ t ∂volume.restrict (Ioc 0 X.len),
        liou k X.a (recencyOp k u') t =
          -deriv (dliou k X.a u u') t + V0 k * liou k X.a u t)

theorem neumann_in_t (k : ℝ) {T : ℝ} (hT : 0 < T) :
    (∀ l : ℝ, (∃ v v', RobinDom 0 T v v' ∧ (∃ t ∈ Icc 0 T, v t ≠ 0) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), -deriv v' t + V0 k * v t = l * v t) ↔
        ∃ n : ℕ, l = V0 k + n ^ 2 * π ^ 2 / T ^ 2) ∧
      IsLeast (range fun n : ℕ => V0 k + n ^ 2 * π ^ 2 / T ^ 2) (V0 k)
```

## Theorem 5.1(1), one ground state

On every bounded interval `X`, `λ_0(X) = 0`, and the eigenspace is spanned by the constant function `1`. So `P_0(X) u` is the mean of `u` over `X` with respect to `μ_k`. The second statement is the integration by parts of the proof: `⟨L_k u, u⟩ = ∫_X y^k |u'|² dy ≥ 0`, with equality only if `u` is constant.

```lean
-- ../RecencyOperator/Restriction.lean
noncomputable def mass (k a b : ℝ) : ℝ := ∫ y in a..b, y ^ (k - 2)
```

```lean
-- Matryoshka.lean
noncomputable def const (k : ℝ) (X : Interval) (c : ℝ) : L2 k X := Lp.const 2 (mu k X) c

noncomputable abbrev Interval.mass (k : ℝ) (X : Interval) : ℝ := RecencyOperator.mass k X.a X.b

noncomputable def avg (k : ℝ) (X : Interval) (v : ℝ → ℝ) : ℝ :=
  (∫ y in X.a..X.b, v y * y ^ (k - 2)) / X.mass k

theorem one_ground_state (k : ℝ) (X : Interval) :
    eigval k X 0 = 0 ∧ eigenspace k X (eigval k X 0) = Submodule.span ℝ {const k X 1} ∧
      ∀ v : L2 k X, P0 k X v = const k X (avg k X v)

theorem inner_Lk_self (v : (Lk k X).domain) {u u' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u')
    (he : (v : L2 k X) =ᵐ[mu k X] u) :
    inner ℝ (Lk k X v) (v : L2 k X) = ∫ y in X.a..X.b, y ^ k * u' y ^ 2 ∧
      0 ≤ inner ℝ (Lk k X v) (v : L2 k X) ∧
      (inner ℝ (Lk k X v) (v : L2 k X) = 0 ↔ ∃ c, (v : L2 k X) = const k X c)
```

## Theorem 5.1(2), a gap uniform in scope

If `X` has hyperbolic length `T`, then `λ_n(X) = V_0 + n²π²/T²` for `n ≥ 1`, so `λ_1(X) - λ_0(X) = V_0 + π²/T² > V_0`.

```lean
-- Matryoshka.lean
theorem gap_uniform (k : ℝ) (X : Interval) :
    (∀ n : ℕ, 1 ≤ n → eigval k X n = V0 k + n ^ 2 * π ^ 2 / X.len ^ 2) ∧
      eigval k X 1 - eigval k X 0 = V0 k + π ^ 2 / X.len ^ 2 ∧
      V0 k < eigval k X 1 - eigval k X 0
```

## Theorem 5.1(3), coherence

Let `X_A ⊂ X_B`. Restriction maps `ker L_k|_{X_B}` isomorphically onto `ker L_k|_{X_A}`, taking `1` to `1`. For `n ≥ 1` it does not map the `n`-th eigenspace to the `n`-th eigenspace. `excited_not_coherent` is the stronger statement of the proof, for every eigenfunction.

```lean
-- Matryoshka.lean
def ground (k : ℝ) (X : Interval) : Submodule ℝ (L2 k X) := eigenspace k X 0

noncomputable def restr (k : ℝ) (h : X ≤ Y) : L2 k Y →L[ℝ] L2 k X :=
  LinearMap.mkContinuous
    { toFun := fun v => ((Lp.memLp v).mono_measure (mu_le k h)).toLp v
      map_add' := fun v w => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact ae_of_le h (Lp.coeFn_add v w)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact ae_of_le h (Lp.coeFn_smul c v) } 1 fun v => by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top (eLpNorm_mono_measure _ (mu_le k h))

lemma restr_ae (h : X ≤ Y) (v : L2 k Y) : restr k h v =ᵐ[mu k X] v

theorem coherence (k : ℝ) {A B : Interval} (h : A ≤ B) :
    (∃ R : ground k B ≃ₗ[ℝ] ground k A, ∀ v, (R v : L2 k A) = restr k h v) ∧
      restr k h (const k B 1) = const k A 1

theorem excited_not_coherent (k : ℝ) {A B : Interval} (h : A < B) {n : ℕ} (hn : 1 ≤ n)
    {v : L2 k B} (hv : v ∈ eigenspace k B (eigval k B n)) (h0 : v ≠ 0) :
    restr k h.le v ≠ 0 ∧ restr k h.le v ∉ eigenspace k A (eigval k A n)

theorem excited_not_mapsTo (k : ℝ) {A B : Interval} (h : A < B) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ v ∈ eigenspace k B (eigval k B n), restr k h.le v ∈ eigenspace k A (eigval k A n)
```

## Theorem 5.1(4) and equation (16), assembly

If `X_B` is divided into intervals `X_1, …, X_m`, and `Q` applies `P_0(X_i)` on each piece, then `P_0(X_B) Q = P_0(X_B)`: mode-0 of the larger scope is the `μ_k`-weighted mean of the mode-0 values of its parts. `Q` goes to the direct sum of the kernels, and `glue` is the inclusion of the direct sum in `L²(X_B)`. `Division.glue_Q` is the first sentence of the proof: `Q` is the orthogonal projection onto the functions that are constant on each piece.

```lean
-- Matryoshka.lean
structure Division (B : Interval) (m : ℕ) where
  /-- the points of the division -/
  t : ℕ → ℝ
  left : t 0 = B.a
  right : t m = B.b
  mono : ∀ i < m, t i < t (i + 1)

def part (i : Fin m) : Interval where
  a := D.t i
  b := D.t (i + 1)
  pos := B.pos.trans_le (D.mem i.2.le).1
  lt := D.mono i i.2

noncomputable def ext (k : ℝ) (h : X ≤ Y) : L2 k X →L[ℝ] L2 k Y :=
  LinearMap.mkContinuous
    { toFun := fun v => (memLp_ext h v).toLp _
      map_add' := fun v w => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, ← indicator_add']
        exact indicator_congr h (Lp.coeFn_add v w)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        refine (indicator_congr h (Lp.coeFn_smul c v)).trans (.of_eq ?_)
        exact indicator_const_smul _ c _ } 1 fun v => by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
      ← mu_eq_restrict k h]

noncomputable def Q (k : ℝ) (v : L2 k B) (i : Fin m) : ground k (D.part i) :=
  ⟨P0 k (D.part i) (restr k (D.part_le i) v), by rw [P0_apply]; exact const_mem _⟩

noncomputable def glue (k : ℝ) (f : (i : Fin m) → ground k (D.part i)) : L2 k B :=
  ∑ i, ext k (D.part_le i) (f i)

noncomputable def stepSpace (k : ℝ) : Submodule ℝ (L2 k B) :=
  ⨅ i, (ground k (D.part i)).comap (restr k (D.part_le i) : L2 k B →ₗ[ℝ] L2 k (D.part i))

theorem Division.glue_Q (v : L2 k B) : D.glue k (D.Q k v) = (D.stepSpace k).starProjection v

theorem Division.assembly (v : L2 k B) :
    P0 k B (D.glue k (D.Q k v)) = P0 k B v ∧ avg k B v =
      ∑ i, (D.part i).mass k / B.mass k * avg k (D.part i) (restr k (D.part_le i) v)

theorem Division.sum_weights (k : ℝ) : (∀ i, 0 < (D.part i).mass k / B.mass k) ∧
    ∑ i, (D.part i).mass k / B.mass k = 1
```

## The remark after Theorem 5.1, other operators

Parts (1), (3) and (4) need only that the operator has the form `-w⁻¹(p u')'` with `p, w > 0`, the Neumann condition, and, for the second half of (3), eigenvalues that change with the length.

```lean
-- SturmLiouville.lean
structure NeumannDom (p : ℝ → ℝ) (a b : ℝ) (u u' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ y ∈ Icc a b, HasDerivWithinAt u (u' y) (Icc a b) y
  ac : AbsolutelyContinuousOnInterval (fun y => p y * u' y) a b
  left : u' a = 0
  right : u' b = 0

noncomputable def slOp (w p u' : ℝ → ℝ) (y : ℝ) : ℝ := -((w y)⁻¹ * deriv (fun z => p z * u' z) y)

lemma slOp_recency (k : ℝ) (u' : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    slOp (fun y => y ^ (k - 2)) (fun y => y ^ k) u' y = recencyOp k u' y

noncomputable def wmean (w : ℝ → ℝ) (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ y in a..b, u y * w y) / ∫ y in a..b, w y

theorem sl_const (w p : ℝ → ℝ) (a b c : ℝ) :
    NeumannDom p a b (fun _ => c) (fun _ => 0) ∧ ∀ y, slOp w p (fun _ => 0) y = 0

theorem sl_ground (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ y ∈ Icc a b, 0 < p y)
    (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ y ∈ Icc a b, 0 < w y) (hu : NeumannDom p a b u u')
    (he : ∀ᵐ y ∂volume.restrict (Ioc a b), slOp w p u' y = l * u y)
    (hne : ∃ y ∈ Icc a b, u y ≠ 0) :
    0 ≤ l ∧ (l = 0 ↔ ∃ c, ∀ y ∈ Icc a b, u y = c)

theorem sl_coherence {a' b' l' : ℝ} (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (hp : ContinuousOn p (Icc a' b')) (hp0 : ∀ y ∈ Icc a' b', 0 < p y)
    (hw : ContinuousOn w (Icc a' b')) (hw0 : ∀ y ∈ Icc a' b', 0 < w y)
    (hu : NeumannDom p a' b' u u')
    (he : ∀ᵐ y ∂volume.restrict (Ioc a' b'), slOp w p u' y = l * u y)
    (hne : ∃ y ∈ Icc a' b', u y ≠ 0) (hl : l' ≠ l) :
    (∃ y ∈ Icc a b, u y ≠ 0) ∧ ¬ ∃ v', NeumannDom p a b u v' ∧
      ∀ᵐ y ∂volume.restrict (Ioc a b), slOp w p v' y = l' * u y

theorem sl_assembly {t : ℕ → ℝ} {m : ℕ} (ht : ∀ i < m, t i < t (i + 1))
    (hw : ContinuousOn w (Icc (t 0) (t m))) (hw0 : ∀ y ∈ Icc (t 0) (t m), 0 < w y)
    (hu : IntervalIntegrable (fun y => u y * w y) volume (t 0) (t m)) :
    wmean w (t 0) (t m) u = ∑ i ∈ Finset.range m,
      (∫ y in t i..t (i + 1), w y) / (∫ y in t 0..t m, w y) * wmean w (t i) (t (i + 1)) u
```

## The remark after Theorem 5.1, the gap as the scope grows

For `k ≠ 1` the gap does not close as the scope grows. For `k = 1`, where `V_0 = 0`, it closes like `π²/T²`. `isGLB_gap` says that `V_0` is the greatest lower bound of the gaps for every `k`, and that it is not attained.

```lean
-- Coherence.lean
theorem gap_weight_one : V0 1 = 0 ∧
    (∀ X : Interval, eigval 1 X 1 - eigval 1 X 0 = π ^ 2 / X.len ^ 2) ∧
      ∀ ε > 0, ∃ T₀, ∀ X : Interval, T₀ < X.len → eigval 1 X 1 - eigval 1 X 0 < ε

theorem isGLB_gap (k : ℝ) :
    IsGLB (range fun X : Interval => eigval k X 1 - eigval k X 0) (V0 k) ∧
      ∀ X : Interval, eigval k X 1 - eigval k X 0 ≠ V0 k
```

## Section 5.3, what the theorem says and does not say

If `f` is `1` on `X_A` and is extended by zero, its mode-0 value is `1` at scope `A` and `μ_k(X_A)/μ_k(X_B) < 1` at scope `B`. The norm of the function `1` is `μ_k(X)^{1/2}`. Every eigenvalue with `n ≥ 1` varies with the scope.

```lean
-- Matryoshka.lean
theorem no_commutation (k : ℝ) {A B : Interval} (h : A < B) :
    P0 k A (const k A 1) = const k A 1 ∧
      P0 k B (ext k h.le (const k A 1)) = const k B (A.mass k / B.mass k) ∧
      A.mass k / B.mass k < 1 ∧
      P0 k B (ext k h.le (const k A 1)) ≠ ext k h.le (P0 k A (const k A 1))

theorem norm_one_sq (k : ℝ) (X : Interval) : ‖const k X 1‖ ^ 2 = X.mass k

lemma mass_lt_mass (k : ℝ) {A B : Interval} (h : A < B) : A.mass k < B.mass k

theorem eigval_lt_eigval (k : ℝ) {A B : Interval} (h : A < B) {n : ℕ} (hn : 1 ≤ n) :
    eigval k B n < eigval k A n
```

## Sections 1 and 5.3, the top eigenmode of the kernel

The top eigenmode `ψ_0` of the reconstruction kernel overlaps the ground state of `L_k` but does not coincide with it, and it varies across scopes. `kernel_mode_overlap` says that `∫ ψ_0 dμ_k ≠ 0` and that no eigenmode is constant. `kernel_mode_not_coherent` says for `X_A ⊂ X_B` that the restriction of `ψ_n` on `X_B` is not a multiple of `ψ_n` on `X_A`, for every `n`. `kernel_mode_restrict` is the same for the kernel in the variable `t = log y`. `EigenSeq`, `opK` and `Top` are explained in the entry on Section 3.4.

```lean
-- KernelModes.lean
theorem kernel_mode_overlap (hk : 0 < k) (X : Interval) {σ : ℕ → ℝ} {ψ}
    (h : EigenSeq (opK k X.a X.b) σ ψ) :
    ∫ y, ψ 0 y ∂mu k X ≠ 0 ∧ ∀ n, ¬ ∃ c : ℝ, ψ n =ᵐ[mu k X] fun _ => c

theorem kernel_mode_not_coherent (hk : 0 < k) {A B : Interval} (h : A < B) {σ σ' : ℕ → ℝ} {ψ ψ'}
    (hA : EigenSeq (opK k A.a A.b) σ ψ) (hB : EigenSeq (opK k B.a B.b) σ' ψ') (n : ℕ) :
    ¬ ∃ c : ℝ, ψ' n =ᵐ[mu k A] fun y => c * ψ n y

theorem kernel_mode_restrict (hk : 0 < k) (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (hne : b - a < b' - a') {σ σ' : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI a b)}
    {ψ' : ℕ → Lp ℝ 2 (lebI a' b')} (h : EigenSeq (Top k α a b) σ ψ)
    (h' : EigenSeq (Top k α a' b') σ' ψ') (n : ℕ) :
    ¬ ∃ c : ℝ, ψ' n =ᵐ[lebI a b] fun t => c * ψ n t
```

## Corollary 6.1, cross-scope mode-0 identity

The restriction maps `R_{BA} : 𝒢(X_B) → 𝒢(X_A)` are isomorphisms with `R_{BA} R_{CB} = R_{CA}`. Up to a scalar the constant `1` is the only function on `{y > 0}` whose restriction to every bounded interval is a ground state there. Every ground state is the restriction of exactly one multiple of it. `groundRestr k h` is an isomorphism by its type, and its proof is part of the definition. `one_function` is about functions up to sets of measure zero and `one_function'` about functions.

```lean
-- Matryoshka.lean
noncomputable def groundRestr (k : ℝ) (h : X ≤ Y) : ground k Y ≃ₗ[ℝ] ground k X :=
  LinearEquiv.ofBijective
    ((restr k h : L2 k Y →ₗ[ℝ] L2 k X).restrict fun _ hv => restr_mem_ground h hv) <| by
    constructor
    · intro v w hvw
      obtain ⟨c, hc⟩ := mem_ground_iff.1 v.2
      obtain ⟨e, he⟩ := mem_ground_iff.1 w.2
      have h1 : restr k h v = restr k h w := congrArg Subtype.val hvw
      rw [hc, he, restr_const, restr_const] at h1
      exact Subtype.ext (by rw [hc, he, const_injective k X h1])
    · intro v
      obtain ⟨c, hc⟩ := mem_ground_iff.1 v.2
      exact ⟨⟨const k Y c, const_mem c⟩, Subtype.ext ((restr_const h c).trans hc.symm)⟩
```

```lean
-- Coherence.lean
theorem groundRestr_trans (k : ℝ) {A B C : Interval} (h : A ≤ B) (h' : B ≤ C) :
    (groundRestr k h').trans (groundRestr k h) = groundRestr k (h.trans h')

theorem one_function (k : ℝ) (u : ℝ → ℝ) :
    (∀ X : Interval, ∃ v ∈ ground k X, v =ᵐ[mu k X] u) ↔
      ∃ c, ∀ᵐ y ∂volume.restrict (Ioi 0), u y = c
```

```lean
-- ../RecencyOperator/Restriction.lean
def IsGround (k a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ u', RecencyDom k a b u u' ∧ ∀ᵐ y ∂volume.restrict (Ioc a b), recencyOp k u' y = 0
```

```lean
-- Coherence.lean
theorem one_function' (k : ℝ) (u : ℝ → ℝ) :
    (∀ X : Interval, IsGround k X.a X.b u) ↔ ∃ c, ∀ y, 0 < y → u y = c

theorem existsUnique_multiple {v : L2 k X} (hv : v ∈ ground k X) :
    ∃! c : ℝ, v =ᵐ[mu k X] fun _ => c * 1
```

## Section 6.3, (L2)

For `u ∈ H¹`, `‖u - P_0 u‖² ≤ V_0⁻¹ ∫ y^k |u'|² dy` holds at every scope with the same constant. `u ∈ H¹` is `FormDom` in Lean, and `k ≠ 1`, as in Section 5. `gap_step` shows that the condition on `u` is needed: there is a step function for which the right side is `0` and the left side is positive.

```lean
-- ../RecencyOperator/Gap.lean
structure FormDom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k ε Y : ℝ) (R : ℝ → E) :
    Prop where
  ac : AbsolutelyContinuousOnInterval R ε Y
  int : IntervalIntegrable (fun y => y ^ k * ‖deriv R y‖ ^ 2) volume ε Y
```

```lean
-- Coherence.lean
theorem gap_every_scope (hk : k ≠ 1) {u : ℝ → ℝ} (hu : FormDom k X.a X.b u) {v : L2 k X}
    (hv : v =ᵐ[mu k X] u) :
    ‖v - P0 k X v‖ ^ 2 ≤ (V0 k)⁻¹ * ∫ y in X.a..X.b, y ^ k * deriv u y ^ 2

theorem gap_step (k : ℝ) (X : Interval) : ∃ (u : ℝ → ℝ) (v : L2 k X), v =ᵐ[mu k X] u ∧
    (∀ᵐ y, HasDerivAt u 0 y) ∧ ∫ y in X.a..X.b, y ^ k * deriv u y ^ 2 = 0 ∧
      0 < ‖v - P0 k X v‖ ^ 2
```

## Remark 6.2, on the foundational commitment

`X ↦ 𝒢(X)` is a functor on the inclusions of bounded intervals, isomorphic to a constant one.

```lean
-- Coherence.lean
noncomputable def groundEquiv (k : ℝ) (X : Interval) : ℝ ≃ₗ[ℝ] ground k X :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨const k X c, const_mem c⟩
      map_add' := fun c e => Subtype.ext (map_add (Lp.const 2 (mu k X)) c e)
      map_smul' := fun c e => Subtype.ext <| by
        change const k X (c * e) = c • const k X e
        rw [const_eq_smul, const_eq_smul e, smul_smul] }
    ⟨fun c e h => const_injective k X (congrArg Subtype.val h), fun v => by
      obtain ⟨c, hc⟩ := mem_ground_iff.1 v.2
      exact ⟨c, Subtype.ext hc.symm⟩⟩

noncomputable def groundFunctor (k : ℝ) : Intervalᵒᵖ ⥤ ModuleCat ℝ where
  obj X := ModuleCat.of ℝ (ground k X.unop)
  map f := ModuleCat.ofHom (groundRestr k (leOfHom f.unop)).toLinearMap
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (Lp.ext ?_))
    exact restr_ae le_rfl (v : L2 k X.unop)
  map_comp {X Y Z} f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    exact (restr_trans (leOfHom g.unop) (leOfHom f.unop) (v : L2 k X.unop)).symm

noncomputable def groundFunctorIso (k : ℝ) :
    (Functor.const Intervalᵒᵖ).obj (ModuleCat.of ℝ ℝ) ≅ groundFunctor k :=
  NatIso.ofComponents (fun X => (groundEquiv k X.unop).toModuleIso) fun f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext ?_)
    exact (restr_const (leOfHom f.unop) c).symm
```

## Section 7.1, Dirichlet conditions

With Dirichlet conditions the ground state would depend on the interval. In Lean: the lowest eigenvalue is `V_0 + π²/T²`, which changes with the length, and for `X_A ⊂ X_B` a ground state on `X_B` has no zero inside `X_B`, so its restriction to `X_A` is not an eigenfunction on `X_A` for any eigenvalue.

```lean
-- Dirichlet.lean
def IsDirichletEigen (k : ℝ) (X : Interval) (l : ℝ) (u : ℝ → ℝ) : Prop :=
  (∃ u' : ℝ → ℝ, (∀ y ∈ Icc X.a X.b, HasDerivWithinAt u (u' y) (Icc X.a X.b) y) ∧
    AbsolutelyContinuousOnInterval (fun y => y ^ k * u' y) X.a X.b ∧
    ∀ᵐ y ∂volume.restrict (Ioc X.a X.b), recencyOp k u' y = l * u y) ∧
  u X.a = 0 ∧ u X.b = 0 ∧ ∃ y ∈ Icc X.a X.b, u y ≠ 0

theorem dirichlet_lowest (k : ℝ) (X : Interval) :
    IsLeast {l | ∃ u, IsDirichletEigen k X l u} (V0 k + π ^ 2 / X.len ^ 2) ∧
      IsDirichletEigen k X (V0 k + π ^ 2 / X.len ^ 2)
        (fun y => y ^ (-((k - 1) / 2)) * sin (π / X.len * log (y / X.a))) ∧
      ∀ Y : Interval, X < Y → V0 k + π ^ 2 / Y.len ^ 2 < V0 k + π ^ 2 / X.len ^ 2

theorem dirichlet_not_coherent {A B : Interval} (h : A < B)
    (hu : IsDirichletEigen k B (V0 k + π ^ 2 / B.len ^ 2) u) :
    (∀ y ∈ Ioo B.a B.b, u y ≠ 0) ∧ ∀ l, ¬ IsDirichletEigen k A l u
```

## Section 8.1, constants and the action of weight `k`

For `k ≠ 0` a constant function is annihilated by `Δ_k`, but the weight-`k` action does not preserve constants.

```lean
-- Laplacian.lean
theorem constants_not_preserved {k : ℝ} (hk : k ≠ 0) :
    (∀ c τ : ℂ, lap k (fun _ => c) τ = 0) ∧
      ∃ g : SL(2, ℝ), ¬ ∃ c, ∀ τ ∈ halfPlane, slash k g (fun _ => 1) τ = c
```
