# Rotation, Dilation, Shear: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`rotation-dilation-shear`](https://github.com/johnzfitch/rotation-dilation-shear). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definitions

```lean
-- Transport.lean
structure IsTransport (W : ℝ × ℝ → 𝔸) (P : ℝ → ℝ → 𝔸) : Prop where
  init : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), P 0 q.2 = 1
  deriv : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), HasDerivAt (fun s => P s q.2) (P q.1 q.2 * W q) q.1
```

```lean
-- Holonomy.lean
noncomputable def curvature (Vn Vl : ℝ × ℝ → 𝔸) (p : ℝ × ℝ) : 𝔸 :=
  fderiv ℝ Vl p (1, 0) - fderiv ℝ Vn p (0, 1) + ⁅Vn p, Vl p⁆

structure Transports (Vn Vl : ℝ × ℝ → 𝔸) (p : ℝ × ℝ) (A B : ℝ → ℝ → 𝔸) : Prop where
  along_n : IsTransport (fun q => Vn (p + q)) A
  along_l : IsTransport (fun q => Vl (p + q.swap)) (fun η ε => B ε η)

def viaN (A B : ℝ → ℝ → 𝔸) (q : ℝ × ℝ) : 𝔸 := A q.1 0 * B q.1 q.2

def viaL (A B : ℝ → ℝ → 𝔸) (q : ℝ × ℝ) : 𝔸 := B 0 q.2 * A q.1 q.2
```

```lean
-- Frame.lean
structure IsFrame (Vn Vl : ℝ × ℝ → 𝔸) (p : ℝ × ℝ) (U : ℝ × ℝ → 𝔸) : Prop where
  isUnit : ∀ᶠ q in 𝓝 p, IsUnit (U q)
  deriv_n : ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => U (s, q.2)) (U q * Vn q) q.1
  deriv_l : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => U (q.1, t)) (U q * Vl q) q.2
```

```lean
-- Basis.lean
def R : Mat := !![0, 1; -1, 0]

def D : Mat := !![1, 0; 0, -1]

def S : Mat := !![0, 1; 0, 0]

def comb (ρ δ σ : ℝ) : Mat := ρ • R + δ • D + σ • S

def rot (M : Mat) : ℝ := -M 1 0

def dil (M : Mat) : ℝ := M 0 0

def shr (M : Mat) : ℝ := M 0 1 + M 1 0
```

## Section 1

A single smooth `U(n, ℓ)` satisfying both laws exists locally exactly when the curvature
vanishes.

```lean
-- Frame.lean
theorem exists_isFrame_iff [CompleteSpace 𝔸] {Vn Vl : ℝ × ℝ → 𝔸} {p : ℝ × ℝ}
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    (∃ U, IsFrame Vn Vl p U) ↔ ∀ᶠ q in 𝓝 p, curvature Vn Vl q = 0
```

## Section 1, "the metaplectic lift is parallel"

The paper works in the `SL₂` shadow and says that the metaplectic lift is parallel. `Mp₂` is the double
cover of `SL₂(ℝ)` by the square roots of `cz + d`. One-parameter subgroups, and frames on simply connected
surfaces, have exactly one lift with a given starting value. The transports near a point have continuous lifts, and
the two orders around a small rectangle agree for the lifts exactly when they agree in `SL₂(ℝ)`. For constant
velocities this holds for steps of any length. The lift of the rotation by `2π` is `ε ≠ 1`.

```lean
-- Metaplectic.lean
abbrev SL₂ : Type := SpecialLinearGroup (Fin 2) ℝ

abbrev Mp₂ : Type := Mp Unit

def coords : Fin 2 ≃ Unit ⊕ Unit where
  toFun := ![.inl (), .inr ()]
  invFun := Sum.elim (fun _ => 0) (fun _ => 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases i with ⟨⟩ | ⟨⟩ <;> rfl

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

def proj₂ : Mp₂ →* SL₂ := spSL.toMonoidHom.comp Mp.proj

theorem isCoveringMap_proj₂ : IsCoveringMap proj₂

theorem proj₂_eq_one_iff (x : Mp₂) : proj₂ x = 1 ↔ x = 1 ∨ x = Mp.eps

theorem phi_sq (x : Mp₂) (Z : siegel Unit) :
    x.φ Z ^ 2 = ((proj₂ x).1 1 0 : ℂ) * Z.1 () () + ((proj₂ x).1 1 1 : ℂ)

theorem exists_lift_subgroup {γ : ℝ → SL₂} (hγ : Continuous γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) :
    ∃ Γ : C(ℝ, Mp₂), Γ 0 = 1 ∧ (∀ t, proj₂ (Γ t) = γ t) ∧ (∀ s t, Γ (s + t) = Γ s * Γ t) ∧
      ∀ Γ' : C(ℝ, Mp₂), Γ' 0 = 1 → (∀ t, proj₂ (Γ' t) = γ t) → Γ' = Γ

def liftExp (X : Mat) (hX : X.trace = 0) : C(ℝ, Mp₂) := (exists_liftExp X hX).choose

-- assumes hX : Matrix.trace X = 0
theorem proj₂_liftExp (t : ℝ) : (proj₂ (liftExp X hX t)).1 = exp (t • X)

-- assumes hX : Matrix.trace X = 0
theorem liftExp_add (s t : ℝ) : liftExp X hX (s + t) = liftExp X hX s * liftExp X hX t

theorem liftExp_D (t : ℝ) (Z : siegel Unit) :
    (liftExp D trace_D t).φ Z = (Real.exp (-t / 2) : ℂ)

theorem liftExp_S (t : ℝ) (Z : siegel Unit) : (liftExp S trace_S t).φ Z = 1

theorem liftExp_R (t : ℝ) :
    (liftExp R trace_R t).φ (basePt Unit) = Complex.exp (-(t / 2) * Complex.I)

theorem liftExp_R_turn : liftExp R trace_R (2 * Real.pi) = Mp.eps ∧
    (Mp.eps : Mp₂) ≠ 1 ∧ liftExp R trace_R (4 * Real.pi) = 1

theorem exists_lift_frame {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] (U : C(M, SL₂)) (m₀ : M) (x₀ : Mp₂) (h : proj₂ x₀ = U m₀) :
    ∃! U' : C(M, Mp₂), U' m₀ = x₀ ∧ ∀ m, proj₂ (U' m) = U m

theorem lifts_commute_step {X Y : Mat} (hX : X.trace = 0) (hY : Y.trace = 0) (s t : ℝ) :
    liftExp X hX s * liftExp Y hY t = liftExp Y hY t * liftExp X hX s ↔
      exp (s • X) * exp (t • Y) = exp (t • Y) * exp (s • X)

theorem lifts_commute_iff {X Y : Mat} (hX : X.trace = 0) (hY : Y.trace = 0) :
    ((∀ s t, liftExp X hX s * liftExp Y hY t = liftExp Y hY t * liftExp X hX s) ↔
      ∀ s t : ℝ, exp (s • X) * exp (t • Y) = exp (t • Y) * exp (s • X)) ∧
    ((∀ s t : ℝ, exp (s • X) * exp (t • Y) = exp (t • Y) * exp (s • X)) ↔ ⁅X, Y⁆ = 0)

theorem transports_lift {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ} {A B : ℝ → ℝ → Mat}
    (h : Transports Vn Vl p A B) (hn : ContinuousAt Vn p) (hl : ContinuousAt Vl p)
    (tn : ∀ q, (Vn q).trace = 0) (tl : ∀ q, (Vl q).trace = 0) :
    ∃ r > 0, ∃ A' B' : ℝ → ℝ → Mp₂, (∀ ε η, |ε| ≤ r → |η| ≤ r →
        (proj₂ (A' ε η)).1 = A ε η ∧ (proj₂ (B' ε η)).1 = B ε η) ∧
      (∀ η, |η| ≤ r → A' 0 η = 1 ∧ ContinuousOn (fun ε => A' ε η) (Icc (-r) r)) ∧
      (∀ ε, |ε| ≤ r → B' ε 0 = 1 ∧ ContinuousOn (fun η => B' ε η) (Icc (-r) r)) ∧
      ∀ ε η, |ε| ≤ r → |η| ≤ r →
        (A' ε 0 * B' ε η = B' 0 η * A' ε η ↔ viaN A B (ε, η) = viaL A B (ε, η))
```

## Sections 2 and 3

`(R, D, S)` is a basis of `𝔰𝔩₂(ℝ)`, and its one-parameter subgroups are rotation, dilation
and shear.

```lean
-- Basis.lean
theorem trace_eq_zero_iff (M : Mat) :
    M.trace = 0 ↔ ∃! c : ℝ × ℝ × ℝ, M = comb c.1 c.2.1 c.2.2

theorem exp_R (t : ℝ) :
    exp (t • R) = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]

theorem exp_D (t : ℝ) : exp (t • D) = !![Real.exp t, 0; 0, Real.exp (-t)]

theorem exp_S (t : ℝ) : exp (t • S) = !![1, t; 0, 1]
```

## Section 4

RoPE acts by `exp(-ω n R)`; the ALiBi factor is the first entry of `exp(-m d D)`; a uniform
rescaling is central and has no component in `𝔰𝔩₂`.

```lean
-- Basis.lean
theorem rope (ω n : ℝ) :
    !![Real.cos (ω * n), -Real.sin (ω * n); Real.sin (ω * n), Real.cos (ω * n)]
      = exp (n • comb (-ω) 0 0)

theorem alibi (m d : ℝ) : Real.exp (-(m * d)) = exp (d • comb 0 (-m) 0) 0 0

theorem uniform_rescaling (c : ℝ) (M : Mat) :
    Commute (c • (1 : Mat)) M ∧
      c • (1 : Mat) - ((c • (1 : Mat)).trace / 2) • (1 : Mat) = 0
```

## Proposition 5.1

`[D, S] = 2S`, `[R, S] = D`, `[D, R] = -2R + 4S`.

```lean
-- Basis.lean
theorem lie_D_S : ⁅D, S⁆ = (2 : ℝ) • S

theorem lie_R_S : ⁅R, S⁆ = D

theorem lie_D_R : ⁅D, R⁆ = (-2 : ℝ) • R + (4 : ℝ) • S
```

## Theorem 6.1

The curvature vanishes at `(n, ℓ)` exactly when the transports along `n` and `ℓ` commute to
leading order, that is to order `ε η`.

```lean
-- Holonomy.lean
theorem exists_transports [CompleteSpace 𝔸] {Vn Vl : ℝ × ℝ → 𝔸} {p : ℝ × ℝ}
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    ∃ A B, Transports Vn Vl p A B

theorem holonomy_isLittleO (h : Transports Vn Vl p A B)
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    (fun q => viaN A B q - viaL A B q - (q.1 * q.2) • curvature Vn Vl p) =o[𝓝 0]
      fun q : ℝ × ℝ => q.1 * q.2

theorem commutation_diagnostic (h : Transports Vn Vl p A B)
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    curvature Vn Vl p = 0 ↔
      (fun q => viaN A B q - viaL A B q) =o[𝓝 0] fun q : ℝ × ℝ => q.1 * q.2
```

```lean
-- Basis.lean
theorem curvature_comb {ρn δn σn ρl δl σl : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hρn : DifferentiableAt ℝ ρn p) (hδn : DifferentiableAt ℝ δn p)
    (hσn : DifferentiableAt ℝ σn p) (hρl : DifferentiableAt ℝ ρl p)
    (hδl : DifferentiableAt ℝ δl p) (hσl : DifferentiableAt ℝ σl p) :
    curvature (fun q => comb (ρn q) (δn q) (σn q)) (fun q => comb (ρl q) (δl q) (σl q)) p =
      comb
        (fderiv ℝ ρl p (1, 0) - fderiv ℝ ρn p (0, 1) + 2 * (ρn p * δl p - δn p * ρl p))
        (fderiv ℝ δl p (1, 0) - fderiv ℝ δn p (0, 1) + (ρn p * σl p - σn p * ρl p))
        (fderiv ℝ σl p (1, 0) - fderiv ℝ σn p (0, 1)
          + (-4 * (ρn p * δl p - δn p * ρl p) + 2 * (δn p * σl p - σn p * δl p)))

theorem curvature_eq_comb {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ}
    (hn : DifferentiableAt ℝ Vn p) (hl : DifferentiableAt ℝ Vl p)
    (tn : ∀ q, (Vn q).trace = 0) (tl : ∀ q, (Vl q).trace = 0) :
    curvature Vn Vl p = comb (rot (curvature Vn Vl p)) (dil (curvature Vn Vl p))
      (shr (curvature Vn Vl p))
```

## Theorem 6.1, locally constant fits

For locally constant fits the curvature is the bracket.

```lean
-- Holonomy.lean
theorem curvature_const (X Y : 𝔸) (p : ℝ × ℝ) :
    curvature (fun _ => X) (fun _ => Y) p = ⁅X, Y⁆
```

## Section 7 and Corollary 7.1

For `V_n = ρ R` and `V_ℓ = δ D` the curvature is `2ρδ R - 4ρδ S`.

```lean
-- Basis.lean
theorem worked_example (ρ δ : ℝ) (p : ℝ × ℝ) :
    curvature (fun _ => ρ • R) (fun _ => δ • D) p = comb (2 * ρ * δ) 0 (-4 * ρ * δ) ∧
    curvature (fun _ => ρ • R) (fun _ => δ • D) p = (-2 * ρ * δ) • !![0, 1; 1, 0]

theorem shear_emergence (ρ δ : ℝ) (p : ℝ × ℝ) :
    let F := curvature (fun _ => ρ • R) (fun _ => δ • D) p
    shr F = -4 * ρ * δ ∧ shr F = -2 * rot F ∧ dil F = 0 ∧ (ρ ≠ 0 → δ ≠ 0 → shr F ≠ 0)
```

## Definition 8.1 and Proposition 8.2

Read as a complex number along the first axis, `ρ R + δ D + σ S` gives `δ + iρ`; the kernel is
the line of `S`; shear does not move a state on that axis.

```lean
-- Scalar.lean
noncomputable def toC : (Fin 2 → ℝ) →ₗ[ℝ] ℂ where
  toFun v := (v 0 : ℂ) - v 1 * Complex.I
  map_add' u v := by simp; ring
  map_smul' c v := by simp; ring

theorem toC_exp_R (t : ℝ) (v : Fin 2 → ℝ) :
    toC (exp (t • R) *ᵥ v) = Complex.exp (t * Complex.I) * toC v

def e₁ : Fin 2 → ℝ := ![1, 0]

theorem shear_blind_spot :
    (∀ ρ δ σ : ℝ, toC (comb ρ δ σ *ᵥ e₁) = δ + ρ * Complex.I) ∧
    (∀ z : ℂ, ∃ V : Mat, V.trace = 0 ∧ toC (V *ᵥ e₁) = z) ∧
    (∀ V : Mat, V.trace = 0 → (toC (V *ᵥ e₁) = 0 ↔ ∃ σ : ℝ, V = σ • S)) ∧
    (∀ t c : ℝ, exp (t • S) *ᵥ (c • e₁) = c • e₁)
```

## Other states and their average

At `z = |z| e^{iφ}` the first-order changes of `log z` are `i`, `e^{-2iφ}` and
`(i/2)(1 - e^{-2iφ})`; averaged over `φ` they are `i`, `0`, `i/2`.

```lean
-- Scalar.lean
noncomputable def rate (V : Mat) (v : Fin 2 → ℝ) : ℂ := toC (V *ᵥ v) / toC v

theorem hasDerivAt_log_read (X : Mat) {v : Fin 2 → ℝ} (hv : toC v ≠ 0) :
    HasDerivAt (fun t : ℝ => Complex.log (toC (exp (t • X) *ᵥ v) / toC v)) (rate X v) 0

theorem rates {r φ : ℝ} (hr : r ≠ 0) {v : Fin 2 → ℝ}
    (hv : toC v = r * Complex.exp (φ * Complex.I)) :
    rate R v = Complex.I ∧
    rate D v = Complex.exp (-2 * φ * Complex.I) ∧
    rate S v = Complex.I / 2 * (1 - Complex.exp (-2 * φ * Complex.I))

noncomputable def unitState (φ : ℝ) : Fin 2 → ℝ := ![Real.cos φ, -Real.sin φ]

theorem average_rate (ρ δ σ : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), rate (comb ρ δ σ) (unitState φ) =
      (ρ + σ / 2) * Complex.I
```

## Corollary 8.3

`log(z_{nℓ}/z_{ℓn}) = ε η (δ_F + i ρ_F)` to leading order. A mixed coefficient `γ` of a fitted
function can be nonzero when the curvature is zero.

```lean
-- Scalar.lean
theorem order_mismatch_first_axis {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ} {A B : ℝ → ℝ → Mat}
    (h : Transports Vn Vl p A B) (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    (fun q : ℝ × ℝ => Complex.log (toC (viaN A B q *ᵥ e₁) / toC (viaL A B q *ᵥ e₁))
      - ((q.1 * q.2 : ℝ) : ℂ) *
        (dil (curvature Vn Vl p) + rot (curvature Vn Vl p) * Complex.I)) =o[𝓝 0]
      fun q : ℝ × ℝ => q.1 * q.2

theorem mixed_coefficient (γ : ℝ) :
    let Vn : ℝ × ℝ → Mat := fun q => (γ * q.2) • D
    let Vl : ℝ × ℝ → Mat := fun q => (γ * q.1) • D
    let U : ℝ × ℝ → Mat := fun q => exp ((γ * q.1 * q.2) • D)
    (∀ p, curvature Vn Vl p = 0) ∧
    (∀ q : ℝ × ℝ, HasDerivAt (fun n => U (n, q.2)) (U q * Vn q) q.1) ∧
    (∀ q : ℝ × ℝ, HasDerivAt (fun l => U (q.1, l)) (U q * Vl q) q.2) ∧
    (∀ q : ℝ × ℝ, toC (U q *ᵥ e₁) = Complex.exp (γ * q.1 * q.2))
```

## After Corollary 8.3

For `V_n = D`, `V_ℓ = S` the curvature is `2S` and the two orders agree on the first axis. A
state on the second axis gives `-δ_F + i(ρ_F + σ_F)`, and the two readings determine `F`.

```lean
-- Scalar.lean
theorem curvature_missed (p q : ℝ × ℝ) :
    curvature (fun _ => D) (fun _ => S) p = (2 : ℝ) • S ∧
    viaN (fun ε _ => exp (ε • D)) (fun _ η => exp (η • S)) q *ᵥ e₁ =
      viaL (fun ε _ => exp (ε • D)) (fun _ η => exp (η • S)) q *ᵥ e₁

def e₂ : Fin 2 → ℝ := ![0, 1]

theorem order_mismatch_second_axis {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ} {A B : ℝ → ℝ → Mat}
    (h : Transports Vn Vl p A B) (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p)
    (tF : (curvature Vn Vl p).trace = 0) :
    (fun q : ℝ × ℝ => Complex.log (toC (viaN A B q *ᵥ e₂) / toC (viaL A B q *ᵥ e₂))
      - ((q.1 * q.2 : ℝ) : ℂ) *
        (-dil (curvature Vn Vl p)
          + (rot (curvature Vn Vl p) + shr (curvature Vn Vl p)) * Complex.I)) =o[𝓝 0]
      fun q : ℝ × ℝ => q.1 * q.2

theorem two_probes {F : Mat} (hF : F.trace = 0) :
    F = comb (rate F e₁).im (rate F e₁).re ((rate F e₂).im - (rate F e₁).im) ∧
      (rate F e₂).re = -(rate F e₁).re
```
