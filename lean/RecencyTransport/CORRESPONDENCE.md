# Identity-Protected Recency Transport: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`identity-protected-recency`](https://github.com/johnzfitch/identity-protected-recency). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Section 3, the operator, the spaces and the boundary conditions

`E` is a finite-dimensional complex space. The operator is `-∂² + α²` on `L²(a, b; E)`, and in most statements `(a, b) = (0, L)`. `Γ₀ u = (u(a), u(b))`, `Γ₁ u = (u'(a), -u'(b))`. An extension is given by a boundary condition: `H_B` has the condition `Γ₁ u = B Γ₀ u`, the Dirichlet operator `H_D` has `Γ₀ u = 0`, and `H_β` is `H_B` for `B = B_β = diag(β, -β)`, tensored with `I_E`. In Lean the operators are unbounded operators (`LinearPMap`) of the Hilbert space `L²(a, b; E)`. The numbers `eig α β L n` are `λ_0 = α² - β²` and `λ_n = α² + n² π² / L²`. `extOp α Θ a b` is the operator `-∂² + α²` with the boundary condition `(Γ₀ u, Γ₁ u) ∈ Θ`; `mem_ext` and `ext_apply` describe its domain and its values.

```lean
-- AbsCont.lean
noncomputable abbrev iv (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)
```

```lean
-- Sobolev.lean
structure H2 (a b : ℝ) (u u' : ℝ → E) : Prop where
  hasDeriv : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t
  ac : AbsolutelyContinuousOnInterval u' a b
  sq : MemLp (deriv u') 2 (iv a b)

noncomputable def sch (α : ℝ) (u u' : ℝ → E) (t : ℝ) : E := -deriv u' t + (α : ℂ) ^ 2 • u t

abbrev Bd (E : Type*) [NormedAddCommGroup E] : Type _ := PiLp 2 fun _ : Fin 2 => E

def pair (x y : E) : Bd E := WithLp.toLp 2 ![x, y]

def bv0 (a b : ℝ) (u : ℝ → E) : Bd E := pair (u a) (u b)

def bv1 (a b : ℝ) (u' : ℝ → E) : Bd E := pair (u' a) (-u' b)
```

```lean
-- Unbounded.lean
structure IsResolvent (A : H →ₗ.[ℂ] H) (z : ℂ) (R : H →L[ℂ] H) : Prop where
  mem : ∀ f, R f ∈ A.domain
  right : ∀ f, A ⟨R f, mem f⟩ - z • R f = f
  left : ∀ u : A.domain, R (A u - z • (u : H)) = u

def Spec (A : H →ₗ.[ℂ] H) : Set ℂ := {z | ¬ ∃ R, IsResolvent A z R}

def IsEigenvalue (A : H →ₗ.[ℂ] H) (z : ℂ) : Prop := ∃ u : A.domain, (u : H) ≠ 0 ∧ A u = z • (u : H)

def IsSymm (A : H →ₗ.[ℂ] H) : Prop := A.IsFormalAdjoint A
```

```lean
-- Ode.lean
structure Dom (Θ : Submodule ℂ (Bd E × Bd E)) (a b : ℝ) (u u' : ℝ → E) : Prop where
  h2 : H2 a b u u'
  bc : (bv0 a b u, bv1 a b u') ∈ Θ
```

```lean
-- Extension.lean
abbrev L2 (a b : ℝ) (E : Type*) [NormedAddCommGroup E] : Type _ := Lp E 2 (iv a b)

-- assumes [FiniteDimensional ℂ E]
lemma mem_ext {g : L2 a b E} :
    g ∈ (extOp α Θ a b).domain ↔ ∃ u u', Dom Θ a b u u' ∧ g =ᵐ[iv a b] u

-- assumes [FiniteDimensional ℂ E]
lemma ext_apply (g : (extOp α Θ a b).domain) (h : H2 a b u u') (hg : (g : L2 a b E) =ᵐ[iv a b] u) :
    extOp α Θ a b g =ᵐ[iv a b] sch α u u'

-- assumes [FiniteDimensional ℂ E]
noncomputable abbrev HB (α : ℝ) (B : Bd E →ₗ[ℂ] Bd E) (a b : ℝ) : L2 a b E →ₗ.[ℂ] L2 a b E :=
  extOp α B.graph a b

def dirichlet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Submodule ℂ (Bd E × Bd E) := LinearMap.range (LinearMap.inr ℂ (Bd E) (Bd E))

noncomputable abbrev HD (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α a b : ℝ) : L2 a b E →ₗ.[ℂ] L2 a b E := extOp α (dirichlet E) a b
```

```lean
-- Robin.lean
noncomputable def robinB (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (β : ℝ) :
    Bd E →ₗ[ℂ] Bd E where
  toFun p := pair ((β : ℂ) • p 0) (-(β : ℂ) • p 1)
  map_add' p q := by
    refine pair_ext ?_ ?_ <;> simp only [pair_zero, pair_one, PiLp.add_apply] <;> module
  map_smul' c p := by
    refine pair_ext ?_ ?_ <;> simp only [pair_zero, pair_one, PiLp.smul_apply, RingHom.id_apply] <;>
      module

lemma robinB_eq (β : ℝ) : robinB ℂ β = Matrix.toEuclideanLin (Matrix.diagonal ![(β : ℂ), -β])

lemma dom_robin_iff : Dom (robinB E β).graph a b u u' ↔
    H2 a b u u' ∧ u' a = (β : ℂ) • u a ∧ u' b = (β : ℂ) • u b
```

## Remark 2.1, two gauges

`α² = 1/4 - s(1 - s)` for `s = k/2`, and `k(2 - k)/4 + (k - 1)²/4 = 1/4`. At `k = 3/2`: `3/16 + 1/16 = 1/4`. In Lean `shift k = (k - 1)/2`.

```lean
-- Liouville.lean
theorem roelcke_bridge (k : ℝ) :
    shift k ^ 2 = 1 / 4 - k / 2 * (1 - k / 2) ∧ k * (2 - k) / 4 + (k - 1) ^ 2 / 4 = 1 / 4 ∧
      shift (3 / 2) = 1 / 4 ∧ (3 / 2 : ℝ) * (2 - 3 / 2) / 4 = 3 / 16 ∧
      ((3 / 2 : ℝ) - 1) ^ 2 / 4 = 1 / 16
```

## Definition 3.1 and Lemma 3.1, `U_k` is unitary

`(U_k f)(t) = e^{αt} f(e^t)`, `α = (k - 1)/2`, is a unitary map of `L²((1, e^L), y^{k-2} dy)` onto `L²(0, L)`, with `(U_k⁻¹ u)(y) = y^{-α} u(log y)`.

```lean
-- Liouville.lean
noncomputable abbrev pet (k L : ℝ) : Measure ℝ := muOn k (Ioc 1 (Real.exp L))

noncomputable def Uk (k : ℝ) (f : ℝ → E) (t : ℝ) : E := Real.exp (shift k * t) • f (Real.exp t)

noncomputable def liouU (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (k : ℝ)
    (hL : 0 < L) : Lp E 2 (pet k L) ≃ₗᵢ[ℂ] L2 0 L E :=
  LinearIsometryEquiv.ofSurjective (liouIso E k hL) (liouIso_surjective k hL)

theorem liouU_ae (k : ℝ) (hL : 0 < L) (f : Lp E 2 (pet k L)) :
    liouU E k hL f =ᵐ[iv 0 L] fun t => Real.exp (shift k * t) • f (Real.exp t)

theorem liouU_symm_ae (k : ℝ) (hL : 0 < L) (g : L2 0 L E) :
    (liouU E k hL).symm g =ᵐ[pet k L] fun y => y ^ (-shift k) • g (Real.log y)

theorem integral_inner_Uk (hL : 0 < L) (f g : ℝ → E) :
    ∫ t, inner ℂ (Uk k f t) (Uk k g t) ∂iv 0 L = ∫ y, inner ℂ (f y) (g y) ∂pet k L
```

## Lemma 3.1, the conjugation

`U_k 𝓛_k U_k⁻¹ = H_α = -d²/dt² + α²`, for `𝓛_k f = -y^{2-k} (y^k f')'`. The recency-invariant mode `f = 1` is mapped to `e^{αt}`, and `H_α e^{αt} = 0`.

```lean
-- Liouville.lean
noncomputable def Lk (k : ℝ) (f' : ℝ → E) (y : ℝ) : E :=
  -(y ^ (2 - k) • deriv (fun z => z ^ k • f' z) y)

structure PetDom (k L : ℝ) (f f' : ℝ → E) : Prop where
  hasDeriv : ∀ y ∈ Icc 1 (Real.exp L), HasDerivWithinAt f (f' y) (Icc 1 (Real.exp L)) y
  ac : AbsolutelyContinuousOnInterval (fun y => y ^ k • f' y) 1 (Real.exp L)
  sq : MemLp (Lk k f') 2 (pet k L)

noncomputable def Uk' (k : ℝ) (f f' : ℝ → E) (t : ℝ) : E :=
  Real.exp (shift k * t) • (shift k • f (Real.exp t) + Real.exp t • f' (Real.exp t))

-- assumes [FiniteDimensional ℂ E]
theorem petDom_iff (hL : 0 < L) : PetDom k L f f' ↔ H2 0 L (Uk k f) (Uk' k f f')

-- assumes [FiniteDimensional ℂ E]
theorem liouville_operator (k : ℝ) (hL : 0 < L) (Θ : Submodule ℂ (Bd E × Bd E))
    (g h : Lp E 2 (pet k L)) :
    (∃ f f', PetDom k L f f' ∧ (bv0 0 L (Uk k f), bv1 0 L (Uk' k f f')) ∈ Θ ∧
      g =ᵐ[pet k L] f ∧ h =ᵐ[pet k L] Lk k f') ↔
    ∃ hd : liouU E k hL g ∈ (extOp (shift k) Θ 0 L).domain,
      extOp (shift k) Θ 0 L ⟨_, hd⟩ = liouU E k hL h

lemma neumann_iff (k L : ℝ) (f f' : ℝ → E) :
    (bv0 0 L (Uk k f), bv1 0 L (Uk' k f f')) ∈ (robinB E (shift k)).graph ↔
      f' 1 = 0 ∧ f' (Real.exp L) = 0

-- assumes [FiniteDimensional ℂ E]
theorem liouville_neumann (k : ℝ) (hL : 0 < L) (g h : Lp E 2 (pet k L)) :
    (∃ f f', PetDom k L f f' ∧ (f' 1 = 0 ∧ f' (Real.exp L) = 0) ∧
      g =ᵐ[pet k L] f ∧ h =ᵐ[pet k L] Lk k f') ↔
    ∃ hd : liouU E k hL g ∈ (Hid E (shift k) L).domain,
      Hid E (shift k) L ⟨_, hd⟩ = liouU E k hL h

theorem invariant_mode (k t : ℝ) :
    Uk k (fun _ => (1 : ℂ)) t = Real.exp (shift k * t) ∧
    HasDerivAt (fun t => (Real.exp (shift k * t) : ℂ)) (shift k * Real.exp (shift k * t)) t ∧
    sch (shift k) (fun t => (Real.exp (shift k * t) : ℂ))
      (fun t => (shift k * Real.exp (shift k * t) : ℂ)) t = 0 ∧
    Lk k (fun _ => (0 : ℂ)) t = 0
```

## Lemma 3.2, the boundary triplet

`⟨S u, v⟩ - ⟨u, S v⟩ = ⟨Γ₁ u, Γ₀ v⟩ - ⟨Γ₀ u, Γ₁ v⟩` for `S u = -u'' + α² u` on `H²(0, L)`, and `(Γ₀, Γ₁)` is onto `ℂ⁴`.

```lean
-- Sobolev.lean
-- assumes [FiniteDimensional ℂ E]
theorem H2.green (hab : a ≤ b) (h : H2 a b u u') (h2 : H2 a b v v') (α : ℝ) :
    ∫ t, inner ℂ (sch α u u' t) (v t) ∂iv a b - ∫ t, inner ℂ (u t) (sch α v v' t) ∂iv a b =
      inner ℂ (bv1 a b u') (bv0 a b v) - inner ℂ (bv0 a b u) (bv1 a b v')

-- assumes [FiniteDimensional ℂ E]
theorem H2.traces_surjective (hab : a < b) (p q : Bd E) :
    ∃ u u', H2 a b u u' ∧ bv0 a b u = p ∧ bv1 a b u' = q
```

## Section 3, the extensions are self-adjoint

For `B = B*` the extension `H_B` is self-adjoint, and its spectrum consists of eigenvalues. The same holds for `H_D`. The resolvents of `H_B` are compact; the paper has this for `H^id` only.

```lean
-- Extension.lean
structure IsSelfAdjRel (Θ : Submodule ℂ (Bd E × Bd E)) : Prop where
  symm : ∀ p ∈ Θ, ∀ q ∈ Θ, inner ℂ p.2 q.1 = inner ℂ p.1 q.2
  dim : Module.finrank ℂ Θ = Module.finrank ℂ (Bd E)

lemma isSelfAdjRel_graph {B : Bd E →ₗ[ℂ] Bd E} (hB : B.IsSymmetric) : IsSelfAdjRel B.graph where
  symm p hp q hq

lemma isSelfAdjRel_dirichlet : IsSelfAdjRel (dirichlet E) where
  symm p hp q hq

-- assumes [FiniteDimensional ℂ E]
theorem isSymm_ext (hab : a ≤ b) (α : ℝ) (hΘ : IsSelfAdjRel Θ) : IsSymm (extOp α Θ a b)

-- assumes [FiniteDimensional ℂ E]
theorem isSelfAdjoint_ext (hab : a < b) (α : ℝ) (hΘ : IsSelfAdjRel Θ) :
    IsSelfAdjoint (extOp α Θ a b)

-- assumes [FiniteDimensional ℂ E]
theorem spec_ext (hab : a < b) (α : ℝ) (hΘ : IsSelfAdjRel Θ) :
    Spec (extOp α Θ a b) = {z | IsEigenvalue (extOp α Θ a b) z}

-- assumes [FiniteDimensional ℂ E]
theorem exists_resolvent_ext (hab : a < b) (hΘ : IsSelfAdjRel Θ)
    (hz : ¬ IsEigenvalue (extOp α Θ a b) z) : ∃ R, IsResolvent (extOp α Θ a b) z R
```

```lean
-- Discrete.lean
-- assumes [FiniteDimensional ℂ E]
theorem isCompact_resolvent_HB (hab : a < b) (hB : B.IsSymmetric) {R : L2 a b E →L[ℂ] L2 a b E}
    (hR : IsResolvent (HB α B a b) z R) : IsCompactOperator R
```

## Proposition 3.3, the protecting parameter and the spectrum

The spectrum of `H_β` is `λ_0 = α² - β²` and `λ_n = α² + n² π² / L²`, `n ≥ 1`, with the modes `u_0 = e^{βt}` and `u_n = cos(nπt/L) + (βL/nπ) sin(nπt/L)`. The function `e^{αt}` lies in the domain of `H_β` if and only if `β = α`, and then `λ_0 = 0`. At `k = 3/2`: `λ_0 = 0` for `β = 1/4`, and `λ_0 = 1/16` for `β = 0`.

```lean
-- Robin.lean
-- assumes [FiniteDimensional ℂ E]
theorem isSelfAdjoint_robin (hab : a < b) (α β : ℝ) :
    IsSelfAdjoint (HB α (robinB E β) a b)

-- assumes [FiniteDimensional ℂ E]
theorem spec_robin [Nontrivial E] (hL : 0 < L) (α β : ℝ) :
    Spec (HB α (robinB E β) 0 L) =
      insert ((α : ℂ) ^ 2 - (β : ℂ) ^ 2)
        {z | ∃ n : ℕ, 1 ≤ n ∧ z = (α : ℂ) ^ 2 + n ^ 2 * Real.pi ^ 2 / (L : ℂ) ^ 2}

theorem mode_formula (β L : ℝ) : (∀ t, mode β L 0 t = Real.exp (β * t)) ∧
    ∀ n, n ≠ 0 → ∀ t, mode β L n t = Real.cos (n * Real.pi * t / L) +
      β * L / (n * Real.pi) * Real.sin (n * Real.pi * t / L)

theorem modes_robin (hL : 0 < L) (α β : ℝ) (n : ℕ) :
    (∃ v', Dom (robinB ℂ β).graph 0 L (fun t => (mode β L n t : ℂ)) v' ∧
      ∀ t, sch α (fun t => (mode β L n t : ℂ)) v' t = (eig α β L n : ℂ) * mode β L n t) ∧
    ∀ u u', Dom (robinB ℂ β).graph 0 L u u' →
      (∀ᵐ t ∂iv 0 L, sch α u u' t = (eig α β L n : ℂ) * u t) →
      ∃ c, ∀ t ∈ Icc 0 L, u t = c * mode β L n t

-- assumes [FiniteDimensional ℂ E]
theorem eigenspace_robin (hab : a < b) (h : Dom (robinB E β).graph a b u u') {n : ℕ}
    (he : ∀ᵐ t ∂iv a b, sch α u u' t = (eig α β (b - a) n : ℂ) • u t) :
    ∀ t ∈ Icc a b, u t = (mode β (b - a) n (t - a) : ℂ) • u a

theorem protected_iff (hL : 0 < L) (α β : ℝ) {g : L2 0 L ℂ}
    (hg : g =ᵐ[iv 0 L] fun t => (Real.exp (α * t) : ℂ)) :
    (g ∈ (HB α (robinB ℂ β) 0 L).domain ↔ β = α) ∧ (β = α → eig α β L 0 = 0)

theorem robin_values (L : ℝ) : eig (1 / 4) (1 / 4) L 0 = 0 ∧ eig (1 / 4) 0 L 0 = 1 / 16
```

## Lemma 3.4, the `γ`-field and the Weyl function

With `ρ(z) = √(α² - z)`: `γ(z) h = h_0 sinh ρ(L - t)/sinh ρL + h_L sinh ρt/sinh ρL` and `M(z) = ρ/sinh ρL · ((-cosh ρL, 1), (1, -cosh ρL))`. In Lean `sh ρ t` is `sinh(ρt)/ρ`, and `t` for `ρ = 0`, and `ch ρ t` is `cosh(ρt)`. The last theorem gives the values at `z = α²`, where the quotients are `0/0` and the paper takes their limits.

```lean
-- Ode.lean
noncomputable def ch (ρ : ℂ) (t : ℝ) : ℂ := Complex.cosh (ρ * t)

noncomputable def sh (ρ : ℂ) (t : ℝ) : ℂ := if ρ = 0 then (t : ℂ) else Complex.sinh (ρ * t) / ρ
```

```lean
-- Krein.lean
noncomputable def rho (α : ℝ) (z : ℂ) : ℂ := ((α : ℂ) ^ 2 - z) ^ (2⁻¹ : ℂ)

noncomputable def gammaFun (ρ : ℂ) (a b : ℝ) (h : Bd E) (t : ℝ) : E :=
  (sh ρ (b - t) / sh ρ (b - a)) • h 0 + (sh ρ (t - a) / sh ρ (b - a)) • h 1

lemma gammaFun_eq (hρ : ρ ≠ 0) (L : ℝ) (h : Bd E) (t : ℝ) : gammaFun ρ 0 L h t =
    (Complex.sinh (ρ * (L - t)) / Complex.sinh (ρ * L)) • h 0 +
      (Complex.sinh (ρ * t) / Complex.sinh (ρ * L)) • h 1

lemma bv_gamma (hs : sh ρ (b - a) ≠ 0) (h : Bd E) :
    bv0 a b (hom ρ a (h 0) (slope ρ (b - a) h)) = h ∧
      bv1 a b (hom' ρ a (h 0) (slope ρ (b - a) h)) = weylM E ρ (b - a) h

noncomputable def weylM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ρ : ℂ) (L : ℝ) :
    Bd E →ₗ[ℂ] Bd E where
  toFun h := (sh ρ L)⁻¹ • pair (-ch ρ L • h 0 + h 1) (h 0 - ch ρ L • h 1)
  map_add' p q := by
    refine pair_ext ?_ ?_ <;>
      simp only [pair_zero, pair_one, PiLp.add_apply, PiLp.smul_apply] <;> module
  map_smul' c p := by
    refine pair_ext ?_ ?_ <;>
      simp only [pair_zero, pair_one, PiLp.smul_apply, RingHom.id_apply] <;> module

noncomputable def weylMat (ρ : ℂ) (L : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ρ / Complex.sinh (ρ * L)) • !![-Complex.cosh (ρ * L), 1; 1, -Complex.cosh (ρ * L)]

lemma weylM_eq (hρ : ρ ≠ 0) (L : ℝ) : weylM ℂ ρ L = Matrix.toEuclideanLin (weylMat ρ L)

noncomputable def gammaL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (ρ : ℂ) (a b : ℝ) : Bd E →L[ℂ] L2 a b E :=
  have hm : ∀ h : Bd E, MemLp (gammaFun ρ a b h) 2 (iv a b) := fun h =>
    memLp_of_continuousOn (by unfold gammaFun; fun_prop)
  LinearMap.toContinuousLinearMap
    { toFun := fun h => (hm h).toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun t => ?_)
        simp only [gammaFun, Pi.add_apply, PiLp.add_apply]; module
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun t => ?_)
        simp only [gammaFun, Pi.smul_apply, PiLp.smul_apply]; module }

-- assumes [FiniteDimensional ℂ E]
lemma gammaL_ae (ρ : ℂ) (a b : ℝ) (h : Bd E) : gammaL E ρ a b h =ᵐ[iv a b] gammaFun ρ a b h

-- assumes [FiniteDimensional ℂ E]
theorem spec_dirichlet [Nontrivial E] (hL : 0 < L) (α : ℝ) : Spec (HD E α 0 L) =
    {z | ∃ n : ℕ, 1 ≤ n ∧ z = (α : ℂ) ^ 2 + n ^ 2 * Real.pi ^ 2 / (L : ℂ) ^ 2}

-- assumes [FiniteDimensional ℂ E]
theorem weyl_at_sq [Nontrivial E] (hL : 0 < L) (α : ℝ) (h : Bd E) :
    (α : ℂ) ^ 2 ∉ Spec (HD E α 0 L) ∧
    (∀ t, gammaFun (rho α ((α : ℂ) ^ 2)) 0 L h t =
      (((L - t) / L : ℝ) : ℂ) • h 0 + ((t / L : ℝ) : ℂ) • h 1) ∧
    weylM E (rho α ((α : ℂ) ^ 2)) L h = (L : ℂ)⁻¹ • pair (h 1 - h 0) (h 0 - h 1)
```

## Lemma 3.4, Krein's formula

`(H_B - z)⁻¹ = (H_D - z)⁻¹ + γ(z) (B - M(z))⁻¹ γ(z̄)*`.

```lean
-- Krein.lean
-- assumes [FiniteDimensional ℂ E]
lemma adjoint_gamma (hab : a ≤ b) (hs : sh ρ (b - a) ≠ 0) (hρ : ρ ^ 2 = (α : ℂ) ^ 2 - conj z)
    {v v' : ℝ → E} (hv : Dom (dirichlet E) a b v v') {f : L2 a b E}
    (hf : ∀ᵐ t ∂iv a b, sch α v v' t - z • v t = f t) :
    ((gammaL E ρ a b)†) f = bv1 a b v'

-- assumes [FiniteDimensional ℂ E]
theorem krein [Nontrivial E] (hab : a < b) {RD RB : L2 a b E →L[ℂ] L2 a b E}
    (hD : IsResolvent (HD E α a b) z RD) (hB : IsResolvent (HB α B a b) z RB) :
    IsUnit (B - weylM E (rho α z) (b - a)) ∧
    RB = RD + gammaL E (rho α z) a b ∘L
      (LinearMap.toContinuousLinearMap (Ring.inverse (B - weylM E (rho α z) (b - a)))) ∘L
        (gammaL E (rho α (conj z)) a b)†
```

## Lemma 3.4, eigenvalues and the determinant

A point `z` outside the Dirichlet spectrum is an eigenvalue of `H_B` if and only if `det(B - M(z)) = 0`. For `B = B_β` the determinant is `ρ(z)² - β² = λ_0 - z`. The numbers `λ_n`, `n ≥ 1`, are the Dirichlet spectrum, and `M` has its poles there: all entries of the matrix tend to infinity at `λ_n`.

```lean
-- Krein.lean
-- assumes [FiniteDimensional ℂ E]
theorem eigenvalue_iff_det [Nontrivial E] (hab : a < b) (B : Bd E →ₗ[ℂ] Bd E)
    (hz : z ∉ Spec (HD E α a b)) :
    IsEigenvalue (HB α B a b) z ↔ LinearMap.det (B - weylM E (rho α z) (b - a)) = 0

theorem det_robin (hL : 0 < L) (β : ℝ) (hz : z ≠ (α : ℂ) ^ 2) (hD : z ∉ Spec (HD ℂ α 0 L)) :
    (Matrix.diagonal ![(β : ℂ), -β] - weylMat (rho α z) L).det = rho α z ^ 2 - (β : ℂ) ^ 2 ∧
      rho α z ^ 2 - (β : ℂ) ^ 2 = eig α β L 0 - z

theorem det_robin' (hL : 0 < L) (β : ℝ) (hD : z ∉ Spec (HD ℂ α 0 L)) :
    LinearMap.det (robinB ℂ β - weylM ℂ (rho α z) L) = eig α β L 0 - z

theorem weyl_pole (hL : 0 < L) (α : ℝ) (n : ℕ) (i j : Fin 2) :
    Tendsto (fun z => weylMat (rho α z) L i j) (𝓝[≠] (eig α 0 L (n + 1) : ℂ))
      (Bornology.cobounded ℂ)
```

## Theorem 3.5, self-adjointness and compact resolvent

`H^id = H_α ⊗ I_E` with the domain `{u'(0) = α u(0), u'(L) = α u(L)}` is self-adjoint with compact resolvent, and `H^id = ∑ λ_n P_n`, where `P_n` is the projection onto `φ_n ⊗ E`.

```lean
-- Calculus.lean
noncomputable def phi (β a b : ℝ) (n : ℕ) (t : ℝ) : ℝ := nmode β (b - a) n (t - a)

noncomputable def coeff (β a b : ℝ) (n : ℕ) (g : ℝ → E) : E :=
  ∫ t, (phi β a b n t : ℂ) • g t ∂iv a b

noncomputable def modeL (β : ℝ) (hab : a < b) (n : ℕ) : E →ₗᵢ[ℂ] L2 a b E where
  toFun x := (memLp_phi_smul β n x).toLp _
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => smul_add _ _ _)
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => smul_comm _ _ _)
  norm_map' x := by
    have h := inner_phi_smul hab β n n x x
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖(memLp_phi_smul (a := a) (b := b) β n x).toLp _‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

noncomputable abbrev Hid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α L : ℝ) : L2 0 L E →ₗ.[ℂ] L2 0 L E := HB α (robinB E α) 0 L

noncomputable def specProj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α : ℝ) (hL : 0 < L) (n : ℕ) : L2 0 L E →L[ℂ] L2 0 L E :=
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  proj (modeL E α hL) n

-- assumes [FiniteDimensional ℂ E]
theorem isCompact_resolvent (hab : a < b) {z : ℂ} {R : L2 a b E →L[ℂ] L2 a b E}
    (hR : IsResolvent (HB α (robinB E β) a b) z R) : IsCompactOperator R

-- assumes [FiniteDimensional ℂ E]
theorem Hid_spec [Nontrivial E] (hL : 0 < L) (α : ℝ) :
    IsSelfAdjoint (Hid E α L) ∧ Spec (Hid E α L) = Set.range (fun n => (eig α α L n : ℂ)) ∧
    ∀ z, z ∉ Spec (Hid E α L) → ∃ R, IsResolvent (Hid E α L) z R ∧ IsCompactOperator R

-- assumes [FiniteDimensional ℂ E]
theorem hasSum_modes (β : ℝ) (hab : a < b) (g : L2 a b E) :
    HasSum (fun n => modeL E β hab n (coeff β a b n g)) g

-- assumes [FiniteDimensional ℂ E]
theorem spectral_robin (hab : a < b) (α β : ℝ) (g : L2 a b E) :
    (g ∈ (HB α (robinB E β) a b).domain ↔
      Summable fun n => ‖(eig α β (b - a) n : ℂ) • coeff β a b n g‖ ^ 2) ∧
    ∀ h : g ∈ (HB α (robinB E β) a b).domain,
      HasSum (fun n => (eig α β (b - a) n : ℂ) • modeL E β hab n (coeff β a b n g))
        (HB α (robinB E β) a b ⟨g, h⟩)

-- assumes [FiniteDimensional ℂ E]
lemma specProj_ae (hL : 0 < L) (α : ℝ) (n : ℕ) (g : L2 0 L E) :
    specProj E α hL n g =ᵐ[iv 0 L] fun t => (phi α 0 L n t : ℂ) • coeff α 0 L n g

-- assumes [FiniteDimensional ℂ E]
theorem specProj_spec (hL : 0 < L) (α : ℝ) (n : ℕ) :
    IsSelfAdjoint (specProj E α hL n) ∧ IsIdempotentElem (specProj E α hL n) ∧
    (∀ g, g ∈ LinearMap.range (specProj E α hL n).toLinearMap ↔
      ∃ x : E, g =ᵐ[iv 0 L] fun t => (phi α 0 L n t : ℂ) • x) ∧
    ∀ g, g ∈ LinearMap.range (specProj E α hL n).toLinearMap ↔
      ∃ h : g ∈ (Hid E α L).domain, Hid E α L ⟨g, h⟩ = (eig α α L n : ℂ) • g
```

## Theorem 3.5, the functional calculus

`F(H^id) g = ∑ F(λ_n) φ_n c_n(g)`, `c_n(g) = ∫ φ_n g dt`. In Lean `F(H)` is defined by this formula, and it is proved that it is the functional calculus of the operator `H`.

```lean
-- Calculus.lean
noncomputable def fc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α β : ℝ) (hab : a < b) (F : ℝ → ℂ) : L2 a b E →L[ℂ] L2 a b E :=
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  (isSum_modeL β hab).diag fun n => F (eig α β (b - a) n)

def BddSpec (α β a b : ℝ) (F : ℝ → ℂ) : Prop := ∃ C, ∀ n, ‖F (eig α β (b - a) n)‖ ≤ C

-- assumes [FiniteDimensional ℂ E]
theorem hasSum_fc (hab : a < b) (hF : BddSpec α β a b F) (g : L2 a b E) :
    HasSum (fun n => F (eig α β (b - a) n) • modeL E β hab n (coeff β a b n g))
      (fc E α β hab F g)

-- assumes [FiniteDimensional ℂ E]
theorem fc_eigenvector (hab : a < b) (hF : BddSpec α β a b F) {l : ℝ}
    (u : (HB α (robinB E β) a b).domain)
    (hu : HB α (robinB E β) a b u = (l : ℂ) • (u : L2 a b E)) :
    fc E α β hab F u = F l • (u : L2 a b E)

-- assumes [FiniteDimensional ℂ E]
theorem fc_unique (hab : a < b) (hF : BddSpec α β a b F) {A : L2 a b E →L[ℂ] L2 a b E}
    (hA : ∀ (l : ℝ) (u : (HB α (robinB E β) a b).domain),
      HB α (robinB E β) a b u = (l : ℂ) • (u : L2 a b E) → A u = F l • (u : L2 a b E)) :
    A = fc E α β hab F

-- assumes [FiniteDimensional ℂ E]
theorem fc_hom (hab : a < b) (hF : BddSpec α β a b F) (hG : BddSpec α β a b G) (c : ℂ) :
    fc E α β hab (fun x => F x + c * G x) = fc E α β hab F + c • fc E α β hab G ∧
    fc E α β hab (fun x => F x * G x) = fc E α β hab F ∘L fc E α β hab G ∧
    fc E α β hab (fun x => conj (F x)) = (fc E α β hab F)† ∧
    fc E α β hab (fun _ => 1) = 1 ∧
    ∀ C, (∀ n, ‖F (eig α β (b - a) n)‖ ≤ C) → ‖fc E α β hab F‖ ≤ C

-- assumes [FiniteDimensional ℂ E]
theorem fc_resolvent (hab : a < b) {z : ℂ} {R : L2 a b E →L[ℂ] L2 a b E}
    (hR : IsResolvent (HB α (robinB E β) a b) z R) (hz : ∀ n, z ≠ eig α β (b - a) n) :
    R = fc E α β hab fun x => ((x : ℂ) - z)⁻¹
```

## Theorem 3.5, the shadow

`Sh_r = ∑_{n < r} P_n = 1_{[0, Λ_r)}(H^id)` for every `Λ_r ∈ (λ_{r-1}, λ_r]`, with the vector `sh_r^L(g) = ∑_{n < r} φ_n(L) c_n(g)` at the recent end.

```lean
-- Calculus.lean
noncomputable def Sh (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α : ℝ) (hL : 0 < L) (r : ℕ) : L2 0 L E →L[ℂ] L2 0 L E :=
  ∑ n ∈ Finset.range r, specProj E α hL n

noncomputable def cusp (α L : ℝ) (r : ℕ) (g : ℝ → E) : E :=
  ∑ n ∈ Finset.range r, (phi α 0 L n L : ℂ) • coeff α 0 L n g

-- assumes [FiniteDimensional ℂ E]
theorem shadow_eq (hL : 0 < L) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) {Λ : ℝ} (h1 : eig α α L (r - 1) < Λ)
    (h2 : Λ ≤ eig α α L r) : Sh E α hL r = fc E α α hL ((Ico 0 Λ).indicator fun _ => 1)

-- assumes [FiniteDimensional ℂ E]
theorem shadow_cusp (hL : 0 < L) (α : ℝ) (r : ℕ) (g : L2 0 L E) :
    Sh E α hL r g =ᵐ[iv 0 L]
      (fun t => ∑ n ∈ Finset.range r, (phi α 0 L n t : ℂ) • coeff α 0 L n g) ∧
    ∀ f : ℝ → E, ContinuousOn f (Icc 0 L) → Sh E α hL r g =ᵐ[iv 0 L] f → f L = cusp α L r g
```

## Remark 3.1, the Petersson gauge

`c_n(U_k g) = ⟨g, ψ_n⟩` in `L²((1, e^L), y^{k-2} dy)`, with `ψ_n(y) = y^{-α} φ_n(log y)`.

```lean
-- Liouville.lean
noncomputable def psi (k L : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ (-shift k) * phi (shift k) 0 L n (Real.log y)

theorem coeff_liouU (k : ℝ) (hL : 0 < L) (n : ℕ) (g : Lp E 2 (pet k L)) :
    coeff (shift k) 0 L n (liouU E k hL g) = ∫ y, (psi k L n y : ℂ) • g y ∂pet k L
```

## Remark 3.2, what is attenuated

Under `e^{-sH}`, `s ≥ 0`, the component in `P_n` is multiplied by `e^{-sλ_n}`. The component `n = 0` is not changed, and the others decay at least as fast as `e^{-s(α² + π²/L²)}`. The range of `P_0` is `e^{αt} ⊗ E`, of dimension `dim E`. `Sh_r` leaves the modes `n < r` unchanged and removes the rest.

```lean
-- Calculus.lean
noncomputable def flow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α : ℝ) (hL : 0 < L) (s : ℝ) : L2 0 L E →L[ℂ] L2 0 L E :=
  fc E α α hL fun x => (Real.exp (-s * x) : ℂ)

-- assumes [FiniteDimensional ℂ E]
theorem flow_spec (hL : 0 < L) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) (g : L2 0 L E) :
    (∀ n, specProj E α hL n (flow E α hL s g) =
      (Real.exp (-s * eig α α L n) : ℂ) • specProj E α hL n g) ∧
    specProj E α hL 0 (flow E α hL s g) = specProj E α hL 0 g ∧
    ∀ n, 1 ≤ n → ‖specProj E α hL n (flow E α hL s g)‖ ≤
      Real.exp (-s * (α ^ 2 + Real.pi ^ 2 / L ^ 2)) * ‖specProj E α hL n g‖

-- assumes [FiniteDimensional ℂ E]
theorem range_specProj_zero (hL : 0 < L) (α : ℝ) :
    (∀ g, g ∈ LinearMap.range (specProj E α hL 0).toLinearMap ↔
      ∃ x : E, g =ᵐ[iv 0 L] fun t => (Real.exp (α * t) : ℂ) • x) ∧
    Module.finrank ℂ (LinearMap.range (specProj E α hL 0).toLinearMap) = Module.finrank ℂ E ∧
    ∀ (r n : ℕ) (g : L2 0 L E),
      specProj E α hL n (Sh E α hL r g) = if n < r then specProj E α hL n g else 0
```

## Proposition 4.1, the criterion

`H_B` commutes with `I ⊗ Q_g` for every `g` if and only if `[B, I ⊗ Q_g] = 0` for every `g`. In Lean `Q` is any family of operators of the fibre `E`; `liftQ Q` is the operator `I ⊗ Q` of `L²(a, b; E)`, and `tId Q` is `I ⊗ Q` on `ℂ² ⊗ E`.

```lean
-- Grading.lean
def tId (Q : E →L[ℂ] E) : Bd E →ₗ[ℂ] Bd E where
  toFun p := pair (Q (p 0)) (Q (p 1))
  map_add' _ _ := pair_ext (map_add Q _ _) (map_add Q _ _)
  map_smul' _ _ := pair_ext (map_smul Q _ _) (map_smul Q _ _)

noncomputable def liftQ (Q : E →L[ℂ] E) : L2 a b E →L[ℂ] L2 a b E := Q.compLpL 2 (iv a b)

lemma liftQ_ae (Q : E →L[ℂ] E) (f : L2 a b E) : liftQ Q f =ᵐ[iv a b] fun t => Q (f t)

def Commutes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →ₗ.[ℂ] H)
    (T : H →L[ℂ] H) : Prop :=
  ∀ u : A.domain, ∃ h : T u ∈ A.domain, A ⟨T u, h⟩ = T (A u)

theorem commutes_iff_resolvent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} {R : H →L[ℂ] H} (hR : IsResolvent A z R) (T : H →L[ℂ] H) :
    Commutes A T ↔ R ∘L T = T ∘L R

-- assumes [FiniteDimensional ℂ E]
theorem commutes_iff (hab : a < b) (α : ℝ) (B : Bd E →ₗ[ℂ] Bd E) (Q : E →L[ℂ] E) :
    Commutes (HB α B a b) (liftQ Q) ↔ B ∘ₗ tId Q = tId Q ∘ₗ B

-- assumes [FiniteDimensional ℂ E]
theorem grading_iff {ι : Type*} (hab : a < b) (α : ℝ) (B : Bd E →ₗ[ℂ] Bd E) (Q : ι → E →L[ℂ] E) :
    (∀ g, Commutes (HB α B a b) (liftQ (Q g))) ↔ ∀ g, B ∘ₗ tId (Q g) = tId (Q g) ∘ₗ B
```

## Proposition 4.1, the leakage commutator

`γ(z)` and `M(z)` are scalar in the fibre, so the commutator of the resolvent with `I ⊗ Q_g` is `γ(z) [(B - M(z))⁻¹, I ⊗ Q_g] γ(z̄)*`. The operator `(B - M(z))⁻¹` commutes with `I ⊗ Q_g` exactly when `B` does. The commutator of the resolvent is `-γ(z) (B - M(z))⁻¹ [B, I ⊗ Q_g] (B - M(z))⁻¹ γ(z̄)*`, and it is zero only if `[B, I ⊗ Q_g] = 0`.

```lean
-- Grading.lean
lemma weylM_comm (ρ : ℂ) (L : ℝ) (Q : E →L[ℂ] E) :
    weylM E ρ L ∘ₗ tId Q = tId Q ∘ₗ weylM E ρ L

-- assumes [FiniteDimensional ℂ E]
lemma gammaL_comm (ρ : ℂ) (a b : ℝ) (Q : E →L[ℂ] E) (p : Bd E) :
    liftQ Q (gammaL E ρ a b p) = gammaL E ρ a b (tId Q p)

-- assumes [FiniteDimensional ℂ E]
lemma adjoint_gammaL_comm (ρ : ℂ) (a b : ℝ) (Q : E →L[ℂ] E) (f : L2 a b E) :
    have : CompleteSpace E := FiniteDimensional.complete ℂ E
    ((gammaL E ρ a b)†) (liftQ Q f) = tId Q (((gammaL E ρ a b)†) f)

-- assumes [FiniteDimensional ℂ E]
theorem leakage [Nontrivial E] (hab : a < b) {RD RB : L2 a b E →L[ℂ] L2 a b E}
    (hD : IsResolvent (HD E α a b) z RD) (hB : IsResolvent (HB α B a b) z RB) (Q : E →L[ℂ] E) :
    have : CompleteSpace E := FiniteDimensional.complete ℂ E
    RB ∘L liftQ Q - liftQ Q ∘L RB = gammaL E (rho α z) a b ∘L
      (LinearMap.toContinuousLinearMap
        (Ring.inverse (B - weylM E (rho α z) (b - a)) ∘ₗ tId Q -
          tId Q ∘ₗ Ring.inverse (B - weylM E (rho α z) (b - a)))) ∘L
        (gammaL E (rho α (conj z)) a b)†

theorem inverse_commutator (ρ : ℂ) (L : ℝ) (hU : IsUnit (B - weylM E ρ L)) (Q : E →L[ℂ] E) :
    Ring.inverse (B - weylM E ρ L) ∘ₗ tId Q - tId Q ∘ₗ Ring.inverse (B - weylM E ρ L) =
      -(Ring.inverse (B - weylM E ρ L) ∘ₗ (B ∘ₗ tId Q - tId Q ∘ₗ B) ∘ₗ
        Ring.inverse (B - weylM E ρ L))

-- assumes [FiniteDimensional ℂ E]
theorem leakage_commutator [Nontrivial E] (hab : a < b) {RD RB : L2 a b E →L[ℂ] L2 a b E}
    (hD : IsResolvent (HD E α a b) z RD) (hB : IsResolvent (HB α B a b) z RB) (Q : E →L[ℂ] E) :
    have : CompleteSpace E := FiniteDimensional.complete ℂ E
    RB ∘L liftQ Q - liftQ Q ∘L RB = -(gammaL E (rho α z) a b ∘L
      (LinearMap.toContinuousLinearMap (Ring.inverse (B - weylM E (rho α z) (b - a)) ∘ₗ
        (B ∘ₗ tId Q - tId Q ∘ₗ B) ∘ₗ Ring.inverse (B - weylM E (rho α z) (b - a)))) ∘L
        (gammaL E (rho α (conj z)) a b)†) ∧
    (RB ∘L liftQ Q - liftQ Q ∘L RB = 0 ↔ B ∘ₗ tId Q - tId Q ∘ₗ B = 0)

theorem inverse_comm_iff (ρ : ℂ) (L : ℝ) (hU : IsUnit (B - weylM E ρ L)) (Q : E →L[ℂ] E) :
    Ring.inverse (B - weylM E ρ L) ∘ₗ tId Q = tId Q ∘ₗ Ring.inverse (B - weylM E ρ L) ↔
      B ∘ₗ tId Q = tId Q ∘ₗ B
```

## Proposition 4.1, the protecting boundary condition

`B_α ⊗ I` is scalar in the fibre, so `[H^id, 𝒬_g] = 0` and `[Sh_r, 𝒬_g] = 0`.

```lean
-- Grading.lean
lemma robinB_comm (β : ℝ) (Q : E →L[ℂ] E) : robinB E β ∘ₗ tId Q = tId Q ∘ₗ robinB E β

-- assumes [FiniteDimensional ℂ E]
theorem protected_commutes (hL : 0 < L) (α : ℝ) (Q : E →L[ℂ] E) :
    Commutes (Hid E α L) (liftQ Q) ∧
    (∀ F, BddSpec α α 0 L F → fc E α α hL F ∘L liftQ Q = liftQ Q ∘L fc E α α hL F) ∧
    (∀ n, specProj E α hL n ∘L liftQ Q = liftQ Q ∘L specProj E α hL n) ∧
    ∀ r, Sh E α hL r ∘L liftQ Q = liftQ Q ∘L Sh E α hL r

-- assumes [FiniteDimensional ℂ E]
theorem protected_invariant (hL : 0 < L) (α : ℝ) (S : Submodule ℂ E) {u : L2 0 L E}
    (hu : ∀ᵐ t ∂iv 0 L, u t ∈ S) :
    (∀ F, BddSpec α α 0 L F → ∀ᵐ t ∂iv 0 L, fc E α α hL F u t ∈ S) ∧
    (∀ n, ∀ᵐ t ∂iv 0 L, specProj E α hL n u t ∈ S) ∧
    ∀ r, ∀ᵐ t ∂iv 0 L, Sh E α hL r u t ∈ S
```

## Proposition 4.1, almost every other extension `H_B` leaks

The self-adjoint `B` that commute with all `I ⊗ Q_g` form a proper linear subspace of the self-adjoint matrices, hence a null set.

```lean
-- Grading.lean
abbrev SelfAdj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Type _ :=
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  selfAdjoint.submodule ℝ (Bd E →L[ℂ] Bd E)

-- assumes [FiniteDimensional ℂ E]
def compat {ι : Type*} (Q : ι → E →L[ℂ] E) : Submodule ℝ (SelfAdj E) where
  carrier := {B | ∀ g, B.1.toLinearMap ∘ₗ tId (Q g) = tId (Q g) ∘ₗ B.1.toLinearMap}
  add_mem' {A B} hA hB g := by
    have h1 := hA g
    have h2 := hB g
    refine LinearMap.ext fun p => ?_
    have h3 := LinearMap.congr_fun h1 p
    have h4 := LinearMap.congr_fun h2 p
    simp only [LinearMap.comp_apply] at h3 h4 ⊢
    change A.1 _ + B.1 _ = tId (Q g) (A.1 p + B.1 p)
    rw [map_add]
    exact congrArg₂ _ h3 h4
  zero_mem' g := LinearMap.ext fun p => (map_zero (tId (Q g))).symm
  smul_mem' c B hB g := by
    refine LinearMap.ext fun p => ?_
    have h3 := LinearMap.congr_fun (hB g) p
    simp only [LinearMap.comp_apply] at h3 ⊢
    change c • B.1 _ = tId (Q g) (c • B.1 p)
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    exact congrArg _ h3

-- assumes [FiniteDimensional ℂ E]
lemma exists_leaking {Q : E →L[ℂ] E} (hQ : ∀ c : ℂ, Q ≠ c • 1) :
    ∃ B : SelfAdj E, B.1.toLinearMap ∘ₗ tId Q ≠ tId Q ∘ₗ B.1.toLinearMap

-- assumes [FiniteDimensional ℂ E]
theorem almost_all_leak {ι : Type*} (hab : a < b) (α : ℝ) {Q : ι → E →L[ℂ] E}
    (hQ : ∃ g, ∀ c : ℂ, Q g ≠ c • 1) [MeasurableSpace (SelfAdj E)] [BorelSpace (SelfAdj E)]
    (μ : Measure (SelfAdj E)) [μ.IsAddHaarMeasure] :
    compat Q ≠ ⊤ ∧ μ (compat Q) = 0 ∧
      ∀ᵐ B ∂μ, ∃ g, ¬ Commutes (HB α B.1.toLinearMap a b) (liftQ (Q g))
```

## Proposition 4.1, the grading of the Albert algebra

`J = ⨁ J_g` over `g ∈ (ℤ/2)³`, with projectors `Q_g`, and `27 = 6 + 7 · 3`. The Albert algebra `Albert` and the octonions `Oct` are those of the library `WeightFourDatum`. The real algebra is graded, and the fibre is its complexification `Cx Albert`. `Cx.map S` and `Cx.lift S` are the complex linear extension of a real linear map `S`.

```lean
-- AlbertGrading.lean
abbrev Bit3 : Type := Fin 2 × Fin 2 × Fin 2

def oc (x : Oct) : Bit3 → ℝ :=
  tab ![![![x.1.re, x.2.re], ![x.1.imJ, x.2.imJ]], ![![x.1.imI, x.2.imI], ![x.1.imK, x.2.imK]]]

def OctDeg (g : Bit3) (x : Oct) : Prop := ∀ h, h ≠ g → oc x h = 0

def J (g : Bit3) : Submodule ℝ Albert where
  carrier := {x | (g ≠ 0 → ∀ i, x.d i = 0) ∧ ∀ i, OctDeg g (x.o i)}
  add_mem' {x y} hx hy := ⟨fun h i => by rw [Albert.add_d, hx.1 h, hy.1 h, add_zero], fun i => by
    rw [Albert.add_o]; exact (hx.2 i).add (hy.2 i)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => octDeg_zero g⟩
  smul_mem' r x hx := ⟨fun h i => by rw [Albert.smul_d, hx.1 h, mul_zero], fun i => by
    rw [Albert.smul_o]; exact (hx.2 i).smul r⟩

def grQ (g : Bit3) : Albert →ₗ[ℝ] Albert where
  toFun x := Albert.mk (fun i => if g = 0 then x.d i else 0)
    fun i => ofBits fun h => if h = g then oc (x.o i) h else 0
  map_add' x y := by
    refine Albert.ext (fun i => ?_) fun i => oc_ext fun h => ?_
    · simp only [Albert.mk_d, Albert.add_d]; split_ifs <;> simp
    · simp only [Albert.mk_o, Albert.add_o, oc_add, oc_ofBits]; split_ifs <;> simp
  map_smul' r x := by
    refine Albert.ext (fun i => ?_) fun i => oc_ext fun h => ?_
    · simp only [Albert.mk_d, Albert.smul_d, RingHom.id_apply]; split_ifs <;> simp
    · simp only [Albert.mk_o, Albert.smul_o, oc_smul, oc_ofBits, RingHom.id_apply]
      split_ifs <;> simp

theorem grading :
    (∀ g h, grQ g ∘ₗ grQ h = if g = h then grQ g else 0) ∧ ∑ g, grQ g = LinearMap.id ∧
      (∀ g, LinearMap.range (grQ g) = J g) ∧ DirectSum.IsInternal J

theorem grQ_symm (g : Bit3) : (grQ g).IsSymmetric

theorem finrank_J (g : Bit3) : finrank ℝ (J g) = if g = 0 then 6 else 3
```

```lean
-- Complexify.lean
def Cx (V : Type*) : Type _ := V × V

def map (S : V →ₗ[ℝ] W) : Cx V →ₗ[ℂ] Cx W where
  toFun p := mk (S p.re) (S p.im)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

-- assumes [FiniteDimensional ℝ V]
def lift (S : V →ₗ[ℝ] V) : Cx V →L[ℂ] Cx V := LinearMap.toContinuousLinearMap (map S)
```

```lean
-- Selection.lean
noncomputable def cQ (g : Bit3) : Cx Albert →L[ℂ] Cx Albert := Cx.lift (grQ g)

noncomputable def cJ (g : Bit3) : Submodule ℂ (Cx Albert) := LinearMap.range (Cx.map (grQ g))

lemma mem_cJ {g : Bit3} {p : Cx Albert} : p ∈ cJ g ↔ p.re ∈ J g ∧ p.im ∈ J g

theorem albert_grading_iff (hab : a < b) (α : ℝ) (B : Bd (Cx Albert) →ₗ[ℂ] Bd (Cx Albert)) :
    (∀ g, Commutes (HB α B a b) (liftQ (cQ g))) ↔ ∀ g, B ∘ₗ tId (cQ g) = tId (cQ g) ∘ₗ B

theorem albert_protected (hL : 0 < L) (α : ℝ) (g : Bit3) :
    Commutes (Hid (Cx Albert) α L) (liftQ (cQ g)) ∧
    ∀ r, Sh (Cx Albert) α hL r ∘L liftQ (cQ g) = liftQ (cQ g) ∘L Sh (Cx Albert) α hL r

theorem albert_almost_all_leak (hab : a < b) (α : ℝ) [MeasurableSpace (SelfAdj (Cx Albert))]
    [BorelSpace (SelfAdj (Cx Albert))] (μ : Measure (SelfAdj (Cx Albert))) [μ.IsAddHaarMeasure] :
    ∀ᵐ B ∂μ, ∃ g, ¬ Commutes (HB α B.1.toLinearMap a b) (liftQ (cQ g))
```

## Corollary 4.2, the selection rule

`J_g ∘ J_h ⊆ J_{g+h}`, and the polarization `d` of the cubic norm satisfies `d(J_g, J_h, J_l) = 0` unless `g + h + l = 0`. The rule survives the transport, since `Sh_r` commutes with each `𝒬_g`. `cmul` and `ccub` are the extensions of the product and of `d` to the complexification; they agree with the real ones on real elements and are linear over `ℂ` in each argument.

```lean
-- AlbertGrading.lean
theorem J_mul {g h : Bit3} {x y : Albert} (hx : x ∈ J g) (hy : y ∈ J h) : x * y ∈ J (g + h)

def cub (x y z : Albert) : ℝ := 6⁻¹ * (norm3 (x + y + z) - norm3 (x + y) - norm3 (y + z) -
  norm3 (x + z) + norm3 x + norm3 y + norm3 z)

theorem cub_eq (x y z : Albert) : cub x y z = 6⁻¹ * (2 * inner ℝ (x * y) z - tr x * inner ℝ y z -
    tr y * inner ℝ x z - tr z * inner ℝ x y + tr x * tr y * tr z)

theorem cub_self (x : Albert) : cub x x x = norm3 x

theorem cub_linear (r : ℝ) (x x' y z : Albert) :
    cub (r • x + x') y z = r * cub x y z + cub x' y z ∧ cub x y z = cub y x z ∧
      cub x y z = cub x z y

theorem selection_rule {g h l : Bit3} (hs : g + h + l ≠ 0) {x y z : Albert} (hx : x ∈ J g)
    (hy : y ∈ J h) (hz : z ∈ J l) : cub x y z = 0
```

```lean
-- Selection.lean
noncomputable def cmul (p q : Cx Albert) : Cx Albert :=
  Cx.mk (p.re * q.re - p.im * q.im) (p.re * q.im + p.im * q.re)

noncomputable def ccub (p q s : Cx Albert) : ℂ :=
  ⟨cub p.re q.re s.re - cub p.re q.im s.im - cub p.im q.re s.im - cub p.im q.im s.re,
    cub p.im q.re s.re + cub p.re q.im s.re + cub p.re q.re s.im - cub p.im q.im s.im⟩

theorem cmul_spec (c : ℂ) (p p' q : Cx Albert) (x y : Albert) :
    cmul (Cx.incl x) (Cx.incl y) = Cx.incl (x * y) ∧
    cmul (c • p + p') q = c • cmul p q + cmul p' q ∧ cmul p q = cmul q p

theorem ccub_spec (c : ℂ) (p p' q s : Cx Albert) (x y z : Albert) :
    ccub (Cx.incl x) (Cx.incl y) (Cx.incl z) = cub x y z ∧
    ccub (c • p + p') q s = c * ccub p q s + ccub p' q s ∧
    ccub p q s = ccub q p s ∧ ccub p q s = ccub p s q

theorem selection_transport (hL : 0 < L) (α : ℝ) (r : ℕ) {g h l : Bit3}
    {u v w : L2 0 L (Cx Albert)} (hu : ∀ᵐ t ∂iv 0 L, u t ∈ cJ g) (hv : ∀ᵐ t ∂iv 0 L, v t ∈ cJ h)
    (hw : ∀ᵐ t ∂iv 0 L, w t ∈ cJ l) :
    (∀ᵐ t ∂iv 0 L, Sh (Cx Albert) α hL r u t ∈ cJ g) ∧
    (∀ᵐ t ∂iv 0 L,
      cmul (Sh (Cx Albert) α hL r u t) (Sh (Cx Albert) α hL r v t) ∈ cJ (g + h)) ∧
    (g + h + l ≠ 0 → ∀ᵐ t ∂iv 0 L, ccub (Sh (Cx Albert) α hL r u t)
      (Sh (Cx Albert) α hL r v t) (Sh (Cx Albert) α hL r w t) = 0)
```

## Remark 4.1, bridge to the carrier

The carrier `26`, the traceless part `V` of the Albert algebra, is `⨁ J_g°`, with `26 = 5 + 7 · 3`. The cubic form of Corollary 4.2 is invariant under `F₄`. Since `26` is irreducible under `F₄`, the grading is not a decomposition under `F₄`: no `J_g°` is mapped into itself by all of `F₄`. The remark also names a field of the companion paper; this is not formalized.

```lean
-- Bridge.lean
noncomputable def grV (g : Bit3) : V →ₗ[ℝ] V := (grQ g).restrict fun x hx => by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [tr_grQ, hx, ite_self]

noncomputable def Jo (g : Bit3) : Submodule ℝ V := (J g).comap V.subtype

theorem carrier_grading :
    (∀ g h, grV g ∘ₗ grV h = if g = h then grV g else 0) ∧ ∑ g, grV g = LinearMap.id ∧
      (∀ g, LinearMap.range (grV g) = Jo g) ∧ DirectSum.IsInternal Jo

theorem finrank_Jo (g : Bit3) : finrank ℝ (Jo g) = if g = 0 then 5 else 3

theorem cub_F4 (g : F4) (x y z : Albert) : cub (g.1 x) (g.1 y) (g.1 z) = cub x y z

theorem grading_not_invariant (h : Bit3) : ∃ (g : F4) (v : V), v ∈ Jo h ∧ F4.onV g v ∉ Jo h
```

## Corollary 4.3, the channels under the transport

For the fibre `𝔣₄ ⊗ V = 26 ⊕ 273 ⊕ 1053` with the projectors `Π_R`: a self-adjoint `B` preserves the channels if and only if `[B, I ⊗ Π_R] = 0` for each `R`. The transport preserves every channel, and `im 𝒪 = 273 ⊕ 1053` is invariant.

```lean
-- Channels.lean
noncomputable def chP : Fin 3 → T →ₗ[ℝ] T := ![Pi26, Pi273, Pi1053]

noncomputable def cP (R : Fin 3) : Cx T →L[ℂ] Cx T := Cx.lift (chP R)

noncomputable def cF4 (g : F4) : Cx T →L[ℂ] Cx T := Cx.lift (F4.onT g)

noncomputable def cIm : Submodule ℂ (Cx T) := LinearMap.range (Cx.map ObL)

lemma mem_cIm {p : Cx T} : p ∈ cIm ↔ p.re ∈ Ch273 ⊔ Ch1053 ∧ p.im ∈ Ch273 ⊔ Ch1053

theorem channels_iff (hab : a < b) (α : ℝ) (B : Bd (Cx T) →ₗ[ℂ] Bd (Cx T)) :
    (∀ R, Commutes (HB α B a b) (liftQ (cP R))) ↔ ∀ R, B ∘ₗ tId (cP R) = tId (cP R) ∘ₗ B

theorem channels_protected (hL : 0 < L) (α : ℝ) (R : Fin 3) :
    Commutes (Hid (Cx T) α L) (liftQ (cP R)) ∧
    ∀ r, Sh (Cx T) α hL r ∘L liftQ (cP R) = liftQ (cP R) ∘L Sh (Cx T) α hL r

theorem image_invariant (hL : 0 < L) (α : ℝ) {u : L2 0 L (Cx T)}
    (hu : ∀ᵐ t ∂iv 0 L, u t ∈ cIm) :
    (∀ F, BddSpec α α 0 L F → ∀ᵐ t ∂iv 0 L, fc (Cx T) α α hL F u t ∈ cIm) ∧
    ∀ r, ∀ᵐ t ∂iv 0 L, Sh (Cx T) α hL r u t ∈ cIm
```

## Corollary 4.3, the invariant boundary matrices

Every self-adjoint `B` that commutes with `F₄` has the form `∑_R B_R ⊗ Π_R` with self-adjoint `2 × 2` matrices `B_R`, and preserves all three channels.

```lean
-- Channels.lean
def matT (M : Matrix (Fin 2) (Fin 2) ℂ) (Q : E →L[ℂ] E) : Bd E →ₗ[ℂ] Bd E where
  toFun p := pair (M 0 0 • Q (p 0) + M 0 1 • Q (p 1)) (M 1 0 • Q (p 0) + M 1 1 • Q (p 1))
  map_add' p q := by
    refine pair_ext ?_ ?_ <;>
    · simp only [pair_zero, pair_one, PiLp.add_apply, map_add]; module
  map_smul' c p := by
    refine pair_ext ?_ ?_ <;>
    · simp only [pair_zero, pair_one, PiLp.smul_apply, map_smul, RingHom.id_apply]; module

theorem commutant_complex (Φ : Cx T →ₗ[ℂ] Cx T) : (∀ g p, Φ (cF4 g p) = cF4 g (Φ p)) ↔
    ∃ c : Fin 3 → ℂ, ∀ p, Φ p = ∑ R, c R • cP R p

theorem invariant_boundary {B : Bd (Cx T) →ₗ[ℂ] Bd (Cx T)} (hB : B.IsSymmetric) :
    (∀ g, B ∘ₗ tId (cF4 g) = tId (cF4 g) ∘ₗ B) ↔
      ∃ M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, (∀ R, (M R).IsHermitian) ∧
        B = ∑ R, matT (M R) (cP R)

theorem invariant_preserves (hab : a < b) (α : ℝ) {B : Bd (Cx T) →ₗ[ℂ] Bd (Cx T)}
    (hB : B.IsSymmetric) (h : ∀ g, B ∘ₗ tId (cF4 g) = tId (cF4 g) ∘ₗ B) :
    (∀ R, B ∘ₗ tId (cP R) = tId (cP R) ∘ₗ B) ∧ ∀ R, Commutes (HB α B a b) (liftQ (cP R))
```

## Section 5, the density of the tower

In the variable `ξ` with `λ = α² + ξ²` the eigenvalues `λ_n`, `n ≥ 1`, are the numbers `ξ_n = nπ/L`, of constant density `L/π`. In Lean: the number of the `n ≥ 1` with `ξ_n ≤ x` is the integral part of `(L/π) x`.

```lean
-- Discrete.lean
theorem tower_density {L : ℝ} (hL : 0 < L) (α β : ℝ) :
    (∀ n, 1 ≤ n → eig α β L n = α ^ 2 + (n * Real.pi / L) ^ 2) ∧
    ∀ x, 0 ≤ x → {n : ℕ | 1 ≤ n ∧ n * Real.pi / L ≤ x}.ncard = ⌊L / Real.pi * x⌋₊
```

## Section 5, the lowest-weight vector

`w_k(t) = e^{kt/2} e^{-e^t}`, `k > 0`, is `y^{k/2} e^{-y}` in the variable `y = e^t`, and `‖w_k‖² = ∫ y^k e^{-2y} dy/y = 2^{-k} Γ(k)`. The Fourier transform of `w_k` is `Γ(k/2 + iξ)`.

```lean
-- Cosine.lean
abbrev LR : Type := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def cut (a b : ℝ) : LR →L[ℂ] L2 a b ℂ := LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioc a b)

lemma cut_ae (a b : ℝ) (f : LR) : cut a b f =ᵐ[iv a b] f
```

```lean
-- LimitSymbol.lean
noncomputable def wk (k t : ℝ) : ℝ := Real.exp (k * t / 2) * Real.exp (-Real.exp t)

noncomputable def wvec (hk : 0 < k) : LR := (memLp_wk hk).toLp _

lemma wvec_ae (hk : 0 < k) : wvec hk =ᵐ[volume] fun t => (wk k t : ℂ)

lemma wk_log (k : ℝ) {y : ℝ} (hy : 0 < y) : wk k (Real.log y) = y ^ (k / 2) * Real.exp (-y)

lemma integral_wk_sq (k : ℝ) :
    ∫ t, wk k t ^ 2 = ∫ y in Ioi 0, y ^ k * Real.exp (-(2 * y)) / y

theorem norm_wvec_sq (hk : 0 < k) : ‖wvec hk‖ ^ 2 = 2 ^ (-k) * Real.Gamma k ∧
    ∫ t, wk k t ^ 2 = 2 ^ (-k) * Real.Gamma k

theorem fourier_wk (hk : 0 < k) (ξ : ℝ) :
    ∫ t, (wk k t : ℂ) * Complex.exp (ξ * t * Complex.I) =
      Complex.Gamma (k / 2 + ξ * Complex.I)
```

## Theorem 5.1, the limit symbol

For `k > 0` let `H_{(L₁,L₂)}` be `-∂² + α²` on `L²(-L₁, L₂)` with `u' = α u` at both ends. As `L₁, L₂ → ∞`, for every bounded continuous `F` on `[0, ∞)`, `⟨F(H_{(L₁,L₂)}) w_k, w_k⟩ → (1/2π) ∫ F(α² + ξ²) |Γ(k/2 + iξ)|² dξ`. The limit measure has the density `|Γ(k/2 + iξ)|²/Γ(k)` up to the constant `Γ(k)/2π` (`dens_eq`, where `symb k ξ` is this density).

```lean
-- Cosine.lean
theorem tendsto_cos (α s : ℝ) (hxy : ∀ i, x i < y i) (hx : Tendsto x l atBot)
    (hy : Tendsto y l atTop) (f : LR) :
    Tendsto (fun i => inner ℂ (cut (x i) (y i) f)
      ((isSum_modeL α (hxy i)).diag (fun n => (Real.cos (s * freq (y i - x i) n) : ℂ))
        (cut (x i) (y i) f))) l (𝓝 (inner ℂ f (avg s f)))
```

```lean
-- Levy.lean
theorem discrete_levy_density {q x : ℕ → ℕ → ℝ} (h0 : ∀ j n, 0 ≤ q j n) {M : ℕ → ℝ}
    (h1 : ∀ j, HasSum (q j) (M j)) {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) (hρm : Measurable ρ)
    (hρi : Integrable ρ) (hpos : 0 < ∫ t, ρ t)
    (h : ∀ s, Tendsto (fun j => ∑' n, q j n * Real.cos (s * x j n)) atTop
      (𝓝 (∫ t, ρ t * Real.cos (s * t))))
    {G : ℝ → ℂ} (hG : Continuous G) (hb : ∃ C, ∀ t, ‖G t‖ ≤ C) (he : ∀ t, G (-t) = G t) :
    Tendsto (fun j => ∑' n, (q j n : ℂ) * G (x j n)) atTop (𝓝 (∫ t, (ρ t : ℂ) * G t))
```

```lean
-- LimitSymbol.lean
noncomputable def dens (k ξ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2

lemma dens_eq (hk : 0 < k) (ξ : ℝ) :
    dens k ξ = (2 * Real.pi)⁻¹ * (Real.Gamma k * symb k ξ)

theorem integral_dens_cos (hk : 0 < k) (s : ℝ) :
    ∫ ξ, dens k ξ * Real.cos (s * ξ) = Real.Gamma k * ptFun k s

theorem integral_dens (hk : 0 < k) : ∫ ξ, dens k ξ = 2 ^ (-k) * Real.Gamma k

theorem limit_symbol_seq (hk : 0 < k) (α : ℝ) {F : ℝ → ℂ} (hF : ContinuousOn F (Ici 0)) {C : ℝ}
    (hC : ∀ x, 0 ≤ x → ‖F x‖ ≤ C) {x y : ℕ → ℝ} (hxy : ∀ j, x j < y j)
    (hx : Tendsto x atTop atBot) (hy : Tendsto y atTop atTop) :
    Tendsto (fun j => inner ℂ (cut (x j) (y j) (wvec hk))
      (fc ℂ α α (hxy j) F (cut (x j) (y j) (wvec hk)))) atTop
      (𝓝 (∫ ξ, (dens k ξ : ℂ) * F (α ^ 2 + ξ ^ 2)))

theorem limit_symbol (hk : 0 < k) (α : ℝ) {F : ℝ → ℂ} (hF : ContinuousOn F (Ici 0))
    (hC : ∃ C, ∀ x, 0 ≤ x → ‖F x‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, 0 < R ∧ ∀ (L₁ L₂ : ℝ) (h : -L₁ < L₂), R ≤ L₁ → R ≤ L₂ →
      ‖inner ℂ (cut (-L₁) L₂ (wvec hk)) (fc ℂ α α h F (cut (-L₁) L₂ (wvec hk))) -
        (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, F (α ^ 2 + ξ ^ 2) *
          (‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ : ℂ) ^ 2‖ < ε
```

## Section 5, both ends have to recede

If the left end stays fixed, the limit is different. In Lean this is proved for `F = 1`: with the left end at `-L₁` the limit is `∫ w_k²` over `(-L₁, ∞)`, which is less than the value in Theorem 5.1. The paper also says that the limit is the spectral measure of a half-line problem; this is not formalized.

```lean
-- LimitSymbol.lean
theorem both_ends (hk : 0 < k) (α : ℝ) {L₁ L₂ : ℝ} (h : -L₁ < L₂) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ ξ : ℝ, (‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ : ℂ) ^ 2) -
      inner ℂ (cut (-L₁) L₂ (wvec hk)) (fc ℂ α α h (fun _ => 1) (cut (-L₁) L₂ (wvec hk))) =
        ((∫ t in Iic (-L₁), wk k t ^ 2) + ∫ t in Ioi L₂, wk k t ^ 2 : ℝ) ∧
    0 < ∫ t in Iic (-L₁), wk k t ^ 2 ∧ 0 < ∫ t in Ioi L₂, wk k t ^ 2

theorem left_end_fixed (hk : 0 < k) (α L₁ : ℝ) {y : ℕ → ℝ} (h : ∀ j, -L₁ < y j)
    (hy : Tendsto y atTop atTop) :
    Tendsto (fun j => inner ℂ (cut (-L₁) (y j) (wvec hk))
      (fc ℂ α α (h j) (fun _ => 1) (cut (-L₁) (y j) (wvec hk)))) atTop
      (𝓝 ((∫ t in Ioi (-L₁), wk k t ^ 2 : ℝ) : ℂ)) ∧
    ∫ t in Ioi (-L₁), wk k t ^ 2 <
      (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2
```

## Section 5, the share of the protected mode

The protected mode carries none of the limit: its share of `‖w_k‖²` tends to zero. The Lean statement is for every `f ∈ L²(ℝ)` and every `α`.

```lean
-- Cosine.lean
theorem protected_share (α : ℝ) (hxy : ∀ i, x i < y i) (hx : Tendsto x l atBot)
    (hy : Tendsto y l atTop) (f : LR) :
    Tendsto (fun i => ‖proj (modeL ℂ α (hxy i)) 0 (cut (x i) (y i) f)‖ ^ 2) l (𝓝 0)
```

## Remark 5.1, the decay of the density

`|Γ(k/2 + iξ)|²/Γ(k)` decays exponentially in `ξ`. The bound here is `2^{k/2 - |ξ|}` times the value at `ξ = 0`. The rest of the remark is a comparison with the literature.

```lean
-- LimitSymbol.lean
theorem density_decay (hk : 0 < k) (ξ : ℝ) :
    ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k ≤
      2 ^ (k / 2 - |ξ|) * (Real.Gamma (k / 2) ^ 2 / Real.Gamma k)
```

## Remark 5.2, a gamma quotient

`c(s, 3/2) = Γ(s + 1/4) Γ(s - 1/4) / Γ(2s)` satisfies `c(s + 1, 3/2)/c(s, 3/2) = (s² - 1/16)/(2s(2s + 1))`. At `s = 1/2 + iξ` the numerator is `Γ(3/4 + iξ) Γ(1/4 + iξ)`, and the squared modulus of the first factor is the density up to `Γ(3/2)`.

```lean
-- GammaQuotient.lean
noncomputable def cq (s : ℂ) : ℂ := Gamma (s + 1 / 4) * Gamma (s - 1 / 4) / Gamma (2 * s)

theorem cq_shift {s : ℂ} (h1 : s ≠ 1 / 4) (h2 : s ≠ -(1 / 4)) (h3 : s ≠ 0) (h4 : s ≠ -(1 / 2)) :
    2 * s * (2 * s + 1) * cq (s + 1) = (s ^ 2 - 1 / 16) * cq s

theorem gamma_shift {s : ℂ} (h1 : ∀ m : ℕ, s + 1 / 4 ≠ -m) (h2 : ∀ m : ℕ, s - 1 / 4 ≠ -m)
    (h3 : ∀ m : ℕ, 2 * s ≠ -m) :
    cq (s + 1) / cq s = (s ^ 2 - 1 / 16) / (2 * s * (2 * s + 1))

theorem cq_critical (ξ : ℝ) :
    cq (1 / 2 + ξ * Complex.I) = Gamma (3 / 4 + ξ * Complex.I) * Gamma (1 / 4 + ξ * Complex.I) /
      Gamma (1 + 2 * ξ * Complex.I) ∧
    ‖Gamma (3 / 4 + ξ * Complex.I)‖ ^ 2 = Real.Gamma (3 / 2) * symb (3 / 2) ξ
```

## Appendix B, the normalization

`φ_n = C_n u_n` with `C_0^{-2} = (e^{2αL} - 1)/(2α)` and `C_n^{-2} = (L/2)(1 + α²L²/(n²π²))`. The `φ_n` are orthonormal. For `α = 0` the value is `C_0^{-2} = L`.

```lean
-- Liouville.lean
theorem normalization (α : ℝ) (hL : 0 < L) :
    (∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ (∀ n t, phi α 0 L n t = C n * mode α L n t) ∧
      (α ≠ 0 → (C 0 ^ 2)⁻¹ = (Real.exp (2 * α * L) - 1) / (2 * α)) ∧
      (α = 0 → (C 0 ^ 2)⁻¹ = L) ∧
      ∀ n, n ≠ 0 → (C n ^ 2)⁻¹ = L / 2 * (1 + α ^ 2 * L ^ 2 / (n ^ 2 * Real.pi ^ 2))) ∧
    ∀ m n, ∫ t in 0..L, phi α 0 L m t * phi α 0 L n t = if m = n then 1 else 0
```
