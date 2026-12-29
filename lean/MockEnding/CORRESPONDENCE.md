# The Mock Ending Completed: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`mock-ending-completed`](https://github.com/johnzfitch/mock-ending-completed). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Part I (The shadow identity, the completion)

`ξ_k F̂ = -g` and `ξ_k g* = -g`, with `F̂ = F + g*` and `g*(τ) = (2i)^{k-1} ∫_{-τ̄}^{i∞} conj(g(-w̄)) (w+τ)^{-k} dw`. The integral converges if `g` is a cusp form, or if `k > 1` and `g` is holomorphic at the cusps, and the paper assumes one of the two.

```lean
-- Master.lean
theorem eichler_formula (k : ℝ) (F g : ℂ → ℂ) (τ : ℂ) :
    eichler k g τ = (2 * I) ^ ((k : ℂ) - 1) * ∫ s in Set.Ioi (0 : ℝ),
      conj (g (-conj (-conj τ + s * I))) * (-conj τ + s * I + τ) ^ (-(k : ℂ)) * I ∧
    completion k F g τ = F τ + eichler k g τ

theorem shadow_identity {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {F g : ℂ → ℂ} (h : IsMock k ν Γ F g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (completion k F g) τ = -g τ ∧ xi k (eichler k g) τ = -g τ
```

## Part I (The spectral identification)

`U L_k U⁻¹ = -∂_t² + V_0(k)` with `V_0(k) = (k-1)²/4` and `(U f)(t) = e^{(k-1)t/2} f(e^t)`; `V_0(k) + k(2-k)/4 = 1/4`.

```lean
-- Master.lean
theorem schroedinger_form (k : ℝ) : ∃ U : Lp ℂ 2 (petersson k) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
    (∀ f, U f =ᵐ[volume] fun t => Real.exp ((k - 1) * t / 2) • f (Real.exp t)) ∧
    ∀ u w : Lp ℂ 2 (petersson k), (u, w) ∈ (recency k).graph ↔
      (U u, U w) ∈ (schroedinger ((k - 1) ^ 2 / 4)).graph

theorem roelcke_bridge : (∀ k : ℝ, (k - 1) ^ 2 / 4 + k * (2 - k) / 4 = 1 / 4) ∧
    ((3 / 2 : ℝ) - 1) ^ 2 / 4 = 1 / 16 ∧ (3 / 2 : ℝ) * (2 - 3 / 2) / 4 = 3 / 16 ∧
    (1 / 16 : ℝ) + 3 / 16 = 1 / 4
```

## Part I (The half-density kernel and the spectral density)

`(yy')^{1/2}(y+y')^{-k} = 2^{-k} e^{(1-k)(t+s)/2} cosh((t-s)/2)^{-k}` for `y = e^t`, `y' = e^s`. The Fourier transform of `(2cosh(t/2))^{-k}` is `|Γ(k/2+iξ)|²/Γ(k)`, and for `k = 3/2` its value at `0` is `2Γ(3/4)²/√π`.

```lean
-- Master.lean
theorem halfDensity_log (k t s : ℝ) :
    (Real.exp t * Real.exp s) ^ (1 / 2 : ℝ) * (Real.exp t + Real.exp s) ^ (-k) =
      2 ^ (-k) * Real.exp ((1 - k) * (t + s) / 2) * Real.cosh ((t - s) / 2) ^ (-k)

theorem spectral_density {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    ∫ t : ℝ, (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ) * cexp (-(ξ * t) * I) =
      (‖Complex.Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k : ℝ)

theorem spectral_density_zero : ∫ t : ℝ, (2 * Real.cosh (t / 2)) ^ (-(3 / 2) : ℝ) =
    2 * Real.Gamma (3 / 4) ^ 2 / √Real.pi
```

## Definition 1.1 (Decorated broken-lattice datum)

`𝔇 = (Λ, Q, V₋; {(L_i, δ_i)}; 𝓑; N, q^{1/N}; 𝔟)`: a rational lattice `(Λ, Q)` with `B(x,y) = Q(x+y) - Q(x) - Q(y)`, a subspace `V₋` of `V = Λ ⊗ ℝ`, covectors `L_i ∈ V*` with decorations from `{Lam, App, 1/2, sgn, indef, trace, rep, defect} × {analytic parameters}`, a coefficient functional `𝓑`, and a level `N ≥ 1` with `N L_i(Λ) ⊆ ℤ`, "so `q^{L_i(ℓ)}` is well-defined for `ℓ ∈ Λ` after fixing `q^{1/N}`, and on a coset `Λ + μ` after fixing `q^{L_i(μ)}` as well". The broken object is `F_{𝔇,μ}(τ,z) = ∑_{ℓ ∈ Λ+μ} 𝓑(ℓ) q^{Q(ℓ)} e^{2πiB(ℓ,z)}`. The entry `𝔟` is left out in Lean.

```lean
-- Datum.lean
inductive Face
  | lam | app | half | sgn | indef | trce | rep | dft

structure Datum (A : Type*) (m : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The lattice `Λ ⊆ V`. -/
  lat : Submodule ℤ V
  isLattice : ∃ (n : ℕ) (b : Basis (Fin n) ℝ V), lat = Submodule.span ℤ (Set.range b)
  /-- The quadratic form `Q`, on `V`. -/
  quad : QuadraticForm ℝ V
  quad_rational : ∀ x ∈ lat, ∃ r : ℚ, quad x = r
  /-- The negative or broken sector `V₋`. -/
  neg : Submodule ℝ V
  /-- The covectors `L_i`. -/
  wall : Fin m → Dual ℝ V
  /-- The decorations `δ_i`. -/
  deco : Fin m → Face × A
  /-- The coefficient functional `𝓑`. -/
  coeff : V → ℂ
  /-- The level `N`. -/
  level : ℕ
  level_pos : 0 < level
  level_wall : ∀ i, ∀ x ∈ lat, ∃ n : ℤ, (level : ℝ) * wall i x = n

noncomputable def Datum.form : LinearMap.BilinForm ℝ V := QuadraticMap.polarBilin D.quad

theorem Datum.form_apply (x y : V) : D.form x y = D.quad (x + y) - D.quad x - D.quad y

noncomputable def Datum.term (τ : ℂ) (z : V × V) (x : V) : ℂ :=
  D.coeff x * cexp (2 * Real.pi * I * τ * D.quad x) *
    cexp (2 * Real.pi * I * (D.form x z.1 + D.form x z.2 * I))

noncomputable def Datum.broken (μ : V) (τ : ℂ) (z : V × V) : ℂ := ∑' x : D.lat, D.term τ z (x + μ)

theorem Datum.broken_add (μ : V) {ν : V} (hν : ν ∈ D.lat) (τ : ℂ) (z : V × V) :
    D.broken (μ + ν) τ z = D.broken μ τ z

theorem Datum.exp_wall (i : Fin m) {x : V} (hx : x ∈ D.lat) :
    ∃ n : ℤ, ∀ τ : ℂ, cexp (2 * Real.pi * I * τ * D.wall i x) =
      cexp (2 * Real.pi * I * τ / D.level) ^ n

theorem level_coset_fails : ∃ (D : Datum Unit 1 ℝ) (μ : ℝ),
    (∀ y ∈ D.lat, ∃ n : ℤ, D.form μ y = n) ∧
      ∀ x ∈ D.lat, ∀ n : ℤ, (D.level : ℝ) * D.wall 0 (x + μ) ≠ n
```

## Definition 2.1 (Ambient and decorated shadow towers)

`Sh_amb^j(𝔇) = im(⋀^j E_m → ⋀^j V₋*) = ⋀^j S_𝔇`; `Pl_j^dec(e_I) = (L_{i_1}⁻ ∧ ⋯ ∧ L_{i_j}⁻) ⊗ [δ_I]` for `I = {i_1 < ⋯ < i_j}`, and `Sh_dec^j(𝔇) = im(Pl_j^dec)`. So `Sh_dec^0 = K` and `Sh_dec^1` is the span of the `L_i⁻ ⊗ [δ_i]`. The ambient tower is `WallData.Sh` of `CompletionMachine`.

```lean
-- Datum.lean
def Datum.wallData : WallData (Fin m) D.neg := ⟨fun i => D.wall i ∘ₗ D.neg.subtype⟩
```

```lean
-- Tower.lean
noncomputable def decoTerm {j : ℕ} (w : X) (v : Fin j → Dual ℝ V) :
    ⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] (X →₀ ℝ) := ιMulti ℝ j v ⊗ₜ[ℝ] Finsupp.single w 1

noncomputable def decoPl (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) :
    ⋀[ℝ]^j (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] ((Fin j → Δ) →₀ ℝ) :=
  ((Pi.basisFun ℝ (Fin m)).exteriorPower j).constr ℝ fun s =>
    decoTerm (δ ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
      (D.wall ∘ Set.powersetCard.ofFinEmbEquiv.symm s)

theorem decoPl_wedge (D : WallData (Fin m) V) (δ : Fin m → Δ) {j : ℕ} {I : Fin j → Fin m}
    (hI : StrictMono I) : decoPl D δ j (ιMulti ℝ j fun r => Pi.single (I r) 1) =
      decoTerm (δ ∘ I) (D.wall ∘ I)

noncomputable def ShDec (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) :
    Submodule ℝ (⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] ((Fin j → Δ) →₀ ℝ)) := LinearMap.range (decoPl D δ j)

theorem ShDec_eq_span (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) : ShDec D δ j =
    Submodule.span ℝ {x | ∃ I : Fin j → Fin m, StrictMono I ∧
      x = decoTerm (δ ∘ I) (D.wall ∘ I)}

theorem finrank_ShDec_zero (D : WallData (Fin m) V) (δ : Fin m → Δ) :
    finrank ℝ (ShDec D δ 0) = 1

theorem ShDec_one (D : WallData (Fin m) V) (δ : Fin m → Δ) : ShDec D δ 1 =
    Submodule.span ℝ (Set.range fun i => decoTerm (fun _ : Fin 1 => δ i) fun _ => D.wall i)
```

## Theorem 2.2 (Theorem A, first sentence)

`Sh_amb^• : 𝔇 ↦ ⋀^• S_𝔇` is a strict contravariant functor on the category `AdmWall` of admissible broken-lattice data with morphisms compatible with `(Λ, Q)` and inducing `T₋ : V₋ → V'₋` with `T₋*(S_{𝔇'}) ⊆ S_𝔇`.

```lean
-- Datum.lean
theorem Datum.exists_unique_extension (D : Datum A m V) (t : D.lat →ₗ[ℤ] W) :
    ∃! T : V →ₗ[ℝ] W, ∀ x : D.lat, T x = t x

@[ext]
structure Datum.Hom (D : Datum A m V) (D' : Datum A n W) where
  /-- The map `T : V → V'`. -/
  toLin : V →ₗ[ℝ] W
  map_lat : ∀ x ∈ D.lat, toLin x ∈ D'.lat
  quad_eq : ∀ x ∈ D.lat, D'.quad (toLin x) = D.quad x
  map_neg : ∀ x ∈ D.neg, toLin x ∈ D'.neg
  pullback : D'.wallData.S.map (toLin.restrict map_neg).dualMap ≤ D.wallData.S

def Datum.Hom.minusDual (T : D.Hom D') : Dual ℝ D'.neg →ₗ[ℝ] Dual ℝ D.neg :=
  (T.toLin.restrict T.map_neg).dualMap

structure AdmWall (A : Type u) where
  /-- The number of walls. -/
  m : ℕ
  /-- The space `V = Λ ⊗ ℝ`. -/
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℝ V]
  /-- The datum. -/
  datum : Datum A m V

noncomputable def shAmb (A : Type u) : (AdmWall A)ᵒᵖ ⥤ GradedObject ℕ (ModuleCat ℝ) where
  obj D j := ModuleCat.of ℝ (D.unop.datum.wallData.Sh j)
  map T j := ModuleCat.ofHom (Datum.Hom.sh T.unop j)
  map_id D := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (exteriorPower.map_id (n := j) (M := Dual ℝ D.unop.datum.neg)) x.1
  map_comp T R := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (exteriorPower.map_comp (n := j) (Datum.Hom.minusDual T.unop)
      (Datum.Hom.minusDual R.unop)) x.1

theorem support_functoriality (A : Type u) :
    (∀ (D : AdmWall A) (j : ℕ),
      (shAmb A).obj (op D) j = ModuleCat.of ℝ (D.datum.wallData.Sh j)) ∧
    (∀ (D : AdmWall A) (j : ℕ),
      Function.Injective (exteriorPower.map j D.datum.wallData.S.subtype) ∧
        LinearMap.range (exteriorPower.map j D.datum.wallData.S.subtype) = D.datum.wallData.Sh j) ∧
    ∀ {D D' : AdmWall A} (T : D.datum.Hom D'.datum) (j : ℕ) (x : D'.datum.wallData.Sh j),
      (((shAmb A).map (Quiver.Hom.op (X := D) (Y := D') T) j).hom x : D.datum.wallData.Sh j).1 =
        exteriorPower.map j T.minusDual x.1
```

## Theorem 2.2 (Theorem A, last sentence)

A morphism is decoration-preserving if, for each decoration `δ`, `T₋*` maps the span of the `L'_i⁻` with `δ'_i = δ` into the span of the `L_i⁻` with `δ_i = δ`. If the walls of every datum are listed according to a fixed linear order on the decorations, `δ_1 ≤ ⋯ ≤ δ_m`, then on the decoration-preserving subcategory the same statement holds for `Sh_dec^•` (`sorted_functoriality`). The order matters (`decorated_ordered_fails`). For unordered words no order of the walls is needed (`decorated_functoriality`); this is not in the paper.

```lean
-- Tower.lean
def Datum.Hom.PreservesDeco (T : D.Hom D') : Prop :=
  ∀ d, (letterSpan D'.wallData D'.deco d).map T.minusDual ≤ letterSpan D.wallData D.deco d

lemma Datum.Hom.preservesDeco_of_walls {T : D.Hom D'} (h : ∀ i, ∃ k,
    T.minusDual (D'.wallData.wall i) = D.wallData.wall k ∧ D'.deco i = D.deco k) :
    T.PreservesDeco

noncomputable def decoPull (X : Type*) (T : D.Hom D') (j : ℕ) :
    ⋀[ℝ]^j (Dual ℝ D'.neg) ⊗[ℝ] (X →₀ ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Dual ℝ D.neg) ⊗[ℝ] (X →₀ ℝ) :=
  LinearMap.rTensor _ (exteriorPower.map j T.minusDual)

def unordered {j : ℕ} (w : Fin j → Δ) : Multiset Δ := Finset.univ.val.map w

noncomputable def ShSym (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) :
    Submodule ℝ (⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] (Multiset Δ →₀ ℝ)) :=
  (ShDec D δ j).map (LinearMap.lTensor _ (Finsupp.lmapDomain ℝ ℝ unordered))

def decoProp (A : Type u) : MorphismProperty (AdmWall A) :=
  fun D D' (T : D.datum.Hom D'.datum) => T.PreservesDeco

abbrev DecoWall (A : Type u) := WideSubcategory (decoProp A)

noncomputable def decoFunctor (A : Type u) : (DecoWall A)ᵒᵖ ⥤ GradedObject ℕ (ModuleCat.{u} ℝ) where
  obj D j := ModuleCat.of ℝ (ShSym D.unop.obj.datum.wallData D.unop.obj.datum.deco j)
  map T j := ModuleCat.ofHom ((decoPull _ (decoHom T.unop) j).restrict
    fun _ h => decoPull_ShSym T.unop.property j h)
  map_id D := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (decoPull_id D.unop.obj.datum j) x.1
  map_comp T R := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (decoPull_comp (decoHom T.unop) (decoHom R.unop) j) x.1

theorem decorated_functoriality (A : Type u) :
    (∀ (D : DecoWall A) (j : ℕ), (decoFunctor A).obj (op D) j =
      ModuleCat.of ℝ (ShSym D.obj.datum.wallData D.obj.datum.deco j)) ∧
    ∀ {D D' : DecoWall A} (T : D ⟶ D') (j : ℕ)
      (x : ShSym D'.obj.datum.wallData D'.obj.datum.deco j),
      (((decoFunctor A).map T.op j).hom x : ShSym D.obj.datum.wallData D.obj.datum.deco j).1 =
        decoPull _ (decoHom T) j x.1

def sortedProp (A : Type u) [LinearOrder (Face × A)] : ObjectProperty (DecoWall A) :=
  fun D => Monotone D.obj.datum.deco

noncomputable def sortedFunctor (A : Type u) [LinearOrder (Face × A)] :
    (sortedProp A).FullSubcategoryᵒᵖ ⥤ GradedObject ℕ (ModuleCat.{u} ℝ) where
  obj D j := ModuleCat.of ℝ (ShDec D.unop.obj.obj.datum.wallData D.unop.obj.obj.datum.deco j)
  map {D D'} T j := ModuleCat.ofHom ((decoPull _ (decoHom T.unop.hom) j).restrict
    fun _ h => pull_ShDec_of_sorted D'.unop.property D.unop.property T.unop.hom.property j h)
  map_id D := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (decoPull_id D.unop.obj.obj.datum j) x.1
  map_comp T R := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (decoPull_comp (decoHom T.unop.hom) (decoHom R.unop.hom) j) x.1

theorem sorted_functoriality (A : Type u) [LinearOrder (Face × A)] :
    (∀ (D : (sortedProp A).FullSubcategory) (j : ℕ), (sortedFunctor A).obj (op D) j =
      ModuleCat.of ℝ (ShDec D.obj.obj.datum.wallData D.obj.obj.datum.deco j)) ∧
    ∀ {D D' : (sortedProp A).FullSubcategory} (T : D ⟶ D') (j : ℕ)
      (x : ShDec D'.obj.obj.datum.wallData D'.obj.obj.datum.deco j),
      (((sortedFunctor A).map T.op j).hom x :
        ShDec D.obj.obj.datum.wallData D.obj.obj.datum.deco j).1 =
          decoPull _ (decoHom T.hom) j x.1

noncomputable def planeDatum (a b : Face × A) (s : Equiv.Perm (Fin 2)) :
    Datum A 2 (Fin 2 → ℝ) where
  lat := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
  isLattice := ⟨2, Pi.basisFun ℝ (Fin 2), rfl⟩
  quad := -(QuadraticMap.sq.comp (LinearMap.proj 0) + QuadraticMap.sq.comp (LinearMap.proj 1))
  quad_rational x hx := by
    rw [(Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ] at hx
    obtain ⟨c, hc⟩ := hx 0
    obtain ⟨d, hd⟩ := hx 1
    simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at hc hd
    exact ⟨-(c * c + d * d), by simp [← hc, ← hd]⟩
  neg := ⊤
  wall i := LinearMap.proj (s i)
  deco i := ![a, b] (s i)
  coeff _ := 1
  level := 1
  level_pos := one_pos
  level_wall i x hx := by
    rw [(Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ] at hx
    obtain ⟨c, hc⟩ := hx (s i)
    simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at hc
    exact ⟨c, by rw [LinearMap.proj_apply, ← hc]; push_cast; ring⟩

noncomputable def planeHom (a b : Face × A) :
    (planeDatum a b 1).Hom (planeDatum a b (Equiv.swap 0 1)) where
  toLin := LinearMap.id
  map_lat _ h := h
  quad_eq _ _ := rfl
  map_neg _ h := h
  pullback := by
    rw [WallData.S_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (planeDatum a b 1).wallData.wall_mem_S (Equiv.swap 0 1 i)

theorem decorated_ordered_fails {a b : Face × A} (hab : a ≠ b) :
    (∀ i, (planeHom a b).minusDual ((planeDatum a b (Equiv.swap 0 1)).wallData.wall i) =
        (planeDatum a b 1).wallData.wall (Equiv.swap 0 1 i) ∧
      (planeDatum a b (Equiv.swap 0 1)).deco i = (planeDatum a b 1).deco (Equiv.swap 0 1 i)) ∧
    (planeHom a b).PreservesDeco ∧
      ∃ x ∈ ShDec (planeDatum a b (Equiv.swap 0 1)).wallData
          (planeDatum a b (Equiv.swap 0 1)).deco 2,
        decoPull _ (planeHom a b) 2 x ∉
          ShDec (planeDatum a b 1).wallData (planeDatum a b 1).deco 2
```

## Theorem 3.1 (Theorem B, face-by-face existence)

The theorem lists a quoted theorem for each of the decorations `Lam`, `App`, `1/2`, `sgn` and `indef`. The Lean statements are in the library `CompletionMachine`, and its `CORRESPONDENCE.md` prints them.

- `Lam`, `App`, `1/2`: `lambert_voronoi`; `appell_mordell`; `dirichlet_halfLattice_eq_eichler` and `eichler_defect`. These three cases are proved in full.
- `sgn`: `falseTheta_eq_eichler`, that the false theta functions are Eichler integrals, and `falseTheta_radial`, that they have limits at the rational points. The defect under `SL₂(ℤ)` and the quantum modularity are not formalized.
- `indef`: not formalized.

## Lemma 4.1 (Cocycle identity)

`D_{gh}(F) = D_g(F)|h + D_h(F)`.

```lean
-- Completion.lean
theorem cocycle_identity (F : M) (g h : G) : defect F (g * h) = op h • defect F g + defect F h
```

## Definition 5.1 (Admissibility)

`𝔐^G = span_K {A|g : A ∈ 𝔐, g ∈ G}`. The datum is admissible relative to `𝔐^G` if `D_g(F) ∈ 𝔐^G` for all `g ∈ G`. Then `D(F) ∈ Z¹(G, 𝔐^G)`. If `F ∈ 𝔐^G`, then `A = -F` solves the completion problem; for a non-trivial datum every completion is nonzero.

```lean
-- Completion.lean
def gSpan (N : Submodule K M) : Submodule K M :=
  Submodule.span K {x | ∃ A ∈ N, ∃ g : G, x = op g • A}

def Admissible (N : Submodule K M) (F : M) : Prop := ∀ g : G, defect F g ∈ gSpan G N

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem Admissible.mem_Z1 {N : Submodule K M} {F : M} (h : Admissible G N F) :
    defect F ∈ Z1 G (gSpan G N)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem nontrivial_datum {N : Submodule K M} {F : M} (h : Admissible G N F) :
    (F ∈ gSpan G N → -F ∈ Comp G (gSpan G N) F ∧ F + -F = 0 ∧ obstructionClass h = 0) ∧
      (F ∉ gSpan G N → ∀ A ∈ Comp G (gSpan G N) F, F + A ≠ 0)
```

## Theorem 5.2 (Theorem C, the obstruction criterion)

If the datum is admissible, a completion `F̂ = F + A` with `A ∈ 𝔐^G` and `F̂|g = F̂` exists if and only if `Def(𝔇) = [D(F)] = 0` in `H¹(G, 𝔐^G)`.

```lean
-- Completion.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
def obstructionClass {N : Submodule K M} {F : M} (h : Admissible G N F) :
    H1 G (gSpan G N) :=
  defClass h.isCoefficientModule

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem obstruction_criterion {N : Submodule K M} {F : M} (h : Admissible G N F) :
    (∃ A ∈ gSpan G N, ∀ g : G, op g • (F + A) = F + A) ↔ obstructionClass h = 0
```

## Theorem 5.3 (Theorem D, the completion torsor)

If `Def(𝔇) = 0`, then `Comp(𝔇) = {A ∈ 𝔐^G : D(A) = -D(F)}` is a torsor over `H⁰(G, 𝔐^G) = (𝔐^G)^G`.

```lean
-- Completion.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
@[instance_reducible]
def completionTorsor {N : Submodule K M} {F : M} (h : Admissible G N F)
    (h0 : obstructionClass h = 0) :
    AddTorsor (invariants G (gSpan G N)) (Comp G (gSpan G N) F) :=
  compTorsor h.isCoefficientModule h0

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem completion_torsor {N : Submodule K M} {F : M} (h : Admissible G N F)
    (h0 : obstructionClass h = 0) :
    (Comp G (gSpan G N) F).Nonempty ∧
      (∀ A ∈ Comp G (gSpan G N) F, ∀ B ∈ invariants G (gSpan G N),
        A + B ∈ Comp G (gSpan G N) F) ∧
      ∀ A ∈ Comp G (gSpan G N) F, ∀ A' ∈ Comp G (gSpan G N) F,
        ∃! B, B ∈ invariants G (gSpan G N) ∧ A' = A + B
```

## Remark 5.4 (The trichotomy)

`D(F) = 0`; or `D(F) ≠ 0` and `[D(F)] = 0`; or `[D(F)] ≠ 0`.

```lean
-- Completion.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem trichotomy {N : Submodule K M} {F : M} (h : Admissible G N F) :
    (defect (G := G) F = 0 ∧ (∀ g : G, op g • F = F)) ∧ obstructionClass h = 0 ∨
    (defect (G := G) F ≠ 0 ∧ ¬ ∀ g : G, op g • F = F) ∧ obstructionClass h = 0 ∧
      (∃ A ∈ gSpan G N, ∀ g : G, op g • (F + A) = F + A) ∨
    (defect (G := G) F ≠ 0 ∧ ¬ ∀ g : G, op g • F = F) ∧ obstructionClass h ≠ 0 ∧
      ¬ ∃ A ∈ gSpan G N, ∀ g : G, op g • (F + A) = F + A

theorem trichotomy_occurs :
    defect (G := Multiplicative ℤ) lineOne = 0 ∧ defect (G := Multiplicative ℤ) lineId ≠ 0 ∧
      (obstructionClass admissible_floor = 0 ∧ lineId ∉ gSpan (Multiplicative ℤ) floorMod) ∧
      obstructionClass admissible_const ≠ 0
```

## Definition 6.1 (Theorem E, completion depth and chain depth)

`deg(A) = min {r : A ∈ W_r 𝔐^G}`; `depth_comp(𝔇)` is the minimum of `deg(A)` over all `A` with `D(A) = -D(F)`; `depth_an(c_k) = max {j : Φ^j(Pl_j^dec(𝓛^{k-j} c_k)) ≠ 0}`, and `⊥` if there is no such `j`.

```lean
-- Depth.lean
noncomputable def anomalyModule : Submodule ℝ M := ⨆ j, LinearMap.range (Φ j)

noncomputable def wallFilt (r : ℕ) : Submodule ℝ M := gSpan G (⨆ j ≤ r, LinearMap.range (Φ j))

noncomputable def wallDeg (A : M) : ℕ := sInf {r | A ∈ wallFilt G Φ r}

noncomputable def depthComp (F : M) : ℕ :=
  sInf (wallDeg G Φ '' Comp G (gSpan G (anomalyModule Φ)) F)

-- assumes [SMulCommClass Gᵐᵒᵖ ℝ M]
theorem wallFilt_mono : Monotone (wallFilt G Φ)

-- assumes [SMulCommClass Gᵐᵒᵖ ℝ M]
theorem exists_mem_wallFilt {A : M} (hA : A ∈ gSpan G (anomalyModule Φ)) :
    ∃ r, A ∈ wallFilt G Φ r

-- assumes [SMulCommClass Gᵐᵒᵖ ℝ M]
theorem wallDeg_le_iff {A : M} (hA : A ∈ gSpan G (anomalyModule Φ)) {r : ℕ} :
    wallDeg G Φ A ≤ r ↔ A ∈ wallFilt G Φ r

-- assumes [SMulCommClass Gᵐᵒᵖ ℝ M]
theorem depthComp_spec {F : M} (h : (Comp G (gSpan G (anomalyModule Φ)) F).Nonempty) :
    (∃ A ∈ Comp G (gSpan G (anomalyModule Φ)) F, wallDeg G Φ A = depthComp G Φ F) ∧
      ∀ r, depthComp G Φ F ≤ r ↔ ∃ A ∈ wallFilt G Φ r, ∀ g : G, op g • (F + A) = F + A

def lowerTo (L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ)) :
    ∀ k, ⋀[ℝ]^k (Fin m → ℝ) → ∀ j, ⋀[ℝ]^j (Fin m → ℝ)
  | 0, c, j => if h : 0 = j then h ▸ c else 0
  | k + 1, c, j => if h : k + 1 = j then h ▸ c else lowerTo L k (L k c) j

noncomputable def topIndex {Y : Type*} [Zero Y] (k : ℕ) (t : ℕ → Y) : WithBot ℕ := by
  classical exact ((Finset.range (k + 1)).filter fun j => t j ≠ 0).max

noncomputable def chainTerm (L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ)) (k : ℕ)
    (c : ⋀[ℝ]^k (Fin m → ℝ)) (j : ℕ) : M :=
  Φ j ⟨decoPl D δ j (lowerTo L k c j), LinearMap.mem_range_self _ _⟩

noncomputable def depthAn (L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ)) (k : ℕ)
    (c : ⋀[ℝ]^k (Fin m → ℝ)) : WithBot ℕ := topIndex k (chainTerm Φ L k c)
```

## Remark 6.2 (Why two depths)

`depth_comp ≤ depth_an` for a completing chain with `depth_an ≠ ⊥`. If `depth_an = ⊥`, then the cochain is `0`, `F` is invariant and `depth_comp = 0`.

```lean
-- Depth.lean
noncomputable def chainCochain (L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ))
    (k : ℕ) (c : ⋀[ℝ]^k (Fin m → ℝ)) : M := ∑ j ∈ Finset.range (k + 1), chainTerm Φ L k c j

theorem chainCochain_mem {d : ℕ} (h : depthAn Φ L k c = d) :
    chainCochain Φ L k c ∈ wallFilt G Φ d

-- assumes [SMulCommClass Gᵐᵒᵖ ℝ M]
theorem depthComp_le_depthAn {F : M}
    (hc : ∀ g : G, defect (chainCochain Φ L k c) g = -defect F g)
    (h : depthAn Φ L k c ≠ ⊥) : (depthComp G Φ F : WithBot ℕ) ≤ depthAn Φ L k c

theorem depthComp_eq_zero_of_bot {F : M}
    (hc : ∀ g : G, defect (chainCochain Φ L k c) g = -defect F g)
    (h : depthAn Φ L k c = ⊥) :
    chainCochain Φ L k c = 0 ∧ (∀ g : G, op g • F = F) ∧ depthComp G Φ F = 0
```

## Definition 8.1, the first setting

`𝔐_hol` is the space of the holomorphic functions on the upper half-plane with `|f(τ)| ≤ C(1 + |τ|^a + y^{-b})` for some `a, b, C > 0`. It is stable under every slash action of weight `k` with a unitary multiplier.

```lean
-- Holomorphic.lean
def ModGrowth (f : ℍ → ℂ) : Prop := ∃ C a b : ℝ, 0 < C ∧ 0 < a ∧ 0 < b ∧
  ∀ τ : ℍ, ‖f τ‖ ≤ C * (1 + ‖(τ : ℂ)‖ ^ a + τ.im ^ (-b))

structure IsUnitaryMultiplier (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) : Prop where
  norm_one : ∀ γ ∈ Γ, ‖ν γ‖ = 1
  mult : IsMultiplier k ν Γ

noncomputable def autFactor (h : IsUnitaryMultiplier k ν Γ) (γ : Γ) (τ : ℍ) : ℂˣ :=
  Units.mk0 (ν γ * den γ τ ^ (k : ℂ)) (mul_ne_zero (h.ne_zero γ) (by
    simp [cpow_eq_zero_iff, den_ne_zero (γ : SL(2, ℤ)) τ.im_ne_zero]))

abbrev HFun (h : IsUnitaryMultiplier k ν Γ) : Type := SlashFun (autFactor_isAutomorphyFactor h)

theorem smul_eq_slash (h : IsUnitaryMultiplier k ν Γ) (F : HFun h) (γ : Γ) (τ : ℍ) :
    (op γ • F) τ = slash k ν (ext F) γ τ

noncomputable def holMod (h : IsUnitaryMultiplier k ν Γ) : Submodule ℂ (HFun h) where
  carrier := {f | MDiff (f : ℍ → ℂ) ∧ ModGrowth f}
  zero_mem' := ⟨mdifferentiable_const, 1, 1, 1, one_pos, one_pos, one_pos, fun τ => by
    change ‖(0 : ℂ)‖ ≤ _
    have := Real.rpow_nonneg τ.im_pos.le (-1)
    rw [norm_zero]
    positivity⟩
  add_mem' {f f'} hf hf' := by
    refine ⟨hf.1.add hf'.1, ?_⟩
    obtain ⟨C, n, hC, hn, h1⟩ := modGrowth_iff.1 hf.2
    obtain ⟨C', n', hC', hn', h2⟩ := modGrowth_iff.1 hf'.2
    refine modGrowth_iff.2 ⟨C + C', n + n', by positivity, by positivity, fun τ => ?_⟩
    have h3 := (size_bounds τ).1
    refine (norm_add_le _ _).trans ((add_le_add (h1 τ) (h2 τ)).trans ?_)
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h3 (by linarith)) hC)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h3 (by linarith)) hC')
  smul_mem' t f hf := by
    refine ⟨hf.1.const_smul t, ?_⟩
    obtain ⟨C, n, hC, hn, h1⟩ := modGrowth_iff.1 hf.2
    refine modGrowth_iff.2 ⟨‖t‖ * C, n, by positivity, hn, fun τ => ?_⟩
    change ‖t * f τ‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 τ) (norm_nonneg t)

theorem holMod_stable (h : IsUnitaryMultiplier k ν Γ) (γ : Γ) (f : HFun h) (hf : f ∈ holMod h) :
    op γ • f ∈ holMod h
```

## Theorem 8.2(i) (Theorem G)

For an inclusion `𝔐 ↪ 𝔑` of `G`-modules the induced map `H¹(G, 𝔐) → H¹(G, 𝔑)` sends `[D(F)]_𝔐` to `[D(F)]_𝔑`. If `𝔑 ⊆ 𝓕`, the image is zero exactly when `F ∈ 𝔑 + 𝓕^G`.

```lean
-- Enlargement.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem enlargement_one {N N' : Submodule K M} (h : N ≤ N')
    (hN' : ∀ g : G, ∀ a ∈ N', op g • a ∈ N') {F : M} (hF : IsCoefficientModule G N F) :
    H1map h (defClass hF) = defClass (hF.mono h hN') ∧
      (H1map h (defClass hF) = 0 ↔ F ∈ N' ⊔ invariants G (⊤ : Submodule K M))

-- assumes [SMulCommClass Gᵐᵒᵖ K M]; [SMulCommClass Gᵐᵒᵖ K E]
theorem enlargement_one_any {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F)
    (ι : N →ₗ[K] E) (hι : IsEquivariant G ι) :
    ∃ hc : (fun g : G => ι ⟨defect F g, hF.defect_mem g⟩) ∈ Z1 G (⊤ : Submodule K E),
      projH1 hF.stable ι hι (defClass hF) = Submodule.Quotient.mk ⟨_, hc⟩ ∧
        (projH1 hF.stable ι hι (defClass hF) = 0 ↔
          ∃ B : E, ∀ g : G, ι ⟨defect F g, hF.defect_mem g⟩ = op g • B - B)
```

## Theorem 8.2(ii) (Theorem G)

Every class dies in an enlargement by one dimension: `𝔑 = 𝔐 ⊕ Ke` with `e|g = e - D_g(F)` is a `G`-module containing `𝔐`, and `[D(F)]_𝔑 = 0`.

```lean
-- Enlargement.lean
@[nolint unusedArguments]
def Ext (K : Type*) {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction Gᵐᵒᵖ M] {c : G → M}
    (_ : IsCocycle c) : Type _ := M × K

-- assumes hc : IsCocycle c
def extE : Ext K hc := ((0 : M), (1 : K))

-- assumes hc : IsCocycle c
def extIncl : M →ₗ[K] Ext K hc := LinearMap.inl K M K

-- assumes hc : IsCocycle c
def extMod (N : Submodule K M) : Submodule K (Ext K hc) :=
  Submodule.comap (LinearMap.fst K M K) N

-- assumes [SMulCommClass Gᵐᵒᵖ K M]; hc : IsCocycle c
theorem smul_extE (g : G) : op g • extE (K := K) hc = extE hc - extIncl hc (c g)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]; hc : IsCocycle c
theorem extIncl_smul (g : G) (a : M) : extIncl (K := K) hc (op g • a) = op g • extIncl hc a

-- assumes hc : IsCocycle c
theorem extIncl_injective : Function.Injective (extIncl (K := K) hc)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem extMod_spec {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N)
    (hcN : ∀ g, c g ∈ N) :
    (∀ g : G, ∀ x ∈ extMod (K := K) hc N, op g • x ∈ extMod hc N) ∧
      N.map (extIncl hc) ⊔ Submodule.span K {extE hc} = extMod hc N ∧
      Disjoint (N.map (extIncl hc)) (Submodule.span K {extE hc}) ∧
      ∀ t : K, t • extE (K := K) hc = 0 → t = 0

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem enlargement_two {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    extE (defect_isCocycle F) ∈ extMod (K := K) (defect_isCocycle (G := G) F) N ∧
      (∀ g : G, defect (extE (K := K) (defect_isCocycle (G := G) F)) g =
        -extIncl (defect_isCocycle F) (defect F g)) ∧
      H1mapHom (extIncl (K := K) (defect_isCocycle (G := G) F))
        (extIncl_smul (defect_isCocycle F))
        (N' := extMod (defect_isCocycle F) N) (fun _ ha => ha) (defClass hF) = 0

-- assumes [SMulCommClass Gᵐᵒᵖ K M]; hc : IsCocycle c
theorem dies_in_extension {N : Submodule K M} (h : c ∈ Z1 G N) :
    H1mapHom (extIncl (K := K) hc) (extIncl_smul hc) (N' := extMod hc N) (fun _ ha => ha)
      (Submodule.Quotient.mk ⟨c, h⟩) = 0

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem every_class_dies {N : Submodule K M} (α : H1 G N) :
    ∃ (c : G → M) (hc : IsCocycle c), (∀ g, c g ∈ N) ∧
      H1mapHom (extIncl (K := K) hc) (extIncl_smul hc) (N' := extMod hc N) (fun _ ha => ha) α =
        0
```

## Theorem 8.2(iii) (Theorem G)

Let `G ⊆ SL₂(ℤ)` have finite index and act by the weight-`k` slash action, `k` real, with a unitary multiplier. Let `F` be holomorphic with `F + g*` invariant, where `g ≠ 0` is a cusp form of weight `2-k` and the conjugate multiplier. Then `F` is admissible relative to `𝔐_hol` and obstructed there, and it is completable in `𝔐_hol ⊕ ℂg*`.

```lean
-- Holomorphic.lean
noncomputable def eichlerFun (h : IsUnitaryMultiplier k ν Γ) (g : ℂ → ℂ) : HFun h :=
  fun τ => eichler k g τ

theorem enlargement_three [Γ.FiniteIndex] (h : IsUnitaryMultiplier k ν Γ) {F : HFun h} {g : ℂ → ℂ}
    (hF : MDiff (F : ℍ → ℂ)) (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hg0 : ∃ τ : ℂ, 0 < τ.im ∧ g τ ≠ 0)
    (hinv : ∀ γ : Γ, op γ • (F + eichlerFun h g) = F + eichlerFun h g) :
    ∃ (hadm : IsCoefficientModule Γ (holMod h) F)
      (hadm' : IsCoefficientModule Γ (holMod h ⊔ Submodule.span ℂ {eichlerFun h g}) F),
      defClass hadm ≠ 0 ∧ (¬ ∃ A ∈ holMod h, ∀ γ : Γ, op γ • (F + A) = F + A) ∧
      eichlerFun h g ≠ 0 ∧ Disjoint (holMod h) (Submodule.span ℂ {eichlerFun h g}) ∧
      defClass hadm' = 0 ∧
      eichlerFun h g ∈ Comp Γ (holMod h ⊔ Submodule.span ℂ {eichlerFun h g}) F
```

## Section 8, after Theorem 8.2

The cusp condition in (iii) is needed: `E₂`, of weight 2 with a constant shadow, lies in `𝔐_hol`. The module `𝔐 ⊕ Ke` is the same whether `e` is realized by `g*` or, if `F ∉ 𝔐`, by `-F`.

```lean
-- Eisenstein.lean
theorem modGrowth_E2 : ModGrowth E2

theorem eichler_const (c : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    eichler 2 (fun _ => c) τ = conj c / τ.im

noncomputable def eTwo : HFun isUnitaryMultiplier_two := E2

noncomputable def eTwoShadow : ℂ → ℂ := fun _ => ((-3 / Real.pi : ℝ) : ℂ)

theorem E2_completion_invariant (γ : (⊤ : Subgroup SL(2, ℤ))) :
    op γ • (eTwo + eichlerFun isUnitaryMultiplier_two eTwoShadow) =
      eTwo + eichlerFun isUnitaryMultiplier_two eTwoShadow

theorem cusp_condition_needed :
    IsModular (2 - 2) (fun _ => conj (1 : ℂ)) ⊤ eTwoShadow ∧ (∀ τ, eTwoShadow τ ≠ 0) ∧
      MDiff (eTwo : ℍ → ℂ) ∧
      (∀ γ : (⊤ : Subgroup SL(2, ℤ)),
        op γ • (eTwo + eichlerFun isUnitaryMultiplier_two eTwoShadow) =
          eTwo + eichlerFun isUnitaryMultiplier_two eTwoShadow) ∧
      eTwo ∈ holMod isUnitaryMultiplier_two ∧
      ∃ h : IsCoefficientModule (⊤ : Subgroup SL(2, ℤ)) (holMod isUnitaryMultiplier_two) eTwo,
        defClass h = 0
```

```lean
-- Enlargement.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem realization {N : Submodule K M} {F A : M} (hA : ∀ g : G, defect A g = -defect F g)
    (hAN : A ∉ N) :
    ∃ Ψ : Ext K (defect_isCocycle (G := G) F) →ₗ[K] M,
      (∀ (g : G) x, Ψ (op g • x) = op g • Ψ x) ∧ (∀ a, Ψ (extIncl _ a) = a) ∧ Ψ (extE _) = A ∧
      (extMod (defect_isCocycle F) N).map Ψ = N ⊔ Submodule.span K {A} ∧
      Set.InjOn Ψ (extMod (K := K) (defect_isCocycle (G := G) F) N : Set _)

theorem realization_neg (F : M) (g : G) : defect (-F) g = -defect F g
```

## Section 9 (The cocycle of a pseudo-measure)

If `μ(α,α) = 0`, `μ(α,β) + μ(β,α) = 0`, `μ(α,β) + μ(β,γ) + μ(γ,α) = 0` and `μ(γ⁻¹α, γ⁻¹β) = μ(α,β)|γ`, then `c_γ = μ(γ⁻¹α₀, α₀)` satisfies `c_{γη} = c_γ|η + c_η`.

```lean
-- Layers.lean
theorem pseudoMeasure_cocycle (hμ : IsPseudoMeasure μ)
    (heq : ∀ (g : G) (a b : P), μ (g⁻¹ • a) (g⁻¹ • b) = op g • μ a b) (a₀ : P) (g h : G) :
    μ ((g * h)⁻¹ • a₀) a₀ = op h • μ (g⁻¹ • a₀) a₀ + μ (h⁻¹ • a₀) a₀

theorem pseudoMeasure_base_point (hμ : IsPseudoMeasure μ)
    (heq : ∀ (g : G) (a b : P), μ (g⁻¹ • a) (g⁻¹ • b) = op g • μ a b) (a₀ b₀ : P) (g : G) :
    μ (g⁻¹ • b₀) b₀ - μ (g⁻¹ • a₀) a₀ = defect (μ b₀ a₀) g
```

## Theorem 12.1 (Theorem H, Birkhoff completion), first part

Let `H` be a connected graded commutative Hopf algebra and `(A, R)` a commutative unital Rota-Baxter algebra of weight `-1` with `R` idempotent. Every character `φ : H → A` has a unique factorization `φ = φ₋⁻¹ ⋆ φ₊` with `φ₋(ker ε) ⊆ R(A)` and `φ₊(ker ε) ⊆ ker R`, and it is given by the recursion (46).

```lean
-- Birkhoff.lean
theorem birkhoff_completion {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜]
    (h𝒜 : IsConnectedGraded 𝒜) {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R) (φ : H →ₐ[K] A) :
    (∃! p : (H →ₐ[K] A) × (H →ₐ[K] A), IsBirkhoff R φ p) ∧
      ∀ p : (H →ₐ[K] A) × (H →ₐ[K] A), IsBirkhoff R φ p →
        ∀ (r : ℕ) (X : H) (X' X'' : Fin r → H), counit (R := K) X = 0 →
          comul (R := K) X = X ⊗ₜ[K] 1 + 1 ⊗ₜ[K] X + ∑ i, X' i ⊗ₜ[K] X'' i →
          p.1 X = -R (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) ∧
            p.2 X = (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) - R (φ X + ∑ i, p.1 (X' i) * φ (X'' i))
```

## Theorem 12.1 (Theorem H, Birkhoff completion), second part

Let `G` act on `A` from the right by algebra automorphisms commuting with `R`. Then `φ₊` is `G`-invariant if and only if the multiplicative defects `χ_g = φ^g ⋆ φ⁻¹` take values in `R(A)` on `ker ε`.

```lean
-- Birkhoff.lean
@[instance_reducible]
noncomputable def charGroup (K H A : Type*) [CommRing K] [CommRing H] [HopfAlgebra K H]
    [CommRing A] [Algebra K A] : Group (WithConv (H →ₐ[K] A)) where
  inv χ := toConv (charInv χ.ofConv)
  inv_mul_cancel χ := (charInv_mul χ.ofConv).1

def SendsInto (P : Submodule K A) (χ : H →ₐ[K] A) : Prop :=
  ∀ x, counit (R := K) x = 0 → χ x ∈ P

-- assumes hP : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P
theorem SendsInto.mul (hχ : SendsInto P χ) (hψ : SendsInto P ψ) :
    SendsInto P (toConv χ * toConv ψ).ofConv

theorem SendsInto.inv (hχ : SendsInto P χ) : SendsInto P (charInv χ)

theorem sendsInto_inter {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R) {χ : H →ₐ[K] A}
    (h1 : SendsInto (LinearMap.range R) χ) (h2 : SendsInto (LinearMap.ker R) χ) :
    toConv χ = 1

-- assumes [SMulCommClass Gᵐᵒᵖ K A]
def twist (g : G) (φ : H →ₐ[K] A) : H →ₐ[K] A :=
  (MulSemiringAction.toAlgHom K A (op g)).comp φ

-- assumes [SMulCommClass Gᵐᵒᵖ K A]
theorem twist_mul (g : G) (φ ψ : H →ₐ[K] A) :
    twist g (toConv φ * toConv ψ).ofConv = (toConv (twist g φ) * toConv (twist g ψ)).ofConv

-- assumes [SMulCommClass Gᵐᵒᵖ K A]
noncomputable def mulDefect (φ : H →ₐ[K] A) (g : G) : H →ₐ[K] A :=
  (toConv (twist g φ) * toConv (charInv φ)).ofConv

-- assumes [SMulCommClass Gᵐᵒᵖ K A]
theorem birkhoff_invariant_iff {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜]
    (h𝒜 : IsConnectedGraded 𝒜) {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R)
    (hcomm : ∀ (g : G) (a : A), R (op g • a) = op g • R a) {φ : H →ₐ[K] A}
    {p : (H →ₐ[K] A) × (H →ₐ[K] A)} (hp : IsBirkhoff R φ p) :
    (∀ g : G, twist g p.2 = p.2) ↔
      ∀ (g : G) (x : H), counit (R := K) x = 0 → mulDefect φ g x ∈ LinearMap.range R

-- assumes [SMulCommClass Gᵐᵒᵖ K A]
theorem birkhoffPlus_invariant {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜]
    (h𝒜 : IsConnectedGraded 𝒜) {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R)
    (hcomm : ∀ (g : G) (a : A), R (op g • a) = op g • R a) {φ : H →ₐ[K] A}
    (h : ∀ (g : G) (x : H), counit (R := K) x = 0 → mulDefect φ g x ∈ LinearMap.range R) (g : G)
    (X : H) : op g • birkhoffPlus h𝒜 hR φ X = birkhoffPlus h𝒜 hR φ X
```

## Section 13 (Two further layers)

For trivial real coefficients the sequence `0 → H¹ → QH¹ → H_b² → H²` is exact, where `QH¹` is the space of the homogeneous quasimorphisms. If an integral class becomes a coboundary over `ℚ`, the connecting homomorphism of `0 → ℤ → ℚ → ℚ/ℤ → 0` recovers it from the trivialization modulo `ℤ`.

```lean
-- Layers.lean
def dOne : (G → ℝ) →ₗ[ℝ] (G → G → ℝ) where
  toFun f g h := f g + f h - f (g * h)
  map_add' f f' := by funext g h; simp only [Pi.add_apply]; ring
  map_smul' t f := by funext g h; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def HOne : Submodule ℝ (G → ℝ) := LinearMap.ker (dOne G)

def BddOne : Submodule ℝ (G → ℝ) where
  carrier := {f | ∃ C, ∀ g, |f g| ≤ C}
  zero_mem' := ⟨0, fun g => by simp⟩
  add_mem' := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun g =>
    (abs_add_le _ _).trans (add_le_add (h g) (h' g))⟩
  smul_mem' t _ := fun ⟨C, h⟩ => ⟨|t| * C, fun g => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h g) (abs_nonneg t)⟩

def BddTwo : Submodule ℝ (G → G → ℝ) where
  carrier := {c | ∃ C, ∀ g h, |c g h| ≤ C}
  zero_mem' := ⟨0, fun g h => by simp⟩
  add_mem' := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun g l =>
    (abs_add_le _ _).trans (add_le_add (h g l) (h' g l))⟩
  smul_mem' t _ := fun ⟨C, h⟩ => ⟨|t| * C, fun g l => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h g l) (abs_nonneg t)⟩

def ZTwo : Submodule ℝ (G → G → ℝ) where
  carrier := {c | ∀ g h l, c h l - c (g * h) l + c g (h * l) - c g h = 0}
  zero_mem' g h l := by simp
  add_mem' h h' g m l := by
    have := h g m l
    have := h' g m l
    simp only [Pi.add_apply]
    linarith
  smul_mem' t c h g m l := by
    have := h g m l
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination t * this

def QHOne : Submodule ℝ (G → ℝ) where
  carrier := {f | dOne G f ∈ BddTwo G ∧ ∀ (g : G) (n : ℤ), f (g ^ n) = n * f g}
  zero_mem' := ⟨by rw [map_zero]; exact zero_mem _, fun g n => by simp⟩
  add_mem' h h' := ⟨by rw [map_add]; exact add_mem h.1 h'.1, fun g n => by
    rw [Pi.add_apply, h.2, h'.2, Pi.add_apply]; ring⟩
  smul_mem' t f h := ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ h.1, fun g n => by
    rw [Pi.smul_apply, h.2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring⟩

abbrev HTwo : Type _ := ZTwo G ⧸ (LinearMap.range (dOne G)).submoduleOf (ZTwo G)

abbrev HTwoBdd : Type _ :=
  (ZTwo G ⊓ BddTwo G : Submodule ℝ (G → G → ℝ)) ⧸
    ((BddOne G).map (dOne G)).submoduleOf (ZTwo G ⊓ BddTwo G)

def quasiClass : QHOne G →ₗ[ℝ] HTwoBdd G :=
  Submodule.mkQ _ ∘ₗ (dOne G).restrict fun f hf => ⟨dOne_mem_ZTwo f, hf.1⟩

def comparison : HTwoBdd G →ₗ[ℝ] HTwo G :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_left) (by
    rintro x ⟨f, -, hf⟩
    exact ⟨f, hf⟩)

theorem exists_homogeneous {ψ : G → ℝ} (h : dOne G ψ ∈ BddTwo G) :
    ∃ f ∈ QHOne G, ψ - f ∈ BddOne G

theorem quasimorphism_exact :
    Function.Injective (Submodule.inclusion (hOne_le_qhOne (G := G))) ∧
      Function.Exact (Submodule.inclusion (hOne_le_qhOne (G := G))) (quasiClass G) ∧
      Function.Exact (quasiClass G) (comparison G)

theorem connecting_recovers {G : Type*} [Group G] {c : G → G → ℤ} {φ : G → ℚ}
    (h : ∀ g h, (c g h : ℚ) = φ g + φ h - φ (g * h)) :
    (∀ g h, (φ (g * h) : ℚ ⧸ (Int.castAddHom ℚ).range) = φ g + φ h) ∧
      ∀ φ' : G → ℚ, (∀ g, (φ' g : ℚ ⧸ (Int.castAddHom ℚ).range) = φ g) →
        ∃ (c' : G → G → ℤ) (b : G → ℤ), (∀ g h, (c' g h : ℚ) = φ' g + φ' h - φ' (g * h)) ∧
          ∀ g h, c' g h - c g h = b g + b h - b (g * h)
```

## Theorem 14.2 (Theorem F, spherical projection extension)

Let `Π_j : 𝔐^G → E_j` be `G`-equivariant linear maps. Each induces `Π_{j*} : H¹(G, 𝔐^G) → H¹(G, E_j)`, and if `Π_{j*} Def(𝔇) ≠ 0` for a single `j`, then `F` has no completion in `𝔐^G`. The converse fails. With `Π_j = 0` every image is zero, also that of a nonzero class. The paper takes the class of a false theta function; the Lean example is `F(x) = x` with the translations by `ℤ`, relative to the constant functions.

```lean
-- Enlargement.lean
def IsEquivariant (G : Type*) [Group G] [DistribMulAction Gᵐᵒᵖ M] [DistribMulAction Gᵐᵒᵖ E]
    {N : Submodule K M} (P : N →ₗ[K] E) : Prop :=
  ∀ (g : G) (a b : N), (b : M) = op g • (a : M) → P b = op g • P a

-- assumes [SMulCommClass Gᵐᵒᵖ K M]; [SMulCommClass Gᵐᵒᵖ K E]
def projZ1 {N : Submodule K M} (P : N →ₗ[K] E) (hP : IsEquivariant G P) :
    Z1 G N →ₗ[K] Z1 G (⊤ : Submodule K E) where
  toFun c := ⟨fun g => P ⟨c.1 g, c.2.2 g⟩, fun g h => by
    have h1 : op h • c.1 g ∈ N := by
      rw [eq_sub_of_add_eq (c.2.1 g h).symm]
      exact sub_mem (c.2.2 _) (c.2.2 _)
    rw [← hP h ⟨c.1 g, c.2.2 g⟩ ⟨_, h1⟩ rfl, ← map_add]
    exact congrArg P (Subtype.ext (c.2.1 g h)), fun _ => trivial⟩
  map_add' c d := Subtype.ext (funext fun g => map_add P ⟨c.1 g, c.2.2 g⟩ ⟨d.1 g, d.2.2 g⟩)
  map_smul' t c := Subtype.ext (funext fun g => map_smul P t ⟨c.1 g, c.2.2 g⟩)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]; [SMulCommClass Gᵐᵒᵖ K E]
def projH1 {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N) (P : N →ₗ[K] E)
    (hP : IsEquivariant G P) : H1 G N →ₗ[K] H1 G (⊤ : Submodule K E) :=
  Submodule.mapQ _ _ (projZ1 P hP) (by
    rintro ⟨c, hc⟩ hb
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ N, c = defect b := hb
    refine ⟨P ⟨b, hb⟩, trivial, funext fun g => ?_⟩
    change P ⟨defect b g, _⟩ = op g • P ⟨b, hb⟩ - P ⟨b, hb⟩
    rw [← hP g ⟨b, hb⟩ ⟨_, hN g b hb⟩ rfl, ← map_sub]
    rfl)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]; [SMulCommClass Gᵐᵒᵖ K E]
theorem projH1_mk {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N) (P : N →ₗ[K] E)
    (hP : IsEquivariant G P) (c : Z1 G N) :
    projH1 hN P hP (Submodule.Quotient.mk c) = Submodule.Quotient.mk (projZ1 P hP c)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem projection_certificate {J : Type*} {E : J → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module K (E j)] [∀ j, DistribMulAction Gᵐᵒᵖ (E j)] [∀ j, SMulCommClass Gᵐᵒᵖ K (E j)]
    {N : Submodule K M} {F : M} (h : Admissible G N F) (P : ∀ j, gSpan G N →ₗ[K] E j)
    (hP : ∀ j, IsEquivariant G (P j)) {j : J}
    (hj : projH1 (fun g _ ha => smul_mem_gSpan N g ha) (P j) (hP j) (obstructionClass h) ≠ 0) :
    ¬ ∃ A ∈ gSpan G N, ∀ g : G, op g • (F + A) = F + A

theorem projection_converse_fails {J : Type*} (E : J → Type*) [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℂ (E j)] [∀ j, DistribMulAction (Multiplicative ℤ)ᵐᵒᵖ (E j)]
    [∀ j, SMulCommClass (Multiplicative ℤ)ᵐᵒᵖ ℂ (E j)] :
    ∃ (h : Admissible (Multiplicative ℤ) constMod lineId)
      (P : ∀ j, gSpan (Multiplicative ℤ) constMod →ₗ[ℂ] E j)
      (hP : ∀ j, IsEquivariant (Multiplicative ℤ) (P j)),
      obstructionClass h ≠ 0 ∧ ∀ j, projH1 (fun g _ ha => smul_mem_gSpan constMod g ha) (P j) (hP j)
        (obstructionClass h) = 0
```

## Section 16 (Formal rungs D1 and D2) and Section 17 (D3)

The completion is unique if and only if `H⁰(G, 𝔐^G) = 0`. The trivializing cochain lies in `𝔐^G = span_G Φ_𝔇(Sh_dec^•(𝔇))`; in general it cannot be found in `𝔐` itself.

```lean
-- Completion.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem completion_unique_iff {N : Submodule K M} {F : M} (h : Admissible G N F)
    (h0 : obstructionClass h = 0) :
    (∃! A, A ∈ Comp G (gSpan G N) F) ↔ invariants G (gSpan G N) = ⊥
```

```lean
-- Enlargement.lean
theorem completion_needs_translates :
    ∃ (N : Submodule ℂ LineFun) (F : LineFun), Admissible (Multiplicative ℤ) N F ∧
      (∃ A ∈ gSpan (Multiplicative ℤ) N, ∀ g : Multiplicative ℤ, op g • (F + A) = F + A) ∧
      ¬ ∃ A ∈ N, ∀ g : Multiplicative ℤ, op g • (F + A) = F + A
```

## Section 18 (The projection depth)

For linear `Σ` and `Π_Γ` the number `depth_Σ(c) = max {j : Σ Π_Γ Φ^j(Pl_j^dec(𝓛^{k-j} c)) ≠ 0}` is at most `depth_an(c)`.

```lean
-- Depth.lean
theorem depthSigma_le {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (P : M →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z) :
    topIndex k (fun j => S (P (chainTerm Φ L k c j))) ≤ depthAn Φ L k c
```

## Section 20 (The kernel)

For `|Re z| < k/2` the Laplace transform of `(2cosh(t/2))^{-k}` is `Γ(k/2+z)Γ(k/2-z)/Γ(k)`. The kernel `K_{k,α}(t,s) = e^{-α(t+s)/2} (2cosh((t-s)/2))^{-k}` is strictly totally positive, for `k > 0` and every real `α`, and its operator `S_α` on `L²([a,b])` is positive and unitarily equivalent to `T_α`. The function `1/𝓛φ_k(z) = Γ(k)/(Γ(k/2+z)Γ(k/2-z))` is entire with the zeros `-k/2-n` and `k/2+n`, `n ≥ 0`. For `f ∈ L²(I)`, `⟨S_0 f, f⟩ = (1/2π) ∫ φ̂_k(ξ) |f̂(ξ)|² dξ`, and `⟨S_α f, f⟩ = ⟨S_0(p_α f), p_α f⟩ > 0` for `f ≠ 0`.

```lean
-- Recency.lean
theorem sech_laplace (hk : 0 < k) {z : ℂ} (hz : |z.re| < k / 2) :
    Integrable (fun t : ℝ => Complex.exp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ)) ∧
      ∫ t : ℝ, Complex.exp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ) =
        Complex.Gamma (k / 2 + z) * Complex.Gamma (k / 2 - z) / Complex.Gamma k

theorem strict_total_positivity (hk : 0 < k) (α : ℝ) {n : ℕ} {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : StrictMono s) : 0 < (Matrix.of fun i j => Real.exp (-(α * (t i + s j) / 2)) *
      (2 * Real.cosh ((t i - s j) / 2)) ^ (-k)).det

theorem deformed_operator (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (∀ f, deformS k α a b f =ᵐ[lebI a b] fun t => ∫ s in Ioc a b, Real.exp (-(α * (t + s) / 2)) *
      (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s) ∧
    (∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (deformOp k α a b f) = deformS k α a b (U f)) ∧
    IsCompactOperator (deformS k α a b) ∧ (deformS k α a b).IsSymmetric ∧
    ∀ f : Lp ℝ 2 (lebI a b), f ≠ 0 → 0 < ⟪deformS k α a b f, f⟫
```

```lean
-- Positivity.lean
theorem inv_laplace (hk : 0 < k) :
    Differentiable ℂ (fun z => Gamma k * ((Gamma (k / 2 + z))⁻¹ * (Gamma (k / 2 - z))⁻¹)) ∧
    (∀ z : ℂ, |z.re| < k / 2 →
      (∫ t : ℝ, cexp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ))⁻¹ =
        Gamma k * ((Gamma (k / 2 + z))⁻¹ * (Gamma (k / 2 - z))⁻¹)) ∧
    ∀ z : ℂ, Gamma k * ((Gamma (k / 2 + z))⁻¹ * (Gamma (k / 2 - z))⁻¹) = 0 ↔
      ∃ n : ℕ, z = -(k / 2) - n ∨ z = k / 2 + n

theorem form_fourier (hk : 0 < k) (α : ℝ) (f : Lp ℝ 2 (lebI a b)) :
    (∀ ξ : ℝ, 0 < ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k) ∧
    ⟪deformS k α a b f, f⟫ = 1 / (2 * Real.pi) *
      ∫ ξ : ℝ, ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k *
        ‖∫ t in Ioc a b, cexp (-(ξ * t) * I) * (Real.exp (-α * t / 2) * f t : ℝ)‖ ^ 2
```

## Corollary 20.1 (Corollary I, real-recency hierarchy)

For `k > 0`, `I = [a,b]` and `α ∈ ℝ` the operator `T_α` on `L²(I, e^{-αt}dt)` has eigenvalues `σ_0 > σ_1 > σ_2 > ⋯ > 0`, all simple, and the `n`-th eigenfunction has exactly `n` sign changes. For every `λ > 0` the ratios `F_n = σ_n/(σ_n + λ)` satisfy `F_0 > F_1 > F_2 > ⋯`.

```lean
-- Recency.lean
theorem real_recency_hierarchy (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (∀ f, deformOp k α a b f =ᵐ[measA α a b]
      fun t => ∫ s in Ioc a b, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s * Real.exp (-α * s)) ∧
    ∃ (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (measA α a b)), Orthonormal ℝ ψ ∧
      (∀ n, deformOp k α a b (ψ n) = σ n • ψ n) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ l, (∃ u ≠ 0, deformOp k α a b u = l • u) ↔ ∃ n, l = σ n) ∧
      (∀ n u, deformOp k α a b u = σ n • u → ∃ c : ℝ, u = c • ψ n) ∧
      (∀ n, ∃ f : ℝ → ℝ, Continuous f ∧ ψ n =ᵐ[measA α a b] f ∧ HasNodes f a b n) ∧
      ∀ lam, 0 < lam → StrictAnti fun n => σ n / (σ n + lam)
```

## Remark 20.2

The Neumann cosines of `L²(I, dt)` do not diagonalize `S_α`, for any `α`.

```lean
-- Recency.lean
theorem integral_defKer_not_const (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ¬ ∃ r : ℝ, ∀ t ∈ Icc a b, ∫ s in a..b, defKer k α t s = r

theorem cosines_not_diagonal (hk : 0 < k) (hab : a < b) (α : ℝ) (c : ℕ → Lp ℝ 2 (lebI a b))
    (hc : ∀ n, c n =ᵐ[lebI a b] fun t => Real.cos (n * Real.pi * (t - a) / (b - a))) :
    ¬ ∀ n, ∃ r : ℝ, deformS k α a b (c n) = r • c n
```

## Definition 21.1 (Inverse shadow)

`InvShadow(α)` is the set of the data that are admissible relative to `𝔐` and have the class `α`.

```lean
-- Completion.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
def invShadow (N : Submodule K M) (α : H1 G N) : Set M :=
  {F | ∃ h : IsCoefficientModule G N F, defClass h = α}

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem defClass_eq_iff {N : Submodule K M} {F F' : M} (h : IsCoefficientModule G N F)
    (h' : IsCoefficientModule G N F') :
    defClass h = defClass h' ↔ F - F' ∈ N ⊔ invariants G (⊤ : Submodule K M)
```

## Principle 24.1 (The play does not end)

Relative to any module `𝔐` for which the datum is admissible, there is a completion in some `𝔑 ⊇ 𝔐` at most one dimension larger. The question whether `F` is completable has no module-independent answer.

```lean
-- Enlargement.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem completable_one_step_up {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    ∃ (N' : Submodule K M) (hF' : IsCoefficientModule G N' F), N ≤ N' ∧
      (∃ x, N' = N ⊔ Submodule.span K {x}) ∧ defClass hF' = 0 ∧
      ∃ A ∈ N', ∀ g : G, op g • (F + A) = F + A

theorem completability_depends_on_module :
    ∃ (hF : IsCoefficientModule (Multiplicative ℤ) constMod lineId)
      (hF' : IsCoefficientModule (Multiplicative ℤ) floorMod lineId),
      constMod ≤ floorMod ∧ lineId ∉ floorMod ∧ defClass hF ≠ 0 ∧ defClass hF' = 0
```
