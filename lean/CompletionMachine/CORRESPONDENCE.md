# Ramanujan's Completion Machine: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`ramanujans-completion-machine`](https://github.com/johnzfitch/ramanujans-completion-machine). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definition 2.1 (Broken-lattice datum)

A nondegenerate integral lattice `(Λ, B, Q)` with `Q(x) = B(x,x)/2`, `V = Λ ⊗ ℝ` and a chosen subspace `V₋ ⊆ V`; covectors `L_1, …, L_m ∈ V*`, rational with respect to `Λ`; a decoration from `{Lam, App, 1/2, sgn, indef}` for each `L_i`; the wall kernel `𝓑(ℓ) = ∏ W_{δ_i}(L_i(ℓ))`; a level `N ≥ 1` with `N Q(Λ^∨) ⊆ ℤ` and `N L_i(Λ^∨) ⊆ ℤ`, which is the next entry (the field `level` asks only for `N L_i(Λ) ⊆ ℤ`); a regularization `𝔟`. In the paper the walls of the type `indef` come in pairs with the factor `sgn L_{j,1} - sgn L_{j,2}`; here such a wall has the factor `sgn L_i`, and the paired kernel is in the entry on Definition 2.1(iv).

```lean
-- Datum.lean
inductive Decoration
  | lambert | appell | half | sign | indef

noncomputable def wallFactor (z τ : ℂ) : Decoration → ℝ → ℂ
  | .lambert, x => (1 - cexp (2 * Real.pi * I * τ * x))⁻¹
  | .appell, x => (1 - z * cexp (2 * Real.pi * I * τ * x))⁻¹
  | .half, x => if 0 < x then 1 else 0
  | .sign, x => ((SignType.sign x : ℝ) : ℂ)
  | .indef, x => ((SignType.sign x : ℝ) : ℂ)

structure Datum (ι V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The lattice `Λ ⊆ V`. -/
  lat : Submodule ℤ V
  isLattice : ∃ (n : ℕ) (b : Basis (Fin n) ℝ V), lat = Submodule.span ℤ (Set.range b)
  /-- The bilinear form `B`. -/
  form : LinearMap.BilinForm ℝ V
  form_symm : ∀ x y, form x y = form y x
  form_nondeg : ∀ x, (∀ y, form x y = 0) → x = 0
  form_integral : ∀ x ∈ lat, ∀ y ∈ lat, ∃ n : ℤ, form x y = n
  /-- The anomaly sector `V₋`. -/
  neg : Submodule ℝ V
  /-- The wall covectors `L_i`. -/
  wall : ι → Dual ℝ V
  wall_rational : ∀ i, ∀ x ∈ lat, ∃ r : ℚ, wall i x = r
  /-- The decorations `δ_i`. -/
  deco : ι → Decoration
  /-- The parameter `z` of the walls of Appell type. -/
  par : ι → ℂ
  /-- The level `N`. -/
  level : ℕ
  level_pos : 0 < level
  level_wall : ∀ i, ∀ x ∈ lat, ∃ n : ℤ, (level : ℝ) * wall i x = n

noncomputable def Datum.quad (x : V) : ℝ := D.form x x / 2

def Datum.dualLat : Submodule ℤ V where
  carrier := {x | ∀ y ∈ D.lat, ∃ n : ℤ, D.form x y = n}
  add_mem' ha hb y hy := by
    obtain ⟨m, hm⟩ := ha y hy
    obtain ⟨n, hn⟩ := hb y hy
    exact ⟨m + n, by rw [map_add, LinearMap.add_apply, hm, hn]; push_cast; rfl⟩
  zero_mem' y _ := ⟨0, by simp⟩
  smul_mem' t x hx y hy := by
    obtain ⟨m, hm⟩ := hx y hy
    exact ⟨t * m, by rw [map_zsmul, LinearMap.smul_apply, hm]; push_cast; simp⟩

noncomputable def Datum.kernel (τ : ℂ) (x : V) : ℂ :=
  ∏ i, wallFactor (D.par i) τ (D.deco i) (D.wall i x)
```

## Definition 2.1(v), the level clause

A level is an `N ≥ 1` with `N Q(Λ^∨) ⊆ ℤ` and `N L_i(Λ^∨) ⊆ ℤ` for all `i`. Then only integral powers of `q^{1/N}` occur in `𝓑(ℓ) q^{Q(ℓ)}` for `ℓ ∈ Λ^∨`. `Datum.IsLevel` is this condition on one coset `Λ + μ` of `Λ` in `Λ^∨`. The condition `N L_i(Λ) ⊆ ℤ` alone is not enough: `coneDatum` is the fourth datum of Example 2.7 with `p = 2`, but with `N = 1`, which satisfies only the weaker condition; the coset is that of `b = 1`.

```lean
-- Level.lean
noncomputable def coneDatum : Datum (Fin 1) ℝ where
  lat := Submodule.span ℤ {(1 : ℝ)}
  isLattice := ⟨1, Basis.singleton (Fin 1) ℝ, by
    congr 1; ext x; simp⟩
  form := (4 : ℝ) • LinearMap.mul ℝ ℝ
  form_symm x y := by simp [mul_comm]
  form_nondeg x h := by simpa using h 1
  form_integral x hx y hy := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨4 * (m * n), by simp⟩
  neg := ⊤
  wall _ := LinearMap.id
  wall_rational _ x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨m, by simp⟩
  deco _ := .sign
  par _ := 0
  level := 1
  level_pos := one_pos
  level_wall _ x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨m, by simp⟩

theorem level_clause_insufficient :
    coneDatum.level = 1 ∧ (1 / 4 : ℝ) ∈ coneDatum.dualLat ∧
      ∀ n : ℤ, ((n : ℝ) ∈ coneDatum.lat) ∧
        (∀ τ, coneDatum.term τ 0 (n + 1 / 4) = ((SignType.sign ((n : ℝ) + 1 / 4) : ℝ) : ℂ) *
          cexp (2 * Real.pi * I * τ * ((4 * n + 1) ^ 2 / 8))) ∧
        ((SignType.sign ((n : ℝ) + 1 / 4) : ℝ) : ℂ) ≠ 0 ∧
        coneDatum.quad (n + 1 / 4) = (4 * n + 1) ^ 2 / 8 ∧
        ∀ m : ℤ, ((4 * n + 1) ^ 2 / 8 : ℝ) ≠ m

def Datum.IsLevel (μ : V) (N : ℕ) : Prop :=
  0 < N ∧ ∀ x ∈ D.lat, (∃ m : ℤ, (N : ℝ) * D.quad (x + μ) = m) ∧
    ∀ i, ∃ m : ℤ, (N : ℝ) * D.wall i (x + μ) = m

theorem Datum.IsLevel.powers {μ : V} {N : ℕ} (h : D.IsLevel μ N) {x : V} (hx : x ∈ D.lat) :
    (∃ m : ℤ, ∀ τ : ℂ, cexp (2 * Real.pi * I * τ * D.quad (x + μ)) =
      cexp (2 * Real.pi * I * τ / N) ^ m) ∧
    ∀ i, ∃ m : ℤ, ∀ τ : ℂ, cexp (2 * Real.pi * I * τ * D.wall i (x + μ)) =
      cexp (2 * Real.pi * I * τ / N) ^ m

theorem Datum.exists_mul_mem {μ : V} (hμ : μ ∈ D.dualLat) :
    ∃ d : ℕ, 0 < d ∧ (d : ℤ) • μ ∈ D.lat

theorem Datum.exists_isLevel {μ : V} (hμ : μ ∈ D.dualLat) :
    ∃ N, D.IsLevel μ N ∧ ∀ i, ∀ x ∈ D.lat, ∃ m : ℤ, (N : ℝ) * D.wall i x = m

theorem Datum.IsLevel.sum {κ W : Type*} [AddCommGroup W] [Module ℝ W] {A : Datum ι V}
    {B : Datum κ W} {μ : V} {ν : W} {M N : ℕ} (hA : A.IsLevel μ M) (hB : B.IsLevel ν N) :
    (A.sum B).IsLevel (μ, ν) (Nat.lcm M N)
```

## Definition 2.2 (Broken object)

`F_{𝔇,μ}(τ, z) = ∑_{ℓ ∈ Λ+μ} 𝓑(ℓ) q^{Q(ℓ)} e^{2πi B(ℓ,z)}` for a coset `μ ∈ Λ^∨/Λ`.

```lean
-- Datum.lean
noncomputable def Datum.term (τ : ℂ) (z : V × V) (x : V) : ℂ :=
  D.kernel τ x * cexp (2 * Real.pi * I * τ * D.quad x) *
    cexp (2 * Real.pi * I * (D.form x z.1 + D.form x z.2 * I))

noncomputable def Datum.broken (μ : V) (τ : ℂ) (z : V × V) : ℂ := ∑' x : D.lat, D.term τ z (x + μ)

theorem Datum.broken_add (μ : V) {ν : V} (hν : ν ∈ D.lat) (τ : ℂ) (z : V × V) :
    D.broken (μ + ν) τ z = D.broken μ τ z
```

## Definition 2.3 (Wall-realization map), equation (1)

`ρ_𝔇(e_i) = L_i⁻`, `S_𝔇 = im ρ_𝔇 = span {L_i⁻}` and `d_eff(𝔇) = dim S_𝔇 = rank {L_i|_{V₋}}`.

```lean
-- Tower.lean
structure WallData (ι : Type*) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The covectors `L_i⁻`. -/
  wall : ι → Dual ℝ V

noncomputable def WallData.rho : (ι → ℝ) →ₗ[ℝ] Dual ℝ V := Fintype.linearCombination ℝ D.wall

noncomputable def WallData.S : Submodule ℝ (Dual ℝ V) := LinearMap.range D.rho

theorem WallData.S_eq_span : D.S = Submodule.span ℝ (Set.range D.wall)

noncomputable def WallData.deff : ℕ := finrank ℝ D.S

theorem WallData.deff_eq : D.deff = (Set.range D.wall).finrank ℝ
```

```lean
-- Datum.lean
def Datum.wallData : WallData ι D.neg := ⟨fun i => D.wall i ∘ₗ D.neg.subtype⟩
```

## Definition 2.5 (Auxiliary lattice extension)

An inclusion `Λ → Λ̃` with `Q̃|_Λ = Q`, an anomaly sector `Ṽ₋ ⊆ Ṽ` (any subspace here), walls `L̃_i` and decorations `δ̃_i` that extend `L_i` and `δ_i`, and a projection `π : Λ̃ → Λ`. (i) The broken object of the extension converges absolutely. (ii) The broken object of the datum is recovered from that of the extension. (iii) The lifted walls have the same rank on `Ṽ₋` as the walls have on `V₋`, that is, `d_eff(𝔇̃) = d_eff(𝔇)`. The last theorem says that the broken object of the datum converges absolutely if that of the extension does.

```lean
-- Extension.lean
structure Datum.Extension (D : Datum ι V) (E : Datum ι W) where
  /-- The inclusion `V → Ṽ`. -/
  incl : V →ₗ[ℝ] W
  /-- The projection `π : Ṽ → V`. -/
  proj : W →ₗ[ℝ] V
  incl_lat : ∀ x ∈ D.lat, incl x ∈ E.lat
  proj_lat : ∀ x ∈ E.lat, proj x ∈ D.lat
  proj_incl : ∀ x, proj (incl x) = x
  quad_eq : ∀ x ∈ D.lat, E.quad (incl x) = D.quad x
  wall_incl : ∀ i x, E.wall i (incl x) = D.wall i x
  deco_eq : E.deco = D.deco
  par_eq : E.par = D.par

theorem Datum.Extension.map_proj_lat : E.lat.map (X.proj.restrictScalars ℤ) = D.lat

theorem Datum.Extension.form_incl (x y : V) : E.form (X.incl x) (X.incl y) = D.form x y

theorem Datum.Extension.term_incl (τ : ℂ) (z : V × V) (x : V) :
    E.term τ (X.incl z.1, X.incl z.2) (X.incl x) = D.term τ z x

theorem Datum.Extension.broken_incl (μ : V) (τ : ℂ) (z : V × V) :
    D.broken μ τ z =
      ∑' x : D.lat, E.term τ (X.incl z.1, X.incl z.2) (X.incl x + X.incl μ)

def Datum.Extension.SameRank (_ : D.Extension E) : Prop :=
  (Set.range fun i => E.wall i ∘ₗ E.neg.subtype).finrank ℝ =
    (Set.range fun i => D.wall i ∘ₗ D.neg.subtype).finrank ℝ

theorem Datum.Extension.converges_of_converges {μ : V} {τ : ℂ} {w : W × W}
    (h : E.Converges (X.incl μ) τ w) :
    ∃ z : V × V, (∀ v, D.form v z.1 = E.form (X.incl v) w.1 ∧
      D.form v z.2 = E.form (X.incl v) w.2) ∧ D.Converges μ τ z
```

## Remark 2.6, the effective rank of an extension

Condition (iii) says that `d_eff(𝔇̃) = d_eff(𝔇)`, so `d_eff` is the same for every such extension. It holds if the lifted walls have on `Ṽ₋` the same linear relations as the walls on `V₋`, and then the shadow towers agree too. If `V₋ ⊆ Ṽ₋`, the two conditions are the same. The relations are the same if `Ṽ₋ = V₋`. Two more cases, which are not in the paper: if the lifted walls are pulled back along `π` and `π(Ṽ₋) = V₋`; and if `V₋ = V`, the pulled back walls are `B̃(e_i, ·)` with `e_i` in an isotropic subspace, and `Ṽ₋` is maximal negative.

```lean
-- Extension.lean
theorem Datum.Extension.sameRank_iff : X.SameRank ↔ E.wallData.deff = D.wallData.deff

theorem Datum.Extension.deff_eq_of_sameRank {W' : Type*} [AddCommGroup W'] [Module ℝ W']
    {E' : Datum ι W'} (X' : D.Extension E') (h : X.SameRank) (h' : X'.SameRank) :
    E.wallData.deff = E'.wallData.deff

theorem Datum.Extension.SameRank.finrank_Sh {X : D.Extension E} (h : X.SameRank) (j : ℕ) :
    finrank ℝ (E.wallData.Sh j) = finrank ℝ (D.wallData.Sh j)

def Datum.Extension.SameRelations (_ : D.Extension E) : Prop :=
  ∀ a : ι → ℝ, (∀ w ∈ E.neg, ∑ i, a i * E.wall i w = 0) ↔ ∀ v ∈ D.neg, ∑ i, a i * D.wall i v = 0

theorem Datum.Extension.SameRelations.sameRank {X : D.Extension E} (h : X.SameRelations) :
    X.SameRank

theorem Datum.Extension.SameRelations.rhoIdeal_eq {X : D.Extension E} (h : X.SameRelations) :
    E.wallData.rhoIdeal = D.wallData.rhoIdeal

theorem Datum.Extension.SameRelations.exists_equiv {X : D.Extension E} (h : X.SameRelations) :
    ∃ e : E.wallData.S ≃ₗ[ℝ] D.wallData.S, ∀ i,
      (e ⟨E.wallData.wall i, E.wallData.wall_mem_S i⟩ : Dual ℝ D.neg) = D.wallData.wall i

theorem Datum.Extension.deff_le_of_subset (hsub : ∀ v ∈ D.neg, X.incl v ∈ E.neg) :
    D.wallData.deff ≤ E.wallData.deff

theorem Datum.Extension.sameRank_iff_of_subset (hsub : ∀ v ∈ D.neg, X.incl v ∈ E.neg) :
    X.SameRank ↔ ∀ a : ι → ℝ, (∀ v ∈ D.neg, ∑ i, a i * D.wall i v = 0) →
      ∀ w ∈ E.neg, ∑ i, a i * E.wall i w = 0

theorem Datum.Extension.sameRelations_of_neg_eq (h : E.neg = D.neg.map X.incl) :
    X.SameRelations

theorem Datum.Extension.deff_le_of_pullback (hw : ∀ i, E.wall i = D.wall i ∘ₗ X.proj)
    (hmap : ∀ w ∈ E.neg, X.proj w ∈ D.neg) : E.wallData.deff ≤ D.wallData.deff

theorem Datum.Extension.sameRelations_of_pullback (hw : ∀ i, E.wall i = D.wall i ∘ₗ X.proj)
    (hmap : E.neg.map X.proj = D.neg) : X.SameRelations

def Datum.IsMaxNeg (D : Datum ι V) (U : Submodule ℝ V) : Prop :=
  D.IsNegOn U ∧ ∀ U', U ≤ U' → D.IsNegOn U' → U' = U

theorem Datum.Extension.sameRelations_of_isotropic {D : Datum ι V} {E : Datum ι W}
    (X : D.Extension E) (hD : D.neg = ⊤) (hw : ∀ i, E.wall i = D.wall i ∘ₗ X.proj) (e : ι → W)
    (he : ∀ i w, E.wall i w = E.form (e i) w) (h0 : ∀ i j, E.form (e i) (e j) = 0)
    (hN : E.IsMaxNeg E.neg) : X.SameRelations
```

## Remark 2.6, conditions (i) and (ii) do not imply (iii)

Definite data: two equal walls `x`, `x` on `ℤ` with `Q = x²`, and their lifts `x`, `x + ty` to `ℤ²` with `Q̃ = x² + y²`. The broken object of the extension converges absolutely, and its constant term in the new variable is that of the datum, on every coset, but `d_eff` is `1` for `t = 0` and `2` for `t ≠ 0`. In the second example, which is not in the paper, the broken object of the extension is that of the datum times a theta constant. Indefinite data: the hyperbolic plane `Q = xy` with the walls `x`, `x`, `y`, `y`, and its lift by a second hyperbolic plane with the walls `x ± u`, `y ± v`, both with maximal negative subspaces; `d_eff` goes from `1` to `2`. The broken object does not depend on `V₋`.

```lean
-- ExtensionExamples.lean
noncomputable def lineDatum (a : ι → ℤ) (δ : ι → Decoration) (p : ι → ℂ) : Datum ι ℝ where
  lat := Submodule.span ℤ {(1 : ℝ)}
  isLattice := ⟨1, Basis.singleton (Fin 1) ℝ, by congr 1; ext x; simp⟩
  form := (2 : ℝ) • LinearMap.mul ℝ ℝ
  form_symm x y := by simp [mul_comm]
  form_nondeg x h := by simpa using h 1
  form_integral x hx y hy := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨2 * (m * n), by simp⟩
  neg := ⊤
  wall i := (a i : ℝ) • LinearMap.id
  wall_rational i x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨a i * m, by simp⟩
  deco := δ
  par := p
  level := 4
  level_pos := four_pos
  level_wall i x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨4 * (a i * m), by push_cast; simp⟩

noncomputable def planeDatum (a b : ι → ℤ) (δ : ι → Decoration) (p : ι → ℂ) :
    Datum ι (ℝ × ℝ) where
  lat := ((lineDatum a δ p).sum (lineDatum b δ p)).lat
  isLattice := ((lineDatum a δ p).sum (lineDatum b δ p)).isLattice
  form := ((lineDatum a δ p).sum (lineDatum b δ p)).form
  form_symm := ((lineDatum a δ p).sum (lineDatum b δ p)).form_symm
  form_nondeg := ((lineDatum a δ p).sum (lineDatum b δ p)).form_nondeg
  form_integral := ((lineDatum a δ p).sum (lineDatum b δ p)).form_integral
  neg := ⊤
  wall i := (lineDatum a δ p).wall i ∘ₗ LinearMap.fst ℝ ℝ ℝ +
    (lineDatum b δ p).wall i ∘ₗ LinearMap.snd ℝ ℝ ℝ
  wall_rational i x hx := by
    obtain ⟨r, hr⟩ := (lineDatum a δ p).wall_rational i _ hx.1
    obtain ⟨s, hs⟩ := (lineDatum b δ p).wall_rational i _ hx.2
    exact ⟨r + s, by simp [hr, hs]⟩
  deco := δ
  par := p
  level := 4
  level_pos := four_pos
  level_wall i x hx := by
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx.2
    refine ⟨4 * (a i * m + b i * n), ?_⟩
    change ((4 : ℕ) : ℝ) * ((a i : ℝ) * x.1 + (b i : ℝ) * x.2) = _
    rw [← hm, ← hn]
    push_cast
    simp

noncomputable def twoWalls : Datum (Fin 2) ℝ := lineDatum ![1, 1] (fun _ => .sign) 0

noncomputable def twoWallsLift (t : ℤ) : Datum (Fin 2) (ℝ × ℝ) :=
  planeDatum ![1, 1] ![0, t] (fun _ => .sign) 0

theorem deff_depends_on_extension :
    (∀ x, x ≠ 0 → 0 < twoWalls.form x x) ∧ twoWalls.neg = ⊤ ∧
      (∀ μ ∈ twoWalls.dualLat, twoWalls.IsLevel μ twoWalls.level) ∧ twoWalls.wallData.deff = 1 ∧
      ∀ t : ℤ, (∀ x, x ≠ 0 → 0 < (twoWallsLift t).form x x) ∧ (twoWallsLift t).neg = ⊤ ∧
        (∀ μ ∈ (twoWallsLift t).dualLat, (twoWallsLift t).IsLevel μ (twoWallsLift t).level) ∧
        (∀ μ τ z, 0 < τ.im → (twoWallsLift t).Converges μ τ z) ∧
        (∀ (μ : ℝ) (τ : ℂ) (z : ℝ × ℝ), 0 < τ.im →
          ∫ w in (0 : ℝ)..1, (twoWallsLift t).broken (μ, 0) τ ((z.1, w), (z.2, 0)) =
            twoWalls.broken μ τ z) ∧
        (t = 0 → (twoWallsLift t).wallData.deff = 1) ∧
        (t ≠ 0 → (twoWallsLift t).wallData.deff = 2 ∧ ¬ (twoWallsExtension t).SameRank)
```

```lean
-- AppellExtension.lean
noncomputable def signDatum : Datum (Fin 2) ℝ := lineDatum ![1, 0] ![.sign, .appell] ![0, -1]

noncomputable def signDatumLift : Datum (Fin 2) (ℝ × ℝ) :=
  planeDatum ![1, 0] ![0, 1] ![.sign, .appell] ![0, -1]

theorem deff_depends_on_extension_theta :
    signDatum.neg = ⊤ ∧ signDatumLift.neg = ⊤ ∧
      (∀ (μ : ℝ) τ z, 0 < τ.im → signDatumLift.Converges (μ, 0) τ z) ∧
      (∀ (μ : ℝ) (τ : ℂ) (z : ℝ × ℝ), 0 < τ.im → jacobiTheta (2 * τ) ≠ 0 ∧
        signDatumLift.broken (μ, 0) τ ((z.1, 0), (z.2, 0)) =
          jacobiTheta (2 * τ) * signDatum.broken μ τ z) ∧
      signDatum.wallData.deff = 1 ∧ signDatumLift.wallData.deff = 2 ∧
      ¬ signDatumExtension.SameRank
```

```lean
-- HyperbolicExtension.lean
noncomputable def hypPlane : Datum (Fin 4) (ℝ × ℝ) where
  lat := (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).lat
  isLattice := (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).isLattice
  form := hypForm
  form_symm x y := by rw [hypForm_apply, hypForm_apply]; ring
  form_nondeg x h := by
    have h1 := h (0, 1)
    have h2 := h (1, 0)
    rw [hypForm_apply] at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  form_integral x hx y hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy.1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hy.2
    exact ⟨a * d + b * c, by rw [hypForm_apply, ← ha, ← hb, ← hc, ← hd]; simp⟩
  neg := Submodule.span ℝ {(1, -1)}
  wall := (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).wall
  wall_rational := (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).wall_rational
  deco _ := .half
  par _ := 0
  level := 1
  level_pos := one_pos
  level_wall i x hx := by
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx.2
    refine ⟨(![1, 1, 0, 0] : Fin 4 → ℤ) i * m + (![0, 0, 1, 1] : Fin 4 → ℤ) i * n, ?_⟩
    rw [planeDatum_wall, ← hm, ← hn]
    push_cast
    simp

noncomputable def hypLift : Datum (Fin 4) ((ℝ × ℝ) × (ℝ × ℝ)) where
  lat := (hypPlane.sum hypPlane).lat
  isLattice := (hypPlane.sum hypPlane).isLattice
  form := (hypPlane.sum hypPlane).form
  form_symm := (hypPlane.sum hypPlane).form_symm
  form_nondeg := (hypPlane.sum hypPlane).form_nondeg
  form_integral := (hypPlane.sum hypPlane).form_integral
  neg := (hypPlane.sum hypPlane).neg
  wall i := hypPlane.wall i ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ) +
    (((![1, -1, 1, -1] : Fin 4 → ℤ) i : ℤ) : ℝ) •
      (hypPlane.wall i ∘ₗ LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  wall_rational i x hx := by
    obtain ⟨r, hr⟩ := hypPlane.wall_rational i _ hx.1
    obtain ⟨s, hs⟩ := hypPlane.wall_rational i _ hx.2
    exact ⟨r + (![1, -1, 1, -1] : Fin 4 → ℤ) i * s, by simp [hr, hs]⟩
  deco _ := .half
  par _ := 0
  level := 1
  level_pos := one_pos
  level_wall i x hx := by
    obtain ⟨r, hr⟩ := hypPlane.level_wall i _ hx.1
    obtain ⟨s, hs⟩ := hypPlane.level_wall i _ hx.2
    have h1 : (hypPlane.level : ℝ) = 1 := Nat.cast_one
    rw [h1, one_mul] at hr hs
    exact ⟨r + (![1, -1, 1, -1] : Fin 4 → ℤ) i * s, by simp [hr, hs]⟩

noncomputable def hypExtension : hypPlane.Extension hypLift where
  incl := LinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
  proj := LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  incl_lat x hx := ⟨hx, zero_mem _⟩
  proj_lat x hx := hx.1
  proj_incl _ := rfl
  quad_eq x _ := by rw [hypLift_quad, hypPlane_quad]; simp
  wall_incl i x := by rw [hypLift_wall]; simp
  deco_eq := rfl
  par_eq := rfl

theorem hyperbolic_extension :
    hypPlane.IsMaxNeg hypPlane.neg ∧ hypLift.IsMaxNeg hypLift.neg ∧
      (∀ μ ∈ hypPlane.dualLat, μ ∈ hypPlane.lat ∧ hypPlane.IsLevel μ hypPlane.level) ∧
      (∀ μ ∈ hypLift.dualLat, μ ∈ hypLift.lat ∧ hypLift.IsLevel μ hypLift.level) ∧
      (∀ τ z, 0 < τ.im → hypLift.Converges 0 τ (z, 0)) ∧
      (∀ (τ : ℂ) (z : ℝ × ℝ), 0 < τ.im →
        ∫ w₂ in (0 : ℝ)..1, ∫ w₁ in (0 : ℝ)..1, hypLift.broken 0 τ ((z, (w₁, w₂)), 0) =
          hypPlane.broken 0 τ (z, 0)) ∧
      hypPlane.wallData.deff = 1 ∧ hypLift.wallData.deff = 2 ∧ ¬ hypExtension.SameRank
```

```lean
-- Extension.lean
theorem Datum.withNeg_spec (D : Datum ι V) (U : Submodule ℝ V) :
    (D.withNeg U).broken = D.broken ∧ (D.withNeg U).Converges = D.Converges ∧
      (D.withNeg ⊥).wallData.deff = 0
```

## An addition to Remark 2.6: the relations of the walls can change

The datum on `ℤ` with `Q = x²`, `V₋ = V` and two equal walls `x`, `x` of type `1/2`, and its lift to `ℤ²` with `Q̃ = x² - y²`, the walls `x + y`, `x - y` and `Ṽ₋ = ℝ(0, 1)`. The broken object of the extension converges absolutely, its constant term is that of the datum, and `d_eff` is `1` for both. The relation `L₁ = L₂` does not hold for the lifts.

```lean
-- HyperbolicExtension.lean
noncomputable def halfLine : Datum (Fin 2) ℝ := lineDatum ![1, 1] (fun _ => .half) 0

noncomputable def lorentzLift : Datum (Fin 2) (ℝ × ℝ) where
  lat := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).lat
  isLattice := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).isLattice
  form := (LinearMap.mul ℝ ℝ).compl₁₂ ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) -
    (LinearMap.mul ℝ ℝ).compl₁₂ ((2 : ℝ) • LinearMap.snd ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)
  form_symm x y := by
    change 2 * x.1 * y.1 - 2 * x.2 * y.2 = 2 * y.1 * x.1 - 2 * y.2 * x.2; ring
  form_nondeg x h := by
    have h1 : 2 * x.1 * 1 - 2 * x.2 * 0 = 0 := h (1, 0)
    have h2 : 2 * x.1 * 0 - 2 * x.2 * 1 = 0 := h (0, 1)
    exact Prod.ext (by change x.1 = 0; linarith) (by change x.2 = 0; linarith)
  form_integral x hx y hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy.1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hy.2
    refine ⟨2 * a * c - 2 * b * d, ?_⟩
    change 2 * x.1 * y.1 - 2 * x.2 * y.2 = _
    rw [← ha, ← hb, ← hc, ← hd]; simp
  neg := Submodule.span ℝ {(0, 1)}
  wall := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).wall
  wall_rational := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).wall_rational
  deco _ := .half
  par _ := 0
  level := 4
  level_pos := four_pos
  level_wall := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).level_wall

noncomputable def lorentzExtension : halfLine.Extension lorentzLift where
  incl := LinearMap.inl ℝ ℝ ℝ
  proj := LinearMap.fst ℝ ℝ ℝ
  incl_lat x hx := ⟨hx, zero_mem _⟩
  proj_lat x hx := hx.1
  proj_incl _ := rfl
  quad_eq x _ := by rw [lorentzLift_quad, halfLine, lineDatum_quad]; simp
  wall_incl i x := by rw [lorentzLift_wall, halfLine, lineDatum_wall]; simp
  deco_eq := rfl
  par_eq := rfl

theorem lorentz_extension :
    (∀ x, x ≠ 0 → 0 < halfLine.form x x) ∧ halfLine.neg = ⊤ ∧ lorentzLift.IsMaxNeg lorentzLift.neg ∧
      (∀ μ ∈ halfLine.dualLat, halfLine.IsLevel μ halfLine.level) ∧
      (∀ μ ∈ lorentzLift.dualLat, lorentzLift.IsLevel μ lorentzLift.level) ∧
      (∀ μ τ z, 0 < τ.im → lorentzLift.Converges μ τ (z, 0)) ∧
      (∀ (μ z : ℝ) (τ : ℂ), 0 < τ.im →
        ∫ w in (0 : ℝ)..1, lorentzLift.broken (μ, 0) τ ((z, w), 0) =
          halfLine.broken μ τ (z, 0)) ∧
      lorentzExtension.SameRank ∧ halfLine.wallData.deff = 1 ∧ lorentzLift.wallData.deff = 1 ∧
      ¬ (∀ v ∈ halfLine.neg, lorentzExtension.incl v ∈ lorentzLift.neg) ∧
      ¬ lorentzExtension.SameRelations
```

## An addition to Remark 2.6: the choice of `Ṽ₋`

If the form of the extension is positive definite and `Ṽ₋` is a negative subspace, then `Ṽ₋ = 0`, and condition (iii) says that `d_eff(𝔇) = 0`. Now let the walls have the types `1/2`, `sgn` and `indef`, let the wall kernel be nonzero at some vector, and let the series converge absolutely at one point. Then the walls have rank `dim U` on every negative definite subspace `U`. For negative definite `V₋` and `Ṽ₋` condition (iii) says that `dim Ṽ₋ = dim V₋`, so it fails if a new negative direction is added.

```lean
-- Extension.lean
def Datum.IsNegOn (D : Datum ι V) (U : Submodule ℝ V) : Prop := ∀ x ∈ U, x ≠ 0 → D.form x x < 0

theorem Datum.Extension.sameRank_iff_of_posDef {D : Datum ι V} {E : Datum ι W} (X : D.Extension E)
    (hE : ∀ w, w ≠ 0 → 0 < E.form w w) (hneg : E.IsNegOn E.neg) :
    E.neg = ⊥ ∧ (X.SameRank ↔ D.wallData.deff = 0)
```

```lean
-- ChamberKernel.lean
def Datum.IsOff (D : Datum ι V) (x : V) : Prop :=
  ∀ i, D.wall i x ≠ 0 ∧ (D.deco i = .half → 0 < D.wall i x)

def Datum.NoPoles (D : Datum ι V) : Prop := ∀ i, D.deco i ≠ .lambert ∧ D.deco i ≠ .appell

theorem Datum.eq_zero_of_converges (D : Datum ι V) (hD : D.NoPoles) {x₀ : V} (h₀ : D.IsOff x₀)
    {μ : V} {τ : ℂ} (hτ : 0 < τ.im) {z : V × V} (hc : D.Converges μ τ z) {U : Submodule ℝ V}
    (hU : D.IsNegOn U) {u : V} (hu : u ∈ U) (hw : ∀ i, D.wall i u = 0) : u = 0

theorem Datum.deff_eq_of_converges (D : Datum ι V) (hD : D.NoPoles) {x₀ : V} (h₀ : D.IsOff x₀)
    {μ : V} {τ : ℂ} (hτ : 0 < τ.im) {z : V × V} (hc : D.Converges μ τ z)
    (hneg : D.IsNegOn D.neg) : D.wallData.deff = finrank ℝ D.neg

theorem Datum.Extension.sameRank_iff_of_converges {D : Datum ι V} {E : Datum ι W}
    (X : D.Extension E) (hE : E.NoPoles) {x₀ : V} (h₀ : D.IsOff x₀) {μ : V} {τ : ℂ}
    (hτ : 0 < τ.im) {w : W × W} (hc : E.Converges (X.incl μ) τ w) (hD : D.IsNegOn D.neg)
    (hneg : E.IsNegOn E.neg) : X.SameRank ↔ finrank ℝ E.neg = finrank ℝ D.neg

theorem Datum.Extension.not_sameRank_of_converges {D : Datum ι V} {E : Datum ι W}
    (X : D.Extension E) (hE : E.NoPoles) {x₀ : W} (h₀ : E.IsOff x₀) {μ : W} {τ : ℂ}
    (hτ : 0 < τ.im) {z : W × W} (hc : E.Converges μ τ z) (hneg : E.IsNegOn E.neg)
    (hdim : finrank ℝ D.neg < finrank ℝ E.neg) : ¬ X.SameRank
```

## Definition 2.1(iv), the walls of indefinite type

The kernel `∏_j (sgn L_{j,1} - sgn L_{j,2})` is constant on the chambers of the walls. A product of signs would not do: if `Q` takes a negative value and the walls are not zero, the broken object with the wall kernel `∏_i sgn L_i` does not converge absolutely at any point, on any coset. The same holds for every extension of such a datum.

```lean
-- ChamberKernel.lean
lemma Datum.isChamberKernel_pairs {r : Type*} [Fintype r] (D : Datum (r × Fin 2) V) :
    D.IsChamberKernel fun x => ∏ j, (((SignType.sign (D.wall (j, 0) x) : ℝ) : ℂ) -
      ((SignType.sign (D.wall (j, 1) x) : ℝ) : ℂ))

theorem Datum.not_converges_of_signs (D : Datum ι V)
    (hD : ∀ i, D.deco i = .sign ∨ D.deco i = .indef) (hw : ∀ i, D.wall i ≠ 0) {u : V}
    (hu : D.form u u < 0) (μ : V) {τ : ℂ} (hτ : 0 < τ.im) (z : V × V) :
    ¬ D.Converges μ τ z

theorem Datum.Extension.not_converges_of_signs {D : Datum ι V} {E : Datum ι W} (X : D.Extension E)
    (hD : ∀ i, D.deco i = .sign ∨ D.deco i = .indef) (hw : ∀ i, D.wall i ≠ 0) {u : V}
    (hu : D.form u u < 0) (μ : W) {τ : ℂ} (hτ : 0 < τ.im) (w : W × W) : ¬ E.Converges μ τ w
```

## An addition to Remark 2.6: the expansion of an Appell function

`1/(1 - w) = ∑_{m ∈ ℤ} (sgn(m + 1/2) + sgn(1 - |w|))/2 · w^m` for `|w| ≠ 1`. With `w = z q^k` this turns the Appell function with the exponent `k²/2` into an absolutely convergent series over `ℤ²` with the form `k²/2 + km`. The rank of the walls is `1` before and after.

```lean
-- AppellExtension.lean
theorem appell_expansion {w : ℂ} (hw : ‖w‖ ≠ 1) :
    HasSum (fun m : ℤ => (((SignType.sign ((m : ℝ) + 1 / 2) : ℝ) +
      (SignType.sign (1 - ‖w‖) : ℝ)) / 2 : ℝ) * w ^ m) (1 - w)⁻¹

noncomputable def appellDatum (z : ℂ) : Datum (Fin 1) ℝ where
  lat := Submodule.span ℤ {(1 : ℝ)}
  isLattice := ⟨1, Basis.singleton (Fin 1) ℝ, by congr 1; ext x; simp⟩
  form := LinearMap.mul ℝ ℝ
  form_symm x y := by simp [mul_comm]
  form_nondeg x h := by simpa using h 1
  form_integral x hx y hy := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨m * n, by simp⟩
  neg := ⊤
  wall _ := LinearMap.id
  wall_rational _ x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨m, by simp⟩
  deco _ := .appell
  par _ := z
  level := 2
  level_pos := two_pos
  level_wall _ x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨2 * m, by push_cast; simp⟩

noncomputable def appellLift : Datum (Fin 2) (ℝ × ℝ) where
  lat := (lineDatum (fun _ : Fin 1 => 1) (fun _ => .sign) 0).sum
    (lineDatum (fun _ : Fin 1 => 1) (fun _ => .sign) 0) |>.lat
  isLattice := (lineDatum (fun _ : Fin 1 => 1) (fun _ => .sign) 0).sum
    (lineDatum (fun _ : Fin 1 => 1) (fun _ => .sign) 0) |>.isLattice
  form := (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) +
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) +
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)
  form_symm x y := by
    change x.1 * y.1 + x.1 * y.2 + x.2 * y.1 = y.1 * x.1 + y.1 * x.2 + y.2 * x.1
    ring
  form_nondeg x h := by
    have h1 : x.1 * 0 + x.1 * 1 + x.2 * 0 = 0 := h (0, 1)
    have h2 : x.1 * 1 + x.1 * 0 + x.2 * 1 = 0 := h (1, 0)
    exact Prod.ext (by simpa using h1) (by simp at h1 h2; simpa [h1] using h2)
  form_integral x hx y hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy.1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hy.2
    refine ⟨a * c + a * d + b * c, ?_⟩
    change x.1 * y.1 + x.1 * y.2 + x.2 * y.1 = _
    rw [← ha, ← hb, ← hc, ← hd]
    simp
  neg := Submodule.span ℝ {(1, -1)}
  wall := ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ]
  wall_rational i x hx := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    fin_cases i
    · exact ⟨a, by simp [← ha]⟩
    · exact ⟨b, by simp [← hb]⟩
  deco _ := .sign
  par _ := 0
  level := 2
  level_pos := two_pos
  level_wall i x hx := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    fin_cases i
    · exact ⟨2 * a, by push_cast; simp [← ha]⟩
    · exact ⟨2 * b, by push_cast; simp [← hb]⟩

theorem appell_double_series {τ u : ℂ} (hτ : 0 < τ.im) (hu : ∀ k : ℤ, k * τ.im + u.im ≠ 0)
    (v : ℝ × ℝ) :
    let K : ℝ × ℝ → ℂ := fun x => (((SignType.sign (x.2 + 1 / 2) : ℝ) +
      (SignType.sign (x.1 * τ.im + u.im) : ℝ)) / 2 : ℝ)
    let w : (ℝ × ℝ) × (ℝ × ℝ) := ((u.re, v.1 - u.re), (u.im, v.2 - u.im))
    (Summable fun x : ℤ × ℤ => ‖appellLift.termWith K τ w (x.1, x.2)‖) ∧
      (appellDatum (cexp (2 * Real.pi * I * u))).Converges 0 τ v ∧
      (appellDatum (cexp (2 * Real.pi * I * u))).broken 0 τ v =
        ∑' x : ℤ × ℤ, appellLift.termWith K τ w (x.1, x.2)

theorem appellLift_spec (z : ℂ) :
    (∀ x : ℝ × ℝ, appellLift.quad x = (appellDatum z).quad x.1 + x.1 * x.2) ∧
      appellLift.IsMaxNeg appellLift.neg ∧
      (appellDatum z).wallData.deff = 1 ∧ appellLift.wallData.deff = 1 ∧
      (∀ x : ℝ × ℝ, (appellDatum z).wall 0 x.1 = appellLift.form (0, 1) x) ∧
      appellLift.form (0, 1) (0, 1) = 0 ∧
      ¬ ∀ v ∈ (appellDatum z).neg, ((v, 0) : ℝ × ℝ) ∈ appellLift.neg
```

## Definition 3.1 (Ambient shadow tower)

`Sh^j(𝔇) = im(⋀^j ρ : ⋀^j E → ⋀^j V₋*)`, with `e_I ↦ L_{i_1}⁻ ∧ ⋯ ∧ L_{i_j}⁻`. It is `⋀^j S_𝔇`. The wedge of `j` covectors is nonzero exactly when they are linearly independent.

```lean
-- Tower.lean
noncomputable def WallData.Sh (j : ℕ) : Submodule ℝ (⋀[ℝ]^j (Dual ℝ V)) :=
  LinearMap.range (exteriorPower.map j D.rho)

theorem WallData.map_rho_wedge [DecidableEq ι] {j : ℕ} (I : Fin j → ι) :
    exteriorPower.map j D.rho (ιMulti ℝ j fun r => Pi.single (I r) 1) =
      ιMulti ℝ j (D.wall ∘ I)

theorem WallData.Sh_eq (j : ℕ) : D.Sh j = LinearMap.range (exteriorPower.map j D.S.subtype)

noncomputable def WallData.shEquiv (j : ℕ) : ⋀[ℝ]^j D.S ≃ₗ[ℝ] D.Sh j :=
  (LinearEquiv.ofInjective _ (exteriorPower.map_injective_field D.S.injective_subtype)).trans
    (LinearEquiv.ofEq _ _ (D.Sh_eq j).symm)

theorem WallData.Sh_eq_span (j : ℕ) :
    D.Sh j = Submodule.span ℝ (Set.range fun I : Fin j → ι => ιMulti ℝ j (D.wall ∘ I))

theorem WallData.finrank_Sh (j : ℕ) : finrank ℝ (D.Sh j) = D.deff.choose j

theorem wedge_ne_zero_iff {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {j : ℕ}
    (v : Fin j → W) : ιMulti K j v ≠ 0 ↔ LinearIndependent K v
```

## Proposition 3.2 (Support depth)

`max {j : Sh^j(𝔇) ≠ 0} = d_eff(𝔇)`, the largest number of walls that are independent after the restriction to `V₋`.

```lean
-- Tower.lean
theorem WallData.Sh_ne_bot_iff (j : ℕ) : D.Sh j ≠ ⊥ ↔ j ≤ D.deff

theorem WallData.support_depth : IsGreatest {j | D.Sh j ≠ ⊥} D.deff

theorem WallData.support_depth_walls :
    IsGreatest {j | ∃ I : Fin j → ι, LinearIndependent ℝ (D.wall ∘ I)} D.deff
```

## Definition 3.3 (Morphism of broken-lattice data)

A morphism `T : 𝔇 → 𝔇'` is a lattice map `Λ → Λ'` with `Q' ∘ T = Q`, `T(V₋) ⊆ V'₋` and `L'_j ∘ T₋ ∈ S_𝔇`, such that for each decoration `δ` the pullback along `T₋` maps the span of the `L'_j⁻` with `δ'_j = δ` into the span of the `L_i⁻` with `δ_i = δ`. The last condition is not part of `Datum.Hom`.

```lean
-- Datum.lean
theorem Datum.exists_unique_extension (D : Datum ι V) (t : D.lat →ₗ[ℤ] W) :
    ∃! T : V →ₗ[ℝ] W, ∀ x : D.lat, T x = t x

@[ext]
structure Datum.Hom (D : Datum ι V) (D' : Datum κ W) where
  /-- The map `T : V → V'`. -/
  toLin : V →ₗ[ℝ] W
  map_lat : ∀ x ∈ D.lat, toLin x ∈ D'.lat
  quad_eq : ∀ x ∈ D.lat, D'.quad (toLin x) = D.quad x
  map_neg : ∀ x ∈ D.neg, toLin x ∈ D'.neg
  pullback : ∀ j, (D'.wallData.wall j) ∘ₗ toLin.restrict map_neg ∈ D.wallData.S

structure AdmWall where
  /-- The number of walls. -/
  m : ℕ
  /-- The space `V = Λ ⊗ ℝ`. -/
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℝ V]
  /-- The datum. -/
  datum : Datum (Fin m) V
```

## Theorem 3.4 (Ambient shadow functor)

`𝔇 ↦ Sh^•(𝔇)` is a contravariant functor from `AdmWall` to graded real vector spaces, with the exterior pullback `⋀^j T₋*` on morphisms.

```lean
-- Datum.lean
def Datum.Hom.minusDual (T : D.Hom D') : Dual ℝ D'.neg →ₗ[ℝ] Dual ℝ D.neg := T.minus.dualMap

noncomputable def Datum.Hom.sh (T : D.Hom D') (j : ℕ) : D'.wallData.Sh j →ₗ[ℝ] D.wallData.Sh j :=
  (exteriorPower.map j T.minusDual).restrict fun _ h => T.map_Sh j h

theorem Datum.Hom.sh_coe (T : D.Hom D') (j : ℕ) (x : D'.wallData.Sh j) :
    (T.sh j x : ⋀[ℝ]^j (Dual ℝ D.neg)) = exteriorPower.map j T.minusDual x

theorem Datum.Hom.sh_id (D : Datum ι V) (j : ℕ) : (Datum.Hom.id D).sh j = LinearMap.id

theorem Datum.Hom.sh_comp (T : D'.Hom D'') (R : D.Hom D') (j : ℕ) :
    (T.comp R).sh j = R.sh j ∘ₗ T.sh j

noncomputable def shadowFunctor : AdmWallᵒᵖ ⥤ GradedObject ℕ (ModuleCat ℝ) where
  obj A j := ModuleCat.of ℝ (A.unop.datum.wallData.Sh j)
  map T j := ModuleCat.ofHom (Datum.Hom.sh T.unop j)
  map_id A := funext fun j => by
    change ModuleCat.ofHom (Datum.Hom.sh (Datum.Hom.id A.unop.datum) j) = _
    rw [Datum.Hom.sh_id]
    rfl
  map_comp T R := funext fun j => by
    change ModuleCat.ofHom (Datum.Hom.sh (Datum.Hom.comp T.unop R.unop) j) = _
    rw [Datum.Hom.sh_comp]
    rfl
```

## Proposition 4.1 (Correct exterior quotient)

`Sh^•(𝔇) ≅ ⋀E/𝓘_ρ`, where `𝓘_ρ` is the two-sided ideal generated by `ker ρ`. This ideal is in general not the Orlik–Solomon ideal.

```lean
-- Tower.lean
noncomputable def vectorIdeal (K : Type*) {E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (s : Set E) : Ideal (ExteriorAlgebra K E) :=
  (TwoSidedIdeal.span (ExteriorAlgebra.ι K '' s)).asIdeal

theorem ker_map_of_surjective {K E S : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    [AddCommGroup S] [Module K S] {f : E →ₗ[K] S} (hf : Function.Surjective f) :
    RingHom.ker (ExteriorAlgebra.map f) = vectorIdeal K (LinearMap.ker f : Set E)

noncomputable def WallData.rhoIdeal : Ideal (ExteriorAlgebra ℝ (ι → ℝ)) :=
  vectorIdeal ℝ (LinearMap.ker D.rho : Set (ι → ℝ))

theorem WallData.rhoIdeal_eq_ker : D.rhoIdeal = RingHom.ker (ExteriorAlgebra.map D.rho)

noncomputable def WallData.quotientEquiv :
    (ExteriorAlgebra ℝ (ι → ℝ) ⧸ D.rhoIdeal) ≃ₐ[ℝ] ExteriorAlgebra ℝ D.S :=
  (Ideal.quotientEquivAlgOfEq ℝ (by
    rw [ker_map_of_surjective D.rhoS_surjective, ker_rhoS]; rfl)).trans
  (Ideal.quotientKerAlgEquivOfSurjective
    (ExteriorAlgebra.map_surjective_iff.2 D.rhoS_surjective))

theorem WallData.quotientEquiv_mk (a : ExteriorAlgebra ℝ (ι → ℝ)) :
    D.quotientEquiv (Ideal.Quotient.mk _ a) = ExteriorAlgebra.map D.rhoS a

theorem WallData.quotientEquiv_graded (j : ℕ) :
    ((⋀[ℝ]^j (ι → ℝ)).map (Ideal.Quotient.mkₐ ℝ D.rhoIdeal).toLinearMap).map
        D.quotientEquiv.toLinearMap = ⋀[ℝ]^j D.S ∧
      (⋀[ℝ]^j D.S).map (ExteriorAlgebra.map D.S.subtype).toLinearMap =
        (D.Sh j).map (⋀[ℝ]^j (Dual ℝ V)).subtype
```

```lean
-- OrlikSolomon.lean
theorem rhoIdeal_ne_osIdeal : threeWalls.rhoIdeal ≠ osIdeal threeWalls.wall
```

## Non-example of Section 4 (OS does not descend)

For the covectors `(1,0), (0,1), (1,1)` on `ℝ²` the image of `∂e_{123}` under the Plücker map is `-e_1* ∧ e_2* ≠ 0`. So the Plücker map does not factor through the Orlik–Solomon algebra.

```lean
-- OrlikSolomon.lean
def IsCircuit (L : ι → W) {k : ℕ} (c : Fin (k + 1) → ι) : Prop :=
  Function.Injective c ∧ ¬ LinearIndependent ℝ (L ∘ c) ∧
    ∀ r : Fin (k + 1), LinearIndependent ℝ (L ∘ c ∘ r.succAbove)

noncomputable def circuitBoundary [DecidableEq ι] {k : ℕ} (c : Fin (k + 1) → ι) :
    ExteriorAlgebra ℝ (ι → ℝ) :=
  ∑ r : Fin (k + 1), (-1 : ℝ) ^ (r : ℕ) •
    ExteriorAlgebra.ιMulti ℝ k fun s => Pi.single (c (r.succAbove s)) 1

noncomputable def osIdeal [DecidableEq ι] (L : ι → W) : Ideal (ExteriorAlgebra ℝ (ι → ℝ)) :=
  (TwoSidedIdeal.span {x | ∃ (k : ℕ) (c : Fin (k + 1) → ι), IsCircuit L c ∧
    x = circuitBoundary c}).asIdeal

abbrev OS [DecidableEq ι] (L : ι → W) := ExteriorAlgebra ℝ (ι → ℝ) ⧸ osIdeal L

noncomputable def threeWalls : WallData (Fin 3) (Fin 2 → ℝ) :=
  ⟨fun i => planeForm (![1, 0, 1] i) (![0, 1, 1] i)⟩

theorem plucker_boundary :
    ExteriorAlgebra.map threeWalls.rho (circuitBoundary id) =
        -(ExteriorAlgebra.ι ℝ (planeForm 1 0) * ExteriorAlgebra.ι ℝ (planeForm 0 1)) ∧
      ExteriorAlgebra.map threeWalls.rho (circuitBoundary id) ≠ 0

theorem os_does_not_descend :
    ¬ ∃ φ : OS threeWalls.wall →ₗ[ℝ] ExteriorAlgebra ℝ (Dual ℝ (Fin 2 → ℝ)),
      ∀ a ∈ ⋀[ℝ]^2 (Fin 3 → ℝ),
        φ (Ideal.Quotient.mk _ a) = ExteriorAlgebra.map threeWalls.rho a
```

## Definition 4.2 and Example 4.3 (OS–shadow gap)

The gap in degree `j` is `dim OS^j(𝓛) - dim Sh^j(𝔇)`, where `𝓛 = (L_1, …, L_m)` are the walls on `V` and the shadow is formed on `V₋`. For the four walls `(1,0), (0,1), (1,1), (1,-1)` on `V₋ = V = ℝ²` the dimensions are `1, 4, 3` and `1, 2, 1`, and the gaps are `0, 2, 2`.

```lean
-- OrlikSolomon.lean
noncomputable def osMap [DecidableEq ι] (L : ι → W) (j : ℕ) : ⋀[ℝ]^j (ι → ℝ) →ₗ[ℝ] OS L :=
  (Ideal.Quotient.mkₐ ℝ (osIdeal L)).toLinearMap ∘ₗ (⋀[ℝ]^j (ι → ℝ)).subtype

noncomputable def osPiece [DecidableEq ι] (L : ι → W) (j : ℕ) : Submodule ℝ (OS L) :=
  LinearMap.range (osMap L j)

noncomputable def Datum.osGap {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Datum (Fin n) V) (j : ℕ) : ℤ :=
  finrank ℝ (osPiece D.wall j) - finrank ℝ (D.wallData.Sh j)

noncomputable def osGap {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (D : WallData (Fin n) V)
    (j : ℕ) : ℤ := finrank ℝ (osPiece D.wall j) - finrank ℝ (D.Sh j)

theorem Datum.osGap_of_neg_eq_top {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Datum (Fin n) V) (h : D.neg = ⊤) (j : ℕ) :
    D.osGap j = CompletionMachine.osGap ⟨D.wall⟩ j

noncomputable def fourWalls : WallData (Fin 4) (Fin 2 → ℝ) :=
  ⟨fun i => planeForm (![1, 0, 1, 1] i) (![0, 1, 1, -1] i)⟩

theorem fourWalls_deff : fourWalls.deff = 2

theorem fourWalls_ambient :
    finrank ℝ (fourWalls.Sh 0) = 1 ∧ finrank ℝ (fourWalls.Sh 1) = 2 ∧
      finrank ℝ (fourWalls.Sh 2) = 1 ∧ ∀ j, 2 < j → finrank ℝ (fourWalls.Sh j) = 0

theorem fourWalls_os :
    finrank ℝ (osPiece fourWalls.wall 0) = 1 ∧ finrank ℝ (osPiece fourWalls.wall 1) = 4 ∧
      finrank ℝ (osPiece fourWalls.wall 2) = 3 ∧
      ∀ j, 2 < j → finrank ℝ (osPiece fourWalls.wall j) = 0

theorem fourWalls_gap : osGap fourWalls 0 = 0 ∧ osGap fourWalls 1 = 2 ∧ osGap fourWalls 2 = 2
```

## Remark 4.4 (Conditional OS functoriality)

If the pullback of covectors `T* : (V')* → V*` along `T : 𝔇 → 𝔇'` sends each wall `L'_j` to one wall `L_{σ(j)}`, or to zero, then there is a graded algebra map `OS(𝔇') → OS(𝔇)` with `e_j ↦ e_{σ(j)}`, or `e_j ↦ 0`. The walls that are sent to zero must not be zero themselves.

```lean
-- OSFunctor.lean
structure IsAtomMap (L : ι → W) (L' : κ → W') (φ : W' →ₗ[ℝ] W) (σ : κ → Option ι) : Prop where
  map_some : ∀ j i, σ j = some i → φ (L' j) = L i
  map_none : ∀ j, σ j = none → φ (L' j) = 0
  ne_zero : ∀ j, σ j = none → L' j ≠ 0

theorem wedge_mem_osIdeal [Finite ι] {L : ι → W} {k : ℕ} (c : Fin (k + 1) → ι)
    (h : ¬ LinearIndependent ℝ (L ∘ c)) :
    ExteriorAlgebra.ιMulti ℝ (k + 1) (fun s => (Pi.single (c s) 1 : ι → ℝ)) ∈ osIdeal L ∧
      circuitBoundary c ∈ osIdeal L

theorem map_circuitBoundary_mem [Finite ι] {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W}
    {σ : κ → Option ι} (h : IsAtomMap L L' φ σ) {k : ℕ} {c : Fin (k + 1) → κ}
    (hc : IsCircuit L' c) :
    ExteriorAlgebra.map (atomLin σ) (circuitBoundary c) ∈ osIdeal L

noncomputable def osInduced {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W} {σ : κ → Option ι}
    (h : IsAtomMap L L' φ σ) : OS L' →ₐ[ℝ] OS L :=
  Ideal.Quotient.liftₐ (osIdeal L')
    ((Ideal.Quotient.mkₐ ℝ (osIdeal L)).comp (ExteriorAlgebra.map (atomLin σ))) fun _ hx =>
      osIdeal_le_ker _ (fun _ _ hc => Ideal.Quotient.eq_zero_iff_mem.2
        (map_circuitBoundary_mem h hc)) hx

theorem osInduced_gen {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W} {σ : κ → Option ι}
    (h : IsAtomMap L L' φ σ) (j : κ) :
    (∀ i, σ j = some i → osInduced h (osGen L' j) = osGen L i) ∧
      (σ j = none → osInduced h (osGen L' j) = 0)

theorem osInduced_graded {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W} {σ : κ → Option ι}
    (h : IsAtomMap L L' φ σ) (j : ℕ) {x : OS L'} (hx : x ∈ osPiece L' j) :
    osInduced h x ∈ osPiece L j

theorem osInduced_id (L : ι → W) : osInduced (IsAtomMap.id L) = AlgHom.id ℝ (OS L)

theorem osInduced_comp {L : ι → W} {L' : κ → W'} {L'' : ν → W''} {φ : W' →ₗ[ℝ] W}
    {φ' : W'' →ₗ[ℝ] W'} {σ : κ → Option ι} {σ' : ν → Option κ} (h : IsAtomMap L L' φ σ)
    (h' : IsAtomMap L' L'' φ' σ') :
    osInduced (h.comp h') = (osInduced h).comp (osInduced h')

theorem Datum.Hom.exists_osInduced {ι κ V W : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    [DecidableEq κ] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {D : Datum ι V}
    {D' : Datum κ W} (T : D.Hom D') {σ : κ → Option ι}
    (h : IsAtomMap D.wall D'.wall T.toLin.dualMap σ) :
    ∃ Φ : OS D'.wall →ₐ[ℝ] OS D.wall,
      (∀ j i, σ j = some i → Φ (osGen D'.wall j) = osGen D.wall i) ∧
      (∀ j, σ j = none → Φ (osGen D'.wall j) = 0) ∧
      ∀ n, ∀ x ∈ osPiece D'.wall n, Φ x ∈ osPiece D.wall n

theorem os_zero_wall :
    let L : Fin 1 → Dual ℝ ℝ := fun _ => LinearMap.id
    let L' : Fin 1 → Dual ℝ ℝ := fun _ => 0
    (∀ j, (LinearMap.id : Dual ℝ ℝ →ₗ[ℝ] Dual ℝ ℝ) (L' j) = 0) ∧ Subsingleton (OS L') ∧
      Nontrivial (OS L) ∧ IsEmpty (OS L' →ₐ[ℝ] OS L)
```

## Section 5.1, the dressed exterior boundary

`∂ e_I = ∑_r (-1)^{r-1} κ_{i_r,I} e_{I∖i_r}`. If `κ_{i,I} κ_{j,I∖i} = κ_{j,I} κ_{i,I∖j}`, then `∂² = 0`. With all `κ = 1`, `∂` is the contraction with `e_i ↦ 1`, `x ↦ e_1 ∧ x` is a contracting homotopy, and the complex is acyclic for `m ≥ 1`.

```lean
-- LoweringComplex.lean
noncomputable def basisWedge (I : Finset (Fin m)) : ExteriorAlgebra ℝ (Fin m → ℝ) :=
  (Pi.basisFun ℝ (Fin m)).ExteriorAlgebra I

noncomputable def dressedBoundary (κ : Fin m → Finset (Fin m) → ℝ) :
    ExteriorAlgebra ℝ (Fin m → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin m → ℝ) :=
  (Pi.basisFun ℝ (Fin m)).ExteriorAlgebra.constr ℝ fun I =>
    ∑ i ∈ I, ((-1 : ℝ) ^ before I i * κ i I) • basisWedge (I.erase i)

lemma dressedBoundary_basisWedge (κ : Fin m → Finset (Fin m) → ℝ) (I : Finset (Fin m)) :
    dressedBoundary κ (basisWedge I) =
      ∑ i ∈ I, ((-1 : ℝ) ^ before I i * κ i I) • basisWedge (I.erase i)

theorem dressedBoundary_mem (κ : Fin m → Finset (Fin m) → ℝ) {j : ℕ}
    {x : ExteriorAlgebra ℝ (Fin m → ℝ)} (hx : x ∈ ⋀[ℝ]^(j + 1) (Fin m → ℝ)) :
    dressedBoundary κ x ∈ ⋀[ℝ]^j (Fin m → ℝ)

def Coherent (κ : Fin m → Finset (Fin m) → ℝ) : Prop :=
  ∀ I, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → κ i I * κ j (I.erase i) = κ j I * κ i (I.erase j)

theorem dressedBoundary_sq {κ : Fin m → Finset (Fin m) → ℝ} (hκ : Coherent κ) :
    dressedBoundary κ ∘ₗ dressedBoundary κ = 0

theorem dressedBoundary_one :
    dressedBoundary (fun (_ : Fin m) _ => 1) = contract (sumForm (Fin m))

theorem dressedBoundary_homotopy (x : ExteriorAlgebra ℝ (Fin (m + 1) → ℝ)) :
    dressedBoundary (fun _ _ => 1) (ExteriorAlgebra.ι ℝ (Pi.single 0 1) * x) +
      ExteriorAlgebra.ι ℝ (Pi.single 0 1) * dressedBoundary (fun _ _ => 1) x = x

theorem dressedBoundary_acyclic {j : ℕ} {x : ExteriorAlgebra ℝ (Fin (m + 1) → ℝ)}
    (hx : x ∈ ⋀[ℝ]^j (Fin (m + 1) → ℝ)) (h : dressedBoundary (fun _ _ => 1) x = 0) :
    ∃ y ∈ ⋀[ℝ]^(j + 1) (Fin (m + 1) → ℝ), dressedBoundary (fun _ _ => 1) y = x
```

## Proposition 6.2(1) (Lambert / Bessel–Voronoi face)

For `0 < θ < 1` and a test function `Φ` that is the restriction of a Schwartz function, the pairing `∑_{m,n ≥ 1} sin(2πnθ) Φ(mn/X)` is the residue term `πX(1/2 - θ)Φ̂(1) - (1/4)cot(πθ)Φ(0)` plus `(X/2) ∑_{m ≥ 1} ∑_{r ≥ 0} [(𝒲Φ)(Xm(r+θ)) - (𝒲Φ)(Xm(r+1-θ))]`. This is `TwoApparatuses.voronoi` in the form of Section 11.2. `Φ̂(1)` is `mellin Φ 1`, `𝒲` is `weylHankel`, and the sums converge absolutely. By `lambert_residues` the two terms of the residue map in Definition 6.1 are the residues at `s = 1` and `s = 0`. For the sharp cutoff `Φ = 1_(0,1]` the kernel (`𝒲Φ(t) = J₁(4π√t)/√t`) and two smoothed forms of Ramanujan's identity are proved. The identity itself, with the double sum in the order `mn → ∞`, is not.

```lean
-- LambertFace.lean
theorem lambert_voronoi (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) {Φ : ℝ → ℂ}
    (hΦ : IsMellinSchwartz Φ) {Φ0 : ℂ} (hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 Φ0)) :
    Summable (fun p : ℕ+ × ℕ+ => (Real.sin (2 * π * p.2 * θ) : ℂ) * Φ (p.1 * p.2 / X)) ∧
    Summable (fun p : ℕ+ × ℕ => weylHankel Φ (X * (p.1 * (p.2 + θ))) -
      weylHankel Φ (X * (p.1 * (p.2 + 1 - θ)))) ∧
    ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * Φ (p.1 * p.2 / X) =
      π * X * (1 / 2 - θ) * mellin Φ 1 - 1 / 4 * Real.cot (π * θ) * Φ0 +
        X / 2 * ∑' m : ℕ+, ∑' r : ℕ, (weylHankel Φ (X * (m * (r + θ))) -
          weylHankel Φ (X * (m * (r + 1 - θ))))

theorem lambert_voronoi_schwartz (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) (φ : 𝓢(ℝ, ℂ)) :
    ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * φ (p.1 * p.2 / X) =
      π * X * (1 / 2 - θ) * (∫ t in Ioi (0 : ℝ), φ t) - 1 / 4 * Real.cot (π * θ) * φ 0 +
        X / 2 * ∑' m : ℕ+, ∑' r : ℕ, (weylHankel φ (X * (m * (r + θ))) -
          weylHankel φ (X * (m * (r + 1 - θ))))

theorem lambert_residues (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) {Φ : ℝ → ℂ}
    (hΦ : IsMellinSchwartz Φ) {Φ0 : ℂ} (hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 Φ0)) : ∃ M : ℂ → ℂ,
    (∀ s : ℂ, 0 < s.re → M s = mellin Φ s) ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => Real.sin (2 * π * θ * n) / (n : ℂ) ^ s) (sinZeta θ s)) ∧
    (∀ s : ℂ, -1 < s.re → s ≠ 0 → s ≠ 1 →
      DifferentiableAt ℂ (fun s => M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s) s) ∧
    Tendsto (fun s => (s - 1) * (M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s)) (𝓝[≠] 1)
      (𝓝 (π * X * (1 / 2 - θ) * mellin Φ 1)) ∧
    Tendsto (fun s => (s - 0) * (M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s)) (𝓝[≠] 0)
      (𝓝 (-(1 / 4 * Real.cot (π * θ) * Φ0)))

theorem lambert_cutoff_kernel {t : ℝ} (ht : 0 < t) :
    weylHankel ((Ioc 0 1).indicator 1) t = J1 (4 * π * √t) / √t

theorem ramanujan_bessel_distribution (h0 : 0 < θ) (h1 : θ < 1) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Summable (fun p : ℕ+ × ℕ => ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x) ∧
    ∫ x in Ioi (0 : ℝ), φ x * lambertSum θ x =
      (∫ x in Ioi (0 : ℝ), φ x * (π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) : ℝ)) +
        ∑' p : ℕ+ × ℕ, ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x

theorem ramanujan_bessel_mean (h0 : 0 < θ) (h1 : θ < 1) {x : ℝ} (hx : 0 < x) : ∃ δ : ℝ, 0 < δ ∧
    ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ t, δ ≤ |t| → ρ t = 0) → (∀ t, ρ (-t) = ρ t) →
      ∫ t, ρ t = 1 →
        Summable (fun p : ℕ+ × ℕ => ∫ t, ρ t * entryTerm θ p (x + t)) ∧
        lambertSum θ x = π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) +
          ∑' p : ℕ+ × ℕ, ∫ t, ρ t * entryTerm θ p (x + t)
```

## Proposition 6.2(2) (Appell / Mordell face)

For `Im τ > 0` and `u`, `v` off the lattice `ℤτ + ℤ`: `(1/√(-iτ)) e^{πi(u-v)²/τ} μ(u/τ, v/τ; -1/τ) + μ(u, v; τ) = (1/2i) h(u - v; τ)`.

`μ` is `appellMu`, the sum (25) with `ϑ(v; τ) = ∑_{ν ∈ ℤ+1/2} e^{πiν²τ + 2πiν(v+1/2)}` (`zwegersTheta`), and `h` is `TwoApparatuses.mordell`. The square root is the principal branch. `zwegersTheta_ne_zero` says that `ϑ(v; τ) ≠ 0` for `v` off the lattice. The proof is that of Zwegers: the difference of the two sides, multiplied by `ϑ(u - v; τ)`, is an entire function of `u` with the periods `1` and `τ`.

```lean
-- LatticeTheta.lean
def periodLattice (τ : ℂ) : Set ℂ := {u | ∃ m n : ℤ, u = m + n * τ}

noncomputable def zwegersTheta (v τ : ℂ) : ℂ :=
  ∑' n : ℤ, cexp (π * I * (n + 1 / 2) ^ 2 * τ + 2 * π * I * (n + 1 / 2) * (v + 1 / 2))

theorem elliptic_const {τ : ℂ} (hτ : 0 < τ.im) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (h1 : ∀ u, E (u + 1) = E u) (h2 : ∀ u, E (u + τ) = E u) (u w : ℂ) : E u = E w

theorem elliptic_const_of_tendsto {τ : ℂ} (hτ : 0 < τ.im) {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E (periodLattice τ)ᶜ)
    (h1 : ∀ u ∉ periodLattice τ, E (u + 1) = E u)
    (h2 : ∀ u ∉ periodLattice τ, E (u + τ) = E u)
    (h0 : Tendsto (fun u => u * E u) (𝓝[≠] 0) (𝓝 0)) {u w : ℂ}
    (hu : u ∉ periodLattice τ) (hw : w ∉ periodLattice τ) : E u = E w

theorem zwegersTheta_eq (v τ : ℂ) : zwegersTheta v τ =
    cexp (π * I * τ / 4 + π * I * (v + 1 / 2)) * jacobiTheta₂ (v + 1 / 2 + τ / 2) τ

theorem zwegersTheta_add_one (v τ : ℂ) : zwegersTheta (v + 1) τ = -zwegersTheta v τ

theorem zwegersTheta_add_tau (v τ : ℂ) :
    zwegersTheta (v + τ) τ = -cexp (-π * I * τ - 2 * π * I * v) * zwegersTheta v τ

theorem zwegersTheta_neg (v τ : ℂ) : zwegersTheta (-v) τ = -zwegersTheta v τ

theorem zwegersTheta_inv (v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zwegersTheta (v / τ) (-1 / τ) =
      -I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * v ^ 2 / τ) * zwegersTheta v τ

theorem quasiElliptic_eq_zero {τ w : ℂ} (hτ : 0 < τ.im) (hw : w ∉ periodLattice τ) {G : ℂ → ℂ}
    {c : ℂ} (hG : DifferentiableOn ℂ G (periodLattice τ)ᶜ)
    (h1 : ∀ u ∉ periodLattice τ, G (u + 1) = -G u)
    (h2 : ∀ u ∉ periodLattice τ,
      G (u + τ) = -cexp (2 * π * I * (u - w) + π * I * τ) * G u)
    (h0 : Tendsto (fun u => u * G u) (𝓝[≠] 0) (𝓝 c)) (hc : c * zwegersTheta w τ = 0)
    {u : ℂ} (hu : u ∉ periodLattice τ) : G u = 0
```

```lean
-- MordellIntegral.lean
theorem mordell_add_one (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordell z τ + mordell (z + 1) τ =
      2 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (z + 1 / 2) ^ 2 / τ)

theorem mordell_inv (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordell z τ =
      1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * mordell (z / τ) (-1 / τ)

theorem mordell_add_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordell z τ + cexp (-(2 * π * I * z) - π * I * τ) * mordell (z + τ) τ =
      2 * cexp (-(π * I * z) - π * I * τ / 4)

theorem differentiable_mordell {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ fun z => mordell z τ
```

```lean
-- AppellSum.lean
noncomputable def appellTerm (u v τ : ℂ) (n : ℤ) : ℂ :=
  (-1) ^ n * cexp (π * I * (n ^ 2 + n) * τ + 2 * π * I * n * v) /
    (1 - cexp (2 * π * I * n * τ + 2 * π * I * u))

noncomputable def appellSum (u v τ : ℂ) : ℂ := cexp (π * I * u) * ∑' n : ℤ, appellTerm u v τ n

noncomputable def appellMu (u v τ : ℂ) : ℂ := appellSum u v τ / zwegersTheta v τ

theorem differentiableOn_appellSum {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    DifferentiableOn ℂ (fun u => appellSum u v τ) (periodLattice τ)ᶜ

theorem appellSum_add_one (u v τ : ℂ) : appellSum (u + 1) v τ = -appellSum u v τ

theorem appellSum_add_tau {τ u : ℂ} (hτ : 0 < τ.im) (hu : u ∉ periodLattice τ) (v : ℂ) :
    appellSum u v τ + cexp (-(2 * π * I * (u - v)) - π * I * τ) * appellSum (u + τ) v τ =
      -I * cexp (-(π * I * (u - v)) - π * I * τ / 4) * zwegersTheta v τ

theorem tendsto_mul_appellSum {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    Tendsto (fun u => u * appellSum u v τ) (𝓝[≠] 0) (𝓝 (-(2 * π * I)⁻¹))
```

```lean
-- AppellMordell.lean
theorem zwegersTheta_ne_zero {τ v : ℂ} (hτ : 0 < τ.im) (hv : v ∉ periodLattice τ) :
    zwegersTheta v τ ≠ 0

theorem appellMu_add_one (u v τ : ℂ) : appellMu (u + 1) v τ = -appellMu u v τ

theorem appellMu_add_tau {τ u v : ℂ} (hτ : 0 < τ.im) (hu : u ∉ periodLattice τ)
    (hv : v ∉ periodLattice τ) :
    appellMu u v τ + cexp (-(2 * π * I * (u - v)) - π * I * τ) * appellMu (u + τ) v τ =
      -I * cexp (-(π * I * (u - v)) - π * I * τ / 4)

theorem tendsto_mul_appellMu {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    Tendsto (fun u => u * appellMu u v τ) (𝓝[≠] 0)
      (𝓝 (-(2 * π * I)⁻¹ / zwegersTheta v τ))

theorem appell_mordell {τ u v : ℂ} (hτ : 0 < τ.im) (hu : u ∉ periodLattice τ)
    (hv : v ∉ periodLattice τ) :
    1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (u - v) ^ 2 / τ) *
        appellMu (u / τ) (v / τ) (-1 / τ) + appellMu u v τ =
      1 / (2 * I) * mordell (u - v) τ
```

## Proposition 6.2(4) (Sign / false theta face), the Eichler integral and the radial limits

`F_{j,N}(τ) = ∑_{n ≡ j (2N)} sgn(n) q^{n²/4N}` is the holomorphic Eichler integral of the unary theta function `Θ_{j,N}(τ) = ∑_{n ≡ j (2N)} n q^{n²/4N}` of weight `3/2`: `F_{j,N}(τ) = (i^{-1/2}/√(2N)) ∫_0^∞ Θ_{j,N}(τ + it)(it)^{-1/2} i dt`, for every integer `j` and every `N ≥ 1`. This is Lemma 11.1 after `τ ↦ τ/4N`. `F_{j,N}` has a limit at every rational point, inside every sector.

The transformation law under `SL₂(ℤ)` and the quantum modularity are quoted in the paper and not proved here.

```lean
-- FalseTheta.lean
noncomputable def falseChar (j : ℤ) (N : ℕ) (n : ℤ) : ℂ :=
  (if (2 * N : ℤ) ∣ n - j then 1 else 0) - (if (2 * N : ℤ) ∣ n + j then 1 else 0)

noncomputable def falseTheta (j : ℤ) (N : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, if (2 * N : ℤ) ∣ n - j then (n.sign : ℂ) * qSq n (τ / (4 * N)) else 0

noncomputable def unaryFalse (j : ℤ) (N : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, if (2 * N : ℤ) ∣ n - j then (n : ℂ) * qSq n (τ / (4 * N)) else 0

theorem falseTheta_eq_halfLattice {τ : ℂ} (hτ : 0 < (τ / (4 * N)).im) :
    falseTheta j N τ = halfLattice (falseChar j N) (τ / (4 * N))

theorem unaryTheta_falseChar {τ : ℂ} (hτ : 0 < (τ / (4 * N)).im) :
    unaryTheta (falseChar j N) (τ / (4 * N)) = 2 * unaryFalse j N τ

theorem falseTheta_eq_eichler (j : ℤ) {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) :
    falseTheta j N τ = I ^ (-(1 / 2) : ℂ) / (√(2 * N) : ℝ) *
      ∫ t in Ioi (0 : ℝ), unaryFalse j N (τ + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I

theorem falseTheta_radial (j : ℤ) {N : ℕ} (hN : 0 < N) (x : ℚ) (M : ℝ) :
    Tendsto (falseTheta j N) (𝓝[sectorNear M x] ((x : ℝ) : ℂ))
      (𝓝 (-(1 / (((x / (4 * N)).den * (2 * N) : ℕ) : ℂ)) *
        ∑ r ∈ range ((x / (4 * N)).den * (2 * N)), ((r : ℂ) + 1) *
          (falseChar j N (r + 1) * qSq (r + 1) ((x / (4 * N) : ℚ) : ℝ))))
```

## Lemma 7.1 (Defect cocycle identity)

`D_{gh}(F) = D_g(F)|h + D_h(F)` for `D_g(F) = F|g - F`. So `g ↦ D_g(F)` is a `1`-cocycle.

```lean
-- Cohomology.lean
def defect (F : M) (g : G) : M := op g • F - F

def IsCocycle (c : G → M) : Prop := ∀ g h, c (g * h) = op h • c g + c h

theorem defect_mul (F : M) (g h : G) : defect F (g * h) = op h • defect F g + defect F h

theorem defect_isCocycle (F : M) : IsCocycle (G := G) (defect F)
```

## Definition 7.2 (Coefficient module)

A `G`-stable subspace `𝔐` that contains `D_g(F)` for every `g`. The span of the defects is the smallest one.

```lean
-- Cohomology.lean
structure IsCoefficientModule (G : Type*) {K M : Type*} [Group G] [CommRing K] [AddCommGroup M]
    [Module K M] [DistribMulAction Gᵐᵒᵖ M] (N : Submodule K M) (F : M) : Prop where
  stable : ∀ g : G, ∀ a ∈ N, op g • a ∈ N
  defect_mem : ∀ g : G, defect F g ∈ N

theorem isCoefficientModule_span [SMulCommClass Gᵐᵒᵖ K M] (F : M) :
    IsCoefficientModule G (Submodule.span K (Set.range (defect (G := G) F))) F

theorem span_defect_le {N : Submodule K M} {F : M} (hN : IsCoefficientModule G N F) :
    Submodule.span K (Set.range (defect (G := G) F)) ≤ N
```

## Theorem 7.3 (Lax completion cocycle theorem), (1) and (2)

(1) `D(F) ∈ Z¹(G, 𝔐)`. (2) `A ∈ 𝔐` is a completion, `D(A) = -D(F)`, exactly when `F + A` is invariant.

```lean
-- Cohomology.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
def Z1 (N : Submodule K M) : Submodule K (G → M) where
  carrier := {c | IsCocycle c ∧ ∀ g, c g ∈ N}
  add_mem' {a b} ha hb := by
    refine ⟨fun g h => ?_, fun g => add_mem (ha.2 g) (hb.2 g)⟩
    simp only [Pi.add_apply, ha.1 g h, hb.1 g h, smul_add]; abel
  zero_mem' := ⟨fun g h => by simp, fun g => zero_mem _⟩
  smul_mem' t a ha := by
    refine ⟨fun g h => ?_, fun g => Submodule.smul_mem _ _ (ha.2 g)⟩
    simp only [Pi.smul_apply, ha.1 g h, smul_add, smul_comm (op h) t]

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem defect_mem_Z1 {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    defect F ∈ Z1 G N

def Comp (N : Submodule K M) (F : M) : Set M := {A | A ∈ N ∧ ∀ g : G, defect A g = -defect F g}

theorem mem_Comp_iff {N : Submodule K M} {F A : M} :
    A ∈ Comp G N F ↔ A ∈ N ∧ ∀ g : G, op g • (F + A) = F + A
```

## Theorem 7.3(1), the values for the half-lattice face

For `F = P_χ` and `G = Γ₀(4f²)`, with `c ≠ 0` and `Re(cτ+d) ≠ 0`: `D_γ(P_χ)(τ) = (ε-1) P_χ(τ) - ε C I_γ(τ)`, `ε = sgn Re(cτ+d)`. `C` and `I_γ` are those of Lemma 11.2.

```lean
-- EichlerDefect.lean
-- assumes [NeZero f]
theorem defect_halfProj (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : (cocyc g.1 τ).re ≠ 0) :
    defect (halfProj χ) g τ = ((Real.sign (cocyc g.1 τ).re : ℂ) - 1) * halfProj χ τ -
      Real.sign (cocyc g.1 τ).re * eichlerC * periodInt χ g.1 τ
```

## Theorem 7.3(3)(a) (Appell face), reduced to the laws of `R`

Suppose that at `w = u - v` a function `R` satisfies `R(w+1) = -R(w)`, `R(w) + e^{-2πiw-πiτ}R(w+τ) = 2e^{-πiw-πiτ/4}` and `(1/√(-iτ)) e^{πiw²/τ} R(w/τ; -1/τ) + R(w; τ) = h(w; τ)`. Then `μ̂ = μ + (i/2)R(u - v; τ)` has no defect under `u ↦ u+1`, `u ↦ u+τ` and `τ ↦ -1/τ`.

The hypotheses are Zwegers's Propositions 1.9 and 1.10 for his function `R`. The library does not construct `R`, so this is a reduction of (a) and not a proof.

```lean
-- AppellMordell.lean
theorem appell_completion_of_defect {R : ℂ → ℂ → ℂ} {τ u v : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ periodLattice τ) (hv : v ∉ periodLattice τ)
    (hR1 : R (u - v + 1) τ = -R (u - v) τ)
    (hR2 : R (u - v) τ + cexp (-(2 * π * I * (u - v)) - π * I * τ) * R (u - v + τ) τ =
      2 * cexp (-(π * I * (u - v)) - π * I * τ / 4))
    (hR3 : 1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (u - v) ^ 2 / τ) *
      R ((u - v) / τ) (-1 / τ) + R (u - v) τ = mordell (u - v) τ) :
    appellMu (u + 1) v τ + I / 2 * R (u + 1 - v) τ = -(appellMu u v τ + I / 2 * R (u - v) τ) ∧
      appellMu (u + τ) v τ + I / 2 * R (u + τ - v) τ =
        -cexp (2 * π * I * (u - v) + π * I * τ) * (appellMu u v τ + I / 2 * R (u - v) τ) ∧
      appellMu (u / τ) (v / τ) (-1 / τ) + I / 2 * R (u / τ - v / τ) (-1 / τ) =
        -(-I * τ) ^ (1 / 2 : ℂ) * cexp (-(π * I * (u - v) ^ 2 / τ)) *
          (appellMu u v τ + I / 2 * R (u - v) τ)
```

## Theorem 7.5 (Defect obstruction class), and the remark after it

Equivalent: (i) a completion exists in `𝔐`; (ii) `D(F)` is a coboundary with values in `𝔐`; (iii) `[D(F)] = 0` in `H¹(G, 𝔐)`; (iv) `F ∈ 𝔐 + 𝓕^G`. The remark: the class is zero if `F ∈ 𝔐`, and what happens if `-I` acts as `-1`.

```lean
-- Cohomology.lean
def invariants (G : Type*) {K M : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
    [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M] (N : Submodule K M) : Submodule K M where
  carrier := {b | b ∈ N ∧ ∀ g : G, op g • b = b}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun g => by rw [smul_add, ha.2, hb.2]⟩
  zero_mem' := ⟨zero_mem _, fun g => smul_zero _⟩
  smul_mem' t _ ha := ⟨Submodule.smul_mem _ _ ha.1, fun g => by rw [smul_comm, ha.2]⟩

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
def B1 (N : Submodule K M) : Submodule K (G → M) where
  carrier := {c | ∃ b ∈ N, c = defect b}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, funext fun g => (defect_add a b g).symm⟩
  zero_mem' := ⟨0, zero_mem _, funext fun g => (defect_zero g).symm⟩
  smul_mem' := by
    rintro t _ ⟨a, ha, rfl⟩
    exact ⟨t • a, Submodule.smul_mem _ _ ha, funext fun g => (defect_smul t a g).symm⟩

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem B1_le_Z1 {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N) : B1 G N ≤ Z1 G N

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
abbrev H1 (N : Submodule K M) := Z1 G N ⧸ (B1 G N).submoduleOf (Z1 G N)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
def defClass {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) : H1 G N :=
  Submodule.Quotient.mk ⟨defect F, defect_mem_Z1 hF⟩

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem obstruction_tfae {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    List.TFAE [∃ A ∈ N, ∀ g : G, op g • (F + A) = F + A,
      defect F ∈ B1 G N,
      defClass hF = 0,
      F ∈ N ⊔ invariants G (⊤ : Submodule K M)]

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem nonempty_Comp_iff {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    (Comp G N F).Nonempty ↔ defClass hF = 0

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem defClass_eq_zero_of_mem {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F)
    (h : F ∈ N) : -F ∈ Comp G N F ∧ F + -F = 0 ∧ defClass hF = 0

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem of_neg_one_mem [Invertible (2 : K)] {ε : G} (hε : ∀ a : M, op ε • a = -a) (F : M) :
    defect F ε = -((2 : K) • F) ∧
      (∀ N : Submodule K M, IsCoefficientModule G N F → F ∈ N) ∧
      invariants G (⊤ : Submodule K M) = ⊥
```

## Theorem 7.6 (Completion torsor)

If the class vanishes, the set of completions is a torsor under `H⁰(G, 𝔐) = 𝔐^G`.

```lean
-- Cohomology.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
@[instance_reducible]
def compTorsor {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F)
    (h0 : defClass hF = 0) : AddTorsor (invariants G N) (Comp G N F) where
  vadd B A := ⟨A.1 + B.1, add_mem A.2.1 B.2.1, fun g => by
    rw [defect_add, A.2.2 g, defect_eq_zero_iff.2 (B.2.2 g), add_zero]⟩
  zero_vadd A := Subtype.ext (add_zero A.1)
  add_vadd B B' A := Subtype.ext (show A.1 + (B.1 + B'.1) = A.1 + B'.1 + B.1 by abel)
  vsub A A' := ⟨A.1 - A'.1, sub_mem A.2.1 A'.2.1, fun g => by
    rw [← defect_eq_zero_iff, defect_sub, A.2.2 g, A'.2.2 g, sub_self]⟩
  nonempty := ((nonempty_Comp_iff hF).2 h0).to_subtype
  vsub_vadd' A A' := Subtype.ext (show A'.1 + (A.1 - A'.1) = A.1 by abel)
  vadd_vsub' B A := Subtype.ext (show A.1 + B.1 - A.1 = B.1 by abel)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem Comp_torsor {N : Submodule K M} {F : M} :
    (∀ A ∈ Comp G N F, ∀ B ∈ invariants G N, A + B ∈ Comp G N F) ∧
      ∀ A ∈ Comp G N F, ∀ A' ∈ Comp G N F, ∃! B, B ∈ invariants G N ∧ A' = A + B
```

## Remark 7.7 (The trichotomy), the three cases occur

Relative to a coefficient module: `F` is invariant; or `F` is not invariant and the class vanishes; or the class does not vanish.

```lean
-- Enlargement.lean
theorem trichotomy_cases :
    (defect (G := Multiplicative ℤ) lineOne = 0) ∧ (defect (G := Multiplicative ℤ) lineId ≠ 0) ∧
      (∃ h : IsCoefficientModule (Multiplicative ℤ) floorMod lineId, defClass h = 0) ∧
      ∃ h : IsCoefficientModule (Multiplicative ℤ) constMod lineId, defClass h ≠ 0
```

## Theorem 7.8 (Functoriality in the coefficient module)

For `𝔐 ⊆ 𝔑` the map `H¹(G, 𝔐) → H¹(G, 𝔑)` sends `[D(F)]_𝔐` to `[D(F)]_𝔑`. So `[D(F)]_𝔐 = 0` implies `[D(F)]_𝔑 = 0`. The converse can fail, also with `F ∉ 𝔑`: `G = ℤ`, `F(x) = x`, `𝔐 = ℂ`, `𝔑 = ℂ ⊕ ℂ⌊x⌋`.

```lean
-- Cohomology.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]; [SMulCommClass Gᵐᵒᵖ K M']
def H1mapHom (Φ : M →ₗ[K] M') (hΦ : ∀ (g : G) a, Φ (op g • a) = op g • Φ a) {N : Submodule K M}
    {N' : Submodule K M'} (h : ∀ a ∈ N, Φ a ∈ N') : H1 G N →ₗ[K] H1 G N' :=
  Submodule.mapQ _ _ (Z1map Φ hΦ h) (by
    rintro ⟨c, hc⟩ hb
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ N, c = defect b := hb
    exact ⟨Φ b, h b hb, funext fun g => map_defect hΦ b g⟩)

-- assumes [SMulCommClass Gᵐᵒᵖ K M]; [SMulCommClass Gᵐᵒᵖ K M']
theorem H1mapHom_defClass (Φ : M →ₗ[K] M') (hΦ : ∀ (g : G) a, Φ (op g • a) = op g • Φ a)
    {N : Submodule K M} {N' : Submodule K M'} (h : ∀ a ∈ N, Φ a ∈ N') {F : M}
    (hF : IsCoefficientModule G N F) (hF' : IsCoefficientModule G N' (Φ F)) :
    H1mapHom Φ hΦ h (defClass hF) = defClass hF'

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
def H1map {N N' : Submodule K M} (h : N ≤ N') : H1 G N →ₗ[K] H1 G N' :=
  H1mapHom LinearMap.id (fun _ _ => rfl) h

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem H1map_defClass {N N' : Submodule K M} (h : N ≤ N') {F : M}
    (hF : IsCoefficientModule G N F) (hF' : IsCoefficientModule G N' F) :
    H1map h (defClass hF) = defClass hF'

-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem defClass_eq_zero_mono {N N' : Submodule K M} (h : N ≤ N') {F : M}
    (hF : IsCoefficientModule G N F) (hF' : IsCoefficientModule G N' F) (h0 : defClass hF = 0) :
    defClass hF' = 0
```

```lean
-- Enlargement.lean
noncomputable def constMod : Submodule ℂ LineFun := Submodule.span ℂ {lineOne}

noncomputable def floorMod : Submodule ℂ LineFun := Submodule.span ℂ {lineOne, lineFloor}

theorem constMod_class_ne_zero : defClass constMod_isCoefficientModule ≠ 0

theorem neg_floor_mem_Comp :
    -lineFloor ∈ Comp (Multiplicative ℤ) floorMod lineId ∧
      ∀ x : ℝ, (lineId + -lineFloor) x = ((Int.fract x : ℝ) : ℂ)

theorem lineId_notMem_floorMod : lineId ∉ floorMod

theorem enlargement_converse_fails :
    ∃ (h : constMod ≤ floorMod) (hF : IsCoefficientModule (Multiplicative ℤ) constMod lineId)
      (hF' : IsCoefficientModule (Multiplicative ℤ) floorMod lineId),
      defClass hF ≠ 0 ∧ defClass hF' = 0 ∧ lineId ∉ floorMod ∧
        H1map h (defClass hF) = 0
```

## The remark on the formal enlargement, after Theorem 7.8

`𝔐 + ℂF` is a coefficient module in which the class of `F` is zero, with the completion `-F`.

```lean
-- Cohomology.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem formal_enlargement {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    ∃ hF' : IsCoefficientModule G (N ⊔ Submodule.span K {F}) F,
      defClass hF' = 0 ∧ -F ∈ Comp G (N ⊔ Submodule.span K {F}) F
```

## Remark 7.9, the first row

Let `G ⊆ SL₂(ℤ)` have finite index and act by a slash of weight `k` with a unitary multiplier, and let `F` be holomorphic with `F + g*` invariant, where `g ≠ 0` is a cusp form of weight `2 - k`. Then `F` is obstructed relative to the module `𝔐_hol` of holomorphic functions of moderate growth, and completable in `𝔐_hol ⊕ ℂ g*`.

```lean
-- HolomorphicObstruction.lean
theorem polyGrowth_iff : PolyGrowth p ↔ ∃ C a b : ℝ, 0 < C ∧ 0 < a ∧ 0 < b ∧
    ∀ τ : ℂ, 0 < τ.im → ‖p τ‖ ≤ C * (1 + ‖τ‖ ^ a + τ.im ^ (-b))

-- assumes hm : IsMultiplier k ν Γ; hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1
def holModule : Submodule ℂ (SlashFun (weightFactor_isAutomorphyFactor hm hν)) where
  carrier := {F | ∃ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet ∧ PolyGrowth p ∧
    F = onHalfPlane _ p}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const _, polyGrowth_zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨p, h1, h2, rfl⟩ ⟨q, h3, h4, rfl⟩
    exact ⟨fun τ => p τ + q τ, h1.add h3, polyGrowth_add h2 h4, rfl⟩
  smul_mem' := by
    rintro c _ ⟨p, h1, h2, rfl⟩
    exact ⟨fun τ => c * p τ, h1.const_mul c, polyGrowth_const_mul c h2, rfl⟩

-- assumes hm : IsMultiplier k ν Γ; hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1
theorem holModule_stable (γ : Γ) {F : SlashFun (weightFactor_isAutomorphyFactor hm hν)}
    (hF : F ∈ holModule hm hν) : op γ • F ∈ holModule hm hν

-- assumes hm : IsMultiplier k ν Γ; hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1
theorem holomorphic_obstructed [Γ.FiniteIndex]
    (hF : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) (hne : ∃ τ : ℂ, 0 < τ.im ∧ g τ ≠ 0)
    (hinv : ∀ γ : Γ, op γ • onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (completion k f g) =
      onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (completion k f g)) :
    let F := onHalfPlane (weightFactor_isAutomorphyFactor hm hν) f
    let gs := onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (eichler k g)
    (∃ h : IsCoefficientModule Γ (holModule hm hν) F, defClass h ≠ 0 ∧
      Comp Γ (holModule hm hν) F = ∅) ∧
    (∃ h : IsCoefficientModule Γ (holModule hm hν ⊔ Submodule.span ℂ {gs}) F, defClass h = 0 ∧
      gs ∈ Comp Γ (holModule hm hν ⊔ Submodule.span ℂ {gs}) F) ∧
    gs ∉ holModule hm hν ∧ F ∉ holModule hm hν ∧
      F ∉ holModule hm hν ⊔ Submodule.span ℂ {gs}
```

## Remark 7.10, the inequality of the depths

If a completion lies in `W_r`, all defects lie in `W_r`. So `depth_coh(F) ≤ depth_comp(F) ≤ depth(A)` for every completion `A`.

```lean
-- Cohomology.lean
theorem defect_mem_of_completion {W : ℕ → Submodule K M}
    (hs : ∀ r, ∀ g : G, ∀ a ∈ W r, op g • a ∈ W r) {N : Submodule K M} {F A : M}
    (hA : A ∈ Comp G N F) {r : ℕ} (hr : A ∈ W r) (g : G) : defect F g ∈ W r

theorem depth_le {W : ℕ → Submodule K M} (hs : ∀ r, ∀ g : G, ∀ a ∈ W r, op g • a ∈ W r)
    {N : Submodule K M} {F A : M} (hA : A ∈ Comp G N F) {s : ℕ} (hAs : A ∈ W s) :
    ∃ (h1 : ∃ r, ∀ g : G, defect F g ∈ W r) (h2 : ∃ r, ∃ A' ∈ Comp G N F, A' ∈ W r)
      (h3 : ∃ r, A ∈ W r),
      Nat.find h1 ≤ Nat.find h2 ∧ Nat.find h2 ≤ Nat.find h3
```

## Theorem 8.1 (Triangular cocycle), (1) and (3)

(1) `(𝐅|γ)(τ) = M(γ,τ) 𝐅(τ)` with `𝐅 = (F, 1)ᵀ` and `M = [[1, φ(γ,τ)], [0, 1]]`. (3) `φ(γ₁γ₂, τ) = J(γ₂,τ)⁻¹ φ(γ₁, γ₂τ) + φ(γ₂, τ)`, equivalently `M(γ₁γ₂, τ) = Δ(γ₂,τ)⁻¹ M(γ₁, γ₂τ) Δ(γ₂,τ) M(γ₂, τ)` with `Δ = diag(J, 1)`.

```lean
-- Slash.lean
def IsAutomorphyFactor (J : G → X → ℂˣ) : Prop :=
  ∀ g h x, J (g * h) x = J g (h • x) * J h x

@[nolint unusedArguments]
def SlashFun {J : G → X → ℂˣ} (_ : IsAutomorphyFactor J) : Type _ := X → ℂ

-- assumes hJ : IsAutomorphyFactor J
theorem slash_apply (F : SlashFun hJ) (g : G) (x : X) :
    (op g • F) x = (J g x : ℂ)⁻¹ * F (g • x)

-- assumes hJ : IsAutomorphyFactor J
noncomputable def offDiag (F : SlashFun hJ) (g : G) (x : X) : ℂ := defect F g x

-- assumes hJ : IsAutomorphyFactor J
noncomputable def triM (F : SlashFun hJ) (g : G) (x : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, offDiag hJ F g x; 0, 1]

noncomputable def diagJ (J : G → X → ℂˣ) (g : G) (x : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(J g x : ℂ), 0; 0, 1]

-- assumes hJ : IsAutomorphyFactor J
def packed (F : SlashFun hJ) (x : X) : Fin 2 → ℂ := ![F x, 1]

noncomputable def mixedSlash (J : G → X → ℂˣ) (v : X → Fin 2 → ℂ) (g : G) (x : X) : Fin 2 → ℂ :=
  (diagJ J g x)⁻¹ *ᵥ v (g • x)

-- assumes hJ : IsAutomorphyFactor J
theorem triangular_one (F : SlashFun hJ) (g : G) (x : X) :
    mixedSlash J (packed hJ F) g x = triM hJ F g x *ᵥ packed hJ F x

-- assumes hJ : IsAutomorphyFactor J
theorem offDiag_mul (F : SlashFun hJ) (g h : G) (x : X) :
    offDiag hJ F (g * h) x = (J h x : ℂ)⁻¹ * offDiag hJ F g (h • x) + offDiag hJ F h x

-- assumes hJ : IsAutomorphyFactor J
theorem triM_mul (F : SlashFun hJ) (g h : G) (x : X) :
    triM hJ F (g * h) x =
      (diagJ J h x)⁻¹ * triM hJ F g (h • x) * diagJ J h x * triM hJ F h x

theorem triangular_iff (J : G → X → ℂˣ) (φ : G → X → ℂ) (g h : G) (x : X) :
    φ (g * h) x = (J h x : ℂ)⁻¹ * φ g (h • x) + φ h x ↔
      (!![1, φ (g * h) x; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
        (diagJ J h x)⁻¹ * !![1, φ g (h • x); 0, 1] * diagJ J h x * !![1, φ h x; 0, 1]
```

## Theorem 8.1(2)

For `F = P_χ`, `c ≠ 0` and `Re(cτ+d) ≠ 0` the entry `φ(γ,τ)` is `(ε-1) P_χ(τ) - ε C ∫_{ℓ_γ} Θ_χ(z) [z-τ]^{-1/2} dz`, which is `-C I_γ(τ)` if `Re(cτ+d) > 0`.

```lean
-- EichlerDefect.lean
-- assumes [NeZero f]
theorem triangular_two (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : (cocyc g.1 τ).re ≠ 0) :
    offDiag (jChi_cocycle χ) (halfProj χ) g τ =
        ((Real.sign (cocyc g.1 τ).re : ℂ) - 1) * halfProj χ τ -
          Real.sign (cocyc g.1 τ).re * eichlerC * periodInt χ g.1 τ ∧
      (0 < (cocyc g.1 τ).re →
        offDiag (jChi_cocycle χ) (halfProj χ) g τ = -eichlerC * periodInt χ g.1 τ)
```

## Definition 9.1 (Direct sum)

`𝔇_A ⊕ 𝔇_B`, with the walls extended by zero and the level `lcm(N_A, N_B)`.

```lean
-- DirectSum.lean
noncomputable def formProd (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm ℝ (V × W) :=
  B.compl₁₂ (LinearMap.fst ℝ V W) (LinearMap.fst ℝ V W) +
    C.compl₁₂ (LinearMap.snd ℝ V W) (LinearMap.snd ℝ V W)

noncomputable def Datum.sum (A : Datum ι V) (B : Datum κ W) : Datum (ι ⊕ κ) (V × W) where
  lat := A.lat.prod B.lat
  isLattice := by
    obtain ⟨m, b, hb⟩ := A.isLattice
    obtain ⟨n, c, hc⟩ := B.isLattice
    refine ⟨m + n, (b.prod c).reindex finSumFinEquiv, ?_⟩
    rw [Basis.range_reindex, hb, hc]
    have h : Set.range (b.prod c) = (LinearMap.inl ℤ V W) '' Set.range b ∪
        (LinearMap.inr ℤ V W) '' Set.range c := by
      ext x
      simp only [Set.mem_range, Sum.exists, Set.mem_union, Set.mem_image, exists_exists_eq_and,
        Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp]
      rfl
    rw [h, LinearMap.span_inl_union_inr]
  form := formProd A.form B.form
  form_symm x y := by rw [formProd_apply, formProd_apply, A.form_symm, B.form_symm]
  form_nondeg x h := by
    refine Prod.ext (A.form_nondeg _ fun y => ?_) (B.form_nondeg _ fun y => ?_)
    · simpa [formProd_apply] using h (y, 0)
    · simpa [formProd_apply] using h (0, y)
  form_integral x hx y hy := by
    obtain ⟨m, hm⟩ := A.form_integral _ hx.1 _ hy.1
    obtain ⟨n, hn⟩ := B.form_integral _ hx.2 _ hy.2
    exact ⟨m + n, by rw [formProd_apply, hm, hn]; push_cast; rfl⟩
  neg := A.neg.prod B.neg
  wall := Sum.elim (fun i => A.wall i ∘ₗ LinearMap.fst ℝ V W)
    (fun j => B.wall j ∘ₗ LinearMap.snd ℝ V W)
  wall_rational := by
    rintro (i | j) x hx
    · exact A.wall_rational i _ hx.1
    · exact B.wall_rational j _ hx.2
  deco := Sum.elim A.deco B.deco
  par := Sum.elim A.par B.par
  level := Nat.lcm A.level B.level
  level_pos := Nat.lcm_pos A.level_pos B.level_pos
  level_wall := by
    rintro (i | j) x hx
    · exact level_lcm (A.level_wall i _ hx.1)
    · rw [Nat.lcm_comm]; exact level_lcm (B.level_wall j _ hx.2)
```

## Proposition 9.2 (Bisection / level-raising), equation (13)

The direct sum is admissible at the level `lcm(N_A, N_B)` (`Datum.IsLevel.sum`, printed with Definition 2.1(v)). The broken object factorizes. `D_g(F_A F_B) = D_g(F_A) F_B + F_A D_g(F_B) + D_g(F_A) D_g(F_B)`.

```lean
-- DirectSum.lean
theorem Datum.kernel_sum (A : Datum ι V) (B : Datum κ W) (τ : ℂ) (x : V × W) :
    (A.sum B).kernel τ x = A.kernel τ x.1 * B.kernel τ x.2

def Datum.Converges (D : Datum ι V) (μ : V) (τ : ℂ) (z : V × V) : Prop :=
  Summable fun x : D.lat => ‖D.term τ z (x + μ)‖

theorem Datum.broken_sum (A : Datum ι V) (B : Datum κ W) {μ : V} {ν : W} {τ : ℂ} {z : V × V}
    {w : W × W} (hA : A.Converges μ τ z) (hB : B.Converges ν τ w) :
    (A.sum B).Converges (μ, ν) τ ((z.1, w.1), (z.2, w.2)) ∧
      (A.sum B).broken (μ, ν) τ ((z.1, w.1), (z.2, w.2)) = A.broken μ τ z * B.broken ν τ w

theorem defect_product (m : M →+ N →+ P) {g : G}
    (hm : ∀ a b, m (op g • a) (op g • b) = op g • m a b) (a : M) (b : N) :
    defect (m a b) g = m (defect a g) b + m a (defect b g) + m (defect a g) (defect b g)

noncomputable def slashMul (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J') :
    SlashFun hJ →+ SlashFun hJ' →+ SlashFun (hJ.mul hJ') :=
  AddMonoidHom.mk' (fun F => AddMonoidHom.mk' (fun F' x => F x * F' x)
    fun _ _ => funext fun _ => mul_add _ _ _)
    fun _ _ => AddMonoidHom.ext fun _ => funext fun _ => add_mul _ _ _

theorem slash_defect_product (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J') (g : G)
    (F : SlashFun hJ) (F' : SlashFun hJ') (x : X) :
    defect (slashMul hJ hJ' F F') g x =
      defect F g x * F' x + F x * defect F' g x + defect F g x * defect F' g x
```

## Corollary 9.3 (Invariance at the common level)

If `F_A` is invariant under `G_A` and `F_B` under `G_B`, then `F_A F_B` is invariant under `G_A ∩ G_B`. `Γ₀(N_A) ∩ Γ₀(N_B) = Γ₀(lcm(N_A, N_B))`.

```lean
-- DirectSum.lean
theorem product_invariant (m : M →+ N →+ P)
    (hm : ∀ (g : G) a b, m (op g • a) (op g • b) = op g • m a b) {GA GB : Subgroup G} {a : M}
    {b : N}
    (ha : ∀ g ∈ GA, op g • a = a) (hb : ∀ g ∈ GB, op g • b = b) :
    ∀ g ∈ GA ⊓ GB, op g • m a b = m a b

theorem slash_product_invariant (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J')
    {GA GB : Subgroup G} {F : SlashFun hJ} {F' : SlashFun hJ'} (hF : ∀ g ∈ GA, op g • F = F)
    (hF' : ∀ g ∈ GB, op g • F' = F') :
    ∀ g ∈ GA ⊓ GB, op g • slashMul hJ hJ' F F' = slashMul hJ hJ' F F'

theorem Gamma0_inf (M N : ℕ) : CongruenceSubgroup.Gamma0 M ⊓ CongruenceSubgroup.Gamma0 N =
    CongruenceSubgroup.Gamma0 (Nat.lcm M N)
```

## Remark 10.2, the projection theorem

If the completions form a nonempty closed affine subspace of a Hilbert space, exactly one of them has minimal norm. It is the one that is orthogonal to `𝔐^G`.

```lean
-- MinimalCompletion.lean
-- assumes [CompleteSpace H]
theorem existsUnique_norm_le (S : AffineSubspace ℂ H) (hne : (S : Set H).Nonempty)
    (hS : IsClosed (S : Set H)) : ∃! a, a ∈ S ∧ ∀ b ∈ S, ‖a‖ ≤ ‖b‖

-- assumes [CompleteSpace H]
theorem existsUnique_minimal_completion {G : Type*} [Group G] [DistribMulAction Gᵐᵒᵖ H]
    [SMulCommClass Gᵐᵒᵖ ℂ H] {N : Submodule ℂ H} {F : H} (hne : (Comp G N F).Nonempty)
    (hcl : IsClosed (Comp G N F)) :
    ∃! A, A ∈ Comp G N F ∧ ∀ B ∈ Comp G N F, ‖A‖ ≤ ‖B‖

theorem minimal_completion_iff {G : Type*} [Group G] [DistribMulAction Gᵐᵒᵖ H]
    [SMulCommClass Gᵐᵒᵖ ℂ H] {N : Submodule ℂ H} {F A : H} (hA : A ∈ Comp G N F) :
    (∀ B ∈ Comp G N F, ‖A‖ ≤ ‖B‖) ↔ ∀ B ∈ invariants G N, inner ℂ A B = 0
```

## Lemma 11.1 (Half-lattice projector as Eichler integral)

For odd `χ` and `τ ∈ ℍ`: `P_χ(τ) = (i^{-1/2}/√2) ∫_τ^{i∞} Θ_χ(z) (z-τ)^{-1/2} dz`, where `P_χ = ∑_{n≥1} χ(n) q^{n²}` and `Θ_χ = ∑_{n∈ℤ} n χ(n) q^{n²}`.

```lean
-- HalfLattice.lean
noncomputable def qSq (n : ℤ) (τ : ℂ) : ℂ := cexp (2 * Real.pi * I * (n : ℂ) ^ 2 * τ)

noncomputable def halfLattice (χ : ℤ → ℂ) (τ : ℂ) : ℂ := ∑' n : ℕ, χ (n + 1) * qSq (n + 1) τ

noncomputable def unaryTheta (χ : ℤ → ℂ) (τ : ℂ) : ℂ := ∑' n : ℤ, n * χ n * qSq n τ

theorem halfLattice_eq_eichler (hodd : ∀ n, χ (-n) = -χ n) (hχ : ∀ n, ‖χ n‖ ≤ C) {τ : ℂ}
    (hτ : 0 < τ.im) :
    halfLattice χ τ = I ^ (-(1 / 2) : ℂ) / (√2 : ℝ) *
      ∫ t in Ioi (0 : ℝ), unaryTheta χ (τ + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I

theorem dirichlet_halfLattice_eq_eichler {f : ℕ} (χ : DirichletCharacter ℂ f) (hodd : χ.Odd) {τ : ℂ}
    (hτ : 0 < τ.im) :
    halfLattice (fun n => χ n) τ = I ^ (-(1 / 2) : ℂ) / (√2 : ℝ) *
      ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (τ + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I
```

## Section 11, equations (14) and (15) (the law of `Θ_χ`)

For `γ = (a b; c d) ∈ Γ₀(4f²)`: `Θ_χ(γz) = χ(d) (-1/d) (θ(γz)/θ(z))³ Θ_χ(z)` and `(θ(γz)/θ(z))² = (-1/d)(cz+d)`, so `Θ_χ(γz) = J_χ(γ,z)(cz+d)Θ_χ(z)` with `J_χ(γ,z) = χ(d) θ(γz)/θ(z)`. The paper quotes (14) from Shimura.

```lean
-- ThetaConstants.lean
theorem Gamma0_four_induction {P : SL(2, ℤ) → Prop} (hneg : P (-1)) (hT : ∀ n : ℤ, P (T ^ n))
    (hU : ∀ n : ℤ, P (lowerFour ^ n))
    (hmul : ∀ g ∈ Gamma0 4, ∀ h ∈ Gamma0 4, P g → P h → P (g * h)) :
    ∀ g ∈ Gamma0 4, P g

theorem jacobiTheta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta τ ≠ 0
```

```lean
-- ThetaLaw.lean
def cocyc (g : SL(2, ℤ)) (z : ℂ) : ℂ := (g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ)

def ThetaLaw (g : SL(2, ℤ)) : Prop := ∀ z : UpperHalfPlane, ∃ j : ℂ,
  j ^ 2 = (ZMod.χ₄ (g.1 1 1 : ZMod 4) : ℂ) * cocyc g z ∧
    ∀ v : ℂ, jacobiTheta₂ v (2 * (g • z : UpperHalfPlane)) =
      j * cexp (Real.pi * I * (g.1 1 0 * cocyc g z * v ^ 2 / 2)) *
        jacobiTheta₂ (cocyc g z * v) (2 * z)

theorem thetaLaw : ∀ g ∈ Gamma0 4, ThetaLaw g

theorem unaryTheta_smul {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
      χ (g.1 1 1 : ZMod f) * (jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)) *
        cocyc g z * unaryTheta (fun n => χ n) z

theorem theta_quotient_sq {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4) (z : UpperHalfPlane) :
    (jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)) ^ 2 =
      (ZMod.χ₄ (g.1 1 1 : ZMod 4) : ℂ) * cocyc g z

theorem unaryTheta_smul_cube {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
      χ (g.1 1 1 : ZMod f) * (ZMod.χ₄ (g.1 1 1 : ZMod 4) : ℂ) *
        (jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)) ^ 3 *
          unaryTheta (fun n => χ n) z
```

## Section 11, properties (a) to (d) of `J_χ`, and the growth of `Θ_χ`

(a) `J_χ` is a cocycle. (b) `J_χ(γ,z)² = χ(d)²(-1/d)(cz+d)` and `J_χ(γ,z) = ν_χ(γ)(cz+d)^{1/2}` with `|ν_χ(γ)| = 1`. (c) The slash `(F|γ)(τ) = J_χ(γ,τ)⁻¹ F(γτ)`. (d) `J_χ(-I,τ) = -1`, `F|(-γ) = -(F|γ)`, `D_{-I}(F) = -2F`. `Θ_χ` is holomorphic, decays at `i∞` and tends to zero at the cusps `-d/c`.

```lean
-- ThetaFactor.lean
noncomputable def jChi (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) : ℂˣ :=
  Units.mk0 _ (jChi_value_ne_zero χ g z)

-- assumes [NeZero f]
theorem unaryTheta_jChi (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g.1 • z : UpperHalfPlane) =
      jChi χ g z * cocyc g.1 z * unaryTheta (fun n => χ n) z

theorem jChi_cocycle : IsAutomorphyFactor (jChi χ)

theorem jChi_sq (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    (jChi χ g z : ℂ) ^ 2 = χ ((g.1.1 1 1 : ℤ) : ZMod f) ^ 2 *
      (ZMod.χ₄ (g.1.1 1 1 : ZMod 4) : ℂ) * cocyc g.1 z

noncomputable def nuChi (g : Gamma0 (4 * f ^ 2)) : ℂ :=
  jChi χ g UpperHalfPlane.I / cocyc g.1 UpperHalfPlane.I ^ (1 / 2 : ℂ)

theorem jChi_eq_nu (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    (jChi χ g z : ℂ) = nuChi χ g * cocyc g.1 z ^ (1 / 2 : ℂ)

theorem norm_nuChi (g : Gamma0 (4 * f ^ 2)) : ‖nuChi χ g‖ = 1

-- assumes [NeZero f]
theorem unaryTheta_nu (g : Gamma0 (4 * f ^ 2)) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g.1 • z : UpperHalfPlane) =
      nuChi χ g * (cocyc g.1 z * cocyc g.1 z ^ (1 / 2 : ℂ)) * unaryTheta (fun n => χ n) z

def negG (g : Gamma0 (4 * f ^ 2)) : Gamma0 (4 * f ^ 2) :=
  ⟨-g.1, by
    have := Gamma0_mem.1 g.2
    rw [Gamma0_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, neg_eq_zero]
    exact this⟩

theorem jChi_neg_one (hodd : χ.Odd) (z : UpperHalfPlane) :
    (jChi χ (negG (1 : Gamma0 (4 * f ^ 2))) z : ℂ) = -1

theorem jChi_of_lowerRight_eq_one (g : Gamma0 (4 * f ^ 2)) (hd : ((g.1.1 1 1 : ℤ) : ZMod f) = 1)
    (z : UpperHalfPlane) : (jChi χ g z : ℂ) =
      jacobiTheta (2 * (g.1 • z : UpperHalfPlane)) / jacobiTheta (2 * z)

noncomputable def halfProj : SlashFun (jChi_cocycle χ) := fun z => halfLattice (fun n => χ n) z

theorem slash_negG (hodd : χ.Odd) (F : SlashFun (jChi_cocycle χ)) (g : Gamma0 (4 * f ^ 2)) :
    op (negG g) • F = -(op g • F)

theorem defect_neg_one (hodd : χ.Odd) (F : SlashFun (jChi_cocycle χ)) :
    defect F (negG (1 : Gamma0 (4 * f ^ 2))) = -((2 : ℂ) • F)

theorem differentiableOn_unaryTheta (hodd : ∀ n, χ (-n) = -χ n) (hχ : ∀ n, ‖χ n‖ ≤ 1) :
    DifferentiableOn ℂ (unaryTheta χ) {z | 0 < z.im}

theorem unaryTheta_decay (hodd : ∀ n, χ (-n) = -χ n) (hχ : ∀ n, ‖χ n‖ ≤ 1) (y₀ : ℝ) (hy : 0 < y₀) :
    ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖unaryTheta χ z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im))

noncomputable def cuspPt (g : SL(2, ℤ)) : ℝ := -(g.1 1 1 : ℝ) / (g.1 1 0 : ℝ)

-- assumes [NeZero f]
theorem unaryTheta_cusp (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) (M : ℝ) :
    Tendsto (unaryTheta fun n => χ n) (𝓝[sectorNear M (cuspPt g.1)] (cuspPt g.1 : ℂ)) (𝓝 0)
```

## Section 11.1, exponential decay at every rational cusp

For $x$ rational the finite Fourier expansion of the rational twist gives
a bound in terms of the inverted height. This yields the sector estimate
and zero limit at $x$. After the weight-$3/2$ change of coordinates by
any integral matrix of determinant one, the norm decays exponentially
and uniformly in the real part.

```lean
-- RationalCusp.lean
noncomputable def cuspHeight (x : ℝ) (z : ℂ) : ℝ := (-1 / (2 * (z - x))).im

noncomputable def heightBound (x δ : ℝ) (z : ℂ) : ℝ :=
  (‖z - x‖⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-δ * |cuspHeight x z|)

noncomputable def cuspBound (x δ : ℝ) (z : ℂ) : ℝ :=
  (‖z - x‖⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-δ * ‖z - x‖⁻¹)

theorem unaryTheta_height_decay {f : ℕ} [NeZero f] {A : ℤ → ℂ}
    (hA : Function.Periodic A (f : ℤ)) (x : ℚ) :
    ∃ δ : ℝ, 0 < δ ∧ unaryTheta A =O[comap (cuspHeight x) atTop] heightBound x δ

theorem unaryTheta_rational_decay {f : ℕ} [NeZero f] {A : ℤ → ℂ}
    (hA : Function.Periodic A (f : ℤ)) (x : ℚ) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ unaryTheta A =O[𝓝[sectorNear M x] ((x : ℝ) : ℂ)] cuspBound x δ

theorem dirichletTheta_rational_decay {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (x : ℚ) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ (unaryTheta fun n => χ n)
      =O[𝓝[sectorNear M x] ((x : ℝ) : ℂ)] cuspBound x δ

theorem unaryTheta_rational_cusp {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (x : ℚ) (M : ℝ) :
    Tendsto (unaryTheta fun n => χ n) (𝓝[sectorNear M x] ((x : ℝ) : ℂ)) (𝓝 0)

theorem unaryTheta_slash_decay {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (ho : χ.Odd) (g : SL(2, ℤ)) :
    ∃ δ : ℝ, 0 < δ ∧
      (fun z : UpperHalfPlane => ‖unaryTheta (fun n => χ n) (g • z : UpperHalfPlane)‖ /
        ‖cocyc g z‖ ^ (3 / 2 : ℝ)) =O[UpperHalfPlane.atImInfty]
          fun z => Real.exp (-δ * z.im)
```

## Lemma 11.2 (Eichler defect of the half-lattice projector), equations (17) to (19)

Let `γ ∈ Γ₀(4f²)` with `c ≠ 0` and `Re(cτ+d) ≠ 0`. Then `(P_χ|γ)(τ) = ε (P_χ(τ) - C I_γ(τ))` with `ε = sgn Re(cτ+d)`, `C = i^{-1/2}/√2` and `I_γ(τ) = ∫_{ℓ_γ} Θ_χ(z)[z-τ]^{-1/2} dz` over the vertical ray from `-d/c`, on the branch `-π/2 < arg(z-τ) < 3π/2`. For `Re(cτ+d) > 0` the defect is `-C I_γ(τ)`, for `Re(cτ+d) < 0` it is `-2P_χ(τ) + C I_γ(τ)`. For `c = 0`, `P_χ|γ = ±P_χ`.

```lean
-- Contour.lean
noncomputable def cutRoot (u : ℂ) : ℂ := cexp (-(Real.pi / 4 * I)) * (-I * u) ^ (-(1 / 2) : ℂ)

theorem cutRoot_polar {r φ : ℝ} (hr : 0 < r) (h1 : -(Real.pi / 2) < φ) (h2 : φ < 3 * Real.pi / 2) :
    cutRoot (r * cexp (φ * I)) = (r ^ (-(1 / 2) : ℝ) : ℝ) * cexp (-(φ / 2 * I))

theorem cutRoot_eq_cpow {u : ℂ} (h0 : u ≠ 0) (h : 0 ≤ u.im ∨ 0 < u.re) :
    cutRoot u = u ^ (-(1 / 2) : ℂ)

theorem contour {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    (hdecay : ∀ y₀ > 0, ∃ K, ∀ z : ℂ, y₀ ≤ z.im → ‖F z‖ ≤ K * Real.exp (-(2 * Real.pi * z.im)))
    {x₀ : ℝ} (hcusp : ∀ M, Tendsto F (𝓝[sectorNear M x₀] (x₀ : ℂ)) (𝓝 0))
    {τ : ℂ} (hτ : 0 < τ.im) {σ : ℝ} (hσ : 0 < σ * (x₀ - τ.re)) {A A' : ℝ → ℂ}
    (hA : ∀ s, 0 < s → HasDerivAt A (A' s) s) (hAs : ∀ s, 0 < s → A s ∈ sideSet σ τ)
    (hA0 : Tendsto A (𝓝[>] 0) (𝓝 τ)) {δ : ℝ} (hδ : 0 < δ)
    (hdir : ∀ᶠ s in 𝓝[>] (0 : ℝ), δ * ‖A s - τ‖ ≤ |(A s).re - τ.re|)
    (hAi : Tendsto A atTop (𝓝 (x₀ : ℂ))) (hAM : ∀ᶠ s in atTop, A s ∈ sectorNear 1 x₀)
    (hint : IntegrableOn (fun s => F (A s) * cutRoot (A s - τ) * A' s) (Ioi 0)) :
    (∫ s in Ioi (0 : ℝ), F (A s) * cutRoot (A s - τ) * A' s) +
      ∫ t in Ioi (0 : ℝ), F (x₀ + t * I) * cutRoot (x₀ + t * I - τ) * I =
        ∫ t in Ioi (0 : ℝ), F (τ + t * I) * cutRoot (t * I) * I
```

```lean
-- EichlerDefect.lean
noncomputable def eichlerC : ℂ := I ^ (-(1 / 2) : ℂ) / (√2 : ℝ)

noncomputable def periodInt {f : ℕ} (χ : DirichletCharacter ℂ f) (g : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (cuspPt g + t * I) *
    cutRoot (cuspPt g + t * I - τ) * I

theorem periodInt_negG (g : Gamma0 (4 * f ^ 2)) (τ : ℂ) :
    periodInt χ (negG g).1 τ = periodInt χ g.1 τ

-- assumes [NeZero f]
theorem eichler_defect (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : (cocyc g.1 τ).re ≠ 0) :
    (op g • halfProj χ) τ = (Real.sign (cocyc g.1 τ).re : ℂ) *
      (halfProj χ τ - eichlerC * periodInt χ g.1 τ)

-- assumes [NeZero f]
theorem defect_halfProj_pos (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : 0 < (cocyc g.1 τ).re) :
    defect (halfProj χ) g τ = -eichlerC * periodInt χ g.1 τ

-- assumes [NeZero f]
theorem defect_halfProj_neg (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : (cocyc g.1 τ).re < 0) :
    defect (halfProj χ) g τ = -2 * halfProj χ τ + eichlerC * periodInt χ g.1 τ

theorem slash_halfProj_translation (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0)
    (hd : g.1.1 1 1 = 1) : op g • halfProj χ = halfProj χ

theorem slash_halfProj_neg_translation (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2))
    (hc : g.1.1 1 0 = 0) (hd : g.1.1 1 1 = -1) : op g • halfProj χ = -halfProj χ
```

## The two remarks after Lemma 11.2

For `c ≠ 0` the shorter formula `D_γ(P_χ)(τ) = -C ∫ Θ_χ(z)(z-τ)^{-1/2} dz`, over the vertical ray from `-d/c` with the principal branch, holds when `c < 0` and `Re τ < -d/c`, and on no open set in the other three cases of signs. For `Re τ > -d/c` the integral is `I_γ(τ) - 2 ∫_{-d/c}^{-d/c + i Im τ} Θ_χ(z)[z-τ]^{-1/2} dz`. Neither `I_γ` nor `D_γ(P_χ)` vanishes identically, and `P_χ` is not invariant under any subgroup of finite index in `Γ₀(4f²)`.

```lean
-- EichlerDefect.lean
-- assumes [NeZero f]
theorem defect_halfProj_principal (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 < 0)
    (τ : UpperHalfPlane) (hτ : (τ : ℂ).re < cuspPt g.1) :
    defect (halfProj χ) g τ = -eichlerC * ∫ t in Ioi (0 : ℝ),
      unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) *
        ((cuspPt g.1 : ℂ) + t * I - τ) ^ (-(1 / 2) : ℂ) * I
```

```lean
-- PrincipalBranch.lean
noncomputable def principalInt {f : ℕ} (χ : DirichletCharacter ℂ f) (g : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (cuspPt g + t * I) *
    ((cuspPt g : ℂ) + t * I - τ) ^ (-(1 / 2) : ℂ) * I

noncomputable def lowerInt {f : ℕ} (χ : DirichletCharacter ℂ f) (g : SL(2, ℤ)) (y : ℝ) (w : ℂ) :
    ℂ := ∫ t in Ioo (0 : ℝ) y, unaryTheta (fun n => χ n) (cuspPt g + t * I) *
      cutRoot (cuspPt g + t * I - w) * I

-- assumes [NeZero f]
theorem principalInt_of_gt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {τ : ℂ}
    (h : cuspPt g.1 < τ.re) :
    principalInt χ g.1 τ = periodInt χ g.1 τ - 2 * lowerInt χ g.1 τ.im τ

-- assumes [NeZero f]
theorem principal_formula_iff (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    {U : Set UpperHalfPlane} (hU : IsOpen U) (hUx : ∀ τ ∈ U, (τ : ℂ).re ≠ cuspPt g.1) :
    (∀ τ ∈ U, defect (halfProj χ) g τ = -eichlerC * principalInt χ g.1 τ) ↔
      ∀ τ ∈ U, g.1.1 1 0 < 0 ∧ (τ : ℂ).re < cuspPt g.1
```

```lean
-- DefectNonzero.lean
-- assumes [NeZero f]
theorem defect_halfProj_ne_zero (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    defect (halfProj χ) g ≠ 0

-- assumes [NeZero f]
theorem periodInt_not_zero (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    ∃ w ∈ offRay (cuspPt g.1), periodInt χ g.1 w ≠ 0

-- assumes [NeZero f]
theorem halfProj_not_invariant (hodd : χ.Odd) (H : Subgroup (Gamma0 (4 * f ^ 2)))
    (hH : H.index ≠ 0) : ∃ g ∈ H, op g • halfProj χ ≠ halfProj χ
```

## Lemma 11.3(1) (Radial limit), equation (22)

Let `x ∈ ℚ` and let `L` be a period of `A(n) = χ(n) e^{2πi n² x}`. Then `P_χ(τ) → -(1/L) ∑_{r=1}^{L} r χ(r) e^{2πi r² x}` as `τ → x` inside any sector `|Re τ - x| ≤ M Im τ`. One may take `L = bf` for `x = a/b`.

```lean
-- RadialLimit.lean
noncomputable def radialSeq (χ : ℤ → ℂ) (x : ℝ) (n : ℤ) : ℂ := χ n * qSq n x

theorem radialSeq_period {χ : ℤ → ℂ} {f : ℕ} (hχ : ∀ n, χ (n + f) = χ n) (x : ℚ) (n : ℤ) :
    radialSeq χ x (n + (x.den * f : ℕ)) = radialSeq χ x n

def sectorNear (M x : ℝ) : Set ℂ := {τ | 0 < τ.im ∧ |τ.re - x| ≤ M * τ.im}

theorem tendsto_gauss_periodic {a : ℕ → ℂ} {L : ℕ} (hL : 0 < L) (ha : ∀ n, a (n + L) = a n)
    (h0 : ∑ m ∈ range L, a m = 0) (K : ℝ) :
    Tendsto (fun s => ∑' n : ℕ, a n * gaussS s (n + 1)) (𝓝[sectorAt K] 0)
      (𝓝 (-(1 / (L : ℂ)) * ∑ r ∈ range L, ((r : ℂ) + 1) * a r))

theorem halfLattice_radial {χ : ℤ → ℂ} (hodd : ∀ n, χ (-n) = -χ n) {x : ℝ} {L : ℕ} (hL : 0 < L)
    (hper : ∀ n, radialSeq χ x (n + L) = radialSeq χ x n) (M : ℝ) :
    Tendsto (halfLattice χ) (𝓝[sectorNear M x] x)
      (𝓝 (-(1 / (L : ℂ)) * ∑ r ∈ range L, ((r : ℂ) + 1) * (χ (r + 1) * qSq (r + 1) x)))

theorem halfLattice_radial_value {χ : ℤ → ℂ} (hodd : ∀ n, χ (-n) = -χ n) {x : ℝ} {L : ℕ}
    (hL : 0 < L) (hper : ∀ n, radialSeq χ x (n + L) = radialSeq χ x n) :
    Tendsto (fun t : ℝ => halfLattice χ (x + t * I)) (𝓝[>] 0)
      (𝓝 (-(1 / (L : ℂ)) * ∑ r ∈ range L, ((r : ℂ) + 1) * (χ (r + 1) * qSq (r + 1) x)))

theorem dirichlet_radial {f : ℕ} (hf : 0 < f) (χ : DirichletCharacter ℂ f) (hodd : χ.Odd) (x : ℚ)
    (M : ℝ) :
    Tendsto (halfLattice fun n => χ n) (𝓝[sectorNear M x] ((x : ℝ) : ℂ))
      (𝓝 (-(1 / ((x.den * f : ℕ) : ℂ)) *
        ∑ r ∈ range (x.den * f), ((r : ℂ) + 1) * (χ ((r + 1 : ℤ) : ZMod f) *
          qSq (r + 1) (x : ℝ))))
```

## Section 11, `I_γ` off the ray `ℓ_γ`

`I_γ` is holomorphic on `ℂ ∖ (-d/c + i[0,∞))`, its restriction to `ℝ ∖ {-d/c}` is real-analytic, and for real `x` the branch is the principal one.

```lean
-- QuantumModular.lean
def offRay (x₀ : ℝ) : Set ℂ := {w | x₀ ≠ w.re ∨ w.im < 0}

-- assumes [NeZero f]
theorem differentiableOn_periodInt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    DifferentiableOn ℂ (periodInt χ g.1) (offRay (cuspPt g.1))

-- assumes [NeZero f]
theorem analyticAt_periodInt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {x : ℝ}
    (hx : x ≠ cuspPt g.1) : AnalyticAt ℝ (fun y : ℝ => periodInt χ g.1 y) x

theorem periodInt_real (g : SL(2, ℤ)) (x : ℝ) :
    periodInt χ g x = ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (cuspPt g + t * I) *
      ((cuspPt g : ℂ) + t * I - x) ^ (-(1 / 2) : ℂ) * I
```

## Lemma 11.3(2) (Transformation law), equation (23)

`j_χ(γ,x) = sgn(cx+d) lim_{t↓0} J_χ(γ, x+it)` is a cocycle, `j_χ(-I,x) = 1`, and for `c ≠ 0` it is `ν_χ(γ) ε_γ(x) |cx+d|^{1/2}` with `ε_γ(x) = 1` for `cx+d > 0` and `-i sgn(c)` for `cx+d < 0`. For `x ∈ ℚ`, `c ≠ 0`, `x ≠ -d/c`: `P_χ^rad(γx) = j_χ(γ,x) (P_χ^rad(x) - C I_γ(x))`.

```lean
-- QuantumModular.lean
def realCocyc (g : SL(2, ℤ)) (x : ℝ) : ℝ := (g.1 1 0 : ℝ) * x + (g.1 1 1 : ℝ)

noncomputable def realAct (g : SL(2, ℤ)) (x : ℝ) : ℝ :=
  ((g.1 0 0 : ℝ) * x + (g.1 0 1 : ℝ)) / realCocyc g x

noncomputable def epsG (g : SL(2, ℤ)) (x : ℝ) : ℂ :=
  if 0 < realCocyc g x then 1 else -I * Real.sign (g.1 1 0)

theorem tendsto_jChi_real (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {x : ℝ}
    (hx : realCocyc g.1 x ≠ 0) :
    Tendsto (fun z : UpperHalfPlane => (jChi χ g z : ℂ)) (nearReal x)
      (𝓝 (Real.sign (realCocyc g.1 x) *
        (nuChi χ g * epsG g.1 x * (|realCocyc g.1 x| ^ (1 / 2 : ℝ) : ℝ))))

lemma exists_jChi_real (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) {x : ℝ} (hx : realCocyc g.1 x ≠ 0) :
    ∃ ℓ : ℂ, ℓ ≠ 0 ∧
      Tendsto (fun z : UpperHalfPlane => (jChi χ g z : ℂ)) (nearReal x) (𝓝 ℓ)

noncomputable def jRad (g : Gamma0 (4 * f ^ 2)) (x : ℝ) : ℂ :=
  Real.sign (realCocyc g.1 x) *
    limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => (jChi χ g (UpperHalfPlane.ofComplex (x + t * I)) : ℂ)

theorem jRad_eq (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) {x : ℝ}
    (hx : realCocyc g.1 x ≠ 0) :
    jRad χ g x = nuChi χ g * epsG g.1 x * (|realCocyc g.1 x| ^ (1 / 2 : ℝ) : ℝ)

theorem jRad_mul (hodd : χ.Odd) (g h : Gamma0 (4 * f ^ 2)) {x : ℝ} (hx : realCocyc h.1 x ≠ 0)
    (hgx : realCocyc g.1 (realAct h.1 x) ≠ 0) :
    jRad χ (g * h) x = jRad χ g (realAct h.1 x) * jRad χ h x

theorem jRad_translation (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0) (x : ℝ) :
    jRad χ g x = 1

theorem jRad_neg_one (hodd : χ.Odd) (x : ℝ) : jRad χ (negG (1 : Gamma0 (4 * f ^ 2))) x = 1

noncomputable def radVal (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => halfLattice (fun n => χ n) (x + t * I)

-- assumes [NeZero f]
theorem radVal_eq (hodd : χ.Odd) (x : ℚ) :
    radVal χ x = -(1 / ((x.den * f : ℕ) : ℂ)) * ∑ r ∈ Finset.range (x.den * f),
      ((r : ℂ) + 1) * (χ ((r + 1 : ℤ) : ZMod f) * qSq (r + 1) (x : ℝ))

-- assumes [NeZero f]
theorem tendsto_radVal (hodd : χ.Odd) (x : ℚ) (M : ℝ) :
    Tendsto (halfLattice fun n => χ n) (𝓝[sectorNear M x] ((x : ℝ) : ℂ)) (𝓝 (radVal χ x))

def ratAct (g : SL(2, ℤ)) (x : ℚ) : ℚ :=
  ((g.1 0 0 : ℚ) * x + (g.1 0 1 : ℚ)) / ((g.1 1 0 : ℚ) * x + (g.1 1 1 : ℚ))

lemma coe_ratAct (g : SL(2, ℤ)) (x : ℚ) : ((ratAct g x : ℚ) : ℝ) = realAct g x

-- assumes [NeZero f]
theorem radial_law (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) (x : ℚ)
    (hx : realCocyc g.1 x ≠ 0) :
    radVal χ (ratAct g.1 x : ℚ) =
      jRad χ g x * (radVal χ x - eichlerC * periodInt χ g.1 (x : ℝ))

theorem radial_law_translation (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0) (x : ℝ) :
    radVal χ (realAct g.1 x) = radVal χ x
```

## Lemma 11.3(3) (Quantum modularity), equation (24)

With `(g|γ)(x) = j_χ(γ,x)⁻¹ g(γx)` for `cx + d ≠ 0` the radial defect `(P_χ^rad|γ)(x) - P_χ^rad(x)` is `-C I_γ(x)` for `x ∈ ℚ ∖ {-d/c}`, the restriction of a function that is holomorphic on `ℂ ∖ (-d/c + i[0,∞))` and real-analytic on `ℝ ∖ {-d/c}`. For `c = 0` it is zero. `(g|γ₁)|γ₂ = g|γ₁γ₂` where the left side is defined.

```lean
-- QuantumModular.lean
noncomputable def radSlash (G : ℝ → ℂ) (g : Gamma0 (4 * f ^ 2)) (x : ℝ) : ℂ :=
  (jRad χ g x)⁻¹ * G (realAct g.1 x)

theorem radSlash_mul (hodd : χ.Odd) (G : ℝ → ℂ) (g h : Gamma0 (4 * f ^ 2)) {x : ℝ}
    (hx : realCocyc h.1 x ≠ 0) (hgx : realCocyc g.1 (realAct h.1 x) ≠ 0) :
    radSlash χ (radSlash χ G g) h x = radSlash χ G (g * h) x

-- assumes [NeZero f]
theorem radial_defect (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) (x : ℚ)
    (hx : realCocyc g.1 x ≠ 0) :
    radSlash χ (radVal χ) g x - radVal χ x = -eichlerC * periodInt χ g.1 (x : ℝ)

theorem radial_defect_translation (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0)
    (x : ℝ) : radSlash χ (radVal χ) g x - radVal χ x = 0

-- assumes [NeZero f]
theorem quantum_modularity (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (offRay (cuspPt g.1)) ∧
      (∀ x : ℝ, x ≠ cuspPt g.1 → AnalyticAt ℝ (fun y : ℝ => h y) x) ∧
        ∀ x : ℚ, (x : ℝ) ≠ cuspPt g.1 →
          radSlash χ (radVal χ) g x - radVal χ x = h (x : ℝ)
```

## Remark 12.2, `d_eff` for `r` indefinite directions

For an indefinite datum with `r` pairs of walls and `dim V₋ = r`, `d_eff = r`. Here the hypothesis is that the theta series with the kernel `∏_j (sgn L_{j,1} - sgn L_{j,2})` converges absolutely at one point.

```lean
-- ChamberKernel.lean
noncomputable def Datum.termWith (D : Datum ι V) (K : V → ℂ) (τ : ℂ) (z : V × V) (x : V) : ℂ :=
  K x * cexp (2 * Real.pi * I * τ * D.quad x) *
    cexp (2 * Real.pi * I * (D.form x z.1 + D.form x z.2 * I))

def Datum.IsChamberKernel (D : Datum ι V) (K : V → ℂ) : Prop :=
  ∀ x y, (∀ i, SignType.sign (D.wall i x) = SignType.sign (D.wall i y)) → K x = K y

lemma Datum.isChamberKernel_pairs {r : Type*} [Fintype r] (D : Datum (r × Fin 2) V) :
    D.IsChamberKernel fun x => ∏ j, (((SignType.sign (D.wall (j, 0) x) : ℝ) : ℂ) -
      ((SignType.sign (D.wall (j, 1) x) : ℝ) : ℂ))

theorem Datum.deff_eq_of_summable (D : Datum ι V) {K : V → ℂ} (hK : D.IsChamberKernel K) {x₀ : V}
    (h₀ : ∀ i, D.wall i x₀ ≠ 0) (hK₀ : K x₀ ≠ 0) {μ : V} {τ : ℂ} (hτ : 0 < τ.im) {z : V × V}
    (hc : Summable fun x : D.lat => ‖D.termWith K τ z (x + μ)‖) (hneg : D.IsNegOn D.neg) :
    D.wallData.deff = finrank ℝ D.neg
```

## Theorem 13.4 (Künneth rule)

`S_{𝔇₁⊕𝔇₂} = S_{𝔇₁} ⊕ S_{𝔇₂}`, `Sh^j(𝔇₁ ⊕ 𝔇₂) ≅ ⨁_{a+b=j} Sh^a(𝔇₁) ⊗ Sh^b(𝔇₂)`, and `d_eff` is additive.

```lean
-- Kunneth.lean
noncomputable def Datum.negFst (A : Datum ι V) (B : Datum κ W) : (A.sum B).neg →ₗ[ℝ] A.neg :=
  (LinearMap.fst ℝ V W).restrict fun _ hx => hx.1

noncomputable def Datum.negSnd (A : Datum ι V) (B : Datum κ W) : (A.sum B).neg →ₗ[ℝ] B.neg :=
  (LinearMap.snd ℝ V W).restrict fun _ hx => hx.2

theorem Datum.isSum (A : Datum ι V) (B : Datum κ W) :
    (A.sum B).wallData.IsSum A.wallData B.wallData (A.negFst B) (A.negSnd B)

theorem Datum.kunneth_S (A : Datum ι V) (B : Datum κ W) :
    (A.sum B).wallData.S = A.wallData.S.map (A.negFst B).dualMap ⊔
        B.wallData.S.map (A.negSnd B).dualMap ∧
      Disjoint (A.wallData.S.map (A.negFst B).dualMap) (B.wallData.S.map (A.negSnd B).dualMap) ∧
      (A.sum B).wallData.deff = A.wallData.deff + B.wallData.deff

noncomputable def Datum.kunneth (A : Datum ι V) (B : Datum κ W) (j : ℕ) :
    (A.sum B).wallData.Sh j ≃ₗ[ℝ]
      ⨁ p : antidiagonal j, A.wallData.Sh p.1.1 ⊗[ℝ] B.wallData.Sh p.1.2 :=
  ((A.isSum B).kunnethEquiv j).symm

theorem Datum.kunneth_symm_tmul (A : Datum ι V) (B : Datum κ W) (j : ℕ) (p : antidiagonal j)
    (x : A.wallData.Sh p.1.1) (y : B.wallData.Sh p.1.2) :
    (((A.kunneth B j).symm (DirectSum.lof ℝ _
        (fun p : antidiagonal j => A.wallData.Sh p.1.1 ⊗[ℝ] B.wallData.Sh p.1.2) p (x ⊗ₜ[ℝ] y)) :
          ⋀[ℝ]^j (Dual ℝ (A.sum B).neg)) : ExteriorAlgebra ℝ (Dual ℝ (A.sum B).neg)) =
      ExteriorAlgebra.map (A.negFst B).dualMap
          ((x : ⋀[ℝ]^p.1.1 (Dual ℝ A.neg)) : ExteriorAlgebra ℝ _) *
        ExteriorAlgebra.map (A.negSnd B).dualMap
          ((y : ⋀[ℝ]^p.1.2 (Dual ℝ B.neg)) : ExteriorAlgebra ℝ _)
```

## Definition 16.1 (Petersson measure, recency operator)

`dμ_P = y^{k-2} dy` on `(0,∞)`, and `L_k f = -y^{2-k} (y^k f')'` with its Friedrichs extension from `C_c^∞((0,∞))`.

```lean
-- Recency.lean
theorem recency_spec (k : ℝ) :
    IsSelfAdjoint (recency k) ∧
      (∀ u : (recency k).domain, 0 ≤ (⟪(u : Lp ℂ 2 (petersson k)), recency k u⟫_ℂ).re) ∧
      ∀ f : TestFun (Ioi 0), ∃ h : MemLp (fun y => -((y : ℝ) ^ (2 - k) •
          deriv (fun z : ℝ => z ^ k • deriv (f : ℝ → ℂ) z) y)) 2 (petersson k),
        (toPet k f, h.toLp _) ∈ (recency k).graph
```

## Definition 16.2 and Lemma 16.3 (`U` is unitary)

`(Uf)(t) = e^{(k-1)t/2} f(e^t)` is unitary from `L²(dμ_P)` onto `L²(ℝ, dt)`.

```lean
-- Recency.lean
theorem liouville_unitary (k : ℝ) :
    ∃ U : Lp ℂ 2 (petersson k) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ f, U f =ᵐ[volume] fun t => Real.exp ((k - 1) * t / 2) • f (Real.exp t)
```

## Theorem 16.4 (Liouville normal form)

`U L_k U⁻¹ = -∂_t² + (k-1)²/4`.

```lean
-- Recency.lean
theorem liouville (k : ℝ) :
    (∀ u w : Lp ℂ 2 (petersson k), (u, w) ∈ (recency k).graph ↔
      (lioU ℂ k u, lioU ℂ k w) ∈ (schroedinger ((k - 1) ^ 2 / 4)).graph) ∧
    ∀ g g' g'' : ℝ → ℂ, (∀ t, HasDerivAt g (g' t) t) → (∀ t, HasDerivAt g' (g'' t) t) → ∀ t,
      lio k (recExpr k (lioInv k g)) t = -g'' t + ((k - 1) ^ 2 / 4) • g t
```

## Theorem 16.5 (Roelcke–Bridge identity)

`V_0(k) + λ_0^Roelcke(k) = 1/4`, where `λ_0^Roelcke(k) = (k/2)(1-k/2)` is the eigenvalue of `y^{k/2} f(z)`, `f` holomorphic, under `Δ_k = -y²(∂_x² + ∂_y²) + iky ∂_x`.

```lean
-- Recency.lean
noncomputable def maassLaplacian (k : ℝ) (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -(y : ℂ) ^ 2 * (deriv (deriv fun r => F r y) x + deriv (deriv fun r => F x r) y) +
    Complex.I * k * y * deriv (fun r => F r y) x

noncomputable def roelckeEigenvalue (k : ℝ) : ℝ := k / 2 * (1 - k / 2)

theorem maassLaplacian_holomorphic (k : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    maassLaplacian k (fun x y => (y ^ (k / 2) : ℝ) * f (x + y * Complex.I)) x y =
      roelckeEigenvalue k * ((y ^ (k / 2) : ℝ) * f (x + y * Complex.I))

theorem roelcke_bridge_identity : (∀ k : ℝ, (k - 1) ^ 2 / 4 + roelckeEigenvalue k = 1 / 4) ∧
    ((3 / 2 : ℝ) - 1) ^ 2 / 4 = 1 / 16 ∧ roelckeEigenvalue (3 / 2) = 3 / 16
```

## Definition 16.7 (the normalized kernel) and Theorem 16.8 (Diagonalization)

`K̃_k(y,y') = (yy')^{1/2} (y+y')^{-k}` gives a bounded operator `T̃_k` on `L²(dμ_P)`. `U T̃_k U⁻¹` is the convolution with `(2cosh(t/2))^{-k}`, with the symbol `|Γ(k/2+iξ)|²/Γ(k)`. So `T̃_k = h(L_k)` with `h(λ) = |Γ(k/2 + i√(λ-(k-1)²/4))|²/Γ(k)`, and `h` is strictly decreasing. The norm of `T̃_k` is `Γ(k/2)²/Γ(k)`.

```lean
-- Recency.lean
noncomputable def normKer (k y y' : ℝ) : ℝ := (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k)

noncomputable def normOp (hk : 0 < k) : Lp ℂ 2 (petersson k) →L[ℂ] Lp ℂ 2 (petersson k) :=
  ((lioU ℂ k).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (petersson k)) ∘L lineOp hk ∘L
    (lioU ℂ k : Lp ℂ 2 (petersson k) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))

theorem normOp_ae (hk : 0 < k) (f : Lp ℂ 2 (petersson k)) :
    normOp hk f =ᵐ[petersson k] fun y => ∫ y', (normKer k y y' : ℂ) * f y' ∂petersson k

noncomputable def specFun (k l : ℝ) : ℝ :=
  ‖Complex.Gamma (k / 2 + √(l - (k - 1) ^ 2 / 4) * Complex.I)‖ ^ 2 / Real.Gamma k

theorem specFun_add_sq (k ξ : ℝ) : specFun k ((k - 1) ^ 2 / 4 + ξ ^ 2) =
    ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k

theorem specFun_strictAntiOn (hk : 0 < k) : StrictAntiOn (specFun k) (Ici ((k - 1) ^ 2 / 4))

theorem normalized_convolution (hk : 0 < k) :
    (∀ f, normOp hk f =ᵐ[petersson k]
      fun y => ∫ y', (((y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) : ℝ) : ℂ) * f y' ∂petersson k) ∧
    (∀ g, lioU ℂ k (normOp hk ((lioU ℂ k).symm g)) =ᵐ[volume]
      fun t => ∫ s, (((2 * Real.cosh ((t - s) / 2)) ^ (-k) : ℝ) : ℂ) * g s) ∧
    ∀ ξ : ℝ, ∫ t : ℝ, (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ) *
        Complex.exp (-(ξ * t) * Complex.I) =
      (‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ)

theorem normalized_diagonalization (hk : 0 < k) :
    (∀ u w, (u, w) ∈ (recency k).graph ↔ ft (lioU ℂ k w) =ᵐ[volume]
      fun ξ => (((k - 1) ^ 2 / 4 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * ft (lioU ℂ k u) ξ) ∧
    (∀ u, ft (lioU ℂ k (normOp hk u)) =ᵐ[volume]
      fun ξ => (specFun k ((k - 1) ^ 2 / 4 + (2 * Real.pi * ξ) ^ 2) : ℂ) * ft (lioU ℂ k u) ξ) ∧
    ∀ u w, (u, w) ∈ (recency k).graph → (normOp hk u, normOp hk w) ∈ (recency k).graph

theorem norm_normOp (hk : 0 < k) : ‖normOp hk‖ = Real.Gamma (k / 2) ^ 2 / Real.Gamma k
```

## Definition 16.7 (the raw kernel) and Remark 16.9

`K_k^raw(y,y') = (y+y')^{-k} = Γ(k)⁻¹ ∫_0^∞ u^{k-1} e^{-uy} e^{-uy'} du`. Under `U` it becomes `e^{-(t+s)/2} (2cosh((t-s)/2))^{-k}`, which is not invariant under a common translation of `t` and `s`.

```lean
-- RawKernel.lean
noncomputable def rawKer (k y y' : ℝ) : ℝ := (y + y') ^ (-k)

theorem rawKer_laplace {k y y' : ℝ} (hk : 0 < k) (hy : 0 < y) (hy' : 0 < y') :
    rawKer k y y' = (Real.Gamma k)⁻¹ *
      ∫ u in Ioi (0 : ℝ), u ^ (k - 1) * (Real.exp (-(u * y)) * Real.exp (-(u * y')))

theorem rawKer_conj (k t s : ℝ) :
    Real.exp ((k - 1) * (t + s) / 2) * rawKer k (Real.exp t) (Real.exp s) =
      Real.exp (-(t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) ^ (-k)

theorem rawKer_conj_not_invariant (k t s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Real.exp (-((t + c) + (s + c)) / 2) * (2 * Real.cosh (((t + c) - (s + c)) / 2)) ^ (-k) ≠
      Real.exp (-(t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) ^ (-k)
```

## Theorem 16.10 (Shadow-token corollary)

For the session shadow `g_S = ∑ w_j h_j 1_{[y_{j-1}, y_j)}` with `y_j = e^{-α(t_N-t_j)}` and `w_j ∝ y_j^{2-k}`: (1) `g_S ∈ L²(dμ_P)`. (2) `T̃_k g_S` is in the reproducing kernel Hilbert space of `K̃_k`. (3) `T̃_k = h(L_k)`, see Theorem 16.8. (4) On `[ε, Y]` the truncated operator has simple eigenvalues `σ_0 > σ_1 > ⋯ > 0`, the fidelities `σ_n/(σ_n+λ)` decrease strictly, and `ψ_0` is not the ground state of `L_k`.

```lean
-- ShadowToken.lean
noncomputable def sessionPos (α : ℝ) (t : ℕ → ℝ) (N j : ℕ) : ℝ := Real.exp (-(α * (t N - t j)))

noncomputable def cellEdge (α : ℝ) (t : ℕ → ℝ) (N : ℕ) (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | j + 1 => sessionPos α t N (j + 1)

noncomputable def sessionWeight (k α : ℝ) (t : ℕ → ℝ) (N j : ℕ) : ℝ :=
  sessionPos α t N j ^ (2 - k) / ∑ i ∈ Finset.Icc 1 N, sessionPos α t N i ^ (2 - k)

noncomputable def sessionShadow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k α : ℝ)
    (t : ℕ → ℝ) (N : ℕ) (y₀ : ℝ) (h : ℕ → E) (y : ℝ) : E :=
  ∑ j ∈ Finset.range N, (Ico (cellEdge α t N y₀ j) (cellEdge α t N y₀ (j + 1))).indicator
    (fun _ => sessionWeight k α t N (j + 1) • h (j + 1)) y

theorem memLp_sessionShadow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k α : ℝ}
    (hk : 1 < k) (hα : 0 < α) {N : ℕ} {t : ℕ → ℝ} (ht : StrictMonoOn t (Icc 1 N)) (y₀ : ℝ)
    (h : ℕ → E) : MemLp (sessionShadow k α t N y₀ h) 2 (petersson k)

theorem exists_rkhs_normKer {k : ℝ} (hk : 0 < k) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Ioi (0 : ℝ)) ℝ),
      ∀ y y' : Ioi (0 : ℝ), RKHS.kernel H y y' 1 = normKer k y y'

-- assumes [CompleteSpace H];
--   hK : ∀ (y y' : ↑(Set.Ioi 0)), (RKHS.kernel H y y') 1 = normKer k ↑y ↑y'
theorem exists_mem_rkhs (hk : 1 < k) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (petersson k)) {C : ℝ}
    (hC : ∀ y, ‖g y‖ ≤ C) (h0 : ∀ y, 1 < y → g y = 0) :
    ∃ F : H, ∀ y : Ioi (0 : ℝ), F y = ∫ y', normKer k y y' * g y' ∂petersson k

theorem shadow_token {k α : ℝ} (hk : 1 < k) (hα : 0 < α) {N : ℕ} {t : ℕ → ℝ}
    (ht : StrictMonoOn t (Icc 1 N)) (y₀ : ℝ) (h : ℕ → ℝ) :
    ∃ hL : MemLp (fun y => ((sessionShadow k α t N y₀ h y : ℝ) : ℂ)) 2 (petersson k),
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H (Ioi (0 : ℝ)) ℝ],
        (∀ y y' : Ioi (0 : ℝ), RKHS.kernel H y y' 1 =
          ((y : ℝ) * y') ^ (1 / 2 : ℝ) * ((y : ℝ) + y') ^ (-k)) →
        ∃ F : H, (∀ y : Ioi (0 : ℝ), F y = ∫ y', ((y : ℝ) * y') ^ (1 / 2 : ℝ) *
            ((y : ℝ) + y') ^ (-k) * sessionShadow k α t N y₀ h y' ∂petersson k) ∧
          ∀ᵐ y ∂petersson k, ∀ hy : y ∈ Ioi (0 : ℝ),
            normOp (zero_lt_one.trans hk) (hL.toLp _) y = (F ⟨y, hy⟩ : ℂ)

theorem truncated_hierarchy (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) :
    (∀ u : Lp ℝ 2 (measK k ε Y), opB k ε Y u =ᵐ[measK k ε Y]
      fun y => ∫ y', (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * u y' ∂(measK k ε Y)) ∧
    ∃ (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (measK k ε Y)), Orthonormal ℝ ψ ∧
      (∀ n, opB k ε Y (ψ n) = σ n • ψ n) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ l, (∃ u ≠ 0, opB k ε Y u = l • u) → ∃ n, l = σ n) ∧
      (∀ n u, opB k ε Y u = σ n • u → ∃ c : ℝ, u = c • ψ n) ∧
      (∀ lam, 0 < lam → StrictAnti fun n => σ n / (σ n + lam)) ∧
      (¬ ∃ c : ℝ, ψ 0 =ᵐ[measK k ε Y] fun _ => c) ∧
      ¬ ∃ c : ℝ, ψ 0 =ᵐ[measK k ε Y] fun y => c * y ^ (-((k - 1) / 2))
```

## Remark 16.11 (On bounded intervals)

With the Neumann condition in `y` the eigenvalues of `L_k` are `0` and `V_0 + n²π²/L²`, `n ≥ 1`; with the Neumann condition in `t` they are `V_0 + n²π²/L²`, `n ≥ 0`. The eigenvalues are simple. The truncated operator does not commute with either realization, since the ground states are not eigenfunctions of it.

```lean
-- ShadowToken.lean
theorem interval_ground_states (k : ℝ) {L : ℝ} (hL : 0 < L) :
    (∀ l, (∃ v v', RobinDom ((k - 1) / 2) L v v' ∧ (∃ t ∈ Icc 0 L, v t ≠ 0) ∧
        ∀ᵐ t ∂RecencyOperator.lebI L, -deriv v' t + ((k - 1) / 2) ^ 2 * v t = l * v t) ↔
      l = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ l = (k - 1) ^ 2 / 4 + (n * Real.pi / L) ^ 2) ∧
    (∀ v v', RobinDom ((k - 1) / 2) L v v' →
      (∀ᵐ t ∂RecencyOperator.lebI L, -deriv v' t + ((k - 1) / 2) ^ 2 * v t = 0 * v t) →
      ∃ c, ∀ t ∈ Icc 0 L, v t = c * Real.exp ((k - 1) / 2 * t)) ∧
    (∀ l, (∃ v v', RobinDom 0 L v v' ∧ (∃ t ∈ Icc 0 L, v t ≠ 0) ∧
        ∀ᵐ t ∂RecencyOperator.lebI L, -deriv v' t + ((k - 1) / 2) ^ 2 * v t = l * v t) ↔
      ∃ n : ℕ, l = (k - 1) ^ 2 / 4 + (n * Real.pi / L) ^ 2) ∧
    ∀ v v', RobinDom 0 L v v' →
      (∀ᵐ t ∂RecencyOperator.lebI L,
        -deriv v' t + ((k - 1) / 2) ^ 2 * v t = (k - 1) ^ 2 / 4 * v t) →
      ∃ c, ∀ t ∈ Icc 0 L, v t = c

theorem const_not_eigen (hk : 0 < k) (hab : a < b) {u : Lp ℝ 2 (lebI a b)} {c₀ : ℝ} (h0 : c₀ ≠ 0)
    (hu : u =ᵐ[lebI a b] fun _ => c₀) (c : ℝ) : Top k 0 a b u ≠ c • u

theorem ground_not_eigen (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {u : Lp ℝ 2 (measK k ε Y)} {c₀ : ℝ}
    (h0 : c₀ ≠ 0) (hu : (k ≠ 1 ∧ u =ᵐ[measK k ε Y] fun _ => c₀) ∨
      u =ᵐ[measK k ε Y] fun y => c₀ * y ^ (-((k - 1) / 2))) (c : ℝ) : opB k ε Y u ≠ c • u

theorem truncated_not_commute {k : ℝ} (hk : 0 < k) :
    (∀ {ε Y : ℝ}, k ≠ 1 → 0 < ε → ε < Y → ¬ ShadowTokens.CommutesWithRecency k ε Y (opB k ε Y) ∧
      ¬ ShadowTokens.IsFunctionOfRecency k ε Y (opB k ε Y)) ∧
    ∀ {L : ℝ}, 0 < L → ¬ ∀ v v', RobinDom 0 L v v' → ∃ w w', RobinDom 0 L w w' ∧
      (∀ t ∈ Icc 0 L, w t = ∫ s in (0 : ℝ)..L, ptFun k (t - s) * v s) ∧
      ∀ᵐ t ∂RecencyOperator.lebI L, -deriv w' t + ((k - 1) / 2) ^ 2 * w t =
        ∫ s in (0 : ℝ)..L, ptFun k (t - s) * (-deriv v' s + ((k - 1) / 2) ^ 2 * v s)
```

## Theorem 16.12 (Variance floor for geometric weights)

For `w_j = (1-ρ)ρ^j/(1-ρ^N)` and i.i.d. noise of mean `0` and variance `σ²`: (1) `E[c_0^{(N)}] = μ_0`; (2) `Var = σ² ∑ w_j² = σ²/N_eff(N)`; (3) `∑ w_j² → (1-ρ)/(1+ρ)`, `N_eff → (1+ρ)/(1-ρ)`, and the variance tends to `σ²(1-ρ)/(1+ρ)`; (4) `c_0^{(N)} → μ_0 + Z` in distribution, `Z = (1-ρ)∑ρ^j ξ_j` with mean `0` and variance `σ²(1-ρ)/(1+ρ)`, and not to `μ_0` in probability if `σ² > 0`.

```lean
-- VarianceFloor.lean
structure IsIID (P : Measure Ω) (ξ : ℕ → Ω → ℝ) (σ : ℝ) : Prop where
  indep : iIndepFun ξ P
  ident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P
  memLp : MemLp (ξ 0) 2 P
  mean : ∫ ω, ξ 0 ω ∂P = 0
  var : ∫ ω, ξ 0 ω ^ 2 ∂P = σ ^ 2

noncomputable def geomWeight (ρ : ℝ) (N j : ℕ) : ℝ := (1 - ρ) * ρ ^ j / (1 - ρ ^ N)

noncomputable def geomMean (ρ μ₀ : ℝ) (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range N, geomWeight ρ N j * (μ₀ + ξ j ω)

noncomputable def geomNeff (ρ : ℝ) (N : ℕ) : ℝ := 1 / ∑ j ∈ range N, geomWeight ρ N j ^ 2

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem integral_geomMean (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) {N : ℕ}
    (hN : N ≠ 0) : ∫ ω, geomMean ρ μ₀ ξ N ω ∂P = μ₀

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem variance_geomMean (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) {N : ℕ}
    (hN : N ≠ 0) :
    variance (geomMean ρ μ₀ ξ N) P = σ ^ 2 * ∑ j ∈ range N, geomWeight ρ N j ^ 2 ∧
      variance (geomMean ρ μ₀ ξ N) P = σ ^ 2 / geomNeff ρ N

-- assumes h0 : 0 < ρ; h1 : ρ < 1
theorem tendsto_sum_geomWeight_sq :
    Tendsto (fun N => ∑ j ∈ range N, geomWeight ρ N j ^ 2) atTop (𝓝 ((1 - ρ) / (1 + ρ)))

-- assumes h0 : 0 < ρ; h1 : ρ < 1
theorem tendsto_geomNeff : Tendsto (geomNeff ρ) atTop (𝓝 ((1 + ρ) / (1 - ρ)))

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem tendsto_variance_geomMean (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) :
    Tendsto (fun N => variance (geomMean ρ μ₀ ξ N) P) atTop
      (𝓝 (σ ^ 2 * ((1 - ρ) / (1 + ρ))))

noncomputable def limitNoise (ρ : ℝ) (ξ : ℕ → Ω → ℝ) (ω : Ω) : ℝ := (1 - ρ) * ∑' j, ρ ^ j * ξ j ω

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem ae_summable_noise (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∀ᵐ ω ∂P, Summable fun j => ρ ^ j * ξ j ω

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem geomMean_tendstoInDistribution (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) :
    TendstoInDistribution (geomMean ρ μ₀ ξ) atTop (fun ω => μ₀ + limitNoise ρ ξ ω) (fun _ => P) P ∧
      ∫ ω, limitNoise ρ ξ ω ∂P = 0 ∧ variance (limitNoise ρ ξ) P = σ ^ 2 * ((1 - ρ) / (1 + ρ))

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem geomMean_not_tendstoInMeasure (h : IsIID P ξ σ) (hσ : σ ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1)
    (μ₀ : ℝ) : ¬ TendstoInMeasure P (geomMean ρ μ₀ ξ) atTop fun _ => μ₀

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem coef_tendstoInDistribution (h : IsIID P ξ σ) (h0 : 0 < ρ) (h1 : ρ < 1) (μ₀ : ℝ) :
    TendstoInDistribution (coef (fun j => ρ ^ j) μ₀ ξ) atTop (fun ω => μ₀ + limitNoise ρ ξ ω)
      (fun _ => P) P
```

## Corollary 16.13 (Absoluteness fails for `k < 2`)

For equally spaced sessions the weights `y_j^{2-k}` are geometric in the age with `ρ = e^{-α(2-k)Δ}`. For `1 < k < 2` the average has the variance floor of Theorem 16.12. For `k = 2` the weights are equal, `N_eff(N) = N`, and the average converges to `μ_0` in probability.

```lean
-- VarianceFloor.lean
theorem session_weight (α Δ k t₀ : ℝ) {N j : ℕ} (hj : j < N) :
    Real.exp (-(α * ((t₀ + (N - 1 : ℕ) * Δ) - (t₀ + j * Δ)))) ^ (2 - k) =
      Real.exp (-(α * (2 - k) * Δ)) ^ (N - 1 - j)

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem absoluteness_fails (h : IsIID P ξ σ) {α Δ k : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hk : k < 2)
    (μ₀ : ℝ) :
    let ρ := Real.exp (-(α * (2 - k) * Δ))
    (0 < ρ ∧ ρ < 1) ∧ (petersson α Δ k = fun j => ρ ^ j) ∧
    (∀ N ≠ 0, ∫ ω, coef (petersson α Δ k) μ₀ ξ N ω ∂P = μ₀) ∧
    Tendsto (neff (petersson α Δ k)) atTop (𝓝 ((1 + ρ) / (1 - ρ))) ∧
    TendstoInDistribution (coef (petersson α Δ k) μ₀ ξ) atTop (fun ω => μ₀ + limitNoise ρ ξ ω)
      (fun _ => P) P ∧
    ∫ ω, (μ₀ + limitNoise ρ ξ ω) ∂P = μ₀ ∧
    variance (fun ω => μ₀ + limitNoise ρ ξ ω) P = σ ^ 2 * ((1 - ρ) / (1 + ρ)) ∧
    (σ ≠ 0 → ¬ TendstoInMeasure P (coef (petersson α Δ k) μ₀ ξ) atTop fun _ => μ₀)

-- assumes [MeasureTheory.IsProbabilityMeasure P]
theorem absoluteness_two (h : IsIID P ξ σ) (α Δ μ₀ : ℝ) :
    (∀ N j, j < N → weight (petersson α Δ 2) N j = 1 / N) ∧
      (∀ N, neff (petersson α Δ 2) N = N) ∧
      TendstoInMeasure P (coef (petersson α Δ 2) μ₀ ξ) atTop fun _ => μ₀
```

## Remark 16.15 (Nested intervals), the last statement

The projections onto the ground states, that is the constants, do not commute with the extension by zero from `X_A` to `X_B` if `X_A ≠ X_B` and `∫_{X_A} f dμ_P ≠ 0`.

```lean
-- RawKernel.lean
theorem nested_projectors {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : Set X}
    (hA : MeasurableSet A) (hBm : MeasurableSet B) (hAB : A ⊆ B) (hB : μ B ≠ ⊤)
    (hBA : μ (B \ A) ≠ 0) {f : X → ℝ}
    (hf : ∫ x in A, f x ∂μ ≠ 0) :
    ¬ ((fun _ => ⨍ y in B, A.indicator f y ∂μ) =ᵐ[μ.restrict B]
      A.indicator fun _ => ⨍ y in A, f y ∂μ)
```

## Lemma 16.18 (Schoenberg condition for `sech^k`)

For `|Re z| < k/2` the bilateral Laplace transform of `(2cosh(t/2))^{-k}` is `Γ(k/2+z)Γ(k/2-z)/Γ(k)`. Its reciprocal is entire, with zeros exactly at `±(k/2+n)`. The function is a Pólya frequency function of infinite order.

```lean
-- TotalPositivity.lean
theorem laplace_ptFun (hk : 0 < k) {z : ℂ} (hz : |z.re| < k / 2) :
    Integrable (fun t : ℝ => cexp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ)) ∧
      ∫ t : ℝ, cexp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ) =
        Gamma (k / 2 + z) * Gamma (k / 2 - z) / Gamma k

noncomputable def recipSymbol (k : ℝ) (z : ℂ) : ℂ :=
  Gamma k * ((Gamma (k / 2 + z))⁻¹ * (Gamma (k / 2 - z))⁻¹)

theorem recipSymbol_spec (hk : 0 < k) :
    (∀ z : ℂ, |z.re| < k / 2 → recipSymbol k z =
      (∫ t : ℝ, cexp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ))⁻¹) ∧
    Differentiable ℂ (recipSymbol k) ∧
    ∀ z, recipSymbol k z = 0 ↔ ∃ n : ℕ, z = (k / 2 + n : ℝ) ∨ z = -(k / 2 + n : ℝ)

structure IsPFInfty (φ : ℝ → ℝ) : Prop where
  measurable : Measurable φ
  two_points : ∃ x y, x ≠ y ∧ φ x ≠ 0 ∧ φ y ≠ 0
  minors : ∀ (n : ℕ) (x y : Fin n → ℝ), StrictMono x → StrictMono y →
    0 ≤ (Matrix.of fun i j => φ (x i - y j)).det

theorem isPFInfty_sech (hk : 0 < k) : IsPFInfty fun t => (2 * Real.cosh (t / 2)) ^ (-k)
```

## Lemma 16.19 (Strict total positivity of `K_{k,α}`)

`det [K_{k,α}(t_i, s_j)] > 0` for `t_1 < ⋯ < t_n`, `s_1 < ⋯ < s_n`, for every `k > 0` and `α ∈ ℝ`.

```lean
-- TotalPositivity.lean
noncomputable def defKer (k α t s : ℝ) : ℝ :=
  Real.exp (-(α * (t + s) / 2)) * (2 * Real.cosh ((t - s) / 2)) ^ (-k)

theorem defKer_det_pos (hk : 0 < k) (α : ℝ) {n : ℕ} {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : StrictMono s) : 0 < (Matrix.of fun i j => defKer k α (t i) (s j)).det
```

## Lemma 16.20 (Positive definiteness of `S_α`)

`⟨S_α f, f⟩ > 0` for every nonzero `f ∈ L²([a,b], dt)`.

```lean
-- TotalPositivity.lean
noncomputable def deformS (k α a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) := Top k α a b

theorem deformS_ae (α : ℝ) (f : Lp ℝ 2 (lebI a b)) :
    deformS k α a b f =ᵐ[lebI a b] fun t => ∫ s in Ioc a b, defKer k α t s * f s

theorem deformS_pos (hk : 0 < k) (hab : a < b) (α : ℝ) {f : Lp ℝ 2 (lebI a b)} (hf : f ≠ 0) :
    0 < ⟪deformS k α a b f, f⟫
```

## Theorem 16.21 (Total-positivity hierarchy theorem)

`T_α` on `L²([a,b], e^{-αt}dt)` is compact, self-adjoint and positive, its eigenvalues are simple, `σ_0 > σ_1 > ⋯ > 0`, and the `n`-th eigenfunction has exactly `n` sign changes in `(a,b)`.

```lean
-- TotalPositivity.lean
noncomputable def deformOp (k α a b : ℝ) : Lp ℝ 2 (measA α a b) →L[ℝ] Lp ℝ 2 (measA α a b) :=
  opA k α a b

theorem deformOp_ae (hab : a < b) (α : ℝ) (f : Lp ℝ 2 (measA α a b)) :
    deformOp k α a b f =ᵐ[measA α a b]
      fun t => ∫ s in Ioc a b, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s * Real.exp (-α * s)

theorem deformOp_unitary (k α : ℝ) (hab : a < b) :
    ∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (deformOp k α a b f) = deformS k α a b (U f)

theorem deformOp_hierarchy (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (IsCompactOperator (deformOp k α a b) ∧ (deformOp k α a b).IsSymmetric ∧
      ∀ u, u ≠ 0 → 0 < ⟪deformOp k α a b u, u⟫) ∧
    ∃ (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (measA α a b)), Orthonormal ℝ ψ ∧
      (∀ n, deformOp k α a b (ψ n) = σ n • ψ n) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ l, (∃ u ≠ 0, deformOp k α a b u = l • u) ↔ ∃ n, l = σ n) ∧
      (∀ n u, deformOp k α a b u = σ n • u → ∃ c : ℝ, u = c • ψ n) ∧
      ∀ n, ∃ f : ℝ → ℝ, Continuous f ∧ ψ n =ᵐ[measA α a b] f ∧ HasNodes f a b n
```

## Corollary 16.22 (Fidelity hierarchy across `α`)

`F_n(α) = σ_n(α)/(σ_n(α)+λ)` satisfies `F_0(α) > F_1(α) > ⋯` for every `λ > 0` and `α ∈ ℝ`.

```lean
-- TotalPositivity.lean
theorem deformOp_fidelity (hk : 0 < k) (hab : a < b) (α : ℝ) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measA α a b)} (he : EigenSeq (deformOp k α a b) σ ψ) {lam : ℝ}
    (hl : 0 < lam) : StrictAnti fun n => σ n / (σ n + lam)

theorem deformOp_eigenSeq (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (∃ ψ, EigenSeq (deformOp k α a b) (sigma k α a b) ψ) ∧
      ∀ σ ψ, EigenSeq (deformOp k α a b) σ ψ → σ = sigma k α a b
```

## Theorem 18.1 (Successive enlargement principle)

For a chain `𝔐_1 ⊆ ⋯ ⊆ 𝔐_n` of `G`-stable subspaces that contain the defects, the classes `[D(F)]_{𝔐_i}` correspond under the induced maps, and a class that vanishes stays zero. A map of the chain can send a nonzero class to zero.

```lean
-- Cohomology.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem successive_enlargement {ι : Type*} [Preorder ι] [OrderBot ι] {N : ι → Submodule K M}
    (hmono : Monotone N) (hs : ∀ i, ∀ g : G, ∀ a ∈ N i, op g • a ∈ N i) {F : M}
    (h1 : ∀ g : G, defect F g ∈ N ⊥) :
    ∃ hF : ∀ i, IsCoefficientModule G (N i) F,
      (∀ i j (hij : i ≤ j), H1map (hmono hij) (defClass (hF i)) = defClass (hF j)) ∧
      ∀ i j, i ≤ j → defClass (hF i) = 0 → defClass (hF j) = 0
```

```lean
-- Enlargement.lean
theorem enlargement_kills :
    ∃ c : H1 (Multiplicative ℤ) constMod, c ≠ 0 ∧ H1map constMod_le c = 0
```

## Section 18.2, the cocycle of an equivariant pseudo-measure

Let `μ(α,β)` satisfy the chain identities and `μ(γ⁻¹α, γ⁻¹β) = μ(α,β)|γ`. Then `c_γ = μ(γ⁻¹α₀, α₀)` satisfies `c_{γη} = c_γ|η + c_η`.

```lean
-- PseudoMeasure.lean
structure IsPseudoMeasure (μ : P → P → W) : Prop where
  /-- `μ(α, α) = 0` -/
  diag : ∀ a, μ a a = 0
  /-- `μ(α, β) + μ(β, α) = 0` -/
  symm : ∀ a b, μ a b + μ b a = 0
  /-- `μ(α, β) + μ(β, γ) + μ(γ, α) = 0` -/
  triangle : ∀ a b c, μ a b + μ b c + μ c a = 0

theorem pseudoMeasure_isCocycle {μ : P → P → W} (hμ : IsPseudoMeasure μ)
    (heq : ∀ (g : G) (a b : P), μ (g⁻¹ • a) (g⁻¹ • b) = op g • μ a b) (a₀ : P) :
    IsCocycle fun g : G => μ (g⁻¹ • a₀) a₀
```

## Theorem 18.5 (Renormalized shadow factorization), the algebraic part

Let `H` be a connected graded commutative Hopf algebra, `A` a commutative algebra and `R : A → A` a linear idempotent map with `R(a)R(b) + R(ab) = R(aR(b)) + R(R(a)b)`. Every character `φ : H → A` has a unique factorization `φ = φ₋⁻¹ ⋆ φ₊` into characters with `φ₋(ker ε) ⊆ R(A)` and `φ₊(ker ε) ⊆ ker R`. On `ker ε`: `φ₋(X) = -R(φ(X) + ∑ φ₋(X')φ(X''))` and `φ₊(X) = (1-R)(φ(X) + ∑ φ₋(X')φ(X''))`.

```lean
-- RotaBaxter.lean
structure IsRotaBaxterProj {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (R : A →ₗ[K] A) : Prop where
  idem : ∀ a, R (R a) = R a
  rb : ∀ a b, R a * R b + R (a * b) = R (a * R b) + R (R a * b)

structure IsConnectedGraded (𝒜 : ℕ → Submodule K H) : Prop where
  zero_eq : 𝒜 0 = K ∙ (1 : H)
  comul_mem : ∀ n, ∀ x ∈ 𝒜 n, comul (R := K) x ∈
    ⨆ p ∈ Finset.antidiagonal n, Submodule.map₂ (TensorProduct.mk K H H) (𝒜 p.1) (𝒜 p.2)

theorem IsConnectedGraded.exists_reduced (h𝒜 : IsConnectedGraded 𝒜) {n : ℕ} (hn : 0 < n) {x : H}
    (hx : x ∈ 𝒜 n) :
    ∃ (r : ℕ) (d : Fin r → ℕ × ℕ) (a b : Fin r → H),
      (∀ i, 0 < (d i).1 ∧ 0 < (d i).2 ∧ (d i).1 + (d i).2 = n) ∧ (∀ i, a i ∈ 𝒜 (d i).1) ∧
      (∀ i, b i ∈ 𝒜 (d i).2) ∧
      comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x + ∑ i, a i ⊗ₜ[K] b i
```

```lean
-- Birkhoff.lean
-- assumes h𝒜 : IsConnectedGraded 𝒜; hR : IsRotaBaxterProj R
noncomputable def birkhoffMinus (φ : H →ₐ[K] A) : H →ₐ[K] A :=
  AlgHom.ofLinearMap (minusLin 𝒜 R φ) (minusLin_isFactor h𝒜 hR).one
    ((minusLin_isFactor h𝒜 hR).map_mul h𝒜 hR)

-- assumes h𝒜 : IsConnectedGraded 𝒜; hR : IsRotaBaxterProj R
noncomputable def birkhoffPlus (φ : H →ₐ[K] A) : H →ₐ[K] A :=
  (toConv (birkhoffMinus h𝒜 hR φ) * toConv φ).ofConv

noncomputable def charInv (a : H →ₐ[K] A) : H →ₐ[K] A :=
  a.comp (HopfAlgebra.antipodeAlgHom K H)

theorem charInv_mul (a : H →ₐ[K] A) :
    toConv (charInv a) * toConv a = 1 ∧ toConv a * toConv (charInv a) = 1

structure IsBirkhoff (R : A →ₗ[K] A) (φ : H →ₐ[K] A) (p : (H →ₐ[K] A) × (H →ₐ[K] A)) : Prop where
  factor : toConv φ = toConv (charInv p.1) * toConv p.2
  minus_mem : ∀ x, counit (R := K) x = 0 → p.1 x ∈ LinearMap.range R
  plus_mem : ∀ x, counit (R := K) x = 0 → p.2 x ∈ LinearMap.ker R

-- assumes h𝒜 : IsConnectedGraded 𝒜; hR : IsRotaBaxterProj R
theorem birkhoff_exists (φ : H →ₐ[K] A) :
    IsBirkhoff R φ (birkhoffMinus h𝒜 hR φ, birkhoffPlus h𝒜 hR φ)

-- assumes h𝒜 : IsConnectedGraded 𝒜; hR : IsRotaBaxterProj R
theorem birkhoff_factorization (φ : H →ₐ[K] A) :
    ∃! p : (H →ₐ[K] A) × (H →ₐ[K] A), IsBirkhoff R φ p

-- assumes hR : IsRotaBaxterProj R
theorem birkhoff_recursion {φ : H →ₐ[K] A} {p : (H →ₐ[K] A) × (H →ₐ[K] A)} (hp : IsBirkhoff R φ p)
    {r : ℕ} {X : H} {X' X'' : Fin r → H} (hX : counit (R := K) X = 0)
    (hΔ : comul (R := K) X = X ⊗ₜ[K] 1 + 1 ⊗ₜ[K] X + ∑ i, X' i ⊗ₜ[K] X'' i) :
    p.1 X = -R (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) ∧
      p.2 X = (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) - R (φ X + ∑ i, p.1 (X' i) * φ (X'' i))
```

## Theorem 18.5, the last paragraph: the recursion over sub-arrangements

The paper makes a hypothesis: there is a connected graded commutative Hopf algebra with elements `X_i`, the arrangements of decorated walls, such that `ε(X_i) = 0` and `Δ(X_i) = X_i ⊗ 1 + 1 ⊗ X_i + ∑_{j ∈ sub i} X_j ⊗ X_i/X_j`. In Lean this is `IsWallCoproduct`. Then every character `φ` has a unique factorization `φ = φ₋⁻¹ ⋆ φ₊`, and with `W_i = φ(X_i) + ∑_{j ∈ sub i} φ₋(X_j) φ(X_i/X_j)` one has `φ₋(X_i) = -R(W_i)` and `φ₊(X_i) = (1 - R)(W_i)`.

Neither the paper nor the library constructs such an algebra for wall data. The criterion for the invariance of `φ₊` is `birkhoff_invariant_iff` in the library `MockEnding`.

```lean
-- WallFactorization.lean
structure IsWallCoproduct (K : Type*) [CommRing K] [HopfAlgebra K H] (X : ι → H)
    (sub : ι → Finset ι) (quot : ι → ι → ι) : Prop where
  counit_eq : ∀ i, counit (R := K) (X i) = 0
  comul_eq : ∀ i, comul (R := K) (X i) =
    X i ⊗ₜ[K] 1 + 1 ⊗ₜ[K] X i + ∑ j ∈ sub i, X j ⊗ₜ[K] X (quot i j)

theorem isWallCoproduct_of_primitive {x : H} (h0 : counit (R := K) x = 0)
    (hx : comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x) :
    IsWallCoproduct K (fun _ : Unit => x) (fun _ => ∅) fun _ _ => ()

theorem wall_recursion (hR : IsRotaBaxterProj R) (hX : IsWallCoproduct K X sub quot)
    {φ : H →ₐ[K] A} {p : (H →ₐ[K] A) × (H →ₐ[K] A)} (hp : IsBirkhoff R φ p) (i : ι) :
    p.1 (X i) = -R (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) ∧
      p.2 (X i) = (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) -
        R (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) ∧
      p.2 (X i) = (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) + p.1 (X i)

theorem wall_factorization {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜] (h𝒜 : IsConnectedGraded 𝒜)
    (hR : IsRotaBaxterProj R) (hX : IsWallCoproduct K X sub quot) (φ : H →ₐ[K] A) :
    ∃! p : (H →ₐ[K] A) × (H →ₐ[K] A), IsBirkhoff R φ p ∧ ∀ i,
      p.1 (X i) = -R (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) ∧
      p.2 (X i) = (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) -
        R (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) ∧
      p.2 (X i) = (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) + p.1 (X i)
```

## Problem 20.3 (Representation lift), the criterion

There are `F_1 = F, F_2, …, F_n` and a constant representation `ρ : Γ → GL_n(ℂ)` with `𝐆|γ = ρ(γ)𝐆` for `𝐆 = (F_1, …, F_n)ᵀ` if and only if the functions `F|γ` span a finite-dimensional space.

```lean
-- PseudoMeasure.lean
-- assumes [SMulCommClass Gᵐᵒᵖ K M]
theorem representation_lift (F : M) :
    (∃ (n : ℕ) (v : Fin (n + 1) → M) (ρ : G →* Matrix.GeneralLinearGroup (Fin (n + 1)) K),
      v 0 = F ∧ ∀ (g : G) (i : Fin (n + 1)), op g • v i = ∑ j, (ρ g).1 i j • v j) ↔
    FiniteDimensional K (Submodule.span K (Set.range fun g : G => op g • F))

theorem representation_lift_slash {G X : Type*} [Group G] [MulAction G X] {J : G → X → ℂˣ}
    (hJ : IsAutomorphyFactor J) (F : SlashFun hJ) :
    (∃ (n : ℕ) (v : Fin (n + 1) → SlashFun hJ)
        (ρ : G →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ),
      v 0 = F ∧ ∀ (g : G) (i : Fin (n + 1)), op g • v i = ∑ j, (ρ g).1 i j • v j) ↔
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : G => op g • F))
```

## Problem 20.3 (Representation lift), the criterion for a subgroup

For a subgroup `H` of `Γ` there are `F_1 = F, F_2, …, F_n` and a representation `ρ : H → GL_n(ℂ)` with `𝐆|γ = ρ(γ)𝐆` for all `γ ∈ H`, where `𝐆 = (F_1, …, F_n)ᵀ`, if and only if the functions `F|γ`, `γ ∈ H`, span a finite-dimensional space. In Lean `Γ` is any group and `F` an element of any vector space over a field with a right action of `Γ`. The number `n ≥ 1` is `n + 1` in Lean, and `F|γ = op γ • F`.

```lean
-- RepresentationLift.lean
theorem representation_lift_subgroup {K M G : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Group G] [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M] (H : Subgroup G) (F : M) :
    (∃ (n : ℕ) (v : Fin (n + 1) → M) (ρ : H →* Matrix.GeneralLinearGroup (Fin (n + 1)) K),
      v 0 = F ∧ ∀ (g : H) (i : Fin (n + 1)), op (g : G) • v i = ∑ j, (ρ g).1 i j • v j) ↔
    FiniteDimensional K (Submodule.span K (range fun g : H => op (g : G) • F))
```

## Remark 20.4 (The half-lattice face)

If the cusps `γ_i⁻¹(i∞)` of some `γ_i ∈ Γ₀(4f²)` are pairwise different, then the functions `P_χ|γ_i` are linearly independent. One function for each cusp gives a basis of the span of all `P_χ|γ`. The span has infinite dimension, also for `γ` in a subgroup of finite index. So no finite `n` works in Problem 20.3 for `F = P_χ`, for `Γ₀(4f²)` and for its subgroups of finite index. In Lean the character `χ` modulo `f` is odd and can be imprimitive. The hypothesis `c_i d_j ≠ c_j d_i` says that the cusps `-d_i/c_i` in `ℙ¹(ℚ)` are different, with the cusp `∞` for `c = 0`.

```lean
-- RepresentationLift.lean
-- assumes [NeZero f]
theorem linearIndependent_slash_halfProj (hodd : χ.Odd) {ι : Type*} (g : ι → Gamma0 (4 * f ^ 2))
    (hg : ∀ i j, i ≠ j →
      (g i).1.1 1 0 * (g j).1.1 1 1 ≠ (g j).1.1 1 0 * (g i).1.1 1 1) :
    LinearIndependent ℂ fun i => op (g i) • halfProj χ

lemma slash_halfProj_of_same_cusp (hodd : χ.Odd) {g h : Gamma0 (4 * f ^ 2)}
    (e : g.1.1 1 0 * h.1.1 1 1 = h.1.1 1 0 * g.1.1 1 1) :
    op g • halfProj χ = op h • halfProj χ ∨ op g • halfProj χ = -(op h • halfProj χ)

-- assumes [NeZero f]
theorem halfProj_basis (hodd : χ.Odd) {ι : Type*} (g : ι → Gamma0 (4 * f ^ 2))
    (hg : ∀ i j, i ≠ j →
      (g i).1.1 1 0 * (g j).1.1 1 1 ≠ (g j).1.1 1 0 * (g i).1.1 1 1)
    (hall : ∀ h : Gamma0 (4 * f ^ 2), ∃ i,
      h.1.1 1 0 * (g i).1.1 1 1 = (g i).1.1 1 0 * h.1.1 1 1) :
    LinearIndependent ℂ (fun i => op (g i) • halfProj χ) ∧
      Submodule.span ℂ (range fun i => op (g i) • halfProj χ) =
        Submodule.span ℂ (range fun h : Gamma0 (4 * f ^ 2) => op h • halfProj χ)

lemma exists_cusp_representatives (N : ℕ) : ∃ (ι : Type) (g : ι → Gamma0 N),
    (∀ i j, i ≠ j → (g i).1.1 1 0 * (g j).1.1 1 1 ≠ (g j).1.1 1 0 * (g i).1.1 1 1) ∧
      ∀ h : Gamma0 N, ∃ i, h.1.1 1 0 * (g i).1.1 1 1 = (g i).1.1 1 0 * h.1.1 1 1

-- assumes [NeZero f]
theorem halfProj_span_infinite (hodd : χ.Odd) :
    ¬ FiniteDimensional ℂ (Submodule.span ℂ
      (range fun g : Gamma0 (4 * f ^ 2) => op g • halfProj χ))

-- assumes [NeZero f]
theorem halfProj_span_infinite_of_finiteIndex (hodd : χ.Odd)
    (H : Subgroup (Gamma0 (4 * f ^ 2))) (hH : H.index ≠ 0) :
    ¬ FiniteDimensional ℂ (Submodule.span ℂ
      (range fun g : H => op (g : Gamma0 (4 * f ^ 2)) • halfProj χ))

-- assumes [NeZero f]
theorem halfProj_no_representation (hodd : χ.Odd) :
    ¬ ∃ (n : ℕ) (v : Fin (n + 1) → SlashFun (jChi_cocycle χ))
      (ρ : Gamma0 (4 * f ^ 2) →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ),
      v 0 = halfProj χ ∧
        ∀ (g : Gamma0 (4 * f ^ 2)) (i : Fin (n + 1)), op g • v i = ∑ j, (ρ g).1 i j • v j

-- assumes [NeZero f]
theorem halfProj_no_representation_of_finiteIndex (hodd : χ.Odd)
    (H : Subgroup (Gamma0 (4 * f ^ 2))) (hH : H.index ≠ 0) :
    ¬ ∃ (n : ℕ) (v : Fin (n + 1) → SlashFun (jChi_cocycle χ))
      (ρ : H →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ), v 0 = halfProj χ ∧
        ∀ (g : H) (i : Fin (n + 1)),
          op (g : Gamma0 (4 * f ^ 2)) • v i = ∑ j, (ρ g).1 i j • v j
```

## Remark 20.4, the formula for `P_χ|γ` on the ray

For `c ≠ 0` and `η > 0`, `(P_χ|γ)(-d/c + iη) = sgn(c) (i/√2) ∫_0^η Θ_χ(-d/c + it) (η - t)^{-1/2} dt`. By Lemma 11.2 the limits of `C I_γ` from the left and from the right at the point `-d/c + iη` are `P_χ ± sgn(c) P_χ|γ`, and the difference of the limits of `I_γ` is `2 e^{3πi/4} ∫_0^η Θ_χ(-d/c + it) (η - t)^{-1/2} dt`. The paper does not state that there is an `η > 0` for which this integral is not zero.

```lean
-- RepresentationLift.lean
-- assumes [NeZero f]
theorem eichlerC_mul_periodInt (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) :
    ((τ : ℂ).re < cuspPt g.1 → eichlerC * periodInt χ g.1 τ =
      halfProj χ τ + Real.sign (g.1.1 1 0 : ℝ) * (op g • halfProj χ) τ) ∧
    (cuspPt g.1 < (τ : ℂ).re → eichlerC * periodInt χ g.1 τ =
      halfProj χ τ - Real.sign (g.1.1 1 0 : ℝ) * (op g • halfProj χ) τ)
```

```lean
-- PeriodJump.lean
noncomputable def abelInt {f : ℕ} (χ : DirichletCharacter ℂ f) (g : SL(2, ℤ)) (η : ℝ) : ℂ :=
  ∫ t in Ioo 0 η, unaryTheta (fun n => χ n) (cuspPt g + t * I) *
    ((η - t) ^ (-(1 / 2) : ℝ) : ℝ)

-- assumes [NeZero f]
theorem periodInt_jump (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) (η : ℝ) :
    Tendsto (fun δ : ℝ => periodInt χ g.1 (cuspPt g.1 - δ + η * I) -
      periodInt χ g.1 (cuspPt g.1 + δ + η * I)) (𝓝[>] 0)
      (𝓝 (2 * cexp (3 * Real.pi / 4 * I) * abelInt χ g.1 η))

-- assumes [NeZero f]
theorem tendsto_periodInt_side (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) :
    Tendsto (periodInt χ g.1) (𝓝[{w | w.re < cuspPt g.1}] (τ : ℂ)) (𝓝 (eichlerC⁻¹ *
        (halfProj χ τ + Real.sign (g.1.1 1 0 : ℝ) * (op g • halfProj χ) τ))) ∧
      Tendsto (periodInt χ g.1) (𝓝[{w | cuspPt g.1 < w.re}] (τ : ℂ)) (𝓝 (eichlerC⁻¹ *
        (halfProj χ τ - Real.sign (g.1.1 1 0 : ℝ) * (op g • halfProj χ) τ)))

lemma eichlerC_mul_exp : eichlerC * cexp (3 * Real.pi / 4 * I) = I / (√2 : ℝ)

-- assumes [NeZero f]
theorem slash_halfProj_ray (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    {τ : UpperHalfPlane} (hτ : (τ : ℂ).re = cuspPt g.1) :
    (op g • halfProj χ) τ = Real.sign (g.1.1 1 0 : ℝ) *
      (I / (√2 : ℝ)) * abelInt χ g.1 (τ : ℂ).im

-- assumes [NeZero f]
theorem abelInt_not_zero (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ abelInt χ g.1 η ≠ 0
```
