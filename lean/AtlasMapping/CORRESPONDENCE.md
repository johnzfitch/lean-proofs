# A Mapping Calculus for the Hyperbolic Atlas: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`hyperbolic-atlas-mapping`](https://github.com/johnzfitch/hyperbolic-atlas-mapping). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Section 2.1 and Table 1: the parameter ρ

`ρ = ½ ∑ m_α α` is the half-sum of the positive restricted roots. For `ℍⁿ_ℝ` it is `(n-1)/2`, for `ℍⁿ_ℂ` it is `n`, for `ℍⁿ_ℍ` it is `2n+1`, and for `ℍ²_𝕆` it is `11`. The real dimensions are `n`, `2n`, `4n`.

In Lean `rootSpaceF 𝔽 i c` is the space of the `X` in `𝔰𝔲(n,1;𝔽)` with `[H, X] = c X`, where `H` is the boost in the plane of `x₀` and `x_i`. The half-sum is evaluated at `H`. For the octonions the multiplicities `d(n-1)` and `d-1` with `d = 8` are taken as given.

```lean
-- Lorentz.lean
abbrev so1 (n : ℕ) := so' (Fin n) (Fin 1) ℝ

instance so1_isSimple [Nontrivial m] : LieAlgebra.IsSimple ℝ (so' m (Fin 1) ℝ) where
  eq_bot_or_eq_top I := or_iff_not_imp_left.2 (ideal_eq_top I)
  non_abelian := by
    intro h
    obtain ⟨i, j, hij⟩ := exists_pair_ne m
    have h1 := h.trivial (el 0 (Pi.single i 1)) (el (wedge (Pi.single i 1) (Pi.single j 1)) 0)
    rw [lie_boost, el_eq_zero, neg_eq_zero, wedge_mulVec] at h1
    have h2 := congrFun h1.2 j
    simp [hij] at h2

theorem finrank_so1 (n : ℕ) : finrank ℝ (so1 n) = n * (n + 1) / 2

def rootSpace (e : m → ℝ) : Submodule ℝ (so' m (Fin 1) ℝ) where
  carrier := {X | ⁅el 0 e, X⁆ = X}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    rw [lie_add, hX, hY]
  zero_mem' := lie_zero _
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at *
    rw [lie_smul, hX]

theorem mem_rootSpace_iff {e : m → ℝ} (he : e ⬝ᵥ e = 1) (X : so' m (Fin 1) ℝ) :
    X ∈ rootSpace e ↔ ∃ w : m → ℝ, w ⬝ᵥ e = 0 ∧ X = el (wedge e w) w

theorem finrank_rootSpace {e : m → ℝ} (he : e ⬝ᵥ e = 1) :
    finrank ℝ (rootSpace e) + 1 = Fintype.card m
```

```lean
-- Fields.lean
def commutators : Submodule ℝ 𝔽 := Submodule.span ℝ {x | ∃ a b : 𝔽, x = a * b - b * a}

def formJ : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) 𝔽 := diagonal (Sum.elim (fun _ => 1) fun _ => -1)

-- assumes [StarModule ℝ 𝔽]
def su1 : LieSubalgebra ℝ (Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) 𝔽) where
  carrier := {X | Xᴴ * formJ 𝔽 m = -(formJ 𝔽 m * X) ∧ trace X ∈ commutators 𝔽}
  add_mem' {X Y} hX hY := by
    refine ⟨?_, by rw [trace_add]; exact Submodule.add_mem _ hX.2 hY.2⟩
    rw [conjTranspose_add, Matrix.add_mul, hX.1, hY.1, Matrix.mul_add, neg_add]
  zero_mem' := by simp
  smul_mem' c X hX := by
    refine ⟨?_, by rw [trace_smul]; exact Submodule.smul_mem _ c hX.2⟩
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, hX.1, Matrix.mul_smul, smul_neg]
  lie_mem' {X Y} hX hY := by
    refine ⟨?_, trace_lie_mem X Y⟩
    change (X * Y - Y * X)ᴴ * _ = -(_ * (X * Y - Y * X))
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, hX.1, hY.1, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hX.1, hY.1]
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel

theorem su1_real : su1 ℝ m = so' m (Fin 1) ℝ

theorem mem_su1_complex (X : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) ℂ) :
    X ∈ su1 ℂ m ↔ Xᴴ * formJ ℂ m = -(formJ ℂ m * X) ∧ trace X = 0

theorem mem_su1_quaternion (X : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) ℍ[ℝ]) :
    X ∈ su1 ℍ[ℝ] m ↔ Xᴴ * formJ ℍ[ℝ] m = -(formJ ℍ[ℝ] m * X)
```

```lean
-- Roots.lean
-- assumes [StarModule ℝ 𝔽]
def boostF (i : m) : su1 𝔽 m :=
  ⟨fromBlocks 0 (replicateCol (Fin 1) (Pi.single i 1)) (replicateRow (Fin 1) (Pi.single i 1)) 0, by
    rw [mem_su1_iff]
    refine ⟨fun _ _ => by simp, fun j => ?_, by simp, by simp [trace]⟩
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]⟩

-- assumes [StarModule ℝ 𝔽]
def rootSpaceF (i : m) (c : ℝ) : Submodule ℝ (su1 𝔽 m) where
  carrier := {X | ⁅boostF 𝔽 i, X⁆ = c • X}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    rw [lie_add, hX, hY, smul_add]
  zero_mem' := by simp
  smul_mem' b X hX := by
    simp only [Set.mem_ofPred_eq] at *
    rw [lie_smul, hX, smul_comm]

-- assumes [StarModule ℝ 𝔽]
theorem eigenvalue_ad_boostF {i : m} {c : ℝ} {X : su1 𝔽 m} (hX : X ∈ rootSpaceF 𝔽 i c)
    (h0 : X ≠ 0) : c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]
theorem finrank_rootSpaceF_one (i : m) :
    finrank ℝ (rootSpaceF 𝔽 i 1) + finrank ℝ 𝔽 = Fintype.card m * finrank ℝ 𝔽

-- assumes [StarModule ℝ 𝔽]
theorem finrank_rootSpaceF_two (i : m) :
    finrank ℝ (rootSpaceF 𝔽 i 2) = finrank ℝ (skewAdjoint.submodule ℝ 𝔽)

-- assumes [StarModule ℝ 𝔽]
noncomputable def halfSum (i : m) : ℝ :=
  ((finrank ℝ (rootSpaceF 𝔽 i 1) : ℝ) * 1 + (finrank ℝ (rootSpaceF 𝔽 i 2) : ℝ) * 2) / 2

theorem halfSum_values {n : ℕ} (i : Fin n) :
    halfSum ℝ i = rho n ∧ halfSum ℂ i = n ∧ halfSum ℍ[ℝ] i = 2 * n + 1

-- assumes [StarModule ℝ 𝔽]
def pSpace : Submodule ℝ (su1 𝔽 m) where
  carrier := {X | cartanF X = -X}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hX, smul_neg]

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]
theorem finrank_pSpace : finrank ℝ (pSpace 𝔽 m) = Fintype.card m * finrank ℝ 𝔽
```

```lean
-- Ladder.lean
noncomputable def rho (n : ℕ) : ℝ := ((n : ℝ) - 1) / 2

theorem rho_eq_multiplicity {n : ℕ} {e : Fin n → ℝ} (he : e ⬝ᵥ e = 1) :
    rho n = (finrank ℝ (rootSpace e) : ℝ) / 2

noncomputable def rhoField (d n : ℕ) : ℝ := ((d : ℝ) * (n - 1) + 2 * (d - 1)) / 2

theorem rhoField_values (n : ℕ) :
    rhoField 1 n = rho n ∧ rhoField 2 n = n ∧ rhoField 4 n = 2 * n + 1 ∧ rhoField 8 2 = 11 ∧
      ∀ d, rhoField d (n + 1) - rhoField d n = d / 2
```

## Section 2.2: morphisms

A morphism of `ℋ`, or of type (a), is a smooth equivariant map of pairs `(G_X, K_X) → (G_Y, K_Y)` whose map `X → Y` is a totally geodesic isometric embedding. The families M1 and M2 are of this type. The other families need not come from homomorphisms `G_X → G_Y`: for `n ≥ 3` every homomorphism from `𝔰𝔬(n,1)` to `𝔰𝔬(n+1)` (M3) or to `𝔰𝔩₂(ℝ)` (M7) is zero.

In Lean a pair is a finite-dimensional real Lie algebra with an involution, and a morphism is a homomorphism that maps `𝔨_X` into `𝔨_Y`. It belongs to a constant map when it maps `𝔤_X` into `𝔨_Y`. `Emb` keeps the homomorphisms whose map `X → Y` is an immersion.

```lean
-- Pairs.lean
structure SymPair where
  /-- the Lie algebra -/
  alg : Type
  [lieRing : LieRing alg]
  [lieAlgebra : LieAlgebra ℝ alg]
  [finiteDimensional : FiniteDimensional ℝ alg]
  /-- the involution -/
  θ : alg ≃ₗ⁅ℝ⁆ alg
  θ_θ : ∀ x, θ (θ x) = x

@[ext] structure Hom (X Y : SymPair) where
  /-- the homomorphism of Lie algebras -/
  toLie : X.alg →ₗ⁅ℝ⁆ Y.alg
  map_fixed : ∀ x, X.θ x = x → Y.θ (toLie x) = toLie x

def IsConst {X Y : SymPair} (f : X ⟶ Y) : Prop := ∀ x, Y.θ (f.toLie x) = f.toLie x

def hyp (n : ℕ) : SymPair where
  alg := so1 n
  θ := cartan
  θ_θ := cartan_cartan
```

```lean
-- NoColimit.lean
def immersion : MorphismProperty SymPair := fun X Y f =>
  ∀ x, Y.θ (f.toLie x) = f.toLie x → X.θ x = x

theorem immersion_of_injective {X Y : SymPair} (f : X ⟶ Y) (hf : Function.Injective f.toLie)
    (h : ∀ x, f.toLie (X.θ x) = Y.θ (f.toLie x)) : immersion f

theorem immersion_not_isConst {n : ℕ} [NeZero n] {Y : SymPair} {f : hyp n ⟶ Y} (hf : immersion f) :
    ¬SymPair.IsConst f

abbrev Emb := WideSubcategory immersion

def sphere (n : ℕ) : SymPair where
  alg := so (Fin n ⊕ Fin 1) ℝ
  θ := conjSign (Sum.elim (fun _ => -1) fun _ => 1) (by rintro (_ | _) <;> simp)
  θ_θ := (conjSign _ _).left_inv

theorem hom_to_sphere_eq_zero {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (f : hyp n ⟶ sphere N) :
    f.toLie = 0

theorem eq_zero_of_sl2 {n : ℕ} (hn : 3 ≤ n)
    (f : so1 n →ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) : f = 0
```

```lean
-- Lorentz.lean
theorem eq_zero_of_compact [Nontrivial m] {k : Type*} [Fintype k] [DecidableEq k]
    (f : so' m (Fin 1) ℝ →ₗ⁅ℝ⁆ so k ℝ) : f = 0
```

## Remark 2.1

`ℋ` has no terminal object.

In Lean: a category over the category of pairs has no terminal object if the arrows out of the spaces of the ladder are not constant, or, more generally, if they induce nonzero homomorphisms of Lie algebras. `Emb` has none.

```lean
-- NoColimit.lean
theorem no_cocone_of_not_isConst {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C)
    (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), ¬SymPair.IsConst (L.map φ)) :
    IsEmpty (Cocone F) ∧ ¬HasColimit F ∧ ¬HasTerminal C

theorem no_terminal {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C) (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), (L.map φ).toLie ≠ 0) : ¬HasTerminal C

theorem emb_no_terminal : ¬HasTerminal Emb
```

## Section 3.1, M1: the vertical ladder

There is a canonical embedding `ι_n : ℍⁿ_𝔽 → ℍⁿ⁺¹_𝔽` for `𝔽 = ℝ, ℂ, ℍ`, whose image is the fixed locus of the reflection that negates one coordinate. Each step adds `½, 1, 2` to `ρ`.

In Lean the embedding is a map of pairs for all three fields, and an isometric map of metric spaces for `𝔽 = ℝ`.

```lean
-- Pairs.lean
def incl (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ := fun i j => if i = j.castSucc then 1 else 0

def up (n : ℕ) : so1 n →ₗ⁅ℝ⁆ so1 (n + 1) := embed (incl n) (incl_transpose_mul n)

theorem up_cartan (n : ℕ) (X : so1 n) : up n (cartan X) = cartan (up n X)

def ladderMap (n : ℕ) : hyp n ⟶ hyp (n + 1) where
  toLie := up n
  map_fixed x h := (up_cartan n x).symm.trans (congrArg (up n) h)

def ladder : ℕ ⥤ SymPair := Functor.ofSequence fun k => ladderMap (k + 2)

theorem ladderMap_not_isConst (n : ℕ) [NeZero n] : ¬SymPair.IsConst (ladderMap n)
```

```lean
-- Hyperbolic.lean
@[ext] structure Hyp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the coordinate `t` -/
  time : ℝ
  /-- the coordinate `x` -/
  space : E
  pos : 0 < time
  eq_one : time ^ 2 - ‖space‖ ^ 2 = 1

theorem Hyp.cosh_dist (p q : Hyp E) : cosh (dist p q) = p.time * q.time - ⟪p.space, q.space⟫

def map (f : E →ₗᵢ[ℝ] F) (p : Hyp E) : Hyp F :=
  ⟨p.time, f p.space, p.pos, by rw [f.norm_map, p.eq_one]⟩

theorem Hyp.map_isometry (f : E →ₗᵢ[ℝ] F) : Isometry (map f)
```

```lean
-- Infinity.lean
abbrev HypR (n : ℕ) := Hyp (EuclideanSpace ℝ (Fin n))

noncomputable def stepIso (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc x 0 : Fin (n + 1) → ℝ)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (Fin.snoc x 0 : Fin (n + 1) → ℝ)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp

theorem stepIso_eq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (stepIso n x).ofLp = (incl n).mulVec x.ofLp

noncomputable def step (n : ℕ) : HypR n → HypR (n + 1) := Hyp.map (stepIso n)

theorem step_isometry (n : ℕ) : Isometry (step n)

theorem range_step (n : ℕ) :
    Set.range (step n) = {p | Hyp.map
      ((ℝ ∙ (EuclideanSpace.single (Fin.last n) (1 : ℝ)))ᗮ.reflection.toLinearIsometry) p = p}
```

```lean
-- Ladder.lean
theorem rho_succ (n : ℕ) : rho (n + 1) - rho n = 1 / 2
```

```lean
-- Fields.lean
-- assumes [StarModule ℝ 𝔽]; [StarModule ℝ 𝔽']
def mapF (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (P : Matrix m' m ℝ) (hP : Pᵀ * P = 1) :
    su1 𝔽 m →ₗ⁅ℝ⁆ su1 𝔽' m' where
  toFun X := ⟨hat 𝔽' P * X.1.map φ * hat 𝔽' Pᵀ, by
    refine ⟨?_, ?_⟩
    · have h1 : (X.1.map φ)ᴴ * formJ 𝔽' m = -(formJ 𝔽' m * X.1.map φ) := by
        rw [map_star', ← map_formJ φ, ← Matrix.map_mul, X.2.1, ← Matrix.map_mul]
        ext i j
        exact map_neg φ _
      rw [conjTranspose_mul, conjTranspose_mul, hat_star, hat_star, transpose_transpose,
        Matrix.mul_assoc, Matrix.mul_assoc,
        ← formJ_mul_hat, ← Matrix.mul_assoc _ (formJ 𝔽' m), h1]
      simp only [← Matrix.mul_assoc, formJ_mul_hat, Matrix.mul_neg, Matrix.neg_mul]
    · rw [Matrix.mul_assoc, trace_hat_mul, Matrix.mul_assoc, hat_mul, hP, hat_one, Matrix.mul_one]
      have h1 : trace (X.1.map φ) = φ (trace X.1) := by
        simp [trace, map_sum]
      rw [h1]
      refine (Submodule.map_span_le φ.toAlgHom.toLinearMap _ (commutators 𝔽')).2 ?_
        (Submodule.mem_map_of_mem X.2.2)
      rintro _ ⟨a, b, rfl⟩
      exact Submodule.subset_span ⟨φ a, φ b, by simp⟩⟩
  map_add' X Y := Subtype.ext (by
    change hat 𝔽' P * (X.1 + Y.1).map φ * _ = _ * _ * _ + _ * _ * _
    rw [Matrix.map_add _ (map_add φ), Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by
    change hat 𝔽' P * (c • X.1).map φ * _ = c • (_ * _ * _)
    rw [Matrix.map_smul _ _ (map_smul φ c), Matrix.mul_smul, Matrix.smul_mul])
  map_lie' {X Y} := Subtype.ext (by
    have h (M : Matrix (m ⊕ Fin 1) (m' ⊕ Fin 1) 𝔽') : hat 𝔽' Pᵀ * (hat 𝔽' P * M) = M := by
      rw [← Matrix.mul_assoc, hat_mul, hP, hat_one, Matrix.one_mul]
    change hat 𝔽' P * (X.1 * Y.1 - Y.1 * X.1).map φ * hat 𝔽' Pᵀ =
      hat 𝔽' P * X.1.map φ * hat 𝔽' Pᵀ * (hat 𝔽' P * Y.1.map φ * hat 𝔽' Pᵀ) -
        hat 𝔽' P * Y.1.map φ * hat 𝔽' Pᵀ * (hat 𝔽' P * X.1.map φ * hat 𝔽' Pᵀ)
    rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h])

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]
def hypF (n : ℕ) : SymPair where
  alg := su1 𝔽 (Fin n)
  finiteDimensional := FiniteDimensional.finiteDimensional_submodule (su1 𝔽 (Fin n)).toSubmodule
  θ := cartanF
  θ_θ := cartanF_cartanF

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [StarModule ℝ 𝔽']; [FiniteDimensional ℝ 𝔽']
def pairMap (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') {n n' : ℕ} (P : Matrix (Fin n') (Fin n) ℝ) (hP : Pᵀ * P = 1) :
    hypF 𝔽 n ⟶ hypF 𝔽' n' where
  toLie := mapF φ P hP
  map_fixed X h := (mapF_cartanF φ P hP X).symm.trans (congrArg (mapF φ P hP) h)

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [StarModule ℝ 𝔽']; [FiniteDimensional ℝ 𝔽']
theorem pairMap_immersion (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (hφ : Function.Injective φ) {n n' : ℕ}
    (P : Matrix (Fin n') (Fin n) ℝ) (hP : Pᵀ * P = 1) : immersion (pairMap φ P hP)

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]
def M1 (n : ℕ) : hypF 𝔽 n ⟶ hypF 𝔽 (n + 1) :=
  pairMap (.id ℝ 𝔽) (incl n) (incl_transpose_mul n)

def realIso (n : ℕ) : hyp n ≅ hypF ℝ n :=
  have hmem (X : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) :
      X ∈ so' (Fin n) (Fin 1) ℝ ↔ X ∈ su1 ℝ (Fin n) := by rw [su1_real]
  have hθ (X : so1 n) : (cartan X).1 = formJ ℝ (Fin n) * X.1 * formJ ℝ (Fin n) := by
    rw [cartan_coe]
    ext i j
    rw [formJ, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]
    rcases i with i | i <;> rcases j with j | j <;> simp
  { hom :=
      { toLie :=
          { toFun := fun X : so1 n => (⟨X.1, (hmem _).1 X.2⟩ : su1 ℝ (Fin n))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := rfl }
        map_fixed := fun X h => Subtype.ext ((hθ X).symm.trans (congrArg Subtype.val h)) }
    inv :=
      { toLie :=
          { toFun := fun X : su1 ℝ (Fin n) => (⟨X.1, (hmem _).2 X.2⟩ : so1 n)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := rfl }
        map_fixed := fun X h => Subtype.ext ((hθ _).trans (congrArg Subtype.val h)) }
    hom_inv_id := rfl
    inv_hom_id := rfl }

theorem realIso_ladderMap (n : ℕ) :
    ladderMap n ≫ (realIso (n + 1)).hom = (realIso n).hom ≫ M1 ℝ n
```

## Section 3.2, M2: the horizontal ladder

For each `n ≥ 2` there is a chain `ℍⁿ_ℝ → ℍⁿ_ℂ → ℍⁿ_ℍ` of totally geodesic embeddings.

In Lean M2 applies a homomorphism `φ : 𝔽 → 𝔽'` to the entries of the matrices. It is a map of pairs and commutes with M1. The last term `ℍ²_𝕆` is not formalized.

```lean
-- Fields.lean
-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [StarModule ℝ 𝔽']; [FiniteDimensional ℝ 𝔽']
def M2 (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (n : ℕ) : hypF 𝔽 n ⟶ hypF 𝔽' n :=
  pairMap φ 1 (by rw [transpose_one, Matrix.one_mul])

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [StarModule ℝ 𝔽']; [FiniteDimensional ℝ 𝔽']
theorem M1_M2 (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (n : ℕ) : M1 𝔽 n ≫ M2 φ (n + 1) = M2 φ n ≫ M1 𝔽' n

def ofRealF (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽] : ℝ →⋆ₐ[ℝ] 𝔽 :=
  { Algebra.ofId ℝ 𝔽 with
    map_star' := fun r => by
      change algebraMap ℝ 𝔽 (star r) = star (algebraMap ℝ 𝔽 r)
      rw [algebraMap_star_comm] }

noncomputable def complexToQuaternion : ℂ →⋆ₐ[ℝ] ℍ[ℝ] :=
  { ofComplex with
    map_star' := fun z => by
      change ((star z : ℂ) : ℍ[ℝ]) = star (z : ℍ[ℝ])
      ext <;> simp }

theorem complexToQuaternion_injective : Function.Injective complexToQuaternion

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [Nontrivial 𝔽]
def realM2 (n : ℕ) : hypE n ⟶ (⟨hypF 𝔽 n⟩ : Emb) :=
  ⟨(realIso n).hom ≫ M2 (ofRealF 𝔽) n, immersion.comp_mem _ _
    (fun _ hx => (realIso n).inv.map_fixed _ hx)
    (pairMap_immersion _ (ofRealF_injective 𝔽) _ _)⟩
```

## Section 3.4, M4: the reflection s ↔ 2ρ − s

`Δ P_s = s(2ρ-s) P_s`. The eigenvalue is invariant under `s ↦ 2ρ-s`, the only fixed point is `s = ρ`, and in `s = ρ+iλ` the reflection is `λ ↦ -λ`. For `ℍ⁴` the fixed point is `3/2`. The values of `ρ_n` in `½+ℤ` occur for even `n`.

```lean
-- Laplace.lean
noncomputable def partialSq (f : (Fin d → ℝ) → ℝ → ℂ) (i : Fin d) (x : Fin d → ℝ) (y : ℝ) : ℂ :=
  deriv (deriv fun t => f (Function.update x i t) y) (x i)

noncomputable def lap (f : (Fin d → ℝ) → ℝ → ℂ) (x : Fin d → ℝ) (y : ℝ) : ℂ :=
  -((y : ℂ) ^ 2 * (∑ i, partialSq f i x y + deriv (deriv (f x)) y) -
    ((d : ℂ) - 1) * y * deriv (f x) y)

noncomputable def poisson (s : ℂ) (x : Fin d → ℝ) (y : ℝ) : ℂ :=
  ((y / (y ^ 2 + ∑ j, x j ^ 2) : ℝ) : ℂ) ^ s

theorem lap_poisson (s : ℂ) (x : Fin d → ℝ) {y : ℝ} (hy : 0 < y) :
    lap (poisson s) x y = s * (2 * (rho (d + 1) : ℂ) - s) * poisson s x y
```

```lean
-- Square.lean
theorem eigenvalue_reflect (ρ s : ℂ) :
    (2 * ρ - s) * (2 * ρ - (2 * ρ - s)) = s * (2 * ρ - s)

theorem reflect_param (ρ lam : ℂ) : 2 * ρ - (ρ + I * lam) = ρ + I * -lam

theorem reflect_fixed_iff (ρ s : ℂ) : 2 * ρ - s = s ↔ s = ρ

theorem reflect_axis (ρ : ℝ) {s : ℂ} (h : s.re = ρ) : (2 * (ρ : ℂ) - s).re = ρ
```

```lean
-- Ladder.lean
theorem R_fixes_three_halves_iff (n : ℕ) : R n (3 / 2) = 3 / 2 ↔ n = 4

theorem rho_half_integer_iff (n : ℕ) : (∃ k : ℤ, rho n = 1 / 2 + k) ↔ Even n
```

## Section 3.8, M8: the number binom(-2, m)

At `t = -2` the exterior power `Λ^m V` has dimension `binom(-2,m) = (-1)^m (m+1)`, up to sign the dimension of `S^m ℂ²`.

Only the numbers are formalized, not the Deligne category.

```lean
-- Ladder.lean
theorem choose_neg_two (m : ℕ) :
    Ring.choose (-2 : ℤ) m = (-1) ^ m * (m + 1) ∧ Fintype.card (Sym (Fin 2) m) = m + 1
```

## Proposition 4.1: N1 and N3 commute, and the four quadrics

On `ℂⁿ⁺¹` with `Q = -x₀²+x₁²+⋯+x_n²` let `N1 = diag(1,i,…,i)` and `N3 = diag(1,…,1,i)`. Then `N1∘N3 = N3∘N1`. Applied to the quadric `{Q = -1}`, whose sheet `x₀ > 0` is `ℍⁿ_ℝ`, N1 gives `S^n`, N3 gives `AdS_n` and the composite gives `dS_n`. Under N1 and the composite the metric induced by `Q` is minus the usual one.

The paper's `n` is `n+1` in Lean.

```lean
-- Square.lean
def Q {R : Type*} [CommRing R] {n : ℕ} (z : Fin (n + 2) → R) : R :=
  -(z 0) ^ 2 + ∑ i : Fin (n + 1), z i.succ ^ 2

noncomputable def N1 (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  diagonal (Fin.cons 1 fun _ => I)

noncomputable def N3 (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  diagonal (Fin.snoc (fun _ => 1) I)

theorem N1_mul_N3 (n : ℕ) : N1 n * N3 n = N3 n * N1 n

def hyperboloid (n : ℕ) : Set (Fin (n + 2) → ℝ) := {x | Q x = -1}

def sphereQuadric (n : ℕ) : Set (Fin (n + 2) → ℝ) := {x | ∑ i, x i ^ 2 = 1}

def adsQuadric (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  {x | -(x 0) ^ 2 + ∑ i : Fin n, x i.succ.castSucc ^ 2 - x (Fin.last _) ^ 2 = -1}

def dsQuadric (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  {x | ∑ i : Fin (n + 1), x i.castSucc ^ 2 - x (Fin.last _) ^ 2 = 1}

theorem quadrics (n : ℕ) :
    {x : Fin (n + 2) → ℝ | Q (toC x) = -1} = hyperboloid n ∧
      {x : Fin (n + 2) → ℝ | Q (N1 n *ᵥ toC x) = -1} = sphereQuadric n ∧
      {x : Fin (n + 2) → ℝ | Q (N3 n *ᵥ toC x) = -1} = adsQuadric n ∧
      {x : Fin (n + 2) → ℝ | Q ((N1 n * N3 n) *ᵥ toC x) = -1} = dsQuadric n

theorem Q_N1 {n : ℕ} (x : Fin (n + 2) → ℝ) :
    Q (N1 n *ᵥ toC x) = ((-∑ i, x i ^ 2 : ℝ) : ℂ)

theorem Q_N3 {n : ℕ} (x : Fin (n + 2) → ℝ) :
    Q (N3 n *ᵥ toC x) =
      ((-(x 0) ^ 2 + ∑ i : Fin n, x i.succ.castSucc ^ 2 - x (Fin.last _) ^ 2 : ℝ) : ℂ)

theorem Q_N1_N3 {n : ℕ} (x : Fin (n + 2) → ℝ) :
    Q ((N1 n * N3 n) *ᵥ toC x) =
      ((-(∑ i : Fin (n + 1), x i.castSucc ^ 2 - x (Fin.last _) ^ 2) : ℝ) : ℂ)

theorem two_sheets (n : ℕ) :
    (Pi.single 0 1 : Fin (n + 2) → ℝ) ∈ hyperboloid n ∧
      -(Pi.single 0 1 : Fin (n + 2) → ℝ) ∈ hyperboloid n
```

## Proposition 4.1: N1² and the Weyl reflection

`N1² = diag(1,-1,…,-1)` is the geodesic symmetry at the base point. Conjugation by it is the Cartan involution, so it is `-1` on `𝔭` and on `𝔞`. It acts there like the nontrivial Weyl element, N2, so as `λ ↦ -λ`. It permutes the restricted root spaces, so the number `ρ = (n-1)/2` does not change.

In Lean `ρ` is the number `ρ_n`, which is the same for `H` and `-H`, and a spectral parameter `ν : 𝔞 → ℂ` has the coordinate `s = ρ_n + ν(H)`.

```lean
-- Square.lean
theorem N1_sq (n : ℕ) : N1 n * N1 n = diagonal (Fin.cons 1 fun _ => -1)

def coord {n : ℕ} : Fin (n + 1) ⊕ Fin 1 → Fin (n + 2) := Sum.elim Fin.succ fun _ => 0

theorem N1_sq_conj {n : ℕ} (X : so1 (n + 1)) :
    (N1 n * N1 n).submatrix coord coord * X.1.map ofReal *
        (N1 n * N1 n).submatrix coord coord = (cartan X).1.map ofReal
```

```lean
-- Hyperbolic.lean
theorem Hyp.geodesic_symmetry (p : Hyp E) :
    let σ : Hyp E → Hyp E := map (LinearIsometryEquiv.neg ℝ).toLinearIsometry
    σ (ofSpace 0) = ofSpace 0 ∧ dist (ofSpace 0) (σ p) = dist p (ofSpace 0) ∧
      dist p (σ p) = dist p (ofSpace 0) + dist (ofSpace 0) (σ p)
```

```lean
-- Lorentz.lean
def cartan : so' m (Fin 1) ℝ ≃ₗ⁅ℝ⁆ so' m (Fin 1) ℝ where
  toFun X := el (skewPart X) (-vecPart X)
  invFun X := el (skewPart X) (-vecPart X)
  left_inv X := by simp
  right_inv X := by simp
  map_add' X Y := by
    rw [el_add, ← neg_add]
    rfl
  map_smul' c X := by
    rw [smul_el, smul_neg]
    rfl
  map_lie' {X Y} := by
    obtain ⟨A, v, rfl⟩ : ∃ A v, X = el A v := ⟨_, _, (el_parts X).symm⟩
    obtain ⟨B, w, rfl⟩ : ∃ A v, Y = el A v := ⟨_, _, (el_parts Y).symm⟩
    simp only [lie_el, skewPart_el, vecPart_el, el_inj]
    refine ⟨Subtype.ext ?_, by simp [mulVec_neg]; abel⟩
    simp [wedge, vecMulVec_neg, neg_vecMulVec]

theorem cartan_coe (X : so' m (Fin 1) ℝ) :
    (cartan X).1 = diagonal (Sum.elim (fun _ => -1) fun _ => 1) * X.1 *
      diagonal (Sum.elim (fun _ => -1) fun _ => 1)

theorem cartan_eq_self_iff (X : so' m (Fin 1) ℝ) : cartan X = X ↔ X = el (skewPart X) 0

theorem cartan_eq_neg_iff (X : so' m (Fin 1) ℝ) : cartan X = -X ↔ X = el 0 (vecPart X)

theorem boost_commute {e : m → ℝ} (he : e ⬝ᵥ e = 1) (v : m → ℝ) :
    ⁅el (0 : so m ℝ) e, el 0 v⁆ = 0 ↔ ∃ c : ℝ, v = c • e
```

```lean
-- Square.lean
theorem cartan_boost (v : m → ℝ) : cartan (el (0 : so m ℝ) v) = -el 0 v

def boostLine (e : m → ℝ) : Submodule ℝ (so' m (Fin 1) ℝ) := Submodule.span ℝ {el 0 e}

theorem cartan_param (e : m → ℝ) (ν : boostLine e →ₗ[ℝ] ℂ) (X : boostLine e) :
    ν ⟨cartan X.1, (cartan_boostLine e X).symm ▸ (boostLine e).neg_mem X.2⟩ = -ν X

theorem cartan_mem_rootSpace (e : m → ℝ) (X : so' m (Fin 1) ℝ) :
    cartan X ∈ rootSpace (-e) ↔ X ∈ rootSpace e

theorem rho_neg {n : ℕ} {e : Fin n → ℝ} (he : e ⬝ᵥ e = 1) :
    (finrank ℝ (rootSpace e) : ℝ) / 2 = rho n ∧ (finrank ℝ (rootSpace (-e)) : ℝ) / 2 = rho n

theorem cartan_reflects {n : ℕ} (e : Fin n → ℝ) (ν : boostLine e →ₗ[ℝ] ℂ) (X : boostLine e) :
    (rho n : ℂ) + ν ⟨cartan X.1, (cartan_boostLine e X).symm ▸ (boostLine e).neg_mem X.2⟩ =
      R n (rho n + ν X)

theorem weyl_group (k : orthogonalGroup m ℝ) {e : m → ℝ} (he : e ≠ 0) {c : ℝ}
    (h : k.1 *ᵥ e = c • e) : c = 1 ∨ c = -1

theorem exists_weyl_element [Nontrivial m] (i : m) :
    ∃ k ∈ specialOrthogonalGroup m ℝ, k *ᵥ Pi.single i 1 = -Pi.single i 1

theorem det_N1_sq (n : ℕ) : (N1 n * N1 n).det = (-1) ^ (n + 1)
```

## Remark 4.2

N4 is orthogonal to the square. This is a remark in words and is not formalized.

## Section 5.1: the ladders over ℂ and ℍ

The complex and quaternionic spaces have their own ladders, and M2 maps the real ladder into them.

```lean
-- Fields.lean
def M1E (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽] [FiniteDimensional ℝ 𝔽]
    (n : ℕ) : (⟨hypF 𝔽 n⟩ : Emb) ⟶ ⟨hypF 𝔽 (n + 1)⟩ :=
  ⟨M1 𝔽 n, pairMap_immersion _ Function.injective_id _ _⟩

def ladderF (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽]
    [FiniteDimensional ℝ 𝔽] : ℕ ⥤ Emb := Functor.ofSequence fun k => M1E 𝔽 (k + 2)

theorem ladderF_map_succ (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽]
    [FiniteDimensional ℝ 𝔽] (k : ℕ) :
    (ladderF 𝔽).map (homOfLE (Nat.le_add_right k 1)) = M1E 𝔽 (k + 2)

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [StarModule ℝ 𝔽']; [FiniteDimensional ℝ 𝔽']
def M2E (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (hφ : Function.Injective φ) (n : ℕ) :
    (⟨hypF 𝔽 n⟩ : Emb) ⟶ ⟨hypF 𝔽' n⟩ :=
  ⟨M2 φ n, pairMap_immersion _ hφ _ _⟩

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [StarModule ℝ 𝔽']; [FiniteDimensional ℝ 𝔽']
def M2Ladder (φ : 𝔽 →⋆ₐ[ℝ] 𝔽') (hφ : Function.Injective φ) : ladderF 𝔽 ⟶ ladderF 𝔽' :=
  NatTrans.ofSequence (fun k => M2E φ hφ (k + 2)) fun k => by
    rw [ladderF_map_succ, ladderF_map_succ]
    exact WideSubcategory.hom_ext immersion (M1_M2 φ (k + 2))

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [Nontrivial 𝔽]
def realLadder : ladderE ⟶ ladderF 𝔽 :=
  NatTrans.ofSequence (fun k => realM2 𝔽 (k + 2)) fun k => by
    rw [ladderE_map_succ, ladderF_map_succ]
    refine WideSubcategory.hom_ext immersion ?_
    change ladderMap (k + 2) ≫ (realIso (k + 3)).hom ≫ M2 (ofRealF 𝔽) (k + 3) =
      ((realIso (k + 2)).hom ≫ M2 (ofRealF 𝔽) (k + 2)) ≫ M1 𝔽 (k + 2)
    rw [← Category.assoc, realIso_ladderMap, Category.assoc, M1_M2, Category.assoc]

-- assumes [StarModule ℝ 𝔽]; [FiniteDimensional ℝ 𝔽]; [Nontrivial 𝔽]
theorem ladderF_no_cocone : IsEmpty (Cocone (ladderF 𝔽))
```

## Proposition 5.1: no colimit in ℋ

The directed system `{ℍⁿ_ℝ, ι_n}`, `n ≥ 2`, has no colimit in `ℋ`. Proof in the paper: a colimit would receive a totally geodesic embedding of every `ℍⁿ_ℝ`, hence a nontrivial homomorphism `𝔰𝔬(n,1) → 𝔤_Y` for every `n`; these algebras are simple, so `dim 𝔤_Y ≥ n(n+1)/2` for all `n`. So there is no cocone at all.

In Lean `C` is any category over the category of pairs. `no_cocone_of_not_isConst` asks that its arrows out of the ladder are nonconstant, as embeddings are. `no_cocone` asks that they induce nonzero homomorphisms. `Emb` is an example.

```lean
-- Lorentz.lean
theorem injective_of_ne_zero [Nontrivial m] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (f : so' m (Fin 1) ℝ →ₗ⁅ℝ⁆ 𝔤) (hf : f ≠ 0) : Function.Injective f
```

```lean
-- NoColimit.lean
theorem eq_zero_of_finrank_lt {n : ℕ} (hn : 2 ≤ n) {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (h : finrank ℝ 𝔤 < n * (n + 1) / 2) (f : so1 n →ₗ⁅ℝ⁆ 𝔤) : f = 0

theorem eventually_zero (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] :
    ∃ N, ∀ n ≥ N, ∀ f : so1 n →ₗ⁅ℝ⁆ 𝔤, f = 0

theorem cocone_eq_zero (c : Cocone ladder) (k : ℕ) : (c.ι.app k).toLie = 0

theorem cocone_isConst (c : Cocone ladder) (k : ℕ) : SymPair.IsConst (c.ι.app k)

theorem no_cocone {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C) (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), (L.map φ).toLie ≠ 0) : IsEmpty (Cocone F)

theorem no_colimit {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C) (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), (L.map φ).toLie ≠ 0) : ¬HasColimit F

theorem no_cocone_of_not_isConst {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C)
    (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), ¬SymPair.IsConst (L.map φ)) :
    IsEmpty (Cocone F) ∧ ¬HasColimit F ∧ ¬HasTerminal C

def ladderE : ℕ ⥤ Emb := Functor.ofSequence fun k => ladderMapE (k + 2)

theorem ladderE_not_isConst (k : ℕ) (Y : Emb) (φ : ladderE.obj k ⟶ Y) :
    ¬SymPair.IsConst ((wideSubcategoryInclusion immersion).map φ)

theorem ladderE_no_colimit : IsEmpty (Cocone ladderE) ∧ ¬HasColimit ladderE
```

## Proposition 5.1: the step "hence a nontrivial homomorphism"

The step holds for nonconstant maps of pairs, so for the morphisms of `ℋ`. If constant maps are allowed, the ladder has a colimit, the point.

```lean
-- NoColimit.lean
def pointPair : SymPair where
  alg := so (Fin 0) ℝ
  θ := LieEquiv.refl
  θ_θ := fun _ => rfl

theorem symPair_hasTerminal : HasTerminal SymPair

def pointCocone : Cocone ladder where
  pt := pointPair
  ι := { app := fun k => (default : ladder.obj k ⟶ pointPair)
         naturality := fun i _ _ =>
          Subsingleton.elim (α := (ladder.obj i ⟶ pointPair)) _ _ }

def ladderColimitPoint : IsColimit pointCocone where
  desc c := ⟨0, fun _ _ => map_zero c.pt.θ⟩
  fac c k := SymPair.hom_ext fun x => by
    rw [cocone_eq_zero c k]
    rfl
  uniq c f _ := SymPair.hom_ext fun x => by
    have h : x = 0 := Subtype.ext (Matrix.ext fun i => i.elim0)
    rw [h, map_zero, map_zero]
```

## Proposition 5.1: the colimit in Ind(ℋ)

The colimit in the ind-completion is the ind-object `ℍ^∞_ℝ`: the system is itself an object of `Ind(ℋ)`, and that object is its colimit.

```lean
-- NoColimit.lean
noncomputable def indObj (F : ℕ ⥤ C) : Ind C := (Ind.lim ℕ).obj F

theorem indObj_eq (F : ℕ ⥤ C) : indObj F = (colimit.cocone (F ⋙ Ind.yoneda)).pt

noncomputable def indObjIsColimit (F : ℕ ⥤ C) :
    IsColimit (colimit.cocone (F ⋙ Ind.yoneda)) := colimit.isColimit _

noncomputable def hypInfty : Ind Emb := indObj ladderE

theorem hypInfty_not_in_emb (Y : Emb) :
    IsEmpty (hypInfty ⟶ Ind.yoneda.obj Y) ∧ IsEmpty (hypInfty ≅ Ind.yoneda.obj Y)
```

## Proposition 5.1: ℍ^∞ as the increasing union

`ℍ^∞_ℝ` is realized as the increasing union `⋃ ℍⁿ_ℝ`.

In Lean the `ℍⁿ` lie in the hyperboloid over `ℓ²`. The union has the universal property of the colimit for maps to a metric space.

```lean
-- Infinity.lean
abbrev Ell2 := lp (fun _ : ℕ => ℝ) 2

noncomputable def toEll (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] Ell2 where
  toFun x := ⟨fun i => if h : i < n then x ⟨i, h⟩ else 0, by
    have h1 : Memℓp (fun i => if h : i < n then x ⟨i, h⟩ else 0 : ℕ → ℝ) 0 :=
      memℓp_zero ((Set.finite_lt_nat n).subset fun i hi => by
        by_contra h
        exact hi (dite_eq_right h))
    exact h1.of_exponent_ge zero_le⟩
  map_add' x y := by
    ext i
    change (if h : i < n then (x + y) ⟨i, h⟩ else 0) =
      (if h : i < n then x ⟨i, h⟩ else 0) + if h : i < n then y ⟨i, h⟩ else 0
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    change (if h : i < n then (c • x) ⟨i, h⟩ else 0) = c • if h : i < n then x ⟨i, h⟩ else 0
    split_ifs <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, EuclideanSpace.norm_sq_eq,
      tsum_eq_sum (s := Finset.range n), Finset.sum_range]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change ⟪(if h : (i : ℕ) < n then x ⟨i, h⟩ else 0), (if h : (i : ℕ) < n then x ⟨i, h⟩ else 0)⟫
        = _
      rw [dite_eq_left i.2, real_inner_self_eq_norm_sq]
    · intro i hi
      change ⟪(if h : i < n then x ⟨i, h⟩ else 0), (if h : i < n then x ⟨i, h⟩ else 0)⟫ = (0 : ℝ)
      rw [dite_eq_right (by simpa using hi), inner_zero_left]

noncomputable def incH (n : ℕ) : HypR n → Hyp Ell2 := Hyp.map (toEll n)

theorem incH_step (n : ℕ) (p : HypR n) : incH (n + 1) (step n p) = incH n p

def HypInf : Set (Hyp Ell2) := ⋃ k : ℕ, Set.range (incH (k + 2))

theorem mem_hypInf {p : Hyp Ell2} : p ∈ HypInf ↔ ∃ n, ∀ i, n ≤ i → p.space i = 0

noncomputable def toInf (k : ℕ) (p : HypR (k + 2)) : HypInf :=
  ⟨incH (k + 2) p, Set.mem_iUnion.2 ⟨k, p, rfl⟩⟩

theorem toInf_step (k : ℕ) (p : HypR (k + 2)) : toInf (k + 1) (step (k + 2) p) = toInf k p

theorem existsUnique_desc {Y : Type*} [PseudoMetricSpace Y] (f : ∀ k, HypR (k + 2) → Y)
    (hf : ∀ k p, f (k + 1) (step (k + 2) p) = f k p) :
    ∃ F : HypInf → Y, (∀ k p, F (toInf k p) = f k p) ∧
      (∀ G : HypInf → Y, (∀ k p, G (toInf k p) = f k p) → G = F) ∧
      ((∀ k, Isometry (f k)) → Isometry F)
```

## Proposition 5.1: ℍ^∞ as a homogeneous space

Equivalently `ℍ^∞_ℝ` is the homogeneous space `O(∞,1)/(O(∞)O(1))` with `O(∞) = lim O(n)`.

```lean
-- Homogeneous.lean
def OInfOne : Subgroup ((ℝ × Ell2) ≃ₗ[ℝ] (ℝ × Ell2)) where
  carrier := {g | (∀ u v, lor (g u) (g v) = lor u v) ∧
    ∃ n, ∀ x : Ell2, (∀ i < n, x i = 0) → g (0, x) = (0, x)}
  mul_mem' := by
    rintro g h ⟨hg, n, hn⟩ ⟨hh, m, hm⟩
    refine ⟨fun u v => (hg _ _).trans (hh u v), max n m, fun x hx => ?_⟩
    change g (h (0, x)) = (0, x)
    rw [hm x fun i hi => hx i (lt_max_of_lt_right hi), hn x fun i hi => hx i (lt_max_of_lt_left hi)]
  one_mem' := ⟨fun _ _ => rfl, 0, fun _ _ => rfl⟩
  inv_mem' := by
    rintro g ⟨hg, n, hn⟩
    refine ⟨fun u v => ?_, n, fun x hx => ?_⟩
    · rw [← hg]
      change lor (g (g.symm u)) (g (g.symm v)) = _
      rw [g.apply_symm_apply, g.apply_symm_apply]
    · change g.symm (0, x) = (0, x)
      rw [LinearEquiv.symm_apply_eq, hn x hx]

def OInf : Subgroup (Ell2 ≃ₗᵢ[ℝ] Ell2) where
  carrier := {h | ∃ n, ∀ x : Ell2, (∀ i < n, x i = 0) → h x = x}
  mul_mem' := by
    rintro g h ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun x hx => ?_⟩
    change g (h x) = x
    rw [hm x fun i hi => hx i (lt_max_of_lt_right hi), hn x fun i hi => hx i (lt_max_of_lt_left hi)]
  one_mem' := ⟨0, fun _ _ => rfl⟩
  inv_mem' := by
    rintro g ⟨n, hn⟩
    refine ⟨n, fun x hx => ?_⟩
    change g.symm x = x
    rw [LinearIsometryEquiv.symm_apply_eq, hn x hx]

def OnOne (n : ℕ) :
    Subgroup ((ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) where
  carrier := {g | ∀ u v, lor (g u) (g v) = lor u v}
  mul_mem' hg hh u v := (hg _ _).trans (hh u v)
  one_mem' _ _ := rfl
  inv_mem' {g} hg u v := by
    rw [← hg]
    change lor (g (g.symm u)) (g (g.symm v)) = _
    rw [g.apply_symm_apply, g.apply_symm_apply]

noncomputable def extendHom (n : ℕ) : OnOne n →* OInfOne where
  toFun g := ⟨LinearEquiv.ofLinearMap (extendFun g.1.toLinearMap) (extendFun g.1.symm.toLinearMap)
      (LinearMap.ext fun u => by
        rw [LinearMap.comp_apply, extendFun_extendFun, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self]
        exact extendFun_id u)
      (LinearMap.ext fun u => by
        rw [LinearMap.comp_apply, extendFun_extendFun, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm]
        exact extendFun_id u), lor_extendFun g, n, fun x hx => by
    have h1 : firstCoords n x = 0 := by
      ext i
      exact hx i i.2
    have h2 : splitMap n (0, x) = 0 := Prod.ext rfl h1
    change ((g.1 (splitMap n (0, x))).1, toEll n (g.1 (splitMap n (0, x))).2 + tailPart n x) = _
    rw [h2, map_zero]
    refine Prod.ext rfl ?_
    have h3 := toEll_add_tailPart n x
    rw [h1] at h3
    exact h3⟩
  map_one' := Subtype.ext (LinearEquiv.ext extendFun_id)
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun u => (extendFun_extendFun _ _ u).symm)

theorem exists_extendHom (g : OInfOne) : ∃ n k, extendHom n k = g

noncomputable def extendIso (n : ℕ)
    (k : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : Ell2 ≃ₗᵢ[ℝ] Ell2 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (toEll n).toLinearMap ∘ₗ k.toLinearEquiv.toLinearMap ∘ₗ firstCoords n +
        tailPart n
      norm_map' := fun x => by
        have h (a : EuclideanSpace ℝ (Fin n)) :
            ‖toEll n a + tailPart n x‖ ^ 2 = ‖a‖ ^ 2 + ‖tailPart n x‖ ^ 2 := by
          rw [norm_add_sq_real, inner_toEll_tailPart, (toEll n).norm_map]
          ring
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        change ‖toEll n (k (firstCoords n x)) + tailPart n x‖ ^ 2 = ‖x‖ ^ 2
        rw [h, k.norm_map, ← h, toEll_add_tailPart] } (fun y => by
    refine ⟨toEll n (k.symm (firstCoords n y)) + tailPart n y, ?_⟩
    change toEll n (k (firstCoords n (_ + _))) + tailPart n (_ + _) = y
    rw [map_add (firstCoords n), map_add (tailPart n), firstCoords_toEll, firstCoords_tailPart,
      add_zero, k.apply_symm_apply, tailPart_toEll, tailPart_tailPart, zero_add,
      toEll_add_tailPart])

theorem mem_OInf_iff (h : Ell2 ≃ₗᵢ[ℝ] Ell2) : h ∈ OInf ↔ ∃ n k, extendIso n k = h

theorem smul_vec (g : OInfOne) (p : HypInf) :
    (g • p).1.vec = g.1 p.1.vec ∨ (g • p).1.vec = -g.1 p.1.vec

theorem smul_isometry (g : OInfOne) : Isometry fun p : HypInf => g • p

noncomputable def blockHom : OInf × (ℝ ≃ₗᵢ[ℝ] ℝ) →* OInfOne where
  toFun k := ⟨blockEquiv k.1.1 k.2, fun u v => by
      change k.2 u.1 * k.2 v.1 - ⟪k.1.1 u.2, k.1.1 v.2⟫ = u.1 * v.1 - ⟪u.2, v.2⟫
      rw [k.1.1.inner_map_map, (isometry_real k.2 u.1).1, (isometry_real k.2 v.1).1]
      linear_combination (u.1 * v.1) * (isometry_real k.2 1).2, by
      obtain ⟨n, hn⟩ := k.1.2
      exact ⟨n, fun x hx => Prod.ext (map_zero k.2) (hn x hx)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def KInf : Subgroup OInfOne := blockHom.range

noncomputable def KInfEquiv : OInf × (ℝ ≃ₗᵢ[ℝ] ℝ) ≃* KInf :=
  MonoidHom.ofInjective blockHom_injective

noncomputable def basePt : HypInf := ⟨Hyp.ofSpace 0, mem_hypInf.2 ⟨0, fun _ _ => rfl⟩⟩

theorem stabilizer_basePt : MulAction.stabilizer OInfOne basePt = KInf

noncomputable def homogeneousEquiv : OInfOne ⧸ KInf ≃ HypInf :=
  (Subgroup.quotientEquivOfEq stabilizer_basePt.symm).trans
    ((MulAction.orbitEquivQuotientStabilizer OInfOne basePt).symm.trans
      (Equiv.subtypeUnivEquiv fun p => MulAction.exists_smul_eq OInfOne basePt p))

theorem homogeneousEquiv_mk (g : OInfOne) :
    homogeneousEquiv (QuotientGroup.mk g) = g • basePt

theorem homogeneousEquiv_smul (g : OInfOne) (x : OInfOne ⧸ KInf) :
    homogeneousEquiv (g • x) = g • homogeneousEquiv x
```

## Proposition 5.1: the metric completion

The metric completion of `ℍ^∞_ℝ` is the unit ball of real `ℓ²` with the Klein metric.

```lean
-- Infinity.lean
theorem hypInf_dense : Dense HypInf

theorem hypInf_ne_univ : HypInf ≠ Set.univ

@[ext] structure Klein (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the point of the ball -/
  pt : E
  norm_lt : ‖pt‖ < 1

theorem Klein.dist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Klein E) : dist u v =
    arcosh ((1 - ⟪u.pt, v.pt⟫) / (√(1 - ‖u.pt‖ ^ 2) * √(1 - ‖v.pt‖ ^ 2)))

noncomputable def hypInfCompletion : UniformSpace.Completion HypInf ≃ᵢ Klein Ell2 :=
  (completionEquiv ((↑) : HypInf → Hyp Ell2) isometry_subtype_coe
    hypInf_dense.denseRange_val).trans Klein.isometryEquiv.symm

theorem hypInfCompletion_coe (p : HypInf) :
    (hypInfCompletion p).pt = p.1.time⁻¹ • p.1.space
```

## Definition 5.2

BVP fit. An interior solution is a cocone from `{ℍⁿ_ℝ}` to `Y`, equivalently a morphism `ℍ^∞_ℝ → Y`; the inner condition prescribes its value at `ℍ²_ℝ`; `Y` lies in `Ind(ℋ)` and never in `ℋ`. The shadow completion is the involution `R_n : s ↦ 2ρ_n - s` on each rung, with the fixed point `ρ_n`.

```lean
-- NoColimit.lean
noncomputable def indHomEquiv (F : ℕ ⥤ C) (Y : C) :
    (indObj F ⟶ Ind.yoneda.obj Y) ≃ (F ⟶ (Functor.const ℕ).obj Y) :=
  (colimit.isColimit (F ⋙ Ind.yoneda)).homEquiv.trans
    { toFun := fun α =>
        { app := fun k => Ind.yoneda.preimage (α.app k)
          naturality := fun i j f => Ind.yoneda.map_injective (by
            simpa using α.naturality f) }
      invFun := fun β =>
        { app := fun k => Ind.yoneda.map (β.app k)
          naturality := fun i j f => by
            have := congrArg Ind.yoneda.map (β.naturality f)
            rw [Functor.map_comp, Functor.map_comp] at this
            exact this.trans (congrArg _ (Ind.yoneda.map_id Y)) }
      left_inv := fun α => by
        ext k : 2
        simp
      right_inv := fun β => by
        ext k : 2
        simp }

theorem indHomEquiv_app (F : ℕ ⥤ C) (Y : C) (φ : indObj F ⟶ Ind.yoneda.obj Y) (k : ℕ) :
    Ind.yoneda.map ((indHomEquiv F Y φ).app k) = colimit.ι (F ⋙ Ind.yoneda) k ≫ φ

noncomputable def indHomEquiv' (F : ℕ ⥤ C) (Y : Ind C) :
    (indObj F ⟶ Y) ≃ (F ⋙ Ind.yoneda ⟶ (Functor.const ℕ).obj Y) :=
  (colimit.isColimit (F ⋙ Ind.yoneda)).homEquiv

noncomputable def interiorEquiv (F : ℕ ⥤ C) (Y : Ind C)
    (β : (F ⋙ Ind.yoneda).obj 0 ⟶ Y) :
    {φ : indObj F ⟶ Y // colimit.ι (F ⋙ Ind.yoneda) 0 ≫ φ = β} ≃
      {c : F ⋙ Ind.yoneda ⟶ (Functor.const ℕ).obj Y // c.app 0 = β} :=
  (indHomEquiv' F Y).subtypeEquiv fun _ => Iff.rfl

theorem isEmpty_indHom {F : ℕ ⥤ C} (hF : IsEmpty (Cocone F)) (Y : C) :
    IsEmpty (indObj F ⟶ Ind.yoneda.obj Y)
```

```lean
-- Ladder.lean
noncomputable def R (n : ℕ) : Equiv.Perm ℂ := Equiv.subLeft (2 * (rho n : ℂ))

theorem R_involutive_fixed (n : ℕ) (s : ℂ) : R n (R n s) = s ∧ (R n s = s ↔ s = rho n)
```

## Section 5.2: the reflections along the ladder

`y^s` on `ℍⁿ⁺¹` restricts to `y^s` on `ℍⁿ`, and its eigenvalue on `ℍⁿ` is `s(2ρ_n-s)`. `R_{n+1}∘R_n : s ↦ s+1`. Two neighboring rungs generate an infinite dihedral group, and all the rungs together generate the same group. The weight involution `k ↦ 2-k` is `R_3`; it exchanges `ρ_4 = 3/2` and `ρ_2 = 1/2`.

```lean
-- Laplace.lean
noncomputable def height (s : ℂ) (_x : Fin d → ℝ) (y : ℝ) : ℂ := (y : ℂ) ^ s

theorem height_restrict (s : ℂ) (x : Fin d → ℝ) (y : ℝ) :
    height s (Fin.snoc x 0 : Fin (d + 1) → ℝ) y = height s x y

theorem lap_height (s : ℂ) (x : Fin d → ℝ) {y : ℝ} (hy : 0 < y) :
    lap (height s) x y = s * (2 * (rho (d + 1) : ℂ) - s) * height s x y
```

```lean
-- Ladder.lean
theorem R_succ_R (n : ℕ) (s : ℂ) : R (n + 1) (R n s) = s + 1

noncomputable def dihedral (n : ℕ) :
    DihedralGroup 0 ≃* Subgroup.closure {R n, R (n + 1)} :=
  (MonoidHom.ofInjective (dihedralHom_injective n)).trans
    (MulEquiv.subgroupCongr (range_dihedralHom n))

theorem closure_two_rungs {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure {R n, R (n + 1)} = Subgroup.closure (R '' {m | 2 ≤ m})

theorem weight_reflection :
    (∀ k : ℂ, R 3 k = 2 - k) ∧ (∀ k : ℂ, R 3 k = k ↔ k = 1) ∧
      rho 4 = 3 / 2 ∧ rho 2 = 1 / 2 ∧ R 3 (rho 4) = rho 2 ∧ R 3 (rho 2) = rho 4
```

## Remark 5.3

The Heisenberg odometer is an arithmetic counterpart of `ℍ^∞_ℝ`. The paper calls this an analogy and claims no functor. It is not formalized.

## Theorem 6.1: the diagram and its colimit

The channel spaces `W_c` are finite-dimensional, the shared structure is a finite diagram `D` of linear maps `D(f) : W_c → W_{c'}`, and the lifts `U_c : W_c → H` satisfy `U_{c'} D(f) = U_c`. `colim D = (⊕ W_c)/span{w - D(f)w}`.

In Lean and in the entries below the diagram is a family of arrows `f : A` with `D f : W (src f) → W (tgt f)`, and `hU` is the condition `U (tgt f) ∘ D f = U (src f)` on the lifts.

```lean
-- Fusion.lean
def relations (D : ∀ f : A, W (src f) →ₗ[𝕜] W (tgt f)) : Submodule 𝕜 (∀ c, W c) :=
  Submodule.span 𝕜 {x | ∃ (f : A) (w : W (src f)),
    x = LinearMap.single 𝕜 W (src f) w - LinearMap.single 𝕜 W (tgt f) (D f w)}

abbrev Colim (D : ∀ f : A, W (src f) →ₗ[𝕜] W (tgt f)) := (∀ c, W c) ⧸ relations D

def toColim (D : ∀ f : A, W (src f) →ₗ[𝕜] W (tgt f)) (c : ι) : W c →ₗ[𝕜] Colim D :=
  (relations D).mkQ ∘ₗ LinearMap.single 𝕜 W c

theorem toColim_comp (f : A) : toColim D (tgt f) ∘ₗ D f = toColim D (src f)
```

## Theorem 6.1: fusion

There is a unique linear map `U : colim D → H` that restricts to `U_c` on each `W_c`, and the fused output is `z = ∑ U_c P_c = U∘P`, where `P` is the class of `(P_c)_c`.

```lean
-- Fusion.lean
theorem existsUnique_fusion [Finite ι] (U : ∀ c, W c →ₗ[𝕜] H)
    (hU : ∀ f, U (tgt f) ∘ₗ D f = U (src f)) :
    ∃! u : Colim D →ₗ[𝕜] H, ∀ c, u ∘ₗ toColim D c = U c

-- assumes hU : ∀ (f : A), U (tgt f) ∘ₗ D f = U (src f)
def fusion : Colim D →ₗ[𝕜] H :=
  (relations D).liftQ (LinearMap.lsum 𝕜 W 𝕜 U) <| by
    rw [relations, Submodule.span_le]
    rintro _ ⟨f, w, rfl⟩
    have h := LinearMap.congr_fun (hU f) w
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.single_apply,
      LinearMap.single_apply, LinearMap.lsum_piSingle, LinearMap.lsum_piSingle, ← h]
    exact sub_self _

-- assumes hU : ∀ (f : A), U (tgt f) ∘ₗ D f = U (src f)
theorem fusion_comp (c : ι) : fusion U hU ∘ₗ toColim D c = U c

-- assumes hU : ∀ (f : A), U (tgt f) ∘ₗ D f = U (src f)
theorem fused_output {S : Type*} (P : ∀ c, S → W c) (s : S) :
    ∑ c, U c (P c s) = fusion U hU (Submodule.Quotient.mk fun c => P c s)
```

## Theorem 6.1: range

`im U = ∑ im U_c` is the smallest subspace of `H` through which every lift `U_c` factors.

```lean
-- Fusion.lean
-- assumes hU : ∀ (f : A), U (tgt f) ∘ₗ D f = U (src f)
theorem range_fusion : range (fusion U hU) = ⨆ c, range (U c)

-- assumes hU : ∀ (f : A), U (tgt f) ∘ₗ D f = U (src f)
theorem range_fusion_isLeast :
    IsLeast {K : Submodule 𝕜 H | ∀ c, ∃ g : W c →ₗ[𝕜] K, K.subtype ∘ₗ g = U c}
      (range (fusion U hU))
```

## Theorem 6.1: lowest-rank sufficient representation

If the `P_c` are linear, the fused map `Φ = ∑ U_c P_c` factors through a space `V` only if `dim V ≥ rk Φ`, and through its image with equality. Moreover `rk Φ ≤ dim im U ≤ dim colim D ≤ ∑ dim W_c`.

```lean
-- Fusion.lean
def fusedMap (P : ∀ c, S →ₗ[𝕜] W c) : S →ₗ[𝕜] H := ∑ c, U c ∘ₗ P c

-- assumes hU : ∀ (f : A), U (tgt f) ∘ₗ D f = U (src f)
theorem fusedMap_eq (P : ∀ c, S →ₗ[𝕜] W c) :
    fusedMap U P = fusion U hU ∘ₗ (relations D).mkQ ∘ₗ LinearMap.pi P

theorem rank_le_of_factors {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (Φ : S →ₗ[𝕜] H) (a : S →ₗ[𝕜] V) (b : V →ₗ[𝕜] H) (h : b ∘ₗ a = Φ) :
    finrank 𝕜 (range Φ) ≤ finrank 𝕜 V

theorem rank_le_of_factors' {H : Type w} [AddCommGroup H] [Module 𝕜 H] {V : Type v}
    [AddCommGroup V] [Module 𝕜 V] (Φ : S →ₗ[𝕜] H) (a : S →ₗ[𝕜] V) (b : V →ₗ[𝕜] H)
    (h : b ∘ₗ a = Φ) :
    Cardinal.lift.{v} (Module.rank 𝕜 (range Φ)) ≤ Cardinal.lift.{w} (Module.rank 𝕜 V)

theorem factors_through_range (Φ : S →ₗ[𝕜] H) : (range Φ).subtype ∘ₗ Φ.rangeRestrict = Φ

-- assumes hU : ∀ (f : A), U (tgt f) ∘ₗ D f = U (src f)
theorem rank_chain [∀ c, FiniteDimensional 𝕜 (W c)] (P : ∀ c, S →ₗ[𝕜] W c) :
    finrank 𝕜 (range (fusedMap U P)) ≤ finrank 𝕜 (range (fusion U hU)) ∧
      finrank 𝕜 (range (fusion U hU)) ≤ finrank 𝕜 (Colim D) ∧
      finrank 𝕜 (Colim D) ≤ ∑ c, finrank 𝕜 (W c)
```

## The sentence after Theorem 6.1

If a group acts on the `W_c` and on `H` and all maps are equivariant, then so is `U`, since the relations span an invariant subspace.

```lean
-- Fusion.lean
theorem relations_invariant (hD : ∀ f g, D f ∘ₗ ρ (src f) g = ρ (tgt f) g ∘ₗ D f) (g : G) :
    relations D ≤ (relations D).comap (piAct ρ g)

def colimRep (hD : ∀ f g, D f ∘ₗ ρ (src f) g = ρ (tgt f) g ∘ₗ D f) :
    Representation 𝕜 G (Colim D) where
  toFun g := (relations D).mapQ (relations D) (piAct ρ g) (relations_invariant ρ hD g)
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    refine congrArg Submodule.Quotient.mk (funext fun c => ?_)
    simp [piAct]
  map_mul' g h := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    refine congrArg Submodule.Quotient.mk (funext fun c => ?_)
    simp [piAct]

-- assumes hU : ∀ (f : A), U (tgt f) ∘ₗ D f = U (src f)
theorem fusion_equivariant (hD : ∀ f g, D f ∘ₗ ρ (src f) g = ρ (tgt f) g ∘ₗ D f)
    (σ : Representation 𝕜 G H) (hρ : ∀ c g, U c ∘ₗ ρ c g = σ g ∘ₗ U c) (g : G) :
    fusion U hU ∘ₗ colimRep ρ hD g = σ g ∘ₗ fusion U hU
```

## Remark 6.2

If two channels share a space `W₀`, given by injective maps into `W₁` and `W₂`, and the lifts agree on `W₀`, the fusion factors through a space of dimension `dim W₁ + dim W₂ - dim W₀`. If nothing is shared, the fusion is defined on `W₁ ⊕ W₂`.

```lean
-- Fusion.lean
abbrev Pushout {W₀ W₁ W₂ : Type*} [AddCommGroup W₀] [Module 𝕜 W₀] [AddCommGroup W₁] [Module 𝕜 W₁]
    [AddCommGroup W₂] [Module 𝕜 W₂] (i₁ : W₀ →ₗ[𝕜] W₁) (i₂ : W₀ →ₗ[𝕜] W₂) :=
  (W₁ × W₂) ⧸ range (i₁.prod (-i₂))

theorem finrank_pushout [FiniteDimensional 𝕜 W₁] [FiniteDimensional 𝕜 W₂]
    (h : Function.Injective i₁ ∨ Function.Injective i₂) :
    finrank 𝕜 (Pushout i₁ i₂) + finrank 𝕜 W₀ = finrank 𝕜 W₁ + finrank 𝕜 W₂

theorem factors_pushout (U₁ : W₁ →ₗ[𝕜] H) (U₂ : W₂ →ₗ[𝕜] H) (hU : U₁ ∘ₗ i₁ = U₂ ∘ₗ i₂) :
    ∃! u : Pushout i₁ i₂ →ₗ[𝕜] H, ∀ w₁ w₂, u (Submodule.Quotient.mk (w₁, w₂)) = U₁ w₁ + U₂ w₂

def spanD {W : Fin 3 → Type*} [∀ c, AddCommGroup (W c)] [∀ c, Module 𝕜 (W c)]
    (i₁ : W 0 →ₗ[𝕜] W 1) (i₂ : W 0 →ₗ[𝕜] W 2) :
    ∀ f : Bool, W ((fun _ => 0 : Bool → Fin 3) f) →ₗ[𝕜] W ((fun b => bif b then 2 else 1) f)
  | false => i₁
  | true => i₂

def pushoutEquivColim : Pushout i₁ i₂ ≃ₗ[𝕜] Colim (spanD i₁ i₂) :=
  have h1 (w : W 1) : pushoutToColim i₁ i₂ (colimToPushout i₁ i₂ (toColim (spanD i₁ i₂) 1 w)) =
      toColim (spanD i₁ i₂) 1 w := by
    rw [colimToPushout_one, pushoutToColim_mk, map_zero, add_zero]
  LinearEquiv.ofLinearMap (pushoutToColim i₁ i₂) (colimToPushout i₁ i₂)
    (by
      refine colim_hom_ext _ fun c => LinearMap.ext fun w => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      match c, w with
      | 0, w =>
        have h := LinearMap.congr_fun (toColim_comp (spanD i₁ i₂) false) w
        simp only [LinearMap.comp_apply] at h
        rw [← h]
        exact h1 (i₁ w)
      | 1, w => exact h1 w
      | 2, w => rw [colimToPushout_two, pushoutToColim_mk, map_zero, zero_add])
    (by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply]
      rw [pushoutToColim_mk, map_add, colimToPushout_one, colimToPushout_two,
        ← Submodule.Quotient.mk_add]
      simp)

theorem finrank_colim_span [∀ c, FiniteDimensional 𝕜 (W c)]
    (h : Function.Injective i₁ ∨ Function.Injective i₂) :
    finrank 𝕜 (Colim (spanD i₁ i₂)) + finrank 𝕜 (W 0) = finrank 𝕜 (W 1) + finrank 𝕜 (W 2)

theorem finrank_colim_of_isEmpty [IsEmpty A] [∀ c, FiniteDimensional 𝕜 (W c)] :
    finrank 𝕜 (Colim D) = ∑ c, finrank 𝕜 (W c)
```

## Section 8: the composition table

The table of Section 8 says for each pair of the families M1 to M7 whether the two orders give the same result. The Lean file proves the entries, or the parts of them, that are identities between coordinates or between numbers. M1 with M3: `N1 ∘ ι_n = ι_n ∘ N1` (`N1_addLast`). M1 with M5: `N3 ∘ ι_n = ι_n`, which is not `ι_n ∘ N3` (`N3_addLast`, `N3_addLast_ne`), and the two commute when the new coordinate is added before the last one (`N3_addBeforeLast`); this map is `ι_n` followed by the swap of the last two coordinates (`addBeforeLast_eq`), which keeps the form `Q` and the base point (`Q_swap`, `Q_addLast`). M4 with M1 and M2: the reflections `s ↦ 2ρ - s` of two neighbors on a ladder differ by the translation by `d`, and those of `ℍⁿ_ℝ ⊂ ℍⁿ_ℂ ⊂ ℍⁿ_ℍ` and `ℍ²_ℍ ⊂ ℍ²_𝕆` by `n + 1`, `2n + 2` and `12` (`RF_succ`, `RF_field`; `RF_one` says that `RF 1 n` is the `R n` of Definition 5.2). The row of M7: the weight `(p - q)/2` is `d(n-1)/2` for the signature `(dn, d)`, M1 raises it by `d/2`, M2 doubles it, M3 turns it into `-d(n+1)/2`, M5 lowers it by `1`, and it is `d/2` at both ends of a Hopf map (`weight_table`; `weight_hyp` says that it is `ρ_n` for the signature `(n, 1)`). M6: the Hopf map `(a, b) ↦ (|a|² - |b|², 2 a b̄)` over a normed division ring with a star, which covers `ℝ`, `ℂ` and the quaternions, maps unit vectors to unit vectors (`hopf_sphere`), is constant on the orbits of the unit scalars (`hopf_mul_unit`, used for M4 with M6), is carried to itself by a homomorphism of fields that keeps the norm (`hopf_map`, M2 with M6), and satisfies `t² - |w|² = (|a|² - |b|²)²` for the rotated map (`hopf_wick`, M5 with M6). Not in Lean: Lemma 8.1 on plane waves, the Knapp-Stein operator, the theta correspondence, the octonions, Adams's theorem, and that the fibers of the Hopf map are exactly the orbits of the unit scalars (the paper proves the converse in two lines).

```lean
-- Composition.lean
def addLast {n : ℕ} (z : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.snoc z 0

def addBeforeLast {n : ℕ} (z : Fin (n + 1) → ℂ) : Fin (n + 2) → ℂ :=
  Fin.snoc (addLast (Fin.init z)) (z (Fin.last n))

noncomputable def RF (d n : ℕ) : Equiv.Perm ℂ := Equiv.subLeft (2 * (rhoField d n : ℂ))

noncomputable def weight (p q : ℕ) : ℝ := ((p : ℝ) - q) / 2

noncomputable def hopf (a b : F) : ℝ × F :=
  (‖a‖ ^ 2 - ‖b‖ ^ 2, (2 : ℝ) • (a * star b))

theorem N1_addLast {n : ℕ} (z : Fin (n + 2) → ℂ) :
    N1 (n + 1) *ᵥ addLast z = addLast (N1 n *ᵥ z)

theorem N3_addLast {n : ℕ} (z : Fin (n + 2) → ℂ) : N3 (n + 1) *ᵥ addLast z = addLast z

theorem N3_addLast_ne (n : ℕ) :
    ∃ z : Fin (n + 2) → ℂ, N3 (n + 1) *ᵥ addLast z ≠ addLast (N3 n *ᵥ z)

theorem N3_addBeforeLast {n : ℕ} (z : Fin (n + 2) → ℂ) :
    N3 (n + 1) *ᵥ addBeforeLast z = addBeforeLast (N3 n *ᵥ z)

theorem addBeforeLast_eq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    addBeforeLast z = addLast z ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))

theorem Q_swap {n : ℕ} (v : Fin (n + 3) → ℂ) :
    Q (v ∘ Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2))) = Q v ∧
      (Pi.single 0 1 : Fin (n + 3) → ℂ) ∘
          Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) = Pi.single 0 1

theorem Q_addLast {n : ℕ} (z : Fin (n + 2) → ℂ) :
    Q (addLast z) = Q z ∧ Q (addBeforeLast z) = Q z

theorem RF_apply (d n : ℕ) (s : ℂ) : RF d n s = (d : ℂ) * (n - 1) + 2 * (d - 1) - s

theorem RF_one (n : ℕ) : RF 1 n = R n

theorem RF_succ (d n : ℕ) (s : ℂ) : RF d (n + 1) (RF d n s) = s + d

theorem RF_field (n : ℕ) (s : ℂ) :
    RF 2 n (RF 1 n s) = s + (n + 1) ∧ RF 4 n (RF 2 n s) = s + (2 * n + 2) ∧
      RF 8 2 (RF 4 2 s) = s + 12

theorem weight_hyp (n : ℕ) : weight n 1 = rho n

theorem weight_table (d n p q : ℕ) :
    weight (d * n) d = d * ((n : ℝ) - 1) / 2 ∧
      weight (d * (n + 1)) d - weight (d * n) d = d / 2 ∧
      weight (2 * d * n) (2 * d) = 2 * weight (d * n) d ∧
      weight 0 (d * n + d) = -(d * ((n : ℝ) + 1) / 2) ∧
      weight p (q + 1) = weight (p + 1) q - 1 ∧
      weight (d * 2) d = d / 2 ∧ weight (d + 1) 1 = d / 2

-- assumes [CStarRing F]
theorem norm_hopf_snd (a b : F) : ‖(hopf a b).2‖ = 2 * ‖a‖ * ‖b‖

-- assumes [CStarRing F]
theorem hopf_sphere (a b : F) :
    (hopf a b).1 ^ 2 + ‖(hopf a b).2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2

-- assumes [CStarRing F]
theorem hopf_mul_unit (a b q : F) (hq : q * star q = 1) : hopf (a * q) (b * q) = hopf a b

-- assumes [CStarRing F]
theorem hopf_wick (a b : F) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 - ‖(hopf a b).2‖ ^ 2 = (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2

theorem hopf_map {F' : Type*} [NormedDivisionRing F'] [NormedAlgebra ℝ F'] [StarRing F']
    (φ : F →⋆ₐ[ℝ] F') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (a b : F) :
    hopf (φ a) (φ b) = ((hopf a b).1, φ (hopf a b).2)
```

## Appendix A: sanity check

The odd metaplectic sector `3/2, 7/2, 11/2, …` corresponds to `n ≡ 0 (mod 4)`.

```lean
-- Ladder.lean
theorem rho_odd_sector_iff (n : ℕ) : (∃ k : ℕ, rho n = 3 / 2 + 2 * k) ↔ 4 ∣ n ∧ 0 < n
```

## Appendix B: a worked diagram chase

`(N1∘N3)² = N1²∘N3² = diag(1,-1,-1,-1,1)`. It is an isometry of `ℍ⁴` that fixes the base point and is `-1` on the direction `𝔞` along `x₁`. With the inverse substitutions on the two return arrows the loop is the identity.

```lean
-- Square.lean
theorem loop (n : ℕ) :
    (N1 n * N3 n) ^ 2 = N1 n ^ 2 * N3 n ^ 2 ∧ (N1 n * N3 n) ^ 2 = diagonal (loopDiag n)

theorem loop_four : (N1 3 * N3 3) ^ 2 = diagonal ![1, -1, -1, -1, 1]

theorem Q_loop {n : ℕ} (z : Fin (n + 2) → ℂ) : Q ((N1 n * N3 n) ^ 2 *ᵥ z) = Q z

theorem loop_base {n : ℕ} (z : Fin (n + 2) → ℂ) :
    (N1 n * N3 n) ^ 2 *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧ ((N1 n * N3 n) ^ 2 *ᵥ z) 0 = z 0

theorem loop_boost {n : ℕ} (i : Fin n) :
    ((N1 n * N3 n) ^ 2).submatrix coord coord *
        (el (0 : so (Fin (n + 1)) ℝ) (Pi.single i.castSucc 1)).1.map ofReal *
        ((N1 n * N3 n) ^ 2).submatrix coord coord =
      -(el (0 : so (Fin (n + 1)) ℝ) (Pi.single i.castSucc 1)).1.map ofReal

theorem loop_inverse (n : ℕ) : (N3 n)⁻¹ * (N1 n)⁻¹ * N3 n * N1 n = 1

theorem det_loop (n : ℕ) : ((N1 n * N3 n) ^ 2).det = (-1) ^ n
```
