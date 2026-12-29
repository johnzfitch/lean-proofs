# The Weight-Four Datum, Lemmas 2.1 and 2.2, and Eiconal Algebras in Dimension Twenty-Six, equation (23): paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`weight-four-datum`](https://github.com/johnzfitch/weight-four-datum) and [`eiconal-algebras`](https://github.com/johnzfitch/eiconal-algebras). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Tools: the Albert algebra in split form

Used for all statements below. A split basis of an eiconal algebra of dimension 26 is a basis with a fixed table of products. `δ(x, y)` is the operator `[L_x, L_y]` on `V` up to a correction by the form; for the real Albert algebra it is `D_{x,y}`. The `Hⱼ` and the `E_α`, `F_α` for the 24 positive roots of `F₄` are multiples of such operators. Together they are a basis of the Lie algebra of the derivations.

```lean
-- SplitModel.lean
structure IsSplitBasis (E : MetricAlgebra K V) (b : Basis (Fin 26) K V) : Prop where
  form : ∀ i j : Fin 26, E.B (b i) (b j) = gram i j
  mul : ∀ i j : Fin 26, E.mul (b i) (b j) = (6 : K)⁻¹ • Comb.eval K (ext b) (prod i j)

-- assumes [CharZero K]
noncomputable def splitModel : EiconalAlgebra K (Fin 26 → K) where
  toMetricAlgebra := splitMetric K
  eiconal := (splitMetric_isSplitBasis K).eiconal

-- assumes [CharZero K]
theorem splitModel_spec : IsSplitBasis (splitModel K).toMetricAlgebra (Pi.basisFun K (Fin 26)) ∧
    (splitModel K).B.Nondegenerate ∧ (∀ hB, (splitModel K).rho hB = 0) ∧
    finrank K (Fin 26 → K) = 26

theorem exists_splitBasis [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    {E : EiconalAlgebra K V} (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
    (hn : finrank K V = 26) : ∃ b : Basis (Fin 26) K V, IsSplitBasis E.toMetricAlgebra b
```

```lean
-- Weights.lean
def wtV (i : ℕ) : Fin 4 → ℤ := fun j => wt i j

noncomputable def cartan (j : ℕ) : Module.End K V :=
  ((cartanData.getD j (0, 0, 0)).2.2 : K) •
    E.delta (ext b (cartanData.getD j (0, 0, 0)).1) (ext b (cartanData.getD j (0, 0, 0)).2.1)

-- assumes [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b
lemma cartan_apply (j : Fin 4) (k : Fin 26) :
    cartan E b j (b k) = ((wtV k j : K) / 2) • b k
```

```lean
-- RootVectors.lean
def posRoot (i : ℕ) : Fin 4 → ℤ := wtV (rp i) + wtV (rq i)

theorem posRoot_eq (i : Fin 24) :
    posRoot i = WeightFourDatum.Weyl.posRoots.get (i.cast (by decide))

noncomputable def rootE (i : ℕ) : End K V := E.delta (ext b (rp i)) (ext b (rq i))

noncomputable def rootF (i : ℕ) : End K V :=
  ((72 : K) / rc i) • E.delta (ext b (opp (rp i))) (ext b (opp (rq i)))

-- assumes [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b; hB : E.B.Nondegenerate
theorem root_vectors : (∀ j l : Fin 4, cartan E b j * cartan E b l = cartan E b l * cartan E b j) ∧
    ∀ i : Fin 24, rootE E b i ≠ 0 ∧ rootF E b i ≠ 0 ∧
      (∀ j : Fin 4, cartan E b j * rootE E b i - rootE E b i * cartan E b j =
        ((posRoot i j : K) / 2) • rootE E b i) ∧
      (∀ j : Fin 4, cartan E b j * rootF E b i - rootF E b i * cartan E b j =
        (-(posRoot i j : K) / 2) • rootF E b i) ∧
      rootE E b i * rootF E b i - rootF E b i * rootE E b i =
        ∑ j : Fin 4, ((posRoot i j : K) / 2) • cartan E b j

-- assumes [CharZero K]; hB : E.B.Nondegenerate; [FiniteDimensional K V]
theorem span_delta (h0 : E.rho hB = 0) (hn : finrank K V = 26) :
    Submodule.span K (Set.range fun p : V × V => E.delta p.1 p.2) = E.kerDefect.toSubmodule

noncomputable def rootFamily : Fin 4 ⊕ (Fin 24 ⊕ Fin 24) → End K V :=
  Sum.elim (fun j => cartan E b j) (Sum.elim (fun i => rootE E b i) fun i => rootF E b i)

-- assumes [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b; hB : E.B.Nondegenerate;
--   [FiniteDimensional K V]
theorem rootFamily_basis (h0 : E.rho hB = 0) : LinearIndependent K (rootFamily E b) ∧
    Submodule.span K (Set.range (rootFamily E b)) = E.kerDefect.toSubmodule ∧
      finrank K E.kerDefect = 52
```

## Tools: modules, the Casimir operator, irreducibility

A module is a linear map `φ` from the operators on `V` to the operators on `W` that respects the commutators of the `δ(x, y)`. On a vector of weight `μ` that is killed by all `E_α` the Casimir operator has the value `(μ + 2ρ, μ)`. Over an algebraically closed field a stable subspace `N ≠ 0` of a module that is spanned by weight vectors contains such a vector.

```lean
-- TopVector.lean
def IsRep (E : EiconalAlgebra K V) (φ : End K V →ₗ[K] End K W) : Prop :=
  ∀ x y z w, φ (E.delta x y * E.delta z w - E.delta z w * E.delta x y) =
    φ (E.delta x y) * φ (E.delta z w) - φ (E.delta z w) * φ (E.delta x y)

def Stable (E : EiconalAlgebra K V) (φ : End K V →ₗ[K] End K W) (N : Submodule K W) : Prop :=
  ∀ x y, ∀ u ∈ N, φ (E.delta x y) u ∈ N

noncomputable def casSum {ι : Type*} [Fintype ι] [DecidableEq ι] {E : EiconalAlgebra K V}
    (hB : E.B.Nondegenerate) (e : Basis ι K V) (φ : End K V →ₗ[K] End K W) : End K W :=
  ∑ i, ∑ j, φ (E.delta (e i) (e j)) *
    φ (E.delta (E.B.dualBasis hB e i) (E.B.dualBasis hB e j))

-- assumes [FiniteDimensional K V]
noncomputable def casimir {E : EiconalAlgebra K V} (hB : E.B.Nondegenerate)
    (φ : End K V →ₗ[K] End K W) : End K W :=
  (-(2 / 3) : K) • casSum hB (Module.finBasis K V) φ

def IsTop (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V) (φ : End K V →ₗ[K] End K W)
    (u : W) : Prop :=
  ∀ p q : Fin 26, 0 < ht2 p q → φ (E.delta (b p) (b q)) u = 0

def IsWeight (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V) (φ : End K V →ₗ[K] End K W)
    (w : Fin 4 → ℤ) (u : W) : Prop :=
  ∀ j : Fin 4, φ (cartan E b j) u = ((w j : K) / 2) • u

def casN (w : Fin 4 → ℤ) : ℤ := ∑ j, (w j * w j + 2 * weylVec j * w j)

-- assumes [FiniteDimensional K V]; [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b;
--   hB : E.B.Nondegenerate
theorem casimir_top {φ : End K V →ₗ[K] End K W} (hφ : IsRep E φ) {u : W} (hu : IsTop E b φ u)
    {w : Fin 4 → ℤ} (hw : IsWeight E b φ w u) :
    casimir hB φ u = ((casN w : K) / 4) • u

-- assumes [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b; hB : E.B.Nondegenerate
theorem exists_top [IsAlgClosed K] {φ : End K V →ₗ[K] End K W} (hφ : IsRep E φ) {ι : Type*}
    [Finite ι] {s : ι → W} {w : ι → Fin 4 → ℤ} (hs : ∀ i, IsWeight E b φ (w i) (s i))
    (hbd : ∀ i j, |w i j| ≤ 31) {N : Submodule K W} (hN : N ≠ ⊥) (hst : Stable E φ N)
    (hNs : N ≤ Submodule.span K (Set.range s)) :
    ∃ u ∈ N, u ≠ 0 ∧ IsTop E b φ u ∧ ∃ i₀, IsWeight E b φ (w i₀) u ∧
      u ∈ Submodule.span K (s '' {i | w i = w i₀})

-- assumes [FiniteDimensional K V]; [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b;
--   hB : E.B.Nondegenerate
theorem mem_of_scan [IsAlgClosed K] {φ : End K V →ₗ[K] End K W} (hφ : IsRep E φ) {ι : Type*}
    [Finite ι] {s : ι → W} {w : ι → Fin 4 → ℤ} (hs : ∀ i, IsWeight E b φ (w i) (s i))
    (hbd : ∀ i j, |w i j| ≤ 31) {N : Submodule K W} (hN : N ≠ ⊥) (hst : Stable E φ N)
    (hNs : N ≤ Submodule.span K (Set.range s)) {c : ℤ} (hc : ∀ u ∈ N, casimir hB φ u = (c : K) • u)
    {v : W} (hv : ∀ i, casN (w i) = 4 * c → s i ∈ Submodule.span K {v}) :
    v ∈ N ∧ v ≠ 0

def IsScan (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V) (φ : End K V →ₗ[K] End K W)
    (S : Submodule K W) (c : ℤ) (v : W) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (s : ι → W) (w : ι → Fin 4 → ℤ),
    (∀ i, IsWeight E b φ (w i) (s i)) ∧ S ≤ Submodule.span K (Set.range s) ∧
      (∀ i j, |w i j| ≤ 31) ∧ ∀ i, casN (w i) = 4 * c → s i ∈ Submodule.span K {v}

-- assumes [FiniteDimensional K V]; [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b;
--   hB : E.B.Nondegenerate
theorem IsScan.mem [IsAlgClosed K] {φ : End K V →ₗ[K] End K W} {S : Submodule K W} {c : ℤ} {v : W}
    (hs : IsScan E b φ S c v) (hφ : IsRep E φ) {N : Submodule K W} (hNS : N ≤ S) (hN : N ≠ ⊥)
    (hst : Stable E φ N) (hc : ∀ u ∈ N, casimir hB φ u = (c : K) • u) : v ∈ N ∧ v ≠ 0

-- assumes [FiniteDimensional K V]; [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b;
--   hB : E.B.Nondegenerate
theorem IsScan.mem_span [FiniteDimensional K W] {φ : End K V →ₗ[K] End K W} {S : Submodule K W}
    {c : ℤ} {v : W} (hs : IsScan E b φ S c v) (hφ : IsRep E φ) (hst : Stable E φ S)
    (hc : ∀ u ∈ S, casimir hB φ u = (c : K) • u) {u : W} (huS : u ∈ S) (hu : IsTop E b φ u) :
    u ∈ Submodule.span K {v}
```

```lean
-- RootVectors.lean
-- assumes [CharZero K]; h : IsSplitBasis E.toMetricAlgebra b
theorem isTop_iff {W : Type*} [AddCommGroup W] [Module K W] (φ : End K V →ₗ[K] End K W) (u : W) :
    IsTop E b φ u ↔ ∀ i : Fin 24, φ (rootE E b i) u = 0
```

```lean
-- Extension.lean
-- assumes [FiniteDimensional k V]
noncomputable def extRep (φ : End k V →ₗ[k] End k W) : End K (K ⊗[k] V) →ₗ[K] End K (K ⊗[k] W) :=
  (isBaseChange_end k V K).lift
    ((LinearMap.baseChangeHom k K W W) ∘ₗ φ)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem IsRep.extend {φ : End k V →ₗ[k] End k W} (hφ : IsRep E φ) :
    IsRep (E.baseChange K) (extRep K φ)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem Stable.extend {φ : End k V →ₗ[k] End k W} {N : Submodule k W} (hN : Stable E φ N) :
    Stable (E.baseChange K) (extRep K φ) (N.baseChange K)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem casimir_extend (hB : E.B.Nondegenerate) (φ : End k V →ₗ[k] End k W) :
    casimir (baseChange_nondegenerate K hB) (extRep K φ) = (casimir hB φ).baseChange K

noncomputable def extBil (m : W₁ →ₗ[k] W₂ →ₗ[k] W) :
    K ⊗[k] W₁ →ₗ[K] K ⊗[k] W₂ →ₗ[K] K ⊗[k] W :=
  TensorProduct.curry (((TensorProduct.lift m).baseChange K) ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange k K W₁ W₂).symm.toLinearMap)

def IsEquivariant (E : EiconalAlgebra K V) (φ₁ : End K V →ₗ[K] End K W₁)
    (φ₂ : End K V →ₗ[K] End K W₂) (φ : End K V →ₗ[K] End K W) (m : W₁ →ₗ[K] W₂ →ₗ[K] W) : Prop :=
  ∀ x y u v, φ (E.delta x y) (m u v) =
    m (φ₁ (E.delta x y) u) v + m u (φ₂ (E.delta x y) v)

def IsInvariant (E : EiconalAlgebra k V) (φ : End k V →ₗ[k] End k W)
    (β : LinearMap.BilinForm k W) : Prop :=
  ∀ x y u v, β (φ (E.delta x y) u) v = -β u (φ (E.delta x y) v)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem eq_bot_or_eq_of_form {S : Submodule k W} [FiniteDimensional k S] (hS : Stable E φ S)
    {β : LinearMap.BilinForm k W} (hβ : IsInvariant E φ β) {v v' : K ⊗[k] W}
    (hv : ∀ N ≤ S.baseChange K, N ≠ ⊥ → Stable (E.baseChange K) (extRep K φ) N → v ∈ N ∧ v' ∈ N)
    (h0 : LinearMap.BilinForm.baseChange K β v v' ≠ 0) {U : Submodule k W} (hUS : U ≤ S)
    (hU : Stable E φ U) : U = ⊥ ∨ U = S

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem eq_bot_or_eq_of_pos [LinearOrder k] {S : Submodule k W} [FiniteDimensional k S]
    (hS : Stable E φ S) {β : LinearMap.BilinForm k W} (hβ : IsInvariant E φ β)
    (hpos : ∀ u, u ≠ 0 → 0 < β u u) {v : K ⊗[k] W}
    (hv : ∀ N ≤ S.baseChange K, N ≠ ⊥ → Stable (E.baseChange K) (extRep K φ) N →
      v ∈ N ∧ v ≠ 0)
    {U : Submodule k W} (hUS : U ≤ S) (hU : Stable E φ U) : U = ⊥ ∨ U = S
```

```lean
-- RealModel.lean
def realE : EiconalAlgebra ℝ V where
  B := innerₗ V
  mul := starV
  symm x y := real_inner_comm y x
  comm := starV_comm
  assoc_form x y z := by
    change (inner ℝ (starV x y) z : ℝ) = inner ℝ x (starV y z)
    rw [starV_comm, starV_symm]
  eiconal x := by
    have h := starV_polar x x x
    change starV x (starV x x) = (6⁻¹ * (inner ℝ x x : ℝ)) • x
    linear_combination (norm := module) (3⁻¹ : ℝ) • h

theorem delta_realE (a b : V) : realE.delta a b = actV (dd (a : Albert) b)

theorem exists_splitBasis_complex : ∃ b : Basis (Fin 26) ℂ (ℂ ⊗[ℝ] V),
    IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b

def ofRep (r : f4 →ₗ[ℝ] End ℝ W) : End ℝ V →ₗ[ℝ] End ℝ W :=
  r ∘ₗ (LinearMap.exists_leftInverse_of_injective actV
    (LinearMap.ker_eq_bot.2 actV_injective)).choose

@[simp] lemma ofRep_actV (r : f4 →ₗ[ℝ] End ℝ W) (Z : f4) : ofRep r (actV Z) = r Z

theorem isRep_ofRep {r : f4 →ₗ[ℝ] End ℝ W} (hr : ∀ X Y, r ⁅X, Y⁆ = r X * r Y - r Y * r X) :
    IsRep realE (ofRep r)

theorem stable_ofRep (r : f4 →ₗ[ℝ] End ℝ W) (N : Submodule ℝ W) :
    Stable realE (ofRep r) N ↔ ∀ Z, ∀ u ∈ N, r Z u ∈ N

theorem casimir_ofRep (r : f4 →ₗ[ℝ] End ℝ W) {κ : Type*} [Fintype κ]
    (t : OrthonormalBasis κ ℝ f4) :
    casimir realE_nondegenerate (ofRep r) = -∑ c, r (t c) * r (t c)
```

## The Weight-Four Datum, equation (2)

`Λ³V = 273 ⊕ 1053 ⊕ 1274` with irreducible summands. New here is the irreducibility of the **1274**. `La273`, `La1053`, `La1274` are the eigenspaces of `Ω` for `-6`, `-2`, `0`, and `repL r` is the subrepresentation of `F₄` on the eigenspace for `r`, both from the library `WeightFourDatum`.

```lean
-- ThreeForms.lean
def der3L : End ℝ V →ₗ[ℝ] End ℝ (⋀[ℝ]^3 V) where
  toFun := der3
  map_add' X Y := wedge_ext fun a b c => by
    simp only [LinearMap.add_apply, der3_wedge, wedge_add_left, wedge_add_mid, wedge_add_right]
    abel
  map_smul' r X := wedge_ext fun a b c => by
    simp only [LinearMap.smul_apply, der3_wedge, wedge_smul_left, wedge_smul_mid,
      wedge_smul_right, smul_add, RingHom.id_apply]

theorem casimir_La1274 : ∀ u ∈ La1274, casimir realE_nondegenerate der3L u = (36 : ℝ) • u

theorem mem_of_stable_1274 {b : Basis (Fin 26) ℂ (ℂ ⊗[ℝ] V)}
    (h : IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b)
    {N : Submodule ℂ (ℂ ⊗[ℝ] ⋀[ℝ]^3 V)} (hNS : N ≤ La1274.baseChange ℂ) (hN : N ≠ ⊥)
    (hst : Stable (realE.baseChange ℂ) (extRep ℂ der3L) N) :
    tripleK wedgeB (b 2) (b 16) (b 25) ∈ N ∧ tripleK wedgeB (b 2) (b 16) (b 25) ≠ 0

theorem lie_irreducible_La1274 {U : Submodule ℝ (⋀[ℝ]^3 V)} (hU : U ≤ La1274)
    (h : ∀ Z, ∀ x ∈ U, lieL Z x ∈ U) : U = ⊥ ∨ U = La1274

theorem irreducible_La1274 : (repL 0).toRepresentation.IsIrreducible

theorem irreducible_summands : La273 ⊔ La1053 ⊔ La1274 = ⊤ ∧
    (finrank ℝ La273 = 273 ∧ finrank ℝ La1053 = 1053 ∧ finrank ℝ La1274 = 1274) ∧
      (repL (-6)).toRepresentation.IsIrreducible ∧ (repL (-2)).toRepresentation.IsIrreducible ∧
        (repL 0).toRepresentation.IsIrreducible
```

## The Weight-Four Datum, Section 2.2, the label `V_λ`

`V_λ` is the irreducible representation with the highest weight `λ = n₁ ω₁ + … + n₄ ω₄`, with the fundamental weights of Bourbaki.

```lean
-- HighestWeight.lean
structure HasHighestWeight (φ : End ℝ V →ₗ[ℝ] End ℝ W) (S : Submodule ℝ W) (n : Fin 4 → ℤ) :
    Prop where
  stable : Stable realE φ S
  ne_bot : S ≠ ⊥
  irreducible : ∀ N ≤ S.baseChange ℂ, Stable (realE.baseChange ℂ) (extRep ℂ φ) N →
    N = ⊥ ∨ N = S.baseChange ℂ
  top_line : ∀ b : Basis (Fin 26) ℂ (ℂ ⊗[ℝ] V),
    IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b → ∃ v ∈ S.baseChange ℂ, v ≠ 0 ∧
      (∀ i : Fin 24, extRep ℂ φ (rootE (realE.baseChange ℂ) b i) v = 0) ∧
      (∀ j : Fin 4, extRep ℂ φ (cartan (realE.baseChange ℂ) b j) v =
        ((Weyl.wt n j : ℂ) / 2) • v) ∧
      ∀ u ∈ S.baseChange ℂ, (∀ i : Fin 24, extRep ℂ φ (rootE (realE.baseChange ℂ) b i) u = 0) →
        u ∈ Submodule.span ℂ {v}

theorem hasHighestWeight_of_scan [FiniteDimensional ℝ W] (hφ : IsRep realE φ) {S : Submodule ℝ W}
    (hS : Stable realE φ S) (h0 : S ≠ ⊥) (hirr : ∀ U ≤ S, Stable realE φ U → U = ⊥ ∨ U = S) {c : ℤ}
    (hc : ∀ u ∈ S, casimir realE_nondegenerate φ u = (c : ℝ) • u) {n : Fin 4 → ℤ}
    (hv : ∀ b, IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b → ∃ v,
      IsScan (realE.baseChange ℂ) b (extRep ℂ φ) (S.baseChange ℂ) c v ∧
        IsWeight (realE.baseChange ℂ) b (extRep ℂ φ) (Weyl.wt n) v) : HasHighestWeight φ S n

theorem irreducible_complex {S : Submodule ℝ W}
    (hirr : ∀ U ≤ S, Stable realE φ U → U = ⊥ ∨ U = S) {v : ℂ ⊗[ℝ] W}
    (hv : ∀ N ≤ S.baseChange ℂ, N ≠ ⊥ → Stable (realE.baseChange ℂ) (extRep ℂ φ) N →
      v ∈ N ∧ v ≠ 0) {N : Submodule ℂ (ℂ ⊗[ℝ] W)} (hNS : N ≤ S.baseChange ℂ)
    (hN : Stable (realE.baseChange ℂ) (extRep ℂ φ) N) : N = ⊥ ∨ N = S.baseChange ℂ

theorem HasHighestWeight.unique {S : Submodule ℝ W} {n n' : Fin 4 → ℤ} (h : HasHighestWeight φ S n)
    (h' : HasHighestWeight φ S n') : n = n'

theorem HasHighestWeight.irreducible_real {S : Submodule ℝ W} {n : Fin 4 → ℤ}
    (h : HasHighestWeight φ S n) {U : Submodule ℝ W} (hU : U ≤ S) (hst : Stable realE φ U) :
    U = ⊥ ∨ U = S

theorem HasHighestWeight.map {S : Submodule ℝ W} {n : Fin 4 → ℤ} (h : HasHighestWeight φ S n)
    (hf : ∀ x y, ∀ u ∈ S, f (φ (realE.delta x y) u) = φ' (realE.delta x y) (f u))
    (hinj : ∀ u ∈ S, f u = 0 → u = 0) : HasHighestWeight φ' (S.map f) n

theorem HasHighestWeight.of_map {S : Submodule ℝ W} {n : Fin 4 → ℤ} (hS : Stable realE φ S)
    (hf : ∀ x y, ∀ u ∈ S, f (φ (realE.delta x y) u) = φ' (realE.delta x y) (f u))
    (hinj : ∀ u ∈ S, f u = 0 → u = 0) (h : HasHighestWeight φ' (S.map f) n) :
    HasHighestWeight φ S n

theorem HasHighestWeight.hom_eq_zero {S : Submodule ℝ W} {S' : Submodule ℝ W'} {n n' : Fin 4 → ℤ}
    (h : HasHighestWeight φ S n) (h' : HasHighestWeight φ' S' n') (hn : n ≠ n')
    (hf : ∀ x y, ∀ u ∈ S, f (φ (realE.delta x y) u) = φ' (realE.delta x y) (f u))
    (hS : ∀ u ∈ S, f u ∈ S') : ∀ u ∈ S, f u = 0
```

## The Weight-Four Datum, Lemma 2.1 (The two appearances of 1053 are the same irrep)

`52 = V_{ω₁}`, `1274 = V_{ω₂}`, `273 = V_{ω₃}`, `26 = V_{ω₄}`, `V_{ω₁} ⊗ V_{ω₄} = V_{ω₄} ⊕ V_{ω₃} ⊕ V_{ω₁+ω₄}`, `Λ³ V_{ω₄} = V_{ω₃} ⊕ V_{ω₁+ω₄} ⊕ V_{ω₂}`, and the **1053** in `𝔣₄ ⊗ V` and the one in `Λ³V` are both `V_{ω₁+ω₄}`. The other 1053-dimensional irreducible module is `V_{2ω₁}`, the summand of `Sym² 𝔣₄` (Lemma 2.2). Of this sentence it is proved that Weyl's dimension formula gives the number 1053 for no dominant weight except `ω₁+ω₄` and `2ω₁`. The formula itself is not proved.

```lean
-- HighestWeights.lean
theorem highestWeight_V : HasHighestWeight LinearMap.id (⊤ : Submodule ℝ V) ![0, 0, 0, 1]

theorem highestWeight_f4 : HasHighestWeight (ofRep repF) (⊤ : Submodule ℝ f4) ![1, 0, 0, 0]

def lieTL : f4 →ₗ[ℝ] End ℝ T where
  toFun := lieT
  map_add' X Y := TensorProduct.ext' fun Z c => by
    change lieT (X + Y) (Z ⊗ₜ[ℝ] c) = lieT X (Z ⊗ₜ[ℝ] c) + lieT Y (Z ⊗ₜ[ℝ] c)
    rw [lieT_tmul, lieT_tmul, lieT_tmul, add_lie, map_add, LinearMap.add_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  map_smul' r X := TensorProduct.ext' fun Z c => by
    change lieT (r • X) (Z ⊗ₜ[ℝ] c) = r • lieT X (Z ⊗ₜ[ℝ] c)
    rw [lieT_tmul, lieT_tmul, smul_lie, map_smul, LinearMap.smul_apply, smul_add,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul' r ⁅X, Z⁆]

lemma lieTL_apply (Z : f4) : lieTL Z = lieT Z

theorem highestWeight_Ch26 : HasHighestWeight (ofRep lieTL) Ch26 ![0, 0, 0, 1]

theorem highestWeight_Ch273 : HasHighestWeight (ofRep lieTL) Ch273 ![0, 0, 1, 0]

theorem highestWeight_Ch1053 : HasHighestWeight (ofRep lieTL) Ch1053 ![1, 0, 0, 1]

theorem highestWeight_La273 : HasHighestWeight der3L La273 ![0, 0, 1, 0]

theorem highestWeight_La1053 : HasHighestWeight der3L La1053 ![1, 0, 0, 1]

theorem highestWeight_La1274 : HasHighestWeight der3L La1274 ![0, 1, 0, 0]

theorem lemma21 :
    (HasHighestWeight (ofRep repF) (⊤ : Submodule ℝ f4) ![1, 0, 0, 0] ∧
      HasHighestWeight LinearMap.id (⊤ : Submodule ℝ V) ![0, 0, 0, 1]) ∧
    (Ch26 ⊔ Ch273 ⊔ Ch1053 = ⊤ ∧ HasHighestWeight (ofRep lieTL) Ch26 ![0, 0, 0, 1] ∧
      HasHighestWeight (ofRep lieTL) Ch273 ![0, 0, 1, 0] ∧
      HasHighestWeight (ofRep lieTL) Ch1053 ![1, 0, 0, 1]) ∧
    (La273 ⊔ La1053 ⊔ La1274 = ⊤ ∧ HasHighestWeight der3L La273 ![0, 0, 1, 0] ∧
      HasHighestWeight der3L La1053 ![1, 0, 0, 1] ∧
      HasHighestWeight der3L La1274 ![0, 1, 0, 0])

theorem weylDim_summands : (finrank ℝ V : ℚ) = Weyl.weylDim ![0, 0, 0, 1] ∧
    (finrank ℝ f4 : ℚ) = Weyl.weylDim ![1, 0, 0, 0] ∧
    (finrank ℝ Ch273 : ℚ) = Weyl.weylDim ![0, 0, 1, 0] ∧
    (finrank ℝ Sy324 : ℚ) = Weyl.weylDim ![0, 0, 0, 2] ∧
    (finrank ℝ Ch1053 : ℚ) = Weyl.weylDim ![1, 0, 0, 1] ∧
    (finrank ℝ Sy1053 : ℚ) = Weyl.weylDim ![2, 0, 0, 0] ∧
    (finrank ℝ La1274 : ℚ) = Weyl.weylDim ![0, 1, 0, 0]
```

```lean
-- WeylDimension.lean
lemma weylDim_mono {m n : Fin 4 → ℤ} (hm : ∀ i, 0 ≤ m i) (h : ∀ i, m i ≤ n i) :
    Weyl.weylDim m ≤ Weyl.weylDim n

theorem weylDim_eq_1053 {n : Fin 4 → ℤ} (hn : ∀ i, 0 ≤ n i) :
    Weyl.weylDim n = 1053 ↔ n = ![1, 0, 0, 1] ∨ n = ![2, 0, 0, 0]
```

## The Weight-Four Datum, Lemma 2.2 (The diagonal 1053 is not the hook 1053)

The summand of dimension 1053 of `Sym² 𝔣₄` is `V_{2ω₁}`, those of `𝔣₄ ⊗ V` and `Λ³V` are `V_{ω₁+ω₄}`, and `Hom_{F₄}(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0`. The proof says that the irreducible summands of `Sym² 𝔣₄` are **1**, **324** and `V_{2ω₁}`. `Sy` is the space of the symmetric operators on `𝔣₄`.

```lean
-- SymSquare.lean
def repE : f4 →ₗ[ℝ] End ℝ (End ℝ f4) where
  toFun := lieE
  map_add' X Y := LinearMap.ext fun S => LinearMap.ext fun U => by
    simp only [LinearMap.add_apply, lieE_apply, add_lie, map_add]; abel
  map_smul' r X := LinearMap.ext fun S => LinearMap.ext fun U => by
    simp only [LinearMap.smul_apply, lieE_apply, smul_lie, map_smul, RingHom.id_apply, smul_sub]

lemma repE_apply (Z : f4) : repE Z = lieE Z

lemma casimir_repE (S : End ℝ f4) : casimir realE_nondegenerate (ofRep repE) S =
    (36 : ℝ) • S - (2 : ℝ) • opA S

theorem lie_irreducible_Sy1053 {U : Submodule ℝ (End ℝ f4)} (hU : U ≤ Sy1053)
    (h : ∀ Z, ∀ S ∈ U, lieE Z S ∈ U) : U = ⊥ ∨ U = Sy1053

def onE : Representation ℝ F4 (End ℝ f4) := F4.onF.linHom F4.onF

lemma onE_apply (g : F4) (S : End ℝ f4) (X : f4) :
    onE g S X = F4.onF g (S (F4.onF g⁻¹ X))

def repSy1053 : Subrepresentation onE := ⟨Sy1053, fun g _ hS => onE_mem g hS⟩

theorem irreducible_Sy1053 : repSy1053.toRepresentation.IsIrreducible
```

```lean
-- Summand324.lean
def symAct : V →ₗ[ℝ] V →ₗ[ℝ] End ℝ f4 :=
  LinearMap.mk₂ ℝ (fun a b => ddV a ∘ₗ LinearMap.applyₗ b ∘ₗ actV +
      ddV b ∘ₗ LinearMap.applyₗ a ∘ₗ actV)
    (fun a a' b => LinearMap.ext fun X => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, map_add]
      abel)
    (fun r a b => LinearMap.ext fun X => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, map_smul, smul_add])
    (fun a b b' => LinearMap.ext fun X => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, map_add]
      abel)
    (fun r a b => LinearMap.ext fun X => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, map_smul, smul_add])

lemma symAct_apply (a b : V) (X : f4) :
    symAct a b X = ddV a (actV X b) + ddV b (actV X a)

def symMap : V ⊗[ℝ] V →ₗ[ℝ] End ℝ f4 := TensorProduct.lift symAct

lemma symMap_lie2 (Z : f4) (x : V ⊗[ℝ] V) : symMap (lie2 Z x) = repE Z (symMap x)

theorem map_symMap : S324.map symMap = Sy324

theorem lie_irreducible_Sy324 {U : Submodule ℝ (End ℝ f4)} (hU : U ≤ Sy324)
    (h : ∀ Z, ∀ S ∈ U, lieE Z S ∈ U) : U = ⊥ ∨ U = Sy324

def repSy324 : Subrepresentation onE := ⟨Sy324, fun g _ hS => onE_mem g hS⟩

theorem irreducible_Sy324 : repSy324.toRepresentation.IsIrreducible

theorem symSq_f4 : iSupIndep ![Sy1, Sy324, Sy1053] ∧ Sy1 ⊔ Sy324 ⊔ Sy1053 = Sy ∧
    (finrank ℝ Sy1 = 1 ∧ finrank ℝ Sy324 = 324 ∧ finrank ℝ Sy1053 = 1053) ∧
    repSy324.toRepresentation.IsIrreducible ∧ repSy1053.toRepresentation.IsIrreducible
```

```lean
-- HighestWeights.lean
theorem highestWeight_Sy1 : HasHighestWeight (ofRep repE) Sy1 0

theorem highestWeight_Sy324 : HasHighestWeight (ofRep repE) Sy324 ![0, 0, 0, 2]

theorem highestWeight_Sy1053 : HasHighestWeight (ofRep repE) Sy1053 ![2, 0, 0, 0]

theorem lemma22 :
    (iSupIndep ![Sy1, Sy324, Sy1053] ∧ Sy1 ⊔ Sy324 ⊔ Sy1053 = Sy ∧
      finrank ℝ Sy1 = 1 ∧ finrank ℝ Sy324 = 324 ∧ finrank ℝ Sy1053 = 1053) ∧
    (HasHighestWeight (ofRep repE) Sy1 0 ∧ HasHighestWeight (ofRep repE) Sy324 ![0, 0, 0, 2] ∧
      HasHighestWeight (ofRep repE) Sy1053 ![2, 0, 0, 0]) ∧
    ∀ f : End ℝ f4 →ₗ[ℝ] T, (∀ (Z : f4), ∀ S ∈ Sy, f (lieE Z S) = lieT Z (f S)) →
      ∀ S ∈ Sy, f S = 0
```

## The Weight-Four Datum, Lemma 3.2 (Casimir eigenvalues from the Weyl vector), the formula

`C₂(λ) = (λ + ρ, λ + ρ) - (ρ, ρ)`. The table of the values is `Weyl.casimir_table` in the library `WeightFourDatum`. Here: the formula is the value of the operator `-∑_C T_C T_C` on `V_λ`.

```lean
-- HighestWeightCasimir.lean
theorem casimir_comm {k V W : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] {E : EiconalAlgebra k V}
    (hB : E.B.Nondegenerate) {φ : End k V →ₗ[k] End k W} (hφ : IsRep E φ) (x y : V) :
    φ (E.delta x y) * casimir hB φ = casimir hB φ * φ (E.delta x y)

lemma casN_wt (n : Fin 4 → ℤ) : (casN (Weyl.wt n) : ℚ) / 4 = Weyl.cas n

theorem HasHighestWeight.casimir_eq {φ : End ℝ V →ₗ[ℝ] End ℝ W} (hφ : IsRep realE φ)
    {S : Submodule ℝ W} {n : Fin 4 → ℤ} (h : HasHighestWeight φ S n) :
    ∀ u ∈ S, casimir realE_nondegenerate φ u = (Weyl.cas n : ℝ) • u
```

## The Weight-Four Datum, Lemma 4.1, the summand 324 of `Sym²V`

The proof uses `Sym²V = 1 ⊕ 26 ⊕ 324`. `S324` is the last summand, from the library `WeightFourDatum`, where the decomposition is proved (`sym_decomp`).

```lean
-- Summand324.lean
lemma S324_eq : S324 = (part324 realE_nondegenerate).toSubmodule

theorem lie_irreducible_S324 {U : Submodule ℝ (V ⊗[ℝ] V)} (hU : U ≤ S324)
    (h : ∀ Z, ∀ x ∈ U, lie2 Z x ∈ U) : U = ⊥ ∨ U = S324

def repS324 : Subrepresentation onVV := ⟨S324, fun g _ hx => onVV_S324 g hx⟩

theorem irreducible_S324 : repS324.toRepresentation.IsIrreducible
```

```lean
-- HighestWeights.lean
theorem highestWeight_S324 : HasHighestWeight (actL ℝ V) S324 ![0, 0, 0, 2]

def A273 : Submodule ℝ (V ⊗[ℝ] V) := (part273 realE_nondegenerate).toSubmodule

theorem highestWeight_A273 : HasHighestWeight (actL ℝ V) A273 ![0, 0, 1, 0]
```

## The Weight-Four Datum, Proposition I.3 (The content of the span), the summand 324

For `c = -6` the composites `∑ X_b(-1) X_d` with `∑ b ⊗ d` in the **324** of `Sym²V` are either all zero, or they span a **324**. In Lean this is proved for every central charge: the composites are all zero, or the map `∑ b ⊗ d ↦ ∑ X_b(-1) X_d` is injective on `S324`. `WeightFourDatum.span_324_dichotomy` has the irreducibility of `S324` as a hypothesis, and `invariant_le_S324` proves it.

```lean
-- SpanDichotomy.lean
theorem invariant_le_S324 {S : Submodule ℝ (V ⊗[ℝ] V)} (hS : S ≤ S324)
    (hg : ∀ g, ∀ x ∈ S, onVV g x ∈ S) : S = ⊥ ∨ S = S324

theorem composites_324_dichotomy (hρ : Acts ρ X A w) :
    (∀ x ∈ S324, compX X x = 0) ∨ ∀ x ∈ S324, compX X x = 0 → x = 0
```

## Eiconal Algebras in Dimension Twenty-Six, equation (23)

On the Albert branch `V` is `V_{ω₄}`, and `26 ⊗ 26 = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324`, `Sym²V = 1 ⊕ 26 ⊕ 324`, `Λ²V = 52 ⊕ 273`. Proved over every field `k` of characteristic zero. `E.kerDefect` is `ker D_c = Der(J)`, `opTensor hB T` is the tensor `∑ eᵢ ⊗ T eⁱ`, and `symSq`, `altSq` are the symmetric and the antisymmetric tensors.

```lean
-- TensorSquare.lean
-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def opTensor : End k V →ₗ[k] V ⊗[k] V :=
  ∑ i, (TensorProduct.mk k V V (Module.finBasis k V i)) ∘ₗ
    (LinearMap.applyₗ (E.B.dualBasis hB (Module.finBasis k V) i))

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def line1 : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := Submodule.span k {opTensor hB 1}
  lie_mem {X t} ht := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
    change ⁅X, a • opTensor hB 1⁆ ∈ Submodule.span k _
    rw [lie_eq_act, map_smul, act_opTensor hB X.2.1, mul_one, one_mul, sub_self, map_zero,
      smul_zero]
    exact Submodule.zero_mem _

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def part26 : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := LinearMap.range (opTensor hB ∘ₗ E.mul)
  lie_mem {X t} ht := by
    obtain ⟨x, rfl⟩ := ht
    refine ⟨(X : End k V) x, ?_⟩
    rw [lie_eq_act, LinearMap.comp_apply, LinearMap.comp_apply, act_opTensor hB X.2.1]
    refine congrArg _ (LinearMap.ext fun z => ?_)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, mul_of_mem hB X.2,
      add_sub_cancel_right]

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def part52 : LieSubmodule k E.kerDefect (V ⊗[k] V) where
  toSubmodule := E.kerDefect.toSubmodule.map (opTensor hB)
  lie_mem {X t} ht := by
    obtain ⟨D, hD, rfl⟩ := ht
    refine ⟨X * D - D * X, E.kerDefect.lie_mem X.2 hD, ?_⟩
    rw [lie_eq_act, act_opTensor hB X.2.1]

-- assumes hB : E.B.Nondegenerate
noncomputable def part273 : LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  altSq E.kerDefect ⊓
    { LinearMap.ker (TensorProduct.lift (deltaL E)) with
      lie_mem := fun {X t} ht => by
        change TensorProduct.lift (deltaL E) ⁅X, t⁆ = 0
        rw [lie_eq_act, lift_delta_act hB X.2, LinearMap.mem_ker.1 ht, mul_zero, zero_mul,
          sub_zero] }

-- assumes hB : E.B.Nondegenerate
noncomputable def part324 : LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  symSq E.kerDefect ⊓
    { LinearMap.ker (con E.toMetricAlgebra) ⊓ LinearMap.ker (TensorProduct.lift E.mul) with
      lie_mem := fun {X t} ht => by
        refine ⟨?_, ?_⟩
        · change con E.toMetricAlgebra ⁅X, t⁆ = 0
          rw [lie_eq_act]; exact con_act X.2.1 t
        · change TensorProduct.lift E.mul ⁅X, t⁆ = 0
          rw [lie_eq_act, mul_act hB X.2, LinearMap.mem_ker.1 ht.2, map_zero] }

-- assumes hB : E.B.Nondegenerate
lemma mem_part273 {t : V ⊗[k] V} : t ∈ part273 hB ↔
    comm k V V t = -t ∧ TensorProduct.lift (deltaL E) t = 0

-- assumes hB : E.B.Nondegenerate
lemma mem_part324 {t : V ⊗[k] V} : t ∈ part324 hB ↔ comm k V V t = t ∧
    con E.toMetricAlgebra t = 0 ∧ TensorProduct.lift E.mul t = 0
```

```lean
-- AlbertCasimir.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : Module.finrank k V = 26
theorem casimir_V (x : V) : casimir hB LinearMap.id x = (12 : k) • x

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : Module.finrank k V = 26
theorem casimir_kerDefect {T : End k V} (hT : T ∈ E.kerDefect) :
    casimir hB (adL k V) T = (18 : k) • T

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : Module.finrank k V = 26
theorem casimir_ker_Rstar {T : End k V} (hT : T ∈ E.so) (h1 : RstarEnd hB T = 0) :
    casimir hB (adL k V) T = (24 : k) • T

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : Module.finrank k V = 26
theorem casimir_symm {T : End k V} (hT : ∀ x y, E.B (T x) y = E.B x (T y))
    (h1 : ∑ i, E.mul (T (e i)) (E.B.dualBasis hB e i) = 0) (h2 : LinearMap.trace k V T = 0) :
    casimir hB (adL k V) T = (26 : k) • T
```

```lean
-- TensorIrreducible.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : Module.finrank k V = 26
theorem isIrreducible_part26 : LieModule.IsIrreducible k E.kerDefect (part26 hB)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : Module.finrank k V = 26
theorem isIrreducible_part324 : LieModule.IsIrreducible k E.kerDefect (part324 hB)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : Module.finrank k V = 26
theorem isIrreducible_part273 : LieModule.IsIrreducible k E.kerDefect (part273 hB)
```

```lean
-- Adjoint.lean
-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate; h0 : E.rho hB = 0;
--   hn : Module.finrank k V = 26
theorem isIrreducible_part52 : LieModule.IsIrreducible k E.kerDefect (part52 hB)
```

```lean
-- TensorDecomposition.lean
-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def parts : Fin 5 → LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  ![line1 hB, part26 hB, part52 hB, part273 hB, part324 hB]

def partDim : Fin 5 → ℕ := ![1, 26, 52, 273, 324]

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem isIrreducible_V (hn : finrank k V = 26) (h0 : E.rho hB = 0) :
    LieModule.IsIrreducible k E.kerDefect V

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def equivPart26 (hn : finrank k V = 26) (h0 : E.rho hB = 0) :
    V ≃ₗ⁅k, E.kerDefect⁆ part26 hB :=
  { LinearEquiv.ofInjective (opTensor hB ∘ₗ E.mul)
      ((opTensor_injective hB).comp (L_injective hB h0 hn)) with
    map_lie' := fun {X x} => Subtype.ext <| by
      change opTensor hB (E.mul ((X : End k V) x)) = ⁅X, opTensor hB (E.mul x)⁆
      rw [lie_eq_act, act_opTensor hB X.2.1]
      refine congrArg _ (LinearMap.ext fun z => ?_)
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, mul_of_mem hB X.2,
        add_sub_cancel_right] }

-- assumes [FiniteDimensional k V]; hB : E.B.Nondegenerate
noncomputable def equivPart52 : E.kerDefect ≃ₗ⁅k, E.kerDefect⁆ part52 hB :=
  { Submodule.equivMapOfInjective (opTensor hB) (opTensor_injective hB)
      E.kerDefect.toSubmodule with
    map_lie' := fun {X Y} => Subtype.ext <| by
      change opTensor hB ((X : End k V) * Y - Y * X) = ⁅X, opTensor hB (Y : End k V)⁆
      rw [lie_eq_act, act_opTensor hB X.2.1] }

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem albert_decomposition (hn : finrank k V = 26) (hJ : IsAlbert k E.J) :
    (iSupIndep (parts hB) ∧ ⨆ i, parts hB i = ⊤) ∧
    (∀ i, finrank k (parts hB i) = partDim i ∧
      LieModule.IsIrreducible k E.kerDefect (parts hB i)) ∧
    (∀ X : E.kerDefect, ∀ t ∈ line1 hB, ⁅X, t⁆ = 0) ∧
    ((Disjoint (line1 hB) (part26 hB) ∧ Disjoint (line1 hB ⊔ part26 hB) (part324 hB)) ∧
      line1 hB ⊔ part26 hB ⊔ part324 hB = symSq E.kerDefect) ∧
    (Disjoint (part52 hB) (part273 hB) ∧ part52 hB ⊔ part273 hB = altSq E.kerDefect) ∧
    (LieModule.IsIrreducible k E.kerDefect V ∧ Nonempty (V ≃ₗ⁅k, E.kerDefect⁆ part26 hB)) ∧
    Nonempty (E.kerDefect ≃ₗ⁅k, E.kerDefect⁆ part52 hB)

-- assumes [CharZero k]; [FiniteDimensional k V]; hB : E.B.Nondegenerate
theorem top_line_V (hn : finrank k V = 26) (hJ : IsAlbert k E.J) {K : Type*} [Field K]
    [Algebra k K] [IsAlgClosed K] {b : Basis (Fin 26) K (K ⊗[k] V)}
    (h : IsSplitBasis (E.baseChange K).toMetricAlgebra b) :
    (∀ i : Fin 24, rootE (E.baseChange K) b i (b 2) = 0) ∧
    (∀ j : Fin 4, cartan (E.baseChange K) b j (b 2) =
      ((WeightFourDatum.Weyl.wt ![0, 0, 0, 1] j : K) / 2) • b 2) ∧
    ∀ u, (∀ i : Fin 24, rootE (E.baseChange K) b i u = 0) → u ∈ Submodule.span K {b 2}
```
