# Beyond the Communication Map: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`communication-transport`](https://github.com/johnzfitch/communication-transport). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Section 2, equations (1) and (2)

The coupling coefficient `C = ‖RW‖_F / (‖R‖_F ‖W‖_F)` lies in `[0, 1]`, and `C² = ∑ p_k q_l cos² θ_kl` over the principal directions of the two Grams, where `p_k` and `q_l` are the fractions of squared weight.

```lean
-- Grams.lean
def frobSq (M : Matrix l m ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

lemma frobSq_eq_norm_sq (M : Matrix l m ℝ) : frobSq M = ‖M‖ ^ 2

noncomputable def coupling (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) : ℝ :=
  √(frobSq (Mr * Mw)) / (√(frobSq Mr) * √(frobSq Mw))

theorem coupling_mem_Icc (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ∈ Set.Icc 0 1

theorem coupling_sq_eq_sum_cos [DecidableEq n] (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ)
    {U V : Matrix n n ℝ} {c d : n → ℝ} (hG : readerGram Mr = U * diagonal c * Uᵀ)
    (hH : writerGram Mw = V * diagonal d * Vᵀ) :
    coupling Mr Mw ^ 2 = ∑ k, ∑ l, (c k / trace (readerGram Mr)) *
      (d l / trace (writerGram Mw)) * (U.col k ⬝ᵥ V.col l) ^ 2
```

## Section 3.1, the Jordan algebra and the quadratic representation

`L_x y = x ∘ y` and `P(x) = 2L_x² - L_{x²}`, with `P(a)e = a²` and the fundamental formula `P(P(x)y) = P(x)P(y)P(x)`. In the Lean files the Jordan product is written `x * y`. A Jordan algebra is a `NonAssocCommRing` with `IsCommJordan`, with scalars in `ℝ`.

```lean
-- Jordan.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
def Jordan.L : J →ₗ[ℝ] Module.End ℝ J := LinearMap.mul ℝ J

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
def Jordan.P (x : J) : Module.End ℝ J := (2 : ℝ) • (L x * L x) - L (x * x)

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
lemma Jordan.P_apply_one (x : J) : P x 1 = x * x

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]
theorem Jordan.fundamental_formula (x y : J) : P (P x y) = P x * P y * P x
```

## Section 3.1, Euclidean Jordan algebras: the spectral decomposition, the cones, Jordan frames

`J` is a finite-dimensional formally real Jordan algebra, and `tr x` is the sum of the eigenvalues of `x`; the trace form is associative and positive definite. Every `x` has a spectral decomposition `x = ∑ γ_a E_a` with distinct `γ_a` and a complete system of orthogonal idempotents, and it is unique. The closed cone `Ω̄` is the set of squares and `Ω` is its interior. `x^{1/2}` is defined through the eigenvalues. In a simple `J` the spaces `J_ij`, `i < j`, of a Jordan frame have a common dimension `a`, and `n = r + ½ r(r-1) a`. (In Lean the trace is a linear form `tr` with `tr((xy)z) = tr(x(yz))` and `tr(x²) > 0` for `x ≠ 0`. `Jordan.exists_trace_form` shows that a formally real `J` has one. Simple means that `0` and `J` are the only ideals.)

```lean
-- FormallyReal.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.exists_trace_form (hreal : ∀ x y : J, x * x + y * y = 0 → x = 0) :
    ∃ tr : J →ₗ[ℝ] ℝ, (∀ x y z, tr (x * y * z) = tr (x * (y * z))) ∧
      ∀ x, x ≠ 0 → 0 < tr (x * x)

theorem Jordan.formallyReal_of_trace_form {tr : J →ₗ[ℝ] ℝ}
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x y : J) (h : x * x + y * y = 0) : x = 0

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.exists_trace_of_simple [Nontrivial J] (hreal : ∀ x y : J, x * x + y * y = 0 → x = 0)
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) :
    ∃! tr : J →ₗ[ℝ] ℝ, (∀ x y z, tr (x * y * z) = tr (x * (y * z))) ∧
      (∀ x, x ≠ 0 → 0 < tr (x * x)) ∧ ∀ c, IsPrimIdem c → tr c = 1

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.tr_eq_sum_eigenvalues {tr : J →ₗ[ℝ] ℝ}
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hone : ∀ c, IsPrimIdem c → tr c = 1) (x : J) :
    ∃ (s : Finset J) (l : J → ℝ), IsPrimSystem s ∧ ∑ c ∈ s, c = 1 ∧ ∑ c ∈ s, l c • c = x ∧
      tr x = ∑ c ∈ s, l c
```

```lean
-- JordanSpectral.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
noncomputable def Jordan.ev (x : J) : ℝ[X] →ₗ[ℝ] J where
  toFun p := aeval (L x) p 1
  map_add' p q := by simp
  map_smul' c p := by simp

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]
theorem Jordan.ev_mul (x : J) (p q : ℝ[X]) : ev x (p * q) = ev x p * ev x q

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
noncomputable def Jordan.eig (x : J) : Finset ℝ :=
  (Module.End.finite_hasEigenvalue (L x)).toFinset

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
noncomputable def Jordan.fc (x : J) (f : ℝ → ℝ) : J := ev x (Lagrange.interpolate (eig x) id f)

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
noncomputable def Jordan.specIdem (x : J) (γ : ℝ) : J := fc x fun t => if t = γ then 1 else 0

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
noncomputable def Jordan.specSet (x : J) : Finset ℝ := by
  classical exact (eig x).filter fun γ => specIdem x γ ≠ 0

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
theorem Jordan.spectral_theorem [IsCommJordan J]
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) :
    ∑ γ ∈ specSet x, γ • specIdem x γ = x ∧ ∑ γ ∈ specSet x, specIdem x γ = 1 ∧
    (∀ γ, specIdem x γ * specIdem x γ = specIdem x γ) ∧
    (∀ γ δ, γ ≠ δ → specIdem x γ * specIdem x δ = 0) ∧
    ∀ γ ∈ specSet x, specIdem x γ ≠ 0

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
theorem Jordan.fc_eq_sum (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) (f : ℝ → ℝ) :
    fc x f = ∑ γ ∈ specSet x, f γ • specIdem x γ

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
theorem Jordan.spectral_unique {ι : Type*} {s : Finset ι} {E : ι → J} {γ : ι → ℝ}
    (h1 : ∑ i ∈ s, E i = 1) (hi : ∀ i ∈ s, E i * E i = E i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i * E j = 0) (h0 : ∀ i ∈ s, E i ≠ 0)
    (hγ : ∀ i ∈ s, ∀ j ∈ s, γ i = γ j → i = j) :
    (∀ i ∈ s, specIdem (∑ i ∈ s, γ i • E i) (γ i) = E i) ∧
    ∀ t, t ∈ specSet (∑ i ∈ s, γ i • E i) ↔ ∃ i ∈ s, γ i = t
```

```lean
-- JordanCone.lean
def Jordan.closedCone (J : Type*) [NonAssocCommRing J] : Set J := {x | ∃ y, x = y * y}

def Jordan.openCone (J : Type*) [NonAssocCommRing J] [Module ℝ J] : Set J :=
  {x | ∃ ε : ℝ, 0 < ε ∧ x - ε • 1 ∈ closedCone J}

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.openCone_eq_interior [TopologicalSpace J] [IsTopologicalAddGroup J]
    [ContinuousSMul ℝ J] [T2Space J] (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) : openCone J = interior (closedCone J)

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.mem_closedCone_iff (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} :
    x ∈ closedCone J ↔ ∀ z, 0 ≤ tr (x * z * z)

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.mem_closedCone_iff_spec (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} :
    x ∈ closedCone J ↔ ∀ γ ∈ specSet x, 0 ≤ γ

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.mem_openCone_iff_spec (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} :
    x ∈ openCone J ↔ ∀ γ ∈ specSet x, 0 < γ

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
noncomputable def Jordan.jroot (x : J) : J := fc x Real.sqrt

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
noncomputable def Jordan.jrootInv (x : J) : J := fc x fun γ => (√γ)⁻¹

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.jroot_spec (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} (hx : x ∈ closedCone J) :
    jroot x ∈ closedCone J ∧ jroot x * jroot x = x ∧
      ∀ y ∈ closedCone J, y * y = x → y = jroot x

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.P_mem_openCone (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {a K : J} (ha : a ∈ openCone J) (hK : K ∈ openCone J) :
    P a K ∈ openCone J

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.P_mem_closedCone (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {a K : J} (ha : a ∈ closedCone J)
    (hK : K ∈ closedCone J) : P a K ∈ closedCone J
```

```lean
-- PrimitiveFrame.lean
def Jordan.IsPrimIdem (c : J) : Prop :=
  c * c = c ∧ c ≠ 0 ∧ ∀ a b, a * a = a → b * b = b → a * b = 0 → a + b = c → a = 0 ∨ b = 0

-- assumes [IsCommJordan J]; [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
theorem Jordan.IsPrimIdem.line (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hc : IsPrimIdem c) (hx : c * x = x) :
    ∃ t : ℝ, x = t • c

-- assumes [IsCommJordan J]; [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
theorem Jordan.exists_primitive_sum {e : J} (he : e * e = e) :
    ∃ s : Finset J, IsPrimSystem s ∧ ∑ c ∈ s, c = e

-- assumes [IsCommJordan J]; [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
theorem Jordan.IsPrimIdem.exists_frame (hc : IsPrimIdem c) :
    ∃ s : Finset J, c ∈ s ∧ IsPrimSystem s ∧ ∑ d ∈ s, d = 1

-- assumes [IsCommJordan J]; [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
theorem Jordan.exists_frame_diag (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) :
    ∃ (s : Finset J) (l : J → ℝ), IsPrimSystem s ∧ ∑ c ∈ s, c = 1 ∧ ∑ c ∈ s, l c • c = x
```

```lean
-- SimplePeirce.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.exists_normalized_trace [Nontrivial J]
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) :
    ∃! tr' : J →ₗ[ℝ] ℝ, (∀ x y z, tr' (x * y * z) = tr' (x * (y * z))) ∧
      (∀ x, x ≠ 0 → 0 < tr' (x * x)) ∧ ∀ c, IsPrimIdem c → tr' c = 1

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.exists_peirce_constant (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hone : ∀ c : J, IsPrimIdem c → tr c = 1)
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) :
    ∃ a : ℕ, 0 < a ∧ (∀ c d : J, IsPrimIdem c → IsPrimIdem d → c * d = 0 →
        Module.finrank ℝ (peirceSpace c d) = a) ∧
      (Module.finrank ℝ J : ℝ) = tr 1 + a * tr 1 * (tr 1 - 1) / 2
```

## Section 3.1 and Section 4.1, the carrier `Sym(d)`

`Sym(d)` with `x ∘ y = ½(xy + yx)`, `P(a)x = axa`, `⟨x, y⟩ = tr(xy)`, `tr e = d`, `dim Sym(d) = d(d+1)/2`, `dim J₀ = (d-1)(d+2)/2`. `Aut(Sym(d)) = {x ↦ RxRᵀ : R ∈ O(d)} = O(d)/{±I}`. It is simple, its cones are the positive semidefinite and the positive definite matrices, and its primitive idempotents are the idempotents of trace one. (`Sym n` is the space of symmetric matrices; its product and unit are the instances in `Carrier.lean`.)

```lean
-- Carrier.lean
def Sym (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {X | Xᵀ = X}
  add_mem' := by intro X Y (hX : Xᵀ = X) (hY : Yᵀ = Y); simp [hX, hY]
  zero_mem' := by simp
  smul_mem' := by intro c X (hX : Xᵀ = X); simp [hX]

lemma Sym.coe_P (a x : Sym n) : (Jordan.P a x : Matrix n n ℝ) = a.1 * x.1 * a.1

def Sym.tr : Sym n →ₗ[ℝ] ℝ := (traceLinearMap n ℝ ℝ).comp (Sym n).subtype

lemma Sym.tr_mul (x y : Sym n) : tr (x * y) = trace (x.1 * y.1)

lemma Sym.tr_assoc (x y z : Sym n) : tr (x * y * z) = tr (x * (y * z))

lemma Sym.tr_mul_self_pos {x : Sym n} (hx : x ≠ 0) : 0 < tr (x * x)

lemma Sym.tr_one : tr (1 : Sym n) = Fintype.card n
```

```lean
-- SymNull.lean
theorem finrank_sym : Module.finrank ℝ (Sym n) = Fintype.card n * (Fintype.card n + 1) / 2

theorem finrank_traceless [Nonempty n] : (Module.finrank ℝ (LinearMap.ker (Sym.tr (n := n))) : ℝ) =
    ((Fintype.card n : ℝ) - 1) * (Fintype.card n + 2) / 2
```

```lean
-- PolarLift.lean
def Ad (R : Matrix n n ℝ) : Module.End ℝ (Sym n) where
  toFun x := ⟨R * x.1 * Rᵀ, by
    rw [mem_Sym, transpose_mul, transpose_mul, transpose_transpose, Sym.transpose_coe,
      Matrix.mul_assoc]⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

theorem Ad_eq_iff {R' : Matrix n n ℝ} : Ad R = Ad R' ↔ R = R' ∨ R = -R'
```

```lean
-- SymAut.lean
theorem isAut_iff {T : Module.End ℝ (Sym n)} : IsAut T ↔
    ∃ R ∈ orthogonalGroup n ℝ, T = Ad R ∧ ∀ R', T = Ad R' → R' = R ∨ R' = -R
```

```lean
-- SymEuclidean.lean
theorem sym_simple (I : Submodule ℝ (Sym n)) (hI : ∀ x, ∀ y ∈ I, x * y ∈ I) : I = ⊥ ∨ I = ⊤

theorem Sym.mem_closedCone_iff {x : Sym n} :
    x ∈ closedCone (Sym n) ↔ (x : Matrix n n ℝ).PosSemidef

theorem Sym.mem_openCone_iff {x : Sym n} : x ∈ openCone (Sym n) ↔ (x : Matrix n n ℝ).PosDef

theorem Sym.jroot_eq {x : Sym n} (hx : (x : Matrix n n ℝ).PosSemidef) : jroot x = symRoot x.1

theorem Sym.jtransporter_eq {q K : Sym n} (hq : (q : Matrix n n ℝ).PosDef)
    (hK : (K : Matrix n n ℝ).PosDef) : jtransporter q K = transporter q.1 K.1

theorem Sym.isPrimIdem_iff {c : Sym n} : IsPrimIdem c ↔ c * c = c ∧ Sym.tr c = 1
```

## Section 3.3, equation (4)

`𝒰(q, K) = P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})` with `S = P(q^{1/2})K`. The properties are in Theorem 4.1(c).

```lean
-- PolarLift.lean
noncomputable def symRoot (q : Matrix n n ℝ) : Sym n := ⟨root q, root_transpose q⟩

noncomputable def symRootInv (q : Matrix n n ℝ) : Sym n :=
  ⟨(root q)⁻¹, by rw [mem_Sym, transpose_nonsing_inv, root_transpose]⟩

noncomputable def transporter (q K : Matrix n n ℝ) : Module.End ℝ (Sym n) :=
  Jordan.P (symRootInv (interaction q K)) * Jordan.P (symRoot q) * Jordan.P (symRoot K)
```

## Section 3.3, equation (5)

The triple `(S/tr S, log tr S, 𝒰(q, K)|_{J₀})` determines the pair operator, and the pair operator determines it.

```lean
-- PairOperator.lean
theorem triple_iff [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) (hq' : q'.PosDef)
    (hK' : K'.PosDef) :
    (state (interaction q K) = state (interaction q' K') ∧
      Real.log (trace (interaction q K)) = Real.log (trace (interaction q' K')) ∧
      ∀ x ∈ LinearMap.ker Sym.tr, transporter q K x = transporter q' K' x) ↔
    pairOp q K = pairOp q' K'
```

## Section 3.3, equation (6)

The contrast filter `α_ij = (√κ_i - √κ_j) / (2(√κ_i + √κ_j)) = ½ tanh((log κ_i - log κ_j)/4)` vanishes exactly on the edges without contrast.

```lean
-- EdgeFilter.lean
noncomputable def contrast (a b : ℝ) : ℝ := 1 / 2 * Real.tanh ((Real.log a - Real.log b) / 4)

theorem contrast_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    contrast a b = (√a - √b) / (2 * (√a + √b))

theorem contrast_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : contrast a b = 0 ↔ a = b
```

## Definition 4.1 (head operators, raw Grams, normalized states)

The raw Grams `H = M_w M_wᵀ` and `G = M_rᵀ M_r`, the unit-trace states, and `S = q^{1/2} K q^{1/2}`, which lies in the closed cone.

```lean
-- SquareRoot.lean
noncomputable def root (A : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt A

lemma root_mul_root (hA : A.PosSemidef) : root A * root A = A

lemma root_eq (hB : B.PosSemidef) (h : B * B = A) : root A = B
```

```lean
-- Grams.lean
def writerGram (M : Matrix n m ℝ) : Matrix n n ℝ := M * Mᵀ

def readerGram (M : Matrix l n ℝ) : Matrix n n ℝ := Mᵀ * M

noncomputable def state (H : Matrix n n ℝ) : Matrix n n ℝ := (trace H)⁻¹ • H

noncomputable def interaction (q K : Matrix n n ℝ) : Matrix n n ℝ := root q * K * root q

lemma writerGram_posSemidef [Finite n] (M : Matrix n m ℝ) : (writerGram M).PosSemidef

lemma readerGram_posSemidef [Finite n] (M : Matrix l n ℝ) : (readerGram M).PosSemidef

lemma trace_state_writerGram {M : Matrix n m ℝ} (hM : M ≠ 0) :
    trace (state (writerGram M)) = 1

lemma trace_state_readerGram {M : Matrix l n ℝ} (hM : M ≠ 0) :
    trace (state (readerGram M)) = 1

lemma interaction_posSemidef (hK : K.PosSemidef) : (interaction q K).PosSemidef
```

## Remark 4.1 (the Grams of real heads are singular), the general part

With `d_head` columns the Grams have rank at most `d_head`. For `d_head < d` they are not in the open cone, their kernel has dimension at least `d - d_head`, and `P(H^{1/2})` is singular.

```lean
-- Grams.lean
theorem rank_writerGram_le (WO : Matrix n m ℝ) (WV : Matrix l m ℝ) :
    (writerGram (WO * WVᵀ)).rank ≤ Fintype.card m

theorem rank_readerGram_le (WQ : Matrix l m ℝ) (WK : Matrix n m ℝ) :
    (readerGram (WQ * WKᵀ)).rank ≤ Fintype.card m

theorem writerGram_singular (WO : Matrix n m ℝ) (WV : Matrix l m ℝ)
    (h : Fintype.card m < Fintype.card n) : ¬(writerGram (WO * WVᵀ)).PosDef ∧
      Fintype.card n - Fintype.card m ≤
        Module.finrank ℝ (LinearMap.ker (writerGram (WO * WVᵀ)).mulVecLin)
```

```lean
-- PolarLift.lean
theorem not_injective_P_root (hK : K.PosSemidef) (hK' : ¬K.PosDef) :
    ¬Function.Injective (Jordan.P (symRoot K))
```

## Definition 4.2 (the two orientation registers)

`M_w = H^{1/2} V` with a unique partial isometry `V` whose final space is `ran H`. The Gram determines this space and nothing else about `V`. If `H` is invertible, `V ∈ O(d)`, and `M_w ↦ -M_w` negates `V`. The reader's `U` is defined symmetrically from `M_r = U G^{1/2}`. For `q`, `K` in the open cone `q^{1/2} K^{1/2} = S^{1/2} Q` with `Q ∈ O(d)`, and `Q` is not a function of the trace pairing.

```lean
-- Orientation.lean
def IsPartialIsometry (V : Matrix n n ℝ) : Prop := V * Vᵀ * V = V

noncomputable def rootPinv (H : Matrix n n ℝ) : Matrix n n ℝ := cfc (fun x : ℝ => (√x)⁻¹) H

noncomputable def orientation (M : Matrix n n ℝ) : Matrix n n ℝ := rootPinv (M * Mᵀ) * M

theorem exists_unique_orientation (M : Matrix n n ℝ) :
    ∃! V : Matrix n n ℝ, M = root (writerGram M) * V ∧ IsPartialIsometry V ∧
      LinearMap.range V.mulVecLin = LinearMap.range (writerGram M).mulVecLin

theorem orientation_arbitrary (hH : H.PosSemidef) (hV : IsPartialIsometry V)
    (hr : LinearMap.range V.mulVecLin = LinearMap.range H.mulVecLin) :
    writerGram (root H * V) = H ∧ orientation (root H * V) = V

theorem orientation_mem_orthogonalGroup (h : (writerGram M).PosDef) :
    orientation M ∈ orthogonalGroup n ℝ

theorem orientation_neg (M : Matrix n n ℝ) : orientation (-M) = -orientation M

theorem exists_unique_reader_orientation (M : Matrix n n ℝ) :
    ∃! U : Matrix n n ℝ, M = U * root (readerGram M) ∧ IsPartialIsometry U ∧
      LinearMap.range Uᵀ.mulVecLin = LinearMap.range (readerGram M).mulVecLin
```

```lean
-- PolarLift.lean
noncomputable def polarQ (q K : Matrix n n ℝ) : Matrix n n ℝ :=
  (root (interaction q K))⁻¹ * root q * root K

theorem root_mul_polarQ (hq : q.PosDef) (hK : K.PosDef) :
    root (interaction q K) * polarQ q K = root q * root K

lemma eq_polarQ (hq : q.PosDef) (hK : K.PosDef) (h : root q * root K = root (interaction q K) * R) :
    R = polarQ q K

theorem polarQ_mem (hq : q.PosDef) (hK : K.PosDef) : polarQ q K ∈ orthogonalGroup n ℝ

theorem polarQ_smul (hq : q.PosDef) (hK : K.PosDef) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    polarQ (μ • q) (ν • K) = polarQ q K

theorem polarQ_state [Nonempty n] (hG : G.PosDef) (hH : H.PosDef) :
    polarQ (state G) (state H) = polarQ G H
```

```lean
-- PairOperator.lean
theorem polarQ_not_function_of_trace :
    ∃ q K K' : Matrix (Fin 2) (Fin 2) ℝ, q.PosDef ∧ K.PosDef ∧ K'.PosDef ∧ trace q = 1 ∧
      trace K = 1 ∧ trace K' = 1 ∧ trace (interaction q K) = trace (interaction q K') ∧
      polarQ q K = 1 ∧ polarQ q K' ≠ 1
```

## Theorem 4.1(a), closed cone

`tr S = ⟨q, K⟩` for `q`, `K` in the closed cone, and `C² = tr S` for the Gram states; before normalization `C² = tr S / (tr G tr H)`. (`Jordan.closed_cone_trace` is the first part in a Euclidean Jordan algebra; the others are on `Sym(d)`.)

```lean
-- JordanCone.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.closed_cone_trace (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {q K : J} (hq : q ∈ closedCone J)
    (hK : K ∈ closedCone J) :
    P (jroot q) K ∈ closedCone J ∧ tr (P (jroot q) K) = tr (q * K)
```

```lean
-- JordanLift.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
theorem Jordan.trace_quad (tr : J →ₗ[ℝ] ℝ) (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (a K : J) :
    tr (P a K) = tr (a * a * K)
```

```lean
-- Grams.lean
theorem trace_interaction (hq : q.PosSemidef) (K : Matrix n n ℝ) :
    trace (interaction q K) = trace (q * K)

theorem frobSq_mul (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    frobSq (Mr * Mw) = trace (interaction (readerGram Mr) (writerGram Mw))

theorem coupling_sq_raw (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ^ 2 = trace (interaction (readerGram Mr) (writerGram Mw)) /
      (trace (readerGram Mr) * trace (writerGram Mw))

theorem coupling_sq (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ^ 2 =
      trace (interaction (state (readerGram Mr)) (state (writerGram Mw)))

theorem coupling_sq_eq_inner (Mr : Matrix l n ℝ) (Mw : Matrix n m ℝ) :
    coupling Mr Mw ^ 2 = trace (state (readerGram Mr) * state (writerGram Mw))
```

## Theorem 4.1(b), Peirce form

With the spectral idempotents `E_a` of `q`, `tr S = ∑ γ_a tr(E_a ∘ K) = ∑ γ_a ⟨E_a, K_aa⟩`, and every off-diagonal component `K_ab` is annihilated. (First in a Euclidean Jordan algebra, then for a given complete system of idempotents, then on `Sym(d)`, where `spec q` is the set of eigenvalues and `specProj q a` the spectral idempotent.)

```lean
-- JordanCone.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.closed_cone_peirce (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {q : J} (hq : q ∈ closedCone J) (K : J) :
    tr (P (jroot q) K) = ∑ γ ∈ specSet q, γ * tr (specIdem q γ * K) ∧
    tr (P (jroot q) K) = ∑ γ ∈ specSet q, γ * tr (specIdem q γ * P (specIdem q γ) K) ∧
    ∀ γ ∈ specSet q, ∀ δ ∈ specSet q, γ ≠ δ →
      tr (q * peirce (specIdem q γ) (specIdem q δ) K) = 0
```

```lean
-- JordanLift.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
def Jordan.peirce (E F : J) : Module.End ℝ J := P (E + F) - P E - P F

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
theorem Jordan.peirce_decomposition [DecidableEq ι] (h1 : ∑ i ∈ s, E i = 1) (K : J) :
    K = ∑ i ∈ s, P (E i) K + (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s.erase i, peirce (E i) (E j) K

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
theorem Jordan.trace_peirce (tr : J →ₗ[ℝ] ℝ) (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hi : ∀ i ∈ s, E i * E i = E i) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i * E j = 0) (K : J) :
    tr ((∑ i ∈ s, γ i • E i) * K) = ∑ i ∈ s, γ i * tr (E i * K) ∧
    tr ((∑ i ∈ s, γ i • E i) * K) = ∑ i ∈ s, γ i * tr (E i * P (E i) K) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → tr ((∑ i ∈ s, γ i • E i) * peirce (E i) (E j) K) = 0
```

```lean
-- Spectral.lean
noncomputable def spec (q : Matrix n n ℝ) : Finset ℝ := (finite_real_spectrum (A := q)).toFinset

noncomputable def specProj (q : Matrix n n ℝ) (γ : ℝ) : Matrix n n ℝ :=
  cfc (fun x : ℝ => if x = γ then 1 else 0) q

lemma specProj_mul_self (hq : qᵀ = q) (γ : ℝ) : specProj q γ * specProj q γ = specProj q γ

lemma specProj_mul_of_ne (hq : qᵀ = q) {a b : ℝ} (h : a ≠ b) : specProj q a * specProj q b = 0

lemma sum_specProj (hq : qᵀ = q) : ∑ γ ∈ spec q, specProj q γ = 1

lemma sum_smul_specProj (hq : qᵀ = q) : ∑ γ ∈ spec q, γ • specProj q γ = q

lemma specProj_mulVec_eq_iff (hq : qᵀ = q) (γ : ℝ) (v : n → ℝ) :
    specProj q γ *ᵥ v = v ↔ q *ᵥ v = γ • v
```

```lean
-- PeirceForm.lean
theorem trace_specProj_block (hq : qᵀ = q) (K : Matrix n n ℝ) {a b c : ℝ} (h : ¬(a = b ∧ b = c)) :
    trace (specProj q a * (specProj q b * K * specProj q c)) = 0

theorem trace_mul_offdiag (hq : qᵀ = q) (K : Matrix n n ℝ) {b c : ℝ} (hbc : b ≠ c) :
    trace (q * (specProj q b * K * specProj q c)) = 0

theorem trace_interaction_peirce (hq : q.PosSemidef) (K : Matrix n n ℝ) :
    trace (interaction q K) = ∑ a ∈ spec q, a * trace (specProj q a * K) ∧
    trace (interaction q K) =
      ∑ a ∈ spec q, a * trace (specProj q a * (specProj q a * K * specProj q a))

theorem trace_interaction_congr (hq : q.PosSemidef)
    (h : ∀ a ∈ spec q, specProj q a * K * specProj q a = specProj q a * K' * specProj q a) :
    trace (interaction q K) = trace (interaction q K')
```

## Theorem 4.1(c), open-cone polar lift

`𝒰(q, K) ∈ Aut(J)` and `P(q^{1/2}) P(K^{1/2}) = P(S^{1/2}) 𝒰(q, K)`. (`Jordan.open_cone_lift` is this in a Euclidean Jordan algebra. `Jordan.polar_lift` is the algebraic part with given square roots.) On `Sym(d)`, `𝒰 = Ad(Q)`, `M_r M_w = U S^{1/2} Q V`, `‖M_r M_w‖_F² = tr S` does not depend on `U`, `Q`, `V`, and `Q = I` iff the Grams commute iff the off-diagonal components of (b) vanish. `Q = -I` does not occur, and `𝒰 = 1` iff `[Q] = [I]` in `O(d)/{±I}`.

```lean
-- JordanCone.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
noncomputable def Jordan.jtransporter (q K : J) : Module.End ℝ J :=
  P (jrootInv (P (jroot q) K)) * P (jroot q) * P (jroot K)

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.open_cone_lift (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {q K : J} (hq : q ∈ openCone J) (hK : K ∈ openCone J) :
    P (jroot q) K ∈ openCone J ∧ IsAut (jtransporter q K) ∧
    P (jroot q) * P (jroot K) = P (jroot (P (jroot q) K)) * jtransporter q K
```

```lean
-- JordanLift.lean
def Jordan.IsAut (T : Module.End ℝ J) : Prop := Function.Bijective T ∧ ∀ x y, T (x * y) = T x * T y

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.polar_lift {a b s s' : J} (hs : s * s = P a (b * b)) (hs' : P s' * P s = 1) :
    IsAut (P s' * P a * P b) ∧ P a * P b = P s * (P s' * P a * P b)
```

```lean
-- PolarLift.lean
theorem transporter_spec (hq : q.PosDef) (hK : K.PosDef) :
    Jordan.IsAut (transporter q K) ∧
    Jordan.P (symRoot q) * Jordan.P (symRoot K) =
      Jordan.P (symRoot (interaction q K)) * transporter q K ∧
    transporter q K = Ad (polarQ q K)

noncomputable def readerOrientation (M : Matrix n n ℝ) : Matrix n n ℝ := (orientation Mᵀ)ᵀ

theorem composite_factorization (hr : IsUnit Mr) (hw : IsUnit Mw) :
    Mr * Mw = readerOrientation Mr * root (interaction (readerGram Mr) (writerGram Mw)) *
      polarQ (readerGram Mr) (writerGram Mw) * orientation Mw ∧
    readerOrientation Mr ∈ orthogonalGroup n ℝ ∧
    polarQ (readerGram Mr) (writerGram Mw) ∈ orthogonalGroup n ℝ ∧
    orientation Mw ∈ orthogonalGroup n ℝ

theorem frobSq_orthogonal {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) (A : Matrix n n ℝ) : frobSq (U * A * V) = frobSq A

theorem frobSq_composite {S U V : Matrix n n ℝ} (hS : S.PosSemidef) (hU : U ∈ orthogonalGroup n ℝ)
    (hR : R ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ) :
    frobSq (U * root S * R * V) = trace S

theorem polarQ_eq_one_iff (hq : q.PosDef) (hK : K.PosDef) : polarQ q K = 1 ↔ Commute q K

noncomputable def specSym (hq : qᵀ = q) (γ : ℝ) : Sym n := ⟨specProj q γ, specProj_transpose hq γ⟩

lemma Sym.coe_peirce (E F x : Sym n) :
    (Jordan.peirce E F x : Matrix n n ℝ) = E.1 * x.1 * F.1 + F.1 * x.1 * E.1

theorem polarQ_eq_one_iff_peirce (hq : q.PosDef) (hK : K.PosDef) : polarQ q K = 1 ↔
    ∀ a ∈ spec q, ∀ b ∈ spec q, a ≠ b →
      Jordan.peirce (specSym (transpose_of_posDef hq) a) (specSym (transpose_of_posDef hq) b)
        ⟨K, transpose_of_posDef hK⟩ = 0

theorem polarQ_eq_one_iff_blocks (hq : q.PosDef) (hK : K.PosDef) : polarQ q K = 1 ↔
    ∀ a ∈ spec q, ∀ b ∈ spec q, a ≠ b → specProj q a * K * specProj q b = 0

theorem polarQ_ne_neg_one [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) : polarQ q K ≠ -1

theorem transporter_eq_one_iff [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) :
    (transporter q K = 1 ↔ polarQ q K = 1 ∨ polarQ q K = -1) ∧
    (transporter q K = 1 ↔ Commute q K)
```

## Theorem 4.1(d), singular case

On the active supports `q^{1/2} K^{1/2} = S^{1/2} V'` with a partial isometry `V'` that is determined on `ker(q^{1/2} K^{1/2})^⊥` and has an arbitrary extension to the complement. For the ridge states `q + ρe`, `K + ρe` part (c) applies at every `ρ > 0`, and the limits for `ρ → 0` are determined up to the orthogonal matrices that fix `ker(q^{1/2} K^{1/2})^⊥`. The identity in (a) needs no change, see above. (`Jordan.ridge_lift` is the ridge convention in a Euclidean Jordan algebra.)

```lean
-- Singular.lean
theorem singular_polar (hK : K.PosSemidef) : ∃! V : Matrix n n ℝ,
    root q * root K = root (interaction q K) * V ∧ IsPartialIsometry V ∧
      LinearMap.range V.mulVecLin = LinearMap.range (interaction q K).mulVecLin

theorem singular_extension_iff (hK : K.PosSemidef) {W : Matrix n n ℝ}
    (hW : W ∈ orthogonalGroup n ℝ) : root q * root K = root (interaction q K) * W ↔
      ∀ x, (∀ y, (root q * root K) *ᵥ y = 0 → y ⬝ᵥ x = 0) →
        W *ᵥ x = orientation (root q * root K) *ᵥ x

theorem singular_extension_orbit (hK : K.PosSemidef) {W W' : Matrix n n ℝ}
    (hW : W ∈ orthogonalGroup n ℝ) (h : root q * root K = root (interaction q K) * W) :
    (W' ∈ orthogonalGroup n ℝ ∧ root q * root K = root (interaction q K) * W') ↔
      ∃ R ∈ orthogonalGroup n ℝ,
        (∀ x, (∀ y, (root q * root K) *ᵥ y = 0 → y ⬝ᵥ x = 0) → R *ᵥ x = x) ∧ W' = W * R

def ridge (q : Matrix n n ℝ) (ρ : ℝ) : Matrix n n ℝ := q + ρ • (1 : Matrix n n ℝ)

theorem ridge_polar (hq : q.PosSemidef) (hK : K.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    polarQ (ridge q ρ) (ridge K ρ) ∈ orthogonalGroup n ℝ ∧
    root (ridge q ρ) * root (ridge K ρ) =
      root (interaction (ridge q ρ) (ridge K ρ)) * polarQ (ridge q ρ) (ridge K ρ) ∧
    transporter (ridge q ρ) (ridge K ρ) = Ad (polarQ (ridge q ρ) (ridge K ρ))

theorem tendsto_interaction_ridge (hq : q.PosSemidef) (K : Matrix n n ℝ) :
    Tendsto (fun ρ => interaction (ridge q ρ) (ridge K ρ)) (𝓝[>] 0) (𝓝 (interaction q K))

theorem tendsto_trace_ridge (hq : q.PosSemidef) (K : Matrix n n ℝ) :
    Tendsto (fun ρ => trace (interaction (ridge q ρ) (ridge K ρ))) (𝓝[>] 0)
      (𝓝 (trace (interaction q K)))

theorem ridge_limit_point (hq : q.PosSemidef) (hK : K.PosSemidef) {W : Matrix n n ℝ}
    (hW : MapClusterPt W (𝓝[>] 0) fun ρ => polarQ (ridge q ρ) (ridge K ρ)) :
    W ∈ orthogonalGroup n ℝ ∧ root q * root K = root (interaction q K) * W

theorem exists_ridge_limit_point (hq : q.PosSemidef) (hK : K.PosSemidef) :
    ∃ W ∈ orthogonalGroup n ℝ,
      MapClusterPt W (𝓝[>] 0) fun ρ => polarQ (ridge q ρ) (ridge K ρ)

theorem open_space_example :
    let q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    (∀ v, q *ᵥ v = 0 → K *ᵥ v = 0 → v = 0) ∧ root q * root K = 0 ∧ interaction q K = 0 ∧
      ∀ W, root q * root K = root (interaction q K) * W
```

```lean
-- JordanCone.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.ridge_lift (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {q K : J} (hq : q ∈ closedCone J) (hK : K ∈ closedCone J)
    {ρ : ℝ} (hρ : 0 < ρ) :
    q + ρ • 1 ∈ openCone J ∧ K + ρ • 1 ∈ openCone J ∧
    IsAut (jtransporter (q + ρ • 1) (K + ρ • 1)) ∧
    P (jroot (q + ρ • 1)) * P (jroot (K + ρ • 1)) =
      P (jroot (P (jroot (q + ρ • 1)) (K + ρ • 1))) * jtransporter (q + ρ • 1) (K + ρ • 1) ∧
    tr (P (jroot (q + ρ • 1)) (K + ρ • 1)) = tr (q * K) + ρ * (tr q + tr K) + ρ ^ 2 * tr 1
```

## Remark 4.2 (the pair operator, not the pair)

The pair operator `g = P(q^{1/2}) P(K^{1/2})` and the polar data `(S, 𝒰)` determine each other, but `g` does not determine `(q, K)`: scaling `(μq, K/μ)` and exchange of commuting states keep it. `g` fixes `M = q^{1/2} K^{1/2}`. If the eigenvalues of `M = XΛX⁻¹` are distinct, the factorizations `M = AB` into positive definite matrices are exactly `A = XDXᵀ`, `B = X⁻ᵀD⁻¹ΛX⁻¹` with `D` positive diagonal.

```lean
-- PairOperator.lean
noncomputable def pairOp (q K : Matrix n n ℝ) : Module.End ℝ (Sym n) :=
  Jordan.P (symRoot q) * Jordan.P (symRoot K)

lemma pairOp_eq_Ad (q K : Matrix n n ℝ) : pairOp q K = Ad (root q * root K)

theorem pairOp_eq_iff [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) (hq' : q'.PosDef)
    (hK' : K'.PosDef) : pairOp q K = pairOp q' K' ↔ root q * root K = root q' * root K'

theorem pairOp_iff_polar (hq : q.PosDef) (hK : K.PosDef) (hq' : q'.PosDef) (hK' : K'.PosDef) :
    pairOp q K = pairOp q' K' ↔
      interaction q K = interaction q' K' ∧ transporter q K = transporter q' K'

theorem pair_scaling (hq : q.PosSemidef) (hK : K.PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    interaction (μ • q) (μ⁻¹ • K) = interaction q K ∧ pairOp (μ • q) (μ⁻¹ • K) = pairOp q K

theorem pair_exchange (hq : q.PosDef) (hK : K.PosDef) (h : Commute q K) :
    interaction q K = interaction K q ∧ polarQ q K = 1 ∧ polarQ K q = 1 ∧
      pairOp q K = pairOp K q

theorem pair_exchange_example :
    let q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 3, 2 / 3]
    let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2 / 3, 1 / 3]
    q.PosDef ∧ K.PosDef ∧ trace q = 1 ∧ trace K = 1 ∧ (q, K) ≠ (K, q) ∧
      pairOp q K = pairOp K q

theorem fiber_parametrization {X : Matrix n n ℝ} (hX : IsUnit X) {Λ : n → ℝ}
    (hΛ : ∀ i, 0 < Λ i) (hinj : Function.Injective Λ) :
    (∀ A B : Matrix n n ℝ, (A.PosDef ∧ B.PosDef ∧ X * diagonal Λ * X⁻¹ = A * B) ↔
      ∃ D : n → ℝ, (∀ i, 0 < D i) ∧ A = X * diagonal D * Xᵀ ∧
        B = X⁻¹ᵀ * diagonal (fun i => (D i)⁻¹ * Λ i) * X⁻¹) ∧
    Function.Injective fun D : n → ℝ => X * diagonal D * Xᵀ

theorem root_mul_root_diagonalizable (hq : q.PosDef) (hK : K.PosDef) :
    ∃ (X : Matrix n n ℝ) (Λ : n → ℝ), IsUnit X ∧ (∀ i, 0 < Λ i) ∧
      root q * root K = X * diagonal Λ * X⁻¹
```

## Lemma 4.2 (edge components generate the intrinsic rotation)

For `K = diag(κ)` in the open cone and `q = I + εh` with symmetric `h`, `Q(ε) = I + εΩ + O(ε²)` with `Ω` skew, `Ω_ij = -α_ij(K) h_ij`, `Ω_ii = 0`, and `tr S(ε) = tr K + ε ∑ κ_i h_ii + O(ε²)`. Diagonal perturbations move the trace and not `Q`, off-diagonal ones move `Q` and not the trace.

```lean
-- EdgeFilter.lean
theorem edge_filter (hκ : ∀ i, 0 < κ i) (hh : hᵀ = h) :
    let Ω : Matrix n n ℝ := Matrix.of fun i j => -contrast (κ i) (κ j) * h i j
    Ωᵀ = -Ω ∧ (∀ i, Ω i i = 0) ∧
    (∀ i j, HasDerivAt (fun ε : ℝ => polarQ (1 + ε • h) (diagonal κ) i j) (Ω i j) 0) ∧
    ∀ i j, (fun ε : ℝ => polarQ (1 + ε • h) (diagonal κ) i j -
      ((1 : Matrix n n ℝ) i j + ε * Ω i j)) =O[𝓝 0] fun ε => ε ^ 2

theorem trace_first_order (hh : hᵀ = h) (κ : n → ℝ) : ∀ᶠ ε : ℝ in 𝓝 0,
    trace (interaction (1 + ε • h) (diagonal κ)) = trace (diagonal κ) + ε * ∑ i, κ i * h i i

theorem registers_split (hκ : ∀ i, 0 < κ i) (hh : hᵀ = h) :
    ((∀ i j, i ≠ j → h i j = 0) →
      ∀ᶠ ε : ℝ in 𝓝 0, polarQ (1 + ε • h) (diagonal κ) = 1) ∧
    ((∀ i, h i i = 0) →
      ∀ᶠ ε : ℝ in 𝓝 0, trace (interaction (1 + ε • h) (diagonal κ)) = trace (diagonal κ))
```

## Corollary 4.3 (Gram invariance)

Under `M_w ↦ M_w R` and `M_r ↦ R' M_r` with orthogonal `R`, `R'` the Grams, `C`, `S`, `Q`, the Gibbs coordinates and the Hessian metric are unchanged. The sign flip `M_w ↦ -M_w` is a case; it negates the fiber orientation.

```lean
-- PairOperator.lean
theorem gram_invariance {R R' : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ)
    (hR' : R' ∈ orthogonalGroup n ℝ) (Mr Mw : Matrix n n ℝ) :
    writerGram (Mw * R) = writerGram Mw ∧ readerGram (R' * Mr) = readerGram Mr ∧
    coupling (R' * Mr) (Mw * R) = coupling Mr Mw ∧
    interaction (state (readerGram (R' * Mr))) (state (writerGram (Mw * R))) =
      interaction (state (readerGram Mr)) (state (writerGram Mw)) ∧
    polarQ (state (readerGram (R' * Mr))) (state (writerGram (Mw * R))) =
      polarQ (state (readerGram Mr)) (state (writerGram Mw))

theorem orientation_mul {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) (M : Matrix n n ℝ) :
    orientation (M * R) = orientation M * R

theorem sign_flip (Mr Mw : Matrix n n ℝ) :
    writerGram (-Mw) = writerGram Mw ∧ coupling Mr (-Mw) = coupling Mr Mw ∧
    interaction (state (readerGram Mr)) (state (writerGram (-Mw))) =
      interaction (state (readerGram Mr)) (state (writerGram Mw)) ∧
    polarQ (state (readerGram Mr)) (state (writerGram (-Mw))) =
      polarQ (state (readerGram Mr)) (state (writerGram Mw)) ∧
    orientation (-Mw) = -orientation Mw
```

```lean
-- Energy.lean
theorem energy_gram_invariance (ρ : ℝ) {R R' : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ)
    (hR' : R' ∈ orthogonalGroup n ℝ) (Mr M : Matrix n n ℝ) :
    gibbsCoord ρ (state (writerGram (M * R))) = gibbsCoord ρ (state (writerGram M)) ∧
    gibbsCoord ρ (state (readerGram (R' * Mr))) = gibbsCoord ρ (state (readerGram Mr)) ∧
    hessian (gibbsCoord ρ (state (writerGram (M * R)))) =
      hessian (gibbsCoord ρ (state (writerGram M))) ∧
    hessian (gibbsCoord ρ (state (readerGram (R' * Mr)))) =
      hessian (gibbsCoord ρ (state (readerGram Mr))) ∧
    displacement ρ (state (writerGram M)) (state (writerGram (M * R))) = 0 ∧
    spectralEnergy (gibbsCoord ρ (state (writerGram M)))
      (displacement ρ (state (writerGram M)) (state (writerGram (M * R)))) = 0 ∧
    frameEnergy (gibbsCoord ρ (state (writerGram M)))
      (displacement ρ (state (writerGram M)) (state (writerGram (M * R)))) = 0
```

## Proposition 4.4, the mean and the variance

Let `J` be simple of rank `r ≥ 2`. For `k` Haar-distributed on `Aut(J)°`, which acts irreducibly on `J₀`, `⟨q, kK⟩/(tr q tr K)` has the mean `1/r` and the variance `(1/dim J₀)(‖q₀‖²/(tr q)²)(‖K₀‖²/(tr K)²) = (1/dim J₀)(‖q‖²/(tr q)² - 1/r)(‖K‖²/(tr K)² - 1/r)`. (`haar_null_simple` is the statement of the paper, without the condition on `r`. `haar_null` is for any compact group that acts by automorphisms, `haar_null_aut` for `Aut(J)°`, written as a group of orthogonal matrices in an orthonormal basis of `J`, both with the irreducibility as a hypothesis; `irreducible_aut` shows that it holds for every simple `J`.)

```lean
-- SimpleNull.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J];
--   [BorelSpace ↥(AutComponent tr b)]; [MeasureTheory.IsProbabilityMeasure μ];
--   [μ.IsMulLeftInvariant]
theorem haar_null_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hb : IsOrthonormalBasis tr b) {q K : J} (hq : tr q ≠ 0) (hK : tr K ≠ 0) :
    ∫ k, tr (q * act k K) / (tr q * tr K) ∂μ = 1 / tr 1 ∧
    Var[fun k => tr (q * act k K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (centered tr q * centered tr q) / tr q ^ 2) *
        (tr (centered tr K * centered tr K) / tr K ^ 2) ∧
    Var[fun k => tr (q * act k K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (q * q) / tr q ^ 2 - 1 / tr 1) * (tr (K * K) / tr K ^ 2 - 1 / tr 1)
```

```lean
-- Irreducible.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem irreducible_of_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) {G : Type*}
    [Group G] {ρ : G →* Module.End ℝ J} (hin : ContainsInner tr ρ) (hW0 : W ≤ LinearMap.ker tr)
    (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) : W = ⊥ ∨ W = LinearMap.ker tr

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem irreducible_aut {κ : Type*} [Fintype κ] [DecidableEq κ] {b : Module.Basis κ ℝ J}
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z))) (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hb : IsOrthonormalBasis tr b) (hW0 : W ≤ LinearMap.ker tr)
    (hW : ∀ k : AutComponent tr b, ∀ w ∈ W, act k w ∈ W) : W = ⊥ ∨ W = LinearMap.ker tr
```

```lean
-- SimplePeirce.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem Jordan.finrank_ne_two_of_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) :
    Module.finrank ℝ J ≠ 2
```

```lean
-- HaarNull.lean
-- assumes [CompactSpace G]; [BorelSpace G]; [ContinuousMul G];
--   [MeasureTheory.IsProbabilityMeasure μ]; [μ.IsMulLeftInvariant]; [FiniteDimensional ℝ V]
theorem integral_coeff_form (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (ρ : G →* Module.End ℝ V)
    (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hcont : ∀ u v, Continuous fun g => B u (ρ g v))
    (hirr : ∀ W : Submodule ℝ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hdim : Module.finrank ℝ V ≠ 1) (u v : V) :
    ∫ g, B u (ρ g v) ∂μ = 0 ∧
      ∫ g, B u (ρ g v) ^ 2 ∂μ = B u u * B v v / Module.finrank ℝ V

noncomputable def centered (tr : J →ₗ[ℝ] ℝ) (x : J) : J := x - (tr x / tr 1) • 1

-- assumes [CompactSpace G]; [BorelSpace G]; [ContinuousMul G];
--   [MeasureTheory.IsProbabilityMeasure μ]; [μ.IsMulLeftInvariant]; [IsScalarTower ℝ J J];
--   [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J]
theorem haar_null (tr : J →ₗ[ℝ] ℝ) (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (ρ : G →* Module.End ℝ J)
    (haut : ∀ g, Jordan.IsAut (ρ g)) (htr : ∀ g x, tr (ρ g x) = tr x)
    (hcont : ∀ x y, Continuous fun g => tr (x * ρ g y))
    (hirr : ∀ W ≤ LinearMap.ker tr, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = LinearMap.ker tr)
    (hdim : Module.finrank ℝ (LinearMap.ker tr) ≠ 1) {q K : J} (hq : tr q ≠ 0) (hK : tr K ≠ 0) :
    ∫ g, tr (q * ρ g K) / (tr q * tr K) ∂μ = 1 / tr 1 ∧
    Var[fun g => tr (q * ρ g K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (centered tr q * centered tr q) / tr q ^ 2) *
        (tr (centered tr K * centered tr K) / tr K ^ 2) ∧
    Var[fun g => tr (q * ρ g K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (q * q) / tr q ^ 2 - 1 / tr 1) * (tr (K * K) / tr K ^ 2 - 1 / tr 1)
```

```lean
-- AutGroup.lean
def IsOrthonormalBasis (tr : J →ₗ[ℝ] ℝ) (b : Module.Basis κ ℝ J) : Prop :=
  ∀ i j, tr (b i * b j) = if i = j then 1 else 0

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
theorem exists_isOrthonormalBasis [FiniteDimensional ℝ J] (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ J)) ℝ J, IsOrthonormalBasis tr b

def autGroup (tr : J →ₗ[ℝ] ℝ) (b : Module.Basis κ ℝ J) : Subgroup (orthogonalGroup κ ℝ) where
  carrier := {R | (∀ x y, toLin b b R.1 (x * y) = toLin b b R.1 x * toLin b b R.1 y) ∧
    ∀ x, tr (toLin b b R.1 x) = tr x}
  one_mem' := by
    refine ⟨fun x y => ?_, fun x => ?_⟩ <;> simp [toLin_one]
  mul_mem' := by
    rintro R S ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [Submonoid.coe_mul, toLin_mul_apply b b b, h3, h1]
    · simp only [Submonoid.coe_mul, toLin_mul_apply b b b, h2, h4]
  inv_mem' := by
    rintro R ⟨h1, h2⟩
    have e1 : ∀ x, toLin b b R.1 (toLin b b (R⁻¹).1 x) = x := by
      intro x
      rw [← toLin_mul_apply b b b, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
        toLin_one, LinearMap.id_apply]
    have e2 : ∀ x, toLin b b (R⁻¹).1 (toLin b b R.1 x) = x := by
      intro x
      rw [← toLin_mul_apply b b b, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
        toLin_one, LinearMap.id_apply]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · conv_lhs => rw [← e1 x, ← e1 y, ← h1, e2]
    · rw [← h2, e1]

noncomputable def autRep (tr : J →ₗ[ℝ] ℝ) (b : Module.Basis κ ℝ J) :
    autGroup tr b →* Module.End ℝ J where
  toFun R := toLin b b R.1.1
  map_one' := by simp [toLin_one]; rfl
  map_mul' R S := LinearMap.ext fun x => by
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, toLin_mul_apply b b b, Module.End.mul_apply]

-- assumes [SMulCommClass ℝ J J]
theorem exists_autGroup (hb : IsOrthonormalBasis tr b) {T : Module.End ℝ J} (hT : IsAut T)
    (htr : ∀ x, tr (T x) = tr x) : ∃ R : autGroup tr b, autRep tr b R = T

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
theorem tr_aut_of_simple [FiniteDimensional ℝ J]
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    {T : Module.End ℝ J} (hT : IsAut T) (x : J) : tr (T x) = tr x

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
theorem isClosed_autGroup (hb : IsOrthonormalBasis tr b) (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) :
    IsClosed (autGroup tr b : Set (orthogonalGroup κ ℝ))

abbrev AutComponent (tr : J →ₗ[ℝ] ℝ) (b : Module.Basis κ ℝ J) : Subgroup (autGroup tr b) :=
  Subgroup.connectedComponentOfOne (autGroup tr b)

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
theorem compactSpace_autComponent (hb : IsOrthonormalBasis tr b)
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) : CompactSpace (AutComponent tr b)

noncomputable abbrev act (k : AutComponent tr b) (x : J) : J := autRep tr b k.1 x

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [FiniteDimensional ℝ J];
--   [BorelSpace ↥(AutComponent tr b)]; [MeasureTheory.IsProbabilityMeasure μ];
--   [μ.IsMulLeftInvariant]
theorem haar_null_aut (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hb : IsOrthonormalBasis tr b)
    (hirr : ∀ W ≤ LinearMap.ker tr, (∀ k : AutComponent tr b, ∀ w ∈ W, act k w ∈ W) →
      W = ⊥ ∨ W = LinearMap.ker tr)
    (hdim : Module.finrank ℝ (LinearMap.ker tr) ≠ 1) {q K : J} (hq : tr q ≠ 0) (hK : tr K ≠ 0) :
    ∫ k, tr (q * act k K) / (tr q * tr K) ∂μ = 1 / tr 1 ∧
    Var[fun k => tr (q * act k K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (centered tr q * centered tr q) / tr q ^ 2) *
        (tr (centered tr K * centered tr K) / tr K ^ 2) ∧
    Var[fun k => tr (q * act k K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (q * q) / tr q ^ 2 - 1 / tr 1) * (tr (K * K) / tr K ^ 2 - 1 / tr 1)
```

## Proposition 4.4 on `Sym(d)`, `d ≥ 2`

The chance level is `1/d`, and `1/dim J₀ = 2/((d-1)(d+2))`. `Aut(Sym(d))°` is the image of `SO(d)`, and it acts irreducibly on `J₀`. (`sym_null_aut` is for Haar measure on `Aut(Sym(d))°`, `sym_null_haar` for Haar measure on `SO(d)`.)

```lean
-- SymNull.lean
theorem sym_irreducible {W : Submodule ℝ (Sym n)} (hW : W ≤ LinearMap.ker Sym.tr)
    (hinv : ∀ R ∈ specialOrthogonalGroup n ℝ, ∀ x ∈ W, Ad R x ∈ W) :
    W = ⊥ ∨ W = LinearMap.ker Sym.tr

-- assumes [CompactSpace G]; [BorelSpace G]; [ContinuousMul G];
--   [MeasureTheory.IsProbabilityMeasure μ]; [μ.IsMulLeftInvariant]
theorem sym_null [Nontrivial n] (φ : G →* orthogonalGroup n ℝ) (hφ : Continuous φ)
    (hrange : ∀ R ∈ specialOrthogonalGroup n ℝ, ∃ g, (φ g : Matrix n n ℝ) = R)
    {q K : Matrix n n ℝ} (hq : qᵀ = q) (hK : Kᵀ = K) (hq0 : trace q ≠ 0) (hK0 : trace K ≠ 0) :
    let X : G → ℝ := fun g =>
      trace (q * ((φ g : Matrix n n ℝ) * K * (φ g : Matrix n n ℝ)ᵀ)) / (trace q * trace K)
    let d : ℝ := Fintype.card n
    ∫ g, X g ∂μ = 1 / d ∧
    Var[X; μ] = 2 / ((d - 1) * (d + 2)) * (trace (q * q) / trace q ^ 2 - 1 / d) *
      (trace (K * K) / trace K ^ 2 - 1 / d)

-- assumes [BorelSpace ↥(Matrix.specialOrthogonalGroup n ℝ)]
noncomputable def haarSO : Measure (specialOrthogonalGroup n ℝ) := Measure.haarMeasure ⊤

-- assumes [BorelSpace ↥(Matrix.specialOrthogonalGroup n ℝ)]
theorem sym_null_haar [Nontrivial n] {q K : Matrix n n ℝ} (hq : qᵀ = q) (hK : Kᵀ = K)
    (hq0 : trace q ≠ 0) (hK0 : trace K ≠ 0) :
    let X : specialOrthogonalGroup n ℝ → ℝ := fun R =>
      trace (q * ((R : Matrix n n ℝ) * K * (R : Matrix n n ℝ)ᵀ)) / (trace q * trace K)
    let d : ℝ := Fintype.card n
    ∫ R, X R ∂haarSO = 1 / d ∧
    Var[X; haarSO] = 2 / ((d - 1) * (d + 2)) * (trace (q * q) / trace q ^ 2 - 1 / d) *
      (trace (K * K) / trace K ^ 2 - 1 / d)

-- assumes [BorelSpace ↥(Matrix.specialOrthogonalGroup n ℝ)]
theorem coupling_chance_level [Nontrivial n] {Mr Mw : Matrix n n ℝ} (hr : Mr ≠ 0) (hw : Mw ≠ 0) :
    ∫ R : specialOrthogonalGroup n ℝ, coupling Mr ((R : Matrix n n ℝ) * Mw) ^ 2 ∂haarSO =
      1 / (Fintype.card n : ℝ)

theorem traceless_eq_bot (h : Fintype.card n = 1) : LinearMap.ker (Sym.tr (n := n)) = ⊥
```

```lean
-- Component.lean
theorem mem_component_of_det [Nontrivial n] {R : orthogonalGroup n ℝ}
    (hR : (R : Matrix n n ℝ).det = 1) :
    R ∈ Subgroup.connectedComponentOfOne (orthogonalGroup n ℝ)

theorem mem_autComponent_iff [Nontrivial n] (hb : IsOrthonormalBasis Sym.tr b)
    (k : autGroup Sym.tr b) : k ∈ AutComponent Sym.tr b ↔
      ∃ R ∈ specialOrthogonalGroup n ℝ, autRep Sym.tr b k = Ad R

theorem sym_irreducible_aut [Nontrivial n] (hb : IsOrthonormalBasis Sym.tr b)
    {W : Submodule ℝ (Sym n)} (hW : W ≤ LinearMap.ker Sym.tr)
    (hinv : ∀ k : AutComponent Sym.tr b, ∀ w ∈ W, act k w ∈ W) :
    W = ⊥ ∨ W = LinearMap.ker Sym.tr

theorem sym_null_aut [Nontrivial n] (hb : IsOrthonormalBasis Sym.tr b)
    [MeasurableSpace (AutComponent Sym.tr b)] [BorelSpace (AutComponent Sym.tr b)]
    {μ : Measure (AutComponent Sym.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {q K : Sym n} (hq : Sym.tr q ≠ 0) (hK : Sym.tr K ≠ 0) :
    let X : AutComponent Sym.tr b → ℝ := fun k =>
      Sym.tr (q * act k K) / (Sym.tr q * Sym.tr K)
    let d : ℝ := Fintype.card n
    ∫ k, X k ∂μ = 1 / d ∧
    Var[X; μ] = 2 / ((d - 1) * (d + 2)) * (Sym.tr (q * q) / Sym.tr q ^ 2 - 1 / d) *
      (Sym.tr (K * K) / Sym.tr K ^ 2 - 1 / d)
```

## Proposition 4.4, the Beta law

If `r ≥ 2`, `c`, `c'` are primitive idempotents and `k` is Haar, then `⟨c, kc'⟩` has the law `Beta(a/2, a(r-1)/2)`, where `a` is the Peirce constant. On `Sym(d)` this is `Beta(1/2, (d-1)/2)`. (`beta_law_simple` is the statement of the paper; its hypothesis `c ≠ e` means `r ≥ 2`. `beta_law_jordan` is for a compact group that contains the one-parameter groups of the inner derivations, `beta_law_aut` for `Aut(J)°` with a given Jordan frame, `beta_law_haar` for `SO(d)`, `beta_law_sym_aut` for `Aut(Sym(d))°`.)

```lean
-- SimpleNull.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J];
--   [BorelSpace ↥(AutComponent tr b)]; [MeasureTheory.IsProbabilityMeasure μ];
--   [μ.IsMulLeftInvariant]
theorem beta_law_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hone : ∀ c : J, IsPrimIdem c → tr c = 1)
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hb : IsOrthonormalBasis tr b) {c c' : J} (hc : IsPrimIdem c) (hc' : IsPrimIdem c')
    (hr : c ≠ 1) {a : ℕ} (ha : ∀ c d : J, IsPrimIdem c → IsPrimIdem d → c * d = 0 →
      Module.finrank ℝ (peirceSpace c d) = a) :
    μ.map (fun k => tr (c * act k c')) =
      betaMeasure ((a : ℝ) / 2) (a * (tr 1 - 1) / 2)
```

```lean
-- PeirceFrame.lean
structure Jordan.JordanFrame {ι : Type*} [Fintype ι] (tr : J →ₗ[ℝ] ℝ) (c : ι → J) : Prop where
  idem : ∀ i, c i * c i = c i
  orth : ∀ i j, i ≠ j → c i * c j = 0
  sum : ∑ i, c i = 1
  prim : ∀ i x, c i * x = x → ∃ t : ℝ, x = t • c i
  trace : ∀ i, tr (c i) = 1

lemma Jordan.JordanFrame.tr_one {ι : Type*} [Fintype ι] {tr : J →ₗ[ℝ] ℝ} {c : ι → J}
    (hF : JordanFrame tr c) : tr 1 = Fintype.card ι

-- assumes [SMulCommClass ℝ J J]
def Jordan.peirceSpace (c d : J) : Submodule ℝ J where
  carrier := {x | c * x = (1 / 2 : ℝ) • x ∧ d * x = (1 / 2 : ℝ) • x}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [mul_add, h1, h3, smul_add], by rw [mul_add, h2, h4, smul_add]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro t x ⟨h1, h2⟩
    exact ⟨by rw [mul_smul_comm, h1, smul_comm], by rw [mul_smul_comm, h2, smul_comm]⟩
```

```lean
-- BetaGeneral.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]
def ContainsInner (tr : J →ₗ[ℝ] ℝ) (ρ : G →* Module.End ℝ J) : Prop :=
  ∀ x y, ∃ γ : ℝ → G, ∀ z w s,
    HasDerivAt (fun s => tr (z * ρ (γ s) w)) (tr (z * δ x y (ρ (γ s) w))) s

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J];
--   [CompactSpace G]; [BorelSpace G]; [ContinuousMul G]; [MeasureTheory.IsProbabilityMeasure μ];
--   [μ.IsMulLeftInvariant]
theorem moment_recursion (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hF : JordanFrame tr c) {a : ℕ} {i : ι}
    (ha : ∀ j, j ≠ i → Module.finrank ℝ (peirceSpace (c i) (c j)) = a) (hc' : c' * c' = c')
    (htc' : tr c' = 1) (haut : ∀ g, IsAut (ρ g)) (hρ : ∀ g x, tr (ρ g x) = tr x)
    (hcont : ∀ x y, Continuous fun g => tr (x * ρ g y)) (hin : ContainsInner tr ρ) (m : ℕ) :
    (2 * (m : ℝ) + a * Fintype.card ι) * ∫ g, tr (c i * ρ g c') ^ (m + 1) ∂μ =
      (2 * m + a) * ∫ g, tr (c i * ρ g c') ^ m ∂μ

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J];
--   [CompactSpace G]; [BorelSpace G]; [ContinuousMul G]; [MeasureTheory.IsProbabilityMeasure μ];
--   [μ.IsMulLeftInvariant]
theorem beta_law_jordan (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hF : JordanFrame tr c) {a : ℕ} (ha0 : 0 < a)
    (hr : 2 ≤ Fintype.card ι) {i : ι}
    (ha : ∀ j, j ≠ i → Module.finrank ℝ (peirceSpace (c i) (c j)) = a) (hc' : c' * c' = c')
    (htc' : tr c' = 1) (haut : ∀ g, IsAut (ρ g)) (hρ : ∀ g x, tr (ρ g x) = tr x)
    (hcont : ∀ x y, Continuous fun g => tr (x * ρ g y)) (hin : ContainsInner tr ρ) :
    μ.map (fun g => tr (c i * ρ g c')) =
      betaMeasure ((a : ℝ) / 2) (a * ((Fintype.card ι : ℝ) - 1) / 2)
```

```lean
-- AutGroup.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem containsInner_autComponent (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hb : IsOrthonormalBasis tr b) :
    ContainsInner tr ((autRep tr b).comp (AutComponent tr b).subtype)

-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J];
--   [BorelSpace ↥(AutComponent tr b)]; [MeasureTheory.IsProbabilityMeasure μ];
--   [μ.IsMulLeftInvariant]
theorem beta_law_aut (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hb : IsOrthonormalBasis tr b) {ι : Type*} [Fintype ι]
    {c : ι → J} (hF : JordanFrame tr c) {a : ℕ} (ha0 : 0 < a) (hr : 2 ≤ Fintype.card ι) {i : ι}
    (ha : ∀ j, j ≠ i → Module.finrank ℝ (peirceSpace (c i) (c j)) = a) {c' : J}
    (hc' : c' * c' = c') (htc' : tr c' = 1) :
    μ.map (fun k => tr (c i * act k c')) =
      betaMeasure ((a : ℝ) / 2) (a * ((Fintype.card ι : ℝ) - 1) / 2)
```

```lean
-- Plane.lean
def IsProj (E : Matrix n n ℝ) : Prop := Eᵀ = E ∧ E * E = E

def IsPrimitive (c : Matrix n n ℝ) : Prop :=
  IsProj c ∧ c ≠ 0 ∧ ∀ a b, IsProj a → IsProj b → a * b = 0 → a + b = c → a = 0 ∨ b = 0

theorem isPrimitive_iff (hE : IsProj E) : IsPrimitive E ↔ trace E = 1
```

```lean
-- BetaLaw.lean
theorem ext_of_moments {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ m : ℕ, ∫ x, x ^ m ∂μ = ∫ x, x ^ m ∂ν) : μ = ν

-- assumes [CompactSpace G]; [BorelSpace G]; [ContinuousMul G];
--   [MeasureTheory.IsProbabilityMeasure μ]; [μ.IsMulLeftInvariant]
theorem beta_law [Nontrivial n] (hφ : Continuous φ)
    (hrange : ∀ R ∈ specialOrthogonalGroup n ℝ, ∃ g, (φ g : Matrix n n ℝ) = R)
    {c c' : Matrix n n ℝ} (hc : IsPrimitive c) (hc' : IsPrimitive c') :
    μ.map (fun g => trace (c * ((φ g : Matrix n n ℝ) * c' * (φ g : Matrix n n ℝ)ᵀ))) =
      betaMeasure (1 / 2) (((Fintype.card n : ℝ) - 1) / 2)

theorem beta_law_haar [MeasurableSpace (specialOrthogonalGroup n ℝ)]
    [BorelSpace (specialOrthogonalGroup n ℝ)] [Nontrivial n] {c c' : Matrix n n ℝ}
    (hc : IsPrimitive c) (hc' : IsPrimitive c') :
    haarSO.map (fun R : specialOrthogonalGroup n ℝ =>
        trace (c * ((R : Matrix n n ℝ) * c' * (R : Matrix n n ℝ)ᵀ))) =
      betaMeasure (1 / 2) (((Fintype.card n : ℝ) - 1) / 2)
```

```lean
-- SymAut.lean
def unitSym (i : n) : Sym n := diagSym (Pi.single i 1)

theorem jordanFrame_unitSym : JordanFrame Sym.tr (unitSym (n := n))

theorem finrank_peirceSpace_unitSym {i j : n} (hij : i ≠ j) :
    Module.finrank ℝ (peirceSpace (unitSym i) (unitSym j)) = 1

theorem beta_law_sym_aut [Nontrivial n] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b : Module.Basis κ ℝ (Sym n)} (hb : IsOrthonormalBasis Sym.tr b)
    [MeasurableSpace (AutComponent Sym.tr b)] [BorelSpace (AutComponent Sym.tr b)]
    {μ : Measure (AutComponent Sym.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i : n)
    {c' : Sym n} (hc' : c' * c' = c') (htc' : Sym.tr c' = 1) :
    μ.map (fun k => Sym.tr (unitSym i * act k c')) =
      betaMeasure (1 / 2) (((Fintype.card n : ℝ) - 1) / 2)
```

## Remark 4.4 (what is universal and what is not)

The variance is not universal: for the unit-trace pairs `q = K = s E_ii + (1-s) I/d` it is `s⁴(1 - 1/d)²` times `2/((d-1)(d+2))`.

```lean
-- SymNull.lean
noncomputable def mixState (i : n) (s : ℝ) : Matrix n n ℝ :=
  s • single i i 1 + ((1 - s) / Fintype.card n) • 1

lemma mixState_spec [Nonempty n] (i : n) (s : ℝ) : (mixState i s)ᵀ = mixState i s ∧
    trace (mixState i s) = 1 ∧ trace (mixState i s * mixState i s) - 1 / Fintype.card n =
      s ^ 2 * (1 - 1 / Fintype.card n)

-- assumes [BorelSpace ↥(Matrix.specialOrthogonalGroup n ℝ)]
theorem variance_not_universal [Nontrivial n] (i : n) (s : ℝ) :
    let X : specialOrthogonalGroup n ℝ → ℝ := fun R => trace (mixState i s *
      ((R : Matrix n n ℝ) * mixState i s * (R : Matrix n n ℝ)ᵀ)) /
        (trace (mixState i s) * trace (mixState i s))
    let d : ℝ := Fintype.card n
    Var[X; haarSO] = 2 / ((d - 1) * (d + 2)) * (s ^ 4 * (1 - 1 / d) ^ 2) ∧
    0 < 2 / ((d - 1) * (d + 2)) * (1 - 1 / d) ^ 2
```

## Table 3 (the Beta law on the simple carriers of Hermitian matrices)

`Sym(d, ℝ)`: `a = 1`, `Beta(1/2, (d-1)/2)`, see above. `Herm(d, ℂ)`: `a = 2`, `Beta(1, d-1)`. `Herm(d, ℍ)`: `a = 4`, `Beta(2, 2d-2)`. (Both are cases of `Herm(d, A)` for a real algebra `A` with a positive involution whose selfadjoint elements are real, with `a = dim A`.) `H₃(𝕆)`: `a = 8`, `Beta(4, 8)`, see the next entry. The other simple algebras of rank at least two are the spin factors `ℝ ⊕ ℝ^k`, `k ≥ 2`, with `r = 2` and `a = k - 1`. (They are not constructed in this library.)

```lean
-- HermCarriers.lean
class HermCoeff (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] where
  /-- The real part. -/
  re : A →ₗ[ℝ] ℝ
  star_smul' : ∀ (t : ℝ) (a : A), star (t • a) = t • star a
  re_one : re 1 = 1
  re_mul_comm : ∀ a b : A, re (a * b) = re (b * a)
  re_star_mul_self_pos : ∀ a : A, a ≠ 0 → 0 < re (star a * a)
  selfadjoint : ∀ a : A, star a = a → a = re a • (1 : A)

def Herm (n A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] [HermCoeff A] :
    Submodule ℝ (Matrix n n A) where
  carrier := {X | Xᴴ = X}
  add_mem' := by intro X Y (hX : Xᴴ = X) (hY : Yᴴ = Y); simp [hX, hY]
  zero_mem' := by simp
  smul_mem' := by
    intro t X (hX : Xᴴ = X)
    change (t • X)ᴴ = t • X
    conv_rhs => rw [← hX]
    ext i j
    simp [HermCoeff.star_smul']

def Herm.tr : Herm n A →ₗ[ℝ] ℝ := (reTrace n A).comp (Herm n A).subtype

lemma Herm.tr_assoc (x y z : Herm n A) : tr (x * y * z) = tr (x * (y * z))

lemma Herm.tr_mul_self_pos (x : Herm n A) (hx : x ≠ 0) : 0 < tr (x * x)

def Herm.unit (i : n) : Herm n A := ⟨single i i 1, by
  change (single i i 1)ᴴ = single i i 1
  rw [conjTranspose_single, star_one]⟩

theorem Herm.jordanFrame_unit : JordanFrame tr (unit (n := n) (A := A))

theorem Herm.finrank_peirceSpace_unit {i j : n} (hij : i ≠ j) :
    Module.finrank ℝ (peirceSpace (unit i : Herm n A) (unit j)) = Module.finrank ℝ A

theorem Herm.simple (I : Submodule ℝ (Herm n A)) (hI : ∀ x, ∀ y ∈ I, x * y ∈ I) :
    I = ⊥ ∨ I = ⊤

theorem Herm.isPrimIdem_iff [FiniteDimensional ℝ A] {c : Herm n A} :
    IsPrimIdem c ↔ c * c = c ∧ Herm.tr c = 1

theorem beta_law_herm [FiniteDimensional ℝ A] [Nontrivial n] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {b : Module.Basis κ ℝ (Herm n A)} (hb : IsOrthonormalBasis Herm.tr b)
    [MeasurableSpace (AutComponent Herm.tr b)] [BorelSpace (AutComponent Herm.tr b)]
    {μ : Measure (AutComponent Herm.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i : n)
    {c' : Herm n A} (hc' : c' * c' = c') (htc' : Herm.tr c' = 1) :
    μ.map (fun k => Herm.tr (Herm.unit i * act k c')) =
      betaMeasure ((Module.finrank ℝ A : ℝ) / 2)
        (Module.finrank ℝ A * ((Fintype.card n : ℝ) - 1) / 2)

theorem beta_law_complex [Nontrivial n] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b : Module.Basis κ ℝ (Herm n ℂ)} (hb : IsOrthonormalBasis Herm.tr b)
    [MeasurableSpace (AutComponent Herm.tr b)] [BorelSpace (AutComponent Herm.tr b)]
    {μ : Measure (AutComponent Herm.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i : n)
    {c' : Herm n ℂ} (hc' : c' * c' = c') (htc' : Herm.tr c' = 1) :
    μ.map (fun k => Herm.tr (Herm.unit i * act k c')) =
      betaMeasure 1 ((Fintype.card n : ℝ) - 1)

theorem beta_law_quaternion [Nontrivial n] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b : Module.Basis κ ℝ (Herm n ℍ[ℝ])} (hb : IsOrthonormalBasis Herm.tr b)
    [MeasurableSpace (AutComponent Herm.tr b)] [BorelSpace (AutComponent Herm.tr b)]
    {μ : Measure (AutComponent Herm.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i : n)
    {c' : Herm n ℍ[ℝ]} (hc' : c' * c' = c') (htc' : Herm.tr c' = 1) :
    μ.map (fun k => Herm.tr (Herm.unit i * act k c')) =
      betaMeasure 2 (2 * (Fintype.card n : ℝ) - 2)
```

## Table 3, the row `H₃(𝕆)`, and the orbit of a primitive idempotent

`H₃(𝕆)`: `a = 8`, `Beta(4, 8)`. `Albert` is the algebra of the Hermitian `3 × 3` matrices over the octonions with the product `½(xy + yx)`, from the library `WeightFourDatum`; an element `x` is given by its diagonal `x.d` and by three entries `x.o`. For any two primitive idempotents `c`, `c'` and `k` with the law of Haar measure on `Aut(J)°`, `⟨c, k c'⟩ ∼ Beta(4, 8)`. The primitive idempotents are the idempotents of trace one. The proof of Proposition 4.4 in the paper uses the orbit of a primitive idempotent under `Aut(J)°`. The group is compact, and for every simple `J` the orbit consists of all primitive idempotents (`component_transitive`).

```lean
-- AlbertRow.lean
abbrev Albert : Type := WeightFourDatum.Albert

theorem Albert.matrix_model : Function.Injective WeightFourDatum.Albert.toMatrix ∧
    Set.range WeightFourDatum.Albert.toMatrix = {X | X.conjTranspose = X} ∧
    ∀ x y : Albert, (x * y).toMatrix =
      (2⁻¹ : ℝ) • (x.toMatrix * y.toMatrix + y.toMatrix * x.toMatrix)

noncomputable def Albert.tr : Albert →ₗ[ℝ] ℝ := WeightFourDatum.Albert.tr

lemma Albert.tr_apply (x : Albert) : tr x = ∑ i, x.d i

lemma Albert.tr_one : tr (1 : Albert) = 3

theorem Albert.tr_assoc (x y z : Albert) : tr (x * y * z) = tr (x * (y * z))

theorem Albert.tr_mul_self_pos (x : Albert) (hx : x ≠ 0) : 0 < tr (x * x)

theorem Albert.simple (I : Submodule ℝ Albert) (hI : ∀ x, ∀ y ∈ I, x * y ∈ I) :
    I = ⊥ ∨ I = ⊤

theorem Albert.isPrimIdem_iff {c : Albert} : IsPrimIdem c ↔ c * c = c ∧ tr c = 1

theorem Albert.finrank_peirceSpace (c d : Albert) (hc : IsPrimIdem c) (hd : IsPrimIdem d)
    (hcd : c * d = 0) : Module.finrank ℝ (peirceSpace c d) = 8

theorem beta_law_albert (hb : IsOrthonormalBasis Albert.tr b)
    [MeasurableSpace (AutComponent Albert.tr b)] [BorelSpace (AutComponent Albert.tr b)]
    {μ : Measure (AutComponent Albert.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {c c' : Albert} (hc : IsPrimIdem c) (hc' : IsPrimIdem c') :
    μ.map (fun k => Albert.tr (c * act k c')) = betaMeasure 4 8

theorem Albert.component_transitive (hb : IsOrthonormalBasis tr b) :
    CompactSpace (AutComponent tr b) ∧
    ∀ c c' : Albert, IsPrimIdem c → IsPrimIdem c' → ∃ k : AutComponent tr b, act k c = c'
```

```lean
-- PrimitiveOrbit.lean
-- assumes [IsScalarTower ℝ J J]; [SMulCommClass ℝ J J]; [IsCommJordan J]; [FiniteDimensional ℝ J]
theorem component_transitive (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hone : ∀ c : J, IsPrimIdem c → tr c = 1)
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hb : IsOrthonormalBasis tr b) {c c' : J} (hc : IsPrimIdem c) (hc' : IsPrimIdem c') :
    ∃ k : AutComponent tr b, act k c = c'
```

## Proposition 4.5 (Deletion is a Peirce compression)

`M_w ↦ E' M_w` with `E' = I - Π` sends `H` to `E' H E' = P(E')H`, the compression onto `V₁(E') = V₀(E)`. For the support idempotent `e_w` of `H`, `P(e - e_w)H = 0`.

```lean
-- Grams.lean
theorem writerGram_deletion [DecidableEq n] {Pr : Matrix n n ℝ} (hP : Prᵀ = Pr)
    (M : Matrix n m ℝ) :
    writerGram ((1 - Pr) * M) = (1 - Pr) * writerGram M * (1 - Pr)

theorem compression_peirce [DecidableEq n] {E x : Matrix n n ℝ} (hE : E * E = E) :
    ((1 / 2 : ℝ) • ((1 - E) * x + x * (1 - E)) = x ↔ (1 / 2 : ℝ) • (E * x + x * E) = 0) ∧
    ((1 / 2 : ℝ) • (E * x + x * E) = 0 ↔ (1 - E) * x * (1 - E) = x) ∧
    (1 - E) * ((1 - E) * x * (1 - E)) * (1 - E) = (1 - E) * x * (1 - E)

noncomputable def support [DecidableEq n] (H : Matrix n n ℝ) : Matrix n n ℝ :=
  1 - specProj H 0

lemma support_mulVec_eq_iff [DecidableEq n] {H : Matrix n n ℝ} (hH : Hᵀ = H) (v : n → ℝ) :
    support H *ᵥ v = v ↔ v ∈ LinearMap.range H.mulVecLin

theorem deletion_support [DecidableEq n] {H : Matrix n n ℝ} (hH : Hᵀ = H) :
    (1 - support H) * H * (1 - support H) = 0
```

## Definition 5.1 and equation (3)

`ξ = log(x + ρe)`, centered to trace zero, `h = ξ' - ξ`, and `g_ξ(h, h) = [∑ w_i h_i² - (∑ w_i h_i)²] + ∑_{i<j} L(w_i, w_j) ‖h_ij‖²`, with the softmax weights `w_i` and the logarithmic mean `L`. The two terms are the spectral energy and the frame energy. (They are defined with the spectral idempotents of `ξ`; `hessian_frame` and `energies_simple` give the formula in an eigenbasis.)

```lean
-- Energy.lean
noncomputable def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

lemma logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b

noncomputable def weight (ξ : Matrix n n ℝ) (a : ℝ) : ℝ := Real.exp a / trace (cfc Real.exp ξ)

noncomputable def spectralEnergy (ξ h : Matrix n n ℝ) : ℝ :=
  ∑ a ∈ spec ξ, weight ξ a * trace (specProj ξ a * h * specProj ξ a * h) -
    (∑ a ∈ spec ξ, weight ξ a * trace (specProj ξ a * h)) ^ 2

noncomputable def frameEnergy (ξ h : Matrix n n ℝ) : ℝ :=
  ∑ a ∈ spec ξ, ∑ b ∈ (spec ξ).erase a,
    logMean (weight ξ a) (weight ξ b) * trace (specProj ξ a * h * specProj ξ b * h)

noncomputable def hessian (ξ h : Matrix n n ℝ) : ℝ := spectralEnergy ξ h + frameEnergy ξ h

noncomputable def peirceEdge (U h : Matrix n n ℝ) (i j : n) : Matrix n n ℝ :=
  U * ((Uᵀ * h * U) i j • (single i j 1 + single j i 1)) * Uᵀ

lemma trace_peirceEdge (hU : Uᵀ * U = 1) {i j : n} (hij : i ≠ j) :
    trace (peirceEdge U h i j * peirceEdge U h i j) = 2 * (Uᵀ * h * U) i j ^ 2

theorem hessian_frame [LinearOrder n] (hU : Uᵀ * U = 1) (l : n → ℝ) (hh : hᵀ = h) :
    let w : n → ℝ := fun i => Real.exp (l i) / ∑ k, Real.exp (l k)
    let H := Uᵀ * h * U
    hessian (U * diagonal l * Uᵀ) h = (∑ i, w i * H i i ^ 2 - (∑ i, w i * H i i) ^ 2) +
      ∑ i, ∑ j ∈ univ.filter (i < ·), logMean (w i) (w j) *
        trace (peirceEdge U h i j * peirceEdge U h i j)

theorem energies_simple [LinearOrder n] (hU : Uᵀ * U = 1) {l : n → ℝ} (hl : Function.Injective l)
    (hh : hᵀ = h) :
    let w : n → ℝ := fun i => Real.exp (l i) / ∑ k, Real.exp (l k)
    let H := Uᵀ * h * U
    spectralEnergy (U * diagonal l * Uᵀ) h = ∑ i, w i * H i i ^ 2 - (∑ i, w i * H i i) ^ 2 ∧
    frameEnergy (U * diagonal l * Uᵀ) h = ∑ i, ∑ j ∈ univ.filter (i < ·),
      logMean (w i) (w j) * trace (peirceEdge U h i j * peirceEdge U h i j)

noncomputable def gibbsCoord (ρ : ℝ) (x : Matrix n n ℝ) : Matrix n n ℝ :=
  cfc Real.log (x + ρ • (1 : Matrix n n ℝ)) -
    (trace (cfc Real.log (x + ρ • (1 : Matrix n n ℝ))) / Fintype.card n) • 1

noncomputable def displacement (ρ : ℝ) (x x' : Matrix n n ℝ) : Matrix n n ℝ :=
  gibbsCoord ρ x' - gibbsCoord ρ x

noncomputable def baselineEnergy (ρ : ℝ) (x x' : Matrix n n ℝ) : ℝ :=
  hessian (gibbsCoord ρ x) (displacement ρ x x')

lemma trace_gibbsCoord [Nonempty n] (ρ : ℝ) (x : Matrix n n ℝ) : trace (gibbsCoord ρ x) = 0

theorem weight_gibbsCoord (hU : Uᵀ * U = 1) {d : n → ℝ} {ρ : ℝ} (hd : ∀ i, 0 < d i + ρ) (i : n) :
    weight (gibbsCoord ρ (U * diagonal d * Uᵀ))
      (Real.log (d i + ρ) - (∑ k, Real.log (d k + ρ)) / Fintype.card n) =
        (d i + ρ) / ∑ k, (d k + ρ)
```

## Proposition 5.1(i), vertical

For skew `A`, `dπ_M(MA) = M(A + Aᵀ)Mᵀ = 0`. The sign flip has `x' = x`, `h = 0`, and both energies are zero.

```lean
-- Energy.lean
theorem hasDerivAt_writerGram [Finite n] (M B : Matrix n m ℝ) :
    HasDerivAt (fun t : ℝ => writerGram (M + t • B)) (B * Mᵀ + M * Bᵀ) 0

theorem vertical [Finite n] (M : Matrix n m ℝ) {A : Matrix m m ℝ} (hA : Aᵀ = -A) :
    M * A * Mᵀ + M * (M * A)ᵀ = M * (A + Aᵀ) * Mᵀ ∧
    HasDerivAt (fun t : ℝ => writerGram (M + t • (M * A))) 0 0

theorem energy_self (ρ : ℝ) (x : Matrix n n ℝ) : displacement ρ x x = 0 ∧
    spectralEnergy (gibbsCoord ρ x) (displacement ρ x x) = 0 ∧
    frameEnergy (gibbsCoord ρ x) (displacement ρ x x) = 0

theorem energy_sign_flip (ρ : ℝ) (M : Matrix n n ℝ) : writerGram (-M) = writerGram M ∧
    displacement ρ (writerGram M) (writerGram (-M)) = 0 ∧
    spectralEnergy (gibbsCoord ρ (writerGram M))
      (displacement ρ (writerGram M) (writerGram (-M))) = 0 ∧
    frameEnergy (gibbsCoord ρ (writerGram M))
      (displacement ρ (writerGram M) (writerGram (-M))) = 0
```

## Proposition 5.1(ii), horizontal, spectral

If the singular values are replaced and the singular vectors kept, the frame energy is zero and the spectral energy is the softmax covariance of the change of the log-spectrum.

```lean
-- Energy.lean
theorem horizontal_spectral [Nonempty n] {U V : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ σ' : n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let x := writerGram (U * diagonal σ * Vᵀ)
    let x' := writerGram (U * diagonal σ' * Vᵀ)
    let w : n → ℝ := fun i => (σ i ^ 2 + ρ) / ∑ k, (σ k ^ 2 + ρ)
    let δ : n → ℝ := fun i => Real.log (σ' i ^ 2 + ρ) - Real.log (σ i ^ 2 + ρ)
    frameEnergy (gibbsCoord ρ x) (displacement ρ x x') = 0 ∧
    spectralEnergy (gibbsCoord ρ x) (displacement ρ x x') =
      ∑ i, w i * δ i ^ 2 - (∑ i, w i * δ i) ^ 2
```

## Proposition 5.1(iii), horizontal, frame

The frame energy is positive exactly when `h` has a nonzero off-diagonal coarse Peirce component, equivalently when the ridged states before and after do not commute. This applies to `H ↦ P(E')H`.

```lean
-- Energy.lean
theorem frameEnergy_pos_iff (hξ : ξᵀ = ξ) (hh : hᵀ = h) : 0 ≤ frameEnergy ξ h ∧
    (0 < frameEnergy ξ h ↔ ∃ a ∈ spec ξ, ∃ b ∈ spec ξ, a ≠ b ∧
      specProj ξ a * h * specProj ξ b ≠ 0)

theorem horizontal_frame (hx : x.PosSemidef) (hx' : x'.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    (0 < frameEnergy (gibbsCoord ρ x) (displacement ρ x x') ↔
      ∃ a ∈ spec (gibbsCoord ρ x), ∃ b ∈ spec (gibbsCoord ρ x), a ≠ b ∧
        specProj (gibbsCoord ρ x) a * displacement ρ x x' * specProj (gibbsCoord ρ x) b ≠ 0) ∧
    (0 < frameEnergy (gibbsCoord ρ x) (displacement ρ x x') ↔
      ¬Commute (x + ρ • (1 : Matrix n n ℝ)) (x' + ρ • (1 : Matrix n n ℝ))) ∧
    (0 < frameEnergy (gibbsCoord ρ x) (displacement ρ x x') ↔ ¬Commute x x')

theorem compression_frameEnergy {H E' : Matrix n n ℝ} (hH : H.PosSemidef) (hE : E'ᵀ = E') {ρ : ℝ}
    (hρ : 0 < ρ) :
    0 < frameEnergy (gibbsCoord ρ H) (displacement ρ H (E' * H * E')) ↔
      ¬Commute H (E' * H * E')
```

## Remark 5.1 (why the criterion is commutation)

For `H = diag(1, 0, 0)` and `E'` the complement of a line in the zero eigenspace, `E'` commutes with `H`, `E' H E' = H`, both energies are zero, and `E'` is not a coarse spectral projector.

```lean
-- Energy.lean
theorem commutant_example {v : Fin 3 → ℝ} (hv0 : v 0 = 0) (hv : v ⬝ᵥ v = 1) (ρ : ℝ) :
    let H : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 0, 0]
    let E' : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec v v
    H *ᵥ v = 0 ∧ E' * E' = E' ∧ E'ᵀ = E' ∧ Commute E' H ∧ E' * H * E' = H ∧
    spectralEnergy (gibbsCoord ρ H) (displacement ρ H (E' * H * E')) = 0 ∧
    frameEnergy (gibbsCoord ρ H) (displacement ρ H (E' * H * E')) = 0 ∧
    E' ≠ 0 ∧ E' ≠ specProj H 1 ∧ E' ≠ specProj H 0 ∧ E' ≠ 1
```

## Section 6.3 (two families of moves in the Gram fiber)

For a full singular value decomposition `M_w = UΣVᵀ`: `M_w(θ) = UΣR(θ)Vᵀ`, where `R(θ)` rotates pairs of right-singular coordinates, keeps `H`, has the relative displacement `2 sin(θ/2)`, which takes every value from `0` to `2` for `θ ∈ [0, π]`, and `M_w(π) = -M_w`. It is enough to pair the coordinates with nonzero singular values. For `0 < θ < π` the path `M_w(θ)` changes `M_wᵀ M_w`, unless the two singular values of every pair are equal (`fiber_rotation_readerGram`). `M_w' = UΣEVᵀ` with a diagonal sign matrix `E` keeps `M_w M_wᵀ` and `M_wᵀ M_w` and has the displacement `2√φ`, where `φ` is the fraction of `‖M_w‖²` in the flipped directions.

```lean
-- FiberMoves.lean
theorem exists_svd (M : Matrix n n ℝ) : ∃ (U V : Matrix n n ℝ) (σ : n → ℝ),
    U ∈ orthogonalGroup n ℝ ∧ V ∈ orthogonalGroup n ℝ ∧ (∀ i, 0 ≤ σ i) ∧
      M = U * diagonal σ * Vᵀ

noncomputable def pairRotation (e : Fin 2 × p ⊕ c ≃ n) (θ : ℝ) : Matrix n n ℝ :=
  Matrix.reindex e e (rotary fun _ => θ)

noncomputable def fiberRotation (U V : Matrix n n ℝ) (σ : n → ℝ) (e : Fin 2 × p ⊕ c ≃ n) (θ : ℝ) :
    Matrix n n ℝ := U * diagonal σ * pairRotation e θ * Vᵀ

-- assumes [Finite p]; [Finite c]
theorem fiber_rotation (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    (e : Fin 2 × p ⊕ c ≃ n) (hσ : ∀ k, σ (e (Sum.inr k)) = 0) {M : Matrix n n ℝ} (hM : M ≠ 0)
    (hsvd : M = U * diagonal σ * Vᵀ) :
    (∀ θ, writerGram (fiberRotation U V σ e θ) = writerGram M) ∧
    (∀ θ ∈ Set.Icc 0 Real.pi,
      √(frobSq (fiberRotation U V σ e θ - M)) / √(frobSq M) = 2 * Real.sin (θ / 2)) ∧
    fiberRotation U V σ e 0 = M ∧ fiberRotation U V σ e Real.pi = -M

theorem exists_displacement {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    ∃ θ ∈ Set.Icc 0 Real.pi, 2 * Real.sin (θ / 2) = t

-- assumes [Finite p]; [Finite c]
theorem fiber_rotation_readerGram (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    (e : Fin 2 × p ⊕ c ≃ n) {M : Matrix n n ℝ} (hsvd : M = U * diagonal σ * Vᵀ) (θ : ℝ) :
    readerGram (fiberRotation U V σ e θ) = readerGram M ↔
      ∀ j, Real.sin θ = 0 ∨ σ (e (Sum.inl (0, j))) ^ 2 = σ (e (Sum.inl (1, j))) ^ 2

theorem fiber_sign {U V : Matrix n n ℝ} {σ ε : n → ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) {M : Matrix n n ℝ}
    (hsvd : M = U * diagonal σ * Vᵀ) :
    writerGram (U * diagonal σ * diagonal ε * Vᵀ) = writerGram M ∧
    readerGram (U * diagonal σ * diagonal ε * Vᵀ) = readerGram M ∧
    √(frobSq (U * diagonal σ * diagonal ε * Vᵀ - M)) / √(frobSq M) =
      2 * √((∑ i with ε i = -1, σ i ^ 2) / frobSq M) ∧
    U * diagonal σ * diagonal (fun _ => -1) * Vᵀ = -M
```

## Remark 6.1 (what the flip is, in Jordan terms), the formulas

The flip `M_w ↦ -M_w` fixes the Gram, `S`, `C` and `Q` and negates the fiber orientation, and the composite becomes `M_r M_w ↦ -U S^{1/2} Q V`.

```lean
-- PairOperator.lean
theorem sign_flip (Mr Mw : Matrix n n ℝ) :
    writerGram (-Mw) = writerGram Mw ∧ coupling Mr (-Mw) = coupling Mr Mw ∧
    interaction (state (readerGram Mr)) (state (writerGram (-Mw))) =
      interaction (state (readerGram Mr)) (state (writerGram Mw)) ∧
    polarQ (state (readerGram Mr)) (state (writerGram (-Mw))) =
      polarQ (state (readerGram Mr)) (state (writerGram Mw)) ∧
    orientation (-Mw) = -orientation Mw

theorem flip_composite {Mr Mw : Matrix n n ℝ} (hr : IsUnit Mr) (hw : IsUnit Mw) :
    Mr * -Mw = -(readerOrientation Mr * root (interaction (readerGram Mr) (writerGram Mw)) *
      polarQ (readerGram Mr) (writerGram Mw) * orientation Mw) ∧
    polarQ (readerGram Mr) (writerGram (-Mw)) = polarQ (readerGram Mr) (writerGram Mw) ∧
    transporter (readerGram Mr) (writerGram (-Mw)) =
      transporter (readerGram Mr) (writerGram Mw) ∧
    orientation (Mr * -Mw) = -orientation (Mr * Mw)
```

## Lemma 8.2 (a degenerate face has no canonical two-plane)

Let `F` be the spectral projector of an eigenvalue of `x`, of rank `k ≥ 3`. Orthonormal bases of `im F` give Jordan frames of the face `P(F)J ≅ Sym(k)`, and the set of ordered frames is `O(k)/O(1)^k`. `O(k)` acts transitively on the two-planes in `im F`, and there is more than one. The canonical object is `F`.

```lean
-- Plane.lean
def IsBasis (F : Matrix n n ℝ) (B : Matrix n κ ℝ) : Prop := Bᵀ * B = 1 ∧ B * Bᵀ = F

theorem face_diagonal (hx : xᵀ = x) {B : Matrix n κ ℝ} (hB : IsBasis (specProj x γ) B) :
    specProj x γ * x * specProj x γ = γ • specProj x γ ∧ x * B = γ • B

structure IsFrame (F : Matrix n n ℝ) (c : κ → Matrix n n ℝ) : Prop where
  /-- Each `c_i` is a primitive idempotent. -/
  prim : ∀ i, IsPrimitive (c i)
  /-- Different `c_i` are orthogonal. -/
  orth : ∀ i j, i ≠ j → c i * c j = 0
  /-- The `c_i` sum to the unit of the face. -/
  sum : ∑ i, c i = F

def frameOf (B : Matrix n κ ℝ) (i : κ) : Matrix n n ℝ := vecMulVec (B.col i) (B.col i)

theorem frameOf_isFrame {B : Matrix n κ ℝ} (hB : IsBasis F B) : IsFrame F (frameOf B)

theorem IsFrame.exists_basis {c : κ → Matrix n n ℝ} (hc : IsFrame F c) :
    ∃ B : Matrix n κ ℝ, IsBasis F B ∧ frameOf B = c

theorem isBasis_iff {B B' : Matrix n κ ℝ} (hB : IsBasis F B) :
    IsBasis F B' ↔ ∃! R : Matrix κ κ ℝ, R ∈ orthogonalGroup κ ℝ ∧ B' = B * R

def signGroup (κ : Type*) [Fintype κ] [DecidableEq κ] : Subgroup (orthogonalGroup κ ℝ) where
  carrier := {R | ∃ d : κ → ℝ, (R : Matrix κ κ ℝ) = diagonal d}
  one_mem' := ⟨fun _ => 1, by rw [diagonal_one]; rfl⟩
  mul_mem' := by
    rintro R R' ⟨d, hd⟩ ⟨d', hd'⟩
    refine ⟨fun i => d i * d' i, ?_⟩
    rw [Submonoid.coe_mul, hd, hd', diagonal_mul_diagonal]
  inv_mem' := by
    rintro R ⟨d, hd⟩
    refine ⟨d, ?_⟩
    change star (R : Matrix κ κ ℝ) = _
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hd, diagonal_transpose]

theorem frameOf_eq_iff {B : Matrix n κ ℝ} (hB : IsBasis F B) (R R' : orthogonalGroup κ ℝ) :
    frameOf (B * (R : Matrix κ κ ℝ)) = frameOf (B * (R' : Matrix κ κ ℝ)) ↔
      R⁻¹ * R' ∈ signGroup κ

noncomputable def frameEquiv {B : Matrix n κ ℝ} (hB : IsBasis F B) :
    (orthogonalGroup κ ℝ ⧸ signGroup κ) ≃ {c : κ → Matrix n n ℝ // IsFrame F c} := by
  have hBR : ∀ R : orthogonalGroup κ ℝ, IsBasis F (B * (R : Matrix κ κ ℝ)) := by
    intro R
    refine (isBasis_iff hB).2 ⟨R, ⟨R.2, rfl⟩, ?_⟩
    rintro X ⟨-, hX⟩
    have := congrArg (Bᵀ * ·) hX
    simpa only [← Matrix.mul_assoc, hB.1, Matrix.one_mul] using this.symm
  refine Equiv.ofBijective (fun c => Quotient.liftOn' c
    (fun R => ⟨frameOf (B * (R : Matrix κ κ ℝ)), frameOf_isFrame (hBR R)⟩)
    (fun R R' h => Subtype.ext ((frameOf_eq_iff hB R R').2 (QuotientGroup.leftRel_apply.1 h))))
    ⟨?_, ?_⟩
  · rintro ⟨R⟩ ⟨R'⟩ h
    exact Quotient.sound' (QuotientGroup.leftRel_apply.2
      ((frameOf_eq_iff hB R R').1 (congrArg Subtype.val h)))
  · rintro ⟨c, hc⟩
    obtain ⟨B', hB', rfl⟩ := hc.exists_basis
    obtain ⟨R, ⟨hR, rfl⟩, -⟩ := (isBasis_iff hB).1 hB'
    exact ⟨Quotient.mk'' ⟨R, hR⟩, rfl⟩

lemma frameEquiv_mk {B : Matrix n κ ℝ} (hB : IsBasis F B) (R : orthogonalGroup κ ℝ) :
    (frameEquiv hB (R : orthogonalGroup κ ℝ ⧸ signGroup κ) : κ → Matrix n n ℝ) =
      frameOf (B * (R : Matrix κ κ ℝ))

def face (F : Matrix n n ℝ) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {y | yᵀ = y ∧ F * y * F = y}
  add_mem' := by
    rintro y z ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [transpose_add, h1, h3], by rw [Matrix.mul_add, Matrix.add_mul, h2, h4]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c y ⟨h1, h2⟩
    exact ⟨by rw [transpose_smul, h1], by rw [Matrix.mul_smul, Matrix.smul_mul, h2]⟩

lemma mem_face_iff (hF : IsProj F) {y : Matrix n n ℝ} :
    y ∈ face F ↔ ∃ z : Sym n, y = F * z.1 * F

def faceEquiv {B : Matrix n κ ℝ} (hB : IsBasis F B) : face F ≃ₗ[ℝ] Sym κ where
  toFun y := ⟨Bᵀ * y.1 * B, by
    rw [mem_Sym, transpose_mul, transpose_mul, transpose_transpose, y.2.1, Matrix.mul_assoc]⟩
  map_add' y z := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c y := Subtype.ext (by simp)
  invFun z := ⟨B * z.1 * Bᵀ, by
    refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, z.2, Matrix.mul_assoc], ?_⟩
    have h1 : Bᵀ * F = Bᵀ := by
      have := congrArg transpose hB.mul_left
      rwa [transpose_mul, hB.isProj.1] at this
    calc _ = (F * B) * z.1 * (Bᵀ * F) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.mul_left, h1]⟩
  left_inv y := Subtype.ext (by
    change B * (Bᵀ * y.1 * B) * Bᵀ = y.1
    calc _ = (B * Bᵀ) * y.1 * (B * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.2, y.2.2])
  right_inv z := Subtype.ext (by
    change Bᵀ * (B * z.1 * Bᵀ) * B = z.1
    calc _ = (Bᵀ * B) * z.1 * (Bᵀ * B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.1, Matrix.one_mul, Matrix.mul_one])

theorem faceEquiv_mul {B : Matrix n κ ℝ} (hB : IsBasis F B) (y z : face F) :
    Bᵀ * ((1 / 2 : ℝ) • (y.1 * z.1 + z.1 * y.1)) * B =
      ((faceEquiv hB y * faceEquiv hB z : Sym κ) : Matrix κ κ ℝ) ∧ Bᵀ * F * B = 1

def IsPlane (F P : Matrix n n ℝ) : Prop := IsProj P ∧ F * P = P ∧ trace P = 2

theorem plane_transitive (hx : xᵀ = x) (hP : IsPlane (specProj x γ) P)
    (hP' : IsPlane (specProj x γ) P') : ∃ R ∈ orthogonalGroup n ℝ,
      R * (1 - specProj x γ) = 1 - specProj x γ ∧ Commute R x ∧ R * P * Rᵀ = P'

theorem exists_two_planes {k : ℕ} (hk : 3 ≤ k) (hF : IsProj F) (hrk : trace F = k) :
    ∃ P P', IsPlane F P ∧ IsPlane F P' ∧ P ≠ P'

theorem plane_unique (hF : IsProj F) (hrk : trace F = 2) : IsPlane F P ↔ P = F

theorem no_invariant_plane {k : ℕ} (hk : 3 ≤ k) (hx : xᵀ = x) (hrk : trace (specProj x γ) = k)
    (hP : IsPlane (specProj x γ) P) : ∃ R ∈ orthogonalGroup n ℝ, Commute R x ∧ R * P * Rᵀ ≠ P

theorem no_equivariant_selection {k : ℕ} (hk : 3 ≤ k) (hx : xᵀ = x)
    (hrk : trace (specProj x γ) = k) : ¬∃ f : Matrix n n ℝ → Matrix n n ℝ,
      (∀ R ∈ orthogonalGroup n ℝ, f (R * x * Rᵀ) = R * f x * Rᵀ) ∧
        IsPlane (specProj x γ) (f x)

theorem specProj_equivariant (hx : xᵀ = x) (hR : R ∈ orthogonalGroup n ℝ) (γ : ℝ) :
    specProj (R * x * Rᵀ) γ = R * specProj x γ * Rᵀ
```

## Remark 8.1 (a pooled matrix that is fixed by these gauges)

With `M = W_O W_Vᵀ` and `N_R = W_Q R W_Kᵀ`: if `A` commutes with every rotation `R`, then `W_Q A R A⁻¹ W_Kᵀ = N_R` and `W_O B^{-T} Bᵀ W_Vᵀ = M`, so every summand of the pooled matrix is unchanged.

```lean
-- Composites.lean
structure Head (n m : Type*) where
  /-- The query factor. -/
  WQ : Matrix n m ℝ
  /-- The key factor. -/
  WK : Matrix n m ℝ
  /-- The output factor. -/
  WO : Matrix n m ℝ
  /-- The value factor. -/
  WV : Matrix n m ℝ

def Head.ov (H : Head n m) : Matrix n n ℝ := H.WO * H.WVᵀ

def Head.qk (H : Head n m) (R : Matrix m m ℝ) : Matrix n n ℝ := H.WQ * R * H.WKᵀ

noncomputable def Head.gauge (H : Head n m) (A B : Matrix m m ℝ) : Head n m where
  WQ := H.WQ * A
  WK := H.WK * A⁻¹ᵀ
  WO := H.WO * B⁻¹ᵀ
  WV := H.WV * B

theorem Head.ov_gauge (H : Head n m) (A : Matrix m m ℝ) {B : Matrix m m ℝ} (hB : IsUnit B) :
    (H.gauge A B).ov = H.ov

theorem Head.qk_gauge (H : Head n m) {A R : Matrix m m ℝ} (B : Matrix m m ℝ) (hA : IsUnit A)
    (hR : Commute A R) : (H.gauge A B).qk R = H.qk R

noncomputable def average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => ∫ ω, F ω i j ∂μ

noncomputable def pooledComposite {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (R : Ω → Matrix m m ℝ) (H : ι → Head n m) : Matrix n n ℝ :=
  ∑ h, (state ((H h).ov * (H h).ovᵀ) + state ((H h).ovᵀ * (H h).ov) +
    state (average μ fun ω => (H h).qk (R ω) * ((H h).qk (R ω))ᵀ) +
    state (average μ fun ω => ((H h).qk (R ω))ᵀ * (H h).qk (R ω)))

theorem pooledComposite_gauge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (R : Ω → Matrix m m ℝ) (H : ι → Head n m) {A B : ι → Matrix m m ℝ} (hA : ∀ h, IsUnit (A h))
    (hB : ∀ h, IsUnit (B h)) (hR : ∀ h ω, Commute (A h) (R ω)) :
    pooledComposite μ R (fun h => (H h).gauge (A h) (B h)) = pooledComposite μ R H

noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

noncomputable def rotary (θ : p → ℝ) : Matrix (Fin 2 × p ⊕ c) (Fin 2 × p ⊕ c) ℝ :=
  fromBlocks (blockDiagonal fun i => rot (θ i)) 0 0 1

noncomputable def uniformAngles : Measure (p → ℝ) :=
  Measure.pi fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

noncomputable def planeScale (a : p → ℝ) (C : Matrix c c ℝ) :
    Matrix (Fin 2 × p ⊕ c) (Fin 2 × p ⊕ c) ℝ :=
  fromBlocks (blockDiagonal fun i => a i • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 C

theorem commute_planeScale_rotary [DecidableEq c] (a : p → ℝ) (C : Matrix c c ℝ) (θ : p → ℝ) :
    Commute (planeScale a C) (rotary θ)

theorem diagonal_commute_rotary {d : Fin 2 × p ⊕ c → ℝ}
    (h : ∀ θ : p → ℝ, Commute (diagonal d) (rotary θ)) (i : p) :
    d (Sum.inl (0, i)) = d (Sum.inl (1, i))

theorem pooledComposite_rotary {ι : Type*} [Fintype ι] (H : ι → Head n (Fin 2 × p ⊕ c))
    {A B : ι → Matrix (Fin 2 × p ⊕ c) (Fin 2 × p ⊕ c) ℝ} (hA : ∀ h, IsUnit (A h))
    (hB : ∀ h, IsUnit (B h)) (hR : ∀ h θ, Commute (A h) (rotary θ)) :
    pooledComposite uniformAngles rotary (fun h => (H h).gauge (A h) (B h)) =
      pooledComposite uniformAngles rotary H

theorem factor_gram_not_invariant :
    let H : Head (Fin 2) (Fin 2) := ⟨1, 1, 1, 1⟩
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    (H.gauge 1 B).ov = H.ov ∧
      state (writerGram (H.gauge 1 B).WO) ≠ state (writerGram H.WO)
```

## Definition B.1 (compact angle, envelope, occupancy)

The dominant plane `E` of the rotation `Q` is the invariant two-plane with the largest angle, that is, of the largest singular pair of `log Q`. The restriction of `q^{1/2}` or `K^{1/2}` to a two-plane, normalized to determinant one, is a boost of rapidity `t = ½ log(λ_max/λ_min)` along its major axis. The compact angle of a 2 × 2 operator of positive determinant is the rotation angle of its orthogonal polar factor; for negative determinant this factor is a reflection and has no angle (`compactAngle_needs_det`). `φ_pair` is the compact angle of `A_E B_E`, which has determinant one, and `φ_model` that of `Eᵀ M_r M_w E`, if its determinant is positive. (`compactAngle` is defined for every matrix by a formula with `atan2`.) The envelope is `|tanh t tanh s|`, and the occupancy is `|sin φ_model|` divided by it.

```lean
-- Boosts.lean
noncomputable def axis (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * θ), Real.sin (2 * θ); Real.sin (2 * θ), -Real.cos (2 * θ)]

noncomputable def boost (t θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh t • 1 + Real.sinh t • axis θ

lemma boost_mulVec_major (t θ : ℝ) :
    boost t θ *ᵥ ![Real.cos θ, Real.sin θ] = Real.exp t • ![Real.cos θ, Real.sin θ]

theorem exists_boost {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (hdet : A.det = 1) :
    ∃ t θ lmax lmin : ℝ, 0 ≤ t ∧ A = boost t θ ∧ 0 < lmin ∧ lmin ≤ lmax ∧
      spec A = {lmax, lmin} ∧ t = 1 / 2 * Real.log (lmax / lmin) ∧
      A *ᵥ ![Real.cos θ, Real.sin θ] = lmax • ![Real.cos θ, Real.sin θ]

noncomputable def planeBoost (E : Matrix n (Fin 2) ℝ) (A : Matrix n n ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (√(Eᵀ * A * E).det)⁻¹ • (Eᵀ * A * E)

theorem planeBoost_spec {E : Matrix n (Fin 2) ℝ} (hE : Eᵀ * E = 1) {A : Matrix n n ℝ}
    (hA : A.PosDef) : (planeBoost E A).PosDef ∧ (planeBoost E A).det = 1

noncomputable def compactAngle (g : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Complex.arg ⟨g 0 0 + g 1 1, g 1 0 - g 0 1⟩

theorem compactAngle_spec {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : 0 < g.det) :
    g = root (g * gᵀ) * rot (compactAngle g) ∧
    ∀ R, g = root (g * gᵀ) * R → R = rot (compactAngle g)

theorem compactAngle_needs_det :
    let g : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -1]
    g = root (g * gᵀ) * diagonal ![1, -1] ∧
      ∀ R, g = root (g * gᵀ) * R → R = diagonal ![1, -1] ∧ ∀ φ, R ≠ rot φ
```

```lean
-- DominantPlane.lean
def IsDominantPlane (Q : Matrix n n ℝ) (E : Matrix n (Fin 2) ℝ) (θ : ℝ) : Prop :=
  Eᵀ * E = 1 ∧ Q * E = E * rot θ ∧ θ ∈ Set.Icc 0 Real.pi ∧
    ∀ (E' : Matrix n (Fin 2) ℝ) (θ' : ℝ), E'ᵀ * E' = 1 → Q * E' = E' * rot θ' →
      θ' ∈ Set.Icc 0 Real.pi → θ' ≤ θ

theorem exists_dominantPlane_of_rotation [Nontrivial n] (hQ : Qᵀ * Q = 1) (hdet : Q.det = 1) :
    ∃ E θ, IsDominantPlane Q E θ

theorem exists_dominantPlane [Nontrivial n] {q K : Matrix n n ℝ} (hq : q.PosDef) (hK : K.PosDef) :
    ∃ E θ, IsDominantPlane (polarQ q K) E θ

noncomputable def pairAngle (E : Matrix n (Fin 2) ℝ) (q K : Matrix n n ℝ) : ℝ :=
  compactAngle (planeBoost E (root q) * planeBoost E (root K))

noncomputable def modelAngle (E : Matrix n (Fin 2) ℝ) (Mr Mw : Matrix n n ℝ) : ℝ :=
  compactAngle (Eᵀ * Mr * Mw * E)

noncomputable def envelope (t s : ℝ) : ℝ := |Real.tanh t * Real.tanh s|

noncomputable def occupancy (φ t s : ℝ) : ℝ := |Real.sin φ| / envelope t s

theorem occupancy_pair_le_one (t s θ₁ θ₂ : ℝ) :
    occupancy (compactAngle (boost t θ₁ * boost s θ₂)) t s ≤ 1
```

## Definition B.2 (support regimes)

With the supports `𝒮_q`, `𝒮_K`, `ι = dim(𝒮_q ∩ 𝒮_K)` and `υ = dim(𝒮_q + 𝒮_K)`: R1 is `ι = υ`, R2 is `0 < ι < υ`, R3 is `ι = 0`. In R1 the supports are equal, and Theorem 4.1(c) applies inside the common face, where the compact factor is canonical.

```lean
-- Regimes.lean
noncomputable def supportInter (q K : Matrix n n ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range q.mulVecLin ⊓ LinearMap.range K.mulVecLin : Submodule ℝ (n → ℝ))

noncomputable def supportUnion (q K : Matrix n n ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range q.mulVecLin ⊔ LinearMap.range K.mulVecLin : Submodule ℝ (n → ℝ))

def RegimeOne (q K : Matrix n n ℝ) : Prop := supportInter q K = supportUnion q K

def RegimeTwo (q K : Matrix n n ℝ) : Prop :=
  0 < supportInter q K ∧ supportInter q K < supportUnion q K

def RegimeThree (q K : Matrix n n ℝ) : Prop := supportInter q K = 0

theorem regime_trichotomy (hq : q ≠ 0) (K : Matrix n n ℝ) :
    (RegimeOne q K ∨ RegimeTwo q K ∨ RegimeThree q K) ∧ ¬(RegimeOne q K ∧ RegimeTwo q K) ∧
      ¬(RegimeOne q K ∧ RegimeThree q K) ∧ ¬(RegimeTwo q K ∧ RegimeThree q K)

theorem regimeOne_iff : RegimeOne q K ↔
    LinearMap.range q.mulVecLin = LinearMap.range K.mulVecLin

theorem regimeOne_polar (hq : q.PosSemidef) (hK : K.PosSemidef) (h : RegimeOne q K) :
    support q = support K ∧ ∃! V : Matrix n n ℝ, root q * root K = root (interaction q K) * V ∧
      V * Vᵀ = support q ∧ Vᵀ * V = support q
```

## Proposition B.1 (The rank-two law)

With `p = tanh t`, `q = tanh s` and `α` twice the angle between the axes, `φ_pair = atan2(pq sin α, 1 + pq cos α)`, `|sin φ_pair| ≤ pq` with equality at `cos α = -pq`, and reversing the order of the boosts reverses the angle.

```lean
-- Boosts.lean
theorem thomasWigner (t s θ₁ θ₂ : ℝ) :
    compactAngle (boost t θ₁ * boost s θ₂) =
      Complex.arg ⟨1 + Real.tanh t * Real.tanh s * Real.cos (2 * (θ₁ - θ₂)),
        Real.tanh t * Real.tanh s * Real.sin (2 * (θ₁ - θ₂))⟩

theorem polarQ_eq_rot (t s θ₁ θ₂ : ℝ) :
    polarQ (boost t θ₁ * boost t θ₁) (boost s θ₂ * boost s θ₂) =
      rot (compactAngle (boost t θ₁ * boost s θ₂))

theorem sin_compactAngle_le (t s θ₁ θ₂ : ℝ) :
    |Real.sin (compactAngle (boost t θ₁ * boost s θ₂))| ≤ |Real.tanh t * Real.tanh s| ∧
    (t ≠ 0 → s ≠ 0 → (|Real.sin (compactAngle (boost t θ₁ * boost s θ₂))| =
      |Real.tanh t * Real.tanh s| ↔
        Real.cos (2 * (θ₁ - θ₂)) = -(Real.tanh t * Real.tanh s)))

theorem sin_compactAngle_le' {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (θ₁ θ₂ : ℝ) :
    |Real.sin (compactAngle (boost t θ₁ * boost s θ₂))| ≤ Real.tanh t * Real.tanh s

theorem compactAngle_reverse (t s θ₁ θ₂ : ℝ) :
    compactAngle (boost s θ₂ * boost t θ₁) = -compactAngle (boost t θ₁ * boost s θ₂)

theorem thomasWigner_plane {n : Type*} [Fintype n] {E : Matrix n (Fin 2) ℝ} (hE : Eᵀ * E = 1)
    {q K : Matrix n n ℝ} (hq : q.PosDef) (hK : K.PosDef) :
    ∃ t s θ₁ θ₂ : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ planeBoost E (root q) = boost t θ₁ ∧
      planeBoost E (root K) = boost s θ₂ ∧
      compactAngle (planeBoost E (root q) * planeBoost E (root K)) =
        Complex.arg ⟨1 + Real.tanh t * Real.tanh s * Real.cos (2 * (θ₁ - θ₂)),
          Real.tanh t * Real.tanh s * Real.sin (2 * (θ₁ - θ₂))⟩ ∧
      |Real.sin (compactAngle (planeBoost E (root q) * planeBoost E (root K)))| ≤
        Real.tanh t * Real.tanh s
```
