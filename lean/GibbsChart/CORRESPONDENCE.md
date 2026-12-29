# Softmax beyond the simplex: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`gibbs-chart`](https://github.com/johnzfitch/gibbs-chart). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definition 2.1: Euclidean Jordan algebras

A Euclidean Jordan algebra is a finite-dimensional real vector space `J` with a commutative bilinear product `∘`, a unit `e`, the Jordan identity `x ∘ (x² ∘ y) = x² ∘ (x ∘ y)`, and an inner product for which every `L_x : y ↦ x ∘ y` is self-adjoint. In Lean the inner product is that of the type `J`, and the finite dimension is the separate hypothesis `[FiniteDimensional ℝ J]`. `TraceForm J` says that the inner product is the canonical one; see the entry on the trace. Powers are unambiguous.

```lean
-- Basic.lean
class EuclideanJordan (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J] where
  /-- The product, as a bilinear map. -/
  L : J →ₗ[ℝ] J →ₗ[ℝ] J
  /-- The unit. -/
  e : J
  comm' : ∀ x y, L x y = L y x
  one' : ∀ x, L e x = x
  jordan' : ∀ x y, L x (L (L x x) y) = L (L x x) (L x y)
  symm' : ∀ x y z, ⟪L x y, z⟫_ℝ = ⟪y, L x z⟫_ℝ

def jpow (x : J) : ℕ → J
  | 0 => e
  | n + 1 => x ∘ⱼ jpow x n

theorem jpow_add (x : J) (m n : ℕ) : jpow x (m + n) = jpow x m ∘ⱼ jpow x n

def IsIdem (c : J) : Prop := c ∘ⱼ c = c

structure IsPrim (c : J) : Prop where
  idem : IsIdem c
  ne_zero : c ≠ 0
  indec : ∀ a b : J, IsIdem a → IsIdem b → a ∘ⱼ b = 0 → a + b = c → a = 0 ∨ b = 0

def Der : Submodule ℝ (J →ₗ[ℝ] J) where
  carrier := {D | ∀ x y, D (x ∘ⱼ y) = D x ∘ⱼ y + x ∘ⱼ D y}
  zero_mem' := by simp
  add_mem' := fun {D D'} h h' x y => by
    simp only [LinearMap.add_apply, h x y, h' x y, map_add]; abel
  smul_mem' := fun a D h x y => by
    simp only [LinearMap.smul_apply, h x y, map_smul, smul_add]

def brL (a b : J) : J →ₗ[ℝ] J := L a ∘ₗ L b - L b ∘ₗ L a

theorem brL_mem_Der (a b : J) : brL a b ∈ Der J
```

## Equation (1): the spectral theorem

Every `x ∈ J` is `∑ λ_k c_k` with `λ_k ∈ ℝ` and a Jordan frame `(c_1, …, c_r)`: primitive idempotents with `c_i ∘ c_j = δ_ij c_i` and `∑ c_k = e`. The number `r = rank J` does not depend on `x`. The eigenvalues are determined with multiplicity, and the frame is determined up to order when they are distinct.

```lean
-- Spectral.lean
structure Frame (ι : Type*) [Fintype ι] where
  /-- The members of the frame. -/
  c : ι → J
  prim : ∀ i, IsPrim (c i)
  orth : ∀ i j, i ≠ j → c i ∘ⱼ c j = 0
  sum_eq : ∑ i, c i = e

-- assumes [FiniteDimensional ℝ J]
theorem exists_frame (x : J) :
    ∃ (n : ℕ) (F : Frame J (Fin n)) (lam : Fin n → ℝ), x = F.diag lam

-- assumes [FiniteDimensional ℝ J]
theorem exists_refinement {κ : Type*} [Fintype κ] [DecidableEq κ] (E : κ → J)
    (hE : ∀ a, IsIdem (E a))
    (ho : ∀ a b, a ≠ b → E a ∘ⱼ E b = 0) (hs : ∑ a, E a = e) :
    ∃ (n : ℕ) (F : Frame J (Fin n)) (g : Fin n → κ),
      (∀ i, E (g i) ∘ⱼ F.c i = F.c i) ∧ ∀ a, E a = ∑ i with g i = a, F.c i
```

```lean
-- Calculus.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def rank : ℕ := (exists_frame (0 : J)).choose

-- assumes [FiniteDimensional ℝ J]
theorem card_eq_rank [TraceForm J] (F : Frame J ι) : Fintype.card ι = rank J

-- assumes [FiniteDimensional ℝ J]
noncomputable def spec (x : J) : Multiset ℝ :=
  (univ : Finset (Fin (exists_frame x).choose)).val.map
    (exists_frame x).choose_spec.choose_spec.choose

-- assumes [FiniteDimensional ℝ J]
theorem spec_diag [TraceForm J] (F : Frame J ι) (a : ι → ℝ) :
    spec (F.diag a) = (univ : Finset ι).val.map a

-- assumes [FiniteDimensional ℝ J]
noncomputable def jfun (f : ℝ → ℝ) (x : J) : J := jev x (Lagrange.interpolate (eigL x) id f)

-- assumes [FiniteDimensional ℝ J]
theorem jfun_diag (F : Frame J ι) (a : ι → ℝ) (f : ℝ → ℝ) :
    jfun f (F.diag a) = F.diag fun i => f (a i)

-- assumes [FiniteDimensional ℝ J]
theorem exists_perm_of_diag_eq [TraceForm J] {F G : Frame J ι} {a b : ι → ℝ}
    (h : F.diag a = G.diag b) : ∃ s : Equiv.Perm ι, a = b ∘ s

-- assumes [FiniteDimensional ℝ J]
theorem frame_unique [TraceForm J] {F G : Frame J ι} {a b : ι → ℝ} (ha : Function.Injective a)
    (h : F.diag a = G.diag b) : ∃ s : Equiv.Perm ι, a = b ∘ s ∧ F = G.reindex s
```

## Section 2: the trace, equation (2), and the canonical inner product

`tr x = ∑ λ_k`, `tr c = 1` for a primitive idempotent, and `T(x, y) = tr (x ∘ y)` is positive definite and associative. The paper takes `⟨x, y⟩ = T(x, y)` from here on and cites that this form exists. In Lean `tr x = ⟨x, e⟩` and `TraceForm J` says that primitive idempotents have norm one; the first three statements say that this is the trace and the form of the paper. The last ones prove that every Euclidean Jordan algebra has such an inner product, so the class `TraceForm` excludes no algebra.

```lean
-- Basic.lean
class TraceForm : Prop where
  prim_norm : ∀ c : J, IsPrim c → ⟪c, c⟫_ℝ = 1

noncomputable def tr (x : J) : ℝ := ⟪x, e⟫_ℝ

theorem inner_eq_tr (x y : J) : ⟪x, y⟫_ℝ = tr (x ∘ⱼ y)

theorem tr_assoc (x y z : J) : tr ((x ∘ⱼ y) ∘ⱼ z) = tr (x ∘ⱼ (y ∘ⱼ z))

noncomputable def J0 : Submodule ℝ J := LinearMap.ker (trL J)
```

```lean
-- Calculus.lean
-- assumes [FiniteDimensional ℝ J]
theorem tr_eq_sum [TraceForm J] (x : J) : tr x = (spec x).sum
```

```lean
-- CanonicalTrace.lean
-- assumes [FiniteDimensional ℝ J]
theorem exists_canonical_form : ∃ B : J →ₗ[ℝ] J →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
    (∀ x, x ≠ 0 → 0 < B x x) ∧ (∀ x y z, B (x ∘ⱼ y) z = B y (x ∘ⱼ z)) ∧
    ∀ c, IsPrim c → B c c = 1

def Canon : Type _ := J

-- assumes [FiniteDimensional ℝ J]
theorem canonical_trace {ι : Type*} [Fintype ι] (F : Frame J ι) (a : ι → ℝ) (x y : J) :
    tr (Canon.equiv (F.diag a)) = ∑ i, a i ∧
      ⟪Canon.equiv x, Canon.equiv y⟫_ℝ = tr (Canon.equiv (x ∘ⱼ y))

-- assumes [FiniteDimensional ℝ J]
theorem traceForm_of_frame {ι : Type*} [Fintype ι] (F : Frame J ι)
    (h : ∀ i, ⟪F.c i, F.c i⟫_ℝ = 1) : TraceForm J
```

## Equation (3) and the cone

`exp_J(x) = ∑ x^{∘k}/k! = ∑ e^{λ_k} c_k`. The symmetric cone `Ω` is the interior of the cone of squares; it consists of the elements with positive eigenvalues, the closed cone of those with nonnegative eigenvalues, and the closed cone is self-dual. `exp_J` is a bijection from `J` onto `Ω`.

```lean
-- Exponential.lean
noncomputable def jexp (x : J) : J := ∑' k : ℕ, (k ! : ℝ)⁻¹ • jpow x k

-- assumes [FiniteDimensional ℝ J]
theorem jexp_diag (F : Frame J ι) (a : ι → ℝ) :
    jexp (F.diag a) = F.diag fun i => Real.exp (a i)

-- assumes [FiniteDimensional ℝ J]
noncomputable def jlog (x : J) : J := jfun Real.log x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def jexpEquiv : J ≃ ocone J where
  toFun x := ⟨jexp x, jexp_mem_ocone x⟩
  invFun y := jlog y
  left_inv := jlog_jexp
  right_inv y := Subtype.ext (jexp_jlog y.2)
```

```lean
-- Cone.lean
def cone : Set J := {x | ∃ y : J, x = y ∘ⱼ y}

def ocone : Set J := interior (cone J)

-- assumes [TraceForm J]
theorem Frame.diag_mem_cone (F : Frame J ι) {a : ι → ℝ} : F.diag a ∈ cone J ↔ ∀ i, 0 ≤ a i

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem Frame.diag_mem_ocone (F : Frame J ι) {a : ι → ℝ} : F.diag a ∈ ocone J ↔ ∀ i, 0 < a i

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem mem_cone_iff_dual {x : J} : x ∈ cone J ↔ ∀ y ∈ cone J, 0 ≤ ⟪x, y⟫_ℝ
```

## Equations (4) and (5): the Peirce decomposition of a frame

`J = ⨁ ℝ c_k ⊕ ⨁_{i<j} J_ij` with `J_ij = V_{1/2}(c_i) ∩ V_{1/2}(c_j)` and `d_ij = dim J_ij`, so `dim J = r + ∑_{i<j} d_ij`. For a simple algebra all `d_ij` are equal, and `dim J = r + r(r-1)/2 · d`.

```lean
-- Peirce.lean
def V (k : ℝ) (c : J) : Submodule ℝ J := Module.End.eigenspace (L c) k
```

```lean
-- FramePeirce.lean
abbrev Pair (ι : Type*) [LT ι] := {p : ι × ι // p.1 < p.2}

noncomputable def Frame.blk (F : Frame J ι) (i j : ι) : Submodule ℝ J :=
  V (1 / 2) (F.c i) ⊓ V (1 / 2) (F.c j)

theorem Frame.decomp [FiniteDimensional ℝ J] [TraceForm J] (v : J) :
    v = ∑ i, ⟪v, F.c i⟫_ℝ • F.c i + ∑ p : Pair ι, F.proj p.1.1 p.1.2 v
```

```lean
-- Dimension.lean
abbrev Frame.Blocks : Type _ := ∀ p : Pair ι, F.blk p.1.1 p.1.2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def Frame.coord : ((ι → ℝ) × F.Blocks) ≃ₗ[ℝ] J where
  toFun q := F.diag q.1 + ∑ p, (q.2 p : J)
  map_add' q q' := by
    simp only [Prod.fst_add, Prod.snd_add, F.diag_add, Pi.add_apply, Submodule.coe_add,
      sum_add_distrib]
    abel
  map_smul' t q := by
    simp only [Prod.smul_fst, Prod.smul_snd, F.diag_smul, Pi.smul_apply, Submodule.coe_smul,
      ← smul_sum, smul_add, RingHom.id_apply]
  invFun v := (fun i => ⟪v, F.c i⟫_ℝ, fun p => ⟨F.proj p.1.1 p.1.2 v, F.proj_mem p.ne v⟩)
  left_inv q := by
    refine Prod.ext (funext fun i => ?_) (funext fun p => Subtype.ext ?_)
    · change ⟪F.diag q.1 + ∑ p, (q.2 p : J), F.c i⟫_ℝ = q.1 i
      rw [inner_add_left, F.inner_diag_c, _root_.sum_inner, sum_eq_zero fun p _ => ?_, add_zero]
      rw [real_inner_comm]; exact F.inner_c_blk p.ne i (q.2 p).2
    · change F.proj p.1.1 p.1.2 (F.diag q.1 + ∑ p, (q.2 p : J)) = q.2 p
      rw [map_add, F.diag_def, map_sum, map_sum]
      simp only [map_smul, F.proj_c p.ne, smul_zero, sum_const_zero, zero_add]
      rw [sum_eq_single p]
      · exact F.proj_of_mem (q.2 p).2
      · intro p' _ hp'; exact F.proj_blk hp'.symm (q.2 p').2
      · simp
  right_inv v := (F.decomp v).symm

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem Frame.finrank_eq :
    finrank ℝ J = Fintype.card ι + ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem IsSimple.finrank_eq [LinearOrder ι] (h : IsSimple J) (F : Frame J ι) {k l : ι}
    (hkl : k ≠ l) : finrank ℝ J =
      Fintype.card ι + (Fintype.card ι).choose 2 * finrank ℝ (F.blk k l)
```

## Section 2: the quadratic representation and the group of the cone

`P(a) = 2 L_a² - L_{a²}` satisfies the fundamental formula `P(P(a) b) = P(a) P(b) P(a)`, it preserves the cone, and `P(exp_J x) = exp(2 L_x)`. `G(Ω)` is the linear automorphism group of the cone and `Aut(J) = Stab_G(e)`. The paper cites these facts; they are proved here.

```lean
-- Basic.lean
def P (a : J) : J →ₗ[ℝ] J := (2 : ℝ) • (L a ∘ₗ L a) - L (a ∘ⱼ a)
```

```lean
-- Quadratic.lean
theorem fundamental_formula (a b : J) : P (P a b) = P a ∘ₗ P b ∘ₗ P a

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem P_mem_cone (a : J) {x : J} (hx : x ∈ cone J) : P a x ∈ cone J

def coneGroup : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x, g x ∈ cone J ↔ x ∈ cone J}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {g h} hg hh x => (hg (h x)).trans (hh x)
  inv_mem' := fun {g} hg x => by
    rw [← hg]
    change g (g.symm x) ∈ cone J ↔ _
    rw [g.apply_symm_apply]

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem mem_coneGroup_iff_ocone {g : J ≃ₗ[ℝ] J} :
    g ∈ coneGroup J ↔ ∀ x, g x ∈ ocone J ↔ x ∈ ocone J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem mem_autGroup_iff {g : J ≃ₗ[ℝ] J} : g ∈ autGroup J ↔ g ∈ coneGroup J ∧ g e = e

-- assumes [FiniteDimensional ℝ J]
noncomputable def jsqrt (x : J) : J := jfun Real.sqrt x

-- assumes [FiniteDimensional ℝ J]
noncomputable def jisqrt (x : J) : J := jfun (fun t => (√t)⁻¹) x
```

```lean
-- Automorphism.lean
def autGroup : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x y, g (x ∘ⱼ y) = g x ∘ⱼ g y}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g h} hg hh x y => by
    change g (h (x ∘ⱼ y)) = g (h x) ∘ⱼ g (h y)
    rw [hh x y, hg]
  inv_mem' := fun {g} hg x y => by
    apply g.injective
    rw [hg]
    change g (g.symm _) = g (g.symm x) ∘ⱼ g (g.symm y)
    simp

abbrev JAut : Type _ := autGroup J
```

```lean
-- Exponential.lean
-- assumes [FiniteDimensional ℝ J]
theorem P_jexp (x : J) : P (jexp x) = opExp ((2 : ℝ) • L x)
```

## Definition 2.2: frame-transitive carriers

`J` is frame-transitive if `Aut(J)` acts transitively on its ordered Jordan frames. These are exactly the simple algebras and the simplicial algebras `ℝ^r`. In every algebra two frames are conjugate up to the order of their members. The paper cites these facts; they are proved here.

```lean
-- FrameTransitive.lean
-- assumes [FiniteDimensional ℝ J]
def FrameTransitive : Prop :=
  ∀ F G : Frame J (Fin (rank J)), ∃ g : JAut J, F.map g = G

def IsSimple : Prop :=
  Nontrivial J ∧ ∀ I : Submodule ℝ J, (∀ x : J, ∀ y ∈ I, x ∘ⱼ y ∈ I) → I = ⊥ ∨ I = ⊤

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem exists_aut_reindex (F G : Frame J ι) :
    ∃ (g : JAut J) (s : Equiv.Perm ι), G = (F.map g).reindex s

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem IsSimple.frameTransitive (h : IsSimple J) : FrameTransitive J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem IsSimple.finrank_blk (h : IsSimple J) (F : Frame J ι) {i j k l : ι} (hij : i ≠ j)
    (hkl : k ≠ l) : Module.finrank ℝ (F.blk i j) = Module.finrank ℝ (F.blk k l) ∧
      0 < Module.finrank ℝ (F.blk i j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem frameTransitive_iff [Nontrivial J] :
    FrameTransitive J ↔ IsSimple J ∨
      ∀ (F : Frame J (Fin (rank J))) (i j : Fin (rank J)), i ≠ j → F.blk i j = ⊥
```

## The decomposition into simple ideals, used in Propositions 7.5, 7.7 and 7.14

Every Euclidean Jordan algebra is the direct sum of simple ideals, and the simple ideals are unique. Every ideal is `V_1(z)` for a central idempotent `z`.

```lean
-- FrameTransitive.lean
def IsSimple : Prop :=
  Nontrivial J ∧ ∀ I : Submodule ℝ J, (∀ x : J, ∀ y ∈ I, x ∘ⱼ y ∈ I) → I = ⊥ ∨ I = ⊤
```

```lean
-- Ideals.lean
def IsIdeal (I : Submodule ℝ J) : Prop := ∀ x : J, ∀ y ∈ I, x ∘ⱼ y ∈ I

structure IsCentralIdem (z : J) : Prop where
  idem : IsIdem z
  mul : ∀ x y : J, z ∘ⱼ (x ∘ⱼ y) = (z ∘ⱼ x) ∘ⱼ y

theorem IsIdeal.existsUnique_central [FiniteDimensional ℝ J] {I : Submodule ℝ J}
    (hI : IsIdeal I) : ∃! z : J, IsCentralIdem z ∧ I = V 1 z

structure SimpleDecomp (κ : Type*) [Fintype κ] where
  /-- the units of the ideals -/
  z : κ → J
  central : ∀ a, IsCentralIdem (z a)
  orth : ∀ a b, a ≠ b → z a ∘ⱼ z b = 0
  sum_eq : ∑ a, z a = e
  simple : ∀ a, IsSimple (Face (central a).idem)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem exists_simpleDecomp : ∃ n : ℕ, Nonempty (SimpleDecomp J (Fin n))

noncomputable def SimpleDecomp.iso : JIso J (PiLp 2 fun a => Face (D.central a).idem) where
  val :=
    { toFun := fun x => WithLp.toLp 2 fun a => Face.mk _ (D.z a ∘ⱼ x) ((D.central a).mul_self x)
      map_add' := fun x y => PiLp.ext fun a => Face.incl_injective _ (by simp)
      map_smul' := fun t x => PiLp.ext fun a => Face.incl_injective _ (by simp)
      invFun := fun y => ∑ a, Face.incl _ (y a)
      left_inv := fun x => D.sum_mul x
      right_inv := fun y => PiLp.ext fun a => Face.incl_injective _ (by
        change D.z a ∘ⱼ ∑ b, Face.incl _ (y b) = Face.incl _ (y a)
        rw [map_sum, sum_eq_single a, Face.mul_incl]
        · exact fun b _ h => D.mul_incl_ne h.symm _
        · simp) }
  property x y := PiLp.ext fun a => Face.incl_injective _ (by
    change D.z a ∘ⱼ (x ∘ⱼ y) = (D.z a ∘ⱼ x) ∘ⱼ (D.z a ∘ⱼ y)
    rw [(D.central a).mul, ← (D.central a).mul', (D.central a).mul, (D.central a).mul_self])

theorem JIso.map_single (hK : ∀ a, IsSimple (K a)) (hK' : ∀ a, IsSimple (K' a))
    (φ : JIso (PiLp 2 K) (PiLp 2 K')) (p : κ) :
    ∃ (q : κ') (f : JIso (K p) (K' q)), ∀ x, φ.1 (single p x) = single q (f.1 x)
```

## Example 2.1: the carriers

`ℝⁿ` has rank `n` and `d = 0`. `Sym_r(ℝ)`, `Herm_r(ℂ)`, `Herm_r(ℍ)` with `X ∘ Y = (XY + YX)/2` have rank `r` and multiplicity `1`, `2`, `4`. The spin factor `V_m = ℝ ⊕ ℝ^m` with `(a, u) ∘ (b, v) = (ab + ⟨u, v⟩, a v + b u)` has rank `2` and multiplicity `m - 1`; it is simple for `m ≥ 2`, and `V_1 ≅ ℝ²` is simplicial. `H₃(𝕆)` has rank `3`, multiplicity `8` and dimension `27`. The dimensions of all rows are in the entry for Table 1. `Herm n 𝕜` is `Sym_n(ℝ)` for `𝕜 = ℝ`.

```lean
-- DirectSum.lean
noncomputable def stdFrame : Frame (EuclideanSpace ℝ ι) ι where
  c i := single (J := fun _ : ι => ℝ) i 1
  prim i := pi_isPrim.2 ⟨i, 1, real_isPrim.2 rfl, rfl⟩
  orth i j h := single_mul_single_ne (J := fun _ : ι => ℝ) h _ _
  sum_eq := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ h; exact single_ne (J := fun _ : ι => ℝ) h.symm _
    · simp

theorem eucl_isPrim {c : EuclideanSpace ℝ ι} : IsPrim c ↔ ∃ i, c = (stdFrame (ι := ι)).c i
```

```lean
-- Hermitian.lean
def Herm : Type _ := selfAdjoint (Matrix n n 𝕜)

theorem Herm.mat_jmul (A B : Herm n 𝕜) :
    (A ∘ⱼ B).mat = (1 / 2 : ℝ) • (A.mat * B.mat + B.mat * A.mat)

theorem Herm.inner_eq' (A B : Herm n 𝕜) : ((⟪A, B⟫_ℝ : ℝ) : 𝕜) = (A.mat * B.mat).trace

theorem Herm.tr_eq (A : Herm n 𝕜) : tr A = RCLike.re A.mat.trace

theorem Herm.rank_eq : rank (Herm n 𝕜) = Fintype.card n

theorem Herm.isSimple [Nonempty n] : IsSimple (Herm n 𝕜)

theorem Herm.finrank_blk {i j : n} (hij : i ≠ j) :
    finrank ℝ ((diagFrame : Frame (Herm n 𝕜) n).blk i j) = finrank ℝ 𝕜
```

```lean
-- Quaternionic.lean
def QHerm : Type _ := selfAdjoint (Matrix n n ℍ[ℝ])

theorem QHerm.mat_jmul (A B : QHerm n) :
    (A ∘ⱼ B).mat = (1 / 2 : ℝ) • (A.mat * B.mat + B.mat * A.mat)

theorem QHerm.inner_eq (A B : QHerm n) : ⟪A, B⟫_ℝ = reTr (A.mat * B.mat)

theorem QHerm.rank_eq : rank (QHerm n) = Fintype.card n

theorem QHerm.isSimple [Nonempty n] : IsSimple (QHerm n)

theorem QHerm.finrank_blk {i j : n} (hij : i ≠ j) :
    finrank ℝ ((diagFrame : Frame (QHerm n) n).blk i j) = 4
```

```lean
-- Spin.lean
def Spin : Type _ := ℝ × V

theorem Spin.jmul_mk (a b : ℝ) (u v : V) :
    mk a u ∘ⱼ mk b v = mk (a * b + ⟪u, v⟫_ℝ) (a • v + b • u)

theorem Spin.inner_mk (a b : ℝ) (u v : V) : ⟪mk a u, mk b v⟫_ℝ = 2 * (a * b + ⟪u, v⟫_ℝ)

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.rank_eq : rank (Spin V) = 2

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.finrank_blk (F : Frame (Spin V) (Fin 2)) :
    finrank ℝ (F.blk 0 1) + 1 = finrank ℝ V

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.isSimple_iff : IsSimple (Spin V) ↔ 2 ≤ finrank ℝ V

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.isSimplicial_iff : IsSimplicial (Spin V) ↔ finrank ℝ V = 1
```

```lean
-- Albert.lean
def Albert : Type := Herm3 ℝ

noncomputable def Albert.mk (α β γ : ℝ) (x₁ x₂ x₃ : Oct ℝ) : Albert := Herm3.of α β γ x₁ x₂ x₃

noncomputable def Albert.prod (X Y : Albert) : Albert :=
  (show Herm3 ℝ from X) * (show Herm3 ℝ from Y)

theorem Albert.rank_eq : rank Albert = 3

theorem Albert.finrank_eq : finrank ℝ Albert = 27

theorem Albert.isSimple : IsSimple Albert

theorem Albert.finrank_blk {ι : Type*} [Fintype ι] (F : Frame Albert ι) {i j : ι} (hij : i ≠ j) :
    finrank ℝ (F.blk i j) = 8
```

## Definition 3.1

The open state space `B° = {p ∈ Ω : tr p = 1}`, the closed state space `B = {p ∈ Ω̄ : tr p = 1}`, the normalization `π(y) = y / tr y`, and the Gibbs chart `Γ_J = π ∘ exp_J`.

```lean
-- Chart.lean
def stateO : Set J := {p | p ∈ ocone J ∧ tr p = 1}

def state : Set J := {p | p ∈ cone J ∧ tr p = 1}

noncomputable def normalize (y : J) : J := (tr y)⁻¹ • y

noncomputable def gibbs (x : J) : J := normalize (jexp x)

theorem gibbs_eq_comp : (gibbs : J → J) = normalize ∘ jexp

noncomputable def logPart (x : J) : ℝ := Real.log (tr (jexp x))

-- assumes [FiniteDimensional ℝ J]
noncomputable def gibbsInv (p : J) : J := jlog p - ((1 / rank J : ℝ) * tr (jlog p)) • e

structure AnalyticDiffeoOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (g : F → E) (s : Set E) (t : Set F) :
    Prop where
  mapsTo : Set.MapsTo f s t
  mapsTo_inv : Set.MapsTo g t s
  left_inv : Set.LeftInvOn g f s
  right_inv : Set.RightInvOn g f t
  analytic : AnalyticOnNhd ℝ f s
  analytic_inv : AnalyticOnNhd ℝ g t
```

```lean
-- Softmax.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem intrinsicInterior_state [Nontrivial J] : intrinsicInterior ℝ (state J) = stateO J
```

## Theorem 3.2 (global Gibbs chart) and equation (7)

(a) `Γ_J = π ∘ exp_J`, and both factors are surjective onto their targets. (b) `Γ_J(x + a e) = Γ_J(x)`. (c) `Γ_J` restricts to a real-analytic diffeomorphism from `J₀ = ker tr` onto `B°`, with inverse `Λ_J(p) = log_J p - (1/r) tr(log_J p) e`; equivalently, the induced map `J / ℝe → B°` is one. In spectral coordinates `Γ_J(x) = ∑ (e^{λ_k} / ∑ e^{λ_l}) c_k`.

```lean
-- Chart.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem range_jexp : Set.range (jexp : J → J) = ocone J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem image_normalize : normalize '' ocone J = stateO J

-- assumes [FiniteDimensional ℝ J]
theorem gibbs_add_smul_e (x : J) (a : ℝ) : gibbs (x + a • e) = gibbs x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbs_diffeo : AnalyticDiffeoOn gibbs gibbsInv (J0 J : Set J) (stateO J)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbs_eq_iff {x y : J} : gibbs x = gibbs y ↔ ∃ a : ℝ, y = x + a • e

-- assumes [FiniteDimensional ℝ J]
noncomputable def gibbsQuot : J ⧸ Submodule.span ℝ {(e : J)} → J :=
  Quotient.lift (gibbs (J := J)) fun x y h => by
    have h1 : -x + y ∈ Submodule.span ℝ {(e : J)} := QuotientAddGroup.leftRel_apply.1 h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    rw [show y = x + a • e by rw [ha]; abel, gibbs_add_smul_e]

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbsQuot_bijective :
    Set.BijOn (gibbsQuot (J := J)) Set.univ (stateO J) ∧
      ∀ x : J0 J, gibbsQuot (J0Equiv J x) = gibbs (x : J)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem gibbs_diag (F : Frame J ι) (a : ι → ℝ) :
    gibbs (F.diag a) = F.diag fun i => Real.exp (a i) / ∑ l, Real.exp (a l)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem analyticAt_gibbs (x : J) : AnalyticAt ℝ (gibbs (J := J)) x
```

## Proposition 3.3 (direct-sum factorization)

Let `J = ⨁ J_a` and `Z_a = tr exp(x_a)`. Then `Γ_J(x) = ⨁ α_a Γ_{J_a}(x_a)` with `α_a = Z_a / ∑ Z_b = softmax(log Z_1, …, log Z_s)_a`, and `(α, p_1, …, p_s) ↦ ⨁ α_a p_a` is a real-analytic diffeomorphism from the open simplex times the product of the open state spaces onto `B°`. The direct sum is `PiLp 2 J`.

```lean
-- DirectSum.lean
noncomputable instance instEuclideanJordanPi : EuclideanJordan (PiLp 2 J) where
  L := LinearMap.mk₂ ℝ (fun x y => WithLp.toLp 2 fun a => x a ∘ⱼ y a)
    (fun x x' y => by ext a; simp) (fun t x y => by ext a; simp)
    (fun x y y' => by ext a; simp) (fun t x y => by ext a; simp)
  e := WithLp.toLp 2 fun a => e
  comm' x y := by ext a; exact jcomm _ _
  one' x := by ext a; exact e_jmul _
  jordan' x y := by ext a; exact jordan _ _
  symm' x y z := by
    simp only [PiLp.inner_apply]
    exact sum_congr rfl fun a _ => inner_L _ _ _

instance instTraceFormPi {κ : Type*} [Fintype κ] {J : κ → Type*} [∀ a, NormedAddCommGroup (J a)]
    [∀ a, InnerProductSpace ℝ (J a)] [∀ a, EuclideanJordan (J a)] [∀ a, TraceForm (J a)] :
    TraceForm (PiLp 2 J) where
  prim_norm c hc := by
    classical
    obtain ⟨a, d, hd, rfl⟩ := pi_isPrim.1 hc
    rw [PiLp.inner_apply, sum_eq_single a]
    · simpa using hd.inner_self
    · intro b _ hb; rw [single_ne hb, inner_zero_left]
    · simp

theorem pi_isPrim {c : PiLp 2 J} : IsPrim c ↔ ∃ a, ∃ d : J a, IsPrim d ∧ c = single a d
```

```lean
-- Softmax.lean
noncomputable def mass (x : PiLp 2 K) (a : κ) : ℝ :=
  tr (jexp (x a)) / ∑ b, tr (jexp (x b))

-- assumes [∀ (a : κ), FiniteDimensional ℝ (K a)]; [∀ (a : κ), TraceForm (K a)]
theorem gibbs_direct_sum [∀ a, Nontrivial (K a)] (x : PiLp 2 K) (a : κ) :
    gibbs x a = mass x a • gibbs (x a) ∧ mass x a = softmax (logPartVec x) a

noncomputable def mix (q : EuclideanSpace ℝ κ × PiLp 2 K) : PiLp 2 K :=
  WithLp.toLp 2 fun a => q.1 a • q.2 a

noncomputable def unmix (p : PiLp 2 K) : EuclideanSpace ℝ κ × PiLp 2 K :=
  (WithLp.toLp 2 fun a => tr (p a), WithLp.toLp 2 fun a => (tr (p a))⁻¹ • p a)

-- assumes [∀ (a : κ), FiniteDimensional ℝ (K a)]; [∀ (a : κ), TraceForm (K a)]
theorem mix_diffeo [∀ a, Nontrivial (K a)] :
    AnalyticDiffeoOn (mix (K := K)) unmix
      (stateO (EuclideanSpace ℝ κ) ×ˢ {p : PiLp 2 K | ∀ a, p a ∈ stateO (K a)})
      (stateO (PiLp 2 K))
```

## Theorem 4.1 (softmax is the Gibbs chart of `ℝⁿ`)

For `ℝⁿ` with the componentwise product, `Ω` is the set of vectors with positive entries, `B°` is the interior of the probability simplex, and `Γ(x)_i = e^{x_i} / ∑ e^{x_j} = softmax(x)_i`.

```lean
-- Softmax.lean
noncomputable def softmax (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Real.exp (x i) / ∑ j, Real.exp (x j)

theorem softmax_is_gibbs [Nonempty ι] :
    (∀ (x y : EuclideanSpace ℝ ι) i, (x ∘ⱼ y) i = x i * y i) ∧
    (∀ i, (e : EuclideanSpace ℝ ι) i = 1) ∧
    (∀ x : EuclideanSpace ℝ ι, tr x = ∑ i, x i) ∧
    ocone (EuclideanSpace ℝ ι) = {x | ∀ i, 0 < x i} ∧
    stateO (EuclideanSpace ℝ ι) =
      intrinsicInterior ℝ {x : EuclideanSpace ℝ ι | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} ∧
    ∀ (x : EuclideanSpace ℝ ι) i, gibbs x i = Real.exp (x i) / ∑ j, Real.exp (x j)
```

## Corollary 4.2

`softmax(x + a 1) = softmax(x)`, and this says exactly that softmax depends on `x` only through the ray of `exp_J(x)`.

```lean
-- Softmax.lean
theorem softmax_add_const [Nonempty ι] (x : EuclideanSpace ℝ ι) (a : ℝ) :
    softmax (x + a • e) = softmax x

theorem softmax_eq_iff [Nonempty ι] (x y : EuclideanSpace ℝ ι) :
    (softmax x = softmax y ↔ ∃ c : ℝ, 0 < c ∧ jexp y = c • jexp x) ∧
      (softmax x = softmax y ↔ ∃ a : ℝ, y = x + a • e)
```

## Theorem 5.1 (shift invariance forces the Gibbs temperature family)

Let `J` have rank `r ≥ 2`, let `φ : ℝ → ℝ_{>0}` be continuous and `N(x) = φ_J(x) / tr φ_J(x)`. If `N(x + a e) = N(x)` for all `x`, `a`, then `φ(s) = C e^{βs}` with `C > 0`, `β ∈ ℝ`, and `N = Γ_J(β ·)`; every `β` occurs, and `C` is invisible.

```lean
-- Temperature.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def sepNorm (φ : ℝ → ℝ) (x : J) : J := normalize (jfun φ x)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem shift_invariance_forces_gibbs (hr : 2 ≤ rank J) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hφ : ∀ s, 0 < φ s) (hinv : ∀ (x : J) (a : ℝ), sepNorm φ (x + a • e) = sepNorm φ x) :
    ∃ C > 0, ∃ β : ℝ, (∀ s, φ s = C * Real.exp (β * s)) ∧
      ∀ x : J, sepNorm φ x = gibbs (β • x)

-- assumes [FiniteDimensional ℝ J]
theorem gibbs_family_shift_invariant (β : ℝ) {C : ℝ} (hC : 0 < C) :
    Continuous (fun s => C * Real.exp (β * s)) ∧ (∀ s, 0 < C * Real.exp (β * s)) ∧
      (∀ x : J, sepNorm (fun s => C * Real.exp (β * s)) x = gibbs (β • x)) ∧
      ∀ (x : J) (a : ℝ), sepNorm (fun s => C * Real.exp (β * s)) (x + a • e) =
        sepNorm (fun s => C * Real.exp (β * s)) x
```

## Corollary 5.2 (barycentric calibration)

`DΓ_J(0)[h] = h/r` and `D(Γ_J(β ·))(0)[h] = (β/r) h` for `h ∈ J₀`. A separable spectral normalizer that satisfies the hypotheses of Theorem 5.1 and `DN(0) = (1/r) id` on `J₀` is `Γ_J`.

```lean
-- Temperature.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem fderiv_gibbs_zero {h : J} (hh : tr h = 0) :
    fderiv ℝ gibbs (0 : J) h = (1 / rank J : ℝ) • h

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem fderiv_gibbs_smul_zero (β : ℝ) {h : J} (hh : tr h = 0) :
    fderiv ℝ (fun x : J => gibbs (β • x)) 0 h = (β / rank J : ℝ) • h

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem calibration (hr : 2 ≤ rank J) {φ : ℝ → ℝ} (hc : Continuous φ) (hφ : ∀ s, 0 < φ s)
    (hinv : ∀ (x : J) (a : ℝ), sepNorm φ (x + a • e) = sepNorm φ x)
    (hcal : ∀ h : J, tr h = 0 →
      HasDerivAt (fun t : ℝ => sepNorm φ (t • h)) ((1 / rank J : ℝ) • h) 0) :
    (∃ C > 0, ∀ s, φ s = C * Real.exp s) ∧ ∀ x : J, sepNorm φ x = gibbs x
```

## Corollary 5.3 (the order-preserving branch)

`β = 0` gives the constant map `x ↦ e/r`; nonconstancy, equivalently surjectivity onto `B°`, forces `β ≠ 0`; strict preservation of the order of the scores forces `β > 0`.

```lean
-- Temperature.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem gibbs_smul_zero (x : J) : gibbs ((0 : ℝ) • x) = (rank J : ℝ)⁻¹ • e

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem gibbs_smul_surjective_iff (hr : 2 ≤ rank J) (β : ℝ) :
    ((¬ ∃ p : J, ∀ x : J, gibbs (β • x) = p) ↔ β ≠ 0) ∧
      ((Set.range fun x : J => gibbs (β • x)) = stateO J ↔ β ≠ 0)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem gibbs_smul_order_iff (hr : 2 ≤ rank J) (β : ℝ) :
    (∀ (n : ℕ) (F : Frame J (Fin n)) (a : Fin n → ℝ) (i j : Fin n), a i < a j →
      ⟪gibbs (β • F.diag a), F.c i⟫_ℝ < ⟪gibbs (β • F.diag a), F.c j⟫_ℝ) ↔ 0 < β

theorem weight_strictMono_iff [DecidableEq ι] (β : ℝ) (a : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (StrictMono fun t : ℝ => Real.exp (β * t) /
      ∑ k, Real.exp (β * Function.update a i t k)) ↔ 0 < β
```

## Lemma 6.1 (cone orthogonality)

If `a, b ∈ Ω̄` and `⟨a, b⟩ = 0`, then `a ∘ b = 0`.

```lean
-- Cone.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem cone_orthogonality {a b : J} (ha : a ∈ cone J) (hb : b ∈ cone J) (h : ⟪a, b⟫_ℝ = 0) :
    a ∘ⱼ b = 0
```

## Definition 6.2 and Lemma 6.3 (the overlap matrix)

The overlap matrix of two frames is `M_ij = ⟨c_i, d_j⟩`. It is doubly stochastic, `⟨f(x), g(y)⟩ = ∑ f(α_i) g(β_j) M_ij`, it is a permutation matrix exactly when the two frames coincide up to order, and it depends continuously on the frames. For `J ≅ ℝ^r` it is always a permutation matrix.

```lean
-- Variational.lean
noncomputable def overlap (F : Frame J ι) (G : Frame J κ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => ⟪F.c i, G.c j⟫_ℝ

-- assumes [TraceForm J]
theorem overlap_doublyStochastic (F G : Frame J ι) : overlap F G ∈ doublyStochastic ℝ ι

theorem overlap_pairing [FiniteDimensional ℝ J] (F : Frame J ι) (G : Frame J κ) (a : ι → ℝ)
    (b : κ → ℝ) (f g : ℝ → ℝ) :
    ⟪jfun f (F.diag a), jfun g (G.diag b)⟫_ℝ = ∑ i, ∑ j, f (a i) * g (b j) * overlap F G i j ∧
      ⟪jfun f (F.diag a), jfun g (G.diag b)⟫_ℝ =
        (f ∘ a) ⬝ᵥ (overlap F G).mulVec (g ∘ b)

-- assumes [TraceForm J]
theorem overlap_perm_iff (F G : Frame J ι) (s : Equiv.Perm ι) :
    overlap F G = s.permMatrix ℝ ↔ F = G.reindex s

theorem overlap_continuous :
    Continuous fun q : (ι → J) × (κ → J) => Matrix.of fun i j => ⟪q.1 i, q.2 j⟫_ℝ
```

```lean
-- Frameless.lean
theorem frames_of_eucl [DecidableEq ι] :
    Nat.card (Frame (EuclideanSpace ℝ ι) ι) = (Fintype.card ι).factorial ∧
      ∀ F : Frame (EuclideanSpace ℝ ι) ι,
        Set.range F.c = Set.range (stdFrame (ι := ι)).c
```

## Theorem 6.4 (Gibbs variational theorem)

`Ψ_J(x) = log tr exp_J(x) = max_{p ∈ B} (⟨x, p⟩ - η_J(p))`, and the maximizer is unique and equal to `Γ_J(x)`. `Ψ_J` is convex on `J`, strictly convex on `J₀`, real-analytic, and `∇Ψ_J = Γ_J`. The conjugate `Ψ_J^*` is `η_J` on `B` and `+∞` elsewhere.

```lean
-- Variational.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def eta (p : J) : ℝ := tr (jfun (fun t => t * Real.log t) p)

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]; [Nontrivial J]
theorem gibbs_variational (x : J) :
    IsGreatest ((fun p => ⟪x, p⟫_ℝ - eta p) '' state J) (logPart J x) ∧
      ∀ p ∈ state J, ⟪x, p⟫_ℝ - eta p = logPart J x ↔ p = gibbs x

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]; [Nontrivial J]
theorem convexOn_logPart : ConvexOn ℝ Set.univ (logPart J)

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]; [Nontrivial J]
theorem strictConvexOn_logPart : StrictConvexOn ℝ (J0 J : Set J) (logPart J)

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]; [Nontrivial J]
theorem analyticOnNhd_logPart : AnalyticOnNhd ℝ (logPart J) Set.univ

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]; [Nontrivial J]
theorem hasGradientAt_logPart [CompleteSpace J] (x : J) :
    HasGradientAt (logPart J) (gibbs x) x

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]; [Nontrivial J]
theorem conjugate_logPart (p : J) :
    (⨆ x : J, ((⟪x, p⟫_ℝ - logPart J x : ℝ) : EReal)) =
      if p ∈ state J then ((eta p : ℝ) : EReal) else ⊤
```

## Corollary 6.5 (Jordan relative entropy)

For `p ∈ B` and `q ∈ B°` let `D(p ‖ q) = η_J(p) - ⟨p, log_J q⟩`. Then `D(p ‖ q) ≥ 0` with equality iff `p = q`, and `Ψ_J(x) - ⟨x, p⟩ + η_J(p) = D(p ‖ Γ_J(x))`. For `J = ℝⁿ` it is the Kullback–Leibler divergence, for Hermitian matrices Umegaki's relative entropy.

```lean
-- Variational.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def relEnt (p q : J) : ℝ := eta p - ⟪p, jlog q⟫_ℝ

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]
theorem relEnt_ge {p q : J} (hp : p ∈ cone J) (hq : q ∈ ocone J) :
    tr p - tr q ≤ relEnt p q ∧ (relEnt p q = tr p - tr q → p = q)

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]
theorem relEnt_nonneg {p q : J} (hp : p ∈ state J) (hq : q ∈ stateO J) :
    0 ≤ relEnt p q ∧ (relEnt p q = 0 ↔ p = q)

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]; [Nontrivial J]
theorem logPart_sub_inner_add_eta {p : J} (hp : tr p = 1) (x : J) :
    logPart J x - ⟪x, p⟫_ℝ + eta p = relEnt p (gibbs x)

theorem relEnt_eucl {q : EuclideanSpace ℝ ι} (hq : ∀ i, 0 < q i) (p : EuclideanSpace ℝ ι) :
    relEnt p q = ∑ i, p i * Real.log (p i / q i)

-- assumes [TraceForm J]; [FiniteDimensional ℝ J]
theorem relEnt_bregman {q : J} (hq : q ∈ ocone J) (p : J) :
    relEnt p q = eta p - eta q - ⟪p - q, jlog q⟫_ℝ
```

```lean
-- Hermitian.lean
theorem Herm.relEnt_eq (p q : Herm n 𝕜) : relEnt p q =
    RCLike.re (p.mat * (cfc Real.log p.mat - cfc Real.log q.mat)).trace
```

## Corollary 6.6 (thermodynamic form)

Let `ρ = Γ_J(-βH)` and `A(β) = Ψ_J(-βH)`. Then `ρ` is the maximizer of `S_J(p) - β ⟨H, p⟩` on `B` for every real `β`; `-A'(β) = ⟨H, ρ⟩ = U`, `A''(β) = Var_ρ(H) ≥ 0`, `S_J(ρ) = A(β) + βU`. For fixed `β ≠ 0` the map `[H] ↦ ρ` is a diffeomorphism `J / ℝe → B°`; at `β = 0` it is constant.

```lean
-- Variational.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def entropy (p : J) : ℝ := -eta p
```

```lean
-- Thermo.lean
noncomputable def rho (β : ℝ) (H : J) : J := gibbs (-β • H)

noncomputable def variance (ρ H : J) : ℝ := ⟪H ∘ⱼ H, ρ⟫_ℝ - ⟪H, ρ⟫_ℝ ^ 2

noncomputable def massieu (H : J) (β : ℝ) : ℝ := logPart J (-β • H)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem rho_argmax (β : ℝ) (H : J) :
    rho β H ∈ state J ∧ ∀ p ∈ state J,
      entropy p - β * ⟪H, p⟫_ℝ ≤ entropy (rho β H) - β * ⟪H, rho β H⟫_ℝ ∧
      (entropy p - β * ⟪H, p⟫_ℝ = entropy (rho β H) - β * ⟪H, rho β H⟫_ℝ ↔ p = rho β H)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem hasDerivAt_massieu (H : J) (β : ℝ) :
    HasDerivAt (massieu H) (-⟪H, rho β H⟫_ℝ) β

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem hasDerivAt_energy (H : J) (β : ℝ) :
    HasDerivAt (fun β => -⟪H, rho β H⟫_ℝ) (variance (rho β H) H) β

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem massieu_second_deriv (H : J) (β : ℝ) :
    deriv (deriv (massieu H)) β = variance (rho β H) H ∧ 0 ≤ variance (rho β H) H

noncomputable def freeEnergy (H : J) (β : ℝ) : ℝ := -β⁻¹ * massieu H β

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem entropy_rho (H : J) (β : ℝ) :
    entropy (rho β H) = massieu H β + β * ⟪H, rho β H⟫_ℝ ∧
      (β ≠ 0 → freeEnergy H β = ⟪H, rho β H⟫_ℝ - β⁻¹ * entropy (rho β H))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem rho_diffeo :
    (∀ β : ℝ, β ≠ 0 → AnalyticDiffeoOn (rho β) (fun p : J => (-β)⁻¹ • gibbsInv p)
        (J0 J : Set J) (stateO J)) ∧
      (∀ β : ℝ, β ≠ 0 → ∀ H H' : J, rho β H = rho β H' ↔ ∃ a : ℝ, H' = H + a • e) ∧
      ∀ H : J, rho 0 H = (rank J : ℝ)⁻¹ • e
```

## Corollary 6.7 (zero temperature selects exposed-face barycenters)

Let `F^±` be the set of `p ∈ B` with `⟨x, p⟩` equal to the largest, smallest eigenvalue. Then `F⁺ = B ∩ V_1(E_max)`, `F⁻ = B ∩ V_1(E_min)`; `Γ_J(βx) → E_max / m_max` for `β → +∞` and `→ E_min / m_min` for `β → -∞`, and these are the unique entropy maximizers of the faces. If `x ∉ ℝe` the faces are proper and the limits lie on the boundary; if `x ∈ ℝe` both limits are `e/r`. For `ℝⁿ` the positive limit is the uniform distribution on the maximizing coordinates.

```lean
-- Thermo.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def eigMax (x : J) : ℝ := sSup {t | t ∈ spec x}

-- assumes [FiniteDimensional ℝ J]
noncomputable def eigMin (x : J) : ℝ := sInf {t | t ∈ spec x}

-- assumes [FiniteDimensional ℝ J]
noncomputable def specIdem (x : J) (t : ℝ) : J := jfun (fun s => if s = t then 1 else 0) x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem face_max (x : J) :
    (∀ p ∈ state J, ⟪x, p⟫_ℝ ≤ eigMax x) ∧
      {p ∈ state J | ⟪x, p⟫_ℝ = eigMax x} = state J ∩ V 1 (specIdem x (eigMax x))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem face_min (x : J) :
    (∀ p ∈ state J, eigMin x ≤ ⟪x, p⟫_ℝ) ∧
      {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x} = state J ∩ V 1 (specIdem x (eigMin x))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem entropy_face_le {E p : J} (hE : IsIdem E) (hp : p ∈ state J) (h : E ∘ⱼ p = p) :
    entropy p ≤ Real.log (tr E) ∧ (entropy p = Real.log (tr E) ↔ p = (tr E)⁻¹ • E)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem zero_temperature_max (x : J) :
    Tendsto (fun β : ℝ => gibbs (β • x)) atTop
        (𝓝 ((tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x))) ∧
      (tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x) ∈
        {p ∈ state J | ⟪x, p⟫_ℝ = eigMax x} ∧
      ∀ p ∈ {p ∈ state J | ⟪x, p⟫_ℝ = eigMax x},
        entropy p ≤ entropy ((tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x)) ∧
        (entropy p = entropy ((tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x)) ↔
          p = (tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem zero_temperature_min (x : J) :
    Tendsto (fun β : ℝ => gibbs (β • x)) atBot
        (𝓝 ((tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x))) ∧
      (tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x) ∈
        {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x} ∧
      ∀ p ∈ {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x},
        entropy p ≤ entropy ((tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x)) ∧
        (entropy p = entropy ((tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x)) ↔
          p = (tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem zero_temperature_boundary {x : J} (hx : ¬ ∃ a : ℝ, x = a • e) :
    ({p ∈ state J | ⟪x, p⟫_ℝ = eigMax x} ≠ state J ∧
      {p ∈ state J | ⟪x, p⟫_ℝ = eigMin x} ≠ state J) ∧
    (tr (specIdem x (eigMax x)))⁻¹ • specIdem x (eigMax x) ∈ state J \ stateO J ∧
    (tr (specIdem x (eigMin x)))⁻¹ • specIdem x (eigMin x) ∈ state J \ stateO J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem zero_temperature_scalar (a : ℝ) :
    {p ∈ state J | ⟪a • (e : J), p⟫_ℝ = eigMax (a • (e : J))} = state J ∧
      {p ∈ state J | ⟪a • (e : J), p⟫_ℝ = eigMin (a • (e : J))} = state J ∧
      (tr (specIdem (a • (e : J)) (eigMax (a • (e : J)))))⁻¹ •
        specIdem (a • (e : J)) (eigMax (a • (e : J))) = (rank J : ℝ)⁻¹ • e ∧
      (tr (specIdem (a • (e : J)) (eigMin (a • (e : J)))))⁻¹ •
        specIdem (a • (e : J)) (eigMin (a • (e : J))) = (rank J : ℝ)⁻¹ • e

theorem softmax_limit [Nonempty ι] (x : EuclideanSpace ℝ ι) (m : ℝ) (hm : ∀ i, x i ≤ m)
    (hm' : ∃ i, x i = m) (i : ι) :
    Tendsto (fun β : ℝ => softmax (β • x) i) atTop
      (𝓝 (if x i = m then ((univ.filter fun j => x j = m).card : ℝ)⁻¹ else 0))
```

## Proposition 7.1 (equivariance)

`Γ_J(g x) = g Γ_J(x)` for `g ∈ Aut(J)`.

```lean
-- Chart.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem gibbs_equivariant (g : JAut J) (x : J) : gibbs (g.1 x) = g.1 (gibbs x)
```

## Corollary 7.2

`Aut(ℝⁿ) = S_n`, and softmax commutes with permutations. The clause on `Aut(H₃(𝕆))` is the next entry.

```lean
-- Frames.lean
noncomputable def permAut (s : Equiv.Perm ι) : JAut (EuclideanSpace ℝ ι) :=
  ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s).toLinearEquiv, fun x y => by ext i; rfl⟩

noncomputable def permEquivAut : Equiv.Perm ι ≃* JAut (EuclideanSpace ℝ ι) :=
  MulEquiv.ofBijective permHom permHom_bijective

theorem softmax_perm [Nonempty ι] (s : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) :
    softmax ((permAut s).1 x) = (permAut s).1 (softmax x)
```

## Corollary 7.2, the clause on `F₄`

The paper: `Aut(H₃(𝕆)) = F₄` is a compact simple Lie group of dimension 52 that acts transitively on the frames. In Lean the set of the automorphisms, as operators on `H₃(𝕆)`, is compact and connected; the operators `X` with `exp(tX) ∈ Aut(H₃(𝕆))` for all `t` are the derivations; the derivations have dimension 52; and the group is transitive on the frames. That it is a simple Lie group of type `F₄` is not formalized. `IsSimple.isConnected_aut` gives the connectedness for every simple algebra in which the stabilizer of one frame is connected.

```lean
-- AutConnected.lean
-- assumes [FiniteDimensional ℝ J]
def autComp : Set (J →L[ℝ] J) := connectedComponentIn (Set.range (JAut.clm (J := J))) 1

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem IsSimple.isConnected_aut (h : IsSimple J) (F : Frame J ι)
    (hF : IsPreconnected F.stabSet) : IsConnected (Set.range (JAut.clm (J := J)))

theorem Albert.finrank_Der : finrank ℝ (Der Albert) = 52

theorem Albert.isConnected_aut : IsConnected (Set.range (JAut.clm (J := Albert)))

theorem Albert.aut_structure :
    IsCompact (Set.range (JAut.clm (J := Albert))) ∧
      IsConnected (Set.range (JAut.clm (J := Albert))) ∧
      (∀ X : Albert →ₗ[ℝ] Albert, X ∈ Der Albert ↔ ∀ t : ℝ, expE (t • X) ∈ autGroup Albert) ∧
      finrank ℝ (Der Albert) = 52 ∧ FrameTransitive Albert
```

## Theorem 7.3 (frame tangents are the off-diagonal Peirce blocks)

The tangent space of the space of frames at `c` is `⨁_{i<j} J_ij`, of dimension `∑ d_ij = dim J - r`; for a frame-transitive algebra the space of frames is one orbit, of dimension `r(r-1)/2 · d`. On the simple-spectrum locus the frame is unique, `(λ, c) ↦ ∑ λ_k c_k` is a diffeomorphism onto that locus, and `dim B° = (r - 1) + (dim J - r)`. In Lean the tangent space is the set `frameVel F` of the velocities of curves of frames through `F`, and the diffeomorphism is stated as a bijection whose inverse is real-analytic, with the formula for the velocities.

```lean
-- Frames.lean
def frameVel (F : Frame J ι) : Set (ι → J) :=
  {v | ∃ γ : ℝ → Frame J ι, γ 0 = F ∧ ∀ i, HasDerivAt (fun t => (γ t).c i) (v i) 0}

noncomputable def Frame.tanDer (F : Frame J ι) (z : F.Blocks) : J →ₗ[ℝ] J :=
  ∑ p : Pair ι, frameDer (z p : J) (F.c p.1.1)

noncomputable def Frame.tangent (F : Frame J ι) : F.Blocks →ₗ[ℝ] (ι → J) where
  toFun z k := ∑ p : Pair ι,
    ((if k = p.1.1 then (1 : ℝ) else 0) - if k = p.1.2 then 1 else 0) • (z p : J)
  map_add' z w := by
    funext k; simp only [Pi.add_apply, Submodule.coe_add, smul_add, sum_add_distrib]
  map_smul' t z := by
    funext k
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun p _ => smul_comm _ _ _

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem frameVel_eq (F : Frame J ι) :
    frameVel F = LinearMap.range F.tangent ∧
      ∀ z : F.Blocks, ∀ k, HasDerivAt
        (fun t => (F.map (expGroup (F.tanDer_mem z) t)).c k) (F.tangent z k) 0

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem finrank_frameVel (F : Frame J ι) :
    finrank ℝ (LinearMap.range F.tangent) = ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) ∧
      finrank ℝ (LinearMap.range F.tangent) = finrank ℝ J - rank J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem finrank_frameVel_transitive (h : FrameTransitive J) (F : Frame J ι) {k l : ι}
    (hkl : k ≠ l) : (∀ G : Frame J ι, ∃ g : JAut J, F.map g = G) ∧
      finrank ℝ (LinearMap.range F.tangent) = (rank J).choose 2 * finrank ℝ (F.blk k l)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem simple_spectrum_bijOn :
    Set.BijOn (fun q : (Fin (rank J) → ℝ) × Frame J (Fin (rank J)) => q.2.diag q.1)
      {q | StrictAnti q.1} {x : J | (spec x).Nodup}

theorem hasDerivAt_eval {a : ι → ℝ} {F : Frame J ι} {lam : ℝ → ι → ℝ} {γ : ℝ → Frame J ι}
    {lam' : ι → ℝ} {z : F.Blocks} (h0 : lam 0 = a) (hγ : γ 0 = F) (hl : HasDerivAt lam lam' 0)
    (hz : ∀ k, HasDerivAt (fun t => (γ t).c k) (F.tangent z k) 0) :
    HasDerivAt (fun t => (γ t).diag (lam t)) (F.evalVel a (lam', z)) 0

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem simple_spectrum_analytic {n : ℕ} (F : Frame J (Fin n)) {a : Fin n → ℝ}
    (ha : StrictAnti a) :
    ∃ (lam : J → Fin n → ℝ) (c : J → Fin n → J),
      AnalyticAt ℝ lam (F.diag a) ∧ AnalyticAt ℝ c (F.diag a) ∧
      lam (F.diag a) = a ∧ c (F.diag a) = F.c ∧
      ∀ᶠ x in 𝓝 (F.diag a), StrictAnti (lam x) ∧
        ∃ G : Frame J (Fin n), G.c = c x ∧ x = G.diag (lam x)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem finrank_J0 [Nontrivial J] : finrank ℝ (J0 J) = finrank ℝ J - 1 ∧
    finrank ℝ J - 1 = (rank J - 1) + (finrank ℝ J - rank J) ∧ rank J ≤ finrank ℝ J
```

## Theorem 7.4 (the simplicial carrier is the unique frameless carrier)

Equivalent: (a) the frame tangents vanish; (b) `dim J = r`; (c) `J_ij = 0` for all `i < j`, for any and hence every frame; (d) `V_{1/2}(c) = 0` for every primitive idempotent `c`; (e) `J ≅ ℝ^r`. In that case `Γ_J` is ordinary softmax. `ℝ^r` has the `r!` orderings of the standard frame as its ordered frames.

```lean
-- Frameless.lean
-- assumes [FiniteDimensional ℝ J]
def IsSimplicial : Prop :=
  ∃ φ : J ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (rank J)), ∀ x y, φ (x ∘ⱼ y) = φ x ∘ⱼ φ y

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem frameless_iff : List.TFAE [
    ∀ F : Frame J (Fin (rank J)), frameVel F = {0},
    finrank ℝ J = rank J,
    ∀ (F : Frame J (Fin (rank J))) (i j : Fin (rank J)), i ≠ j → F.blk i j = ⊥,
    ∃ F : Frame J (Fin (rank J)), ∀ i j : Fin (rank J), i ≠ j → F.blk i j = ⊥,
    ∀ c : J, IsPrim c → V (1 / 2) c = ⊥,
    IsSimplicial J]

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem frameless_softmax [Nontrivial J] :
    (∀ φ : J ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (rank J)), (∀ x y, φ (x ∘ⱼ y) = φ x ∘ⱼ φ y) →
      ∀ x, φ (gibbs x) = softmax (φ x)) ∧
      (finrank ℝ (J0 J) = rank J - 1 ↔ IsSimplicial J)

theorem frames_of_eucl [DecidableEq ι] :
    Nat.card (Frame (EuclideanSpace ℝ ι) ι) = (Fintype.card ι).factorial ∧
      ∀ F : Frame (EuclideanSpace ℝ ι) ι,
        Set.range F.c = Set.range (stdFrame (ι := ι)).c
```

## Proposition 7.5 (extreme points)

For `r ≥ 2` the extreme points of `B` are the primitive idempotents, they lie on the boundary of the cone, and the tangent space of the set of primitive idempotents at `c` is `V_{1/2}(c)`. For simple `J` they form a single compact orbit of dimension `(r-1) d`, for `ℝ^r` a single `S_r`-orbit, and in general a union of orbits indexed by the isomorphism classes of the simple ideals.

```lean
-- Frameless.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem extremePoints_state : (state J).extremePoints ℝ = {c | IsPrim c}

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem prim_mem_frontier (hr : 2 ≤ rank J) {c : J} (hc : IsPrim c) : c ∈ frontier (ocone J)

def primVel (c : J) : Set J :=
  {v | ∃ γ : ℝ → J, (∀ t, IsPrim (γ t)) ∧ γ 0 = c ∧ HasDerivAt γ v 0}

-- assumes [FiniteDimensional ℝ J]
theorem primVel_eq {c : J} (hc : IsPrim c) : primVel c = V (1 / 2) c

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem isCompact_prim : IsCompact {c : J | IsPrim c}

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem FrameTransitive.prim_orbit (h : FrameTransitive J) {c d : J} (hc : IsPrim c)
    (hd : IsPrim d) : ∃ g : JAut J, g.1 c = d

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem FrameTransitive.finrank_half (h : FrameTransitive J) (F : Frame J ι) {k l : ι}
    (hkl : k ≠ l) {c : J} (hc : IsPrim c) :
    finrank ℝ (V (1 / 2) c) = (rank J - 1) * finrank ℝ (F.blk k l)

theorem eucl_prim_orbit [DecidableEq ι] :
    {c : EuclideanSpace ℝ ι | IsPrim c} = Set.range (stdFrame (ι := ι)).c ∧
      ∀ i j : ι, ∃ s : Equiv.Perm ι,
        (permAut s).1 ((stdFrame (ι := ι)).c i) = (stdFrame (ι := ι)).c j
```

```lean
-- Isotypic.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem prim_orbits {κ : Type*} [Fintype κ] (D : SimpleDecomp J κ) :
    (∀ c : J, IsPrim c → ∃! a, D.z a ∘ⱼ c = c) ∧ (∀ a, ∃ c : J, IsPrim c ∧ D.z a ∘ⱼ c = c) ∧
      ∀ (c d : J) (a b : κ), IsPrim c → IsPrim d → D.z a ∘ⱼ c = c → D.z b ∘ⱼ d = d →
        ((∃ g : JAut J, g.1 c = d) ↔
          Nonempty (JIso (Face (D.central a).idem) (Face (D.central b).idem)))
```

## Proposition 7.6 (invariant polynomials)

If `J` is frame-transitive, restriction to the diagonal of a fixed frame is an isomorphism `ℝ[J]^{Aut(J)} ≅ ℝ[λ_1, …, λ_r]^{S_r}`.

```lean
-- Invariants.lean
def polyFun : Subalgebra ℝ (J → ℝ) := Algebra.adjoin ℝ {f | ∃ l : J →ₗ[ℝ] ℝ, f = l}

def invPoly : Subalgebra ℝ (J → ℝ) where
  carrier := {f | f ∈ polyFun J ∧ ∀ (g : JAut J) x, f (g.1 x) = f x}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun g x => by
    rw [Pi.mul_apply, Pi.mul_apply, ha.2, hb.2]⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun g x => by
    rw [Pi.add_apply, Pi.add_apply, ha.2, hb.2]⟩
  algebraMap_mem' t := ⟨Subalgebra.algebraMap_mem _ t, fun _ _ => rfl⟩

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem invariant_polynomials (h : FrameTransitive J) (F : Frame J ι) :
    ∃ Φ : invPoly J ≃ₐ[ℝ] symmetricSubalgebra ι ℝ,
      (∀ (f : invPoly J) a, eval a (Φ f : MvPolynomial ι ℝ) = (f : J → ℝ) (F.diag a)) ∧
      ∀ (f : invPoly J) (G : Frame J ι) a,
        (f : J → ℝ) (G.diag a) = eval a (Φ f : MvPolynomial ι ℝ)
```

## Example 7.1 (the restriction is necessary)

On `J = ℝ ⊕ Sym₂(ℝ)`, of rank 3 and dimension 4, the elements `x = (0, diag(1, 2))` and `y = (1, diag(0, 2))` both have the eigenvalues `0, 1, 2`. But `P(a, A) = a` is `Aut(J)`-invariant and `P(x) = 0 ≠ 1 = P(y)`, so no automorphism carries `x` to `y`. The second Lean theorem says that such a pair exists on every carrier that is not frame-transitive.

```lean
-- ReducibleExample.lean
def Summand : Bool → Type
  | false => ℝ
  | true => Herm (Fin 2) ℝ

abbrev RealSym : Type := PiLp 2 Summand

def RealSym.mk (a : ℝ) (A : Herm (Fin 2) ℝ) : RealSym :=
  WithLp.toLp 2 fun b => match b with | false => a | true => A

def RealSym.scalar (x : RealSym) : ℝ := x false

noncomputable def RealSym.x₀ : RealSym := mk 0 (Herm.diagonal ![1, 2])

noncomputable def RealSym.y₀ : RealSym := mk 1 (Herm.diagonal ![0, 2])

theorem RealSym.spectrum_not_complete :
    rank RealSym = 3 ∧ finrank ℝ RealSym = 4 ∧ spec x₀ = {0, 1, 2} ∧ spec y₀ = {0, 1, 2} ∧
      scalar ∈ invPoly RealSym ∧ scalar x₀ = 0 ∧ scalar y₀ = 1 ∧
      (∀ g : JAut RealSym, g.1 x₀ ≠ y₀) ∧ (¬ ∃ f : Multiset ℝ → ℝ, ∀ x, scalar x = f (spec x)) ∧
      ¬ FrameTransitive RealSym
```

```lean
-- Carriers.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem frameTransitive_iff_orbits :
    FrameTransitive J ↔ ∀ x y : J, spec x = spec y → ∃ g : JAut J, g.1 x = y
```

## Proposition 7.7 (invariants of an arbitrary carrier)

Write `J ≅ ⨁_a K_a^{⊕ m_a}` with pairwise nonisomorphic simple `K_a`. Then `Aut(J) ≅ ∏_a (Aut(K_a) ≀ S_{m_a})`, two elements lie in the same orbit iff for every `a` the multisets of the component spectra `spec x_{a,1}, …, spec x_{a,m_a}` agree, and `ℝ[J]^{Aut(J)} ≅ ⨂_a (ℝ[λ^{(1)}]^{S_{r_a}} ⊗ ⋯ ⊗ ℝ[λ^{(m_a)}]^{S_{r_a}})^{S_{m_a}}`, `r_a = rank K_a`. In Lean the right side is the algebra `multisym m K` of the polynomials in all the variables that do not change under the permutations inside the blocks and of the blocks of one family.

```lean
-- Ideals.lean
def JIso : Type _ := {φ : J ≃ₗ[ℝ] K // ∀ x y, φ (x ∘ⱼ y) = φ x ∘ⱼ φ y}

theorem JIso.exists_equiv (hK : ∀ a, IsSimple (K a)) (hK' : ∀ a, IsSimple (K' a))
    (φ : JIso (PiLp 2 K) (PiLp 2 K')) :
    ∃ (τ : κ ≃ κ') (f : ∀ p, JIso (K p) (K' (τ p))), φ = JIso.piCongr τ f
```

```lean
-- Isotypic.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem exists_isotypic : ∃ (s : ℕ) (m : Fin s → ℕ) (z : Fin s → J)
    (hz : ∀ a, IsCentralIdem (z a)), (∀ a, 0 < m a) ∧ (∀ a, IsSimple (Face (hz a).idem)) ∧
      (∀ a b, Nonempty (JIso (Face (hz a).idem) (Face (hz b).idem)) → a = b) ∧
      Nonempty (JIso J (PiLp 2 fun p : Σ a, Fin (m a) => Face (hz p.1).idem))
```

```lean
-- Multisymmetric.lean
abbrev IsoSum : Type _ := PiLp 2 fun p : Σ a, Fin (m a) => K p.1

abbrev WreathProd : Type _ :=
  ∀ a, (Fin (m a) → JAut (K a)) ⋊[mulAutArrow] Equiv.Perm (Fin (m a))

theorem isotypic_aut (φ : JIso J (IsoSum m K)) (hK : ∀ a, IsSimple (K a))
    (hne : ∀ a b, Nonempty (JIso (K a) (K b)) → a = b) :
    ∃ Θ : WreathProd m K ≃* JAut J, ∀ w x a i,
      φ.1 ((Θ w).1 x) ⟨a, i⟩ = ((w a).left i).1 (φ.1 x ⟨a, (w a).right⁻¹ i⟩)

-- assumes [∀ (a : α), FiniteDimensional ℝ (K a)]; [∀ (a : α), TraceForm (K a)]
theorem isotypic_orbit (φ : JIso J (IsoSum m K)) (hK : ∀ a, IsSimple (K a))
    (hne : ∀ a b, Nonempty (JIso (K a) (K b)) → a = b) (x y : J) :
    (∃ g : JAut J, g.1 x = y) ↔
      ∀ a, (univ : Finset (Fin (m a))).val.map (fun i => spec (φ.1 x ⟨a, i⟩)) =
        (univ : Finset (Fin (m a))).val.map fun i => spec (φ.1 y ⟨a, i⟩)

-- assumes [∀ (a : α), FiniteDimensional ℝ (K a)]
abbrev EigIdx : Type _ := Σ p : Σ a, Fin (m a), Fin (rank (K p.1))

-- assumes [∀ (a : α), FiniteDimensional ℝ (K a)]
def blockPerm (σ : ∀ a, Equiv.Perm (Fin (m a)))
    (ρ : ∀ p : Σ a, Fin (m a), Equiv.Perm (Fin (rank (K p.1)))) : Equiv.Perm (EigIdx m K) where
  toFun q := ⟨⟨q.1.1, σ q.1.1 q.1.2⟩, ρ q.1 q.2⟩
  invFun q := ⟨⟨q.1.1, (σ q.1.1).symm q.1.2⟩, (ρ ⟨q.1.1, (σ q.1.1).symm q.1.2⟩).symm q.2⟩
  left_inv := by
    rintro ⟨⟨a, i⟩, k⟩
    have h : ∀ j, j = i →
        (⟨⟨a, j⟩, (ρ ⟨a, j⟩).symm (ρ ⟨a, i⟩ k)⟩ : EigIdx m K) = ⟨⟨a, i⟩, k⟩ := by
      rintro _ rfl; rw [Equiv.symm_apply_apply]
    exact h _ ((σ a).symm_apply_apply i)
  right_inv := by rintro ⟨⟨a, i⟩, k⟩; simp

-- assumes [∀ (a : α), FiniteDimensional ℝ (K a)]
noncomputable def multisym : Subalgebra ℝ (MvPolynomial (EigIdx m K) ℝ) where
  carrier := {p | ∀ σ ρ, rename (blockPerm σ ρ) p = p}
  mul_mem' ha hb σ ρ := by rw [map_mul, ha, hb]
  add_mem' ha hb σ ρ := by rw [map_add, ha, hb]
  algebraMap_mem' t σ ρ := by rw [MvPolynomial.algebraMap_eq, rename_C]

-- assumes [∀ (a : α), FiniteDimensional ℝ (K a)]; [∀ (a : α), TraceForm (K a)]
theorem isotypic_invariants (φ : JIso J (IsoSum m K)) (hK : ∀ a, IsSimple (K a))
    (hne : ∀ a b, Nonempty (JIso (K a) (K b)) → a = b) :
    ∃ Φ : invPoly J ≃ₐ[ℝ] multisym m K, ∀ (f : invPoly J) (x : J) (b : EigIdx m K → ℝ),
      (∀ p, spec (φ.1 x p) = (univ : Finset (Fin (rank (K p.1)))).val.map fun k => b ⟨p, k⟩) →
        (f : J → ℝ) x = eval b (Φ f : MvPolynomial (EigIdx m K) ℝ)
```

## Proposition 7.8 (what the weights determine)

`λ_i = log w_i + (tr x - ∑ log w_j)/r`; the weights are the eigenvalues of `Γ_J(x)`, they determine the spectrum of the class of `x` modulo `ℝe`, and with `tr x` the spectrum of `x`. For frame-transitive `J` the spectra classify the orbits.

```lean
-- Chart.lean
noncomputable def weights (a : ι → ℝ) (i : ι) : ℝ := Real.exp (a i) / ∑ l, Real.exp (a l)

-- assumes [TraceForm J]
theorem eigenvalue_eq [Nonempty ι] (F : Frame J ι) (a : ι → ℝ) (i : ι) :
    a i = Real.log (weights a i) +
      (tr (F.diag a) - ∑ j, Real.log (weights a j)) / Fintype.card ι

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem spec_gibbs (F : Frame J ι) (a : ι → ℝ) :
    spec (gibbs (F.diag a)) = (univ : Finset ι).val.map (weights a)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem spec_gibbs_eq_iff (x y : J) :
    spec (gibbs x) = spec (gibbs y) ↔ ∃ t : ℝ, spec y = (spec x).map (· + t)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem spec_eq_iff (x y : J) :
    spec x = spec y ↔ spec (gibbs x) = spec (gibbs y) ∧ tr x = tr y
```

```lean
-- Invariants.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem FrameTransitive.spec_eq_iff_orbit (h : FrameTransitive J) (x y : J) :
    spec x = spec y ↔ ∃ g : JAut J, g.1 x = y
```

## Proposition 7.9 (relative frames contribute tuple invariants)

`⟨gp, gq⟩ = ⟨p, q⟩` for `g ∈ Aut(J)`, and `⟨p, q⟩` is not determined by the two spectra: if two weights `α > β` of `p` are exchanged in `q'`, then `q = p` and `q'` have the same spectrum and `⟨p, q⟩ - ⟨p, q'⟩ = (α - β)²`.

```lean
-- Chart.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem tuple_invariant [DecidableEq ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) {a : ι → ℝ}
    (ha : ∀ k, 0 < a k) (hs : ∑ k, a k = 1) (h : a j < a i) :
    (∀ (g : JAut J) (p q : J), ⟪g.1 p, g.1 q⟫_ℝ = ⟪p, q⟫_ℝ) ∧
      F.diag a ∈ stateO J ∧ F.diag (a ∘ Equiv.swap i j) ∈ stateO J ∧
      spec (F.diag (a ∘ Equiv.swap i j)) = spec (F.diag a) ∧
      ⟪F.diag a, F.diag a⟫_ℝ - ⟪F.diag a, F.diag (a ∘ Equiv.swap i j)⟫_ℝ = (a i - a j) ^ 2 ∧
      0 < (a i - a j) ^ 2
```

## Theorem 7.10 (the Gibbs differential)

Let `θ_a` be the distinct eigenvalues of `x`, `E_a` their spectral idempotents, `m_a = tr E_a`, `Z = ∑ m_a e^{θ_a}`, `w_a = e^{θ_a}/Z`. Then `Γ_J(x) = ∑ w_a E_a` and, for `h = ∑ h_aa + ∑_{a<b} h_ab` in the coarse Peirce decomposition, `DΓ_J(x)[h] = ∑ w_a h_aa + ∑_{a<b} ℒ(w_a, w_b) h_ab - p ∑ w_a tr h_aa` (14), with the logarithmic mean `ℒ`. At simple spectrum this is (15), with `(w_i - w_j)/(λ_i - λ_j) = ℒ(w_i, w_j)`.

```lean
-- LogMean.lean
noncomputable def Lm (u v : ℝ) : ℝ := if u = v then u else (u - v) / (Real.log u - Real.log v)

theorem continuousOn_Lm :
    ContinuousOn (fun q : ℝ × ℝ => Lm q.1 q.2) {q | 0 < q.1 ∧ 0 < q.2}
```

```lean
-- Differential.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def eigs (x : J) : Finset ℝ := (spec x).toFinset

-- assumes [FiniteDimensional ℝ J]
noncomputable def eigPairs (x : J) : Finset (ℝ × ℝ) := (eigs x ×ˢ eigs x).filter fun q => q.1 < q.2

-- assumes [FiniteDimensional ℝ J]
noncomputable def eigWeight (x : J) (t : ℝ) : ℝ :=
  Real.exp t / ∑ s ∈ eigs x, tr (specIdem x s) * Real.exp s

-- assumes [FiniteDimensional ℝ J]
noncomputable def coarseDiag (x : J) (t : ℝ) (h : J) : J := P (specIdem x t) h

-- assumes [FiniteDimensional ℝ J]
noncomputable def coarseOff (x : J) (t s : ℝ) (h : J) : J :=
  (4 : ℝ) • (specIdem x t ∘ⱼ (specIdem x s ∘ⱼ h))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem coarse_decomp (x h : J) :
    h = ∑ t ∈ eigs x, coarseDiag x t h + ∑ q ∈ eigPairs x, coarseOff x q.1 q.2 h

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem coarse_unique (x : J) (hd : ℝ → J) (ho : ℝ → ℝ → J)
    (h1 : ∀ t ∈ eigs x, hd t ∈ V 1 (specIdem x t))
    (h2 : ∀ q ∈ eigPairs x, ho q.1 q.2 ∈ V (1 / 2) (specIdem x q.1) ⊓ V (1 / 2) (specIdem x q.2)) :
    let h := ∑ t ∈ eigs x, hd t + ∑ q ∈ eigPairs x, ho q.1 q.2
    (∀ t ∈ eigs x, coarseDiag x t h = hd t) ∧
      ∀ q ∈ eigPairs x, coarseOff x q.1 q.2 h = ho q.1 q.2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem gibbs_eq_eigWeight (x : J) :
    gibbs x = ∑ t ∈ eigs x, eigWeight x t • specIdem x t ∧
      ∑ s ∈ eigs x, tr (specIdem x s) * Real.exp s = tr (jexp x)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem fderiv_gibbs_coarse (x h : J) :
    fderiv ℝ gibbs x h =
      ∑ t ∈ eigs x, eigWeight x t • coarseDiag x t h +
        ∑ q ∈ eigPairs x, Lm (eigWeight x q.1) (eigWeight x q.2) • coarseOff x q.1 q.2 h -
        (∑ t ∈ eigs x, eigWeight x t * tr (coarseDiag x t h)) • gibbs x

theorem divided_difference [Nonempty ι] (a : ι → ℝ) {i j : ι} (h : a i ≠ a j) :
    (weights a i - weights a j) / (a i - a j) = Lm (weights a i) (weights a j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem fderiv_gibbs_simple (F : Frame J ι) {a : ι → ℝ} (ha : Function.Injective a) (h : J) :
    fderiv ℝ gibbs (F.diag a) h =
      ∑ i, (weights a i * (⟪h, F.c i⟫_ℝ - ∑ k, weights a k * ⟪h, F.c k⟫_ℝ)) • F.c i +
        ∑ p : Pair ι, ((weights a p.1.1 - weights a p.1.2) / (a p.1.1 - a p.1.2)) •
          F.proj p.1.1 p.1.2 h ∧
      ∀ i j, i ≠ j → (weights a i - weights a j) / (a i - a j) =
        (weights a i - weights a j) / (Real.log (weights a i) - Real.log (weights a j)) ∧
        (weights a i - weights a j) / (a i - a j) = Lm (weights a i) (weights a j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem fderiv_gibbs_mult (F : Frame J ι) (a : ι → ℝ) (h : J) :
    fderiv ℝ gibbs (F.diag a) h =
      F.mult (lmw a) h - ⟪gibbs (F.diag a), h⟫_ℝ • gibbs (F.diag a)
```

## Corollary 7.11 (the Hessian metric)

`g_x(h, k) = ⟨h, DΓ_J(x)[k]⟩ = ∇²Ψ_J(x)[h, k]` has the two block formulas, it is positive semidefinite with kernel `ℝe` at every `x`, and it is a real-analytic Riemannian metric on `J₀`.

```lean
-- Differential.lean
noncomputable def gibbsForm (x h k : J) : ℝ := ⟪h, fderiv ℝ gibbs x k⟫_ℝ

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbsForm_eq_hessian (x h k : J) :
    gibbsForm x h k = fderiv ℝ (fderiv ℝ (logPart J)) x k h

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbsForm_symm (x h k : J) : gibbsForm x h k = gibbsForm x k h

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbsForm_simple [LinearOrder ι] (F : Frame J ι) (a : ι → ℝ) (h : J) :
    gibbsForm (F.diag a) h h =
      ∑ i, weights a i * ⟪h, F.c i⟫_ℝ ^ 2 - (∑ i, weights a i * ⟪h, F.c i⟫_ℝ) ^ 2 +
        ∑ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) * ‖F.proj p.1.1 p.1.2 h‖ ^ 2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbsForm_coarse (x h : J) :
    gibbsForm x h h =
      ∑ t ∈ eigs x, eigWeight x t * ‖coarseDiag x t h‖ ^ 2 -
        (∑ t ∈ eigs x, eigWeight x t * tr (coarseDiag x t h)) ^ 2 +
        ∑ q ∈ eigPairs x, Lm (eigWeight x q.1) (eigWeight x q.2) * ‖coarseOff x q.1 q.2 h‖ ^ 2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbsForm_nonneg (x h : J) :
    0 ≤ gibbsForm x h h ∧ (gibbsForm x h h = 0 ↔ ∃ t : ℝ, h = t • e)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbsForm_metric :
    (∀ x : J, AnalyticAt ℝ (fun x : J => fderiv ℝ gibbs x) x) ∧
      ∀ x : J, ∀ h ∈ J0 J, h ≠ 0 → 0 < gibbsForm x h h
```

## Corollary 7.12 (Jacobian of the Gibbs chart)

`det(DΓ_J(x)|_{J₀}) = r (∏ w_i) ∏_{i<j} ℒ(w_i, w_j)^{d_ij}` (16); for a simple carrier `= r N(Γ_J(x)) ∏ ℒ(w_i, w_j)^d`; and `det ∇²Ψ_J(x)|_{J₀} = r Z^{-n} e^{tr x} ∏ ((e^{λ_i} - e^{λ_j})/(λ_i - λ_j))^{d_ij}` (17). The Hessian of `η_J` restricted to `B°` has at `p = Γ_J(x)` the reciprocal determinant. For the Albert algebra the value is `3 w_1 w_2 w_3 [ℒ(w_1,w_2) ℒ(w_1,w_3) ℒ(w_2,w_3)]⁸`. The Lean statements hold at every spectrum.

```lean
-- Jacobian.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
noncomputable def gibbsDeriv0 (x : J) : J0 J →ₗ[ℝ] J0 J :=
  (fderiv ℝ gibbs x).toLinearMap.restrict fun h _ => mem_J0.2 (tr_fderiv_gibbs x h)

-- assumes [FiniteDimensional ℝ J]
noncomputable def jdet (x : J) : ℝ := (spec x).prod

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbs_jacobian (F : Frame J ι) (a : ι → ℝ) :
    LinearMap.det (gibbsDeriv0 (F.diag a)) =
      rank J * (∏ i, weights a i) *
        ∏ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbs_jacobian_simple (h : FrameTransitive J) (F : Frame J ι) (a : ι → ℝ) {k l : ι}
    (hkl : k ≠ l) :
    LinearMap.det (gibbsDeriv0 (F.diag a)) =
      rank J * jdet (gibbs (F.diag a)) *
        ∏ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) ^ finrank ℝ (F.blk k l)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbs_jacobian_alt (F : Frame J ι) (a : ι → ℝ) :
    LinearMap.det (gibbsDeriv0 (F.diag a)) =
      rank J * ((∑ i, Real.exp (a i)) ^ finrank ℝ J)⁻¹ * Real.exp (tr (F.diag a)) *
        ∏ p : Pair ι, ddExp (a p.1.1) (a p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem det_hessian_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (J0 J)) (x : J) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (logPart J)) x (b j : J) (b i : J)) =
      LinearMap.det (gibbsDeriv0 x)

-- assumes [FiniteDimensional ℝ J]
noncomputable def etaOn (p : J) (v : J0 J) : ℝ := eta (p + v)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem hasFDerivAt_etaOn {p : J} (hp : p ∈ stateO J) :
    HasFDerivAt (etaOn p) ((innerSL ℝ (gibbsInv p)).comp (J0 J).subtypeL) 0

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem hessian_etaOn {p : J} (hp : p ∈ stateO J) (v w : J0 J) :
    fderiv ℝ (fderiv ℝ (etaOn p)) 0 w v = ⟪fderiv ℝ gibbsInv p (w : J), (v : J)⟫_ℝ

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem gibbs_jacobian_dual [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (J0 J)) (F : Frame J ι) {μ : ι → ℝ} (hp : F.diag μ ∈ stateO J) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (etaOn (F.diag μ))) 0 (b j) (b i)) =
        (LinearMap.det (gibbsDeriv0 (gibbsInv (F.diag μ))))⁻¹ ∧
      LinearMap.det (gibbsDeriv0 (gibbsInv (F.diag μ))) =
        rank J * (∏ i, μ i) *
          ∏ p : Pair ι, Lm (μ p.1.1) (μ p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2)
```

```lean
-- Carriers.lean
theorem Albert.jacobian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (J0 Albert)) (a : Fin 3 → ℝ) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (logPart Albert)) (F.diag a) (b j : Albert)
      (b i : Albert)) =
      3 * (weights a 0 * weights a 1 * weights a 2) *
        (Lm (weights a 0) (weights a 1) * Lm (weights a 0) (weights a 2) *
          Lm (weights a 1) (weights a 2)) ^ 8
```

## Corollary 7.13 (the Gibbs Monge–Ampère equation)

Let `φ_J = r Ψ_J|_{J₀} - n log r`. At every `x ∈ J₀`, `det ∇²φ_J(x) = e^{-φ_J(x)} 𝔰_J(w)` with `𝔰_J(w) = ∏_{i<j} ℒ(w_i, w_j)^{d_ij}` (18). `0 < 𝔰_J ≤ 2^{-(n-r)}`, `𝔰_J = r^{-(n-r)}` at the barycenter, which for simple `J` is the unique maximizer, and `𝔰_J ≡ 1` iff `J ≅ ℝ^r`.

```lean
-- MongeAmpere.lean
noncomputable def source (F : Frame J ι) (w : ι → ℝ) : ℝ :=
  ∏ p : Pair ι, Lm (w p.1.1) (w p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2)

-- assumes [FiniteDimensional ℝ J]
noncomputable def potential (x : J0 J) : ℝ :=
  rank J * logPart J (x : J) - finrank ℝ J * Real.log (rank J)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem monge_ampere {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ (J0 J))
    (F : Frame J ι) {a : ι → ℝ} {x : J0 J} (hx : (x : J) = F.diag a) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (potential J)) x (b j) (b i)) =
      Real.exp (-potential J x) * source F (weights a)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem source_le (F : Frame J ι) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) :
    source F w ≤ (1 / 2) ^ (finrank ℝ J - rank J)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem source_barycenter (F : Frame J ι) :
    (source F fun _ => 1 / (rank J : ℝ)) = (1 / rank J) ^ (finrank ℝ J - rank J)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem source_simple (h : IsSimple J) (F : Frame J ι) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) :
    source F w ≤ (1 / rank J) ^ (finrank ℝ J - rank J) ∧
      (source F w = (1 / rank J) ^ (finrank ℝ J - rank J) ↔ ∀ i, w i = 1 / rank J)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem source_eq_one_iff (F : Frame J ι) :
    (∀ a : ι → ℝ, source F (weights a) = 1) ↔ IsSimplicial J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem monge_ampere_free (h : IsSimplicial J) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (J0 J)) (x : J0 J) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (potential J)) x (b j) (b i)) =
      Real.exp (-potential J x)
```

```lean
-- Carriers.lean
theorem Albert.source_eq (w : Fin 3 → ℝ) :
    source F w = (Lm (w 0) (w 1) * Lm (w 0) (w 2) * Lm (w 1) (w 2)) ^ 8
```

## Proposition 7.14 (direct-sum factorization of the source)

For `J = ⨁ K_a`, `K_a` simple, `r_a = rank K_a`, `f_a = dim K_a - r_a`, `w_{a,i} = α_a v_{a,i}`: `𝔰_J(w) = ∏ α_a^{f_a} 𝔰_{K_a}(v_a)` (19). With `F = ∑ f_a`, `sup 𝔰_J = ∏_{f_a > 0} (f_a / (F r_a))^{f_a}` (20). If every `f_a > 0` it is attained exactly at `w_{a,i} = f_a / (F r_a)`; if some but not all `f_a` vanish it is approached only on the boundary, where the mass of every factor with `f_a = 0` tends to zero; if `F = 0`, then `J ≅ ℝ^r` and `𝔰_J ≡ 1`. Every `J` is isomorphic to such a sum, every frame of the sum is a union of frames of the factors, and an isomorphism does not change the source.

```lean
-- SourceSum.lean
theorem Frame.exists_sum {ι' : Type*} [Fintype ι'] (G : Frame (PiLp 2 K) ι') :
    ∃ (t : ι' → κ) (F : ∀ a, Frame (K a) {i // t i = a}),
      ∀ i, G.c i = single (t i) ((F (t i)).c ⟨i, rfl⟩)

theorem source_mapIso {J K ι : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordan J] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [EuclideanJordan K]
    [Fintype ι] [LinearOrder ι] (F : Frame J ι) (φ : JIso J K) (w : ι → ℝ) :
    source (F.mapIso φ) w = source F w

-- assumes [∀ (a : κ), FiniteDimensional ℝ (K a)]; [∀ (a : κ), TraceForm (K a)]
theorem source_factor (F : ∀ a, Frame (K a) (ι a)) {α : κ → ℝ} {v : ∀ a, ι a → ℝ}
    (hα : ∀ a, 0 < α a) (hv : ∀ a i, 0 < v a i) :
    source (Frame.sum F) (fun x => α x.1 * v x.1 x.2) =
      ∏ a, α a ^ (finrank ℝ (K a) - rank (K a)) * source (F a) (v a)

noncomputable def frameDim (K : κ → Type*) [∀ a, NormedAddCommGroup (K a)]
    [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)]
    [∀ a, FiniteDimensional ℝ (K a)] : ℕ := ∑ a, (finrank ℝ (K a) - rank (K a))

noncomputable def sourceSup (K : κ → Type*) [∀ a, NormedAddCommGroup (K a)]
    [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)]
    [∀ a, FiniteDimensional ℝ (K a)] : ℝ :=
  ∏ a with 0 < finrank ℝ (K a) - rank (K a),
    (((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) / (frameDim K * rank (K a))) ^
      (finrank ℝ (K a) - rank (K a))

-- assumes [∀ (a : κ), FiniteDimensional ℝ (K a)]; [∀ (a : κ), TraceForm (K a)]
theorem source_sup [Nonempty κ] (hK : ∀ a, IsSimple (K a)) (F : ∀ a, Frame (K a) (ι a)) :
    IsLUB {s | ∃ w : (Σ a, ι a) → ℝ, (∀ x, 0 < w x) ∧ ∑ x, w x = 1 ∧
      s = source (Frame.sum F) w} (sourceSup K)

-- assumes [∀ (a : κ), FiniteDimensional ℝ (K a)]; [∀ (a : κ), TraceForm (K a)]
theorem source_sup_attained [Nonempty κ] (hK : ∀ a, IsSimple (K a))
    (F : ∀ a, Frame (K a) (ι a)) (hf : ∀ a, 0 < finrank ℝ (K a) - rank (K a))
    {w : (Σ a, ι a) → ℝ} (hw : ∀ x, 0 < w x) (h1 : ∑ x, w x = 1) :
    source (Frame.sum F) w = sourceSup K ↔
      ∀ a i, w ⟨a, i⟩ = ((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) / (frameDim K * rank (K a))

-- assumes [∀ (a : κ), FiniteDimensional ℝ (K a)]; [∀ (a : κ), TraceForm (K a)]
theorem source_sup_not_attained (hK : ∀ a, IsSimple (K a)) (F : ∀ a, Frame (K a) (ι a))
    (hN : 0 < frameDim K) {b : κ} (hb : finrank ℝ (K b) - rank (K b) = 0) :
    (∀ w : (Σ a, ι a) → ℝ, (∀ x, 0 < w x) → ∑ x, w x = 1 →
      source (Frame.sum F) w < sourceSup K) ∧
      ∀ {β : Type*} {l : Filter β} (w : β → (Σ a, ι a) → ℝ), (∀ n x, 0 < w n x) →
        (∀ n, ∑ x, w n x = 1) →
        Tendsto (fun n => source (Frame.sum F) (w n)) l (𝓝 (sourceSup K)) →
        Tendsto (fun n => ∑ i, w n ⟨b, i⟩) l (𝓝 0)

-- assumes [∀ (a : κ), FiniteDimensional ℝ (K a)]; [∀ (a : κ), TraceForm (K a)]
theorem source_trivial [Nonempty κ] (hK : ∀ a, IsSimple (K a)) (F : ∀ a, Frame (K a) (ι a))
    (hN : frameDim K = 0) :
    (∀ a, finrank ℝ (K a) = 1 ∧ rank (K a) = 1) ∧ IsSimplicial (PiLp 2 K) ∧
      ∀ w : (Σ a, ι a) → ℝ, source (Frame.sum F) w = 1
```

## Corollary 7.15 (the Ehrhart simplex)

For `J = ℝ^r` the gradient of `φ` along `J₀` is `r softmax(x) - e` (21), a real-analytic diffeomorphism from `J₀` onto the interior of `K_r = conv{r c_1 - e, …, r c_r - e}`. (a) The barycenter of `K_r` is `0`, and `0` is its only interior point in the root lattice `A_{r-1} = ℤ^r ∩ J₀`. (b) `covol(A_{r-1}) = √r`, `vol(K_r) = r^{r-1} √r / (r-1)!`, and the normalized volume is `(m+1)^m / m!`, `m = r - 1`. In Lean `r = m + 1`.

```lean
-- Ehrhart.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
noncomputable def centered (x : J0 J) : J0 J := projJ0 ((rank J : ℝ) • gibbs (x : J))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem hasGradientAt_potential (x : J0 J) : HasGradientAt (potential J) (centered x) x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]; [Nontrivial J]
theorem centered_diffeo : AnalyticDiffeoOn (centered : J0 J → J0 J) centeredInv Set.univ
    {y : J0 J | (y : J) + e ∈ ocone J}

noncomputable def ehrhartSimplex (m : ℕ) : Set (Coord m) :=
  convexHull ℝ (Set.range fun i => ((m + 1 : ℕ) : ℝ) • (stdFrame (ι := Fin (m + 1))).c i - e)

def rootLattice (m : ℕ) : Submodule ℤ (J0 (Coord m)) where
  carrier := {x | ∀ i, ∃ n : ℤ, (x : Coord m) i = n}
  add_mem' := fun {x y} hx hy i => by
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by push_cast; rw [← ha, ← hb]; rfl⟩
  zero_mem' := fun i => ⟨0, by simp⟩
  smul_mem' := fun c x hx i => by
    obtain ⟨a, ha⟩ := hx i
    refine ⟨c * a, ?_⟩
    push_cast
    rw [← ha, ← zsmul_eq_mul]; rfl

def ehrhartBody (m : ℕ) : Set (J0 (Coord m)) := {x | (x : Coord m) ∈ ehrhartSimplex m}

theorem interior_ehrhartBody :
    interior (ehrhartBody m) = {x : J0 (Coord m) | ∀ i, -1 < (x : Coord m) i}

theorem centered_softmax :
    (∀ x : J0 (Coord m), HasGradientAt (potential (Coord m)) (centered x) x ∧
        (centered x : Coord m) = ((m + 1 : ℕ) : ℝ) • softmax (x : Coord m) - e) ∧
      AnalyticDiffeoOn (centered : J0 (Coord m) → J0 (Coord m)) centeredInv Set.univ
        (interior (ehrhartBody m))

theorem ehrhart_barycenter : IntegrableOn (fun x : J0 (Coord m) => x) (ehrhartBody m) ∧
    ⨍ x in ehrhartBody m, x = 0

theorem ehrhart_lattice_point : interior (ehrhartBody m) ∩ (rootLattice m : Set (J0 (Coord m))) =
    {0}

theorem covolume_rootLattice : ZLattice.covolume (rootLattice m) = √((m + 1 : ℕ) : ℝ)

theorem ehrhart_volume : volume.real (ehrhartBody m) =
    ((m + 1 : ℕ) : ℝ) ^ m * √((m + 1 : ℕ) : ℝ) / m !

theorem ehrhart_normalized_volume :
    volume.real (ehrhartBody m) / ZLattice.covolume (rootLattice m) =
      ((m + 1 : ℕ) : ℝ) ^ m / m !
```

## Table 1 (standard carrier families)

Dimension, rank, multiplicity, dimension of the frames, dimension of the open state space, and dimension of the set of extreme points of `ℝⁿ`, `Sym_r(ℝ)`, `Herm_r(ℂ)`, `Herm_r(ℍ)`, `V_m` and `H₃(𝕆)`; every row but the first is simple. Of the last column only `Aut(ℝⁿ) = S_n` (Corollary 7.2) and `Aut(V_m) = O(m)` are formalized.

```lean
-- Carriers.lean
structure CarrierRow (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
    [FiniteDimensional ℝ J] (n r d f : ℕ) : Prop where
  dim : finrank ℝ J = n
  rank : rank J = r
  mult : ∀ (F : Frame J (Fin r)) (i j : Fin r), i ≠ j → finrank ℝ (F.blk i j) = d
  frm : ∀ F : Frame J (Fin r), finrank ℝ (LinearMap.range F.tangent) = f
  state : finrank ℝ (J0 J) = n - 1
  prim : ∀ c : J, IsPrim c → finrank ℝ (V (1 / 2) c) = (r - 1) * d

theorem table_eucl {n : ℕ} (hn : 2 ≤ n) : CarrierRow (EuclideanSpace ℝ (Fin n)) n n 0 0

theorem table_sym {r : ℕ} (hr : 2 ≤ r) :
    CarrierRow (Herm (Fin r) ℝ) (r * (r + 1) / 2) r 1 (r * (r - 1) / 2) ∧
      IsSimple (Herm (Fin r) ℝ)

theorem table_herm {r : ℕ} (hr : 2 ≤ r) :
    CarrierRow (Herm (Fin r) ℂ) (r ^ 2) r 2 (r * (r - 1)) ∧ IsSimple (Herm (Fin r) ℂ)

theorem table_quat {r : ℕ} (hr : 2 ≤ r) :
    CarrierRow (QHerm (Fin r)) (r * (2 * r - 1)) r 4 (2 * r * (r - 1)) ∧
      IsSimple (QHerm (Fin r))

theorem table_spin {m : ℕ} (hm : 2 ≤ m) :
    CarrierRow (Spin (EuclideanSpace ℝ (Fin m))) (m + 1) 2 (m - 1) (m - 1) ∧
      IsSimple (Spin (EuclideanSpace ℝ (Fin m)))

theorem table_albert : CarrierRow Albert 27 3 8 24 ∧ IsSimple Albert
```

```lean
-- Spin.lean
noncomputable def Spin.ofIso (φ : V ≃ₗᵢ[ℝ] V) : JAut (Spin V) :=
  ⟨(LinearEquiv.refl ℝ ℝ).prodCongr φ.toLinearEquiv, mem_autGroup.2 fun x y => by
    obtain ⟨a, u, rfl⟩ := exists_mk x
    obtain ⟨b, v, rfl⟩ := exists_mk y
    change mk (a * b + ⟪u, v⟫_ℝ) (φ (a • v + b • u)) =
      mk (a * b + ⟪φ u, φ v⟫_ℝ) (a • φ v + b • φ u)
    rw [φ.inner_map_map, map_add, map_smul, map_smul]⟩

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.aut_eq (g : JAut (Spin V)) : ∃! φ : V ≃ₗᵢ[ℝ] V, g = ofIso φ
```

## Example 8.1 (symmetric matrices)

For `Sym_r(ℝ)` the cone is the set of positive definite matrices, `tr_J` is the matrix trace, `exp_J` the matrix exponential, and `Γ_J(X) = e^X / tr e^X`. In Lean for `Sym_n(ℝ)` and `Herm_n(ℂ)`.

```lean
-- Hermitian.lean
theorem Herm.mem_ocone_iff {A : Herm n 𝕜} : A ∈ ocone (Herm n 𝕜) ↔ A.mat.PosDef

theorem Herm.mem_cone_iff {A : Herm n 𝕜} : A ∈ cone (Herm n 𝕜) ↔ A.mat.PosSemidef

theorem Herm.mat_jfun (f : ℝ → ℝ) (A : Herm n 𝕜) : (jfun f A).mat = cfc f A.mat

theorem Herm.mat_jexp (A : Herm n 𝕜) : (jexp A).mat = NormedSpace.exp A.mat

theorem Herm.mat_gibbs (A : Herm n 𝕜) : (gibbs A).mat =
    (RCLike.re (NormedSpace.exp A.mat).trace)⁻¹ • NormedSpace.exp A.mat
```

## Example 8.2 (spin factor)

For `x = (a, u)`, `ρ = ‖u‖`, the eigenvalues are `a ± ρ` with the idempotents `(1, ±u/ρ)/2`, `exp_J(a, u) = e^a (cosh ρ, (sinh ρ/ρ) u)`, `tr (a, u) = 2a`, and `Γ_J(a, u) = (1/2, (tanh ρ/(2ρ)) u)`; the state space is `{1/2} × B(0, 1/2)`.

```lean
-- Spin.lean
theorem Spin.spectral_mk {a : ℝ} {u w : V} (hw : ‖w‖ = 1) (hu : u = ‖u‖ • w) :
    mk a u = (frameOf w hw).diag ![a + ‖u‖, a - ‖u‖]

theorem Spin.tr_mk (a : ℝ) (u : V) : tr (mk a u) = 2 * a

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.jexp_mk (a : ℝ) (u : V) : jexp (mk a u) =
    Real.exp a • mk (Real.cosh ‖u‖) ((Real.sinh ‖u‖ / ‖u‖) • u)

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.gibbs_mk (a : ℝ) (u : V) :
    gibbs (mk a u) = mk (1 / 2) ((Real.tanh ‖u‖ / (2 * ‖u‖)) • u) ∧
      gibbs (mk a (0 : V)) = (1 / 2 : ℝ) • e

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.state_eq : state (Spin V) = {x | ∃ v : V, ‖v‖ ≤ 1 / 2 ∧ x = mk (1 / 2) v}

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.stateO_eq : stateO (Spin V) = {x | ∃ v : V, ‖v‖ < 1 / 2 ∧ x = mk (1 / 2) v}

-- assumes [FiniteDimensional ℝ V]; [Nontrivial V]
theorem Spin.isPrim_iff_exists {x : Spin V} : IsPrim x ↔ ∃ w : V, ‖w‖ = 1 ∧ x = pt w
```

## Example 8.3 (Albert algebra)

`Γ_J(∑ λ_i c_i) = ∑ e^{λ_i}/(e^{λ_1} + e^{λ_2} + e^{λ_3}) c_i`. The state space has dimension 26 and the frames have dimension 24.

```lean
-- Carriers.lean
theorem Albert.gibbs_eq (a : Fin 3 → ℝ) : gibbs (F.diag a) =
    ∑ i, (Real.exp (a i) / (Real.exp (a 0) + Real.exp (a 1) + Real.exp (a 2))) • F.c i
```

## Remark 8.1 (trace form versus dot product)

In matrix coordinates `tr (X ∘ Y) = ∑ a_i b_i + 2 ∑_{i<j} ⟨u_ij, v_ij⟩`.

```lean
-- Albert.lean
theorem Albert.inner_mk (α β γ α' β' γ' : ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct ℝ) :
    ⟪mk α β γ x₁ x₂ x₃, mk α' β' γ' y₁ y₂ y₃⟫_ℝ = α * α' + β * β' + γ * γ' +
      2 * (Oct.form ℝ x₁ y₁ + Oct.form ℝ x₂ y₂ + Oct.form ℝ x₃ y₃)
```

## Proposition 9.1 (effect normalization)

For `A_j ∈ Ω̄` with `S = ∑ A_j ∈ Ω` and `E_j = P(S^{-1/2}) A_j`: `E_j ∈ Ω̄`, `∑ E_j = e`, `p_j = ⟨ρ, E_j⟩ ≥ 0` and `∑ p_j = 1` for every state `ρ`; the construction is equivariant; and `P(S^{-1/2})` is the unique cone automorphism that carries `S` to `e` and is self-adjoint and positive definite.

```lean
-- Transporter.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def effect (A : m → J) (j : m) : J := P (jisqrt (∑ i, A i)) (A j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem effect_normalization {A : m → J} (hA : ∀ j, A j ∈ cone J) (hS : ∑ j, A j ∈ ocone J) :
    (∀ j, effect A j ∈ cone J) ∧ ∑ j, effect A j = e ∧
      ∀ ρ ∈ state J, (∀ j, 0 ≤ ⟪ρ, effect A j⟫_ℝ) ∧ ∑ j, ⟪ρ, effect A j⟫_ℝ = 1

-- assumes [FiniteDimensional ℝ J]
theorem effect_equivariant (g : JAut J) (A : m → J) (j : m) :
    effect (fun i => g.1 (A i)) j = g.1 (effect A j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem effect_operator {S : J} (hS : S ∈ ocone J) :
    (sec S hS)⁻¹ ∈ coneGroup J ∧ (sec S hS)⁻¹ S = e ∧ (P (jisqrt S)).IsSymmetric ∧
      ∀ v, v ≠ 0 → 0 < ⟪P (jisqrt S) v, v⟫_ℝ

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem effect_unique {S : J} (hS : S ∈ ocone J) {g : J ≃ₗ[ℝ] J} (hg : g ∈ coneGroup J)
    (hgS : g S = e) (hs : g.toLinearMap.IsSymmetric) (hp : ∀ v, v ≠ 0 → 0 < ⟪g v, v⟫_ℝ) :
    g.toLinearMap = P (jisqrt S)
```

## Theorem 9.2 (polar factorization of effect normalization)

For `k_j ∈ Ω̄` with `K = ∑ k_j ∈ Ω`, `q ∈ Ω`, `S = P(q^{1/2}) K`, `A_j = P(q^{1/2}) k_j`, `E_j = P(S^{-1/2}) A_j`, `Ê_j = P(K^{-1/2}) k_j`, the operator `U(q, K) = P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})` (24) lies in `Aut(J)`, `E_j = U(q, K) Ê_j` (25), and `P(q^{1/2}) P(K^{1/2}) = P(S^{1/2}) U(q, K)` (26) is the left polar decomposition. `U(gq, gK) = g U(q, K) g⁻¹`. With `s_x = P(x^{1/2})` the map `κ(g, x) = s_{gx}⁻¹ g s_x` is a cocycle, and `U(q, K) = κ(P(q^{1/2}), K)`.

```lean
-- Transporter.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def score (q K : J) : J := P (jsqrt q) K

-- assumes [FiniteDimensional ℝ J]
noncomputable def transporter (q K : J) : J →ₗ[ℝ] J :=
  P (jisqrt (score J q K)) ∘ₗ P (jsqrt q) ∘ₗ P (jsqrt K)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def Ut (q K : ocone J) : JAut J := kappa (secG q) K

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
@[simp] theorem Ut_apply (q K : ocone J) (x : J) : (Ut q K).1 x = transporter q.1 K.1 x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem transporter_mul {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) (x y : J) :
    transporter q K (x ∘ⱼ y) = transporter q K x ∘ⱼ transporter q K y

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem transport_effects {q : J} (hq : q ∈ ocone J) {k : m → J} (hK : ∑ j, k j ∈ ocone J) :
    ∑ j, P (jsqrt q) (k j) = score J q (∑ j, k j) ∧ ∑ j, effect k j = e ∧
      ∑ j, effect (fun i => P (jsqrt q) (k i)) j = e ∧
      ∀ j, effect (fun i => P (jsqrt q) (k i)) j = transporter q (∑ j, k j) (effect k j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem polar_factorization {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) :
    P (jsqrt q) ∘ₗ P (jsqrt K) = P (jsqrt (score J q K)) ∘ₗ transporter q K ∧
      (P (jsqrt (score J q K))).IsSymmetric ∧
      (∀ v, v ≠ 0 → 0 < ⟪P (jsqrt (score J q K)) v, v⟫_ℝ) ∧
      ∀ x y, ⟪transporter q K x, transporter q K y⟫_ℝ = ⟪x, y⟫_ℝ

-- assumes [FiniteDimensional ℝ J]
theorem transporter_equivariant (g : JAut J) (q K x : J) :
    transporter (g.1 q) (g.1 K) x = g.1 (transporter q K (g⁻¹.1 x))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def secG (x : ocone J) : coneGroup J := ⟨sec x.1 x.2, sec_mem_coneGroup x.1 x.2⟩

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def kappa (g : coneGroup J) (x : ocone J) : JAut J :=
  ⟨(sec (coneAct g x).1 (coneAct g x).2)⁻¹ * g.1 * sec x.1 x.2, by
    refine mem_autGroup_of_coneGroup (mul_mem (mul_mem (inv_mem (sec_mem_coneGroup _ _)) g.2)
      (sec_mem_coneGroup _ _)) ?_
    change P (jisqrt (g.1 x.1)) (g.1 (P (jsqrt x.1) e)) = e
    rw [P_jsqrt_e (ocone_subset x.2)]
    exact P_jisqrt_self (coneAct g x).2⟩

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem kappa_cocycle (g₁ g₂ : coneGroup J) (x : ocone J) :
    kappa (g₁ * g₂) x = kappa g₁ (coneAct g₂ x) * kappa g₂ x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem Ut_eq_kappa (q K : ocone J) : Ut q K = kappa (secG q) K
```

## Proposition 9.3 (the transporter across carriers)

(a) If `q` and `K` are diagonal in a common frame, `U(q, K) = id`; so `U ≡ id` on `ℝ^r`. (b) For `Herm_r(ℂ)`, `Sym_r(ℝ)`, `Herm_r(ℍ)` with `S = q^{1/2} K q^{1/2}` the matrix `u = S^{-1/2} q^{1/2} K^{1/2}` is unitary, orthogonal, compact-symplectic, `U(q, K) X = u X u*`, and `u` is the unitary polar factor of `q^{1/2} K^{1/2}`. (c) For `H₃(𝕆)`, `U(q, K) ∈ F₄`; in Lean, in the group `Aut(H₃(𝕆))`.

```lean
-- Transporter.lean
-- assumes [FiniteDimensional ℝ J]
theorem transporter_diag (F : Frame J ι) {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    transporter (F.diag a) (F.diag b) = LinearMap.id

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem transporter_simplicial (h : IsSimplicial J) {q K : J} (hq : q ∈ ocone J)
    (hK : K ∈ ocone J) : transporter q K = LinearMap.id
```

```lean
-- Hermitian.lean
theorem Herm.transporter_eq {q K : Herm n 𝕜} (hq : q.mat.PosDef) (hK : K.mat.PosDef) :
    let S := score (Herm n 𝕜) q K
    let u := (jisqrt S).mat * (jsqrt q).mat * (jsqrt K).mat
    S.mat = (jsqrt q).mat * K.mat * (jsqrt q).mat ∧
      u ∈ Matrix.unitaryGroup n 𝕜 ∧
      (∀ X, (transporter q K X).mat = u * X.mat * uᴴ) ∧
      (jsqrt q).mat * (jsqrt K).mat = (jsqrt S).mat * u ∧
      ∀ (H : Herm n 𝕜) (v : Matrix n n 𝕜), H.mat.PosSemidef → v ∈ Matrix.unitaryGroup n 𝕜 →
        (jsqrt q).mat * (jsqrt K).mat = H.mat * v → H = jsqrt S ∧ v = u
```

```lean
-- Quaternionic.lean
theorem QHerm.transporter_eq {q K : QHerm n} (hq : q ∈ ocone (QHerm n)) (hK : K ∈ ocone (QHerm n)) :
    let S := score (QHerm n) q K
    let u := (jisqrt S).mat * (jsqrt q).mat * (jsqrt K).mat
    S.mat = (jsqrt q).mat * K.mat * (jsqrt q).mat ∧
      u ∈ unitary (Matrix n n ℍ[ℝ]) ∧
      (∀ X, (transporter q K X).mat = u * X.mat * uᴴ) ∧
      (jsqrt q).mat * (jsqrt K).mat = (jsqrt S).mat * u ∧
      ∀ (H : QHerm n) (v : Matrix n n ℍ[ℝ]), H ∈ cone (QHerm n) →
        v ∈ unitary (Matrix n n ℍ[ℝ]) →
        (jsqrt q).mat * (jsqrt K).mat = H.mat * v → H = jsqrt S ∧ v = u
```

```lean
-- Carriers.lean
theorem Albert.transporter_aut {q K : Albert} (hq : q ∈ ocone Albert) (hK : K ∈ ocone Albert) :
    ∃ g : JAut Albert, ∀ x, g.1 x = transporter q K x
```

## Corollary 9.4 (framelessness is triviality of the transporter)

Equivalent: (a) `U(q, K) = id` for all `q, K ∈ Ω`; (b) `U(·, K)` is constant for every `K`; (c) `J ≅ ℝ^r`. On the simplicial carrier `E_j = Ê_j` and the normalization removes exactly `S = q ∘ K`.

```lean
-- PolarDerivative.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem transporter_trivial_iff : List.TFAE [
    ∀ q ∈ ocone J, ∀ K ∈ ocone J, transporter q K = LinearMap.id,
    ∀ K ∈ ocone J, ∀ q ∈ ocone J, ∀ q' ∈ ocone J, transporter q K = transporter q' K,
    IsSimplicial J]

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem simplicial_effects (h : IsSimplicial J) {m : Type*} [Fintype m] {q : J} (hq : q ∈ ocone J)
    {k : m → J} (hK : ∑ j, k j ∈ ocone J) :
    (∀ j, effect (fun i => P (jsqrt q) (k i)) j = effect k j) ∧
      score J q (∑ j, k j) = q ∘ⱼ ∑ j, k j
```

## Proposition 9.5 (radial and effect coordinates)

`S = ∑ A_j`, `E_j = P(S^{-1/2}) A_j` and `A_j = P(S^{1/2}) E_j` are mutually inverse and give a real-analytic diffeomorphism `Ω^m ≅ Ω × {(E_j) ∈ Ω^m : ∑ E_j = e}`. With `g = P(q^{1/2}) P(K^{1/2})`: `g e = S`, `g = P(S^{1/2}) U(q, K)`, `A_j = P(S^{1/2}) U(q, K) Ê_j` (27).

```lean
-- Effects.lean
def strictEffects : Set (m → J) := {E | (∀ j, E j ∈ ocone J) ∧ ∑ j, E j = e}

-- assumes [FiniteDimensional ℝ J]
noncomputable def radialEffect (A : m → J) : J × (m → J) := (∑ j, A j, effect A)

-- assumes [FiniteDimensional ℝ J]
noncomputable def radialEffectInv (p : J × (m → J)) : m → J := fun j => P (jsqrt p.1) (p.2 j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem radial_effect_diffeo [Nonempty m] :
    AnalyticDiffeoOn (radialEffect (J := J) (m := m)) radialEffectInv
      {A | ∀ j, A j ∈ ocone J} (ocone J ×ˢ strictEffects J m)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem radial_effect_bijOn : Set.BijOn (radialEffect (J := J) (m := m))
    {A | (∀ j, A j ∈ cone J) ∧ ∑ j, A j ∈ ocone J}
    (ocone J ×ˢ {E | (∀ j, E j ∈ cone J) ∧ ∑ j, E j = e})

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem two_channel {q : J} (hq : q ∈ ocone J) {k : m → J} (hK : ∑ j, k j ∈ ocone J) :
    (P (jsqrt q) ∘ₗ P (jsqrt (∑ j, k j))) e = score J q (∑ j, k j) ∧
      P (jsqrt q) ∘ₗ P (jsqrt (∑ j, k j)) =
        P (jsqrt (score J q (∑ j, k j))) ∘ₗ transporter q (∑ j, k j) ∧
      ∀ j, P (jsqrt q) (k j) =
        P (jsqrt (score J q (∑ j, k j))) (transporter q (∑ j, k j) (effect k j))
```

## Proposition 9.6 (normalization inside the support face)

Let `A_j ∈ Ω̄`, `S = ∑ A_j ≠ 0`, and let `s` be the support idempotent of `S`. Every `A_j` lies in `J_s = V_1(s)`, `S` is invertible there, and `E_j = P_{J_s}(S^{-1/2}) A_j` satisfies `∑ E_j = s`; with `E_0 = e - s` this is an effect family in `J`.

```lean
-- Effects.lean
def Face {s : J} (_ : IsIdem s) : Type _ := V 1 s

-- assumes [FiniteDimensional ℝ J]
noncomputable def supp (S : J) : J := jfun (fun t => if t = 0 then 0 else 1) S

-- assumes [FiniteDimensional ℝ J]
theorem mem_support_face {A : m → J} (hA : ∀ j, A j ∈ cone J) (j : m) :
    supp (∑ i, A i) ∘ⱼ A j = A j

-- assumes [FiniteDimensional ℝ J]
noncomputable def faceFamily {A : m → J} (hA : ∀ j, A j ∈ cone J) (j : m) :
    Face (isIdem_supp (∑ i, A i)) := Face.mk _ (A j) (mem_support_face hA j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem support_face_effects {A : m → J} (hA : ∀ j, A j ∈ cone J) :
    (∀ j, supp (∑ i, A i) ∘ⱼ A j = A j) ∧
      ∑ j, faceFamily hA j ∈ ocone (Face (isIdem_supp (∑ i, A i))) ∧
      ∑ j, Face.incl _ (effect (faceFamily hA) j) = supp (∑ i, A i) ∧
      (∀ j, Face.incl _ (effect (faceFamily hA) j) ∈ cone J) ∧
      e - supp (∑ i, A i) ∈ cone J ∧
      e - supp (∑ i, A i) + ∑ j, Face.incl _ (effect (faceFamily hA) j) = e

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem triple_reconstructs [Nontrivial J] {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) :
    score J q K = Real.exp (Real.log (tr (score J q K))) • normalize (score J q K) ∧
      P (jsqrt q) ∘ₗ P (jsqrt K) = P (jsqrt (Real.exp (Real.log (tr (score J q K))) •
        normalize (score J q K))) ∘ₗ transporter q K
```

## Proposition 9.7 (a function on the projectivized cone)

`U(μq, λK) = U(q, K)` and `S(μq, λK) = μλ S(q, K)` for `μ, λ > 0`, so `U` descends to `B° × B° → Aut(J)`. The dilations are central in `G(Ω)`, `s_{λx} = λ s_x`, `κ(λ id, x) = id` and `κ(λg, μx) = κ(g, x)`.

```lean
-- Transporter.lean
-- assumes [FiniteDimensional ℝ J]
theorem transporter_smul {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 < lam) (q K : J) :
    transporter (μ • q) (lam • K) = transporter q K

-- assumes [FiniteDimensional ℝ J]
theorem score_smul {μ : ℝ} (hμ : 0 < μ) (lam : ℝ) (q K : J) :
    score J (μ • q) (lam • K) = (μ * lam) • score J q K

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem transporter_normalize [Nontrivial J] {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) :
    transporter (normalize q) (normalize K) = transporter q K

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def UtState (p r : stateO J) : JAut J := Ut ⟨p.1, p.2.1⟩ ⟨r.1, r.2.1⟩

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem Ut_descends [Nontrivial J] (q K : ocone J) :
    Ut q K = UtState ⟨normalize q.1, normalize_mem q.2⟩ ⟨normalize K.1, normalize_mem K.2⟩

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def dilation (lam : ℝ) (h : 0 < lam) : coneGroup J :=
  ⟨LinearEquiv.smulOfNeZero ℝ J lam h.ne', fun x => by
    refine ⟨fun hx => ?_, fun hx => smul_mem_cone h.le hx⟩
    have h1 := smul_mem_cone (inv_pos.2 h).le hx
    rwa [LinearEquiv.smulOfNeZero_apply, smul_smul, inv_mul_cancel₀ h.ne', one_smul] at h1⟩

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem dilation_central (lam : ℝ) (h : 0 < lam) (g : coneGroup J) (x : ocone J) :
    dilation lam h * g = g * dilation lam h ∧
      secG (smulO lam h x) = dilation lam h * secG x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem kappa_dilation {lam : ℝ} (hl : 0 < lam) (x : ocone J) : kappa (dilation lam hl) x = 1

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem kappa_projective {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) (g : coneGroup J) (x : ocone J) :
    kappa (dilation lam hl * g) (smulO μ hμ x) = kappa g x
```

## Proposition 9.8 (the coupling of the two channels)

The Lie algebra `𝔤` of `G(Ω)` is stable under `X ↦ -X*` and splits as `Der(J) ⊕ 𝔭`, `𝔭 = {X ∈ 𝔤 : X* = X}`, with `[𝔭, 𝔭] ⊆ Der(J)`; every derivation is a sum of `[L_a, L_b]`. (a) `s_{exp a} = exp(L_a)`, `κ(g, e)` is the orthogonal polar factor of `g`, `κ(k, x) = k` for `k ∈ Aut(J)`, `κ(exp(L_a), e) = id`. (b) `κ(g_1 g_2, K) = U(q_1, S(q_2, K)) U(q_2, K)` for `g_i = P(q_i^{1/2})`. (c) `∂²/∂s∂t κ(exp(sL_a) exp(tL_b), e) = ½ [L_a, L_b]` at `0`. In Lean also `𝔭 = {L_a}`.

```lean
-- Curvature.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def coneLie : Submodule ℝ (J →ₗ[ℝ] J) where
  carrier := {X | ∀ t : ℝ, expE (t • X) ∈ coneGroup J}
  zero_mem' := expE_mem_coneGroup_iff.2 fun t x hx => by simpa using hx
  smul_mem' c X h t := by rw [smul_smul]; exact h _
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, expE_mem_coneGroup_iff] at hX hY ⊢
    intro t x hx
    rcases subsingleton_or_nontrivial J with hJ | hJ
    · rwa [Subsingleton.elim (opExp (t • (X + Y)) x) x]
    have : CompleteSpace J := FiniteDimensional.complete ℝ J
    have h1 := lie_product (clm (t • X)) (clm (t • Y))
    have h2 : clm (t • X) + clm (t • Y) = clm (t • (X + Y)) := by ext y; simp
    rw [h2] at h1
    refine isClosed_cone.mem_of_tendsto
      ((ContinuousLinearMap.apply ℝ J x).continuous.continuousAt.tendsto.comp h1)
      (Eventually.of_forall fun n => ?_)
    have h3 : ∀ (Z : J →ₗ[ℝ] J), (∀ s : ℝ, ∀ x ∈ cone J, opExp (s • Z) x ∈ cone J) → ∀ y ∈ cone J,
        NormedSpace.exp ((n : ℝ)⁻¹ • clm (t • Z)) y ∈ cone J := fun Z hZ y hy => by
      have h4 : ((n : ℝ)⁻¹ • clm (t • Z)) = clm (((n : ℝ)⁻¹ * t) • Z) := by
        ext y; simp [mul_smul]
      rw [h4]; exact hZ _ y hy
    have h5 : ∀ k : ℕ, ((NormedSpace.exp ((n : ℝ)⁻¹ • clm (t • X)) *
        NormedSpace.exp ((n : ℝ)⁻¹ • clm (t • Y))) ^ k) x ∈ cone J := fun k => by
      induction k with
      | zero => exact hx
      | succ k ih => rw [pow_succ']; exact h3 X hX _ (h3 Y hY _ ih)
    exact h5 n

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def coneExp {X : J →ₗ[ℝ] J} (hX : X ∈ coneLie J) (t : ℝ) : coneGroup J :=
  ⟨expE (t • X), hX t⟩

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem mem_coneLie_iff {X : J →ₗ[ℝ] J} :
    X ∈ coneLie J ↔ ∃ (a : J) (D : J →ₗ[ℝ] J), D ∈ Der J ∧ X = L a + D

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem coneLie_structure :
    (∀ X ∈ coneLie J, -LinearMap.adjoint X ∈ coneLie J) ∧
      (∀ X ∈ coneLie J, ∀ Y ∈ coneLie J, X ∘ₗ Y - Y ∘ₗ X ∈ coneLie J) ∧
      (∀ X, X ∈ coneLie J ∧ LinearMap.adjoint X = -X ↔ X ∈ Der J) ∧
      (∀ X, X ∈ coneLie J ∧ LinearMap.adjoint X = X ↔ ∃ a, X = L a) ∧
      (∀ X, X ∈ Der J ↔ ∀ t : ℝ, expE (t • X) ∈ autGroup J) ∧
      ∀ a b : J, L a ∘ₗ L b - L b ∘ₗ L a ∈ Der J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem der_eq_sum_brL {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) :
    ∃ (n : ℕ) (a b : Fin n → J), D = ∑ i, (L (a i) ∘ₗ L (b i) - L (b i) ∘ₗ L (a i))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem secG_jexp (a : J) (x : J) : (secG ⟨jexp a, jexp_mem_ocone a⟩).1 x = opExp (L a) x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem kappa_aut (k : JAut J) (x : ocone J) (a : J) :
    kappa ⟨k.1, autGroup_le_coneGroup k.2⟩ x = k ∧
      kappa (coneExp (L_mem_coneLie a) 1) ⟨e, e_mem_ocone⟩ = 1

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem kappa_polar (g : coneGroup J) :
    (g.1.toLinearMap = P (jsqrt (g.1 e)) ∘ₗ (kappa g ⟨e, e_mem_ocone⟩).1.toLinearMap ∧
      (P (jsqrt (g.1 e))).IsSymmetric ∧ (∀ v, v ≠ 0 → 0 < ⟪P (jsqrt (g.1 e)) v, v⟫_ℝ) ∧
      ∀ x y, ⟪(kappa g ⟨e, e_mem_ocone⟩).1 x, (kappa g ⟨e, e_mem_ocone⟩).1 y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      ∀ p u : J →ₗ[ℝ] J, p.IsSymmetric → (∀ v, v ≠ 0 → 0 < ⟪p v, v⟫_ℝ) →
        (∀ x y, ⟪u x, u y⟫_ℝ = ⟪x, y⟫_ℝ) → g.1.toLinearMap = p ∘ₗ u →
        p = P (jsqrt (g.1 e)) ∧ u = (kappa g ⟨e, e_mem_ocone⟩).1.toLinearMap

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem kappa_two_step (q₁ q₂ K : ocone J) :
    kappa (secG q₁ * secG q₂) K = Ut q₁ ⟨score J q₂.1 K.1, score_mem q₂.2 K.2⟩ * Ut q₂ K

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem kappa_mixed_derivative (a b : J) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      (kappa (coneExp (L_mem_coneLie a) s * coneExp (L_mem_coneLie b) t) ⟨e, e_mem_ocone⟩).clm) 0)
      ((1 / 2 : ℝ) • clm (L a ∘ₗ L b - L b ∘ₗ L a)) 0 ∧
      (1 / 2 : ℝ) • (L a ∘ₗ L b - L b ∘ₗ L a) ∈ Der J
```

## Proposition 9.9 (the Jordan instrument and its adjoint)

For `E_j ∈ Ω̄` with `∑ E_j = e` let `𝓘(V) = (P(E_j^{1/2}) V)_j`. (a) `𝓘` is positive and trace-preserving. (b) Its adjoint is `(V_j) ↦ ∑ P(E_j^{1/2}) V_j`. (c) The adjoint is positive and unital. (d) `V ↦ 𝓘*(V, …, V)` is positive, unital and trace-preserving. (e) `𝓘*(V_1, …, V_m) ∈ Ω̄` if all `V_j ∈ Ω̄`. All is `Aut(J)`-equivariant, and for `ℝ` and `ℝ^r` the adjoint is the weighted sum.

```lean
-- Instrument.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def instrument (E : m → J) : J →ₗ[ℝ] PiLp 2 fun _ : m => J where
  toFun V := WithLp.toLp 2 fun j => P (jsqrt (E j)) V
  map_add' V W := by ext j; simp
  map_smul' t V := by ext j; simp

-- assumes [FiniteDimensional ℝ J]
noncomputable def instrumentAdj (E : m → J) : (PiLp 2 fun _ : m => J) →ₗ[ℝ] J where
  toFun V := ∑ j, P (jsqrt (E j)) (V j)
  map_add' V W := by simp [sum_add_distrib]
  map_smul' t V := by simp [smul_sum]

-- assumes [FiniteDimensional ℝ J]
noncomputable def channel (E : m → J) (V : J) : J := instrumentAdj E (WithLp.toLp 2 fun _ => V)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem instrument_positive_trace {E : m → J} (hE : ∀ j, E j ∈ cone J) (h1 : ∑ j, E j = e) :
    (∀ V ∈ cone J, instrument E V ∈ cone (PiLp 2 fun _ : m => J)) ∧
      ∀ V, tr (instrument E V) = tr V

-- assumes [FiniteDimensional ℝ J]
theorem instrument_adjoint (E : m → J) (V : J) (W : PiLp 2 fun _ : m => J) :
    ⟪instrument E V, W⟫_ℝ = ⟪V, instrumentAdj E W⟫_ℝ

-- assumes [FiniteDimensional ℝ J]
theorem instrumentAdj_eq_adjoint (E : m → J) :
    instrumentAdj E = LinearMap.adjoint (instrument E)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem instrumentAdj_unital {E : m → J} (hE : ∀ j, E j ∈ cone J) (h1 : ∑ j, E j = e) :
    (∀ V ∈ cone (PiLp 2 fun _ : m => J), instrumentAdj E V ∈ cone J) ∧
      instrumentAdj E e = e

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem channel_properties {E : m → J} (hE : ∀ j, E j ∈ cone J) (h1 : ∑ j, E j = e) :
    (∀ V ∈ cone J, channel E V ∈ cone J) ∧ channel E e = e ∧ ∀ V, tr (channel E V) = tr V

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem instrumentAdj_positive (E : m → J) {V : PiLp 2 fun _ : m => J} (hV : ∀ j, V j ∈ cone J) :
    instrumentAdj E V ∈ cone J

-- assumes [FiniteDimensional ℝ J]
theorem instrument_equivariant (g : JAut J) (E : m → J) (V : J) (W : PiLp 2 fun _ : m => J) :
    (∀ j, instrument (fun j => g.1 (E j)) (g.1 V) j = g.1 (instrument E V j)) ∧
      instrumentAdj (fun j => g.1 (E j)) (WithLp.toLp 2 fun j => g.1 (W j)) =
        g.1 (instrumentAdj E W)

theorem instrumentAdj_real {E : m → ℝ} (hE : ∀ j, 0 ≤ E j) (V : PiLp 2 fun _ : m => ℝ) :
    instrumentAdj E V = ∑ j, E j * V j

theorem instrumentAdj_eucl {ι : Type*} [Fintype ι] {E : m → EuclideanSpace ℝ ι}
    (hE : ∀ j i, 0 ≤ E j i) (V : PiLp 2 fun _ : m => EuclideanSpace ℝ ι) (i : ι) :
    instrumentAdj E V i = ∑ j, E j i * V j i
```

## Lemma 9.10 (rank-two polar derivative)

For `K = ∑ κ_k c_k ∈ Ω`, `h ∈ J_ij` and `q(t) = exp_J(th)`, the derivative of `t ↦ U(q(t), K)` at `0` is `4 [L_z, L_{c_i}]` with `z = (√κ_i - √κ_j)/(2 (√κ_i + √κ_j)) h`.

```lean
-- PolarDerivative.lean
noncomputable def contrast (a b : ℝ) : ℝ := (√a - √b) / (2 * (√a + √b))

-- assumes [FiniteDimensional ℝ J]
noncomputable def Ac (K : J) : J →L[ℝ] J →L[ℝ] J := fderiv ℝ (fun q : J => UL q K) e

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem Ac_mem_Der {K : J} (hK : K ∈ ocone J) (h : J) : (Ac K h).toLinearMap ∈ Der J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem Ac_blk (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (p : Pair ι) {h : J}
    (hh : h ∈ F.blk p.1.1 p.1.2) :
    (Ac (F.diag κ) h).toLinearMap =
      frameDer (contrast (κ p.1.1) (κ p.1.2) • h) (F.c p.1.1)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem polar_derivative (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (p : Pair ι) {h : J}
    (hh : h ∈ F.blk p.1.1 p.1.2) :
    HasDerivAt (fun t : ℝ => UL (jexp (t • h)) (F.diag κ))
      (clm (frameDer (contrast (κ p.1.1) (κ p.1.2) • h) (F.c p.1.1))) 0
```

## Theorem 9.11 (the transporter is a spectral contrast filter)

Let `A_K(h) = D_q U(e, K)[h]`. For `h = ∑_{i<j} h_ij`, `A_K(h) = ∑ 4 [L_{z_ij}, L_{c_i}]` with `z_ij = α_ij h_ij`, `α_ij = (√κ_i - √κ_j)/(2(√κ_i + √κ_j)) = ½ tanh((log κ_i - log κ_j)/4)` (33); `ker A_K = ⨁_{κ_i = κ_j} J_ij`, `rank A_K = ∑_{κ_i ≠ κ_j} d_ij` (34); `A_K = ι_c ∘ M_K` (35) with `ι_c` injective and natural; `|α_ij| < 1/2`, and `α_ij = δ/8 + O(δ³)` for `δ = log κ_i - log κ_j`. For `H₃(𝕆)` with distinct `κ_i` the map is injective on the 24-dimensional frame tangent.

```lean
-- Contrast.lean
noncomputable def Frame.filter (κ : ι → ℝ) : F.Blocks →ₗ[ℝ] F.Blocks where
  toFun z p := contrast (κ p.1.1) (κ p.1.2) • z p
  map_add' z w := by funext p; simp
  map_smul' t z := by funext p; simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _

-- assumes [FiniteDimensional ℝ J]
noncomputable def Frame.iota : F.Blocks →ₗ[ℝ] Der J where
  toFun z := ⟨F.tanDer z, F.tanDer_mem z⟩
  map_add' z w := Subtype.ext (LinearMap.ext fun x =>
    congrArg (fun A : J →L[ℝ] J => A x) (F.tanDerL.map_add z w))
  map_smul' t z := Subtype.ext (LinearMap.ext fun x =>
    congrArg (fun A : J →L[ℝ] J => A x) (F.tanDerL.map_smul t z))

-- assumes [FiniteDimensional ℝ J]
theorem Frame.iota_natural (g : JAut J) (z : F.Blocks) (x : J) :
    ((F.map g).iota (F.mapBlocks g z) : J →ₗ[ℝ] J) x = g.1 ((F.iota z : J →ₗ[ℝ] J) (g⁻¹.1 x))

-- assumes [FiniteDimensional ℝ J]
noncomputable def AcBlk (F : Frame J ι) (κ : ι → ℝ) : F.Blocks →ₗ[ℝ] (J →L[ℝ] J) :=
  (Ac (F.diag κ)).toLinearMap ∘ₗ F.offDiag

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem polar_contrast_filter (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    (∀ h, (AcBlk F κ h).toLinearMap = F.iota (F.filter κ h)) ∧
      Function.Injective F.iota ∧
      (∀ (g : JAut J) (z : F.Blocks) (x : J), ((F.map g).iota (F.mapBlocks g z) : J →ₗ[ℝ] J) x =
        g.1 ((F.iota z : J →ₗ[ℝ] J) (g⁻¹.1 x))) ∧
      (∀ h, AcBlk F κ h = 0 ↔ ∀ p : Pair ι, κ p.1.1 ≠ κ p.1.2 → h p = 0) ∧
      finrank ℝ (LinearMap.range (AcBlk F κ)) =
        ∑ p : Pair ι with κ p.1.1 ≠ κ p.1.2, finrank ℝ (F.blk p.1.1 p.1.2) ∧
      (Function.Injective κ → Function.Injective (AcBlk F κ)) ∧
      ∀ i j, contrast (κ i) (κ j) = 1 / 2 * Real.tanh ((Real.log (κ i) - Real.log (κ j)) / 4) ∧
        |contrast (κ i) (κ j)| < 1 / 2 ∧
        |contrast (κ i) (κ j) - 1 / 8 * (Real.log (κ i) - Real.log (κ j))| ≤
          |Real.log (κ i) - Real.log (κ j)| ^ 3 / 384

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem contrast_filter (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) :
    (AcBlk F κ h).toLinearMap = F.iota (F.filter κ h)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem Ac_eq_AcBlk (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : J) :
    Ac (F.diag κ) h = AcBlk F κ (F.coord.symm h).2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem AcBlk_c (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) (k : ι) :
    AcBlk F κ h (F.c k) = F.tangent (F.filter κ h) k

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem AcBlk_eq_zero (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) :
    AcBlk F κ h = 0 ↔ ∀ p : Pair ι, κ p.1.1 ≠ κ p.1.2 → h p = 0

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem finrank_AcBlk (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    finrank ℝ (LinearMap.range (AcBlk F κ)) =
      ∑ p : Pair ι with κ p.1.1 ≠ κ p.1.2, finrank ℝ (F.blk p.1.1 p.1.2)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem AcBlk_injective (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : Function.Injective κ) : Function.Injective (AcBlk F κ)

theorem contrast_expansion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |contrast a b - 1 / 8 * (Real.log a - Real.log b)| ≤ |Real.log a - Real.log b| ^ 3 / 384
```

```lean
-- Carriers.lean
theorem Albert.filter_rank {κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) :
    finrank ℝ (LinearMap.range (AcBlk F κ)) =
        8 * (univ.filter fun p : Pair (Fin 3) => κ p.1.1 ≠ κ p.1.2).card ∧
      finrank ℝ F.Blocks = 24 ∧
      (Function.Injective κ → Function.Injective (AcBlk F κ) ∧
        finrank ℝ (LinearMap.range (AcBlk F κ)) = 24)
```

## Proposition 9.12 (representation-valued routing)

For a smooth finite-dimensional representation `ρ` of `Aut(J)` on `W`, `v ∈ W` and `O(q) = ρ(U(q, K)) v`: `DO(e)[h] = dρ(A_K(h)) v`, so `ker DO(e) = A_K⁻¹(𝔰𝔱𝔞𝔟(v))` (39).

```lean
-- Representation.lean
-- assumes [FiniteDimensional ℝ J]
def IsSmoothRep (ρ : JAut J →* (W →L[ℝ] W)) : Prop :=
  ∀ g : JAut J, ∃ f : (J →L[ℝ] J) → (W →L[ℝ] W), ContDiffAt ℝ ∞ f g.clm ∧
    ∀ᶠ A in 𝓝 g.clm, ∀ h : JAut J, h.clm = A → ρ h = f A

-- assumes [FiniteDimensional ℝ J]
noncomputable def dRep (ρ : JAut J →* (W →L[ℝ] W)) (X : Der J) : W →L[ℝ] W :=
  deriv (fun t : ℝ => ρ (expGroup X.2 t)) 0

-- assumes [FiniteDimensional ℝ J]
def stabDer (ρ : JAut J →* (W →L[ℝ] W)) (v : W) : Set (Der J) := {X | dRep ρ X v = 0}

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def routed (ρ : JAut J →* (W →L[ℝ] W)) (K : ocone J) (v : W) (q : J) : W :=
  open Classical in if h : q ∈ ocone J then ρ (Ut ⟨q, h⟩ K) v else 0

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem rep_routing {ρ : JAut J →* (W →L[ℝ] W)} (hρ : IsSmoothRep ρ) (K : ocone J) (v : W) :
    DifferentiableAt ℝ (routed ρ K v) e ∧
      (∀ h, fderiv ℝ (routed ρ K v) e h = dRep ρ ⟨_, Ac_mem_Der K.2 h⟩ v) ∧
      ∀ h, fderiv ℝ (routed ρ K v) e h = 0 ↔
        (⟨_, Ac_mem_Der K.2 h⟩ : Der J) ∈ stabDer ρ v
```

## Proposition 9.13 (the effect frame and the traceless module)

(a) For the keys `k_i = κ_i c_i` the effects `E_i(q) = U(q, K) c_i` form an ordered Jordan frame, with differential `A_K(h) c_i` at `q = e` and rank `∑_{κ_i ≠ κ_j} d_ij`. (b) The restriction of `Aut(J)` to `J₀` is faithful and orthogonal, and `R(q) = U(q, K)|_{J₀}` has `ker DR(e) = ker A_K`.

```lean
-- Contrast.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem queryEffect_aligned (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) {q : J}
    (hq : q ∈ ocone J) (i : ι) :
    effect (fun i => κ i • F.c i) i = F.c i ∧
      queryEffect q (fun i => κ i • F.c i) i = transporter q (F.diag κ) (F.c i)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def effectFrame (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (q : ocone J) :
    Frame J ι := F.map (Ut q ⟨F.diag κ, F.diag_mem_ocone.2 hκ⟩)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem effectFrame_c (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (q : ocone J) :
    (∀ i, (effectFrame F hκ q).c i = queryEffect q.1 (fun i => κ i • F.c i) i) ∧
      (∀ i, IsPrim (queryEffect q.1 (fun i => κ i • F.c i) i)) ∧
      (∀ i, queryEffect q.1 (fun i => κ i • F.c i) i ∈ cone J) ∧
      ∑ i, queryEffect q.1 (fun i => κ i • F.c i) i = e

-- assumes [FiniteDimensional ℝ J]
noncomputable def effectFrameD (F : Frame J ι) (κ : ι → ℝ) : F.Blocks →ₗ[ℝ] (ι → J) :=
  LinearMap.pi fun i => (ContinuousLinearMap.apply ℝ J (F.c i)).toLinearMap ∘ₗ AcBlk F κ

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem effectFrame_differential (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    (∀ i, HasFDerivAt (fun q : J => queryEffect q (fun i => κ i • F.c i) i)
      ((ContinuousLinearMap.apply ℝ J (F.c i)).comp (Ac (F.diag κ))) e) ∧
      (∀ h, effectFrameD F κ h = F.tangent (F.filter κ h)) ∧
      finrank ℝ (LinearMap.range (effectFrameD F κ)) =
        ∑ p : Pair ι with κ p.1.1 ≠ κ p.1.2, finrank ℝ (F.blk p.1.1 p.1.2) ∧
      (Function.Injective κ → LinearMap.range (effectFrameD F κ) = LinearMap.range F.tangent)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem traceless_faithful (g : JAut J) :
    (∀ x ∈ J0 J, g.1 x ∈ J0 J) ∧ (∀ x y, ⟪g.1 x, g.1 y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      ((∀ x ∈ J0 J, g.1 x = x) → g = 1)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem traceless_differential {K : J} (hK : K ∈ ocone J) :
    HasFDerivAt (fun q : J => (UL q K).comp (J0 J).subtypeL)
      (((ContinuousLinearMap.compL ℝ (J0 J) J J).flip (J0 J).subtypeL).comp (Ac K)) e ∧
      ∀ h, (Ac K h).comp (J0 J).subtypeL = 0 ↔ Ac K h = 0
```

## Corollary 9.14 (rank of a spectral-code readout)

For the keys `k_i = κ_i c_i` and values `a_i e` the output is `O(q) = ∑ a_i E_i(q) = U(q, K) v`, `v = ∑ a_i c_i` (40), with `DO(e)[h] = ∑_{i<j} (a_i - a_j) z_ij` and `rank DO(e) = ∑_{a_i ≠ a_j, κ_i ≠ κ_j} d_ij` (41); the range is the sum of the `J_ij` over these edges. If the `a_i` are distinct the output determines the transported frame. Full-frame visibility is open and dense in `(ℝ_{>0})^r × ℝ^r` and in `(ℝ_{>0})^{2r}`.

```lean
-- Contrast.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem spectral_code_output (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) {q : J}
    (hq : q ∈ ocone J) :
    instrumentAdj (queryEffect q fun i => κ i • F.c i) (WithLp.toLp 2 fun i => a i • e) =
        ∑ i, a i • queryEffect q (fun i => κ i • F.c i) i ∧
      ∑ i, a i • queryEffect q (fun i => κ i • F.c i) i =
        transporter q (F.diag κ) (F.diag a)

-- assumes [FiniteDimensional ℝ J]
noncomputable def codeD (F : Frame J ι) (κ a : ι → ℝ) : F.Blocks →ₗ[ℝ] J :=
  (ContinuousLinearMap.apply ℝ J (F.diag a)).toLinearMap ∘ₗ AcBlk F κ

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
lemma range_codeD (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) :
    LinearMap.range (codeD F κ a) =
      ⨆ p : {p : Pair ι // a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2}, F.blk p.1.1.1 p.1.1.2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem spectral_code_rank (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) :
    HasFDerivAt (fun q : J => ∑ i, a i • queryEffect q (fun i => κ i • F.c i) i)
      ((ContinuousLinearMap.apply ℝ J (F.diag a)).comp (Ac (F.diag κ))) e ∧
      (∀ h, codeD F κ a h = ∑ p : Pair ι,
        (a p.1.1 - a p.1.2) • contrast (κ p.1.1) (κ p.1.2) • (h p : J)) ∧
      LinearMap.range (codeD F κ a) =
        ⨆ p : {p : Pair ι // a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2}, F.blk p.1.1.1 p.1.1.2 ∧
      finrank ℝ (LinearMap.range (codeD F κ a)) =
        ∑ p : Pair ι with a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2, finrank ℝ (F.blk p.1.1 p.1.2)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem spectral_code_determines (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ)
    (q : ocone J) :
    transporter q.1 (F.diag κ) (F.diag a) = (effectFrame F hκ q).diag a ∧
      (Function.Injective a → ∀ G : Frame J ι,
        G.diag a = transporter q.1 (F.diag κ) (F.diag a) → G = effectFrame F hκ q) ∧
      ((∀ i, 0 < a i) → F.diag a ∈ ocone J ∧ transporter q.1 (F.diag κ) (F.diag a) ∈ ocone J)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem codeD_injective_iff (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) :
    Function.Injective (codeD F κ a) ↔
      ∀ p : Pair ι, F.blk p.1.1 p.1.2 ≠ ⊥ → a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem visibility_generic (F : Frame J ι) :
    (IsOpen {x : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 < x.1 i) ∧ Function.Injective (codeD F x.1 x.2)} ∧
      {x : (ι → ℝ) × (ι → ℝ) | ∀ i, 0 < x.1 i} ⊆ closure
        {x : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 < x.1 i) ∧ Function.Injective (codeD F x.1 x.2)}) ∧
      IsOpen {x : (ι → ℝ) × (ι → ℝ) | ((∀ i, 0 < x.1 i) ∧ ∀ i, 0 < x.2 i) ∧
        Function.Injective (codeD F x.1 x.2)} ∧
      {x : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 < x.1 i) ∧ ∀ i, 0 < x.2 i} ⊆ closure
        {x : (ι → ℝ) × (ι → ℝ) | ((∀ i, 0 < x.1 i) ∧ ∀ i, 0 < x.2 i) ∧
          Function.Injective (codeD F x.1 x.2)}
```

```lean
-- Carriers.lean
theorem Albert.code_rank {κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) (a : Fin 3 → ℝ) :
    finrank ℝ (LinearMap.range (codeD F κ a)) =
      8 * (univ.filter fun p : Pair (Fin 3) => a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2).card
```

## Theorem 9.15 (exact additive moments)

For `k_j ∈ Ω̄`, `K = ∑ k_j ∈ Ω`, `V_j = a_j e` and `M = ∑ a_j k_j` the output is `O(q) = ∑ a_j E_j(q) = P(S^{-1/2}) P(q^{1/2}) M` (42). It depends on the sequence only through `(K, M)`, which add over blocks. If all `a_j ≥ 0`, then `M ∈ Ω̄` and `O(q) ∈ Ω̄`. The same holds for `d` value channels with `𝖬 = ∑ k_j ⊗ a_j`.

```lean
-- Instrument.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def queryEffect (q : J) (k : m → J) (j : m) : J :=
  effect (fun i => P (jsqrt q) (k i)) j

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem additive_moments (q : J) {k : m → J} (hk : ∀ j, k j ∈ cone J) (a : m → ℝ) :
    instrumentAdj (queryEffect q k) (WithLp.toLp 2 fun j => a j • e) =
        ∑ j, a j • queryEffect q k j ∧
      ∑ j, a j • queryEffect q k j =
        P (jisqrt (score J q (∑ i, k i))) (P (jsqrt q) (∑ j, a j • k j)) ∧
      ((∀ j, 0 ≤ a j) → ∑ j, a j • k j ∈ cone J ∧
        instrumentAdj (queryEffect q k) (WithLp.toLp 2 fun j => a j • e) ∈ cone J)

noncomputable def moments (k : m → J) (a : m → ℝ) (B : Finset m) : J × J :=
  (∑ j ∈ B, k j, ∑ j ∈ B, a j • k j)

theorem moments_union [DecidableEq m] (k : m → J) (a : m → ℝ) {B C : Finset m}
    (h : Disjoint B C) : moments k a (B ∪ C) = moments k a B + moments k a C

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem output_of_moments {n : Type*} [Fintype n] (q : J) {k : m → J} {k' : n → J}
    (hk : ∀ j, k j ∈ cone J) (hk' : ∀ j, k' j ∈ cone J) {a : m → ℝ} {a' : n → ℝ}
    (h : moments k a univ = moments k' a' univ) :
    instrumentAdj (queryEffect q k) (WithLp.toLp 2 fun j => a j • e) =
      instrumentAdj (queryEffect q k') (WithLp.toLp 2 fun j => a' j • e)

noncomputable def tensorChannel {d : Type*} (α : d) : J ⊗[ℝ] (d → ℝ) →ₗ[ℝ] J :=
  (TensorProduct.rid ℝ J).toLinearMap ∘ₗ LinearMap.lTensor J (LinearMap.proj α)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem additive_moments_channels {d : Type*} (q : J) {k : m → J} (hk : ∀ j, k j ∈ cone J)
    (a : m → d → ℝ) :
    (∀ α, instrumentAdj (queryEffect q k) (WithLp.toLp 2 fun j => a j α • e) =
        P (jisqrt (score J q (∑ i, k i))) (P (jsqrt q)
          (tensorChannel α (∑ j, k j ⊗ₜ[ℝ] a j)))) ∧
      ∑ j, queryEffect q k j ⊗ₜ[ℝ] a j =
        LinearMap.rTensor (d → ℝ) (P (jisqrt (score J q (∑ i, k i))) ∘ₗ P (jsqrt q))
          (∑ j, k j ⊗ₜ[ℝ] a j)
```

## Lemma 9.16 (curvature of an orthogonal orbit)

For a smooth orthogonal representation `ρ`, a `C²` curve `g(t)` with `g(0) = 1`, `X = d/dt ρ(g(t))` at `0` and `f(t) = ⟨v, ρ(g(t)) v⟩`: `f'(0) = 0`, `f''(0) = -‖Xv‖²`. For a one-parameter subgroup `f` is even. The Lean statement is for a curve of orthogonal operators that is `C²` at `0`.

```lean
-- Orbit.lean
theorem sphere_curvature {u : ℝ → H} (hu : ContDiffAt ℝ 2 u 0) (hn : ∀ t, ‖u t‖ = ‖u 0‖) :
    deriv (fun t => ⟪u 0, u t⟫_ℝ) 0 = 0 ∧
      deriv (deriv fun t => ⟪u 0, u t⟫_ℝ) 0 = -‖deriv u 0‖ ^ 2 ∧
      (fun t => ⟪u 0, u t⟫_ℝ - (‖u 0‖ ^ 2 - t ^ 2 / 2 * ‖deriv u 0‖ ^ 2)) =O[𝓝 0]
        fun t => t ^ 3

theorem orbit_curvature {U : ℝ → H →L[ℝ] H} (hU : ContDiffAt ℝ 2 U 0) (h0 : U 0 = 1)
    (ho : ∀ t x, ‖U t x‖ = ‖x‖) (v : H) :
    deriv (fun t => ⟪v, U t v⟫_ℝ) 0 = 0 ∧
      deriv (deriv fun t => ⟪v, U t v⟫_ℝ) 0 = -‖deriv U 0 v‖ ^ 2 ∧
      deriv (deriv fun t => ⟪v, U t v⟫_ℝ) 0 ≤ 0 ∧
      (deriv (deriv fun t => ⟪v, U t v⟫_ℝ) 0 = 0 ↔ deriv U 0 v = 0) ∧
      (fun t => ⟪v, U t v⟫_ℝ - (‖v‖ ^ 2 - t ^ 2 / 2 * ‖deriv U 0 v‖ ^ 2)) =O[𝓝 0]
        fun t => t ^ 3

theorem orbit_even {U : ℝ → H →L[ℝ] H} (hU : ∀ s t, U (s + t) = U s * U t) (h0 : U 0 = 1)
    (ho : ∀ t x, ‖U t x‖ = ‖x‖) (v : H) : Function.Even fun t => ⟪v, U t v⟫_ℝ

theorem orbit_quartic [CompleteSpace H] {D : H →L[ℝ] H} (hD : ∀ x y, ⟪D x, y⟫_ℝ = -⟪x, D y⟫_ℝ)
    (ho : ∀ (t : ℝ) x, ‖NormedSpace.exp (t • D) x‖ = ‖x‖) (v : H) (t : ℝ) :
    |⟪v, NormedSpace.exp (t • D) v⟫_ℝ - (‖v‖ ^ 2 - t ^ 2 / 2 * ‖D v‖ ^ 2)| ≤
      ‖v‖ * ‖D (D (D (D v)))‖ * t ^ 4
```

## Proposition 9.17 (orbit kernels)

`k_v(q, q') = ⟨ρ(U(q, K)) v, ρ(U(q', K)) v⟩` is a positive semidefinite kernel on `Ω` with `k_v(q, q) = ‖v‖²`, and `k_v(e, exp_J(th)) = ‖v‖² - (t²/2) ‖dρ(A_K(h)) v‖² + O(t³)`; the second variation degenerates exactly on `A_K⁻¹(𝔰𝔱𝔞𝔟(v))`.

```lean
-- Representation.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def orbitKernel (ρ : JAut J →* (H →L[ℝ] H)) (K : ocone J) (v : H)
    (q q' : ocone J) : ℝ := ⟪ρ (Ut q K) v, ρ (Ut q' K) v⟫_ℝ

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem orbitKernel_posSemidef (ρ : JAut J →* (H →L[ℝ] H)) (K : ocone J) (v : H) :
    (∀ {κ : Type*} [Fintype κ] (q : κ → ocone J) (a : κ → ℝ),
      ∑ k, ∑ l, a k * a l * orbitKernel ρ K v (q k) (q l) =
        ‖∑ k, a k • ρ (Ut (q k) K) v‖ ^ 2) ∧
      ((∀ g x, ‖ρ g x‖ = ‖x‖) → ∀ q, orbitKernel ρ K v q q = ‖v‖ ^ 2)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem orbitKernel_variation {ρ : JAut J →* (H →L[ℝ] H)} (hρ : IsSmoothRep ρ)
    (ho : ∀ g x, ‖ρ g x‖ = ‖x‖) (K : ocone J) (v : H) (h : J) :
    let k := fun t : ℝ =>
      orbitKernel ρ K v ⟨e, e_mem_ocone⟩ ⟨jexp (t • h), jexp_mem_ocone _⟩
    let X : Der J := ⟨_, Ac_mem_Der K.2 h⟩
    deriv k 0 = 0 ∧ deriv (deriv k) 0 = -‖dRep ρ X v‖ ^ 2 ∧
      (deriv (deriv k) 0 = 0 ↔ X ∈ stabDer ρ v) ∧
      (fun t => k t - (‖v‖ ^ 2 - t ^ 2 / 2 * ‖dRep ρ X v‖ ^ 2)) =O[𝓝 0] fun t => t ^ 3
```

## Definition 9.18 and Proposition 9.19 (separation beyond individual spectra)

A map on tuples is spectrum-only if it factors through the individual spectra. Let `p = ∑ μ_k c_k` be an open state with `μ_1 > μ_2`, `q = p`, `q'` the state with `μ_1`, `μ_2` exchanged, and `V_1 ≠ V_2` in a vector space with a linear `Aut(J)`-action. The two-key effect families `(q, e - q)`, `(q', e - q')` give the outputs `O - O' = (μ_1 - μ_2)² (V_1 - V_2) ≠ 0`, while every spectrum-only mechanism returns the same value. The output is equivariant. (a) For frame-transitive `J` the states `q`, `q'` are in one orbit. (c) For `ℝ^r` they differ by a transposition of coordinates, and there is no continuous path of constant spectrum. (d) If `J_12 ≠ 0` there is an isospectral path `e^{tD} q` from `q` to `q'` along which the readout is not constant.

```lean
-- Separation.lean
-- assumes [FiniteDimensional ℝ J]
def SpectrumOnly {m X : Type*} (F : (m → J) → X) : Prop :=
  ∃ G : (m → Multiset ℝ) → X, ∀ x, F x = G fun j => spec (x j)

-- assumes [FiniteDimensional ℝ J]
lemma spectrumOnly_iff {m X : Type*} [Nonempty X] (F : (m → J) → X) :
    SpectrumOnly F ↔ ∀ x y : m → J, (∀ j, spec (x j) = spec (y j)) → F x = F y

noncomputable def layerOutput (ρ : J) (E : m → J) (V : m → W) : W := ∑ j, ⟪ρ, E j⟫_ℝ • V j

noncomputable def pairEffect (q : J) : Fin 2 → J := ![q, e - q]

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem layerOutput_equivariant (ρW : JAut J →* Module.End ℝ W) (g : JAut J) (ρ : J) (E : m → J)
    (V : m → W) :
    (∀ j, ⟪g.1 ρ, g.1 (E j)⟫_ℝ = ⟪ρ, E j⟫_ℝ) ∧
      layerOutput (g.1 ρ) (fun j => g.1 (E j)) (fun j => ρW g (V j)) = ρW g (layerOutput ρ E V) ∧
      layerOutput (g.1 ρ) (fun j => g.1 (E j)) V = layerOutput ρ E V

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem separation (F : Frame J ι) {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) (h1 : ∑ k, μ k = 1) {i j : ι}
    (hij : i ≠ j) (hne : μ i ≠ μ j) (V : Fin 2 → W) (hV : V 0 ≠ V 1) :
    let p := F.diag μ
    let q' := F.diag (μ ∘ Equiv.swap i j)
    (p ∈ stateO J ∧ q' ∈ stateO J) ∧
      (∀ k, pairEffect p k ∈ cone J ∧ pairEffect q' k ∈ cone J) ∧
      (∑ k, pairEffect p k = e ∧ ∑ k, pairEffect q' k = e) ∧
      (effect (pairEffect p) = pairEffect p ∧ effect (pairEffect q') = pairEffect q') ∧
      (layerOutput p (pairEffect p) V - layerOutput p (pairEffect q') V =
          (μ i - μ j) ^ 2 • (V 0 - V 1) ∧
        layerOutput p (pairEffect p) V ≠ layerOutput p (pairEffect q') V) ∧
      ((∀ k, 0 ≤ ⟪p, pairEffect p k⟫_ℝ ∧ 0 ≤ ⟪p, pairEffect q' k⟫_ℝ) ∧
        ∑ k, ⟪p, pairEffect p k⟫_ℝ = 1 ∧ ∑ k, ⟪p, pairEffect q' k⟫_ℝ = 1) ∧
      (spec p = spec q' ∧ ∀ k, spec (pairEffect p k) = spec (pairEffect q' k)) ∧
      ∀ {X : Type*} (G : (Option (Fin 2) → J) → X), SpectrumOnly G →
        G (fun o => o.elim p (pairEffect p)) = G (fun o => o.elim p (pairEffect q'))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem separation_orbit (hJ : FrameTransitive J) (F : Frame J ι) (μ : ι → ℝ) (i j : ι) :
    ∃ g : JAut J, g.1 (F.diag μ) = F.diag (μ ∘ Equiv.swap i j)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem separation_path (F : Frame J ι) {i j : ι} (hij : i ≠ j) (hJ : F.blk i j ≠ ⊥) (μ : ι → ℝ) :
    ∃ (D : J →ₗ[ℝ] J) (hD : D ∈ Der J), (expGroup hD 0).1 (F.diag μ) = F.diag μ ∧
      (expGroup hD (Real.pi / 2)).1 (F.diag μ) = F.diag (μ ∘ Equiv.swap i j) ∧
      (∀ t, spec ((expGroup hD t).1 (F.diag μ)) = spec (F.diag μ)) ∧
      (μ i ≠ μ j → ∃ t, ⟪F.diag μ, (expGroup hD t).1 (F.diag μ)⟫_ℝ ≠
        ⟪F.diag μ, (expGroup hD 0).1 (F.diag μ)⟫_ℝ) ∧
      (μ i ≠ μ j → ∀ V : Fin 2 → W, V 0 ≠ V 1 →
        ∃ t, layerOutput (F.diag μ) (pairEffect ((expGroup hD t).1 (F.diag μ))) V ≠
          layerOutput (F.diag μ) (pairEffect ((expGroup hD 0).1 (F.diag μ))) V)
```

```lean
-- Carriers.lean
theorem eucl_exchange [DecidableEq ι] :
    (∀ (μ : ι → ℝ) (i j : ι), (permAut (Equiv.swap i j)).1 ((stdFrame (ι := ι)).diag μ) =
      (stdFrame (ι := ι)).diag (μ ∘ Equiv.swap i j)) ∧
    ∀ γ : ℝ → EuclideanSpace ℝ ι, Continuous γ → (∀ t, spec (γ t) = spec (γ 0)) →
      ∀ t, γ t = γ 0
```

## Lemma 9.20 (rank-two exchange)

For `z ∈ J_ij` with `‖z‖² = 2` and `D = 4 [L_z, L_{c_i}]`: `z² = c_i + c_j`, `D c_i = z`, `D c_j = -z`, `D z = 2(c_j - c_i)`, `D c_k = 0` for the other `k`; `e^{tD}` rotates `c_i`, `c_j` with angular speed 2, and `e^{(π/2)D}` exchanges them and fixes the other members of the frame.

```lean
-- Exchange.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem exchange_derivation (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J} (hz : z ∈ F.blk i j)
    (hn : ‖z‖ ^ 2 = 2) :
    z ∘ⱼ z = F.c i + F.c j ∧ frameDer z (F.c i) (F.c i) = z ∧ frameDer z (F.c i) (F.c j) = -z ∧
      frameDer z (F.c i) z = (2 : ℝ) • (F.c j - F.c i) ∧
      (∀ k, k ≠ i → k ≠ j → frameDer z (F.c i) (F.c k) = 0) ∧
      frameDer z (F.c i) (F.c i + F.c j) = 0 ∧
      frameDer z (F.c i) (F.c i - F.c j) = (2 : ℝ) • z

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem exchange_rotation (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J} (hz : z ∈ F.blk i j)
    (hn : ‖z‖ ^ 2 = 2) (t : ℝ) :
    (expGroup (frameDer_mem z (F.c i)) t).1 (F.c i) = (1 / 2 : ℝ) • (F.c i + F.c j) +
        (Real.cos (2 * t) / 2) • (F.c i - F.c j) + (Real.sin (2 * t) / 2) • z ∧
      (expGroup (frameDer_mem z (F.c i)) t).1 (F.c j) = (1 / 2 : ℝ) • (F.c i + F.c j) -
        (Real.cos (2 * t) / 2) • (F.c i - F.c j) - (Real.sin (2 * t) / 2) • z ∧
      ∀ k, k ≠ i → k ≠ j → (expGroup (frameDer_mem z (F.c i)) t).1 (F.c k) = F.c k

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem exchange_swap [DecidableEq ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J}
    (hz : z ∈ F.blk i j) (hn : ‖z‖ ^ 2 = 2) (k : ι) :
    (expGroup (frameDer_mem z (F.c i)) (Real.pi / 2)).1 (F.c k) = F.c (Equiv.swap i j k)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem exchange_path [DecidableEq ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J}
    (hz : z ∈ F.blk i j) (hn : ‖z‖ ^ 2 = 2) (μ : ι → ℝ) :
    (expGroup (frameDer_mem z (F.c i)) 0).1 (F.diag μ) = F.diag μ ∧
      (expGroup (frameDer_mem z (F.c i)) (Real.pi / 2)).1 (F.diag μ) =
        F.diag (μ ∘ Equiv.swap i j) ∧
      ∀ t, spec ((expGroup (frameDer_mem z (F.c i)) t).1 (F.diag μ)) = spec (F.diag μ)
```

## Proposition 9.21 (second variation of the overlap)

For an open state `p = ∑ μ_k c_k` with distinct `μ_k`, a nonzero frame tangent `z`, `D_z = ∑ 4 [L_{z_ij}, L_{c_i}]` and `q(t) = exp(tD_z) p`: the spectrum of `q(t)` is constant, `q(t)` and `e - q(t)` stay in the cone, `D_z p = ∑ (μ_i - μ_j) z_ij`, the second derivative of `⟨p, q(t)⟩` at `0` is `-∑ (μ_i - μ_j)² ‖z_ij‖² < 0`, the function is even with a remainder `O(t⁴)`, and the first outcome probability of the layer is not constant.

```lean
-- Separation.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem overlap_variation (F : Frame J ι) {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) (h1 : ∑ k, μ k = 1)
    (hi : Function.Injective μ) {z : F.Blocks} (hz : z ≠ 0) :
    let p := F.diag μ
    let D := F.tanDer z
    let q := fun t : ℝ => (expGroup (F.tanDer_mem z) t).1 p
    let f := fun t : ℝ => ⟪p, q t⟫_ℝ
    let s := ∑ p : Pair ι, (μ p.1.1 - μ p.1.2) ^ 2 * ‖z p‖ ^ 2
    (∀ t, spec (q t) = spec p) ∧ (∀ t, q t ∈ cone J ∧ e - q t ∈ cone J) ∧
      D p = ∑ p : Pair ι, (μ p.1.1 - μ p.1.2) • (z p : J) ∧
      (deriv f 0 = 0 ∧ deriv (deriv f) 0 = -‖D p‖ ^ 2 ∧ ‖D p‖ ^ 2 = s ∧ 0 < s) ∧
      (∀ t, f (-t) = f t) ∧
      (∀ t, |f t - (⟪p, p⟫_ℝ - 1 / 2 * s * t ^ 2)| ≤ ‖p‖ * ‖D (D (D (D p)))‖ * t ^ 4) ∧
      ∃ t, f t ≠ f 0
```

## Corollary 9.22 (Albert triality channels)

For `H₃(𝕆)` the three Peirce blocks have dimension 8 and together span the 24-dimensional frame tangent, and `rank DO(e) = 8 #{ij : κ_i ≠ κ_j, a_i ≠ a_j}`. The three blocks are inequivalent as modules of the stabilizer of the frame; in Lean this is proved for the blocks of every frame of every `J`. The stabilizer of the diagonal frame consists of the maps that act on the entries at `(2, 3)`, `(3, 1)`, `(1, 2)` by the triples `(α_1, α_2, α_3)` with `(α_1 x)(α_2 y) = conj (α_3 (conj (x y)))`. The `α_i` are isometries of determinant one, every element of `SO(8)` is an `α_1`, and exactly two triples lie over it. So the stabilizer is a double cover of `SO(8)`.

```lean
-- Carriers.lean
theorem Albert.channels : finrank ℝ (F.blk 0 1) = 8 ∧ finrank ℝ (F.blk 0 2) = 8 ∧
    finrank ℝ (F.blk 1 2) = 8 ∧ finrank ℝ (LinearMap.range F.tangent) = 24
```

```lean
-- Triality.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem Frame.blocks_inequivalent (F : Frame J ι) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : ({i, j} : Set ι) ≠ {k, l}) (T : F.blk i j →ₗ[ℝ] F.blk k l)
    (hT : ∀ g : JAut J, (∀ n, g.1 (F.c n) = F.c n) → ∀ v w : F.blk i j, (w : J) = g.1 v →
      (T w : J) = g.1 (T v)) : T = 0

noncomputable def Albert.ent₁ : Oct ℝ →ₗ[ℝ] Albert := coordEquiv.symm.toLinearMap ∘ₗ
  .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inl ℝ _ _

@[inherit_doc Albert.ent₁]
noncomputable def Albert.ent₂ : Oct ℝ →ₗ[ℝ] Albert := coordEquiv.symm.toLinearMap ∘ₗ
  .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inl ℝ _ _

@[inherit_doc Albert.ent₁]
noncomputable def Albert.ent₃ : Oct ℝ →ₗ[ℝ] Albert := coordEquiv.symm.toLinearMap ∘ₗ
  .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _

theorem Albert.blk_diagFrame : diagFrame.blk 1 2 = LinearMap.range ent₁ ∧
    diagFrame.blk 0 2 = LinearMap.range ent₂ ∧ diagFrame.blk 0 1 = LinearMap.range ent₃

structure Albert.IsTriality (α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) : Prop where
  iso₁ : ∀ x y, Oct.form ℝ (α₁ x) (α₁ y) = Oct.form ℝ x y
  iso₂ : ∀ x y, Oct.form ℝ (α₂ x) (α₂ y) = Oct.form ℝ x y
  iso₃ : ∀ x y, Oct.form ℝ (α₃ x) (α₃ y) = Oct.form ℝ x y
  rel : ∀ x y, α₁ x * α₂ y = star (α₃ (star (x * y)))

theorem Albert.stabilizer_iff (g : Albert ≃ₗ[ℝ] Albert) :
    (g ∈ autGroup Albert ∧ ∀ i, g (diagFrame.c i) = diagFrame.c i) ↔
      ∃ α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ, IsTriality α₁ α₂ α₃ ∧ ∀ α β γ x₁ x₂ x₃,
        g (mk α β γ x₁ x₂ x₃) = mk α β γ (α₁ x₁) (α₂ x₂) (α₃ x₃)

theorem Albert.existsUnique_of_triality {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    ∃! g : JAut Albert, ∀ α β γ x₁ x₂ x₃,
      g.1 (mk α β γ x₁ x₂ x₃) = mk α β γ (α₁ x₁) (α₂ x₂) (α₃ x₃)

lemma Albert.IsTriality.cyc {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    IsTriality α₂ α₃ α₁
```

```lean
-- TrialityDet.lean
theorem Albert.IsTriality.det_eq_one {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    LinearMap.det α₁ = 1 ∧ LinearMap.det α₂ = 1 ∧ LinearMap.det α₃ = 1
```

```lean
-- TrialityCover.lean
lemma Albert.IsTriality.conj {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    IsTriality (octStar ∘ₗ α₁ ∘ₗ octStar) (octStar ∘ₗ α₃ ∘ₗ octStar)
      (octStar ∘ₗ α₂ ∘ₗ octStar)

theorem Albert.exists_triality_iff (α : Oct ℝ →ₗ[ℝ] Oct ℝ) :
    (∃ α₂ α₃, IsTriality α α₂ α₃) ↔
      (∀ x y, Oct.form ℝ (α x) (α y) = Oct.form ℝ x y) ∧ LinearMap.det α = 1

theorem Albert.IsTriality.eq_or_neg {α₁ α₂ α₃ β₂ β₃ : Oct ℝ →ₗ[ℝ] Oct ℝ}
    (h : IsTriality α₁ α₂ α₃) (h' : IsTriality α₁ β₂ β₃) :
    (β₂ = α₂ ∧ β₃ = α₃) ∨ (β₂ = -α₂ ∧ β₃ = -α₃)

theorem Albert.stabilizer_double_cover {α : Oct ℝ →ₗ[ℝ] Oct ℝ}
    (hα : ∀ x y, Oct.form ℝ (α x) (α y) = Oct.form ℝ x y) (hd : LinearMap.det α = 1) :
    ∃ g₁ g₂ : JAut Albert, g₁ ≠ g₂ ∧ ∀ g : JAut Albert,
      ((∀ i, g.1 (diagFrame.c i) = diagFrame.c i) ∧ ∀ x, g.1 (ent₁ x) = ent₁ (α x)) ↔
        g = g₁ ∨ g = g₂
```

## Corollary 9.22, the stabilizer of a frame is connected

The stabilizer of a frame, as a set of operators on `H₃(𝕆)`, is path connected, for the diagonal frame and for every frame. With `Albert.stabilizer_double_cover` it is a connected double cover of `SO(8)`. The proof joins the triple of every unit octonion to the identity along the sphere `S⁷` and uses an induction principle for the triality triples.

```lean
-- TrialityConnected.lean
def Frame.stab (F : Frame J ι) : Subgroup (JAut J) where
  carrier := {g | ∀ i, g.1 (F.c i) = F.c i}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g h} hg hh i => by rw [JAut.coe_mul_apply, hh, hg]
  inv_mem' := fun {g} hg i => by
    have h := g.coe_inv_apply (F.c i)
    rwa [hg] at h

def Frame.stabSet (F : Frame J ι) : Set (J →L[ℝ] J) := {A | ∃ g ∈ F.stab, ∀ x, A x = g.1 x}

theorem Albert.IsTriality.induction
    {P : (Oct ℝ →ₗ[ℝ] Oct ℝ) → (Oct ℝ →ₗ[ℝ] Oct ℝ) → (Oct ℝ →ₗ[ℝ] Oct ℝ) → Prop}
    (hP : ∀ {α₁ α₂ α₃}, P α₁ α₂ α₃ → IsTriality α₁ α₂ α₃)
    (hone : P .id .id .id)
    (hunit : ∀ u, Oct.form ℝ u u = 1 →
      P (-(octRefl u ∘ₗ octStar)) (octLs u) (octStar ∘ₗ octL u ∘ₗ octStar))
    (hcomp : ∀ {α₁ α₂ α₃ β₁ β₂ β₃}, P α₁ α₂ α₃ → P β₁ β₂ β₃ →
      P (α₁ ∘ₗ β₁) (α₂ ∘ₗ β₂) (α₃ ∘ₗ β₃))
    (hconj : ∀ {α₁ α₂ α₃}, P α₁ α₂ α₃ →
      P (octStar ∘ₗ α₁ ∘ₗ octStar) (octStar ∘ₗ α₃ ∘ₗ octStar) (octStar ∘ₗ α₂ ∘ₗ octStar))
    {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) : P α₁ α₂ α₃

theorem Albert.isPathConnected_stabSet_diag : IsPathConnected diagFrame.stabSet

theorem Albert.isPathConnected_stabSet {ι : Type*} [Fintype ι] (F : Frame Albert ι) :
    IsPathConnected F.stabSet
```

## Corollary 9.22, the stabilizer is `Spin(8)` with the vector and the two half-spin representations

`octQ` is the norm of `𝕆`. There is an isomorphism `Φ` of Mathlib's `spinGroup octQ` onto the stabilizer of the diagonal frame, and `Φ g` acts on the entries at `(2, 3)`, `(3, 1)`, `(1, 2)` by `spinVec g`, `spinSnd g`, `spinFst g`. Here `ι(spinVec g y) = g ι(y) g⁻¹`, and `spinor g (a, b) = (conj (spinFst g (conj a)), spinSnd g b)` on the module `𝕆 × 𝕆` on which the vector `x` acts by `(a, b) ↦ (x b, conj x a)`. The Clifford algebra is the algebra of all linear maps of `𝕆 × 𝕆` (`spinor_bijective`), so this is the spinor module. The stabilizer of every frame is isomorphic to the spin group. `Φ` is an isomorphism of groups; Mathlib has no topology on the Clifford algebra.

```lean
-- SpinorModule.lean
noncomputable def octQ : QuadraticForm ℝ (Oct ℝ) := (Oct.form ℝ).toQuadraticMap

noncomputable def spinor : CliffordAlgebra octQ →ₐ[ℝ] Module.End ℝ (Oct ℝ × Oct ℝ) :=
  CliffordAlgebra.lift octQ ⟨spinorι, spinorι_sq⟩

lemma octQ_octOf (c : Fin 8 → ℝ) : octQ (octOf c) = ∑ i, c i ^ 2

lemma spinor_ι (x a b : Oct ℝ) : spinor (ι octQ x) (a, b) = (x * b, star x * a)

theorem spinor_bijective : Function.Bijective spinor
```

```lean
-- SpinEight.lean
noncomputable def spinVec (g : CliffordAlgebra octQ) : Oct ℝ →ₗ[ℝ] Oct ℝ :=
  LinearMap.fst ℝ _ _ ∘ₗ LinearMap.applyₗ ((0 : Oct ℝ), (1 : Oct ℝ)) ∘ₗ spinor.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ g ∘ₗ LinearMap.mulRight ℝ (star g) ∘ₗ ι octQ

noncomputable def spinSnd (g : CliffordAlgebra octQ) : Oct ℝ →ₗ[ℝ] Oct ℝ :=
  LinearMap.snd ℝ _ _ ∘ₗ spinor g ∘ₗ LinearMap.inr ℝ _ _

noncomputable def spinFst (g : CliffordAlgebra octQ) : Oct ℝ →ₗ[ℝ] Oct ℝ :=
  octStar ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ spinor g ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ octStar

lemma ι_spinVec {g : CliffordAlgebra octQ} (hg : g ∈ spinGroup octQ) (y : Oct ℝ) :
    ι octQ (spinVec g y) = g * ι octQ y * star g

lemma spinor_even {g : CliffordAlgebra octQ} (hg : g ∈ evenOdd octQ 0) (a b : Oct ℝ) :
    spinor g (a, b) = (star (spinFst g (star a)), spinSnd g b)

theorem spin_isTriality {g : CliffordAlgebra octQ} (hg : g ∈ spinGroup octQ) :
    IsTriality (spinVec g) (spinSnd g) (spinFst g)

theorem Albert.IsTriality.exists_spin {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    ∃ g ∈ spinGroup octQ, spinVec g = α₁ ∧ spinSnd g = α₂ ∧ spinFst g = α₃

theorem Albert.spinGroup_mulEquiv_stab :
    ∃ Φ : spinGroup octQ ≃* diagFrame.stab,
      ∀ (g : spinGroup octQ) (a b c : ℝ) (x₁ x₂ x₃ : Oct ℝ),
        (Φ g).1.1 (mk a b c x₁ x₂ x₃) =
          mk a b c (spinVec g x₁) (spinSnd g x₂) (spinFst g x₃)

theorem Albert.nonempty_spinGroup_mulEquiv_stab {ι : Type*} [Fintype ι] (F : Frame Albert ι) :
    Nonempty (spinGroup octQ ≃* F.stab)
```

```lean
-- CliffordCenter.lean
-- assumes [CharZero K]; [Finite ι']
theorem clifford_even_central (hQ : ∀ i, ∃ (t : K) (x : M), b.coord i = t • Q.polarBilin x)
    {a : CliffordAlgebra Q} (ha : a ∈ evenOdd Q 0) (hc : ∀ x, ι Q x * a = a * ι Q x) :
    ∃ c : K, a = algebraMap K _ c

-- assumes [CharZero K]; [Finite κ]
theorem clifford_ideal_eq_bot (hQ : ∀ i, ∃ (t : K) (x : M), b.coord i = t • Q.polarBilin x)
    {S : Submodule K (CliffordAlgebra Q)} (hl : ∀ x, ∀ a ∈ S, ι Q x * a ∈ S)
    (hr : ∀ x, ∀ a ∈ S, a * ι Q x ∈ S) (hi : ∀ a ∈ S, involute a ∈ S)
    (h1 : (1 : CliffordAlgebra Q) ∉ S) : S = ⊥
```

## Proposition 9.23 (Peirce projectors)

`Π_ij = 4 L_{c_i} L_{c_j}` is the orthogonal projection onto `J_ij`, and `Π_𝔉 = ∑_{i<j} Π_ij` the one onto the frame tangent. `Tr Π_ij = d_ij`, `Tr Π_𝔉 = dim J - r`, and `Π_ij Π_kl = 0` for distinct pairs.

```lean
-- Kernels.lean
structure IsOrthProj (A : J →L[ℝ] J) : Prop where
  symm : A.toLinearMap.IsSymmetric
  sq : A * A = A

noncomputable def opTr (A : J →L[ℝ] J) : ℝ := LinearMap.trace ℝ J A.toLinearMap

-- assumes [FiniteDimensional ℝ J]
noncomputable def hsNormSq (A : J →L[ℝ] J) : ℝ :=
  LinearMap.trace ℝ J (LinearMap.adjoint A.toLinearMap ∘ₗ A.toLinearMap)

-- assumes [FiniteDimensional ℝ J]
noncomputable def Frame.Pij (F : Frame J ι) (i j : ι) : J →L[ℝ] J := clm (F.proj i j)

-- assumes [FiniteDimensional ℝ J]
noncomputable def Frame.PFrm (F : Frame J ι) : J →L[ℝ] J := ∑ p : Pair ι, F.Pij p.1.1 p.1.2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem peirce_projectors (F : Frame J ι) :
    (∀ i j, i ≠ j → IsOrthProj (F.Pij i j) ∧
      LinearMap.range (F.Pij i j).toLinearMap = F.blk i j ∧
      opTr (F.Pij i j) = finrank ℝ (F.blk i j)) ∧
      IsOrthProj F.PFrm ∧ LinearMap.range F.PFrm.toLinearMap = LinearMap.range F.offDiag ∧
      opTr F.PFrm = finrank ℝ J - rank J ∧
      ∀ p q : Pair ι, p ≠ q → F.Pij p.1.1 p.1.2 * F.Pij q.1.1 q.1.2 = 0
```

## Theorem 9.24 (positive kernels from transported Peirce projections)

For `Π = Π_ij` or `Π_𝔉`, `Π(q) = U(q, K) Π U(q, K)⁻¹`, `𝒦(q, q') = Tr(Π(q) Π(q'))`, `δ = Tr Π`: (a) `Π(q)` is an orthogonal projection and `𝒦` is positive semidefinite; (b) `𝒦(q, q) = δ`, `0 ≤ 𝒦 ≤ δ`, with `𝒦(q, q') = δ` iff `Π(q) = Π(q')`; (c) `𝒦(e, exp_J(th)) = δ - (t²/2) ‖[A_K(h), Π]‖² + O(t³)`; (d) `[A_K(h), Π_𝔉] = 0` iff `A_K(h) = 0`; (e) `𝒦` is unchanged under a simultaneous transport by `g ∈ Aut(J)`.

```lean
-- Kernels.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def transported (A : J →L[ℝ] J) (K q : ocone J) : J →L[ℝ] J := conjRep (Ut q K) A

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def projKernel (A : J →L[ℝ] J) (K q q' : ocone J) : ℝ :=
  opTr (transported A K q * transported A K q')

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem projKernel_posSemidef {A : J →L[ℝ] J} (hA : IsOrthProj A) (K : ocone J) :
    (∀ q, IsOrthProj (transported A K q)) ∧
      (∀ q, LinearMap.range (transported A K q).toLinearMap =
        (LinearMap.range A.toLinearMap).map (transporter q.1 K.1)) ∧
      ∀ {κ : Type*} [Fintype κ] (q : κ → ocone J) (a : κ → ℝ),
        ∑ k, ∑ l, a k * a l * projKernel A K (q k) (q l) =
            hsNormSq (∑ k, a k • transported A K (q k)) ∧
          0 ≤ hsNormSq (∑ k, a k • transported A K (q k))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem projKernel_bounds {A : J →L[ℝ] J} (hA : IsOrthProj A) (K : ocone J) :
    (∀ q, projKernel A K q q = opTr A) ∧
      ∀ q q', 0 ≤ projKernel A K q q' ∧ projKernel A K q q' ≤ opTr A ∧
        (projKernel A K q q' = opTr A ↔ transported A K q = transported A K q')

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem projKernel_variation {A : J →L[ℝ] J} (hA : IsOrthProj A) (K : ocone J) (h : J) :
    let k := fun t : ℝ => projKernel A K ⟨e, e_mem_ocone⟩ ⟨jexp (t • h), jexp_mem_ocone _⟩
    let B := Ac K.1 h * A - A * Ac K.1 h
    deriv k 0 = 0 ∧ deriv (deriv k) 0 = -hsNormSq B ∧ deriv (deriv k) 0 ≤ 0 ∧
      (deriv (deriv k) 0 = 0 ↔ B = 0) ∧
      (fun t => k t - (opTr A - t ^ 2 / 2 * hsNormSq B)) =O[𝓝 0] fun t => t ^ 3

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem total_projector_degeneracy (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    (∀ h, AcBlk F κ h * F.PFrm - F.PFrm * AcBlk F κ h = 0 ↔ AcBlk F κ h = 0) ∧
      (∀ h, AcBlk F κ h * F.PFrm - F.PFrm * AcBlk F κ h = 0 ↔
        ∀ p : Pair ι, κ p.1.1 ≠ κ p.1.2 → h p = 0) ∧
      (Function.Injective κ → ∀ h : F.Blocks, h ≠ 0 →
        deriv (deriv fun t : ℝ => projKernel F.PFrm ⟨F.diag κ, F.diag_mem_ocone.2 hκ⟩
          ⟨e, e_mem_ocone⟩ ⟨jexp (t • F.offDiag h), jexp_mem_ocone _⟩) 0 < 0)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem projKernel_equivariant (g : JAut J) (A : J →L[ℝ] J) (K q q' : ocone J) :
    projKernel (conjRep g A) (g.act K) (g.act q) (g.act q') = projKernel A K q q'

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem peirce_kernels (F : Frame J ι) (K : ocone J) :
    (∀ p : Pair ι, ∀ {N : Type*} [Fintype N] (q : N → ocone J) (a : N → ℝ),
      0 ≤ ∑ k, ∑ l, a k * a l * projKernel (F.Pij p.1.1 p.1.2) K (q k) (q l)) ∧
      (∀ {N : Type*} [Fintype N] (q : N → ocone J) (a : N → ℝ),
        0 ≤ ∑ k, ∑ l, a k * a l * projKernel F.PFrm K (q k) (q l)) ∧
      (∀ p : Pair ι, ∀ q, projKernel (F.Pij p.1.1 p.1.2) K q q = finrank ℝ (F.blk p.1.1 p.1.2)) ∧
      (∀ q, projKernel F.PFrm K q q = finrank ℝ J - rank J) ∧
      ∀ (g : JAut J) (q q' : ocone J),
        (∀ i j, projKernel ((F.map g).Pij i j) (g.act K) (g.act q) (g.act q') =
          projKernel (F.Pij i j) K q q') ∧
        projKernel (F.map g).PFrm (g.act K) (g.act q) (g.act q') = projKernel F.PFrm K q q'
```

```lean
-- Carriers.lean
theorem Albert.kernels (K q : ocone Albert) :
    (∀ p : Pair (Fin 3), projKernel (F.Pij p.1.1 p.1.2) K q q = 8) ∧
      projKernel F.PFrm K q q = 24 ∧ crossKernel F K q q = (8 : ℝ) • 1
```

## Proposition 9.25 (the cross-channel Gram kernel)

`𝐊(q, q')_{αβ} = Tr(Π_α(q) Π_β(q'))` for `α = (i, j)`, `i < j`. (a) `𝐊(q, q') = Φ(q)* Φ(q')`, so `𝐊` is a positive semidefinite operator-valued kernel. (b) `𝐊(q, q) = diag(d_α)`. (c) `𝒦_α = 𝐊_αα` and `𝒦_𝔉 = ∑ 𝐊_αβ`. (d) An automorphism that permutes the frame conjugates `𝐊` by the induced permutation.

```lean
-- Kernels.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def crossEntry (F : Frame J ι) (K q q' : ocone J) (i j k l : ι) : ℝ :=
  opTr (transported (F.Pij i j) K q * transported (F.Pij k l) K q')

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def crossKernel (F : Frame J ι) (K q q' : ocone J) : Matrix (Pair ι) (Pair ι) ℝ :=
  Matrix.of fun α β => crossEntry F K q q' α.1.1 α.1.2 β.1.1 β.1.2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def feature (F : Frame J ι) (K q : ocone J) (v : Pair ι → ℝ) : J →L[ℝ] J :=
  ∑ α, v α • transported (F.Pij α.1.1 α.1.2) K q

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem crossKernel_gram (F : Frame J ι) (K : ocone J) :
    (∀ q q' (v w : Pair ι → ℝ), dotProduct v ((crossKernel F K q q').mulVec w) =
      LinearMap.trace ℝ J (LinearMap.adjoint (feature F K q v).toLinearMap ∘ₗ
        (feature F K q' w).toLinearMap)) ∧
      ∀ {N : Type*} [Fintype N] (q : N → ocone J) (v : N → Pair ι → ℝ),
        ∑ k, ∑ l, dotProduct (v k) ((crossKernel F K (q k) (q l)).mulVec (v l)) =
          hsNormSq (∑ k, feature F K (q k) (v k)) ∧
        0 ≤ hsNormSq (∑ k, feature F K (q k) (v k))

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem crossKernel_diag (F : Frame J ι) (K q : ocone J) :
    crossKernel F K q q =
      Matrix.diagonal fun α : Pair ι => (finrank ℝ (F.blk α.1.1 α.1.2) : ℝ)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem crossKernel_sum (F : Frame J ι) (K q q' : ocone J) :
    (∀ α : Pair ι, projKernel (F.Pij α.1.1 α.1.2) K q q' = crossKernel F K q q' α α) ∧
      projKernel F.PFrm K q q' = ∑ α, ∑ β, crossKernel F K q q' α β ∧
      (crossKernel F K q q').trace = ∑ α : Pair ι, projKernel (F.Pij α.1.1 α.1.2) K q q'

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem crossKernel_permute (F : Frame J ι) (g : JAut J) (σ : Equiv.Perm ι)
    (hg : ∀ i, g.1 (F.c i) = F.c (σ i)) (K q q' : ocone J) :
    (∀ i j k l, crossEntry F (g.act K) (g.act q) (g.act q') (σ i) (σ j) (σ k) (σ l) =
      crossEntry F K q q' i j k l) ∧
      projKernel F.PFrm (g.act K) (g.act q) (g.act q') = projKernel F.PFrm K q q'
```

## Proposition 9.26 (when a layer has a noncontextual model)

(a) For primitive idempotents `c, c'` with `t = ⟨c, c'⟩ ∈ (0, 1)`, `c + c'` has the simple eigenvalues `1 ± √t` and `c - c'` the simple eigenvalues `±√(1-t)`; the effects `c, c'` and the four spectral states have no noncontextual model, since a model bounds the expression by 2 and its value is `2(√t + √(1-t)) > 2`. (b) For the aligned keys with `κ_i ≠ κ_j`, `0 ≠ h ∈ J_ij` and small `s ≠ 0`, the effects `E_i(e) = c_i` and `E_i(exp_J(sh))` are such a pair. (c) For `J` simple of rank `r ≥ 2` with multiplicity `d` and `β = 2/(2 + rd)`: if the smallest eigenvalue of each `Ê_j` is at least `(1-β) tr(Ê_j)/r`, the fragment with all queries and all states has a noncontextual model with a finite `Λ`.

```lean
-- Contextual.lean
structure NoncontextualModel (R 𝓔 : Set J) (Λ : Type*) [MeasurableSpace Λ] where
  /-- the probability measure of a state -/
  μ : J → Measure Λ
  /-- the response function of an effect -/
  ξ : J → Λ → ℝ
  prob : ∀ ρ ∈ R, IsProbabilityMeasure (μ ρ)
  meas : ∀ E ∈ insert e 𝓔, Measurable (ξ E)
  mem_Icc : ∀ E ∈ insert e 𝓔, ∀ l, ξ E l ∈ Set.Icc (0 : ℝ) 1
  repr : ∀ ρ ∈ R, ∀ E ∈ insert e 𝓔, ⟪ρ, E⟫_ℝ = ∫ l, ξ E l ∂(μ ρ)
  rel_state : ∀ (n : ℕ) (x : Fin n → J) (a : Fin n → ℝ), (∀ i, x i ∈ R) → ∑ i, a i • x i = 0 →
    ∀ A, MeasurableSet A → ∑ i, a i * (μ (x i)).real A = 0
  rel_effect : ∀ (n : ℕ) (x : Fin n → J) (a : Fin n → ℝ), (∀ i, x i ∈ insert e 𝓔) →
    ∑ i, a i • x i = 0 → ∀ l, ∑ i, a i * ξ (x i) l = 0
  unit : ∀ l, ξ e l = 1

theorem NoncontextualModel.bound {R 𝓔 : Set J} {Λ : Type*} [MeasurableSpace Λ]
    (M : NoncontextualModel R 𝓔 Λ) {c c' ρ₁ ρ₂ σ₁ σ₂ : J} (hc : c ∈ 𝓔) (hc' : c' ∈ 𝓔)
    (h₁ : ρ₁ ∈ R) (h₂ : ρ₂ ∈ R) (h₃ : σ₁ ∈ R) (h₄ : σ₂ ∈ R) (h : ρ₁ + ρ₂ = σ₁ + σ₂) :
    ⟪ρ₁ - ρ₂, c + c'⟫_ℝ + ⟪σ₁ - σ₂, c - c'⟫_ℝ ≤ 2

structure TwoSpectral (v : J) (a b : ℝ) (p q : J) : Prop where
  prim₁ : IsPrim p
  prim₂ : IsPrim q
  orth : p ∘ⱼ q = 0
  eq : v = a • p + b • q

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem two_prim_spectra {c c' : J} (hc : IsPrim c) (hc' : IsPrim c') (h0 : 0 < ⟪c, c'⟫_ℝ)
    (h1 : ⟪c, c'⟫_ℝ < 1) :
    ((∃ p q, TwoSpectral (c + c') (1 + √⟪c, c'⟫_ℝ) (1 - √⟪c, c'⟫_ℝ) p q) ∧
        (spec (c + c')).filter (· ≠ 0) = {1 + √⟪c, c'⟫_ℝ, 1 - √⟪c, c'⟫_ℝ}) ∧
      (∃ p q, TwoSpectral (c - c') (√(1 - ⟪c, c'⟫_ℝ)) (-√(1 - ⟪c, c'⟫_ℝ)) p q) ∧
        (spec (c - c')).filter (· ≠ 0) = {√(1 - ⟪c, c'⟫_ℝ), -√(1 - ⟪c, c'⟫_ℝ)}

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem no_model_of_two_prim {c c' : J} (hc : IsPrim c) (hc' : IsPrim c') (h0 : 0 < ⟪c, c'⟫_ℝ)
    (h1 : ⟪c, c'⟫_ℝ < 1) {ρ₁ ρ₂ σ₁ σ₂ : J}
    (hρ : TwoSpectral (c + c') (1 + √⟪c, c'⟫_ℝ) (1 - √⟪c, c'⟫_ℝ) ρ₁ ρ₂)
    (hσ : TwoSpectral (c - c') (√(1 - ⟪c, c'⟫_ℝ)) (-√(1 - ⟪c, c'⟫_ℝ)) σ₁ σ₂) :
    ρ₁ + ρ₂ = σ₁ + σ₂ ∧
      ⟪ρ₁ - ρ₂, c + c'⟫_ℝ + ⟪σ₁ - σ₂, c - c'⟫_ℝ = 2 * (√⟪c, c'⟫_ℝ + √(1 - ⟪c, c'⟫_ℝ)) ∧
      2 < 2 * (√⟪c, c'⟫_ℝ + √(1 - ⟪c, c'⟫_ℝ)) ∧
      ∀ (R 𝓔 : Set J), ρ₁ ∈ R → ρ₂ ∈ R → σ₁ ∈ R → σ₂ ∈ R → c ∈ 𝓔 → c' ∈ 𝓔 →
        ∀ (Λ : Type*) [MeasurableSpace Λ], IsEmpty (NoncontextualModel R 𝓔 Λ)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem no_model_aligned {ι : Type*} [Fintype ι] [LinearOrder ι] (F : Frame J ι) {κ : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) (p : Pair ι) (hne : κ p.1.1 ≠ κ p.1.2) {h : J}
    (hh : h ∈ F.blk p.1.1 p.1.2) (h0 : h ≠ 0) :
    let E := fun q : J => queryEffect q (fun i => κ i • F.c i) p.1.1
    E e = F.c p.1.1 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), IsPrim (E (jexp (s • h))) ∧
        0 < ⟪E e, E (jexp (s • h))⟫_ℝ ∧ ⟪E e, E (jexp (s • h))⟫_ℝ < 1 ∧
        ∃ ρ₁ ρ₂ σ₁ σ₂ : J, IsPrim ρ₁ ∧ IsPrim ρ₂ ∧ IsPrim σ₁ ∧ IsPrim σ₂ ∧
          ∀ (Λ : Type*) [MeasurableSpace Λ], IsEmpty (NoncontextualModel {ρ₁, ρ₂, σ₁, σ₂}
            {E' | ∃ q ∈ ({e, jexp (s • h)} : Set J), ∃ i,
              E' = queryEffect q (fun i => κ i • F.c i) i} Λ)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem exists_model {m : Type*} [Fintype m] (hJ : IsSimple J) (F : Frame J (Fin (rank J)))
    {i₀ j₀ : Fin (rank J)} (hij : i₀ ≠ j₀) {k : m → J}
    (hK : ∑ j, k j ∈ ocone J)
    (hE : ∀ j, ∀ t ∈ spec (effect k j),
      (1 - 2 / (2 + rank J * finrank ℝ (F.blk i₀ j₀) : ℝ)) * (tr (effect k j) / rank J) ≤ t) :
    ∃ n : ℕ, Nonempty
      (NoncontextualModel (state J) {E | ∃ q ∈ ocone J, ∃ j, E = queryEffect q k j} (Fin n))
```

## Proposition A.1 (canonical positive–negative lift)

For `V ∈ J` let `|V| = (V²)^{1/2}` and `V^± = (|V| ± V)/2`. Then `V^± ∈ Ω̄`, `V = V⁺ - V⁻`, `V⁺ ∘ V⁻ = 0`, and `ι(V) = (V⁺, V⁻)` is equivariant. For effects `E_j` the doubled family `(E_j, E_j)` is an effect family in `J ⊕ J`, and its adjoint instrument on `ι(V_j)` has components in the cone whose difference is `∑ P(E_j^{1/2}) V_j`.

```lean
-- Instrument.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def jabs (V : J) : J := jsqrt (V ∘ⱼ V)

-- assumes [FiniteDimensional ℝ J]
noncomputable def jpos (V : J) : J := (1 / 2 : ℝ) • (jabs V + V)

-- assumes [FiniteDimensional ℝ J]
noncomputable def jneg (V : J) : J := (1 / 2 : ℝ) • (jabs V - V)

-- assumes [FiniteDimensional ℝ J]
noncomputable def signedLift (V : J) : PiLp 2 fun _ : Fin 2 => J := WithLp.toLp 2 ![jpos V, jneg V]

noncomputable def doubled (E : J) : PiLp 2 fun _ : Fin 2 => J := WithLp.toLp 2 fun _ => E

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem signed_lift (V : J) :
    jpos V ∈ cone J ∧ jneg V ∈ cone J ∧ V = jpos V - jneg V ∧ jpos V ∘ⱼ jneg V = 0 ∧
      signedLift V ∈ cone (PiLp 2 fun _ : Fin 2 => J) ∧
      ∀ g : JAut J, signedLift (g.1 V) = WithLp.toLp 2 ![g.1 (jpos V), g.1 (jneg V)]

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem doubled_instrument {E : m → J} (hE : ∀ j, E j ∈ cone J) (h1 : ∑ j, E j = e) (V : m → J) :
    (∀ j, doubled (E j) ∈ cone (PiLp 2 fun _ : Fin 2 => J)) ∧
      ∑ j, doubled (E j) = e ∧
      instrumentAdj (fun j => doubled (E j)) (WithLp.toLp 2 fun j => signedLift (V j)) =
        WithLp.toLp 2 ![∑ j, P (jsqrt (E j)) (jpos (V j)), ∑ j, P (jsqrt (E j)) (jneg (V j))] ∧
      instrumentAdj (fun j => doubled (E j)) (WithLp.toLp 2 fun j => signedLift (V j)) ∈
        cone (PiLp 2 fun _ : Fin 2 => J) ∧
      ∑ j, P (jsqrt (E j)) (jpos (V j)) - ∑ j, P (jsqrt (E j)) (jneg (V j)) =
        ∑ j, P (jsqrt (E j)) (V j)
```

## Proposition B.1 (readout by contraction)

For a state `ρ`, `𝖬 = ∑ k_j ⊗ V_j ∈ J ⊗ W` and `ξ = P(q^{1/2}) P(S^{-1/2}) ρ`: `∑ ⟨ρ, E_j⟩ V_j = (⟨ξ, ·⟩ ⊗ id_W) 𝖬`. `K` and `𝖬` are additive over blocks.

```lean
-- Instrument.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def readoutVec (q K ρ : J) : J := P (jsqrt q) (P (jisqrt (score J q K)) ρ)

-- assumes [FiniteDimensional ℝ J]
theorem readout_contraction {W : Type*} [AddCommGroup W] [Module ℝ W] (q : J) (k : m → J) (ρ : J)
    (V : m → W) :
    ∑ j, ⟪ρ, queryEffect q k j⟫_ℝ • V j =
      TensorProduct.lid ℝ W (LinearMap.rTensor W (innerₛₗ ℝ (readoutVec q (∑ i, k i) ρ))
        (∑ j, k j ⊗ₜ[ℝ] V j))

theorem tensorMoments_union [DecidableEq m] {W : Type*} [AddCommGroup W] [Module ℝ W] (k : m → J)
    (V : m → W) {B C : Finset m} (h : Disjoint B C) :
    ∑ j ∈ B ∪ C, k j = ∑ j ∈ B, k j + ∑ j ∈ C, k j ∧
      ∑ j ∈ B ∪ C, k j ⊗ₜ[ℝ] V j = ∑ j ∈ B, k j ⊗ₜ[ℝ] V j + ∑ j ∈ C, k j ⊗ₜ[ℝ] V j
```
