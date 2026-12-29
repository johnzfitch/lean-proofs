# The Albert-Griess Carrier: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`albert-griess-carrier`](https://github.com/johnzfitch/albert-griess-carrier). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Vertex algebras

The paper uses vertex algebras over `ℂ` with the products `u_(n) v`, the vacuum `1`, `∂ = L_{-1}`, a grading by weight, and conformal vectors. Here a vertex algebra is given by the products, the vacuum and the Borcherds identity. The commutator formula, `(∂u)_(n) = -n u_(n-1)` and skew-symmetry are proved from it.

```lean
-- VertexAlgebra.lean
class VertexAlgebra (U : Type*) [AddCommGroup U] [Module ℂ U] where
  /-- The product `a_(n) b`. -/
  prod : ℤ → U →ₗ[ℂ] U →ₗ[ℂ] U
  /-- The vacuum. -/
  vac : U
  truncation : ∀ a b : U, ∃ N : ℤ, ∀ n, N ≤ n → prod n a b = 0
  vac_prod : ∀ (n : ℤ) (a : U), prod n vac a = if n = -1 then a else 0
  prod_vac : ∀ a : U, prod (-1) a vac = a
  prod_vac_nonneg : ∀ (n : ℤ) (a : U), 0 ≤ n → prod n a vac = 0
  borcherds : ∀ (m n r : ℤ) (a b c : U),
    ∑ᶠ j : ℕ, Ring.choose m j • prod (m + n - j) (prod (r + j) a b) c =
      ∑ᶠ j : ℕ, ((-1) ^ j * Ring.choose r j) •
        (prod (m + r - j) a (prod (n + j) b c) -
          (r.negOnePow : ℤ) • prod (n + r - j) b (prod (m + j) a c))

def VertexAlgebra.transl : U →ₗ[ℂ] U := (prod (-2)).flip vac

lemma VertexAlgebra.transl_prod (n : ℤ) (a c : U) : prod n (transl a) c = -(n • prod (n - 1) a c)

lemma VertexAlgebra.prod_zero (n : ℤ) (a b c : U) :
    prod 0 a (prod n b c) = prod n (prod 0 a b) c + prod n b (prod 0 a c)

lemma VertexAlgebra.prod_zero_transl (a b : U) : prod 0 a (transl b) = transl (prod 0 a b)

lemma VertexAlgebra.commutator (m : ℕ) (n : ℤ) (a b c : U) :
    prod m a (prod n b c) - prod n b (prod m a c) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) • prod (m + n - j) (prod j a b) c

theorem VertexAlgebra.skew (n : ℤ) (a b : U) {N : ℕ} (hN : ∀ k : ℤ, n + N ≤ k → prod k a b = 0) :
    prod n b a = -((n.negOnePow : ℤ) • ∑ j ∈ Finset.range N,
      ((-1) ^ j / (j.factorial : ℂ)) • (transl ^ j) (prod (n + j) a b))

lemma skew_sum (x y : U) {N : ℕ} (hN : ∀ k : ℤ, N + 1 ≤ k → prod k y x = 0) :
    prod 0 x y + prod 0 y x =
      ∑ j ∈ Finset.range N, ((-1) ^ (j + 2) / ((j + 1)! : ℂ)) •
        (transl ^ (j + 1)) (prod ((j + 1 : ℕ) : ℤ) y x)
```

```lean
-- Grading.lean
structure Grading (U : Type*) [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] where
  /-- The space of the vectors of weight `n`. -/
  wt : ℤ → Submodule ℂ U
  isInternal : DirectSum.IsInternal wt
  vac_mem : vac ∈ wt 0
  prod_mem : ∀ {m n : ℤ} (k : ℤ) {u v : U}, u ∈ wt m → v ∈ wt n → prod k u v ∈ wt (m + n - k - 1)

structure Grading.IsConformal (gr : Grading U) (ω : U) (c : ℂ) : Prop where
  mem : ω ∈ gr.wt 2
  prod_zero : ∀ u, prod 0 ω u = transl u
  prod_one : ∀ n, ∀ u ∈ gr.wt n, prod 1 ω u = (n : ℂ) • u
  prod_two : prod 2 ω ω = 0
  prod_three : prod 3 ω ω = (c / 2) • vac
  prod_ge : ∀ n, 4 ≤ n → prod n ω ω = 0

lemma Grading.transl_mem {n : ℤ} {u : U} (h : u ∈ gr.wt n) : transl u ∈ gr.wt (n + 1)

-- assumes h : gr.IsConformal ω c
theorem Grading.IsConformal.virasoro (m n : ℤ) (u : U) : prod (m + 1) ω (prod (n + 1) ω u) -
    prod (n + 1) ω (prod (m + 1) ω u) = ((m : ℂ) - n) • prod (m + n + 1) ω u +
      (if m + n = 0 then c * ((m : ℂ) ^ 3 - m) / 12 else 0) • u

lemma VertexAlgebra.eq_zero_of_transl {ω v : U} {k : ℂ} (hk : k ≠ 0) (hv : prod 1 ω v = k • v)
    (h : transl v = 0) : v = 0
```

## Lemma 1.1 (Weight forcing)

`wt(u_(n) v) = wt(u) + wt(v) - n - 1`, so `wt(A) = 2 wt(X) - 1` and `wt(A_(0) X) = 3r - 2` with `r = wt(X)`. If the products `A_D(0) X_c` are to lie in weight four, then `r = 2` and `wt(A) = 3`.

```lean
-- Grading.lean
theorem VertexAlgebra.weight_prod {ω u v : U} {p q : ℂ} (h0 : ∀ w, prod 0 ω w = transl w)
    (hu : prod 1 ω u = p • u) (hv : prod 1 ω v = q • v) (n : ℤ) :
    prod 1 ω (prod n u v) = (p + q - n - 1) • prod n u v
```

```lean
-- Modes.lean
theorem weights_forced (gr : Grading U) {r : ℤ} {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U}
    (hX : ∀ a, X a ∈ gr.wt r)
    (hA : ∀ a b : V, A (dd (a : Albert) b) =
      (1 / 2 : ℂ) • (prod 0 (X a) (X b) - prod 0 (X b) (X a))) :
    (∀ D, A D ∈ gr.wt (2 * r - 1)) ∧ (∀ D c, prod 0 (A D) (X c) ∈ gr.wt (3 * r - 2)) ∧
      ((∃ D c, prod 0 (A D) (X c) ≠ 0 ∧ prod 0 (A D) (X c) ∈ gr.wt 4) →
        r = 2 ∧ ∀ D, A D ∈ gr.wt 3)
```

## Section 2, (3) to (6)

`⟨x*y, z⟩ = ⟨x, y*z⟩`; `D(x*y) = (Dx)*y + x*(Dy)`; `[D, D_{x,y}] = D_{Dx,y} + D_{x,Dy}`; `D_{x,y}z + D_{y,z}x + D_{z,x}y = 0`. The product is `x*y = x∘y - ⅓⟨x,y⟩1`, and `D_{x,y}` is antisymmetric and skew-adjoint.

```lean
-- Data.lean
def vmul : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun a b => traceless ((a : Albert) * b))
    (fun _ _ _ => by rw [Submodule.coe_add, add_mul, map_add])
    (fun _ _ _ => by rw [Submodule.coe_smul, smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [Submodule.coe_add, mul_add, map_add])
    (fun _ _ _ => by rw [Submodule.coe_smul, mul_smul_comm, map_smul])

lemma coe_vmul (a b : V) :
    (vmul a b : Albert) = (a : Albert) * b - (3⁻¹ * inner ℝ a b : ℝ) • (1 : Albert)

theorem dd_antisymm_skew (a b : V) : dd (b : Albert) a = -dd (a : Albert) b ∧
    ∀ x y : V, (inner ℝ (act (dd (a : Albert) b) x) y : ℝ) =
      -inner ℝ x (act (dd (a : Albert) b) y)

theorem inner_vmul (a b c : V) : (inner ℝ (vmul a b) c : ℝ) = inner ℝ a (vmul b c)

theorem act_vmul (D : f4) (a b : V) :
    act D (vmul a b) = vmul (act D a) b + vmul a (act D b)

theorem lie_dd_V (D : f4) (a b : V) :
    ⁅D, dd (a : Albert) b⁆ = dd (act D a : Albert) b + dd (a : Albert) (act D b)

theorem cyclic_V (a b c : V) :
    act (dd (a : Albert) b) c + act (dd (b : Albert) c) a + act (dd (c : Albert) a) b = 0

theorem onV_vmul (g : F4) (a b : V) :
    F4.onV g (vmul a b) = vmul (F4.onV g a) (F4.onV g b)
```

## (7), (8), (9)

`𝔣₄ ⊗ V = 26 ⊕ 273 ⊕ 1053`, `Λ³V = 273 ⊕ 1053 ⊕ 1274`, `Sym²𝔣₄ = 1 ⊕ 324 ⊕ 1053`, with the Casimir values. The `1053` in `Sym²𝔣₄` is not equivalent to the one in the first two.

```lean
-- Cyclic.lean
theorem branching_T : Ch26 ⊔ Ch273 ⊔ Ch1053 = ⊤ ∧
    (finrank ℝ Ch26 = 26 ∧ finrank ℝ Ch273 = 273 ∧ finrank ℝ Ch1053 = 1053) ∧
    ((repT (-9)).toRepresentation.IsIrreducible ∧ (repT (-3)).toRepresentation.IsIrreducible ∧
      (repT 1).toRepresentation.IsIrreducible) ∧
    ∀ {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4),
      (∀ u ∈ Ch26, (-∑ c, lieT (t c) * lieT (t c)) u = (12 : ℝ) • u) ∧
        (∀ u ∈ Ch273, (-∑ c, lieT (t c) * lieT (t c)) u = (24 : ℝ) • u) ∧
          ∀ u ∈ Ch1053, (-∑ c, lieT (t c) * lieT (t c)) u = (32 : ℝ) • u

theorem branching_L3 : La273 ⊔ La1053 ⊔ La1274 = ⊤ ∧
    (finrank ℝ La273 = 273 ∧ finrank ℝ La1053 = 1053 ∧ finrank ℝ La1274 = 1274) ∧
    ((repL (-6)).toRepresentation.IsIrreducible ∧ (repL (-2)).toRepresentation.IsIrreducible) ∧
    (∀ x ∈ La273, (-∑ c, lieL (stdOrthonormalBasis ℝ f4 c) *
      lieL (stdOrthonormalBasis ℝ f4 c)) x = (24 : ℝ) • x) ∧
    (∀ x ∈ La1053, (-∑ c, lieL (stdOrthonormalBasis ℝ f4 c) *
      lieL (stdOrthonormalBasis ℝ f4 c)) x = (32 : ℝ) • x) ∧
    ∀ x ∈ La1274, (-∑ c, lieL (stdOrthonormalBasis ℝ f4 c) *
      lieL (stdOrthonormalBasis ℝ f4 c)) x = (36 : ℝ) • x

theorem branching_S2 : Sy1 ⊔ Sy324 ⊔ Sy1053 = Sy ∧
    (finrank ℝ Sy1 = 1 ∧ finrank ℝ Sy324 = 324 ∧ finrank ℝ Sy1053 = 1053) ∧
    ((∀ S ∈ Sy1, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
        lieE (stdOrthonormalBasis ℝ f4 c)) S = 0) ∧
      (∀ S ∈ Sy324, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
        lieE (stdOrthonormalBasis ℝ f4 c)) S = (26 : ℝ) • S) ∧
      ∀ S ∈ Sy1053, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
        lieE (stdOrthonormalBasis ℝ f4 c)) S = (40 : ℝ) • S) ∧
    (∀ f : Sy1053 →ₗ[ℝ] T, (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
      f S' = lieT Z (f S)) → f = 0) ∧
    ∀ f : Sy1053 →ₗ[ℝ] ⋀[ℝ]^3 V, (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
      f S' = lieL Z (f S)) → f = 0
```

## (10)

`Hom(𝔣₄ ⊗ V, 𝔣₄) = 0`, and `Hom(273 ⊗ V, 𝔣₄) ≅ Hom(273, 𝔣₄ ⊗ V)` has dimension one.

```lean
-- HomSpaces.lean
theorem hom_T_f4 (f : F4.onT.IntertwiningMap F4.onF) : f = 0

theorem hom_f4_T (f : F4.onF.IntertwiningMap F4.onT) : f = 0

theorem hom_f4_V (f : F4.onF.IntertwiningMap F4.onV) : f = 0

theorem hom_V_f4 (f : F4.onV.IntertwiningMap F4.onF) : f = 0

def on273 : Representation ℝ F4 W273 :=
  Subrepresentation.toRepresentation (ρ := onL2) ⟨W273, fun g x hx => by
    rw [W273, LinearMap.mem_ker] at hx ⊢
    exact (D2_on2 g x).trans (by rw [hx, map_zero])⟩
```

```lean
-- Hom273.lean
theorem irreducible_273 : on273.IsIrreducible

theorem hom_273_f4 (f : (on273.tprod F4.onV).IntertwiningMap F4.onF) : ∃ r : ℝ, f = r • phi

theorem hom_273_T (f : on273.IntertwiningMap F4.onT) : ∃ r : ℝ, f = r • Phi

theorem finrank_hom : finrank ℝ ((on273.tprod F4.onV).IntertwiningMap F4.onF) = 1 ∧
    finrank ℝ (on273.IntertwiningMap F4.onT) = 1

theorem hom_273_52 (f : on273.IntertwiningMap F4.onF) : f = 0

theorem end_f4 (f : F4.onF.IntertwiningMap F4.onF) : ∃ r : ℝ, ∀ X, f X = r • X
```

```lean
-- ComplexModules.lean
def cRep (ρ : Representation ℝ F4 M) : Representation ℂ F4 (ℂ ⊗[ℝ] M) where
  toFun g := (ρ g).baseChange ℂ
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

theorem hom_complex : (∀ F : (cRep F4.onT).IntertwiningMap (cRep F4.onF), F = 0) ∧
    finrank ℂ ((cRep (on273.tprod F4.onV)).IntertwiningMap (cRep F4.onF)) = 1 ∧
    finrank ℂ ((cRep on273).IntertwiningMap (cRep F4.onT)) = 1
```

## (11)

`Λ²V = 52 ⊕ 273`, where `a ∧ b ↦ D_{a,b}` is the projection to the first summand and `π` the projection to the second.

```lean
-- HomSpaces.lean
def D2Map : onL2.IntertwiningMap F4.onF where
  toLinearMap := D2
  isIntertwining' g := LinearMap.ext fun x => D2_on2 g x

def piMap : onL2.IntertwiningMap on273 where
  toLinearMap := pi273
  isIntertwining' g := LinearMap.ext fun x => Subtype.ext (pi273_on2 g x)

theorem branching_L2 : IsCompl (LinearMap.range (LinearMap.adjoint D2)) W273 ∧
    finrank ℝ (LinearMap.range (LinearMap.adjoint D2)) = 52 ∧ finrank ℝ W273 = 273 ∧
    (∀ g : F4, ∀ x ∈ LinearMap.range (LinearMap.adjoint D2),
      onL2 g x ∈ LinearMap.range (LinearMap.adjoint D2)) ∧
    Set.BijOn D2 (LinearMap.range (LinearMap.adjoint D2)) Set.univ
```

## (7), (8), (11): the irreducible summands over `ℂ`

The complex modules `26` and `52`, the summands `26`, `273`, `1053` of `𝔣₄ ⊗ V`, the summands `273` and `1053` of `Λ³V` and the summand `273` of `Λ²V` are irreducible. For the `1274` and for the summands `324` and `1053` of `Sym²𝔣₄` this is proved in the library `AlbertModules` (`lemma21`, `lemma22`).

```lean
-- ComplexModules.lean
theorem irreducible_cRep (h1 : ρ.IsIrreducible)
    (h2 : ∀ f : ρ.IntertwiningMap ρ, ∃ r : ℝ, ∀ x, f x = r • x) : (cRep ρ).IsIrreducible

theorem irreducible_complex : (cRep F4.onV).IsIrreducible ∧ (cRep F4.onF).IsIrreducible ∧
    (cRep on273).IsIrreducible ∧
    ((cRep (repT (-9)).toRepresentation).IsIrreducible ∧
      (cRep (repT (-3)).toRepresentation).IsIrreducible ∧
      (cRep (repT 1).toRepresentation).IsIrreducible) ∧
    (cRep (repL (-6)).toRepresentation).IsIrreducible ∧
      (cRep (repL (-2)).toRepresentation).IsIrreducible
```

## Definition 3.1 (Universal Albert-Griess carrier presentation)

The universal vertex algebra `AG(μ, k, σ, ν)` with a Virasoro element `ω`, fields `X_a` of weight 2 and `A_D` of weight 3, and the relations (12) to (21). The relations are `F₄`-equivariant, so `F₄` acts on it by automorphisms that fix `ω`.

```lean
-- Presentation.lean
structure Carrier (μ kaff σ ν : ℂ) (U : Type*) [AddCommGroup U] [Module ℂ U]
    [VertexAlgebra U] where
  /-- The grading by weight. -/
  gr : Grading U
  /-- The conformal vector. -/
  ω : U
  /-- The central charge. -/
  c : ℂ
  isConformal : gr.IsConformal ω c
  /-- The fields `X_a`. -/
  X : V →ₗ[ℝ] U
  /-- The fields `A_D`. -/
  A : f4 →ₗ[ℝ] U
  /-- The weight-four part of `A_D(1) A_E`, up to the scale `ν`. -/
  S : f4 →ₗ[ℝ] f4 →ₗ[ℝ] U
  X_mem : ∀ a, X a ∈ gr.wt 2
  A_mem : ∀ D, A D ∈ gr.wt 3
  S_mem : ∀ D E, S D E ∈ gr.wt 4
  S_symm : ∀ D E, S D E = S E D
  /-- (12) -/
  X_three_X : ∀ a b, prod 3 (X a) (X b) = ((inner ℝ a b : ℝ) : ℂ) • vac
  /-- (13) -/
  X_two_X : ∀ a b, prod 2 (X a) (X b) = 0
  /-- (14) -/
  X_one_X : ∀ a b, prod 1 (X a) (X b) = X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω
  /-- (15) -/
  X_zero_X : ∀ a b, prod 0 (X a) (X b) =
    (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) + A (dd (a : Albert) b)
  /-- (16) -/
  A_two_X : ∀ D a, prod 2 (A D) (X a) = X (act D a)
  /-- (17) -/
  A_one_X : ∀ D a, prod 1 (A D) (X a) = σ • transl (X (act D a))
  /-- (18) -/
  A_five_A : ∀ D E, prod 5 (A D) (A E) = (kaff * ((killingForm ℝ f4 D E : ℝ) : ℂ)) • vac
  /-- (19) -/
  A_four_A : ∀ D E, prod 4 (A D) (A E) = 0
  /-- (20) -/
  A_two_A : ∀ D E, prod 2 (A D) (A E) = A ⁅D, E⁆
  /-- (21) -/
  A_one_A : ∀ D E, prod 1 (A D) (A E) = ν • S D E + (1 / 2 : ℂ) • transl (A ⁅D, E⁆)

structure IsHom {U' : Type*} [AddCommGroup U'] [Module ℂ U'] [VertexAlgebra U']
    (f : U →ₗ[ℂ] U') : Prop where
  map_vac : f vac = vac
  map_prod : ∀ n u v, f (prod n u v) = prod n (f u) (f v)

def Carrier.IsUniversal (C : Carrier μ kaff σ ν U) : Prop :=
  ∀ (U' : Type v) [AddCommGroup U'] [Module ℂ U'] [VertexAlgebra U'] (C' : Carrier μ kaff σ ν U'),
    ∃! f : U →ₗ[ℂ] U', IsHom f ∧ f C.ω = C'.ω ∧ (∀ a, f (C.X a) = C'.X a) ∧
      ∀ D, f (C.A D) = C'.A D

def Carrier.twist (C : Carrier μ kaff σ ν U) (g : F4) : Carrier μ kaff σ ν U where
  gr := C.gr
  ω := C.ω
  c := C.c
  isConformal := C.isConformal
  X := C.X ∘ₗ F4.onV g
  A := C.A ∘ₗ F4.onF g
  S := C.S.compl₁₂ (F4.onF g) (F4.onF g)
  X_mem _ := C.X_mem _
  A_mem _ := C.A_mem _
  S_mem _ _ := C.S_mem _ _
  S_symm _ _ := C.S_symm _ _
  X_three_X a b := by
    simp only [LinearMap.comp_apply]; rw [C.X_three_X, inner_onV]
  X_two_X _ _ := C.X_two_X _ _
  X_one_X a b := by
    simp only [LinearMap.comp_apply]; rw [C.X_one_X, inner_onV, onV_vmul]
  X_zero_X a b := by
    simp only [LinearMap.comp_apply]; rw [C.X_zero_X, inner_onV, onV_vmul, onF_dd_V]
  A_two_X D a := by
    simp only [LinearMap.comp_apply]; rw [C.A_two_X, act_onV]
  A_one_X D a := by
    simp only [LinearMap.comp_apply]; rw [C.A_one_X, act_onV]
  A_five_A D E := by
    simp only [LinearMap.comp_apply]; rw [C.A_five_A, killing_onF]
  A_four_A _ _ := C.A_four_A _ _
  A_two_A D E := by
    simp only [LinearMap.comp_apply]; rw [C.A_two_A, onF_lie]
  A_one_A D E := by
    simp only [LinearMap.comp_apply, LinearMap.compl₁₂_apply]; rw [C.A_one_A, onF_lie]

theorem Carrier.IsUniversal.exists_action {U : Type v} [AddCommGroup U] [Module ℂ U]
    [VertexAlgebra U] {C : Carrier μ kaff σ ν U} (hC : Carrier.IsUniversal.{v} C) :
    ∃ ρ : Representation ℂ F4 U, (∀ g n u v, ρ g (prod n u v) = prod n (ρ g u) (ρ g v)) ∧
      (∀ g, ρ g C.ω = C.ω) ∧ (∀ g a, ρ g (C.X a) = C.X (F4.onV g a)) ∧
        ∀ g D, ρ g (C.A D) = C.A (F4.onF g D)
```

## Remark 3.1 (The parameters)

If `X_a` and `A_D` are primary, then `L₁` applied to (17) gives `3X_{Da} = 4σX_{Da}`, so `σ = ¾` or `X = 0`.

```lean
-- Modes.lean
theorem sigma_primary (hc : gr.IsConformal ω c) {σ : ℂ} {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U}
    (hX : ∀ a, X a ∈ gr.wt 2) (hA : ∀ D, A D ∈ gr.wt 3)
    (hX1 : ∀ a, prod 2 ω (X a) = 0) (hA1 : ∀ D, prod 2 ω (A D) = 0)
    (h16 : ∀ D a, prod 2 (A D) (X a) = X (act D a))
    (h17 : ∀ D a, prod 1 (A D) (X a) = σ • transl (X (act D a))) :
    (∀ (D : f4) (a : V), (3 : ℂ) • X (act D a) = (4 * σ) • X (act D a)) ∧
      ((∃ (D : f4) (a : V), X (act D a) ≠ 0) → σ = 3 / 4)
```

## Remark 3.2 (Skew-symmetry forces the `X × X` identity)

`X_a(0) X_b + X_b(0) X_a = ∂(X_a(1) X_b)`. So the symmetric part of `X_a(0) X_b` is `½∂(X_{a*b} + μ⟨a,b⟩ω)`. The antisymmetric part is an equivariant image of `Λ²V`. If the target contains only `1`, `26` and `52`, it factors through `a ∧ b ↦ D_{a,b}`. The first identity follows from (12), (13) and the absence of negative weights; for general even fields of weight two it is false.

```lean
-- VertexAlgebra.lean
theorem skew_zero (x y : U) (h : ∀ n, 4 ≤ n → prod n x y = 0) :
    prod 0 x y + prod 0 y x = transl (prod 1 x y) - (1 / 2 : ℂ) • transl (transl (prod 2 x y)) +
      (1 / 6 : ℂ) • transl (transl (transl (prod 3 x y)))
```

```lean
-- Modes.lean
theorem skew_X (hneg : ∀ n < 0, gr.wt n = ⊥) {x y : U} (hx : x ∈ gr.wt 2) (hy : y ∈ gr.wt 2)
    (h2 : prod 2 x y = 0) {z : ℂ} (h3 : prod 3 x y = z • vac) :
    prod 0 x y + prod 0 y x = transl (prod 1 x y)

theorem skew_antisymmetric (hneg : ∀ n < 0, gr.wt n = ⊥) {X : V →ₗ[ℝ] U} {μ : ℂ}
    (hX : ∀ a, X a ∈ gr.wt 2)
    {k : ℂ} (h12 : ∀ a b, prod 3 (X a) (X b) = (k * ((inner ℝ a b : ℝ) : ℂ)) • vac)
    (h13 : ∀ a b, prod 2 (X a) (X b) = 0)
    (h14 : ∀ a b, prod 1 (X a) (X b) = X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω)
    (a b : V) :
    (1 / 2 : ℂ) • (prod 0 (X a) (X b) + prod 0 (X b) (X a)) =
        (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) ∧
      prod 0 (X b) (X a) - (1 / 2 : ℂ) • transl (prod 1 (X b) (X a)) =
        -(prod 0 (X a) (X b) - (1 / 2 : ℂ) • transl (prod 1 (X a) (X b)))

theorem factor_of_no_273 {W : Type*} [AddCommGroup W] [Module ℝ W] {σ : Representation ℝ F4 W}
    (hW : ∀ f : on273.IntertwiningMap σ, f = 0) (F : onL2.IntertwiningMap σ) :
    ∃! A : F4.onF.IntertwiningMap σ, ∀ a b : V, F (wedge2 a b) = A (dd (a : Albert) b)

theorem hom_273_small {W : Type*} [AddCommGroup W] [Module ℝ W] {σ : Representation ℝ F4 W}
    (hW : ∀ w : W, (∀ f : σ.IntertwiningMap (Representation.trivial ℝ F4 ℝ), f w = 0) →
      (∀ f : σ.IntertwiningMap F4.onV, f w = 0) → (∀ f : σ.IntertwiningMap F4.onF, f w = 0) →
      w = 0) (f : on273.IntertwiningMap σ) : f = 0
```

```lean
-- Heisenberg.lean
theorem skew_counterexample : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (_ : VertexAlgebra U) (ω x y : U), (∀ u, prod 0 ω u = transl u) ∧
      prod 1 ω x = (2 : ℂ) • x ∧ prod 1 ω y = (2 : ℂ) • y ∧
        prod 0 x y + prod 0 y x ≠ transl (prod 1 x y)
```

## Lemma 4.1 (The **52** in three `X` fields)

`ℰ(a,b,c) = D_{a, b*c} - D_{b, a*c}`, here `Jac a b c`, is `F₄`-equivariant and antisymmetric in `(a,b)`, its cyclic sum is zero, `ℰ(a,b,b) = 3/2 D_{a, b*b}`, and its values span `𝔣₄`.

```lean
-- Jac.lean
def Jac (a b c : V) : f4 := dd (a : Albert) (vmul b c) - dd (b : Albert) (vmul a c)

theorem Jac_onF (g : F4) (a b c : V) :
    F4.onF g (Jac a b c) = Jac (F4.onV g a) (F4.onV g b) (F4.onV g c)

theorem Jac_lie (D : f4) (a b c : V) :
    ⁅D, Jac a b c⁆ = Jac (act D a) b c + Jac a (act D b) c + Jac a b (act D c)

theorem Jac_swap (a b c : V) : Jac b a c = -Jac a b c

theorem Jac_cyclic (a b c : V) : Jac a b c + Jac b c a + Jac c a b = 0

theorem Jac_self (a b : V) : Jac a b b = (3 / 2 : ℝ) • dd (a : Albert) (vmul b b)

theorem span_Jac : Submodule.span ℝ {X | ∃ a b c : V, X = Jac a b c} = ⊤
```

## Theorem 4.2 (There is no minimal carrier), first statement

If `X : V → U` and `A : 𝔣₄ → U` are linear and (15) holds for some `μ`, then `∂A_D = 0` for all `D`.

```lean
-- NoCarrier.lean
theorem transl_A_eq_zero (ω : U) (μ : ℂ) (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U)
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        A (dd (a : Albert) b)) (D : f4) : transl (A D) = 0

def cx {M P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup P] [Module ℝ P]
    (f : M →ₗ[ℝ] M →ₗ[ℝ] P) : (ℂ ⊗[ℝ] M) →ₗ[ℂ] (ℂ ⊗[ℝ] M) →ₗ[ℂ] (ℂ ⊗[ℝ] P) :=
  LinearMap.BilinMap.baseChange ℂ f

def innerC : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ := LinearMap.BilinForm.baseChange ℂ innerV

theorem transl_A_eq_zero_complex (ω : U) (μ : ℂ) (X : (ℂ ⊗[ℝ] V) →ₗ[ℂ] U)
    (A : (ℂ ⊗[ℝ] f4) →ₗ[ℂ] U)
    (h : ∀ a b, prod 0 (X a) (X b) = (1 / 2 : ℂ) • transl (X (cx vmul a b) +
      (μ * innerC a b) • ω) + A (cx ddV a b)) (D : ℂ ⊗[ℝ] f4) : transl (A D) = 0
```

## Proof of Theorem 4.2: the right inverse `ι` and the maps (22)

`ℰ` has an equivariant right inverse `ι`, and four maps on `Λ²V ⊗ V` are zero on its image. The Jacobi identity gives the rest.

```lean
-- Hom273.lean
theorem exists_right_inverse : ∃ ι : F4.onF.IntertwiningMap onP, ∀ D, JacL (ι D) = D
```

```lean
-- NoCarrier.lean
def alt (f : N →ₗ[ℝ] V →ₗ[ℝ] M) (g : V →ₗ[ℝ] V →ₗ[ℝ] N) : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] M :=
  TensorProduct.lift <| lift2 (fun a b => f.flip a ∘ₗ g b - f.flip b ∘ₗ g a)
    (fun a a' b => LinearMap.ext fun c => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]
      abel)
    (fun r a b => LinearMap.ext fun c => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
        smul_sub])
    (fun a b => by rw [neg_sub]) (fun a => sub_self _)

theorem nofifty_one : B (ι D) = 0

theorem nofifty_two : alt (TensorProduct.mk ℝ f4 V) ddV (ι D) = 0

theorem nofifty_three : alt (LinearMap.lsmul ℝ V) innerV (ι D) = 0

theorem nofifty_four : alt vmul.flip vmul (ι D) = 0

lemma jacobi {F : V → V → U} (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) + F a b)
    (a b c : V) :
      (1 / 4 : ℂ) • transl (transl (X (vmul a (vmul b c) - vmul b (vmul a c)))) +
      (1 / 2 : ℂ) • transl (F a (vmul b c) - F b (vmul a c)) +
      (μ / 2) • transl (prod 0 (X ((inner ℝ b c : ℝ) • a - (inner ℝ a c : ℝ) • b)) ω) +
      (prod 0 (X a) (F b c) - prod 0 (X b) (F a c)) = prod 0 (F a b) (X c)
```

## Theorem 4.2 (There is no minimal carrier), second statement

`AG(μ, k, σ, ν) = 0` for all `μ, k, σ, ν`.

```lean
-- Presentation.lean
theorem Carrier.subsingleton (C : Carrier μ kaff σ ν U) : Subsingleton U

theorem exists_universal (μ kaff σ ν : ℂ) :
    (∃ C : Carrier μ kaff σ ν PUnit.{1}, Carrier.IsUniversal.{v} C) ∧
      ∀ (U : Type*) [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] (C : Carrier μ kaff σ ν U),
        Carrier.IsUniversal.{v} C → ∀ u : U, u = 0
```

## Remark 4.1 (What the proof uses)

Only (15), (16) and (12) enter.

```lean
-- NoCarrier.lean
theorem subsingleton_of_relations (ω : U) (μ : ℂ) (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U)
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        A (dd (a : Albert) b))
    (h2 : ∀ D a, prod 2 (A D) (X a) = X (act D a))
    (h3 : ∀ a b, prod 3 (X a) (X b) = ((inner ℝ a b : ℝ) : ℂ) • vac) : Subsingleton U
```

## (23)

There is a unique equivariant `φ : 273 ⊗ V → 𝔣₄` with `ℰ(a,b,c) = φ(π(a∧b), c)`. It is not zero and spans `Hom(273 ⊗ V, 𝔣₄)`.

```lean
-- HomSpaces.lean
def phi : (on273.tprod F4.onV).IntertwiningMap F4.onF where
  toLinearMap := JacL ∘ₗ TensorProduct.map W273.subtype LinearMap.id
  isIntertwining' g := TensorProduct.ext' fun u c => JacL_onP g ((u : ⋀[ℝ]^2 V) ⊗ₜ[ℝ] c)

theorem Jac_eq_phi (a b c : V) : Jac a b c = phi (pi273 (wedge2 a b) ⊗ₜ[ℝ] c)

theorem phi_unique (f : W273 ⊗[ℝ] V →ₗ[ℝ] f4)
    (h : ∀ a b c : V, Jac a b c = f (pi273 (wedge2 a b) ⊗ₜ[ℝ] c)) : f = phi.toLinearMap

theorem phi_ne_zero : phi ≠ 0
```

## The component `[u]₅₂`

For an `F₄`-module `U` that is a sum of finite-dimensional modules, `[u]₅₂` is the component of `u` in the `52`-isotypic part.

```lean
-- CompactGroup.lean
structure IsLocallyFinite (ρ : Representation ℝ G M) : Prop where
  exists_finite : ∀ v, ∃ W : Subrepresentation ρ, FiniteDimensional ℝ W.toSubmodule ∧
    v ∈ W.toSubmodule
  continuous : ∀ (v : M) (l : M →ₗ[ℝ] ℝ), Continuous fun g => l (ρ g v)

-- assumes [IsTopologicalGroup G]; [CompactSpace G]
theorem exists_invariant_form [FiniteDimensional ℝ M] (ρ : Representation ℝ G M)
    (h : ∀ (v : M) (l : M →ₗ[ℝ] ℝ), Continuous fun g => l (ρ g v)) :
    ∃ β : LinearMap.BilinForm ℝ M, (∀ x y, β x y = β y x) ∧
      (∀ g x y, β (ρ g x) (ρ g y) = β x y) ∧ ∀ x, x ≠ 0 → 0 < β x x

-- assumes [IsTopologicalGroup G]; [CompactSpace G]
theorem IsLocallyFinite.isSemisimple {ρ : Representation ℝ G M} (h : IsLocallyFinite ρ) :
    IsSemisimpleModule ℝ[G] ρ.asModule

theorem isCompl_isotypicComponent [IsSemisimpleModule R M] [IsSimpleModule R S] :
    IsCompl (isotypicComponent R M S) (⨅ f : M →ₗ[R] S, LinearMap.ker f)
```

```lean
-- Component52.lean
def realRep {G : Type*} [Monoid G] (ρ : Representation ℂ G U) : Representation ℝ G U where
  toFun g := (ρ g).restrictScalars ℝ
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def iso52 : Submodule ℂ U :=
  Submodule.span ℂ {u | ∃ (f : F4.onF.IntertwiningMap (realRep ρ)) (D : f4), u = f D}

def rest52 : Submodule ℂ U where
  carrier := {u | ∀ f : (realRep ρ).IntertwiningMap F4.onF, f u = 0}
  add_mem' hu hv f := by rw [map_add, hu f, hv f, add_zero]
  zero_mem' f := map_zero f
  smul_mem' z _ hu f := hu (f.comp (endMap (LinearMap.lsmul ℂ U z) (smul_comm_rep z)))

theorem isCompl52 (hU : IsLocallyFinite (realRep ρ)) : IsCompl (iso52 ρ) (rest52 ρ)

def p52 (hU : IsLocallyFinite (realRep ρ)) : U →ₗ[ℂ] U :=
  (iso52 ρ).projection (rest52 ρ) (isCompl52 hU)

-- assumes hU : IsLocallyFinite (realRep ρ)
lemma p52_mem (u : U) : p52 hU u ∈ iso52 ρ

-- assumes hU : IsLocallyFinite (realRep ρ)
lemma p52_of_mem {u : U} (hu : u ∈ iso52 ρ) : p52 hU u = u

-- assumes hU : IsLocallyFinite (realRep ρ)
lemma p52_rho (g : F4) (u : U) : p52 hU (ρ g u) = ρ g (p52 hU u)

-- assumes hU : IsLocallyFinite (realRep ρ)
theorem p52_unique (P : U →ₗ[ℂ] U) (hP : ∀ g u, P (ρ g u) = ρ g (P u))
    (h1 : ∀ u, P u ∈ iso52 ρ) (h2 : ∀ u ∈ iso52 ρ, P u = u) : P = p52 hU

-- assumes hU : IsLocallyFinite (realRep ρ)
lemma map_p52 (f : (realRep ρ).IntertwiningMap F4.onF) (u : U) : f (p52 hU u) = f u
```

## Proposition 5.1 (The condition on the **273** field), (25)

With (24), `∑_{j≥1} (-1)^(j+1)/j! ∂^j [B_u(j) X_a]₅₂ = ½ ∂A_{φ(u,a)}`.

```lean
-- Field273.lean
def IsAction (ρ : Representation ℂ F4 U) : Prop :=
  ∀ g n u v, ρ g (prod n u v) = prod n (ρ g u) (ρ g v)

lemma component_identity (hρ : IsAction ρ) {ω : U} (hω : ∀ g, ρ g ω = ω) {μ : ℂ}
    {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX : ∀ g a, X (F4.onV g a) = ρ g (X a)) (hA : ∀ g D, A (F4.onF g D) = ρ g (A D))
    (hB : ∀ g u, B (on273 g u) = ρ g (B u))
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))))
    (f : (realRep ρ).IntertwiningMap F4.onF) (u : W273) (a : V) :
    f ((1 / 2 : ℂ) • transl (A (phi (u ⊗ₜ[ℝ] a)))) =
      f (prod 0 (X a) (B u) + prod 0 (B u) (X a))

theorem condition_B273 (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ)) {ω : U}
    (hω : ∀ g, ρ g ω = ω) {μ : ℂ} {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX : ∀ g a, X (F4.onV g a) = ρ g (X a)) (hA : ∀ g D, A (F4.onF g D) = ρ g (A D))
    (hB : ∀ g u, B (on273 g u) = ρ g (B u))
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b)))) (u : W273) (a : V) :
    ∑ᶠ (j : ℕ) (_ : 1 ≤ j), ((-1) ^ (j + 1) / (j ! : ℂ)) •
      (transl ^ j) (p52 hU (prod j (B u) (X a))) =
        (1 / 2 : ℂ) • transl (A (phi (u ⊗ₜ[ℝ] a)))
```

## Proposition 5.1, the graded case

If `U` has nonnegative weights with `ω` conformal, `wt(X) = 2`, `wt(A) = wt(B) = 3`, and there is no **52** in weights 0 and 1 and none in the products `B_u(2) X_a`, then (25) says exactly that `[B_u(1) X_a]₅₂ = ½ A_{φ(u,a)}`.

```lean
-- Field273.lean
theorem condition_iff (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ))
    (hc : gr.IsConformal ω c) (hω : ∀ g, ρ g ω = ω) (hneg : ∀ n < 0, gr.wt n = ⊥)
    {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX2 : ∀ a, X a ∈ gr.wt 2) (hA3 : ∀ D, A D ∈ gr.wt 3) (hB3 : ∀ u, B u ∈ gr.wt 3)
    (h0 : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt 0) → f = 0)
    (h1 : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt 1) → f = 0)
    (u : W273) (a : V) (h2 : p52 hU (prod 2 (B u) (X a)) = 0) :
    ∑ᶠ (j : ℕ) (_ : 1 ≤ j), ((-1) ^ (j + 1) / (j ! : ℂ)) •
      (transl ^ j) (p52 hU (prod j (B u) (X a))) =
        (1 / 2 : ℂ) • transl (A (phi (u ⊗ₜ[ℝ] a))) ↔
      p52 hU (prod 1 (B u) (X a)) = (1 / 2 : ℂ) • A (phi (u ⊗ₜ[ℝ] a))

theorem condition_B273_graded (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ))
    (hc : gr.IsConformal ω c) (hω : ∀ g, ρ g ω = ω) (hneg : ∀ n < 0, gr.wt n = ⊥) {μ : ℂ}
    {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX : ∀ g a, X (F4.onV g a) = ρ g (X a)) (hA : ∀ g D, A (F4.onF g D) = ρ g (A D))
    (hB : ∀ g u, B (on273 g u) = ρ g (B u))
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))))
    (hX2 : ∀ a, X a ∈ gr.wt 2) (hA3 : ∀ D, A D ∈ gr.wt 3) (hB3 : ∀ u, B u ∈ gr.wt 3)
    (h0 : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt 0) → f = 0)
    (h1 : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt 1) → f = 0)
    (h2 : ∀ u a, p52 hU (prod 2 (B u) (X a)) = 0) (u : W273) (a : V) :
    p52 hU (prod 1 (B u) (X a)) = (1 / 2 : ℂ) • A (phi (u ⊗ₜ[ℝ] a))
```

## Lemma 5.2 (The action on weight two)

Let `U = ℂ1 ⊕ U₂ ⊕ U₃ ⊕ ⋯`, `X_a(1) X_b = X_{a*b} + μ⟨a,b⟩ω`, and `F_{a,b} = X_a(0) X_b - ½∂(X_a(1) X_b)`. Then `(F_{a,b})_(2) X_c = X_{D_{a,b}c} + (2μ - ⅓) X_{⟨b,c⟩a - ⟨a,c⟩b}`.

```lean
-- Modes.lean
theorem antisymmetric_part (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) {x y : U} (hx : x ∈ gr.wt 2)
    (hy : y ∈ gr.wt 2) : prod 0 x y - (1 / 2 : ℂ) • transl (prod 1 x y) =
      (1 / 2 : ℂ) • (prod 0 x y - prod 0 y x)

theorem action_weight_two (hc : gr.IsConformal ω c) (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) {X : V →ₗ[ℝ] U} {μ : ℂ}
    (hX : ∀ a, X a ∈ gr.wt 2)
    (h14 : ∀ a b, prod 1 (X a) (X b) = X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω)
    (a b c : V) :
    prod 2 (prod 0 (X a) (X b) - (1 / 2 : ℂ) • transl (prod 1 (X a) (X b))) (X c) =
      X (act (dd (a : Albert) b) c) +
        (2 * μ - 1 / 3) • X ((inner ℝ b c : ℝ) • a - (inner ℝ a c : ℝ) • b)

theorem action_at_sixth (hc : gr.IsConformal ω c) (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) {X : V →ₗ[ℝ] U}
    (hX : ∀ a, X a ∈ gr.wt 2)
    (h14 : ∀ a b, prod 1 (X a) (X b) =
      X (vmul a b) + (1 / 6 * ((inner ℝ a b : ℝ) : ℂ)) • ω) (a b c : V) :
    prod 2 (prod 0 (X a) (X b) - (1 / 2 : ℂ) • transl (prod 1 (X a) (X b))) (X c) =
      X (act (dd (a : Albert) b) c)
```

## Theorem 5.3 (Carriers with a **273** exist): the last step of the proof only

For every `c ≠ 0` there is a simple vertex algebra with `X`, `A` and `B`. Its existence is not proved here. What is proved is the step after Roitman's theorem: the antisymmetric part of `X_a(0) X_b` splits by (11), and `A`, `B` are injective and satisfy the listed relations, if a vertex algebra with the Albert algebra in weight two is given.

```lean
-- Field273.lean
theorem exists_split (F : onL2.IntertwiningMap σ) :
    ∃! p : F4.onF.IntertwiningMap σ × on273.IntertwiningMap σ,
      ∀ a b : V, F (wedge2 a b) = p.1 (dd (a : Albert) b) + p.2 (pi273 (wedge2 a b))
```

```lean
-- Griess.lean
def cext {M : Type*} [AddCommGroup M] [Module ℝ M] (f : M →ₗ[ℝ] U) : (ℂ ⊗[ℝ] M) →ₗ[ℂ] U :=
  TensorProduct.AlgebraTensorModule.lift ((LinearMap.toSpanSingleton ℂ (M →ₗ[ℝ] U) f))

theorem carrier_of_griess (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ))
    (hvac : (vac : U) ≠ 0) (hc0 : c ≠ 0) (hc : gr.IsConformal ω c) (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) (Y : Albert →ₗ[ℝ] U)
    (hY2 : ∀ x, Y x ∈ gr.wt 2) (hYρ : ∀ (g : F4) x, Y (g.1 x) = ρ g (Y x))
    (hY1 : ∀ x y, prod 1 (Y x) (Y y) = Y (x * y))
    (hY3 : ∀ x y, prod 3 (Y x) (Y y) = (c / 24 * ((inner ℝ x y : ℝ) : ℂ)) • vac)
    (hω : ω = (2 : ℂ) • Y 1) :
    ∃ (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B : W273 →ₗ[ℝ] U), (∀ a, X a = Y a) ∧
      ((∀ a, X a ∈ gr.wt 2) ∧ (∀ D, A D ∈ gr.wt 3) ∧ ∀ u, B u ∈ gr.wt 3) ∧
      ((∀ g a, X (F4.onV g a) = ρ g (X a)) ∧ (∀ g D, A (F4.onF g D) = ρ g (A D)) ∧
        ∀ g u, B (on273 g u) = ρ g (B u)) ∧
      (Function.Injective (cext X) ∧ Function.Injective (cext A) ∧
        Function.Injective (cext B)) ∧
      (∀ a b, prod 3 (X a) (X b) = (c / 24 * ((inner ℝ a b : ℝ) : ℂ)) • vac) ∧
      (∀ a b, prod 2 (X a) (X b) = 0) ∧
      (∀ a b, prod 1 (X a) (X b) =
        X (vmul a b) + (1 / 6 * ((inner ℝ a b : ℝ) : ℂ)) • ω) ∧
      (∀ D a, prod 2 (A D) (X a) = X (act D a)) ∧ (∀ u a, prod 2 (B u) (X a) = 0) ∧
      (∀ u a, p52 hU (prod 1 (B u) (X a)) = (1 / 2 : ℂ) • A (phi (u ⊗ₜ[ℝ] a))) ∧
      ∀ a b, prod 0 (X a) (X b) =
        (1 / 2 : ℂ) • transl (X (vmul a b) + (1 / 6 * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
          (A (dd (a : Albert) b) + B (pi273 (wedge2 a b)))
```

## Remark 5.1 (The **273** is the exceptional part)

For free bosons `h_i` and symmetric matrices `S`, `Y_S = ¼∑ S_ij h_i(-1) h_j` has `Y_S(1) Y_T = Y_{S∘T}`, and the antisymmetric part of `Y_S(0) Y_T` is `⅛∑ [S,T]_ij h_i(-2) h_j`, which depends only on `D_{S,T} = ¼ ad_{[S,T]}`.

```lean
-- FreeBosons.lean
structure IsFreeBosons (h : ι → U) : Prop where
  prod_one : ∀ i j, prod 1 (h i) (h j) = if i = j then vac else 0
  prod_zero : ∀ i j, prod 0 (h i) (h j) = 0
  prod_of_two_le : ∀ (n : ℤ) (i j), 2 ≤ n → prod n (h i) (h j) = 0

def Y (h : ι → U) (S : Matrix ι ι ℂ) : U := (1 / 4 : ℂ) • pair h (-1) S

def jprod (S T : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (S * T + T * S)

-- assumes H : IsFreeBosons h
theorem IsFreeBosons.prod_one_Y {S T : Matrix ι ι ℂ} (hS : S.IsSymm) :
    prod 1 (Y h S) (Y h T) = Y h (jprod S T)

-- assumes H : IsFreeBosons h
theorem IsFreeBosons.antisymmetric_Y {S T : Matrix ι ι ℂ} (hS : S.IsSymm) (hT : T.IsSymm) :
    (1 / 2 : ℂ) • (prod 0 (Y h S) (Y h T) - prod 0 (Y h T) (Y h S)) =
      (1 / 8 : ℂ) • ∑ i, ∑ j, (S * T - T * S) i j • prod (-2) (h i) (h j)

theorem jordan_D (S T R : Matrix ι ι ℂ) : jprod S (jprod T R) - jprod T (jprod S R) =
    (1 / 4 : ℂ) • ((S * T - T * S) * R - R * (S * T - T * S))

theorem depends_on_D {h : ι → U} (H : IsFreeBosons h) {S T S' T' : Matrix ι ι ℂ} (hS : S.IsSymm)
    (hT : T.IsSymm) (hS' : S'.IsSymm) (hT' : T'.IsSymm)
    (hD : ∀ R : Matrix ι ι ℂ, R.IsSymm →
      jprod S (jprod T R) - jprod T (jprod S R) = jprod S' (jprod T' R) - jprod T' (jprod S' R)) :
    (1 / 2 : ℂ) • (prod 0 (Y h S) (Y h T) - prod 0 (Y h T) (Y h S)) =
      (1 / 2 : ℂ) • (prod 0 (Y h S') (Y h T') - prod 0 (Y h T') (Y h S'))
```

```lean
-- Heisenberg.lean
@[instance_reducible] def complexify : VertexAlgebra (ℂ ⊗[ℝ] U) where
  prod := cprod U
  vac := 1 ⊗ₜ[ℝ] WeightFourDatum.VertexAlgebra.vac
  truncation := cprod_truncation
  vac_prod n a := by
    induction a using TensorProduct.inductionOn with
    | tmul z x =>
      rw [cprod_tmul, one_mul, WeightFourDatum.VertexAlgebra.vac_prod]
      split_ifs
      · rfl
      · rw [TensorProduct.tmul_zero]
    | add s t hs ht => rw [map_add, hs, ht]; split_ifs <;> simp
  prod_vac a := by
    induction a using TensorProduct.inductionOn with
    | tmul z x => rw [cprod_tmul, mul_one, WeightFourDatum.VertexAlgebra.prod_vac]
    | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]
  prod_vac_nonneg n a hn := by
    induction a using TensorProduct.inductionOn with
    | tmul z x =>
      rw [cprod_tmul, WeightFourDatum.VertexAlgebra.prod_vac_nonneg n x hn, TensorProduct.tmul_zero]
    | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, add_zero]
  borcherds := cprod_borcherds

theorem exists_freeBosons (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : VertexAlgebra U) (h : ι → U),
      IsFreeBosons h ∧ (vac : U) ≠ 0 ∧
        ∀ u, prod 0 ((1 / 2 : ℂ) • ∑ i, prod (-1) (h i) (h i)) u = transl u
```

## Lemma 6.1 (Alternation and cyclicity)

`𝒪(a,b,c) = D_{a,b}⊗c + D_{b,c}⊗a + D_{c,a}⊗b` is alternating and `F₄`-equivariant, and `q𝒪 = 0`.

```lean
-- Cyclic.lean
theorem Ob_properties : (∀ a b c : V, Ob b a c = -Ob a b c ∧ Ob b c a = Ob a b c ∧
      Ob a a c = 0) ∧
    (∀ (g : F4) (a b c : V), F4.onT g (Ob a b c) = Ob (F4.onV g a) (F4.onV g b) (F4.onV g c)) ∧
    ∀ a b c : V, q (Ob a b c) = 0 ∧
      act (dd (a : Albert) b) c + act (dd (b : Albert) c) a + act (dd (c : Albert) a) b = 0
```

## Theorem 6.2 (Finite obstruction target)

`𝒪 = α id₂₇₃ ⊕ β id₁₀₅₃ ⊕ 0₁₂₇₄` with `α, β ≠ 0`; `im 𝒪 = 273 ⊕ 1053` and `ker 𝒪 = 1274`.

```lean
-- Cyclic.lean
theorem cyclic_target : LinearMap.range ObL = Ch273 ⊔ Ch1053 ∧
    LinearMap.range ObL = LinearMap.ker q ∧ LinearMap.ker ObL = La1274 ∧
    ∃ (φ : La273 ≃ₗᵢ[ℝ] Ch273) (ψ : La1053 ≃ₗᵢ[ℝ] Ch1053) (α β : ℝ), α ≠ 0 ∧ β ≠ 0 ∧
      (∀ x : La273, ObL x = α • (φ x : T)) ∧ (∀ x : La1053, ObL x = β • (ψ x : T)) ∧
      (∀ x ∈ La1274, ObL x = 0) ∧
      (∀ (g : F4) (x y : La273), (y : ⋀[ℝ]^3 V) = F4.onL g x → (φ y : T) = F4.onT g (φ x)) ∧
      ∀ (g : F4) (x y : La1053), (y : ⋀[ℝ]^3 V) = F4.onL g x → (ψ y : T) = F4.onT g (ψ x)
```

## Corollary 6.3 (A cyclic identity leaves only the **26**)

An equivariant `Y : 𝔣₄ ⊗ V → M` that satisfies the cyclic identity is `Y' ∘ q` for a unique equivariant `Y'`, and is zero on `273 ⊕ 1053`. Conversely, every `Y' ∘ q` satisfies the identity.

```lean
-- Cyclic.lean
theorem cyclic_leaves_26 {M : Type*} [AddCommGroup M] [Module ℝ M] (ρ : Representation ℝ F4 M)
    (Y : F4.onT.IntertwiningMap ρ) :
    ((∀ a b c : V, Y (dd (a : Albert) b ⊗ₜ[ℝ] c) + Y (dd (b : Albert) c ⊗ₜ[ℝ] a) +
        Y (dd (c : Albert) a ⊗ₜ[ℝ] b) = 0) →
      (∃! Y' : F4.onV.IntertwiningMap ρ, ∀ t, Y t = Y' (q t)) ∧ ∀ t ∈ Ch273 ⊔ Ch1053, Y t = 0) ∧
    ((∃ Y' : F4.onV.IntertwiningMap ρ, ∀ t, Y t = Y' (q t)) →
      ∀ a b c : V, Y (dd (a : Albert) b ⊗ₜ[ℝ] c) + Y (dd (b : Albert) c ⊗ₜ[ℝ] a) +
        Y (dd (c : Albert) a ⊗ₜ[ℝ] b) = 0)
```

## Remark 6.1 (Meaning for a carrier)

The Jacobi identity makes the products `A_D(0) X_a` satisfy the cyclic identity modulo descendants, and then they have no `273` and no `1053` part modulo descendants.

```lean
-- Cyclic.lean
theorem cyclic_mod_descendants {F : V → V → U} (hF : ∀ a b, F b a = -F a b)
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) + F a b)
    (a b c : V) : prod 0 (F a b) (X c) + prod 0 (F b c) (X a) + prod 0 (F c a) (X b) ∈
      LinearMap.range (transl : U →ₗ[ℂ] U)

theorem products_mod_descendants (A : f4 →ₗ[ℝ] U)
    (h : ∀ a b c : V, prod 0 (A (dd (a : Albert) b)) (X c) + prod 0 (A (dd (b : Albert) c)) (X a) +
      prod 0 (A (dd (c : Albert) a)) (X b) ∈ LinearMap.range (transl : U →ₗ[ℂ] U)) :
    ∀ t ∈ Ch273 ⊔ Ch1053, TensorProduct.lift ((rprod 0).compl₁₂ A X) t ∈
      LinearMap.range (transl : U →ₗ[ℂ] U)
```

## Section 7 (Explicit triple verification)

`a = diag(1,-1,0)`, `b = E₁₂+E₂₁`, `c = E₁₃+E₃₁`. `D_{x,y} = ¼ ad_{[x,y]}`; `[a,b] = 2K₁₂`, `[b,c] = K₂₃`, `[c,a] = -K₁₃`; `𝒜(a,b) = 2`, `𝒜(b,c) = 𝒜(c,a) = ½`; `M₀ = 3`, `M₁ = -3/2`, `η = -½`; `w₂₇₃ = 9/8`, `w₁₀₅₃ = 15/8`.

```lean
-- Cyclic.lean
def mA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]

def mB : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

def mC : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]

theorem witness_brackets :
    ((wa : Albert) = ofReal3 mA ∧ (wb : Albert) = ofReal3 mB ∧ (wc : Albert) = ofReal3 mC) ∧
    (∀ {A B C : Matrix (Fin 3) (Fin 3) ℝ}, A.IsSymm → B.IsSymm → C.IsSymm →
      ev (dd (ofReal3 A) (ofReal3 B)) (ofReal3 C) =
        ofReal3 ((4⁻¹ : ℝ) • ((A * B - B * A) * C - C * (A * B - B * A)))) ∧
    mA * mB - mB * mA = (2 : ℝ) • (Matrix.single 0 1 1 - Matrix.single 1 0 1) ∧
    mB * mC - mC * mB = Matrix.single 1 2 1 - Matrix.single 2 1 1 ∧
    mC * mA - mA * mC = -(Matrix.single 0 2 1 - Matrix.single 2 0 1)

theorem witness_gram : (∀ x y : Albert, (inner ℝ (dd x y) (dd x y) : ℝ) = 2⁻¹ * curv x y) ∧
    (curv wa wb = 2 ∧ curv wb wc = 1 / 2 ∧ curv wc wa = 1 / 2) ∧
    (inner ℝ wa wa : ℝ) = 2 ∧ (inner ℝ wb wb : ℝ) = 2 ∧ (inner ℝ wc wc : ℝ) = 2

def cycTerm (a b c : V) : ℝ :=
  inner ℝ (act (dd (b : Albert) c) c) (act (dd (a : Albert) b) a) -
    inner ℝ (act (dd (a : Albert) b) c) (act (dd (b : Albert) c) a)

theorem witness_values : (‖Ob wa wb wc‖ ^ 2 = 1 / 2 * (curv wa wb * inner ℝ wc wc +
        curv wb wc * inner ℝ wa wa + curv wc wa * inner ℝ wb wb) ∧ ‖Ob wa wb wc‖ ^ 2 = 3) ∧
    ((∀ a b c : V, (inner ℝ (Ob a b c) (cross (Ob a b c)) : ℝ) =
        2 * (cycTerm a b c + cycTerm b c a + cycTerm c a b)) ∧
      cycTerm wa wb wc = -1 / 4 ∧ cycTerm wb wc wa = -1 / 4 ∧ cycTerm wc wa wb = -1 / 4) ∧
    (inner ℝ (Ob wa wb wc) (cross (Ob wa wb wc)) : ℝ) = -3 / 2 ∧
    (inner ℝ (Ob wa wb wc) (cross (Ob wa wb wc)) : ℝ) / ‖Ob wa wb wc‖ ^ 2 = -1 / 2

theorem witness_channel_weights :
    (∀ a b c : V, w273 (Ob a b c) = ‖Pi273 (Ob a b c)‖ ^ 2 ∧
      w1053 (Ob a b c) = ‖Pi1053 (Ob a b c)‖ ^ 2 ∧ (Ob a b c ≠ 0 →
      w273 (Ob a b c) / ‖Ob a b c‖ ^ 2 =
          (1 - inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2) / 4 ∧
        w1053 (Ob a b c) / ‖Ob a b c‖ ^ 2 =
          (3 + inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2) / 4)) ∧
    (w273 (Ob wa wb wc) / ‖Ob wa wb wc‖ ^ 2 = 3 / 8 ∧
      w1053 (Ob wa wb wc) / ‖Ob wa wb wc‖ ^ 2 = 5 / 8) ∧
    w273 (Ob wa wb wc) = 9 / 8 ∧ w1053 (Ob wa wb wc) = 15 / 8
```

## Section 8, (O2): what is known

In a carrier with a second field `B` of weight three, the exceptional part of `A_(0) X` is minus the corresponding part of `B_(0) X`, modulo descendants. The questions (O1) and (O2) are open.

```lean
-- Cyclic.lean
theorem exceptional_part {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b)))) :
    (∀ x : ⋀[ℝ]^3 V, TensorProduct.lift ((rprod 0).compl₁₂ A X) (ObL x) +
      TensorProduct.lift ((rprod 0).compl₁₂ B X) (ObL' x) ∈
        LinearMap.range (transl : U →ₗ[ℂ] U)) ∧ Function.Injective ObL'
```
