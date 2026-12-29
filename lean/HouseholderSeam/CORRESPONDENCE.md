# The Householder seam is the self-cup of the tautological class: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`householder-seam`](https://github.com/johnzfitch/householder-seam). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Setting: Čech cohomology with locally constant coefficients

`H^n(X; A)`, `n = 1, 2`, is the limit over the open covers of `X` of the groups of cocycles modulo coboundaries, where the cochains are locally constant functions on the intersections. `cupSq a` is the Alexander–Whitney product `a_{ij} a_{jl}`. The Bockstein `β` of `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` is computed by "lift to `ℤ/4`, apply `δ`". Two cocycles have the same class if they differ by a coboundary on a common refinement.

```lean
-- Cech.lean
structure IsCover (U : I → Set X) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  exists_mem : ∀ x, ∃ i, x ∈ U i

structure IsCocycle1 (U : I → Set X) (c : I → I → X → A) : Prop where
  cont : ∀ i j, ContinuousOn (c i j) (U i ∩ U j)
  add : ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → c i j x + c j l x = c i l x

def IsCob1 (U : I → Set X) (c : I → I → X → A) : Prop :=
  ∃ b : I → X → A, (∀ i, ContinuousOn (b i) (U i)) ∧
    ∀ i j x, x ∈ U i → x ∈ U j → b j x - b i x = c i j x

def dl (e : I → I → X → A) (i j l : I) (x : X) : A := e j l x - e i l x + e i j x

structure IsCocycle2 (U : I → Set X) (k : I → I → I → X → A) : Prop where
  cont : ∀ i j l, ContinuousOn (k i j l) (U i ∩ U j ∩ U l)
  add : ∀ i j l p x, x ∈ U i → x ∈ U j → x ∈ U l → x ∈ U p →
    k j l p x - k i l p x + k i j p x - k i j l x = 0

def IsCob2 (U : I → Set X) (k : I → I → I → X → A) : Prop :=
  ∃ e : I → I → X → A, (∀ i j, ContinuousOn (e i j) (U i ∩ U j)) ∧
    ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → dl e i j l x = k i j l x

def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

def lift4 (x : ZMod 2) : ZMod 4 := (x.val : ZMod 4)

def dbl (x : ZMod 2) : ZMod 4 := 2 * lift4 x

def half (x : ZMod 4) : ZMod 2 := ((x.val / 2 : ℕ) : ZMod 2)

def cupSq (a : I → I → X → ZMod 2) (i j l : I) (x : X) : ZMod 2 := a i j x * a j l x

def IsBockstein (U : I → Set X) (a : I → I → X → ZMod 2) (k : I → I → I → X → ZMod 2) : Prop :=
  ∃ e : I → I → X → ZMod 4, (∀ i j, ContinuousOn (e i j) (U i ∩ U j)) ∧
    (∀ i j x, x ∈ U i → x ∈ U j → red (e i j x) = a i j x) ∧
    ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → dl e i j l x = dbl (k i j l x)
```

```lean
-- CechGroups.lean
structure Cocycle1 (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A]
    [TopologicalSpace A] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the cocycle -/
  c : ι → ι → X → A
  isCocycle : IsCocycle1 U c

def Rel (a b : Cocycle1 X A) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → a.ι) (s : κ → b.ι), IsCover W ∧
    (∀ k, W k ⊆ a.U (r k)) ∧ (∀ k, W k ⊆ b.U (s k)) ∧
    IsCob1 W fun i j x => a.c (r i) (r j) x - b.c (s i) (s j) x

def H1 (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : Type (max (u + 1) v) := Quotient (Cocycle1.setoid X A)

structure Cocycle2 (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A]
    [TopologicalSpace A] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the cocycle -/
  k : ι → ι → ι → X → A
  isCocycle : IsCocycle2 U k

def H2 (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : Type (max (u + 1) v) := Quotient (Cocycle2.setoid X A)

def H1.red : H1 X (ZMod 4) →+ H1 X (ZMod 2) where
  toFun := Quotient.map Cocycle1.red fun a b h => by
    obtain ⟨κ, W, r, s, hW, hr, hs, b, hb, h⟩ := h
    refine ⟨κ, W, r, s, hW, hr, hs, fun i x => HouseholderSeam.red (b i x),
      fun i => cont1 _ (hb i), fun i j x hi hj => ?_⟩
    have e := congrArg HouseholderSeam.red (h i j x hi hj)
    rw [map_sub, map_sub] at e
    exact e
  map_zero' := Quotient.sound (Cocycle1.Rel.of_eq id id
    (Cocycle1.zero X (ZMod 4)).cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun _ _ _ _ _ => map_zero _)
  map_add' x y := by
    induction x using H1.ind with | _ a; induction y using H1.ind with | _ b
    exact Quotient.sound (Cocycle1.Rel.of_eq id id (a.add b).cover (fun _ => subset_rfl)
      (fun _ => subset_rfl) fun _ _ _ _ _ => map_add _ _ _)

def H1.sq : H1 X (ZMod 2) → H2 X (ZMod 2) :=
  Quotient.map Cocycle1.sq fun a b h => by
    obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
    exact ⟨κ, W, r, s, hW, hr, hs, cupSq_congr
      (b.isCocycle.comp continuous_id hs) h⟩

def H1.bock : H1 X (ZMod 2) → H2 X (ZMod 2) :=
  Quotient.map Cocycle1.bock fun a b h =>
    (a.bock_rel_sq.trans (H2.mk_eq_iff.1 (congrArg H1.sq (H1.mk_eq_iff.2 h)))).trans
      b.bock_rel_sq.symm
```

## Scope note 2.1

A Euclidean bundle `E ⊂ X × ℝ^N` is given by frames `Q_α : U_α → St(N, r)` with `Q_αᵀ Q_α = I` and the column space `E_x`. Then `g_{αβ} = Q_αᵀ Q_β` is an `O(r)`-cocycle with `Q_β = Q_α g_{αβ}`, and `[det g_{αβ}] = w₁(E)`. In Lean `w₁` is defined as this class, and `Framing.w1_eq` proves that it does not depend on the frames.

```lean
-- Bundle.lean
structure OBundle (X : Type u) [TopologicalSpace X] (n : Type) [Fintype n] [DecidableEq n] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the transition functions -/
  g : ι → ι → X → Matrix n n ℝ
  cont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)
  orth : ∀ i j x, x ∈ U i → x ∈ U j → g i j x ∈ orthogonalGroup n ℝ
  mul : ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → g i j x * g j l x = g i l x

noncomputable def OBundle.bit (T : OBundle X n) (i j : T.ι) (x : X) : ZMod 2 := sb (T.g i j x).det

noncomputable def OBundle.w1 (T : OBundle X n) : H1 X (ZMod 2) :=
  H1.mk ⟨T.ι, T.U, T.cover, T.bit, T.isCocycle1_bit⟩

structure Framing (E : X → Submodule ℝ (Fin N → ℝ)) (n : Type) [Fintype n] [DecidableEq n] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the frames -/
  Q : ι → X → Matrix (Fin N) n ℝ
  cont : ∀ i, ContinuousOn (Q i) (U i)
  orth : ∀ i x, x ∈ U i → (Q i x)ᵀ * Q i x = 1
  range : ∀ i x, x ∈ U i → LinearMap.range (Q i x).mulVecLin = E x

theorem Framing.eq_mul (F : Framing E n) {i j : F.ι} {x : X} (hi : x ∈ F.U i) (hj : x ∈ F.U j) :
    F.Q j x = F.Q i x * ((F.Q i x)ᵀ * F.Q j x)

def Framing.toOBundle (F : Framing E n) : OBundle X n where
  ι := F.ι
  U := F.U
  cover := F.cover
  g i j x := (F.Q i x)ᵀ * F.Q j x
  cont i j := by
    have h1 : ContinuousOn (fun x => (F.Q i x)ᵀ) (F.U i ∩ F.U j) :=
      (continuous_id.matrix_transpose).comp_continuousOn ((F.cont i).mono inter_subset_left)
    have h2 := (F.cont j).mono (inter_subset_right (s := F.U i))
    exact (Continuous.matrix_mul continuous_fst continuous_snd).comp_continuousOn (h1.prodMk h2)
  orth i j x hi hj := by
    rw [mem_orthogonalGroup_iff', transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← F.eq_mul hi hj, F.orth j x hj]
  mul i j l x hi hj hl := by rw [Matrix.mul_assoc, ← F.eq_mul hj hl]

noncomputable def Framing.w1 (F : Framing E n) : H1 X (ZMod 2) := F.toOBundle.w1

theorem Framing.w1_eq (F F' : Framing E n) : F.w1 = F'.w1
```

## Proposition 3.1(1)

Let `E` have the `O(r)`-transitions `g_{αβ}`. Choose `ζ_{αβ} ∈ μ₄` with `ζ_{αβ}² = det g_{αβ}` and `ζ_{βα} = ζ_{αβ}⁻¹`, and put `κ_{αβγ} = ζ_{αβ} ζ_{βγ} ζ_{γα}`. Then `κ` is a cocycle with values in `μ₂`, and `[κ] = β(w₁(E)) = w₁(E)²`.

```lean
-- EdgeLift.lean
structure EdgeLift (T : OBundle X n) where
  /-- the edge lifts -/
  ζ : T.ι → T.ι → X → ℂ
  cont : ∀ i j, ContinuousOn (ζ i j) (T.U i ∩ T.U j)
  sq : ∀ i j x, x ∈ T.U i → x ∈ T.U j → ζ i j x ^ 2 = ((T.g i j x).det : ℂ)
  inv : ∀ i j x, x ∈ T.U i → x ∈ T.U j → ζ j i x = (ζ i j x)⁻¹

def EdgeLift.kappa (i j l : T.ι) (x : X) : ℂ := e.ζ i j x * e.ζ j l x * e.ζ l i x

theorem EdgeLift.kappa_eq {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l) :
    e.kappa i j l x = (pm (e.kbit i j l x) : ℂ)

theorem EdgeLift.kappa_cocycle {i j l p : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) (hp : x ∈ T.U p) : e.kappa j l p x * (e.kappa i l p x)⁻¹ * e.kappa i j p x *
      (e.kappa i j l x)⁻¹ = 1

noncomputable def EdgeLift.kbit (i j l : T.ι) (x : X) : ZMod 2 := sgnBit (e.kappa i j l x)

noncomputable def EdgeLift.kappaClass : H2 X (ZMod 2) :=
  H2.mk ⟨T.ι, T.U, T.cover, e.kbit, (e.isBockstein_kbit.cohomologous T.isCocycle1_bit).1⟩

theorem EdgeLift.kappaClass_eq_bock : e.kappaClass = T.w1.bock

theorem EdgeLift.kappaClass_eq_sq : e.kappaClass = T.w1.sq

theorem nonempty_edgeLift (T : OBundle X n) : Nonempty (EdgeLift T)
```

```lean
-- CechGroups.lean
theorem H1.bock_eq_sq (x : H1 X (ZMod 2)) : x.bock = x.sq
```

## Proposition 3.1(1), the name `Sq¹`

`β = Sq¹`, and `Sq¹(x) = x²` in degree one, so `[κ] = β(w₁(E)) = Sq¹(w₁(E)) = w₁(E)²`. In Lean `Sq¹ : H¹(X; ℤ/2) → H²(X; ℤ/2)` is the connecting map of `ℤ/2 → ℤ/4 → ℤ/2`. It is additive, natural, and equal to the cup square, which is the unstable axiom and determines `Sq¹` in degree one. Other degrees are not defined.

```lean
-- Steenrod.lean
def cup (a b : I → I → X → ZMod 2) (i j l : I) (x : X) : ZMod 2 := a i j x * b j l x

def H1.cup : H1 X (ZMod 2) → H1 X (ZMod 2) → H2 X (ZMod 2) :=
  Quotient.map₂ Cocycle1.cup fun a a' h b b' h' => by
    obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
    obtain ⟨κ', W', r', s', hW', hr', hs', h'⟩ := h'
    let V : κ × κ' → Set X := fun p => W p.1 ∩ W' p.2
    refine ⟨κ × κ', V, fun p => (r p.1, r' p.2), fun p => (s p.1, s' p.2), hW.inter hW',
      fun p x hx => ⟨hr _ hx.1, hr' _ hx.2⟩, fun p x hx => ⟨hs _ hx.1, hs' _ hx.2⟩, ?_⟩
    exact cup_congr
      (a'.isCocycle.comp continuous_id (V := V) (r := fun p => s p.1) fun p x hx => hs _ hx.1)
      (b.isCocycle.comp continuous_id (V := V) (r := fun p => r' p.2) fun p x hx => hr' _ hx.2)
      (h.comp continuous_id (V := V) (r := Prod.fst) fun _ _ hx => hx.1)
      (h'.comp continuous_id (V := V) (r := Prod.snd) fun _ _ hx => hx.2)

theorem H1.cup_self (x : H1 X (ZMod 2)) : x.cup x = x.sq

theorem H1.add_cup (x y z : H1 X (ZMod 2)) : (x + y).cup z = x.cup z + y.cup z

theorem H1.cup_add (x y z : H1 X (ZMod 2)) : x.cup (y + z) = x.cup y + x.cup z

theorem H1.map_cup (f : C(X, Y)) (x y : H1 Y (ZMod 2)) :
    (H1.map f x).cup (H1.map f y) = H2.map f (x.cup y)

theorem H1.cup_comm (x y : H1 X (ZMod 2)) : x.cup y = y.cup x

def H1.bockHom : H1 X (ZMod 2) →+ H2 X (ZMod 2) where
  toFun := H1.bock
  map_zero' := by rw [H1.bock_eq_sq, H1.sq_zero]
  map_add' := H1.bock_add

def H1.Sq1 : H1 X (ZMod 2) →+ H2 X (ZMod 2) := H1.bockHom

theorem H1.Sq1_spec (x y : H1 X (ZMod 2)) :
    H1.Sq1 (x + y) = H1.Sq1 x + H1.Sq1 y ∧ H1.Sq1 x = x.bock ∧ H1.Sq1 x = x.cup x ∧
      (H1.Sq1 x = 0 ↔ ∃ z : H1 X (ZMod 4), z.red = x)

theorem H1.Sq1_map (f : C(X, Y)) (x : H1 Y (ZMod 2)) :
    H1.Sq1 (H1.map f x) = H2.map f (H1.Sq1 x)

theorem EdgeLift.kappaClass_eq_Sq1 {n : Type} [Fintype n] [DecidableEq n] {T : OBundle X n}
    (e : EdgeLift T) : e.kappaClass = T.w1.bock ∧ e.kappaClass = H1.Sq1 T.w1 ∧
      e.kappaClass = T.w1.cup T.w1
```

## Proposition 3.1, the integral witness

For the choice `ζ = i^{a}`, `a ∈ {0, 1}`, on the ordered pairs, `κ_{αβγ} = (-1)^{xy} = (a ⌣ a)_{αβγ}`, because `x + y - (x ⊕ y) = 2xy`. The extension `μ₂ → μ₄ → μ₂` does not split.

```lean
-- Cech.lean
lemma lift4_add : ∀ x y : ZMod 2, lift4 x + lift4 y - lift4 (x + y) = dbl (x * y)

theorem no_section : ¬ ∃ s : ZMod 2 →+ ZMod 4, ∀ x, red (s x) = x
```

```lean
-- EdgeLift.lean
theorem EdgeLift.kappa_ordered {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) (h1 : e.ζ i j x = I ^ (T.bit i j x).val)
    (h2 : e.ζ j l x = I ^ (T.bit j l x).val)
    (h3 : e.ζ i l x = I ^ (T.bit i l x).val) :
    e.kappa i j l x = (pm (T.bit i j x * T.bit j l x) : ℂ)
```

## Proposition 3.1(2)

`ρ(g) = diag(g, g)` maps `O(r)` to `Sp(2r, ℝ)`; the image commutes with `J`, so it lies in `U(r)`. `[κ]` is the obstruction to a lift of the structure group of `E ⊕ E` through `Mp(2r, ℝ) → Sp(2r, ℝ)`. In Lean `Mp(2r, ℝ)` is the group of the pairs `(M, φ)` with `M ∈ Sp(2r, ℝ)` and `φ` a continuous function on the Siegel upper half space, `φ(Z)² = det(CZ + D)`. It is a topological group, its projection to `Sp(2r, ℝ)` is a covering map with the kernel `{1, ε}`, the cover is not trivial, and the extension does not split. `MpStructure` is the lift of the principal bundle up to isomorphism, `MpLifts` the lift of the cocycle `ρ(g_{αβ})` on a refinement; the two are equivalent.

```lean
-- Siegel.lean
def siegel (n : Type) [Fintype n] : Set (Matrix n n ℂ) :=
  {Z | Zᵀ = Z ∧ (Z.map Complex.im).PosDef}

def den (M : symplecticGroup n ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  (cx M).toBlocks₂₁ * Z + (cx M).toBlocks₂₂

theorem isUnit_den (M : symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : Z ∈ siegel n) :
    IsUnit (den M Z).det

theorem act_mem (M : symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : Z ∈ siegel n) :
    num M Z * (den M Z)⁻¹ ∈ siegel n

noncomputable def act (M : symplecticGroup n ℝ) (Z : siegel n) : siegel n :=
  ⟨num M Z * (den M Z)⁻¹, act_mem M Z.2⟩

theorem act_mul (M N : symplecticGroup n ℝ) (Z : siegel n) :
    act (M * N) Z = act M (act N Z)
```

```lean
-- Metaplectic.lean
@[ext] structure Mp (n : Type) [Fintype n] [DecidableEq n] where
  /-- the symplectic matrix -/
  M : symplecticGroup n ℝ
  /-- the square root of the factor of automorphy -/
  φ : C(siegel n, ℂ)
  sq : ∀ Z, φ Z ^ 2 = (den M Z).det

def Mp.proj : Mp n →* symplecticGroup n ℝ where
  toFun := M
  map_one' := rfl
  map_mul' _ _ := rfl

def Mp.eps : Mp n := ⟨1, ContinuousMap.const _ (-1), fun Z => by simp [den_one]⟩

theorem Mp.proj_eq_one_iff (x : Mp n) : proj x = 1 ↔ x = 1 ∨ x = eps

theorem Mp.proj_surjective : Function.Surjective (proj : Mp n → symplecticGroup n ℝ)

theorem Mp.no_section [Nonempty n] :
    ¬ ∃ s : symplecticGroup n ℝ →* Mp n, ∀ M, proj (s M) = M

def rhoMat (A : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks A 0 0 A

theorem rhoMat_mem {A : Matrix n n ℝ} (hA : A ∈ orthogonalGroup n ℝ) :
    rhoMat A ∈ symplecticGroup n ℝ

theorem rhoMat_mul_J (A : Matrix n n ℝ) : rhoMat A * J n ℝ = J n ℝ * rhoMat A ∧
    ∀ u v : n → ℝ, rhoMat A *ᵥ Sum.elim u v = Sum.elim (A *ᵥ u) (A *ᵥ v)

def rho : orthogonalGroup n ℝ →* symplecticGroup n ℝ where
  toFun A := ⟨rhoMat A.1, rhoMat_mem A.2⟩
  map_one' := Subtype.ext fromBlocks_one
  map_mul' A B := Subtype.ext (by
    change fromBlocks (A.1 * B.1) 0 0 (A.1 * B.1) = fromBlocks A.1 0 0 A.1 * fromBlocks B.1 0 0 B.1
    rw [fromBlocks_multiply]; simp)
```

```lean
-- MetaplecticLift.lean
structure MpCochain (T : OBundle X n) where
  /-- the local lifts -/
  m : T.ι → T.ι → X → Mp n
  cont : ∀ i j, ContinuousOn (m i j) (T.U i ∩ T.U j)
  lift : ∀ i j x, x ∈ T.U i → x ∈ T.U j → (m i j x).M.1 = rhoMat (T.g i j x)

def MpCochain.defect (i j l : T.ι) (x : X) : Mp n := m.m i j x * m.m j l x * (m.m i l x)⁻¹

theorem MpCochain.defect_eq {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) :
    m.defect i j l x = Mp.eps ^ (m.bit i j l x).val

def MpCochain.defectClass : H2 X (ZMod 2) :=
  H2.mk ⟨T.ι, T.U, T.cover, m.bit, (m.isBockstein_bit.cohomologous T.isCocycle1_bit).1⟩

theorem MpCochain.defect_class : m.defectClass = T.w1.bock ∧ m.defectClass = T.w1.sq

theorem MpCochain.defectClass_eq_kappaClass (e : EdgeLift T) : m.defectClass = e.kappaClass

def MpLifts (T : OBundle X n) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → T.ι) (m : κ → κ → X → Mp n), IsCover W ∧
    (∀ k, W k ⊆ T.U (r k)) ∧ (∀ i j, ContinuousOn (m i j) (W i ∩ W j)) ∧
    (∀ i j x, x ∈ W i → x ∈ W j → (m i j x).M.1 = rhoMat (T.g (r i) (r j) x)) ∧
    ∀ i j l x, x ∈ W i → x ∈ W j → x ∈ W l → m i j x * m j l x = m i l x

theorem mpLifts_iff (T : OBundle X n) : MpLifts T ↔ T.w1.sq = 0
```

```lean
-- MetaplecticCover.lean
lemma Mp.continuous_mul' : Continuous fun p : Mp n × Mp n => p.1 * p.2

lemma Mp.continuous_inv' : Continuous fun x : Mp n => x⁻¹

theorem Mp.exists_local_section (M₀ : symplecticGroup n ℝ) :
    ∃ N : Set (symplecticGroup n ℝ), IsOpen N ∧ M₀ ∈ N ∧
      ∃ s : symplecticGroup n ℝ → Mp n, ContinuousOn s N ∧ ∀ M ∈ N, (s M).M = M

theorem Mp.isCoveringMap_proj : IsCoveringMap (proj : Mp n → symplecticGroup n ℝ)

theorem Mp.joined_one_eps [Nonempty n] : Joined (1 : Mp n) eps

def MpStructure (T : OBundle X n) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → T.ι) (m : κ → κ → X → Mp n)
    (h : κ → X → symplecticGroup n ℝ), IsCover W ∧
    (∀ k, W k ⊆ T.U (r k)) ∧ (∀ i j, ContinuousOn (m i j) (W i ∩ W j)) ∧
    (∀ i j l x, x ∈ W i → x ∈ W j → x ∈ W l → m i j x * m j l x = m i l x) ∧
    (∀ i, ContinuousOn (h i) (W i)) ∧
    ∀ i j x, x ∈ W i → x ∈ W j →
      (h i x).1 * rhoMat (T.g (r i) (r j) x) = (m i j x).M.1 * (h j x).1

theorem mpStructure_iff_mpLifts (T : OBundle X n) : MpStructure T ↔ MpLifts T

theorem mpStructure_iff (T : OBundle X n) : MpStructure T ↔ T.w1.sq = 0
```

## Proposition 3.1(2), the class of a double cover of groups

The classes `w₂` and `𝔪` are obstruction classes. Let `p : G' → G` be a double cover of topological groups, `ker p = {1, ε}`, with continuous local sections, and let `P` be a principal `G`-bundle over a paracompact Hausdorff space, given by transition functions `g_{ij}`. On a refinement the `g_{ij}` have continuous lifts `m_{ij}` to `G'`. Then `m_{ij} m_{jl} = ε^{k_{ijl}} m_{il}`, and the class of `k` in `H²(X; ℤ/2)` is the class of `P`. It does not depend on the choices, it depends only on the isomorphism class of `P`, it is natural, and it is zero iff `P` lifts to `G'`.

```lean
-- DoubleCover.lean
structure GBundle (X : Type u) [TopologicalSpace X] (G : Type) [Group G] [TopologicalSpace G] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the transition functions -/
  g : ι → ι → X → G
  cont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)
  mul : ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → g i j x * g j l x = g i l x

def GBundle.map (f : C(X, Y)) (P : GBundle Y G) : GBundle X G where
  ι := P.ι
  U i := f ⁻¹' P.U i
  cover := P.cover.preimage f.continuous
  g i j x := P.g i j (f x)
  cont i j := (P.cont i j).comp f.continuous.continuousOn fun _ hx => hx
  mul i j l _ hi hj hl := P.mul i j l _ hi hj hl

def GBundle.push (φ : G' →* G) (hφ : Continuous φ) (P : GBundle X G') : GBundle X G where
  ι := P.ι
  U := P.U
  cover := P.cover
  g i j x := φ (P.g i j x)
  cont i j := hφ.comp_continuousOn (P.cont i j)
  mul i j l x hi hj hl := by rw [← map_mul, P.mul i j l x hi hj hl]

def GBundle.Iso (P P' : GBundle X G) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → P.ι) (s : κ → P'.ι) (h : κ → X → G), IsCover W ∧
    (∀ k, W k ⊆ P.U (r k)) ∧ (∀ k, W k ⊆ P'.U (s k)) ∧ (∀ k, ContinuousOn (h k) (W k)) ∧
    ∀ i j x, x ∈ W i → x ∈ W j → h i x * P.g (r i) (r j) x = P'.g (s i) (s j) x * h j x

structure DoubleCover (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G]
    [TopologicalSpace G] where
  /-- the projection -/
  p : G' →* G
  continuous_p : Continuous p
  /-- the nontrivial element of the kernel -/
  ε : G'
  ε_ne_one : ε ≠ 1
  p_eq_one_iff : ∀ x, p x = 1 ↔ x = 1 ∨ x = ε
  exists_local_section : ∀ g, ∃ N, IsOpen N ∧ g ∈ N ∧
    ∃ s : G → G', ContinuousOn s N ∧ ∀ h ∈ N, p (s h) = h

structure DoubleCover.Lift (P : GBundle X G) where
  /-- the local lifts -/
  m : P.ι → P.ι → X → G'
  cont : ∀ i j, ContinuousOn (m i j) (P.U i ∩ P.U j)
  lift : ∀ i j x, x ∈ P.U i → x ∈ P.U j → C.p (m i j x) = P.g i j x

noncomputable def DoubleCover.Lift.k (m : C.Lift P) (i j l : P.ι) (x : X) : ZMod 2 :=
  C.bit (m.m i j x * m.m j l x * (m.m i l x)⁻¹)

lemma DoubleCover.Lift.mul_eq (m : C.Lift P) {i j l : P.ι} {x : X} (hi : x ∈ P.U i) (hj : x ∈ P.U j)
    (hl : x ∈ P.U l) : m.m i j x * m.m j l x = C.e (m.k i j l x) * m.m i l x

-- assumes [IsTopologicalGroup G']; [T1Space G']
noncomputable def DoubleCover.Lift.cls (m : C.Lift P) : H2 X (ZMod 2) :=
  H2.mk ⟨P.ι, P.U, P.cover, m.k, m.isCocycle2_k⟩

theorem DoubleCover.exists_lift [ParacompactSpace X] [T2Space X] (P : GBundle X G) :
    ∃ P' : GBundle X G, GBundle.Iso P P' ∧ Nonempty (C.Lift P')

-- assumes [IsTopologicalGroup G']; [T1Space G']; [ParacompactSpace X]; [T2Space X]
noncomputable def DoubleCover.cls (P : GBundle X G) : H2 X (ZMod 2) :=
  (C.exists_lift P).choose_spec.2.some.cls

-- assumes [IsTopologicalGroup G']; [T1Space G']; [ParacompactSpace X]; [T2Space X];
--   [IsTopologicalGroup G]
theorem DoubleCover.cls_eq (h : GBundle.Iso P P') (m : C.Lift P') : C.cls P = m.cls

-- assumes [IsTopologicalGroup G']; [T1Space G']; [ParacompactSpace X]; [T2Space X];
--   [IsTopologicalGroup G]
theorem DoubleCover.cls_congr (h : GBundle.Iso P P') : C.cls P = C.cls P'

-- assumes [IsTopologicalGroup G']; [T1Space G']; [ParacompactSpace X]; [T2Space X];
--   [ParacompactSpace Y]; [T2Space Y]; [IsTopologicalGroup G]
theorem DoubleCover.cls_map (f : C(X, Y)) (Q : GBundle Y G) :
    C.cls (Q.map f) = H2.map f (C.cls Q)

def DoubleCover.Lifts (P : GBundle X G) : Prop :=
  ∃ P' : GBundle X G', GBundle.Iso (P'.push C.p C.continuous_p) P

-- assumes [IsTopologicalGroup G']; [T1Space G']; [ParacompactSpace X]; [T2Space X];
--   [IsTopologicalGroup G]
theorem DoubleCover.cls_eq_zero_iff (P : GBundle X G) : C.cls P = 0 ↔ C.Lifts P
```

## Proposition 3.1(2), `w₂(E ⊕ E) = w₁(E)²` from the Whitney formula

By the Whitney formula `w₂(E ⊕ E) = w₁(E) ⌣ w₁(E)`. This theorem has the Whitney formula as a hypothesis: it is a field of `WhitneyClasses`. The next entry defines `w₂` and proves the formula.

```lean
-- Whitney.lean
noncomputable def toO (A : Matrix n n ℝ) : orthogonalGroup n ℝ :=
  if h : A ∈ orthogonalGroup n ℝ then ⟨A, h⟩ else 1

noncomputable def OBundle.frames (T : OBundle X n) : GBundle X (orthogonalGroup n ℝ) where
  ι := T.ι
  U := T.U
  cover := T.cover
  g i j x := toO (T.g i j x)
  cont i j := continuousOn_toO (T.cont i j) fun x hx => T.orth i j x hx.1 hx.2
  mul i j l x hi hj hl := Subtype.ext (by
    rw [Submonoid.coe_mul, toO_coe (T.orth i j x hi hj), toO_coe (T.orth j l x hj hl),
      toO_coe (T.orth i l x hi hl), T.mul i j l x hi hj hl])

def OBundle.Iso (T T' : OBundle X n) : Prop := GBundle.Iso T.frames T'.frames

theorem OBundle.w1_congr {T T' : OBundle X n} (h : T.Iso T') : T.w1 = T'.w1

def OBundle.sum (T : OBundle X n) (T' : OBundle X n') : OBundle X (n ⊕ n') where
  ι := T.ι × T'.ι
  U p := T.U p.1 ∩ T'.U p.2
  cover := T.cover.inter T'.cover
  g p q x := fromBlocks (T.g p.1 q.1 x) 0 0 (T'.g p.2 q.2 x)
  cont p q := by
    have h : ContinuousOn (T.g p.1 q.1) ((T.U p.1 ∩ T'.U p.2) ∩ (T.U q.1 ∩ T'.U q.2)) :=
      (T.cont p.1 q.1).mono fun x hx => ⟨hx.1.1, hx.2.1⟩
    have h' : ContinuousOn (T'.g p.2 q.2) ((T.U p.1 ∩ T'.U p.2) ∩ (T.U q.1 ∩ T'.U q.2)) :=
      (T'.cont p.2 q.2).mono fun x hx => ⟨hx.1.2, hx.2.2⟩
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    rcases a with a | a <;> rcases b with b | b
    · exact continuousOn_pi.1 (continuousOn_pi.1 h a) b
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_pi.1 (continuousOn_pi.1 h' a) b
  orth p q x hp hq := by
    have h := (mem_orthogonalGroup_iff n ℝ).1 (T.orth p.1 q.1 x hp.1 hq.1)
    have h' := (mem_orthogonalGroup_iff n' ℝ).1 (T'.orth p.2 q.2 x hp.2 hq.2)
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
    simp [h, h']
  mul p q s x hp hq hs := by
    rw [fromBlocks_multiply]
    simp [T.mul _ _ _ x hp.1 hq.1 hs.1, T'.mul _ _ _ x hp.2 hq.2 hs.2]

theorem OBundle.w1_sum (T : OBundle X n) (T' : OBundle X n') : (T.sum T').w1 = T.w1 + T'.w1

theorem OBundle.double_iso_sum (T : OBundle X n) : T.double.Iso (T.sum T)

structure WhitneyClasses (X : Type u) [TopologicalSpace X] where
  /-- the class `w₂(E)` -/
  w2 : ∀ {n : Type} [Fintype n] [DecidableEq n], OBundle X n → H2 X (ZMod 2)
  congr : ∀ {n : Type} [Fintype n] [DecidableEq n] {T T' : OBundle X n}, T.Iso T' → w2 T = w2 T'
  whitney : ∀ {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (T : OBundle X n) (T' : OBundle X n'), w2 (T.sum T') = w2 T + T.w1.cup T'.w1 + w2 T'

theorem w2_double_of_whitney (W : WhitneyClasses X) (T : OBundle X n) :
    W.w2 T.double = T.w1.sq ∧ W.w2 T.double = T.w1.bock
```

## Proposition 3.1(2), the class `w₂` and `w₂(E ⊕ E) = w₁(E)²`

`w₂(E)` is defined as the class of the double cover `Pin(n) → O(n)`, where `Pin(n)` is generated by the unit vectors in the Clifford algebra with `v² = |v|²`, and by `-1`. The class is invariant under isomorphisms, natural, zero for bundles of rank less than two, and satisfies the Whitney formula `w₂(E ⊕ E') = w₂(E) + w₁(E) ⌣ w₁(E') + w₂(E')`. So `w₂(E ⊕ E) = w₁(E)²` for every Euclidean bundle over a paracompact Hausdorff space.

```lean
-- PinGroup.lean
def qf (n : Type) [Fintype n] : QuadraticForm ℝ (n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun _ : n => (1 : ℝ)

abbrev Cl (n : Type) [Fintype n] : Type := CliffordAlgebra (qf n)

abbrev cvec : (n → ℝ) →ₗ[ℝ] Cl n := ι (qf n)

def unitVec (v : n → ℝ) (h : v ⬝ᵥ v = 1) : (Cl n)ˣ :=
  ⟨cvec v, cvec v, by rw [cvec_mul_self, h, map_one], by rw [cvec_mul_self, h, map_one]⟩

def Pin (n : Type) [Fintype n] : Subgroup (Cl n)ˣ :=
  Subgroup.closure ({-1} ∪ {x | ∃ v h, x = unitVec v h})

def hrefl (v : n → ℝ) : Matrix n n ℝ := 1 - (2 : ℝ) • vecMulVec v v

structure PinSpec (x : Cl n) (g : Matrix n n ℝ) : Prop where
  orth : g ∈ orthogonalGroup n ℝ
  act : ∀ w, involute x * cvec w = cvec (g *ᵥ w) * x
  parity : involute x = g.det • x
  reverse_mul : reverse x * x = 1

theorem exists_pinSpec {x : (Cl n)ˣ} (hx : x ∈ Pin n) : ∃ g, PinSpec (x : Cl n) g

lemma PinSpec.unique {x : (Cl n)ˣ} {g g' : Matrix n n ℝ}
    (h : ∀ w, involute (x : Cl n) * cvec w = cvec (g *ᵥ w) * x)
    (h' : ∀ w, involute (x : Cl n) * cvec w = cvec (g' *ᵥ w) * x) : g = g'

def pinProj : Pin n →* orthogonalGroup n ℝ :=
  MonoidHom.mk' (fun x => ⟨(exists_pinSpec x.2).choose, (exists_pinSpec x.2).choose_spec.orth⟩)
    fun x y => Subtype.ext (PinSpec.unique (exists_pinSpec (x * y).2).choose_spec.act fun w => by
      have h1 := (exists_pinSpec x.2).choose_spec.act
      have h2 := (exists_pinSpec y.2).choose_spec.act
      change involute (((x : (Cl n)ˣ) : Cl n) * ((y : (Cl n)ˣ) : Cl n)) * _ =
        cvec ((_ * _) *ᵥ w) * (((x : (Cl n)ˣ) : Cl n) * ((y : (Cl n)ˣ) : Cl n))
      rw [map_mul, mul_assoc, h2, ← mul_assoc, h1, mulVec_mulVec, mul_assoc])

def pinEps : Pin n := ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩

lemma pinEps_ne_one : (pinEps : Pin n) ≠ 1

theorem pinProj_eq_one_iff (x : Pin n) : pinProj x = 1 ↔ x = 1 ∨ x = pinEps

theorem continuous_pinProj : Continuous (pinProj : Pin n → orthogonalGroup n ℝ)
```

```lean
-- PinCover.lean
def pinVec (v : n → ℝ) : Pin n :=
  if h : v ⬝ᵥ v = 1 then ⟨unitVec v h, Subgroup.subset_closure (Or.inr ⟨v, h, rfl⟩)⟩ else 1

theorem pinProj_pinVec {v : n → ℝ} (h : v ⬝ᵥ v = 1) : (pinProj (pinVec v)).1 = hrefl v

theorem pinProj_surjective : Function.Surjective (pinProj : Pin n → orthogonalGroup n ℝ)

theorem exists_section_near_one : ∃ N : Set (orthogonalGroup n ℝ), IsOpen N ∧ 1 ∈ N ∧
    ∃ σ : orthogonalGroup n ℝ → Pin n, ContinuousOn σ N ∧ ∀ g ∈ N, pinProj (σ g) = g

def pinCover (n : Type) [Fintype n] [DecidableEq n] :
    DoubleCover (Pin n) (orthogonalGroup n ℝ) where
  p := pinProj
  continuous_p := continuous_pinProj
  ε := pinEps
  ε_ne_one := pinEps_ne_one
  p_eq_one_iff := pinProj_eq_one_iff
  exists_local_section g₀ := by
    obtain ⟨N, hN, h1, σ, hσ, h⟩ := exists_section_near_one (n := n)
    obtain ⟨x, hx⟩ := pinProj_surjective g₀
    have hc : Continuous fun g : orthogonalGroup n ℝ => g₀⁻¹ * g :=
      continuous_const.mul continuous_id
    refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' N, hN.preimage hc, ?_, fun g => x * σ (g₀⁻¹ * g),
      continuousOn_const.mul (hσ.comp hc.continuousOn fun _ hg => hg), fun g hg => ?_⟩
    · change g₀⁻¹ * g₀ ∈ N
      rw [inv_mul_cancel]; exact h1
    · rw [map_mul, h _ hg, hx, mul_inv_cancel_left]
```

```lean
-- PinSum.lean
def pinL (n n' : Type) [Fintype n] [Fintype n'] : Pin n →* Pin (n ⊕ n') :=
  ((Units.map (clL n n' : Cl n →* Cl (n ⊕ n'))).comp (Pin n).subtype).codRestrict _ fun x => by
    obtain ⟨x, hx⟩ := x
    change Units.map _ x ∈ _
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨v, h, rfl⟩
      · refine Subgroup.subset_closure (Or.inl (Units.ext ?_))
        change clL n n' (-1) = -1
        rw [map_neg, map_one]
      · refine Subgroup.subset_closure (Or.inr ⟨Sum.elim v 0, by simpa [dotProduct] using h,
          Units.ext (clL_cvec v)⟩)
    | one => rw [map_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact inv_mem hx

def pinR (n n' : Type) [Fintype n] [Fintype n'] : Pin n' →* Pin (n ⊕ n') :=
  ((Units.map (clR n n' : Cl n' →* Cl (n ⊕ n'))).comp (Pin n').subtype).codRestrict _ fun x => by
    obtain ⟨x, hx⟩ := x
    change Units.map _ x ∈ _
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨v, h, rfl⟩
      · refine Subgroup.subset_closure (Or.inl (Units.ext ?_))
        change clR n n' (-1) = -1
        rw [map_neg, map_one]
      · refine Subgroup.subset_closure (Or.inr ⟨Sum.elim 0 v, by simpa [dotProduct] using h,
          Units.ext (clR_cvec v)⟩)
    | one => rw [map_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact inv_mem hx

lemma pinProj_mul (x : Pin n) (y : Pin n') :
    (pinProj (pinR n n' y * pinL n n' x)).1 = fromBlocks (pinProj x).1 0 0 (pinProj y).1

def pinBit (x : Pin n) : ZMod 2 := sb (pinProj x).1.det

theorem pin_comm (x : Pin n) (y : Pin n') :
    pinL n n' x * pinR n n' y =
      (pinCover (n ⊕ n')).e (pinBit x * pinBit y) * (pinR n n' y * pinL n n' x)
```

```lean
-- StiefelWhitney.lean
-- assumes [ParacompactSpace X]; [T2Space X]
def OBundle.w2 (T : OBundle X n) : H2 X (ZMod 2) := (pinCover n).cls T.frames

-- assumes [ParacompactSpace X]; [T2Space X]
theorem OBundle.w2_congr {T T' : OBundle X n} (h : T.Iso T') : T.w2 = T'.w2

-- assumes [ParacompactSpace X]; [T2Space X]; [ParacompactSpace Y]; [T2Space Y]
theorem OBundle.w2_map (f : C(X, Y)) (T : OBundle Y n) : (T.map f).w2 = H2.map f T.w2

-- assumes [ParacompactSpace X]; [T2Space X]
theorem OBundle.w2_eq_zero_iff (T : OBundle X n) : T.w2 = 0 ↔ (pinCover n).Lifts T.frames

-- assumes [ParacompactSpace X]; [T2Space X]
theorem OBundle.w2_line [Unique n] (T : OBundle X n) : T.w2 = 0

-- assumes [ParacompactSpace X]; [T2Space X]
theorem OBundle.w2_rank_lt_two (T : OBundle X n) (h : Fintype.card n < 2) : T.w2 = 0

-- assumes [ParacompactSpace X]; [T2Space X]
theorem OBundle.w2_sum (T : OBundle X n) (T' : OBundle X n') :
    (T.sum T').w2 = T.w2 + T.w1.cup T'.w1 + T'.w2

def whitneyClasses (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X] :
    WhitneyClasses X where
  w2 T := T.w2
  congr h := OBundle.w2_congr h
  whitney T T' := T.w2_sum T'

-- assumes [ParacompactSpace X]; [T2Space X]
theorem OBundle.w2_double (T : OBundle X n) :
    T.double.w2 = T.w1.sq ∧ T.double.w2 = T.w1.bock
```

## Proposition 3.1(2), the universal class `𝔪` of the metaplectic cover

`[κ] = (Bρ ∘ f)^* 𝔪`. In Lean there is no classifying space. `mClass P` is the class of the double cover `Mp(2r, ℝ) → Sp(2r, ℝ)` for a principal `Sp(2r, ℝ)`-bundle `P`, and it stands for the pull-back of `𝔪` along a classifying map of `P`. It is invariant and natural, it is zero iff `P` lifts to `Mp(2r, ℝ)`, it is not always zero, and `𝔪(ρ(E)) = w₁(E)²`.

```lean
-- SymplecticClass.lean
def mpCover (n : Type) [Fintype n] [DecidableEq n] :
    DoubleCover (Mp n) (symplecticGroup n ℝ) where
  p := Mp.proj
  continuous_p := Mp.continuous_proj
  ε := Mp.eps
  ε_ne_one := Mp.eps_ne_one
  p_eq_one_iff := Mp.proj_eq_one_iff
  exists_local_section := Mp.exists_local_section

def OBundle.rho (T : OBundle X n) : GBundle X (symplecticGroup n ℝ) :=
  T.frames.push HouseholderSeam.rho continuous_rho

-- assumes [ParacompactSpace X]; [T2Space X]
def mClass (P : GBundle X (symplecticGroup n ℝ)) : H2 X (ZMod 2) := (mpCover n).cls P

-- assumes [ParacompactSpace X]; [T2Space X]
theorem mClass_congr {P P' : GBundle X (symplecticGroup n ℝ)} (h : GBundle.Iso P P') :
    mClass P = mClass P'

-- assumes [ParacompactSpace X]; [T2Space X]; [ParacompactSpace Y]; [T2Space Y]
theorem mClass_map (f : C(X, Y)) (P : GBundle Y (symplecticGroup n ℝ)) :
    mClass (P.map f) = H2.map f (mClass P)

-- assumes [ParacompactSpace X]; [T2Space X]
theorem mClass_eq_zero_iff (P : GBundle X (symplecticGroup n ℝ)) :
    mClass P = 0 ↔ (mpCover n).Lifts P

-- assumes [ParacompactSpace X]; [T2Space X]
theorem mClass_rho (T : OBundle X n) : mClass T.rho = T.w1.sq ∧ mClass T.rho = T.w1.bock

theorem exists_mClass_ne_zero :
    ∃ P : GBundle (Refl 3) (symplecticGroup Unit ℝ), mClass P ≠ 0
```

## Proposition 3.1(1) and (2), all equalities

`[κ] = β(w₁(E)) = Sq¹(w₁(E)) = w₁(E)² = w₂(E ⊕ E) = 𝔪(ρ(E))`.

```lean
-- ClassChain.lean
-- assumes [ParacompactSpace X]; [T2Space X]
theorem kappaClass_chain (T : OBundle X n) (ζ : EdgeLift T) :
    ζ.kappaClass = T.w1.bock ∧ ζ.kappaClass = H1.Sq1 T.w1 ∧ ζ.kappaClass = T.w1.cup T.w1 ∧
      ζ.kappaClass = T.double.w2 ∧ ζ.kappaClass = mClass T.rho
```

## Proposition 3.1(3)

The equality of the representatives, `κ_{αβγ} = c(g_{αβ}, g_{βγ})`, with the cocycle `c` of a section `s` of the cover, `s(g)² = det g`, holds for `α < β < γ` if `ζ_{αβ} = s(g_{αβ})` for `α < β`, but not for an arbitrary choice of the square roots. With `ζ_{αβ} = η_{αβ} s(g_{αβ})`, `η_{αβ} = ±1`, it holds on a triple iff `η_{αβ} η_{βγ} = η_{αγ}`. For an involution `g` with `det g = -1` no section has `s(g)² = -1` and `s(g) = s(g)⁻¹`.

```lean
-- Metaplectic.lean
def Mp.hat (A : Matrix n n ℝ) (ζ : ℂ) : Mp n :=
  if h : A ∈ orthogonalGroup n ℝ ∧ ζ ^ 2 = (A.det : ℂ) then
    ⟨⟨rhoMat A, rhoMat_mem h.1⟩, ContinuousMap.const _ ζ, fun Z => by
      rw [den_rho (A := A) rfl]; exact h.2⟩
  else 1

def Mp.val (x : Mp n) : ℂ := x.φ (basePt n)

theorem Mp.eq_const {x : Mp n} {A : Matrix n n ℝ} (h : x.M.1 = rhoMat A) :
    x.val ^ 2 = (A.det : ℂ) ∧ ∀ Z, x.φ Z = x.val

theorem Mp.eq_hat {x : Mp n} (hA : A ∈ orthogonalGroup n ℝ) (h : x.M.1 = rhoMat A) :
    x = hat A x.val

theorem Mp.hat_mul (hA : A ∈ orthogonalGroup n ℝ) (h : ζ ^ 2 = (A.det : ℂ))
    (hB : B ∈ orthogonalGroup n ℝ) (h' : ξ ^ 2 = (B.det : ℂ)) :
    hat A ζ * hat B ξ = hat (A * B) (ζ * ξ)

theorem Mp.mul_self_eq_eps {x : Mp n} (hA : A ∈ orthogonalGroup n ℝ) (h : x.M.1 = rhoMat A)
    (h2 : A * A = 1) (hd : A.det = -1) : x * x = eps ∧ x⁻¹ ≠ x
```

```lean
-- MetaplecticLift.lean
def secCocycle (s : Matrix n n ℝ → ℂ) (A B : Matrix n n ℝ) : ℂ := s A * s B / s (A * B)

theorem secCocycle_spec {s : Matrix n n ℝ → ℂ}
    (hs : ∀ A ∈ orthogonalGroup n ℝ, s A ^ 2 = (A.det : ℂ)) {A B : Matrix n n ℝ}
    (hA : A ∈ orthogonalGroup n ℝ) (hB : B ∈ orthogonalGroup n ℝ) :
    Mp.hat A (s A) * Mp.hat B (s B) =
      Mp.hat 1 (secCocycle s A B) * Mp.hat (A * B) (s (A * B))

theorem kappa_eq_section_iff (hs : ∀ A ∈ orthogonalGroup n ℝ, s A ^ 2 = (A.det : ℂ))
    {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l) :
    e.kappa i j l x = secCocycle s (T.g i j x) (T.g j l x) ↔
      e.ζ i j x / s (T.g i j x) * (e.ζ j l x / s (T.g j l x)) = e.ζ i l x / s (T.g i l x)

theorem kappa_eq_section {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l)
    (h1 : e.ζ i j x = s (T.g i j x)) (h2 : e.ζ j l x = s (T.g j l x))
    (h3 : e.ζ i l x = s (T.g i l x)) :
    e.kappa i j l x = secCocycle s (T.g i j x) (T.g j l x)

theorem kappa_ne_section (hs : ∀ A ∈ orthogonalGroup n ℝ, s A ^ 2 = (A.det : ℂ))
    {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (h2 : T.g i j x * T.g i j x = 1)
    (hd : (T.g i j x).det = -1) :
    ¬ ∀ p q r, x ∈ T.U p → x ∈ T.U q → x ∈ T.U r →
      e.kappa p q r x = secCocycle s (T.g p q x) (T.g q r x)

theorem exists_edgeLift_ne_section : ∃ (T : OBundle Unit Unit) (e : EdgeLift T) (i j l : T.ι),
    ∀ s : Matrix Unit Unit ℝ → ℂ, (∀ A ∈ orthogonalGroup Unit ℝ, s A ^ 2 = (A.det : ℂ)) →
      s 1 = 1 → e.kappa i j l () = 1 ∧ secCocycle s (T.g i j ()) (T.g j l ()) = -1
```

## Definition 4.1

`H(u) = I - 2uuᵀ/uᵀu ∈ O(m)` for `u ≠ 0` is the reflection in the hyperplane `u^⊥`. The reflector locus is `Refl_m = {H(u) : u ≠ 0}`, and `q([u]) = H(u)`.

```lean
-- Reflector.lean
noncomputable def hou (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u

theorem hou_mem_orthogonalGroup (u : Fin m → ℝ) : hou u ∈ orthogonalGroup (Fin m) ℝ

theorem det_hou (hu : u ≠ 0) : (hou u).det = -1

theorem hou_eq_reflection (u v : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (hou u.ofLp *ᵥ v.ofLp) = (Submodule.span ℝ {u})ᗮ.reflection v
```

```lean
-- ReflectorSpace.lean
def Refl (m : ℕ) : Type := {H : Matrix (Fin m) (Fin m) ℝ // ∃ u, u ≠ 0 ∧ H = hou u}
```

```lean
-- Projective.lean
abbrev RP (m : ℕ) : Type := Projectivization ℝ (Fin m → ℝ)

def q : RP m → Refl m := Projectivization.lift (fun u => Refl.mk u.1 u.2)
  fun a b t h => by
    have ht : t ≠ 0 := by
      rintro rfl; rw [zero_smul] at h; exact a.2 h
    exact ((Refl.mk_eq_iff b.2 a.2).2 ⟨t, ht, h⟩).symm
```

## Lemma 4.1

`q` is a well-defined smooth embedding, so `Refl_m ≅ ℝP^{m-1}`. A transport whose output depends on the input only through the reflector factors through `ℝP^{m-1}`. A transport that depends on `(y, u)` only through `(y, ‖u‖, H(u))` is defined on `Y × (0, ε) × ℝP^{m-1}`. The map `u ↦ (‖u‖, [u])` identifies `(ℝ^m ∖ 0)/{±1}` with `(0, ∞) × ℝP^{m-1}`.

```lean
-- Reflector.lean
theorem hou_smul {c : ℝ} (hc : c ≠ 0) (u : Fin m → ℝ) : hou (c • u) = hou u

theorem hou_eq_iff (hu : u ≠ 0) (hv : v ≠ 0) : hou u = hou v ↔ ∃ c : ℝ, c ≠ 0 ∧ v = c • u

theorem hou_conj {R : Matrix (Fin m) (Fin m) ℝ} (hR : R ∈ orthogonalGroup (Fin m) ℝ)
    (u : Fin m → ℝ) : hou (R *ᵥ u) = R * hou u * Rᵀ
```

```lean
-- Projective.lean
theorem q_bijective : Function.Bijective (q : RP m → Refl m)

def qHomeo (m : ℕ) : RP m ≃ₜ Refl m :=
  continuous_q.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q q_bijective)

theorem factor_reflector {Z : Type*} (f : {u : Fin m → ℝ // u ≠ 0} → Z)
    (hf : ∀ u v, Refl.mk u.1 u.2 = Refl.mk v.1 v.2 → f u = f v) :
    ∃! F : RP m → Z, ∀ u, F (Projectivization.mk ℝ u.1 u.2) = f u

theorem factor_reflector_continuous {Z : Type*} [TopologicalSpace Z]
    {f : {u : Fin m → ℝ // u ≠ 0} → Z} (hf : Continuous f) {F : RP m → Z}
    (hF : ∀ u, F (Projectivization.mk ℝ u.1 u.2) = f u) : Continuous F

def nrm (u : Fin m → ℝ) : ℝ := √(u ⬝ᵥ u)

theorem factor_normal {Y Z : Type*} {ε : ℝ} (f : Y × {u : Fin m → ℝ // u ≠ 0 ∧ nrm u < ε} → Z)
    (hf : ∀ y u v, nrm u.1 = nrm v.1 → Refl.mk u.1 u.2.1 = Refl.mk v.1 v.2.1 →
      f (y, u) = f (y, v)) :
    ∃ F : Y × Ioo 0 ε × RP m → Z,
      (∀ y u, F (y, ⟨nrm u.1, nrm_pos u.2.1, u.2.2⟩, Projectivization.mk ℝ u.1 u.2.1) = f (y, u)) ∧
      (∀ F' : Y × Ioo 0 ε × RP m → Z, (∀ y u,
        F' (y, ⟨nrm u.1, nrm_pos u.2.1, u.2.2⟩, Projectivization.mk ℝ u.1 u.2.1) = f (y, u)) →
          F' = F) ∧
      ∀ [TopologicalSpace Y] [TopologicalSpace Z], Continuous f → Continuous F

def polar (u : {u : Fin m → ℝ // u ≠ 0}) : Ioi (0 : ℝ) × RP m :=
  (⟨nrm u.1, nrm_pos u.2⟩, Projectivization.mk ℝ u.1 u.2)

theorem polar_eq_iff (u v : {u : Fin m → ℝ // u ≠ 0}) :
    polar u = polar v ↔ v.1 = u.1 ∨ v.1 = -u.1

theorem isQuotientMap_polar : IsQuotientMap (polar : {u : Fin m → ℝ // u ≠ 0} → _)
```

```lean
-- ProjectiveSmooth.lean
def aff (i : Fin (d + 1)) : OpenPartialHomeomorph (RP (d + 1)) (Fin d → ℝ) where
  toFun := affCoord i
  invFun w := Projectivization.mk ℝ (ins i w) (ins_ne_zero i w)
  source := affSource i
  target := univ
  map_source' _ _ := trivial
  map_target' w _ := (mk_mem_affSource _).2 (by rw [ins_same]; exact one_ne_zero)
  left_inv' p hp := by
    induction p using Projectivization.ind with | _ u hu
    have hi := (mk_mem_affSource hu).1 hp
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ hu).2 ⟨(u i)⁻¹, ?_⟩
    exact (ins_affCoord hu hi).symm
  right_inv' w _ := by
    funext k
    rw [affCoord_mk, ins_same, ins_succAbove, div_one]
  open_source := isOpen_affSource i
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (isQuotientMap_mk.continuousOn_isOpen_iff (isOpen_affSource i)).2 ?_
    refine continuousOn_pi.2 fun k => ContinuousOn.div ?_ ?_ fun u hu => ?_
    · exact ((continuous_apply _).comp continuous_subtype_val).continuousOn
    · exact ((continuous_apply _).comp continuous_subtype_val).continuousOn
    · exact (mk_mem_affSource u.2).1 hu
  continuousOn_invFun := by
    refine (isQuotientMap_mk.continuous.comp
      ((continuous_ins i).subtype_mk (ins_ne_zero i))).continuousOn

def qMat (p : RP (d + 1)) : Fin (d + 1) → Fin (d + 1) → ℝ := (q p).1

theorem isSmoothEmbedding_q (d : ℕ) (n : ℕ∞ω) :
    IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin (d + 1) → Fin (d + 1) → ℝ) n
      (qMat : RP (d + 1) → _)
```

## Lemma 5.1

For `u ≠ 0`, `ker(H(u) + I) = ℝu`, and the eigenspace of `+1` is `u^⊥`. So the `-1` eigenline pulls back under `q` to the tautological line bundle `λ`, and `w₁(q^*ℓ) = a`.

```lean
-- Reflector.lean
theorem ker_hou_add_one (hu : u ≠ 0) :
    LinearMap.ker (hou u + 1).mulVecLin = Submodule.span ℝ {u}

theorem ker_hou_sub_one (hu : u ≠ 0) (v : Fin m → ℝ) :
    v ∈ LinearMap.ker (hou u - 1).mulVecLin ↔ u ⬝ᵥ v = 0
```

```lean
-- Bundle.lean
noncomputable def aClass (m : ℕ) : H1 (Refl m) (ZMod 2) :=
  H1.mk ⟨Fin m, chart, isCover_chart m, pivot, isCocycle1_pivot m⟩

def axis (m : ℕ) (H : Refl m) : Submodule ℝ (Fin m → ℝ) := LinearMap.ker (H.1 + 1).mulVecLin

theorem axis_mk {u : Fin m → ℝ} (hu : u ≠ 0) :
    axis m (Refl.mk u hu) = Submodule.span ℝ {u}

theorem w1_axis (F : Framing (axis m) Unit) : F.w1 = aClass m
```

```lean
-- AxisBundle.lean
theorem axis_q (p : RP m) : axis m (q p) = p.submodule
```

## Lemma 6.1

The two unit `-1` eigenvectors of `H(u)` are `±u/‖u‖`; the bundle of these choices is the double cover `S^{m-1} → ℝP^{m-1}`. In the charts `V_i = {u_i ≠ 0}` with the section `û^{(i)} = sign(u_i) u/‖u‖` the transition is `ε_{ij} = sign(u_i u_j)`, the transition cocycle of `λ`, so `[ε] = w₁(λ) = a`. If `det E ≅ λ`, then `w₁(E) = a`.

```lean
-- Reflector.lean
theorem unit_eigenvector_iff (hu : u ≠ 0) (v : Fin m → ℝ) :
    (hou u *ᵥ v = -v ∧ v ⬝ᵥ v = 1) ↔
      v = (√(u ⬝ᵥ u))⁻¹ • u ∨ v = -((√(u ⬝ᵥ u))⁻¹ • u)
```

```lean
-- ReflectorSpace.lean
noncomputable def sb (t : ℝ) : ZMod 2 := if t < 0 then 1 else 0

def pm (x : ZMod 2) : ℝ := (-1) ^ x.val

def chart (i : Fin m) : Set (Refl m) := {H | H.1 i i ≠ 1}

noncomputable def pivot (i j : Fin m) (H : Refl m) : ZMod 2 := sb (off H i j)

lemma pm_pivot_mk {u : Fin m → ℝ} (hu : u ≠ 0) {i j : Fin m} (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pm (pivot i j (Refl.mk u hu)) = Real.sign (u i * u j)

theorem isCover_chart (m : ℕ) : IsCover (chart : Fin m → Set (Refl m))

theorem isCocycle1_pivot (m : ℕ) : IsCocycle1 (chart : Fin m → Set (Refl m)) pivot

noncomputable def sec (i : Fin m) (H : Refl m) : Fin m → ℝ :=
  fun j => off H j i / 2 / √(off H i i / 2)

theorem sec_mk {u : Fin m → ℝ} (hu : u ≠ 0) {i : Fin m} (hi : u i ≠ 0) :
    sec i (Refl.mk u hu) = Real.sign (u i) • (√(u ⬝ᵥ u))⁻¹ • u

theorem sec_spec {i : Fin m} {H : Refl m} (hH : H ∈ chart i) :
    sec i H ⬝ᵥ sec i H = 1 ∧ H.1 *ᵥ sec i H = -sec i H ∧ H.1 = hou (sec i H)

theorem sec_transition {i j : Fin m} {H : Refl m} (hi : H ∈ chart i) (hj : H ∈ chart j) :
    sec j H = pm (pivot i j H) • sec i H

abbrev Sph (m : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1

noncomputable def ax (x : Sph m) : Refl m := Refl.mk x.1.ofLp x.ne_zero

theorem ax_eq_iff {x y : Sph m} : ax x = ax y ↔ y = x ∨ y = -x
```

```lean
-- Bundle.lean
theorem axisFraming_g {i j : Fin m} {H : Refl m} (hi : H ∈ chart i) (hj : H ∈ chart j) :
    (axisFraming m).toOBundle.g i j H = of fun _ _ => pm (pivot i j H)

def OBundle.DetIso (T : OBundle X n) (T' : OBundle X n') : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → T.ι) (s : κ → T'.ι) (h : κ → X → ℝ), IsCover W ∧
    (∀ k, W k ⊆ T.U (r k)) ∧ (∀ k, W k ⊆ T'.U (s k)) ∧
    (∀ k, ContinuousOn (h k) (W k)) ∧ (∀ k x, x ∈ W k → h k x ≠ 0) ∧
    ∀ i j x, x ∈ W i → x ∈ W j →
      h i x * (T.g (r i) (r j) x).det = (T'.g (s i) (s j) x).det * h j x

theorem OBundle.w1_eq_iff (T : OBundle X n) (T' : OBundle X n') : T.w1 = T'.w1 ↔ DetIso T T'

theorem w1_eq_aClass_iff (T : OBundle (Refl m) n) :
    T.w1 = aClass m ↔ OBundle.DetIso T (axisFraming m).toOBundle
```

```lean
-- AxisBundle.lean
abbrev AxisTotal (m : ℕ) : Type := {e : Refl m × (Fin m → ℝ) // e.2 ∈ axis m e.1}

def axisProj (e : AxisTotal m) : Refl m := e.1.1

def axisTriv (i : Fin m) : Trivialization ℝ (axisProj : AxisTotal m → Refl m) where
  toFun e := (e.1.1, e.1.2 ⬝ᵥ sec i e.1.1)
  invFun p := open Classical in
    if h : p.1 ∈ chart i then ⟨(p.1, p.2 • sec i p.1), (axis m p.1).smul_mem _ (sec_mem_axis h)⟩
    else ⟨(p.1, 0), (axis m p.1).zero_mem⟩
  source := {e | axisProj e ∈ chart i}
  target := chart i ×ˢ univ
  map_source' e he := ⟨he, trivial⟩
  map_target' p hp := by
    rw [dite_eq_left hp.1]; exact hp.1
  left_inv' e he := by
    have he' : e.1.1 ∈ chart i := he
    rw [dite_eq_left he']
    exact Subtype.ext (Prod.ext rfl (eq_smul_sec he' e.2))
  right_inv' p hp := by
    rw [dite_eq_left hp.1]
    refine Prod.ext rfl ?_
    change (p.2 • sec i p.1) ⬝ᵥ sec i p.1 = p.2
    rw [smul_dotProduct, (sec_spec hp.1).1, smul_eq_mul, mul_one]
  open_source := ((isCover_chart m).isOpen i).preimage
    (continuous_fst.comp continuous_subtype_val)
  open_target := ((isCover_chart m).isOpen i).prod isOpen_univ
  continuousOn_toFun := by
    have h1 : Continuous fun e : AxisTotal m => e.1.1 := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous fun e : AxisTotal m => e.1.2 := continuous_snd.comp continuous_subtype_val
    have h3 : ContinuousOn (fun e : AxisTotal m => sec i e.1.1) {e | axisProj e ∈ chart i} :=
      (continuousOn_sec i).comp h1.continuousOn fun _ h => h
    refine h1.continuousOn.prodMk (continuousOn_finsetSum _ fun k _ => ?_)
    exact (continuousOn_pi.1 h2.continuousOn k).mul (continuousOn_pi.1 h3 k)
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.2 (IsInducing.subtypeVal.continuous_iff.2 ?_)
    have h3 : Continuous fun p : (chart i ×ˢ univ : Set (Refl m × ℝ)) => sec i p.1.1 :=
      (continuousOn_sec i).comp_continuous (continuous_fst.comp continuous_subtype_val)
        fun p => p.2.1
    refine ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).smul h3)).congr fun p => ?_
    simp only [Function.comp, Set.domRestrict_apply]
    rw [dite_eq_left p.2.1]
    rfl
  baseSet := chart i
  open_baseSet := (isCover_chart m).isOpen i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem axisTriv_transition {i j : Fin m} (e : AxisTotal m) (hi : axisProj e ∈ chart i)
    (hj : axisProj e ∈ chart j) :
    (axisTriv j e).2 = pm (pivot i j (axisProj e)) * (axisTriv i e).2

theorem isCoveringMap_ax : IsCoveringMap (ax : Sph m → Refl m)

abbrev PivotTotal (m : ℕ) : Type :=
  {e : Refl m × (Fin m → ℝ) // e.1.1 *ᵥ e.2 = -e.2 ∧ e.2 ⬝ᵥ e.2 = 1}

def pivotHomeo (m : ℕ) : PivotTotal m ≃ₜ Sph m where
  toFun e := Sph.mk e.1.2 e.2.2
  invFun x := ⟨(ax x, x.1.ofLp), mem_axis_iff.1 (by
    rw [ax, axis_mk]; exact Submodule.mem_span_singleton_self _), x.dot⟩
  left_inv e := by
    obtain ⟨⟨H, v⟩, h1, h2⟩ := e
    refine Subtype.ext (Prod.ext ?_ rfl)
    obtain ⟨u, hu, rfl⟩ := H.exists_mk
    have h3 : v ∈ axis m (Refl.mk u hu) := mem_axis_iff.2 h1
    rw [axis_mk hu, Submodule.mem_span_singleton] at h3
    obtain ⟨c, rfl⟩ := h3
    refine Subtype.ext (hou_smul (fun h => ?_) u)
    simp [h] at h2
  right_inv _ := rfl
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_ax.prodMk
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).subtype_mk _

theorem ax_pivotHomeo (e : PivotTotal m) : ax (pivotHomeo m e) = e.1.1
```

## The cautions after Lemma 6.1, and Remark 6.1

The two vectors `x ∓ ‖x‖e` of Householder QR are orthogonal and give different reflectors. `λ ⊕ λ` and the trivial bundle contain `λ`, and both have `w₁ = 0`. A fixed frame that is transported by the reflector has `w₁ = 0`.

```lean
-- Reflector.lean
theorem qr_vectors_orthogonal {x e : Fin m → ℝ} {α : ℝ} (he : e ⬝ᵥ e = 1) (hα : α ^ 2 = x ⬝ᵥ x) :
    (x - α • e) ⬝ᵥ (x + α • e) = 0

theorem qr_reflectors_ne {x e : Fin m → ℝ} {α : ℝ} (he : e ⬝ᵥ e = 1) (hα : α ^ 2 = x ⬝ᵥ x)
    (h1 : x - α • e ≠ 0) (h2 : x + α • e ≠ 0) : hou (x - α • e) ≠ hou (x + α • e)
```

```lean
-- Bundle.lean
def OBundle.double (T : OBundle X n) : OBundle X (n ⊕ n) where
  ι := T.ι
  U := T.U
  cover := T.cover
  g i j x := fromBlocks (T.g i j x) 0 0 (T.g i j x)
  cont i j := by
    have h := T.cont i j
    refine continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => ?_
    have he : ∀ a b, ContinuousOn (fun x => T.g i j x a b) (T.U i ∩ T.U j) := fun a b =>
      (continuousOn_pi.1 (continuousOn_pi.1 h a)) b
    rcases p with p | p <;> rcases q with q | q <;>
      first | exact he p q | exact continuousOn_const
  orth i j x hi hj := by
    have h := (mem_orthogonalGroup_iff n ℝ).1 (T.orth i j x hi hj)
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
    simp [h]
  mul i j l x hi hj hl := by
    rw [fromBlocks_multiply]; simp [T.mul i j l x hi hj hl]

theorem OBundle.w1_double (T : OBundle X n) : T.double.w1 = 0
```

```lean
-- AxisBundle.lean
theorem w1_eq_zero_of_frame (F : Framing E n) {Q : X → Matrix (Fin N) n ℝ} (hc : Continuous Q)
    (hQ : ∀ x, (Q x)ᵀ * Q x = 1) (hE : ∀ x, LinearMap.range (Q x).mulVecLin = E x) :
    F.w1 = 0

theorem w1_trivial (F : Framing (fun _ : Refl m => (⊤ : Submodule ℝ (Fin m → ℝ))) (Fin m)) :
    F.w1 = 0 ∧ ∀ H, axis m H ≤ ⊤

theorem w1_transported_frame {Q₀ : Matrix (Fin m) (Fin m) ℝ} (hQ : Q₀ᵀ * Q₀ = 1)
    (F : Framing (fun H : Refl m => LinearMap.range (H.1 * Q₀).mulVecLin) (Fin m)) : F.w1 = 0
```

## Proposition 7.1

Let `G ⊂ O(m)` act irreducibly on `ℝ^m`, for instance `G = O(m)`, or `G = F₄` on the trace-free part `𝒥°` of `H₃(𝕆)`, `m = 26`. If `S(·, y)` is a nonzero `G`-invariant quadratic form for every `y` and `Φ = S²`, then `Φ(u, y) = c(y) (u₁² + ⋯ + u_m²)²` with `c(y) > 0`, and the zero locus is `u = 0`. The link modulo the sign is `ℝP^{m-1}`.

```lean
-- Quartic.lean
def ActsIrreducibly (G : Subgroup (orthogonalGroup (Fin m) ℝ)) : Prop :=
  ∀ W : Submodule ℝ (Fin m → ℝ), (∀ g ∈ G, ∀ w ∈ W, g.1 *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤

theorem orthogonal_irreducible : ActsIrreducibly (⊤ : Subgroup (orthogonalGroup (Fin m) ℝ))

theorem quartic_normal_form {G : Subgroup (orthogonalGroup (Fin m) ℝ)} (hG : ActsIrreducibly G)
    {Y : Type*} (S : Y → QuadraticForm ℝ (Fin m → ℝ)) (h0 : ∀ y, S y ≠ 0)
    (hS : ∀ y, ∀ g ∈ G, ∀ u, S y (g.1 *ᵥ u) = S y u) :
    ∃ c : Y → ℝ, (∀ y, 0 < c y) ∧ (∀ y u, S y u ^ 2 = c y * (∑ i, u i ^ 2) ^ 2) ∧
      ∀ y u, S y u ^ 2 = 0 ↔ u = 0

theorem quartic_normal_form_orthogonal {Y : Type*} (S : Y → QuadraticForm ℝ (Fin m → ℝ))
    (h0 : ∀ y, S y ≠ 0) (hS : ∀ y, ∀ g ∈ orthogonalGroup (Fin m) ℝ, ∀ u, S y (g *ᵥ u) = S y u) :
    ∃ c : Y → ℝ, (∀ y, 0 < c y) ∧ (∀ y u, S y u ^ 2 = c y * (∑ i, u i ^ 2) ^ 2) ∧
      ∀ y u, S y u ^ 2 = 0 ↔ u = 0
```

```lean
-- Carrier.lean
theorem eq_zero_of_ip_idem {x : H3 .O} (h : ∀ p : H3 .O, IsPrimIdem p → ip p.1 x.1 = 0) :
    x = 0

theorem carrier_irreducible (W : Submodule ℝ (VJ .O))
    (hW : ∀ g : AutJ .O, ∀ w ∈ W, onV g w ∈ W) : W = ⊥ ∨ W = ⊤

theorem exists_coord :
    ∃ e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ), ∀ x y : VJ .O, ip x.1.1 y.1.1 = e x ⬝ᵥ e y

def carrierGroup (e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ)) : Subgroup (orthogonalGroup (Fin 26) ℝ) where
  carrier := {A | ∃ g : AutJ .O, ∀ x, A.1 *ᵥ e x = e (onV g x)}
  one_mem' := ⟨1, fun x => one_mulVec _⟩
  mul_mem' := by
    rintro A B ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g * h, fun x => ?_⟩
    change (A.1 * B.1) *ᵥ e x = _
    rw [← mulVec_mulVec, hh, hg]; rfl
  inv_mem' := by
    rintro A ⟨g, hg⟩
    refine ⟨g⁻¹, fun x => ?_⟩
    have h1 : x = onV g (onV g⁻¹ x) := Subtype.ext (AutJ.apply_inv g x.1).symm
    conv_lhs => rw [h1, ← hg]
    have h2 : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    rw [mulVec_mulVec, h2, one_mulVec]

theorem carrierGroup_irreducible {e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ)}
    (he : ∀ x y : VJ .O, ip x.1.1 y.1.1 = e x ⬝ᵥ e y) : ActsIrreducibly (carrierGroup e)

theorem quartic_normal_form_carrier {Y : Type*} (S : Y → QuadraticForm ℝ (VJ .O))
    (h0 : ∀ y, S y ≠ 0) (hS : ∀ y (g : AutJ .O) x, S y (onV g x) = S y x) :
    ∃ c : Y → ℝ, (∀ y, 0 < c y) ∧ (∀ y x, S y x ^ 2 = c y * ip x.1.1 x.1.1 ^ 2) ∧
      ∀ y x, S y x ^ 2 = 0 ↔ x = 0
```

```lean
-- ReflectorSpace.lean
theorem ax_eq_iff {x y : Sph m} : ax x = ax y ↔ y = x ∨ y = -x

theorem isQuotientMap_ax : IsQuotientMap (ax : Sph m → Refl m)
```

## The proof of Proposition 7.1, last part, and Remark 7.1

Every element of `H₃(𝕆)` is `F₄`-conjugate to a real diagonal matrix, and `F₄` contains the permutations of the diagonal. Every invariant polynomial of degree four on `𝒥°` is a multiple of `(tr x²)²`.

```lean
-- InvariantQuartic.lean
theorem exists_diagonal (x : H3 .O) : ∃ (g : AutJ .O) (d : Fin 3 → ℝ), g x = lO d 0

theorem exists_permute (σ : Equiv.Perm (Fin 3)) :
    ∃ g : AutJ .O, ∀ d : Fin 3 → ℝ, g (lO d 0) = lO (d ∘ σ) 0

lemma binary_quartic {f : ℝ → ℝ → ℝ} {c : Fin 5 → ℝ}
    (hf : ∀ a b, f a b = c 0 * a ^ 4 + c 1 * a ^ 3 * b + c 2 * a ^ 2 * b ^ 2 + c 3 * a * b ^ 3 +
      c 4 * b ^ 4)
    (h1 : ∀ a b, f b a = f a b) (h2 : ∀ a b, f a (-a - b) = f a b) (a b : ℝ) :
    f a b = c 0 * (a ^ 2 + a * b + b ^ 2) ^ 2

theorem invariant_quartic {e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ)} {P : MvPolynomial (Fin 26) ℝ}
    (hP : P.IsHomogeneous 4)
    (h : ∀ (g : AutJ .O) (x : VJ .O),
      MvPolynomial.eval (e (onV g x)) P = MvPolynomial.eval (e x) P) :
    ∃ c : ℝ, ∀ x : VJ .O, MvPolynomial.eval (e x) P = c * ip x.1.1 x.1.1 ^ 2
```

## Theorem 8.1(1), (2) and the clause `m = 2`

Let `m ≥ 3` and let `E = λ` be the tautological line bundle over `ℝP^{m-1}`. (1) `w₁(E) = a`, the generator of `H¹(ℝP^{m-1}; ℤ/2)`. (2) The obstruction is `[κ] = β(w₁(E)) = w₁(E)² = a² ≠ 0` in `H²(ℝP^{m-1}; ℤ/2)`. For `m = 2` the class is zero. In Lean the statements are proved on the space of reflectors in `Main.lean` and on `ℝP^{m-1}` in `ProjectiveSeam.lean`.

```lean
-- Sphere.lean
-- assumes [DiscreteTopology A]
theorem isCob1_sphere (hm : 3 ≤ m) {U : I → Set (Sph m)} (hU : IsCover U) {c : I → I → Sph m → A}
    (hc : IsCocycle1 U c) : IsCob1 U c
```

```lean
-- Obstruction.lean
theorem pivot_not_cob (hm : 2 ≤ m) (hU : IsCover U) (hr : ∀ i, U i ⊆ chart (r i)) :
    ¬ IsCob1 U fun i j => pivot (r i) (r j)

theorem pivot_no_lift (hm : 3 ≤ m) (hU : IsCover U) (hr : ∀ i, U i ⊆ chart (r i)) :
    ¬ ∃ c : I → I → Refl m → ZMod 4, IsCocycle1 U c ∧
      ∀ i j x, x ∈ U i → x ∈ U j → red (c i j x) = pivot (r i) (r j) x

theorem cupSq_pivot_not_cob (hm : 3 ≤ m) (hU : IsCover U) (hr : ∀ i, U i ⊆ chart (r i)) :
    ¬ IsCob2 U (cupSq fun i j => pivot (r i) (r j))

theorem cocycle_refl (hm : 2 ≤ m) (hU : IsCover U) {c : I → I → Refl m → ZMod 2}
    (hc : IsCocycle1 U c) :
    IsCob1 U c ∨ IsCob1 (fun p : I × Fin m => U p.1 ∩ chart p.2)
      fun p q x => c p.1 q.1 x - pivot p.2 q.2 x
```

```lean
-- Main.lean
theorem aClass_ne_zero (hm : 2 ≤ m) : aClass m ≠ 0

theorem eq_zero_or_eq_aClass (hm : 2 ≤ m) (x : H1 (Refl m) (ZMod 2)) : x = 0 ∨ x = aClass m

theorem sq_aClass_ne_zero (hm : 3 ≤ m) : (aClass m).sq ≠ 0

theorem sq_aClass_ne_zero_iff : (aClass m).sq ≠ 0 ↔ 3 ≤ m

theorem seam (hm : 3 ≤ m) (F : Framing (axis m) Unit) (ζ : EdgeLift F.toOBundle) :
    F.w1 = aClass m ∧ ζ.kappaClass = F.w1.bock ∧ ζ.kappaClass = F.w1.sq ∧
      ζ.kappaClass = (aClass m).sq ∧ ζ.kappaClass ≠ 0

theorem seam_two (F : Framing (axis 2) Unit) (ζ : EdgeLift F.toOBundle) : ζ.kappaClass = 0
```

```lean
-- ProjectiveSeam.lean
def taut (m : ℕ) (p : RP m) : Submodule ℝ (Fin m → ℝ) := p.submodule

lemma taut_eq : taut m = fun p => axis m (qHomeo m p)

def aRP (m : ℕ) : H1 (RP m) (ZMod 2) := H1.map (qHomeo m : C(RP m, Refl m)) (aClass m)

def tautFraming (m : ℕ) : Framing (taut m) Unit :=
  taut_eq ▸ (axisFraming m).map (qHomeo m : C(RP m, Refl m))

theorem w1_taut (F : Framing (taut m) Unit) : F.w1 = aRP m

theorem aRP_ne_zero (hm : 2 ≤ m) : aRP m ≠ 0

theorem eq_zero_or_eq_aRP (hm : 2 ≤ m) (x : H1 (RP m) (ZMod 2)) : x = 0 ∨ x = aRP m

theorem sq_aRP_ne_zero_iff : (aRP m).sq ≠ 0 ↔ 3 ≤ m

theorem seam_projective (hm : 3 ≤ m) (F : Framing (taut m) Unit) (ζ : EdgeLift F.toOBundle)
    (M : MpCochain F.toOBundle) :
    F.w1 = aRP m ∧ ζ.kappaClass = F.w1.bock ∧ ζ.kappaClass = F.w1.sq ∧
      ζ.kappaClass = M.defectClass ∧ ζ.kappaClass = (aRP m).sq ∧ ζ.kappaClass ≠ 0
```

## Theorem 8.1(1), (2) with the names `Sq¹`, `w₂` and `𝔪`

For `m ≥ 3` and the tautological line bundle `λ` over `ℝP^{m-1}`, `[κ] = β(a) = Sq¹(a) = w₂(λ ⊕ λ) = 𝔪(ρ(λ)) = a² ≠ 0`. For `m = 2` all these classes are zero.

```lean
-- ClassChain.lean
theorem seam_chain {m : ℕ} (hm : 3 ≤ m) (F : Framing (axis m) Unit)
    (ζ : EdgeLift F.toOBundle) :
    F.w1 = aClass m ∧ ζ.kappaClass = (aClass m).cup (aClass m) ∧
      (aClass m).bock = (aClass m).cup (aClass m) ∧
      H1.Sq1 (aClass m) = (aClass m).cup (aClass m) ∧
      F.toOBundle.double.w2 = (aClass m).cup (aClass m) ∧
      mClass F.toOBundle.rho = (aClass m).cup (aClass m) ∧ (aClass m).cup (aClass m) ≠ 0

theorem seam_chain_projective {m : ℕ} (hm : 3 ≤ m) (F : Framing (taut m) Unit)
    (ζ : EdgeLift F.toOBundle) :
    F.w1 = aRP m ∧ ζ.kappaClass = (aRP m).cup (aRP m) ∧ (aRP m).bock = (aRP m).cup (aRP m) ∧
      H1.Sq1 (aRP m) = (aRP m).cup (aRP m) ∧
      F.toOBundle.double.w2 = (aRP m).cup (aRP m) ∧
      mClass F.toOBundle.rho = (aRP m).cup (aRP m) ∧ (aRP m).cup (aRP m) ≠ 0

theorem classes_ne_zero_iff {m : ℕ} (F : Framing (taut m) Unit) :
    (F.toOBundle.double.w2 ≠ 0 ↔ 3 ≤ m) ∧ (mClass F.toOBundle.rho ≠ 0 ↔ 3 ≤ m)
```

```lean
-- StiefelWhitney.lean
theorem w2_double_axis {m : ℕ} (F : Framing (axis m) Unit) :
    F.toOBundle.double.w2 = (aClass m).sq ∧ (F.toOBundle.double.w2 ≠ 0 ↔ 3 ≤ m)
```

```lean
-- SymplecticClass.lean
theorem mClass_axis {m : ℕ} (F : Framing (axis m) Unit) :
    mClass F.toOBundle.rho = (aClass m).sq ∧ (mClass F.toOBundle.rho ≠ 0 ↔ 3 ≤ m)
```

## Theorem 8.1(3)

On the model `Y × (0, ε) × ℝP^{m-1}` of Lemma 4.1, the class is detected on every projective link of the seam `Y` and vanishes on the sphere link `S^{m-1}`.

```lean
-- Main.lean
def link {Y : Type} [TopologicalSpace Y] {ε : ℝ} (y : Y) (t : Ioo 0 ε) :
    C(Refl m, Y × Ioo 0 ε × Refl m) := ⟨fun H => (y, t, H), by fun_prop⟩

def toRefl (Y : Type) [TopologicalSpace Y] (ε : ℝ) : C(Y × Ioo 0 ε × Refl m, Refl m) :=
  ⟨fun p => p.2.2, by fun_prop⟩

theorem link_sq_ne_zero (hm : 3 ≤ m) {Y : Type} [TopologicalSpace Y] {ε : ℝ} (y : Y)
    (t : Ioo 0 ε) : H1.map (link y t) (H1.map (toRefl Y ε) (aClass m)) = aClass m ∧
      H2.map (link y t) (H1.map (toRefl Y ε) (aClass m)).sq = (aClass m).sq ∧
      (H1.map (toRefl Y ε) (aClass m)).sq ≠ 0

noncomputable def axC (m : ℕ) : C(Sph m, Refl m) := ⟨ax, continuous_ax⟩

theorem sphere_link : H1.map (axC m) (aClass m) = 0 ∧ H2.map (axC m) (aClass m).sq = 0
```

```lean
-- ProjectiveSeam.lean
theorem link_projective (hm : 3 ≤ m) {Y : Type} [TopologicalSpace Y] {ε : ℝ} (y : Y)
    (t : Ioo 0 ε) :
    H2.map (⟨fun p => (y, t, p), by fun_prop⟩ : C(RP m, Y × Ioo 0 ε × RP m))
      (H1.map (⟨fun p => p.2.2, by fun_prop⟩ : C(Y × Ioo 0 ε × RP m, RP m)) (aRP m)).sq =
        (aRP m).sq ∧ (aRP m).sq ≠ 0

def lineC (m : ℕ) : C(Sph m, RP m) :=
  ⟨fun x => Projectivization.mk' ℝ ⟨x.1.ofLp, x.ne_zero⟩, isQuotientMap_mk.continuous.comp
    (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _)⟩

theorem sphere_link_projective :
    H1.map (lineC m) (aRP m) = 0 ∧ H2.map (lineC m) (aRP m).sq = 0
```

## Theorem 8.1(4)

With the quartic normal form `Φ = c‖u‖⁴` as analytic support, `κ` is a transport realization (E) of the Scalar Residue Completion theorem at each point `x` of `ℝP^{m-1}`. The index set consists of the sets of the cover that contain `x` (`OBundle.At`), the space at each index is `ℂ`, and the maps are the multiplications by the square roots `ζ_{ij}(x) ∈ μ₄` of the transition signs (`EdgeLift.mulMap`). The signs close (`OBundle.signMap_closes`), the square roots close up to `κ_{ijl}(x) = ±1` (`EdgeLift.projTransport`, `EdgeLift.kappaUnit_eq`), and `κ(x)` satisfies the cocycle identity and is determined by the maps (`EdgeLift.transport_residue`). For `m ≥ 3`, every cover and every choice of `ζ`, some `κ` is `-1`, and `[κ] = a² ≠ 0`: `seam_scalar_residue` is the statement on the space of reflectors, with Proposition 7.1 as its first part, and `seam_scalar_residue_projective` the statement on `ℝP^{m-1}`. At one point the scalars can be removed (`EdgeLift.transport_strict_at`), and for `m ≤ 2` everywhere (`axis_transport_closes`).

```lean
-- TransportResidue.lean
abbrev OBundle.At (T : OBundle X n) (x : X) : Type u := {i : T.ι // x ∈ T.U i}

noncomputable def OBundle.signMap (T : OBundle X n) (x : X) (i j : T.At x) : ℝ ≃ₗ[ℝ] ℝ :=
  LinearEquiv.smulOfNeZero ℝ ℝ (T.g i j x).det (T.det_ne_zero i.2 j.2)

noncomputable def EdgeLift.mulMap (x : X) (i j : T.At x) : ℂ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.smulOfNeZero ℂ ℂ (e.ζ i j x) (e.ζ_ne_zero i.2 j.2)

noncomputable def EdgeLift.kappaUnit (x : X) (i j l : T.At x) : ℂˣ :=
  Units.mk0 (e.kappa i j l x) (e.kappa_ne_zero i.2 j.2 l.2)

theorem OBundle.signMap_closes (T : OBundle X n) (x : X) :
    ProjTransport (T.signMap x) fun _ _ _ => 1

theorem signMap_axis {m : ℕ} {u : Fin m → ℝ} (hu : u ≠ 0)
    (i j : (axisFraming m).toOBundle.At (Refl.mk u hu)) (t : ℝ) :
    (axisFraming m).toOBundle.signMap (Refl.mk u hu) i j t = Real.sign (u i.1 * u j.1) * t

theorem EdgeLift.mulMap_mulMap (x : X) (i j : T.At x) (z : ℂ) :
    e.mulMap x i j (e.mulMap x i j z) = (T.signMap x i j 1 : ℝ) * z

theorem EdgeLift.projTransport (x : X) : ProjTransport (e.mulMap x) (e.kappaUnit x)

theorem EdgeLift.kappaUnit_eq (x : X) (i j l : T.At x) :
    e.kappaUnit x i j l = 1 ∨ e.kappaUnit x i j l = -1

theorem EdgeLift.transport_residue (x : X) :
    (∀ i j l p : T.At x, e.kappaUnit x i j l * e.kappaUnit x i l p =
      e.kappaUnit x j l p * e.kappaUnit x i j p) ∧
    ∀ ω : T.At x → T.At x → T.At x → ℂˣ, ProjTransport (e.mulMap x) ω → ω = e.kappaUnit x

theorem EdgeLift.transport_strict_at (x : X) (o : T.At x) :
    (∀ i j l, e.kappaUnit x i j l =
      e.kappaUnit x i j o * e.kappaUnit x j l o * (e.kappaUnit x i l o)⁻¹) ∧
    ∀ i j l, ∀ z : ℂ, (e.kappaUnit x i j o)⁻¹ • e.mulMap x i j
      ((e.kappaUnit x j l o)⁻¹ • e.mulMap x j l z) = (e.kappaUnit x i l o)⁻¹ • e.mulMap x i l z

theorem EdgeLift.toMpCochain_mul {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) :
    e.toMpCochain.m i j x * e.toMpCochain.m j l x =
        Mp.eps ^ (e.kbit i j l x).val * e.toMpCochain.m i l x ∧
      e.kappa i j l x = (pm (e.kbit i j l x) : ℂ)

theorem EdgeLift.kappaClass_eq_zero (h : ∀ x i j l, e.kappaUnit x i j l = 1) :
    e.kappaClass = 0

theorem EdgeLift.exists_kappaUnit_eq_neg_one (h : e.kappaClass ≠ 0) :
    ∃ x i j l, e.kappaUnit x i j l = -1

theorem seam_scalar_residue (hm : 3 ≤ m) {G : Subgroup (orthogonalGroup (Fin m) ℝ)}
    (hG : ActsIrreducibly G) {Y : Type*} (S : Y → QuadraticForm ℝ (Fin m → ℝ))
    (h0 : ∀ y, S y ≠ 0) (hS : ∀ y, ∀ g ∈ G, ∀ u, S y (g.1 *ᵥ u) = S y u)
    (F : Framing (axis m) Unit) (ζ : EdgeLift F.toOBundle) :
    (∃ c : Y → ℝ, (∀ y, 0 < c y) ∧ (∀ y u, S y u ^ 2 = c y * (∑ i, u i ^ 2) ^ 2) ∧
      ∀ y u, S y u ^ 2 = 0 ↔ u = 0) ∧
    (∀ H, ProjTransport (F.toOBundle.signMap H) fun _ _ _ => 1) ∧
    (∀ i j H, H ∈ F.toOBundle.U i → H ∈ F.toOBundle.U j → ζ.ζ i j H ^ 4 = 1) ∧
    (∀ H i j z, ζ.mulMap H i j (ζ.mulMap H i j z) = (F.toOBundle.signMap H i j 1 : ℝ) * z) ∧
    (∀ H, ProjTransport (ζ.mulMap H) (ζ.kappaUnit H)) ∧
    (∀ H i j l, ζ.kappaUnit H i j l = 1 ∨ ζ.kappaUnit H i j l = -1) ∧
    (∀ H i j l p, ζ.kappaUnit H i j l * ζ.kappaUnit H i l p =
      ζ.kappaUnit H j l p * ζ.kappaUnit H i j p) ∧
    (∀ H, ∀ ω : F.toOBundle.At H → F.toOBundle.At H → F.toOBundle.At H → ℂˣ,
      ProjTransport (ζ.mulMap H) ω → ω = ζ.kappaUnit H) ∧
    (∃ H i j l, ζ.kappaUnit H i j l = -1) ∧
    (∀ i j l H, H ∈ F.toOBundle.U i → H ∈ F.toOBundle.U j → H ∈ F.toOBundle.U l →
      ζ.kappa i j l H = (pm (ζ.kbit i j l H) : ℂ)) ∧
    ζ.kappaClass = (aClass m).sq ∧ ζ.kappaClass ≠ 0

theorem seam_scalar_residue_projective (hm : 3 ≤ m) (F : Framing (taut m) Unit)
    (ζ : EdgeLift F.toOBundle) :
    (∀ p, ProjTransport (F.toOBundle.signMap p) fun _ _ _ => 1) ∧
    (∀ p i j z, ζ.mulMap p i j (ζ.mulMap p i j z) = (F.toOBundle.signMap p i j 1 : ℝ) * z) ∧
    (∀ p, ProjTransport (ζ.mulMap p) (ζ.kappaUnit p)) ∧
    (∀ p i j l, ζ.kappaUnit p i j l = 1 ∨ ζ.kappaUnit p i j l = -1) ∧
    (∀ p i j l q, ζ.kappaUnit p i j l * ζ.kappaUnit p i l q =
      ζ.kappaUnit p j l q * ζ.kappaUnit p i j q) ∧
    (∀ p, ∀ ω : F.toOBundle.At p → F.toOBundle.At p → F.toOBundle.At p → ℂˣ,
      ProjTransport (ζ.mulMap p) ω → ω = ζ.kappaUnit p) ∧
    (∃ p i j l, ζ.kappaUnit p i j l = -1) ∧
    ζ.kappaClass = (aRP m).sq ∧ ζ.kappaClass ≠ 0

theorem axis_transport_closes (hm : m ≤ 2) : ∃ ζ : EdgeLift (axisFraming m).toOBundle,
    ∀ H, ProjTransport (ζ.mulMap H) fun _ _ _ => 1
```

## Corollary 8.2 and FIG. 1

For `r = 1`, `Sp(2, ℝ) = SL₂(ℝ)`, and `[κ] = a²` is the obstruction to a lift of the signed-axis transport through `Mp₂(ℝ)`. The lift exists only for `m = 2` in the range `m ≥ 2`.

```lean
-- Metaplectic.lean
theorem mem_symplectic_unit_iff (M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) :
    M ∈ symplecticGroup Unit ℝ ↔ M.det = 1
```

```lean
-- MetaplecticLift.lean
theorem axis_mpLifts_iff {m : ℕ} (F : Framing (axis m) Unit) : MpLifts F.toOBundle ↔ m ≤ 2

theorem axis_defect_class {m : ℕ} (hm : 3 ≤ m) (F : Framing (axis m) Unit)
    (M : MpCochain F.toOBundle) :
    M.defectClass = (aClass m).sq ∧ M.defectClass ≠ 0
```

```lean
-- MetaplecticCover.lean
theorem axis_mpStructure_iff {m : ℕ} (F : Framing (axis m) Unit) :
    MpStructure F.toOBundle ↔ m ≤ 2
```

```lean
-- ProjectiveSeam.lean
theorem taut_mpStructure_iff (F : Framing (taut m) Unit) : MpStructure F.toOBundle ↔ m ≤ 2
```

## Corollary 8.2, third sentence, and Remark 3.1

The `μ₄` edge phase is the `√det` step of the tower `μ₈ → μ₄ → μ₂`, with `e^{iπ/4}` at the top. `weilIndex` is `e^{iπ/4}`, a primitive 8th root of unity with square `i` and fourth power `-1`. Squaring maps `μ₈` onto `μ₄` and `μ₄` onto `μ₂` (`weil_tower_squarings`). Every edge phase `ζ_{ij}(x)` lies in `μ₄`, its square is `det g_{ij}(x)`, and it is an even power of `e^{iπ/4}` (`EdgeLift.ζ_mem_tower`). In `Mp(2r, ℝ)` there is exactly one element over the quarter turn of the plane `(p_i, q_i)` with the value `e^{iπ/4}` at the base point (`Mp.quarter`). It has order 8, its fourth power is the central element, and for `r = 1` every lift `(ρ(g_{ij}), ζ_{ij})` is an even power of it. `e^{iπ/4}` is the Weil index: the Fourier transform of `e^{iπx²}` is `e^{iπ/4} e^{-iπt²}`, as a limit of the transforms of `e^{-π(ε - i)x²}` (`tendsto_fourier_weilIndex`). The name `k_P = 3/2` is not formalized.

```lean
-- WeilTower.lean
def weilIndex : ℂ := exp (π / 4 * I)

def coordRefl (i : n) : Matrix n n ℝ := diagonal (Function.update 1 i (-1))

def quarterTurn (i : n) : symplecticGroup n ℝ := rot i (-(π / 2))

def Mp.quarter (i : n) : Mp n := (Mp.existsUnique_quarter i).choose

def entry (Z : siegel Unit) : ℂ := Z.1 () ()

lemma isPrimitiveRoot_weilIndex : IsPrimitiveRoot weilIndex 8

lemma weilIndex_sq : weilIndex ^ 2 = I

lemma weilIndex_pow_four : weilIndex ^ 4 = -1

theorem pow_eight_eq_one_iff_weilIndex {z : ℂ} : z ^ 8 = 1 ↔ ∃ k < 8, z = weilIndex ^ k

theorem pow_four_eq_one_iff_weilIndex {z : ℂ} : z ^ 4 = 1 ↔ ∃ k < 4, z = weilIndex ^ (2 * k)

theorem weil_tower_squarings :
    (∀ z : ℂ, z ^ 8 = 1 → (z ^ 2) ^ 4 = 1) ∧
    (∀ y : ℂ, y ^ 4 = 1 → ∃ z : ℂ, z ^ 8 = 1 ∧ z ^ 2 = y) ∧
    (∀ z : ℂ, z ^ 4 = 1 → (z ^ 2) ^ 2 = 1) ∧
    (∀ y : ℂ, y ^ 2 = 1 → ∃ z : ℂ, z ^ 4 = 1 ∧ z ^ 2 = y) ∧
    ∀ z z' : ℂ, z ^ 2 = z' ^ 2 ↔ z = z' ∨ z = -z'

theorem EdgeLift.ζ_mem_tower {T : OBundle X n} (e : EdgeLift T) {i j : T.ι} {x : X}
    (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    e.ζ i j x ^ 4 = 1 ∧ e.ζ i j x ^ 2 = ((T.g i j x).det : ℂ) ∧
      ((T.g i j x).det : ℂ) ^ 2 = 1 ∧ (∃ k < 4, e.ζ i j x = weilIndex ^ (2 * k)) ∧
      ((T.g i j x).det = -1 → e.ζ i j x = weilIndex ^ 2 ∨ e.ζ i j x = weilIndex ^ 6)

theorem Mp.existsUnique_quarter (i : n) :
    ∃! w : Mp n, w.M = quarterTurn i ∧ w.val = weilIndex

theorem Mp.quarter_pow_two_mul (i : n) (k : ℕ) :
    Mp.quarter i ^ (2 * k) = Mp.hat (coordRefl i ^ k) (I ^ k)

theorem Mp.quarter_pow_four (i : n) : Mp.quarter i ^ 4 = Mp.eps

theorem Mp.quarter_pow_eight (i : n) : Mp.quarter i ^ 8 = 1

theorem Mp.orderOf_quarter (i : n) : orderOf (Mp.quarter i) = 8

theorem EdgeLift.toMpCochain_eq_quarter_pow {T : OBundle X Unit} (e : EdgeLift T) {i j : T.ι}
    {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    e.toMpCochain.m i j x = Mp.quarter () ^ (2 * (e.expo i j x).val)

theorem Mp.quarter_φ (Z : siegel Unit) :
    (Mp.quarter ()).φ Z = weilIndex * (-I * entry Z) ^ (1 / 2 : ℂ)

theorem fourier_gaussian_quarter (Z : siegel Unit) (t : ℝ) :
    𝓕 (fun x : ℝ => cexp (π * I * entry Z * x ^ 2)) t =
      weilIndex * ((Mp.quarter ()).φ Z)⁻¹ *
        cexp (π * I * entry (act (quarterTurn ()) Z) * t ^ 2)

theorem tendsto_fourier_weilIndex (t : ℝ) :
    Tendsto (fun ε : ℝ => 𝓕 (fun x : ℝ => cexp (-π * (ε - I) * x ^ 2)) t) (𝓝[>] 0)
      (𝓝 (weilIndex * cexp (-π * I * t ^ 2)))

theorem tendsto_fresnel {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, cexp (-(ε - 2 * π * a * I) * x ^ 2)) (𝓝[>] 0)
      (𝓝 (weilIndex / √(2 * a)))

theorem edge_phase_weil_tower {T : OBundle X Unit} (e : EdgeLift T) {i j : T.ι} {x : X}
    (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    IsPrimitiveRoot weilIndex 8 ∧ weilIndex ^ 2 = I ∧ weilIndex ^ 4 = -1 ∧
    e.ζ i j x ^ 4 = 1 ∧ e.ζ i j x ^ 2 = ((T.g i j x).det : ℂ) ∧
    ((T.g i j x).det : ℂ) ^ 2 = 1 ∧ (∃ k < 4, e.ζ i j x = weilIndex ^ (2 * k)) ∧
    (Mp.quarter ()).M = quarterTurn () ∧ (Mp.quarter ()).val = weilIndex ∧
    orderOf (Mp.quarter ()) = 8 ∧ Mp.quarter () ^ 4 = Mp.eps ∧
    e.toMpCochain.m i j x = Mp.quarter () ^ (2 * (e.expo i j x).val) ∧
    (e.toMpCochain.m i j x).val = e.ζ i j x
```

## Theorem 9.1, the cocycle θ

`θ(x, y) = (-1)^{xy}` is a 2-cocycle on `ℤ/2`, and its class is the generator of `H²(ℤ/2; ℤ/2) = ℤ/2`. It is the defect of the lift `x ↦ i^x`.

```lean
-- BottCarry.lean
def IsGCocycle (k : G → G → M) : Prop :=
  ∀ x y z, k x y * k (x + y) z = k y z * k x (y + z)

def IsGCob (k : G → G → M) : Prop := ∃ b : G → M, ∀ x y, k x y = b x * b y / b (x + y)

def theta (x y : ZMod 2) : ℤˣ := (-1) ^ (x * y).val

theorem theta_defect (x y : ZMod 2) :
    (Complex.I ^ x.val * Complex.I ^ y.val / Complex.I ^ (x + y).val : ℂ) = pm (x * y)

theorem theta_cocycle : IsGCocycle theta

theorem theta_not_cob : ¬ IsGCob theta

theorem cocycle_z2 (k : ZMod 2 → ZMod 2 → ℤˣ) (hk : IsGCocycle k) :
    IsGCob k ∨ IsGCob fun x y => k x y / theta x y

abbrev trivZ2 : Rep (ZMod 2) (Multiplicative (ZMod 2)) := Rep.trivial _ _ (ZMod 2)

noncomputable def thetaClass : groupCohomology.H2 trivZ2 := H2π trivZ2 ⟨_, mem_cocycles_theta⟩

theorem thetaClass_ne_zero : thetaClass ≠ 0

theorem eq_zero_or_eq_thetaClass (x : groupCohomology.H2 trivZ2) : x = 0 ∨ x = thetaClass
```

## Theorem 9.1(1)

`κ_{αβγ} = θ(a_{αβ}, a_{βγ})` for the choice `ζ = i^{a}` on ordered pairs, and `β(Δ₁, Δ₂) = ω(Δ₁)ω(Δ₂)/ω(Δ₁ + Δ₂) = θ(q₁ mod 2, q₂ mod 2)`, where `ω(Δ) = (-1)^{⌊Δ/4⌋}` and `q_j = Δ_j/2`.

```lean
-- EdgeLift.lean
theorem EdgeLift.kappa_ordered {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) (h1 : e.ζ i j x = I ^ (T.bit i j x).val)
    (h2 : e.ζ j l x = I ^ (T.bit j l x).val)
    (h3 : e.ζ i l x = I ^ (T.bit i l x).val) :
    e.kappa i j l x = (pm (T.bit i j x * T.bit j l x) : ℂ)
```

```lean
-- BottCarry.lean
lemma theta_coe (x y : ZMod 2) : (((theta x y : ℤˣ) : ℤ) : ℝ) = pm (x * y)

def omega (Δ : ℤ) : ℤˣ := (-1) ^ (Δ / 4)

def beta (Δ₁ Δ₂ : ℤ) : ℤˣ := omega Δ₁ * omega Δ₂ / omega (Δ₁ + Δ₂)

theorem omega_two_mul (q : ℤ) : omega (2 * q) = (-1) ^ (q / 2)

theorem beta_eq_theta (q₁ q₂ : ℤ) : beta (2 * q₁) (2 * q₂) = theta q₁ q₂
```

## Theorem 9.1(2)

For a space or a group with a grading `χ ∈ H¹(·; ℤ/2)` the class of the pull-back is `χ ⌣ χ`, the image of `χ` under the connecting map, and it is zero iff `χ` lifts to `H¹(·; ℤ/4)`.

```lean
-- Cech.lean
theorem cupSq_cob_iff {a : I → I → X → ZMod 2} (ha : IsCocycle1 U a) :
    IsCob2 U (cupSq a) ↔ ∃ c : I → I → X → ZMod 4, IsCocycle1 U c ∧
      ∀ i j x, x ∈ U i → x ∈ U j → red (c i j x) = a i j x
```

```lean
-- CechGroups.lean
theorem H1.sq_eq_zero_iff (x : H1 X (ZMod 2)) : x.sq = 0 ↔ ∃ y : H1 X (ZMod 4), y.red = x
```

```lean
-- BottCarry.lean
theorem theta_cob_iff {G : Type*} [AddGroup G] (χ : G →+ ZMod 2) :
    IsGCob (fun x y => theta (χ x) (χ y)) ↔ ∃ c : G →+ ZMod 4, ∀ x, red (c x) = χ x

theorem theta_bockstein {G : Type*} [AddGroup G] (χ : G →+ ZMod 2) {s : G → ZMod 4}
    (hs : ∀ x, red (s x) = χ x) {k : G → G → ZMod 2}
    (hk : ∀ x y, dbl (k x y) = s x + s y - s (x + y)) :
    IsGCob fun x y => sg (k x y) / theta (χ x) (χ y)
```

## Theorem 9.1(3)

On `ℝP^{m-1}` with `m ≥ 3`, `χ = a` has no lift, and the class is `a² ≠ 0`.

```lean
-- Main.lean
theorem aClass_no_lift (hm : 3 ≤ m) : ¬ ∃ y : H1 (Refl m) (ZMod 4), y.red = aClass m
```

```lean
-- BottCarry.lean
theorem id_no_lift : ¬ ∃ c : ZMod 2 →+ ZMod 4, ∀ x, red (c x) = x
```

```lean
-- ProjectiveSeam.lean
theorem aRP_no_lift (hm : 3 ≤ m) : ¬ ∃ y : H1 (RP m) (ZMod 4), y.red = aRP m
```

## Theorem 9.1(4)

On `ℤ` the grading `q mod 2` lifts to `q mod 4`, and the class is zero. The lift gives `ω(Δ) = i^q / i^{(q mod 2)} = (-1)^{⌊q/2⌋}`, and `β` is its coboundary. On `ℤ/N`, `N` even, the pull-back is trivial iff `4 ∣ N`; the period four of `ω` is the smallest possible.

```lean
-- BottCarry.lean
theorem omega_eq (q : ℤ) : (((omega (2 * q) : ℤˣ) : ℤ) : ℂ) =
    Complex.I ^ q / Complex.I ^ (q : ZMod 2).val

theorem floor_cob : (∀ q : ℤ, red (q : ZMod 4) = (q : ZMod 2)) ∧
    ∀ q₁ q₂ : ℤ, theta q₁ q₂ = omega (2 * q₁) * omega (2 * q₂) / omega (2 * (q₁ + q₂))

theorem floor_isGCob : IsGCob fun q₁ q₂ : ℤ => theta q₁ q₂

theorem theta_zmod_cob_iff {N : ℕ} (hN : 2 ∣ N) :
    IsGCob (fun x y : ZMod N => theta (ZMod.castHom hN (ZMod 2) x) (ZMod.castHom hN (ZMod 2) y)) ↔
      4 ∣ N

theorem four_dvd_period {b : ℤ → ℤˣ} (hb : ∀ x y : ℤ, theta x y = b x * b y / b (x + y)) {N : ℤ}
    (hN : ∀ q, b (q + N) = b q) : 4 ∣ N

theorem omega_period (N : ℤ) : (∀ q, omega (2 * (q + N)) = omega (2 * q)) ↔ 4 ∣ N
```

## Theorem 9.1, the closing paragraph

The value `-1` on the cycle `26 → 14 → 8 → 2 → 26` is `ω(12) ω(6) ω(6) / ω(24)`; `β(6, 6) = -1` and `β(12, 12) = 1`. So `ω` is not a homomorphism.

```lean
-- BottCarry.lean
theorem omega_raw : omega (26 - 14) * omega (14 - 8) * omega (8 - 2) / omega (26 - 2) = -1 ∧
    omega 12 = -1 ∧ omega 6 = -1 ∧ omega 24 = 1 ∧ beta 6 6 = -1 ∧ beta 12 12 = 1

theorem omega_not_hom : ¬ ∀ q₁ q₂ : ℤ,
    omega (2 * (q₁ + q₂)) = omega (2 * q₁) * omega (2 * q₂)
```

## Scope note 9.1

If `u : X → ℝ^m ∖ 0` is continuous, then `a` and `a²` pull back to zero along `x ↦ H(u(x))`.

```lean
-- Main.lean
theorem pullback_vector_cob {X : Type*} [TopologicalSpace X] {u : X → Fin m → ℝ}
    (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    IsCob1 (fun i => (fun x => Refl.mk (u x) (h0 x)) ⁻¹' chart i)
      fun i j x => pivot i j (Refl.mk (u x) (h0 x))

noncomputable def reflFamily (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) : C(X, Refl m) :=
  ⟨fun x => Refl.mk (u x) (h0 x), Refl.continuous_mk hu h0⟩

theorem map_vector (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    H1.map (reflFamily hu h0) (aClass m) = 0

theorem map_vector_sq (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    H2.map (reflFamily hu h0) (aClass m).sq = 0
```

## Non-example 10.1

For `m = 2`, `Refl_2 ≅ ℝP¹ ≅ S¹` has `w₁ = a ≠ 0` and `a² = 0`. The smallest `m` with `a² ≠ 0` is three.

```lean
-- Obstruction.lean
theorem pivot_lift (hm : m ≤ 2) : ∃ c : Fin m → Fin m → Refl m → ZMod 4,
    IsCocycle1 chart c ∧ ∀ i j x, x ∈ chart i → x ∈ chart j → red (c i j x) = pivot i j x

theorem cupSq_pivot_cob (hm : m ≤ 2) :
    IsCob2 (chart : Fin m → Set (Refl m)) (cupSq pivot)
```

```lean
-- Main.lean
theorem aClass_ne_zero (hm : 2 ≤ m) : aClass m ≠ 0

theorem sq_aClass_eq_zero (hm : m ≤ 2) : (aClass m).sq = 0

theorem sq_aClass_ne_zero_iff : (aClass m).sq ≠ 0 ↔ 3 ≤ m
```

```lean
-- ProjectiveSeam.lean
def circleHomeo : Refl 2 ≃ₜ Sph 2 := by
  let f : Refl 2 → Sph 2 := fun H => Sph.mk ![H.1 0 0, H.1 0 1] (row_unit H)
  have hf : Continuous f := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_reflVal.matrix_elem 0 0
    · exact continuous_reflVal.matrix_elem 0 1
  have hinj : Function.Injective f := fun H K h => by
    have h0 : H.1 0 0 = K.1 0 0 := congrArg (fun x : Sph 2 => x.1 0) h
    have h1 : H.1 0 1 = K.1 0 1 := congrArg (fun x : Sph 2 => x.1 1) h
    have hs : ∀ H : Refl 2, H.1 1 0 = H.1 0 1 ∧ H.1 1 1 = -H.1 0 0 := fun H => by
      obtain ⟨u, hu, rfl⟩ := H.exists_mk
      refine ⟨congrFun (congrFun (hou_transpose u) 0) 1, ?_⟩
      have h := (dot_self_pos hu).ne'
      change hou u 1 1 = -hou u 0 0
      simp only [hou, Matrix.sub_apply, one_apply_eq, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul]
      rw [dotProduct, Fin.sum_univ_two] at h ⊢
      linear_combination -2 * mul_inv_cancel₀ h
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h1
    · exact (hs H).1.trans (h1.trans (hs K).1.symm)
    · exact (hs H).2.trans ((congrArg Neg.neg h0).trans (hs K).2.symm)
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨θ, -, rfl⟩ := exists_ang x
    let u : Fin 2 → ℝ := ![Real.sin (θ / 2), -Real.cos (θ / 2)]
    have hu : u ⬝ᵥ u = 1 := by simp [u, ← sq]
    have hu0 : u ≠ 0 := fun h => by rw [h, zero_dotProduct] at hu; exact zero_ne_one hu
    have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      rw [← Real.cos_sq_add_sin_sq (θ / 2), show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
      ring_nf
      rw [Real.sin_sq]; ring
    have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    refine ⟨Refl.mk u hu0, Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
    change ![hou u 0 0, hou u 0 1] = ![Real.cos θ, Real.sin θ]
    rw [hou_unit hu, hc, hs]
    funext i
    fin_cases i <;> simp [u] <;> ring
  exact hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)
```

## Non-example 10.2

`H¹(S^{m-1}; ℤ/2) = 0` for `m ≥ 3`, and `a` and `a²` pull back to zero on the sphere of vectors.

```lean
-- Main.lean
theorem H1_sphere (hm : 3 ≤ m) {A : Type v} [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [IsTopologicalAddGroup A] (x : H1 (Sph m) A) : x = 0

theorem sphere_link : H1.map (axC m) (aClass m) = 0 ∧ H2.map (axC m) (aClass m).sq = 0
```

## Corollary 10.1 (Orientable surfaces)

Let `Σ` be a closed orientable surface and `f : Σ → ℝP^{m-1}` a continuous map. Then `f^*(a²) = 0`. So a closed surface of reflectors on which the class is not zero is nonorientable. The linear projective planes in `ℝP^{m-1}`, `m ≥ 3`, are examples; such a plane consists of the lines in a subspace of dimension three. In Lean a closed surface is a space that is homeomorphic to the realization of a finite triangulated surface: every edge lies in exactly two triangles, and the links of the vertices are connected. It is orientable if it has such a triangulation with coherent cyclic orders of the triangles. That the realization of such a triangulation is a surface, that every closed surface has a triangulation (Radó), and that this notion of orientability is the one in terms of charts, are classical facts that are not proved. The surface need not be connected. The step "`H²(Σ; ℤ)` has no torsion" is proved, for the Čech groups. A linear projective plane is the set `linesIn W` of the lines in a subspace `W ⊂ ℝ^m` with `dim W = 3`. It is a closed surface, the class is not zero on it, and no triangulation of it has an orientation.

```lean
-- TriangulatedSurface.lean
structure TriSurface (V : Type u) [DecidableEq V] where
  /-- the triangles -/
  tri : Finset (Finset V)
  card_eq : ∀ t ∈ tri, #t = 3
  edge : ∀ t ∈ tri, ∀ e ∈ t.powersetCard 2, #{t' ∈ tri | e ⊆ t'} = 2
  link : ∀ v a b, (∃ c, {v, a, c} ∈ tri) → (∃ c, {v, b, c} ∈ tri) →
    Relation.ReflTransGen (fun a b => {v, a, b} ∈ tri) a b

structure TriSurface.Orientation (K : TriSurface V) where
  /-- the positive orders -/
  pos : V → V → V → Prop
  mem : ∀ u v w, pos u v w → {u, v, w} ∈ K.tri
  rot : ∀ u v w, pos u v w → pos v w u
  swap : ∀ u v w, {u, v, w} ∈ K.tri → (pos v u w ↔ ¬ pos u v w)
  opposite : ∀ u v w z, {u, v, w} ∈ K.tri → {u, v, z} ∈ K.tri → w ≠ z → pos u v w → pos v u z

def TriSurface.Orientable (K : TriSurface V) : Prop := Nonempty K.Orientation

def TriSurface.space (K : TriSurface V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ t ∈ K.tri, ∀ v, x v ≠ 0 → v ∈ t}

def IsClosedSurface (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (V : Type u) (_ : DecidableEq V) (_ : Fintype V) (K : TriSurface V), Nonempty (X ≃ₜ K.space)

def IsClosedOrientableSurface (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (V : Type u) (_ : DecidableEq V) (_ : Fintype V) (K : TriSurface V),
    K.Orientable ∧ Nonempty (X ≃ₜ K.space)

lemma TriSurface.exists_other {u v w : V} (h : {u, v, w} ∈ K.tri) :
    ∃ z, z ≠ w ∧ ∀ y, {u, v, y} ∈ K.tri ↔ y = w ∨ y = z
```

```lean
-- TorsionLift.lean
-- assumes [DiscreteTopology A]; [IsTopologicalAddGroup A]; [IsTopologicalAddGroup B]
def H1.coeff (φ : A →+ B) : H1 X A →+ H1 X B where
  toFun := Quotient.map (Cocycle1.coeff φ) fun a b h => by
    obtain ⟨κ, W, r, s, hW, hr, hs, b, hb, h⟩ := h
    refine ⟨κ, W, r, s, hW, hr, hs, fun i x => φ (b i x), fun i => cont1 _ (hb i),
      fun i j x hi hj => ?_⟩
    have e := congrArg φ (h i j x hi hj)
    rw [map_sub, map_sub] at e
    exact e
  map_zero' := Quotient.sound (Cocycle1.Rel.of_eq id id
    (Cocycle1.zero X A).cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun _ _ _ _ _ => map_zero _)
  map_add' x y := by
    induction x using H1.ind with | _ a; induction y using H1.ind with | _ b
    exact Quotient.sound (Cocycle1.Rel.of_eq id id (a.add b).cover (fun _ => subset_rfl)
      (fun _ => subset_rfl) fun _ _ _ _ _ => map_add _ _ _)

def H1.mod (n : ℕ) : H1 X ℤ →+ H1 X (ZMod n) := H1.coeff (Int.castAddHom (ZMod n))

theorem H1.sq_mod_two (y : H1 X ℤ) : (H1.mod 2 y).sq = 0

-- assumes [NeZero n]
theorem H1.mod_surjective_iff : Function.Surjective (H1.mod n : H1 X ℤ → H1 X (ZMod n)) ↔
    ∀ z : H2 X ℤ, n • z = 0 → z = 0

theorem H2.isAddTorsionFree_iff : IsAddTorsionFree (H2 X ℤ) ↔
    ∀ n : ℕ, n ≠ 0 → Function.Surjective (H1.mod n : H1 X ℤ → H1 X (ZMod n))

theorem map_sq_aRP_of_torsionFree {X : Type} [TopologicalSpace X] [IsAddTorsionFree (H2 X ℤ)]
    {m : ℕ} (f : C(X, RP m)) : H2.map f (aRP m).sq = 0
```

```lean
-- StarCover.lean
-- assumes [DiscreteTopology A]; [IsTopologicalAddGroup A]
theorem H1.exists_cocycle_on [LocallyPathConnectedSpace X] {J : Type u} {S : J → Set X}
    (hS : IsCover S) (h : ∀ j, (S j).Nonempty → SimplyConnectedSpace (S j)) (x : H1 X A) :
    ∃ (c : J → J → X → A) (hc : IsCocycle1 S c), H1.mk ⟨J, S, hS, c, hc⟩ = x
```

```lean
-- SurfaceCocycles.lean
theorem exists_flow {D : Type*} [Finite D] (ρ τ : D ≃ D) (hρ : ∀ d, ρ (ρ (ρ d)) = d)
    (hτ : ∀ d, τ (τ d) = d) {n : ℤ} (hn : n ≠ 0) {b f : D → ℤ} (hb : ∀ d, b (τ d) = -b d)
    (h : ∀ d, b d + b (ρ d) + b (ρ (ρ d)) = n * (f d + f (ρ d) + f (ρ (ρ d)))) :
    ∃ g : D → ℤ, (∀ d, g (τ d) = -g d) ∧
      ∀ d, g d + g (ρ d) + g (ρ (ρ d)) = f d + f (ρ d) + f (ρ (ρ d))

theorem TriSurface.exists_integral_lift [Finite V] (hK : K.Orientable) {n : ℕ} [NeZero n]
    {k : V → V → ZMod n}
    (hk : ∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, k u v + k v w = k u w) :
    ∃ l : V → V → ℤ,
      (∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, l u v + l v w = l u w) ∧
      ∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, (l u v : ZMod n) = k u v
```

```lean
-- OrientableSurface.lean
theorem TriSurface.exists_edge_cocycle {A : Type v} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [IsTopologicalAddGroup A] (x : H1 K.space A) :
    ∃ k : V → V → A, (∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, k u v + k v w = k u w) ∧
      ∃ hk : IsCocycle1 K.openStar fun u v _ => k u v,
        H1.mk ⟨V, K.openStar, K.isCover_openStar, _, hk⟩ = x

theorem TriSurface.mod_surjective (hK : K.Orientable) (n : ℕ) [NeZero n] :
    Function.Surjective (H1.mod n : H1 K.space ℤ → H1 K.space (ZMod n))

theorem TriSurface.isAddTorsionFree_H2 (hK : K.Orientable) : IsAddTorsionFree (H2 K.space ℤ)

theorem IsClosedOrientableSurface.isAddTorsionFree_H2 {X : Type u} [TopologicalSpace X]
    (hX : IsClosedOrientableSurface X) : IsAddTorsionFree (H2 X ℤ)

theorem map_sq_aRP_eq_zero (hX : IsClosedOrientableSurface X) (f : C(X, RP m)) :
    H2.map f (aRP m).sq = 0

theorem map_sq_aClass_eq_zero (hX : IsClosedOrientableSurface X) (f : C(X, Refl m)) :
    H2.map f (aClass m).sq = 0

theorem not_orientable_of_map_sq_ne_zero (f : C(X, RP m)) (h : H2.map f (aRP m).sq ≠ 0) :
    ¬ IsClosedOrientableSurface X

theorem not_orientable_of_map_sq_aClass_ne_zero (f : C(X, Refl m))
    (h : H2.map f (aClass m).sq ≠ 0) : ¬ IsClosedOrientableSurface X

theorem TriSurface.not_orientable_of_map_sq_ne_zero {V : Type} [DecidableEq V] [Fintype V]
    {K : TriSurface V} (f : C(K.space, Refl m)) (h : H2.map f (aClass m).sq ≠ 0) :
    ¬ K.Orientable
```

```lean
-- SurfaceExamples.lean
def tetrahedron : TriSurface (Fin 4) where
  tri := univ.powersetCard 3
  card_eq := by decide +kernel
  edge := by decide +kernel
  link v := TriSurface.link_of_cycle (n := 2) (fun i => v.succAbove i) (by revert v; decide +kernel)
    (by revert v; decide +kernel)

def torus7 : TriSurface (Fin 7) where
  tri := (univ.image fun i => {i, i + 1, i + 3}) ∪ univ.image fun i => {i, i + 2, i + 3}
  card_eq := by decide +kernel
  edge := by decide +kernel
  link v := TriSurface.link_of_cycle (n := 5) (fun i => v + ![1, 3, 2, 6, 4, 5] i)
    (by revert v; decide +kernel) (by revert v; decide +kernel)

def plane9 : TriSurface (Fin 3 × Option Bool) where
  tri := (univ.image fun p : Fin 3 × Bool × Bool =>
      {(p.1, none), (p.1 + 1, some p.2.1), (p.1 + 2, some p.2.2)}) ∪
    univ.image fun p : Bool × Bool => {(0, some p.1), (1, some p.2), (2, some (xor p.1 p.2))}
  card_eq := by decide +kernel
  edge := by decide +kernel
  link := by
    rintro ⟨k, _ | s⟩
    · exact TriSurface.link_of_cycle (n := 3) ![(k + 1, some false), (k + 2, some false),
        (k + 1, some true), (k + 2, some true)] (by revert k; decide +kernel)
        (by revert k; decide +kernel)
    · exact TriSurface.link_of_cycle (n := 5) ![(k + 1, none), (k + 2, some false),
        (k + 1, some s), (k + 2, none), (k + 1, some !s), (k + 2, some true)]
        (by revert k s; decide +kernel) (by revert k s; decide +kernel)

theorem tetrahedron_orientable : tetrahedron.Orientable

theorem torus7_orientable : torus7.Orientable

theorem tetrahedron_counts : Fintype.card (Fin 4) = 4 ∧ tetrahedron.edges = 6 ∧
    #tetrahedron.tri = 4

theorem torus7_counts : Fintype.card (Fin 7) = 7 ∧ torus7.edges = 21 ∧ #torus7.tri = 14

theorem plane9_counts : Fintype.card (Fin 3 × Option Bool) = 9 ∧ plane9.edges = 24 ∧
    #plane9.tri = 16
```

```lean
-- PlaneTriangulation.lean
def planeHomeo : RP 3 ≃ₜ plane9.space :=
  (isQuotientMap_mk.continuous_iff.2 Plane9.continuous_planePoint : Continuous Plane9.planeMap)
    |>.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ Plane9.planeMap_bijective)

theorem isClosedSurface_RP3 : IsClosedSurface (RP 3)
```

```lean
-- ProjectivePlanes.lean
def projMap (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hL : Function.Injective L) : C(RP n, RP m) where
  toFun := Projectivization.map L hL
  continuous_toFun := by
    have h : ∀ u : {u : Fin n → ℝ // u ≠ 0}, L u.1 ≠ 0 := fun u h =>
      u.2 (hL (h.trans (map_zero L).symm))
    exact isQuotientMap_mk.continuous_iff.2 (isQuotientMap_mk.continuous.comp
      ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk h))

def linesIn (W : Submodule ℝ (Fin m → ℝ)) : Set (RP m) := {p | p.submodule ≤ W}

def linesInC (W : Submodule ℝ (Fin m → ℝ)) : C(linesIn W, RP m) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem map_projMap_aRP (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hL : Function.Injective L) :
    H1.map (projMap L hL) (aRP m) = aRP n

theorem linesIn_homeo (W : Submodule ℝ (Fin m → ℝ)) (hW : finrank ℝ W = n) :
    ∃ e : RP n ≃ₜ linesIn W,
      H1.map (e : C(RP n, linesIn W)) (H1.map (linesInC W) (aRP m)) = aRP n

theorem exists_plane (hm : 3 ≤ m) : ∃ W : Submodule ℝ (Fin m → ℝ), finrank ℝ W = 3

theorem projective_plane (W : Submodule ℝ (Fin m → ℝ)) (hW : finrank ℝ W = 3) :
    IsClosedSurface (linesIn W) ∧ H2.map (linesInC W) (aRP m).sq ≠ 0 ∧
      ¬ IsClosedOrientableSurface (linesIn W)

theorem not_isClosedOrientableSurface_RP3 : ¬ IsClosedOrientableSurface (RP 3)

theorem plane9_not_orientable : ¬ plane9.Orientable
```

## The example after Corollary 10.1

For `x² + y² + z² = 1` the map `[x, y, z] ↦ (xy, xz, y² - z², 2yz)` embeds `ℝP²` in `ℝ⁴`, an affine chart of `ℝP⁴`. The class `a` is zero on this chart, so it is zero on the plane. In Lean `embPlane` is the map `[x, y, z] ↦ [x² + y² + z² : xy : xz : y² - z² : 2yz]` from `ℝP²` to `ℝP⁴`; the points of `ℝP^{m-1}` form the type `RP m`. `embAff_mk_of_unit` is the formula of the paper.

```lean
-- EmbeddedPlane.lean
def embVec (v : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2, v 0 * v 1, v 0 * v 2, v 1 ^ 2 - v 2 ^ 2, 2 * (v 1 * v 2)]

noncomputable def embAff : RP 3 → Fin 5 → ℝ :=
  Projectivization.lift (fun v => (embVec v.1 0)⁻¹ • embVec v.1) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t h
    have ht : t ≠ 0 := by
      rintro rfl
      exact ha (by simpa using h)
    simp only at h
    subst h
    rw [embVec_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    field_simp)

noncomputable def embPlane : C(RP 3, RP 5) :=
  ⟨fun p => Projectivization.mk ℝ (embAff p) (embAff_ne_zero p),
    isQuotientMap_mk.continuous.comp (continuous_embAff.subtype_mk embAff_ne_zero)⟩

theorem embAff_mk_of_unit (v : Fin 3 → ℝ) (hv : v ≠ 0) (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    embAff (Projectivization.mk ℝ v hv) =
      ![1, v 0 * v 1, v 0 * v 2, v 1 ^ 2 - v 2 ^ 2, 2 * (v 1 * v 2)]

lemma embPlane_mk (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    embPlane (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (embVec v) fun h => (embVec_zero_pos hv).ne' (by rw [h]; rfl)

theorem embPlane_injective : Function.Injective embPlane

theorem isEmbedding_embPlane : IsEmbedding embPlane

theorem map_embPlane_aRP : H1.map embPlane (aRP 5) = 0

theorem embedded_plane :
    IsEmbedding embPlane ∧
    (∀ p, ∃ (u : Fin 5 → ℝ) (hu : u ≠ 0), u 0 = 1 ∧ embPlane p = Projectivization.mk ℝ u hu) ∧
    H1.map embPlane (aRP 5) = 0 ∧ H2.map embPlane (aRP 5).sq = 0 ∧
    IsClosedSurface (RP 3) ∧ ¬ IsClosedOrientableSurface (RP 3)
```

## Remark 10.1, the second sentence

The link `S⁰` of a wall of codimension one has two points, and its `H²` vanishes.

```lean
-- Main.lean
theorem H2_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {A : Type v}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (x : H2 X A) :
    x = 0
```

## Section 11, the exact identities

`H(cu) = H(u)`, `H(u)² = I`, `det H(u) = -1`, `ker(H(u) + I) = ℝu`, and the signs `sign(u_i u_j)` are a cocycle; these are proved for all `u` (see also the entries for Lemmas 4.1, 5.1 and 6.1). Table 1 is `theta_defect`. The ledger `ω(2), ω(4), …, ω(24)` is `+,-,-,+,+,-,-,+,+,-,-,+`. The tower is `e^{iπ/4} → i → -1`, and the powers `12` and `24` of `e^{iπ/4}` are `-1` and `1`.

```lean
-- Reflector.lean
theorem hou_smul {c : ℝ} (hc : c ≠ 0) (u : Fin m → ℝ) : hou (c • u) = hou u

theorem hou_mul_self (u : Fin m → ℝ) : hou u * hou u = 1

theorem det_hou (hu : u ≠ 0) : (hou u).det = -1
```

```lean
-- BottCarry.lean
theorem theta_defect (x y : ZMod 2) :
    (Complex.I ^ x.val * Complex.I ^ y.val / Complex.I ^ (x + y).val : ℂ) = pm (x * y)

theorem omega_ledger : (List.range 12).map (fun k => omega (2 * (k + 1))) =
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1]

theorem weil_tower : Complex.exp (Real.pi / 4 * Complex.I) ^ 2 = Complex.I ∧
    Complex.I ^ 2 = -1 ∧ Complex.exp (Real.pi / 4 * Complex.I) ^ 12 = -1 ∧
    Complex.exp (Real.pi / 4 * Complex.I) ^ 24 = 1
```

## Section 11, the triangulation of `ℝP²` with six vertices

On the minimal 6-vertex triangulation (`|V|, |E|, |F| = 6, 15, 10`, Euler number `1`, every edge in exactly two facets) the Betti numbers over the field with two elements are `(1, 1, 1)`. A generator `a ∈ H¹` has `a ⌣ a` equal at every facet to the Bockstein of the integral lift, not a coboundary, and with the sum `1` over the facets.

```lean
-- SixVertex.lean
def SixVertex.facet : Fin 10 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 2, 4], ![0, 3, 5], ![0, 4, 5], ![1, 2, 5], ![1, 3, 4], ![1, 4, 5],
    ![2, 3, 4], ![2, 3, 5]]

abbrev SixVertex.Edge : Type := {p : Fin 6 × Fin 6 // p.1 < p.2}

def SixVertex.e01 (t : Fin 10) : Edge := ⟨(facet t 0, facet t 1), (facet_lt t).1⟩

def SixVertex.e12 (t : Fin 10) : Edge := ⟨(facet t 1, facet t 2), (facet_lt t).2⟩

def SixVertex.e02 (t : Fin 10) : Edge :=
  ⟨(facet t 0, facet t 2), (facet_lt t).1.trans (facet_lt t).2⟩

theorem SixVertex.counts : Fintype.card (Fin 6) = 6 ∧ Fintype.card Edge = 15 ∧
    (univ.image fun t => univ.image (facet t)).card = 10 ∧
    (Fintype.card (Fin 6) : ℤ) - Fintype.card Edge + Fintype.card (Fin 10) = 1

theorem SixVertex.edge_two_facets : ∀ e : Edge,
    (univ.filter fun t => e01 t = e ∨ e12 t = e ∨ e02 t = e).card = 2

def SixVertex.link : Fin 6 → Fin 5 → Fin 6 :=
  ![![1, 2, 4, 5, 3], ![0, 2, 5, 4, 3], ![0, 1, 5, 3, 4], ![0, 1, 4, 2, 5], ![0, 2, 3, 1, 5],
    ![0, 3, 2, 1, 4]]

theorem SixVertex.link_cycle : ∀ v : Fin 6, Function.Injective (link v) ∧ (∀ k, link v k ≠ v) ∧
    ∀ s : Finset (Fin 6), v ∈ s ∧ (∃ t, univ.image (facet t) = s) ↔
      ∃ k, s = {v, link v k, link v (k + 1)}

theorem SixVertex.six_le_vertices {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (E : Finset (Finset V)) (hF : F.Nonempty) (h3 : ∀ t ∈ F, t.card = 3)
    (hE : ∀ e, e ∈ E ↔ e.card = 2 ∧ ∃ t ∈ F, e ⊆ t)
    (h2 : ∀ e ∈ E, (F.filter fun t => e ⊆ t).card = 2)
    (hχ : (Fintype.card V : ℤ) - E.card + F.card = 1) : 6 ≤ Fintype.card V

abbrev SixVertex.C0 : Type := Fin 6 → ZMod 2

abbrev SixVertex.C1 : Type := Edge → ZMod 2

abbrev SixVertex.C2 : Type := Fin 10 → ZMod 2

def SixVertex.d0 : C0 →ₗ[ZMod 2] C1 where
  toFun f e := f e.1.2 - f e.1.1
  map_add' f g := by ext e; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def SixVertex.d1 : C1 →ₗ[ZMod 2] C2 where
  toFun c t := c (e12 t) - c (e02 t) + c (e01 t)
  map_add' f g := by ext t; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def SixVertex.cup (b c : C1) : C2 := fun t => b (e01 t) * c (e12 t)

def SixVertex.gen : C1 := fun e =>
  if e.1 = (1, 4) ∨ e.1 = (1, 5) ∨ e.1 = (2, 3) ∨ e.1 = (2, 5) ∨ e.1 = (3, 4) then 1 else 0

theorem SixVertex.d1_d0 (f : C0) : d1 (d0 f) = 0

theorem SixVertex.d1_gen : d1 gen = 0

theorem SixVertex.cocycle_eq {c : C1} (hc : d1 c = 0) :
    ∃ (f : C0) (s : ZMod 2), c = d0 f + s • gen

theorem SixVertex.gen_not_mem : gen ∉ LinearMap.range d0

theorem SixVertex.sum_d1 (c : C1) : ∑ t, d1 c t = 0

abbrev SixVertex.H0 : Type := LinearMap.ker d0

abbrev SixVertex.H1 : Type := LinearMap.ker d1 ⧸ (LinearMap.range d0).submoduleOf (LinearMap.ker d1)

abbrev SixVertex.H2 : Type := C2 ⧸ LinearMap.range d1

theorem SixVertex.finrank_h0 : Module.finrank (ZMod 2) H0 = 1

theorem SixVertex.finrank_h1 : Module.finrank (ZMod 2) H1 = 1

theorem SixVertex.finrank_h2 : Module.finrank (ZMod 2) H2 = 1

def SixVertex.lift (c : C1) (e : Edge) : ℤ := (c e).val

theorem SixVertex.bockstein_eq_cup {c : C1} (hc : d1 c = 0) (t : Fin 10) :
    ∃ k : ℤ, lift c (e12 t) - lift c (e02 t) + lift c (e01 t) = 2 * k ∧
      (k : ZMod 2) = cup c c t

theorem SixVertex.sum_cup_gen : ∑ t, cup gen gen t = 1

theorem SixVertex.sum_cup {c : C1} (hc : d1 c = 0) (h : c ∉ LinearMap.range d0) :
    ∑ t, cup c c t = 1 ∧ Odd (univ.filter fun t => cup c c t ≠ 0).card ∧
      ∃ t, cup c c t = 0

theorem SixVertex.cup_gen_not_mem : cup gen gen ∉ LinearMap.range d1

theorem SixVertex.cup_gen_generates (w : H2) :
    ∃ s : ZMod 2, s • (Submodule.Quotient.mk (cup gen gen) : H2) = w
```
