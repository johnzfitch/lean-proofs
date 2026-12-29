# Albert 27: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`albert-27`](https://github.com/johnzfitch/albert-27). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## The carrier (V, q, *)

The paper's `V = J₀` with `x * y = π₀(x∘y)`, `q(x,y) = tr(x∘y)`, `d(x,y,z) = q(x*y,z)` for `J = H₃(𝔸)`, `𝔸 = ℝ, ℂ, ℍ, 𝕆`. In the library `EiconalAlgebra` an algebra `(V, B, ⋆)` with `x⋆(x⋆x) = ⅙B(x,x)x` is an `EiconalAlgebra`; `B` is `q`, `⋆` is `*`, `E.c` is `d`, `E.C` is `N|_V`, `E.J` is `J = ℝ1 ⊕ V`, `E.delta x y` is `D_{x,y}` on `V`, and `E.kerDefect` is `Der(J)`, acting on `V`. `carrierO` is the paper's `V`. An idempotent vector `w` (`IsIdem E w`) is `3p - 1` for the primitive idempotent `p = ⅓(1 + w)`. For `ℝ`, `ℂ`, `ℍ` the isomorphisms with the algebras of Hermitian matrices are `equivR`, `equivC`, `equivH`.

```lean
-- Carrier.lean
structure IsCarrier (E : EiconalAlgebra ℝ V) : Prop where
  finite : FiniteDimensional ℝ V
  pos : ∀ x, x ≠ 0 → 0 < E.B x x
  trace_zero : ∀ x, trace ℝ V (E.L x) = 0
  three_le : 3 ≤ finrank ℝ V

-- assumes hE : IsCarrier E
theorem IsCarrier.finrank_mem : finrank ℝ V ∈ ({5, 8, 14, 26} : Finset ℕ)

def IsONB (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) : Prop :=
  ∀ i j, E.B (b i) (b j) = if i = j then 1 else 0

noncomputable def carrierR : EiconalAlgebra ℝ VR := hermModel (compOne ℝ)

noncomputable def carrierC : EiconalAlgebra ℝ VC := hermModel (compTwo ℝ)

noncomputable def carrierH : EiconalAlgebra ℝ VH := hermModel (compFour ℝ)

noncomputable def carrierO : EiconalAlgebra ℝ VO := albertModel ℝ

theorem isCarrier_R : IsCarrier carrierR

theorem isCarrier_C : IsCarrier carrierC

theorem isCarrier_H : IsCarrier carrierH

theorem isCarrier_O : IsCarrier carrierO

theorem finrank_VR : finrank ℝ VR = 5

theorem finrank_VC : finrank ℝ VC = 8

theorem finrank_VH : finrank ℝ VH = 14

theorem finrank_VO : finrank ℝ VO = 26
```

```lean
-- Matrices.lean
-- assumes [StarModule ℝ D]
def HermD : Submodule ℝ (Matrix (Fin 3) (Fin 3) D) where
  carrier := {M | M.IsHermitian}
  add_mem' h h' := Matrix.IsHermitian.add h h'
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' a M h := by
    change (a • M).conjTranspose = a • M
    rw [Matrix.conjTranspose_smul, star_trivial, show M.conjTranspose = M from h]

def equivR : JordanEquiv ℝ carrierR.J (HermD ℝ) :=
  hermEquiv (compOne ℝ) (LinearEquiv.refl ℝ ℝ)
    (fun x y => by change x * y = star (x * y); rw [star_trivial])
    (fun x y => by
      change star x * y + star y * x = (2 * (x * y)) * 1; simp only [star_trivial]; ring)
    (fun x y => by
      change x * star y + y * star x = (2 * (x * y)) * 1; simp only [star_trivial]; ring)
    LinearMap.id rfl fun d _ => by simp

def equivC : JordanEquiv ℝ carrierC.J (HermD ℂ) :=
  hermEquiv (compTwo ℝ) Complex.equivRealProdLm.symm
    (fun x y => by
      refine Complex.ext ?_ ?_
      · simp [compTwo]
      · simp [compTwo]; ring)
    (fun x y => by
      refine Complex.ext ?_ ?_ <;> simp [compTwo] <;> ring)
    (fun x y => by
      refine Complex.ext ?_ ?_ <;> simp [compTwo] <;> ring)
    Complex.reLm rfl fun d hd => by
      have h : d.im = 0 := by
        have := congrArg Complex.im hd
        simp at this
        linarith
      refine Complex.ext ?_ ?_ <;> simp [h]

def equivH : JordanEquiv ℝ carrierH.J (HermD ℍ[ℝ]) :=
  hermEquiv (compFour ℝ) (LinearEquiv.refl ℝ ℍ[ℝ]) (fun _ _ => rfl)
    (fun x y => by
      change star x * y + star y * x = (2 * quatForm ℝ x y) • 1
      ext <;> simp [quatForm_apply] <;> ring)
    (fun x y => by
      change x * star y + y * star x = (2 * quatForm ℝ x y) • 1
      ext <;> simp [quatForm_apply] <;> ring)
    { toFun := fun x => x.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } rfl
    fun d hd => by
      have h1 := congrArg QuaternionAlgebra.imI hd
      have h2 := congrArg QuaternionAlgebra.imJ hd
      have h3 := congrArg QuaternionAlgebra.imK hd
      simp at h1 h2 h3
      ext <;> simp <;> linarith
```

## Theorem 1.1 (Reconstruction and relocation), parts (i) and (ii)

(i) `q` and `d` determine `*`, hence `J = ℝ1 ⊕ V` and the envelope `𝔢₆ = 𝔣₄ ⊕ V`, in which the associator is the curvature operator. (ii) `ker D ≅ T_d(O(26)·d) ≅ ker 𝒥 ≅ 273`, and the same in each row. Part (iii) is a table of later results. The Jacobi operator `𝒥` is not formalized.

```lean
-- Synthesis.lean
theorem IsCarrier.finite_reconstruction {E : EiconalAlgebra ℝ V} (hE : IsCarrier E) :
    (∀ E' : EiconalAlgebra ℝ V, E'.B = E.B → (∀ x y z, E'.c x y z = E.c x y z) → E' = E) ∧
    (∀ m : V → V → V, (∀ x y z, E.B (m x y) z = E.c x y z) → ∀ x y, m x y = E.mul x y) ∧
    (∀ (a b : ℝ) (x y : V), (a • (1 : E.J) + J.ofV E x) * (b • (1 : E.J) + J.ofV E y) =
      (a * b + 1 / 3 * E.B x y) • (1 : E.J) + J.ofV E (a • y + b • x + E.mul x y)) ∧
    (∀ x z, ⁅(Env.mk 0 x : Env hE), (Env.mk 0 z : Env hE)⁆ =
      Env.mk ⟨E.delta x z, delta_mem_kerDefect hE.nondeg x z⟩ 0) ∧
    ∀ x y z : V, ∃ r : V, -⁅⁅(Env.mk 0 x : Env hE), (Env.mk 0 z : Env hE)⁆, (Env.mk 0 y : Env hE)⁆ =
        Env.mk 0 r ∧
      J.ofV E r = (J.ofV E x * J.ofV E y) * J.ofV E z - J.ofV E x * (J.ofV E y * J.ofV E z)

theorem IsCarrier.complementary_motion {E : EiconalAlgebra ℝ V} (hE : IsCarrier E) :
    (∃ e : LinearMap.ker (curv hE) ≃ₗ[ℝ] LinearMap.range E.DcSo,
      (∀ t, (e t : E.Tri) = E.DcSo (extEquiv hE t.1)) ∧
      ∀ g ∈ Aut E, ∀ t t' : LinearMap.ker (curv hE),
        t'.1 = exteriorPower.map 2 g.toLinearMap t.1 → (e t' : E.Tri) = triRep E g (e t)) ∧
    (finrank ℝ V ≠ 8 → ∀ U : Submodule ℝ E.Tri, U ≤ LinearMap.range E.DcSo →
      (∀ g ∈ Aut E, ∀ F ∈ U, triRep E g F ∈ U) → U = ⊥ ∨ U = LinearMap.range E.DcSo) ∧
    (finrank ℝ V = 5 → finrank ℝ (LinearMap.ker (curv hE)) = 7) ∧
    (finrank ℝ V = 8 → finrank ℝ (LinearMap.ker (curv hE)) = 20) ∧
    (finrank ℝ V = 14 → finrank ℝ (LinearMap.ker (curv hE)) = 70) ∧
    (finrank ℝ V = 26 → finrank ℝ (LinearMap.ker (curv hE)) = 273)

theorem synthesis :
    ((∀ E' : EiconalAlgebra ℝ VO, E'.B = carrierO.B →
        (∀ x y z, E'.c x y z = carrierO.c x y z) → E' = carrierO) ∧
      (∀ x y z : VO, ∃ r : VO,
        -⁅⁅(Env.mk 0 x : Env isCarrier_O), (Env.mk 0 z : Env isCarrier_O)⁆,
          (Env.mk 0 y : Env isCarrier_O)⁆ = Env.mk 0 r ∧
        J.ofV carrierO r = (J.ofV carrierO x * J.ofV carrierO y) * J.ofV carrierO z -
          J.ofV carrierO x * (J.ofV carrierO y * J.ofV carrierO z)) ∧
      finrank ℝ carrierO.kerDefect = 52 ∧ finrank ℝ (Env isCarrier_O) = 78) ∧
    (finrank ℝ (⋀[ℝ]^2 VO) = 325 ∧ Function.Surjective (curv isCarrier_O) ∧
      (∃ e : LinearMap.ker (curv isCarrier_O) ≃ₗ[ℝ] LinearMap.range carrierO.DcSo,
        ∀ t, (e t : carrierO.Tri) = carrierO.DcSo (extEquiv isCarrier_O t.1)) ∧
      (∀ U : Submodule ℝ carrierO.Tri, U ≤ LinearMap.range carrierO.DcSo →
        (∀ g ∈ Aut carrierO, ∀ F ∈ U, triRep carrierO g F ∈ U) →
          U = ⊥ ∨ U = LinearMap.range carrierO.DcSo) ∧
      finrank ℝ (LinearMap.ker (curv isCarrier_O)) = 273)
```

## Formula (7) and Lemma 2.1

`tr(X) = a+b+c`, `N(X) = abc - a|x₁|² - b|x₂|² - c|x₃|² + 2Re(x₁x₂x₃)`. For `u = a1 + x`: `N(u) = a³ - (a/2)q(x,x) + N(x)`, `q_J(u,u) = 3a² + q(x,x)`, `(dN)₁ = tr`, `Δ_V N = 0`.

```lean
-- Models.lean
-- assumes [CharZero k]
def matJ (a b c : k) (x₁ x₂ x₃ : C) : (hermModel S).J :=
  ⟨3⁻¹ * (a + b + c), (a - 3⁻¹ * (a + b + c), b - 3⁻¹ * (a + b + c), x₁, x₂, x₃)⟩

-- assumes [CharZero k]
theorem tr_matJ (a b c : k) (x₁ x₂ x₃ : C) :
    (hermModel S).tr (matJ S a b c x₁ x₂ x₃) = a + b + c

-- assumes [CharZero k]
theorem norm_matJ (a b c : k) (x₁ x₂ x₃ : C) :
    (hermModel S).norm (matJ S a b c x₁ x₂ x₃) =
      a * b * c - a * S.n x₁ x₁ - b * S.n x₂ x₂ - c * S.n x₃ x₃ + 2 * S.n (S.P x₁ x₂) x₃

theorem norm_herm3 (a b c : ℝ) (x₁ x₂ x₃ : Oct ℝ) (z : carrierO.J)
    (hz : (albertModelEquiv ℝ).toLinearEquiv z = Herm3.of a b c x₁ x₂ x₃) :
    carrierO.tr z = a + b + c ∧
    carrierO.norm z = a * b * c - a * Oct.form ℝ x₁ x₁ - b * Oct.form ℝ x₂ x₂ -
      c * Oct.form ℝ x₃ x₃ + 2 * octRe (x₁ * x₂ * x₃)
```

```lean
-- CartanCubic.lean
theorem norm_add (a : ℝ) (x : V) :
    E.norm (a • (1 : E.J) + J.ofV E x) = a ^ 3 - a / 2 * E.B x x + E.C x ∧
      E.tr ((a • (1 : E.J) + J.ofV E x) * (a • (1 : E.J) + J.ofV E x)) = 3 * a ^ 2 + E.B x x

theorem hasDerivAt_norm_one (z : E.J) :
    HasDerivAt (fun t : ℝ => E.norm (1 + t • z)) (E.tr z) 0

def IsGrad (E : EiconalAlgebra ℝ V) (F : V → ℝ) (x g : V) : Prop :=
  ∀ y, HasDerivAt (fun t : ℝ => F (x + t • y)) (E.B g y) 0

noncomputable def lap {ι : Type*} [Fintype ι] (b : Basis ι ℝ V) (F : V → ℝ) (x : V) : ℝ :=
  ∑ i, iteratedDeriv 2 (fun t : ℝ => F (x + t • b i)) 0

theorem IsCarrier.lap_cubic (hE : IsCarrier E) (hb : IsONB E b) (x : V) : lap b E.C x = 0
```

## Definition 2.1 and Proposition 2.2 (Automorphism, structure, and similarity groups)

`Aut(J)`, `Str₀(J)` is the identity component of the group of norm isometries, `Str(J)°` the identity component of the group of norm similarities. For `H₃(𝕆)`: `Aut(J) = Stab_{Str₀(J)}(1)`, `Str(J)° ≅ ℝ_{>0} × Str₀(J)`, dimensions 52, 78, 79. The Lie algebra of a group of matrices is the set of the `X` with `exp(sX)` in the group for all real `s`.

```lean
-- Carrier.lean
def Aut (E : EiconalAlgebra k V) : Subgroup (V ≃ₗ[k] V) where
  carrier := {g | (∀ x y, E.B (g x) (g y) = E.B x y) ∧ ∀ x y, g (E.mul x y) = E.mul (g x) (g y)}
  mul_mem' {g h} hg hh := ⟨fun x y => (hg.1 _ _).trans (hh.1 _ _), fun x y => by
    change g (h _) = _
    rw [hh.2, hg.2]; rfl⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  inv_mem' {g} hg := ⟨fun x y => by
      conv_rhs => rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, hg.1]
      rfl,
    fun x y => g.injective (by
      change g (g.symm _) = g (E.mul (g.symm x) (g.symm y))
      rw [hg.2, g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply])⟩

def JAut (E : EiconalAlgebra k V) : Subgroup (E.J ≃ₗ[k] E.J) where
  carrier := {φ | ∀ z w, φ (z * w) = φ z * φ w}
  mul_mem' {g h} hg hh z w := by
    change g (h _) = _
    rw [hh, hg]; rfl
  one_mem' _ _ := rfl
  inv_mem' {g} hg z w := g.injective (by
    change g (g.symm _) = g (g.symm z * g.symm w)
    rw [hg, g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply])
```

```lean
-- Reconstruction.lean
-- assumes hE : IsCarrier E
noncomputable def IsCarrier.jautEquiv : Aut E ≃* JAut E :=
  MulEquiv.ofBijective (extendHom E) ⟨extendHom_injective, hE.extendHom_surjective⟩
```

```lean
-- GroupTopology.lean
@[reducible] def glTop : TopologicalSpace (M ≃ₗ[ℝ] M) :=
  TopologicalSpace.induced (fun g (p : (M →ₗ[ℝ] ℝ) × M) => p.1 (g p.2)) inferInstance

def idComp (H : Subgroup (M ≃ₗ[ℝ] M)) : Subgroup (M ≃ₗ[ℝ] M) where
  carrier := connectedComponentIn (H : Set (M ≃ₗ[ℝ] M)) 1
  one_mem' := mem_connectedComponentIn H.one_mem
  inv_mem' {g} hg := by
    have := comp_aux hg (mem_connectedComponentIn H.one_mem)
    rwa [mul_one] at this
  mul_mem' {g h} hg hh := by
    have h1 := comp_aux hg (mem_connectedComponentIn H.one_mem)
    rw [mul_one] at h1
    have := comp_aux h1 hh
    rwa [inv_inv] at this
```

```lean
-- Slice.lean
def normGroup : Subgroup (E.J ≃ₗ[ℝ] E.J) where
  carrier := {g | ∀ z, E.norm (g z) = E.norm z}
  mul_mem' {g h} hg hh z := (hg (h z)).trans (hh z)
  one_mem' _ := rfl
  inv_mem' {g} hg z := by
    have h := hg (g.symm z)
    rw [g.apply_symm_apply] at h
    exact h.symm

def simGroup : Subgroup (E.J ≃ₗ[ℝ] E.J) where
  carrier := {g | ∃ c, ∀ z, E.norm (g z) = c * E.norm z}
  mul_mem' {g h} := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun z => (hc (h z)).trans (by rw [hd, mul_assoc])⟩
  one_mem' := ⟨1, fun z => (one_mul _).symm⟩
  inv_mem' {g} := by
    rintro ⟨c, hc⟩
    refine ⟨c⁻¹, fun z => ?_⟩
    have h := hc (g.symm z)
    rw [g.apply_symm_apply] at h
    change E.norm (g.symm z) = _
    rw [h, inv_mul_cancel_left₀ (multiplier_ne_zero hc)]

def str0 : Subgroup (E.J ≃ₗ[ℝ] E.J) := idComp (normGroup E)

def strComp : Subgroup (E.J ≃ₗ[ℝ] E.J) := idComp (simGroup E)
```

```lean
-- Envelope.lean
def strz : LieSubalgebra ℝ (Module.End ℝ E.J) :=
  { normStab E with
    lie_mem' := fun {X Y} hX hY => by
      have key : ∀ X ∈ normStab E, ∀ z w,
          2 * normTri E z w (X z) + normTri E z z (X w) = 0 := fun X hX z w => by
        have h : ∀ u, normTri E u u (X u) = 0 := fun u => by
          rw [normTri_eq, mem_normStab.1 hX, mul_zero]
        have h1 := h (z + w)
        have h2 := h (z - w)
        have h3 := h w
        simp only [normTri, MetricAlgebra.c, map_add, map_sub, J.add_re, J.add_im, J.sub_re,
          J.sub_im, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2 h3 ⊢
        have e1 := E.comm w.im z.im
        have e2 := E.symm w.im z.im
        simp only [e1, e2] at h1 h2 ⊢
        linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 - h3
      refine mem_normStab.2 fun z => ?_
      have h1 := key X hX z (Y z)
      have h2 := key Y hY z (X z)
      rw [normTri_comm] at h2
      have h3 := normTri_eq E z (⁅X, Y⁆ z)
      have h4 : normTri E z z (⁅X, Y⁆ z) = normTri E z z (X (Y z)) - normTri E z z (Y (X z)) := by
        rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
        simp only [normTri, MetricAlgebra.c, map_sub, J.sub_re, J.sub_im]
        ring
      linarith }
```

```lean
-- Similarity.lean
def similarityEquiv [FiniteDimensional ℝ V] (E : EiconalAlgebra ℝ V) :
    {t : ℝ // 0 < t} × str0 E ≃* strComp E :=
  MulEquiv.ofBijective (similarityHom E) ⟨fun p q h => by
      have h1 : ∀ z, p.1.1 • p.2.1 z = q.1.1 • q.2.1 z := fun z =>
        congrArg (fun k : strComp E => k.1 z) h
      have h2 : p.1.1 ^ 3 = q.1.1 ^ 3 := by
        have := congrArg E.norm (h1 1)
        rwa [norm_smul, norm_smul, str0_le p.2.2, str0_le q.2.2, norm_one, mul_one, mul_one] at this
      have h3 : p.1.1 = q.1.1 := (pow_left_inj₀ p.1.2.le q.1.2.le three_ne_zero).1 h2
      refine Prod.ext (Subtype.ext h3) (Subtype.ext (LinearEquiv.ext fun z => ?_))
      have h4 := h1 z
      rw [h3] at h4
      exact smul_right_injective _ q.1.2.ne' h4,
    fun g => by
      obtain ⟨t, h, hh, hg⟩ := exists_factor g.2
      exact ⟨(t, ⟨h, hh⟩), Subtype.ext hg.symm⟩⟩

theorem groups (hE : IsCarrier E) [FiniteDimensional ℝ V] :
    (∀ g : E.J ≃ₗ[ℝ] E.J, g ∈ JAut E ↔ g ∈ normGroup E ∧ g 1 = 1) ∧
    MulAction.stabilizer (str0 E) (1 : E.J) = (JAut E).subgroupOf (str0 E) ∧
    (∃ Φ : {t : ℝ // 0 < t} × str0 E ≃* strComp E, ∀ p z,
      (Φ p).1 z = p.1.1 • p.2.1 z ∧ E.norm ((Φ p).1 z) = p.1.1 ^ 3 * E.norm z) ∧
    (finrank ℝ V = 26 → finrank ℝ E.kerDefect = 52 ∧ finrank ℝ (strz E) = 78 ∧
      finrank ℝ (simLie E) = 79)
```

```lean
-- OneParameter.lean
-- assumes [FiniteDimensional ℝ M]
def expEnd (T : Module.End ℝ M) : Module.End ℝ M := (mat M).symm (exp (mat M T))

-- assumes [FiniteDimensional ℝ M]
theorem expEnd_hasSum (T : Module.End ℝ M) (φ : M →ₗ[ℝ] ℝ) (z : M) :
    HasSum (fun n : ℕ => φ (((n.factorial : ℝ)⁻¹ • T ^ n) z)) (φ (expEnd T z))

-- assumes [FiniteDimensional ℝ M]
def lieOf (H : Subgroup (M ≃ₗ[ℝ] M)) : Set (Module.End ℝ M) := {T | ∀ s : ℝ, expGL (s • T) ∈ H}

theorem lie_groups [FiniteDimensional ℝ V] (hB : E.B.Nondegenerate) :
    lieOf (Aut E) = E.kerDefect ∧
    lieOf (normGroup E) = strz E ∧ lieOf (str0 E) = strz E ∧
    lieOf (simGroup E) = simLie E ∧ lieOf (strComp E) = simLie E
```

## Proposition 2.3 (The F₄-fixed line)

Every automorphism fixes 1. `ℝ1` is the only `F₄`-fixed line in `J`, `V^{F₄} = 0`, and `V` has no nonzero proper invariant submodule.

```lean
-- Reconstruction.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.irreducible (U : Submodule ℝ V) (hU : ∀ g ∈ Aut E, ∀ u ∈ U, g u ∈ U) :
    U = ⊥ ∨ U = ⊤

-- assumes hE : IsCarrier E
theorem IsCarrier.fixed_eq_zero {x : V} (hx : ∀ g ∈ Aut E, g x = x) : x = 0

-- assumes hE : IsCarrier E
theorem IsCarrier.fixed_line :
    (∀ φ ∈ JAut E, φ 1 = 1) ∧
    (∀ L : Submodule ℝ E.J, finrank ℝ L = 1 → (∀ φ ∈ JAut E, ∀ z ∈ L, φ z ∈ L) →
      L = Submodule.span ℝ {1}) ∧
    (∀ x : V, (∀ φ ∈ JAut E, φ (J.ofV E x) = J.ofV E x) → x = 0) ∧
    ∀ U : Submodule ℝ V, (∀ φ ∈ JAut E, ∀ x ∈ U, ∃ y ∈ U, φ (J.ofV E x) = J.ofV E y) →
      U = ⊥ ∨ U = ⊤
```

## Theorem 2.4 (The determinant-one slice)

`Ω` the symmetric cone, `M = {x ∈ Ω : N(x) = 1}`, `G = Str₀(J)`, `K = Stab_G(1)`. `G` is transitive on `M`, `K = Aut(J) ∩ G`, `M ≅ G/K`, `K = Aut(J)` if `Aut(J)` is connected, `T₁M = ker (dN)₁ = ker tr = J₀`, `T₁Ω = ℝ1 ⊕ J₀`. Here for rank three.

```lean
-- Cone.lean
def cone : Set E.J := {x | ∀ y, y ≠ 0 → 0 < E.traceForm (x * y) y}

-- assumes hE : IsCarrier E
theorem IsCarrier.mem_cone_iff (z : E.J) :
    z ∈ cone E ↔ 0 < E.tr z ∧ 0 < E.quadTrace z ∧ 0 < E.norm z

-- assumes hE : IsCarrier E
theorem IsCarrier.cone_eq_frames : cone E = {z | ∃ (f : Frame E) (l₁ l₂ l₃ : ℝ),
    0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧ z = diagJ f l₁ l₂ l₃}

-- assumes hE : IsCarrier E
theorem IsCarrier.cone_eq_squares : cone E = {z | ∃ y : E.J, E.norm y ≠ 0 ∧ z = y * y}
```

```lean
-- GroupTopology.lean
def tangentAt (S : Set M) (x : M) : Set M :=
  {v | ∃ γ : ℝ → M, γ 0 = x ∧ (∀ t, γ t ∈ S) ∧ WDeriv γ v 0}
```

```lean
-- Slice.lean
def slice : Set E.J := {x | x ∈ cone E ∧ E.norm x = 1}

-- assumes hE : IsCarrier E
theorem IsCarrier.str0_transitive {x : E.J} (hx : x ∈ slice E) : ∃ g ∈ str0 E, g 1 = x

-- assumes hE : IsCarrier E
theorem IsCarrier.isotropy_eq :
    MulAction.stabilizer (str0 E) (1 : E.J) = (JAut E).subgroupOf (str0 E)

-- assumes hE : IsCarrier E
theorem IsCarrier.jaut_le_str0 (h : IsPreconnected (JAut E : Set (E.J ≃ₗ[ℝ] E.J))) :
    JAut E ≤ str0 E
```

```lean
-- AutConnected.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.jaut_connected (hn : finrank ℝ V ≠ 8) :
    IsPreconnected (JAut E : Set (E.J ≃ₗ[ℝ] E.J))
```

```lean
-- SliceTheorem.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.determinant_slice :
    ((∀ x ∈ slice E, ∃ g ∈ str0 E, g 1 = x) ∧ ∀ g ∈ str0 E, ∀ x ∈ slice E, g x ∈ slice E) ∧
    (MulAction.stabilizer (str0 E) (1 : E.J) = (JAut E).subgroupOf (str0 E) ∧
      (finrank ℝ V ≠ 8 → JAut E ≤ str0 E)) ∧
    (∃ Φ : (str0 E ⧸ (JAut E).subgroupOf (str0 E)) ≃ slice E,
      (∀ g : str0 E, (Φ (g : str0 E ⧸ (JAut E).subgroupOf (str0 E)) : E.J) = g.1 1) ∧
        ∀ (g : str0 E) (x : str0 E ⧸ (JAut E).subgroupOf (str0 E)),
          (Φ (g • x) : E.J) = g.1 (Φ x)) ∧
    ((∀ (t : ℝ) (X : E.J),
        E.norm (1 + t • X) = 1 + t * E.tr X + t ^ 2 * E.quadTrace X + t ^ 3 * E.norm X) ∧
      tangentAt (slice E) 1 = LinearMap.ker E.tr ∧
      LinearMap.ker E.tr = LinearMap.range (J.ofV E) ∧
      ∀ φ ∈ JAut E, ∀ X ∈ tangentAt (slice E) 1, φ X ∈ tangentAt (slice E) 1) ∧
    tangentAt (cone E) 1 = Set.univ ∧
    IsCompl (Submodule.span ℝ {(1 : E.J)}) (LinearMap.range (J.ofV E)) ∧
    ∀ a : ℝ, a • (1 : E.J) ∈ tangentAt (slice E) 1 → a = 0

theorem slice_octonions :
    (∃ Φ : (str0 carrierO ⧸ (JAut carrierO).subgroupOf (str0 carrierO)) ≃ slice carrierO,
      ∀ (g : str0 carrierO) (x : str0 carrierO ⧸ (JAut carrierO).subgroupOf (str0 carrierO)),
        (Φ (g • x) : carrierO.J) = g.1 (Φ x)) ∧
    JAut carrierO ≤ str0 carrierO ∧
    tangentAt (slice carrierO) 1 = LinearMap.range (J.ofV carrierO) ∧
    finrank ℝ (LinearMap.range (J.ofV carrierO)) = 26
```

## Theorem 3.1 (The magical family)

Theorem 2.4 for `H₃(𝔸)`, `𝔸 = ℝ, ℂ, ℍ, 𝕆`, with `K = Aut(J)` for `ℝ, ℍ, 𝕆`, and `dim V = 3δ + 2 = 2δ + (δ+1) + 1`.

```lean
-- SliceTheorem.lean
def HomogeneousSlice : Prop :=
  ∃ Φ : (str0 E ⧸ (JAut E).subgroupOf (str0 E)) ≃ slice E,
    ∀ (g : str0 E) (x : str0 E ⧸ (JAut E).subgroupOf (str0 E)), (Φ (g • x) : E.J) = g.1 (Φ x)

-- assumes hE : IsCarrier E
theorem IsCarrier.magical_row {δ : ℕ} (hδ : finrank ℝ V = 3 * δ + 2) :
    (∃ Φ : (str0 E ⧸ (JAut E).subgroupOf (str0 E)) ≃ slice E,
      (∀ g : str0 E, (Φ (g : str0 E ⧸ (JAut E).subgroupOf (str0 E)) : E.J) = g.1 1) ∧
        ∀ (g : str0 E) (x : str0 E ⧸ (JAut E).subgroupOf (str0 E)),
          (Φ (g • x) : E.J) = g.1 (Φ x)) ∧
    tangentAt (slice E) 1 = LinearMap.ker E.tr ∧
    finrank ℝ (LinearMap.ker E.tr) = 3 * δ + 2 ∧
    (δ ≠ 2 → JAut E ≤ str0 E) ∧
    ∀ w : V, IsIdem E w → finrank ℝ (half E w) = 2 * δ ∧ finrank ℝ (neg E w) = δ + 1 ∧
      finrank ℝ (Submodule.span ℝ {w}) = 1 ∧ 3 * δ + 2 = 2 * δ + (δ + 1) + 1

theorem magical_family :
    (HomogeneousSlice carrierR ∧ tangentAt (slice carrierR) 1 = LinearMap.ker carrierR.tr ∧
      finrank ℝ (LinearMap.ker carrierR.tr) = 5 ∧ JAut carrierR ≤ str0 carrierR) ∧
    (HomogeneousSlice carrierC ∧ tangentAt (slice carrierC) 1 = LinearMap.ker carrierC.tr ∧
      finrank ℝ (LinearMap.ker carrierC.tr) = 8) ∧
    (HomogeneousSlice carrierH ∧ tangentAt (slice carrierH) 1 = LinearMap.ker carrierH.tr ∧
      finrank ℝ (LinearMap.ker carrierH.tr) = 14 ∧ JAut carrierH ≤ str0 carrierH) ∧
    (HomogeneousSlice carrierO ∧ tangentAt (slice carrierO) 1 = LinearMap.ker carrierO.tr ∧
      finrank ℝ (LinearMap.ker carrierO.tr) = 26 ∧ JAut carrierO ≤ str0 carrierO)
```

## Lemma 4.1 (The projected square is a gradient)

`(dN)_x(y) = d(x,x,y)`, `∇(N|_V)(x) = x*x`, `d(x,x,x) = 3N(x)`, `d_{ij}{}^j = 0`.

```lean
-- CartanCubic.lean
theorem hasDerivAt_cubic (x y : V) :
    HasDerivAt (fun t : ℝ => E.C (x + t • y)) (E.c x x y) 0

theorem isGrad_cubic (x : V) : IsGrad E E.C x (E.mul x x)

theorem tensor_self (x : V) : E.c x x x = 3 * E.C x

theorem IsCarrier.tensor_trace (hE : IsCarrier E) (hb : IsONB E b) (x : V) :
    ∑ i, E.c x (b i) (b i) = 0
```

## Theorem 4.2 (The Cartan–Albert cubic)

`Φ = 3√6 N|_V`. (i) The Cartan–Münzner equations. (ii) `Φ(x(θ)) = cos 3θ` on the circle of a frame. (iii) `S(V)/F₄ ≅ [-1,1]`. (iv) `Φ⁻¹(1) ∩ S(V) = {(3p-1)/√6}`, of dimension 16. (v) The levels `-1 < t < 1` are single orbits of dimension 24.

```lean
-- CartanCubic.lean
noncomputable def cartan (E : EiconalAlgebra ℝ V) (x : V) : ℝ := 3 * √6 * E.C x

theorem IsCarrier.cartan_munzner (hE : IsCarrier E) (hb : IsONB E b) (x : V) :
    E.B (E.mul x x) (E.mul x x) = 1 / 6 * E.B x x ^ 2 ∧
      (∃ g, IsGrad E (cartan E) x g ∧ E.B g g = 9 * E.B x x ^ 2) ∧ lap b (cartan E) x = 0

noncomputable def circle (f : Frame E) (θ : ℝ) : V :=
  diag f (√(2 / 3) * Real.cos θ) (√(2 / 3) * Real.cos (θ + 2 * Real.pi / 3))
    (√(2 / 3) * Real.cos (θ + 4 * Real.pi / 3))

theorem cartan_circle (f : Frame E) (θ : ℝ) :
    J.ofV E (circle f θ) = √(2 / 3) • (Real.cos θ • idemOf E f.a +
        Real.cos (θ + 2 * Real.pi / 3) • idemOf E f.b +
        Real.cos (θ + 4 * Real.pi / 3) • idemOf E f.c) ∧
      E.B (circle f θ) (circle f θ) = 1 ∧ cartan E (circle f θ) = Real.cos (3 * θ)
```

```lean
-- Orbits.lean
def sphere (E : EiconalAlgebra ℝ V) : SubMulAction (Aut E) V where
  carrier := {x | E.B x x = 1}
  smul_mem' g x hx := (Aut.form g.2 x x).trans hx

-- assumes hE : IsCarrier E
theorem IsCarrier.cartan_image : cartan E '' (sphere E : Set V) = Set.Icc (-1) 1

-- assumes hE : IsCarrier E
noncomputable def IsCarrier.orbitMap :
    MulAction.orbitRel.Quotient (Aut E) (sphere E) → Set.Icc (-1 : ℝ) 1 :=
  Quotient.lift (fun x => ⟨cartan E x.1, hE.cartan_mem x.2⟩) fun x y h => by
    obtain ⟨g, hg⟩ := h
    refine Subtype.ext ?_
    change cartan E x.1 = cartan E y.1
    rw [← hg]
    exact cartan_aut g.2 y.1

-- assumes hE : IsCarrier E; [IsTopologicalAddGroup V]; [ContinuousSMul ℝ V]; [T2Space V]
theorem IsCarrier.orbit_homeomorph :
    ∃ h : MulAction.orbitRel.Quotient (Aut E) (sphere E) ≃ₜ Set.Icc (-1 : ℝ) 1,
      ∀ x : sphere E, (h (Quotient.mk _ x) : ℝ) = cartan E x.1

-- assumes hE : IsCarrier E
theorem IsCarrier.level_one : {x : V | E.B x x = 1 ∧ cartan E x = 1} =
    {x | ∃ p : E.J, p * p = p ∧ E.tr p = 1 ∧ J.ofV E x = (√6)⁻¹ • ((3 : ℝ) • p - 1)}

theorem level_neg_one : {x : V | E.B x x = 1 ∧ cartan E x = -1} =
    {x | E.B (-x) (-x) = 1 ∧ cartan E (-x) = 1}

-- assumes hE : IsCarrier E
theorem IsCarrier.level_one_orbit {x : V} (hx : E.B x x = 1) (h : cartan E x = 1) :
    (∀ y, E.B y y = 1 → cartan E y = 1 → ∃ g ∈ Aut E, g x = y) ∧
      3 * finrank ℝ (tangent E x) + 4 = 2 * finrank ℝ V

-- assumes hE : IsCarrier E
theorem IsCarrier.level_regular {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    (∃ x, E.B x x = 1 ∧ cartan E x = t) ∧
      (∀ x y, E.B x x = 1 → cartan E x = t → E.B y y = 1 → cartan E y = t →
        ∃ g ∈ Aut E, g x = y) ∧
      ∀ x, E.B x x = 1 → cartan E x = t → finrank ℝ (tangent E x) + 2 = finrank ℝ V

-- assumes hE : IsCarrier E
theorem IsCarrier.level_dims (hn : finrank ℝ V = 26) {x : V} (hx : E.B x x = 1) :
    (cartan E x = 1 → finrank ℝ (tangent E x) = 16) ∧
      (-1 < cartan E x → cartan E x < 1 → finrank ℝ (tangent E x) = 24)
```

```lean
-- Tangent.lean
def tangent (E : EiconalAlgebra k V) (x : V) : Submodule k V :=
  E.kerDefect.toSubmodule.map (LinearMap.applyₗ x)
```

## Corollary 4.3 (The polarized eiconal identity)

(10), (11) and the index form.

```lean
-- CartanCubic.lean
theorem eiconal_cubed (x : V) : E.mul (E.mul x x) x = (1 / 6 * E.B x x) • x

theorem eiconal_polarized (x y z : V) :
    E.mul (E.mul x y) z + E.mul (E.mul y z) x + E.mul (E.mul z x) y =
      (1 / 6 : ℝ) • (E.B x y • z + E.B y z • x + E.B z x • y)

theorem eiconal_index (hb : IsONB E b) (i j k l : ι) :
    ∑ m, (E.c (b i) (b j) (b m) * E.c (b k) (b l) (b m) +
        E.c (b i) (b k) (b m) * E.c (b j) (b l) (b m) +
        E.c (b i) (b l) (b m) * E.c (b j) (b k) (b m)) =
      1 / 6 * (E.B (b i) (b j) * E.B (b k) (b l) + E.B (b i) (b k) * E.B (b j) (b l) +
        E.B (b i) (b l) * E.B (b j) (b k))
```

## Corollary 4.4 (Contractions of the cubic)

`Σ e_i*e_i = 0`, `Σ e_i*(x*e_i) = ((n+2)/12)x`, `Σ (x*e_i)*(y*e_i) = Σ e_i*(x*(y*e_i)) = ((2-n)/24) x*y`; for `n = 26` the constants are 0, 7/3, -1.

```lean
-- Contractions.lean
-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contr_zero : ∑ i, E.mul (b i) (b i) = 0

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contr_two (x : V) :
    ∑ i, E.mul (b i) (E.mul x (b i)) = (((finrank ℝ V : ℝ) + 2) / 12) • x

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contr_three' (x y : V) : ∑ i, E.mul (E.mul x (b i)) (E.mul y (b i)) =
    ((2 - (finrank ℝ V : ℝ)) / 24) • E.mul x y

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contr_three (x y : V) : ∑ i, E.mul (b i) (E.mul x (E.mul y (b i))) =
    ((2 - (finrank ℝ V : ℝ)) / 24) • E.mul x y

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contr_gram (x y : V) : ∑ p, ∑ q, E.c x (b p) (b q) * E.c y (b p) (b q) =
    ((finrank ℝ V : ℝ) + 2) / 12 * E.B x y

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contractions_26 (hn : finrank ℝ V = 26) (x y : V) :
    ∑ i, E.mul (b i) (b i) = 0 ∧ ∑ i, E.mul (b i) (E.mul x (b i)) = (7 / 3 : ℝ) • x ∧
      ∑ i, E.mul (E.mul x (b i)) (E.mul y (b i)) = -E.mul x y ∧
      ∑ i, E.mul (b i) (E.mul x (E.mul y (b i))) = -E.mul x y ∧
      ∀ i j, ∑ p, ∑ q, E.c (b i) (b p) (b q) * E.c (b j) (b p) (b q) =
        7 / 3 * E.B (b i) (b j)
```

## Proposition 5.1 (Frames, triality, and the Furstenberg boundary), in part

`F₄` is transitive on the ordered frames; the stabilizer has dimension 28, so the space of frames has dimension 24; the three blocks are inequivalent irreducible modules of dimension 8, permuted by the symmetries of the frame. `V₂₃` and `V₃₁` are the half-spin modules for the vector module `V₁₂`.

```lean
-- Spectral.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.frame_transitive (f f' : Frame E) :
    ∃ g ∈ Aut E, g f.a = f'.a ∧ g f.b = f'.b ∧ g f.c = f'.c
```

```lean
-- Tangent.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.finrank_der : (finrank ℝ V = 5 → finrank ℝ E.kerDefect = 3) ∧
    (finrank ℝ V = 8 → finrank ℝ E.kerDefect = 8) ∧
    (finrank ℝ V = 14 → finrank ℝ E.kerDefect = 21) ∧
    (finrank ℝ V = 26 → finrank ℝ E.kerDefect = 52)

-- assumes hE : IsCarrier E
theorem IsCarrier.finrank_frameIso_26 (hn : finrank ℝ V = 26) (f : Frame E) :
    finrank ℝ (frameIso f) = 28 ∧ finrank ℝ (offDiag f) = 24
```

```lean
-- PeirceAt.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.isotropy_frame (f : Frame E) :
    ∃ φ : isotropy E {f.a, f.b, f.c} →ₗ⁅ℝ⁆ (restr E f.U).so,
      (∀ D (y : f.U), (((φ D).1 y : f.U) : V) = D.1 y) ∧ Function.Surjective φ ∧
      (finrank ℝ V = 26 → Function.Bijective φ ∧ finrank ℝ f.U = 8 ∧
        finrank ℝ (isotropy E {f.a, f.b, f.c}) = 28)
```

```lean
-- Stabilizer.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.block_irreducible (f : Frame E) (U : Submodule ℝ V) (hU : U ≤ f.U)
    (h : ∀ g ∈ Aut E, g f.a = f.a → g f.b = f.b → g f.c = f.c → ∀ u ∈ U, g u ∈ U) :
    U = ⊥ ∨ U = f.U

theorem block_inequivalent (f : Frame E) (T : V →ₗ[ℝ] V)
    (hT : ∀ g ∈ Aut E, g f.a = f.a → g f.b = f.b → g f.c = f.c → ∀ u ∈ f.U, T (g u) = g (T u))
    (h : ∀ u ∈ f.U, T u ∈ f.rot.U) : ∀ u ∈ f.U, T u = 0

-- assumes hE : IsCarrier E
theorem IsCarrier.block_rotation (f : Frame E) : ∃ g ∈ Aut E, g f.a = f.b ∧ g f.b = f.c ∧
    g f.c = f.a ∧ f.U.map g.toLinearMap = f.rot.U ∧ f.rot.U.map g.toLinearMap = f.rot.rot.U ∧
      f.rot.rot.U.map g.toLinearMap = f.U
```

```lean
-- Triality.lean
theorem triality (hB : E.B.Nondegenerate) (f : Frame E) {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.U) :
    (∀ v ∈ f.rot.U, √8 • E.mul x v ∈ f.rot.rot.U) ∧
    (∀ v ∈ f.rot.rot.U, √8 • E.mul x v ∈ f.rot.U) ∧
    (∀ v ∈ f.rot.U ⊔ f.rot.rot.U, √8 • E.mul x (√8 • E.mul y v) +
      √8 • E.mul y (√8 • E.mul x v) = (2 * E.B x y) • v) ∧
    (E.B x y = 0 → E.delta x y ∈ E.kerDefect ∧
      E.delta x y f.a = 0 ∧ E.delta x y f.b = 0 ∧ E.delta x y f.c = 0 ∧
      (∀ m ∈ f.U, E.delta x y m = (2⁻¹ : ℝ) • E.wedge x y m) ∧
      ∀ v ∈ f.rot.U ⊔ f.rot.rot.U,
        E.delta x y v = (4⁻¹ : ℝ) • (√8 • E.mul x (√8 • E.mul y v)))

-- assumes hE : IsCarrier E
theorem IsCarrier.block_transposition (f : Frame E) : ∃ g ∈ Aut E, g f.a = f.b ∧ g f.b = f.a ∧
    g f.c = f.c ∧ f.U.map g.toLinearMap = f.U ∧ f.rot.U.map g.toLinearMap = f.rot.rot.U ∧
      f.rot.rot.U.map g.toLinearMap = f.rot.U
```

## Proposition 5.2 (Peirce resolution of the carrier)

`V = V_½(p) ⊕ (V₀(p) ∩ V) ⊕ ℝ(3p-1)`, of dimensions 16, 9, 1; the components of `3p-1`; the modules of the stabilizer of `p`. `V_½(p)` is the spin module for the vector module `V₀(p) ∩ V`.

```lean
-- PeirceAt.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.peirce_resolution {w : V} (hw : IsIdem E w) :
    (∀ x : E.J, x ∈ peirce ℝ (idemOf E w) (2⁻¹ : ℝ) ↔ ∃ v ∈ half E w, x = J.ofV E v) ∧
    (∀ x : V, J.ofV E x ∈ peirce ℝ (idemOf E w) (0 : ℝ) ↔ x ∈ neg E w) ∧
    J.ofV E w = (3 : ℝ) • idemOf E w - 1 ∧
    (∀ x : V, ∃! t : half E w × neg E w × ℝ, x = t.1 + t.2.1 + t.2.2 • w) ∧
    (J.ofV E w = (2 : ℝ) • idemOf E w + -(1 - idemOf E w) ∧
      (2 : ℝ) • idemOf E w ∈ peirce ℝ (idemOf E w) (1 : ℝ) ∧
      -(1 - idemOf E w) ∈ peirce ℝ (idemOf E w) (0 : ℝ) ∧
      J.ofV E w ∉ peirce ℝ (idemOf E w) (1 : ℝ) ∧ J.ofV E w ∉ peirce ℝ (idemOf E w) (0 : ℝ)) ∧
    (¬∃ x : V, J.ofV E x = 1) ∧
    3 * finrank ℝ (half E w) + 4 = 2 * finrank ℝ V ∧
    3 * finrank ℝ (neg E w) = finrank ℝ V + 1 ∧
    (finrank ℝ V = 26 → finrank ℝ (half E w) = 16 ∧ finrank ℝ (neg E w) = 9)

-- assumes hE : IsCarrier E
theorem IsCarrier.isotropy_idem {w : V} (hw : IsIdem E w) :
    ∃ φ : isotropy E {w} →ₗ⁅ℝ⁆ (restr E (neg E w)).so,
      (∀ D (y : neg E w), (((φ D).1 y : neg E w) : V) = D.1 y) ∧ Function.Surjective φ ∧
      (finrank ℝ V = 26 → Function.Bijective φ ∧ finrank ℝ (neg E w) = 9 ∧
        finrank ℝ (isotropy E {w}) = 36)
```

```lean
-- Stabilizer.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.peirce_irreducible {w : V} (hw : IsIdem E w) :
    (∀ U ≤ half E w, (∀ g ∈ Aut E, g w = w → ∀ u ∈ U, g u ∈ U) → U = ⊥ ∨ U = half E w) ∧
      ∀ U ≤ neg E w, (∀ g ∈ Aut E, g w = w → ∀ u ∈ U, g u ∈ U) → U = ⊥ ∨ U = neg E w

theorem peirce_inequivalent {w : V} (hw : IsIdem E w) (T : V →ₗ[ℝ] V)
    (hT : ∀ g ∈ Aut E, g w = w → ∀ u ∈ half E w, T (g u) = g (T u))
    (h : ∀ u ∈ half E w, T u ∈ neg E w) : ∀ u ∈ half E w, T u = 0
```

```lean
-- Triality.lean
-- assumes hw : E.IsIdem w
def gamma : CliffordAlgebra (quadOn E (neg E w)) →ₐ[ℝ] Module.End ℝ (half E w) :=
  CliffordAlgebra.lift _ ⟨gammaMap hw, gammaMap_sq hw⟩

-- assumes hw : E.IsIdem w
theorem spin_module (hB : E.B.Nondegenerate) :
    (∀ D ∈ E.kerDefect, D w = 0 → ∀ (y : neg E w) (v : half E w) (hy : D y ∈ neg E w)
      (hv : D v ∈ half E w), D (gamma hw (CliffordAlgebra.ι _ y) v : half E w) =
        (gamma hw (CliffordAlgebra.ι _ ⟨D y, hy⟩) v : half E w) +
          (gamma hw (CliffordAlgebra.ι _ y) ⟨D v, hv⟩ : half E w)) ∧
    (∀ D ∈ E.kerDefect, D w = 0 → (∀ y ∈ neg E w, D y ∈ neg E w) ∧
      ∀ v ∈ half E w, D v ∈ half E w) ∧
    ∀ x y : neg E w, E.B x y = 0 → E.delta x y ∈ E.kerDefect ∧ E.delta x y w = 0 ∧
      (∀ m : neg E w, E.delta x y m = (2⁻¹ : ℝ) • E.wedge x y m) ∧
      ∀ v : half E w, E.delta x y v = (4⁻¹ : ℝ) •
        (gamma hw (CliffordAlgebra.ι _ x * CliffordAlgebra.ι _ y) v : half E w)
```

## Proposition 5.3 (Ordered Peirce projections)

`{u,v,p} = P₁(u∘v)`, `{u,p,v} = P₀(u∘v)`, `u∘v = {u,v,p} + {u,p,v}`, and the equivariant map `μ_p` on `Sym² V_½(p)`.

```lean
-- PeirceAt.lean
def triple (x y z : E.J) : E.J := x * y * z + x * (y * z) - y * (x * z)

def projOne (p x : E.J) : E.J := (2 : k) • (p * (p * x)) - p * x

def projZero (p x : E.J) : E.J := x - (3 : k) • (p * x) + (2 : k) • (p * (p * x))

-- assumes [CharZero k]; hw : E.IsIdem w
theorem proj_mem (x : E.J) : projOne (idemOf E w) x ∈ peirce k (idemOf E w) (1 : k) ∧
    projHalf (idemOf E w) x ∈ peirce k (idemOf E w) (2⁻¹ : k) ∧
    projZero (idemOf E w) x ∈ peirce k (idemOf E w) (0 : k) ∧
    x = projOne (idemOf E w) x + projHalf (idemOf E w) x + projZero (idemOf E w) x

-- assumes [CharZero k]
theorem ordered_projections {w : V} (hw : IsIdem E w) {u v : E.J}
    (hu : u ∈ peirce k (idemOf E w) (2⁻¹ : k)) (hv : v ∈ peirce k (idemOf E w) (2⁻¹ : k)) :
    triple u v (idemOf E w) = projOne (idemOf E w) (u * v) ∧
    triple u v (idemOf E w) ∈ peirce k (idemOf E w) (1 : k) ∧
    triple u (idemOf E w) v = projZero (idemOf E w) (u * v) ∧
    triple u (idemOf E w) v ∈ peirce k (idemOf E w) (0 : k) ∧
    u * v = triple u v (idemOf E w) + triple u (idemOf E w) v

-- assumes [CharZero k]
theorem ordered_symm {w : V} (hw : IsIdem E w) {u v : E.J}
    (hu : u ∈ peirce k (idemOf E w) (2⁻¹ : k)) (hv : v ∈ peirce k (idemOf E w) (2⁻¹ : k)) :
    triple u v (idemOf E w) = triple v u (idemOf E w) ∧
      triple u (idemOf E w) v = triple v (idemOf E w) u

theorem ordered_equivariant {φ : E.J ≃ₗ[k] E.J} (hφ : φ ∈ JAut E) {p : E.J} (hp : φ p = p) :
    (∀ (c : k), ∀ x ∈ peirce k p c, φ x ∈ peirce k p c) ∧
      ∀ u v, triple (φ u) (φ v) p = φ (triple u v p) ∧ triple (φ u) p (φ v) = φ (triple u p v)
```

## Proposition 5.4 (Spinor squaring)

`Sym² V_½(p) → ℝ(1+p) ⊕ (V₀(p) ∩ V)` is onto, with a kernel of dimension 126, and the two modules of the quotient have multiplicity one. The kernel is irreducible (proved for `n = 14, 26`).

```lean
-- SymTensor.lean
def symTensor : Submodule k (W ⊗[k] W) :=
  LinearMap.ker ((TensorProduct.comm k W W).toLinearMap - LinearMap.id)
```

```lean
-- Squaring.lean
noncomputable def sqMap (E : EiconalAlgebra ℝ V) (w : V) : half E w ⊗[ℝ] half E w →ₗ[ℝ] E.J :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun u v => J.ofV E u * J.ofV E v)
    (fun u u' v => by simp [add_mul]) (fun a u v => by simp [smul_mul_assoc])
    (fun u v v' => by simp [mul_add]) (fun a u v => by simp [mul_smul_comm]))

noncomputable def sqTarget (E : EiconalAlgebra ℝ V) (w : V) : Submodule ℝ E.J :=
  Submodule.span ℝ {1 + idemOf E w} ⊔ (neg E w).map (J.ofV E)

def idemStab (E : EiconalAlgebra ℝ V) (w : V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {g | g ∈ Aut E ∧ g w = w}
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, by
    change g (h w) = w; rw [hh.2, hg.2]⟩
  one_mem' := ⟨one_mem _, rfl⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, by
    change g.symm w = w; rw [LinearEquiv.symm_apply_eq, hg.2]⟩

noncomputable def halfRep (E : EiconalAlgebra ℝ V) (w : V) :
    Representation ℝ (idemStab E w) (half E w) where
  toFun g := g.1.toLinearMap.restrict fun v hv => by
    have h := Aut.mem_half g.2.1 hv
    rwa [g.2.2] at h
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def sqRep (E : EiconalAlgebra ℝ V) (w : V) :
    Representation ℝ (idemStab E w) (half E w ⊗[ℝ] half E w) :=
  (halfRep E w).tprod (halfRep E w)

noncomputable def sqKer (E : EiconalAlgebra ℝ V) (w : V) :
    Submodule ℝ (half E w ⊗[ℝ] half E w) :=
  symTensor ℝ (half E w) ⊓ LinearMap.ker (sqMap E w)

-- assumes hE : IsCarrier E
theorem IsCarrier.spinor_square {w : V} (hw : IsIdem E w) :
    (symTensor ℝ (half E w)).map (sqMap E w) = sqTarget E w ∧
    Disjoint (Submodule.span ℝ {1 + idemOf E w}) ((neg E w).map (J.ofV E)) ∧
    (∀ (g : idemStab E w) t, sqMap E w (sqRep E w g t) = extend g.1 (sqMap E w t)) ∧
    finrank ℝ (sqTarget E w) = 1 + finrank ℝ (neg E w) ∧
    finrank ℝ (sqTarget E w) + finrank ℝ (sqKer E w) = finrank ℝ (symTensor ℝ (half E w)) ∧
    (finrank ℝ V = 26 → finrank ℝ (symTensor ℝ (half E w)) = 136 ∧
      finrank ℝ (sqTarget E w) = 10 ∧ finrank ℝ (sqKer E w) = 126)

-- assumes hE : IsCarrier E
theorem IsCarrier.square_mult_one {w : V} (hw : IsIdem E w)
    (φ : half E w ⊗[ℝ] half E w →ₗ[ℝ] ℝ) (hφ : ∀ g t, φ (sqRep E w g t) = φ t) :
    ∃ c : ℝ, ∀ t ∈ symTensor ℝ (half E w), φ t = c * E.tr (sqMap E w t)

-- assumes hE : IsCarrier E
theorem IsCarrier.square_mult_neg {w : V} (hw : IsIdem E w)
    (φ : half E w ⊗[ℝ] half E w →ₗ[ℝ] V) (hn : ∀ t, φ t ∈ neg E w)
    (hφ : ∀ g t, φ (sqRep E w g t) = g.1 (φ t)) :
    ∃ c : ℝ, ∀ t ∈ symTensor ℝ (half E w),
      φ t = c • ((sqMap E w t).im - (4⁻¹ * (sqMap E w t).re) • w)
```

```lean
-- SpinorKernel.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.irreducible_spinor (hn : 8 < finrank ℝ V) {w : V} (hw : IsIdem E w)
    (U : Submodule ℝ (half E w ⊗[ℝ] half E w)) (hU : U ≤ sqKer E w)
    (h : ∀ g, ∀ t ∈ U, sqRep E w g t ∈ U) : U = ⊥ ∨ U = sqKer E w
```

## Corollary 5.5 (Local model at a focal point)

At `x_p = (3p-1)/√6` the Peirce resolution is the splitting into the tangent, normal and radial directions.

```lean
-- Tangent.lean
-- assumes [CharZero k]
theorem tangent_idem (hB : E.B.Nondegenerate) {w : V} (hw : IsIdem E w) :
    tangent E w = half E w
```

```lean
-- PeirceAt.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.focal_model {w : V} (hw : IsIdem E w) :
    J.ofV E ((√6)⁻¹ • w) = (√6)⁻¹ • ((3 : ℝ) • idemOf E w - 1) ∧
    E.B ((√6)⁻¹ • w) ((√6)⁻¹ • w) = 1 ∧
    tangent E ((√6)⁻¹ • w) = half E w ∧
    (∀ y, y ∈ neg E w ↔ E.B ((√6)⁻¹ • w) y = 0 ∧ ∀ v ∈ tangent E ((√6)⁻¹ • w), E.B v y = 0) ∧
    (∀ v ∈ tangent E ((√6)⁻¹ • w), E.B ((√6)⁻¹ • w) v = 0)
```

## Proposition 5.6 (The Hopf quadratic)

`H_p(u) = 2ι(P₉(u∘u)) = (|x|²-|y|², 2x̄y)`, `(|x|²-|y|²)² + |2x̄y|² = (|x|²+|y|²)²`, and the map `S¹⁵ → S⁸`; the same for `δ = 1, 2, 4`.

```lean
-- Models.lean
noncomputable def hopf (x y : C) : ℝ × C := (S.n x x - S.n y y, (2 : ℝ) • S.P y x)

theorem hopf_norm (x y : C) :
    (hopf S x y).1 ^ 2 + S.n (hopf S x y).2 (hopf S x y).2 = (S.n x x + S.n y y) ^ 2

theorem hopf_sphere (hp : ∀ x, x ≠ 0 → 0 < S.n x x) [Nontrivial C] (r : ℝ) (z : C)
    (h : r ^ 2 + S.n z z = 1) :
    (∃ x y, S.n x x + S.n y y = 1 ∧ hopf S x y = (r, z)) ∧
    (r ≠ -1 → Set.BijOn Prod.fst
      {t : C × C | S.n t.1 t.1 + S.n t.2 t.2 = 1 ∧ hopf S t.1 t.2 = (r, z)}
      {x | S.n x x = (1 + r) / 2}) ∧
    (r = -1 → {t : C × C | S.n t.1 t.1 + S.n t.2 t.2 = 1 ∧ hopf S t.1 t.2 = (r, z)} =
      {t | t.1 = 0 ∧ S.n t.2 t.2 = 1})

theorem hopf_component (x y : C) :
    IsIdem (hermModel S) (2, -1, 0, 0, 0) ∧
    matJ S 1 0 0 0 0 0 = idemOf (hermModel S) (2, -1, 0, 0, 0) ∧
    matJ S 0 0 0 0 y x * matJ S 0 0 0 0 y x =
      matJ S (S.n x x + S.n y y) (S.n x x) (S.n y y) (S.P y x) 0 0 ∧
    negProj (hermModel S) (2, -1, 0, 0, 0) (matJ S 0 0 0 0 y x * matJ S 0 0 0 0 y x).im =
      (matJ S 0 (2⁻¹ * (hopf S x y).1) (-(2⁻¹ * (hopf S x y).1))
        ((2⁻¹ : ℝ) • (hopf S x y).2) 0 0).im

theorem hopf_quadratic (x y : Oct ℝ) :
    Herm3.of 0 0 0 0 (star y) x * Herm3.of 0 0 0 0 (star y) x =
      Herm3.of (Oct.form ℝ x x + Oct.form ℝ y y) (Oct.form ℝ x x) (Oct.form ℝ y y)
        (star x * y) 0 0 ∧
    Herm3.of (Oct.form ℝ x x + Oct.form ℝ y y) (Oct.form ℝ x x) (Oct.form ℝ y y)
        (star x * y) 0 0 =
      (2⁻¹ * (Oct.form ℝ x x + Oct.form ℝ y y)) • Herm3.of 2 1 1 0 0 0 +
      Herm3.of 0 (2⁻¹ * (Oct.form ℝ x x - Oct.form ℝ y y))
        (-(2⁻¹ * (Oct.form ℝ x x - Oct.form ℝ y y))) (star x * y) 0 0 ∧
    (Oct.form ℝ x x - Oct.form ℝ y y) ^ 2 +
        Oct.form ℝ ((2 : ℝ) • (star x * y)) ((2 : ℝ) • (star x * y)) =
      (Oct.form ℝ x x + Oct.form ℝ y y) ^ 2

theorem hopf_surjective (r : ℝ) (z : Oct ℝ) (h : r ^ 2 + Oct.form ℝ z z = 1) :
    ∃ x y : Oct ℝ, Oct.form ℝ x x + Oct.form ℝ y y = 1 ∧
      (Oct.form ℝ x x - Oct.form ℝ y y, (2 : ℝ) • (star x * y)) = (r, z)
```

## Proposition 6.1 (The adjoint and Jordan inversion)

`X∘X^# = N(X)1`, `(X^#)^# = N(X)X`, `X⁻¹ = X^#/N(X)`; `[X] ↦ [X^#]` is the polar map, defined outside the rank-one locus, it maps the rank-two locus into the rank-one locus, and it is an involution on `{N ≠ 0}`.

```lean
-- Adjoint.lean
def IsJordanInv (x y : E.J) : Prop := x * y = 1 ∧ x * x * y = x

def baseLocus (E : EiconalAlgebra k V) : Set (ℙ k E.J) := {p | E.sharp p.rep = 0}

def openLocus (E : EiconalAlgebra k V) : Set (ℙ k E.J) := {p | E.norm p.rep ≠ 0}

noncomputable def polarMap (E : EiconalAlgebra k V) (p : ((baseLocus E)ᶜ : Set (ℙ k E.J))) :
    ℙ k E.J :=
  Projectivization.mk k (E.sharp p.1.rep) p.2

-- assumes [NeZero (6 : k)]
theorem polarMap_involution {p : ℙ k E.J} (hp : p ∈ openLocus E) :
    ∃ h : polarMap E ⟨p, openLocus_subset hp⟩ ∈ openLocus E,
      polarMap E ⟨polarMap E ⟨p, openLocus_subset hp⟩, openLocus_subset h⟩ = p ∧
      ∀ (x y : E.J) (hx : x ≠ 0) (hy : y ≠ 0), Projectivization.mk k x hx = p →
        IsJordanInv x y → polarMap E ⟨p, openLocus_subset hp⟩ = Projectivization.mk k y hy

-- assumes [NeZero (6 : k)]
theorem polarMap_rank_two {p : ((baseLocus E)ᶜ : Set (ℙ k E.J))} (hp : p.1 ∉ openLocus E) :
    polarMap E p ∈ baseLocus E

-- assumes [NeZero (6 : k)]
theorem adjoint_inversion (E : EiconalAlgebra k V) :
    (∀ z : E.J, E.sharp z = z * z - E.tr z • z + E.quadTrace z • 1 ∧
      E.quadTrace z = 2⁻¹ * (E.tr z ^ 2 - E.traceForm z z) ∧
      z * E.sharp z = E.norm z • 1 ∧ E.sharp (E.sharp z) = E.norm z • z ∧
      (E.norm z ≠ 0 → ∀ y, IsJordanInv z y ↔ y = (E.norm z)⁻¹ • E.sharp z)) ∧
    (∀ (x y : E.J) (t : k), E.norm (x + t • y) = E.norm x + t * E.traceForm (E.sharp x) y +
      t ^ 2 * E.traceForm (E.sharp y) x + t ^ 3 * E.norm y) ∧
    (∀ p : ((baseLocus E)ᶜ : Set (ℙ k E.J)), p.1 ∉ openLocus E → polarMap E p ∈ baseLocus E) ∧
    ∀ (p : ℙ k E.J) (hp : p ∈ openLocus E), ∃ h : polarMap E ⟨p, openLocus_subset hp⟩ ∈ openLocus E,
      polarMap E ⟨polarMap E ⟨p, openLocus_subset hp⟩, openLocus_subset h⟩ = p
```

## Lemma 7.1 (Metric-cubic recognition)

A positive definite metric cubic that satisfies the Cartan–Münzner equations and is one of Cartan's cubics has a simple Euclidean Jordan algebra of rank three as its unitization; in dimension 27 it is `H₃(𝕆)`.

```lean
-- Recognition.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.exists_model (hn : finrank ℝ V = 26) : ∃ G : VO ≃ₗ[ℝ] V,
    (∀ x y, E.B (G x) (G y) = carrierO.B x y) ∧
      ∀ x y, G (carrierO.mul x y) = E.mul (G x) (G y)

-- assumes hE : IsCarrier E
theorem IsCarrier.herm3 (hn : finrank ℝ V = 26) : Nonempty (JordanEquiv ℝ E.J (Herm3 ℝ))

theorem metric_cubic_recognition [FiniteDimensional ℝ V] (q : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, q x y = q y x) (hp : ∀ x, x ≠ 0 → 0 < q x x) (d : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : ∀ x y z, d x y z = d y x z) (h2 : ∀ x y z, d x y z = d x z y)
    (m : V →ₗ[ℝ] V →ₗ[ℝ] V) (hm : ∀ x y z, q (m x y) z = d x y z)
    (heik : ∀ x, q (m x x) (m x x) = 1 / 6 * q x x ^ 2) (hharm : ∀ x, trace ℝ V (m x) = 0)
    (hd : 3 ≤ finrank ℝ V) :
    ∃ E : EiconalAlgebra ℝ V, E.B = q ∧ E.mul = m ∧ IsCarrier E ∧
      (∀ (a b : ℝ) (x y : V), (a • (1 : E.J) + J.ofV E x) * (b • (1 : E.J) + J.ofV E y) =
        (a * b + 1 / 3 * q x y) • (1 : E.J) + J.ofV E (a • y + b • x + m x y)) ∧
      IsCommJordan E.J ∧ IsSimpleRing E.J ∧ genericDegree ℝ E.J = 3 ∧
      (∀ z : E.J, z ≠ 0 → 0 < E.tr (z * z)) ∧
      (∀ x y z : E.J, E.tr (x * y * z) = E.tr (x * (y * z))) ∧
      finrank ℝ E.J ∈ ({6, 9, 15, 27} : Finset ℕ) ∧
      (finrank ℝ E.J = 27 → Nonempty (JordanEquiv ℝ E.J (Herm3 ℝ)))
```

## Theorem 7.2 (Reconstruction of the Jordan envelope)

(i) invariance, and `d` determines `*`; (ii) (22); (iii) `d(x,x,x) = 3N(x)`, `d_N = 2d`; (iv) `Stab_{O(V,q)}(d) = Aut(J)`; for every `𝔸`.

```lean
-- Carrier.lean
def tensorStab (E : EiconalAlgebra k V) : Subgroup (V ≃ₗ[k] V) where
  carrier := {g | (∀ x y, E.B (g x) (g y) = E.B x y) ∧
    ∀ x y z, E.c (g x) (g y) (g z) = E.c x y z}
  mul_mem' {g h} hg hh := ⟨fun x y => (hg.1 _ _).trans (hh.1 _ _),
    fun x y z => (hg.2 _ _ _).trans (hh.2 _ _ _)⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  inv_mem' {g} hg := ⟨fun x y => by
      conv_rhs => rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, hg.1]
      rfl,
    fun x y z => by
      conv_rhs => rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, ← g.apply_symm_apply z, hg.2]
      rfl⟩
```

```lean
-- Reconstruction.lean
theorem mul_unique (hB : E.B.Nondegenerate) (m : V → V → V)
    (h : ∀ x y z, E.B (m x y) z = E.c x y z) : ∀ x y, m x y = E.mul x y

theorem tensorStab_eq (hB : E.B.Nondegenerate) : tensorStab E = Aut E

-- assumes hE : IsCarrier E
theorem IsCarrier.stabilizer : ∃ φ : tensorStab E ≃* JAut E,
    ∀ (g : tensorStab E) (a : ℝ) (x : V),
      (φ g).1 (a • (1 : E.J) + J.ofV E x) = a • (1 : E.J) + J.ofV E (g.1 x)

-- assumes hE : IsCarrier E
theorem IsCarrier.reconstruction :
    (∀ φ ∈ JAut E, ∃ g : V ≃ₗ[ℝ] V, (∀ x, φ (J.ofV E x) = J.ofV E (g x)) ∧
      (∀ x y, E.B (g x) (g y) = E.B x y) ∧ (∀ x y, g (E.mul x y) = E.mul (g x) (g y)) ∧
      ∀ x y z, E.c (g x) (g y) (g z) = E.c x y z) ∧
    (∀ m : V → V → V, (∀ x y z, E.B (m x y) z = E.c x y z) → ∀ x y, m x y = E.mul x y) ∧
    (∀ (a b : ℝ) (x y : V), (a • (1 : E.J) + J.ofV E x) * (b • (1 : E.J) + J.ofV E y) =
      (a * b + 1 / 3 * E.B x y) • (1 : E.J) + J.ofV E (a • y + b • x + E.mul x y)) ∧
    (∀ x, E.c x x x = 3 * E.norm (J.ofV E x)) ∧
    (∀ F : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x y z, F x y z = F y x z) →
      (∀ x y z, F x y z = F x z y) → (∀ x, F x x x = 6 * E.norm (J.ofV E x)) →
        ∀ x y z, F x y z = 2 * E.c x y z) ∧
    ∃ φ : tensorStab E ≃* JAut E, ∀ (g : tensorStab E) (a : ℝ) (x : V),
      (φ g).1 (a • (1 : E.J) + J.ofV E x) = a • (1 : E.J) + J.ofV E (g.1 x)
```

## Proposition 7.3 (Invariants of the 26)

Restriction to the diagonal of a frame is an isomorphism `ℝ[V]^{F₄} ≅ ℝ[λ₁,λ₂,λ₃]^{S₃}/(λ₁+λ₂+λ₃) = ℝ[e₂,e₃]`; `(Sym³V*)^{F₄} = ℝd`; no invariant of degree 1.

```lean
-- InvariantRing.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.inv_linear (φ : V →ₗ[ℝ] ℝ) (h : ∀ g ∈ Aut E, ∀ x, φ (g x) = φ x) : φ = 0

-- assumes hE : IsCarrier E
theorem IsCarrier.inv_bilinear (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ g ∈ Aut E, ∀ x y, F (g x) (g y) = F x y) : ∃ t : ℝ, F = t • E.B

-- assumes hE : IsCarrier E
theorem IsCarrier.inv_trilinear (F : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : ∀ x y z, F x y z = F y x z) (h2 : ∀ x y z, F x y z = F x z y)
    (h : ∀ g ∈ Aut E, ∀ x y z, F (g x) (g y) (g z) = F x y z) : ∃ t : ℝ, F = t • E.cTri

def autSym3 (E : EiconalAlgebra ℝ V) : Submodule ℝ E.Tri where
  carrier := {F | (∀ x y z, F x y z = F y x z) ∧ (∀ x y z, F x y z = F x z y) ∧
    ∀ g ∈ Aut E, ∀ x y z, F (g x) (g y) (g z) = F x y z}
  add_mem' {F G} hF hG := ⟨fun x y z => by
      simp only [LinearMap.add_apply]; rw [hF.1, hG.1],
    fun x y z => by simp only [LinearMap.add_apply]; rw [hF.2.1, hG.2.1],
    fun g hg x y z => by simp only [LinearMap.add_apply]; rw [hF.2.2 g hg, hG.2.2 g hg]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  smul_mem' a F hF := ⟨fun x y z => by simp only [LinearMap.smul_apply]; rw [hF.1],
    fun x y z => by simp only [LinearMap.smul_apply]; rw [hF.2.1],
    fun g hg x y z => by simp only [LinearMap.smul_apply]; rw [hF.2.2 g hg]⟩

-- assumes hE : IsCarrier E
theorem IsCarrier.finrank_autSym3 : finrank ℝ (autSym3 E) = 1 ∧
    autSym3 E = Submodule.span ℝ {E.cTri}

noncomputable def invRing (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) :
    Subalgebra ℝ (MvPolynomial ι ℝ) where
  carrier := {p | ∀ g ∈ Aut E, ∀ x, ev b (g x) p = ev b x p}
  mul_mem' hp hq g hg x := by rw [map_mul, map_mul, hp g hg, hq g hg]
  add_mem' hp hq g hg x := by rw [map_add, map_add, hp g hg, hq g hg]
  algebraMap_mem' a g _ x := by rw [AlgHom.commutes, AlgHom.commutes]

noncomputable def ePoly (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) : MvPolynomial ι ℝ :=
  MvPolynomial.C (-(1 / 2)) * formPoly E b

-- assumes hE : IsCarrier E
theorem IsCarrier.invariant_restriction [Finite ι] (f : Frame E) :
    ∃ Θ : invRing E b ≃ₐ[ℝ] (symmetricSubalgebra (Fin 3) ℝ ⧸
        (Ideal.span {symOne} : Ideal (symmetricSubalgebra (Fin 3) ℝ))),
      ∀ p q, Θ p = Ideal.Quotient.mk _ q ↔
        ∀ r s t : ℝ, r + s + t = 0 → ev b (diag f r s t) p.1 = eval ![r, s, t] q.1

-- assumes hE : IsCarrier E
theorem IsCarrier.invariant_generators :
    ∃ Ξ : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] invRing E b,
      (∀ x, ev b x (Ξ (X 0)).1 = -(1 / 2) * E.B x x) ∧
      (∀ x, ev b x (Ξ (X 1)).1 = E.norm (J.ofV E x)) ∧
      (Ξ (X 0)).1.IsHomogeneous 2 ∧ (Ξ (X 1)).1.IsHomogeneous 3 ∧
      ∀ G, (Ξ G).1 = aeval ![ePoly E b, cubicPoly E b] G
```

## Theorem 7.4 (The curvature envelope)

`𝔨 = span D_{x,z} = Der(J)`; the bracket (23) makes `𝔨 ⊕ V` a Lie algebra isomorphic to `str₀(J)`; this is its Cartan decomposition; (24) `R(x,z)y = -D_{x,z}y = A(x,y,z)`; for `H₃(𝕆)` the dimensions are `52 + 26 = 78`.

```lean
-- Envelope.lean
def extDer (E : EiconalAlgebra ℝ V) (A : Module.End ℝ V) : Module.End ℝ E.J :=
  J.ofV E ∘ₗ A ∘ₗ J.imL E

-- assumes hE : IsCarrier E
theorem IsCarrier.span_delta :
    Submodule.span ℝ (Set.range fun p : V × V => E.delta p.1 p.2) = E.kerDefect.toSubmodule

def Env {E : EiconalAlgebra ℝ V} (_ : IsCarrier E) : Type _ := E.kerDefect × V

-- assumes hE : IsCarrier E
lemma Env.lie_def (A B : E.kerDefect) (x y : V) : ⁅(mk A x : Env hE), (mk B y : Env hE)⁆ =
    mk (⁅A, B⁆ + ⟨E.delta x y, delta_mem_kerDefect hE.nondeg x y⟩)
      ((A : Module.End ℝ V) y - (B : Module.End ℝ V) x)

def Env.toEnd (hE : IsCarrier E) : Env hE →ₗ[ℝ] Module.End ℝ E.J where
  toFun p := extDer E p.der + mulV E p.vec
  map_add' p q := by
    ext z
    · simp [extDer]
    · simp [extDer]; abel
  map_smul' a p := by
    ext z <;> simp [extDer]

-- assumes hE : IsCarrier E
theorem Env.toEnd_lie (p q : Env hE) : ⁅toEnd hE p, toEnd hE q⁆ = toEnd hE ⁅p, q⁆

def Env.equivStrz (hE : IsCarrier E) : Env hE ≃ₗ⁅ℝ⁆ strz E :=
  LieEquiv.ofBijective
    { toFun := fun p => ⟨toEnd hE p, toEnd_mem p⟩
      map_add' := fun p q => Subtype.ext (map_add _ p q)
      map_smul' := fun a p => Subtype.ext (map_smul _ a p)
      map_lie' := fun {p q} => Subtype.ext (toEnd_lie p q).symm }
    ⟨fun p q h => toEnd_injective (congrArg Subtype.val h), fun X => by
      obtain ⟨p, hp⟩ := exists_toEnd (hE := hE) X.2
      exact ⟨p, Subtype.ext hp⟩⟩

-- assumes hE : IsCarrier E
theorem Env.equivStrz_apply (A : E.kerDefect) (x : V) (z : E.J) :
    (equivStrz hE (mk A x) : Module.End ℝ E.J) z =
      J.ofV E ((A : Module.End ℝ V) z.im) + J.ofV E x * z

theorem Env.finrank_eq (hE : IsCarrier E) :
    finrank ℝ (Env hE) = finrank ℝ E.kerDefect + finrank ℝ V ∧
      finrank ℝ (strz E) = finrank ℝ (Env hE) ∧
      (finrank ℝ V = 5 → finrank ℝ (Env hE) = 8) ∧ (finrank ℝ V = 8 → finrank ℝ (Env hE) = 16) ∧
      (finrank ℝ V = 14 → finrank ℝ (Env hE) = 35) ∧
      (finrank ℝ V = 26 → finrank ℝ (Env hE) = 78)

def Env.theta (hE : IsCarrier E) : Env hE ≃ₗ⁅ℝ⁆ Env hE where
  toFun p := mk p.der (-p.vec)
  map_add' p q := Env.ext rfl (by simp; abel)
  map_smul' a p := Env.ext rfl (by simp)
  map_lie' {p q} := by
    refine Env.ext (Subtype.ext ?_) ?_
    · rw [der_mk, der_lie, der_lie]
      simp only [der_mk, vec_mk]
      congr 1
      ext z
      simp [delta_apply]
    · rw [vec_mk, vec_lie, vec_lie]
      simp only [der_mk, vec_mk, map_neg]
      abel
  invFun p := mk p.der (-p.vec)
  left_inv p := Env.ext rfl (by simp)
  right_inv p := Env.ext rfl (by simp)

def Env.pform (hE : IsCarrier E) : LinearMap.BilinForm ℝ (Env hE) :=
  LinearMap.mk₂ ℝ (fun p q => trace ℝ E.J (toEnd hE p * -toEnd hE (theta hE q)))
    (fun p p' q => by rw [map_add, add_mul, map_add]) (fun a p q => by
      rw [map_smul, smul_mul_assoc, map_smul])
    (fun p q q' => by rw [map_add, map_add, neg_add, mul_add, map_add]) (fun a p q => by
      rw [map_smul, map_smul, ← smul_neg, mul_smul_comm, map_smul])

theorem Env.cartan (hE : IsCarrier E) :
    (∀ p, theta hE (theta hE p) = p) ∧ (∀ p, theta hE p = p ↔ p.vec = 0) ∧
      (∀ p, theta hE p = -p ↔ p.der = 0) ∧
      ∀ p : Env hE, p ≠ 0 → killingForm ℝ (Env hE) p (theta hE p) < 0

theorem Env.isKilling (hE : IsCarrier E) : LieAlgebra.IsKilling ℝ (Env hE)

theorem Env.curvature (hE : IsCarrier E) (x y z : V) :
    -⁅⁅(mk 0 x : Env hE), (mk 0 z : Env hE)⁆, (mk 0 y : Env hE)⁆ = mk 0 (-E.delta x z y) ∧
      J.ofV E (-E.delta x z y) =
        (J.ofV E x * J.ofV E y) * J.ofV E z - J.ofV E x * (J.ofV E y * J.ofV E z)
```

## Proposition 7.5 (Symmetric and antisymmetric channels)

`q`, `*`, `D` are the low projections in `Sym²V = 1 ⊕ 26 ⊕ 324`, `Λ²V = 52 ⊕ 273`; the associator is alternating in `(x,z)` and its symmetrization vanishes. The modules 324 and 273 are irreducible. The **52** is irreducible.

```lean
-- Channels.lean
-- assumes hE : IsCarrier E
def curv : ⋀[ℝ]^2 V →ₗ[ℝ] E.kerDefect := curvSo hE ∘ₗ (extEquiv hE).toLinearMap

-- assumes hE : IsCarrier E
theorem curv_ext2 (x z : V) :
    curv hE (ext2 x z) = ⟨E.delta x z, delta_mem_kerDefect hE.nondeg x z⟩

def symProj : symTensor ℝ V →ₗ[ℝ] ℝ × V :=
  ((TensorProduct.lift E.B).prod (TensorProduct.lift E.mul)).domRestrict (symTensor ℝ V)

-- assumes hE : IsCarrier E
theorem IsCarrier.channels_symmetric :
    Function.Surjective (symProj E) ∧
      (∀ g ∈ Aut E, ∀ t : V ⊗[ℝ] V,
        TensorProduct.lift E.B (TensorProduct.map g.toLinearMap g.toLinearMap t) =
            TensorProduct.lift E.B t ∧
          TensorProduct.lift E.mul (TensorProduct.map g.toLinearMap g.toLinearMap t) =
            g (TensorProduct.lift E.mul t)) ∧
      finrank ℝ (symTensor ℝ V) = 1 + finrank ℝ V + finrank ℝ (LinearMap.ker (symProj E)) ∧
      (finrank ℝ V = 26 → finrank ℝ (symTensor ℝ V) = 351 ∧
        finrank ℝ (LinearMap.ker (symProj E)) = 324)

-- assumes hE : IsCarrier E
theorem IsCarrier.channels_antisymmetric :
    Function.Surjective (curv hE) ∧
      (∀ g ∈ Aut E, ∀ t, (curv hE (exteriorPower.map 2 g.toLinearMap t) : Module.End ℝ V) =
        conjRep V g (curv hE t : Module.End ℝ V)) ∧
      LinearMap.ker (curvSo hE) = E.pair.orthogonal E.kerSo ∧
      IsCompl E.kerSo (LinearMap.ker (curvSo hE)) ∧
      finrank ℝ (LinearMap.ker (curv hE)) = finrank ℝ (LinearMap.ker (curvSo hE)) ∧
      (finrank ℝ V = 26 → finrank ℝ (⋀[ℝ]^2 V) = 325 ∧ finrank ℝ E.kerDefect = 52 ∧
        finrank ℝ (LinearMap.ker (curv hE)) = 273)

theorem associator (x y z : E.J) (u v w : V) :
    let A : E.J → E.J → E.J → E.J := fun x y z => (x * y) * z - x * (y * z)
    A (J.ofV E u) (J.ofV E v) (J.ofV E w) = J.ofV E (-E.delta u w v) ∧
      A z y x = -A x y z ∧ A x y x = 0 ∧ A x y z + A y z x + A z x y = 0 ∧
      A x y z + A y z x + A z x y + A x z y + A z y x + A y x z = 0
```

```lean
-- Irreducible.lean
def symKer : Submodule ℝ (V ⊗[ℝ] V) :=
  symTensor ℝ V ⊓
    (LinearMap.ker (TensorProduct.lift E.B) ⊓ LinearMap.ker (TensorProduct.lift E.mul))

lemma symKer_eq : symKer E = (LinearMap.ker (symProj E)).map (symTensor ℝ V).subtype

-- assumes hE : IsCarrier E
theorem IsCarrier.irreducible_sym (U : Submodule ℝ (V ⊗[ℝ] V)) (hU : U ≤ symKer E)
    (h : ∀ g ∈ Aut E, ∀ t ∈ U, TensorProduct.map g.toLinearMap g.toLinearMap t ∈ U) :
    U = ⊥ ∨ U = symKer E

-- assumes hE : IsCarrier E
theorem IsCarrier.irreducible_ext (hn : finrank ℝ V ≠ 8) (U : Submodule ℝ (⋀[ℝ]^2 V))
    (hU : U ≤ LinearMap.ker (curv hE))
    (h : ∀ g ∈ Aut E, ∀ t ∈ U, exteriorPower.map 2 g.toLinearMap t ∈ U) :
    U = ⊥ ∨ U = LinearMap.ker (curv hE)
```

```lean
-- AdjointModule.lean
def derRep : Representation ℝ (Aut E) E.kerDefect where
  toFun g := LinearMap.restrict (conjRep V g.1) (p := E.kerDefect.toSubmodule)
    (q := E.kerDefect.toSubmodule) fun _ hA => conj_mem_der g.2 hA
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

-- assumes hE : IsCarrier E
theorem IsCarrier.irreducible_der (hn : finrank ℝ V = 26) (U : Submodule ℝ E.kerDefect)
    (h : ∀ g : Aut E, ∀ A ∈ U, derRep E g A ∈ U) : U = ⊥ ∨ U = ⊤

-- assumes hE : IsCarrier E
theorem IsCarrier.schur_der (hn : finrank ℝ V = 26) (T : Module.End ℝ E.kerDefect)
    (h : ∀ g : Aut E, g.1 ∈ reflGroup E → ∀ A, T (derRep E g A) = derRep E g (T A)) :
    ∃ r : ℝ, ∀ A, T A = r • A
```

```lean
-- DerSimple.lean
-- assumes hE : IsCarrier E; hn : Module.finrank ℝ V = 26
theorem IsCarrier.der_simple : LieAlgebra.IsSimple ℝ E.kerDefect
```

## Lemma 7.6 (Orthogonal marking lemma)

`𝔰𝔬(W) = 𝔤 ⊕ 𝔪` for the stabilizer `G` of a tensor `t`: `𝔪 ≅ T_t(SO(W)·t)`, and `ker P ≅ 𝔪` for an equivariant `P : 𝔰𝔬(W) → 𝔤` that is an isomorphism on `𝔤`.

```lean
-- Markings.lean
theorem marking_linear {Γ M N : Type*} [Group Γ] [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (ρ : Representation ℝ Γ M) (σ : Representation ℝ Γ N) (φ : M →ₗ[ℝ] N)
    (hφ : ∀ g A, φ (ρ g A) = σ g (φ A)) (𝔪 : Submodule ℝ M) (h𝔪 : ∀ g, ∀ A ∈ 𝔪, ρ g A ∈ 𝔪)
    (hc : IsCompl (LinearMap.ker φ) 𝔪) (P : M →ₗ[ℝ] M) (hP : ∀ A, φ (P A) = 0)
    (hP1 : ∀ A, φ A = 0 → P A = 0 → A = 0) (hP2 : ∀ B, φ B = 0 → ∃ A, φ A = 0 ∧ P A = B)
    (hP3 : ∀ g A, P (ρ g A) = ρ g (P A)) :
    (∀ g, ∀ A ∈ LinearMap.ker P, ρ g A ∈ LinearMap.ker P) ∧
    (∃ e : 𝔪 ≃ₗ[ℝ] LinearMap.range φ, (∀ A, (e A : N) = φ A) ∧
      ∀ (g : Γ) (A B : 𝔪), (B : M) = ρ g A → (e B : N) = σ g (e A)) ∧
    ∃ e : LinearMap.ker P ≃ₗ[ℝ] 𝔪, (∀ A, φ (e A) = φ A) ∧
      ∀ (g : Γ) (A B : LinearMap.ker P), (B : M) = ρ g A → (e B : M) = ρ g (e A)

def tensorRep (W ι : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype ι] :
    Representation ℝ (W ≃ₗᵢ[ℝ] W) (ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) where
  toFun g :=
    { toFun := fun t => t.compContinuousLinearMap fun _ =>
        (g⁻¹ : W ≃ₗᵢ[ℝ] W).toContinuousLinearEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' g h := by
    refine LinearMap.ext fun t => ContinuousMultilinearMap.ext fun v => ?_
    change t (fun i => (g * h)⁻¹ (v i)) = t (fun i => h⁻¹ (g⁻¹ (v i)))
    rw [mul_inv_rev]; rfl

def tensorDer (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) :
    (W →L[ℝ] W) →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ where
  toFun A := -∑ i, t.compContinuousLinearMap (Function.update (fun _ => .id ℝ W) i A)
  map_add' A B := by
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ContinuousMultilinearMap.ext fun v => ?_
    rw [add_apply, comp_update, comp_update, comp_update, add_apply,
      t.map_update_add]
  map_smul' a A := by
    rw [RingHom.id_apply, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ContinuousMultilinearMap.ext fun v => ?_
    rw [smul_apply, comp_update, comp_update, smul_apply,
      t.map_update_smul]

def stabLie (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) : Set (W →L[ℝ] W) :=
  {A | A ∈ skewOp W ∧ ∀ s : ℝ, ∃ g ∈ soStab t, ∀ x, g x = exp (s • A) x}

-- assumes [FiniteDimensional ℝ W]
theorem mem_stabLie (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) (A : W →L[ℝ] W) :
    A ∈ stabLie t ↔ A ∈ skewOp W ∧ tensorDer t A = 0

-- assumes [FiniteDimensional ℝ W]
theorem orthogonal_marking (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) :
    IsCompl (LinearMap.ker (orbitDer t)) (markCompl t) ∧
    (∃ e : markCompl t ≃ₗ[ℝ] LinearMap.range (orbitDer t),
      (∀ A, (e A : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) = tensorDer t A.1) ∧
      ∀ g ∈ soStab t, ∀ A B : markCompl t, (B : skewOp W) = skewRep W g A →
        (e B : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) = tensorRep W ι g (e A)) ∧
    ∀ P : skewOp W →ₗ[ℝ] skewOp W, (∀ A, (P A).1 ∈ stabLie t) →
      (∀ A : skewOp W, A.1 ∈ stabLie t → P A = 0 → A = 0) →
      (∀ B : skewOp W, B.1 ∈ stabLie t → ∃ A : skewOp W, A.1 ∈ stabLie t ∧ P A = B) →
      (∀ g ∈ soStab t, ∀ A, P (skewRep W g A) = skewRep W g (P A)) →
      (∀ g ∈ soStab t, ∀ A ∈ LinearMap.ker P, skewRep W g A ∈ LinearMap.ker P) ∧
      ∃ e : LinearMap.ker P ≃ₗ[ℝ] markCompl t,
        (∀ A, tensorDer t (e A).1 = tensorDer t A.1) ∧
        ∀ g ∈ soStab t, ∀ A B : LinearMap.ker P, (B : skewOp W) = skewRep W g A →
          (e B : skewOp W) = skewRep W g (e A)
```

## Lemma 7.7 (Preserving the focal set preserves the cubic)

If `g ∈ O(V,q)` maps `Φ⁻¹(1) ∩ S(V)` onto itself, then `Φ∘g = Φ`, `g·d = d` and `g ∈ F₄`.

```lean
-- Reconstruction.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.focal_set (g : V ≃ₗ[ℝ] V) (hg : ∀ x y, E.B (g x) (g y) = E.B x y)
    (h : ∀ x, E.B x x = 1 → cartan E x = 1 → cartan E (g x) = 1) :
    (∀ x, cartan E (g x) = cartan E x) ∧ (∀ x y z, E.c (g x) (g y) (g z) = E.c x y z) ∧
      ∃ φ ∈ JAut E, ∀ (a : ℝ) (x : V),
        φ (a • (1 : E.J) + J.ofV E x) = a • (1 : E.J) + J.ofV E (g x)
```

## Theorem 7.8 (The 273 in curvature, markings, and focal geometry), without the Jacobi operator

`ker D ≅ 𝔰𝔬(26)/𝔣₄ ≅ T_d(O(26)·d)`, equivariantly, of dimension 273 and irreducible, and the exact sequences (27). The normal parts of the ambient Killing fields along the focal manifold form a space isomorphic to `𝔰𝔬(26)/𝔣₄`.

```lean
-- Channels.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.two_seventy_three :
    (∃ e₁ : LinearMap.ker (curv hE) ≃ₗ[ℝ] E.so ⧸ E.kerSo,
      ∃ e₂ : (E.so ⧸ E.kerSo) ≃ₗ[ℝ] LinearMap.range E.DcSo,
        (∀ t, e₁ t = E.kerSo.mkQ (extEquiv hE t.1)) ∧
          ∀ X, (e₂ (E.kerSo.mkQ X) : E.Tri) = E.DcSo X) ∧
      (∀ (g : V ≃ₗ[ℝ] V) (hg : g ∈ Aut E),
        (∀ t, extEquiv hE (exteriorPower.map 2 g.toLinearMap t) =
          soRep E ⟨g, aut_le_orth hg⟩ (extEquiv hE t)) ∧
        (∀ t, (curv hE (exteriorPower.map 2 g.toLinearMap t) : Module.End ℝ V) =
          conjRep V g (curv hE t : Module.End ℝ V)) ∧
        ∀ X, E.DcSo (soRep E ⟨g, aut_le_orth hg⟩ X) = triRep E g (E.DcSo X)) ∧
      (finrank ℝ V = 26 → finrank ℝ (LinearMap.ker (curv hE)) = 273 ∧
        finrank ℝ (E.so ⧸ E.kerSo) = 273 ∧ finrank ℝ (LinearMap.range E.DcSo) = 273)

theorem IsCarrier.crossed_sequences :
    Function.Surjective (curv hE) ∧
      (∀ X : E.so, E.DcSo X = 0 ↔ (X : Module.End ℝ V) ∈ E.kerDefect) ∧
      LinearMap.ker (curvSo hE) = E.pair.orthogonal E.kerSo ∧
      (haveI := hE.finite
       finrank ℝ V = 26 → (∀ X ∈ E.kerSo, DstarD hE.nondeg X = 0) ∧
        ∀ X ∈ LinearMap.ker (curvSo hE), DstarD hE.nondeg X = (18 : ℝ) • X)
```

```lean
-- Irreducible.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.irreducible_ext (hn : finrank ℝ V ≠ 8) (U : Submodule ℝ (⋀[ℝ]^2 V))
    (hU : U ≤ LinearMap.ker (curv hE))
    (h : ∀ g ∈ Aut E, ∀ t ∈ U, exteriorPower.map 2 g.toLinearMap t ∈ U) :
    U = ⊥ ∨ U = LinearMap.ker (curv hE)

-- assumes hE : IsCarrier E
theorem IsCarrier.irreducible_tangent (hn : finrank ℝ V ≠ 8) (U : Submodule ℝ E.Tri)
    (hU : U ≤ LinearMap.range E.DcSo) (h : ∀ g ∈ Aut E, ∀ F ∈ U, triRep E g F ∈ U) :
    U = ⊥ ∨ U = LinearMap.range E.DcSo
```

```lean
-- NormalFields.lean
def normalField : E.so →ₗ[ℝ] ({w : V // IsIdem E w} → V) where
  toFun A w := negProj E w ((A : Module.End ℝ V) w)
  map_add' A B := funext fun w => by
    change negProj E w ((A : Module.End ℝ V) w + (B : Module.End ℝ V) w) = _
    rw [map_add]; rfl
  map_smul' r A := funext fun w => by
    change negProj E w (r • (A : Module.End ℝ V) w) = _
    rw [map_smul]; rfl

-- assumes hE : IsCarrier E
theorem IsCarrier.normal_fields :
    (∀ (A : E.so) (w : {w : V // IsIdem E w}), normalField E A w ∈ neg E (w : V) ∧
      (A : Module.End ℝ V) w - normalField E A w ∈ half E (w : V)) ∧
    (∀ (g : V ≃ₗ[ℝ] V) (hg : g ∈ Aut E) (A A' : E.so),
      (∀ x, (A' : Module.End ℝ V) (g x) = g ((A : Module.End ℝ V) x)) → ∀ w : {w : V // IsIdem E w},
        normalField E A' ⟨g w, Aut.isIdem hg w.2⟩ = g (normalField E A w)) ∧
    LinearMap.ker (normalField E) = E.kerSo ∧
    finrank ℝ (LinearMap.range (normalField E)) = finrank ℝ (E.so ⧸ E.kerSo)
```

## Corollary 7.9 (The ladder), the algebraic columns

`dim V = 5, 8, 14, 26`, `dim 𝔰𝔬(V) = 10, 28, 91, 325`, `dim Der(J) = 3, 8, 21, 52`, difference `7, 20, 70, 273`. A Killing field that is tangent to the focal manifold is in `Der(J)`.

```lean
-- Channels.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.ladder :
    (finrank ℝ V = 5 ∨ finrank ℝ V = 8 ∨ finrank ℝ V = 14 ∨ finrank ℝ V = 26) ∧
      finrank ℝ (LinearMap.range E.DcSo) = finrank ℝ (E.so ⧸ E.kerSo) ∧
      (finrank ℝ V = 5 → finrank ℝ E.so = 10 ∧ finrank ℝ E.kerDefect = 3 ∧
        finrank ℝ (E.so ⧸ E.kerSo) = 7) ∧
      (finrank ℝ V = 8 → finrank ℝ E.so = 28 ∧ finrank ℝ E.kerDefect = 8 ∧
        finrank ℝ (E.so ⧸ E.kerSo) = 20) ∧
      (finrank ℝ V = 14 → finrank ℝ E.so = 91 ∧ finrank ℝ E.kerDefect = 21 ∧
        finrank ℝ (E.so ⧸ E.kerSo) = 70) ∧
      (finrank ℝ V = 26 → finrank ℝ E.so = 325 ∧ finrank ℝ E.kerDefect = 52 ∧
        finrank ℝ (E.so ⧸ E.kerSo) = 273)
```

```lean
-- NormalFields.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.der_of_tangent {A : Module.End ℝ V} (hA : A ∈ E.so)
    (h : ∀ w, IsIdem E w → A w ∈ half E w) : A ∈ E.kerDefect
```

## Proposition 8.1 (The cubic primary)

`W_d` is a Virasoro primary of conformal weight 3 and invariant under `F₄`.

```lean
-- Fock.lean
abbrev Fock (ι k : Type*) [Field k] : Type _ := MvPolynomial (ι × ℕ) k

def mode (b : Basis ι k W) (n : ℤ) : W →ₗ[k] Module.End k (Fock ι k) :=
  b.constr k fun i => genMode k i n

-- assumes hb : ∀ (i j : ι), (q (b i)) (b j) = if i = j then 1 else 0
theorem mode_comm (m n : ℤ) (x y : W) (p : Fock ι k) :
    mode b m x (mode b n y p) = mode b n y (mode b m x p) +
      (if m + n = 0 then (m : k) * q x y else 0) • p

def dil (ι k : Type*) [Field k] (n : ℤ) : Derivation k (Fock ι k) (Fock ι k) :=
  mkDerivation k fun v => if n ≤ v.2 then ((v.2 : k) + 1) • X (v.1, ((v.2 : ℤ) - n).toNat) else 0

def quad (n : ℤ) : Module.End k (Fock ι k) :=
  (2 : k)⁻¹ • ∑ j ∈ sameSign n, ∑ i, mode b j (b i) ∘ₗ mode b (n - j) (b i)

def vir (n : ℤ) : Module.End k (Fock ι k) := (dil ι k n).toLinearMap + quad b n

theorem vir_vac {n : ℤ} (hn : -1 ≤ n) : vir b n (1 : Fock ι k) = 0

-- assumes [CharZero k]; hb : ∀ (i j : ι), (q (b i)) (b j) = if i = j then 1 else 0
theorem vir_comm (n m : ℤ) (x : W) (p : Fock ι k) :
    vir b n (mode b m x p) = mode b m x (vir b n p) - (m : k) • mode b (m + n) x p
```

```lean
-- CubicPrimary.lean
def cubicState (E : EiconalAlgebra k V) (b : Basis ι k V) : Fock ι k :=
  (6 : k)⁻¹ • ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) •
    mode b (-1) (b i) (mode b (-1) (b j) (mode b (-1) (b l) 1))

-- assumes [CharZero k]; hb : ∀ (i j : ι), (E.B (b i)) (b j) = if i = j then 1 else 0
theorem cubic_primary [FiniteDimensional k V] (h0 : ∀ x, LinearMap.trace k V (E.L x) = 0) :
    vir b 0 (cubicState E b) = (3 : k) • cubicState E b ∧
      (∀ n : ℤ, 1 ≤ n → vir b n (cubicState E b) = 0) ∧
      (∀ g ∈ Aut E, fockMap b g.toLinearMap (cubicState E b) = cubicState E b) ∧
      vir b 2 (conformalVector b) = ((finrank k V : k) / 2) • 1
```

## Proposition 8.2 (Operator products recover q and *)

`a_{x(1)}a_y = q(x,y)|0⟩`, `a_{y(1)}(a_{x(1)}W_d) = a_{x*y}`; so `W_d` determines `*`.

```lean
-- CubicPrimary.lean
-- assumes [CharZero k]; hb : ∀ (i j : ι), (E.B (b i)) (b j) = if i = j then 1 else 0
theorem operator_products :
    (∀ x y, mode b 1 x (mode b (-1) y (1 : Fock ι k)) = E.B x y • 1) ∧
      (∀ x y, mode b 1 y (mode b 1 x (cubicState E b)) = mode b (-1) (E.mul x y) 1) ∧
      ∀ E' : EiconalAlgebra k V, E'.B = E.B → cubicState E' b = cubicState E b →
        E'.mul = E.mul
```

## Proposition 8.3 (Tensor stabilizer at the chiral level)

The automorphisms that fix `ω` are `O(V_ℂ,q)`, and the stabilizer of `W_d` in `O(V_ℂ,q)` is `F₄(ℂ)`.

```lean
-- CubicPrimary.lean
def conformalVector : Fock ι k := (2 : k)⁻¹ • ∑ i, mode b (-1) (b i) (mode b (-1) (b i) 1)

-- assumes [CharZero k]; hb : ∀ (i j : ι), (q (b i)) (b j) = if i = j then 1 else 0
theorem vir_conformalVector {n : ℤ} (hn : 0 ≤ n) :
    vir b n (conformalVector b) = if n = 0 then (2 : k) • conformalVector b else
      if n = 2 then ((Fintype.card ι : k) / 2) • 1 else 0

-- assumes [CharZero k]
theorem heisenberg_automorphisms [DecidableEq ι] {q : LinearMap.BilinForm k W}
    (hb : ∀ i j, q (b i) (b j) = if i = j then 1 else 0) :
    (∀ Φ : Fock ι k ≃ₗ[k] Fock ι k, Φ 1 = 1 → (∀ p, Φ (vir b 0 p) = vir b 0 (Φ p)) →
      (∀ x y, Φ (mode b (-1) x 1) = mode b (-1) y 1 →
        ∀ n p, Φ (mode b n x p) = mode b n y (Φ p)) →
      ∃! g : W ≃ₗ[k] W, (∀ x y, q (g x) (g y) = q x y) ∧ ∀ p, Φ p = fockMap b g.toLinearMap p) ∧
    ∀ g : W ≃ₗ[k] W, (∀ x y, q (g x) (g y) = q x y) →
      Function.Bijective (fockMap b g.toLinearMap) ∧ fockMap b g.toLinearMap 1 = 1 ∧
      fockMap b g.toLinearMap (conformalVector b) = conformalVector b ∧
      (∀ n p, -1 ≤ n → fockMap b g.toLinearMap (vir b n p) =
        vir b n (fockMap b g.toLinearMap p)) ∧
      ∀ n x p, fockMap b g.toLinearMap (mode b n x p) =
        mode b n (g x) (fockMap b g.toLinearMap p)

-- assumes [CharZero k]; hb : ∀ (i j : ι), (E.B (b i)) (b j) = if i = j then 1 else 0
theorem cubic_stabilizer {g : V ≃ₗ[k] V} (hg : ∀ x y, E.B (g x) (g y) = E.B x y) :
    fockMap b g.toLinearMap (cubicState E b) = cubicState E b ↔ g ∈ Aut E
```

## Proposition 8.4 (The invariant weight-three space)

The invariant states of weight three have the basis `W_d`, `∂T`, and the invariant primaries are the multiples of `W_d`.

```lean
-- InvariantStates.lean
def ext (g : V ≃ₗ[ℝ] V) : K ⊗[ℝ] V ≃ₗ[K] K ⊗[ℝ] V :=
  LinearEquiv.ofLinearMap (LinearMap.baseChange K g.toLinearMap)
    (LinearMap.baseChange K g.symm.toLinearMap)
    (tens_ext fun x => by simp [incl]) (tens_ext fun x => by simp [incl])

def invStates : Submodule K (Fock ι K) where
  carrier := {p | vir (b.baseChange K) 0 p = (3 : K) • p ∧
    ∀ g ∈ Aut E, fockMap (b.baseChange K) (ext K g).toLinearMap p = p}
  add_mem' {p r} hp hr := ⟨by rw [map_add, hp.1, hr.1, smul_add], fun g hg => by
    rw [map_add, hp.2 g hg, hr.2 g hg]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun _ _ => map_zero _⟩
  smul_mem' a p hp := ⟨by rw [map_smul, hp.1, smul_comm], fun g hg => by
    rw [map_smul, hp.2 g hg]⟩

def derivT : Fock ι K := vir (b.baseChange K) (-1) (conformalVector (b.baseChange K))

-- assumes hE : IsCarrier E; hb : IsONB E b; [CharZero K]
theorem IsCarrier.invariant_weight_three :
    finrank K (invStates E b K) = 2 ∧
      invStates E b K =
        Submodule.span K {cubicState (E.baseChange K) (b.baseChange K), derivT b K} ∧
      (∀ p ∈ invStates E b K, (∀ n : ℤ, 1 ≤ n → vir (b.baseChange K) n p = 0) ↔
        p ∈ Submodule.span K {cubicState (E.baseChange K) (b.baseChange K)}) ∧
      cubicState (E.baseChange K) (b.baseChange K) ≠ 0 ∧
      vir (b.baseChange K) 1 (derivT b K) = (4 : K) • conformalVector (b.baseChange K)
```

## Proposition 8.5 (The parameter space of Albert markings)

The set of the cubic tensors `d'` with `(V,q,d') ≅ (V,q,d)` is `O(V,q)·d ≅ O(26)/F₄`, of dimension `325 - 52 = 273`. It has exactly two connected components, each of them an orbit of `SO(26)`.

```lean
-- Markings.lean
def markings (E : EiconalAlgebra ℝ V) : Set E.Tri :=
  {F | ∃ g : V ≃ₗ[ℝ] V, (∀ x y, E.B (g x) (g y) = E.B x y) ∧ ∀ x y z, F (g x) (g y) (g z) =
    E.c x y z}

-- assumes hE : IsCarrier E
theorem IsCarrier.markings_orbit :
    markings E = {F | ∃ g ∈ orth E, triRep E g E.cTri = F} ∧
      (∀ g ∈ orth E, triRep E g E.cTri = E.cTri ↔ g ∈ Aut E) ∧
      (∃ e : (orth E ⧸ (Aut E).subgroupOf (orth E)) ≃ markings E,
        ∀ g : orth E, (e (QuotientGroup.mk g) : E.Tri) = triRep E g.1 E.cTri) ∧
      (finrank ℝ V = 26 → finrank ℝ E.so = 325 ∧ finrank ℝ E.kerSo = 52 ∧
        finrank ℝ (LinearMap.range E.DcSo) = 273)
```

```lean
-- Components.lean
@[reducible] def triTop (V : Type*) [AddCommGroup V] [Module ℝ V] :
    TopologicalSpace (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  TopologicalSpace.induced (fun F (p : V × V × V) => F p.1 p.2.1 p.2.2) inferInstance

def markPart (E : EiconalAlgebra ℝ V) (s : ℝ) : Set E.Tri :=
  {F | ∃ g ∈ orth E, LinearMap.det (g : V →ₗ[ℝ] V) = s ∧ triRep E g E.cTri = F}

-- assumes hE : IsCarrier E
theorem IsCarrier.markings_components (hn : finrank ℝ V ≠ 8) :
    markings E = markPart E 1 ∪ markPart E (-1) ∧ Disjoint (markPart E 1) (markPart E (-1)) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → IsCompact (markPart E s) ∧ IsConnected (markPart E s) ∧
        ∀ F ∈ markPart E s, connectedComponentIn (markings E) F = markPart E s) ∧
      (∀ g ∈ orth E, triRep E g E.cTri = E.cTri ↔ g ∈ Aut E) ∧
      ∀ g ∈ Aut E, LinearMap.det (g : V →ₗ[ℝ] V) = 1

theorem neg_mem_component (hn : finrank ℝ V = 26) :
    E.cTri ∈ markPart E 1 ∧ -E.cTri ∈ markPart E 1
```

## Corollary 8.6 (The full-carrier deformation space)

The stabilizer of `(q,d)` in `GL(V)` is `F₄`, and the tangent space `𝔤𝔩(V)/𝔣₄` has dimension `1 + 26 + 324 + 273 = 624`.

```lean
-- Markings.lean
def glDer (E : EiconalAlgebra ℝ V) : Module.End ℝ V →ₗ[ℝ] LinearMap.BilinForm ℝ V × E.Tri :=
  LinearMap.prod
    { toFun := fun A => E.B ∘ₗ A + E.B.compl₂ A
      map_add' := fun A A' => by ext; simp; ring
      map_smul' := fun a A => by ext; simp }
    E.Dc

-- assumes hE : IsCarrier E
theorem IsCarrier.full_orbit :
    (∀ g : V ≃ₗ[ℝ] V, ((∀ x y, E.B (g x) (g y) = E.B x y) ∧
      ∀ x y z, E.c (g x) (g y) (g z) = E.c x y z) ↔ g ∈ Aut E) ∧
      LinearMap.ker (glDer E) = E.kerDefect.toSubmodule ∧
      (∀ A, (glDer E A).1 = 0 ↔ A ∈ E.so) ∧
      (finrank ℝ V = 26 →
        finrank ℝ (Module.End ℝ V) = 676 ∧ finrank ℝ (LinearMap.range (glDer E)) = 624 ∧
        finrank ℝ (LinearMap.range (LinearMap.fst ℝ _ _ ∘ₗ glDer E)) = 351 ∧
        finrank ℝ (symTensor ℝ V) = 1 + 26 + finrank ℝ (LinearMap.ker (symProj E)) ∧
        624 = 1 + 26 + finrank ℝ (LinearMap.ker (symProj E)) +
          finrank ℝ (LinearMap.ker (curv hE)))
```

```lean
-- FullOrbit.lean
theorem IsCarrier.full_orbit_decomposition :
    (∃ e : ((V ≃ₗ[ℝ] V) ⧸ Aut E) ≃ {p | ∃ g : V ≃ₗ[ℝ] V, pairAct E g (E.B, E.cTri) = p},
      ∀ g : V ≃ₗ[ℝ] V, (e (QuotientGroup.mk g)).1 = pairAct E g (E.B, E.cTri)) ∧
    (∃ Φ : (ℝ × V × symKer E × LinearMap.ker (curv hE)) ≃ₗ[ℝ] LinearMap.range (glDer E),
      (∀ p, (Φ p).1 = glDer E (fourSum hE p)) ∧
      (∀ r x t u, (Φ (r, x, t, u)).1.1 = 0 ↔ r = 0 ∧ x = 0 ∧ t = 0) ∧
      ∀ g ∈ Aut E, ∀ r x t u, ∀ t' : symKer E, ∀ u' : LinearMap.ker (curv hE),
        t'.1 = TensorProduct.map g.toLinearMap g.toLinearMap t.1 →
        u'.1 = exteriorPower.map 2 g.toLinearMap u.1 →
          pairAct E g (Φ (r, x, t, u)).1 = (Φ (r, g x, t', u')).1) ∧
    (finrank ℝ V = 26 → finrank ℝ (symKer E) = 324 ∧
      finrank ℝ (LinearMap.ker (curv hE)) = 273 ∧ finrank ℝ (LinearMap.range (glDer E)) = 624)
```

## Proposition 9.1 (The three levels are forced)

`c = 26` only at level 9 for `𝔣₄` and only at level 6 for `𝔢₆`; `c = -26` for both only at level -3.

```lean
-- Levels.lean
def sugawara (D h k : K) : K := k * D / (k + h)

-- assumes [CharZero K]
theorem levels (k : K) :
    (sugawara 52 9 k = 26 ↔ k = 9) ∧ (sugawara 78 12 k = 26 ↔ k = 6) ∧
      (sugawara 52 9 k = -26 ↔ k = -3) ∧ (sugawara 78 12 k = -26 ↔ k = -3) ∧
      (sugawara 52 9 k = -26 ∧ sugawara 78 12 k = -26 ↔ k = -3)
```

## Proposition 9.2 (The carrier alone is abelian)

The first-order pole of two weight-one currents in the 26 vanishes; if the two-point form is not 0, it is nondegenerate and the currents generate a Heisenberg algebra. The formalization starts from the commutator formula.

```lean
-- Abelian.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.alternating_zero (hn : 8 < finrank ℝ V) (β : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hα : ∀ x, β x x = 0) (hβ : ∀ g ∈ Aut E, ∀ x y, β (g x) (g y) = g (β x y)) : β = 0

structure Currents (K W M : Type*) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup M]
    [Module K M] where
  /-- the modes -/
  mode : ℤ → W →ₗ[K] Module.End K M
  /-- the vacuum -/
  vac : M
  /-- the first-order pole -/
  bracket : W →ₗ[K] W →ₗ[K] W
  /-- the second-order pole -/
  form : W →ₗ[K] W →ₗ[K] K
  vac_ne : vac ≠ 0
  inj : ∀ x, mode (-1) x vac = 0 → x = 0
  comm : ∀ m n x y, mode m x * mode n y - mode n y * mode m x =
    mode (m + n) (bracket x y) + (if m + n = 0 then (m : K) * form x y else 0) • 1

-- assumes hE : IsCarrier E; [CharZero K]
theorem carrier_abelian (hn : 8 < finrank ℝ V) {M : Type*} [AddCommGroup M] [Module K M]
    (C : Currents K (K ⊗[ℝ] V) M)
    (h0 : ∀ g ∈ Aut E, ∀ x y, C.bracket (ext K g x) (ext K g y) = ext K g (C.bracket x y))
    (h1 : ∀ g ∈ Aut E, ∀ x y, C.form (ext K g x) (ext K g y) = C.form x y) :
    C.bracket = 0 ∧ (∀ m x y, C.mode m x * C.mode 0 y = C.mode 0 y * C.mode m x) ∧
      ∃ t : K, C.form = t • (E.baseChange K).B ∧
        (∀ m n x y, C.mode m x * C.mode n y - C.mode n y * C.mode m x =
          (if m + n = 0 then (m : K) * (t * (E.baseChange K).B x y) else 0) • 1) ∧
        (C.form ≠ 0 → t ≠ 0 ∧ C.form.Nondegenerate ∧ finrank K (K ⊗[ℝ] V) = finrank ℝ V)
```

## Theorem 9.3 (No invariant weight-three vacuum primary), the consequence for `𝔣₄`

For `𝔣₄` the invariant vectors of weight three are the line of `∂T`, and no quotient of `V^k(𝔣₄)` has a nonzero invariant Virasoro primary of weight three. In Lean this is proved at every level, for `V^k(𝔣₄)`, its quotients and its simple quotient; `S.suga b` is `T = Σ_a J_{-1}(e_a)J_{-1}(e_a)|0⟩` and `∂T = L_{-1}T`. For a general `𝔤`, `CurrentModule.weight_three` has the conditions on the invariants of `𝔤` as hypotheses.

```lean
-- VacuumThree.lean
structure CurrentModule (g : Type*) [LieRing g] [LieAlgebra ℝ g] (Φ : LinearMap.BilinForm ℝ g)
    (K M : Type*) [Field K] [Algebra ℝ K] [AddCommGroup M] [Module K M] [Module ℝ M]
    [IsScalarTower ℝ K M] (k : K) where
  /-- The mode `J_n(A)`. -/
  J : ℤ → g →ₗ[ℝ] Module.End K M
  /-- The vacuum. -/
  vac : M
  comm : ∀ m n A B u, J m A (J n B u) = J n B (J m A u) + J (m + n) ⁅A, B⁆ u +
    if m + n = 0 then ((m : K) * k) • Φ A B • u else 0
  J_vac : ∀ n, 0 ≤ n → ∀ A, J n A vac = 0
  generated : ∀ N : Submodule K M, (∀ n A, ∀ u ∈ N, J n A u ∈ N) → vac ∈ N → N = ⊤
  /-- The operator `L_r`, for `r = -1, 0, 1`; nothing is said about the other values of `r`. -/
  L : ℤ → Module.End K M
  L_vac : ∀ r, -1 ≤ r → r ≤ 1 → L r vac = 0
  L_comm : ∀ r, -1 ≤ r → r ≤ 1 → ∀ n A u,
    L r (J n A u) = J n A (L r u) - (n : K) • J (n + r) A u

-- assumes [IsScalarTower ℝ K M]
theorem CurrentModule.weight_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : LinearMap.BilinForm ℝ g} {b : Basis ι ℝ g} (hs : ∀ x y, β x y = β y x)
    (hi : ∀ X A B : g, β ⁅X, A⁆ B = -β A ⁅X, B⁆)
    (hb : ∀ i j, β (b i) (b j) = if i = j then 1 else 0)
    (h1 : ∀ F : Module.Dual ℝ g, (∀ X A : g, F ⁅X, A⁆ = 0) → F = 0)
    (h2 : ∀ F : g →ₗ[ℝ] Module.Dual ℝ g, (∀ X A B : g, F ⁅X, A⁆ B + F A ⁅X, B⁆ = 0) →
      ∃ r : ℝ, ∀ A B, F A B = r * β A B)
    (h3 : ∀ F : g →ₗ[ℝ] g →ₗ[ℝ] Module.Dual ℝ g,
      (∀ X A B C : g, F ⁅X, A⁆ B C + F A ⁅X, B⁆ C + F A B ⁅X, C⁆ = 0) → ∀ A, F A A A = 0)
    {v : M} (hv : S.L 0 v = (3 : K) • v) (hv0 : ∀ A, S.J 0 A v = 0) :
    (∃ c : K, v = c • S.L (-1) (S.suga b)) ∧ (S.L 1 v = 0 → v = 0)
```

```lean
-- SimpleVacuum.lean
-- assumes [IsScalarTower ℝ K M]
def CurrentModule.quotient (N : Submodule K M) (hJ : ∀ n A, ∀ u ∈ N, S.J n A u ∈ N)
    (hL : ∀ r, -1 ≤ r → r ≤ 1 → ∀ u ∈ N, S.L r u ∈ N) : CurrentModule g Φ K (M ⧸ N) k where
  J n :=
    { toFun := fun A => N.mapQ N (S.J n A) (hJ n A)
      map_add' := fun A B => by
        refine LinearMap.ext fun u => ?_
        obtain ⟨u, rfl⟩ := N.mkQ_surjective u
        change N.mkQ (S.J n (A + B) u) = N.mkQ (S.J n A u) + N.mkQ (S.J n B u)
        rw [← map_add, map_add (S.J n), LinearMap.add_apply]
      map_smul' := fun r A => by
        refine LinearMap.ext fun u => ?_
        obtain ⟨u, rfl⟩ := N.mkQ_surjective u
        change N.mkQ (S.J n (r • A) u) = r • N.mkQ (S.J n A u)
        rw [map_smul (S.J n), LinearMap.smul_apply]
        rfl }
  vac := N.mkQ S.vac
  comm m n A B u := by
    obtain ⟨u, rfl⟩ := N.mkQ_surjective u
    change N.mkQ (S.J m A (S.J n B u)) = N.mkQ (S.J n B (S.J m A u)) +
      N.mkQ (S.J (m + n) ⁅A, B⁆ u) + _
    rw [S.comm, map_add, map_add]
    congr 1
    split_ifs
    · rfl
    · exact map_zero _
  J_vac n hn A := by
    change N.mkQ (S.J n A S.vac) = 0
    rw [S.J_vac n hn, map_zero]
  generated P hP h0 := by
    have h1 : P.comap N.mkQ = ⊤ := S.generated _ (fun n A u hu => hP n A _ hu) h0
    refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨u, rfl⟩ := N.mkQ_surjective u
    have h2 : u ∈ P.comap N.mkQ := by rw [h1]; trivial
    exact h2
  L r := if h : -1 ≤ r ∧ r ≤ 1 then N.mapQ N (S.L r) (hL r h.1 h.2) else 0
  L_vac r h1 h2 := by
    rw [dite_eq_left ⟨h1, h2⟩]
    change N.mkQ (S.L r S.vac) = 0
    rw [S.L_vac r h1 h2, map_zero]
  L_comm r h1 h2 n A u := by
    obtain ⟨u, rfl⟩ := N.mkQ_surjective u
    rw [dite_eq_left ⟨h1, h2⟩]
    change N.mkQ (S.L r (S.J n A u)) = N.mkQ (S.J n A (S.L r u)) -
      (n : K) • N.mkQ (S.J (n + r) A u)
    rw [S.L_comm r h1 h2, map_sub, map_smul]

-- assumes [IsScalarTower ℝ K M]
def CurrentModule.rad : Submodule K M :=
  sSup {N | (∀ n A, ∀ u ∈ N, S.J n A u ∈ N) ∧ (∀ u ∈ N, S.L 0 u ∈ N) ∧ S.vac ∉ N}

-- assumes [IsScalarTower ℝ K M]
lemma CurrentModule.rad_L {r : ℤ} (h1 : -1 ≤ r) (h2 : r ≤ 1) : ∀ u ∈ S.rad, S.L r u ∈ S.rad

-- assumes [IsScalarTower ℝ K M]
def CurrentModule.simple : CurrentModule g Φ K (M ⧸ S.rad) k :=
  S.quotient S.rad S.rad_J fun _ h1 h2 => S.rad_L h1 h2

-- assumes [IsScalarTower ℝ K M]
theorem CurrentModule.simple_simple (N : Submodule K (M ⧸ S.rad))
    (h1 : ∀ n A, ∀ u ∈ N, S.simple.J n A u ∈ N) (h2 : ∀ u ∈ N, S.simple.L 0 u ∈ N) :
    N = ⊥ ∨ N = ⊤

-- assumes hs : ∀ (x y : g), (Φ x) y = (Φ y) x; hi : ∀ (A B C : g), (Φ ⁅A, B⁆) C = (Φ A) ⁅B, C⁆
def VkOf : Type _ := LoopVac (scaledForm_symm K k hs) (scaledForm_inv K k hi)

-- assumes hs : ∀ (x y : g), (Φ x) y = (Φ y) x; hi : ∀ (A B C : g), (Φ ⁅A, B⁆) C = (Φ A) ⁅B, C⁆
def currentUniv : CurrentModule g Φ K (VkOf K k hs hi) k where
  J n :=
    { toFun := fun p => vacMode K k hs hi n (1 ⊗ₜ p)
      map_add' := fun p q => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r p => by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K r (1 ⊗ₜ[ℝ] p : K ⊗[ℝ] g), map_smul]
        rfl }
  vac := VacMod.vac _ _
  comm := vacMode_comm K k hs hi
  J_vac _ hn _ := loopMode_vac _ _ hn _
  generated := vacMode_generated K k hs hi
  L r := (exists_L K k hs hi r).choose
  L_vac r h1 h2 := ((exists_L K k hs hi r).choose_spec h1 h2).1
  L_comm r h1 h2 n p x := ((exists_L K k hs hi r).choose_spec h1 h2).2 n (1 ⊗ₜ p) x

-- assumes hs : ∀ (x y : g), (Φ x) y = (Φ y) x; hi : ∀ (A B C : g), (Φ ⁅A, B⁆) C = (Φ A) ⁅B, C⁆
theorem currentUniv_vac :
    (currentUniv K k hs hi).vac ≠ 0 ∧ (currentUniv K k hs hi).simple.vac ≠ 0

theorem loop_shift (hs : ∀ u v, Φ u v = Φ v u) (hi : ∀ u v w, Φ ⁅u, v⁆ w = Φ u ⁅v, w⁆)
    (hs' : ∀ u v, Φ' u v = Φ' v u) (hi' : ∀ u v w, Φ' ⁅u, v⁆ w = Φ' u ⁅v, w⁆) :
    ∃ φ : LoopVac hs hi →ₗ[K] LoopVac hs' hi', φ (VacMod.vac _ _) = VacMod.vac _ _ ∧
      ∀ n, n < 0 → ∀ u x, φ (loopMode hs hi n u x) = loopMode hs' hi' n u (φ x)
```

```lean
-- NoWeightThree.lean
def normForm : LinearMap.BilinForm ℝ E.kerDefect := (1 / 18 : ℝ) • killingForm ℝ E.kerDefect

-- assumes hE : IsCarrier E
theorem IsCarrier.no_weight_three_primary (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K M : Type*} [Field K]
    [Algebra ℝ K] [AddCommGroup M] [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {k : K}
    (S : CurrentModule E.kerDefect (normForm E) K M k) {v : M} (hv : S.L 0 v = (3 : K) • v)
    (hv0 : ∀ A, S.J 0 A v = 0) :
    (∃ c : K, v = c • S.L (-1) (∑ i, S.J (-1) (b i) (S.J (-1) (b i) S.vac))) ∧
      (S.L 1 v = 0 → v = 0)

-- assumes hE : IsCarrier E
theorem IsCarrier.invariants_weight_three_univ (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K : Type*} [Field K]
    [Algebra ℝ K] (k : K) :
    let S := currentUniv K k (normForm_symm (E := E)) normForm_inv
    S.L (-1) (S.suga b) ≠ 0 ∧ ∀ v, (S.L 0 v = (3 : K) • v ∧ ∀ A, S.J 0 A v = 0) ↔
      ∃ c : K, v = c • S.L (-1) (S.suga b)

-- assumes hE : IsCarrier E
theorem IsCarrier.invariants_weight_three_simple (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K : Type*} [Field K]
    [Algebra ℝ K] {k : K} (hk : k ≠ 0) (hk9 : k ≠ -9) :
    let S := (currentUniv K k (normForm_symm (E := E)) normForm_inv).simple
    S.L (-1) (S.suga b) ≠ 0 ∧ ∀ v, (S.L 0 v = (3 : K) • v ∧ ∀ A, S.J 0 A v = 0) ↔
      ∃ c : K, v = c • S.L (-1) (S.suga b)

-- assumes hE : IsCarrier E
theorem IsCarrier.no_weight_three_primary_univ (hn : finrank ℝ V = 26) {K : Type*} [Field K]
    [Algebra ℝ K] (k : K) :
    let S := currentUniv K k (normForm_symm (E := E)) normForm_inv
    (∀ v, S.L 0 v = (3 : K) • v → (∀ A, S.J 0 A v = 0) → S.L 1 v = 0 → v = 0) ∧
      ∀ v, S.simple.L 0 v = (3 : K) • v → (∀ A, S.simple.J 0 A v = 0) → S.simple.L 1 v = 0 →
        v = 0
```

## Theorem 9.3 (No invariant weight-three vacuum primary), the isomorphism

For a simple Lie algebra `𝔤` and the universal vacuum module at a level `k ≠ -h^∨`, `(V₃)^𝔤 ≅ (Sym³ 𝔤)^𝔤 ⊕ ℂ∂T`. In Lean `g` is a real Lie algebra with an invariant form `Φ` and a basis with `Φ(e_a, e_b) = ε δ_{ab}`, `ε ≠ 0` (the compact form), in which an invariant linear form is 0 and an invariant bilinear form is a multiple of `Φ`. `V^k(g)` is a vector space over a field `K` that contains `ℝ`, and `(Sym³ 𝔤)^𝔤` is `invCubic g K`, the invariant symmetric trilinear forms with values in `K`. The map `(F, c) ↦ X_F + c ∂T`, `X_F = Σ F(e_a, e_b, e_c) J_{-1}(e_a)J_{-1}(e_b)J_{-1}(e_c)|0⟩`, is a linear isomorphism onto the invariant vectors of weight three, at every level. It is onto in every vacuum module (`invThree_le_range`) and injective in `V^k(g)` (`cubic_injective`). `IsCarrier.invariants_weight_three_equiv` is the case `𝔣₄`, where the two conditions on `g` are proved.

```lean
-- VacuumCubic.lean
-- assumes [IsScalarTower ℝ K M]
def CurrentModule.cubic (b : Basis ι ℝ g) : (g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) →ₗ[K] M where
  toFun F := ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) • S.s3 (b i) (b j) (b l)
  map_add' F G := by simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

-- assumes hs : ∀ (x y : g), (Φ x) y = (Φ y) x; hi : ∀ (A B C : g), (Φ ⁅A, B⁆) C = (Φ A) ⁅B, C⁆
theorem cubic_injective (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0) (hε : ε ≠ 0)
    [Nonempty ι] (k : K) {F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K} (h12 : ∀ A B C, F A B C = F B A C)
    (h23 : ∀ A B C, F A B C = F A C B) {c : K}
    (h : (currentUniv K k hs hi).cubic b F +
      c • (currentUniv K k hs hi).L (-1) ((currentUniv K k hs hi).suga b) = 0) :
    F = 0 ∧ c = 0
```

```lean
-- VacuumThreeIso.lean
def invCubic : Submodule K (g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) where
  carrier := {F | (∀ A B C, F A B C = F B A C) ∧ (∀ A B C, F A B C = F A C B) ∧
    ∀ X A B C : g, F ⁅X, A⁆ B C + F A ⁅X, B⁆ C + F A B ⁅X, C⁆ = 0}
  add_mem' := by
    rintro F G ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun A B C => ?_, fun A B C => ?_, fun X A B C => ?_⟩
    · simp only [LinearMap.add_apply]; rw [a1, b1]
    · simp only [LinearMap.add_apply]; rw [a2, b2]
    · simp only [LinearMap.add_apply]; linear_combination a3 X A B C + b3 X A B C
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => by simp⟩
  smul_mem' := by
    rintro c F ⟨a1, a2, a3⟩
    refine ⟨fun A B C => ?_, fun A B C => ?_, fun X A B C => ?_⟩
    · simp only [LinearMap.smul_apply]; rw [a1]
    · simp only [LinearMap.smul_apply]; rw [a2]
    · simp only [LinearMap.smul_apply, smul_eq_mul]; linear_combination c * a3 X A B C

-- assumes [IsScalarTower ℝ K M]
def CurrentModule.invThree : Submodule K M where
  carrier := {v | S.L 0 v = (3 : K) • v ∧ ∀ A, S.J 0 A v = 0}
  add_mem' := by
    rintro u v ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by rw [map_add, a1, b1, smul_add], fun A => by rw [map_add, a2, b2, add_zero]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun A => map_zero _⟩
  smul_mem' := by
    rintro c v ⟨a1, a2⟩
    exact ⟨by rw [map_smul, a1, smul_comm], fun A => by rw [map_smul, a2, smul_zero]⟩

-- assumes [IsScalarTower ℝ K M]
def CurrentModule.cubicMap (b : Basis ι ℝ g) : (invCubic g K × K) →ₗ[K] M :=
  (S.cubic b ∘ₗ (invCubic g K).subtype).coprod
    (LinearMap.toSpanSingleton K M (S.L (-1) (S.suga b)))

-- assumes [IsScalarTower ℝ K M]; hs : ∀ (x y : g), (β x) y = (β y) x;
--   hi : ∀ (X A B : g), (β ⁅X, A⁆) B = -(β A) ⁅X, B⁆;
--   hb : ∀ (i j : ι), (β (b i)) (b j) = if i = j then 1 else 0
theorem CurrentModule.invThree_le_range (h1 : ∀ F : Module.Dual ℝ g, (∀ X A : g, F ⁅X, A⁆ = 0) → F = 0)
    (h2 : ∀ F : g →ₗ[ℝ] Module.Dual ℝ g, (∀ X A B : g, F ⁅X, A⁆ B + F A ⁅X, B⁆ = 0) →
      ∃ r : ℝ, ∀ A B, F A B = r * β A B) :
    S.invThree ≤ LinearMap.range (S.cubicMap b)

-- assumes hs : ∀ (x y : g), (Φ x) y = (Φ y) x; hi : ∀ (A B C : g), (Φ ⁅A, B⁆) C = (Φ A) ⁅B, C⁆
theorem invariants_weight_three_equiv (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0)
    (hε : ε ≠ 0) [Nonempty ι] (h1 : ∀ F : Module.Dual ℝ g, (∀ X A : g, F ⁅X, A⁆ = 0) → F = 0)
    (h2 : ∀ F : g →ₗ[ℝ] Module.Dual ℝ g, (∀ X A B : g, F ⁅X, A⁆ B + F A ⁅X, B⁆ = 0) →
      ∃ r : ℝ, ∀ A B, F A B = r * Φ A B) (k : K) :
    ∃ e : (invCubic g K × K) ≃ₗ[K] (currentUniv K k hs hi).invThree, ∀ F c,
      (e (F, c) : VkOf K k hs hi) = (currentUniv K k hs hi).cubic b F +
        c • (currentUniv K k hs hi).L (-1) ((currentUniv K k hs hi).suga b)

-- assumes hE : IsCarrier E
theorem IsCarrier.invariants_weight_three_equiv (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K : Type*} [Field K]
    [Algebra ℝ K] (k : K) :
    let S := currentUniv K k (normForm_symm (E := E)) normForm_inv
    ∃ e : (invCubic E.kerDefect K × K) ≃ₗ[K] S.invThree, ∀ F c,
      (e (F, c) : VkOf K k (normForm_symm (E := E)) normForm_inv) =
        S.cubic b F + c • S.L (-1) (S.suga b)
```

## The invariants of `𝔣₄` used in Theorem 9.3

`(Sym³ 𝔣₄)^{F₄} = 0`, the invariant bilinear forms on `𝔣₄` are the multiples of the Killing form, and there is no invariant linear form. The paper quotes this from the degrees 2, 6, 8, 12 and Schur's lemma.

```lean
-- Conjugation.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.der_conj_neg (hn : finrank ℝ V = 26) (A : E.kerDefect) :
    ∃ g : Aut E, g.1 ∈ reflGroup E ∧ derRep E g A = -A

-- assumes hE : IsCarrier E
theorem IsCarrier.no_invariant_cubic (hn : finrank ℝ V = 26) :
    (∀ F : E.kerDefect → ℝ, (∀ (g : Aut E) A, F (derRep E g A) = F A) → (∀ A, F (-A) = -F A) →
      ∀ A, F A = 0) ∧
    ∀ F : E.kerDefect →ₗ[ℝ] E.kerDefect →ₗ[ℝ] E.kerDefect →ₗ[ℝ] ℝ,
      (∀ (g : Aut E) A B C, F (derRep E g A) (derRep E g B) (derRep E g C) = F A B C) →
      (∀ A, F A A A = 0) ∧
      ((∀ A B C, F A B C = F B A C) → (∀ A B C, F A B C = F A C B) → F = 0)
```

```lean
-- DerSimple.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.refl_eq_exp {w : V} (hw : IsIdem E w) :
    haveI

-- assumes hE : IsCarrier E; hn : Module.finrank ℝ V = 26
theorem IsCarrier.der_linear_zero (F : E.kerDefect →ₗ[ℝ] ℝ)
    (hF : ∀ X A : E.kerDefect, F ⁅X, A⁆ = 0) : F = 0

-- assumes hE : IsCarrier E; hn : Module.finrank ℝ V = 26
theorem IsCarrier.der_form_unique (F : LinearMap.BilinForm ℝ E.kerDefect)
    (hF : ∀ X A B : E.kerDefect, F ⁅X, A⁆ B + F A ⁅X, B⁆ = 0) :
    ∃ r : ℝ, ∀ A B, F A B = r * trace ℝ V ((A : Module.End ℝ V) * B)

-- assumes hE : IsCarrier E; hn : Module.finrank ℝ V = 26
theorem IsCarrier.der_cubic_zero
    (F : E.kerDefect →ₗ[ℝ] E.kerDefect →ₗ[ℝ] E.kerDefect →ₗ[ℝ] ℝ)
    (hF : ∀ X A B C : E.kerDefect, F ⁅X, A⁆ B C + F A ⁅X, B⁆ C + F A B ⁅X, C⁆ = 0) :
    (∀ A, F A A A = 0) ∧
      ((∀ A B C, F A B C = F B A C) → (∀ A B C, F A B C = F A C B) → F = 0)
```

## Theorem 9.4 (Uniqueness of the level-nine cubic intertwiner), the fusion coefficient and the finite part

`N^{(9)ω₄}_{ω₄ω₄} = [26 ⊗ 26 : 26] = 1` by the formula of Kac and Walton, where `26 ⊗ 26 = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324` has the highest weights `0, ω₄, ω₁, ω₃, 2ω₄` of the levels `0, 1, 2, 2, 2`, `(ρ, θ^∨) = 8`, and every `λ + ρ` is in the open alcove at level 18, on which the affine Weyl group acts freely, so that only the identity term survives. In Lean the root system of `𝔣₄` is in coordinates: a weight is the vector of its Dynkin labels, and the simple roots are the rows of the Cartan matrix. The multiplicity `tensorMult` is defined by the formula of Brauer and Klimyk, the fusion coefficient `kacWalton` by the formula of Kac and Walton. That these numbers are multiplicities of modules and dimensions of spaces of intertwining operators is not proved. `IsCarrier.product_unique`: the `F₄`-equivariant maps `26 ⊗ 26 → 26` are the multiples of `*`.

```lean
-- AlcoveF4.lean
abbrev F4.Weight : Type := Fin 4 → ℤ

def F4.simpleRoot (i : Fin 4) : Weight := CartanMatrix.F₄ i

def F4.level (x : Weight) : ℤ := 2 * x 0 + 3 * x 1 + 2 * x 2 + x 3

def F4.rho : Weight := ![1, 1, 1, 1]

def F4.theta : Weight := ![1, 0, 0, 0]

def F4.form (x y : Weight) : ℤ :=
  4 * x 0 * y 0 + 6 * x 0 * y 1 + 4 * x 0 * y 2 + 2 * x 0 * y 3 +
  6 * x 1 * y 0 + 12 * x 1 * y 1 + 8 * x 1 * y 2 + 4 * x 1 * y 3 +
  4 * x 2 * y 0 + 8 * x 2 * y 1 + 6 * x 2 * y 2 + 3 * x 2 * y 3 +
  2 * x 3 * y 0 + 4 * x 3 * y 1 + 3 * x 3 * y 2 + 2 * x 3 * y 3

def F4.posRoots : List Weight :=
  [![0, 0, -1, 2], ![0, -1, 2, -1], ![-1, 2, -2, 0], ![2, -1, 0, 0], ![0, -1, 1, 1],
   ![-1, 1, 0, -1], ![1, 1, -2, 0], ![-1, 1, -1, 1], ![-1, 0, 2, -2], ![1, 0, 0, -1],
   ![-1, 0, 1, 0], ![1, 0, -1, 1], ![1, -1, 2, -2], ![-1, 0, 0, 2], ![1, -1, 1, 0],
   ![0, 1, 0, -2], ![1, -1, 0, 2], ![0, 1, -1, 0], ![0, 1, -2, 2], ![0, 0, 1, -1],
   ![0, 0, 0, 1], ![0, -1, 2, 0], ![-1, 1, 0, 0], ![1, 0, 0, 0]]

def F4.IsRoot (x : Weight) : Prop := x ∈ posRoots ∨ -x ∈ posRoots

noncomputable def F4.refl (i : Fin 4) : Weight ≃ₗ[ℤ] Weight := Module.reflection (simpleRoot_self i)

noncomputable def F4.affRefl (κ : ℤ) : Weight ≃ᵃ[ℤ] Weight :=
  AffineEquiv.constVAdd ℤ Weight (κ • theta) * reflTheta.toAffineEquiv

noncomputable def F4.affineWeyl (κ : ℤ) : Subgroup (Weight ≃ᵃ[ℤ] Weight) :=
  Subgroup.closure (insert (affRefl κ) (Set.range fun i => (refl i).toAffineEquiv))

def F4.alcove (κ : ℤ) : Set Weight := {x | (∀ i, 0 < x i) ∧ level x < κ}

noncomputable def F4.sign : (Weight ≃ᵃ[ℤ] Weight) →* ℤˣ := LinearEquiv.det.comp AffineEquiv.linearHom

def F4.dot (w : Weight ≃ᵃ[ℤ] Weight) (x : Weight) : Weight := w (x + rho) - rho

def F4.domLevel (k : ℤ) : Set Weight := {x | (∀ i, 0 ≤ x i) ∧ level x ≤ k}

noncomputable def F4.kacWalton (k : ℤ) (T : Weight → ℤ) (x : Weight) : ℤ :=
  ∑ᶠ w : affineWeyl (k + 9), ((sign (w : Weight ≃ᵃ[ℤ] Weight) : ℤˣ) : ℤ) * T (dot w x)

theorem F4.affineWeyl_free {κ : ℤ} {w : Weight ≃ᵃ[ℤ] Weight} (hw : w ∈ affineWeyl κ) {μ : Weight}
    (hμ : μ ∈ alcove κ) (hwμ : w μ ∈ alcove κ) : w = 1

theorem F4.sign_generators (κ : ℤ) :
    sign (affRefl κ) = -1 ∧ ∀ i, sign (refl i).toAffineEquiv = -1

theorem F4.kacWalton_eq {k : ℤ} {T : Weight → ℤ} (hT : ∀ y, T y ≠ 0 → y ∈ domLevel k) {x : Weight}
    (hx : x ∈ domLevel k) : kacWalton k T x = T x
```

```lean
-- FusionF4.lean
noncomputable def F4.weyl : Subgroup (Weight ≃ₗ[ℤ] Weight) := Subgroup.closure (Set.range refl)

noncomputable def F4.weylSign (t t' : Weight) : ℤ :=
  ∑ᶠ w : weyl, if (w : Weight ≃ₗ[ℤ] Weight) t = t' then
    ((LinearEquiv.det (w : Weight ≃ₗ[ℤ] Weight) : ℤˣ) : ℤ) else 0

def F4.omega4 : Weight := ![0, 0, 0, 1]

def F4.weights26 : List Weight := dom26 ++ ![0, 1, -2, 1] :: sing26

noncomputable def F4.tensorMult (L : List Weight) (μ x : Weight) : ℤ :=
  if ∀ i, 0 ≤ x i then (L.map fun ν => weylSign (μ + ν + rho) (x + rho)).sum else 0

def F4.constituents : List Weight :=
  [0, ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 2]]

theorem F4.weights26_perm :
    weights26.Perm ((posRoots.filter fun x => form x x = 2) ++
      (posRoots.filter fun x => form x x = 2).map (fun x => -x) ++ [0, 0])

theorem F4.weights26_refl : ∀ i : Fin 4,
    (weights26.map fun x => x - x i • simpleRoot i).Perm weights26

theorem F4.tensorMult_26 (x : Weight) :
    tensorMult weights26 omega4 x = if x ∈ constituents then 1 else 0

theorem F4.level_constituents :
    constituents.map level = [0, 1, 2, 2, 2] ∧ level rho = 8 ∧
      ∀ x ∈ constituents, level (x + rho) ≤ 10 ∧ x + rho ∈ alcove 18

theorem F4.dot_constituents {w : Weight ≃ᵃ[ℤ] Weight} (hw : w ∈ affineWeyl 18) {x : Weight}
    (hx : x ∈ constituents) (hwx : dot w x ∈ constituents) : w = 1

theorem F4.fusion_omega4 :
    kacWalton 9 (tensorMult weights26 omega4) omega4 = 1 ∧
      tensorMult weights26 omega4 omega4 = 1
```

```lean
-- Abelian.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.product_unique (hn : 8 < finrank ℝ V) (β : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hβ : ∀ g ∈ Aut E, ∀ x y, β (g x) (g y) = g (β x y)) : ∃ t : ℝ, β = t • E.mul
```

## Corollary 9.5 (The level-nine self-fusion is untruncated), the fusion coefficients

The alcove argument applies to every constituent of `26 ⊗ 26`, so the self-fusion of `L_9(𝔣₄; ω₄)` is `L_9(0) ⊕ L_9(ω₄) ⊕ L_9(ω₁) ⊕ L_9(ω₃) ⊕ L_9(2ω₄)`, each once, with the finite tops `1, 26, 52, 273, 324`. In Lean: for every level `k ≥ 2` and every dominant `λ` of level at most `k` the sum `N^{(k)λ}_{ω₄ω₄}` of Kac and Walton is `T^λ_{ω₄ω₄}`, which is 1 for the five weights and 0 otherwise, and the dimension formula of Weyl gives `1, 26, 52, 273, 324`. The isomorphism of modules is not proved.

```lean
-- FusionF4.lean
def F4.weylDim (x : Weight) : ℚ := (posRoots.map fun a => (form (x + rho) a : ℚ) / form rho a).prod

theorem F4.weylDim_constituents :
    constituents.map weylDim = [1, 26, 52, 273, 324] ∧ (constituents.map weylDim).sum = 26 ^ 2

theorem F4.self_fusion {k : ℤ} (hk : 2 ≤ k) {x : Weight} (hx : x ∈ domLevel k) :
    kacWalton k (tensorMult weights26 omega4) x = if x ∈ constituents then 1 else 0
```

## Theorem 9.6 (No ordinary local extension at level nine)

`M = L_9(𝔣₄; ω₄)` has the lowest conformal weight `C₂(26)/(2(k+9)) = 1/3` and the twist `e^{2πi/3} ≠ ±1`, so no vertex operator algebra or superalgebra `𝒜 ⊃ L_9(𝔣₄)` with the same conformal vector contains `M` as a direct summand, since `𝒜` is graded by `½ℤ_{≥0}`. In Lean `𝒜` is a vector space over a field `K` that contains `ℝ`, with operators `J_n(B)`, `B ∈ Der(J)`, `n = 26`, and an operator `L_0` that has the value of the Sugawara operator of level 9 on the vectors that the positive modes kill, and `𝒜` is the sum of subspaces on which `L_0` is `m/2`. Then `𝒜` has no top component of type **26** (`no_local_extension`), and a module with such a top component has no injective map into `𝒜` that commutes with the modes (`not_summand`). The module `L_9(𝔣₄; ω₄)` is not constructed. `top_vector_weight` is equation (30): `L_0 = 6/(k+9)` on a top component of type **26**.

```lean
-- TopWeight.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.killing_kerDefect (A A' : E.kerDefect) :
    killingForm ℝ E.kerDefect A A' = (5 * (finrank ℝ V : ℝ) - 22) / ((finrank ℝ V : ℝ) + 10) *
      trace ℝ V ((A : Module.End ℝ V) * A')

-- assumes hE : IsCarrier E
theorem IsCarrier.casimir_26 (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X Y : Basis κ ℝ E.kerDefect)
    (h : ∀ a b, 1 / 18 * killingForm ℝ E.kerDefect (X a) (Y b) = if a = b then 1 else 0) (z : V) :
    ∑ a, (Y a : Module.End ℝ V) ((X a : Module.End ℝ V) z) = (12 : ℝ) • z

noncomputable def topWeight (k : ℝ) : ℝ := 12 / (2 * (k + 9))

theorem top_weight : (∀ k, topWeight k = 6 / (k + 9)) ∧ (∀ r, topWeight (6 * r - 9) = 1 / r) ∧
    topWeight (-3) = 1 ∧ topWeight 3 = 1 / 2 ∧ topWeight 9 = 1 / 3 ∧
    (∀ m : ℤ, topWeight 9 ≠ m / 2) ∧
    Complex.exp (2 * Real.pi * Complex.I * (topWeight 9 : ℝ)) ≠ 1 ∧
    Complex.exp (2 * Real.pi * Complex.I * (topWeight 9 : ℝ)) ≠ -1
```

```lean
-- LocalExtension.lean
-- assumes hE : IsCarrier E; [IsScalarTower ℝ K A]
theorem IsCarrier.top_vector_weight (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X Y : Basis κ ℝ E.kerDefect)
    (hXY : ∀ a b, normForm E (X a) (Y b) = if a = b then 1 else 0)
    (J : ℤ → E.kerDefect →ₗ[ℝ] Module.End K A) (L0 : Module.End K A) {k : K} (hk : k + 9 ≠ 0)
    (hsug : ∀ u, (∀ n : ℤ, 0 < n → ∀ B, J n B u = 0) →
      (2 * (k + 9)) • L0 u = ∑ a, J 0 (Y a) (J 0 (X a) u))
    (ι : V →ₗ[ℝ] A) (hι : ∀ (B : E.kerDefect) z, J 0 B (ι z) = ι ((B : Module.End ℝ V) z))
    (hpos : ∀ n : ℤ, 0 < n → ∀ B z, J n B (ι z) = 0) (z : V) :
    L0 (ι z) = (6 / (k + 9)) • ι z

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K A]
theorem IsCarrier.no_local_extension (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X Y : Basis κ ℝ E.kerDefect)
    (hXY : ∀ a b, normForm E (X a) (Y b) = if a = b then 1 else 0)
    (J : ℤ → E.kerDefect →ₗ[ℝ] Module.End K A) (L0 : Module.End K A)
    (hsug : ∀ u, (∀ n : ℤ, 0 < n → ∀ B, J n B u = 0) →
      (2 * (9 + 9) : K) • L0 u = ∑ a, J 0 (Y a) (J 0 (X a) u))
    (𝒜 : ℕ → Submodule K A) (htop : ⨆ m, 𝒜 m = ⊤)
    (hgr : ∀ m, ∀ u ∈ 𝒜 m, L0 u = ((m : K) / 2) • u)
    (ι : V →ₗ[ℝ] A) (hι : ∀ (B : E.kerDefect) z, J 0 B (ι z) = ι ((B : Module.End ℝ V) z))
    (hpos : ∀ n : ℤ, 0 < n → ∀ B z, J n B (ι z) = 0) : ι = 0

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K A]
theorem IsCarrier.not_summand (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X Y : Basis κ ℝ E.kerDefect)
    (hXY : ∀ a b, normForm E (X a) (Y b) = if a = b then 1 else 0)
    (J : ℤ → E.kerDefect →ₗ[ℝ] Module.End K A) (L0 : Module.End K A)
    (hsug : ∀ u, (∀ n : ℤ, 0 < n → ∀ B, J n B u = 0) →
      (2 * (9 + 9) : K) • L0 u = ∑ a, J 0 (Y a) (J 0 (X a) u))
    (𝒜 : ℕ → Submodule K A) (htop : ⨆ m, 𝒜 m = ⊤)
    (hgr : ∀ m, ∀ u ∈ 𝒜 m, L0 u = ((m : K) / 2) • u)
    {M : Type*} [AddCommGroup M] [Module K M] [Module ℝ M] [IsScalarTower ℝ K M]
    (JM : ℤ → E.kerDefect →ₗ[ℝ] Module.End K M) (τ : V →ₗ[ℝ] M) (hτ : τ ≠ 0)
    (hτ0 : ∀ (B : E.kerDefect) z, JM 0 B (τ z) = τ ((B : Module.End ℝ V) z))
    (hτpos : ∀ n : ℤ, 0 < n → ∀ B z, JM n B (τ z) = 0)
    (f : M →ₗ[K] A) (hf : ∀ n B u, f (JM n B u) = J n B (f u)) : ¬Function.Injective f
```

## Equation (30) and Corollary 7.9, the values of the Casimir operator of `𝔣₄`

`C₂(26) = 12` and `Δ₂₆(k) = C₂(26)/(2(k+h^∨)) = 6/(k+9)`, which is `1/3` at `k = 9` and `1` at `k = -3`. In the proof of Corollary 7.9, row of `𝕆`, the modules with a Casimir value below the constant 24 are `1, 26, 52`, and the module at 24 is `273`. In Lean `casimir λ = (λ, λ+2ρ)` for the root system in coordinates of `AlcoveF4.lean`. It has the values `0, 12, 18, 24, 26` on the highest weights of `1, 26, 52, 273, 324`, and a dominant weight has a value of at most 24 if and only if it is `0`, `ω₄`, `ω₁` or `ω₃`. The Jacobi operator, index and nullity are not treated.

```lean
-- CasimirF4.lean
def F4.casimir (x : Weight) : ℚ := form x (x + 2 • rho) / 2

theorem F4.casimir_constituents : constituents.map casimir = [0, 12, 18, 24, 26]

theorem F4.casimir_omega4 :
    casimir omega4 = 12 ∧ (∀ k : ℚ, casimir omega4 / (2 * (k + 9)) = 6 / (k + 9)) ∧
      casimir omega4 / (2 * (9 + 9)) = 1 / 3 ∧ casimir omega4 / (2 * (-3 + 9)) = 1

theorem F4.casimir_le {x : Weight} (hx : ∀ i, 0 ≤ x i) :
    casimir x ≤ 24 ↔ x ∈ [0, omega4, theta, ![0, 0, 1, 0]]
```

## Lemma 9.7 (The invariant form on the carrier inside 𝔢₆)

`[L_x, L_y] = D_{x,y}` and `⟨L_x, L_y⟩ = ½q(x,y)` in the normalization in which the long roots have length² 2.

```lean
-- Envelope.lean
theorem Env.killing_vec (hE : IsCarrier E) (x y : V) :
    ⁅(mk 0 x : Env hE), (mk 0 y : Env hE)⁆ =
        mk ⟨E.delta x y, delta_mem_kerDefect hE.nondeg x y⟩ 0 ∧
      killingForm ℝ (Env hE) (mk 0 x) (mk 0 y) = ((finrank ℝ V : ℝ) - 2) / 2 * E.B x y ∧
      (finrank ℝ V = 26 →
        (1 / 24 : ℝ) * killingForm ℝ (Env hE) (mk 0 x) (mk 0 y) = 1 / 2 * E.B x y)

theorem Env.trace_mulV (hE : IsCarrier E) (x y : V) :
    trace ℝ E.J (mulV E x * mulV E y) = ((finrank ℝ V : ℝ) + 10) / 12 * E.B x y ∧
      (finrank ℝ V = 26 → trace ℝ E.J (mulV E x * mulV E y) = 3 * E.B x y)
```

## Lemma 9.8 (D in terms of q and *, and three contractions)

(34) and `Σ D_{y,e_i}e_i = ((n-2)/4)y`, `Σ D_{y,e_i}(x*e_i) = Σ D_{y,x*e_i}e_i = ((n-2)/8) x*y`.

```lean
-- Contractions.lean
theorem inner_der (y z u : V) :
    J.ofV E y * (J.ofV E z * J.ofV E u) - J.ofV E z * (J.ofV E y * J.ofV E u) =
        J.ofV E (E.delta y z u) ∧
      E.delta y z u = E.mul y (E.mul z u) - E.mul z (E.mul y u) +
        (1 / 3 : ℝ) • (E.B z u • y - E.B y u • z)

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contr_der_one (y : V) :
    ∑ i, E.delta y (b i) (b i) = (((finrank ℝ V : ℝ) - 2) / 4) • y

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contr_der_two (x y : V) :
    ∑ i, E.delta y (b i) (E.mul x (b i)) = (((finrank ℝ V : ℝ) - 2) / 8) • E.mul x y

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem contr_der_three (x y : V) :
    ∑ i, E.delta y (E.mul x (b i)) (b i) = (((finrank ℝ V : ℝ) - 2) / 8) • E.mul x y

-- assumes hE : IsCarrier E; hb : IsONB E b
theorem der_constants {δ : ℕ} (hn : finrank ℝ V = 3 * δ + 2) (x y : V) :
    ∑ i, E.delta y (b i) (b i) = (3 * (δ : ℝ) / 4) • y ∧
      ∑ i, E.delta y (b i) (E.mul x (b i)) = (3 * (δ : ℝ) / 8) • E.mul x y ∧
      ∑ i, E.delta y (E.mul x (b i)) (b i) = (3 * (δ : ℝ) / 8) • E.mul x y ∧
      (δ = 8 → ∑ i, E.delta y (b i) (b i) = (6 : ℝ) • y ∧
        ∑ i, E.delta y (b i) (E.mul x (b i)) = (3 : ℝ) • E.mul x y ∧
        ∑ i, E.delta y (E.mul x (b i)) (b i) = (3 : ℝ) • E.mul x y)
```

## The universal vacuum module V^k(𝔢₆)

The paper's `V^k(𝔢₆)`. It is constructed by generators and relations, with its universal property, the operators `L_n` for `n ≥ -1` and the invariant form.

```lean
-- AffineE6.lean
structure AffineModule (hE : IsCarrier E) (K M : Type*) [Field K] [Algebra ℝ K] [AddCommGroup M]
    [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] (k : K) where
  /-- The mode `u_n` of the current `u`. -/
  mode : ℤ → Env hE →ₗ[ℝ] Module.End K M
  /-- The vacuum. -/
  vac : M
  comm : ∀ m n p q u, mode m p (mode n q u) = mode n q (mode m p u) + mode (m + n) ⁅p, q⁆ u +
    if m + n = 0 then ((m : K) * k) • ((1 / 24 : ℝ) * killingForm ℝ (Env hE) p q) • u else 0
  mode_vac : ∀ n, 0 ≤ n → ∀ p, mode n p vac = 0

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.Generated : Prop := ∀ N : Submodule K M, S.Stable N → S.vac ∈ N → N = ⊤

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.IsInvariant (F : LinearMap.BilinForm K M) : Prop :=
  ∀ n p u v, F (S.mode n p u) v = -F u (S.mode (-n) p v)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.IsEnergy (D : Module.End K M) : Prop :=
  (∀ n p u, D (S.mode n p u) = S.mode n p (D u) - (n : K) • S.mode n p u) ∧ D S.vac = 0

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.Stable (N : Submodule K M) : Prop := ∀ n p u, u ∈ N → S.mode n p u ∈ N
```

```lean
-- UniversalModule.lean
abbrev VacMod (S : Polarization K L) (U : Submodule K L) : Type _ :=
  TensorAlgebra K L ⧸ vacIdeal S U
```

```lean
-- LoopModule.lean
-- assumes hs : ∀ (u v : g), (Φ u) v = (Φ v) u; hi : ∀ (u v w : g), (Φ ⁅u, v⁆) w = (Φ u) ⁅v, w⁆
abbrev LoopVac : Type _ := VacMod (loopPol hs hi) (nonneg K g)
```

```lean
-- UniversalE6.lean
-- assumes hE : IsCarrier E
def levelForm : LinearMap.BilinForm K (K ⊗[ℝ] Env hE) :=
  k • LinearMap.BilinForm.baseChange K ((1 / 24 : ℝ) • killingForm ℝ (Env hE))

-- assumes hE : IsCarrier E
def Vk : Type _ := LoopVac (levelForm_symm hE K k) (levelForm_inv hE K k)

-- assumes hE : IsCarrier E
def vkMode (n : ℤ) : K ⊗[ℝ] Env hE →ₗ[K] Module.End K (Vk hE K k) :=
  loopMode (levelForm_symm hE K k) (levelForm_inv hE K k) n

def univ : AffineModule hE K (Vk hE K k) k where
  mode n :=
    { toFun := fun p => vkMode hE K k n (1 ⊗ₜ p)
      map_add' := fun p q => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r p => by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K r (1 ⊗ₜ[ℝ] p : K ⊗[ℝ] Env hE), map_smul]
        rfl }
  vac := VacMod.vac _ _
  comm m n p q u := by
    refine (loopMode_comm (levelForm_symm hE K k) (levelForm_inv hE K k) m n (1 ⊗ₜ p) (1 ⊗ₜ q)
      u).trans ?_
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, levelForm_tmul, one_mul]
    refine congrArg₂ (· + ·) rfl ?_
    split_ifs
    · have h : ∀ (r : ℝ) (u : Vk hE K k),
          ((m : K) * (k * (r • (1 : K)))) • u = ((m : K) * k) • r • u := fun r u => by
        rw [← algebraMap_smul K r u, smul_smul, Algebra.smul_def, mul_one, mul_assoc]
      exact h _ u
    · exact zero_smul K _
  mode_vac n hn p := loopMode_vac _ _ hn _

-- assumes hE : IsCarrier E
theorem univ_virasoro : ∃ L : ℤ → Module.End K (Vk hE K k), ∀ n, -1 ≤ n →
    (∀ m p u, L n ((univ hE K k).mode m p u) =
      (univ hE K k).mode m p (L n u) - (m : K) • (univ hE K k).mode (m + n) p u) ∧
    L n (univ hE K k).vac = 0

-- assumes hE : IsCarrier E
theorem univ_properties :
    (univ hE K k).Generated ∧ (∃ D, (univ hE K k).IsEnergy D) ∧
      ∃ F, (univ hE K k).IsInvariant F ∧ F (univ hE K k).vac (univ hE K k).vac = 1 ∧
        (∀ u v, F u v = F v u) ∧ ∀ F', (univ hE K k).IsInvariant F' →
          F' (univ hE K k).vac (univ hE K k).vac = 1 → F' = F

-- assumes hE : IsCarrier E
theorem univ_lift {M : Type*} [AddCommGroup M] [Module K M] [Module ℝ M] [IsScalarTower ℝ K M]
    (S : AffineModule hE K M k) : ∃ φ : Vk hE K k →ₗ[K] M, φ (univ hE K k).vac = S.vac ∧
      ∀ n p u, φ ((univ hE K k).mode n p u) = S.mode n p (φ u)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
theorem AffineModule.form_unique {F F' : LinearMap.BilinForm K M} (hF : S.IsInvariant F)
    (hF' : S.IsInvariant F') (hg : S.Generated) (h : F S.vac S.vac = F' S.vac S.vac) : F = F'

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
theorem AffineModule.form_symm {F : LinearMap.BilinForm K M} (hF : S.IsInvariant F)
    (hg : S.Generated) (u v : M) : F u v = F v u

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
theorem AffineModule.virasoro_unique {n : ℤ} {L L' : Module.End K M}
    (h : ∀ m p u, L (S.mode m p u) = S.mode m p (L u) - (m : K) • S.mode (m + n) p u)
    (h' : ∀ m p u, L' (S.mode m p u) = S.mode m p (L' u) - (m : K) • S.mode (m + n) p u)
    (h0 : L S.vac = 0) (h0' : L' S.vac = 0) (hg : S.Generated) : L = L'
```

## Theorem 9.9 (The level-six cubic primary)

(i) `Ŵ_d` does not depend on the order of the modes and is not 0; (ii) it is an `F₄`-invariant primary of weight three; (iii) (35); (iv) at `k = 6` its image in the simple quotient is not 0 and the coefficient is 27.

```lean
-- DerTrace.lean
-- assumes hE : IsCarrier E
theorem IsCarrier.trace_mul_der_der (hn : finrank ℝ V = 26) (z : V) {A A' : Module.End ℝ V}
    (hA : A ∈ E.kerDefect) (hA' : A' ∈ E.kerDefect) : trace ℝ V (E.L z * A * A') = 0
```

```lean
-- AffineE6.lean
-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.X (n : ℤ) (x : V) : Module.End K M := S.mode n (Env.mk 0 x)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.J (n : ℤ) (A : E.kerDefect) : Module.End K M := S.mode n (Env.mk A 0)
```

```lean
-- CubicE6.lean
-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.cubic : M := (6 : ℝ)⁻¹ • ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) •
  S.X (-1) (b i) (S.X (-1) (b j) (S.X (-1) (b l) S.vac))

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]; hn : Module.finrank ℝ V = 26
theorem AffineModule.level_six_cubic [DecidableEq ι] (hb : IsONB E b) :
    ((∀ (l : ι) (u : M), ∑ i, ∑ j, E.c (b i) (b j) (b l) •
        (S.X (-1) (b i) (S.X (-1) (b j) u) - S.X (-1) (b j) (S.X (-1) (b i) u)) = 0) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) v (S.X (-1) u (S.X (-1) w S.vac))) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) u (S.X (-1) w (S.X (-1) v S.vac))) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) v (S.X (-1) w (S.X (-1) u S.vac))) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) w (S.X (-1) u (S.X (-1) v S.vac))) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) w (S.X (-1) v (S.X (-1) u S.vac)))) ∧
    ((∀ A, S.J 0 A (S.cubic b) = 0) ∧ (∀ A, S.J 1 A (S.cubic b) = 0) ∧
      ∀ L : ℤ → Module.End K M,
        (∀ n, -1 ≤ n → ∀ m p u,
          L n (S.mode m p u) = S.mode m p (L n u) - (m : K) • S.mode (m + n) p u) →
        (∀ n, -1 ≤ n → L n S.vac = 0) →
        L 0 (S.cubic b) = (3 : K) • S.cubic b ∧ ∀ n, 1 ≤ n → L n (S.cubic b) = 0) ∧
    (∀ x, S.X 1 x (S.cubic b) =
      ((k + 6) / 4) • ∑ j, S.X (-1) (E.mul x (b j)) (S.X (-1) (b j) S.vac)) ∧
    (∀ x y, S.X 1 y (S.X 1 x (S.cubic b)) =
      ((k + 3) * (k + 6) / 4) • S.X (-1) (E.mul x y) S.vac) ∧
    (k = 6 → ∀ x y, S.X 1 y (S.X 1 x ((27 : K)⁻¹ • S.cubic b)) = S.X (-1) (E.mul x y) S.vac)
```

```lean
-- UniversalE6.lean
-- assumes hE : IsCarrier E
theorem univ_cubic_ne_zero (hn : finrank ℝ V = 26) (hb : IsONB E b) (k : K) :
    (univ hE K k).cubic b ≠ 0

-- assumes hE : IsCarrier E
theorem univ_primary (hn : finrank ℝ V = 26) (hb : IsONB E b) (k : K) :
    ∃ L : ℤ → Module.End K (Vk hE K k), (∀ n, -1 ≤ n →
        (∀ m p u, L n ((univ hE K k).mode m p u) =
          (univ hE K k).mode m p (L n u) - (m : K) • (univ hE K k).mode (m + n) p u) ∧
        L n (univ hE K k).vac = 0) ∧
      L 0 ((univ hE K k).cubic b) = (3 : K) • (univ hE K k).cubic b ∧
      (∀ n, 1 ≤ n → L n ((univ hE K k).cubic b) = 0) ∧
      (∀ A, (univ hE K k).J 0 A ((univ hE K k).cubic b) = 0) ∧
      ∀ A, (univ hE K k).J 1 A ((univ hE K k).cubic b) = 0
```

## Theorem 10.1 (The negative-level pair), the central charges, the conformal vectors and the top component **26**

`c = -26` at level -3 for `𝔣₄` and `𝔢₆`. The Sugawara vectors of `𝔣₄` and `𝔢₆` have the same image in `L₋₃(𝔢₆)`; for `k ≠ -9, -12` this holds exactly at `k = -3` and `k = 0`. In every vacuum module of `𝔢₆ = 𝔣₄ ⊕ 26` the vectors `X_{x,-1}|0⟩` are a top component of type **26** for the currents of `𝔣₄`, of conformal weight 1, and the Sugawara operator of `𝔣₄` has the value `6/(k+9)` on them, which is 1 only for `k = -3`. The simplicity of the image of `V⁻³(𝔣₄)` and the decomposition of `L₋₃(𝔢₆)` are not formalized.

```lean
-- Levels.lean
-- assumes [CharZero K]
theorem negative_level :
    sugawara (52 : K) 9 (-3) = -26 ∧ sugawara (78 : K) 12 (-3) = -26
```

```lean
-- ConformalPair.lean
-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.sqVec (b : Basis ι ℝ V) : M := ∑ i, S.X (-1) (b i) (S.X (-1) (b i) S.vac)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.sqDer (e : Basis κ ℝ E.kerDefect) : M :=
  ∑ a, S.J (-1) (e a) (S.J (-1) (e a) S.vac)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.sugaF (e : Basis κ ℝ E.kerDefect) : M := -((2 * (k + 9))⁻¹ • S.sqDer e)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def AffineModule.sugaE (b : Basis ι ℝ V) (e : Basis κ ℝ E.kerDefect) : M :=
  (2 * (k + 12))⁻¹ • ((2 : K) • S.sqVec b - S.sqDer e)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
theorem AffineModule.sugawara_modes (hn : finrank ℝ V = 26) (hb : IsONB E b)
    (he : ∀ i j, -normForm E (e i) (e j) = if i = j then 1 else 0) :
    (k ≠ -12 → ∀ p, S.mode 1 p (S.sugaE b e) = S.mode (-1) p S.vac) ∧
    (∀ n, 2 ≤ n → ∀ p, S.mode n p (S.sugaE b e) = 0) ∧
    (k ≠ -9 → ∀ A, S.J 1 A (S.sugaF e) = S.J (-1) A S.vac) ∧
    (∀ n, 2 ≤ n → ∀ p, S.mode n p (S.sugaF e) = 0) ∧
    (k ≠ -9 → ∀ x, S.X 1 x (S.sugaF e) = (12 / (2 * (k + 9))) • S.X (-1) x S.vac)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
theorem AffineModule.conformal_pair (hF : S.IsInvariant F) (h1 : F S.vac S.vac = 1)
    (hg : S.Generated) (hn : finrank ℝ V = 26) (hb : IsONB E b)
    (he : ∀ i j, -normForm E (e i) (e j) = if i = j then 1 else 0) (h9 : k ≠ -9) (h12 : k ≠ -12) :
    (S.sugaE b e - S.sugaF e ∈ rad F ↔ k = 0 ∨ k = -3) ∧
      (k = -3 → ∀ n, 1 ≤ n → ∀ p, S.mode n p (S.sugaE b e - S.sugaF e) = 0)

-- assumes hE : IsCarrier E
theorem univ_conformal_pair (hn : finrank ℝ V = 26) (hb : IsONB E b)
    (he : ∀ i j, -normForm E (e i) (e j) = if i = j then 1 else 0) {k : K} (h9 : k ≠ -9)
    (h12 : k ≠ -12) :
    ∃ D : Module.End K (Vk hE K k), (univ hE K k).IsEnergy D ∧
      ((∃ N : Submodule K (Vk hE K k), (univ hE K k).Stable N ∧ (∀ u ∈ N, D u ∈ N) ∧
        (univ hE K k).vac ∉ N ∧ (univ hE K k).sugaE b e - (univ hE K k).sugaF e ∈ N) ↔
          k = 0 ∨ k = -3) ∧
      (k = -3 → ∀ n, 1 ≤ n → ∀ p,
        (univ hE K k).mode n p ((univ hE K k).sugaE b e - (univ hE K k).sugaF e) = 0)
```

```lean
-- TopE6.lean
-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
theorem AffineModule.top_26 :
    (∀ (A : E.kerDefect) (x : V),
      S.J 0 A (S.X (-1) x S.vac) = S.X (-1) ((A : Module.End ℝ V) x) S.vac) ∧
    (∀ n : ℤ, 0 < n → ∀ (A : E.kerDefect) (x : V), S.J n A (S.X (-1) x S.vac) = 0) ∧
    ∀ D, S.IsEnergy D → ∀ x : V, D (S.X (-1) x S.vac) = S.X (-1) x S.vac

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
theorem AffineModule.top_26_weight (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X Y : Basis κ ℝ E.kerDefect)
    (hXY : ∀ a b, normForm E (X a) (Y b) = if a = b then 1 else 0) (L0 : Module.End K M)
    (hk : k + 9 ≠ 0)
    (hsug : ∀ u, (∀ n : ℤ, 0 < n → ∀ B, S.J n B u = 0) →
      (2 * (k + 9)) • L0 u = ∑ a, S.J 0 (Y a) (S.J 0 (X a) u)) :
    (∀ x : V, L0 (S.X (-1) x S.vac) = (6 / (k + 9)) • S.X (-1) x S.vac) ∧
      ∀ D, S.IsEnergy D → ∀ x : V, S.X (-1) x S.vac ≠ 0 →
        L0 (S.X (-1) x S.vac) = D (S.X (-1) x S.vac) → k = -3
```

## Theorem 10.2 (The norm and the null levels of the cubic)

(35a) `(Ŵ_d, Ŵ_d) = -(91/72)k(k+3)(k+6)`, and the image of `Ŵ_d` in the simple quotient is 0 exactly for `k = 0, -3, -6`.

```lean
-- AffineE6.lean
def AffineModule.rad (F : LinearMap.BilinForm K M) : Submodule K M := LinearMap.ker
    (LinearMap.flip F)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]; hF : S.IsInvariant F; hg : S.Generated
theorem AffineModule.rad_maximal {D : Module.End K M} (hD : S.IsEnergy D) (h1 : F S.vac S.vac = 1) :
    S.Stable (rad F) ∧ (∀ u ∈ rad F, D u ∈ rad F) ∧ S.vac ∉ rad F ∧
      ∀ N : Submodule K M, S.Stable N → (∀ u ∈ N, D u ∈ N) → S.vac ∉ N → N ≤ rad F
```

```lean
-- CubicE6.lean
-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]; hn : Module.finrank ℝ V = 26;
--   hF : S.IsInvariant F; h1 : (F S.vac) S.vac = 1
theorem AffineModule.norm_cubic [DecidableEq ι] (hb : IsONB E b) :
    F (S.cubic b) (S.cubic b) = -(91 / 72) * k * (k + 3) * (k + 6)

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]; hn : Module.finrank ℝ V = 26;
--   hF : S.IsInvariant F; h1 : (F S.vac) S.vac = 1
theorem AffineModule.null_levels [DecidableEq ι] (hg : S.Generated) {D : Module.End K M}
    (hD : S.IsEnergy D)
    (hb : IsONB E b) :
    F (S.cubic b) (S.cubic b) = -(91 / 72) * k * (k + 3) * (k + 6) ∧
      (S.cubic b ∈ rad F ↔ k = 0 ∨ k = -3 ∨ k = -6) ∧
      ((∃ N : Submodule K M, S.Stable N ∧ (∀ u ∈ N, D u ∈ N) ∧ S.vac ∉ N ∧ S.cubic b ∈ N) ↔
        k = 0 ∨ k = -3 ∨ k = -6)
```

```lean
-- UniversalE6.lean
-- assumes hE : IsCarrier E
theorem univ_null_levels (hn : finrank ℝ V = 26) (hb : IsONB E b) (k : K) :
    ∃ (D : Module.End K (Vk hE K k)) (F : LinearMap.BilinForm K (Vk hE K k)),
      (univ hE K k).IsEnergy D ∧ (univ hE K k).IsInvariant F ∧
      F (univ hE K k).vac (univ hE K k).vac = 1 ∧ (univ hE K k).cubic b ≠ 0 ∧
      F ((univ hE K k).cubic b) ((univ hE K k).cubic b) = -(91 / 72) * k * (k + 3) * (k + 6) ∧
      ((∃ N : Submodule K (Vk hE K k), (univ hE K k).Stable N ∧ (∀ u ∈ N, D u ∈ N) ∧
          (univ hE K k).vac ∉ N ∧ (univ hE K k).cubic b ∈ N) ↔ k = 0 ∨ k = -3 ∨ k = -6) ∧
      (k = -6 → ∀ n, 1 ≤ n → ∀ p, (univ hE K k).mode n p ((univ hE K k).cubic b) = 0)
```

## Remark 10.1, the norm in every row

`(Ŵ_d, Ŵ_d) = -(κk/6)(κk/2 + 3δ/16)(2κk + 3δ/8) n(n+2)/12` for `n = 3δ + 2`; in Lean `ℓ = κk`.

```lean
-- Affine.lean
structure VacuumModule (hE : IsCarrier E) (K M : Type*) [Field K] [Algebra ℝ K] [AddCommGroup M]
    [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] (ℓ : K) where
  /-- The modes of `V`. -/
  X : ℤ → V →ₗ[ℝ] Module.End K M
  /-- The modes of the derivations. -/
  J : ℤ → E.kerDefect →ₗ[ℝ] Module.End K M
  /-- The vacuum. -/
  vac : M
  comm_X_X : ∀ m n x y u, X m x (X n y u) = X n y (X m x u) + J (m + n) (innerDer hE x y) u +
    if m + n = 0 then ((m : K) * ℓ) • E.B x y • u else 0
  comm_J_X : ∀ m n (A : E.kerDefect) x u, J m A (X n x u) =
    X n x (J m A u) + X (m + n) ((A : Module.End ℝ V) x) u
  comm_J_J : ∀ m n (A A' : E.kerDefect) u, J m A (J n A' u) =
    J n A' (J m A u) + J (m + n) ⁅A, A'⁆ u + if m + n = 0 then ((m : K) * ℓ) •
      (12 / ((finrank ℝ V : ℝ) + 10) * trace ℝ V ((A : Module.End ℝ V) * A')) • u else 0
  X_vac : ∀ n, 0 ≤ n → ∀ x, X n x vac = 0
  J_vac : ∀ n, 0 ≤ n → ∀ A, J n A vac = 0

-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]
def VacuumModule.cubic : M := (6 : ℝ)⁻¹ • cSum E b S.three
```

```lean
-- AffineForm.lean
-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]; hb : IsONB E b
theorem VacuumModule.norm_cubic {F : LinearMap.BilinForm K M}
    (hF : ∀ x u v, F (S.X (-1) x u) v = -F u (S.X 1 x v)) (h1 : F S.vac S.vac = 1) :
    F (S.cubic b) (S.cubic b) = -(ℓ / 6 *
      (ℓ / 2 + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 16)) *
      (2 * ℓ + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 8)) *
      algebraMap ℝ K ((finrank ℝ V : ℝ) * ((finrank ℝ V : ℝ) + 2) / 12))
```

## Theorem 10.3 (The cubic is singular at level minus six)

At `k = -6` every positive mode annihilates `Ŵ_d`, so it generates a proper submodule and its image in the simple quotient is 0.

```lean
-- CubicE6.lean
-- assumes hE : IsCarrier E; [IsScalarTower ℝ K M]; hn : Module.finrank ℝ V = 26
theorem AffineModule.singular_minus_six [DecidableEq ι] (hb : IsONB E b) (hk : k = -6) :
    (∀ n, 1 ≤ n → ∀ p, S.mode n p (S.cubic b) = 0) ∧
      ∀ D, S.IsEnergy D → S.vac ≠ 0 →
        ∃ N : Submodule K M, S.Stable N ∧ S.cubic b ∈ N ∧ S.vac ∉ N
```

## Proposition 10.4 (Central-charge sign involution)

`σ(k) = -hk/(2k+h)` is an involution that reverses the sign of the central charge, `σ(9) = -3` for `𝔣₄` and `σ(6) = -3` for `𝔢₆`.

```lean
-- Levels.lean
def levelMap (h k : K) : K := k / (k + h)

def levelFlip (h k : K) : K := -(h * k) / (2 * k + h)

-- assumes [CharZero K]
theorem sign_involution {h : K} (hh : h ≠ 0) :
    (∀ k, k ≠ -h → k ≠ -h / 2 →
      (levelFlip h k ≠ -h ∧ levelFlip h k ≠ -h / 2) ∧ levelFlip h (levelFlip h k) = k ∧
      levelMap h (levelFlip h k) = -levelMap h k ∧
      (∀ D, sugawara D h (levelFlip h k) = -sugawara D h k) ∧
      ∀ l, l ≠ -h → levelMap h l = -levelMap h k → l = levelFlip h k) ∧
    Set.InjOn (levelMap h) {k | k ≠ -h} ∧
    (∀ l, l ≠ -h → levelMap h l ≠ -levelMap h (-h / 2)) ∧
    levelFlip (9 : K) 9 = -3 ∧ levelFlip (12 : K) 6 = -3
```

## Proposition 11.1 (The invariant primary plane at c = 26)

In rank 27 with background charge `η` along the radial direction the invariant primaries of weight three form a plane; at `c = 26` it is spanned by `W_d` and a field with `B/A = -1/13`; the determinant has `B/A = -3/2` and is outside for every real `η`.

```lean
-- PrimaryPlane.lean
def invStates27 (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) (K : Type*) [Field K] [CharZero K]
    [Algebra ℝ K] {r : K} (hr : 3 * r ^ 2 = 1) : Submodule K (Fock (Unit ⊕ ι) K) where
  carrier := {p | vir (basisK (E := E) b K hr) 0 p = (3 : K) • p ∧ ∀ g ∈ Aut E,
    fockMap (basisK (E := E) b K hr) (extend (E := E.baseChange K) (ext K g)).toLinearMap p = p}
  add_mem' {p r} hp hr := ⟨by rw [map_add, hp.1, hr.1, smul_add], fun g hg => by
    rw [map_add, hp.2 g hg, hr.2 g hg]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun _ _ => map_zero _⟩
  smul_mem' a p hp := ⟨by rw [map_smul, hp.1, smul_comm], fun g hg => by
    rw [map_smul, hp.2 g hg]⟩

def primary27 (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) (K : Type*) [Field K] [CharZero K]
    [Algebra ℝ K] {r : K} (hr : 3 * r ^ 2 = 1) (η : K) : Submodule K (Fock (Unit ⊕ ι) K) where
  carrier := {p | p ∈ invStates27 E b K hr ∧ ∀ n : ℤ, 1 ≤ n →
    virB (basisK (E := E) b K hr) (radial (E.baseChange K) r) η n p = 0}
  add_mem' {p r} hp hr := ⟨Submodule.add_mem _ hp.1 hr.1, fun n hn => by
    rw [map_add, hp.2 n hn, hr.2 n hn, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => map_zero _⟩
  smul_mem' a p hp := ⟨Submodule.smul_mem _ a hp.1, fun n hn => by
    rw [map_smul, hp.2 n hn, smul_zero]⟩

def psiL (E : EiconalAlgebra ℝ V) (hr : 3 * r ^ 2 = 1) :
    (Fin 6 → K) →ₗ[K] Fock (Unit ⊕ ι) K where
  toFun c := psi (E.baseChange K) (b.baseChange K) hr (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  map_add' c c' := by simp only [psi, Pi.add_apply]; module
  map_smul' a c := by simp only [psi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module

-- assumes hE : IsCarrier E; [CharZero K]; hr : 3 * r ^ 2 = 1; hb : IsONB E b
theorem invStates27_eq : invStates27 E b K hr = LinearMap.range (psiL b E hr)

-- assumes hE : IsCarrier E; [CharZero K]; hr : 3 * r ^ 2 = 1; hb : IsONB E b
theorem IsCarrier.primary_plane (hn : finrank ℝ V = 26) (η : K) :
    finrank K (invStates27 E b K hr) = 6 ∧ finrank K (primary27 E b K hr η) = 2 ∧
      (∀ p, p ∈ primary27 E b K hr η ↔ ∃ t D : K, p = psi (E.baseChange K) (b.baseChange K) hr
        (26 * t) (-(3 - 12 * η ^ 2) * t) D (78 * η * t) (52 * η ^ 2 * t)
          (-η * (3 - 12 * η ^ 2) * t)) ∧
      (27 - 12 * η ^ 2 = 26 → ∀ A B D P F G : K,
        psi (E.baseChange K) (b.baseChange K) hr A B D P F G ∈ primary27 E b K hr η →
          B = -1 / 13 * A) ∧
      ∀ η₀ : ℝ, η = algebraMap ℝ K η₀ → ∀ s D P F G : K, s ≠ 0 →
        psi (E.baseChange K) (b.baseChange K) hr (s * r ^ 3) (s * -(r / 2)) D P F G ∉
          primary27 E b K hr η
```

## Appendix B, the harmonic projection and formula (39)

`ΔN = -24a`, `Δ[a(3a² + q(x,x))] = 58a`, `N_harm = N + (12/29)a(3a² + q(x,x))`; `c(η) = 27 - 12η²`.

```lean
-- PrimaryPlane.lean
-- assumes hE : IsCarrier E; hb : IsONB E b; hr : 3 * r ^ 2 = 1
theorem laplacians (z : E.J) :
    lap (basis27 E b hr) E.norm z = (2 - (finrank ℝ V : ℝ)) * z.re ∧
      lap (basis27 E b hr) (fun z : E.J => z.re * (3 * z.re ^ 2 + E.B z.im z.im)) z =
        (6 + 2 * (finrank ℝ V : ℝ)) * z.re

-- assumes hE : IsCarrier E; hb : IsONB E b; hr : 3 * r ^ 2 = 1
theorem harmonic_projection (hn : finrank ℝ V = 26) (t : ℝ) :
    ((∀ z, lap (basis27 E b hr)
        (fun z => E.norm z + t * (z.re * (3 * z.re ^ 2 + E.B z.im z.im))) z = 0) ↔ t = 12 / 29) ∧
      ∃ A B : ℝ, (∀ (s : ℝ) (x : V), E.norm (s • radial E r + J.ofV E x) + 12 / 29 *
        ((s • radial E r + J.ofV E x).re * (3 * (s • radial E r + J.ofV E x).re ^ 2 +
          E.B (s • radial E r + J.ofV E x).im (s • radial E r + J.ofV E x).im)) =
            A * s ^ 3 + B * (s * E.B x x) + E.C x) ∧ B / A = -3 / 26 ∧
        (r = 1 / √3 → A = 65 / (87 * √3) ∧ B = -5 / (58 * √3))
```

```lean
-- Rank27.lean
-- assumes [CharZero k]; hr : 3 * r ^ 2 = 1;
--   hb : ∀ (i j : ι), (E.B (b i)) (b j) = if i = j then 1 else 0
theorem central_charge (η : k) :
    let ω := conformalVector (basis27 E b hr) + η • mode (basis27 E b hr) (-2) (radial E r) 1
    virB (basis27 E b hr) (radial E r) η 0 ω = (2 : k) • ω ∧
      virB (basis27 E b hr) (radial E r) η 1 ω = 0 ∧
      virB (basis27 E b hr) (radial E r) η 2 ω =
        (((finrank k V : k) + 1 - 12 * η ^ 2) / 2) • 1
```

## Proposition B.1 (The rank-27 background-charge no-go)

The state (40) is a primary of weight three if and only if (41) `E = 3ηA`, `F = 2η²A`, `G = ηB`, `(3-12η²)A + 26B = 0`; the consequences (i)–(iii).

```lean
-- Rank27.lean
def psi (hr : 3 * r ^ 2 = 1) (A B D P F G : k) : Fock (Unit ⊕ ι) k :=
  let a : ℤ → E.J →ₗ[k] Module.End k (Fock (Unit ⊕ ι) k) := mode (basis27 E b hr)
  A • a (-1) (radial E r) (a (-1) (radial E r) (a (-1) (radial E r) 1)) +
    B • a (-1) (radial E r) (∑ i, a (-1) (J.ofV E (b i)) (a (-1) (J.ofV E (b i)) 1)) +
    D • ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) •
      a (-1) (J.ofV E (b i)) (a (-1) (J.ofV E (b j)) (a (-1) (J.ofV E (b l)) 1)) +
    P • a (-2) (radial E r) (a (-1) (radial E r) 1) + F • a (-3) (radial E r) 1 +
    G • ∑ i, a (-2) (J.ofV E (b i)) (a (-1) (J.ofV E (b i)) 1)

-- assumes [CharZero k]; hr : 3 * r ^ 2 = 1;
--   hb : ∀ (i j : ι), (E.B (b i)) (b j) = if i = j then 1 else 0
theorem psi_primary_iff [Nontrivial V] (h0 : ∀ x, LinearMap.trace k V (E.L x) = 0)
    (η A B D P F G : k) :
    (vir (basis27 E b hr) 0 (psi E b hr A B D P F G) = (3 : k) • psi E b hr A B D P F G) ∧
    ((∀ n : ℤ, 1 ≤ n → virB (basis27 E b hr) (radial E r) η n (psi E b hr A B D P F G) = 0) ↔
      P = 3 * η * A ∧ F = 2 * η ^ 2 * A ∧ G = η * B ∧
        (3 - 12 * η ^ 2) * A + (finrank k V : k) * B = 0)
```

```lean
-- PrimaryPlane.lean
-- assumes hr : 3 * r ^ 2 = 1
theorem nogo_consequences :
    (∀ s : ℝ, ∀ x : V, E.norm (s • radial E r + J.ofV E x) =
      r ^ 3 * s ^ 3 + -(r / 2) * (s * E.B x x) + E.C x) ∧ -(r / 2) / r ^ 3 = -3 / 2 ∧
    ∀ (K : Type*) [Field K] [CharZero K] (η A B : K), A ≠ 0 →
      (η = 0 → (27 - 12 * η ^ 2 = 27 ∧ ((3 - 12 * η ^ 2) * A + 26 * B = 0 ↔ B / A = -3 / 26))) ∧
      (27 - 12 * η ^ 2 = 26 → (η ^ 2 = 1 / 12 ∧
        ((3 - 12 * η ^ 2) * A + 26 * B = 0 ↔ B / A = -1 / 13))) ∧
      (B / A = -3 / 2 → ((3 - 12 * η ^ 2) * A + 26 * B = 0 ↔ η ^ 2 = -3) ∧
        (η ^ 2 = -3 ↔ 27 - 12 * η ^ 2 = 63))
```
