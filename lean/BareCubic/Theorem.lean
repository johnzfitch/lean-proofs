/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 13.1 (Bare cubic on a 27-space).

Let `k` be algebraically closed of characteristic zero, `dim W = 27`, and let `N ≠ 0` be a cubic
form on `W` whose stabilizer `𝔥_N` in `𝔤𝔩(W)` has dimension 78 and acts irreducibly. A cubic form is
given by its symmetric trilinear form `F`, with `N(x) = F(x,x,x)`, and `𝔥_N` is `cubicStab F`.

The paper finds the type of `𝔥_N` from the classification of the simple Lie algebras and the
dimensions of their modules, and then uses the decomposition of `S²(27)`. The proof here goes the
other way and uses no classification. The traces of the Casimir operator give the adjoint identity
of `N` (`exists_adjoint`), Springer's construction gives a cubic norm structure on `W` for each `e`
with `N(e) ≠ 0` (`exists_springer`), and `dim 𝔥_N = 78` shows that the algebra is an Albert algebra,
which is isomorphic to `H₃(𝕆)`. So `N` is the Cartan cubic, and `𝔥_N` is the stabilizer of the
Cartan cubic, which is of type `E₆` by the generators of `TypeE6.lean`.
-/
import BareCubic.AdjointIdentity
import BareCubic.CartanCubic
import BareCubic.Minimal

namespace BareCubic

open Module EiconalAlgebra F4Rigidity LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

-- unfolding the model in unification is slow
attribute [local irreducible] albertModel

universe w

variable {k W : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W]
  {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k}

/-- If the norm of a cubic norm structure `D` is `a F(x,x,x)`, then its trilinear form is
`a F`. -/
lemma n_eq_smul (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y)
    (D : CubicNorm k W) {a : k} (h : ∀ x, D.norm x = a * F x x x) (x y z : W) :
    D.n x y z = a * F x y z :=
  trilinear_eq h12 h23 D.n_swap D.n_swap' LinearMap.id h x y z

/-- Two cubic norm structures with the same norm and the same base point have the same bilinear
trace. -/
lemma T_eq_of_norm {D D' : CubicNorm k W} (h : ∀ x, D'.norm x = D.norm x) (he : D'.e = D.e) :
    D'.T = D.T := by
  have h1 : ∀ x y z, D'.n x y z = D.n x y z := fun x y z => by
    rw [n_eq_smul (a := 1) D.n_swap D.n_swap' D' fun x => (h x).trans (one_mul _).symm, one_mul]
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [CubicData.T_apply, CubicData.T_apply]
  simp only [CubicData.tr_apply, CubicData.S, h1, he]

/-- Two cubic norm structures on one space whose norms are proportional: the product of the second
is the product `x ∘_u y = x∘(u∘y) + y∘(u∘x) - u∘(x∘y)` of an isotope of the first. This is
`CubicNorm.isotopic_of_norm` with the identity as the bijection. -/
theorem prod_eq_isoProd {D D' : CubicNorm k W} (hT : D.T.Nondegenerate) (hT' : D'.T.Nondegenerate)
    {c : k} (h : ∀ x, D'.norm x = c * D.norm x) :
    ∃ u, D.norm u ≠ 0 ∧ ∀ x y, D'.prod x y = D.isoProd u x y := by
  have h1 : c * D.norm D'.e = 1 := by rw [← h]; exact D'.norm_e
  have hc : c ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hu : D.norm (c • D.sharp D'.e) = c := by
    rw [D.norm_smul, D.norm_sharp]
    linear_combination c * (c * D.norm D'.e + 1) * h1
  have hu0 : D.norm (c • D.sharp D'.e) ≠ 0 := by rw [hu]; exact hc
  refine ⟨c • D.sharp D'.e, hu0, fun x y => ?_⟩
  rw [← D.isotope_prod hT _ hu0]
  refine (CubicNorm.prod_of_norm (LinearEquiv.refl k W) (fun z => ?_) ?_ hT' x y).symm
  · rw [CubicNorm.isotope_norm, hu]
    exact h z
  · have h2 : c⁻¹ * c ^ 2 * D.norm D'.e = 1 := by
      field_simp
      linear_combination h1
    rw [LinearEquiv.refl_apply, CubicNorm.isotope_e, hu, D.sharp_smul, D.sharp_sharp, smul_smul,
      smul_smul, h2, one_smul]

section Existence

variable [IsAlgClosed k]

/-- Under the hypotheses of Theorem 13.1, every `e` with `N(e) ≠ 0` is the base point of a cubic
norm structure on `W` with the norm `N/N(e)` and a nondegenerate bilinear trace. -/
theorem exists_springer (hW : finrank k W = 27) (h12 : ∀ x y z, F x y z = F y x z)
    (h23 : ∀ x y z, F x y z = F x z y) (hd : finrank k (cubicStab F) = 78)
    (hirr : ActsIrr (cubicStab F)) {e : W} (he : F e e e ≠ 0) :
    ∃ D : CubicNorm k W, D.e = e ∧ (∀ x, D.norm x = F x x x / F e e e) ∧ D.T.Nondegenerate := by
  have : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  have hF : F ≠ 0 := fun h => he (by rw [h]; rfl)
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have : IsKilling k (cubicStab F) :=
    isKilling_of_irr _ hirr fun _ ha => scalar_eq_zero_of_mem hF ha
  have : LieModule.IsIrreducible k (cubicStab F) W := LieModule.IsIrreducible.mk fun N hN =>
    (LieSubmodule.toSubmodule_eq_top N).1 ((hirr N.toSubmodule fun X hX u hu =>
      N.lie_mem (x := (⟨X, hX⟩ : cubicStab F)) hu).resolve_left fun h =>
        hN ((LieSubmodule.toSubmodule_eq_bot N).1 h))
  have hinv : InvariantCubic (cubicStab F) F := fun X x y z => X.2 x y z
  obtain ⟨G, g12, -, -, hG⟩ := exists_adjoint hW hd hinv h12 h23 hF
  set c := F e e e with hc
  have h12' : ∀ x y z, (c⁻¹ • F) x y z = (c⁻¹ • F) y x z := fun x y z => by
    simp only [LinearMap.smul_apply, h12 x y z]
  have h23' : ∀ x y z, (c⁻¹ • F) x y z = (c⁻¹ • F) x z y := fun x y z => by
    simp only [LinearMap.smul_apply, h23 x y z]
  have g12' : ∀ x y z, (c • G) x y z = (c • G) y x z := fun x y z => by
    simp only [LinearMap.smul_apply, g12 x y z]
  have hG' : AdjointIdentity (c⁻¹ • F) (c • G) := fun x η => by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hG x η]
    field_simp
  have he' : (c⁻¹ • F) e e e = 1 := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← hc,
      inv_mul_cancel₀ he]
  refine ⟨springer h12' h23' g12' hG' he', rfl, fun x => ?_, springer_nondegenerate _ _ _ _ _⟩
  rw [springer_norm, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    div_eq_inv_mul]

variable (hW : finrank k W = 27) (h12 : ∀ x y z, F x y z = F y x z)
  (h23 : ∀ x y z, F x y z = F x z y) (h0 : F ≠ 0) (hd : finrank k (cubicStab F) = 78)
  (hirr : ActsIrr (cubicStab F))

include hW h12 h23 hd hirr in
/-- Under the hypotheses of Theorem 13.1, every cubic norm structure on `W` whose norm is a multiple
of `N` has a nondegenerate bilinear trace, and it is an Albert algebra, isomorphic to `H₃(𝕆)`. -/
theorem isAlbert_of_norm (D : CubicNorm k W) {a : k} (h : ∀ x, D.norm x = a * F x x x) :
    D.T.Nondegenerate ∧ finrank k D.V₀ = 26 ∧ IsAlbert k D.toEiconal.J ∧
      Nonempty (JordanEquiv k D.toEiconal.J (Herm3 k)) := by
  have : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  have h1 := D.norm_e
  rw [h] at h1
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have he : F D.e D.e D.e ≠ 0 := right_ne_zero_of_mul_eq_one h1
  obtain ⟨D', e1, e2, e3⟩ := exists_springer hW h12 h23 hd hirr he
  have hT : D.T.Nondegenerate := by
    rwa [T_eq_of_norm (D := D') (D' := D) (fun x => ?_) e1.symm]
    rw [h, e2, eq_div_iff he]
    linear_combination F x x x * h1
  have h2 : finrank k (cubicStab D.n) = 78 := by
    rw [← hd]
    exact (finrank_cubicStab_conj (LinearEquiv.refl k W) ha (n_eq_smul h12 h23 D h)).symm
  obtain ⟨h3, h4⟩ := isAlbert_of_finrank D hT hW h2
  refine ⟨hT, h3, h4, ?_⟩
  obtain ⟨f⟩ := albert_unique_of_isAlgClosed (D.toEiconal_nondegenerate hT)
    (albertModel_nondegenerate k) h3 (finrank_albertModel k) h4 (albert_branch_occurs k).2.2.1
  exact ⟨f.trans (albertModelEquiv k)⟩

include hW h12 h23 h0 hd hirr in
/-- Under the hypotheses of Theorem 13.1 there is a linear bijection of `W` with the unitization of
`albertModel`, which is `H₃(𝕆)`, that carries `N` to the norm. -/
theorem exists_equiv_model : ∃ g : W ≃ₗ[k] (albertModel k).J,
    ∀ x y z, (albertModel k).cubicNorm.n (g x) (g y) (g z) = 1 * F x y z := by
  have : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e, he⟩ := exists_ne_zero h12 h23 h0
  obtain ⟨D, -, h1, -⟩ := exists_springer hW h12 h23 hd hirr he
  obtain ⟨hT, h2, h3, -⟩ := isAlbert_of_norm hW h12 h23 hd hirr D (a := (F e e e)⁻¹)
    fun x => by rw [h1, div_eq_inv_mul]
  obtain ⟨g, hg, -⟩ := exists_isometry_albert (D.toEiconal_nondegenerate hT)
    (albertModel_nondegenerate k) h2 (finrank_albertModel k) h3 (albert_branch_occurs k).2.2.1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (F e e e) (n := 3) (by norm_num)
  have ht0 : t ≠ 0 := fun h => he (by rw [← ht, h]; norm_num)
  refine ⟨(D.unitizationEquiv.symm.trans g).trans (LinearEquiv.smulOfNeZero k _ t ht0),
    trilinear_eq h12 h23 (albertModel k).cubicNorm.n_swap (albertModel k).cubicNorm.n_swap'
      (LinearEquiv.toLinearMap _) fun x => ?_⟩
  have hnorm : ∀ z, (albertModel k).cubicNorm.norm z = (albertModel k).norm z :=
    (albertModel k).cubicData_norm
  have h4 : (albertModel k).cubicNorm.norm (t • g (D.unitizationEquiv.symm x)) =
      1 * F x x x := by
    rw [CubicNorm.norm_smul, hnorm, hg, ← D.unitizationEquiv_norm,
      LinearEquiv.apply_symm_apply, h1, ht, one_mul]
    field_simp
  exact h4

include hW h12 h23 h0 hd hirr in
/-- Theorem 13.1 (i): the stabilizer is of type `E₆`, and `W` is the module `H₃(𝕆)`. -/
theorem stabilizer_isTypeE6 : (∃ _ : FiniteDimensional k (cubicStab F), IsTypeE6 k (cubicStab F)) ∧
    ∃ g : W ≃ₗ[k] (albertModel k).J, ∀ X, X ∈ cubicStab F ↔ g.conj X ∈ e6 k := by
  have : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨g, hg⟩ := exists_equiv_model hW h12 h23 h0 hd hirr
  have hg' := mem_cubicStab_conj g one_ne_zero hg
  obtain ⟨f⟩ := nonempty_lieEquiv g hg'
  exact ⟨⟨inferInstance, isTypeE6_of_equiv_e6 f.symm⟩, g, hg'⟩

include hW h12 h23 h0 hd hirr in
/-- Theorem 13.1 (ii), first part: in suitable coordinates `N` is the Cartan cubic. -/
theorem exists_cartanCubic : ∃ g : W ≃ₗ[k] Herm3 k, ∀ x, F x x x = cartanCubic (g x) := by
  obtain ⟨g, hg⟩ := exists_equiv_model hW h12 h23 h0 hd hirr
  refine ⟨g.trans (albertModelEquiv k).toLinearEquiv, fun x => ?_⟩
  have h1 := hg x x x
  rw [one_mul] at h1
  have h2 := (albertModel k).cubicData_norm (g x)
  have h3 := cartanCubic_apply (g x)
  exact h1.symm.trans (h2.trans h3.symm)

include hW h12 h23 hd hirr in
/-- Theorem 13.1 (ii), second part: let the norm of `D` be a multiple of `N`. Then the cubic norm
structures on `W` whose norm is a multiple of `N` are the isotopes `(W, ∘_u)`, `N(u) ≠ 0`, of `D`,
on the same space `W`. So `N` fixes the isotopy class of `D` on `W`. -/
theorem isotopes_of_norm (D : CubicNorm k W) {a : k} (h : ∀ x, D.norm x = a * F x x x)
    (D' : CubicNorm k W) : (∃ a', ∀ x, D'.norm x = a' * F x x x) ↔
      ∃ u, D.norm u ≠ 0 ∧ ∀ x y, D'.prod x y = D.isoProd u x y := by
  have hT := (isAlbert_of_norm hW h12 h23 hd hirr D h).1
  have h1 := D.norm_e
  rw [h] at h1
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h1
  constructor
  · rintro ⟨a', h'⟩
    refine prod_eq_isoProd (c := a' * a⁻¹) hT (isAlbert_of_norm hW h12 h23 hd hirr D' h').1
      fun x => ?_
    rw [h, h']
    field_simp
  · rintro ⟨u, hu, h'⟩
    refine ⟨D.norm u * a, fun x => ?_⟩
    have h2 := CubicNorm.norm_of_prod (LinearEquiv.refl k W)
      (fun x y => ((D.isotope_prod hT u hu x y).trans (h' x y).symm))
      (CubicNorm.isotope_nondegenerate hT u hu) (by omega) x
    rw [LinearEquiv.refl_apply, CubicNorm.isotope_norm] at h2
    rw [h2, mul_assoc, ← h]

include hW h12 h23 hd hirr in
/-- Theorem 13.1 (iii): every `e` with `N(e) ≠ 0` is the unit of exactly one Albert algebra on `W`
with the norm `N/N(e)`. -/
theorem exists_unital {e : W} (he : F e e e ≠ 0) :
    ∃ D : CubicNorm k W, (D.e = e ∧ ∀ x, D.norm x = F x x x / F e e e) ∧
      (∀ D' : CubicNorm k W, D'.e = e → (∀ x, D'.norm x = F x x x / F e e e) →
        ∀ x y, D'.prod x y = D.prod x y) ∧
      IsAlbert k D.toEiconal.J ∧ Nonempty (JordanEquiv k D.toEiconal.J (Herm3 k)) := by
  obtain ⟨D, h1, h2, h3⟩ := exists_springer hW h12 h23 hd hirr he
  have h4 := (isAlbert_of_norm hW h12 h23 hd hirr D (a := (F e e e)⁻¹) fun x => by
    rw [h2, div_eq_inv_mul]).2.2
  exact ⟨D, ⟨h1, h2⟩, fun D' e' n' x y => CubicNorm.prod_of_norm (D := D') (D' := D)
    (LinearEquiv.refl k W) (fun x => (h2 x).trans (n' x).symm) (e'.trans h1.symm) h3 x y, h4⟩

end Existence

/-- Theorem 13.1 (Bare cubic on a 27-space). Let `k` be algebraically closed of characteristic zero,
let `W` be 27-dimensional, and let `N(x) = F(x,x,x)` be a nonzero cubic form on `W`, given by its
symmetric trilinear form `F`. Assume that the infinitesimal stabilizer `𝔥_N = cubicStab F` has
dimension 78 and acts irreducibly on `W`. Then:

* (i) `𝔥_N` is a simple Lie algebra of type `E₆`, and `W` is a minimal module: there is a linear
  bijection of `W` with `H₃(𝕆)`, in the coordinates of `albertModel`, that carries `𝔥_N` onto the
  stabilizer `e6 k` of the norm, and every nontrivial module of `𝔥_N` has dimension at least 27.
* (ii) `N` is the Cartan cubic in suitable coordinates. There is a cubic norm structure `D` on `W`
  whose norm is a multiple of `N`. Each such `D` is an Albert algebra, and the cubic norm structures
  on `W` whose norm is a multiple of `N` are the isotopes of `D`, with the product
  `x ∘_u y = x∘(u∘y) + y∘(u∘x) - u∘(x∘y)` on the same space `W` for a `u` with `N(u) ≠ 0`.
* (iii) For every `e` with `N(e) ≠ 0` there is a cubic norm structure on `W` with the unit `e` and
  the norm `N/N(e)`. Its product is unique, and it is an Albert algebra, isomorphic to `H₃(𝕆)`. -/
theorem bare_cubic_27 [IsAlgClosed k] (hW : finrank k W = 27) (h12 : ∀ x y z, F x y z = F y x z)
    (h23 : ∀ x y z, F x y z = F x z y) (h0 : F ≠ 0) (hd : finrank k (cubicStab F) = 78)
    (hirr : ActsIrr (cubicStab F)) :
    ((∃ _ : FiniteDimensional k (cubicStab F), IsTypeE6 k (cubicStab F)) ∧
      (∃ g : W ≃ₗ[k] (albertModel k).J, ∀ X, X ∈ cubicStab F ↔ g.conj X ∈ e6 k) ∧
      ∀ (M : Type w) [AddCommGroup M] [Module k M] [FiniteDimensional k M]
        [LieRingModule (cubicStab F) M] [LieModule k (cubicStab F) M],
        ¬ LieModule.IsTrivial (cubicStab F) M → 27 ≤ finrank k M) ∧
    ((∃ g : W ≃ₗ[k] Herm3 k, ∀ x, F x x x = cartanCubic (g x)) ∧
      (∃ (D : CubicNorm k W) (a : k), ∀ x, D.norm x = a * F x x x) ∧
      ∀ (D : CubicNorm k W) (a : k), (∀ x, D.norm x = a * F x x x) →
        IsAlbert k D.toEiconal.J ∧ ∀ D' : CubicNorm k W, (∃ a', ∀ x, D'.norm x = a' * F x x x) ↔
          ∃ u, D.norm u ≠ 0 ∧ ∀ x y, D'.prod x y = D.isoProd u x y) ∧
    ∀ e, F e e e ≠ 0 → ∃ D : CubicNorm k W, (D.e = e ∧ ∀ x, D.norm x = F x x x / F e e e) ∧
      (∀ D' : CubicNorm k W, D'.e = e → (∀ x, D'.norm x = F x x x / F e e e) →
        ∀ x y, D'.prod x y = D.prod x y) ∧
      IsAlbert k D.toEiconal.J ∧ Nonempty (JordanEquiv k D.toEiconal.J (Herm3 k)) :=
  have h := stabilizer_isTypeE6 hW h12 h23 h0 hd hirr
  have : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  have hD : ∃ (D : CubicNorm k W) (a : k), ∀ x, D.norm x = a * F x x x :=
    (exists_ne_zero h12 h23 h0).elim fun e he =>
      (exists_springer hW h12 h23 hd hirr he).elim fun D hD =>
        ⟨D, (F e e e)⁻¹, fun x => by rw [hD.2.1, div_eq_inv_mul]⟩
  ⟨⟨h.1, h.2, fun M _ _ _ _ _ hM => (h.1.elim fun _ hE => hE.finrank_ge (M := M) hM)⟩,
    ⟨exists_cartanCubic hW h12 h23 h0 hd hirr, hD, fun D _ h =>
      ⟨(isAlbert_of_norm hW h12 h23 hd hirr D h).2.2.1, isotopes_of_norm hW h12 h23 hd hirr D h⟩⟩,
    fun _ he => exists_unital hW h12 h23 hd hirr he⟩

variable (k) in
/-- The hypotheses of Theorem 13.1 are satisfied by the norm of `H₃(𝕆)`. -/
theorem hypotheses_occur : finrank k (albertModel k).J = 27 ∧
    (∀ x y z, (albertModel k).cubicNorm.n x y z = (albertModel k).cubicNorm.n y x z) ∧
    (∀ x y z, (albertModel k).cubicNorm.n x y z = (albertModel k).cubicNorm.n x z y) ∧
    (albertModel k).cubicNorm.n ≠ 0 ∧ finrank k (cubicStab (albertModel k).cubicNorm.n) = 78 ∧
    ActsIrr (cubicStab (albertModel k).cubicNorm.n) :=
  ⟨finrank_model k, (albertModel k).cubicNorm.n_swap, (albertModel k).cubicNorm.n_swap',
    cubicNorm_n_ne_zero, finrank_e6 k, e6_irr k⟩

end BareCubic
