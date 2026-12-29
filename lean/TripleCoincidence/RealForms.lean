/-
"The Triple Coincidence at c = 26", Proposition 5.2 (ii): no real form of `F₄` acts on the Minkowski
space `ℝ^{25,1}`.

Let `L` be a real Lie algebra whose complexification is of type `F₄`; these are the Lie algebras of
the real forms of `F₄`. A nonzero homomorphism from `L` to `𝔰𝔬(25,1)` would make the complexified
space the 26-dimensional module of `F₄` (`real_eq_zero_or_irr`). This module has an invariant cubic
form. The real or the imaginary part of the cubic form is a nonzero invariant cubic form on the
real space, and with the form of signature `(25,1)` it defines a product `x ⋆ y` that satisfies
`x ⋆ (x ⋆ x) = c B(x,x) x` with `c ≠ 0`, because over `ℂ` the invariant forms are unique. This is
excluded by `no_lorentz_product`.

The paper uses the Cartan involution of a noncompact form and the two classes of involutions in
`F₄`, which give the signatures `(10,16)` and `(14,12)`. The proof here does not need the list of
the real forms.
-/
import F4Rigidity.RealForm
import TripleCoincidence.Homomorphisms
import TripleCoincidence.Lorentz
import TripleCoincidence.MinimalModule

namespace TripleCoincidence

open AlbertPairChannels (F4 DerJ)
open Module (finrank)
open TensorProduct
open EiconalAlgebra (MetricAlgebra)
open F4Rigidity (IsTypeF4 Irr cRe cIm invForms2 invForms3 pull3 f4)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Algebras of operators that are conjugate to the standard `𝔣₄` -/

section Std

variable {k W : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W]

/-- A linear isomorphism of `W` with the standard module carries `h` onto the standard `𝔣₄`. -/
def IsStd (h : LieSubalgebra k (Module.End k W)) : Prop :=
  ∃ g : W ≃ₗ[k] F4Rigidity.Std k, ∀ X, X ∈ h ↔ g.conj X ∈ f4 k

/-- The image of a nonzero representation of dimension at most 26 of an algebra of type `F₄`. -/
lemma isStd_range [IsAlgClosed k] {K : Type*} [LieRing K] [LieAlgebra k K] [FiniteDimensional k K]
    [FiniteDimensional k W] (hK : IsTypeF4 k K) (hW : finrank k W ≤ 26)
    {ρ : K →ₗ⁅k⁆ Module.End k W} (hne : ρ ≠ 0) : IsStd ρ.range := by
  obtain ⟨ρ', h1, h2, h3⟩ := hK.exists_rep
  obtain ⟨g, hg⟩ := module_unique hK ρ ρ' hW (EiconalAlgebra.finrank_albertModel k).le hne h2
  have h4 : ∀ z, g.conj (ρ z) = ρ' z := fun z => LinearMap.ext fun v => by
    rw [LinearEquiv.conj_apply_apply]
    exact (hg z (g.symm v)).trans (by rw [LinearEquiv.apply_symm_apply])
  refine ⟨g, fun X => ⟨?_, fun hX => ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact (h3 _).2 ⟨z, (h4 z).symm⟩
  · obtain ⟨z, hz⟩ := (h3 _).1 hX
    exact ⟨z, g.conj.injective ((h4 z).trans hz)⟩

variable {h : LieSubalgebra k (Module.End k W)}

/-- There is an invariant cubic form. -/
lemma IsStd.exists_cubic (hh : IsStd h) : ∃ P : W →ₗ[k] W →ₗ[k] W →ₗ[k] k,
    P ≠ 0 ∧ (∀ x y z, P x y z = P y x z) ∧ (∀ x y z, P x y z = P x z y) ∧
      ∀ X ∈ h, ∀ x y z, P (X x) y z + P x (X y) z + P x y (X z) = 0 := by
  obtain ⟨g, hg⟩ := hh
  exact ⟨pull3 g, F4Rigidity.pull3_ne_zero, F4Rigidity.pull3_mem hg⟩

/-- The product defined from an invariant bilinear and an invariant cubic form. -/
lemma IsStd.exists_ratio (hh : IsStd h) (A : MetricAlgebra k W) (h2 : A.B ∈ invForms2 h)
    (h20 : A.B ≠ 0) (h3 : A.cTri ∈ invForms3 h) (h30 : A.cTri ≠ 0) :
    ∃ r₀ : k, r₀ ≠ 0 ∧ ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x := by
  obtain ⟨g, hg⟩ := hh
  exact F4Rigidity.exists_ratio hg A h2 h20 h3 h30

end Std

/-! ### The complexification of a metric algebra -/

/-- The metric algebra `ℂ ⊗ E`. -/
noncomputable def complexAlg (A : MetricAlgebra ℝ E) : MetricAlgebra ℂ (ℂ ⊗[ℝ] E) where
  B := LinearMap.BilinForm.baseChange ℂ A.B
  mul := LinearMap.BilinMap.baseChange ℂ A.mul
  symm := F4Rigidity.baseChange_symm A.symm
  comm x y := by
    induction x with
    | add x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, hx, hx']
    | tmul a x =>
      induction y with
      | add y y' hy hy' => rw [map_add, map_add, LinearMap.add_apply, hy, hy']
      | tmul b y =>
        rw [LinearMap.BilinMap.baseChange_tmul, LinearMap.BilinMap.baseChange_tmul, A.comm,
          mul_comm]
  assoc_form x y z := by
    induction x with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a x =>
      induction y with
      | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
      | tmul b y =>
        induction z with
        | add z z' hz hz' => simp only [map_add, hz, hz']
        | tmul c z =>
          simp only [LinearMap.BilinMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
            A.assoc_form, mul_assoc]

lemma complexAlg_mul (A : MetricAlgebra ℝ E) (a b : ℂ) (x y : E) :
    (complexAlg A).mul (a ⊗ₜ x) (b ⊗ₜ y) = (a * b) ⊗ₜ A.mul x y :=
  LinearMap.BilinMap.baseChange_tmul _ _ _ _ _

lemma complexAlg_B (A : MetricAlgebra ℝ E) (a b : ℂ) (x y : E) :
    (complexAlg A).B (a ⊗ₜ x) (b ⊗ₜ y) = (A.B x y) • (a * b) :=
  LinearMap.BilinForm.baseChange_tmul _ _ _ _ _

lemma complexAlg_c (A : MetricAlgebra ℝ E) (a b c : ℂ) (x y z : E) :
    (complexAlg A).cTri (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) = (A.cTri x y z) • (a * b * c) := by
  change (complexAlg A).B ((complexAlg A).mul (a ⊗ₜ x) (b ⊗ₜ y)) (c ⊗ₜ z) = _
  rw [complexAlg_mul, complexAlg_B]; rfl

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- An invariant form of `L` on `E` is an invariant form of the complexification. -/
lemma complexAlg_B_mem (A : MetricAlgebra ℝ E) (σ : L →ₗ⁅ℝ⁆ Module.End ℝ E)
    (h : ∀ D x y, A.B (σ D x) y = -A.B x (σ D y)) :
    (complexAlg A).B ∈ invForms2 (extC (bcRep σ)).range := by
  refine ⟨(complexAlg A).symm, ?_⟩
  rintro _ ⟨X, rfl⟩ x y
  change (complexAlg A).B (extC (bcRep σ) X x) y + (complexAlg A).B x (extC (bcRep σ) X y) = 0
  induction X with
  | add X X' hX hX' =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination hX + hX'
  | tmul r D =>
    induction x with
    | add x x' hx hx' =>
      simp only [map_add, LinearMap.add_apply] at hx hx' ⊢
      linear_combination hx + hx'
    | tmul a x =>
      induction y with
      | add y y' hy hy' =>
        simp only [map_add] at hy hy' ⊢
        linear_combination hy + hy'
      | tmul b y =>
        simp only [extC_tmul, bcRep_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          map_smul, complexAlg_B, h]
        module

lemma cTri_symm {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (A : MetricAlgebra k V)
    (x y z : V) : A.cTri x y z = A.cTri y x z ∧ A.cTri x y z = A.cTri x z y := by
  have h : ∀ x y z, A.cTri x y z = A.B (A.mul x y) z := fun _ _ _ => rfl
  refine ⟨by rw [h, h, A.comm], ?_⟩
  rw [h, h, A.comm, A.assoc_form, A.symm]

lemma complexAlg_c_mem (A : MetricAlgebra ℝ E) (σ : L →ₗ⁅ℝ⁆ Module.End ℝ E)
    (h : ∀ D x y z, A.cTri (σ D x) y z + A.cTri x (σ D y) z + A.cTri x y (σ D z) = 0) :
    (complexAlg A).cTri ∈ invForms3 (extC (bcRep σ)).range := by
  refine ⟨fun x y z => (cTri_symm _ x y z).1, fun x y z => (cTri_symm _ x y z).2, ?_⟩
  rintro _ ⟨X, rfl⟩ x y z
  change (complexAlg A).cTri (extC (bcRep σ) X x) y z +
    (complexAlg A).cTri x (extC (bcRep σ) X y) z +
    (complexAlg A).cTri x y (extC (bcRep σ) X z) = 0
  induction X with
  | add X X' hX hX' =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination hX + hX'
  | tmul r D =>
    induction x with
    | add x x' hx hx' =>
      simp only [map_add, LinearMap.add_apply] at hx hx' ⊢
      linear_combination hx + hx'
    | tmul a x =>
      induction y with
      | add y y' hy hy' =>
        simp only [map_add, LinearMap.add_apply] at hy hy' ⊢
        linear_combination hy + hy'
      | tmul b y =>
        induction z with
        | add z z' hz hz' =>
          simp only [map_add] at hz hz' ⊢
          linear_combination hz + hz'
        | tmul c z =>
          simp only [extC_tmul, bcRep_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
            map_smul, complexAlg_c]
          have h1 := h D x y z
          have h2 : ∀ (p : ℂ) (q : ℝ), r • q • p = q • (r * p) := fun p q => by
            rw [smul_comm, smul_eq_mul]
          rw [h2, h2, h2, ← add_smul, ← add_smul, h1, zero_smul]

/-! ### The real parts of an invariant cubic form -/

/-- The real trilinear form `φ(P(1 ⊗ x, 1 ⊗ y, 1 ⊗ z))` for a complex trilinear form `P`. -/
noncomputable def realTri (φ : ℂ →ₗ[ℝ] ℝ)
    (P : (ℂ ⊗[ℝ] E) →ₗ[ℂ] (ℂ ⊗[ℝ] E) →ₗ[ℂ] (ℂ ⊗[ℝ] E) →ₗ[ℂ] ℂ) : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  have hs : ∀ (r : ℝ) (x : E), (1 : ℂ) ⊗ₜ[ℝ] (r • x) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) := fun r x => by
    rw [smul_tmul', smul_eq_mul, mul_one, ← smul_tmul, Complex.real_smul, mul_one]
  have hr : ∀ (r : ℝ) (z : ℂ), (r : ℂ) * z = r • z := fun r z => (Complex.real_smul).symm
  { toFun := fun x => LinearMap.mk₂ ℝ (fun y z => φ (P (1 ⊗ₜ x) (1 ⊗ₜ y) (1 ⊗ₜ z)))
      (fun y y' z => by simp only [tmul_add, map_add, LinearMap.add_apply])
      (fun r y z => by
        simp only [hs, map_smul, LinearMap.smul_apply, smul_eq_mul, hr])
      (fun y z z' => by simp only [tmul_add, map_add])
      (fun r y z => by simp only [hs, map_smul, smul_eq_mul, hr])
    map_add' := fun x x' => LinearMap.ext₂ fun y z => by
      simp only [LinearMap.mk₂_apply, tmul_add, map_add, LinearMap.add_apply]
    map_smul' := fun r x => LinearMap.ext₂ fun y z => by
      simp only [LinearMap.mk₂_apply, hs, map_smul, LinearMap.smul_apply, smul_eq_mul, hr,
        RingHom.id_apply] }

lemma realTri_apply (φ : ℂ →ₗ[ℝ] ℝ)
    (P : (ℂ ⊗[ℝ] E) →ₗ[ℂ] (ℂ ⊗[ℝ] E) →ₗ[ℂ] (ℂ ⊗[ℝ] E) →ₗ[ℂ] ℂ) (x y z : E) :
    realTri φ P x y z = φ (P (1 ⊗ₜ x) (1 ⊗ₜ y) (1 ⊗ₜ z)) := rfl

/-- A complex trilinear form with zero real and imaginary part is zero. -/
lemma eq_zero_of_realTri {P : (ℂ ⊗[ℝ] E) →ₗ[ℂ] (ℂ ⊗[ℝ] E) →ₗ[ℂ] (ℂ ⊗[ℝ] E) →ₗ[ℂ] ℂ}
    (h1 : realTri Complex.reLm P = 0) (h2 : realTri Complex.imLm P = 0) : P = 0 := by
  have h3 : ∀ x y z : E, P (1 ⊗ₜ x) (1 ⊗ₜ y) (1 ⊗ₜ z) = 0 := fun x y z => Complex.ext
    (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h1 x) y) z)
    (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h2 x) y) z)
  have h4 : ∀ (a : ℂ) (x : E), a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x) := fun a x => by
    rw [smul_tmul', smul_eq_mul, mul_one]
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
  change P x y z = 0
  induction x with
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx', add_zero]
  | tmul a x =>
    induction y with
    | add y y' hy hy' => rw [map_add, LinearMap.add_apply, hy, hy', add_zero]
    | tmul b y =>
      induction z with
      | add z z' hz hz' => rw [map_add, hz, hz', add_zero]
      | tmul c z =>
        rw [h4 a, h4 b, h4 c]
        simp only [map_smul, LinearMap.smul_apply, h3, smul_zero]

/-! ### Proposition 5.2 (ii) -/

variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] in
/-- A representation of `L` whose complexification is the standard module has a nonzero invariant
symmetric trilinear form. -/
lemma exists_real_cubic {σ : L →ₗ⁅ℝ⁆ Module.End ℝ E} (hσ : IsStd (extC (bcRep σ)).range) :
    ∃ F : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ, F ≠ 0 ∧
      (∀ x y z, F x y z = F y x z) ∧ (∀ x y z, F x y z = F x z y) ∧
      ∀ D x y z, F (σ D x) y z + F x (σ D y) z + F x y (σ D z) = 0 := by
  obtain ⟨P, hP0, hP1, hP2, hP3⟩ := hσ.exists_cubic
  have h4 : ∀ φ : ℂ →ₗ[ℝ] ℝ, realTri φ P ≠ 0 → ∃ F : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ, F ≠ 0 ∧
      (∀ x y z, F x y z = F y x z) ∧ (∀ x y z, F x y z = F x z y) ∧
      ∀ D x y z, F (σ D x) y z + F x (σ D y) z + F x y (σ D z) = 0 := fun φ h => by
    refine ⟨realTri φ P, h, fun x y z => ?_, fun x y z => ?_, fun D x y z => ?_⟩
    · rw [realTri_apply, realTri_apply, hP1]
    · rw [realTri_apply, realTri_apply, hP2]
    · have h5 : ∀ v : E, extC (bcRep σ) (1 ⊗ₜ D) (1 ⊗ₜ v) = 1 ⊗ₜ σ D v := fun v => by
        rw [extC_tmul, one_smul, bcRep_apply, LinearMap.baseChange_tmul]
      have h6 := hP3 (extC (bcRep σ) (1 ⊗ₜ D)) (LieHom.mem_range_self _ _) (1 ⊗ₜ x) (1 ⊗ₜ y)
        (1 ⊗ₜ z)
      rw [h5, h5, h5] at h6
      rw [realTri_apply, realTri_apply, realTri_apply, ← map_add, ← map_add, h6, map_zero]
  by_cases h5 : realTri Complex.reLm P = 0
  · exact h4 _ fun h6 => hP0 (eq_zero_of_realTri h5 h6)
  · exact h4 _ h5

omit [FiniteDimensional ℝ L] in
/-- The multiplications of an invariant product on an irreducible module have trace zero. -/
lemma trace_mul_eq_zero {σ : L →ₗ⁅ℝ⁆ Module.End ℝ E} (hirr : Irr (extC (bcRep σ)))
    (h26 : finrank ℝ E = 26) (m : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hder : ∀ D x y, m (σ D x) y = σ D (m x y) - m x (σ D y)) (x : E) :
    LinearMap.trace ℝ E (m x) = 0 := by
  let φ : E →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.trace ℝ E ∘ₗ m
  have hφ : ∀ D x, φ (σ D x) = 0 := fun D x => by
    have h4 : m (σ D x) = σ D * m x - m x * σ D := LinearMap.ext fun y => hder D x y
    change ((LinearMap.trace ℝ E (m (σ D x)) : ℝ) : ℂ) = 0
    rw [h4, map_sub, LinearMap.trace_mul_comm, sub_self, Complex.ofReal_zero]
  let Φ : (ℂ ⊗[ℝ] E) →ₗ[ℂ] ℂ := φ.liftBaseChange ℂ
  have hΦ' : ∀ (b : ℂ) v, Φ (b ⊗ₜ v) = b • φ v := fun b v => rfl
  have hΦ : ∀ X v, Φ (extC (bcRep σ) X v) = 0 := fun X v => by
    induction X with
    | add X X' hX hX' => rw [map_add, LinearMap.add_apply, map_add, hX, hX', add_zero]
    | tmul a D =>
      induction v with
      | add v v' hv hv' => rw [map_add, map_add, hv, hv', add_zero]
      | tmul b v =>
        rw [extC_tmul, LinearMap.smul_apply, map_smul, bcRep_apply, LinearMap.baseChange_tmul,
          hΦ', hφ, smul_zero, smul_zero]
  have hker := (hirr (LinearMap.ker Φ) fun X v _ => hΦ X v).resolve_left fun h4 => by
    have h5 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h4)
    rw [Module.finrank_baseChange, h26, Module.finrank_self] at h5
    omega
  have h4 : Φ (1 ⊗ₜ x) = 0 := by rw [LinearMap.ker_eq_top.1 hker]; rfl
  rw [hΦ', one_smul] at h4
  exact Complex.ofReal_eq_zero.1 h4

omit [FiniteDimensional ℝ E] in
lemma complexAlg_B_ne {A : MetricAlgebra ℝ E} {t : E} (ht : A.B t t ≠ 0) :
    (complexAlg A).B ≠ 0 := fun h => by
  have h4 := LinearMap.congr_fun (LinearMap.congr_fun h (1 ⊗ₜ t)) (1 ⊗ₜ t)
  rw [complexAlg_B, mul_one, LinearMap.zero_apply, LinearMap.zero_apply] at h4
  exact ht ((smul_eq_zero.1 h4).resolve_right one_ne_zero)

omit [FiniteDimensional ℝ E] in
lemma complexAlg_c_ne {A : MetricAlgebra ℝ E} (h0 : A.cTri ≠ 0) : (complexAlg A).cTri ≠ 0 :=
  fun h => h0 (by
    refine LinearMap.ext₂ fun x y => LinearMap.ext fun z => ?_
    have h4 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h (1 ⊗ₜ x))
      (1 ⊗ₜ y)) (1 ⊗ₜ z)
    rw [complexAlg_c, mul_one, mul_one] at h4
    exact (smul_eq_zero.1 h4).resolve_right one_ne_zero)

omit [FiniteDimensional ℝ E] in
/-- If the complexification satisfies `x ⋆ (x ⋆ x) = r B(x,x) x` on real vectors and `B` is not
alternating, then `r` is real. -/
lemma real_ratio {A : MetricAlgebra ℝ E} {t : E} (ht : A.B t t ≠ 0) {r : ℂ} (hr0 : r ≠ 0)
    (hr : ∀ x, (complexAlg A).mul x ((complexAlg A).mul x x) = (r * (complexAlg A).B x x) • x) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x, A.mul x (A.mul x x) = (c * A.B x x) • x := by
  have hr' : ∀ x, A.mul x (A.mul x x) = (r.re * A.B x x) • x ∧ (r.im * A.B x x) • x = 0 :=
    fun x => by
      have h4 := hr (1 ⊗ₜ x)
      rw [complexAlg_mul, complexAlg_mul, complexAlg_B, mul_one, mul_one, smul_tmul'] at h4
      have h5 := congrArg cRe h4
      have h6 := congrArg cIm h4
      rw [F4Rigidity.cRe_tmul, F4Rigidity.cRe_tmul, Complex.one_re, one_smul] at h5
      rw [F4Rigidity.cIm_tmul, F4Rigidity.cIm_tmul, Complex.one_im, zero_smul] at h6
      constructor
      · rw [h5]; congr 1; simp
      · rw [h6]; congr 1; simp
  have ht0 : t ≠ 0 := fun h => ht (by rw [h, map_zero])
  have him : r.im = 0 :=
    (mul_eq_zero.1 ((smul_eq_zero.1 (hr' t).2).resolve_right ht0)).resolve_right ht
  exact ⟨r.re, fun h => hr0 (Complex.ext h him), fun x => (hr' x).1⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] in
/-- The product of an invariant cubic form: `x ⋆ (x ⋆ x) = c B(x,x) x` with a real `c ≠ 0`. -/
lemma exists_real_ratio {σ : L →ₗ⁅ℝ⁆ Module.End ℝ E} (hs : IsStd (extC (bcRep σ)).range)
    (A : MetricAlgebra ℝ E) (hσ : ∀ D x y, A.B (σ D x) y = -A.B x (σ D y)) {t : E}
    (ht : A.B t t ≠ 0) (h0 : A.cTri ≠ 0)
    (hA : ∀ D x y z, A.cTri (σ D x) y z + A.cTri x (σ D y) z + A.cTri x y (σ D z) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x, A.mul x (A.mul x x) = (c * A.B x x) • x := by
  obtain ⟨r, hr0, hr⟩ := hs.exists_ratio (complexAlg A) (complexAlg_B_mem A σ hσ)
    (complexAlg_B_ne ht) (complexAlg_c_mem A σ hA) (complexAlg_c_ne h0)
  exact real_ratio ht hr0 hr

/-- **Proposition 5.2** (ii), for any space with a form of signature `(25,1)`: let `L` be a real Lie
algebra whose complexification is of type `F₄`, and let `B` be a symmetric form that has a vector
`t` with `B(t,t) < 0` and is positive definite on the orthogonal space of every such vector. A
representation of `L` of dimension at most 26 by `B`-skew operators is zero. -/
theorem eq_zero_of_lorentz (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L)) (hE : finrank ℝ E ≤ 26)
    (B : LinearMap.BilinForm ℝ E) (hs : ∀ x y, B x y = B y x) {t : E} (ht : B t t < 0)
    (hB : ∀ s, B s s < 0 → ∀ y, B s y = 0 → y ≠ 0 → 0 < B y y)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℝ E) (hσ : ∀ D x y, B (σ D x) y = -B x (σ D y)) : σ = 0 := by
  by_contra hne
  obtain ⟨hirr, h26⟩ := (real_eq_zero_or_irr hL σ hE).resolve_left hne
  have hsep : ∀ x, (∀ y, B x y = 0) → x = 0 := fun x hx => by
    by_contra h
    exact (hB t ht x (by rw [hs, hx]) h).ne' (hx x)
  have hnd : B.Nondegenerate := ⟨hsep, fun y hy => hsep y fun x => by rw [hs, hy]⟩
  have hstd : IsStd (extC (bcRep σ)).range := isStd_range hL
    (by rw [Module.finrank_baseChange]; exact hE) (extC_bcRep_ne_zero hne)
  obtain ⟨F, hF0, hF1, hF2, hF3⟩ := exists_real_cubic hstd
  obtain ⟨A, hAB, hAF⟩ : ∃ A : MetricAlgebra ℝ E, A.B = B ∧ A.cTri = F :=
    ⟨MetricAlgebra.ofCubic B hnd hs F hF1 hF2, rfl, LinearMap.ext₂ fun x y => LinearMap.ext fun z =>
      MetricAlgebra.ofCubic_c B hnd hs F hF1 hF2 x y z⟩
  subst hAB hAF
  obtain ⟨c, hc0, hc⟩ := exists_real_ratio hstd A hσ ht.ne hF0 hF3
  have hder : ∀ D x y, A.mul (σ D x) y = σ D (A.mul x y) - A.mul x (σ D y) := fun D x y => by
    refine MetricAlgebra.eq_of_form (E := A) hnd fun z => ?_
    have h4 : A.B (A.mul (σ D x) y) z + A.B (A.mul x (σ D y)) z + A.B (A.mul x y) (σ D z) = 0 :=
      hF3 D x y z
    rw [map_sub, LinearMap.sub_apply, hσ]
    linear_combination h4
  exact no_lorentz_product h26 A.B hs ht hB A.mul A.comm A.assoc_form
    (trace_mul_eq_zero hirr h26 A.mul hder) hc0 hc

/-- The form `x₁y₁ + ⋯ + x₂₅y₂₅ - x₀y₀` of the Minkowski space `ℝ^{25,1}`. -/
noncomputable def minkowski : LinearMap.BilinForm ℝ ((Fin 25 → ℝ) × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, x.1 i * y.1 i - x.2 * y.2)
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]; ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r,
        ← Finset.mul_sum]; ring)

lemma minkowski_apply (x y : (Fin 25 → ℝ) × ℝ) :
    minkowski x y = ∑ i, x.1 i * y.1 i - x.2 * y.2 := rfl

lemma minkowski_symm (x y : (Fin 25 → ℝ) × ℝ) : minkowski x y = minkowski y x := by
  simp only [minkowski_apply, mul_comm]

/-- The orthogonal space of a vector with negative square is positive definite. -/
lemma minkowski_pos (s : (Fin 25 → ℝ) × ℝ) (hs : minkowski s s < 0) (y : (Fin 25 → ℝ) × ℝ)
    (h : minkowski s y = 0) (hy : y ≠ 0) : 0 < minkowski y y := by
  rw [minkowski_apply] at hs h ⊢
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s.1 y.1
  have h2 : ∑ i, s.1 i * y.1 i = s.2 * y.2 := by linarith
  have h3 : ∑ i, s.1 i * s.1 i = ∑ i, s.1 i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  have h4 : ∑ i, y.1 i * y.1 i = ∑ i, y.1 i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [h2] at h1
  rw [h3] at hs
  rw [h4]
  have h5 : 0 ≤ ∑ i, y.1 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h6 : 0 ≤ ∑ i, s.1 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h7 : s.2 ≠ 0 := fun h7 => by rw [h7] at hs; linarith
  have h8 : 0 < s.2 ^ 2 := by positivity
  rcases h5.eq_or_lt with h9 | h9
  · refine absurd (Prod.ext (funext fun i => ?_) ?_) hy
    · have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y.1 i)).1 h9.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h10
    · rw [← h9, mul_zero] at h1
      have h10 : s.2 * y.2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
      exact (mul_eq_zero.1 h10).resolve_left h7
  · have h10 : s.2 ^ 2 * y.2 ^ 2 < s.2 ^ 2 * ∑ i, y.1 i ^ 2 := by
      calc s.2 ^ 2 * y.2 ^ 2 = (s.2 * y.2) ^ 2 := by ring
        _ ≤ (∑ i, s.1 i ^ 2) * ∑ i, y.1 i ^ 2 := h1
        _ < s.2 ^ 2 * ∑ i, y.1 i ^ 2 := by
          refine mul_lt_mul_of_pos_right ?_ h9
          linarith
    have h11 := lt_of_mul_lt_mul_left h10 h8.le
    linarith

/-- **Proposition 5.2** (ii): let `L` be the Lie algebra of a real form of `F₄`, compact or not,
that is a real Lie algebra whose complexification is of type `F₄`. Every homomorphism of Lie
algebras from `L` to `𝔰𝔬(25,1)` is zero. -/
theorem no_minkowski (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L))
    (σ : L →ₗ⁅ℝ⁆ Module.End ℝ ((Fin 25 → ℝ) × ℝ))
    (hσ : ∀ D x y, minkowski (σ D x) y = -minkowski x (σ D y)) : σ = 0 :=
  eq_zero_of_lorentz hL (by simp) minkowski minkowski_symm (t := (0, 1))
    (by simp [minkowski_apply]) minkowski_pos σ hσ

/-- **Proposition 5.2** (ii) for the compact group: every continuous homomorphism from `F₄` to the
group of the linear maps that keep the Minkowski form is trivial. -/
theorem no_minkowski_group (π : F4 →* (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ)))
    (hπ : Continuous π) (h : ∀ g x y, minkowski (π g x) (π g y) = minkowski x y) : π = 1 := by
  by_contra h1
  obtain ⟨δ, hδ⟩ := exists_differential ContinuousLinearMap.norm_id_le π hπ
  refine differential_ne_zero hδ h1 (LieHom.ext fun D => ContinuousLinearMap.ext fun x => ?_)
  have h2 : toEnd δ = 0 := no_minkowski isTypeF4_DerJ (toEnd δ) fun D x y => by
    have h3 : ∀ z, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • δ D) z) (δ D z) 0 := fun z => by
      have h4 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (δ D) (0 : ℝ)).clm_apply
        (hasDerivAt_const (0 : ℝ) z)
      simpa [NormedSpace.exp_zero] using h4
    let M := LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : _ ≃ₗ[ℝ] _).toLinearMap ∘ₗ minkowski)
    have h5 : HasDerivAt (fun t : ℝ => M (NormedSpace.exp (t • δ D) x)
        (NormedSpace.exp (t • δ D) y)) (M (δ D x) y + M x (δ D y)) 0 := by
      have h6 := (M.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3 x)).clm_apply (h3 y)
      simpa [NormedSpace.exp_zero] using h6
    have h7 : (fun t : ℝ => M (NormedSpace.exp (t • δ D) x) (NormedSpace.exp (t • δ D) y)) =
        fun _ => minkowski x y := funext fun t => by
      rw [← map_smul, ← hδ]; exact h _ x y
    rw [h7] at h5
    exact eq_neg_of_add_eq_zero_left (h5.unique (hasDerivAt_const _ _))
  exact LinearMap.congr_fun (LieHom.congr_fun h2 D) x

end TripleCoincidence
