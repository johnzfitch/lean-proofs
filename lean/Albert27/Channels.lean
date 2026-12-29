/-
"Albert 27", Proposition 7.5, Theorem 7.8 and Corollary 7.9: the symmetric and the antisymmetric
part of `V ⊗ V`.

`Λ²V` is the exterior square of Mathlib. It is identified with `so(V)` by the map
`x ∧ y ↦ q(y,·)x - q(x,·)y`, and `D : Λ²V → Der(J)` is the linear map with
`D(x ∧ z) = D_{x,z} = [L_x, L_z]`. The operator `δ_d : A ↦ A·d` is `E.DcSo`, up to the
sign: `(δ_d A)(x,y,z) = d(Ax,y,z) + d(x,Ay,z) + d(x,y,Az)`.
The tangent space `T_d(O(V,q)·d)` is read as the image of `δ_d`. The dimensions 324 and 273 are
proved here; that the two modules are irreducible is proved in `Irreducible.lean`. The Jacobi
operator of the focal manifold, that is the nullity and the index in 7.8 and 7.9, is not treated.
-/
import Albert27.Envelope
import Albert27.Reconstruction
import Albert27.SymTensor
import Mathlib.LinearAlgebra.ExteriorPower.Basis

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)
open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-! ### The exterior square -/

section Ext

/-- The alternating map `(x, y) ↦ q(y,·)x - q(x,·)y` into `so(V)`. -/
def altWedge (E : EiconalAlgebra ℝ V) : V [⋀^Fin 2]→ₗ[ℝ] E.so where
  toFun v := E.wedgeSo (v 0) (v 1)
  map_update_add' {_} v i x y := by
    refine Subtype.ext (LinearMap.ext fun z => ?_)
    fin_cases i
    · simp [Function.update, smul_add]; module
    · simp [Function.update, add_smul]; module
  map_update_smul' {_} v i a x := by
    refine Subtype.ext (LinearMap.ext fun z => ?_)
    fin_cases i
    · simp [Function.update]; module
    · simp [Function.update]; module
  map_eq_zero_of_eq' v i j h hij := by
    have h1 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    refine Subtype.ext (LinearMap.ext fun z => ?_)
    simp [h1]

/-- `x ∧ y` in `Λ²V`. -/
def ext2 (x y : V) : ⋀[ℝ]^2 V := exteriorPower.ιMulti ℝ 2 ![x, y]

/-- The linear map `Λ²V → so(V)`. -/
def extSo (E : EiconalAlgebra ℝ V) : ⋀[ℝ]^2 V →ₗ[ℝ] E.so :=
  exteriorPower.alternatingMapLinearEquiv (altWedge E)

lemma extSo_ext2 (x y : V) : extSo E (ext2 x y) = E.wedgeSo x y := by
  rw [extSo, ext2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

/-- Two linear maps on `Λ²V` that agree on the elements `x ∧ y` are equal. -/
lemma ext2_ext {W : Type*} [AddCommGroup W] [Module ℝ W] {f g : ⋀[ℝ]^2 V →ₗ[ℝ] W}
    (h : ∀ x y, f (ext2 x y) = g (ext2 x y)) : f = g := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  have h1 : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  change f (exteriorPower.ιMulti ℝ 2 v) = g (exteriorPower.ιMulti ℝ 2 v)
  rw [h1]; exact h _ _

variable (hE : IsCarrier E)

include hE in
lemma IsCarrier.extSo_bijective : Function.Bijective (extSo E) := by
  have := hE.finite
  have hs : Function.Surjective (extSo E) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_wedge hE.nondeg, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨ext2 p.1 p.2, extSo_ext2 _ _⟩
  have h : finrank ℝ (⋀[ℝ]^2 V) = finrank ℝ E.so := by
    have h1 := finrank_so (E := E.toMetricAlgebra) hE.nondeg
    have h2 : (finrank ℝ (⋀[ℝ]^2 V) : ℝ) = (finrank ℝ V : ℝ) * (finrank ℝ V - 1) / 2 := by
      rw [exteriorPower.finrank_eq, Nat.cast_choose_two]
    exact_mod_cast h2.trans h1.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2 hs, hs⟩

/-- `Λ²V ≅ so(V)`, `x ∧ y ↦ q(y,·)x - q(x,·)y`. -/
def extEquiv : ⋀[ℝ]^2 V ≃ₗ[ℝ] E.so := LinearEquiv.ofBijective (extSo E) hE.extSo_bijective

lemma extEquiv_ext2 (x y : V) : extEquiv hE (ext2 x y) = E.wedgeSo x y := extSo_ext2 x y

/-- The curvature projection on `so(V)`. -/
def curvSo : E.so →ₗ[ℝ] E.kerDefect :=
  haveI := hE.finite
  LinearMap.codRestrict E.kerDefect.toSubmodule (soVal ∘ₗ Rstar hE.nondeg)
    fun A => Dc_Rstar hE.nondeg A

lemma curvSo_coe [FiniteDimensional ℝ V] (A : E.so) :
    (curvSo hE A : Module.End ℝ V) = (Rstar hE.nondeg A : E.so) := rfl

lemma Rstar_of_curvSo [FiniteDimensional ℝ V] {A : E.so} (hA : A ∈ LinearMap.ker (curvSo hE)) :
    Rstar hE.nondeg A = 0 := by
  refine Subtype.ext ?_
  rw [← curvSo_coe hE, LinearMap.mem_ker.1 hA]; rfl

lemma curvSo_wedge (x y : V) :
    curvSo hE (E.wedgeSo x y) = ⟨E.delta x y, delta_mem_kerDefect hE.nondeg x y⟩ := by
  have := hE.finite
  refine Subtype.ext ?_
  rw [curvSo_coe, Rstar_wedge]; rfl

/-- `D : Λ²V → Der(J)`. -/
def curv : ⋀[ℝ]^2 V →ₗ[ℝ] E.kerDefect := curvSo hE ∘ₗ (extEquiv hE).toLinearMap

/-- `D(x ∧ z) = D_{x,z}`. -/
theorem curv_ext2 (x z : V) :
    curv hE (ext2 x z) = ⟨E.delta x z, delta_mem_kerDefect hE.nondeg x z⟩ := by
  rw [curv, LinearMap.comp_apply, LinearEquiv.coe_coe, extEquiv_ext2, curvSo_wedge]

lemma curvSo_surjective : Function.Surjective (curvSo hE) := fun A => by
  have := hE.finite
  have h2 : 2 ≤ finrank ℝ V := by have := hE.three_le; omega
  have h1 : (⟨A.1, A.2.1⟩ : E.so) ∈ LinearMap.range (Rstar hE.nondeg) := by
    rw [range_Rstar hE.nondeg h2]; exact A.2.2
  obtain ⟨X, hX⟩ := h1
  exact ⟨X, Subtype.ext (by rw [curvSo_coe, hX])⟩

lemma ker_curvSo : LinearMap.ker (curvSo hE) = derPerp E := by
  have := hE.finite
  have h2 : 2 ≤ finrank ℝ V := by have := hE.three_le; omega
  have h3 := projDer_rho_zero hE.nondeg hE.rho
  have h4 : ((finrank ℝ V : ℝ) + 10) / 24 ≠ 0 := by positivity
  have h5 : ∀ X, X ∈ LinearMap.ker (curvSo hE) ↔ projDer E X = 0 := fun X => by
    rw [LinearMap.mem_ker, ← Subtype.coe_inj]
    change ((Rstar hE.nondeg X : E.so) : Module.End ℝ V) = 0 ↔ _
    rw [show ((Rstar hE.nondeg X : E.so) : Module.End ℝ V) = 0 ↔ Rstar hE.nondeg X = 0 from
      ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩, h3.2, LinearMap.smul_apply, smul_eq_zero,
      or_iff_right h4]
  ext X
  rw [h5]
  have h6 := h3.1.compl hE.nondeg
  constructor
  · intro h
    have h7 := h6.mem X
    rwa [LinearMap.sub_apply, h, sub_zero] at h7
  · intro h
    have h7 := h6.fix X h
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_self] at h7
    exact h7

end Ext

/-! ### The actions of the groups -/

section Action

/-- The action of `GL(V)` on the linear maps of `V` by conjugation. -/
def conjRep (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Representation ℝ (V ≃ₗ[ℝ] V) (Module.End ℝ V) where
  toFun g := g.conj.toLinearMap
  map_one' := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

lemma conjRep_apply (g : V ≃ₗ[ℝ] V) (A : Module.End ℝ V) (x : V) :
    conjRep V g A x = g (A (g.symm x)) := rfl

/-- The action of `GL(V)` on the trilinear forms, `(g·F)(x,y,z) = F(g⁻¹x, g⁻¹y, g⁻¹z)`. -/
def triRep (E : EiconalAlgebra ℝ V) : Representation ℝ (V ≃ₗ[ℝ] V) E.Tri where
  toFun g :=
    { toFun := fun F => LinearMap.mk₂ ℝ (fun x y => F (g.symm x) (g.symm y) ∘ₗ g.symm.toLinearMap)
        (fun x x' y => by ext; simp) (fun a x y => by ext; simp) (fun x y y' => by ext; simp)
        (fun a x y => by ext; simp)
      map_add' := fun F G => by ext; simp
      map_smul' := fun a F => by ext; simp }
  map_one' := by ext; rfl
  map_mul' g h := by ext; rfl

lemma triRep_apply (g : V ≃ₗ[ℝ] V) (F : E.Tri) (x y z : V) :
    triRep E g F x y z = F (g.symm x) (g.symm y) (g.symm z) := rfl

/-- `O(V, q)`. -/
def orth (E : EiconalAlgebra ℝ V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {g | ∀ x y, E.B (g x) (g y) = E.B x y}
  mul_mem' hg hh x y := by rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hg, hh]
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    rw [← hg]
    change E.B (g (g.symm x)) (g (g.symm y)) = _
    rw [g.apply_symm_apply, g.apply_symm_apply]

lemma mem_orth {g : V ≃ₗ[ℝ] V} : g ∈ orth E ↔ ∀ x y, E.B (g x) (g y) = E.B x y := Iff.rfl

lemma orth_symm {g : V ≃ₗ[ℝ] V} (hg : g ∈ orth E) (x y : V) :
    E.B (g.symm x) y = E.B x (g y) := by
  rw [← hg, g.apply_symm_apply]

lemma orth_apply {g : V ≃ₗ[ℝ] V} (hg : g ∈ orth E) (x y : V) :
    E.B (g x) y = E.B x (g.symm y) := by
  rw [E.symm, ← orth_symm hg, E.symm]

lemma aut_le_orth : Aut E ≤ orth E := fun _ hg _ _ => Aut.form hg _ _

lemma conjRep_mem_so {g : V ≃ₗ[ℝ] V} (hg : g ∈ orth E) {A : Module.End ℝ V} (hA : A ∈ E.so) :
    conjRep V g A ∈ E.so := mem_so.2 fun x y => by
  rw [conjRep_apply, conjRep_apply, orth_apply hg, ← orth_symm hg, mem_so.1 hA]

/-- The action of `O(V, q)` on `so(V)` by conjugation. -/
def soRep (E : EiconalAlgebra ℝ V) : Representation ℝ (orth E) E.so where
  toFun g := LinearMap.restrict (conjRep V g.1) (p := E.so.toSubmodule) (q := E.so.toSubmodule)
    fun _ hA => conjRep_mem_so g.2 hA
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

lemma soRep_coe (g : orth E) (A : E.so) : (soRep E g A : Module.End ℝ V) = conjRep V g.1 A := rfl

/-- `D_c` is equivariant for `Aut(J)`. -/
lemma DcSo_soRep {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) (A : E.so) :
    E.DcSo (soRep E ⟨g, aut_le_orth hg⟩ A) = triRep E g (E.DcSo A) := by
  ext x y z
  have h : ∀ u v w, E.c u v w = E.c (g.symm u) (g.symm v) (g.symm w) := fun u v w => by
    rw [← Aut.tensor hg (g.symm u), g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply]
  rw [triRep_apply, DcSo_apply, DcSo_apply, Dc_apply, Dc_apply, soRep_coe, conjRep_apply,
    conjRep_apply, conjRep_apply, h, h x, h x y]
  simp only [LinearEquiv.symm_apply_apply]

lemma soRep_wedge (g : orth E) (x y : V) :
    soRep E g (E.wedgeSo x y) = E.wedgeSo (g.1 x) (g.1 y) := by
  refine Subtype.ext (LinearMap.ext fun z => ?_)
  rw [soRep_coe, conjRep_apply, wedgeSo_coe, wedgeSo_coe, wedge_apply, wedge_apply, map_sub,
    map_smul, map_smul, E.symm y, E.symm x, orth_symm g.2, orth_symm g.2, E.symm z, E.symm z]

/-- `Λ²V ≅ so(V)` is equivariant for `O(V, q)`. -/
lemma extSo_map (g : orth E) (t : ⋀[ℝ]^2 V) :
    extSo E (exteriorPower.map 2 g.1.toLinearMap t) = soRep E g (extSo E t) := by
  have h : extSo E ∘ₗ exteriorPower.map 2 g.1.toLinearMap = soRep E g ∘ₗ extSo E := by
    refine ext2_ext fun x y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, extSo_ext2, soRep_wedge, ← extSo_ext2, ext2,
      exteriorPower.map_apply_ιMulti, ext2]
    refine congrArg (fun v => extSo E (exteriorPower.ιMulti ℝ 2 v)) (funext fun i => ?_)
    fin_cases i <;> rfl
  exact LinearMap.congr_fun h t

variable (hE : IsCarrier E)

/-- The curvature projection is equivariant for `Aut(J)`. -/
lemma curvSo_soRep {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) (A : E.so) :
    (curvSo hE (soRep E ⟨g, aut_le_orth hg⟩ A) : Module.End ℝ V) =
      conjRep V g (curvSo hE A : Module.End ℝ V) := by
  have := hE.finite
  let ι : E.kerDefect →ₗ[ℝ] Module.End ℝ V := E.kerDefect.toSubmodule.subtype
  have h : ι ∘ₗ curvSo hE ∘ₗ soRep E ⟨g, aut_le_orth hg⟩ = conjRep V g ∘ₗ ι ∘ₗ curvSo hE := by
    refine so_ext hE.nondeg fun x y => LinearMap.ext fun z => ?_
    change (curvSo hE (soRep E ⟨g, aut_le_orth hg⟩ (E.wedgeSo x y)) : Module.End ℝ V) z =
      conjRep V g (curvSo hE (E.wedgeSo x y) : Module.End ℝ V) z
    rw [soRep_wedge, curvSo_wedge, curvSo_wedge, conjRep_apply]
    change E.delta (g x) (g y) z = g (E.delta x y (g.symm z))
    rw [Aut.delta hg, g.apply_symm_apply]
  exact LinearMap.congr_fun h A

/-- `D : Λ²V → Der(J)` is equivariant for `Aut(J)`. -/
theorem curv_map {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) (t : ⋀[ℝ]^2 V) :
    (curv hE (exteriorPower.map 2 g.toLinearMap t) : Module.End ℝ V) =
      conjRep V g (curv hE t : Module.End ℝ V) := by
  change (curvSo hE (extSo E _) : Module.End ℝ V) = _
  rw [extSo_map ⟨g, aut_le_orth hg⟩, curvSo_soRep hE hg]; rfl

end Action

/-! ### Proposition 7.5 -/

section Symmetric

variable (E) in
/-- The map `(q, *) : Sym²V → ℝ ⊕ V`, `x ⊗ y ↦ (q(x,y), x*y)`. -/
def symProj : symTensor ℝ V →ₗ[ℝ] ℝ × V :=
  ((TensorProduct.lift E.B).prod (TensorProduct.lift E.mul)).domRestrict (symTensor ℝ V)

lemma symProj_apply (t : symTensor ℝ V) :
    symProj E t = (TensorProduct.lift E.B t.1, TensorProduct.lift E.mul t.1) := rfl

lemma tmul_self_mem (x : V) : x ⊗ₜ[ℝ] x ∈ symTensor ℝ V := mem_symTensor.2 (by simp)

variable (hE : IsCarrier E)

include hE

lemma IsCarrier.symProj_surjective : Function.Surjective (symProj E) := by
  have := hE.finite
  have h1 : ((1 : ℝ), (0 : V)) ∈ LinearMap.range (symProj E) := by
    obtain ⟨b, hb⟩ := hE.exists_onb
    have hn : (finrank ℝ V : ℝ) ≠ 0 := by
      have := hE.three_le
      exact_mod_cast (show finrank ℝ V ≠ 0 by omega)
    refine ⟨(finrank ℝ V : ℝ)⁻¹ • ∑ i, ⟨b i ⊗ₜ b i, tmul_self_mem (b i)⟩, ?_⟩
    rw [map_smul, map_sum]
    have h2 : ∑ i, symProj E ⟨b i ⊗ₜ b i, tmul_self_mem (b i)⟩ = ((finrank ℝ V : ℝ), (0 : V)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp [symProj_apply, hb _ _]
      · rw [Prod.snd_sum]
        have := contr_zero hE hb
        simpa [symProj_apply] using this
    rw [h2]
    ext <;> simp [hn]
  have h2 : ∀ x : V, ((0 : ℝ), x) ∈ LinearMap.range (symProj E) := by
    have h3 : (⊤ : Submodule ℝ V) ≤
        (LinearMap.range (symProj E)).comap (LinearMap.inr ℝ ℝ V) := by
      rw [← hE.span_idem, Submodule.span_le]
      intro w hw
      have h4 : symProj E ⟨w ⊗ₜ w, tmul_self_mem w⟩ = (6, w) := by
        rw [symProj_apply, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hw.2, hw.form]
      have h5 : ((0 : ℝ), w) =
          symProj E ⟨w ⊗ₜ w, tmul_self_mem w⟩ - (6 : ℝ) • ((1 : ℝ), (0 : V)) := by
        rw [h4]; ext <;> simp
      change ((0 : ℝ), w) ∈ LinearMap.range (symProj E)
      rw [h5]
      exact sub_mem ⟨_, rfl⟩ (Submodule.smul_mem _ _ h1)
    exact fun x => h3 (Submodule.mem_top (x := x))
  rintro ⟨a, x⟩
  have h3 : ((a, x) : ℝ × V) = a • ((1 : ℝ), (0 : V)) + ((0 : ℝ), x) := by ext <;> simp
  have h4 := add_mem (Submodule.smul_mem _ a h1) (h2 x)
  rw [← h3] at h4
  exact h4

/-- Proposition 7.5, the symmetric half. The map `(q, *) : Sym²V → ℝ ⊕ V` is onto and equivariant
for `Aut(J)`. For `n = 26` the space `Sym²V` has dimension `351 = 1 + 26 + 324` and the kernel has
dimension 324. -/
theorem IsCarrier.channels_symmetric :
    Function.Surjective (symProj E) ∧
      (∀ g ∈ Aut E, ∀ t : V ⊗[ℝ] V,
        TensorProduct.lift E.B (TensorProduct.map g.toLinearMap g.toLinearMap t) =
            TensorProduct.lift E.B t ∧
          TensorProduct.lift E.mul (TensorProduct.map g.toLinearMap g.toLinearMap t) =
            g (TensorProduct.lift E.mul t)) ∧
      finrank ℝ (symTensor ℝ V) = 1 + finrank ℝ V + finrank ℝ (LinearMap.ker (symProj E)) ∧
      (finrank ℝ V = 26 → finrank ℝ (symTensor ℝ V) = 351 ∧
        finrank ℝ (LinearMap.ker (symProj E)) = 324) := by
  have := hE.finite
  have h1 := hE.symProj_surjective
  have h2 := LinearMap.finrank_range_add_finrank_ker (symProj E)
  rw [LinearMap.range_eq_top.2 h1, finrank_top, Module.finrank_prod, Module.finrank_self] at h2
  have h3 := finrank_symTensor (k := ℝ) (W := V)
  refine ⟨h1, fun g hg t => ?_, h2.symm, fun hn => ?_⟩
  · induction t using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul]
      exact ⟨Aut.form hg x y, (Aut.map_mul hg x y).symm⟩
    | add s t hs ht => simp only [map_add, hs.1, hs.2, ht.1, ht.2, and_self]
  · rw [hn] at h2 h3
    omega

/-- `so(V) = Der(J) ⊕ ker D`. -/
lemma isCompl_kerSo : IsCompl E.kerSo (LinearMap.ker (curvSo hE)) := by
  have := hE.finite
  have h2 : 2 ≤ finrank ℝ V := by have := hE.three_le; omega
  have h5 := LinearMap.finrank_range_add_finrank_ker (curvSo hE)
  rw [LinearMap.range_eq_top.2 (curvSo_surjective hE), finrank_top] at h5
  have h6 := finrank_kerSo (E := E.toMetricAlgebra)
  refine (Submodule.isCompl_iff_disjoint _ _ (by omega)).2 (Submodule.disjoint_def.2 ?_)
  intro X hX hX'
  have h7 := Rstar_of_mem_rho_zero hE.nondeg hE.rho hX
  have h8 := Rstar_of_curvSo hE hX'
  rw [h8] at h7
  exact (smul_eq_zero.1 h7.symm).resolve_left (by positivity)

/-- Proposition 7.5, the antisymmetric half. The map `D : Λ²V → Der(J)`, `D(x ∧ z) = D_{x,z}`, is
onto and equivariant for `Aut(J)`; `so(V) = Der(J) ⊕ ker D` is an orthogonal decomposition for the
trace form. For `n = 26` the dimensions are `325 = 52 + 273`. -/
theorem IsCarrier.channels_antisymmetric :
    Function.Surjective (curv hE) ∧
      (∀ g ∈ Aut E, ∀ t, (curv hE (exteriorPower.map 2 g.toLinearMap t) : Module.End ℝ V) =
        conjRep V g (curv hE t : Module.End ℝ V)) ∧
      LinearMap.ker (curvSo hE) = E.pair.orthogonal E.kerSo ∧
      IsCompl E.kerSo (LinearMap.ker (curvSo hE)) ∧
      finrank ℝ (LinearMap.ker (curv hE)) = finrank ℝ (LinearMap.ker (curvSo hE)) ∧
      (finrank ℝ V = 26 → finrank ℝ (⋀[ℝ]^2 V) = 325 ∧ finrank ℝ E.kerDefect = 52 ∧
        finrank ℝ (LinearMap.ker (curv hE)) = 273) := by
  have := hE.finite
  have h1 : Function.Surjective (curv hE) :=
    (curvSo_surjective hE).comp (extEquiv hE).surjective
  have h2 : 2 ≤ finrank ℝ V := by have := hE.three_le; omega
  have h3 := (extEquiv hE).finrank_eq
  have h4 := LinearMap.finrank_range_add_finrank_ker (curv hE)
  rw [LinearMap.range_eq_top.2 h1, finrank_top] at h4
  have h5 := LinearMap.finrank_range_add_finrank_ker (curvSo hE)
  rw [LinearMap.range_eq_top.2 (curvSo_surjective hE), finrank_top] at h5
  refine ⟨h1, fun g hg t => curv_map hE hg t, ker_curvSo hE, ?_, by omega, fun hn => ?_⟩
  · exact isCompl_kerSo hE
  · have h6 := finrank_so_26 (E := E) hE.nondeg hn
    have h7 := hE.finrank_der.2.2.2 hn
    omega

omit hE in
/-- Proposition 7.5, the associator `A(x,y,z) = (x∘y)∘z - x∘(y∘z)` of `J`: on `V` it is
`-D_{x,z} y`; it is alternating in `(x, z)`, its cyclic sum is 0, and its full symmetrization is
0. -/
theorem associator (x y z : E.J) (u v w : V) :
    let A : E.J → E.J → E.J → E.J := fun x y z => (x * y) * z - x * (y * z)
    A (J.ofV E u) (J.ofV E v) (J.ofV E w) = J.ofV E (-E.delta u w v) ∧
      A z y x = -A x y z ∧ A x y x = 0 ∧ A x y z + A y z x + A z x y = 0 ∧
      A x y z + A y z x + A z x y + A x z y + A z y x + A y x z = 0 := by
  intro A
  have h : ∀ x y z, A z y x = -A x y z := fun x y z => by
    change (z * y) * x - z * (y * x) = -((x * y) * z - x * (y * z))
    rw [mul_comm (z * y), mul_comm z y, mul_comm z, mul_comm y x]; abel
  have h1 : ∀ x y z, A x y z + A y z x + A z x y = 0 := fun x y z => by
    change (x * y) * z - x * (y * z) + ((y * z) * x - y * (z * x)) + ((z * x) * y - z * (x * y)) = 0
    rw [mul_comm (y * z) x, mul_comm (z * x) y, mul_comm (x * y) z]; abel
  refine ⟨?_, h x y z, ?_, h1 x y z, ?_⟩
  · change (J.ofV E u * J.ofV E v) * J.ofV E w - J.ofV E u * (J.ofV E v * J.ofV E w) = _
    rw [map_neg, ← (inner_der u w v).1, neg_sub, mul_comm (J.ofV E w) (J.ofV E u * J.ofV E v),
      mul_comm (J.ofV E w) (J.ofV E v)]
  · change (x * y) * x - x * (y * x) = 0
    rw [mul_comm (x * y), mul_comm x y, sub_self]
  · have h2 := h1 x y z
    have h3 := h1 x z y
    have h4 : A x y z + A y z x + A z x y + A x z y + A z y x + A y x z =
      (A x y z + A y z x + A z x y) + (A x z y + A z y x + A y x z) := by abel
    rw [h4, h2, h3, add_zero]

end Symmetric

/-! ### Theorem 7.8 and Corollary 7.9 -/

section Marking

variable (hE : IsCarrier E)

/-- Theorem 7.8 (The 273 in curvature, markings, and focal geometry), the first two isomorphisms.
`ker (D : Λ²V → Der(J)) ≅ so(V)/Der(J) ≅ T_d(O(V,q)·d)`, where the tangent space is the image of
`A ↦ A·d`. The first isomorphism is the projection, the second is induced by `A ↦ A·d`; `D`,
`A ↦ A·d` and `Λ²V ≅ so(V)` are equivariant for `Aut(J)`. For `n = 26` the dimension is 273. The
fourth space of the theorem, the kernel of the Jacobi operator of the focal manifold, is not
treated. -/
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
        finrank ℝ (E.so ⧸ E.kerSo) = 273 ∧ finrank ℝ (LinearMap.range E.DcSo) = 273) := by
  have := hE.finite
  let e₀ : LinearMap.ker (curv hE) ≃ₗ[ℝ] LinearMap.ker (curvSo hE) :=
    LinearEquiv.ofSubmodules (extEquiv hE) _ _ (by
      rw [curv, LinearMap.ker_comp]
      exact Submodule.map_comap_eq_of_surjective (extEquiv hE).surjective _)
  let e₁ := e₀.trans (Submodule.quotientEquivOfIsCompl _ _ (isCompl_kerSo hE)).symm
  let e₂ := E.DcSo.quotKerEquivRange
  refine ⟨⟨e₁, e₂, fun t => rfl, fun X => rfl⟩, fun g hg => ⟨fun t => ?_, curv_map hE hg,
    DcSo_soRep hg⟩, fun hn => ?_⟩
  · exact extSo_map ⟨g, aut_le_orth hg⟩ t
  · have h1 := (hE.channels_antisymmetric.2.2.2.2.2 hn).2.2
    have h2 := e₁.finrank_eq
    have h3 : finrank ℝ (E.so ⧸ E.kerSo) = finrank ℝ (LinearMap.range E.DcSo) := e₂.finrank_eq
    omega

/-- Theorem 7.8, the crossed exact sequences (27): `0 → ker D → Λ²V → Der(J) → 0` and
`0 → Der(J) → so(V) → T_d(O(V,q)·d) → 0`. The kernel of `A ↦ A·d` is `Der(J)`, the kernel of `D` is
its orthogonal complement, and for `n = 26` the operator `δ_d* δ_d` is 0 on `Der(J)` and 18 on
`ker D`. -/
theorem IsCarrier.crossed_sequences :
    Function.Surjective (curv hE) ∧
      (∀ X : E.so, E.DcSo X = 0 ↔ (X : Module.End ℝ V) ∈ E.kerDefect) ∧
      LinearMap.ker (curvSo hE) = E.pair.orthogonal E.kerSo ∧
      (haveI := hE.finite
       finrank ℝ V = 26 → (∀ X ∈ E.kerSo, DstarD hE.nondeg X = 0) ∧
        ∀ X ∈ LinearMap.ker (curvSo hE), DstarD hE.nondeg X = (18 : ℝ) • X) := by
  have := hE.finite
  refine ⟨hE.channels_antisymmetric.1, fun X => E.mem_kerSo X, ker_curvSo hE, fun hn =>
    ⟨fun X hX => DstarD_of_mem hE.nondeg hX, fun X hX => ?_⟩⟩
  have h1 := defect_identity_rho_zero hE.nondeg hE.rho
  have h8 := Rstar_of_curvSo hE hX
  rw [h1, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, h8, smul_zero, sub_zero,
    hn]
  norm_num

include hE in
/-- Corollary 7.9 (The magical deformation-nullity ladder), the algebraic columns of the table:
`dim V`, `dim so(V)`, `dim Der(J)` and `dim so(V)/Der(J)`, which is the dimension of the tangent
space of the orbit of the markings. The nullity and the index of the focal manifold are not
treated. -/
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
        finrank ℝ (E.so ⧸ E.kerSo) = 273) := by
  have := hE.finite
  have h0 := hE.finrank_mem
  have h1 := finrank_so (E := E.toMetricAlgebra) hE.nondeg
  obtain ⟨a, b, c, d⟩ := hE.finrank_der
  have h2 := finrank_kerSo (E := E.toMetricAlgebra)
  have h3 := E.kerSo.finrank_quotient_add_finrank
  refine ⟨by simpa using h0, E.DcSo.quotKerEquivRange.finrank_eq.symm, fun hn => ?_, fun hn => ?_,
    fun hn => ?_, fun hn => ?_⟩ <;> rw [hn] at h1 <;> norm_num at h1
  · have h1 : finrank ℝ E.so = 10 := by exact_mod_cast h1
    have := a hn; omega
  · have h1 : finrank ℝ E.so = 28 := by exact_mod_cast h1
    have := b hn; omega
  · have h1 : finrank ℝ E.so = 91 := by exact_mod_cast h1
    have := c hn; omega
  · have h1 : finrank ℝ E.so = 325 := by exact_mod_cast h1
    have := d hn; omega

end Marking

end

end Albert27
