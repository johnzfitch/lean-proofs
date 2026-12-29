/-
"Albert 27", Lemma 7.6 (the orthogonal marking lemma), Proposition 8.5 and Corollary 8.6.

Lemma 7.6 is stated for a Euclidean space `W` and a tensor `t`, taken as a multilinear form of
degree `k`; the metric identifies all tensors of degree `k` with such forms. `G` is the stabilizer
of `t` in `SO(W)`, and its Lie algebra is the set of the skew operators `A` with `exp(sA) ∈ G` for
all real `s`. The tangent space `T_t(SO(W)·t)` is the image of the derivative of the orbit map,
that is the set of the velocities of the curves `s ↦ exp(sA)·t` at `s = 0`. The complement `𝔪` is
orthogonal for the invariant form `-Tr(AB)`.

For the orbit `O(V,q)·d` of Proposition 8.5 the algebraic part is proved: it is `O(V,q)/Aut(J)`, and
the image of the derivative has dimension 273 for `n = 26`.
-/
import Albert27.Channels
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)
open NormedSpace (exp)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ### Lemma 7.6 -/

section Lemma

/-- The linear algebra of Lemma 7.6. Let a group act on `M` and `N`, let `φ : M → N` be equivariant
with kernel `𝔤`, and let `𝔪` be an invariant complement of `𝔤`. Then `φ` is an isomorphism of `𝔪`
with the image of `φ`; if `P : M → M` is equivariant with values in `𝔤` and is a bijection on `𝔤`,
then `ker P ≅ 𝔪`. Both isomorphisms are equivariant. -/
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
      ∀ (g : Γ) (A B : LinearMap.ker P), (B : M) = ρ g A → (e B : M) = ρ g (e A) := by
  have key : ∀ S : Submodule ℝ M, IsCompl (LinearMap.ker φ) S →
      ∃ e : S ≃ₗ[ℝ] LinearMap.range φ, ∀ A, (e A : N) = φ A := fun S hS => by
    refine ⟨LinearEquiv.ofBijective (φ.rangeRestrict.domRestrict S) ⟨?_, ?_⟩, fun A => rfl⟩
    · refine (injective_iff_map_eq_zero _).2 fun A hA => Subtype.ext ?_
      exact Submodule.disjoint_def.1 hS.disjoint _ (LinearMap.mem_ker.2 (congrArg Subtype.val hA))
        A.2
    · rintro ⟨_, A, rfl⟩
      obtain ⟨B, hB, C, hC, h⟩ := Submodule.mem_sup.1
        (show A ∈ LinearMap.ker φ ⊔ S by rw [hS.sup_eq_top]; trivial)
      refine ⟨⟨C, hC⟩, Subtype.ext ?_⟩
      change φ C = φ A
      rw [← h, map_add, LinearMap.mem_ker.1 hB, zero_add]
  have hcP : IsCompl (LinearMap.ker φ) (LinearMap.ker P) := by
    refine ⟨Submodule.disjoint_def.2 fun A hA hA' => hP1 A hA hA', ?_⟩
    rw [codisjoint_iff, eq_top_iff]
    intro A _
    obtain ⟨B, hB, hB'⟩ := hP2 (P A) (hP A)
    refine Submodule.mem_sup.2 ⟨B, hB, A - B, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hB', sub_self]
  obtain ⟨e, he⟩ := key 𝔪 hc
  obtain ⟨e', he'⟩ := key _ hcP
  refine ⟨fun g A hA => by rw [LinearMap.mem_ker, hP3, LinearMap.mem_ker.1 hA, map_zero],
    ⟨e, he, fun g A B h => by rw [he, he, h, hφ]⟩, e'.trans e.symm, fun A => ?_,
    fun g A B h => ?_⟩
  · rw [← he, LinearEquiv.trans_apply, e.apply_symm_apply, he']
  · have h1 : ∀ A, φ (e.symm (e' A)) = φ A := fun A => by rw [← he, e.apply_symm_apply, he']
    refine sub_eq_zero.1 (Submodule.disjoint_def.1 hc.disjoint _ ?_ ?_)
    · rw [LinearMap.mem_ker, map_sub, hφ]
      change φ (e.symm (e' B)) - σ g (φ (e.symm (e' A))) = 0
      rw [h1, h1, h, hφ, sub_self]
    · exact sub_mem (Subtype.prop _) (h𝔪 g _ (Subtype.prop _))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `so(W)`: the skew operators of a Euclidean space. -/
def skewOp (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    Submodule ℝ (W →L[ℝ] W) where
  carrier := {A | ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)}
  add_mem' hA hB x y := by
    simp only [add_apply, inner_add_left, inner_add_right, hA x y, hB x y]
    ring
  zero_mem' x y := by simp
  smul_mem' a A hA x y := by
    simp only [smul_apply, inner_smul_left, inner_smul_right, hA x y]
    simp

/-- The stabilizer of the tensor `t` in `SO(W)`. -/
def soStab (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) : Subgroup (W ≃ₗᵢ[ℝ] W) where
  carrier := {g | LinearMap.det (g.toLinearEquiv : W →ₗ[ℝ] W) = 1 ∧
    ∀ v : ι → W, t (fun i => g (v i)) = t v}
  mul_mem' {g h} hg hh := by
    refine ⟨?_, fun v => (hg.2 _).trans (hh.2 v)⟩
    have h1 : ((g * h).toLinearEquiv : W →ₗ[ℝ] W) =
      (g.toLinearEquiv : W →ₗ[ℝ] W) * (h.toLinearEquiv : W →ₗ[ℝ] W) := rfl
    rw [h1, map_mul, hg.1, hh.1, one_mul]
  one_mem' := ⟨LinearMap.det_id, fun _ => rfl⟩
  inv_mem' {g} hg := by
    refine ⟨?_, fun v => ?_⟩
    · have h1 : (g.toLinearEquiv : W →ₗ[ℝ] W) * ((g⁻¹).toLinearEquiv : W →ₗ[ℝ] W) = 1 :=
        LinearMap.ext fun x => g.apply_symm_apply x
      have h2 := congrArg LinearMap.det h1
      rw [map_mul, hg.1, one_mul, map_one] at h2
      exact h2
    · rw [← hg.2]
      exact congrArg t (funext fun i => g.apply_symm_apply (v i))

/-- The action `(g·t)(v₁,…) = t(g⁻¹v₁,…)` of the isometries on tensors. -/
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

omit [FiniteDimensional ℝ W] [DecidableEq ι] in
lemma tensorRep_apply (g : W ≃ₗᵢ[ℝ] W) (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ)
    (v : ι → W) : tensorRep W ι g t v = t fun i => g.symm (v i) := rfl

omit [Fintype ι] [FiniteDimensional ℝ W] in
private lemma comp_update
    (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) (A : W →L[ℝ] W) (i : ι) (v : ι → W) :
    t.compContinuousLinearMap (Function.update (fun _ => .id ℝ W) i A) v =
      t (Function.update v i (A (v i))) := by
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg t (funext fun j => ?_)
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The action of an operator on a tensor, `(A·t)(v₁,…) = -Σ t(v₁,…,Av_i,…)`. -/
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

omit [FiniteDimensional ℝ W] in
lemma tensorDer_apply (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) (A : W →L[ℝ] W)
    (v : ι → W) : tensorDer t A v = -∑ i, t (Function.update v i (A (v i))) := by
  change (-∑ i, t.compContinuousLinearMap (Function.update (fun _ => .id ℝ W) i A)) v = _
  rw [neg_apply, sum_apply]
  simp only [comp_update]

/-- The derivative of the orbit map: `d/ds t(exp(-sA) v) = (A·t)(exp(-sA) v)`. -/
lemma hasDerivAt_orbit (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) (A : W →L[ℝ] W)
    (v : ι → W) (s : ℝ) :
    HasDerivAt (fun s : ℝ => t fun i => exp (s • -A) (v i))
      (tensorDer t A fun i => exp (s • -A) (v i)) s := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have h1 : ∀ i, HasDerivAt (fun s : ℝ => exp (s • -A) (v i)) (-A (exp (s • -A) (v i))) s :=
    fun i => by
      have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) s).clm_apply (hasDerivAt_const s (v i))
      simpa using h
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun (s : ℝ) i => exp (s • -A) (v i)) s
    (t.hasFDerivAt fun i => exp (s • -A) (v i)) (hasDerivAt_pi.2 h1)
  refine h2.congr_deriv ?_
  rw [tensorDer_apply, ContinuousMultilinearMap.linearDeriv_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => t.toMultilinearMap.map_update_neg _ i _

/-- `exp(sA)` for a skew operator, as a linear isometry. -/
lemma exists_exp_isometry {A : W →L[ℝ] W} (hA : A ∈ skewOp W) (s : ℝ) :
    ∃ g : W ≃ₗᵢ[ℝ] W, LinearMap.det (g.toLinearEquiv : W →ₗ[ℝ] W) = 1 ∧
      (∀ x, g x = exp (s • A) x) ∧ ∀ x, g.symm x = exp (s • -A) x := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  let : NormedAlgebra ℚ (W →L[ℝ] W) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hm : ∀ s u : ℝ, exp (s • A) * exp (u • A) = exp ((s + u) • A) := fun s u => by
    rw [add_smul, NormedSpace.exp_add_of_commute
      (((Commute.refl A).smul_left s).smul_right u)]
  have hz : exp ((0 : ℝ) • A) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
  have hn : ∀ s : ℝ, s • -A = (-s) • A := fun s => by rw [smul_neg, neg_smul]
  -- the inner product is constant along the flow
  have hi : ∀ s x y, inner ℝ (exp (s • A) x) (exp (s • A) y) = inner ℝ x y := fun s x y => by
    have h1 : ∀ s, HasDerivAt (fun s : ℝ => inner ℝ (exp (s • A) x) (exp (s • A) y)) 0 s :=
      fun s => by
        have h : ∀ x, HasDerivAt (fun s : ℝ => exp (s • A) x) (A (exp (s • A) x)) s := fun x => by
          simpa using
            (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s x)
        have h2 := (h x).inner ℝ (h y)
        rwa [hA, add_neg_cancel] at h2
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) s 0
    simpa [hz] using h2
  let F : ℝ → W →ₗ[ℝ] W := fun s => (exp (s • A) : W →L[ℝ] W)
  have hd : ∀ s : ℝ, LinearMap.det (F s) * LinearMap.det (F s) = LinearMap.det (F (s + s)) :=
    fun s => by rw [← map_mul]; simp only [F]; rw [← hm]; rfl
  let e : W ≃ₗ[ℝ] W := LinearEquiv.ofLinearMap (F s) (F (-s))
    (LinearMap.ext fun x => by
      change (exp (s • A) * exp ((-s) • A)) x = x
      rw [hm, add_neg_cancel, hz]; rfl)
    (LinearMap.ext fun x => by
      change (exp ((-s) • A) * exp (s • A)) x = x
      rw [hm, neg_add_cancel, hz]; rfl)
  let g : W ≃ₗᵢ[ℝ] W := e.isometryOfInner (hi s)
  refine ⟨g, ?_, fun x => rfl, fun x => by rw [hn]; rfl⟩
  have h1 := hd (s / 2)
  rw [add_halves] at h1
  have h2 : (0 : ℝ) ≤ LinearMap.det (g.toLinearEquiv : W →ₗ[ℝ] W) := by
    change (0 : ℝ) ≤ LinearMap.det (F s)
    rw [← h1]; exact mul_self_nonneg _
  have h3 := LinearMap.normDet_eq_abs_det (g.toLinearEquiv : W →ₗ[ℝ] W)
  rw [abs_of_nonneg h2] at h3
  rw [← h3]
  exact g.toLinearIsometry.normDet_eq_one

/-- The Lie algebra of the stabilizer of `t`: the skew operators `A` such that `exp(sA)` lies in
the stabilizer for all real `s`. -/
def stabLie (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) : Set (W →L[ℝ] W) :=
  {A | A ∈ skewOp W ∧ ∀ s : ℝ, ∃ g ∈ soStab t, ∀ x, g x = exp (s • A) x}

/-- The Lie algebra of the stabilizer of `t` is the kernel of `A ↦ A·t`. -/
theorem mem_stabLie (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) (A : W →L[ℝ] W) :
    A ∈ stabLie t ↔ A ∈ skewOp W ∧ tensorDer t A = 0 := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hz : ∀ A : W →L[ℝ] W, exp ((0 : ℝ) • A) = 1 := fun A => by
    rw [zero_smul, NormedSpace.exp_zero]
  refine and_congr_right fun hA => ⟨fun h => ?_, fun h s => ?_⟩
  · refine ContinuousMultilinearMap.ext fun v => ?_
    have h1 := hasDerivAt_orbit t A v 0
    have h2 : (fun s : ℝ => t fun i => exp (s • -A) (v i)) = fun _ => t v := funext fun s => by
      obtain ⟨g, hg, h3⟩ := h (-s)
      rw [← hg.2 v]
      refine congrArg t (funext fun i => ?_)
      rw [h3, smul_neg, neg_smul]
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const 0 (t v))
    simpa [hz] using h3
  · obtain ⟨g, hg, h1, -⟩ := exists_exp_isometry hA s
    refine ⟨g, ⟨hg, fun v => ?_⟩, h1⟩
    have h2 : ∀ s, HasDerivAt (fun s : ℝ => t fun i => exp (s • -A) (v i)) 0 s := fun s => by
      have h3 := hasDerivAt_orbit t A v s
      rwa [h] at h3
    have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
      (fun s => (h2 s).deriv) (-s) 0
    simp only [hz] at h3
    refine Eq.trans (congrArg t (funext fun i => ?_)) h3
    rw [h1, smul_neg, neg_smul, neg_neg]

/-- The conjugation action of the isometries on operators. -/
def isoConj (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    Representation ℝ (W ≃ₗᵢ[ℝ] W) (W →L[ℝ] W) where
  toFun g :=
    { toFun := fun A => (g.toContinuousLinearEquiv : W →L[ℝ] W) ∘L A ∘L
        (g.symm.toContinuousLinearEquiv : W →L[ℝ] W)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  map_one' := rfl
  map_mul' _ _ := rfl

omit [FiniteDimensional ℝ W] in
lemma isoConj_apply (g : W ≃ₗᵢ[ℝ] W) (A : W →L[ℝ] W) (x : W) :
    isoConj W g A x = g (A (g.symm x)) := rfl

omit [FiniteDimensional ℝ W] in
lemma isoConj_mem (g : W ≃ₗᵢ[ℝ] W) {A : W →L[ℝ] W} (hA : A ∈ skewOp W) :
    isoConj W g A ∈ skewOp W := fun x y => by
  rw [isoConj_apply, isoConj_apply, ← g.symm.inner_map_map, g.symm_apply_apply, hA,
    ← g.inner_map_map (g.symm x), g.apply_symm_apply]

omit [FiniteDimensional ℝ W] in
/-- `(gAg⁻¹)·t = g·(A·t)` for `g` in the stabilizer of `t`. -/
lemma tensorDer_conj (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) {g : W ≃ₗᵢ[ℝ] W}
    (hg : g ∈ soStab t) (A : W →L[ℝ] W) :
    tensorDer t (isoConj W g A) = tensorRep W ι g (tensorDer t A) := by
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [tensorRep_apply, tensorDer_apply, tensorDer_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← hg.2 (Function.update (fun i => g.symm (v i)) i _)]
  refine congrArg t (funext fun j => ?_)
  by_cases h : j = i
  · subst h; simp [isoConj_apply]
  · simp [h]

/-- The trace form `Tr(AB)` on operators. -/
def opTrace (A B : W →L[ℝ] W) : ℝ := trace ℝ W ((A : W →ₗ[ℝ] W) * (B : W →ₗ[ℝ] W))

omit [FiniteDimensional ℝ W] in
lemma opTrace_conj (g : W ≃ₗᵢ[ℝ] W) (A B : W →L[ℝ] W) :
    opTrace (isoConj W g A) (isoConj W g B) = opTrace A B := by
  have h : ((isoConj W g A : W →L[ℝ] W) : W →ₗ[ℝ] W) * (isoConj W g B : W →L[ℝ] W) =
      g.toLinearEquiv.conj ((A : W →ₗ[ℝ] W) * (B : W →ₗ[ℝ] W)) := by
    ext x
    change g (A (g.symm (g (B (g.symm x))))) = g (A (B (g.symm x)))
    rw [g.symm_apply_apply]
  rw [opTrace, h, LinearMap.trace_conj']; rfl

/-- The orthogonal complement of the Lie algebra of the stabilizer of `t` in `so(W)`, for the form
`-Tr(AB)`. -/
def markCompl (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) : Submodule ℝ (skewOp W) where
  carrier := {A | ∀ B ∈ stabLie t, opTrace A.1 B = 0}
  add_mem' {A A'} hA hA' B hB := by
    have h1 := hA B hB
    have h2 := hA' B hB
    simp only [opTrace] at h1 h2 ⊢
    rw [show (((A + A' : skewOp W) : W →L[ℝ] W) : W →ₗ[ℝ] W) =
      ((A : W →L[ℝ] W) : W →ₗ[ℝ] W) + ((A' : W →L[ℝ] W) : W →ₗ[ℝ] W) from rfl, add_mul, map_add,
      h1, h2, add_zero]
  zero_mem' B _ := by
    simp only [opTrace]
    rw [show (((0 : skewOp W) : W →L[ℝ] W) : W →ₗ[ℝ] W) = 0 from rfl, zero_mul, map_zero]
  smul_mem' a A hA B hB := by
    have h1 := hA B hB
    simp only [opTrace] at h1 ⊢
    rw [show (((a • A : skewOp W) : W →L[ℝ] W) : W →ₗ[ℝ] W) =
      a • ((A : W →L[ℝ] W) : W →ₗ[ℝ] W) from rfl, smul_mul_assoc, map_smul, h1, smul_zero]

omit [FiniteDimensional ℝ W] in
lemma opTrace_comm (A B : W →L[ℝ] W) : opTrace A B = opTrace B A := LinearMap.trace_mul_comm _ _ _

/-- The conjugation action on `so(W)`. -/
def skewRep (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    Representation ℝ (W ≃ₗᵢ[ℝ] W) (skewOp W) where
  toFun g := (isoConj W g).restrict fun _ hA => isoConj_mem g hA
  map_one' := rfl
  map_mul' _ _ := rfl

omit [FiniteDimensional ℝ W] in
lemma skewRep_coe (g : W ≃ₗᵢ[ℝ] W) (A : skewOp W) :
    (skewRep W g A : W →L[ℝ] W) = isoConj W g A := rfl

/-- The derivative at the identity of the orbit map `SO(W) → SO(W)·t`, a linear map on `so(W)`; see
`hasDerivAt_orbit`. -/
def orbitDer (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) :
    skewOp W →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ :=
  tensorDer t ∘ₗ (skewOp W).subtype

/-- `so(W) = 𝔤 ⊕ 𝔪` for the Lie algebra `𝔤` of the stabilizer of `t` and its orthogonal complement
`𝔪`. -/
lemma isCompl_markCompl (t : ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) :
    IsCompl (LinearMap.ker (orbitDer t)) (markCompl t) := by
  have hmem : ∀ A : skewOp W, A ∈ LinearMap.ker (orbitDer t) ↔ A.1 ∈ stabLie t := fun A => by
    rw [mem_stabLie, LinearMap.mem_ker]; exact (and_iff_right A.2).symm
  let β : LinearMap.BilinForm ℝ (skewOp W) := LinearMap.mk₂ ℝ (fun A B => -opTrace A.1 B.1)
    (fun A A' B => by
      simp only [opTrace]
      rw [show (((A + A' : skewOp W) : W →L[ℝ] W) : W →ₗ[ℝ] W) = ((A : W →L[ℝ] W) : W →ₗ[ℝ] W) +
        ((A' : W →L[ℝ] W) : W →ₗ[ℝ] W) from rfl, add_mul, map_add]; ring)
    (fun a A B => by
      simp only [opTrace]
      rw [show (((a • A : skewOp W) : W →L[ℝ] W) : W →ₗ[ℝ] W) =
        a • ((A : W →L[ℝ] W) : W →ₗ[ℝ] W) from rfl, smul_mul_assoc, map_smul]; simp)
    (fun A B B' => by
      simp only [opTrace]
      rw [show (((B + B' : skewOp W) : W →L[ℝ] W) : W →ₗ[ℝ] W) = ((B : W →L[ℝ] W) : W →ₗ[ℝ] W) +
        ((B' : W →L[ℝ] W) : W →ₗ[ℝ] W) from rfl, mul_add, map_add]; ring)
    (fun a A B => by
      simp only [opTrace]
      rw [show (((a • B : skewOp W) : W →L[ℝ] W) : W →ₗ[ℝ] W) =
        a • ((B : W →L[ℝ] W) : W →ₗ[ℝ] W) from rfl, mul_smul_comm, map_smul]; simp)
  have hβ : ∀ A B, β A B = -opTrace A.1 B.1 := fun _ _ => rfl
  have hsymm : LinearMap.IsSymm β := ⟨fun A B => by
    change β A B = β B A
    rw [hβ, hβ, opTrace_comm]⟩
  have hpos : ∀ A : skewOp W, A ≠ 0 → 0 < β A A := fun A hA => by
    have h := trace_sq_neg (β := innerₗ W) (fun x y => real_inner_comm y x)
      (fun x hx => real_inner_self_pos.2 hx) (T := ((A : W →L[ℝ] W) : W →ₗ[ℝ] W)) A.2 (fun h =>
        hA (Subtype.ext (ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x)))
    rw [hβ]
    exact neg_pos.2 h
  have hz : ∀ A, β A A = 0 → A = 0 := fun A h => by
    by_contra h0; exact (hpos A h0).ne' h
  have h1 : markCompl t = β.orthogonal (LinearMap.ker (orbitDer t)) := by
    ext A
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h B hB
      change β B A = 0
      rw [hβ, opTrace_comm, h _ ((hmem B).1 hB), neg_zero]
    · intro h B hB
      have h2 : β ⟨B, hB.1⟩ A = 0 := h ⟨B, hB.1⟩ ((hmem _).2 hB)
      rw [hβ, neg_eq_zero, opTrace_comm] at h2
      exact h2
  rw [h1]
  exact LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hsymm.isRefl
    ⟨fun x h => Subtype.ext (hz x (h x)), fun x h => Subtype.ext (hz x (h x))⟩

/-- Lemma 7.6 (Orthogonal marking lemma). Let `t` be a tensor on the Euclidean space `W`, `G` its
stabilizer in `SO(W)` and `𝔤` the Lie algebra of `G`, that is the kernel of `A ↦ A·t` on `so(W)`,
see `mem_stabLie`. The derivative of the orbit map restricts to an isomorphism of the orthogonal
complement `𝔪` of `𝔤` with the tangent space `T_t(SO(W)·t)`. If `P : so(W) → 𝔤` is `G`-equivariant
and is a bijection on `𝔤`, then `ker P ≅ 𝔪`. The isomorphisms are `G`-equivariant. The values of
`P` are taken in `so(W)`, with the condition that they lie in `𝔤`. -/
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
          (e B : skewOp W) = skewRep W g (e A) := by
  have hmem : ∀ A : skewOp W, orbitDer t A = 0 ↔ A.1 ∈ stabLie t := fun A => by
    rw [mem_stabLie]; exact (and_iff_right A.2).symm
  have hφ : ∀ (g : soStab t) (A : skewOp W),
      orbitDer t (skewRep W g.1 A) = tensorRep W ι g.1 (orbitDer t A) :=
    fun g A => tensorDer_conj t g.2 A
  have h𝔪 : ∀ (g : soStab t), ∀ A ∈ markCompl t, skewRep W g.1 A ∈ markCompl t :=
    fun g A hA B hB => by
      have h1 : isoConj W g.1 (isoConj W (g.1⁻¹) B) = B := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [skewRep_coe, ← h1, opTrace_conj]
      refine hA _ ((mem_stabLie t _).2 ⟨isoConj_mem _ hB.1, ?_⟩)
      rw [tensorDer_conj t (inv_mem g.2), ((mem_stabLie t B).1 hB).2, map_zero]
  have hc := isCompl_markCompl t
  let ρ : Representation ℝ (soStab t) (skewOp W) := (skewRep W).comp (soStab t).subtype
  let σ : Representation ℝ (soStab t) (ContinuousMultilinearMap ℝ (fun _ : ι => W) ℝ) :=
    (tensorRep W ι).comp (soStab t).subtype
  refine ⟨hc, ?_, fun P hP hP1 hP2 hP3 => ?_⟩
  · -- the orthogonal projection onto `𝔤` serves as `P`
    obtain ⟨-, ⟨e, he, he'⟩, -⟩ := marking_linear ρ σ (orbitDer t) hφ (markCompl t) h𝔪 hc
      (Submodule.projection _ _ hc) (fun A => LinearMap.mem_ker.1 (Submodule.projection_apply_mem
        hc A)) (fun A hA hA' => by
          rwa [Submodule.projection_apply_of_mem_left hc (LinearMap.mem_ker.2 hA)] at hA')
      (fun B hB => ⟨B, hB, Submodule.projection_apply_of_mem_left hc (LinearMap.mem_ker.2 hB)⟩)
      (fun g A => by
        have h1 := Submodule.sub_projection_mem hc A
        have h2 := Submodule.projection_apply_mem hc A
        have h3 : ρ g A = ρ g (Submodule.projection _ _ hc A) +
          ρ g (A - Submodule.projection _ _ hc A) := by rw [← map_add]; congr 1; abel
        rw [h3, map_add, Submodule.projection_apply_of_mem_left hc,
          (Submodule.projection_apply_eq_zero_iff hc).2 (show ρ g _ ∈ _ from h𝔪 g _ h1), add_zero]
        refine LinearMap.mem_ker.2 ((hφ g _).trans ?_)
        rw [LinearMap.mem_ker.1 h2, map_zero])
    exact ⟨e, he, fun g hg A B h => he' ⟨g, hg⟩ A B h⟩
  · obtain ⟨h0, -, e, he, he'⟩ := marking_linear ρ σ (orbitDer t) hφ (markCompl t) h𝔪 hc P
      (fun A => (hmem _).2 (hP A)) (fun A hA => hP1 A ((hmem A).1 hA))
      (fun B hB => by
        obtain ⟨A, hA, h⟩ := hP2 B ((hmem B).1 hB)
        exact ⟨A, (hmem A).2 hA, h⟩) (fun g A => hP3 g.1 g.2 A)
    exact ⟨fun g hg => h0 ⟨g, hg⟩, e, he, fun g hg A B h => he' ⟨g, hg⟩ A B h⟩

end Lemma

/-! ### Proposition 8.5 and Corollary 8.6 -/

section Orbit

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- The cubic tensors `d'` on `V` for which `(V, q, d')` is isometric to `(V, q, d)`. -/
def markings (E : EiconalAlgebra ℝ V) : Set E.Tri :=
  {F | ∃ g : V ≃ₗ[ℝ] V, (∀ x y, E.B (g x) (g y) = E.B x y) ∧ ∀ x y z, F (g x) (g y) (g z) =
    E.c x y z}

variable (hE : IsCarrier E)

include hE in
/-- Proposition 8.5 (The parameter space of Albert markings), the algebraic part. The set of the
cubic tensors `d'` with `(V,q,d') ≅ (V,q,d)` is the orbit `O(V,q)·d`, and `g ↦ g·d` is a bijection
of `O(V,q)/Aut(J)` with it. Its tangent space at `d` is the image of `A ↦ A·d` on `so(V)`; the
kernel is `Der(J)`, and for `n = 26` the dimension is `325 - 52 = 273`. The two components are in
`Components.lean`; the structure of a manifold is not treated. -/
theorem IsCarrier.markings_orbit :
    markings E = {F | ∃ g ∈ orth E, triRep E g E.cTri = F} ∧
      (∀ g ∈ orth E, triRep E g E.cTri = E.cTri ↔ g ∈ Aut E) ∧
      (∃ e : (orth E ⧸ (Aut E).subgroupOf (orth E)) ≃ markings E,
        ∀ g : orth E, (e (QuotientGroup.mk g) : E.Tri) = triRep E g.1 E.cTri) ∧
      (finrank ℝ V = 26 → finrank ℝ E.so = 325 ∧ finrank ℝ E.kerSo = 52 ∧
        finrank ℝ (LinearMap.range E.DcSo) = 273) := by
  have h1 : markings E = {F | ∃ g ∈ orth E, triRep E g E.cTri = F} := by
    ext F
    constructor
    · rintro ⟨g, hg, h⟩
      refine ⟨g, hg, ?_⟩
      ext x y z
      rw [triRep_apply, cTri_apply, ← h, g.apply_symm_apply, g.apply_symm_apply,
        g.apply_symm_apply]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g, hg, fun x y z => ?_⟩
      rw [triRep_apply, cTri_apply, g.symm_apply_apply, g.symm_apply_apply, g.symm_apply_apply]
  have h2 : ∀ g ∈ orth E, triRep E g E.cTri = E.cTri ↔ g ∈ Aut E := fun g hg => by
    rw [← tensorStab_eq hE.nondeg, mem_tensorStab]
    constructor
    · intro h
      refine ⟨hg, fun x y z => ?_⟩
      have h3 : triRep E g E.cTri (g x) (g y) (g z) = E.cTri (g x) (g y) (g z) := by rw [h]
      rw [triRep_apply, g.symm_apply_apply, g.symm_apply_apply, g.symm_apply_apply, cTri_apply,
        cTri_apply] at h3
      exact h3.symm
    · intro h
      ext x y z
      rw [triRep_apply, cTri_apply, cTri_apply, ← h.2, g.apply_symm_apply, g.apply_symm_apply,
        g.apply_symm_apply]
  refine ⟨h1, h2, ?_, fun hn => ?_⟩
  · let f : orth E → markings E := fun g => ⟨triRep E g.1 E.cTri, h1 ▸ ⟨g.1, g.2, rfl⟩⟩
    have h3 : ∀ g h : orth E, f g = f h ↔ g⁻¹ * h ∈ (Aut E).subgroupOf (orth E) := fun g h => by
      rw [Subgroup.mem_subgroupOf, ← h2 _ (g⁻¹ * h).2, ← Subtype.coe_inj]
      change triRep E g.1 E.cTri = triRep E h.1 E.cTri ↔ triRep E (g.1⁻¹ * h.1) E.cTri = _
      rw [map_mul, Module.End.mul_apply]
      constructor
      · intro h4
        rw [← h4, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      · intro h4
        have h5 := congrArg (triRep E g.1) h4
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h5
        exact h5.symm
    let e : (orth E ⧸ (Aut E).subgroupOf (orth E)) → markings E :=
      Quotient.lift f fun g h hgh => (h3 g h).2 (QuotientGroup.leftRel_apply.1 hgh)
    refine ⟨Equiv.ofBijective e ⟨?_, ?_⟩, fun g => rfl⟩
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact QuotientGroup.eq.2 ((h3 g h).1 hgh)
    · rintro ⟨F, hF⟩
      obtain ⟨g, hg, rfl⟩ := h1 ▸ hF
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, rfl⟩
  · obtain ⟨-, h3, -, -, -, h4⟩ := hE.ladder
    have h5 := finrank_kerSo (E := E.toMetricAlgebra)
    have := h4 hn
    omega

/-- The derivative of `g ↦ (g·q, g·d)` on `GL(V)` at the identity, up to the sign:
`A ↦ (A·q, A·d)`. -/
def glDer (E : EiconalAlgebra ℝ V) : Module.End ℝ V →ₗ[ℝ] LinearMap.BilinForm ℝ V × E.Tri :=
  LinearMap.prod
    { toFun := fun A => E.B ∘ₗ A + E.B.compl₂ A
      map_add' := fun A A' => by ext; simp; ring
      map_smul' := fun a A => by ext; simp }
    E.Dc

lemma glDer_fst (A : Module.End ℝ V) (x y : V) :
    (glDer E A).1 x y = E.B (A x) y + E.B x (A y) := rfl

lemma ker_glDer : LinearMap.ker (glDer E) = E.kerDefect.toSubmodule := by
  ext A
  rw [LinearMap.mem_ker, Prod.ext_iff]
  refine and_congr ⟨fun h => mem_so.2 fun x y => ?_, fun h => ?_⟩ Iff.rfl
  · have h1 := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    rw [glDer_fst] at h1
    exact eq_neg_of_add_eq_zero_left h1
  · ext x y
    rw [glDer_fst, mem_so.1 h]
    exact neg_add_cancel _

include hE in
/-- Corollary 8.6 (The full-carrier deformation space), the algebraic part. The stabilizer of the
pair `(q, d)` in `GL(V)` is `Aut(J)`. The image of `A ↦ (A·q, A·d)` on `gl(V)`, which is the
tangent space of the orbit, is `gl(V)/Der(J)`; for `n = 26` its dimension is
`676 - 52 = 624 = 1 + 26 + 324 + 273`. The operators with `A·q = 0` are those of `so(V)`, which
give the space of dimension 273 of Proposition 8.5, and the image of `A ↦ A·q` has dimension
`351 = 1 + 26 + 324`. -/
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
          finrank ℝ (LinearMap.ker (curv hE))) := by
  have := hE.finite
  have h0 : ∀ A, (glDer E A).1 = 0 ↔ A ∈ E.so := fun A => by
    constructor
    · intro h
      refine mem_so.2 fun x y => ?_
      have h1 := LinearMap.congr_fun (LinearMap.congr_fun h x) y
      rw [glDer_fst] at h1
      exact eq_neg_of_add_eq_zero_left h1
    · intro h
      ext x y
      rw [glDer_fst, mem_so.1 h]
      exact neg_add_cancel _
  refine ⟨fun g => ?_, ker_glDer, h0, fun hn => ?_⟩
  · rw [← tensorStab_eq hE.nondeg, mem_tensorStab]
  · have h1 : finrank ℝ (Module.End ℝ V) = 676 := by
      rw [Module.finrank_linearMap, hn]
    have h2 := LinearMap.finrank_range_add_finrank_ker (glDer E)
    have h3 := LinearMap.finrank_range_add_finrank_ker (LinearMap.fst ℝ _ _ ∘ₗ glDer E)
    have h4 : LinearMap.ker (LinearMap.fst ℝ _ _ ∘ₗ glDer E) = E.so.toSubmodule := by
      ext A; exact h0 A
    have h5 := hE.finrank_der.2.2.2 hn
    have h6 := finrank_so_26 (E := E) hE.nondeg hn
    have h7 := hE.channels_symmetric.2.2.2 hn
    have h8 := hE.channels_antisymmetric.2.2.2.2.2 hn
    rw [h4] at h3
    rw [ker_glDer] at h2
    have h2 : finrank ℝ (LinearMap.range (glDer E)) + finrank ℝ E.kerDefect =
      finrank ℝ (Module.End ℝ V) := h2
    have h3 : finrank ℝ (LinearMap.range (LinearMap.fst ℝ _ _ ∘ₗ glDer E)) + finrank ℝ E.so =
      finrank ℝ (Module.End ℝ V) := h3
    omega

end Orbit

end

end Albert27
