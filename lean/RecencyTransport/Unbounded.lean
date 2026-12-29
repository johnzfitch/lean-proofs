/-
"Identity-Protected Recency Transport", Section 3: the few general facts on unbounded operators
that the section uses. An operator is a linear map on a subspace of a complex Hilbert space
(`LinearPMap`). `IsResolvent A z R` says that the bounded operator `R` is `(A - z)⁻¹`, and `Spec A`
is the spectrum.

A symmetric operator for which `A - z` and `A - z̄` are onto is self-adjoint, and `z` is not in its
spectrum.
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach

namespace RecencyTransport

open ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bounded operator `R` is the resolvent `(A - z)⁻¹`: it maps into the domain, and it is a
right inverse and a left inverse of `A - z`. -/
structure IsResolvent (A : H →ₗ.[ℂ] H) (z : ℂ) (R : H →L[ℂ] H) : Prop where
  mem : ∀ f, R f ∈ A.domain
  right : ∀ f, A ⟨R f, mem f⟩ - z • R f = f
  left : ∀ u : A.domain, R (A u - z • (u : H)) = u

/-- The spectrum: the complex numbers `z` for which `A - z` has no bounded inverse. -/
def Spec (A : H →ₗ.[ℂ] H) : Set ℂ := {z | ¬ ∃ R, IsResolvent A z R}

/-- `z` is an eigenvalue of `A`. -/
def IsEigenvalue (A : H →ₗ.[ℂ] H) (z : ℂ) : Prop := ∃ u : A.domain, (u : H) ≠ 0 ∧ A u = z • (u : H)

variable {A : H →ₗ.[ℂ] H} {z w : ℂ} {R S : H →L[ℂ] H}

/-- The resolvent is unique. -/
lemma IsResolvent.unique (hR : IsResolvent A z R) (hS : IsResolvent A z S) : R = S := by
  ext1 f
  have := hR.left ⟨S f, hS.mem f⟩
  rwa [hS.right f] at this

/-- A right inverse of `A - z` is the resolvent if `z` is not an eigenvalue. -/
lemma isResolvent_of_right (hz : ¬ IsEigenvalue A z)
    (h : ∀ f, ∃ hf : R f ∈ A.domain, A ⟨R f, hf⟩ - z • R f = f) : IsResolvent A z R := by
  refine ⟨fun f => (h f).1, fun f => (h f).2, fun u => ?_⟩
  obtain ⟨h1, h2⟩ := h (A u - z • (u : H))
  by_contra hne
  refine hz ⟨⟨_, h1⟩ - u, ?_, ?_⟩
  · simpa [sub_eq_zero] using hne
  · rw [LinearPMap.map_sub]
    simp only [AddSubgroupClass.coe_sub, smul_sub]
    rw [sub_eq_sub_iff_sub_eq_sub, h2]

/-- An eigenvalue belongs to the spectrum. -/
lemma IsEigenvalue.mem_spec (h : IsEigenvalue A z) : z ∈ Spec A := by
  rintro ⟨R, hR⟩
  obtain ⟨u, hu, h1⟩ := h
  have := hR.left u
  rw [h1, sub_self, map_zero] at this
  exact hu this.symm

/-- `A` is symmetric: `⟨A u, v⟩ = ⟨u, A v⟩` on the domain. -/
def IsSymm (A : H →ₗ.[ℂ] H) : Prop := A.IsFormalAdjoint A

lemma IsSymm.inner_sub (h : IsSymm A) (z : ℂ) (u v : A.domain) :
    inner ℂ (A u - z • (u : H)) (v : H) = inner ℂ (u : H) (A v - conj z • (v : H)) := by
  rw [inner_sub_left, inner_sub_right, h u v, inner_smul_left, inner_smul_right]

/-- The eigenvalues of a symmetric operator are real. -/
lemma IsSymm.eigenvalue_real (h : IsSymm A) (hz : IsEigenvalue A z) : conj z = z := by
  obtain ⟨u, hu, h1⟩ := hz
  have h2 := h u u
  rw [h1, inner_smul_left, inner_smul_right] at h2
  exact mul_right_cancel₀ (inner_self_ne_zero.2 hu) h2

/-- `A - z` is onto. -/
def Onto (A : H →ₗ.[ℂ] H) (z : ℂ) : Prop := ∀ f, ∃ u : A.domain, A u - z • (u : H) = f

/-- If `A - z̄` is onto, then `z` is not an eigenvalue of the symmetric operator `A`. -/
lemma IsSymm.eq_zero_of_onto (h : IsSymm A) (h1 : Onto A (conj z)) (u : A.domain)
    (hu : A u - z • (u : H) = 0) : (u : H) = 0 := by
  obtain ⟨v, hv⟩ := h1 u
  have := h.inner_sub z u v
  rw [hu, inner_zero_left, hv] at this
  exact inner_self_eq_zero.1 this.symm

variable [CompleteSpace H]

/-- A symmetric operator for which `A - z` and `A - z̄` are onto has the resolvent at `z`. -/
theorem IsSymm.exists_resolvent (h : IsSymm A) (h1 : Onto A z) (h2 : Onto A (conj z)) :
    ∃ R, IsResolvent A z R := by
  choose u hu using h1
  choose v hv using h2
  have key : ∀ f g, inner ℂ f (v g : H) = inner ℂ (u f : H) g := fun f g => by
    have := h.inner_sub z (u f) (v g)
    rwa [hu, hv] at this
  have hinj : ∀ u₁ : A.domain, A u₁ - z • (u₁ : H) = 0 → (u₁ : H) = 0 := fun u₁ h3 =>
    h.eq_zero_of_onto (fun f => ⟨v f, hv f⟩) u₁ h3
  have huniq : ∀ (u₁ u₂ : A.domain), A u₁ - z • (u₁ : H) = A u₂ - z • (u₂ : H) →
      (u₁ : H) = u₂ := fun u₁ u₂ h3 => by
    have := hinj (u₁ - u₂) (by
      rw [LinearPMap.map_sub, AddSubgroupClass.coe_sub, smul_sub, ← sub_eq_zero.2 h3]; abel)
    rwa [AddSubgroupClass.coe_sub, sub_eq_zero] at this
  let T : H →ₗ[ℂ] H :=
    { toFun := fun f => u f
      map_add' := fun f g => huniq _ (u f + u g) (by
        rw [LinearPMap.map_add, AddMemClass.coe_add, smul_add, add_sub_add_comm, hu, hu, hu])
      map_smul' := fun c f => huniq _ (c • u f) (by
        rw [LinearPMap.map_smul, SetLike.val_smul, smul_comm z c, ← smul_sub, hu, hu]) }
  have hT : Continuous T := by
    refine T.continuous_of_seq_closed_graph fun s x y hs hy => ?_
    refine ext_inner_right ℂ fun g => ?_
    have h3 : Filter.Tendsto (fun n => inner ℂ (s n) (v g : H)) Filter.atTop
        (nhds (inner ℂ x (v g : H))) := hs.inner tendsto_const_nhds
    have h4 : Filter.Tendsto (fun n => inner ℂ (T (s n)) g) Filter.atTop (nhds (inner ℂ y g)) :=
      Filter.Tendsto.inner hy tendsto_const_nhds
    have h5 : ∀ n, inner ℂ (T (s n)) g = inner ℂ (s n) (v g : H) := fun n => (key _ _).symm
    simp only [h5] at h4
    rw [tendsto_nhds_unique h4 h3, key]; rfl
  refine ⟨⟨T, hT⟩, fun f => (u f).2, fun f => hu f, fun w => ?_⟩
  exact huniq _ _ (hu _)

/-- A symmetric operator for which `A - z` and `A - z̄` are onto is self-adjoint. -/
theorem IsSymm.isSelfAdjoint (h : IsSymm A) (h1 : Onto A z) (h2 : Onto A (conj z)) :
    IsSelfAdjoint A := by
  have h2' : Onto A (conj (conj z)) := by simpa using h1
  have hdense : Dense (A.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_orthogonal'] at hg
    obtain ⟨u, hu⟩ := h1 g
    have h3 : (u : H) = 0 := by
      obtain ⟨v, hv⟩ := h2 u
      have h4 := h.inner_sub z u v
      rw [hu, hg v v.2, hv] at h4
      exact inner_self_eq_zero.1 h4.symm
    have h4 : u = 0 := Subtype.ext h3
    rw [← hu, h4]; simp
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (h.le_adjoint hdense)
  have hdom : ∀ y : A.adjoint.domain, (y : H) ∈ A.domain := fun y => by
    obtain ⟨u, hu⟩ := h1 (A.adjoint y - z • (y : H))
    obtain ⟨v, hv⟩ := h2 ((y : H) - u)
    have h3 := LinearPMap.adjoint_isFormalAdjoint hdense y v
    have h4 := h.inner_sub z u v
    rw [hu, hv, inner_sub_left, inner_smul_left, h3] at h4
    have h5 : inner ℂ (y : H) ((y : H) - u) = inner ℂ (u : H) ((y : H) - u) := by
      rw [← h4, ← inner_smul_right, ← inner_sub_right, hv]
    rw [← sub_eq_zero, ← inner_sub_left] at h5
    rw [sub_eq_zero.1 (inner_self_eq_zero.1 h5)]
    exact u.2
  refine ⟨fun y hy => hdom ⟨y, hy⟩, fun y x hxy => ?_⟩
  refine LinearPMap.adjoint_apply_eq hdense _ fun v => ?_
  rw [hxy]; exact h x v

end RecencyTransport
