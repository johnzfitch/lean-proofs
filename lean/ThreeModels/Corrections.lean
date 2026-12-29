/-
"Three Models, One Forcing", Section 8: the twisted radial operator in the variable `y ∂_y`,
"Triangular coherence versus group 2-cocycle" and "Precise flattening obstruction".

The second part has the associativity identity for the multiplier of a projective representation,
the change of the multiplier with the choice of the lift, and Schur's lemma for a closed triangle of
intertwining operators between unitary representations. The third part has the two questions for an
extension `0 → C → E → Q → 0` of modules of a group. They are read from the long exact sequence in
group cohomology, which Mathlib has.

Schur's lemma is proved with the continuous functional calculus. If the spectrum of a self-adjoint
operator `A` had two points, two continuous functions `f`, `g` with `fg = 0` would give two non-zero
operators with product zero that commute with the representation. The kernel of `f(A)` would be a
closed invariant subspace that is neither `0` nor the whole space.
-/
import ThreeModels.Recency
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

namespace ThreeModels

/-! ### The twisted radial operator -/

/-- `D = y ∂_y`. -/
noncomputable def eulerD (f : ℝ → ℂ) (y : ℝ) : ℂ := y * deriv f y

/-- **Section 8, the twisted radial operator**: `C^{tw} = L_k + V_0(k)`, which is
`-y²∂_y² - ky∂_y + k(2-k)/4`, is `-D² + (1-k)D + k(2-k)/4` with `D = y ∂_y`. -/
theorem casimir_euler (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    recL k f y + V0 k * f y =
      -eulerD (eulerD f) y + (1 - k) * eulerD f y + k * (2 - k) / 4 * f y := by
  have h1 : HasDerivAt (eulerD f) (1 * deriv f y + y * deriv (deriv f) y) y := by
    have h2 := (hasDerivAt_id' y).ofReal_comp.fun_mul (hf.2 y hy).hasDerivAt
    rw [Complex.ofReal_one] at h2
    exact h2
  rw [eulerD, h1.deriv, eulerD, recL, V0]
  push_cast; ring

/-! ### The multiplier of a projective representation -/

section Multiplier

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- **Section 8, associativity forces the cocycle identity**: if `ρ(g)ρ(h) = ω(g,h)ρ(gh)` for
invertible operators `ρ(g)` on a space `V ≠ 0`, then `ω(g,h) ω(gh,l) = ω(h,l) ω(g,hl)`. -/
theorem multiplier_cocycle [Nontrivial V] {ρ : G → V ≃ₗ[ℂ] V} {ω : G → G → ℂ}
    (h : ∀ g h v, ρ g (ρ h v) = ω g h • ρ (g * h) v) (g k l : G) :
    ω g k * ω (g * k) l = ω k l * ω g (k * l) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 : ρ g (ρ k (ρ l v)) = (ω g k * ω (g * k) l) • ρ (g * k * l) v := by
    rw [h, h, smul_smul]
  have h2 : ρ g (ρ k (ρ l v)) = (ω k l * ω g (k * l)) • ρ (g * k * l) v := by
    rw [h k l, map_smul, h, smul_smul, mul_assoc]
  have h3 : ρ (g * k * l) v ≠ 0 := fun h0 => hv ((ρ (g * k * l)).map_eq_zero_iff.1 h0)
  exact smul_left_injective ℂ h3 (h1.symm.trans h2)

/-- **Section 8, the change of the lift**: the operators `b(g)ρ(g)` have the multiplier
`b(g) b(h) b(gh)^{-1} ω(g,h)`, which differs from `ω` by a coboundary. -/
theorem multiplier_change {ρ : G → V ≃ₗ[ℂ] V} {ω : G → G → ℂ}
    (h : ∀ g h v, ρ g (ρ h v) = ω g h • ρ (g * h) v) {b : G → ℂ} (hb : ∀ g, b g ≠ 0) (g k : G)
    (v : V) : b g • ρ g (b k • ρ k v) =
      (b g * b k * (b (g * k))⁻¹ * ω g k) • (b (g * k) • ρ (g * k) v) := by
  rw [map_smul, h, smul_smul, smul_smul, smul_smul]
  congr 1
  have := hb (g * k)
  field_simp

end Multiplier

/-! ### The scalar of a closed triangle -/

section Schur

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unitary representation of `G` on `H` is irreducible: the only closed invariant subspaces are
`0` and `H`. -/
def Irr (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ x ∈ S, ρ g x ∈ S) → S = ⊥ ∨ S = ⊤

omit [CompleteSpace H] in
lemma ker_eq_zero_or {ρ : G →* (H ≃ₗᵢ[ℂ] H)} (hρ : Irr ρ) {B C : H →L[ℂ] H}
    (hB : ∀ g x, B (ρ g x) = ρ g (B x)) (h : B * C = 0) : B = 0 ∨ C = 0 := by
  rcases hρ (LinearMap.ker (B : H →ₗ[ℂ] H)) B.isClosed_ker (fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    change B (ρ g x) = 0
    change B x = 0 at hx
    rw [hB, hx, map_zero]) with h1 | h1
  · refine Or.inr (ContinuousLinearMap.ext fun x => ?_)
    have h2 : C x ∈ LinearMap.ker (B : H →ₗ[ℂ] H) := LinearMap.mem_ker.2 (DFunLike.congr_fun h x)
    rw [h1] at h2
    exact (Submodule.mem_bot ℂ).1 h2
  · refine Or.inl (ContinuousLinearMap.ext fun x => ?_)
    have h2 : x ∈ LinearMap.ker (B : H →ₗ[ℂ] H) := by rw [h1]; trivial
    exact LinearMap.mem_ker.1 h2

/-- Schur's lemma for a self-adjoint operator. -/
lemma schur_selfAdjoint {ρ : G →* (H ≃ₗᵢ[ℂ] H)} (hρ : Irr ρ) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (h : ∀ g x, A (ρ g x) = ρ g (A x)) : ∃ c : ℝ, A = (c : ℂ) • 1 := by
  have hf : ∀ (f : ℝ → ℝ) (g : G) (x : H), cfc f A (ρ g x) = ρ g (cfc f A x) := by
    intro f g x
    set R : H →L[ℂ] H := ((ρ g).toContinuousLinearEquiv : H →L[ℂ] H)
    have h1 : Commute A R := ContinuousLinearMap.ext fun x => h g x
    exact DFunLike.congr_fun (hA.commute_cfc h1 f).eq x
  by_cases hH : ∃ a ∈ spectrum ℝ A, ∃ b ∈ spectrum ℝ A, a < b
  · obtain ⟨a, ha, b, hb, hab⟩ := hH
    set f : ℝ → ℝ := fun x => max ((a + b) / 2 - x) 0 with hfd
    set g : ℝ → ℝ := fun x => max (x - (a + b) / 2) 0 with hgd
    have cf : Continuous f := by fun_prop
    have cg : Continuous g := by fun_prop
    have h0 : cfc f A * cfc g A = 0 := by
      rw [← cfc_mul f g A cf.continuousOn cg.continuousOn, ← cfc_zero ℝ A]
      congr 1
      funext x
      simp only [hfd, hgd, Pi.zero_apply]
      rcases le_total x ((a + b) / 2) with h1 | h1
      · rw [max_eq_right (by linarith : x - (a + b) / 2 ≤ 0), mul_zero]
      · rw [max_eq_right (by linarith : (a + b) / 2 - x ≤ 0), zero_mul]
    have key : ∀ (q : ℝ → ℝ), Continuous q → cfc q A = 0 → ∀ x ∈ spectrum ℝ A, q x = 0 := by
      intro q hq h1 x hx
      have h2 := cfc_map_spectrum (R := ℝ) q A hA hq.continuousOn
      rw [h1] at h2
      have h3 : q x ∈ spectrum ℝ (0 : H →L[ℂ] H) := by rw [h2]; exact ⟨x, hx, rfl⟩
      by_contra h4
      refine h3 (spectrum.mem_resolventSet_iff.2 ?_)
      rw [sub_zero]
      exact (IsUnit.mk0 _ h4).map (algebraMap ℝ (H →L[ℂ] H))
    rcases ker_eq_zero_or hρ (hf f) h0 with h1 | h1
    · have := key f cf h1 a ha
      simp only [hfd] at this
      have h2 := le_max_left ((a + b) / 2 - a) 0
      linarith
    · have := key g cg h1 b hb
      simp only [hgd] at this
      have h2 := le_max_left (b - (a + b) / 2) 0
      linarith
  · push Not at hH
    rcases (spectrum ℝ A).eq_empty_or_nonempty with he | ⟨a, ha⟩
    · refine ⟨0, ?_⟩
      have h1 : cfc (id : ℝ → ℝ) A = cfc (0 : ℝ → ℝ) A :=
        cfc_congr (by rw [he]; exact Set.eqOn_empty _ _)
      rw [cfc_id ℝ A, cfc_zero] at h1
      rw [h1]; simp
    · refine ⟨a, ?_⟩
      have h1 : cfc (id : ℝ → ℝ) A = cfc (fun _ => a) A :=
        cfc_congr fun x hx => le_antisymm (hH a ha x hx) (hH x hx a ha)
      rw [cfc_id ℝ A, cfc_const a A, Algebra.algebraMap_eq_smul_one] at h1
      rw [h1]
      ext x; simp

/-- **Schur's lemma** for an irreducible unitary representation on a Hilbert space: a bounded
operator that commutes with the representation is a scalar. -/
theorem schur {ρ : G →* (H ≃ₗᵢ[ℂ] H)} (hρ : Irr ρ) {T : H →L[ℂ] H}
    (h : ∀ g x, T (ρ g x) = ρ g (T x)) : ∃ c : ℂ, T = c • 1 := by
  have h' : ∀ g x, (star T) (ρ g x) = ρ g ((star T) x) := by
    intro g x
    refine ext_inner_right ℂ fun y => ?_
    have h1 : ∀ z, ρ g (ρ g⁻¹ z) = z := fun z => by
      change (ρ g * ρ g⁻¹) z = z
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    calc inner ℂ (ρ g x) (T y) = inner ℂ (ρ g x) (ρ g (T (ρ g⁻¹ y))) := by rw [← h, h1]
      _ = inner ℂ (ρ g (ContinuousLinearMap.adjoint T x)) (ρ g (ρ g⁻¹ y)) := by
        rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
          ContinuousLinearMap.adjoint_inner_left]
      _ = _ := by rw [h1]
  have hs : ∀ (c : ℝ) (g : G) (x : H), ρ g (c • x) = c • ρ g x := fun c g x => by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  obtain ⟨a, ha⟩ := schur_selfAdjoint hρ (realPart T).2 (fun g x => by
    rw [realPart_apply_coe]
    change (2⁻¹ : ℝ) • (T (ρ g x) + (star T) (ρ g x)) = ρ g ((2⁻¹ : ℝ) • (T x + (star T) x))
    rw [h, h', hs, map_add])
  obtain ⟨b, hb⟩ := schur_selfAdjoint hρ (imaginaryPart T).2 (fun g x => by
    rw [imaginaryPart_apply_coe]
    change -Complex.I • ((2⁻¹ : ℝ) • (T (ρ g x) - (star T) (ρ g x))) =
      ρ g (-Complex.I • ((2⁻¹ : ℝ) • (T x - (star T) x)))
    rw [h, h', map_smul, hs, map_sub])
  refine ⟨a + Complex.I * b, ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart T, ha, hb]
  module

variable {H₂ H₃ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- **Section 8, the scalar of a closed triangle**: let `ρ_K`, `ρ_A`, `ρ_N` be unitary
representations on three Hilbert spaces, `ρ_K` irreducible, and let `T_{AK}`, `T_{NA}`, `T_{KN}` be
bounded intertwining operators between them. Then `T_{KN} T_{NA} T_{AK} = Ω · Id`. -/
theorem triangle_scalar {ρK : G →* (H ≃ₗᵢ[ℂ] H)} (hρ : Irr ρK) {ρA : G →* (H₂ ≃ₗᵢ[ℂ] H₂)}
    {ρN : G →* (H₃ ≃ₗᵢ[ℂ] H₃)} {TAK : H →L[ℂ] H₂} {TNA : H₂ →L[ℂ] H₃} {TKN : H₃ →L[ℂ] H}
    (h1 : ∀ g x, TAK (ρK g x) = ρA g (TAK x)) (h2 : ∀ g x, TNA (ρA g x) = ρN g (TNA x))
    (h3 : ∀ g x, TKN (ρN g x) = ρK g (TKN x)) :
    ∃ Ω : ℂ, ∀ x, TKN (TNA (TAK x)) = Ω • x := by
  obtain ⟨c, hc⟩ := schur hρ (T := TKN ∘L TNA ∘L TAK) (fun g x => by
    simp only [ContinuousLinearMap.comp_apply, h1, h2, h3])
  exact ⟨c, fun x => by simpa using DFunLike.congr_fun hc x⟩

omit [CompleteSpace H] in
/-- **Section 8, the scalar carries no information**: if `Ω ≠ 0`, the intertwining operator `T_{KN}`
multiplied by `Ω^{-1}` gives a triangle with the scalar `1`. -/
theorem triangle_normalize {TAK : H →L[ℂ] H₂} {TNA : H₂ →L[ℂ] H₃} {TKN : H₃ →L[ℂ] H} {Ω : ℂ}
    (hΩ : Ω ≠ 0) (h : ∀ x, TKN (TNA (TAK x)) = Ω • x) (x : H) :
    (Ω⁻¹ • TKN) (TNA (TAK x)) = x := by
  change Ω⁻¹ • TKN (TNA (TAK x)) = x
  rw [h, smul_smul, inv_mul_cancel₀ hΩ, one_smul]

end Schur

/-! ### The flattening obstruction -/

section Flattening

open CategoryTheory groupCohomology

universe u

variable {R Γ : Type u} [CommRing R] [Group Γ] {X : ShortComplex (Rep R Γ)}

/-- **Section 8, the first question**: for a short exact sequence `0 → C → E → Q → 0` of modules of
a group `Γ`, a class `β ∈ H¹(Γ,Q)` lifts to `H¹(Γ,E)` exactly when `∂β = 0` in `H²(Γ,C)`. -/
theorem lifts_iff (hX : X.ShortExact) (β : groupCohomology X.X₃ 1) :
    (∃ α : groupCohomology X.X₂ 1, map (MonoidHom.id Γ) X.g 1 α = β) ↔
      δ hX 1 2 rfl β = 0 := by
  constructor
  · rintro ⟨α, rfl⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (mapShortComplex₃ hX rfl).zero) α
  · exact fun h => (ShortComplex.moduleCat_exact_iff _).1 (mapShortComplex₃_exact hX rfl) β h

/-- **Section 8, the second question**: a class `α ∈ H¹(Γ,E)` comes from `H¹(Γ,C)` exactly when its
image in `H¹(Γ,Q)` is zero. -/
theorem flattens_iff (hX : X.ShortExact) (α : groupCohomology X.X₂ 1) :
    (∃ γ : groupCohomology X.X₁ 1, map (MonoidHom.id Γ) X.f 1 γ = α) ↔
      map (MonoidHom.id Γ) X.g 1 α = 0 := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (mapShortComplex₂ X 1).zero) γ
  · exact fun h => (ShortComplex.moduleCat_exact_iff _).1 (mapShortComplex₂_exact hX 1) α h

/-- **Section 8, the `H²`-class does not detect flattening**: `∂` is zero on the image in `H¹(Γ,Q)`
of every class of `H¹(Γ,E)`, whether or not that image is zero. -/
theorem boundary_of_image (hX : X.ShortExact) (α : groupCohomology X.X₂ 1) :
    δ hX 1 2 rfl (map (MonoidHom.id Γ) X.g 1 α) = 0 :=
  (lifts_iff hX _).1 ⟨α, rfl⟩

end Flattening

end ThreeModels
