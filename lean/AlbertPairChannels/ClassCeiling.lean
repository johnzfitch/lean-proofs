/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: Proposition 6.28 and Corollary 6.32: the polar family has exactly two independent class
coordinates.

The minor of the Jacobian of `(tr 𝒰, tr 𝒰²)` that belongs to the two directions of `exists_minor`
is real analytic on `Ω × Ω` and not identically zero. So it is different from zero on an open dense
set of full measure. For the proposition three independent differentials of class functions would
contradict the bound two of Corollary 6.20.
-/
import AlbertPairChannels.ClassWitness
import AlbertPairChannels.Triples

namespace AlbertPairChannels

open Finset J Filter Topology
open scoped RealInnerProductSpace

/-- **Corollary 6.32**: in every open subset `V` of `Ω × Ω`, for example in every connected
component of the set of the generic pairs, the class features `tr 𝒰` and `tr 𝒰²` have linearly
independent differentials on an open dense subset of full measure. -/
theorem ceiling_attained {V : Set (J × J)} (hV : IsOpen V) (hVO : V ⊆ Om ×ˢ Om) :
    IsOpen {p ∈ V | LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]} ∧
    V ⊆ closure {p ∈ V | LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]} ∧
    ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
      [μ.IsAddHaarMeasure],
      μ {p ∈ V | ¬ LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]} = 0 := by
  obtain ⟨v₁, v₂, h0⟩ := exists_minor
  have hA : ∀ (m : ℕ) (v : J × J), AnalyticOnNhd ℝ (fun p => fderiv ℝ (trU m) p v) (Om ×ˢ Om) :=
    fun m v p hp => ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp
      (trU_analytic m p hp).fderiv
  have hF : AnalyticOnNhd ℝ (fun p => fderiv ℝ (trU 1) p v₁ * fderiv ℝ (trU 2) p v₂ -
      fderiv ℝ (trU 1) p v₂ * fderiv ℝ (trU 2) p v₁) (Om ×ˢ Om) := fun p hp =>
    ((hA 1 v₁ p hp).mul (hA 2 v₂ p hp)).sub ((hA 1 v₂ p hp).mul (hA 2 v₁ p hp))
  have hi : ∀ p, fderiv ℝ (trU 1) p v₁ * fderiv ℝ (trU 2) p v₂ -
      fderiv ℝ (trU 1) p v₂ * fderiv ℝ (trU 2) p v₁ ≠ 0 →
      LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p] := fun p hp => by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : a * fderiv ℝ (trU 1) p v₁ + b * fderiv ℝ (trU 2) p v₁ = 0 :=
      congrArg (fun T : (J × J) →L[ℝ] ℝ => T v₁) hab
    have h2 : a * fderiv ℝ (trU 1) p v₂ + b * fderiv ℝ (trU 2) p v₂ = 0 :=
      congrArg (fun T : (J × J) →L[ℝ] ℝ => T v₂) hab
    refine ⟨mul_right_cancel₀ hp ?_, mul_right_cancel₀ hp ?_⟩
    · linear_combination fderiv ℝ (trU 2) p v₂ * h1 - fderiv ℝ (trU 2) p v₁ * h2
    · linear_combination fderiv ℝ (trU 1) p v₁ * h2 - fderiv ℝ (trU 1) p v₂ * h1
  obtain ⟨-, h2, h3⟩ := generic_ne_zero hF
    (show witP ∈ Om ×ˢ Om from ⟨wit_polarEig.1, wit_polarEig.2.1⟩) h0 hV hVO
  refine ⟨?_, fun p hp => closure_mono (fun p hp => ?_) (h2 hp), fun {_} {_} μ _ => ?_⟩
  · have hc : ContinuousOn (fun p => ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]) V := by
      refine continuousOn_pi.2 fun i p hp => ?_
      fin_cases i
      · exact (trU_analytic 1 p (hVO hp)).fderiv.continuousAt.continuousWithinAt
      · exact (trU_analytic 2 p (hVO hp)).fderiv.continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hV isOpen_setOfPred_linearIndependent
  · exact ⟨hp.1, hi p hp.2⟩
  · refine MeasureTheory.measure_mono_null ?_ (h3 μ)
    rintro p ⟨hp, h4⟩
    exact ⟨hp, by_contra fun h5 => h4 (hi p h5)⟩

/-! ### Exactly two local class coordinates -/

/-- **Proposition 6.28**: let `V` be an open subset of `Ω × Ω` and let `f₁, f₂` be continuously
differentiable class functions on `F₄` such that the differentials of `f₁(𝒰)` and `f₂(𝒰)` are
linearly independent at a pair `p₀` of `V`. Then

* near `p₀` the two differentials are independent, and the differential of `g(𝒰)` is a combination
  of them for every continuously differentiable class function `g`: there are exactly two
  independent local class coordinates;
* the strongly regular pairs of `V` form an open dense subset of full measure. (This part is Theorem
  6.30 and holds without the assumption on `f₁, f₂`.) -/
theorem class_map_rank {V : Set (J × J)} (hV : IsOpen V) (hVO : V ⊆ Om ×ˢ Om) {f : Fin 2 → F4 → ℝ}
    (hf : ∀ i, IsC1Class (f i)) {p₀ : J × J} (hp₀ : p₀ ∈ V)
    (h : LinearIndependent ℝ fun i => fderiv ℝ (fun p : J × J => f i (Uc p.1 p.2)) p₀) :
    (∀ᶠ p in 𝓝 p₀, LinearIndependent ℝ (fun i => fderiv ℝ (fun p : J × J => f i (Uc p.1 p.2)) p) ∧
      ∀ g, IsC1Class g → fderiv ℝ (fun p : J × J => g (Uc p.1 p.2)) p ∈
        Submodule.span ℝ (Set.range fun i => fderiv ℝ (fun p : J × J => f i (Uc p.1 p.2)) p)) ∧
    IsOpen {p ∈ V | StronglyRegular p.1 p.2} ∧ V ⊆ closure {p ∈ V | StronglyRegular p.1 p.2} ∧
      ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
        [μ.IsAddHaarMeasure], μ {p ∈ V | ¬ StronglyRegular p.1 p.2} = 0 := by
  refine ⟨?_, stronglyRegular_open_dense hV hVO⟩
  have hd : ∀ {g : F4 → ℝ}, IsC1Class g → ∀ p ∈ Om ×ˢ Om,
      ContDiffAt ℝ 1 (fun p : J × J => g (Uc p.1 p.2)) p := fun {g} hg p hp =>
    contDiffAt_pi.1 (class_contDiffAt (f := fun _ : Fin 1 => g) (fun _ => hg) hp) 0
  have hc : ContinuousAt (fun p => fun i => fderiv ℝ (fun p : J × J => f i (Uc p.1 p.2)) p) p₀ :=
    continuousAt_pi.2 fun i =>
      ((hd (hf i) p₀ (hVO hp₀)).fderiv_right (m := 0) (by norm_num)).continuousAt
  filter_upwards [hc.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds h),
    hV.mem_nhds hp₀] with p hp hpV
  refine ⟨hp, fun g hg => ?_⟩
  by_contra hn
  -- three independent differentials contradict the bound two
  have hO := hVO hpV
  obtain ⟨F, hF⟩ : ∃ F : Fin 3 → F4 → ℝ, F = Fin.cons g f := ⟨_, rfl⟩
  have hFC : ∀ i, IsC1Class (F i) := by
    rw [hF]; intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]; exact hg
    · rw [Fin.cons_succ]; exact hf j
  have hFi : LinearIndependent ℝ fun i => fderiv ℝ (fun p : J × J => F i (Uc p.1 p.2)) p := by
    have h1 := LinearIndependent.finCons hp hn
    convert h1 using 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, hF]; rfl
    · rw [Fin.cons_succ, hF]; rfl
  have h1 := class_rank_le_two hFC hO
  have h2 := finrank_common_ker hFi
  have h3 : LinearMap.ker (fderiv ℝ (fun p : J × J => fun i => F i (Uc p.1 p.2)) p).toLinearMap =
      ⨅ i, LinearMap.ker (fderiv ℝ (fun p : J × J => F i (Uc p.1 p.2)) p).toLinearMap := by
    rw [fderiv_pi fun i => (hd (hFC i) p hO).differentiableAt one_ne_zero]
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_iInf]
    exact ⟨fun h i => congrFun h i, fun h => funext fun i => h i⟩
  have h4 := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (fun p : J × J => fun i => F i (Uc p.1 p.2)) p).toLinearMap
  rw [h3] at h4
  rw [Fintype.card_fin] at h2
  omega

/-- **Corollary 6.32**, the consequence: where the differentials of `tr 𝒰` and `tr 𝒰²` are
independent, thus on an open dense subset of full measure, the differential of `g(𝒰)` is a
combination of them for every continuously differentiable class function `g`. So the ceiling two of
Corollary 6.20 is attained. -/
theorem traces_are_coordinates {p : J × J} (hp : p ∈ Om ×ˢ Om)
    (h : LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]) {g : F4 → ℝ}
    (hg : IsC1Class g) : fderiv ℝ (fun p : J × J => g (Uc p.1 p.2)) p ∈
      Submodule.span ℝ {fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p} := by
  have e : (fun i : Fin 2 => fderiv ℝ (fun p : J × J =>
      LinearMap.trace ℝ J (F4.toEnd (Uc p.1 p.2) ^ (![1, 2] i))) p) =
      ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p] := by
    funext i; fin_cases i <;> rfl
  have h1 := class_map_rank (isOpen_Om.prod isOpen_Om) le_rfl
    (f := fun (i : Fin 2) u => LinearMap.trace ℝ J (F4.toEnd u ^ (![1, 2] i)))
    (fun i => isC1Class_trace _) hp (by rw [e]; exact h)
  have h2 := h1.1.self_of_nhds.2 g hg
  rwa [e, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h2

end AlbertPairChannels
