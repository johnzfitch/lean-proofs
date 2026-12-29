/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 7.6, what the rank says about the word map near a point.

* If a family of linear maps `A x` depends analytically on `x` and `A x₀` has rank at least `r`,
  then there is an analytic function that is not zero at `x₀` and is zero wherever the rank is less
  than `r`.
* If the differentials of the words are independent at one point, the words are algebraically
  independent.
* Let `n ≥ 11`. Near a point where the rank is `27 n - 52` two points with the same words are in one
  orbit of `F₄`. Every point near `x` is `exp(D)(x + s)` with a derivation `D` and with `s` in a
  complement of the tangent space of the orbit, and the words restricted to this complement are
  injective near `x`.
-/
import AlbertPairChannels.ArityStabilizer
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Topology
open scoped RealInnerProductSpace

/-! ### Points of large rank -/

/-- An analytic family of linear maps that has rank at least `r` at one point has rank at least `r`
wherever a suitable analytic function, a minor, is not zero. -/
lemma exists_rank_minor {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {A : X → E →L[ℝ] F} (hA : AnalyticOnNhd ℝ A Set.univ) {x₀ : X} {r : ℕ}
    (hr : r ≤ Module.finrank ℝ (LinearMap.range (A x₀).toLinearMap)) :
    ∃ G : X → ℝ, AnalyticOnNhd ℝ G Set.univ ∧ G x₀ ≠ 0 ∧
      ∀ x, G x ≠ 0 → r ≤ Module.finrank ℝ (LinearMap.range (A x).toLinearMap) := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hr
  choose v hv using fun j => (f j).2
  have h1 : LinearIndependent ℝ fun j => A x₀ (v j) := by
    have h := hf.map' (LinearMap.range (A x₀).toLinearMap).subtype (Submodule.ker_subtype _)
    convert h using 1
    funext j; exact hv j
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℝ fun j => A x₀ (v j)) (LinearMap.ker_eq_bot.2
      (linearIndependent_iff_injective_fintypeLinearCombination.1 h1))
  have hP' : ∀ j, P (A x₀ (v j)) = Pi.single j 1 := fun j => by
    have h := congrArg (fun T : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) => T (Pi.single j 1)) hP
    simpa [Fintype.linearCombination_apply_single] using h
  refine ⟨fun x => (Matrix.of fun i j => P (A x (v j)) i).det, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · refine det_analytic fun i j => ?_
    have h2 : AnalyticAt ℝ (fun x => A x (v j)) x :=
      ((ContinuousLinearMap.apply ℝ F (v j)).analyticAt _).comp (hA x hx)
    exact ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i ∘ₗ
      P).toContinuousLinearMap.analyticAt _).comp h2
  · have e : (Matrix.of fun i j => P (A x₀ (v j)) i) = 1 := by
      ext i j
      rw [Matrix.of_apply, hP', Matrix.one_apply, Pi.single_apply]
    change (Matrix.of fun i j => P (A x₀ (v j)) i).det ≠ 0
    rw [e, Matrix.det_one]; exact one_ne_zero
  · have h2 : LinearIndependent ℝ fun j => P (A x (v j)) :=
      Matrix.linearIndependent_cols_of_det_ne_zero hx
    have h3 : LinearIndependent ℝ fun j => A x (v j) := LinearIndependent.of_comp P h2
    have h4 := finrank_span_eq_card h3
    rw [Fintype.card_fin] at h4
    rw [← h4]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    exact ⟨v j, rfl⟩

/-- If a point of rank at least `r` exists, the points of rank at least `r` form an open dense set
of full measure. -/
theorem generic_wordRank {n : ℕ} {x₀ : Fin n → J} {r : ℕ} (h : r ≤ wordRank x₀) :
    IsOpen {x : Fin n → J | r ≤ wordRank x} ∧ Dense {x : Fin n → J | r ≤ wordRank x} ∧
    ∀ [MeasurableSpace (Fin n → J)] [BorelSpace (Fin n → J)]
      (μ : MeasureTheory.Measure (Fin n → J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ r ≤ wordRank x} = 0 := by
  obtain ⟨G, h1, h2, h3⟩ := exists_rank_minor (A := fun x : Fin n → J => fderiv ℝ wordsN x)
    wordsN_analytic.fderiv h
  exact ⟨isOpen_wordRank r, (dense_ne_zero h1 h2).mono h3, fun μ _ =>
    MeasureTheory.measure_mono_null (fun x hx => by_contra fun h' => hx (h3 x h'))
      (measure_zeros h1 h2 μ)⟩

/-! ### Independent words -/

variable {n : ℕ}

lemma wordsN_strict (x : Fin n → J) : HasStrictFDerivAt wordsN (fderiv ℝ wordsN x) x :=
  (wordsN_analytic x (Set.mem_univ x)).hasStrictFDerivAt

/-- If the differentials of the words are independent at one point, no polynomial relation holds
between the words, as functions on `J^n`. -/
theorem wordsN_algebraicIndependent {x : Fin n → J} (h : LinearIndependent ℝ (dWords x)) :
    AlgebraicIndependent ℝ fun (k : WordIdx n) (y : Fin n → J) => wordsN y k := by
  have h1 : LinearMap.range (fderiv ℝ (wordsN (n := n)) x).toLinearMap = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fintype_fun_eq_card, card_wordIdx]
    exact (dWords_independent_iff x).1 h
  have h2 := (wordsN_strict x).map_nhds_eq_of_surj h1
  rw [algebraicIndependent_iff]
  intro p hp
  have h3 : Set.range (wordsN (n := n)) ∈ 𝓝 (wordsN x) := by
    rw [← h2]; exact Filter.mem_map.2 (Filter.univ_mem' fun y => ⟨y, rfl⟩)
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhds_iff.1 h3
  refine MvPolynomial.funext_set (fun k => Metric.ball (wordsN x k) ε)
    (fun k => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hε)) fun z hz => ?_
  obtain ⟨y, rfl⟩ := h4 (by rw [ball_pi _ hε]; exact hz)
  have h5 := congrFun hp y
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h5
  rw [map_zero, MvPolynomial.eval_eq']
  simpa [Finset.sum_apply, Finset.prod_apply] using h5

/-! ### Separation of the orbits -/

/-- A map with an injective derivative at a point is injective near the point. -/
lemma injOn_of_strict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {a : E} (hf : HasStrictFDerivAt f f' a)
    (h : Function.Injective f') : ∃ N ∈ 𝓝 a, Set.InjOn f N := by
  obtain ⟨P, hP⟩ := f'.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  have h1 : HasStrictFDerivAt (fun y => P.toContinuousLinearMap (f y))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) a := by
    refine (P.toContinuousLinearMap.hasStrictFDerivAt.comp a hf).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => congrArg (fun T : E →ₗ[ℝ] E => T v) hP
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨_, (h1.toOpenPartialHomeomorph _).open_source.mem_nhds
    h1.mem_toOpenPartialHomeomorph_source, fun y hy z hz hyz => ?_⟩
  exact (h1.toOpenPartialHomeomorph _).injOn hy hz (congrArg P hyz)

/-- **Proposition 7.6**, the separation of the orbits for `n ≥ 11`: a point where the rank is
`27 n - 52` has a neighbourhood in which two points have the same words if and only if they are in
one orbit of `F₄`. -/
theorem separation_of_rank (hn : 11 ≤ n) {x : Fin n → J} (hx : wordRank x = 27 * n - 52) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      (wordsN y = wordsN z ↔ ∃ g : F4, ∀ i, g (y i) = z i) := by
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (wordKer x)
  -- the words on the slice
  have h1 : HasStrictFDerivAt (fun s : S => wordsN (x + (s : Fin n → J)))
      ((fderiv ℝ wordsN x).comp S.subtypeL) 0 := by
    have h2 : HasStrictFDerivAt (fun s : S => x + (s : Fin n → J)) S.subtypeL 0 :=
      S.subtypeL.hasStrictFDerivAt.const_add x
    refine HasStrictFDerivAt.comp (0 : S) (f := fun s : S => x + (s : Fin n → J)) ?_ h2
    rw [ZeroMemClass.coe_zero, add_zero]
    exact wordsN_strict x
  obtain ⟨N, hN, hinj⟩ := injOn_of_strict h1 (by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro s hs
    have h3 : (s : Fin n → J) ∈ wordKer x := hs
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 (hS.disjoint.le_bot ⟨h3, s.2⟩)))
  -- the action on the slice
  let f : derC × S → Fin n → J := fun p i => NormedSpace.exp (p.1 : J →L[ℝ] J) (x i + p.2.1 i)
  let f' : derC × S →L[ℝ] Fin n → J := ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.apply ℝ J (x i)).comp derC.subtypeL).comp
        (ContinuousLinearMap.fst ℝ derC S) +
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => J) i).comp S.subtypeL).comp
        (ContinuousLinearMap.snd ℝ derC S)
  have h2 : HasStrictFDerivAt f f' 0 := by
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    have a1 : HasStrictFDerivAt (fun p : derC × S => NormedSpace.exp (p.1 : J →L[ℝ] J))
        (derC.subtypeL.comp (ContinuousLinearMap.fst ℝ derC S)) 0 := by
      have b1 : HasStrictFDerivAt (NormedSpace.exp : (J →L[ℝ] J) → _)
          (1 : (J →L[ℝ] J) →L[ℝ] J →L[ℝ] J) ((0 : derC × S).1 : J →L[ℝ] J) :=
        hasStrictFDerivAt_exp_zero
      exact b1.comp (0 : derC × S)
        (derC.subtypeL.comp (ContinuousLinearMap.fst ℝ derC S)).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt (fun p : derC × S => x i + p.2.1 i)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => J) i).comp S.subtypeL).comp
          (ContinuousLinearMap.snd ℝ derC S)) 0 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => J) i).comp S.subtypeL).comp
        (ContinuousLinearMap.snd ℝ derC S)).hasStrictFDerivAt.const_add (x i)
    refine (a1.clm_apply a2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change NormedSpace.exp (0 : J →L[ℝ] J) (p.2.1 i) + (p.1 : J →L[ℝ] J) (x i + (0 : J)) =
      (p.1 : J →L[ℝ] J) (x i) + p.2.1 i
    rw [NormedSpace.exp_zero, add_zero, add_comm]; rfl
  have h3 : LinearMap.range f'.toLinearMap = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    have h4 : v ∈ wordKer x ⊔ S := hS.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.1 h4
    rw [← (range_orbN_eq hn hx).1] at ht
    obtain ⟨D, rfl⟩ := ht
    exact ⟨(⟨toC D.1, toC_mem_derC.2 D.2⟩, ⟨s, hs⟩), rfl⟩
  have h4 := h2.map_nhds_eq_of_surj h3
  have h5 : f 0 = x := funext fun i => by
    change NormedSpace.exp (0 : J →L[ℝ] J) (x i + (0 : J)) = x i
    rw [NormedSpace.exp_zero, add_zero]; rfl
  rw [h5] at h4
  have hf : ∀ p : derC × S, ∃ g : F4, ∀ i, f p i = g (x i + p.2.1 i) := fun p => by
    obtain ⟨g, hg⟩ := exp_mem_F4 p.1.2
    exact ⟨g, fun i => (congrArg (fun T : J →L[ℝ] J => T (x i + p.2.1 i)) hg).symm⟩
  refine ⟨f '' (Set.univ ×ˢ N), h4 ▸ Filter.image_mem_map (prod_mem_nhds Filter.univ_mem hN), ?_⟩
  rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ _ ⟨q, ⟨-, hq⟩, rfl⟩
  obtain ⟨g, hg⟩ := hf p
  obtain ⟨k, hk⟩ := hf q
  constructor
  · intro h
    rw [funext hg, funext hk] at h
    have h6 := hinj hp hq ((wordsN_map g fun i => x i + p.2.1 i).symm.trans
      (h.trans (wordsN_map k fun i => x i + q.2.1 i)))
    refine ⟨k * g⁻¹, fun i => ?_⟩
    rw [hg, hk, F4.mul_apply, F4.inv_apply, h6]
  · rintro ⟨u, hu⟩
    rw [← funext hu]
    exact (wordsN_map u _).symm

end AlbertPairChannels
