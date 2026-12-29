/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.9 (exact probe counts) and Proposition 7.4 (arity counts).

The general position of a tuple `(x₁, …, x_m)` is defined for `m = 1` by the independence of
`e, x₁, x₁²` (three different eigenvalues), for `m = 2` by the independence of the nine words of a
generic pair, and for `m ≥ 3` by the condition that the first three elements form a generic triple.
In each case it is the condition that one analytic function is not zero, so the tuples in general
position form an open dense set of full measure. For `str(J)` the tuples `(p, x₁, …, x_m)` with `p`
in `Ω` are moved to `(e, 𝔰(p)⁻¹x₁, …)` by the transport `𝔰(p)⁻¹`.
-/
import AlbertPairChannels.Triples
import AlbertPairChannels.StructureStab
import AlbertPairChannels.FrameLadder
import AlbertPairChannels.Stratum

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### One element -/

/-- An element is regular if `e`, `p`, `p²` are independent. -/
def IsRegular (p : J) : Prop := LinearIndependent ℝ ![1, p, p * p]

/-- The annihilator of an element contains the annihilator of a frame, and it is equal to it if the
element is regular. -/
theorem regular_annihilator (p : J) : ∃ e : Fin 3 → J, IsFrame e ∧
    (∀ D ∈ derFr e, D.1 p = 0) ∧ (IsRegular p → ∀ D : DerJ, D.1 p = 0 → D ∈ derFr e) := by
  obtain ⟨g, d, hd⟩ := exists_diag p
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → J, e = fun i => g⁻¹ (E i) := ⟨_, rfl⟩
  have hf : IsFrame e := he ▸ isFrame_E.map g⁻¹
  have hs : ∀ (x : J) (f : Fin 3 → ℝ), g x = diag f → x ∈ Submodule.span ℝ (Set.range e) :=
    fun x f h => by
      rw [← F4.inv_apply g x, h, diag_eq_sum, F4.map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [F4.map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by rw [he]⟩)
  have h1 := hs p d hd
  have hk := (frame_so8 hf).2.2
  refine ⟨e, hf, fun D hD => hk D hD p h1, fun hr D hD i => ?_⟩
  have h2 : Submodule.span ℝ (Set.range ![1, p, p * p]) ≤ Submodule.span ℝ (Set.range e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hs 1 (fun _ => 1) (by rw [F4.map_one, ← diag_one]; rfl)
    · exact h1
    · exact hs (p * p) (d * d) (by rw [F4.map_mul, hd, diag_mul_diag])
  have h3 : Submodule.span ℝ (Set.range ![1, p, p * p]) = Submodule.span ℝ (Set.range e) := by
    refine Submodule.eq_of_le_of_finrank_le h2 ?_
    rw [finrank_span_eq_card hr]
    exact finrank_range_le_card e
  have h4 : e i ∈ Submodule.span ℝ (Set.range ![1, p, p * p]) := by
    rw [h3]; exact Submodule.subset_span ⟨i, rfl⟩
  have h5 : ∀ x ∈ Submodule.span ℝ (Set.range ![1, p, p * p]), D.1 x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact DerJ.map_one D.2
      · exact hD
      · change D.1 (p * p) = 0
        rw [D.2, hD, zero_mul, mul_zero, add_zero]
    | zero => exact map_zero _
    | add x y _ _ h h' => rw [map_add, h, h', add_zero]
    | smul r x _ h => rw [map_smul, h, smul_zero]
  exact h5 _ h4

/-! ### General position -/

/-- The general position of a tuple. -/
def GenPos : {m : ℕ} → (Fin m → J) → Prop
  | 0, _ => True
  | 1, x => IsRegular (x 0)
  | 2, x => IsGeneric (x 0) (x 1)
  | _ + 3, x => IsGenericTriple (x 0, x 1, x 2)

/-- The function that is different from zero at the tuples in general position. -/
noncomputable def genFun : {m : ℕ} → (Fin m → J) → ℝ
  | 0, _ => 1
  | 1, x => (Matrix.gram ℝ ![1, x 0, x 0 * x 0]).det
  | 2, x => gramDet (x 0, x 1)
  | _ + 3, x => frDet (trWords (x 0, x 1, x 2))

lemma genFun_two (x : Fin 2 → J) : genFun x = gramDet (x 0, x 1) := by rw [genFun]

lemma genFun_ne_zero {m : ℕ} (x : Fin m → J) : genFun x ≠ 0 ↔ GenPos x := by
  match m, x with
  | 0, _ => exact ⟨fun _ => trivial, fun _ => one_ne_zero⟩
  | 1, x => exact Matrix.det_gram_ne_zero_iff_linearIndependent
  | 2, x => exact gramDet_ne_zero
  | _ + 3, x => exact frDet_ne_zero

lemma an_comp_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : J × J → ℝ}
    {a b : E → J} {y : E} (hg : AnalyticAt ℝ g (a y, b y)) (ha : AnalyticAt ℝ a y)
    (hb : AnalyticAt ℝ b y) : AnalyticAt ℝ (fun y => g (a y, b y)) y := hg.comp₂ ha hb

lemma genFun_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {f : E → Fin m → J} {y : E} (hf : ∀ i, AnalyticAt ℝ (fun y => f y i) y) :
    AnalyticAt ℝ (fun y => genFun (f y)) y := by
  match m, f, hf with
  | 0, _, _ => exact analyticAt_const
  | 1, f, hf =>
    have h1 : ∀ i, AnalyticAt ℝ (fun y => (![1, f y 0, f y 0 * f y 0] : Fin 3 → J) i) y := by
      refine fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · exact analyticAt_const
      · exact hf 0
      · rw [Subsingleton.elim i 0]; exact an_mul (hf 0) (hf 0)
    exact det_analytic fun i j => an_inner (h1 i) (h1 j)
  | 2, f, hf =>
    simp only [genFun_two]
    exact an_comp_pair (gramDet_analytic _ (Set.mem_univ _)) (hf 0) (hf 1)
  | _ + 3, f, hf =>
    exact (trDet_analytic (f y 0, f y 1, f y 2) (Set.mem_univ _)).comp
      (f := fun y => (f y 0, f y 1, f y 2)) ((hf 0).prod ((hf 1).prod (hf 2)))

lemma exists_genPos (m : ℕ) : ∃ x : Fin m → J, GenPos x := by
  match m with
  | 0 => exact ⟨Fin.elim0, trivial⟩
  | 1 =>
    refine ⟨fun _ => diag ![1, 0, -1], ?_⟩
    have h := isGeneric_witness.comp ![0, 1, 2] (by decide)
    have e : ![1, diag ![1, 0, -1], diag ![1, 0, -1] * diag ![1, 0, -1]] =
        nineWords (diag ![1, 0, -1]) (phi wit) ∘ ![0, 1, 2] := by
      funext i
      fin_cases i <;> rfl
    change LinearIndependent ℝ ![1, diag ![1, 0, -1], diag ![1, 0, -1] * diag ![1, 0, -1]]
    rw [e]; exact h
  | 2 => exact ⟨![diag ![1, 0, -1], phi wit], isGeneric_witness⟩
  | n + 3 =>
    exact ⟨fun i => if i = 0 then diag ![1, 0, -1] else if i = 1 then phi wit else psi 1,
      isGenericTriple_witness⟩

/-- The tuples in general position form an open dense set of full measure. -/
theorem genPos_open_dense (m : ℕ) : IsOpen {x : Fin m → J | GenPos x} ∧
    Dense {x : Fin m → J | GenPos x} ∧
    ∀ [MeasurableSpace (Fin m → J)] [BorelSpace (Fin m → J)]
      (μ : MeasureTheory.Measure (Fin m → J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ GenPos x} = 0 := by
  obtain ⟨x₀, h0⟩ := exists_genPos m
  rw [← genFun_ne_zero] at h0
  have h1 : AnalyticOnNhd ℝ (genFun (m := m)) Set.univ := fun x _ =>
    genFun_analytic (f := fun x => x) fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => J) i).analyticAt x
  simp only [← genFun_ne_zero, not_not]
  exact ⟨isOpen_ne_zero h1, dense_ne_zero h1 h0, fun μ _ => measure_zeros h1 h0 μ⟩

/-! ### The dimensions of the annihilators in `Der(J)` -/

/-- The dimension of the annihilator of `m` elements in general position in `Der(J)`: `52`, `28`,
`8`, and `0` for `m ≥ 3`. -/
def annDim : ℕ → ℕ
  | 0 => 52
  | 1 => 28
  | 2 => 8
  | _ + 3 => 0

lemma annDim_eq_zero {m : ℕ} : annDim m = 0 ↔ 3 ≤ m := by
  match m with
  | 0 | 1 | 2 => simp [annDim]
  | n + 3 => simp [annDim]

theorem finrank_derAnn {m : ℕ} {x : Fin m → J} (h : GenPos x) :
    Module.finrank ℝ (derAnn x) = annDim m := by
  match m, x, h with
  | 0, x, _ =>
    have e : derAnn x = ⊤ := eq_top_iff.2 fun D _ i => i.elim0
    rw [e, finrank_top, finrank_DerJ]; rfl
  | 1, x, h =>
    obtain ⟨e, he, h1, h2⟩ := regular_annihilator (x 0)
    have e1 : derAnn x = (derFr e).toSubmodule := by
      ext D
      exact ⟨fun hD => h2 h D (hD 0), fun hD i => by
        rw [Subsingleton.elim i 0]; exact h1 D hD⟩
    rw [e1]
    exact (frame_so8 he).2.1
  | 2, x, h =>
    have e1 : derAnn x = stabDer (x 0) (x 1) := by
      ext D
      exact ⟨fun hD => ⟨hD 0, hD 1⟩, fun hD i => by fin_cases i; exacts [hD.1, hD.2]⟩
    rw [e1]
    exact (generic_pair_dims h).1
  | n + 3, x, h =>
    have e1 : derAnn x = ⊥ := (Submodule.eq_bot_iff _).2 fun D hD =>
      generic_triple_der h (hD 0) (hD 1) (hD 2)
    rw [e1, finrank_bot]; rfl

/-- The annihilator of at most two elements has dimension at least `8`. -/
theorem derAnn_ge {m : ℕ} (hm : m ≤ 2) (x : Fin m → J) : 8 ≤ Module.finrank ℝ (derAnn x) := by
  obtain ⟨q, K, h⟩ : ∃ q K : J, stabDer q K ≤ derAnn x := by
    match m, hm, x with
    | 0, _, x => exact ⟨0, 0, fun D _ i => i.elim0⟩
    | 1, _, x => exact ⟨x 0, 0, fun D hD i => by rw [Subsingleton.elim i 0]; exact hD.1⟩
    | 2, _, x => exact ⟨x 0, x 1, fun D hD i => by fin_cases i; exacts [hD.1, hD.2]⟩
  exact (stabDer_ge q K).trans (Submodule.finrank_mono h)

lemma injective_iff_ann {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} (T : V → ι → J) (S : Submodule ℝ V) (hS : ∀ A, A ∈ S ↔ T A = 0)
    (hT : ∀ A B, T (A - B) = T A - T B) :
    Function.Injective T ↔ Module.finrank ℝ S = 0 := by
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  constructor
  · intro h A hA
    have h0 : T 0 = 0 := (hS 0).1 S.zero_mem
    exact h (((hS A).1 hA).trans h0.symm)
  · intro h A B hAB
    exact sub_eq_zero.1 (h _ ((hS _).2 (by rw [hT, hAB, sub_self])))

lemma derAnn_injective {m : ℕ} (x : Fin m → J) :
    Function.Injective (fun (D : DerJ) (i : Fin m) => D.1 (x i)) ↔
      Module.finrank ℝ (derAnn x) = 0 :=
  injective_iff_ann _ _ (fun _ => ⟨fun h => funext h, fun h i => congrFun h i⟩) fun _ _ => rfl

/-- **Corollary 6.9** for `Der(J)`: the tuples in general position form an open dense set of full
measure (`genPos_open_dense`); for such a tuple the annihilator has the dimension `28`, `8`, `0` for
`m = 1, 2, 3`, and the map `D ↦ (D p₁, …, D p_m)` is injective if and only if `m ≥ 3`. For `m ≤ 2`
it is injective for no tuple at all. -/
theorem probes_der (m : ℕ) :
    (∀ x : Fin m → J, GenPos x → Module.finrank ℝ (derAnn x) = annDim m ∧
      (Function.Injective (fun (D : DerJ) (i : Fin m) => D.1 (x i)) ↔ 3 ≤ m)) ∧
    (m ≤ 2 → ∀ x : Fin m → J,
      ¬ Function.Injective (fun (D : DerJ) (i : Fin m) => D.1 (x i))) := by
  refine ⟨fun x h => ⟨finrank_derAnn h, ?_⟩, fun hm x h => ?_⟩
  · rw [derAnn_injective, finrank_derAnn h, annDim_eq_zero]
  · have := derAnn_ge hm x
    rw [(derAnn_injective x).1 h] at this
    omega

/-! ### The structure algebra -/

/-- A tuple `(p, x₁, …, x_m)` with `p` in `Ω` such that `𝔰(p)⁻¹x₁, …, 𝔰(p)⁻¹x_m` are in general
position. -/
def GenPosS {m : ℕ} (y : J × (Fin m → J)) : Prop :=
  y.1 ∈ Om ∧ GenPos fun i => Pn y.1 (y.2 i)

lemma strAnn_injective {m : ℕ} (x : Fin m → J) :
    Function.Injective (fun (A : strJ) (i : Fin m) => A.1 (x i)) ↔
      Module.finrank ℝ (strAnn x) = 0 :=
  injective_iff_ann _ _ (fun _ => ⟨fun h => funext h, fun h i => congrFun h i⟩) fun _ _ => rfl

/-- **Corollary 6.9** for `str(J)`: let `p` be in `Ω` and let `x₁, …, x_m` be such that
`𝔰(p)⁻¹xᵢ` are in general position. The annihilator of the `m + 1` elements `p, x₁, …, x_m` is
isomorphic by the conjugation with `𝔰(p)` to the annihilator of the `𝔰(p)⁻¹xᵢ` in `Der(J)`
(`annEquiv`), so its dimension is `52`, `28`, `8`, `0` for `m + 1 = 1, 2, 3, 4`; the map
`Z ↦ (Z p, Z x₁, …, Z x_m)` is injective if and only if `m + 1 ≥ 4`. For `m + 1 ≤ 3` it is injective
for no tuple with `p` in `Ω`. -/
theorem probes_str (m : ℕ) :
    (∀ y : J × (Fin m → J), GenPosS y →
      Module.finrank ℝ (strAnn (Fin.cons y.1 y.2 : Fin (m + 1) → J)) = annDim m ∧
      (Function.Injective (fun (A : strJ) (i : Fin (m + 1)) =>
        A.1 ((Fin.cons y.1 y.2 : Fin (m + 1) → J) i)) ↔ 4 ≤ m + 1)) ∧
    (m + 1 ≤ 3 → ∀ y : J × (Fin m → J), y.1 ∈ Om →
      ¬ Function.Injective (fun (A : strJ) (i : Fin (m + 1)) =>
        A.1 ((Fin.cons y.1 y.2 : Fin (m + 1) → J) i))) := by
  refine ⟨fun y h => ?_, fun hm y hy h => ?_⟩
  · have h1 := (annEquiv h.1 y.2).finrank_eq.trans (finrank_derAnn h.2)
    refine ⟨h1, ?_⟩
    rw [strAnn_injective, h1, annDim_eq_zero]
    omega
  · have h1 := derAnn_ge (by omega) fun i => Pn y.1 (y.2 i)
    rw [← (annEquiv hy y.2).finrank_eq, (strAnn_injective _).1 h] at h1
    omega

/-- A function that is analytic on the open range `U` of an analytic map and not identically zero is
different from zero on an open dense subset of `U` of full measure. -/
lemma generic_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {e : E → E} (he : AnalyticOnNhd ℝ e Set.univ)
    (hr : Set.range e = U) {F : E → ℝ} (hF : AnalyticOnNhd ℝ F U) {p₀ : E} (hp₀ : p₀ ∈ U)
    (h0 : F p₀ ≠ 0) : IsOpen {p ∈ U | F p ≠ 0} ∧ U ⊆ closure {p ∈ U | F p ≠ 0} ∧
      ∀ [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
        μ {p ∈ U | F p = 0} = 0 := by
  have hm : ∀ p, e p ∈ U := fun p => hr ▸ Set.mem_range_self p
  have hG : AnalyticOnNhd ℝ (fun p => F (e p)) Set.univ := fun p hp =>
    (hF _ (hm p)).comp (he p hp)
  rw [← hr] at hp₀
  obtain ⟨p₁, rfl⟩ := hp₀
  have hc : Continuous e := continuous_iff_continuousAt.2 fun p =>
    (he p (Set.mem_univ p)).continuousAt
  refine ⟨?_, fun p hp => ?_, fun {_} {_} μ _ => ?_⟩
  · have hF' : ContinuousOn F U := fun p hp => (hF p hp).continuousAt.continuousWithinAt
    exact hF'.isOpen_inter_preimage hU isOpen_compl_singleton
  · rw [mem_closure_iff]
    intro O hO hpO
    rw [← hr] at hp
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨z, hz, hz'⟩ := (dense_ne_zero hG h0).inter_open_nonempty _ (hO.preimage hc) ⟨p', hpO⟩
    exact ⟨e z, hz, hm z, hz'⟩
  · have h1 := measure_zeros hG h0 μ
    have h2 := MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (f := e) (fun p _ => (he p (Set.mem_univ p)).differentiableAt.differentiableWithinAt) h1
    refine MeasureTheory.measure_mono_null (fun p hp => ?_) h2
    have h3 := hp.1
    rw [← hr] at h3
    obtain ⟨p', rfl⟩ := h3
    exact ⟨p', hp.2, rfl⟩

/-- The general position for `str(J)` holds on an open dense subset of `Ω × J^m` of full
measure. -/
theorem genPosS_open_dense (m : ℕ) : IsOpen {y : J × (Fin m → J) | GenPosS y} ∧
    Om ×ˢ Set.univ ⊆ closure {y : J × (Fin m → J) | GenPosS y} ∧
    ∀ [MeasurableSpace (J × (Fin m → J))] [BorelSpace (J × (Fin m → J))]
      (μ : MeasureTheory.Measure (J × (Fin m → J))) [μ.IsAddHaarMeasure],
      μ {y | y.1 ∈ Om ∧ ¬ GenPosS y} = 0 := by
  obtain ⟨x₀, h0⟩ := exists_genPos m
  have hproj : ∀ (i : Fin m) (y : J × (Fin m → J)),
      AnalyticAt ℝ (fun y : J × (Fin m → J) => y.2 i) y := fun i y =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => J) i).analyticAt _).comp
      analyticAt_snd
  have hF : AnalyticOnNhd ℝ (fun y : J × (Fin m → J) => genFun fun i => Pn y.1 (y.2 i))
      (Om ×ˢ Set.univ) := fun y hy => genFun_analytic fun i =>
    ((ContinuousLinearMap.id ℝ (J →L[ℝ] J)).analyticAt_bilinear _).comp₂
      (an_Pn (f := fun y : J × (Fin m → J) => y.1) analyticAt_fst hy.1) (hproj i y)
  have he : AnalyticOnNhd ℝ (fun y : J × (Fin m → J) => (expJ y.1, y.2)) Set.univ := fun y _ =>
    ((expJ_analytic y.1).comp analyticAt_fst).prod analyticAt_snd
  have hr : Set.range (fun y : J × (Fin m → J) => (expJ y.1, y.2)) = Om ×ˢ Set.univ := by
    ext y
    exact ⟨by rintro ⟨y, rfl⟩; exact ⟨expJ_mem _, trivial⟩,
      fun hy => ⟨(logJ y.1, y.2), Prod.ext (expJ_logJ hy.1) rfl⟩⟩
  obtain ⟨h1, h2, h3⟩ := generic_param (F := fun y : J × (Fin m → J) =>
    genFun fun i => Pn y.1 (y.2 i)) (isOpen_Om.prod isOpen_univ) he hr hF
    (p₀ := (1, x₀)) ⟨one_mem_Om, trivial⟩ (by
      have e : (fun i => Pn 1 (x₀ i)) = x₀ := funext fun i => by
        have h1 : sqrtJ (1 : J) = 1 := (sqrtJ_unique one_mem_Om (mul_one 1))
        have h2 := Pn_Ps one_mem_Om (x₀ i)
        rwa [Ps, h1, P_one] at h2
      change genFun (fun i => Pn 1 (x₀ i)) ≠ 0
      rw [e]; exact (genFun_ne_zero _).2 h0)
  have e1 : {y : J × (Fin m → J) | GenPosS y} =
      {y : J × (Fin m → J) | y ∈ Om ×ˢ Set.univ ∧ (genFun fun i => Pn y.1 (y.2 i)) ≠ 0} := by
    ext y
    exact ⟨fun h => ⟨⟨h.1, trivial⟩, (genFun_ne_zero _).2 h.2⟩,
      fun h => ⟨h.1.1, (genFun_ne_zero _).1 h.2⟩⟩
  rw [e1]
  refine ⟨h1, h2, fun μ _ => MeasureTheory.measure_mono_null (fun y hy => ?_) (h3 μ)⟩
  refine ⟨⟨hy.1, trivial⟩, ?_⟩
  by_contra h
  exact hy.2 ⟨hy.1, (genFun_ne_zero _).1 h⟩

/-! ### Proposition 7.4 -/

/-- The map `D ↦ (D x₁, …, D x_n)`, whose range is the tangent space of the orbit. -/
noncomputable def orbN {n : ℕ} (x : Fin n → J) : DerJ →ₗ[ℝ] Fin n → J :=
  LinearMap.pi fun i => (LinearMap.applyₗ (x i)) ∘ₗ DerJ.toSubmodule.subtype

/-- **Proposition 7.4**, the stabilizers: for `n ≥ 3` the tuples in general position form an open
dense set of full measure (`genPos_open_dense`), and at such a tuple the stabilizer in `F₄` is
trivial, the orbit has a tangent space of dimension `52`, and the normal space has the dimension
`Q_n = 27 n - 52`. -/
theorem arity_stabilizer {n : ℕ} (hn : 3 ≤ n) {x : Fin n → J} (h : GenPos x) :
    (∀ g : F4, (∀ i, g (x i) = x i) → g = 1) ∧
    Module.finrank ℝ (LinearMap.range (orbN x)) = 52 ∧
    (Module.finrank ℝ ((Fin n → J) ⧸ LinearMap.range (orbN x)) : ℤ) = 27 * n - 52 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hT : IsGenericTriple (x 0, x 1, x 2) := h
  have h1 : LinearMap.ker (orbN x) = ⊥ := (Submodule.eq_bot_iff _).2 fun D hD => by
    have hD' : ∀ i, D.1 (x i) = 0 := fun i => congrFun (show orbN x D = 0 from hD) i
    exact generic_triple_der hT (hD' 0) (hD' 1) (hD' 2)
  have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 h1)
  rw [finrank_DerJ] at h2
  have h3 : Module.finrank ℝ (Fin (m + 3) → J) = (m + 3) * 27 := by
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, finrank_J, smul_eq_mul]
  have h4 := (LinearMap.range (orbN x)).finrank_quotient_add_finrank
  refine ⟨fun g hg => generic_triple_stabilizer hT (hg 0) (hg 1) (hg 2), h2, ?_⟩
  push_cast; omega

/-- The number `P_n = 3 n + 4 (n choose 2)` of the unary and pairwise words. -/
def Pw (n : ℕ) : ℤ := 3 * n + 4 * (n.choose 2 : ℕ)

/-- The dimension `Q_n = 27 n - 52` of the local quotient. -/
def Qw (n : ℕ) : ℤ := 27 * n - 52

/-- **Proposition 7.4**, the counts: `P_n = 2 n² + n`, and `P_n - Q_n = 2 (n² - 13 n + 26)` is a
polynomial with the roots `(13 ± √65)/2`; so `P_n < Q_n` for `3 ≤ n ≤ 10` and `P_n > Q_n` for
`n ≥ 11`. The values at `n = 10` are `218` and `210`, at `n = 11` they are `253` and `245`; the
deficit at `n = 10` and the excess at `n = 11` are `8`. At `n = 3` the difference is also
`29 - 21 = 8`. -/
theorem arity_counts :
    (∀ n, Pw n = 2 * (n : ℤ) ^ 2 + n) ∧
    (∀ n, Pw n - Qw n = 2 * ((n : ℤ) ^ 2 - 13 * n + 26)) ∧
    (∀ t : ℝ, t ^ 2 - 13 * t + 26 = 0 ↔ t = (13 + √65) / 2 ∨ t = (13 - √65) / 2) ∧
    (∀ n, 3 ≤ n → n ≤ 10 → Pw n < Qw n) ∧ (∀ n, 11 ≤ n → Qw n < Pw n) ∧
    Qw 10 = 218 ∧ Pw 10 = 210 ∧ Pw 11 = 253 ∧ Qw 11 = 245 ∧ Qw 3 - Pw 3 = 8 := by
  have h1 : ∀ n, Pw n = 2 * (n : ℤ) ^ 2 + n := fun n => by
    have h2 : ∀ n : ℕ, 2 * ((n.choose 2 : ℕ) : ℤ) = n * (n - 1) := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
        push_cast; linarith
    rw [Pw]; linarith [h2 n]
  refine ⟨h1, fun n => by rw [h1, Qw]; ring, fun t => ?_, fun n h3 h4 => ?_, fun n hn => ?_, ?_⟩
  · have h5 : √65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
    have h6 : t ^ 2 - 13 * t + 26 = (t - (13 + √65) / 2) * (t - (13 - √65) / 2) := by
      linear_combination (1 / 4 : ℝ) * h5
    rw [h6, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [h1, Qw]; interval_cases n <;> norm_num
  · rw [h1, Qw]; nlinarith [(by exact_mod_cast hn : (11 : ℤ) ≤ n)]
  · decide

end AlbertPairChannels
