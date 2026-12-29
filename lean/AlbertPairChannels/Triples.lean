/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.3 (generic triples), Corollary 6.9 (first part) and Proposition 7.4.

Let `w₁, …, w₉` be the nine words of a pair `(p, q)` that define a generic pair, and `r` a third
element. A triple is called generic if the elements `wᵢ`, `wᵢ ∘ r`, `wᵢ ∘ (wⱼ ∘ r)` and
`wᵢ ∘ (wⱼ ∘ (wₗ ∘ r))` span `J`. An automorphism that fixes `p`, `q` and `r` fixes these elements,
so the stabilizer of a generic triple is trivial. The elements span `J` if and only if their frame
operator has a nonzero determinant, an analytic function; it is not zero at the triple
`(diag(1, 0, -1), y, m)` with a hermitian matrix `y` and the unit matrix `m` in the coordinates
`J = H₃(ℂ) ⊕ M₃(ℂ)`.
-/
import AlbertPairChannels.Witness
import AlbertPairChannels.Complement

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Matrix
open scoped RealInnerProductSpace ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The frame operator of a finite family -/

section
variable {ι : Type*} [Fintype ι]

/-- The frame operator `y ↦ ∑ ⟨Wᵢ, y⟩ Wᵢ`. -/
noncomputable def frOp (V : ι → J) : J →L[ℝ] J := ∑ i, (innerSL ℝ (V i)).smulRight (V i)

lemma frOp_apply (V : ι → J) (y : J) : frOp V y = ∑ i, ⟪V i, y⟫ • V i := by
  rw [frOp, _root_.sum_apply]; rfl

/-- The constant coefficient of the characteristic polynomial, up to sign the determinant. -/
noncomputable def frDet (V : ι → J) : ℝ := (frOp V).toLinearMap.charpoly.coeff 0

/-- A family spans `J` if and only if its frame operator is invertible. -/
lemma frDet_ne_zero {V : ι → J} : frDet V ≠ 0 ↔ Submodule.span ℝ (Set.range V) = ⊤ := by
  have h1 : frDet V ≠ 0 ↔ LinearMap.ker (frOp V).toLinearMap = ⊥ := by
    have h : LinearMap.det (frOp V).toLinearMap ≠ 0 ↔ frDet V ≠ 0 := by
      rw [LinearMap.det_eq_sign_charpoly_coeff, frDet]
      exact ⟨fun h => right_ne_zero_of_mul h,
        fun h => mul_ne_zero (pow_ne_zero _ (by norm_num)) h⟩
    rw [← h, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
  rw [h1, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine forall_congr' fun y => imp_congr ?_ Iff.rfl
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  change frOp V y = 0 ↔ _
  constructor
  · intro h
    have h2 : ∑ i, ⟪V i, y⟫ * ⟪V i, y⟫ = 0 := by
      have h3 := congrArg (fun z => ⟪z, y⟫) h
      simp only [frOp_apply, sum_inner, inner_smul_left, inner_zero_left] at h3
      exact h3
    have h4 : ∀ i, ⟪V i, y⟫ = 0 := fun i => mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h2 i (mem_univ i))
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; exact h4 i
    | zero => exact inner_zero_left _
    | add u v _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul r u _ h => rw [inner_smul_left, h, mul_zero]
  · intro h
    rw [frOp_apply]
    exact sum_eq_zero fun i _ => by rw [h _ (Submodule.subset_span ⟨i, rfl⟩), zero_smul]

lemma an_frDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → ι → J} {x : E}
    (h : ∀ i, AnalyticAt ℝ (fun y => V y i) x) : AnalyticAt ℝ (fun y => frDet (V y)) x := by
  have h1 : AnalyticAt ℝ (fun y => frOp (V y)) x := by
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ J J).analyticAt_bilinear _).comp₂
      (((innerSL ℝ).analyticAt _).comp (h i)) (h i)
  exact an_charpoly_coeff h1 0

end

/-! ### Generic triples -/

/-- The words of a triple `(p, q, r)`: with the nine words `wᵢ` of the pair, the elements `wᵢ`,
`wᵢ ∘ r`, `wᵢ ∘ (wⱼ ∘ r)`, `wᵢ ∘ (wⱼ ∘ (wₗ ∘ r))`. -/
noncomputable def trWords (x : J × J × J) :
    Fin 9 ⊕ Fin 9 ⊕ (Fin 9 × Fin 9) ⊕ (Fin 9 × Fin 9 × Fin 9) → J :=
  Sum.elim (nineWords x.1 x.2.1) (Sum.elim (fun i => nineWords x.1 x.2.1 i * x.2.2)
    (Sum.elim (fun i => nineWords x.1 x.2.1 i.1 * (nineWords x.1 x.2.1 i.2 * x.2.2))
      fun i => nineWords x.1 x.2.1 i.1 *
        (nineWords x.1 x.2.1 i.2.1 * (nineWords x.1 x.2.1 i.2.2 * x.2.2))))

/-- Generic triples: the words span `J`. -/
def IsGenericTriple (x : J × J × J) : Prop := Submodule.span ℝ (Set.range (trWords x)) = ⊤

lemma an_trWords (x : J × J × J) (i) : AnalyticAt ℝ (fun y => trWords y i) x := by
  have hw : ∀ i, AnalyticAt ℝ (fun y : J × J × J => nineWords y.1 y.2.1 i) x :=
    nineWords_analytic analyticAt_fst (an_mid x)
  have hr := an_last x
  rcases i with i | i | i | i
  exacts [hw i, an_mul (hw i) hr, an_mul (hw i.1) (an_mul (hw i.2) hr),
    an_mul (hw i.1) (an_mul (hw i.2.1) (an_mul (hw i.2.2) hr))]

lemma trDet_analytic : AnalyticOnNhd ℝ (fun x => frDet (trWords x)) Set.univ := fun x _ =>
  an_frDet (an_trWords x)

/-- Real combinations of products of three hermitian matrices are all matrices. -/
lemma herm_products {T : Submodule ℝ M3}
    (h2 : ∀ a b : M3, a.IsHermitian → b.IsHermitian → a * b ∈ T)
    (h3 : ∀ a b c : M3, a.IsHermitian → b.IsHermitian → c.IsHermitian → a * (b * c) ∈ T) :
    T = ⊤ := by
  have hd : ∀ i : Fin 3, (Matrix.single i i (1 : ℂ)).IsHermitian := fun i => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]
  have hs : ∀ (i j : Fin 3) (z : ℂ),
      (Matrix.single i j z + Matrix.single j i (conj z)).IsHermitian := fun i j z => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, add_comm]
    congr 2; exact star_star z
  have ho : ∀ (i j : Fin 3) (z : ℂ), i ≠ j → Matrix.single i j z ∈ T := fun i j z hij => by
    have h := h2 _ _ (hd i) (hs i j z)
    rwa [Matrix.mul_add, Matrix.single_mul_single_same, one_mul,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, add_zero] at h
  have hdd : ∀ (i : Fin 3) (z : ℂ), Matrix.single i i z ∈ T := fun i z => by
    have hij : i ≠ i + 1 := by revert i; decide
    have h := h3 _ _ _ (hd i) (hs i (i + 1) 1) (hs (i + 1) i z)
    simpa only [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.mul_zero, add_zero, zero_add, one_mul] using h
  refine eq_top_iff.2 fun m _ => ?_
  rw [Matrix.matrix_eq_sum_single m]
  refine T.sum_mem fun i _ => T.sum_mem fun j _ => ?_
  by_cases h : i = j
  · rw [h]; exact hdd j _
  · exact ho i j _ h

/-- A generic pair in the copy and `psi 1` form a generic triple. -/
lemma isGenericTriple_copy {q K : J} (hq : q ∈ HC) (hK : K ∈ HC) (hg : IsGeneric q K) :
    IsGenericTriple (q, K, psi 1) := by
  obtain ⟨T, hT⟩ : ∃ T, T = Submodule.span ℝ (Set.range (trWords (q, K, psi 1))) := ⟨_, rfl⟩
  have hs := span_nineWords hq hK hg
  have hm : ∀ i, trWords (q, K, psi 1) i ∈ T := fun i => by
    rw [hT]; exact Submodule.subset_span ⟨i, rfl⟩
  -- the words `h`, `h ∘ r`, ... for all `h` in the copy
  have h0 : ∀ a ∈ HC, a ∈ T := fun a ha => by
    rw [← hs] at ha
    exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hm (.inl i)) ha
  have ind : ∀ {F : J →ₗ[ℝ] J}, (∀ i, F (nineWords q K i) ∈ T) →
      ∀ a ∈ HC, F a ∈ T := fun {F} h a ha => by
    rw [← hs] at ha
    have : Submodule.span ℝ (Set.range (nineWords q K)) ≤ T.comap F :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
    exact this ha
  have h2 : ∀ a ∈ HC, ∀ b ∈ HC, a * (b * psi 1) ∈ T := fun a ha b hb =>
    ind (F := L a ∘ₗ L.flip (psi 1)) (fun j => ind (F := L.flip (nineWords q K j * psi 1))
      (fun i => hm (.inr (.inr (.inl (i, j))))) a ha) b hb
  have h3 : ∀ a ∈ HC, ∀ b ∈ HC, ∀ c ∈ HC, a * (b * (c * psi 1)) ∈ T := fun a ha b hb c hc =>
    ind (F := L a ∘ₗ L b ∘ₗ L.flip (psi 1)) (fun l =>
      ind (F := L a ∘ₗ L.flip (nineWords q K l * psi 1)) (fun j =>
        ind (F := L.flip (nineWords q K j * (nineWords q K l * psi 1)))
          (fun i => hm (.inr (.inr (.inr (i, j, l))))) a ha) b hb) c hc
  -- every hermitian matrix is `(tr y - yᵀ) / 2`
  have hz : ∀ z : M3, z.IsHermitian → ∃ y : M3, y.IsHermitian ∧
      ∀ m, phi y * psi m = psi (z * m) := fun z hz => by
    obtain ⟨t, ht⟩ := herm_trace hz
    refine ⟨t • (1 : M3) - (2 : ℝ) • zᵀ, (herm_rsmul t herm_one).sub
      (herm_rsmul 2 hz.transpose), fun m => ?_⟩
    have hy : (t • (1 : M3) - (2 : ℝ) • zᵀ).IsHermitian :=
      (herm_rsmul t herm_one).sub (herm_rsmul 2 hz.transpose)
    rw [phi_mul_psi hy, ← Matrix.smul_mul]
    congr 2
    have e : (t • (1 : M3) - (2 : ℝ) • zᵀ).trace = (t : ℂ) := by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
        Matrix.trace_transpose, ht]
      simp; ring
    rw [e]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp
  have hM : T.comap psi = ⊤ := by
    refine herm_products (fun a b ha hb => ?_) fun a b c ha hb hc => ?_
    · obtain ⟨y, -, hy⟩ := hz a ha
      obtain ⟨y', -, hy'⟩ := hz b hb
      have h := h2 _ (phi_mem_HC y) _ (phi_mem_HC y')
      rw [hy', hy, Matrix.mul_one] at h
      exact h
    · obtain ⟨y, -, hy⟩ := hz a ha
      obtain ⟨y', -, hy'⟩ := hz b hb
      obtain ⟨y'', -, hy''⟩ := hz c hc
      have h := h3 _ (phi_mem_HC y) _ (phi_mem_HC y') _ (phi_mem_HC y'')
      rw [hy'', hy', hy, Matrix.mul_one] at h
      exact h
  rw [IsGenericTriple, ← hT, eq_top_iff]
  intro x _
  rw [← phi_add_psi x]
  exact T.add_mem (h0 _ (phi_mem_HC _)) (by
    have : mp x ∈ T.comap psi := by rw [hM]; trivial
    exact this)

/-- The triple that shows that the determinant is not identically zero. -/
lemma isGenericTriple_witness : IsGenericTriple (diag ![1, 0, -1], phi wit, psi 1) :=
  isGenericTriple_copy (by rw [diag_eq_phi]; exact phi_mem_HC _) (phi_mem_HC wit)
    isGeneric_witness

/-- **Theorem 6.3**: the generic triples form an open dense subset of `J × J × J` whose complement
has measure zero. -/
theorem generic_triples_open_dense :
    IsOpen {x : J × J × J | IsGenericTriple x} ∧ Dense {x : J × J × J | IsGenericTriple x} ∧
    ∀ [MeasurableSpace (J × J × J)] [BorelSpace (J × J × J)]
      (μ : MeasureTheory.Measure (J × J × J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ IsGenericTriple x} = 0 := by
  have h0 := frDet_ne_zero.2 isGenericTriple_witness
  have e : ∀ x, IsGenericTriple x ↔ frDet (trWords x) ≠ 0 := fun x => frDet_ne_zero.symm
  simp only [e, not_not]
  exact ⟨isOpen_ne_zero trDet_analytic, dense_ne_zero trDet_analytic h0,
    fun μ _ => measure_zeros trDet_analytic h0 μ⟩

/-- **Theorem 6.3**: the stabilizer of a generic triple in `F₄` is trivial. -/
theorem generic_triple_stabilizer {x : J × J × J} (h : IsGenericTriple x) {g : F4}
    (h1 : g x.1 = x.1) (h2 : g x.2.1 = x.2.1) (h3 : g x.2.2 = x.2.2) : g = 1 := by
  have hw : ∀ i, g (nineWords x.1 x.2.1 i) = nineWords x.1 x.2.1 i := fun i => by
    conv_rhs => rw [← h1, ← h2, nineWords_map]
  have ht : ∀ i, g (trWords x i) = trWords x i := by
    rintro (i | i | i | i)
    · exact hw i
    · exact (F4.map_mul g _ _).trans (by rw [hw, h3]; rfl)
    · exact (F4.map_mul g _ _).trans (by rw [F4.map_mul, hw, hw, h3]; rfl)
    · exact (F4.map_mul g _ _).trans (by rw [F4.map_mul, F4.map_mul, hw, hw, hw, h3]; rfl)
  have h4 : g.1.toLinearMap = LinearMap.id := LinearMap.ext_on_range h ht
  exact F4.ext fun y => congrArg (fun T : J →ₗ[ℝ] J => T y) h4

/-- A derivation that kills a generic triple is zero. -/
theorem generic_triple_der {x : J × J × J} (h : IsGenericTriple x) {D : DerJ}
    (h1 : D.1 x.1 = 0) (h2 : D.1 x.2.1 = 0) (h3 : D.1 x.2.2 = 0) : D = 0 := by
  have hm : ∀ {a b : J}, D.1 a = 0 → D.1 b = 0 → D.1 (a * b) = 0 := fun ha hb => by
    rw [D.2, ha, hb, zero_mul, mul_zero, add_zero]
  have k1 := hm h1 h1
  have k2 := hm h2 h2
  have hw : ∀ i, D.1 (nineWords x.1 x.2.1 i) = 0 := by
    intro i
    fin_cases i
    exacts [DerJ.map_one D.2, h1, k1, h2, k2, hm h1 h2, hm k1 h2, hm h1 k2, hm k1 k2]
  have ht : ∀ i, D.1 (trWords x i) = (0 : J →ₗ[ℝ] J) (trWords x i) := by
    rintro (i | i | i | i)
    exacts [hw i, hm (hw i) h3, hm (hw i.1) (hm (hw i.2) h3),
      hm (hw i.1) (hm (hw i.2.1) (hm (hw i.2.2) h3))]
  exact Subtype.ext (LinearMap.ext_on_range h ht)

/-! ### Tangent spaces of orbits and the differentials of the words -/

/-- An `F₄`-invariant function that is differentiable at `x` has a differential that vanishes on
the tangent space of the orbit. -/
lemma fderiv_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (Φ : (J →L[ℝ] J) →L[ℝ] E) (hx : Φ 1 = x)
    (hi : ∀ g : F4, f (Φ (F4.toCLM g)) = f x) (D : DerJ) :
    fderiv ℝ f x (Φ (toC D.1)) = 0 := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toC D.1) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at h1
  have h2 := Φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hx' : (Φ ∘ fun t : ℝ => NormedSpace.exp (t • toC D.1)) 0 = x := by
    change Φ (NormedSpace.exp ((0 : ℝ) • toC D.1)) = x
    rw [zero_smul, NormedSpace.exp_zero, hx]
  have h3 := (hx'.symm ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x)
    ((Φ ∘ fun t : ℝ => NormedSpace.exp (t • toC D.1)) 0)).comp_hasDerivAt (0 : ℝ) h2
  have h4 : (f ∘ Φ ∘ fun t : ℝ => NormedSpace.exp (t • toC D.1)) = fun _ => f x := by
    funext t
    obtain ⟨g, hg⟩ := exp_mem_F4 (derC.smul_mem t (toC_mem_derC.2 D.2))
    change f (Φ (NormedSpace.exp (t • toC D.1))) = f x
    rw [← hg]; exact hi g
  rw [h4] at h3
  exact h3.unique (hasDerivAt_const _ _)

/-- The map `D ↦ (D p, D q)`, whose range is the tangent space of the orbit of `(p, q)`. -/
noncomputable def orb2 (x : J × J) : DerJ →ₗ[ℝ] J × J :=
  ((LinearMap.applyₗ x.1).prod (LinearMap.applyₗ x.2)) ∘ₗ DerJ.toSubmodule.subtype

/-- The map `D ↦ (D p, D q, D r)`, whose range is the tangent space of the orbit of `(p, q, r)`. -/
noncomputable def orb3 (x : J × J × J) : DerJ →ₗ[ℝ] J × J × J :=
  ((LinearMap.applyₗ x.1).prod ((LinearMap.applyₗ x.2.1).prod (LinearMap.applyₗ x.2.2))) ∘ₗ
    DerJ.toSubmodule.subtype

lemma w3_map (g : F4) (x : J) : w3 (g x) = w3 x := by
  rw [w3, w3, F4.tr_map, F4.sig_map, F4.nrm_map]

lemma w7_map (g : F4) (x y : J) : w7 (g x) (g y) = w7 x y := by
  simp only [w7, F4.tr_map, F4.sig_map, F4.nrm_map, F4.inner_map, F4.dN_map, F4.sharp_map]

lemma w11_map (g : F4) (x y z : J) : w11 (g x) (g y) (g z) = w11 x y z := by
  simp only [w11, F4.tr_map, F4.sig_map, F4.nrm_map, F4.inner_map, F4.dN_map, F4.sharp_map]

lemma dPair_orbit (x : J × J) (i) (D : DerJ) : dPair x i (orb2 x D) = 0 := by
  refine fderiv_orbit (pairWords_differentiable i x) ((ContinuousLinearMap.apply ℝ J x.1).prod
    (ContinuousLinearMap.apply ℝ J x.2)) rfl (fun g => ?_) D
  change pairWords (g x.1, g x.2) i = pairWords x i
  rcases i with i | i
  exacts [congrFun (w3_map g _) i, congrFun (w7_map g _ _) i]

lemma dTriple_orbit (x : J × J × J) (i) (D : DerJ) : dTriple x i (orb3 x D) = 0 := by
  refine fderiv_orbit (tripleWords_differentiable i x) ((ContinuousLinearMap.apply ℝ J x.1).prod
    ((ContinuousLinearMap.apply ℝ J x.2.1).prod (ContinuousLinearMap.apply ℝ J x.2.2))) rfl
    (fun g => ?_) D
  change tripleWords (g x.1, g x.2.1, g x.2.2) i = tripleWords x i
  rcases i with i | i | i
  exacts [congrFun (w3_map g _) i, congrFun (w7_map g _ _) i, congrFun (w11_map g _ _ _) i]

/-- The common kernel of independent functionals has the expected codimension. -/
lemma finrank_common_ker {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {f : ι → E →L[ℝ] ℝ} (hf : LinearIndependent ℝ f) :
    Module.finrank ℝ (⨅ i, LinearMap.ker (f i).toLinearMap : Submodule ℝ E) + Fintype.card ι =
      Module.finrank ℝ E := by
  have h1 : LinearIndependent ℝ fun i => (f i).toLinearMap :=
    hf.map' (ContinuousLinearMap.coeLM ℝ) (LinearMap.ker_eq_bot.2 ContinuousLinearMap.coe_injective)
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span ℝ (Set.range fun i => (f i).toLinearMap))
  have h3 : (Submodule.span ℝ (Set.range fun i => (f i).toLinearMap)).dualCoannihilator =
      ⨅ i, LinearMap.ker (f i).toLinearMap := by
    ext v
    rw [Submodule.mem_dualCoannihilator, Submodule.mem_iInf]
    constructor
    · exact fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro h φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ hφ => obtain ⟨i, rfl⟩ := hφ; exact h i
      | zero => rfl
      | add φ ψ _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
      | smul r φ _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]
  rw [finrank_span_eq_card h1, h3] at h2
  omega

/-- **Theorem 6.3**, the quotient for pairs at the level of tangent spaces: at a generic pair at
which the ten pair words have independent differentials, thus on an open dense set of full measure,
the common kernel of the ten differentials is the tangent space of the orbit. So the ten
differentials are a basis of the dual of the normal space, of dimension `54 - 44 = 10`. -/
theorem pair_words_coordinates {x : J × J} (h1 : IsGeneric x.1 x.2)
    (h2 : LinearIndependent ℝ (dPair x)) :
    (⨅ i, LinearMap.ker (dPair x i).toLinearMap) = LinearMap.range (orb2 x) ∧
    Module.finrank ℝ (LinearMap.range (orb2 x)) = 44 ∧
    Module.finrank ℝ ((J × J) ⧸ LinearMap.range (orb2 x)) = 10 := by
  have h3 : Module.finrank ℝ (LinearMap.range (orb2 x)) = 44 := (generic_pair_dims h1).2.1
  have h4 : Module.finrank ℝ (J × J) = 54 := (generic_pair_dims h1).2.2
  have h5 := finrank_common_ker h2
  rw [h4, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h5
  have h6 := (LinearMap.range (orb2 x)).finrank_quotient_add_finrank
  refine ⟨(Submodule.eq_of_le_of_finrank_eq ?_ (by omega)).symm, h3, by omega⟩
  rintro _ ⟨D, rfl⟩
  exact (Submodule.mem_iInf _).2 fun i => dPair_orbit x i D

/-- **Theorem 6.3**, the dimensions for triples: the orbit of a generic triple has a tangent space
of dimension `52`, and the normal space has dimension `81 - 52 = 29`. If the twenty-one words have
independent differentials at the triple, the common kernel of the differentials contains the tangent
space of the orbit with codimension `29 - 21 = 8`: the residue is exactly `8`. -/
theorem triple_dims {x : J × J × J} (h : IsGenericTriple x) :
    Module.finrank ℝ (LinearMap.range (orb3 x)) = 52 ∧
    Module.finrank ℝ ((J × J × J) ⧸ LinearMap.range (orb3 x)) = 29 ∧
    LinearMap.range (orb3 x) ≤ ⨅ i, LinearMap.ker (dTriple x i).toLinearMap ∧
    (LinearIndependent ℝ (dTriple x) →
      Module.finrank ℝ (⨅ i, LinearMap.ker (dTriple x i).toLinearMap : Submodule ℝ (J × J × J)) =
        Module.finrank ℝ (LinearMap.range (orb3 x)) + 8) := by
  have h1 : LinearMap.ker (orb3 x) = ⊥ := (Submodule.eq_bot_iff _).2 fun D hD => by
    have hD' : orb3 x D = 0 := hD
    exact generic_triple_der h (congrArg Prod.fst hD') (congrArg (fun y => y.2.1) hD')
      (congrArg (fun y => y.2.2) hD')
  have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 h1)
  rw [finrank_DerJ] at h2
  have h3 : Module.finrank ℝ (J × J × J) = 81 := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_J]
  have h4 := (LinearMap.range (orb3 x)).finrank_quotient_add_finrank
  refine ⟨h2, by omega, ?_, fun h5 => ?_⟩
  · rintro _ ⟨D, rfl⟩
    exact (Submodule.mem_iInf _).2 fun i => dTriple_orbit x i D
  · have h6 := finrank_common_ker h5
    rw [h3, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at h6
    omega

end AlbertPairChannels
