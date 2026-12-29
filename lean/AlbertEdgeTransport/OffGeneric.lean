/-
Section 6.9 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": the last part of
Proposition 6.20, for generic arguments the exponentials of the two off-structure fields, extended
to `J` by the identity on `ℝ e`, do not belong to `Str₊(J)`.

The idea of the proof is in the header of `OffStructure.lean`. The last theorem is the example for
the sentence on the four classes of operators after Theorem 2.5.
-/
import AlbertEdgeTransport.OffStructure

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### The extension of operators of `V` to `J` -/

section hat

/-- The inclusion of `V`. -/
noncomputable def iV : V →L[ℝ] J := LinearMap.toContinuousLinearMap V.subtype

/-- The projection to `V`. -/
noncomputable def pV : J →L[ℝ] V := LinearMap.toContinuousLinearMap pi0

@[simp] lemma iV_apply (x : V) : iV x = x := rfl

@[simp] lemma pV_apply (x : J) : pV x = pi0 x := rfl

/-- The extension of an operator of `V` by zero on `ℝ e`. -/
noncomputable def ext0 : (V →L[ℝ] V) →L[ℝ] (J →L[ℝ] J) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => iV.comp (A.comp pV)
      map_add' := fun A C => by rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun r A => by
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]; rfl }

lemma ext0_apply (A : V →L[ℝ] V) (y : J) : ext0 A y = (A (pi0 y) : J) := rfl

/-- `y ↦ ⅓ (tr y) e`. -/
noncomputable def scal : J →L[ℝ] J :=
  LinearMap.toContinuousLinearMap (((1 / 3 : ℝ) • tr).smulRight (1 : J))

lemma scal_apply (y : J) : scal y = (tr y / 3) • (1 : J) := by
  change (1 / 3 * tr y) • (1 : J) = _
  congr 1; ring

/-- The extension of an operator of `V` by the identity on `ℝ e`:
`Â y = ⅓ (tr y) e + A (Π_V y)`. -/
noncomputable def hat (A : V →L[ℝ] V) : J →L[ℝ] J := scal + ext0 A

lemma hat_apply (A : V →L[ℝ] V) (y : J) : hat A y = (tr y / 3) • (1 : J) + (A (pi0 y) : J) := by
  rw [← scal_apply]; rfl

lemma hat_one_apply (A : V →L[ℝ] V) : hat A 1 = 1 := by
  rw [hat_apply, tr_one, pi0_one, map_zero, Submodule.coe_zero, add_zero, div_self three_ne_zero,
    one_smul]

lemma hat_coe (A : V →L[ℝ] V) (x : V) : hat A (x : J) = A x := by
  rw [hat_apply, tr_coe, zero_div, zero_smul, zero_add, pi0_coe]

lemma hat_mul (A C : V →L[ℝ] V) : hat (A * C) = hat A * hat C := by
  refine ContinuousLinearMap.ext fun y => ?_
  change hat (A * C) y = hat A (hat C y)
  rw [hat_apply C, map_add, map_smul, hat_one_apply, hat_coe, hat_apply]; rfl

lemma hat_one : hat 1 = 1 := by
  refine ContinuousLinearMap.ext fun y => ?_
  rw [hat_apply, _root_.one_apply_eq_self, _root_.one_apply_eq_self, coe_pi0]; abel

/-- The extension of an exponential is the exponential of the extension by zero. -/
lemma hat_exp (A : V →L[ℝ] V) : hat (exp A) = exp (ext0 A) := by
  refine ContinuousLinearMap.ext fun y => ?_
  have h1 : exp (ext0 A) 1 = 1 := by
    have h : ext0 A 1 = (0 : ℝ) • (1 : J) := by
      rw [ext0_apply, pi0_one, map_zero, zero_smul]; rfl
    rw [exp_eigen h, Real.exp_zero, one_smul]
  have h2 : ∀ x : V, exp (ext0 A) (x : J) = exp A x := fun x =>
    (exp_intertwine iV (fun x => by
      rw [ext0_apply, iV_apply, iV_apply, pi0_coe]) x).symm
  have h3 : y = (tr y / 3) • (1 : J) + (pi0 y : J) := by rw [coe_pi0]; abel
  conv_rhs => rw [h3]
  rw [map_add, map_smul, h1, h2, hat_apply]

/-- An extension by the identity on `ℝ e` that belongs to `Str₊(J)` is an automorphism. -/
lemma hat_mem_F4 {A : V →L[ℝ] V} (h : InStrP (hat A)) : ∃ g : F4, F4.toCLM g = hat A := by
  obtain ⟨g, hg, h1⟩ := h
  have h2 : g 1 = 1 := by
    have h3 := DFunLike.congr_fun h1 (1 : J)
    rw [hat_one_apply] at h3
    exact h3
  exact ⟨⟨g, Str.fix_one hg.1 h2⟩, h1⟩

/-- The extension of an exponential belongs to `Str₊(J)` if and only if it respects the Jordan
product. -/
lemma inStrP_hat_exp (A : V →L[ℝ] V) : InStrP (hat (exp A)) ↔
    ∀ x y, hat (exp A) (x * y) = hat (exp A) x * hat (exp A) y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := hat_mem_F4 h
    intro x y
    rw [← hg]
    exact F4.map_mul g x y
  · intro h
    have h1 : hat (exp A) * hat (exp (-A)) = 1 := by
      rw [← hat_mul, ← hat_one]; exact congrArg hat (expU A).3
    have h2 : hat (exp (-A)) * hat (exp A) = 1 := by
      rw [← hat_mul, ← hat_one]; exact congrArg hat (expU A).4
    let e : J ≃ₗ[ℝ] J := LinearEquiv.ofLinearMap (hat (exp A)).toLinearMap
      (hat (exp (-A))).toLinearMap
      (LinearMap.ext fun x => DFunLike.congr_fun h1 x)
      (LinearMap.ext fun x => DFunLike.congr_fun h2 x)
    exact ⟨e, F4_le_StrP (show e ∈ F4 from h), rfl⟩

end hat

/-! ### Which exponentials belong to `Str₊(J)` -/

/-- For a self-adjoint `A` the extension of `exp A` belongs to `Str₊(J)` only if `A = 0`. -/
theorem hat_selfAdjoint {A : V →L[ℝ] V} (hA : star A = A) : InStrP (hat (exp A)) ↔ A = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := hat_mem_F4 h
    obtain ⟨h1, h2, -⟩ := exp_selfAdjoint hA
    set U := exp A with hU
    -- `exp A` is orthogonal, self-adjoint and positive definite, so it is the identity
    have h3 : ∀ x y : V, ⟪U x, U y⟫ = ⟪x, y⟫ := fun x y => by
      rw [Submodule.coe_inner, ← hat_coe, ← hat_coe, ← hg, Submodule.coe_inner]
      exact F4.inner_map g _ _
    have h4 : ∀ x, U (U x) = x := fun x => ext_inner_right ℝ fun y => by
      have h := star_inner' U (U x) y
      rw [h1] at h
      rw [h, h3]
    have h5 : ∀ x, U x = x := fun x => by
      by_contra hne
      have h6 : U x - x ≠ 0 := sub_ne_zero.2 hne
      have h7 := h2 _ h6
      have h8 : U (U x - x) = -(U x - x) := by rw [map_sub, h4]; abel
      rw [h8, inner_neg_left] at h7
      linarith [real_inner_self_nonneg (x := U x - x)]
    have hAs : A.toLinearMap.IsSymmetric := fun x y => by
      have h := star_inner' A x y
      rw [hA] at h; exact h
    have h6 : ∀ i, A (hAs.eigenvectorBasis rfl i) = 0 := fun i => by
      have e : A (hAs.eigenvectorBasis rfl i) =
          hAs.eigenvalues rfl i • hAs.eigenvectorBasis rfl i := hAs.apply_eigenvectorBasis rfl i
      have h7 := exp_eigen' e
      rw [← hU, h5] at h7
      have h8 : (1 - Real.exp (hAs.eigenvalues rfl i)) • hAs.eigenvectorBasis rfl i = 0 := by
        rw [sub_smul, one_smul, ← h7, sub_self]
      have h9 := (smul_eq_zero.1 h8).resolve_right
        ((hAs.eigenvectorBasis rfl).toBasis.ne_zero i ∘ fun h => by simpa using h)
      have h10 : hAs.eigenvalues rfl i = 0 := by
        rw [← Real.exp_eq_one_iff]; linarith
      rw [e, h10, zero_smul]
    refine ContinuousLinearMap.coe_injective ((hAs.eigenvectorBasis rfl).toBasis.ext fun i => ?_)
    rw [OrthonormalBasis.coe_toBasis]
    exact h6 i
  · rintro rfl
    rw [NormedSpace.exp_zero, hat_one]
    exact inStrP_F4 1

lemma Pr_three_of_der {θ : V ⊗[ℝ] V} {D : DerJ} (h : AO 3 θ = derV D) : Pr 3 θ = 0 := by
  have h1 : Pr 3 θ = -(1 / 3 : ℝ) • adjoint brT D := by
    refine ext_inner_right ℝ fun η => ?_
    induction η with
    | tmul x y =>
      rw [← inner_tensorHom, ← AO_eq, h, real_inner_smul_left, inner_adjoint_brT]; ring
    | add a b ha hb => rw [inner_add_right, ha, hb, inner_add_right]
  have h2 : brT (Pr 3 θ) = 0 := (ker_brT.1.le (Pr_mem_R 3 θ)).2
  have h3 : ⟪Pr 3 θ, Pr 3 θ⟫ = ⟪-(1 / 3 : ℝ) • adjoint brT D, Pr 3 θ⟫ := by rw [← h1]
  rw [← inner_self_eq_zero (𝕜 := ℝ), h3, real_inner_smul_left, LinearMap.adjoint_inner_left, h2,
    inner_zero_right, mul_zero]

/-- A small operator in the summand `273` that is not zero does not have an automorphism as
exponential: there is `r > 0` such that for `‖Ac₂₇₃(θ)‖ < r` (as an operator of `J`, zero on `ℝ e`)
the exponential belongs to `Str₊(J)` only if `Π₂₇₃ θ = 0`. -/
theorem small_273 : ∃ r > 0, ∀ θ : V ⊗[ℝ] V, ‖ext0 (toV (AO 3 θ))‖ < r →
    InStrP (hat (exp (toV (AO 3 θ)))) → Pr 3 θ = 0 := by
  obtain ⟨r, hr, h1⟩ := exists_defect_eq_zero mulC
  refine ⟨r, hr, fun θ hθ h => ?_⟩
  have h2 := h1 _ hθ fun x y => by
    have h3 := (inStrP_hat_exp _).1 h x y
    rw [hat_exp] at h3
    exact h3
  have h4 : ext0 (toV (AO 3 θ)) ∈ derC := mem_derC_iff.2 h2
  have h5 : (ext0 (toV (AO 3 θ))).toLinearMap ∈ DerJ := toC_mem_derC.1 h4
  refine Pr_three_of_der (D := ⟨_, h5⟩) (LinearMap.ext fun x => Subtype.ext ?_)
  rw [coe_derV]
  change _ = ext0 (toV (AO 3 θ)) (x : J)
  rw [ext0_apply, pi0_coe]; rfl

lemma exists_tmul_ne {i : Fin 5} (h : 0 < rk i) : ∃ u v : V, Pr i (u ⊗ₜ v) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : Pr i = 0 := TensorProduct.ext' fun u v => hcon u v
  have h2 := finrank_Pr i
  rw [h1, LinearMap.range_zero, finrank_bot] at h2
  omega

/-! ### Generic arguments -/

section generic

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The complement of the zero set of an analytic function that is not identically zero is open
and dense. -/
lemma dense_ne_zero {F : E → W} (hF : ∀ x, AnalyticAt ℝ F x) (h : ∃ x, F x ≠ 0) :
    IsOpen {x | F x ≠ 0} ∧ Dense {x | F x ≠ 0} := by
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  refine ⟨isOpen_ne_fun hc continuous_const, fun x => ?_⟩
  by_contra hx
  obtain ⟨x0, h0⟩ := h
  have h1 : F =ᶠ[𝓝 x] 0 := by
    have h2 : (closure {x | F x ≠ 0})ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
    filter_upwards [h2] with y hy
    by_contra hne
    exact hy (subset_closure hne)
  exact h0 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Set.univ)
    (fun y _ => hF y) isPreconnected_univ (Set.mem_univ x) h1 (Set.mem_univ x0))

/-- `p ↦ γ Ac_R(Π_R (u ⊗ v))` for `p = (u, v)`, as a bounded operator. -/
noncomputable def offOp (i : Fin 5) (γ : ℝ) (p : V × V) : V →L[ℝ] V := γ • toV (AO i (p.1 ⊗ₜ p.2))

lemma an_offOp (i : Fin 5) (γ : ℝ) (p : V × V) : AnalyticAt ℝ (offOp i γ) p := by
  let T : V ⊗[ℝ] V →ₗ[ℝ] (V →L[ℝ] V) :=
    { toFun := fun θ => γ • toV (AO i θ)
      map_add' := fun θ η => by rw [AO_add, map_add, smul_add]
      map_smul' := fun r θ => by rw [AO_smul, map_smul, smul_comm]; rfl }
  exact (((TensorProduct.mk ℝ V V).compr₂ T).toContinuousBilinearMap.analyticAt_bilinear _).comp₂
    analyticAt_fst analyticAt_snd

lemma an_hat_exp {F : E → V →L[ℝ] V} {x : E} (hF : AnalyticAt ℝ F x) :
    AnalyticAt ℝ (fun y => hat (exp (F y))) x :=
  analyticAt_const.add ((ext0.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp hF))

/-- For a gate `γ ≠ 0`, the pairs `(u, v)` for which the extension of `exp(γ Ac₂₇₃(u ⊗ v))` does not
belong to `Str₊(J)` form an open dense set; and the same for `exp(γ Ac₃₂₄(u ⊗ v))`, which belongs to
`Str₊(J)` if and only if `Π₃₂₄(u ⊗ v) = 0`. -/
theorem generic_off {γ : ℝ} (hγ : γ ≠ 0) :
    (IsOpen {p : V × V | ¬ InStrP (hat (exp (offOp 3 γ p)))} ∧
      Dense {p : V × V | ¬ InStrP (hat (exp (offOp 3 γ p)))}) ∧
    (IsOpen {p : V × V | ¬ InStrP (hat (exp (offOp 4 γ p)))} ∧
      Dense {p : V × V | ¬ InStrP (hat (exp (offOp 4 γ p)))}) ∧
    ∀ p : V × V, InStrP (hat (exp (offOp 4 γ p))) ↔ Pr 4 (p.1 ⊗ₜ p.2) = 0 := by
  have toV_inj : ∀ {A : Module.End ℝ V}, toV A = 0 ↔ A = 0 := fun {A} =>
    ⟨fun h => LinearMap.ext fun x => DFunLike.congr_fun h x, fun h => by rw [h, map_zero]⟩
  have sym : ∀ p : V × V, InStrP (hat (exp (offOp 4 γ p))) ↔ Pr 4 (p.1 ⊗ₜ p.2) = 0 := fun p => by
    have h1 : star (offOp 4 γ p) = offOp 4 γ p := by
      rw [offOp, star_smul, star_trivial, star_toV, AO_adjoint]
      congr 2
      exact one_smul ℝ _
    rw [hat_selfAdjoint h1, offOp, smul_eq_zero, or_iff_right hγ, toV_inj, AO_eq_zero]
  refine ⟨?_, ?_, sym⟩
  · -- the defects of multiplicativity
    let F : J → J → V × V → J := fun x y p =>
      hat (exp (offOp 3 γ p)) (x * y) - hat (exp (offOp 3 γ p)) x * hat (exp (offOp 3 γ p)) y
    have hF : ∀ x y p, AnalyticAt ℝ (F x y) p := fun x y p => by
      have h1 := an_hat_exp (an_offOp 3 γ p)
      have h2 : ∀ z : J, AnalyticAt ℝ (fun p => hat (exp (offOp 3 γ p)) z) p := fun z =>
        an_apply h1 analyticAt_const
      exact (h2 _).sub ((mulC.analyticAt_bilinear _).comp₂ (h2 x) (h2 y))
    have hS : {p : V × V | ¬ InStrP (hat (exp (offOp 3 γ p)))} =
        ⋃ x, ⋃ y, {p | F x y p ≠ 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [inStrP_hat_exp]
      push Not
      exact exists_congr fun x => exists_congr fun y => sub_ne_zero.symm
    -- one of them is not identically zero
    obtain ⟨p0, hp0⟩ : ∃ p : V × V, ¬ InStrP (hat (exp (offOp 3 γ p))) := by
      obtain ⟨u, v, huv⟩ := exists_tmul_ne (i := 3) (by decide)
      obtain ⟨r, hr, h1⟩ := small_273
      set Z := ext0 (toV (AO 3 (u ⊗ₜ v))) with hZ
      have hN : 0 < ‖Z‖ + 1 := by positivity
      set t := r / (‖Z‖ + 1) / 2 with ht
      have ht0 : 0 < t := by positivity
      have e : ∀ s : ℝ, AO 3 ((s • u) ⊗ₜ[ℝ] v) = s • AO 3 (u ⊗ₜ v) := fun s => by
        rw [← TensorProduct.smul_tmul', AO_smul]
      refine ⟨((γ⁻¹ * t) • u, v), fun h => huv ?_⟩
      have h2 : offOp 3 γ ((γ⁻¹ * t) • u, v) = toV (AO 3 ((t • u) ⊗ₜ v)) := by
        rw [offOp, e, e, map_smul, map_smul, smul_smul, mul_inv_cancel_left₀ hγ]
      rw [h2] at h
      have h3 := h1 _ (by
        rw [e, map_smul, map_smul, norm_smul, Real.norm_of_nonneg ht0.le, ← hZ, ht]
        have h4 : r / (‖Z‖ + 1) * ‖Z‖ ≤ r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hN]
          nlinarith [norm_nonneg Z]
        nlinarith [norm_nonneg Z]) h
      rw [← TensorProduct.smul_tmul', map_smul] at h3
      exact (smul_eq_zero.1 h3).resolve_left ht0.ne'
    have hp1 : p0 ∈ ⋃ x, ⋃ y, {p | F x y p ≠ 0} := by rw [← hS]; exact hp0
    simp only [Set.mem_iUnion] at hp1
    obtain ⟨x, y, hxy⟩ := hp1
    rw [hS]
    constructor
    · exact isOpen_iUnion fun x => isOpen_iUnion fun y =>
        isOpen_ne_fun (continuous_iff_continuousAt.2 fun p => (hF x y p).continuousAt)
          continuous_const
    · exact (dense_ne_zero (hF x y) ⟨p0, hxy⟩).2.mono
        (Set.subset_iUnion_of_subset x (Set.subset_iUnion_of_subset y subset_rfl))
  · obtain ⟨u, v, huv⟩ := exists_tmul_ne (i := 4) (by decide)
    have h1 := dense_ne_zero (an_offOp 4 γ) ⟨(u, v), by
      rw [offOp, Ne, smul_eq_zero, or_iff_right hγ, toV_inj, AO_eq_zero]; exact huv⟩
    have h2 : {p : V × V | ¬ InStrP (hat (exp (offOp 4 γ p)))} = {p | offOp 4 γ p ≠ 0} := by
      ext p
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sym, offOp, Ne, smul_eq_zero, or_iff_right hγ,
        toV_inj, AO_eq_zero]
    rw [h2]
    exact h1

end generic

/-- **Proposition 6.20**, the last claim. For gates `γ₂₇₃ ≠ 0` and `γ₃₂₄ ≠ 0` there is an open dense
set `G` of pairs `(u, v)` in `V × V` such that for `q, k` in `Ω` with `(Π_V log q, Π_V log k)` in
`G` neither `exp(γ₂₇₃ K₂₇₃(q, k))` nor `exp(γ₃₂₄ S₃₂₄(q, k))`, extended to `J` by the identity on
`ℝ e`, belongs to `Str₊(J)`. Every pair `(u, v)` comes from a pair in `Ω`, for example from
`(exp_J u, exp_J v)`. -/
theorem generic_off_structure {γ₁ γ₂ : ℝ} (h1 : γ₁ ≠ 0) (h2 : γ₂ ≠ 0) :
    ∃ G : Set (V × V), IsOpen G ∧ Dense G ∧
      (∀ q ∈ Om, ∀ k ∈ Om, (lg q, lg k) ∈ G →
        ¬ InStrP (hat (exp (γ₁ • toV (K273 q k)))) ∧ ¬ InStrP (hat (exp (γ₂ • toV (S324 q k))))) ∧
      ∀ u v : V, ∃ q ∈ Om, ∃ k ∈ Om, lg q = u ∧ lg k = v := by
  obtain ⟨⟨o1, d1⟩, -, -⟩ := generic_off h1
  obtain ⟨-, ⟨o2, d2⟩, -⟩ := generic_off h2
  refine ⟨_, o1.inter o2, d1.inter_of_isOpen_left d2 o1, fun q _ k _ h => h, fun u v =>
    ⟨expJ u, expJ_mem _, expJ v, expJ_mem _, ?_, ?_⟩⟩ <;> rw [lg, logJ_expJ, pi0_coe]

/-! ### An operator outside the structure group -/

/-- **Section 2.2**, the last sentence after Theorem 2.5: an operator outside `±Str₊(J)` can still
fix `e` and preserve the trace form. The example is `1` on `ℝ e` and `-1` on `V`. -/
theorem outside_structure_group : ∃ A : J →L[ℝ] J, A 1 = 1 ∧ (∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫) ∧
    ¬ InStrP A ∧ ¬ InStrP (-A) := by
  have ha : ∀ y : J, hat (-1) y = (2 * (tr y / 3)) • (1 : J) - y := fun y => by
    rw [hat_apply]
    change _ + ((-(pi0 y) : V) : J) = _
    rw [Submodule.coe_neg, coe_pi0]
    module
  refine ⟨hat (-1), hat_one_apply _, fun x y => ?_, fun h => ?_, fun ⟨g, hg, h⟩ => ?_⟩
  · rw [ha, ha]
    have h1 : ⟪(1 : J), 1⟫ = 3 := by rw [inner_one_right, tr_one]
    have h2 : ⟪(1 : J), y⟫ = tr y := by rw [real_inner_comm, inner_one_right]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h2,
      inner_one_right, RCLike.conj_to_real]
    ring
  · obtain ⟨g, hg⟩ := hat_mem_F4 h
    have h1 : ∀ y, g y = (2 * (tr y / 3)) • (1 : J) - y := fun y => by
      rw [← ha, ← hg]; rfl
    have h2 := F4.map_mul g (diag ![1, -1, 0]) (diag ![1, -1, 0])
    rw [h1, h1, diag_mul_diag] at h2
    have h3 := congrArg (fun x : J => x.dg 0) h2
    simp [tr_diag, Fin.sum_univ_three, diag_mul_diag] at h3
    norm_num at h3
  · have h1 : g 1 = -1 := by
      have h2 := DFunLike.congr_fun h (1 : J)
      rw [_root_.neg_apply, hat_one_apply] at h2
      exact h2
    have h2 := tr_pos ((hg.2 1).2 one_mem_Om)
    rw [h1, map_neg, tr_one] at h2
    norm_num at h2

end AlbertEdgeTransport
