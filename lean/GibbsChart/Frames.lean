/-
"Softmax Beyond the Simplex", Section 7: the automorphisms of `ℝⁿ` (Corollary 7.2), the frame
tangents (Theorem 7.3), frameless carriers (Theorem 7.4) and extreme points (Proposition 7.5).

The space of ordered frames is not given a manifold structure. Its tangent space at a frame `F` is
the set `frameVel F` of the velocities of curves of frames through `F` that are differentiable at
`0`; Theorem 7.3 says that this set is a linear space isomorphic to the direct sum of the blocks
`J_ij`. In the same way the tangent space of the set of primitive idempotents at `c` is the set
`primVel c`. The statement on the simple-spectrum locus is proved in the form that the frame and
the ordered eigenvalues are real-analytic functions of the element.
-/
import GibbsChart.Dimension
import GibbsChart.Softmax
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Projection

namespace GibbsChart

open scoped InnerProductSpace Topology
open Finset Module

/-! ### Corollary 7.2 -/

section perm
variable {ι : Type*} [Fintype ι]

/-- The automorphism of `ℝⁿ` that permutes the coordinates. -/
noncomputable def permAut (s : Equiv.Perm ι) : JAut (EuclideanSpace ℝ ι) :=
  ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s).toLinearEquiv, fun x y => by ext i; rfl⟩

@[simp] lemma permAut_apply (s : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    (permAut s).1 x i = x (s.symm i) := rfl

lemma permAut_c [DecidableEq ι] (s : Equiv.Perm ι) (i : ι) :
    (permAut s).1 ((stdFrame (ι := ι)).c i) = (stdFrame (ι := ι)).c (s i) := by
  ext j
  rw [permAut_apply, stdFrame_c_apply, stdFrame_c_apply]
  simp only [Equiv.symm_apply_eq]

/-- The permutation action as a homomorphism. -/
noncomputable def permHom : Equiv.Perm ι →* JAut (EuclideanSpace ℝ ι) where
  toFun := permAut
  map_one' := by ext x i; rfl
  map_mul' s t := by ext x i; rfl

lemma permHom_bijective : Function.Bijective (permHom (ι := ι)) := by
  classical
  constructor
  · intro s t h
    have h : permAut s = permAut t := h
    ext i
    have h1 := permAut_c s i
    rw [h, permAut_c] at h1
    by_contra hne
    have h2 := congrArg (fun x : EuclideanSpace ℝ ι => x (t i)) h1
    simp only [stdFrame_c_apply, ite_true] at h2
    rw [ite_eq_right (Ne.symm hne)] at h2
    exact one_ne_zero h2
  · intro g
    have h1 : ∀ i, ∃ j, g.1 ((stdFrame (ι := ι)).c i) = (stdFrame (ι := ι)).c j := fun i =>
      eucl_isPrim.1 (g.map_prim (stdFrame.prim i))
    choose s hs using h1
    have hinj : Function.Injective s := fun i j h => by
      by_contra hne
      have h2 : (stdFrame (ι := ι)).c i = stdFrame.c j := g.1.injective (by rw [hs, hs, h])
      have h3 := congrArg (fun x : EuclideanSpace ℝ ι => x i) h2
      simp only [stdFrame_c_apply, ite_true] at h3
      rw [ite_eq_right hne] at h3; exact one_ne_zero h3
    refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj), ?_⟩
    refine Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.ext fun x => ?_))
    change (permAut _).1 x = g.1 x
    rw [← stdFrame_diag x, Frame.diag_def, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, permAut_c, hs]; rfl

/-- Corollary 7.2: `Aut(ℝⁿ) = S_n`. The permutation `s` acts by `(s x)_i = x_{s⁻¹ i}`. -/
noncomputable def permEquivAut : Equiv.Perm ι ≃* JAut (EuclideanSpace ℝ ι) :=
  MulEquiv.ofBijective permHom permHom_bijective

lemma permEquivAut_apply (s : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    (permEquivAut s).1 x i = x (s.symm i) := rfl

/-- Corollary 7.2: softmax commutes with permutations of the coordinates. -/
theorem softmax_perm [Nonempty ι] (s : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) :
    softmax ((permAut s).1 x) = (permAut s).1 (softmax x) := by
  rw [← gibbs_eq_softmax, ← gibbs_eq_softmax, gibbs_equivariant]

end perm

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {ι : Type*} [Fintype ι]

/-! ### Theorem 7.3: the tangent computation -/

/-- The velocities at `F` of the curves of ordered frames through `F`. -/
def frameVel (F : Frame J ι) : Set (ι → J) :=
  {v | ∃ γ : ℝ → Frame J ι, γ 0 = F ∧ ∀ i, HasDerivAt (fun t => (γ t).c i) (v i) 0}

variable [LinearOrder ι]

/-- The derivation `D_z = ∑_{i<j} 4 [L_{z_ij}, L_{c_i}]`. -/
noncomputable def Frame.tanDer (F : Frame J ι) (z : F.Blocks) : J →ₗ[ℝ] J :=
  ∑ p : Pair ι, frameDer (z p : J) (F.c p.1.1)

omit [FiniteDimensional ℝ J] in
lemma Frame.tanDer_mem (F : Frame J ι) (z : F.Blocks) : F.tanDer z ∈ Der J :=
  Submodule.sum_mem _ fun _ _ => frameDer_mem _ _

/-- The frame tangent `u_k = ∑_{j>k} z_kj - ∑_{i<k} z_ik` of the element `z` of `⨁_{i<j} J_ij`. -/
noncomputable def Frame.tangent (F : Frame J ι) : F.Blocks →ₗ[ℝ] (ι → J) where
  toFun z k := ∑ p : Pair ι,
    ((if k = p.1.1 then (1 : ℝ) else 0) - if k = p.1.2 then 1 else 0) • (z p : J)
  map_add' z w := by
    funext k; simp only [Pi.add_apply, Submodule.coe_add, smul_add, sum_add_distrib]
  map_smul' t z := by
    funext k
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun p _ => smul_comm _ _ _

omit [FiniteDimensional ℝ J] in
/-- `D_z c_k` is the `k`-th component of the frame tangent of `z`. -/
lemma Frame.tanDer_c (F : Frame J ι) (z : F.Blocks) (k : ι) :
    F.tanDer z (F.c k) = F.tangent z k := by
  rw [Frame.tanDer, LinearMap.sum_apply]
  exact sum_congr rfl fun p _ => F.frameDer_c p.ne (z p).2 k

omit [FiniteDimensional ℝ J] in
/-- `D_z (∑ a_k c_k) = ∑_{i<j} (a_i - a_j) z_ij`. -/
lemma Frame.tanDer_diag (F : Frame J ι) (z : F.Blocks) (a : ι → ℝ) :
    F.tanDer z (F.diag a) = ∑ p : Pair ι, (a p.1.1 - a p.1.2) • (z p : J) := by
  rw [Frame.tanDer, LinearMap.sum_apply]
  exact sum_congr rfl fun p _ => F.frameDer_diag p.ne (z p).2 a

omit [FiniteDimensional ℝ J] [LinearOrder ι] in
/-- The component of a frame tangent in the direction `c_k` lies in `V_{1/2}(c_k)`; in terms of a
curve, `2 c_i ∘ u_i = u_i` and `c_i ∘ u_j + c_j ∘ u_i = 0`. -/
lemma frameVel_relations [FiniteDimensional ℝ J] {F : Frame J ι} {v : ι → J} (h : v ∈ frameVel F) :
    (∀ i, F.c i ∘ⱼ v i = (1 / 2 : ℝ) • v i) ∧
      ∀ i j, i ≠ j → F.c i ∘ⱼ v j + F.c j ∘ⱼ v i = 0 := by
  obtain ⟨γ, rfl, hγ⟩ := h
  constructor
  · intro i
    have h1 := (hγ i).jmul (hγ i)
    simp only [Frame.sq] at h1
    have h2 := h1.unique (hγ i)
    rw [jcomm (v i)] at h2
    linear_combination (norm := module) (1 / 2 : ℝ) • h2
  · intro i j hij
    have h1 := (hγ i).jmul (hγ j)
    simp only [(γ _).orth i j hij] at h1
    have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (0 : J))
    rw [jcomm (v i)] at h2
    rw [add_comm]; exact h2

variable [TraceForm J]

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma Frame.tangent_injective (F : Frame J ι) : Function.Injective F.tangent := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => funext fun p => Subtype.ext ?_
  have h1 := congrArg (F.proj p.1.1 p.1.2) (congrFun hz p.1.1)
  rw [← F.tanDer_c, Frame.tanDer, LinearMap.sum_apply, map_sum, sum_eq_single p, Pi.zero_apply,
    map_zero] at h1
  · rw [F.frameDer_c p.ne (z p).2, map_smul, F.proj_of_mem (z p).2] at h1
    simpa [p.ne] using h1
  · intro q _ hq
    rw [F.frameDer_c q.ne (z q).2, map_smul, F.proj_blk hq.symm (z q).2, smul_zero]
  · simp

/-- Theorem 7.3: the velocities of curves of frames through `F` are exactly the frame tangents, so
the tangent space is `⨁_{i<j} J_ij`; every tangent is the velocity of `t ↦ exp(t D_z) c`. -/
theorem frameVel_eq (F : Frame J ι) :
    frameVel F = LinearMap.range F.tangent ∧
      ∀ z : F.Blocks, ∀ k, HasDerivAt
        (fun t => (F.map (expGroup (F.tanDer_mem z) t)).c k) (F.tangent z k) 0 := by
  have hcurve : ∀ z : F.Blocks, ∀ k, HasDerivAt
      (fun t => (F.map (expGroup (F.tanDer_mem z) t)).c k) (F.tangent z k) 0 := fun z k => by
    have := hasDerivAt_opExp_zero (F.tanDer z) (F.c k)
    rw [F.tanDer_c] at this
    exact this
  refine ⟨Set.Subset.antisymm (fun v hv => ?_) ?_, hcurve⟩
  · obtain ⟨h1, h2⟩ := frameVel_relations hv
    refine ⟨fun p => ⟨F.proj p.1.1 p.1.2 (v p.1.1), F.proj_mem p.ne _⟩, funext fun k => ?_⟩
    -- the blocks of `v_k` away from `k` vanish, and the `ij` blocks of `v_i`, `v_j` are opposite
    have hopp : ∀ i j, i ≠ j → F.proj i j (v i) = -F.proj i j (v j) := fun i j hij => by
      have e1 : F.proj i j (v i) = (2 : ℝ) • (F.c j ∘ⱼ v i) := by
        rw [F.proj_comm, F.proj_apply, h1, map_smul, smul_smul]; norm_num
      have e2 : F.proj i j (v j) = (2 : ℝ) • (F.c i ∘ⱼ v j) := by
        rw [F.proj_apply, h1, map_smul, smul_smul]; norm_num
      rw [e1, e2]
      linear_combination (norm := module) (2 : ℝ) • h2 i j hij
    have hfar : ∀ p : Pair ι, k ≠ p.1.1 → k ≠ p.1.2 → F.proj p.1.1 p.1.2 (v k) = 0 :=
      fun p hi hj => by
        have e1 : v k = (2 : ℝ) • (F.c k ∘ⱼ v k) := by rw [h1]; module
        rw [e1, map_smul, F.proj_apply, F.c_comm _ k, F.c_comm _ k]
        have e2 := F.c_mul_blk_eq_zero p.ne hi hj (F.proj_mem p.ne (v k))
        rw [F.proj_apply, map_smul] at e2
        rw [e2, smul_zero]
    have hdiag : ∀ i, ⟪v k, F.c i⟫_ℝ = 0 := fun i => by
      have e1 : ⟪v k, F.c i⟫_ℝ = 2 * ⟪v k, F.c k ∘ⱼ F.c i⟫_ℝ := by
        rw [← inner_L, h1, inner_smul_left]; simp
      rcases eq_or_ne k i with rfl | hki
      · rw [F.sq] at e1; linarith
      · rw [F.orth k i hki, inner_zero_right, mul_zero] at e1; exact e1
    conv_rhs => rw [F.decomp (v k)]
    simp only [hdiag, zero_smul, sum_const_zero, zero_add]
    refine sum_congr rfl fun p _ => ?_
    change _ • F.proj p.1.1 p.1.2 (v p.1.1) = _
    by_cases hi : k = p.1.1
    · rw [ite_eq_left hi, ite_eq_right (fun h => p.ne (hi.symm.trans h)), ← hi]; simp
    · by_cases hj : k = p.1.2
      · rw [ite_eq_right hi, ite_eq_left hj, hopp _ _ p.ne, ← hj]; simp
      · rw [ite_eq_right hi, ite_eq_right hj, hfar p hi hj]; simp
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, Frame.ext fun k => by simp, hcurve z⟩

/-- Theorem 7.3: the dimension of the frame tangent is `∑_{i<j} d_ij = dim J - r`, the same at every
frame. -/
theorem finrank_frameVel (F : Frame J ι) :
    finrank ℝ (LinearMap.range F.tangent) = ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) ∧
      finrank ℝ (LinearMap.range F.tangent) = finrank ℝ J - rank J := by
  rw [LinearMap.finrank_range_of_inj F.tangent_injective, F.finrank_blocks, card_eq_rank F]
  refine ⟨?_, rfl⟩
  rw [← card_eq_rank F, F.finrank_eq, Nat.add_sub_cancel_left]

omit [LinearOrder ι] in
/-- In a frame-transitive algebra all blocks have the same dimension. -/
lemma FrameTransitive.finrank_blk (h : FrameTransitive J) (F : Frame J ι) {i j k l : ι}
    (hij : i ≠ j) (hkl : k ≠ l) :
    finrank ℝ (F.blk i j) = finrank ℝ (F.blk k l) :=
  F.finrank_blk_eq (fun s => by
    obtain ⟨g, hg⟩ := h.exists_map F (F.reindex s)
    exact ⟨g, fun i => by rw [← F.map_c, hg]; rfl⟩) hij hkl

/-- Theorem 7.3: for a frame-transitive algebra the space of frames is a single orbit, and its
dimension is `r (r - 1) / 2 · d`. -/
theorem finrank_frameVel_transitive (h : FrameTransitive J) (F : Frame J ι) {k l : ι}
    (hkl : k ≠ l) : (∀ G : Frame J ι, ∃ g : JAut J, F.map g = G) ∧
      finrank ℝ (LinearMap.range F.tangent) = (rank J).choose 2 * finrank ℝ (F.blk k l) := by
  refine ⟨h.exists_map F, ?_⟩
  rw [(finrank_frameVel F).1, sum_congr rfl fun p _ => h.finrank_blk F p.ne hkl, sum_const,
    smul_eq_mul, card_univ, card_pair, card_eq_rank F]

/-! ### Theorem 7.3: the simple-spectrum locus -/

omit [LinearOrder ι] [Fintype ι] in
/-- Theorem 7.3: `(λ, c) ↦ ∑ λ_k c_k` is a bijection from the pairs of a strictly decreasing `λ` and
a frame onto the set of elements with `r` distinct eigenvalues. -/
theorem simple_spectrum_bijOn :
    Set.BijOn (fun q : (Fin (rank J) → ℝ) × Frame J (Fin (rank J)) => q.2.diag q.1)
      {q | StrictAnti q.1} {x : J | (spec x).Nodup} := by
  refine ⟨fun q hq => ?_, fun q hq q' hq' h => ?_, fun x hx => ?_⟩
  · change (spec (q.2.diag q.1)).Nodup
    rw [spec_diag]
    exact (Multiset.nodup_map_iff_of_injective (StrictAnti.injective hq)).2 (univ : Finset _).nodup
  · obtain ⟨h1, h2⟩ := frame_unique_strictAnti hq hq' h
    exact Prod.ext h1 h2
  · obtain ⟨F, a, ha, rfl⟩ := exists_frame_antitone x
    refine ⟨(a, F), ha.strictAnti_of_injective fun i j hij => ?_, rfl⟩
    have hx : (spec (F.diag a)).Nodup := hx
    rw [spec_diag] at hx
    exact Multiset.inj_on_of_nodup_map hx i (mem_univ i) j (mem_univ j) hij

/-- The differential of `(λ, c) ↦ ∑ λ_k c_k` in the coordinates of a frame tangent. -/
noncomputable def Frame.evalVel (F : Frame J ι) (a : ι → ℝ) : ((ι → ℝ) × F.Blocks) →ₗ[ℝ] J where
  toFun q := F.diag q.1 + ∑ p : Pair ι, (a p.1.1 - a p.1.2) • (q.2 p : J)
  map_add' q q' := by
    simp only [Prod.fst_add, Prod.snd_add, F.diag_add, Pi.add_apply, Submodule.coe_add, smul_add,
      sum_add_distrib]
    abel
  map_smul' t q := by
    simp only [Prod.smul_fst, Prod.smul_snd, F.diag_smul, Pi.smul_apply, Submodule.coe_smul,
      smul_add, RingHom.id_apply, smul_sum]
    congr 1
    exact sum_congr rfl fun p _ => smul_comm _ _ _

lemma Frame.evalVel_injective (F : Frame J ι) {a : ι → ℝ} (ha : Function.Injective a) :
    Function.Injective (F.evalVel a) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  have h1 : F.coord (q.1, fun p => (a p.1.1 - a p.1.2) • q.2 p) = 0 := hq
  rw [LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at h1
  refine Prod.ext h1.1 (funext fun p => ?_)
  have h2 := congrFun h1.2 p
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun h => p.ne (ha h))

omit [TraceForm J] in
omit [FiniteDimensional ℝ J] in
/-- Theorem 7.3, the chart: along a curve `(λ(t), c(t))` with velocity `(λ', z)` the element
`∑ λ_k c_k` has velocity `∑ λ'_k c_k + ∑_{i<j} (λ_i - λ_j) z_ij`. -/
theorem hasDerivAt_eval {a : ι → ℝ} {F : Frame J ι} {lam : ℝ → ι → ℝ} {γ : ℝ → Frame J ι}
    {lam' : ι → ℝ} {z : F.Blocks} (h0 : lam 0 = a) (hγ : γ 0 = F) (hl : HasDerivAt lam lam' 0)
    (hz : ∀ k, HasDerivAt (fun t => (γ t).c k) (F.tangent z k) 0) :
    HasDerivAt (fun t => (γ t).diag (lam t)) (F.evalVel a (lam', z)) 0 := by
  have h1 : HasDerivAt (fun t => ∑ k, lam t k • (γ t).c k)
      (∑ k, (lam 0 k • F.tangent z k + lam' k • (γ 0).c k)) 0 :=
    HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pi.1 hl k).smul (hz k))
  refine h1.congr_deriv ?_
  rw [sum_add_distrib, h0, hγ, add_comm]
  change _ = F.diag lam' + ∑ p : Pair ι, (a p.1.1 - a p.1.2) • (z p : J)
  rw [← F.tanDer_diag, F.diag_def a, map_sum]
  simp only [map_smul, F.tanDer_c]; rfl

/-- The sum of the frame curves of all pairs, as a function of the tangent: the map
`(λ, z) ↦ exp(D_z) (∑ λ_k c_k)`. -/
noncomputable def Frame.expChart (F : Frame J ι) (q : (ι → ℝ) × F.Blocks) : J :=
  opExp (F.tanDer q.2) (F.diag q.1)

/-- `z ↦ D_z` as a linear map. -/
noncomputable def Frame.tanDerL (F : Frame J ι) : F.Blocks →ₗ[ℝ] (J →L[ℝ] J) where
  toFun z := clm (F.tanDer z)
  map_add' z w := by
    ext x
    simp only [clm_apply, Frame.tanDer, LinearMap.sum_apply, frameDer_apply, _root_.add_apply,
      Pi.add_apply, Submodule.coe_add, map_add, LinearMap.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by module
  map_smul' t z := by
    ext x
    simp only [clm_apply, Frame.tanDer, LinearMap.sum_apply, frameDer_apply, _root_.smul_apply,
      Pi.smul_apply, Submodule.coe_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply,
      smul_sum]
    exact sum_congr rfl fun p _ => by module

/-- `λ ↦ ∑ λ_k c_k` as a linear map. -/
noncomputable def Frame.diagL (F : Frame J ι) : (ι → ℝ) →ₗ[ℝ] J where
  toFun := F.diag
  map_add' := F.diag_add
  map_smul' := F.diag_smul

omit [TraceForm J] in
lemma Frame.analyticAt_opExp_tanDer (F : Frame J ι) (z : F.Blocks) :
    AnalyticAt ℝ (fun z : F.Blocks => (NormedSpace.exp (clm (F.tanDer z)) : J →L[ℝ] J)) z := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  exact AnalyticAt.comp (g := NormedSpace.exp) (f := fun z : F.Blocks => clm (F.tanDer z))
    (NormedSpace.exp_analytic (𝕂 := ℝ) (clm (F.tanDer z)))
    ((LinearMap.toContinuousLinearMap F.tanDerL).analyticAt z)

omit [TraceForm J] in
lemma Frame.analyticAt_expChart (F : Frame J ι) (q : (ι → ℝ) × F.Blocks) :
    AnalyticAt ℝ F.expChart q := by
  have h1 : AnalyticAt ℝ (fun q : (ι → ℝ) × F.Blocks =>
      (NormedSpace.exp (clm (F.tanDer q.2)) : J →L[ℝ] J)) q :=
    AnalyticAt.comp (f := fun q : (ι → ℝ) × F.Blocks => q.2) (F.analyticAt_opExp_tanDer q.2)
      analyticAt_snd
  have h2 : AnalyticAt ℝ (fun q : (ι → ℝ) × F.Blocks => F.diag q.1) q :=
    AnalyticAt.comp (f := fun q : (ι → ℝ) × F.Blocks => q.1)
      ((LinearMap.toContinuousLinearMap F.diagL).analyticAt q.1) analyticAt_fst
  have h3 := (ContinuousLinearMap.analyticAt_bilinear (.id ℝ (J →L[ℝ] J))
    (NormedSpace.exp (clm (F.tanDer q.2)), F.diag q.1))
  exact AnalyticAt.comp (f := fun q : (ι → ℝ) × F.Blocks =>
    ((NormedSpace.exp (clm (F.tanDer q.2)) : J →L[ℝ] J), F.diag q.1)) h3 (h1.prod h2)

omit [TraceForm J] in
lemma Frame.fderiv_expChart (F : Frame J ι) (a : ι → ℝ) :
    (fderiv ℝ F.expChart (a, 0)).toLinearMap = F.evalVel a := by
  refine LinearMap.ext fun q => ?_
  have h1 : HasFDerivAt F.expChart (fderiv ℝ F.expChart (a, 0)) (a, 0) :=
    (F.analyticAt_expChart _).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => a + t • q.1) q.1 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const q.1).const_add a
    rwa [one_smul] at h
  have h2 : HasDerivAt (fun t : ℝ => ((a + t • q.1, t • q.2) : (ι → ℝ) × F.Blocks)) q 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const q.2
    rw [one_smul] at h
    exact hl.prodMk h
  have h0 : ((a + (0 : ℝ) • q.1, (0 : ℝ) • q.2) : (ι → ℝ) × F.Blocks) = (a, 0) := by simp
  have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h0]; exact h1) h2
  have h4 := hasDerivAt_eval (a := a) (F := F) (lam := fun t : ℝ => a + t • q.1)
    (γ := fun t => F.map (expGroup (F.tanDer_mem q.2) t)) (z := q.2) (by simp)
    (Frame.ext fun k => by simp) hl fun k => by
      have := hasDerivAt_opExp_zero (F.tanDer q.2) (F.c k)
      rw [F.tanDer_c] at this; exact this
  refine h3.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  change opExp (F.tanDer (t • q.2)) (F.diag (a + t • q.1)) = _
  change _ = (F.map (expGroup (F.tanDer_mem q.2) t)).diag (a + t • q.1)
  have h5 : F.tanDer (t • q.2) = t • F.tanDer q.2 := by
    have := F.tanDerL.map_smul t q.2
    exact LinearMap.ext fun x => DFunLike.congr_fun this x
  rw [F.map_diag, expGroup_apply, h5]

/-- Theorem 7.3: on the simple-spectrum locus the ordered eigenvalues and the frame are
real-analytic functions of the element. For `x₀ = ∑ a_k c_k` with `a` strictly decreasing there are
functions `lam`, `c`, analytic at `x₀`, such that for `x` near `x₀` the family `c(x)` is a frame,
`lam(x)` is strictly decreasing and `x = ∑ lam_k(x) c_k(x)`. With `simple_spectrum_bijOn`, which
says that `lam(x)` and `c(x)` are unique, the evaluation map is a diffeomorphism onto the
locus, which is open. -/
theorem simple_spectrum_analytic {n : ℕ} (F : Frame J (Fin n)) {a : Fin n → ℝ}
    (ha : StrictAnti a) :
    ∃ (lam : J → Fin n → ℝ) (c : J → Fin n → J),
      AnalyticAt ℝ lam (F.diag a) ∧ AnalyticAt ℝ c (F.diag a) ∧
      lam (F.diag a) = a ∧ c (F.diag a) = F.c ∧
      ∀ᶠ x in 𝓝 (F.diag a), StrictAnti (lam x) ∧
        ∃ G : Frame J (Fin n), G.c = c x ∧ x = G.diag (lam x) := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have hinj := F.evalVel_injective ha.injective
  have hdim : finrank ℝ ((Fin n → ℝ) × F.Blocks) = finrank ℝ J := F.coord.finrank_eq
  let u : ((Fin n → ℝ) × F.Blocks) ≃L[ℝ] J :=
    (LinearEquiv.ofInjectiveOfFinrankEq (F.evalVel a) hinj hdim).toContinuousLinearEquiv
  have hu : fderiv ℝ F.expChart (a, 0) = (u : _ →L[ℝ] J) := by
    refine ContinuousLinearMap.coe_inj.1 ((F.fderiv_expChart a).trans ?_)
    ext q <;> rfl
  have h1 : HasStrictFDerivAt F.expChart (u : _ →L[ℝ] J) (a, 0) := by
    rw [← hu]; exact (F.analyticAt_expChart _).hasStrictFDerivAt
  let f := h1.toOpenPartialHomeomorph F.expChart
  have hfx : ((a, 0) : (Fin n → ℝ) × F.Blocks) ∈ f.source :=
    h1.mem_toOpenPartialHomeomorph_source
  have hf : ∀ q, f q = F.expChart q := fun _ => rfl
  have h0 : F.expChart (a, 0) = F.diag a := by
    have : F.tanDer 0 = 0 := by
      have := F.tanDerL.map_zero
      exact LinearMap.ext fun x => DFunLike.congr_fun this x
    change opExp (F.tanDer 0) (F.diag a) = _
    rw [this, opExp_zero]; rfl
  have h2 : AnalyticAt ℝ f.symm (F.diag a) := by
    rw [← h0]; exact f.analyticAt_symm' hfx (F.analyticAt_expChart _) hu
  have h3 : f.symm (F.diag a) = (a, 0) := by rw [← h0]; exact f.left_inv hfx
  refine ⟨fun x => (f.symm x).1, fun x k => opExp (F.tanDer (f.symm x).2) (F.c k),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact AnalyticAt.comp (g := Prod.fst) (f := f.symm) analyticAt_fst h2
  · refine AnalyticAt.pi fun k => ?_
    have h4 : AnalyticAt ℝ (fun x => (NormedSpace.exp (clm (F.tanDer (f.symm x).2)) : J →L[ℝ] J))
        (F.diag a) :=
      AnalyticAt.comp (f := fun x => (f.symm x).2) (F.analyticAt_opExp_tanDer _)
        (AnalyticAt.comp (g := Prod.snd) (f := f.symm) analyticAt_snd h2)
    exact AnalyticAt.comp (g := fun A : J →L[ℝ] J => A (F.c k))
      ((ContinuousLinearMap.apply ℝ J (F.c k)).analyticAt _) h4
  · exact congrArg Prod.fst h3
  · funext k
    change opExp (F.tanDer (f.symm (F.diag a)).2) (F.c k) = _
    rw [h3]
    have : F.tanDer 0 = 0 := by
      have := F.tanDerL.map_zero
      exact LinearMap.ext fun x => DFunLike.congr_fun this x
    change opExp (F.tanDer 0) (F.c k) = _
    rw [this, opExp_zero]; rfl
  · have h5 : ∀ᶠ x in 𝓝 (F.diag a), x ∈ f.target := by
      rw [← h0]; exact f.open_target.mem_nhds (f.map_source hfx)
    have h6 : ∀ᶠ x in 𝓝 (F.diag a), StrictAnti (f.symm x).1 := by
      have hc : ContinuousAt (fun x => (f.symm x).1) (F.diag a) :=
        (AnalyticAt.comp (g := Prod.fst) (f := f.symm) analyticAt_fst h2).continuousAt
      have hopen : IsOpen {b : Fin n → ℝ | StrictAnti b} := by
        simp only [StrictAnti, Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
          isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i)
      refine hc.eventually (hopen.mem_nhds ?_)
      change StrictAnti (f.symm (F.diag a)).1
      rw [h3]; exact ha
    filter_upwards [h5, h6] with x hx hx'
    refine ⟨hx', F.map (expDer (F.tanDer_mem (f.symm x).2)), rfl, ?_⟩
    rw [F.map_diag]
    exact (f.right_inv hx).symm

variable (J) in
/-- Theorem 7.3: the dimension of the trace-one hyperplane, which contains the open state space as a
relatively open subset, is `dim J - 1 = (r - 1) + (dim J - r)`. -/
theorem finrank_J0 [Nontrivial J] : finrank ℝ (J0 J) = finrank ℝ J - 1 ∧
    finrank ℝ J - 1 = (rank J - 1) + (finrank ℝ J - rank J) ∧ rank J ≤ finrank ℝ J := by
  have h1 := (trL J).finrank_range_add_finrank_ker
  have h2 : LinearMap.range (trL J) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t => ⟨(t / rank J) • e, ?_⟩
    have h : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
    change tr _ = t
    rw [tr_smul, tr_e]; field_simp
  rw [h2, finrank_top, finrank_self] at h1
  obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
  have h3 := F.finrank_eq
  rw [Fintype.card_fin] at h3
  have h4 : 0 < rank J := rank_pos
  have h5 : finrank ℝ (LinearMap.ker (trL J)) = finrank ℝ (J0 J) := rfl
  omega

end GibbsChart
