/-
"Softmax Beyond the Simplex", Section 7: frameless carriers (Theorem 7.4) and the extreme points of
the state space (Proposition 7.5). See `Frames.lean` for the reading of the tangent spaces.
-/
import GibbsChart.Frames
import Mathlib.Analysis.Convex.Extreme

namespace GibbsChart

open scoped InnerProductSpace Topology
open Finset Module

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] {ι : Type*} [Fintype ι]

/-! ### Theorem 7.4 -/

variable (J) in
/-- `J ≅ ℝ^r` as a Euclidean Jordan algebra. -/
def IsSimplicial : Prop :=
  ∃ φ : J ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (rank J)), ∀ x y, φ (x ∘ⱼ y) = φ x ∘ⱼ φ y

omit [FiniteDimensional ℝ J] [TraceForm J] in
/-- An algebra isomorphism from `J` onto an algebra `K` maps primitive idempotents to primitive
idempotents. -/
lemma map_isPrim {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [EuclideanJordan K]
    (φ : J ≃ₗ[ℝ] K) (hφ : ∀ x y, φ (x ∘ⱼ y) = φ x ∘ⱼ φ y) {c : J} (h : IsPrim c) :
    IsPrim (φ c) := by
  have hs : ∀ x y, φ.symm (x ∘ⱼ y) = φ.symm x ∘ⱼ φ.symm y := fun x y =>
    φ.injective (by rw [hφ]; simp)
  refine ⟨by rw [IsIdem, ← hφ, h.sq], fun h0 => h.ne_zero (by simpa using h0),
    fun a b ha hb hab hs' => ?_⟩
  have h1 := h.indec (φ.symm a) (φ.symm b) (by rw [IsIdem, ← hs, show a ∘ⱼ a = a from ha])
    (by rw [IsIdem, ← hs, show b ∘ⱼ b = b from hb]) (by rw [← hs, hab, map_zero])
    (by rw [← map_add, hs', φ.symm_apply_apply])
  simpa using h1

/-- An algebra isomorphism commutes with the Gibbs chart. -/
lemma map_gibbs {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [EuclideanJordan K]
    [FiniteDimensional ℝ K] [TraceForm K] (φ : J ≃ₗ[ℝ] K)
    (hφ : ∀ x y, φ (x ∘ⱼ y) = φ x ∘ⱼ φ y) (x : J) : φ (gibbs x) = gibbs (φ x) := by
  have he : φ e = e := by
    have h := hφ (φ.symm e) e
    rw [jmul_e, φ.apply_symm_apply, e_jmul] at h
    exact h.symm
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  let G : Frame K (Fin n) :=
    { c := fun i => φ (F.c i)
      prim := fun i => map_isPrim φ hφ (F.prim i)
      orth := fun i j h => by rw [← hφ, F.orth i j h, map_zero]
      sum_eq := by rw [← map_sum, F.sum_eq, he] }
  have hG : ∀ b : Fin n → ℝ, φ (F.diag b) = G.diag b := fun b => by
    rw [F.diag_def, map_sum, G.diag_def]
    exact sum_congr rfl fun i _ => map_smul φ _ _
  rw [gibbs_diag, hG, hG, gibbs_diag]

lemma eucl_blk {κ : Type*} [Fintype κ] (F : Frame (EuclideanSpace ℝ ι) κ)
    (i j : κ) : F.blk i j = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  ext k
  obtain ⟨l, hl⟩ := eucl_isPrim.1 (F.prim i)
  have h1 := congrArg (fun x : EuclideanSpace ℝ ι => x k) (Frame.mem_blk.1 hv).1
  rw [hl] at h1
  have h2 : (if k = l then (1 : ℝ) else 0) * v k = 1 / 2 * v k := by
    rw [← stdFrame_c_apply]; exact h1
  change v k = 0
  split_ifs at h2 <;> linarith

/-- Theorem 7.4: the frameless carriers. The following are equivalent: (a) all frame tangent spaces
vanish; (b) `dim J = r`; (c) all off-diagonal blocks of every frame vanish; (c') those of one frame
vanish; (d) `V_{1/2}(c) = 0` for every primitive idempotent `c`; (e) `J ≅ ℝ^r`. -/
theorem frameless_iff : List.TFAE [
    ∀ F : Frame J (Fin (rank J)), frameVel F = {0},
    finrank ℝ J = rank J,
    ∀ (F : Frame J (Fin (rank J))) (i j : Fin (rank J)), i ≠ j → F.blk i j = ⊥,
    ∃ F : Frame J (Fin (rank J)), ∀ i j : Fin (rank J), i ≠ j → F.blk i j = ⊥,
    ∀ c : J, IsPrim c → V (1 / 2) c = ⊥,
    IsSimplicial J] := by
  have hb : ∀ F : Frame J (Fin (rank J)), finrank ℝ J = rank J →
      ∀ i j : Fin (rank J), i ≠ j → F.blk i j = ⊥ := fun F h i j hij => by
    have h1 := F.finrank_eq
    rw [Fintype.card_fin, h] at h1
    have h2 : ∑ p : Pair (Fin (rank J)), finrank ℝ (F.blk p.1.1 p.1.2) = 0 := by omega
    rw [sum_eq_zero_iff] at h2
    rcases lt_or_gt_of_ne hij with h3 | h3
    · exact Submodule.finrank_eq_zero.1 (h2 ⟨(i, j), h3⟩ (mem_univ _))
    · rw [F.blk_comm]; exact Submodule.finrank_eq_zero.1 (h2 ⟨(j, i), h3⟩ (mem_univ _))
  have hc : ∀ F : Frame J (Fin (rank J)), (∀ i j : Fin (rank J), i ≠ j → F.blk i j = ⊥) →
      finrank ℝ J = rank J := fun F h => by
    rw [F.finrank_eq, Fintype.card_fin, sum_eq_zero fun p _ => ?_, add_zero]
    rw [h _ _ p.ne, finrank_bot]
  tfae_have 1 → 2 := fun h => by
    obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
    have h1 := h F
    rw [(frameVel_eq F).1] at h1
    have h2 : LinearMap.range F.tangent = ⊥ := SetLike.coe_injective (by rw [h1]; rfl)
    have h3 := (finrank_frameVel F).1
    rw [h2, finrank_bot] at h3
    rw [F.finrank_eq, ← h3, Fintype.card_fin, add_zero]
  tfae_have 2 → 3 := fun h F => hb F h
  tfae_have 3 → 1 := fun h F => by
    have h3 := (finrank_frameVel F).1
    rw [sum_eq_zero fun p _ => by rw [h F _ _ p.ne, finrank_bot]] at h3
    rw [(frameVel_eq F).1, Submodule.finrank_eq_zero.1 h3]; rfl
  tfae_have 3 → 4 := fun h => by
    obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
    exact ⟨F, h F⟩
  tfae_have 4 → 2 := fun ⟨F, h⟩ => hc F h
  tfae_have 3 → 5 := fun h c hc => by
    obtain ⟨F, i, rfl⟩ := hc.exists_frame
    refine Submodule.finrank_eq_zero.1 ?_
    rw [F.finrank_half]
    exact sum_eq_zero fun j _ => by rw [h F _ _ j.2.symm, finrank_bot]
  tfae_have 5 → 3 := fun h F i j _ => by
    rw [eq_bot_iff, ← h _ (F.prim i)]; exact inf_le_left
  tfae_have 4 → 6 := fun ⟨F, h⟩ => by
    have hinj : Function.Injective (WithLp.linearEquiv 2 ℝ (Fin (rank J) → ℝ) :
        EuclideanSpace ℝ (Fin (rank J)) ≃ₗ[ℝ] _) := LinearEquiv.injective _
    let φ : EuclideanSpace ℝ (Fin (rank J)) →ₗ[ℝ] J :=
      { toFun := fun a => F.diag a
        map_add' := fun a b => F.diag_add a b
        map_smul' := fun t a => F.diag_smul t a }
    have hφ : Function.Injective φ := fun a b hab => by
      ext i; exact congrFun (F.diag_injective hab) i
    have hd : finrank ℝ (EuclideanSpace ℝ (Fin (rank J))) = finrank ℝ J := by
      rw [finrank_euclideanSpace_fin, hc F h]
    let ψ := LinearEquiv.ofInjectiveOfFinrankEq φ hφ hd
    refine ⟨ψ.symm, fun x y => ψ.injective ?_⟩
    rw [ψ.apply_symm_apply]
    change x ∘ⱼ y = F.diag _
    have h1 : ∀ x, F.diag (ψ.symm x) = x := fun x => ψ.apply_symm_apply x
    conv_lhs => rw [← h1 x, ← h1 y, F.diag_mul]
    rfl
  tfae_have 6 → 5 := fun ⟨φ, hφ⟩ c hc => by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    refine φ.injective ?_
    rw [map_zero]
    ext k
    obtain ⟨l, hl⟩ := eucl_isPrim.1 (map_isPrim φ hφ hc)
    have h1 := congrArg φ (mem_V.1 hv)
    rw [hφ, map_smul, hl] at h1
    have h2 : (if k = l then (1 : ℝ) else 0) * φ v k = 1 / 2 * φ v k := by
      rw [← stdFrame_c_apply]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin (rank J)) => x k) h1
    change φ v k = 0
    split_ifs at h2 <;> linarith
  tfae_finish

/-- Theorem 7.4: in the frameless case the Gibbs chart is ordinary softmax, through an algebra
isomorphism `J ≅ ℝ^r`; and `dim B_J° = dim J - 1` equals the number `r - 1` of independent spectral
weights only in that case. -/
theorem frameless_softmax [Nontrivial J] :
    (∀ φ : J ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (rank J)), (∀ x y, φ (x ∘ⱼ y) = φ x ∘ⱼ φ y) →
      ∀ x, φ (gibbs x) = softmax (φ x)) ∧
      (finrank ℝ (J0 J) = rank J - 1 ↔ IsSimplicial J) := by
  constructor
  · intro φ hφ x
    have : Nonempty (Fin (rank J)) := ⟨⟨0, rank_pos⟩⟩
    rw [map_gibbs φ hφ, gibbs_eq_softmax]
  · have h1 := finrank_J0 J
    have h2 : finrank ℝ J = rank J ↔ IsSimplicial J := (frameless_iff (J := J)).out 2 6
    rw [← h2]
    have : 0 < rank J := rank_pos
    omega

/-- Theorem 7.4: the ordered frames of `ℝ^r` are the `r!` orderings of the standard frame, and the
unordered frame is unique. -/
theorem frames_of_eucl [DecidableEq ι] :
    Nat.card (Frame (EuclideanSpace ℝ ι) ι) = (Fintype.card ι).factorial ∧
      ∀ F : Frame (EuclideanSpace ℝ ι) ι,
        Set.range F.c = Set.range (stdFrame (ι := ι)).c := by
  have hbij : Function.Bijective fun s : Equiv.Perm ι => (stdFrame (ι := ι)).reindex s := by
    constructor
    · intro s t h
      ext i
      have h1 : (stdFrame (ι := ι)).c (s i) = stdFrame.c (t i) :=
        congrArg (fun G : Frame (EuclideanSpace ℝ ι) ι => G.c i) h
      by_contra hne
      have h2 := stdFrame.inner_c (ι := ι) hne
      rw [h1, (stdFrame.prim _).inner_self] at h2
      exact one_ne_zero h2
    · intro F
      have h1 : ∀ i, ∃ j, F.c i = (stdFrame (ι := ι)).c j := fun i => eucl_isPrim.1 (F.prim i)
      choose s hs using h1
      have hinj : Function.Injective s := fun i j h => by
        by_contra hne
        have h2 := F.inner_c hne
        rw [hs i, h, ← hs j, (F.prim j).inner_self] at h2
        exact one_ne_zero h2
      exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj),
        Frame.ext fun i => (hs i).symm⟩
  refine ⟨?_, fun F => ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_perm]
  · obtain ⟨s, rfl⟩ := hbij.2 F
    exact s.surjective.range_comp (stdFrame (ι := ι)).c

/-! ### Proposition 7.5 -/

omit [FiniteDimensional ℝ J] in
lemma IsPrim.mem_state {c : J} (h : IsPrim c) : c ∈ state J := ⟨h.mem_cone, h.tr⟩

/-- Proposition 7.5: the extreme points of the closed state space are the primitive idempotents. -/
theorem extremePoints_state : (state J).extremePoints ℝ = {c | IsPrim c} := by
  ext c
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hc, h⟩
    obtain ⟨n, F, a, rfl⟩ := exists_frame c
    obtain ⟨h0, h1⟩ := F.diag_mem_state.1 hc
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h'; push Not at h'; simp [h'] at h1
    have hpos : 0 < a i := lt_of_le_of_ne (h0 i) (Ne.symm hi)
    have hle : a i ≤ 1 := by rw [← h1]; exact single_le_sum (fun j _ => h0 j) (mem_univ i)
    rcases hle.eq_or_lt with h2 | h2
    · -- a single nonzero eigenvalue
      have h3 : ∀ j, j ≠ i → a j = 0 := fun j hj => by
        have h4 := sum_erase_add univ a (mem_univ i)
        have h5 : ∑ k ∈ univ.erase i, a k = 0 := by rw [h1, h2] at h4; linarith
        exact (sum_eq_zero_iff_of_nonneg fun k _ => h0 k).1 h5 j (mem_erase.2 ⟨hj, mem_univ j⟩)
      have h4 : a = Pi.single i 1 := funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same, h2]
        · rw [Pi.single_eq_of_ne hj, h3 j hj]
      rw [h4, F.diag_single]; exact F.prim i
    · -- a proper mixture
      exfalso
      have h3 : (1 - a i) ≠ 0 := by linarith
      set q := (1 - a i)⁻¹ • (F.diag a - a i • F.c i) with hq
      have hq' : q = F.diag fun j => (1 - a i)⁻¹ * (if j = i then 0 else a j) := by
        rw [hq, ← F.diag_single, ← F.diag_smul, ← F.diag_sub, ← F.diag_smul]
        congr 1; funext j
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with hj
        · subst hj; simp
        · simp
      have hqs : q ∈ state J := by
        refine ⟨?_, ?_⟩
        · rw [hq', F.diag_mem_cone]
          exact fun j => mul_nonneg (inv_nonneg.2 (by linarith)) (by
            split_ifs; exacts [le_rfl, h0 j])
        · rw [hq, tr_smul, tr_sub, tr_smul, (F.prim i).tr, F.tr_diag, h1, mul_one,
            inv_mul_cancel₀ h3]
      have hseg : F.diag a ∈ openSegment ℝ (F.c i) q := by
        refine ⟨a i, 1 - a i, hpos, by linarith, by ring, ?_⟩
        rw [hq, smul_smul, mul_inv_cancel₀ h3, one_smul]; abel
      have h4 := h _ (F.prim i).mem_state _ hqs hseg
      have h5 := congrArg (fun y => ⟪y, F.c i⟫_ℝ) h4.1
      simp only [F.inner_diag_c, (F.prim i).inner_self] at h5
      linarith
  · intro hc
    have hc : IsPrim c := hc
    refine ⟨hc.mem_state, fun p hp q hq hs => ?_⟩
    obtain ⟨s, t, hs0, ht0, hst, rfl⟩ := hs
    -- the parallelogram identity
    have h1 : ‖s • p + t • q‖ ^ 2 = s * ‖p‖ ^ 2 + t * ‖q‖ ^ 2 - s * t * ‖p - q‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
        inner_smul_right, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg ht0.le]
      have : t = 1 - s := by linarith
      subst this
      simp only [conj_trivial]; ring
    rw [hc.norm] at h1
    have hp1 : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_le_one_of_state hp, norm_nonneg p]
    have hq1 : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_le_one_of_state hq, norm_nonneg q]
    have h2 : ‖p - q‖ ^ 2 ≤ 0 := by
      have h3 : 0 < s * t := mul_pos hs0 ht0
      have h4 : s * t * ‖p - q‖ ^ 2 ≤ 0 := by nlinarith
      by_contra h5; push Not at h5
      nlinarith [mul_pos h3 h5]
    have h3 : p = q := by
      have : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    subst h3
    have : s • p + t • p = p := by rw [← add_smul, hst, one_smul]
    exact ⟨this.symm, this.symm⟩

/-- Proposition 7.5: for `r ≥ 2` the primitive idempotents lie on the boundary of the cone. -/
theorem prim_mem_frontier (hr : 2 ≤ rank J) {c : J} (hc : IsPrim c) : c ∈ frontier (ocone J) := by
  rw [frontier, closure_ocone, isOpen_ocone.interior_eq]
  refine ⟨hc.mem_cone, fun h => ?_⟩
  obtain ⟨F, i, rfl⟩ := hc.exists_frame
  obtain ⟨j, hj⟩ : ∃ j : Fin (rank J), i ≠ j := by
    have : Nontrivial (Fin (rank J)) := Fin.nontrivial_iff_two_le.2 hr
    exact (exists_ne i).imp fun _ h => h.symm
  have := mem_ocone_iff_prim.1 h _ (F.prim j)
  rw [F.inner_c hj] at this
  exact lt_irrefl _ this

omit [FiniteDimensional ℝ J] [TraceForm J] in
/-- The velocities at `c` of the curves of primitive idempotents through `c`. -/
def primVel (c : J) : Set J :=
  {v | ∃ γ : ℝ → J, (∀ t, IsPrim (γ t)) ∧ γ 0 = c ∧ HasDerivAt γ v 0}

omit [TraceForm J] in
/-- Proposition 7.5: the tangent space to the set of primitive idempotents at `c` is
`V_{1/2}(c)`. -/
theorem primVel_eq {c : J} (hc : IsPrim c) : primVel c = V (1 / 2) c := by
  ext v
  constructor
  · rintro ⟨γ, hγ, rfl, hv⟩
    have h1 := hv.jmul hv
    simp only [(hγ _).sq] at h1
    have h2 := h1.unique hv
    rw [jcomm v] at h2
    refine mem_V.2 ?_
    linear_combination (norm := module) (1 / 2 : ℝ) • h2
  · intro hv
    have hv : c ∘ⱼ v = (1 / 2 : ℝ) • v := mem_V.1 hv
    refine ⟨fun t => (expGroup (frameDer_mem v c) t).1 c, fun t => JAut.map_prim _ hc, by simp, ?_⟩
    have h1 := hasDerivAt_opExp_zero (frameDer v c) c
    refine h1.congr_deriv ?_
    rw [frameDer_apply, hc.sq, jcomm v c, hv, map_smul, hv]; module

/-- Proposition 7.5: the set of primitive idempotents is compact. -/
theorem isCompact_prim : IsCompact {c : J | IsPrim c} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [isPrim_iff, IsIdem, Set.ofPred_and]
    exact (isClosed_eq (continuous_jmul.comp (continuous_id.prodMk continuous_id))
      continuous_id).inter (isClosed_eq (LinearMap.toContinuousLinearMap (trL J)).continuous
        continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : J)) (r := 1)).subset fun c hc => ?_
    rw [mem_closedBall_zero_iff]; exact (IsPrim.norm hc).le

/-- Proposition 7.5: in a frame-transitive algebra, in particular in a simple one, the primitive
idempotents form a single `Aut(J)`-orbit. -/
theorem FrameTransitive.prim_orbit (h : FrameTransitive J) {c d : J} (hc : IsPrim c)
    (hd : IsPrim d) : ∃ g : JAut J, g.1 c = d := by
  obtain ⟨F, i, rfl⟩ := hc.exists_frame
  obtain ⟨G, j, rfl⟩ := hd.exists_frame
  obtain ⟨g, hg⟩ := h F (G.reindex (Equiv.swap i j))
  refine ⟨g, ?_⟩
  rw [← F.map_c, hg, Frame.reindex_c, Equiv.swap_apply_left]

/-- Proposition 7.5: in a frame-transitive algebra the tangent space to the set of primitive
idempotents has dimension `(r - 1) d`. -/
theorem FrameTransitive.finrank_half (h : FrameTransitive J) (F : Frame J ι) {k l : ι}
    (hkl : k ≠ l) {c : J} (hc : IsPrim c) :
    finrank ℝ (V (1 / 2) c) = (rank J - 1) * finrank ℝ (F.blk k l) := by
  classical
  obtain ⟨G₀, i₀, rfl⟩ := hc.exists_frame
  let u : ι ≃ Fin (rank J) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_eq_rank F])
  obtain ⟨i, rfl⟩ := u.surjective i₀
  obtain ⟨g, hg⟩ := h.exists_map (G₀.reindex u) F
  have h2 := (G₀.reindex u).finrank_half i
  rw [Frame.reindex_c] at h2
  rw [h2]
  have h3 : ∀ j : {j // j ≠ i}, finrank ℝ ((G₀.reindex u).blk i j) = finrank ℝ (F.blk k l) :=
    fun j => by
      rw [h.finrank_blk (G₀.reindex u) j.2.symm hkl, ((G₀.reindex u).blkMap g k l).finrank_eq, hg]
  rw [sum_congr rfl fun j _ => h3 j, sum_const, smul_eq_mul, card_univ,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_eq_rank F]

/-- Proposition 7.5: for `ℝⁿ` the primitive idempotents are the `n` standard basis vectors, a single
orbit of `S_n`. -/
theorem eucl_prim_orbit [DecidableEq ι] :
    {c : EuclideanSpace ℝ ι | IsPrim c} = Set.range (stdFrame (ι := ι)).c ∧
      ∀ i j : ι, ∃ s : Equiv.Perm ι,
        (permAut s).1 ((stdFrame (ι := ι)).c i) = (stdFrame (ι := ι)).c j := by
  refine ⟨?_, fun i j => ⟨Equiv.swap i j, by rw [permAut_c, Equiv.swap_apply_left]⟩⟩
  ext c
  exact eucl_isPrim.trans ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

end GibbsChart
