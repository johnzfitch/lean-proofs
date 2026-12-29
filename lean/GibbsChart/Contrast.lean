/-
"Softmax Beyond the Simplex", Section 9.6: the polar transporter is a spectral contrast filter on
the frame tangent (Theorem 9.11), the effect frame and the traceless module (Proposition 9.13) and
the rank of a spectral-code readout (Corollary 9.14).

The frame `F = (c_i)` diagonalizes the aggregate key `K = ∑ κ_i c_i`, and the differential
`A_K = Ac K` is restricted to the frame tangent `⨁_{i<j} J_ij`, the type `F.Blocks`. The ranks are
computed from the kernels: a linear map on `F.Blocks` whose kernel is the sum of the blocks outside
a set `S` of edges has rank `∑_{ij ∈ S} d_ij`.
-/
import GibbsChart.Frames
import GibbsChart.Instrument
import GibbsChart.PolarDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Baire.Lemmas

namespace GibbsChart

open scoped InnerProductSpace Topology
open Finset Module

/-! ### The contrast coefficient -/

/-- `(√a - √b) / (2 (√a + √b)) = tanh((log a - log b) / 4) / 2`. -/
lemma contrast_eq_tanh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    contrast a b = 1 / 2 * Real.tanh ((Real.log a - Real.log b) / 4) := by
  have h1 : √a = Real.exp (Real.log a / 4) * Real.exp (Real.log a / 4) := by
    rw [← Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]; ring_nf
  have h2 : √b = Real.exp (Real.log b / 4) * Real.exp (Real.log b / 4) := by
    rw [← Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb]; ring_nf
  have h3 : Real.exp ((Real.log a - Real.log b) / 4) =
      Real.exp (Real.log a / 4) / Real.exp (Real.log b / 4) := by
    rw [← Real.exp_sub]; ring_nf
  have h4 : Real.exp (-((Real.log a - Real.log b) / 4)) =
      Real.exp (Real.log b / 4) / Real.exp (Real.log a / 4) := by
    rw [← Real.exp_sub]; ring_nf
  rw [contrast, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h3, h4, h1, h2]
  have h5 := Real.exp_pos (Real.log a / 4)
  have h6 := Real.exp_pos (Real.log b / 4)
  field_simp

/-- `|α| < 1/2`. -/
lemma abs_contrast_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |contrast a b| < 1 / 2 := by
  rw [contrast_eq_tanh ha hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [Real.abs_tanh_lt_one ((Real.log a - Real.log b) / 4)]

lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x :=
    fun x => by
      refine (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
        (Real.hasDerivAt_sinh x)).congr_deriv ?_
      ring
  have h2 : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (h1 x).continuousAt.continuousWithinAt)
      (fun x _ => (h1 x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Ici] at hx
        rw [(h1 x).deriv]
        exact mul_nonneg hx.le (Real.sinh_nonneg_iff.2 hx.le)
  have h3 := h2 Set.self_mem_Ici hx hx
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h3
  linarith

lemma mul_cosh_sub_sinh_le {x : ℝ} (hx : 0 ≤ x) :
    x * Real.cosh x - Real.sinh x ≤ x ^ 3 / 3 * Real.cosh x := by
  have h1 : ∀ x : ℝ, HasDerivAt
      (fun x => x ^ 3 / 3 * Real.cosh x - (x * Real.cosh x - Real.sinh x))
      (x ^ 2 * Real.cosh x + x ^ 3 / 3 * Real.sinh x - x * Real.sinh x) x := fun x => by
    have e1 := ((hasDerivAt_id' x).fun_pow 3).div_const 3
    refine ((e1.fun_mul (Real.hasDerivAt_cosh x)).fun_sub
      (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
        (Real.hasDerivAt_sinh x))).congr_deriv ?_
    push_cast; ring
  have h2 : MonotoneOn (fun x => x ^ 3 / 3 * Real.cosh x - (x * Real.cosh x - Real.sinh x))
      (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (h1 x).continuousAt.continuousWithinAt)
      (fun x _ => (h1 x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Ici] at hx
        have hx' : 0 < x := hx
        rw [(h1 x).deriv]
        have e1 := sinh_le_mul_cosh hx'.le
        have e2 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 hx'.le
        have e3 : 0 ≤ x ^ 3 / 3 * Real.sinh x := by positivity
        nlinarith
  have h3 := h2 Set.self_mem_Ici hx hx
  simp only [Real.sinh_zero] at h3
  norm_num at h3
  linarith

/-- `|tanh x - x| ≤ |x|³ / 3`. -/
lemma abs_tanh_sub_le (x : ℝ) : |Real.tanh x - x| ≤ |x| ^ 3 / 3 := by
  have key : ∀ x : ℝ, 0 ≤ x → |Real.tanh x - x| ≤ x ^ 3 / 3 := fun x hx => by
    have hc := Real.cosh_pos x
    have h1 : Real.tanh x - x = -((x * Real.cosh x - Real.sinh x) / Real.cosh x) := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp; ring
    rw [h1, abs_neg, abs_of_nonneg (div_nonneg (by linarith [sinh_le_mul_cosh hx]) hc.le),
      div_le_iff₀ hc]
    exact mul_cosh_sub_sinh_le hx
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact key x h
  · have h1 := key (-x) (neg_nonneg.2 h)
    rw [Real.tanh_neg] at h1
    rw [abs_of_nonpos h, ← abs_neg]
    convert h1 using 2; ring

/-- Theorem 9.11, the expansion at a spectral collision with an explicit constant: for
`δ = log a - log b`, `|α - δ/8| ≤ |δ|³ / 384`. -/
theorem contrast_expansion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |contrast a b - 1 / 8 * (Real.log a - Real.log b)| ≤ |Real.log a - Real.log b| ^ 3 / 384 := by
  have h1 := abs_tanh_sub_le ((Real.log a - Real.log b) / 4)
  have h2 : contrast a b - 1 / 8 * (Real.log a - Real.log b) =
      1 / 2 * (Real.tanh ((Real.log a - Real.log b) / 4) - (Real.log a - Real.log b) / 4) := by
    rw [contrast_eq_tanh ha hb]; ring
  rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  calc _ ≤ 1 / 2 * ((|Real.log a - Real.log b| / 4) ^ 3 / 3) := by linarith
    _ = _ := by ring

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Theorem 9.11 -/

section

variable (F : Frame J ι)

/-- The frame tangent `⨁_{i<j} J_ij` as a subspace of `J`: the sum of the components. -/
noncomputable def Frame.offDiag : F.Blocks →ₗ[ℝ] J where
  toFun z := ∑ p, (z p : J)
  map_add' z w := by simp [sum_add_distrib]
  map_smul' t z := by simp [smul_sum]

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma Frame.offDiag_apply (z : F.Blocks) : F.offDiag z = ∑ p, (z p : J) := rfl

/-- The spectral contrast filter `M_K`: multiplication by `α_ij(K)` on `J_ij`. -/
noncomputable def Frame.filter (κ : ι → ℝ) : F.Blocks →ₗ[ℝ] F.Blocks where
  toFun z p := contrast (κ p.1.1) (κ p.1.2) • z p
  map_add' z w := by funext p; simp
  map_smul' t z := by funext p; simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _

omit [FiniteDimensional ℝ J] [TraceForm J] in
@[simp] lemma Frame.filter_apply (κ : ι → ℝ) (z : F.Blocks) (p : Pair ι) :
    (F.filter κ z p : J) = contrast (κ p.1.1) (κ p.1.2) • (z p : J) := rfl

/-- The map `ι_c(z) = ∑_{i<j} 4 [L_{z_ij}, L_{c_i}]` into the derivations. -/
noncomputable def Frame.iota : F.Blocks →ₗ[ℝ] Der J where
  toFun z := ⟨F.tanDer z, F.tanDer_mem z⟩
  map_add' z w := Subtype.ext (LinearMap.ext fun x =>
    congrArg (fun A : J →L[ℝ] J => A x) (F.tanDerL.map_add z w))
  map_smul' t z := Subtype.ext (LinearMap.ext fun x =>
    congrArg (fun A : J →L[ℝ] J => A x) (F.tanDerL.map_smul t z))

omit [TraceForm J] in
@[simp] lemma Frame.iota_coe (z : F.Blocks) : (F.iota z : J →ₗ[ℝ] J) = F.tanDer z := rfl

omit [TraceForm J] in
/-- `ι_c` is injective. -/
lemma Frame.iota_injective : Function.Injective F.iota := fun z w h =>
  F.tangent_injective (funext fun k => by
    rw [← F.tanDer_c, ← F.tanDer_c, ← F.iota_coe, ← F.iota_coe, h])

/-- The transport of a frame tangent by an automorphism. -/
def Frame.mapBlocks (g : JAut J) (z : F.Blocks) : (F.map g).Blocks := fun p =>
  ⟨g.1 (z p), (F.map_blk g).2 (z p).2⟩

omit [TraceForm J] in
/-- Naturality of `ι_c` under frame transport: `ι_{gc}(g z) = g ι_c(z) g⁻¹`. -/
theorem Frame.iota_natural (g : JAut J) (z : F.Blocks) (x : J) :
    ((F.map g).iota (F.mapBlocks g z) : J →ₗ[ℝ] J) x = g.1 ((F.iota z : J →ₗ[ℝ] J) (g⁻¹.1 x)) := by
  rw [iota_coe, iota_coe, Frame.tanDer, Frame.tanDer, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [frameDer_apply, frameDer_apply, map_smul, map_sub, g.map_mul, g.map_mul, g.map_mul, g.map_mul,
    JAut.coe_apply_inv]
  rfl

omit [TraceForm J] [FiniteDimensional ℝ J] in
/-- The components of a linear combination over the blocks vanish one by one. -/
lemma Frame.sum_smul_blk_eq_zero (z : F.Blocks) (t : Pair ι → ℝ) :
    ∑ p, t p • (z p : J) = 0 ↔ ∀ p, t p • (z p : J) = 0 := by
  refine ⟨fun h q => ?_, fun h => sum_eq_zero fun p _ => h p⟩
  have h1 := congrArg (F.proj q.1.1 q.1.2) h
  rw [map_sum, sum_eq_single q, map_smul, F.proj_of_mem (z q).2, map_zero] at h1
  · exact h1
  · intro p _ hp
    rw [map_smul, F.proj_blk (Ne.symm hp) (z p).2, smul_zero]
  · simp

omit [TraceForm J] in
/-- A linear map on the frame tangent whose kernel is the sum of the blocks outside `S` has the rank
`∑_{ij ∈ S} d_ij`. -/
lemma Frame.finrank_range_of_ker {W : Type*} [AddCommGroup W] [Module ℝ W] (A : F.Blocks →ₗ[ℝ] W)
    (S : Pair ι → Prop) [DecidablePred S] (hA : ∀ z, A z = 0 ↔ ∀ p, S p → z p = 0) :
    finrank ℝ (LinearMap.range A) = ∑ p with S p, finrank ℝ (F.blk p.1.1 p.1.2) := by
  let R : F.Blocks →ₗ[ℝ] ((p : {p // S p}) → F.blk p.1.1.1 p.1.1.2) :=
    LinearMap.pi fun p => LinearMap.proj p.1
  have h1 : LinearMap.ker A = LinearMap.ker R := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hA]
    exact ⟨fun h => funext fun p => h p.1 p.2, fun h p hp => congrFun h ⟨p, hp⟩⟩
  have h2 : LinearMap.range R = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    refine ⟨fun p => if h : S p then y ⟨p, h⟩ else 0, funext fun p => ?_⟩
    simp only [R, LinearMap.pi_apply, LinearMap.proj_apply, dite_eq_left p.2]
  have h3 := LinearMap.finrank_range_add_finrank_ker A
  have h4 := LinearMap.finrank_range_add_finrank_ker R
  have h5 : finrank ℝ (LinearMap.range A) = finrank ℝ (LinearMap.range R) := by
    rw [h1] at h3; omega
  rw [h5, h2, finrank_top, finrank_pi_fintype]
  exact (sum_subtype _ (by simp) fun p : Pair ι => finrank ℝ (F.blk p.1.1 p.1.2)).symm

end

/-- The differential `A_K` on the frame tangent of `K = ∑ κ_i c_i`. -/
noncomputable def AcBlk (F : Frame J ι) (κ : ι → ℝ) : F.Blocks →ₗ[ℝ] (J →L[ℝ] J) :=
  (Ac (F.diag κ)).toLinearMap ∘ₗ F.offDiag

omit [TraceForm J] in
lemma AcBlk_apply (F : Frame J ι) (κ : ι → ℝ) (z : F.Blocks) :
    AcBlk F κ z = Ac (F.diag κ) (F.offDiag z) := rfl

/-- Theorem 9.11, the factorization `A_K = ι_c ∘ M_K`: for `h = ∑ h_ij`,
`A_K(h) = ∑_{i<j} 4 [L_{z_ij}, L_{c_i}]` with `z_ij = α_ij(K) h_ij`. -/
theorem contrast_filter (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) :
    (AcBlk F κ h).toLinearMap = F.iota (F.filter κ h) := by
  rw [AcBlk_apply, F.offDiag_apply, map_sum, F.iota_coe, Frame.tanDer]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  change (∑ p, Ac (F.diag κ) (h p : J)) x = _
  rw [_root_.sum_apply]
  exact sum_congr rfl fun p _ => LinearMap.congr_fun (Ac_blk F hκ p (h p).2) x

/-- The whole of `J` in the place of the frame tangent: the diagonal part of `h` does not contribute
to `A_K(h)`. -/
theorem Ac_eq_AcBlk (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : J) :
    Ac (F.diag κ) h = AcBlk F κ (F.coord.symm h).2 := by
  have h1 := F.coord.apply_symm_apply h
  rw [← Prod.mk.eta (p := F.coord.symm h), F.coord_apply] at h1
  conv_lhs => rw [← h1]
  rw [map_add, Ac_diag F hκ, zero_add]; rfl

lemma AcBlk_apply_eq (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) (x : J) :
    AcBlk F κ h x = F.tanDer (F.filter κ h) x := LinearMap.congr_fun (contrast_filter F hκ h) x

/-- The values of `A_K(h)` on the frame, from the proof of Theorem 9.11:
`A_K(h) c_k = ∑_{j>k} z_kj - ∑_{i<k} z_ik`. -/
theorem AcBlk_c (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) (k : ι) :
    AcBlk F κ h (F.c k) = F.tangent (F.filter κ h) k := by
  rw [AcBlk_apply_eq F hκ, F.tanDer_c]

omit [TraceForm J] [FiniteDimensional ℝ J] in
lemma filter_eq_zero (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) :
    F.filter κ h = 0 ↔ ∀ p : Pair ι, κ p.1.1 ≠ κ p.1.2 → h p = 0 := by
  constructor
  · intro h1 p hp
    have h2 := congrArg Subtype.val (congrFun h1 p)
    rw [F.filter_apply] at h2
    exact Subtype.ext ((smul_eq_zero.1 h2).resolve_left
      fun h3 => hp ((contrast_eq_zero (hκ _) (hκ _)).1 h3))
  · intro h1
    refine funext fun p => Subtype.ext ?_
    rw [F.filter_apply]
    by_cases hp : κ p.1.1 = κ p.1.2
    · rw [(contrast_eq_zero (hκ _) (hκ _)).2 hp, zero_smul]; rfl
    · rw [h1 p hp]; simp

/-- Theorem 9.11, the kernel: `A_K(h) = 0` exactly if `h_ij = 0` whenever `κ_i ≠ κ_j`, that is,
`ker A_K = ⨁_{κ_i = κ_j} J_ij`. -/
theorem AcBlk_eq_zero (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) :
    AcBlk F κ h = 0 ↔ ∀ p : Pair ι, κ p.1.1 ≠ κ p.1.2 → h p = 0 := by
  rw [← filter_eq_zero F hκ, ← map_eq_zero_iff F.iota F.iota_injective]
  constructor
  · intro h1
    refine Subtype.ext ?_
    rw [← contrast_filter F hκ, h1]; rfl
  · intro h1
    have h2 := contrast_filter F hκ h
    rw [h1] at h2
    ext x; exact LinearMap.congr_fun h2 x

/-- Theorem 9.11, the rank: `rank A_K = ∑_{i<j, κ_i ≠ κ_j} d_ij`. -/
theorem finrank_AcBlk (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    finrank ℝ (LinearMap.range (AcBlk F κ)) =
      ∑ p : Pair ι with κ p.1.1 ≠ κ p.1.2, finrank ℝ (F.blk p.1.1 p.1.2) :=
  F.finrank_range_of_ker _ _ (AcBlk_eq_zero F hκ)

/-- Theorem 9.11: for pairwise distinct `κ_i` the map `A_K` is injective on the frame tangent. -/
theorem AcBlk_injective (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : Function.Injective κ) : Function.Injective (AcBlk F κ) :=
  (injective_iff_map_eq_zero _).2 fun z hz => funext fun p =>
    (AcBlk_eq_zero F hκ z).1 hz p fun h1 => p.ne (h h1)

/-- Theorem 9.11 (the polar transporter is a spectral contrast filter on the frame tangent), the
statements together. For `K = ∑ κ_i c_i` with `κ_i > 0`: `A_K = ι_c ∘ M_K`, where `M_K` multiplies
`J_ij` by `α_ij = (√κ_i - √κ_j)/(2(√κ_i + √κ_j)) = tanh((log κ_i - log κ_j)/4)/2` and `ι_c` is
injective and natural; the kernel is the sum of the `J_ij` with `κ_i = κ_j`; the rank is the sum of
the other `d_ij`; and `|α_ij| < 1/2`, `|α_ij - δ_ij/8| ≤ |δ_ij|³/384` for
`δ_ij = log κ_i - log κ_j`. -/
theorem polar_contrast_filter (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    (∀ h, (AcBlk F κ h).toLinearMap = F.iota (F.filter κ h)) ∧
      Function.Injective F.iota ∧
      (∀ (g : JAut J) (z : F.Blocks) (x : J), ((F.map g).iota (F.mapBlocks g z) : J →ₗ[ℝ] J) x =
        g.1 ((F.iota z : J →ₗ[ℝ] J) (g⁻¹.1 x))) ∧
      (∀ h, AcBlk F κ h = 0 ↔ ∀ p : Pair ι, κ p.1.1 ≠ κ p.1.2 → h p = 0) ∧
      finrank ℝ (LinearMap.range (AcBlk F κ)) =
        ∑ p : Pair ι with κ p.1.1 ≠ κ p.1.2, finrank ℝ (F.blk p.1.1 p.1.2) ∧
      (Function.Injective κ → Function.Injective (AcBlk F κ)) ∧
      ∀ i j, contrast (κ i) (κ j) = 1 / 2 * Real.tanh ((Real.log (κ i) - Real.log (κ j)) / 4) ∧
        |contrast (κ i) (κ j)| < 1 / 2 ∧
        |contrast (κ i) (κ j) - 1 / 8 * (Real.log (κ i) - Real.log (κ j))| ≤
          |Real.log (κ i) - Real.log (κ j)| ^ 3 / 384 :=
  ⟨contrast_filter F hκ, F.iota_injective, F.iota_natural, AcBlk_eq_zero F hκ, finrank_AcBlk F hκ,
    AcBlk_injective F hκ, fun i j => ⟨contrast_eq_tanh (hκ i) (hκ j), abs_contrast_lt (hκ i) (hκ j),
      contrast_expansion (hκ i) (hκ j)⟩⟩

/-! ### Proposition 9.13 -/

omit [LinearOrder ι] in
/-- For the aligned keys `k_i = κ_i c_i` the query-free effects are the frame, `Ê_i = c_i`, and the
effects are the transported frame, `E_i(q) = U(q, K) c_i`. -/
theorem queryEffect_aligned (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) {q : J}
    (hq : q ∈ ocone J) (i : ι) :
    effect (fun i => κ i • F.c i) i = F.c i ∧
      queryEffect q (fun i => κ i • F.c i) i = transporter q (F.diag κ) (F.c i) := by
  have hK : ∑ i, κ i • F.c i ∈ ocone J := F.diag_mem_ocone.2 hκ
  have h1 : effect (fun i => κ i • F.c i) i = F.c i := by
    rw [effect, ← F.diag_def, jisqrt_diag, map_smul, F.P_diag_c, smul_smul, ← mul_inv,
      Real.mul_self_sqrt (hκ i).le, mul_inv_cancel₀ (hκ i).ne', one_smul]
  refine ⟨h1, ?_⟩
  rw [queryEffect, (transport_effects hq hK).2.2.2 i, h1, F.diag_def]

/-- The effect frame `𝔈(q) = (U(q, K) c_i)_i` of the aligned keys. -/
noncomputable def effectFrame (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (q : ocone J) :
    Frame J ι := F.map (Ut q ⟨F.diag κ, F.diag_mem_ocone.2 hκ⟩)

omit [LinearOrder ι] in
/-- Proposition 9.13(a): for the aligned keys `k_i = κ_i c_i` the effects are the members of a
Jordan frame; they are primitive idempotents in the closed cone with sum `e`. -/
theorem effectFrame_c (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (q : ocone J) :
    (∀ i, (effectFrame F hκ q).c i = queryEffect q.1 (fun i => κ i • F.c i) i) ∧
      (∀ i, IsPrim (queryEffect q.1 (fun i => κ i • F.c i) i)) ∧
      (∀ i, queryEffect q.1 (fun i => κ i • F.c i) i ∈ cone J) ∧
      ∑ i, queryEffect q.1 (fun i => κ i • F.c i) i = e := by
  have h : ∀ i, (effectFrame F hκ q).c i = queryEffect q.1 (fun i => κ i • F.c i) i := fun i =>
    (queryEffect_aligned F hκ q.2 i).2.symm
  refine ⟨h, fun i => ?_, fun i => ?_, ?_⟩
  · rw [← h]; exact (effectFrame F hκ q).prim i
  · rw [← h]; exact ((effectFrame F hκ q).prim i).mem_cone
  · rw [← (effectFrame F hκ q).sum_eq]; exact sum_congr rfl fun i _ => (h i).symm

/-- The transport of a fixed element, `q ↦ U(q, K) x`, has the differential `h ↦ A_K(h) x` at `e`.
-/
lemma hasFDerivAt_transporter {K : J} (hK : K ∈ ocone J) (x : J) :
    HasFDerivAt (fun q : J => transporter q K x)
      ((ContinuousLinearMap.apply ℝ J x).comp (Ac K)) e :=
  ((ContinuousLinearMap.apply ℝ J x).hasFDerivAt.comp e (hasFDerivAt_UL hK) :)

/-- The differential of the effect frame at `q = e`, as a map on the frame tangent. -/
noncomputable def effectFrameD (F : Frame J ι) (κ : ι → ℝ) : F.Blocks →ₗ[ℝ] (ι → J) :=
  LinearMap.pi fun i => (ContinuousLinearMap.apply ℝ J (F.c i)).toLinearMap ∘ₗ AcBlk F κ

/-- Proposition 9.13(a), the differential: `D𝔈(e)[h]_i = A_K(h) c_i`, the frame tangent of
`(α_ij h_ij)`; its rank is `∑_{κ_i ≠ κ_j} d_ij`, and for pairwise distinct `κ_i` its range is the
entire frame tangent of Theorem 7.3. -/
theorem effectFrame_differential (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    (∀ i, HasFDerivAt (fun q : J => queryEffect q (fun i => κ i • F.c i) i)
      ((ContinuousLinearMap.apply ℝ J (F.c i)).comp (Ac (F.diag κ))) e) ∧
      (∀ h, effectFrameD F κ h = F.tangent (F.filter κ h)) ∧
      finrank ℝ (LinearMap.range (effectFrameD F κ)) =
        ∑ p : Pair ι with κ p.1.1 ≠ κ p.1.2, finrank ℝ (F.blk p.1.1 p.1.2) ∧
      (Function.Injective κ → LinearMap.range (effectFrameD F κ) = LinearMap.range F.tangent) := by
  have h1 : ∀ h, effectFrameD F κ h = F.tangent (F.filter κ h) := fun h =>
    funext fun i => AcBlk_c F hκ h i
  have h2 : ∀ h, effectFrameD F κ h = 0 ↔ ∀ p : Pair ι, κ p.1.1 ≠ κ p.1.2 → h p = 0 := fun h => by
    rw [h1, map_eq_zero_iff F.tangent F.tangent_injective, filter_eq_zero F hκ]
  have h3 := F.finrank_range_of_ker _ _ h2
  refine ⟨fun i => ?_, h1, h3, fun hi => ?_⟩
  · refine (hasFDerivAt_transporter (F.diag_mem_ocone.2 hκ) (F.c i)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ocone.mem_nhds e_mem_ocone] with q hq
    exact (queryEffect_aligned F hκ hq i).2
  · refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨h, rfl⟩; exact ⟨_, (h1 h).symm⟩
    · rw [h3, (finrank_frameVel F).1, filter_eq_self.2 fun p _ h => p.ne (hi h)]

/-- Proposition 9.13(b), faithfulness and orthogonality: an automorphism preserves `J_0`, acts on it
by isometries, and is the identity if it is the identity on `J_0`. -/
theorem traceless_faithful (g : JAut J) :
    (∀ x ∈ J0 J, g.1 x ∈ J0 J) ∧ (∀ x y, ⟪g.1 x, g.1 y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      ((∀ x ∈ J0 J, g.1 x = x) → g = 1) := by
  refine ⟨fun x hx => ?_, g.inner_map_map, fun h => ?_⟩
  · rw [mem_J0, g.tr_map]; exact hx
  · refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    rcases subsingleton_or_nontrivial J with hJ | hJ
    · exact Subsingleton.elim _ _
    obtain ⟨t, y, hy, rfl⟩ : ∃ t : ℝ, ∃ y ∈ J0 J, x = t • e + y := by
      have h1 : tr (e : J) ≠ 0 := (tr_pos e_mem_ocone).ne'
      refine ⟨tr x / tr (e : J), x - (tr x / tr (e : J)) • e, ?_, by module⟩
      rw [mem_J0, tr_sub, tr_smul, div_mul_cancel₀ _ h1, sub_self]
    rw [map_add, map_smul, g.map_e, h y hy]; rfl

/-- Proposition 9.13(b): `R(q) = U(q, K)|_{J_0}` has the differential `h ↦ A_K(h)|_{J_0}` at `e`,
and `ker DR(e) = ker A_K`. Here `K ∈ Ω` and `h ∈ J` are arbitrary. -/
theorem traceless_differential {K : J} (hK : K ∈ ocone J) :
    HasFDerivAt (fun q : J => (UL q K).comp (J0 J).subtypeL)
      (((ContinuousLinearMap.compL ℝ (J0 J) J J).flip (J0 J).subtypeL).comp (Ac K)) e ∧
      ∀ h, (Ac K h).comp (J0 J).subtypeL = 0 ↔ Ac K h = 0 := by
  refine ⟨(((ContinuousLinearMap.compL ℝ (J0 J) J J).flip
    (J0 J).subtypeL).hasFDerivAt.comp e (hasFDerivAt_UL hK) :), fun h => ⟨fun h1 => ?_, fun h1 => by
      rw [h1, ContinuousLinearMap.zero_comp]⟩⟩
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · exact Subsingleton.elim _ _
  ext x
  have h2 : tr (e : J) ≠ 0 := (tr_pos e_mem_ocone).ne'
  have h3 : x - (tr x / tr (e : J)) • e ∈ J0 J := by
    rw [mem_J0, tr_sub, tr_smul, div_mul_cancel₀ _ h2, sub_self]
  have h4 : Ac K h (x - (tr x / tr (e : J)) • e) = 0 :=
    congrArg (fun A : J0 J →L[ℝ] J => A ⟨_, h3⟩) h1
  have h5 : Ac K h e = 0 := Der_e (Ac_mem_Der hK h)
  rwa [map_sub, map_smul, h5, smul_zero, sub_zero] at h4

/-! ### Corollary 9.14 -/

omit [LinearOrder ι] in
/-- Corollary 9.14, the output: for the aligned keys `k_i = κ_i c_i` and central values `a_i e` the
output is `∑ a_i E_i(q) = U(q, K) v` with `v = ∑ a_i c_i`. -/
theorem spectral_code_output (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) {q : J}
    (hq : q ∈ ocone J) :
    instrumentAdj (queryEffect q fun i => κ i • F.c i) (WithLp.toLp 2 fun i => a i • e) =
        ∑ i, a i • queryEffect q (fun i => κ i • F.c i) i ∧
      ∑ i, a i • queryEffect q (fun i => κ i • F.c i) i =
        transporter q (F.diag κ) (F.diag a) := by
  have hk : ∀ i, κ i • F.c i ∈ cone J := fun i => smul_mem_cone (hκ i).le (F.prim i).mem_cone
  refine ⟨(additive_moments q hk a).1, ?_⟩
  rw [F.diag_def a, map_sum]
  exact sum_congr rfl fun i _ => by rw [(queryEffect_aligned F hκ hq i).2, map_smul]

/-- The differential of the spectral-code output at `q = e`, as a map on the frame tangent. -/
noncomputable def codeD (F : Frame J ι) (κ a : ι → ℝ) : F.Blocks →ₗ[ℝ] J :=
  (ContinuousLinearMap.apply ℝ J (F.diag a)).toLinearMap ∘ₗ AcBlk F κ

lemma codeD_apply (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) (h : F.Blocks) :
    codeD F κ a h = ∑ p : Pair ι,
      (a p.1.1 - a p.1.2) • contrast (κ p.1.1) (κ p.1.2) • (h p : J) :=
  (AcBlk_apply_eq F hκ h _).trans (F.tanDer_diag _ _)

lemma codeD_eq_zero (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) (h : F.Blocks) :
    codeD F κ a h = 0 ↔ ∀ p : Pair ι, (a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2) → h p = 0 := by
  rw [codeD_apply F hκ]
  simp only [smul_smul]
  rw [F.sum_smul_blk_eq_zero h fun p => (a p.1.1 - a p.1.2) * contrast (κ p.1.1) (κ p.1.2)]
  refine forall_congr' fun p => ?_
  rw [smul_eq_zero, mul_eq_zero, sub_eq_zero, contrast_eq_zero (hκ _) (hκ _),
    ZeroMemClass.coe_eq_zero]
  tauto

/-- The range of the differential of the spectral-code output is the direct sum of the blocks of the
edges with `a_i ≠ a_j` and `κ_i ≠ κ_j`. -/
lemma range_codeD (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) :
    LinearMap.range (codeD F κ a) =
      ⨆ p : {p : Pair ι // a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2}, F.blk p.1.1.1 p.1.1.2 := by
  classical
  refine le_antisymm ?_ (iSup_le fun p v hv => ?_)
  · rintro _ ⟨h, rfl⟩
    rw [codeD_apply F hκ]
    refine sum_mem fun p _ => ?_
    by_cases hp : a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2
    · exact Submodule.mem_iSup_of_mem ⟨p, hp⟩
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h p).2))
    · rw [not_and_or, not_not, not_not] at hp
      rcases hp with hp | hp
      · rw [hp, sub_self, zero_smul]; exact zero_mem _
      · rw [(contrast_eq_zero (hκ _) (hκ _)).2 hp, zero_smul, smul_zero]; exact zero_mem _
  · have h1 : (a p.1.1.1 - a p.1.1.2) * contrast (κ p.1.1.1) (κ p.1.1.2) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 p.2.1) fun h => p.2.2 ((contrast_eq_zero (hκ _) (hκ _)).1 h)
    refine ⟨Pi.single p.1 (((a p.1.1.1 - a p.1.1.2) *
      contrast (κ p.1.1.1) (κ p.1.1.2))⁻¹ • ⟨v, hv⟩), ?_⟩
    rw [codeD_apply F hκ, sum_eq_single p.1, Pi.single_eq_same, smul_smul, Submodule.coe_smul,
      smul_smul, mul_inv_cancel₀ h1, one_smul]
    · intro q _ hq
      rw [Pi.single_eq_of_ne hq, ZeroMemClass.coe_zero, smul_zero, smul_zero]
    · exact fun h => (h (mem_univ _)).elim

/-- Corollary 9.14 (rank of a spectral-code readout): the output `O(q)` has at `e` the differential
`DO(e)[h] = ∑_{i<j} (a_i - a_j) z_ij`, `z_ij = α_ij h_ij`. Its range is the sum of the blocks `J_ij`
over the edges with `a_i ≠ a_j` and `κ_i ≠ κ_j`, and its rank is the sum of the `d_ij` over these
edges. -/
theorem spectral_code_rank (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) :
    HasFDerivAt (fun q : J => ∑ i, a i • queryEffect q (fun i => κ i • F.c i) i)
      ((ContinuousLinearMap.apply ℝ J (F.diag a)).comp (Ac (F.diag κ))) e ∧
      (∀ h, codeD F κ a h = ∑ p : Pair ι,
        (a p.1.1 - a p.1.2) • contrast (κ p.1.1) (κ p.1.2) • (h p : J)) ∧
      LinearMap.range (codeD F κ a) =
        ⨆ p : {p : Pair ι // a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2}, F.blk p.1.1.1 p.1.1.2 ∧
      finrank ℝ (LinearMap.range (codeD F κ a)) =
        ∑ p : Pair ι with a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2, finrank ℝ (F.blk p.1.1 p.1.2) := by
  refine ⟨?_, codeD_apply F hκ a, range_codeD F hκ a,
    F.finrank_range_of_ker _ _ (codeD_eq_zero F hκ a)⟩
  refine (hasFDerivAt_transporter (F.diag_mem_ocone.2 hκ) (F.diag a)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ocone.mem_nhds e_mem_ocone] with q hq
  exact (spectral_code_output F hκ a hq).2

omit [LinearOrder ι] in
/-- Corollary 9.14: if the `a_i` are pairwise distinct, the output `U(q, K) v` determines the
transported frame: it is the only frame in which the output has the coefficients `a_i`. If all
`a_i > 0`, then `v` and the output lie in `Ω`. -/
theorem spectral_code_determines (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ)
    (q : ocone J) :
    transporter q.1 (F.diag κ) (F.diag a) = (effectFrame F hκ q).diag a ∧
      (Function.Injective a → ∀ G : Frame J ι,
        G.diag a = transporter q.1 (F.diag κ) (F.diag a) → G = effectFrame F hκ q) ∧
      ((∀ i, 0 < a i) → F.diag a ∈ ocone J ∧ transporter q.1 (F.diag κ) (F.diag a) ∈ ocone J) := by
  have h1 : transporter q.1 (F.diag κ) (F.diag a) = (effectFrame F hκ q).diag a :=
    (F.map_diag (Ut q ⟨F.diag κ, F.diag_mem_ocone.2 hκ⟩) a).symm
  refine ⟨h1, fun ha G hG => ?_, fun ha => ⟨F.diag_mem_ocone.2 ha, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := frame_unique ha (hG.trans h1)
    have h2 : s = Equiv.refl ι := Equiv.ext fun i => ha (congrFun hs i).symm
    rw [hs', h2]; rfl
  · rw [h1]; exact (effectFrame F hκ q).diag_mem_ocone.2 ha

/-! ### Genericity in Corollary 9.14 -/

omit [Fintype ι] in
/-- The points of `ℝ^ι` with `x_i ≠ x_j` for the edges `ij` of a set are open and dense. -/
lemma isOpen_dense_edges [Finite ι] (S : Set (Pair ι)) :
    IsOpen {x : ι → ℝ | ∀ p ∈ S, x p.1.1 ≠ x p.1.2} ∧
      Dense {x : ι → ℝ | ∀ p ∈ S, x p.1.1 ≠ x p.1.2} := by
  have h1 : ∀ p : Pair ι, IsOpen {x : ι → ℝ | x p.1.1 ≠ x p.1.2} := fun p =>
    isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  have h2 : ∀ p : Pair ι, Dense {x : ι → ℝ | x p.1.1 ≠ x p.1.2} := fun p => by
    let W : Submodule ℝ (ι → ℝ) := LinearMap.ker
      ((LinearMap.proj p.1.1 : (ι → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj p.1.2)
    have hW : ({x : ι → ℝ | x p.1.1 ≠ x p.1.2} : Set (ι → ℝ)) = (W : Set (ι → ℝ))ᶜ := by
      ext x
      simp [W, sub_eq_zero]
    rw [hW, ← interior_eq_empty_iff_dense_compl]
    by_contra hne
    have h3 := W.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.2 hne)
    have h4 : (Pi.single p.1.1 1 : ι → ℝ) ∈ W := by rw [h3]; trivial
    simp [W, p.ne.symm] at h4
  have h5 : {x : ι → ℝ | ∀ p ∈ S, x p.1.1 ≠ x p.1.2} =
      ⋂ p : S, {x : ι → ℝ | x p.1.1.1 ≠ x p.1.1.2} := by ext x; simp
  have : Finite (Pair ι) := by unfold Pair; infer_instance
  rw [h5]
  exact ⟨isOpen_iInter_of_finite fun p => h1 p.1,
    dense_iInter_of_isOpen (fun p => h1 p.1) fun p => h2 p.1⟩

/-- Corollary 9.14, full-frame visibility: `DO(e)` is injective on the frame tangent exactly if
`a_i ≠ a_j` and `κ_i ≠ κ_j` on every edge with `J_ij ≠ 0`. -/
theorem codeD_injective_iff (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) :
    Function.Injective (codeD F κ a) ↔
      ∀ p : Pair ι, F.blk p.1.1 p.1.2 ≠ ⊥ → a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h p hp
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hp
    by_contra hne
    have h1 := h (Pi.single p ⟨v, hv⟩) ((codeD_eq_zero F hκ a _).2 fun q hq => by
      rw [Pi.single_eq_of_ne]; rintro rfl; exact hne hq)
    have h2 := congrFun h1 p
    rw [Pi.single_eq_same] at h2
    exact hv0 (congrArg Subtype.val h2)
  · intro h z hz
    refine funext fun p => ?_
    by_cases hp : F.blk p.1.1 p.1.2 = ⊥
    · exact Subtype.ext ((Submodule.eq_bot_iff _).1 hp _ (z p).2)
    · exact (codeD_eq_zero F hκ a z).1 hz p (h p hp)

/-- Corollary 9.14, genericity: full-frame visibility is open and dense in `(ℝ_{>0})^r × ℝ^r`, and
in the positive parameters `(ℝ_{>0})^{2r}`. -/
theorem visibility_generic (F : Frame J ι) :
    (IsOpen {x : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 < x.1 i) ∧ Function.Injective (codeD F x.1 x.2)} ∧
      {x : (ι → ℝ) × (ι → ℝ) | ∀ i, 0 < x.1 i} ⊆ closure
        {x : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 < x.1 i) ∧ Function.Injective (codeD F x.1 x.2)}) ∧
      IsOpen {x : (ι → ℝ) × (ι → ℝ) | ((∀ i, 0 < x.1 i) ∧ ∀ i, 0 < x.2 i) ∧
        Function.Injective (codeD F x.1 x.2)} ∧
      {x : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 < x.1 i) ∧ ∀ i, 0 < x.2 i} ⊆ closure
        {x : (ι → ℝ) × (ι → ℝ) | ((∀ i, 0 < x.1 i) ∧ ∀ i, 0 < x.2 i) ∧
          Function.Injective (codeD F x.1 x.2)} := by
  set S : Set (Pair ι) := {p | F.blk p.1.1 p.1.2 ≠ ⊥} with hS
  obtain ⟨o1, d1⟩ := isOpen_dense_edges S
  set D : Set (ι → ℝ) := {x : ι → ℝ | ∀ p ∈ S, x p.1.1 ≠ x p.1.2} with hD
  have o2 : IsOpen (D ×ˢ D) := o1.prod o1
  have d2 : Dense (D ×ˢ D) := d1.prod d1
  have pos : IsOpen {x : ι → ℝ | ∀ i, 0 < x i} := by
    have h : {x : ι → ℝ | ∀ i, 0 < x i} = ⋂ i, {x : ι → ℝ | 0 < x i} := by ext; simp
    rw [h]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have key : ∀ U : Set ((ι → ℝ) × (ι → ℝ)), IsOpen U → (∀ x ∈ U, ∀ i, 0 < x.1 i) →
      {x | x ∈ U ∧ Function.Injective (codeD F x.1 x.2)} = U ∩ D ×ˢ D := fun U _ hU => by
    ext x
    refine and_congr_right fun hx => ?_
    rw [codeD_injective_iff F (hU x hx)]
    exact ⟨fun h => ⟨fun p hp => (h p hp).2, fun p hp => (h p hp).1⟩,
      fun h p hp => ⟨h.2 p hp, h.1 p hp⟩⟩
  have fin : ∀ U : Set ((ι → ℝ) × (ι → ℝ)), IsOpen U → (∀ x ∈ U, ∀ i, 0 < x.1 i) →
      IsOpen {x | x ∈ U ∧ Function.Injective (codeD F x.1 x.2)} ∧
        U ⊆ closure {x | x ∈ U ∧ Function.Injective (codeD F x.1 x.2)} := fun U hU hU' => by
    rw [key U hU hU']
    exact ⟨hU.inter o2, d2.open_subset_closure_inter hU⟩
  refine ⟨fin {x | ∀ i, 0 < x.1 i} (pos.preimage continuous_fst) fun x hx => hx, ?_⟩
  exact fin {x | (∀ i, 0 < x.1 i) ∧ ∀ i, 0 < x.2 i}
    ((pos.preimage continuous_fst).inter (pos.preimage continuous_snd)) fun x hx => hx.1

end GibbsChart
