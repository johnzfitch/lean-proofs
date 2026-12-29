/-
"Softmax Beyond the Simplex", Section 9.6: the derivative of the polar transporter at the identity
query (Lemma 9.10), and Corollary 9.4, which says that the transporter is trivial exactly on the
frameless carriers.

The differential is `Ac K h = D_q U(e, K)[h]`. The proof of Lemma 9.10 differs from the paper in the
way the matrix entries are found. With `s = P(K^{1/2})`, `s(t) = P(S(t)^{1/2})`, `Y = s'(0)` and
`D = Ac K h`, the polar decomposition gives `L_h s = Y + s D`, and `P(S) = P(q^{1/2}) P(K)
P(q^{1/2})` gives `Y s + s Y = L_h s² + s² L_h`. Hence on eigenvectors `v`, `w` of `s` with
eigenvalues `σ`, `τ` one has `⟨D v, w⟩ = (σ - τ)/(σ + τ) ⟨h ∘ v, w⟩`. This gives the values of `D`
on the frame, and it shows that `D` has no component inside a Peirce block. As in the paper, a
derivation is determined by these two facts.
-/
import GibbsChart.Effects

namespace GibbsChart

open scoped InnerProductSpace Topology
open Finset Module

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {ι : Type*} [Fintype ι]

/-! ### The transporter as an operator-valued analytic function -/

/-- The transporter as a continuous operator. -/
noncomputable def UL (q K : J) : J →L[ℝ] J := clm (transporter q K)

@[simp] lemma UL_apply (q K x : J) : UL q K x = transporter q K x := rfl

variable [TraceForm J]

section
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

lemma analyticAt_clm_apply {f : E → F →L[ℝ] G} {g : E → F} {x : E} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun x => f x (g x)) x :=
  AnalyticAt.comp₂ (h := fun p : (F →L[ℝ] G) × F => p.1 p.2)
    ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).analyticAt_bilinear _) hf hg

lemma analyticAt_clm_comp {f : E → G →L[ℝ] H} {g : E → F →L[ℝ] G} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun x => (f x).comp (g x)) x :=
  AnalyticAt.comp₂ (h := fun p : (G →L[ℝ] H) × (F →L[ℝ] G) => p.1.comp p.2)
    ((ContinuousLinearMap.compL ℝ F G H).analyticAt_bilinear _) hf hg

end

/-- `q ↦ P(q^{1/2})` is real-analytic on `Ω`. -/
lemma analyticAt_PL_jsqrt {q : J} (hq : q ∈ ocone J) :
    AnalyticAt ℝ (fun q : J => PL (jsqrt q)) q :=
  AnalyticAt.comp (g := PL) (analyticAt_PL (jsqrt q)) (analyticAt_jsqrt hq)

lemma analyticAt_score {q K : J} (hq : q ∈ ocone J) :
    AnalyticAt ℝ (fun p : J × J => score J p.1 p.2) (q, K) := by
  have h1 : AnalyticAt ℝ (fun p : J × J => PL (jsqrt p.1)) (q, K) :=
    AnalyticAt.comp (g := fun q : J => PL (jsqrt q)) (f := Prod.fst) (x := (q, K))
      (analyticAt_PL_jsqrt hq) analyticAt_fst
  exact analyticAt_clm_apply h1 analyticAt_snd

/-- The transporter is a real-analytic function of the pair `(q, K) ∈ Ω × Ω`. -/
theorem analyticAt_UL {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) :
    AnalyticAt ℝ (fun p : J × J => UL p.1 p.2) (q, K) := by
  have h1 : AnalyticAt ℝ (fun p : J × J => PL (jsqrt p.1)) (q, K) :=
    AnalyticAt.comp (g := fun q : J => PL (jsqrt q)) (f := Prod.fst) (x := (q, K))
      (analyticAt_PL_jsqrt hq) analyticAt_fst
  have h2 : AnalyticAt ℝ (fun p : J × J => PL (jsqrt p.2)) (q, K) :=
    AnalyticAt.comp (g := fun q : J => PL (jsqrt q)) (f := Prod.snd) (x := (q, K))
      (analyticAt_PL_jsqrt hK) analyticAt_snd
  have h3 : AnalyticAt ℝ (fun x : J => PL (jisqrt x)) (score J q K) :=
    AnalyticAt.comp (g := PL) (analyticAt_PL _) (analyticAt_jisqrt (score_mem hq hK))
  have h4 : AnalyticAt ℝ (fun p : J × J => PL (jisqrt (score J p.1 p.2))) (q, K) :=
    AnalyticAt.comp (g := fun x : J => PL (jisqrt x)) (f := fun p : J × J => score J p.1 p.2)
      (x := (q, K)) h3 (analyticAt_score hq)
  exact analyticAt_clm_comp h4 (analyticAt_clm_comp h1 h2)

lemma analyticAt_UL_left {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) :
    AnalyticAt ℝ (fun q : J => UL q K) q :=
  (analyticAt_UL hq hK).comp (f := fun q : J => (q, K)) (analyticAt_id.prod analyticAt_const)

/-- The differential `A_K(h) = D_q U(e, K)[h]` of the transporter at the identity query. -/
noncomputable def Ac (K : J) : J →L[ℝ] J →L[ℝ] J := fderiv ℝ (fun q : J => UL q K) e

lemma hasFDerivAt_UL {K : J} (hK : K ∈ ocone J) :
    HasFDerivAt (fun q : J => UL q K) (Ac K) e :=
  (analyticAt_UL_left e_mem_ocone hK).differentiableAt.hasFDerivAt

omit [TraceForm J] in
lemma hasDerivAt_jexp_smul (h : J) : HasDerivAt (fun t : ℝ => jexp (t • h)) h 0 := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame h
  have h1 : (fun t : ℝ => jexp (t • F.diag a)) = fun t => ∑ i, Real.exp (t * a i) • F.c i := by
    funext t; rw [← F.diag_smul, jexp_diag]; rfl
  rw [h1]
  refine (HasDerivAt.fun_sum fun i _ =>
    (((hasDerivAt_id' (0 : ℝ)).mul_const (a i)).exp).smul_const (F.c i)).congr_deriv ?_
  rw [F.diag_def]
  exact sum_congr rfl fun i _ => by simp

/-- `A_K(h)` is the derivative of the transporter along the curve `t ↦ exp_J (t h)`. -/
lemma hasDerivAt_UL_jexp {K : J} (hK : K ∈ ocone J) (h : J) :
    HasDerivAt (fun t : ℝ => UL (jexp (t • h)) K) (Ac K h) 0 := by
  have h1 : HasFDerivAt (fun q : J => UL q K) (Ac K) (jexp ((0 : ℝ) • h)) := by
    simpa using hasFDerivAt_UL hK
  exact h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_jexp_smul h)

/-- `U(e, K) = id`. -/
lemma transporter_e {K : J} (hK : K ∈ ocone J) : transporter e K = LinearMap.id := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame K
  rw [← F.diag_one]
  exact transporter_diag F (fun _ => one_pos) (F.diag_mem_ocone.1 hK)

lemma UL_e {K : J} (hK : K ∈ ocone J) : UL e K = 1 := by
  rw [UL, transporter_e hK]; rfl

omit [TraceForm J] in
/-- The derivative at the identity of a curve of automorphisms is a derivation. -/
lemma deriv_mem_Der {γ : ℝ → J →L[ℝ] J} {X : J →L[ℝ] J} (h : HasDerivAt γ X 0) (h0 : γ 0 = 1)
    (hγ : ∀ t x y, γ t (x ∘ⱼ y) = γ t x ∘ⱼ γ t y) : X.toLinearMap ∈ Der J := by
  intro x y
  have h1 := h.clm_apply (hasDerivAt_const (0 : ℝ) (x ∘ⱼ y))
  have h2 := (h.clm_apply (hasDerivAt_const (0 : ℝ) x)).jmul
    (h.clm_apply (hasDerivAt_const (0 : ℝ) y))
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hγ t x y))
  simpa [h0] using h3

/-- `A_K(h)` is a derivation of `J`. -/
theorem Ac_mem_Der {K : J} (hK : K ∈ ocone J) (h : J) : (Ac K h).toLinearMap ∈ Der J :=
  deriv_mem_Der (hasDerivAt_UL_jexp hK h) (by simp [UL_e hK])
    fun t => transporter_mul (jexp_mem_ocone (t • h)) hK

/-! ### The matrix entries of the derivative -/

omit [TraceForm J] in
lemma P_jsqrt_mul_self [TraceForm J] {x : J} (hx : x ∈ cone J) :
    PL (jsqrt x) * PL (jsqrt x) = PL x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  have h : P (jsqrt (F.diag a)) ∘ₗ P (jsqrt (F.diag a)) = P (F.diag a) := by
    rw [jsqrt_diag, P_diag_mul]; congr 2; funext i
    exact Real.mul_self_sqrt (F.diag_mem_cone.1 hx i)
  ext y; exact LinearMap.congr_fun h y

/-- The two linear equations for `D = A_K(h)`: with `s = P(K^{1/2})` there is an operator `Y` such
that `L_h s = Y + s D` and `Y s + s Y = L_h s² + s² L_h`. -/
lemma Ac_equations {K : J} (hK : K ∈ ocone J) (h : J) : ∃ Y : J →L[ℝ] J,
    clm (L h) * PL (jsqrt K) = Y + PL (jsqrt K) * Ac K h ∧
    Y * PL (jsqrt K) + PL (jsqrt K) * Y =
      clm (L h) * (PL (jsqrt K) * PL (jsqrt K)) + PL (jsqrt K) * PL (jsqrt K) * clm (L h) := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  set s := PL (jsqrt K) with hs
  have hq : ∀ t : ℝ, jexp (t • h) ∈ ocone J := fun t => jexp_mem_ocone _
  have hG : ∀ t : ℝ, PL (jsqrt (jexp (t • h))) = NormedSpace.exp (t • clm (L h)) := fun t => by
    rw [PL, P_jsqrt_eq_opExp (hq t), jlog_jexp, map_smul]; rfl
  have h1 : HasDerivAt (fun t : ℝ => PL (jsqrt (jexp (t • h)))) (clm (L h)) 0 := by
    have := hasDerivAt_exp_smul_const (clm (L h)) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hG)
  have hG0 : PL (jsqrt (jexp ((0 : ℝ) • h))) = 1 := by rw [hG]; simp
  have h2 := hasDerivAt_UL_jexp hK h
  have hS0 : score J (jexp ((0 : ℝ) • h)) K = K := by simp [score]
  have h3 : DifferentiableAt ℝ (fun t : ℝ => PL (jsqrt (score J (jexp (t • h)) K))) 0 := by
    have e1 : DifferentiableAt ℝ (fun p : J × J => score J p.1 p.2) (jexp ((0 : ℝ) • h), K) :=
      (analyticAt_score (hq 0)).differentiableAt
    have e2 : DifferentiableAt ℝ (fun t : ℝ => (jexp (t • h), K)) 0 :=
      (hasDerivAt_jexp_smul h).differentiableAt.prodMk (differentiableAt_const K)
    have e3 := e1.comp (0 : ℝ) e2
    have e4 : DifferentiableAt ℝ (jsqrt (J := J)) (score J (jexp ((0 : ℝ) • h)) K) :=
      (analyticAt_jsqrt (score_mem (hq 0) hK)).differentiableAt
    exact (analyticAt_PL _).differentiableAt.comp (0 : ℝ) (e4.comp (0 : ℝ) e3)
  refine ⟨deriv (fun t : ℝ => PL (jsqrt (score J (jexp (t • h)) K))) 0, ?_, ?_⟩
  · have e1 := (h1.mul_const s).unique
      ((h3.hasDerivAt.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    · rw [hS0, zero_smul, jexp_zero, UL_e hK, mul_one] at e1; exact e1
    · ext x; exact LinearMap.congr_fun (polar_factorization (hq t) hK).1 x
  · have e1 := (h3.hasDerivAt.mul h3.hasDerivAt).unique
      ((((h1.mul_const (s * s)).mul h1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_))
    · rw [hS0, hG0, mul_one, one_mul] at e1; exact e1
    · have e2 := fundamental_formula (jsqrt (jexp (t • h))) K
      change PL _ * PL _ = PL _ * (s * s) * PL _
      rw [P_jsqrt_mul_self (ocone_subset (score_mem (hq t) hK)),
        P_jsqrt_mul_self (ocone_subset hK)]
      ext x; exact LinearMap.congr_fun e2 x

/-- The matrix entries of `A_K(h)` on eigenvectors of `P(K^{1/2})`. -/
lemma inner_Ac {K : J} (hK : K ∈ ocone J) (h : J) {v w : J} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hv : P (jsqrt K) v = σ • v) (hw : P (jsqrt K) w = τ • w) :
    ⟪Ac K h v, w⟫_ℝ = (σ - τ) / (σ + τ) * ⟪h ∘ⱼ v, w⟫_ℝ := by
  obtain ⟨Y, h1, h2⟩ := Ac_equations hK h
  have hs : ∀ x, ⟪P (jsqrt K) x, w⟫_ℝ = τ * ⟪x, w⟫_ℝ := fun x => by
    rw [inner_P, hw, inner_smul_right]
  have e1 : h ∘ⱼ P (jsqrt K) v = Y v + P (jsqrt K) (Ac K h v) := congrArg (fun A => A v) h1
  have e2 : Y (P (jsqrt K) v) + P (jsqrt K) (Y v) =
      h ∘ⱼ P (jsqrt K) (P (jsqrt K) v) + P (jsqrt K) (P (jsqrt K) (h ∘ⱼ v)) :=
    congrArg (fun A => A v) h2
  have e3 := congrArg (fun x => ⟪x, w⟫_ℝ) e1
  have e4 := congrArg (fun x => ⟪x, w⟫_ℝ) e2
  simp only [hv, map_smul, inner_add_left, inner_smul_left, hs, RCLike.conj_to_real] at e3 e4
  have h5 : σ + τ ≠ 0 := by positivity
  have h6 : τ * ((σ + τ) * ⟪Ac K h v, w⟫_ℝ) = τ * ((σ - τ) * ⟪h ∘ⱼ v, w⟫_ℝ) := by
    linear_combination (-(σ + τ)) * e3 - e4
  rw [div_mul_eq_mul_div, eq_div_iff h5]
  linear_combination mul_left_cancel₀ hτ.ne' h6

/-! ### Lemma 9.10 -/

/-- The contrast coefficient `α = (√a - √b) / (2 (√a + √b))`. -/
noncomputable def contrast (a b : ℝ) : ℝ := (√a - √b) / (2 * (√a + √b))

lemma contrast_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : contrast a b = 0 ↔ a = b := by
  have h1 := Real.sqrt_pos.2 ha
  have h2 := Real.sqrt_pos.2 hb
  rw [contrast, div_eq_zero_iff, sub_eq_zero, Real.sqrt_inj ha.le hb.le]
  exact ⟨fun h => h.resolve_right (by positivity), Or.inl⟩

section
variable [LinearOrder ι]

omit [EuclideanJordan J] [FiniteDimensional ℝ J] [Fintype ι] [LinearOrder ι] [TraceForm J] in
/-- Two vectors are equal if their inner products with the frame and with the blocks agree. -/
lemma Frame.ext_inner [EuclideanJordan J] [FiniteDimensional ℝ J] [TraceForm J] [Fintype ι]
    [LinearOrder ι] (F : Frame J ι) {x y : J} (hc : ∀ l, ⟪x, F.c l⟫_ℝ = ⟪y, F.c l⟫_ℝ)
    (hb : ∀ p : Pair ι, ∀ w ∈ F.blk p.1.1 p.1.2, ⟪x, w⟫_ℝ = ⟪y, w⟫_ℝ) : x = y := by
  rw [← sub_eq_zero]
  refine F.eq_zero_of_components (fun i => ?_) fun p => ?_
  · rw [inner_sub_left, hc, sub_self]
  · have h1 := F.proj_mem p.ne (x - y)
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← F.inner_proj_proj, real_inner_comm, inner_sub_left,
      hb p _ h1, sub_self]

omit [TraceForm J] in
/-- A derivation that vanishes on a frame and has no component inside a Peirce block is zero. -/
lemma Frame.der_eq_zero (F : Frame J ι) {D : J →ₗ[ℝ] J} (hD : D ∈ Der J)
    (hc : ∀ k, D (F.c k) = 0)
    (hb : ∀ p : Pair ι, ∀ v ∈ F.blk p.1.1 p.1.2, ∀ w ∈ F.blk p.1.1 p.1.2, ⟪D v, w⟫_ℝ = 0) :
    D = 0 := by
  refine Frame.linearMap_ext_pair (F := F) (fun k => by rw [hc]; rfl) fun p v hv => ?_
  have h1 : ∀ k, F.c k ∘ⱼ v = (1 / 2 : ℝ) • v → F.c k ∘ⱼ D v = (1 / 2 : ℝ) • D v := fun k hk => by
    have h2 := hD (F.c k) v
    rw [hk, map_smul, hc, map_zero, LinearMap.zero_apply, zero_add] at h2
    exact h2.symm
  obtain ⟨h2, h3⟩ := Frame.mem_blk.1 hv
  exact inner_self_eq_zero.1 (hb p v hv _ (Frame.mem_blk.2 ⟨h1 _ h2, h1 _ h3⟩))

omit [FiniteDimensional ℝ J] [TraceForm J] in
/-- `[L_z, L_{c_i}]` has no component inside a Peirce block. -/
lemma Frame.inner_frameDer_blk (F : Frame J ι) (z : J) (i : ι) (p : Pair ι) {v w : J}
    (hv : v ∈ F.blk p.1.1 p.1.2) (hw : w ∈ F.blk p.1.1 p.1.2) :
    ⟪frameDer z (F.c i) v, w⟫_ℝ = 0 := by
  rw [frameDer_apply, F.c_mul_blk p.ne i hv, inner_smul_left, inner_sub_left, inner_L (F.c i),
    F.c_mul_blk p.ne i hw, map_smul, inner_smul_left, inner_smul_right]
  simp

omit [TraceForm J] [LinearOrder ι] in
lemma Frame.P_jsqrt_c (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (k : ι) :
    P (jsqrt (F.diag κ)) (F.c k) = κ k • F.c k := by
  rw [jsqrt_diag, F.P_diag_c, Real.mul_self_sqrt (hκ k).le]

omit [TraceForm J] in
lemma Frame.P_jsqrt_blk (F : Frame J ι) (κ : ι → ℝ) (p : Pair ι) {v : J}
    (hv : v ∈ F.blk p.1.1 p.1.2) :
    P (jsqrt (F.diag κ)) v = (√(κ p.1.1) * √(κ p.1.2)) • v := by
  rw [jsqrt_diag, F.P_diag_blk p.ne _ hv]

/-- The values of `A_K(h)` on the frame, for `h ∈ J_ij`. -/
lemma Ac_frame (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (p : Pair ι) {h : J}
    (hh : h ∈ F.blk p.1.1 p.1.2) (k : ι) :
    Ac (F.diag κ) h (F.c k) =
      frameDer (contrast (κ p.1.1) (κ p.1.2) • h) (F.c p.1.1) (F.c k) := by
  have hK := F.diag_mem_ocone.2 hκ
  have hu : ∀ i, 0 < √(κ i) := fun i => Real.sqrt_pos.2 (hκ i)
  rw [F.frameDer_c p.ne (Submodule.smul_mem _ _ hh)]
  have hk : h ∘ⱼ F.c k = (if k = p.1.1 ∨ k = p.1.2 then (1 / 2 : ℝ) else 0) • h := by
    rw [jcomm, F.c_mul_blk p.ne k hh]
  refine F.ext_inner (fun l => ?_) fun q w hw => ?_
  · rw [inner_Ac hK h (hκ k) (hκ l) (F.P_jsqrt_c hκ k) (F.P_jsqrt_c hκ l), hk, inner_smul_left,
      inner_smul_left, inner_smul_left, real_inner_comm, F.inner_c_blk p.ne l hh]
    simp
  · rw [inner_Ac hK h (hκ k) (mul_pos (hu _) (hu _)) (F.P_jsqrt_c hκ k) (F.P_jsqrt_blk κ q hw), hk,
      inner_smul_left, inner_smul_left, inner_smul_left]
    by_cases hq : q = p
    · subst hq
      have h1 := (hu q.1.1).ne'
      have h2 := (hu q.1.2).ne'
      have h3 : √(κ q.1.1) + √(κ q.1.2) ≠ 0 := (add_pos (hu _) (hu _)).ne'
      have e1 : κ q.1.1 = √(κ q.1.1) * √(κ q.1.1) := (Real.mul_self_sqrt (hκ _).le).symm
      have e2 : κ q.1.2 = √(κ q.1.2) * √(κ q.1.2) := (Real.mul_self_sqrt (hκ _).le).symm
      have hne := q.ne
      rcases eq_or_ne k q.1.1 with rfl | hk1
      · have : κ q.1.1 + √(κ q.1.1) * √(κ q.1.2) = √(κ q.1.1) * (√(κ q.1.1) + √(κ q.1.2)) := by
          rw [mul_add, ← e1]
        have h4 : κ q.1.1 - √(κ q.1.1) * √(κ q.1.2) = √(κ q.1.1) * (√(κ q.1.1) - √(κ q.1.2)) := by
          rw [mul_sub, ← e1]
        rw [this, h4, mul_div_mul_left _ _ h1, contrast]
        simp only [hne, true_or, ite_true, ite_false, RCLike.conj_to_real]
        field_simp; ring
      · rcases eq_or_ne k q.1.2 with rfl | hk2
        · have : κ q.1.2 + √(κ q.1.1) * √(κ q.1.2) = √(κ q.1.2) * (√(κ q.1.1) + √(κ q.1.2)) := by
            rw [mul_add, ← e2]; ring
          have h4 : κ q.1.2 - √(κ q.1.1) * √(κ q.1.2) =
              √(κ q.1.2) * (√(κ q.1.2) - √(κ q.1.1)) := by
            rw [mul_sub, ← e2]; ring
          rw [this, h4, mul_div_mul_left _ _ h2, contrast]
          simp only [hne.symm, or_true, ite_true, ite_false, RCLike.conj_to_real]
          field_simp; ring
        · simp [hk1, hk2]
    · have h1 : ⟪h, w⟫_ℝ = 0 := by
        refine F.inner_blk_blk p.ne q.ne ?_ ?_ hh hw
        · rintro ⟨h1, h2⟩; exact hq (Subtype.ext (Prod.ext h1.symm h2.symm))
        · rintro ⟨h1, h2⟩
          have h3 := p.2
          rw [h1, h2] at h3
          exact absurd h3 q.2.not_gt
      rw [h1]; ring

/-- Lemma 9.10 for the Fréchet derivative: for `K = ∑ κ_k c_k` and `h ∈ J_ij`,
`A_K(h) = 4 [L_z, L_{c_i}]` with `z = (√κ_i - √κ_j) / (2 (√κ_i + √κ_j)) h`. -/
theorem Ac_blk (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (p : Pair ι) {h : J}
    (hh : h ∈ F.blk p.1.1 p.1.2) :
    (Ac (F.diag κ) h).toLinearMap =
      frameDer (contrast (κ p.1.1) (κ p.1.2) • h) (F.c p.1.1) := by
  have hK := F.diag_mem_ocone.2 hκ
  rw [← sub_eq_zero]
  refine F.der_eq_zero ((Der J).sub_mem (Ac_mem_Der hK h) (frameDer_mem _ _)) (fun k => ?_)
    fun q v hv w hw => ?_
  · rw [LinearMap.sub_apply, sub_eq_zero]; exact Ac_frame F hκ p hh k
  · have hs : 0 < √(κ q.1.1) * √(κ q.1.2) :=
      mul_pos (Real.sqrt_pos.2 (hκ _)) (Real.sqrt_pos.2 (hκ _))
    rw [LinearMap.sub_apply, inner_sub_left, F.inner_frameDer_blk _ _ q hv hw, sub_zero]
    refine (inner_Ac hK h hs hs (F.P_jsqrt_blk κ q hv) (F.P_jsqrt_blk κ q hw)).trans ?_
    rw [sub_self, zero_div, zero_mul]

/-- Lemma 9.10 (rank-two polar derivative): for `K = ∑ κ_k c_k ∈ Ω`, `h ∈ J_ij` and
`q(t) = exp_J (t h)`, the derivative of `t ↦ U(q(t), K)` at `0` is `4 [L_z, L_{c_i}]` with
`z = (√κ_i - √κ_j) / (2 (√κ_i + √κ_j)) h`. -/
theorem polar_derivative (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (p : Pair ι) {h : J}
    (hh : h ∈ F.blk p.1.1 p.1.2) :
    HasDerivAt (fun t : ℝ => UL (jexp (t • h)) (F.diag κ))
      (clm (frameDer (contrast (κ p.1.1) (κ p.1.2) • h) (F.c p.1.1))) 0 := by
  have h1 := hasDerivAt_UL_jexp (F.diag_mem_ocone.2 hκ) h
  have h2 : Ac (F.diag κ) h = clm (frameDer (contrast (κ p.1.1) (κ p.1.2) • h) (F.c p.1.1)) := by
    ext x; exact LinearMap.congr_fun (Ac_blk F hκ p hh) x
  rwa [h2] at h1

omit [LinearOrder ι] in
/-- `A_K` vanishes on the diagonal of the frame of `K`. -/
theorem Ac_diag (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (a : ι → ℝ) :
    Ac (F.diag κ) (F.diag a) = 0 := by
  have h1 := hasDerivAt_UL_jexp (F.diag_mem_ocone.2 hκ) (F.diag a)
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (1 : J →L[ℝ] J)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  change UL _ _ = 1
  rw [← F.diag_smul, jexp_diag, UL, transporter_diag F (fun _ => Real.exp_pos _) hκ]; rfl

end

/-! ### Corollary 9.4 -/

/-- Corollary 9.4: the transporter is trivial exactly on the frameless carriers. The following are
equivalent: (a) `U(q, K) = id` for all `q, K ∈ Ω`; (b) `U(·, K)` is constant on `Ω` for every `K ∈
Ω`; (c) `J ≅ ℝ^r`. -/
theorem transporter_trivial_iff : List.TFAE [
    ∀ q ∈ ocone J, ∀ K ∈ ocone J, transporter q K = LinearMap.id,
    ∀ K ∈ ocone J, ∀ q ∈ ocone J, ∀ q' ∈ ocone J, transporter q K = transporter q' K,
    IsSimplicial J] := by
  tfae_have 1 → 2 := fun h K hK q hq q' hq' => by rw [h q hq K hK, h q' hq' K hK]
  tfae_have 3 → 1 := fun h q hq K hK => transporter_simplicial h hq hK
  tfae_have 2 → 3 := fun h => by
    have h1 : (∃ F : Frame J (Fin (rank J)), ∀ i j : Fin (rank J), i ≠ j → F.blk i j = ⊥) ↔
      IsSimplicial J := frameless_iff.out 4 6
    rw [← h1]
    obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
    refine ⟨F, ?_⟩
    have key : ∀ p : Pair (Fin (rank J)), F.blk p.1.1 p.1.2 = ⊥ := fun p => by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      let κ : Fin (rank J) → ℝ := fun k => if k = p.1.1 then 2 else 1
      have hκ : ∀ i, 0 < κ i := fun i => by simp only [κ]; split_ifs <;> norm_num
      have hK := F.diag_mem_ocone.2 hκ
      have h2 := (polar_derivative F hκ p hv).unique
        ((hasDerivAt_const (0 : ℝ) (UL e (F.diag κ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by
            simp only [UL]
            rw [h _ hK _ (jexp_mem_ocone _) _ e_mem_ocone]))
      have h3 := congrArg (fun A : J →L[ℝ] J => A (F.c p.1.1)) h2
      simp only [clm_apply] at h3
      rw [F.frameDer_c p.ne (Submodule.smul_mem _ _ hv)] at h3
      simp only [p.ne, ite_true, ite_false, sub_zero, one_smul] at h3
      refine (smul_eq_zero.1 h3).resolve_left fun h4 => ?_
      rw [contrast_eq_zero (hκ _) (hκ _)] at h4
      simp only [κ, p.ne.symm, ite_true, ite_false] at h4
      norm_num at h4
    intro i j hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact key ⟨(i, j), h'⟩
    · rw [F.blk_comm]; exact key ⟨(j, i), h'⟩
  tfae_finish

/-- Corollary 9.4: on a frameless carrier the normalized effects do not depend on the query, and the
normalization removes exactly `S = q ∘ K`. -/
theorem simplicial_effects (h : IsSimplicial J) {m : Type*} [Fintype m] {q : J} (hq : q ∈ ocone J)
    {k : m → J} (hK : ∑ j, k j ∈ ocone J) :
    (∀ j, effect (fun i => P (jsqrt q) (k i)) j = effect k j) ∧
      score J q (∑ j, k j) = q ∘ⱼ ∑ j, k j := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [(transport_effects hq hK).2.2.2 j, transporter_simplicial h hq hK]; rfl
  · have h1 : (∃ F : Frame J (Fin (rank J)), ∀ i j : Fin (rank J), i ≠ j → F.blk i j = ⊥) ↔
      IsSimplicial J := frameless_iff.out 4 6
    obtain ⟨F, hF⟩ := h1.2 h
    obtain ⟨a, rfl⟩ := F.exists_diag_of_frameless hF q
    obtain ⟨b, hb⟩ := F.exists_diag_of_frameless hF (∑ j, k j)
    rw [hb, score_diag F fun i => (F.diag_mem_ocone.1 hq i).le, F.diag_mul]

end GibbsChart
