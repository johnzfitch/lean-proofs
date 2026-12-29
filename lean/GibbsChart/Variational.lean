/-
"Softmax Beyond the Simplex", Section 6: the overlap matrix (Definition 6.2, Lemma 6.3), the Gibbs
variational theorem (Theorem 6.4) and the Jordan relative entropy (Corollary 6.5).

The proof of 6.4 is shorter than the one in the paper. For `p` in the closed cone and `q` in the
open cone with overlap matrix `M`,
`η(p) - ⟨p, log q⟩ - tr p + tr q = ∑ M_ij (μ_j log μ_j - μ_j log w_i - μ_j + w_i)`,
where every term is nonnegative and vanishes only if `M_ij = 0` or `w_i = μ_j`. In the case of
equality `‖p - q‖² = ∑ M_ij (w_i - μ_j)² = 0`. This is Corollary 6.5, and Theorem 6.4 is the case
`q = Γ_J(x)`.
-/
import GibbsChart.DirectSum
import GibbsChart.Temperature
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The overlap matrix -/

/-- Definition 6.2: the overlap matrix `M_ij = ⟨c_i, d_j⟩` of two frames. -/
noncomputable def overlap (F : Frame J ι) (G : Frame J κ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => ⟪F.c i, G.c j⟫_ℝ

lemma overlap_apply (F : Frame J ι) (G : Frame J κ) (i : ι) (j : κ) :
    overlap F G i j = ⟪F.c i, G.c j⟫_ℝ := rfl

lemma overlap_nonneg (F : Frame J ι) (G : Frame J κ) (i : ι) (j : κ) : 0 ≤ overlap F G i j :=
  (G.prim j).idem.inner_nonneg (F.prim i).mem_cone

variable [TraceForm J]

lemma overlap_row (F : Frame J ι) (G : Frame J κ) (i : ι) : ∑ j, overlap F G i j = 1 := by
  simp only [overlap_apply]
  rw [← inner_sum, G.sum_eq]; exact (F.prim i).tr

lemma overlap_col (F : Frame J ι) (G : Frame J κ) (j : κ) : ∑ i, overlap F G i j = 1 := by
  simp only [overlap_apply]
  rw [F.sum_inner]; exact (G.prim j).tr

omit [TraceForm J] in
lemma inner_diag_diag (F : Frame J ι) (G : Frame J κ) (a : ι → ℝ) (b : κ → ℝ) :
    ⟪F.diag a, G.diag b⟫_ℝ = ∑ i, ∑ j, a i * b j * overlap F G i j := by
  rw [F.inner_diag_right]
  refine sum_congr rfl fun i _ => ?_
  rw [Frame.diag, inner_sum, mul_sum]
  exact sum_congr rfl fun j _ => by rw [inner_smul_right, overlap_apply]; ring

section
variable [DecidableEq ι]

/-- Lemma 6.3: the overlap matrix is doubly stochastic. -/
theorem overlap_doublyStochastic (F G : Frame J ι) : overlap F G ∈ doublyStochastic ℝ ι :=
  mem_doublyStochastic_iff_sum.2 ⟨overlap_nonneg F G, overlap_row F G, overlap_col F G⟩

omit [TraceForm J] [DecidableEq ι] in
/-- Lemma 6.3, equation (10): `⟨f(x), g(y)⟩ = ∑ f(α_i) g(β_j) M_ij = f(α)ᵀ M g(β)`. -/
theorem overlap_pairing [FiniteDimensional ℝ J] (F : Frame J ι) (G : Frame J κ) (a : ι → ℝ)
    (b : κ → ℝ) (f g : ℝ → ℝ) :
    ⟪jfun f (F.diag a), jfun g (G.diag b)⟫_ℝ = ∑ i, ∑ j, f (a i) * g (b j) * overlap F G i j ∧
      ⟪jfun f (F.diag a), jfun g (G.diag b)⟫_ℝ =
        (f ∘ a) ⬝ᵥ (overlap F G).mulVec (g ∘ b) := by
  have h : ⟪jfun f (F.diag a), jfun g (G.diag b)⟫_ℝ =
      ∑ i, ∑ j, f (a i) * g (b j) * overlap F G i j := by
    rw [jfun_diag, jfun_diag, inner_diag_diag]
  refine ⟨h, h.trans ?_⟩
  simp only [dotProduct, Matrix.mulVec, mul_sum, Function.comp]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Two primitive idempotents with inner product 1 are equal. -/
lemma IsPrim.eq_of_inner {c d : J} (hc : IsPrim c) (hd : IsPrim d) (h : ⟪c, d⟫_ℝ = 1) : c = d := by
  have h1 : ‖c - d‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h, hc.norm, hd.norm]; norm_num
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

/-- Lemma 6.3: the overlap matrix is a permutation matrix exactly when the two frames coincide up
to order. -/
theorem overlap_perm_iff (F G : Frame J ι) (s : Equiv.Perm ι) :
    overlap F G = s.permMatrix ℝ ↔ F = G.reindex s := by
  constructor
  · intro h
    refine Frame.ext fun i => ?_
    have h1 : overlap F G i (s i) = 1 := by rw [h]; simp [Equiv.Perm.permMatrix]
    exact (F.prim i).eq_of_inner (G.prim _) h1
  · rintro rfl
    ext i j
    rw [overlap_apply, G.reindex_c, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    by_cases h : s i = j
    · subst h; rw [(G.prim _).inner_self]; simp
    · rw [G.inner_c h]; simp [h]

end

omit [EuclideanJordan J] [TraceForm J] [Fintype ι] [Fintype κ] in
/-- Lemma 6.3: the overlaps depend continuously on the two frames. -/
theorem overlap_continuous :
    Continuous fun q : (ι → J) × (κ → J) => Matrix.of fun i j => ⟪q.1 i, q.2 j⟫_ℝ :=
  continuous_matrix fun i j => by
    simp only [Matrix.of_apply]
    exact ((continuous_apply i).comp continuous_fst).inner
      ((continuous_apply j).comp continuous_snd)

/-! ### The scalar inequality -/

lemma klein_scalar {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 < w) :
    0 ≤ μ * Real.log μ - μ * Real.log w - μ + w ∧
      (μ * Real.log μ - μ * Real.log w - μ + w = 0 → μ = w) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · simp only [Real.log_zero, zero_mul, sub_zero, zero_add]
    exact ⟨hw.le, fun h => h.symm⟩
  · have h1 : Real.log (w / μ) = Real.log w - Real.log μ := Real.log_div hw.ne' hμ.ne'
    have hpos : 0 < w / μ := div_pos hw hμ
    have h3 : μ * (w / μ) = w := by field_simp
    refine ⟨?_, fun h => ?_⟩
    · have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hμ.le
      rw [h1, mul_sub, mul_sub, h3] at h2; linarith
    · by_contra hne
      have h4 : w / μ ≠ 1 := fun h' => hne (by rw [div_eq_one_iff_eq hμ.ne'] at h'; exact h'.symm)
      have h2 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hpos h4) hμ
      rw [h1, mul_sub, mul_sub, h3] at h2; linarith

/-! ### Entropy and relative entropy -/

variable [FiniteDimensional ℝ J]

/-- The spectral negative entropy `η_J(p) = tr h(p)` with `h(t) = t log t`, `h(0) = 0`. -/
noncomputable def eta (p : J) : ℝ := tr (jfun (fun t => t * Real.log t) p)

/-- The Jordan entropy `S_J = -η_J`. -/
noncomputable def entropy (p : J) : ℝ := -eta p

/-- The Jordan relative entropy `D_J(p ‖ q) = η_J(p) - ⟨p, log_J q⟩`. -/
noncomputable def relEnt (p q : J) : ℝ := eta p - ⟪p, jlog q⟫_ℝ

lemma eta_diag (F : Frame J ι) (a : ι → ℝ) : eta (F.diag a) = ∑ i, a i * Real.log (a i) := by
  rw [eta, jfun_diag, F.tr_diag]

/-- The relative entropy as a sum over the overlap matrix. -/
lemma relEnt_eq_sum (F : Frame J ι) (G : Frame J κ) (w : ι → ℝ) (μ : κ → ℝ) :
    relEnt (G.diag μ) (F.diag w) - tr (G.diag μ) + tr (F.diag w) =
      ∑ i, ∑ j, overlap F G i j *
        (μ j * Real.log (μ j) - μ j * Real.log (w i) - μ j + w i) := by
  have h1 : eta (G.diag μ) = ∑ i, ∑ j, overlap F G i j * (μ j * Real.log (μ j)) := by
    rw [eta_diag, sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, overlap_col, one_mul]
  have h2 : tr (G.diag μ) = ∑ i, ∑ j, overlap F G i j * μ j := by
    rw [G.tr_diag, sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, overlap_col, one_mul]
  have h3 : tr (F.diag w) = ∑ i, ∑ j, overlap F G i j * w i := by
    rw [F.tr_diag]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, overlap_row, one_mul]
  rw [relEnt, jlog_diag, real_inner_comm, inner_diag_diag, h1, h2, h3]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The inequality `D_J(p ‖ q) ≥ tr p - tr q` for `p` in the closed and `q` in the open cone, with
equality only for `p = q`. -/
theorem relEnt_ge {p q : J} (hp : p ∈ cone J) (hq : q ∈ ocone J) :
    tr p - tr q ≤ relEnt p q ∧ (relEnt p q = tr p - tr q → p = q) := by
  obtain ⟨n, F, w, rfl⟩ := exists_frame q
  obtain ⟨m, G, μ, rfl⟩ := exists_frame p
  have hw := F.diag_mem_ocone.1 hq
  have hμ := G.diag_mem_cone.1 hp
  have h := relEnt_eq_sum F G w μ
  have hnn : ∀ i j, 0 ≤ overlap F G i j *
      (μ j * Real.log (μ j) - μ j * Real.log (w i) - μ j + w i) := fun i j =>
    mul_nonneg (overlap_nonneg F G i j) (klein_scalar (hμ j) (hw i)).1
  have h0 : 0 ≤ ∑ i, ∑ j, overlap F G i j *
      (μ j * Real.log (μ j) - μ j * Real.log (w i) - μ j + w i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hnn i j
  refine ⟨by linarith, fun heq => ?_⟩
  rw [heq] at h
  have h1 : ∑ i, ∑ j, overlap F G i j *
      (μ j * Real.log (μ j) - μ j * Real.log (w i) - μ j + w i) = 0 := by linarith
  have h2 : ∀ i j, overlap F G i j * (w i - μ j) ^ 2 = 0 := fun i j => by
    have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => hnn i j).1 h1 i
      (mem_univ i)
    have h4 := (sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1 h3 j (mem_univ j)
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rw [h5, zero_mul]
    · rw [(klein_scalar (hμ j) (hw i)).2 h5, sub_self]; ring
  have h3 : ‖G.diag μ - F.diag w‖ ^ 2 = ∑ i, ∑ j, overlap F G i j * (w i - μ j) ^ 2 := by
    have e1 : ⟪G.diag μ, G.diag μ⟫_ℝ = ∑ i, ∑ j, overlap F G i j * (μ j * μ j) := by
      rw [G.inner_diag, sum_comm]
      exact sum_congr rfl fun j _ => by rw [← sum_mul, overlap_col, one_mul]
    have e2 : ⟪F.diag w, F.diag w⟫_ℝ = ∑ i, ∑ j, overlap F G i j * (w i * w i) := by
      rw [F.inner_diag]
      exact sum_congr rfl fun i _ => by rw [← sum_mul, overlap_row, one_mul]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, e1, e2,
      real_inner_comm, inner_diag_diag, mul_sum]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [h2, sum_const_zero] at h3
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

lemma relEnt_self {q : J} (hq : q ∈ ocone J) : relEnt q q = 0 := by
  obtain ⟨n, F, w, rfl⟩ := exists_frame q
  rw [relEnt, eta_diag, jlog_diag, F.inner_diag, sub_self]

/-- Corollary 6.5: `D_J(p ‖ q) ≥ 0` for `p` in the closed and `q` in the open state space, with
equality if and only if `p = q`. -/
theorem relEnt_nonneg {p q : J} (hp : p ∈ state J) (hq : q ∈ stateO J) :
    0 ≤ relEnt p q ∧ (relEnt p q = 0 ↔ p = q) := by
  have h := relEnt_ge hp.1 hq.1
  rw [hp.2, hq.2, sub_self] at h
  exact ⟨h.1, h.2, fun h' => by rw [h', relEnt_self hq.1]⟩

omit [FiniteDimensional ℝ J] [TraceForm J] [EuclideanJordan J] [InnerProductSpace ℝ J]
  [NormedAddCommGroup J] in
/-- Corollary 6.5, the case `J = ℝⁿ`: the relative entropy is the Kullback-Leibler divergence
`∑ p_i log (p_i / q_i)`. A term with `p_i = 0` is zero. -/
theorem relEnt_eucl {q : EuclideanSpace ℝ ι} (hq : ∀ i, 0 < q i) (p : EuclideanSpace ℝ ι) :
    relEnt p q = ∑ i, p i * Real.log (p i / q i) := by
  classical
  have h : relEnt ((stdFrame (ι := ι)).diag p) ((stdFrame (ι := ι)).diag q) =
      ∑ i, p i * Real.log (p i / q i) := by
    rw [relEnt, eta_diag, jlog_diag, (stdFrame (ι := ι)).inner_diag, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (p i) 0 with h0 | h0
    · simp [h0]
    · rw [Real.log_div h0 (hq i).ne']; ring
  rwa [stdFrame_diag, stdFrame_diag] at h

variable [Nontrivial J]

/-- Corollary 6.5: `Ψ_J(x) - ⟨x, p⟩ + η_J(p) = D_J(p ‖ Γ_J(x))` for `p` of trace one. -/
theorem logPart_sub_inner_add_eta {p : J} (hp : tr p = 1) (x : J) :
    logPart J x - ⟪x, p⟫_ℝ + eta p = relEnt p (gibbs x) := by
  rw [relEnt, jlog_gibbs, inner_sub_right, inner_smul_right, real_inner_comm,
    show ⟪p, (e : J)⟫_ℝ = 1 from hp]
  ring

/-! ### Theorem 6.4 -/

/-- Theorem 6.4, the inequality, with its equality case. -/
lemma inner_sub_eta_le (x : J) {p : J} (hp : p ∈ state J) :
    ⟪x, p⟫_ℝ - eta p ≤ logPart J x ∧ (⟪x, p⟫_ℝ - eta p = logPart J x ↔ p = gibbs x) := by
  have h1 := relEnt_nonneg hp (gibbs_mem_stateO x)
  rw [← logPart_sub_inner_add_eta hp.2] at h1
  refine ⟨by linarith [h1.1], ?_⟩
  rw [← h1.2]
  constructor <;> intro h <;> linarith

/-- Theorem 6.4 (Gibbs variational theorem): `Ψ_J(x) = max_{p ∈ B_J} (⟨x, p⟩ - η_J(p))`, and
`Γ_J(x)` is the unique maximizer. -/
theorem gibbs_variational (x : J) :
    IsGreatest ((fun p => ⟪x, p⟫_ℝ - eta p) '' state J) (logPart J x) ∧
      ∀ p ∈ state J, ⟪x, p⟫_ℝ - eta p = logPart J x ↔ p = gibbs x := by
  refine ⟨⟨⟨gibbs x, gibbs_mem_state x, ?_⟩, ?_⟩, fun p hp => (inner_sub_eta_le x hp).2⟩
  · exact (inner_sub_eta_le x (gibbs_mem_state x)).2.2 rfl
  · rintro _ ⟨p, hp, rfl⟩; exact (inner_sub_eta_le x hp).1

/-- Theorem 6.4: `Ψ_J` is convex on `J`. -/
theorem convexOn_logPart : ConvexOn ℝ Set.univ (logPart J) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hp := gibbs_mem_state (a • x + b • y)
  have h := (inner_sub_eta_le _ hp).2.2 rfl
  rw [← h, inner_add_left, inner_smul_left, inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (inner_sub_eta_le x hp).1 ha
  have h2 := mul_le_mul_of_nonneg_left (inner_sub_eta_le y hp).1 hb
  simp only [conj_trivial, smul_eq_mul]
  have h3 : eta (gibbs (a • x + b • y)) = a * eta (gibbs (a • x + b • y)) +
      b * eta (gibbs (a • x + b • y)) := by rw [← add_mul, hab, one_mul]
  linarith

/-- Theorem 6.4: `Ψ_J` is strictly convex on `J₀`. -/
theorem strictConvexOn_logPart : StrictConvexOn ℝ (J0 J : Set J) (logPart J) := by
  refine ⟨(J0 J).convex, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ J0 J := (J0 J).add_mem ((J0 J).smul_mem a hx) ((J0 J).smul_mem b hy)
  have hp := gibbs_mem_state (a • x + b • y)
  have h := (inner_sub_eta_le _ hp).2.2 rfl
  have hne : ⟪x, gibbs (a • x + b • y)⟫_ℝ - eta (gibbs (a • x + b • y)) < logPart J x := by
    refine lt_of_le_of_ne (inner_sub_eta_le x hp).1 fun h' => hxy ?_
    have h1 := gibbs_diffeo.bijOn.injOn hz hx ((inner_sub_eta_le x hp).2.1 h')
    have h2 : b • (y - x) = 0 := by
      have : a = 1 - b := by linarith
      rw [this] at h1
      linear_combination (norm := module) h1
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hb.ne'
    · exact (sub_eq_zero.1 h3).symm
  rw [← h, inner_add_left, inner_smul_left, inner_smul_left]
  have h1 := mul_lt_mul_of_pos_left hne ha
  have h2 := mul_le_mul_of_nonneg_left (inner_sub_eta_le y hp).1 hb.le
  simp only [conj_trivial, smul_eq_mul]
  have h3 : eta (gibbs (a • x + b • y)) = a * eta (gibbs (a • x + b • y)) +
      b * eta (gibbs (a • x + b • y)) := by rw [← add_mul, hab, one_mul]
  linarith

/-- Theorem 6.4: `Ψ_J` is real-analytic. -/
theorem analyticOnNhd_logPart : AnalyticOnNhd ℝ (logPart J) Set.univ :=
  fun x _ => analyticAt_logPart x

/-- Theorem 6.4: `∇Ψ_J(x) = Γ_J(x)` for the trace inner product. The instance
`CompleteSpace J`, which Mathlib's gradient asks for, holds for every finite-dimensional `J`. -/
theorem hasGradientAt_logPart [CompleteSpace J] (x : J) :
    HasGradientAt (logPart J) (gibbs x) x :=
  hasFDerivAt_logPart x

omit [TraceForm J] [Nontrivial J] in
omit [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J] [FiniteDimensional ℝ J] in
lemma iSup_eq_top_of_unbounded {f : J → ℝ} (h : ∀ C : ℝ, ∃ x, C ≤ f x) :
    (⨆ x : J, (f x : EReal)) = ⊤ := by
  refine EReal.eq_top_iff_forall_lt _ |>.2 fun C => ?_
  obtain ⟨x, hx⟩ := h (C + 1)
  refine lt_of_lt_of_le ?_ (le_iSup (fun x : J => (f x : EReal)) x)
  exact_mod_cast lt_of_lt_of_le (lt_add_one C) hx

open Classical in
/-- Theorem 6.4: the Legendre--Fenchel conjugate `Ψ_J*(p) = sup_x (⟨x, p⟩ - Ψ_J(x))` equals
`η_J(p)` on the closed state space and `+∞` elsewhere. -/
theorem conjugate_logPart (p : J) :
    (⨆ x : J, ((⟪x, p⟫_ℝ - logPart J x : ℝ) : EReal)) =
      if p ∈ state J then ((eta p : ℝ) : EReal) else ⊤ := by
  split_ifs with hp
  · refine le_antisymm (iSup_le fun x => ?_) ?_
    · have := (inner_sub_eta_le x hp).1
      exact_mod_cast (by linarith : ⟪x, p⟫_ℝ - logPart J x ≤ eta p)
    · obtain ⟨n, F, μ, rfl⟩ := exists_frame p
      obtain ⟨h0, h1⟩ := F.diag_mem_state.1 hp
      -- the value at `x_ε = ∑ log(μ_i + ε) c_i`
      have hval : ∀ ε : ℝ, 0 < ε →
          ⟪F.diag fun i => Real.log (μ i + ε), F.diag μ⟫_ℝ -
            logPart J (F.diag fun i => Real.log (μ i + ε)) =
          ∑ i, μ i * Real.log (μ i + ε) - Real.log (1 + n * ε) := fun ε hε => by
        rw [F.inner_diag, logPart, tr_jexp_diag]
        congr 1
        · exact sum_congr rfl fun i _ => mul_comm _ _
        · congr 1
          rw [sum_congr rfl fun i _ => Real.exp_log (add_pos_of_nonneg_of_pos (h0 i) hε),
            sum_add_distrib, h1]
          simp
      have hlim : Filter.Tendsto
          (fun ε : ℝ => ∑ i, μ i * Real.log (μ i + ε) - Real.log (1 + n * ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (eta (F.diag μ))) := by
        have h2 : eta (F.diag μ) = ∑ i, μ i * Real.log (μ i + 0) - Real.log (1 + n * 0) := by
          rw [eta_diag]; simp
        rw [h2]
        refine (Filter.Tendsto.sub (tendsto_finsetSum _ fun i _ => ?_) ?_).mono_left
          nhdsWithin_le_nhds
        · rcases (h0 i).eq_or_lt with h | h
          · simp only [← h, zero_mul]; exact tendsto_const_nhds
          · have : ContinuousAt (fun ε : ℝ => μ i * Real.log (μ i + ε)) 0 :=
              continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log
                (by simpa using h.ne'))
            exact this.tendsto
        · have : ContinuousAt (fun ε : ℝ => Real.log (1 + n * ε)) 0 :=
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).log (by simp)
          exact this.tendsto
      have hlim' := (continuous_coe_real_ereal.tendsto _).comp hlim
      refine le_of_tendsto hlim' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Function.comp_apply, ← hval ε hε]
      exact le_iSup (fun x : J => ((⟪x, F.diag μ⟫_ℝ - logPart J x : ℝ) : EReal)) _
  · refine iSup_eq_top_of_unbounded fun C => ?_
    by_cases ht : tr p = 1
    · -- a negative eigenvalue
      obtain ⟨n, F, μ, rfl⟩ := exists_frame p
      have hk : ∃ k, μ k < 0 := by
        by_contra h; push Not at h
        exact hp ⟨F.diag_mem_cone.2 h, ht⟩
      obtain ⟨k, hk⟩ := hk
      have hr : (0 : ℝ) < rank J := by exact_mod_cast rank_pos
      set t : ℝ := max 0 ((C + Real.log (rank J)) / (-μ k)) with htdef
      have ht0 : 0 ≤ t := le_max_left _ _
      refine ⟨(-t) • F.c k, ?_⟩
      have h1 : ⟪(-t) • F.c k, F.diag μ⟫_ℝ = t * -μ k := by
        rw [inner_smul_left, real_inner_comm, F.inner_diag_c]; simp
      have h2 : logPart J ((-t) • F.c k) ≤ Real.log (rank J) := by
        refine Real.log_le_log (tr_jexp_pos _) ?_
        rw [← F.diag_single, ← F.diag_smul, tr_jexp_diag, ← card_eq_rank F]
        refine (sum_le_card_nsmul univ _ 1 fun i _ => ?_).trans (by simp)
        rw [Real.exp_le_one_iff, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith
      have h3 : C + Real.log (rank J) ≤ t * -μ k := by
        rw [← div_le_iff₀ (by linarith)]; exact le_max_right _ _
      linarith
    · -- the trace is not one
      have ht' : tr p - 1 ≠ 0 := sub_ne_zero.2 ht
      refine ⟨((C + Real.log (rank J)) / (tr p - 1)) • e, ?_⟩
      have h1 : logPart J (((C + Real.log (rank J)) / (tr p - 1)) • (e : J)) =
          (C + Real.log (rank J)) / (tr p - 1) + Real.log (rank J) := by
        have hr : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
        have := jexp_add_smul_e (0 : J) ((C + Real.log (rank J)) / (tr p - 1))
        rw [zero_add, jexp_zero] at this
        rw [logPart, this, tr_smul, tr_e, Real.log_mul (Real.exp_pos _).ne' hr, Real.log_exp]
      rw [h1, inner_smul_left, real_inner_comm, show ⟪p, (e : J)⟫_ℝ = tr p from rfl]
      simp only [conj_trivial]
      have h2 : (C + Real.log (rank J)) / (tr p - 1) * tr p -
          ((C + Real.log (rank J)) / (tr p - 1) + Real.log (rank J)) = C := by
        field_simp; ring
      rw [h2]

omit [Nontrivial J] in
/-- The Bregman form of the relative entropy (Remark 6.4 of the paper):
`D_J(p ‖ q) = η_J(p) - η_J(q) - ⟨p - q, log_J q⟩`. -/
theorem relEnt_bregman {q : J} (hq : q ∈ ocone J) (p : J) :
    relEnt p q = eta p - eta q - ⟪p - q, jlog q⟫_ℝ := by
  have h := relEnt_self hq
  rw [relEnt] at h ⊢
  rw [inner_sub_left]; linarith

end GibbsChart
