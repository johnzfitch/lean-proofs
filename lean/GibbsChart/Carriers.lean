/-
"Softmax Beyond the Simplex", the standard carriers: the dimensions of Example 2.1 and Table 1, the
sentences on the Albert algebra in Sections 7, 8 and 9 that follow from the general theorems, and
Proposition 9.19(c) on `ℝ^r`.

For a simple algebra the rank `r` and the dimension give the Peirce multiplicity `d`, and with it
all dimensions of Table 1: `dim Frm = r(r-1)/2 · d`, the open state space has the dimension of the
traceless elements, and the primitive idempotents have tangent spaces of dimension `(r - 1) d`.
-/
import GibbsChart.Hermitian
import GibbsChart.Quaternionic
import GibbsChart.Spin
import GibbsChart.Albert
import GibbsChart.MongeAmpere
import GibbsChart.Invariants
import GibbsChart.Contrast
import GibbsChart.Kernels
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Separation.CompletelyRegular

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] {ι : Type*} [Fintype ι]

/-! ### The dimensions of Table 1 -/

/-- One row of Table 1: the dimension `n` of `J`, the rank `r`, the Peirce multiplicity `d` of every
frame, the dimension `f` of the frame tangent `T_c Frm_J`, the dimension `n - 1` of the traceless
elements, which is that of the open state space, and the dimension `(r - 1) d` of the tangent space
`V_{1/2}(c)` of the primitive idempotents at `c`. -/
structure CarrierRow (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
    [FiniteDimensional ℝ J] (n r d f : ℕ) : Prop where
  dim : finrank ℝ J = n
  rank : rank J = r
  mult : ∀ (F : Frame J (Fin r)) (i j : Fin r), i ≠ j → finrank ℝ (F.blk i j) = d
  frm : ∀ F : Frame J (Fin r), finrank ℝ (LinearMap.range F.tangent) = f
  state : finrank ℝ (J0 J) = n - 1
  prim : ∀ c : J, IsPrim c → finrank ℝ (V (1 / 2) c) = (r - 1) * d

/-- `dim J = r + r (r - 1) / 2 · d` if all blocks of a frame have dimension `d`. -/
lemma Frame.finrank_eq_of_blk [LinearOrder ι] (F : Frame J ι) {d : ℕ}
    (h : ∀ i j, i ≠ j → finrank ℝ (F.blk i j) = d) :
    finrank ℝ J = Fintype.card ι + (Fintype.card ι).choose 2 * d := by
  rw [F.finrank_eq, sum_congr rfl fun p _ => h _ _ p.ne, sum_const, smul_eq_mul, card_univ,
    card_pair]

/-- The row of a simple algebra of rank `r ≥ 2` and dimension `r + r (r - 1) / 2 · d`. -/
theorem IsSimple.carrierRow (h : IsSimple J) {r d : ℕ} (hr : GibbsChart.rank J = r) (h2 : 2 ≤ r)
    (hd : finrank ℝ J = r + r.choose 2 * d) :
    CarrierRow J (r + r.choose 2 * d) r d (r.choose 2 * d) := by
  have h3 : 0 < r.choose 2 := Nat.choose_pos h2
  have : Nontrivial J := h.1
  have hblk : ∀ (F : Frame J (Fin r)) (i j : Fin r), i ≠ j → finrank ℝ (F.blk i j) = d := by
    intro F i j hij
    have h1 := h.finrank_eq F hij
    rw [hd, Fintype.card_fin] at h1
    exact (Nat.eq_of_mul_eq_mul_left h3 (Nat.add_left_cancel h1)).symm
  refine ⟨hd, hr, hblk, fun F => ?_, by rw [(finrank_J0 (J := J)).1, hd], fun c hc => ?_⟩
  · rw [(finrank_frameVel F).2, hd, hr, Nat.add_sub_cancel_left]
  · subst hr
    obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
    have h01 : (⟨0, by omega⟩ : Fin (GibbsChart.rank J)) ≠ ⟨1, by omega⟩ := by simp
    rw [h.frameTransitive.finrank_half F h01 hc, hblk F _ _ h01]

private lemma choose_two_mul (r : ℕ) : r * (r - 1) = 2 * r.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]

/-- Table 1, the simplicial carrier `ℝⁿ`, `n ≥ 2`. -/
theorem table_eucl {n : ℕ} (hn : 2 ≤ n) : CarrierRow (EuclideanSpace ℝ (Fin n)) n n 0 0 := by
  have h0 : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hr : GibbsChart.rank (EuclideanSpace ℝ (Fin n)) = n := by rw [eucl_rank, Fintype.card_fin]
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by rw [finrank_euclideanSpace_fin]
  refine ⟨hd, hr, fun F i j _ => by rw [eucl_blk F, finrank_bot], fun F => ?_, ?_, fun c hc => ?_⟩
  · rw [(finrank_frameVel F).2, hd, hr, Nat.sub_self]
  · rw [(finrank_J0 (EuclideanSpace ℝ (Fin n))).1, hd]
  · have h := (frameless_iff (J := EuclideanSpace ℝ (Fin n))).out 2 5
    rw [(h.1 (by rw [hd, hr])) c hc, finrank_bot, mul_zero]

/-- Table 1, the real symmetric matrices `Sym_r(ℝ)`, `r ≥ 2`. -/
theorem table_sym {r : ℕ} (hr : 2 ≤ r) :
    CarrierRow (Herm (Fin r) ℝ) (r * (r + 1) / 2) r 1 (r * (r - 1) / 2) ∧
      IsSimple (Herm (Fin r) ℝ) := by
  have h0 : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hs : IsSimple (Herm (Fin r) ℝ) := Herm.isSimple
  have h1 := (Herm.diagFrame : Frame (Herm (Fin r) ℝ) (Fin r)).finrank_eq_of_blk (d := 1)
    fun i j hij => by rw [Herm.finrank_blk hij, finrank_self]
  rw [Fintype.card_fin] at h1
  have h2 := hs.carrierRow (by rw [Herm.rank_eq, Fintype.card_fin]) hr h1
  have h3 := choose_two_mul r
  have h4 : r * (r + 1) = r * (r - 1) + 2 * r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have e1 : r * (r + 1) / 2 = r + r.choose 2 * 1 := by omega
  have e2 : r * (r - 1) / 2 = r.choose 2 * 1 := by omega
  rw [e1, e2]
  exact ⟨h2, hs⟩

/-- Table 1, the complex Hermitian matrices `Herm_r(ℂ)`, `r ≥ 2`. -/
theorem table_herm {r : ℕ} (hr : 2 ≤ r) :
    CarrierRow (Herm (Fin r) ℂ) (r ^ 2) r 2 (r * (r - 1)) ∧ IsSimple (Herm (Fin r) ℂ) := by
  have h0 : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hs : IsSimple (Herm (Fin r) ℂ) := Herm.isSimple
  have h1 := (Herm.diagFrame : Frame (Herm (Fin r) ℂ) (Fin r)).finrank_eq_of_blk (d := 2)
    fun i j hij => by rw [Herm.finrank_blk hij, Complex.finrank_real_complex]
  rw [Fintype.card_fin] at h1
  have h2 := hs.carrierRow (by rw [Herm.rank_eq, Fintype.card_fin]) hr h1
  have h3 := choose_two_mul r
  have h4 : r ^ 2 = r * (r - 1) + r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have e1 : r ^ 2 = r + r.choose 2 * 2 := by omega
  have e2 : r * (r - 1) = r.choose 2 * 2 := by omega
  rw [e1, e2]
  exact ⟨h2, hs⟩

/-- Table 1, the quaternionic Hermitian matrices `Herm_r(ℍ)`. The dimensions hold for `r ≥ 2`, not
only for `r ≥ 3`. -/
theorem table_quat {r : ℕ} (hr : 2 ≤ r) :
    CarrierRow (QHerm (Fin r)) (r * (2 * r - 1)) r 4 (2 * r * (r - 1)) ∧
      IsSimple (QHerm (Fin r)) := by
  have h0 : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hs : IsSimple (QHerm (Fin r)) := QHerm.isSimple
  have h1 := (QHerm.diagFrame : Frame (QHerm (Fin r)) (Fin r)).finrank_eq_of_blk (d := 4)
    fun i j hij => QHerm.finrank_blk hij
  rw [Fintype.card_fin] at h1
  have h2 := hs.carrierRow (by rw [QHerm.rank_eq, Fintype.card_fin]) hr h1
  have h3 := choose_two_mul r
  have h4 : r * (2 * r - 1) = 2 * (r * (r - 1)) + r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
  have h5 : 2 * r * (r - 1) = 2 * (r * (r - 1)) := by ring
  have e1 : r * (2 * r - 1) = r + r.choose 2 * 4 := by omega
  have e2 : 2 * r * (r - 1) = r.choose 2 * 4 := by omega
  rw [e1, e2]
  exact ⟨h2, hs⟩

/-- Table 1, the spin factors `V_m`, `m ≥ 2`. -/
theorem table_spin {m : ℕ} (hm : 2 ≤ m) :
    CarrierRow (Spin (EuclideanSpace ℝ (Fin m))) (m + 1) 2 (m - 1) (m - 1) ∧
      IsSimple (Spin (EuclideanSpace ℝ (Fin m))) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hs : IsSimple (Spin (EuclideanSpace ℝ (Fin m))) := Spin.isSimple_iff.2 (by rw [hd]; exact hm)
  have hc : Nat.choose 2 2 = 1 := by decide
  have h2 := hs.carrierRow (d := m - 1) Spin.rank_eq le_rfl (by
    rw [Spin.finrank_eq, hd, hc]; omega)
  rw [hc, one_mul, show 2 + (m - 1) = m + 1 by omega] at h2
  exact ⟨h2, hs⟩

/-- Table 1, the Albert algebra: dimension 27, rank 3, multiplicity 8, 24 frame directions; the
state space has dimension 26 and the primitive idempotents have dimension 16. -/
theorem table_albert : CarrierRow Albert 27 3 8 24 ∧ IsSimple Albert := by
  have hc : Nat.choose 3 2 = 3 := by decide
  have h := Albert.isSimple.carrierRow (d := 8) Albert.rank_eq (by norm_num) (by
    rw [Albert.finrank_eq, hc])
  rw [hc] at h
  exact ⟨h, Albert.isSimple⟩

/-! ### The Albert clauses of Sections 7 and 9 -/

lemma Albert.prod_pair (f : Fin 3 → Fin 3 → ℝ) :
    ∏ p : Pair (Fin 3), f p.1.1 p.1.2 = f 0 1 * f 0 2 * f 1 2 := by
  have h : (univ : Finset (Pair (Fin 3))) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  rw [h, prod_insert (by decide), prod_insert (by decide), prod_singleton, mul_assoc]

variable (F : Frame Albert (Fin 3))

/-- Example 8.3: the chart is a three-way softmax, carried by the frame. -/
theorem Albert.gibbs_eq (a : Fin 3 → ℝ) : gibbs (F.diag a) =
    ∑ i, (Real.exp (a i) / (Real.exp (a 0) + Real.exp (a 1) + Real.exp (a 2))) • F.c i := by
  rw [gibbs_diag, Frame.diag_def]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_three fun l => Real.exp (a l)]

/-- The source of Corollary 7.13 for the Albert algebra,
`[Lm(w₁, w₂) Lm(w₁, w₃) Lm(w₂, w₃)]⁸`. -/
theorem Albert.source_eq (w : Fin 3 → ℝ) :
    source F w = (Lm (w 0) (w 1) * Lm (w 0) (w 2) * Lm (w 1) (w 2)) ^ 8 := by
  rw [source, prod_congr rfl fun p _ => by rw [finrank_blk F p.ne], prod_pow,
    prod_pair fun i j => Lm (w i) (w j)]

/-- Corollary 7.12, the last display: for the Albert algebra
`det ∇²Ψ(x)|_{J₀} = 3 w₁w₂w₃ [Lm(w₁, w₂) Lm(w₁, w₃) Lm(w₂, w₃)]⁸`, in any orthonormal basis of the
traceless elements. -/
theorem Albert.jacobian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (J0 Albert)) (a : Fin 3 → ℝ) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (logPart Albert)) (F.diag a) (b j : Albert)
      (b i : Albert)) =
      3 * (weights a 0 * weights a 1 * weights a 2) *
        (Lm (weights a 0) (weights a 1) * Lm (weights a 0) (weights a 2) *
          Lm (weights a 1) (weights a 2)) ^ 8 := by
  rw [det_hessian_eq, gibbs_jacobian, Fin.prod_univ_three, rank_eq, ← source_eq F]
  norm_num [source]

/-- Theorem 9.11 for the Albert algebra: the differential of the transporter has rank eight times
the number of pairs `i < j` with `κ_i ≠ κ_j`; for distinct `κ_i` it is injective on the whole
24-dimensional frame tangent. -/
theorem Albert.filter_rank {κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) :
    finrank ℝ (LinearMap.range (AcBlk F κ)) =
        8 * (univ.filter fun p : Pair (Fin 3) => κ p.1.1 ≠ κ p.1.2).card ∧
      finrank ℝ F.Blocks = 24 ∧
      (Function.Injective κ → Function.Injective (AcBlk F κ) ∧
        finrank ℝ (LinearMap.range (AcBlk F κ)) = 24) := by
  have h1 : finrank ℝ (LinearMap.range (AcBlk F κ)) =
      8 * (univ.filter fun p : Pair (Fin 3) => κ p.1.1 ≠ κ p.1.2).card := by
    rw [finrank_AcBlk F hκ, sum_congr rfl fun p _ => finrank_blk F p.ne, sum_const, smul_eq_mul,
      mul_comm]
  have h2 : finrank ℝ F.Blocks = 24 := by
    rw [F.finrank_blocks, finrank_eq, Fintype.card_fin]
  refine ⟨h1, h2, fun hi => ⟨AcBlk_injective F hκ hi, ?_⟩⟩
  rw [LinearMap.finrank_range_of_inj (AcBlk_injective F hκ hi), h2]

/-- Corollary 9.14 and the rank formula of Corollary 9.22 for the Albert algebra:
`rank DO(e) = 8 #{ij : κ_i ≠ κ_j, a_i ≠ a_j}`. -/
theorem Albert.code_rank {κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) (a : Fin 3 → ℝ) :
    finrank ℝ (LinearMap.range (codeD F κ a)) =
      8 * (univ.filter fun p : Pair (Fin 3) => a p.1.1 ≠ a p.1.2 ∧ κ p.1.1 ≠ κ p.1.2).card := by
  rw [(spectral_code_rank F hκ a).2.2.2, sum_congr rfl fun p _ => finrank_blk F p.ne, sum_const,
    smul_eq_mul, mul_comm]

/-- Corollary 9.22, the dimensions: the three Peirce blocks have dimension eight and together the
frame tangent has dimension 24. The stabilizer of the frame is in `Triality.lean` and
`TrialityCover.lean`. -/
theorem Albert.channels : finrank ℝ (F.blk 0 1) = 8 ∧ finrank ℝ (F.blk 0 2) = 8 ∧
    finrank ℝ (F.blk 1 2) = 8 ∧ finrank ℝ (LinearMap.range F.tangent) = 24 :=
  ⟨finrank_blk F (by decide), finrank_blk F (by decide), finrank_blk F (by decide),
    table_albert.1.frm F⟩

/-- Theorem 9.24 and Proposition 9.25(b) for the Albert algebra: the three block kernels have
diagonal value 8, the total frame kernel has diagonal value 24, and `𝐊(q, q) = 8 I₃`. -/
theorem Albert.kernels (K q : ocone Albert) :
    (∀ p : Pair (Fin 3), projKernel (F.Pij p.1.1 p.1.2) K q q = 8) ∧
      projKernel F.PFrm K q q = 24 ∧ crossKernel F K q q = (8 : ℝ) • 1 := by
  refine ⟨fun p => ?_, ?_, ?_⟩
  · rw [(peirce_kernels.{0, 0, 0, 0} F K).2.2.1 p q, finrank_blk F p.ne]; norm_num
  · rw [(peirce_kernels.{0, 0, 0, 0} F K).2.2.2.1 q, finrank_eq, rank_eq]; norm_num
  · rw [crossKernel_diag, Matrix.smul_one_eq_diagonal]
    congr 1; funext p
    rw [finrank_blk F p.ne]; norm_num

/-- Proposition 9.3(c), with the group `Aut(H₃(𝕆))` in place of its name `F₄`: the transporter is an
automorphism of the Albert algebra. -/
theorem Albert.transporter_aut {q K : Albert} (hq : q ∈ ocone Albert) (hK : K ∈ ocone Albert) :
    ∃ g : JAut Albert, ∀ x, g.1 x = transporter q K x := ⟨Ut ⟨q, hq⟩ ⟨K, hK⟩, fun _ => rfl⟩

/-! ### Example 7.1, for every carrier that is not frame-transitive -/

/-- Example 7.1 in general form: the restriction to frame-transitive carriers in Proposition 7.6 is
necessary. The spectrum separates the orbits of `Aut(J)` exactly when `J` is frame-transitive, so on
every other carrier, such as `ℝ ⊕ Sym₂(ℝ)`, there are two elements with the same spectrum and no
automorphism between them. -/
theorem frameTransitive_iff_orbits :
    FrameTransitive J ↔ ∀ x y : J, spec x = spec y → ∃ g : JAut J, g.1 x = y := by
  refine ⟨fun h x y => (h.spec_eq_iff_orbit x y).1, fun h F G => ?_⟩
  have ha : Function.Injective fun i : Fin (GibbsChart.rank J) => ((i : ℕ) : ℝ) := fun i j hij =>
    Fin.ext (Nat.cast_injective hij)
  obtain ⟨g, hg⟩ := h (F.diag _) (G.diag _) (by rw [spec_diag F fun i => ((i : ℕ) : ℝ), spec_diag])
  rw [← F.map_diag] at hg
  obtain ⟨s, hs, hF⟩ := frame_unique ha hg
  have h1 : ∀ i, s i = i := fun i => (ha (congrFun hs i)).symm
  refine ⟨g, hF.trans (Frame.ext fun i => ?_)⟩
  exact congrArg G.c (h1 i)

/-! ### Proposition 9.19(c) -/

/-- Proposition 9.19(c) and the last sentence of Corollary 9.22: on `ℝ^r` the exchange of two
weights is the transposition of two coordinates, an automorphism, and there is no continuous motion
with constant spectrum: a continuous curve with constant spectrum is constant. -/
theorem eucl_exchange [DecidableEq ι] :
    (∀ (μ : ι → ℝ) (i j : ι), (permAut (Equiv.swap i j)).1 ((stdFrame (ι := ι)).diag μ) =
      (stdFrame (ι := ι)).diag (μ ∘ Equiv.swap i j)) ∧
    ∀ γ : ℝ → EuclideanSpace ℝ ι, Continuous γ → (∀ t, spec (γ t) = spec (γ 0)) →
      ∀ t, γ t = γ 0 := by
  refine ⟨fun μ i j => ?_, fun γ hγ hs t => ?_⟩
  · rw [Frame.diag_def, map_sum, Frame.diag_def]
    simp only [map_smul, permAut_c]
    refine Fintype.sum_equiv (Equiv.swap i j) _ _ fun k => ?_
    rw [Function.comp_apply, Equiv.swap_apply_self]
  · ext i
    have h1 : ∀ s, γ s i ∈ (spec (γ 0)).toFinset := fun s => by
      have h3 : spec (γ s) = (univ : Finset ι).val.map (γ s) := by
        conv_lhs => rw [← stdFrame_diag (γ s), spec_diag]
      rw [Multiset.mem_toFinset, ← hs s, h3]
      exact Multiset.mem_map_of_mem _ (mem_univ i)
    have h2 : Continuous fun s => γ s i := (EuclideanSpace.proj i).continuous.comp hγ
    exact (Set.Countable.isTotallyDisconnected (spec (γ 0)).toFinset.finite_toSet.countable) _
      (Set.range_subset_iff.2 h1) (isPreconnected_range h2) ⟨t, rfl⟩ ⟨0, rfl⟩

end GibbsChart
