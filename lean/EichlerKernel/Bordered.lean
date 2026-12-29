/-
First half of the proof of the Gantmacher-Krein theorem: an eigenfunction `f` of a strictly
totally positive kernel for the eigenvalue `l`, with `q` sign changes `z_1 < ⋯ < z_q`, allows at
most `q + 1` independent functions on which the quadratic form is at least `l ‖u‖²`.

The bordered kernel `G(t,s) = det K(t,z;s,z)` is a combination of `K(t,s)` and the `K(z_i,s)`, so
`f` is an eigenfunction of `G` too, because `f(z_i) = 0`. The sign of `G(t,s)` is that of
`f(t) f(s)` (`STP.bordered_pos`). So `f` is, up to signs, a positive eigenfunction of a positive
kernel, and the Schur test applies on the subspace where `(Tu)(z_i) = 0`.
-/
import EichlerKernel.Interval
import EichlerKernel.Schur
import EichlerKernel.SignChange

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-- The bordered determinant `det K(t, z_1, …, z_q; s, z_1, …, z_q)`. -/
noncomputable def bordK (K : ℝ → ℝ → ℝ) {q : ℕ} (z : Fin q → ℝ) (t s : ℝ) : ℝ :=
  (kmat K (Fin.cons t z : Fin (q + 1) → ℝ) (Fin.cons s z)).det

variable {K : ℝ → ℝ → ℝ} {q : ℕ} {z : Fin q → ℝ}

lemma bordK_symm (hs : ∀ t s, K t s = K s t) (t s : ℝ) : bordK K z t s = bordK K z s t := by
  rw [bordK, bordK, ← Matrix.det_transpose]
  congr 1
  ext i j
  exact hs _ _

lemma continuous_bordK (hK : Continuous (uncurry K)) : Continuous (uncurry (bordK K z)) := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [kmat, Matrix.of_apply]
  refine hK.comp (Continuous.prodMk ?_ ?_)
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_fst
    · exact continuous_const (y := z i)
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_snd
    · exact continuous_const (y := z i)

/-- Expansion along the first column. -/
lemma bordK_eq (K : ℝ → ℝ → ℝ) {q : ℕ} (z : Fin q → ℝ) : ∃ β : Fin q → ℝ → ℝ, ∀ t s,
    bordK K z t s = (kmat K z z).det * K t s + ∑ i, β i t * K (z i) s := by
  refine ⟨fun i t => (-1) ^ ((i : ℕ) + 1) *
    (Matrix.of fun a b => K ((Fin.cons t z : Fin (q + 1) → ℝ) (i.succ.succAbove a)) (z b)).det,
    fun t s => ?_⟩
  rw [bordK, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_mul, kmat, Matrix.of_apply, Fin.cons_zero]
    rw [mul_comm]
    congr 2
  · refine sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, kmat, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [mul_right_comm]
    congr 2

variable {μ : Measure ℝ} {a b : ℝ}

lemma continuous_right (hK : Continuous (uncurry K)) (t : ℝ) : Continuous (K t) :=
  hK.comp (Continuous.prodMk_right t)

lemma integral_bordK (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) {u : ℝ → ℝ}
    (hu : MemLp u 2 μ) (h0 : ∀ i, ∫ s, K (z i) s * u s ∂μ = 0) (t : ℝ) :
    ∫ s, bordK K z t s * u s ∂μ = (kmat K z z).det * ∫ s, K t s * u s ∂μ := by
  obtain ⟨β, hβ⟩ := bordK_eq K z
  have hi : ∀ t, Integrable (fun s => K t s * u s) μ := fun t =>
    integrable_mul_of_sq (hμ.memLp (continuous_right hK t)) hu
  have e : ∀ s, bordK K z t s * u s =
      (kmat K z z).det * (K t s * u s) + ∑ i, β i t * (K (z i) s * u s) := by
    intro s
    rw [hβ, add_mul, sum_mul, mul_assoc]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_add ((hi t).const_mul _) (integrable_finsetSum _ fun i _ => (hi _).const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ => (hi _).const_mul _]
  simp_rw [integral_const_mul, h0]
  simp

lemma sgn_eq_orderEmb (S : Finset ℝ) (t : ℝ) :
    sgn S t = (-1) ^ #{i | S.orderEmbOfFin rfl i < t} := by
  rw [sgn]
  congr 1
  conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl, filter_map, card_map]
  rfl

/-- `f` has the sign pattern given by the points of `S`, in the weak sense. -/
structure Pattern (f : ℝ → ℝ) (a b : ℝ) (S : Finset ℝ) (s' : ℝ) : Prop where
  mem : ∀ z ∈ S, z ∈ Set.Ioo a b ∧ f z = 0
  sign : s' = 1 ∨ s' = -1
  nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ s' * sgn S t * f t

variable {f : ℝ → ℝ} {S : Finset ℝ} {s' : ℝ}

lemma STP.bordK_pos (h : STP (Set.Icc a b) K) (hS : ∀ z ∈ S, z ∈ Set.Ioo a b) {t s : ℝ}
    (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) (htS : t ∉ S) (hsS : s ∉ S) :
    0 < sgn S t * sgn S s * bordK K (S.orderEmbOfFin rfl) t s := by
  rw [sgn_eq_orderEmb, sgn_eq_orderEmb]
  have hm : ∀ i, S.orderEmbOfFin rfl i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  exact h.bordered_pos (S.orderEmbOfFin rfl).strictMono
    (fun i => Set.Ioo_subset_Icc_self (hS _ (hm i))) ht hs (fun i e => htS (e ▸ hm i))
    fun i e => hsS (e ▸ hm i)

lemma STP.det_pos (h : STP (Set.Icc a b) K) (hS : ∀ z ∈ S, z ∈ Set.Ioo a b) :
    0 < (kmat K (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det :=
  h _ _ _ (fun i => Set.Ioo_subset_Icc_self (hS _ (S.orderEmbOfFin_mem rfl i)))
    (fun i => Set.Ioo_subset_Icc_self (hS _ (S.orderEmbOfFin_mem rfl i)))
    (S.orderEmbOfFin rfl).strictMono (S.orderEmbOfFin rfl).strictMono

/-- An eigenfunction with the sign pattern `S` has no other zeros than the points of `S`, and its
eigenvalue is positive. -/
theorem Pattern.pos (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (h : STP (Set.Icc a b) K) (hf : Continuous f) (hp : Pattern f a b S s')
    (hne : ∃ t ∈ Set.Icc a b, f t ≠ 0) {c : ℝ}
    (hc : ∀ t ∈ Set.Icc a b, ∫ s, K t s * f s ∂μ = c * f t) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (htS : t ∉ S) : 0 < c * (s' * sgn S t * f t) := by
  have hS := fun z hz => (hp.mem z hz).1
  set z := S.orderEmbOfFin rfl with hz
  have hm : ∀ i, z i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hD := h.det_pos hS
  have h1 := integral_bordK hμ hK (z := z) (hμ.memLp hf) (fun i => by
    rw [hc _ (Set.Ioo_subset_Icc_self (hS _ (hm i))), (hp.mem _ (hm i)).2, mul_zero]) t
  rw [hc t ht] at h1
  have hcont : Continuous fun s => s' * sgn S t * (bordK K z t s * f s) :=
    continuous_const.mul ((continuous_right (continuous_bordK hK) t).mul hf)
  have hnn : ∀ s ∈ Set.Icc a b, 0 ≤ s' * sgn S t * (bordK K z t s * f s) := by
    intro s hs
    by_cases hsS : s ∈ S
    · rw [(hp.mem s hsS).2]; simp
    · have h2 := h.bordK_pos hS ht hs htS hsS
      have h3 := hp.nonneg s hs
      have h4 := mul_nonneg h2.le h3
      have h5 := sgn_mul_self S s
      calc (0 : ℝ) ≤ _ := h4
        _ = s' * sgn S t * (bordK K z t s * f s) * (sgn S s * sgn S s) := by ring
        _ = _ := by rw [h5, mul_one]
  obtain ⟨s, hs, hfs⟩ := hne
  have hsS : s ∉ S := fun hsS => hfs (hp.mem s hsS).2
  have hs'0 : s' ≠ 0 := by rcases hp.sign with rfl | rfl <;> norm_num
  have h2 : 0 < ∫ s, s' * sgn S t * (bordK K z t s * f s) ∂μ := by
    refine hμ.integral_pos hcont.continuousOn (hμ.integrable hcont)
      (hμ.ae_mem.mono fun s hs => hnn s hs) hs ?_
    have h3 := (h.bordK_pos hS ht hs htS hsS).ne'
    exact mul_ne_zero (mul_ne_zero hs'0 (left_ne_zero_of_mul (left_ne_zero_of_mul h3)))
      (mul_ne_zero (right_ne_zero_of_mul h3) hfs)
  rw [integral_const_mul, h1] at h2
  have h3 : 0 < (kmat K z z).det * (c * (s' * sgn S t * f t)) := by linarith
  exact (mul_pos_iff_of_pos_left hD).1 h3

/-- **The upper estimate.** Let `f` be an eigenfunction for `l > 0` with sign pattern `S`. If
`(Tu)(z) = 0` at the points of `S`, `u` is orthogonal to `f` and `⟨Tu, u⟩ ≥ l ‖u‖²`, then
`u = 0`. -/
theorem Pattern.eq_zero [SFinite μ] (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) (hf : Continuous f)
    (hp : Pattern f a b S s') (hne : ∃ t ∈ Set.Icc a b, f t ≠ 0) {l : ℝ} (hl : 0 < l)
    (hc : ∀ t ∈ Set.Icc a b, ∫ s, K t s * f s ∂μ = l * f t) {u : Lp ℝ 2 μ}
    (h1 : ∀ z ∈ S, ∫ s, K z s * u s ∂μ = 0) (h2 : ∫ s, u s * f s ∂μ = 0)
    (h3 : l * ‖u‖ ^ 2 ≤ ⟪intOp μ K u, u⟫_ℝ) : u = 0 := by
  have hS := fun z hz => (hp.mem z hz).1
  set z := S.orderEmbOfFin rfl with hz
  have hm : ∀ i, z i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hD := h.det_pos hS
  set D := (kmat K z z).det with hDdef
  have hpos : ∀ t ∈ Set.Icc a b, t ∉ S → 0 < s' * sgn S t * f t := fun t ht htS =>
    (mul_pos_iff_of_pos_left hl).1 (hp.pos hμ hK h hf hne hc ht htS)
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc a b ∧ t ∉ S := by
    have := hμ.noAtoms
    have h4 : ∀ᵐ t ∂μ, t ∉ (S : Set ℝ) := measure_eq_zero_iff_ae_notMem.1
      (S.finite_toSet.measure_zero μ)
    filter_upwards [hμ.ae_mem, h4] with t h5 h6 using ⟨h5, h6⟩
  have hGc := continuous_bordK (z := z) hK
  have hu := Lp.memLp u
  have hw1 : ∀ t ∈ Set.Icc a b, ∫ s, bordK K z t s * f s ∂μ = D * l * f t := by
    intro t ht
    rw [integral_bordK hμ hK (hμ.memLp hf) (fun i => by
      rw [hc _ (Set.Ioo_subset_Icc_self (hS _ (hm i))), (hp.mem _ (hm i)).2, mul_zero]) t, hc t ht,
      mul_assoc]
  have hform : ∫ t, (∫ s, bordK K z t s * u s ∂μ) * u t ∂μ = D * ⟪intOp μ K u, u⟫_ℝ := by
    rw [inner_intOp (hμ.sqKer hK), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [integral_bordK hμ hK hu (fun i => h1 _ (hm i)) t, mul_assoc]
  obtain ⟨c, hcu⟩ := schur_eq (hμ.sqKer hGc) (bordK_symm hs) (hμ.memLp hf)
    (hae.mono fun t ht e => by have := hpos t ht.1 ht.2; rw [e, mul_zero] at this
                               exact lt_irrefl _ this)
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
        Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2
      have h4 := h.bordK_pos hS hp1.1 hp2.1 hp1.2 hp2.2
      have h5 := mul_pos (hpos _ hp1.1 hp1.2) (hpos _ hp2.1 hp2.2)
      have h6 := mul_pos h4 h5
      have h7 := sgn_mul_self S p.1
      have h8 := sgn_mul_self S p.2
      have h9 : s' * s' = 1 := by rcases hp.sign with rfl | rfl <;> norm_num
      calc (0 : ℝ) < _ := h6
        _ = bordK K z p.1 p.2 * (f p.1 * f p.2) * (sgn S p.1 * sgn S p.1) *
            (sgn S p.2 * sgn S p.2) * (s' * s') := by ring
        _ = _ := by rw [h7, h8, h9]; ring)
    (w := fun _ => D * l) (hμ.ae_mem.mono hw1) hu (hu.integrable_sq.const_mul _)
    (by
      rw [hform, integral_const_mul, ← norm_sq_eq_integral, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hD.le)
  have h4 : c * ∫ s, f s ^ 2 ∂μ = 0 := by
    rw [← integral_const_mul, ← h2]
    refine integral_congr_ae ?_
    filter_upwards [hcu] with s hs
    rw [hs]; ring
  have h5 : 0 < ∫ s, f s ^ 2 ∂μ := by
    obtain ⟨t, ht, hft⟩ := hne
    exact hμ.integral_pos (hf.pow 2).continuousOn (hμ.integrable (hf.pow 2))
      (Eventually.of_forall fun s => sq_nonneg _) ht (pow_ne_zero 2 hft)
  have h6 : c = 0 := (mul_eq_zero.1 h4).resolve_right h5.ne'
  refine Lp.ext ?_
  filter_upwards [hcu, Lp.coeFn_zero ℝ 2 μ] with s h7 h8
  rw [h7, h8, h6]; simp

end EichlerKernel
