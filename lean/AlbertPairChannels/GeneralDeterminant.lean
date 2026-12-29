/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 5.4 for every Euclidean Jordan algebra: `δ(q, K) = (1/r) (log det q + log det K)`.

The paper cites `det (P(x) y) = (det x)² det y` from Faraut and Korányi. Here this identity is
proved for `x, y` in the cone `Ω`, which is the case that the corollary uses. On the cone
`log det = tr ∘ log_J`, and the derivative of this function at `z` is `h ↦ ⟨z⁻¹, h⟩`, because
`D exp_J(log_J z)` is inverse to `D log_J(z)` and multiplies the member `c_i` of a frame of `z`
by the eigenvalue of `z`. Along the curve `z(t) = exp(t L_a) y` in `Ω` the derivative of
`log det z(t)` is therefore `⟨z(t)⁻¹, a ∘ z(t)⟩ = tr a`, so
`log det (exp(L_a) y) = tr a + log det y`. With `P(x) = exp(2 L_{log x})` this is the identity.
-/
import AlbertPairChannels.GeneralPolar

namespace AlbertPairChannels

open GibbsChart Finset
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J]

/-- On the cone `det x = exp (tr (log_J x))`. -/
lemma jdet_eq_exp {x : J} (hx : x ∈ ocone J) : jdet x = Real.exp (tr (jlog x)) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jdet_diag, jlog_diag, F.tr_diag, Real.exp_sum]
  exact prod_congr rfl fun i _ => (Real.exp_log (F.diag_mem_ocone.1 hx i)).symm

/-- The derivative of `log det = tr ∘ log_J` on the cone: `tr (D log_J(z) h) = ⟨z⁻¹, h⟩`. -/
lemma tr_fderiv_jlog {z : J} (hz : z ∈ ocone J) (h : J) :
    tr (fderiv ℝ jlog z h) = ⟪jinv z, h⟫_ℝ := by
  -- `D exp_J(log_J z) ∘ D log_J(z) = id`
  have h1 : fderiv ℝ jexp (jlog z) (fderiv ℝ jlog z h) = h := by
    have h2 : HasFDerivAt (fun y => jexp (jlog y))
        ((fderiv ℝ jexp (jlog z)).comp (fderiv ℝ jlog z)) z :=
      (hasFDerivAt_jexp' (jlog z)).comp z (analyticAt_jlog hz).differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt (fun y : J => jexp (jlog y)) (ContinuousLinearMap.id ℝ J) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ocone.mem_nhds hz] with y hy using jexp_jlog hy)
    exact DFunLike.congr_fun (h2.unique h3) h
  obtain ⟨n, F, b, rfl⟩ := exists_frame z
  have hb : ∀ i, 0 < b i := F.diag_mem_ocone.1 hz
  rw [jlog_diag] at h1
  have h4 : F.mult (fun i j => ddExp (Real.log (b i)) (Real.log (b j)))
      (fderiv ℝ jlog (F.diag b) h) = h := by
    rw [← fderiv_jexp F]; exact h1
  have h5 : fderiv ℝ jlog (F.diag b) h =
      F.mult (fun i j => (ddExp (Real.log (b i)) (Real.log (b j)))⁻¹) h := by
    conv_rhs => rw [← h4]
    rw [← LinearMap.comp_apply, F.mult_comp]
    have h6 : (fun i j => (ddExp (Real.log (b i)) (Real.log (b j)))⁻¹ *
        ddExp (Real.log (b i)) (Real.log (b j))) = fun _ _ => (1 : ℝ) := by
      funext i j; exact inv_mul_cancel₀ (ddExp_pos _ _).ne'
    rw [h6, F.mult_one, LinearMap.id_apply]
  rw [h5, F.tr_mult, jinv_diag, F.inner_diag_right]
  refine sum_congr rfl fun i _ => ?_
  rw [ddExp_self, Real.exp_log (hb i), real_inner_comm]

/-- `log det (exp(L_a) y) = tr a + log det y` for `y` in the cone. -/
lemma tr_jlog_opExp (a : J) {y : J} (hy : y ∈ ocone J) :
    tr (jlog (opExp (L a) y)) = tr a + tr (jlog y) := by
  have hmem : ∀ t : ℝ, opExp (t • L a) y ∈ ocone J := fun t => by
    have h1 : opExp (t • L a) = P (jexp ((1 / 2 : ℝ) • (t • a))) := by
      rw [P_jexp_half, map_smul]
    rw [h1]; exact P_mem_ocone (jexp_mem_ocone _) hy
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => tr (jlog (opExp (t • L a) y)) - t * tr a) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => opExp (t • L a) y) (a ∘ⱼ opExp (t • L a) y) t :=
      hasDerivAt_opExp (L a) y t
    have h2 := ((analyticAt_jlog (hmem t)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
    have h3 := (LinearMap.toContinuousLinearMap (trL J)).hasFDerivAt.comp_hasDerivAt t h2
    have h4 : (LinearMap.toContinuousLinearMap (trL J))
        (fderiv ℝ jlog (opExp (t • L a) y) (a ∘ⱼ opExp (t • L a) y)) = tr a := by
      change tr (fderiv ℝ jlog (opExp (t • L a) y) (a ∘ⱼ opExp (t • L a) y)) = tr a
      rw [tr_fderiv_jlog (hmem t), jcomm, ← inner_L, (jinv_spec (hmem t)).1, tr, real_inner_comm]
    rw [h4] at h3
    have h5 := h3.sub ((hasDerivAt_id t).mul_const (tr a))
    rw [show tr a - 1 * tr a = 0 by ring] at h5
    exact h5
  have h5 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simp only [one_smul, zero_smul, opExp_zero, LinearMap.id_apply, one_mul, zero_mul,
    sub_zero] at h5
  linarith

/-- The Jordan determinant satisfies `det (P(x) y) = (det x)² det y` for `x, y` in the cone
`Ω`. -/
theorem jdet_P {x y : J} (hx : x ∈ ocone J) (hy : y ∈ ocone J) :
    jdet (P x y) = jdet x ^ 2 * jdet y := by
  have h1 : P x = opExp (L ((2 : ℝ) • jlog x)) := by
    conv_lhs => rw [← jexp_jlog hx]
    rw [P_jexp, map_smul]
  rw [jdet_eq_exp (P_mem_ocone hx hy), h1, tr_jlog_opExp _ hy, jdet_eq_exp hx, jdet_eq_exp hy,
    tr_smul, Real.exp_add, two_mul, Real.exp_add]
  ring

lemma jdet_e : jdet (e : J) = 1 := by
  obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
  rw [← F.diag_one, jdet_diag]
  simp

/-- `det S = det q · det K` for `S = P(q^{1/2}) K`. -/
theorem jdet_coneStar (q K : ocone J) : jdet (coneStar q K).1 = jdet q.1 * jdet K.1 := by
  have h := jdet_P (jsqrt_mem_ocone q.2) (e_mem_ocone (J := J))
  rw [P_jsqrt_e (ocone_subset q.2), jdet_e, mul_one] at h
  rw [coneStar_coe, jdet_P (jsqrt_mem_ocone q.2) K.2, h]

/-- **Corollary 5.4**, for every Euclidean Jordan algebra of rank `r`:
`δ(q, K) = (1/r) (log det q + log det K)`, the sum of a function of `q` and a function of `K`. -/
theorem dilation_split_eja (q K : ocone J) :
    scaleLog q K = (Real.log (jdet q.1) + Real.log (jdet K.1)) / rank J := by
  rw [scaleLog, jdet_coneStar, Real.log_mul (jdet_pos q.2).ne' (jdet_pos K.2).ne']

end AlbertPairChannels
