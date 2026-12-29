/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 5: the exponential map of the Albert algebra onto the cone `Ω`, the identity
`P(exp_J x) = exp(2 L_x)`, and elements that operator-commute.

The operators `L_x` and `P(x)` of a diagonal `x` multiply every entry of the matrix by a number, so
their exponentials are found entry by entry. Two elements whose operators commute are diagonal in a
common frame (`commute_iff_frame`): with the first in diagonal form the second has at most one
entry off the diagonal, and a rotation removes it.
-/
import AlbertPairChannels.Cone

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### The cone is the interior of the set of squares -/

lemma inner_diag_mul_nonneg {d : Fin 3 → ℝ} (h : ∀ i, 0 ≤ d i) (y : J) :
    0 ≤ ⟪diag d * y, y⟫ := by
  rw [inner_eq_sum]
  simp only [dg_diag_mul, en_diag_mul, inn_smul_left, inn_self]
  refine add_nonneg (sum_nonneg fun k _ => ?_) (mul_nonneg two_pos.le (sum_nonneg fun k _ => ?_))
  · rw [mul_assoc]; exact mul_nonneg (h k) (mul_self_nonneg _)
  · exact mul_nonneg (by linarith [h (k + 1), h (k + 2)]) (normSq_nonneg' _)

/-- The diagonal entries of a square in a diagonal form are not negative. -/
lemma square_nonneg {y : J} {g : F4} {d : Fin 3 → ℝ} (h : g (y * y) = diag d) (i : Fin 3) :
    0 ≤ d i := by
  have h1 : ⟪diag d, E i⟫ = d i := by
    rw [inner_eq_sum]; simp [dg_E, inn_zero_left]
  rw [← h1, ← h, F4.map_mul, inner_mul_left, ← mul_comm, real_inner_comm]
  exact inner_diag_mul_nonneg (fun k => by rw [Pi.single_apply]; split_ifs <;> norm_num) _

/-- `Ω` is given by the positivity of the coefficients of the cubic equation of `x`. -/
theorem mem_Om_iff_coeff {x : J} : x ∈ Om ↔ 0 < tr x ∧ 0 < sig x ∧ 0 < nrm x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  rw [mem_Om_of hd, ← F4.tr_map g, ← F4.sig_map g, ← F4.nrm_map g, hd, tr_diag, nrm_diag, sig,
    diag_mul_diag, tr_diag, tr_diag, Fin.sum_univ_three, Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [Pi.mul_apply]
  have e : ((d 0 + d 1 + d 2) ^ 2 - (d 0 * d 0 + d 1 * d 1 + d 2 * d 2)) / 2 =
      d 0 * d 1 + d 0 * d 2 + d 1 * d 2 := by ring
  rw [e]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    exact ⟨by positivity, by positivity, by positivity⟩
  · rintro ⟨h1, h2, h3⟩ i
    by_contra h
    have h4 := not_lt.1 h
    have h5 : d i ^ 3 - (d 0 + d 1 + d 2) * d i ^ 2 +
        (d 0 * d 1 + d 0 * d 2 + d 1 * d 2) * d i - d 0 * d 1 * d 2 = 0 := by
      fin_cases i
      · change d 0 ^ 3 - (d 0 + d 1 + d 2) * d 0 ^ 2 +
          (d 0 * d 1 + d 0 * d 2 + d 1 * d 2) * d 0 - d 0 * d 1 * d 2 = 0
        ring
      · change d 1 ^ 3 - (d 0 + d 1 + d 2) * d 1 ^ 2 +
          (d 0 * d 1 + d 0 * d 2 + d 1 * d 2) * d 1 - d 0 * d 1 * d 2 = 0
        ring
      · change d 2 ^ 3 - (d 0 + d 1 + d 2) * d 2 ^ 2 +
          (d 0 * d 1 + d 0 * d 2 + d 1 * d 2) * d 2 - d 0 * d 1 * d 2 = 0
        ring
    have h6 : d i ^ 3 ≤ 0 := by
      rw [show d i ^ 3 = d i ^ 2 * d i by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h4
    have h7 : 0 ≤ (d 0 + d 1 + d 2) * d i ^ 2 := mul_nonneg h1.le (sq_nonneg _)
    have h8 := mul_nonpos_of_nonneg_of_nonpos h2.le h4
    linarith

lemma continuous_tr : Continuous fun x : J => tr x := tr.continuous_of_finiteDimensional

lemma isOpen_Om : IsOpen Om := by
  have h1 : Continuous fun x : J => tr x := continuous_tr
  have h2 : Continuous fun x : J => tr (x * x) :=
    continuous_tr.comp (continuous_id.mul continuous_id)
  have h3 : Continuous fun x : J => tr (x * (x * x)) :=
    continuous_tr.comp (continuous_id.mul (continuous_id.mul continuous_id))
  have h4 : Om = {x : J | 0 < tr x} ∩ ({x | 0 < sig x} ∩ {x | 0 < nrm x}) :=
    Set.ext fun x => mem_Om_iff_coeff
  rw [h4]
  refine (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const ?_).inter
    (isOpen_lt continuous_const ?_))
  · exact ((h1.pow 2).sub h2).div_const 2
  · have h5 : nrm = _ := funext fun x => newton x
    rw [h5]
    exact ((((h1.pow 3).sub ((continuous_const.mul h1).mul h2)).add
      (continuous_const.mul h3))).div_const 6

/-- `Ω` is the interior of the set of the squares. -/
theorem Om_eq_interior : Om = interior (Set.range fun y : J => y * y) := by
  refine Set.Subset.antisymm (interior_maximal ?_ isOpen_Om) ?_
  · intro x hx
    obtain ⟨y, -, h⟩ := mem_Om_iff_square.1 hx
    exact ⟨y, h.symm⟩
  · intro x hx
    obtain ⟨g, d, hd⟩ := exists_diag x
    rw [mem_Om_of hd]
    intro i
    have hc : Continuous fun r : ℝ => x - r • g⁻¹ (E i) := by fun_prop
    have h1 : ∀ᶠ r : ℝ in nhds 0, x - r • g⁻¹ (E i) ∈ Set.range fun y : J => y * y := by
      refine hc.continuousAt.eventually ?_
      change ∀ᶠ y in nhds (x - (0 : ℝ) • g⁻¹ (E i)), _
      rw [zero_smul, sub_zero]
      exact mem_interior_iff_mem_nhds.1 hx
    have h2 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), x - r • g⁻¹ (E i) ∈
        Set.range fun y : J => y * y := h1.filter_mono nhdsWithin_le_nhds
    obtain ⟨r, ⟨y, hy⟩, hr⟩ := (h2.and self_mem_nhdsWithin).exists
    have h3 : g (y * y) = diag (d - r • Pi.single i 1) := by
      rw [show y * y = _ from hy, F4.map_sub, F4.map_smul, F4.apply_inv, hd]
      exact J.ext (fun k => by simp [E]) fun k => by simp
    have h4 := square_nonneg h3 i
    have h5 : (0 : ℝ) < r := hr
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h4
    linarith

/-! ### Exponentials -/

/-- An operator as an element of the normed algebra `J →L[ℝ] J`. -/
noncomputable def toC : Module.End ℝ J →ₐ[ℝ] (J →L[ℝ] J) :=
  (Module.End.toContinuousLinearMap (𝕜 := ℝ) (E := J)).toAlgHom

@[simp] lemma toC_apply (A : Module.End ℝ J) (x : J) : toC A x = A x := rfl

lemma toC_injective : Function.Injective toC := fun _ _ h =>
  LinearMap.ext fun x => congrArg (fun F : J →L[ℝ] J => F x) h

/-- The exponential of an operator at an eigenvector. -/
lemma exp_eigen {A : J →L[ℝ] J} {y : J} {c : ℝ} (h : A y = c • y) :
    NormedSpace.exp A y = Real.exp c • y := by
  have h1 := ((ContinuousLinearMap.apply ℝ J y).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A))
  have h2 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const y)
  rw [← Real.exp_eq_exp_ℝ] at h2
  refine h1.unique ?_
  convert h2 using 1
  funext n
  have h3 : ∀ n : ℕ, (A ^ n) y = c ^ n • y := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  change (((n.factorial : ℝ)⁻¹) • A ^ n) y = _
  rw [_root_.smul_apply, h3, smul_smul, smul_eq_mul]

lemma IsScale.exp {A : Module.End ℝ J} {a b : Fin 3 → ℝ} (hA : IsScale A a b) :
    IsScale (NormedSpace.exp (toC A) : J →L[ℝ] J).toLinearMap (Real.exp ∘ a) (Real.exp ∘ b) := by
  intro y k
  have h1 : ∀ i, A (E i) = a i • E i := fun i => J.ext (fun k => by
    rw [(hA _ k).1, J.dg_smul, dg_E]; split_ifs with h <;> simp [h]) fun k => by
      rw [(hA _ k).2, J.en_smul, en_E]; simp
  have h2 : ∀ i z, A (cell i z) = b i • cell i z := fun i z => J.ext (fun k => by
    rw [(hA _ k).1, J.dg_smul, dg_cell]; simp) fun k => by
      rw [(hA _ k).2, J.en_smul, en_cell]; split_ifs with h <;> simp [h]
  have h3 : (NormedSpace.exp (toC A) : J →L[ℝ] J) y =
      ∑ i, (y.dg i * Real.exp (a i)) • E i + ∑ k, Real.exp (b k) • cell k (y.en k) := by
    conv_lhs => rw [eq_sum_cell y]
    rw [map_add, map_sum, map_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [map_smul, exp_eigen (h1 i), smul_smul]
    · exact sum_congr rfl fun i _ => exp_eigen (h2 i _)
  change ((NormedSpace.exp (toC A) : J →L[ℝ] J) y).dg k = _ ∧
    ((NormedSpace.exp (toC A) : J →L[ℝ] J) y).en k = _
  rw [h3, J.dg_add, J.en_add, dg_sum, dg_sum, en_sum, en_sum]
  constructor
  · simp [dg_E, mul_comm]
  · simp only [J.en_smul, en_E, smul_zero, sum_const_zero, zero_add, en_cell, smul_ite]
    rw [sum_ite_eq univ k]; simp

/-- An automorphism as an invertible operator. -/
noncomputable def F4.toU (g : F4) : (J →L[ℝ] J)ˣ where
  val := F4.toCLM g
  inv := F4.toCLM g⁻¹
  val_inv := ContinuousLinearMap.ext fun x => F4.apply_inv g x
  inv_val := ContinuousLinearMap.ext fun x => F4.inv_apply g x

lemma exp_conj (g : F4) (A : J →L[ℝ] J) :
    NormedSpace.exp (F4.toCLM g * A * F4.toCLM g⁻¹) =
      F4.toCLM g * NormedSpace.exp A * F4.toCLM g⁻¹ :=
  letI := NormedAlgebra.restrictScalars ℚ ℝ (J →L[ℝ] J)
  NormedSpace.exp_units_conj (F4.toU g) A

/-- The exponential map of `J`. -/
noncomputable def expJ : J → J := fc Real.exp

/-- The logarithm on `Ω`. -/
noncomputable def logJ : J → J := fc Real.log

lemma expJ_map (g : F4) (x : J) : expJ (g x) = g (expJ x) := fc_map _ g x

lemma expJ_of {g : F4} {x : J} {d : Fin 3 → ℝ} (h : g x = diag d) :
    g (expJ x) = diag (Real.exp ∘ d) := fc_of _ h

lemma logJ_of {g : F4} {x : J} {d : Fin 3 → ℝ} (h : g x = diag d) :
    g (logJ x) = diag (Real.log ∘ d) := fc_of _ h

lemma exp_smul_L (r : ℝ) {g : F4} {x : J} {d : Fin 3 → ℝ} (h : g x = diag d) :
    IsScale ((F4.toCLM g * NormedSpace.exp (r • toC (L x)) * F4.toCLM g⁻¹ : J →L[ℝ] J)).toLinearMap
      (fun k => Real.exp (r * d k)) fun k => Real.exp (r * ((d (k + 1) + d (k + 2)) / 2)) := by
  rw [← exp_conj]
  have h1 : F4.toCLM g * (r • toC (L x)) * F4.toCLM g⁻¹ = toC (r • L (diag d)) := by
    refine ContinuousLinearMap.ext fun y => ?_
    change g (r • (x * g⁻¹ y)) = r • (diag d * y)
    rw [F4.map_smul, F4.map_mul, F4.apply_inv, h]
  rw [h1]
  exact ((isScale_L d).smul r).exp

/-- `exp_J(x) = ∑ xⁿ / n!`, as the value of the operator `exp(L_x)` at the unit. -/
theorem expJ_eq (x : J) : expJ x = NormedSpace.exp (toC (L x)) 1 := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  have h := (exp_smul_L 1 hd).apply_one
  rw [one_smul] at h
  rw [expJ, fc_of _ hd]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · congr 1; funext k; simp
  · change g (NormedSpace.exp (toC (L x)) (g⁻¹ 1)) = _
    rw [F4.map_one]

/-- `P(exp_J x) = exp(2 L_x)`. -/
theorem P_expJ (x : J) : toC (P (expJ x)) = NormedSpace.exp ((2 : ℝ) • toC (L x)) := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  have h1 := exp_smul_L 2 hd
  have h2 := isScale_P (Real.exp ∘ d)
  rw [← fc_of _ hd, P_map_eq] at h2
  have h3 : (fun k => (Real.exp ∘ d) k ^ 2) = fun k => Real.exp (2 * d k) := by
    funext k; rw [Function.comp_apply, ← Real.exp_nat_mul]; norm_num
  have h4 : (fun k : Fin 3 => (Real.exp ∘ d) (k + 1) * (Real.exp ∘ d) (k + 2)) =
      fun k => Real.exp (2 * ((d (k + 1) + d (k + 2)) / 2)) := by
    funext k; rw [Function.comp_apply, Function.comp_apply, ← Real.exp_add]; ring_nf
  rw [h3, h4] at h2
  have h5 := h2.ext h1
  refine ContinuousLinearMap.ext fun y => F4.injective g ?_
  have h6 := LinearMap.congr_fun h5 (g y)
  change g (P (expJ x) (g⁻¹ (g y))) = g (NormedSpace.exp ((2 : ℝ) • toC (L x)) (g⁻¹ (g y))) at h6
  rwa [F4.inv_apply] at h6

lemma expJ_mem (x : J) : expJ x ∈ Om := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  exact (mem_Om_of (fc_of _ hd)).2 fun i => Real.exp_pos _

lemma expJ_logJ {x : J} (hx : x ∈ Om) : expJ (logJ x) = x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  rw [expJ_of (logJ_of hd), hd]
  congr 1
  funext i; exact Real.exp_log ((mem_Om_of hd).1 hx i)

lemma logJ_expJ (x : J) : logJ (expJ x) = x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  rw [logJ_of (expJ_of hd), hd]
  congr 1
  funext i; exact Real.log_exp _

/-- `exp_J(x)^{1/2} = exp_J(x / 2)`. -/
lemma sqrtJ_expJ (x : J) : sqrtJ (expJ x) = expJ ((1 / 2 : ℝ) • x) := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  have h2 : g ((1 / 2 : ℝ) • x) = diag ((1 / 2 : ℝ) • d) := by
    rw [F4.map_smul, hd]
    exact J.ext (fun k => by simp) fun k => by simp
  rw [sqrtJ, fc_of _ (expJ_of hd), expJ_of h2]
  congr 1
  funext i
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Real.sqrt_eq_iff_mul_self_eq
    (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add, Pi.smul_apply, smul_eq_mul]
  ring_nf

/-- `P(exp_J(x)^{1/2}) = exp(L_x)`. -/
theorem P_sqrtJ_expJ (x : J) : toC (P (sqrtJ (expJ x))) = NormedSpace.exp (toC (L x)) := by
  rw [sqrtJ_expJ, P_expJ, map_smul, map_smul, smul_smul]
  norm_num

lemma invJ_expJ (x : J) : invJ (expJ x) = expJ (-x) := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  refine F4.injective g ?_
  have h2 : g (-x) = diag (-d) := by
    rw [F4.map_neg, hd]
    exact J.ext (fun k => by simp) fun k => by simp
  rw [invJ_of (expJ_of hd) (nrm_pos (expJ_mem x)).ne', expJ_of h2]
  congr 1
  funext i; exact (Real.exp_neg _).symm

/-- `det exp_J(x) = e^{tr x}`. -/
lemma nrm_expJ (x : J) : nrm (expJ x) = Real.exp (tr x) := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  rw [← F4.nrm_map g, expJ, fc_of _ hd, nrm_diag, ← F4.tr_map g, hd, tr_diag, Real.exp_sum]
  rfl

/-- The operator `L_{log x}` is a polynomial in `P(x)`. -/
lemma exists_poly_log {x : J} (hx : x ∈ Om) :
    ∃ p : Polynomial ℝ, L (logJ x) = Polynomial.aeval (P x) p := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  have h0 := (mem_Om_of hd).1 hx
  obtain ⟨p, hp⟩ := exists_interp (fun r => Real.log r / 2)
    (univ.image (fun k => d k ^ 2) ∪ univ.image fun k : Fin 3 => d (k + 1) * d (k + 2))
  refine ⟨p, LinearMap.ext fun y => F4.injective g ?_⟩
  rw [← aeval_conj g (P x) (P (diag d)) (fun y => by rw [← hd, F4.P_map]), L_apply, F4.map_mul,
    logJ, fc_of _ hd, ← L_apply]
  refine LinearMap.congr_fun ((isScale_L _).ext ?_) _
  convert (isScale_P d).aeval p using 1
  · funext k
    rw [hp _ (by simp), Function.comp_apply, Real.log_pow]; push_cast; ring
  · funext k
    rw [hp _ (by simp), Real.log_mul (h0 _).ne' (h0 _).ne']; rfl

/-! ### Operators that commute -/

lemma fin3_add (k : Fin 3) : 1 + (k + 1) = k + 2 ∧ k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧
    k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by revert k; decide

lemma fin3_cases (j k : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by revert j k; decide

/-- An element with at most one entry off the diagonal is moved to a diagonal element by an
automorphism that fixes the diagonal elements with the same entries at the two places. -/
lemma exists_block_diag {x : J} (k : Fin 3) (h1 : x.en (k + 1) = 0) (h2 : x.en (k + 2) = 0) :
    ∃ g : F4, (∃ d, g x = diag d) ∧
      ∀ d : Fin 3 → ℝ, d (k + 1) = d (k + 2) → ∃ d', g (diag d) = diag d' := by
  set y := cyc (k + 1) x with hy
  have e : ∀ j, y.en j = x.en (j + (k + 1)) := fun j => by rw [hy, en_cyc]
  have hy0 : y.en 0 = 0 := by rw [e, zero_add, h1]
  have hy1 : y.en 1 = 0 := by
    rw [e, (fin3_add k).1, h2]
  obtain ⟨u, hu, ⟨r, hr⟩, _⟩ := exists_unit_real (y.en 2)
  obtain ⟨f, A, hf, -, h3, -⟩ := exists_mult u hu 1
  have hz : (f y).en 2 = ofR r := (hf.entry y 2).trans ((h3 _).trans hr)
  obtain ⟨θ, hθ⟩ := exists_angle (2 * r) (y.dg 1 - y.dg 0)
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ _ two_ne_zero]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [hc, hs] at hθ
  have h0 := Real.sin_sq_add_cos_sq (θ / 2)
  refine ⟨rot (θ / 2) * f * cyc (k + 1), ⟨(rot (θ / 2) (f y)).dg, ?_⟩, fun d hd => ?_⟩
  · rw [F4.mul_apply, F4.mul_apply, ← hy]
    refine J.ext (fun j => (dg_diag _ _).symm) fun j => ?_
    have z0 : (f y).en 0 = 0 := by rw [hf.entry, hy0, map_zero]
    have z1 : (f y).en 1 = 0 := by rw [hf.entry, hy1, map_zero]
    rw [en_diag]
    fin_cases j
    · change (rot (θ / 2) (f y)).en 0 = 0
      rw [en_rot_zero, z0, z1]; simp
    · change (rot (θ / 2) (f y)).en 1 = 0
      rw [en_rot_one, z0, z1]; simp
    · change (rot (θ / 2) (f y)).en 2 = 0
      rw [en_rot_two, hz, hf.diag, hf.diag, star_ofR, ofR_eq_smul, ofR_eq_smul, smul_smul,
        smul_smul, ← add_smul, ← sub_smul]
      rw [show Real.cos (θ / 2) * Real.sin (θ / 2) * (y.dg 0 - y.dg 1) + Real.cos (θ / 2) ^ 2 * r -
        Real.sin (θ / 2) ^ 2 * r = 0 by linear_combination hθ / 2, zero_smul]
  · refine ⟨(cyc (k + 1) (diag d)).dg, ?_⟩
    have w : cyc (k + 1) (diag d) = diag fun j => d (j + (k + 1)) :=
      J.ext (fun j => by simp) fun j => by simp
    have w01 : d (0 + (k + 1)) = d (1 + (k + 1)) := by
      rw [zero_add, hd, (fin3_add k).1]
    have wf : f (diag fun j => d (j + (k + 1))) = diag fun j => d (j + (k + 1)) :=
      J.ext (fun j => hf.diag _ _) fun j => by rw [hf.entry, en_diag, map_zero]
    rw [F4.mul_apply, F4.mul_apply, w, wf]
    refine J.ext (fun j => ?_) fun j => ?_
    · rw [dg_diag, dg_diag]
      fin_cases j
      · change (rot (θ / 2) _).dg 0 = d (0 + (k + 1))
        rw [dg_rot_zero, dg_diag, dg_diag, en_diag, ← w01]
        rw [show (0 : Oct).re = 0 from rfl, mul_zero, sub_zero]
        linear_combination d (0 + (k + 1)) * h0
      · change (rot (θ / 2) _).dg 1 = d (1 + (k + 1))
        rw [dg_rot_one, dg_diag, dg_diag, en_diag, ← w01]
        rw [show (0 : Oct).re = 0 from rfl, mul_zero, add_zero]
        linear_combination d (0 + (k + 1)) * h0
      · change (rot (θ / 2) _).dg 2 = d (2 + (k + 1))
        rw [dg_rot_two, dg_diag]
    · rw [en_diag]
      fin_cases j
      · change (rot (θ / 2) _).en 0 = 0
        rw [en_rot_zero, en_diag, en_diag]; simp
      · change (rot (θ / 2) _).en 1 = 0
        rw [en_rot_one, en_diag, en_diag]; simp
      · change (rot (θ / 2) _).en 2 = 0
        rw [en_rot_two, en_diag, dg_diag, dg_diag, w01, sub_self, mul_zero, ofR_zero]; simp

/-- Two elements have commuting operators `L_x`, `L_y` if and only if they are diagonal in a common
Jordan frame, that is, one automorphism brings both to diagonal form. -/
theorem commute_iff_frame (x y : J) :
    Commute (L x) (L y) ↔ ∃ (g : F4) (d d' : Fin 3 → ℝ), g x = diag d ∧ g y = diag d' := by
  constructor
  · intro h
    obtain ⟨g, d, hd⟩ := exists_diag x
    -- the entries of `g y` for different entries of the diagonal vanish
    have h1 : ∀ k : Fin 3, d (k + 1) ≠ d (k + 2) → (g y).en k = 0 := by
      intro k hk
      have h2 := LinearMap.congr_fun h x
      change x * (y * x) = y * (x * x) at h2
      have h3 := congrArg (fun z => (g z).en k) h2
      simp only [F4.map_mul, hd, diag_mul_diag] at h3
      rw [mul_comm (g y) (diag d), mul_comm (g y) (diag (d * d)), en_diag_mul, en_diag_mul,
        en_diag_mul, smul_smul, ← sub_eq_zero, ← sub_smul] at h3
      refine (smul_eq_zero.1 h3).resolve_left ?_
      simp only [Pi.mul_apply]
      have h4 : (d (k + 1) - d (k + 2)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hk)
      intro h5
      exact h4 (by linear_combination (-4) * h5)
    by_cases hall : ∃ k, d (k + 1) = d (k + 2)
    · obtain ⟨k, hk⟩ := hall
      by_cases hk' : d k = d (k + 1)
      · -- `x` is a multiple of the unit
        obtain ⟨f, d', hf⟩ := exists_diag y
        have hc : ∀ j, d j = d k := fun j => by
          rcases fin3_cases j k with rfl | rfl | rfl
          · rfl
          · exact hk'.symm
          · rw [← hk, hk']
        have hx : x = d k • (1 : J) := F4.injective g (by
          rw [hd, F4.map_smul, F4.map_one, ← diag_one]
          exact J.ext (fun j => by simp [hc j]) fun j => by simp)
        refine ⟨f, fun _ => d k, d', ?_, hf⟩
        rw [hx, F4.map_smul, F4.map_one, ← diag_one]
        exact J.ext (fun j => by simp) fun j => by simp
      · have e1 : (g y).en (k + 1) = 0 := h1 _ (by
          rw [(fin3_add k).2.1, (fin3_add k).2.2.1, ← hk]
          exact fun h => hk' h.symm)
        have e2 : (g y).en (k + 2) = 0 := h1 _ (by
          rw [(fin3_add k).2.2.2.1, (fin3_add k).2.2.2.2]
          exact hk')
        obtain ⟨f, ⟨d', hf⟩, hf'⟩ := exists_block_diag k e1 e2
        obtain ⟨d'', hf''⟩ := hf' d hk
        exact ⟨f * g, d'', d', by rw [F4.mul_apply, hd, hf''], by rw [F4.mul_apply, hf]⟩
    · refine ⟨g, d, (g y).dg, hd, J.ext (fun j => (dg_diag _ _).symm) fun j => ?_⟩
      rw [en_diag, h1 j fun h => hall ⟨j, h⟩]
  · rintro ⟨g, d, d', h1, h2⟩
    refine LinearMap.ext fun z => F4.injective g ?_
    change g (x * (y * z)) = g (y * (x * z))
    rw [F4.map_mul, F4.map_mul, F4.map_mul, F4.map_mul, h1, h2]
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [dg_diag_mul]; ring
    · simp only [en_diag_mul]; module

end AlbertPairChannels
