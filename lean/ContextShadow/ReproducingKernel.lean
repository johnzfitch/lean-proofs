/-
"Every Context Casts a Shadow", Corollary 4.4: the reproducing kernel Hilbert space of the Eichler
kernel `K_k(y, y') = (y + y')^{-k}` on the recency interval `[ε, Y]`, and on `(0, ∞)`.

Mathlib has reproducing kernel Hilbert spaces and the theorem of Moore and Aronszajn: a positive
semidefinite kernel belongs to a space, unique up to an isometry that does not change the
functions. Let `H` be such a space for `K_k` on `[ε, Y]` and `J : H → L²(y^{k-2} dy)` the inclusion.
The reproducing property gives `J J* = T_K`. So `J` carries the orthonormal basis
`J* ψ_n / √σ_n` of `H` to `√σ_n ψ_n`, where `ψ_n` are the eigenfunctions of `T_K` with eigenvalues
`σ_n`, and this describes `J(H)` as the range of `T_K^{1/2}` with the norm `‖T_K^{-1/2} f‖`. The
eigenfunctions come from the library `EichlerKernel`.
-/
import ContextShadow.Kernel
import ContextShadow.Mellin
import Mathlib.Analysis.InnerProductSpace.Reproducing

namespace ContextShadow

open MeasureTheory Set Filter Topology EichlerKernel ContinuousLinearMap
open scoped InnerProductSpace

/-! ### Existence and uniqueness -/

/-- The kernel `(y + y')^{-k}` on a set `X` of positive numbers, as a matrix of operators of `ℝ`,
which is the form in which Mathlib takes a kernel. -/
noncomputable def eichlerMat (k : ℝ) (X : Set ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun y y' => ((y : ℝ) + y') ^ (-k) • ContinuousLinearMap.id ℝ ℝ

variable {k : ℝ}

lemma eichlerMat_apply (X : Set ℝ) (y y' : X) (v : ℝ) :
    eichlerMat k X y y' v = ((y : ℝ) + y') ^ (-k) * v := by simp [eichlerMat]

/-- The kernel is positive semidefinite, for every `k > 0` (Theorem 4.3). -/
theorem eichlerMat_posSemidef (hk : 0 < k) {X : Set ℝ} (hX : X ⊆ Ioi 0) :
    (eichlerMat k X).PosSemidef := by
  classical
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  constructor
  · ext y y'
    have h1 : star (ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ := star_one _
    simp [eichlerMat, Matrix.conjTranspose_apply, add_comm, h1]
  · intro v
    have h1 := (eichler_quadratic_form hk (n := v.support) (y := fun i => ((i : X) : ℝ))
      (fun i j hij => Subtype.ext (Subtype.ext hij)) (fun i => hX (i : X).2)
      (fun i => (v i : ℂ))).1
    have h2 : v.sum (fun x w => v.sum fun x' w' => ⟪eichlerMat k X x' x w, w'⟫_ℝ) =
        ∑ i : v.support, ∑ j : v.support, v i * v j * ((i : X) + (j : X) : ℝ) ^ (-k) := by
      rw [Finsupp.sum, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eichlerMat_apply, add_comm]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have h3 : (∑ i : v.support, ∑ j : v.support, v i * v j * ((i : X) + (j : X) : ℝ) ^ (-k)) =
        (Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (k - 1) *
          ‖∑ i : v.support, (v i : ℂ) * (Real.exp (-(((i : X) : ℝ) * t)) : ℂ)‖ ^ 2 := by
      have h4 := congrArg Complex.re h1
      rw [Complex.ofReal_re] at h4
      rw [← h4, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h2, h3]
    refine mul_nonneg (inv_nonneg.2 (Real.Gamma_pos_of_pos hk).le) ?_
    exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (sq_nonneg _)

/-- **Corollary 4.4, the theorem of Moore and Aronszajn for `K_k`.** For a set `X` of positive
numbers there is a complete reproducing kernel space of functions on `X` with the kernel
`(y + y')^{-k}`. Two such spaces consist of the same functions with the same norm. -/
theorem rkhs_exists (hk : 0 < k) {X : Set ℝ} (hX : X ⊆ Ioi 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ), RKHS.kernel H = eichlerMat k X := by
  have : Fact (eichlerMat k X).PosSemidef := ⟨eichlerMat_posSemidef hk hX⟩
  exact ⟨RKHS.OfKernel (eichlerMat k X), inferInstance, inferInstance, inferInstance,
    inferInstance, RKHS.OfKernel.kernel_ofKernel⟩

section

variable {X : Set ℝ} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [CompleteSpace H'] [RKHS ℝ H' X ℝ]

/-- **Corollary 4.4, uniqueness.** Two reproducing kernel spaces with the kernel `(y + y')^{-k}` on
`X` are the same space of functions with the same norm. -/
theorem rkhs_unique (h : RKHS.kernel H = eichlerMat k X) (h' : RKHS.kernel H' = eichlerMat k X) :
    ∃ e : H ≃ₗᵢ[ℝ] H', ∀ f : H, ⇑(e f) = f :=
  ⟨RKHS.equiv (h.trans h'.symm), RKHS.coe_equiv _⟩

end

/-! ### The inclusion in the weighted `L²` space -/

section

variable {ε Y : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Icc ε Y) ℝ]

lemma rkhs_continuous (hε : 0 < ε) (hker : RKHS.kernel H = eichlerMat k (Icc ε Y)) (h : H) :
    Continuous h := by
  refine RKHS.continuous_of_continuous_kernel ?_ h
  rw [hker]
  have h1 : Continuous fun p : Icc ε Y × Icc ε Y => ((p.1 : ℝ) + p.2) ^ (-k) := by
    refine Continuous.rpow_const (by fun_prop) fun p => Or.inl ?_
    have h1 := p.1.2.1
    have h2 := p.2.2.1
    exact (by linarith : (0 : ℝ) < p.1 + p.2).ne'
  exact h1.smul continuous_const

lemma rkhs_bound (hk : 0 < k) (hε : 0 < ε) (hker : RKHS.kernel H = eichlerMat k (Icc ε Y)) (h : H)
    (y : Icc ε Y) : ‖h y‖ ≤ √((2 * ε) ^ (-k)) * ‖h‖ := by
  have h1 := RKHS.norm_apply_le h y
  have h2 : ‖RKHS.kernel H y y‖ ≤ (2 * ε) ^ (-k) := by
    have hy := y.2.1
    rw [hker, eichlerMat, Matrix.of_apply, norm_smul, norm_id, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (norm_nonneg _))

/-- A function on `[ε, Y]`, extended to `ℝ` by its values at the end points. -/
noncomputable def extend (hY : ε < Y) (h : Icc ε Y → ℝ) (y : ℝ) : ℝ := h (projIcc ε Y hY.le y)

lemma memLp_extend (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hker : RKHS.kernel H = eichlerMat k (Icc ε Y)) (h : H) :
    MemLp (extend hY h) 2 (measK k ε Y) := by
  have := (intervalMeasure_measK k hε hY).finite
  exact MemLp.of_bound ((rkhs_continuous hε hker h).comp continuous_projIcc).aestronglyMeasurable
    _ (Eventually.of_forall fun y => rkhs_bound hk hε hker h _)

/-- The inclusion `J : H → L²([ε, Y], y^{k-2} dy)` of the reproducing kernel space. It is
continuous for every `k > 0`. -/
noncomputable def incl (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hker : RKHS.kernel H = eichlerMat k (Icc ε Y)) : H →L[ℝ] Lp ℝ 2 (measK k ε Y) :=
  haveI := (intervalMeasure_measK k hε hY).finite
  LinearMap.mkContinuous
    { toFun := fun h => (memLp_extend hk hε hY hker h).toLp
      map_add' := fun g h => by
        rw [← MemLp.toLp_add]
        congr 1
        ext y
        simp [extend]
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        congr 1
        ext y
        simp [extend] }
    ((measureUnivNNReal (measK k ε Y) : ℝ) ^ ((2 : ENNReal).toReal⁻¹) * √((2 * ε) ^ (-k)))
    fun h => by
      rw [mul_assoc]
      refine Lp.norm_le_of_ae_bound (by positivity) ?_
      filter_upwards [(memLp_extend hk hε hY hker h).coeFn_toLp] with y hy
      rw [LinearMap.coe_mk, AddHom.coe_mk, hy]
      exact rkhs_bound hk hε hker h _

variable (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (hker : RKHS.kernel H = eichlerMat k (Icc ε Y))

lemma incl_ae (h : H) : incl hk hε hY hker h =ᵐ[measK k ε Y] extend hY h :=
  (memLp_extend hk hε hY hker h).coeFn_toLp

lemma incl_injective : Function.Injective (incl hk hε hY hker) := by
  rw [injective_iff_map_eq_zero]
  intro h h0
  have hμ := intervalMeasure_measK k hε hY
  have h1 : extend hY h =ᵐ[measK k ε Y] fun _ => 0 := by
    have := incl_ae hk hε hY hker h
    rw [h0] at this
    exact this.symm.trans (Lp.coeFn_zero _ _ _)
  have h2 := hμ.eq_of_ae ((rkhs_continuous hε hker h).comp continuous_projIcc).continuousOn
    continuousOn_const h1
  refine RKHS.ext fun y => ?_
  have h3 := h2 y y.2
  simpa [extend, projIcc_of_mem hY.le y.2] using h3

lemma adjoint_incl_apply (g : Lp ℝ 2 (measK k ε Y)) (y : Icc ε Y) :
    (adjoint (incl hk hε hY hker) g) y = ∫ s, ((y : ℝ) + s) ^ (-k) * g s ∂(measK k ε Y) := by
  have h1 := RKHS.kerFun_inner (H := H) y 1 (adjoint (incl hk hε hY hker) g)
  rw [adjoint_inner_right, inner_eq_integral] at h1
  have h2 : ⟪(1 : ℝ), (adjoint (incl hk hε hY hker) g) y⟫_ℝ =
      (adjoint (incl hk hε hY hker) g) y := by simp
  rw [← h2, ← h1]
  refine integral_congr_ae ?_
  filter_upwards [incl_ae hk hε hY hker (RKHS.kerFun H y 1), ae_measK k hY] with s hs hs2
  rw [hs, extend, projIcc_of_mem hY.le hs2, RKHS.kerFun_apply, hker, eichlerMat_apply, mul_one,
    add_comm]

/-- `J J* = T_K`. -/
lemma incl_comp_adjoint :
    incl hk hε hY hker ∘L adjoint (incl hk hε hY hker) = opK k ε Y := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [incl_ae hk hε hY hker (adjoint (incl hk hε hY hker) g), opK_ae hk.le hε hY g,
    ae_measK k hY] with y h1 h2 h3
  rw [comp_apply, h1, h2, extend, projIcc_of_mem hY.le h3, adjoint_incl_apply]

/-! ### The orthonormal basis of the reproducing kernel space -/

variable {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opK k ε Y) σ ψ)

/-- The vector `J* ψ_n / √σ_n`. -/
noncomputable def rkhsVec (_ : EigenSeq (opK k ε Y) σ ψ) (n : ℕ) : H :=
  (√(σ n))⁻¹ • adjoint (incl hk hε hY hker) (ψ n)

include he in
lemma incl_rkhsVec (n : ℕ) :
    incl hk hε hY hker (rkhsVec hk hε hY hker he n) = √(σ n) • ψ n := by
  have h1 := congrArg (fun T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y) => T (ψ n))
    (incl_comp_adjoint hk hε hY hker)
  simp only [comp_apply] at h1
  have h2 := Real.sqrt_pos.2 (he.pos n)
  rw [rkhsVec, map_smul, h1, he.eig, smul_smul]
  congr 1
  nth_rewrite 2 [← Real.mul_self_sqrt (he.pos n).le]
  field_simp

include he in
lemma inner_rkhsVec (n : ℕ) (h : H) :
    ⟪rkhsVec hk hε hY hker he n, h⟫_ℝ = (√(σ n))⁻¹ * ⟪ψ n, incl hk hε hY hker h⟫_ℝ := by
  rw [rkhsVec, real_inner_smul_left, adjoint_inner_left]

include he in
lemma orthonormal_rkhsVec : Orthonormal ℝ (rkhsVec hk hε hY hker he) := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_rkhsVec, incl_rkhsVec, real_inner_smul_right, orthonormal_iff_ite.1 he.orth m n]
  split_ifs with h
  · subst h
    have h2 := Real.sqrt_pos.2 (he.pos m)
    field_simp
  · simp

/-- The vectors `J* ψ_n / √σ_n` are an orthonormal basis of `H`. -/
noncomputable def rkhsBasis : HilbertBasis ℕ ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_rkhsVec hk hε hY hker he) <| by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have h1 : ∀ n, ⟪ψ n, incl hk hε hY hker h⟫_ℝ = 0 := fun n => by
      have h2 := (Submodule.mem_orthogonal _ _).1 hh _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [inner_rkhsVec] at h2
      exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (Real.sqrt_pos.2 (he.pos n)).ne')
    have h2 := he.eq_zero (opK_compact hk hε hY).1
      (fun u hu => opK_injective hk hε hY (by rw [hu, map_zero])) h1
    exact incl_injective hk hε hY hker (by rw [h2, map_zero])

lemma rkhsBasis_apply (n : ℕ) :
    rkhsBasis hk hε hY hker he n = rkhsVec hk hε hY hker he n := by simp [rkhsBasis]

/-! ### The norm -/

/-- **Corollary 4.4, the inclusion.** Every function of the reproducing kernel space `H` of `K_k`
on `[ε, Y]` is continuous. The inclusion `J : H → L²([ε,Y], y^{k-2} dy)` is injective and
continuous, `J J*` is the integral operator `T_K` with the kernel `(y+y')^{-k}`, and `T_K` is
compact and injective. -/
theorem rkhs_inclusion :
    (∀ h : H, Continuous h ∧ incl hk hε hY hker h =ᵐ[measK k ε Y] extend hY h) ∧
      Function.Injective (incl hk hε hY hker) ∧
      incl hk hε hY hker ∘L adjoint (incl hk hε hY hker) = opK k ε Y ∧
      IsCompactOperator (opK k ε Y) ∧ Function.Injective (opK k ε Y) :=
  ⟨fun h => ⟨rkhs_continuous hε hker h, incl_ae hk hε hY hker h⟩, incl_injective hk hε hY hker,
    incl_comp_adjoint hk hε hY hker, (opK_compact hk hε hY).1, opK_injective hk hε hY⟩

include he in
/-- **Corollary 4.4 in the eigenbasis of `T_K`.** With the eigenvalues `σ_n` and the orthonormal
eigenfunctions `ψ_n` of `T_K`, `‖h‖²_H = ∑ ⟨ψ_n, h⟩² / σ_n`, and `f ∈ L²` belongs to `H` exactly
when this sum is finite. -/
theorem rkhs_norm_series :
    (∀ h : H, HasSum (fun n => ⟪ψ n, incl hk hε hY hker h⟫_ℝ ^ 2 / σ n) (‖h‖ ^ 2)) ∧
      ∀ f, (∃ h, incl hk hε hY hker h = f) ↔ Summable fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n := by
  have h1 : ∀ h : H, HasSum (fun n => ⟪ψ n, incl hk hε hY hker h⟫_ℝ ^ 2 / σ n) (‖h‖ ^ 2) := by
    intro h
    have h2 := (rkhsBasis hk hε hY hker he).hasSum_inner_mul_inner h h
    rw [real_inner_self_eq_norm_sq] at h2
    refine h2.congr_fun fun n => ?_
    rw [real_inner_comm (rkhsBasis hk hε hY hker he n) h, rkhsBasis_apply, inner_rkhsVec, ← sq,
      mul_pow, inv_pow, Real.sq_sqrt (he.pos n).le]
    ring
  refine ⟨h1, fun f => ⟨?_, fun hf => ?_⟩⟩
  · rintro ⟨h, rfl⟩
    exact (h1 h).summable
  · have h2 : Memℓp (fun n => ⟪ψ n, f⟫_ℝ / √(σ n)) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine hf.congr fun n => ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (he.pos n).le]
    refine ⟨(rkhsBasis hk hε hY hker he).repr.symm ⟨_, h2⟩, ?_⟩
    have hc := (opK_compact hk hε hY).1
    have hi : ∀ u, opK k ε Y u = 0 → u = 0 := fun u hu =>
      opK_injective hk hε hY (by rw [hu, map_zero])
    refine sub_eq_zero.1 (he.eq_zero hc hi fun n => ?_)
    have h3 := inner_rkhsVec hk hε hY hker he n
      ((rkhsBasis hk hε hY hker he).repr.symm ⟨_, h2⟩)
    rw [← rkhsBasis_apply, ← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      at h3
    have h4 := Real.sqrt_pos.2 (he.pos n)
    change ⟪ψ n, f⟫_ℝ / √(σ n) = _ at h3
    rw [inner_sub_right, sub_eq_zero]
    field_simp at h3
    exact h3.symm

/-- The isometry of `L²` onto `H` that carries `ψ_n` to `J* ψ_n / √σ_n`. -/
noncomputable def rkhsIso : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] H :=
  (he.basis (opK_compact hk hε hY).1 (fun u hu =>
    opK_injective hk hε hY (by rw [hu, map_zero]))).repr.trans
      (rkhsBasis hk hε hY hker he).repr.symm

lemma rkhsIso_apply (n : ℕ) :
    rkhsIso hk hε hY hker he (ψ n) = rkhsVec hk hε hY hker he n := by
  classical
  have h1 := (he.basis (opK_compact hk hε hY).1 (fun u hu =>
    opK_injective hk hε hY (by rw [hu, map_zero]))).repr_self n
  rw [he.basis_apply] at h1
  rw [rkhsIso, LinearIsometryEquiv.trans_apply, h1, HilbertBasis.repr_symm_single, rkhsBasis_apply]

include he in
/-- **Corollary 4.4, equation (16).** There is a symmetric, positive and injective operator `S` with
`S² = T_K`, that is `S = T_K^{1/2}`. Its range is `H`, and `‖S g‖_H = ‖g‖`, that is
`‖f‖_H = ‖T_K^{-1/2} f‖` for `f ∈ H`. -/
theorem rkhs_sqrt :
    ∃ S : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y),
      S.IsSymmetric ∧ (∀ u, 0 ≤ ⟪S u, u⟫_ℝ) ∧ S ∘L S = opK k ε Y ∧ Function.Injective S ∧
      (∀ n, S (ψ n) = √(σ n) • ψ n) ∧ range S = range (incl hk hε hY hker) ∧
      ∀ (h : H) g, S g = incl hk hε hY hker h → ‖h‖ = ‖g‖ := by
  have hc := (opK_compact hk hε hY).1
  have hi : ∀ u, opK k ε Y u = 0 → u = 0 := fun u hu =>
    opK_injective hk hε hY (by rw [hu, map_zero])
  set J := incl hk hε hY hker with hJ
  set W := rkhsIso hk hε hY hker he with hW
  set b := he.basis hc hi with hb
  let W' : Lp ℝ 2 (measK k ε Y) →L[ℝ] H := W.toContinuousLinearEquiv.toContinuousLinearMap
  have hW' : ∀ u, W' u = W u := fun u => rfl
  set S := J ∘L W' with hS
  have hSu : ∀ u, S u = J (W u) := fun u => rfl
  have h1 : ∀ n, S (ψ n) = √(σ n) • ψ n := fun n => by
    rw [hSu, hW, rkhsIso_apply, hJ, incl_rkhsVec]
  have h2 : ∀ u n, ⟪ψ n, S u⟫_ℝ = √(σ n) * ⟪ψ n, u⟫_ℝ := by
    intro u n
    have h3 : adjoint J (ψ n) = √(σ n) • W (ψ n) := by
      have := Real.sqrt_pos.2 (he.pos n)
      rw [hW, rkhsIso_apply, rkhsVec, smul_smul, mul_inv_cancel₀ this.ne', one_smul]
    rw [hSu, ← adjoint_inner_left, h3, real_inner_smul_left, W.inner_map_map]
  have h3 : ∀ u v, HasSum (fun n => √(σ n) * ⟪ψ n, u⟫_ℝ * ⟪ψ n, v⟫_ℝ) ⟪S u, v⟫_ℝ := by
    intro u v
    refine (b.hasSum_inner_mul_inner (S u) v).congr_fun fun n => ?_
    rw [real_inner_comm (b n) (S u), hb, he.basis_apply, h2]
  have h4 : S.IsSymmetric := fun u v => by
    refine (h3 u v).unique ?_
    have := h3 v u
    rw [real_inner_comm] at this
    exact this.congr_fun fun n => by ring
  refine ⟨S, h4, fun u => (h3 u u).nonneg fun n => ?_, ?_, ?_, h1, ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · ext1 u
    refine sub_eq_zero.1 (he.eq_zero hc hi fun n => ?_)
    rw [inner_sub_right, comp_apply, h2, h2, ← mul_assoc, Real.mul_self_sqrt (he.pos n).le,
      he.inner_apply (opK_compact hk hε hY).2.1, sub_self]
  · exact (incl_injective hk hε hY hker).comp W.injective
  · ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨W g, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨W.symm h, by rw [hSu, W.apply_symm_apply]⟩
  · intro h g hg
    have h5 : W g = h := incl_injective hk hε hY hker hg
    rw [← h5, W.norm_map]

/-- A symmetric operator with a compact square maps the unit ball into a compact set. -/
lemma exists_compact_image_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : E →L[ℝ] E} (hS : S.IsSymmetric) (hc : IsCompactOperator (S ∘L S)) :
    ∃ K : Set E, IsCompact K ∧ S '' Metric.closedBall 0 1 ⊆ K := by
  obtain ⟨K, hK, h1⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := (S ∘L S).toLinearMap) hc 1
  have h0 : TotallyBounded ((fun x => S (S x)) '' Metric.closedBall 0 1) :=
    hK.totallyBounded.subset h1
  have h2 := totallyBounded_iff_subset.1 h0
  have h3 : TotallyBounded (S '' Metric.closedBall 0 1) := by
    refine Metric.totallyBounded_iff.2 fun ε hε => ?_
    have hε2 : 0 < ε ^ 2 / 2 := by positivity
    obtain ⟨t, ht, hf, h4⟩ := h2 _ (Metric.dist_mem_uniformity hε2)
    have h5 : ∀ y : E, ∃ x : E, y ∈ t → x ∈ Metric.closedBall (0 : E) 1 ∧ S (S x) = y := fun y => by
      by_cases hy : y ∈ t
      · obtain ⟨x, hx, hxy⟩ := ht hy
        exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
      · exact ⟨0, fun h => absurd h hy⟩
    choose f hf1 using h5
    refine ⟨(fun y => S (f y)) '' t, hf.image _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h5⟩ := mem_iUnion₂.1 (h4 (mem_image_of_mem _ hx))
    obtain ⟨b1, b2⟩ := hf1 y hy
    refine mem_iUnion₂.2 ⟨S (f y), mem_image_of_mem _ hy, ?_⟩
    have h6 : ‖S (S (x - f y))‖ < ε ^ 2 / 2 := by
      have h7 : dist (S (S x)) y < ε ^ 2 / 2 := h5
      rw [← b2, dist_eq_norm] at h7
      rw [map_sub, map_sub]
      exact h7
    have h8 : ‖x - f y‖ ≤ 2 := by
      have a1 : ‖x‖ ≤ 1 := by simpa using hx
      have a2 : ‖f y‖ ≤ 1 := by simpa using b1
      linarith [norm_sub_le x (f y)]
    have h9 : ‖S (x - f y)‖ ^ 2 < ε ^ 2 := by
      calc ‖S (x - f y)‖ ^ 2 = ⟪S (S (x - f y)), x - f y⟫_ℝ := by
            rw [← real_inner_self_eq_norm_sq]; exact (hS (S (x - f y)) (x - f y)).symm
        _ ≤ ‖S (S (x - f y))‖ * ‖x - f y‖ := real_inner_le_norm _ _
        _ ≤ ‖S (S (x - f y))‖ * 2 := mul_le_mul_of_nonneg_left h8 (norm_nonneg _)
        _ < ε ^ 2 := by linarith
    rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h9
  exact ⟨_, h3.closure.isCompact_of_isClosed isClosed_closure, subset_closure⟩

/-- **Corollary 4.4, the inclusion is compact and has dense range.** -/
theorem rkhs_inclusion_compact :
    IsCompactOperator (incl hk hε hY hker) ∧ DenseRange (incl hk hε hY hker) := by
  obtain ⟨ψ, he⟩ := exists_eigenSeq_opK hk hε hY
  obtain ⟨S, h1, -, h2, -, -, h3, h4⟩ := rkhs_sqrt hk hε hY hker he
  constructor
  · obtain ⟨K, hK, h5⟩ := exists_compact_image_ball h1 (by rw [h2]; exact (opK_compact hk hε hY).1)
    refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
      ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ one_pos, K, hK, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨g, hg⟩ : incl hk hε hY hker h ∈ range S := by rw [h3]; exact mem_range_self h
    rw [← hg]
    refine h5 (mem_image_of_mem _ ?_)
    rw [mem_closedBall_zero_iff] at hh ⊢
    rwa [← h4 h g hg]
  · set J := incl hk hε hY hker with hJ
    have h5 : (J.range)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have h6 : adjoint J v = 0 := by
        refine ext_inner_right ℝ fun h => ?_
        rw [adjoint_inner_left, inner_zero_left, real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).1 hv _ ⟨h, rfl⟩
      refine opK_injective hk hε hY ?_
      rw [map_zero, ← incl_comp_adjoint hk hε hY hker, comp_apply, h6, map_zero]
    have h7 := (Submodule.topologicalClosure_eq_top_iff (K := J.range)).2 h5
    have h8 := (Submodule.dense_iff_topologicalClosure_eq_top (s := J.range)).2 h7
    have h9 : (J.range : Set (Lp ℝ 2 (measK k ε Y))) = range J := by ext; simp
    rwa [h9] at h8

/-- **Corollary 4.4, the inequality of equation (16).** `‖f‖²_H ≥ ‖T_K‖⁻¹ ‖f‖²_{L²}`, and
`‖T_K‖ > 0`. -/
theorem rkhs_norm_ge :
    0 < ‖opK k ε Y‖ ∧
      ∀ h : H, ‖opK k ε Y‖⁻¹ * ‖incl hk hε hY hker h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  have h1 : ‖opK k ε Y‖ = ‖incl hk hε hY hker‖ ^ 2 := by
    have h2 := norm_adjoint_comp_self (adjoint (incl hk hε hY hker))
    rwa [adjoint_adjoint, incl_comp_adjoint, LinearIsometryEquiv.norm_map, ← sq] at h2
  have h2 : 0 < ‖opK k ε Y‖ := by
    obtain ⟨ψ, he⟩ := exists_eigenSeq_opK hk hε hY
    refine norm_pos_iff.2 fun h0 => ?_
    have h3 := he.eig 0
    rw [h0, zero_apply] at h3
    have h4 := he.orth.1 0
    rcases smul_eq_zero.1 h3.symm with h5 | h5
    · exact (he.pos 0).ne' h5
    · rw [h5, norm_zero] at h4
      exact zero_ne_one h4
  refine ⟨h2, fun h => ?_⟩
  rw [inv_mul_le_iff₀ h2, h1, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm _ _) 2

/-- **Corollary 4.4, the norm of `H` is strictly stronger.** No constant `C` gives
`‖h‖_H ≤ C ‖h‖_{L²}` on `H`, because the eigenvalues of `T_K` tend to zero. -/
theorem rkhs_norm_strictly_stronger (C : ℝ) :
    ∃ h : H, C * ‖incl hk hε hY hker h‖ < ‖h‖ := by
  obtain ⟨ψ, he⟩ := exists_eigenSeq_opK hk hε hY
  have h1 : Tendsto (fun n => C * √(sigma k 1 (Real.log ε) (Real.log Y) n)) atTop (𝓝 0) := by
    simpa using ((he.tendsto (opK_compact hk hε hY).1).sqrt).const_mul C
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨rkhsVec hk hε hY hker he n, ?_⟩
  rwa [incl_rkhsVec, norm_smul, he.orth.1 n, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    (orthonormal_rkhsVec hk hε hY hker he).1 n]

end

/-! ### The half-line -/

/-- **Corollary 4.4, on `(0, ∞)`.** Let `k > 1` and let `H` be the reproducing kernel space of
`(y+y')^{-k}` on all positive numbers. For `K_{y₀} = (· + y₀)^{-k}` the quotient of
`∫_0^∞ K_{y₀}² y^{k-2} dy` and `‖K_{y₀}‖²_H` is `2^k B(k-1, k+1) / y₀`. -/
theorem rkhs_ratio (hk : 1 < k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Ioi (0 : ℝ)) ℝ] (hker : RKHS.kernel H = eichlerMat k (Ioi 0))
    (y₀ : Ioi (0 : ℝ)) :
    (∀ y : Ioi (0 : ℝ), RKHS.kerFun H y₀ 1 y = ((y : ℝ) + y₀) ^ (-k)) ∧
      (∫ y in Ioi (0 : ℝ), ((y + y₀) ^ (-k)) ^ 2 * y ^ (k - 2)) / ‖RKHS.kerFun H y₀ (1 : ℝ)‖ ^ 2 =
        2 ^ k * realBeta (k - 1) (k + 1) / y₀ := by
  have hy : (0 : ℝ) < y₀ := y₀.2
  have h1 : ∀ y : Ioi (0 : ℝ), RKHS.kerFun H y₀ 1 y = ((y : ℝ) + y₀) ^ (-k) := fun y => by
    rw [RKHS.kerFun_apply, hker, eichlerMat_apply, mul_one]
  refine ⟨h1, ?_⟩
  have h2 : ‖RKHS.kerFun H y₀ (1 : ℝ)‖ ^ 2 = (2 * y₀ : ℝ) ^ (-k) := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, h1, two_mul]
    simp
  have h3 : ∫ y in Ioi (0 : ℝ), ((y + y₀) ^ (-k)) ^ 2 * y ^ (k - 2) =
      realBeta (k - 1) (k + 1) * (y₀ : ℝ) ^ (-k - 1) := by
    have h4 := mellin_kernel (k := 2 * k) (s := -k) (by linarith) (by linarith) hy
    rw [show -k + 2 * k - 1 = k - 1 by ring, show 1 - -k = k + 1 by ring,
      show -k + 2 * k - 2 = k - 2 by ring] at h4
    rw [← h4]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy' => ?_
    have h5 : (0 : ℝ) < y + y₀ := add_pos hy' hy
    change ((y + y₀) ^ (-k)) ^ 2 * y ^ (k - 2) = (y₀ + y) ^ (-(2 * k)) * y ^ (k - 2)
    rw [← Real.rpow_mul_natCast h5.le, add_comm y]
    congr 2
    push_cast; ring
  rw [h2, h3, Real.mul_rpow two_pos.le hy.le, Real.rpow_sub_one hy.ne',
    Real.rpow_neg two_pos.le]
  have h6 := Real.rpow_pos_of_pos hy (-k)
  have h7 := Real.rpow_pos_of_pos two_pos k
  field_simp

/-- **Corollary 4.4, why `ε > 0` is needed.** On `(0, ∞)`, for `k > 1`, the quotient of the last
theorem is unbounded as `y₀ → 0`, so the weighted `L²` norm is not bounded by the norm of `H`. -/
theorem rkhs_half_line_unbounded (hk : 1 < k) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Ioi (0 : ℝ)) ℝ]
    (hker : RKHS.kernel H = eichlerMat k (Ioi 0)) (C : ℝ) :
    ∃ y₀ : Ioi (0 : ℝ), C * ‖RKHS.kerFun H y₀ (1 : ℝ)‖ ^ 2 <
      ∫ y in Ioi (0 : ℝ), ((y + y₀) ^ (-k)) ^ 2 * y ^ (k - 2) := by
  have hB : 0 < realBeta (k - 1) (k + 1) := div_pos (mul_pos
    (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))
  have hA : 0 < 2 ^ k * realBeta (k - 1) (k + 1) := mul_pos (Real.rpow_pos_of_pos two_pos k) hB
  have hy : 0 < 2 ^ k * realBeta (k - 1) (k + 1) / (|C| + 1) := by positivity
  refine ⟨⟨_, hy⟩, ?_⟩
  obtain ⟨h1, h2⟩ := rkhs_ratio hk hker ⟨_, hy⟩
  have h3 : 0 < ‖RKHS.kerFun H (⟨_, hy⟩ : Ioi (0 : ℝ)) (1 : ℝ)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, h1]
    have : 0 < (2 ^ k * realBeta (k - 1) (k + 1) / (|C| + 1) +
      2 ^ k * realBeta (k - 1) (k + 1) / (|C| + 1)) ^ (-k) := Real.rpow_pos_of_pos (by positivity) _
    simpa using this
  rw [← lt_div_iff₀ h3, h2, div_div_cancel₀ hA.ne']
  exact (le_abs_self C).trans_lt (lt_add_one _)

end ContextShadow
