/-
The fidelity hierarchy for the operators of the papers in their own spaces.

`opK k ε Y` is `T_K` on `L²([ε,Y], y^{k-2} dy)`, `(T_K f)(y) = ∫ (y+y')^{-k} f(y') y'^{k-2} dy'`.
`opA k α a b` is `T_α` on `L²([a,b], e^{-αt} dt)`, `(T_α f)(t) = ∫ (2cosh((t-s)/2))^{-k} f(s)
e^{-αs} ds`. Both are unitarily equivalent to operators `Top` on `L²([a,b], dt)`; the eigenvalues
are `sigma k 1 (log ε) (log Y)` and `sigma k α a b`, the eigenfunction of index `n` has exactly `n`
zeros, and the fidelities are strictly ordered. This is Theorem 4.1 of "Shadow Tokens: proofs" for
`T_K`, and Theorem 4.2, Corollary 4.3 and Proposition 4.4 of "The Measure Deformation Bridge". The
last section shows that the eigenfunctions of `T_PT` are even or odd about the midpoint.
-/
import EichlerKernel.Transfer

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-! ### Eigenfunctions under a substitution -/

/-- The continuous eigenfunctions correspond to each other: `ψ(t) = r(t) χ(φ(t))`. -/
lemma IsSubst.efun_equiv {μ ν : Measure ℝ} {φ r : ℝ → ℝ} (h : IsSubst μ ν φ r)
    {K K' : ℝ → ℝ → ℝ} (hKK : ∀ t s, K t s = r t * K' (φ t) (φ s) * r s) (l : ℝ) (u : Lp ℝ 2 ν)
    (t : ℝ) : efun μ K l (h.equiv u) t = r t * efun ν K' l u (φ t) := by
  have h1 : ∫ s, K t s * h.equiv u s ∂μ = r t * ∫ y, K' (φ t) y * u y ∂ν := by
    rw [integral_congr_mul (h.equiv_ae u), h.integral_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [substFun, hKK]
    ring
  rw [efun, efun, h1]
  ring

/-! ### The deformation family `T_α` -/

variable {k α a b lam : ℝ}

/-- The measure `e^{-αt} dt` on `[a, b]`. -/
noncomputable def measA (α a b : ℝ) : Measure ℝ :=
  (lebI a b).withDensity fun t => ENNReal.ofReal (Real.exp (-α * t))

lemma isSubst_measA (α a b : ℝ) :
    IsSubst (lebI a b) (measA α a b) id fun t => Real.exp (-α * t / 2) where
  emb := MeasurableEmbedding.id
  meas := by fun_prop
  pos _ := Real.exp_pos _
  map_eq := by
    rw [Measure.map_id, measA]
    congr 1; funext t
    rw [sq, ← Real.exp_add]; congr 2; ring

lemma intervalMeasure_measA (α : ℝ) (hab : a < b) : IntervalMeasure (measA α a b) a b :=
  (intervalMeasure_volume hab).withDensity (by fun_prop) (by fun_prop) fun _ _ => Real.exp_pos _

instance (α a b : ℝ) : IsFiniteMeasure (measA α a b) := by
  rcases lt_or_ge a b with h | h
  · exact (intervalMeasure_measA α h).finite
  · have : lebI a b = 0 := by rw [lebI, Set.Ioc_eq_empty (not_lt.2 h), Measure.restrict_empty]
    rw [measA, this, withDensity_zero_left]
    infer_instance

/-- **The deformation family** of "The Measure Deformation Bridge", Definition 4.1:
`(T_α f)(t) = ∫_a^b (2cosh((t-s)/2))^{-k} f(s) e^{-αs} ds` on `L²([a,b], e^{-αt} dt)`. -/
noncomputable def opA (k α a b : ℝ) : Lp ℝ 2 (measA α a b) →L[ℝ] Lp ℝ 2 (measA α a b) :=
  intOp (measA α a b) (ptKer k)

lemma sqKer_measA (k α : ℝ) (hab : a < b) : SqKer (measA α a b) (ptKer k) :=
  (intervalMeasure_measA α hab).sqKer (continuous_ptKer k)

/-- The formula of the definition. -/
theorem opA_ae (hab : a < b) (f : Lp ℝ 2 (measA α a b)) :
    opA k α a b f =ᵐ[measA α a b]
      fun t => ∫ s in Set.Ioc a b, ptKer k t s * f s * Real.exp (-α * s) := by
  filter_upwards [intOp_ae (sqKer_measA k α hab) f] with t ht
  rw [opA, ht, (isSubst_measA α a b).integral_eq]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [id]
  rw [show Real.exp (-α * s / 2) ^ 2 = Real.exp (-α * s) by
    rw [sq, ← Real.exp_add]; congr 1; ring]
  ring

/-- **`T_α` is unitarily equivalent to `D_α T_0 D_α`** on `L²([a,b], dt)`, `D_α = e^{-αt/2}`; the
unitary map is multiplication by `e^{-αt/2}`. -/
theorem opA_unitary (k α : ℝ) (hab : a < b) :
    ∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (opA k α a b f) = Top k α a b (U f) :=
  ⟨(isSubst_measA α a b).equiv, (isSubst_measA α a b).equiv_ae,
    (isSubst_measA α a b).equiv_intOp (sqKer_measA k α hab) (sqKer_aKer k α a b) fun _ _ => rfl⟩

/-- **Hierarchy invariance** ("The Measure Deformation Bridge", Theorem 4.2(i),(ii)), for every real
`α` and every `k > 0`. For every complete list of eigenvalues and eigenfunctions of `T_α`, the
eigenvalues are `sigma k α a b`, they are positive and strictly decreasing, the eigenfunction of
index `n` has exactly `n` zeros on `[a,b]`, each a sign change, and the fidelities are strictly
decreasing. -/
theorem opA_hierarchy (hk : 0 < k) (hab : a < b) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measA α a b)}
    (he : EigenSeq (opA k α a b) σ ψ) :
    σ = sigma k α a b ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ n, HasNodes (efun (measA α a b) (ptKer k) (σ n) (ψ n)) a b n) ∧
      ∀ lam, 0 < lam → StrictAnti fun n => fid (σ n) lam := by
  have h1 := gantmacher_krein (intervalMeasure_measA α hab) (continuous_ptKer k) (ptKer_symm k)
    ((stp_ptKer hk).mono (Set.subset_univ _)) he
  obtain ⟨U, -, hU⟩ := opA_unitary k α hab
  have h2 : EigenSeq (Top k α a b) σ (U ∘ ψ) := he.transfer U.symm fun u => by
    apply U.injective; rw [hU]; simp
  refine ⟨sigma_unique hk hab h2, h1.1, he.pos, h1.2, fun lam hl m n hmn => ?_⟩
  exact fid_lt_fid hl (he.pos n).le (h1.1 hmn)

/-- A complete list of eigenvalues and eigenfunctions of `T_α` exists. -/
theorem exists_eigenSeq_opA (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ ψ, EigenSeq (opA k α a b) (sigma k α a b) ψ := by
  obtain ⟨U, -, hU⟩ := opA_unitary k α hab
  exact ⟨_, (eigenSeq_sigma hk hab α).transfer U hU⟩

/-- `T_α` is compact, self-adjoint and positive ("The Measure Deformation Bridge", after
Definition 4.1). The form is positive on every `u ≠ 0`, so `T_α` is injective. -/
theorem opA_compact (hk : 0 < k) (α : ℝ) (hab : a < b) :
    IsCompactOperator (opA k α a b) ∧ (opA k α a b).IsSymmetric ∧
      ∀ u, u ≠ 0 → 0 < ⟪opA k α a b u, u⟫_ℝ := by
  refine ⟨intOp_isCompact (sqKer_measA k α hab),
    intOp_isSymmetric (sqKer_measA k α hab) (ptKer_symm k), fun u hu => ?_⟩
  obtain ⟨U, -, hU⟩ := opA_unitary k α hab
  rw [← U.inner_map_map, hU]
  exact Top_inner_pos hk hab α ((map_ne_zero_iff U U.injective).2 hu)

/-- **Fidelity tables are lower bounds** ("The Measure Deformation Bridge", Corollary 4.3, and
"Shadow Tokens: proofs", Remark 7.4). If `b ≤ 0`, that is `Y ≤ 1`, the fidelity of each mode of
`T_PT` is below the fidelity of the same mode of `T_K`. -/
theorem fid_pt_lt_fid_K (hk : 0 < k) (hab : a < b) (hb : b ≤ 0) (hl : 0 < lam) (n : ℕ) :
    fid (sigma k 0 a b n) lam < fid (sigma k 1 a b n) lam :=
  fid_lt_fid hl (sigma_pos hk hab 0 n).le (sigma_lt_sigma_of_alpha hk hab hb zero_lt_one n)

/-! ### The operator `T_K` in the variable `y` -/

variable {ε Y : ℝ}

/-- The Petersson measure `y^{k-2} dy` on `[ε, Y]`. -/
noncomputable def measK (k ε Y : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc ε Y)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

/-- The Eichler kernel `(y + y')^{-k}`. -/
noncomputable def kerK (k y y' : ℝ) : ℝ := (y + y') ^ (-k)

/-- The operator `T_K` on `L²([ε,Y], y^{k-2} dy)` with kernel `(y + y')^{-k}`. -/
noncomputable def opK (k ε Y : ℝ) [SFinite (measK k ε Y)] :
    Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y) := intOp (measK k ε Y) (kerK k)

instance (k ε Y : ℝ) : SFinite (measK k ε Y) := by rw [measK]; infer_instance

lemma isSubst_measK (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    IsSubst (lebI (Real.log ε) (Real.log Y)) (measK k ε Y) Real.exp
      fun t => Real.exp ((k - 1) * t / 2) where
  emb := Real.continuous_exp.measurableEmbedding Real.exp_injective
  meas := by fun_prop
  pos _ := Real.exp_pos _
  map_eq := by
    have he : MeasurableEmbedding Real.exp :=
      Real.continuous_exp.measurableEmbedding Real.exp_injective
    have him : Real.exp '' Set.Ioc (Real.log ε) (Real.log Y) = Set.Ioc ε Y := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(Real.log_lt_iff_lt_exp hε).1 ht.1, (Real.le_log_iff_exp_le (hε.trans hY)).1 ht.2⟩
      · intro hy
        have h0 : 0 < y := hε.trans hy.1
        exact ⟨Real.log y, ⟨Real.log_lt_log hε hy.1, Real.log_le_log h0 hy.2⟩, Real.exp_log h0⟩
    ext A hA
    have hB : MeasurableSet (Real.exp ⁻¹' A) := he.measurable hA
    rw [measK, Measure.map_apply he.measurable hA, withDensity_apply _ hB, withDensity_apply _ hA,
      Measure.restrict_restrict hB, Measure.restrict_restrict hA, ← him, ← Set.image_preimage_inter,
      lintegral_image_eq_lintegral_abs_deriv_mul (hB.inter measurableSet_Ioc)
        (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
    refine lintegral_congr fun t => ?_
    have h := Real.exp_pos t
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos h]
    congr 1
    rw [← Real.exp_mul, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring

/-- In the variable `t = log y` the kernel of `T_K` is `e^{-(t+s)/2} (2cosh((t-s)/2))^{-k}`. -/
lemma aKer_one_eq (k t s : ℝ) : aKer k 1 t s = Real.exp ((k - 1) * t / 2) *
    kerK k (Real.exp t) (Real.exp s) * Real.exp ((k - 1) * s / 2) := by
  rw [aKer_eq, kerK]

lemma ae_measK (k : ℝ) (hY : ε < Y) : ∀ᵐ y ∂(measK k ε Y), y ∈ Set.Icc ε Y := by
  have h1 : ∀ᵐ y ∂(volume.restrict (Set.Ioc ε Y)), y ∈ Set.Icc ε Y :=
    (intervalMeasure_volume hY).ae_mem
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

lemma intervalMeasure_measK (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    IntervalMeasure (measK k ε Y) ε Y := by
  refine (intervalMeasure_volume hY).withDensity (w := fun y => y ^ (k - 2)) ?_ (by fun_prop)
    fun y hy => Real.rpow_pos_of_pos (hε.trans_le hy.1) _
  exact ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (hε.trans_le hy.1).ne'

lemma sqKer_measK (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) : SqKer (measK k ε Y) (kerK k) := by
  have := (intervalMeasure_measK k hε hY).finite
  have hm : Measurable (uncurry (kerK k)) := by
    unfold kerK; fun_prop
  refine MemLp.of_bound hm.aestronglyMeasurable ((2 * ε) ^ (-k)) ?_
  have h1 := ae_measK k hY
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h1] with p hp hq
  have h2 : 0 < p.1 + p.2 := by linarith [hp.1, hq.1]
  rw [uncurry, kerK, Real.norm_of_nonneg (Real.rpow_nonneg h2.le _)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hp.1, hq.1]) (by linarith)

/-- The formula of the definition of `T_K`. -/
theorem opK_ae (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) (f : Lp ℝ 2 (measK k ε Y)) :
    opK k ε Y f =ᵐ[measK k ε Y] fun y => ∫ y', (y + y') ^ (-k) * f y' ∂(measK k ε Y) :=
  intOp_ae (sqKer_measK hk hε hY) f

/-- **`T_K` in the variable `t = log y`.** The unitary map `(U f)(t) = e^{(k-1)t/2} f(e^t)` of
`L²([ε,Y], y^{k-2}dy)` onto `L²([log ε, log Y], dt)` carries `T_K` to the operator with kernel
`e^{-(t+s)/2} (2cosh((t-s)/2))^{-k}`, which is `D T_PT D` with `D = e^{-t/2}`. -/
theorem opK_unitary (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      ∀ f, U (opK k ε Y f) = Top k 1 (Real.log ε) (Real.log Y) (U f) :=
  ⟨(isSubst_measK k hε hY).equiv, (isSubst_measK k hε hY).equiv_ae,
    (isSubst_measK k hε hY).equiv_intOp (sqKer_measK hk hε hY) (sqKer_aKer k 1 _ _)
      (aKer_one_eq k)⟩

/-- **`T_K` is the member `α = 1` of the deformation family** ("The Measure Deformation Bridge",
Definition 4.1): the unitary map `(U f)(t) = e^{kt/2} f(e^t)` of `L²([ε,Y], y^{k-2}dy)` onto
`L²([log ε, log Y], e^{-t}dt)` carries `T_K` to `T_1`. -/
theorem opK_unitary_opA (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (measA 1 (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[measA 1 (Real.log ε) (Real.log Y)]
        fun t => Real.exp (k * t / 2) * f (Real.exp t)) ∧
      ∀ f, U (opK k ε Y f) = opA k 1 (Real.log ε) (Real.log Y) (U f) := by
  obtain ⟨U, h1, h2⟩ := opK_unitary hk hε hY
  obtain ⟨V, h3, h4⟩ := opA_unitary k 1 (Real.log_lt_log hε hY)
  refine ⟨U.trans V.symm, fun f => ?_, fun f => ?_⟩
  · refine (isSubst_measA 1 (Real.log ε) (Real.log Y)).ae_iff.2 ?_
    have h5 := h3 (V.symm (U f))
    rw [V.apply_symm_apply] at h5
    filter_upwards [h1 f, h5] with t h6 h7
    have h8 : Real.exp (k * t / 2) = Real.exp (1 * t / 2) * Real.exp ((k - 1) * t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [LinearIsometryEquiv.trans_apply, id_eq]
    rw [h8, mul_assoc, ← h6, h7, ← mul_assoc, ← Real.exp_add,
      show 1 * t / 2 + -1 * t / 2 = 0 by ring, Real.exp_zero, one_mul]
  · apply V.injective
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, h2, h4]

/-- A complete list of eigenvalues and eigenfunctions of `T_K` exists. -/
theorem exists_eigenSeq_opK (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ ψ, EigenSeq (opK k ε Y) (sigma k 1 (Real.log ε) (Real.log Y)) ψ := by
  obtain ⟨U, -, hU⟩ := opK_unitary hk.le hε hY
  exact ⟨_, (eigenSeq_sigma hk (Real.log_lt_log hε hY) 1).transfer U hU⟩

/-- **The fidelity hierarchy for `T_K`** ("Shadow Tokens: proofs", Theorem 4.1), on
`L²([ε,Y], y^{k-2}dy)`: the eigenvalues are positive and simple, the eigenfunction of index `n` has
exactly `n` zeros on `[ε,Y]`, all in the open interval, and `F_0 > F_1 > ⋯` for every `λ > 0`. -/
theorem opK_hierarchy (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opK k ε Y) σ ψ) :
    σ = sigma k 1 (Real.log ε) (Real.log Y) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ n, HasNodes (efun (measK k ε Y) (kerK k) (σ n) (ψ n)) ε Y n) ∧
      ∀ lam, 0 < lam → StrictAnti fun n => fid (σ n) lam := by
  have hab := Real.log_lt_log hε hY
  have hS := isSubst_measK k hε hY
  have h2 : EigenSeq (Top k 1 (Real.log ε) (Real.log Y)) σ (hS.equiv ∘ ψ) := by
    refine he.transfer hS.equiv.symm fun u => ?_
    apply hS.equiv.injective
    rw [opK, hS.equiv_intOp (sqKer_measK hk.le hε hY) (sqKer_aKer k 1 _ _) (aKer_one_eq k)]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have h1 := gantmacher_krein (intervalMeasure_volume hab) (continuous_aKer k 1) (aKer_symm k 1)
    ((stp_aKer hk 1).mono (Set.subset_univ _)) h2
  refine ⟨sigma_unique hk hab h2, h1.1, he.pos, fun n => ?_, fun lam hl m n hmn => ?_⟩
  · refine (h1.2 n).of_subst (φ := Real.log) (χ := Real.exp)
      (r := fun y => Real.exp (-((k - 1) * Real.log y / 2)))
      (fun y hy => ⟨Real.log_le_log hε hy.1, Real.log_le_log (hε.trans_le hy.1) hy.2⟩)
      (fun x hx y _ hxy => Real.log_lt_log (hε.trans_le hx.1) hxy)
      (fun t ht => ⟨⟨(Real.log_lt_iff_lt_exp hε).1 ht.1, (Real.lt_log_iff_exp_lt
        (hε.trans hY)).1 ht.2⟩, Real.log_exp t⟩) (fun _ _ => Real.exp_pos _) fun y hy => ?_
    rw [comp_apply, hS.efun_equiv (aKer_one_eq k), Real.exp_log (hε.trans_le hy.1), ← mul_assoc,
      ← Real.exp_add]
    simp
  · exact fid_lt_fid hl (he.pos n).le (h1.1 hmn)

/-- `T_K` is compact, self-adjoint and positive definite on `L²([ε,Y], y^{k-2}dy)`. -/
theorem opK_compact (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    IsCompactOperator (opK k ε Y) ∧ (opK k ε Y).IsSymmetric ∧
      ∀ u, u ≠ 0 → 0 < ⟪opK k ε Y u, u⟫_ℝ := by
  refine ⟨intOp_isCompact (sqKer_measK hk.le hε hY),
    intOp_isSymmetric (sqKer_measK hk.le hε hY) (fun y y' => by rw [kerK, kerK, add_comm]),
    fun u hu => ?_⟩
  obtain ⟨U, -, hU⟩ := opK_unitary hk.le hε hY
  rw [← U.inner_map_map, hU]
  exact Top_inner_pos hk (Real.log_lt_log hε hY) 1 ((map_ne_zero_iff U U.injective).2 hu)

/-- **`T_K` is injective**: `0` is not an eigenvalue. This is the statement about `T_K` in the proof
of Proposition 7.1 of "Shadow Tokens: proofs". -/
theorem opK_injective (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) : Injective (opK k ε Y) := by
  obtain ⟨U, -, hU⟩ := opK_unitary hk.le hε hY
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 := hU f
  rw [hf, map_zero] at h1
  have h2 := Top_injective hk (Real.log_lt_log hε hY) h1.symm
  exact U.injective (by rw [h2, map_zero])

/-! ### The midpoint factorization -/

lemma bound_exp (α : ℝ) {a b t : ℝ} (ht : t ∈ Set.Ioc a b) :
    Real.exp (-α * t / 2) ≤ Real.exp (|α| * (|a| + |b|) / 2) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : |t| ≤ |a| + |b| := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have h2 : -α * t ≤ |α| * |t| := by
    rw [← abs_mul, ← abs_neg, ← neg_mul]; exact le_abs_self _
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg α)
  linarith

lemma memLp_mulExp (α a b : ℝ) (f : Lp ℝ 2 (lebI a b)) :
    MemLp (fun t => Real.exp (-α * t / 2) * f t) 2 (lebI a b) := by
  refine MemLp.of_le_mul (c := Real.exp (|α| * (|a| + |b|) / 2)) (Lp.memLp f)
    ((by fun_prop : Measurable fun t => Real.exp (-α * t / 2)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (bound_exp α ht) (norm_nonneg _)

/-- The operator `D_α` of multiplication by `e^{-αt/2}` on `L²([a,b], dt)`. -/
noncomputable def mulD (α a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulExp α a b f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with t ht
        simp only [Pi.add_apply, ht, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with t ht
        simp only [Pi.smul_apply, ht, smul_eq_mul, mul_left_comm] }
    (Real.exp (|α| * (|a| + |b|) / 2)) fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mulExp α a b f).coeFn_toLp, ae_restrict_mem measurableSet_Ioc]
        with t h1 ht
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h1, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (bound_exp α ht) (norm_nonneg _)

lemma mulD_ae (α a b : ℝ) (f : Lp ℝ 2 (lebI a b)) :
    mulD α a b f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t :=
  (memLp_mulExp α a b f).coeFn_toLp

/-- `D_{α+β} = D_α D_β`. -/
theorem mulD_add (α β a b : ℝ) : mulD (α + β) a b = mulD α a b ∘L mulD β a b := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mulD_ae (α + β) a b f, mulD_ae α a b (mulD β a b f), mulD_ae β a b f]
    with t h1 h2 h3
  rw [h1, ContinuousLinearMap.comp_apply, h2, h3, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **The factorization of the deformation**: `T_{α+β} = D_β T_α D_β` on `L²([a,b], dt)`. With
`α = 0` this is `T_β ≅ D_β T_PT D_β`. -/
theorem Top_factor (k α β a b : ℝ) :
    Top k (α + β) a b = mulD β a b ∘L Top k α a b ∘L mulD β a b := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [Top_ae (k := k) (α := α + β) f, mulD_ae β a b (Top k α a b (mulD β a b f)),
    Top_ae (k := k) (α := α) (mulD β a b f)] with t h1 h2 h3
  rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, h3,
    integral_congr_mul (mulD_ae β a b f), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [aKer]
  rw [show -(α + β) * t / 2 = -α * t / 2 + -β * t / 2 by ring,
    show -(α + β) * s / 2 = -α * s / 2 + -β * s / 2 by ring, Real.exp_add, Real.exp_add]
  ring

/-- **The midpoint factorization** ("The Measure Deformation Bridge", Proposition 4.4):
`T_α = D_{α/2} T_{α/2} D_{α/2} = D_{α/2} (D_{α/2} T_0 D_{α/2}) D_{α/2}`. -/
theorem Top_midpoint (k α a b : ℝ) :
    Top k α a b = mulD (α / 2) a b ∘L Top k (α / 2) a b ∘L mulD (α / 2) a b ∧
    Top k (α / 2) a b = mulD (α / 2) a b ∘L Top k 0 a b ∘L mulD (α / 2) a b := by
  constructor
  · conv_lhs => rw [← add_halves α]
    exact Top_factor k (α / 2) (α / 2) a b
  · conv_lhs => rw [← zero_add (α / 2)]
    exact Top_factor k 0 (α / 2) a b

/-! ### Parity about the midpoint -/

/-- **The eigenfunctions of `T_PT` are even or odd about the midpoint** of the interval, according
to the parity of `n`. This is used in the proof of "Shadow Tokens: proofs", Theorem 7.6(b). -/
theorem psiFun_reflect (hk : 0 < k) (hab : a < b) (n : ℕ) (t : ℝ) :
    psiFun k 0 a b n (a + b - t) = (-1) ^ n * psiFun k 0 a b n t := by
  have hμ := intervalMeasure_volume hab
  set f := psiFun k 0 a b n with hf
  have hfc : Continuous f := continuous_psiFun hab n
  have hσ := sigma_pos hk hab 0 n
  have hrefl : ∀ g : ℝ → ℝ, ∫ s, g (a + b - s) ∂(lebI a b) = ∫ s, g s ∂(lebI a b) := by
    intro g
    rw [integral_lebI hab.le, integral_lebI hab.le, intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  -- the reflected function satisfies the same equation
  have heq : ∀ t, ∫ s, aKer k 0 t s * f (a + b - s) ∂(lebI a b) =
      sigma k 0 a b n * f (a + b - t) := by
    intro t
    rw [← psiFun_eq hk hab n (a + b - t), ← hrefl]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [aKer_zero, ← hf]
    rw [show a + b - (a + b - s) = s by ring]
    congr 1
    rw [ptKer_eq_ptFun, ptKer_eq_ptFun, ← ptFun_neg]
    congr 1; ring
  have hgm := hμ.memLp (hfc.comp (by fun_prop : Continuous fun s : ℝ => a + b - s))
  have h1 : Top k 0 a b (hgm.toLp _) = sigma k 0 a b n • hgm.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [Top_ae (k := k) (α := 0) (hgm.toLp _), hgm.coeFn_toLp,
      Lp.coeFn_smul (sigma k 0 a b n) (hgm.toLp _)] with t h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2, integral_congr_mul hgm.coeFn_toLp]
    exact heq t
  obtain ⟨c, hc⟩ := eigenspace_line hk hab h1
  have h2 : ∀ t, f (a + b - t) = c * f t := by
    intro t
    have h3 := heq t
    have h4 : ∫ s, aKer k 0 t s * f (a + b - s) ∂(lebI a b) =
        c * ∫ s, aKer k 0 t s * f s ∂(lebI a b) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have h5 := hgm.coeFn_toLp
      rw [hc] at h5
      filter_upwards [h5, Lp.coeFn_smul c (psi k 0 a b n), psi_ae (α := 0) hk hab n]
        with s h6 h7 h8
      have h9 : f (a + b - s) = c * f s := by
        rw [h7, Pi.smul_apply, h8] at h6
        exact h6.symm
      rw [h9]; ring
    rw [h4, hf, psiFun_eq hk hab n t] at h3
    have h5 : sigma k 0 a b n * (f (a + b - t) - c * f t) = 0 := by rw [mul_sub]; linarith
    linarith [(mul_eq_zero.1 h5).resolve_left hσ.ne']
  -- the constant is `±1`, with the sign of `f(a) f(b)`
  obtain ⟨S, s', hS, hS1, hs', hS2⟩ := psiFun_hasNodes hk hab 0 n
  have ha := hS2 a ⟨le_rfl, hab.le⟩ fun h => lt_irrefl _ (hS1 a h).1.1
  have hb := hS2 b ⟨hab.le, le_rfl⟩ fun h => lt_irrefl _ (hS1 b h).1.2
  have hsa : sgn S a = 1 := by
    rw [sgn, filter_false_of_mem fun z hz => not_lt.2 (hS1 z hz).1.1.le]; simp
  have hsb : sgn S b = (-1) ^ n := by
    rw [sgn, filter_true_of_mem fun z hz => (hS1 z hz).1.2, hS]
  rw [hsa, mul_one, ← hf] at ha
  rw [hsb, ← hf] at hb
  have hba : f b = c * f a := by have := h2 a; rwa [add_sub_cancel_left] at this
  have hab' : f a = c * f b := by have := h2 b; rwa [add_sub_cancel_right] at this
  have hfa : f a ≠ 0 := fun h => by rw [h, mul_zero] at ha; exact lt_irrefl _ ha
  have hcc : c * c = 1 := by
    have h3 : (c * c - 1) * f a = 0 := by
      rw [hba] at hab'; linear_combination -hab'
    linarith [(mul_eq_zero.1 h3).resolve_right hfa]
  have hprod : 0 < (-1 : ℝ) ^ n * c := by
    have h3 := mul_pos ha hb
    have hss : s' * s' = 1 := by rcases hs' with rfl | rfl <;> norm_num
    have h4 : s' * f a * (s' * (-1) ^ n * f b) = (-1) ^ n * c * f a ^ 2 := by
      rw [hba]; linear_combination (f a ^ 2 * (-1) ^ n * c) * hss
    rw [h4] at h3
    exact pos_of_mul_pos_left h3 (sq_nonneg _)
  rw [h2 t]
  congr 1
  rcases mul_self_eq_one_iff.1 hcc with rfl | rfl <;>
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] at hprod ⊢ <;> norm_num at hprod

end EichlerKernel
