/-
The balanced kernel `(yy')^{1/2} (y+y')^{-k}` on `L²([ε,Y], y^{k-2} dy)`.

"Every Context", Theorem 5.9 and Proposition 5.13, and "Shadow Tokens: proofs", Section 7.2,
introduce `T_PT` as the operator with this kernel in the variable `t = log y`. The unitary map
`(U f)(t) = e^{(k-1)t/2} f(e^t)` that carries `T_K` to `D T_PT D` carries the balanced operator to
`T_PT` itself, so the fidelity hierarchy holds for it as well.
-/
import EichlerKernel.Spaces

namespace EichlerKernel

open MeasureTheory Filter Topology Function
open scoped InnerProductSpace

variable {k ε Y a b : ℝ}

/-- The balanced kernel `(yy')^{1/2} (y+y')^{-k}`. -/
noncomputable def kerB (k y y' : ℝ) : ℝ := (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k)

/-- The operator with the balanced kernel on `L²([ε,Y], y^{k-2} dy)`. -/
noncomputable def opB (k ε Y : ℝ) : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y) :=
  intOp (measK k ε Y) (kerB k)

/-- In the variable `t = log y` the balanced kernel is `(2cosh((t-s)/2))^{-k}`. -/
lemma aKer_zero_eq_kerB (k t s : ℝ) : aKer k 0 t s = Real.exp ((k - 1) * t / 2) *
    kerB k (Real.exp t) (Real.exp s) * Real.exp ((k - 1) * s / 2) := by
  rw [aKer_eq, kerB, ← Real.exp_add t s, ← Real.exp_mul,
    show (k - 0) * t / 2 = (k - 1) * t / 2 + t / 2 by ring,
    show (k - 0) * s / 2 = (k - 1) * s / 2 + s / 2 by ring,
    show (t + s) * (1 / 2) = t / 2 + s / 2 by ring, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

lemma sqKer_kerB (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) : SqKer (measK k ε Y) (kerB k) := by
  have := (intervalMeasure_measK k hε hY).finite
  have hm : Measurable (uncurry (kerB k)) := by
    unfold kerB; fun_prop
  refine MemLp.of_bound hm.aestronglyMeasurable ((Y * Y) ^ (1 / 2 : ℝ) * (2 * ε) ^ (-k)) ?_
  have h1 := ae_measK k hY
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h1] with p hp hq
  have h2 : 0 < p.1 := hε.trans_le hp.1
  have h3 : 0 < p.2 := hε.trans_le hq.1
  have h4 : 0 < Y := hε.trans hY
  rw [uncurry, kerB, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos h2 h3).le _)
    (Real.rpow_nonneg (add_pos h2 h3).le _))]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow (by positivity) (mul_le_mul hp.2 hq.2 h3.le (h2.le.trans hp.2))
      (by norm_num)
  · exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hp.1, hq.1]) (by linarith)

theorem opB_ae (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) (f : Lp ℝ 2 (measK k ε Y)) :
    opB k ε Y f =ᵐ[measK k ε Y]
      fun y => ∫ y', (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * f y' ∂(measK k ε Y) :=
  intOp_ae (sqKer_kerB hk hε hY) f

/-- **`T_PT` is the balanced operator in the variable `t = log y`** ("Every Context",
Proposition 5.13). One unitary map `U` carries the balanced operator to `T_PT` and `T_K` to the
operator with kernel `e^{-(t+s)/2} (2cosh((t-s)/2))^{-k}`. -/
theorem opB_unitary (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      (∀ f, U (opB k ε Y f) = Top k 0 (Real.log ε) (Real.log Y) (U f)) ∧
      ∀ f, U (opK k ε Y f) = Top k 1 (Real.log ε) (Real.log Y) (U f) :=
  ⟨(isSubst_measK k hε hY).equiv, (isSubst_measK k hε hY).equiv_ae,
    (isSubst_measK k hε hY).equiv_intOp (sqKer_kerB hk hε hY) (sqKer_aKer k 0 _ _)
      (aKer_zero_eq_kerB k),
    (isSubst_measK k hε hY).equiv_intOp (sqKer_measK hk hε hY) (sqKer_aKer k 1 _ _)
      (aKer_one_eq k)⟩

/-- A complete list of eigenvalues and eigenfunctions of the balanced operator exists. -/
theorem exists_eigenSeq_opB (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ ψ, EigenSeq (opB k ε Y) (sigma k 0 (Real.log ε) (Real.log Y)) ψ := by
  obtain ⟨U, -, hU, -⟩ := opB_unitary hk.le hε hY
  exact ⟨_, (eigenSeq_sigma hk (Real.log_lt_log hε hY) 0).transfer U hU⟩

/-- The balanced operator is compact, self-adjoint and positive definite. -/
theorem opB_compact (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    IsCompactOperator (opB k ε Y) ∧ (opB k ε Y).IsSymmetric ∧
      ∀ u, u ≠ 0 → 0 < ⟪opB k ε Y u, u⟫_ℝ := by
  refine ⟨intOp_isCompact (sqKer_kerB hk.le hε hY),
    intOp_isSymmetric (sqKer_kerB hk.le hε hY)
      (fun y y' => by rw [kerB, kerB, mul_comm y, add_comm y]), fun u hu => ?_⟩
  obtain ⟨U, -, hU, -⟩ := opB_unitary hk.le hε hY
  rw [← U.inner_map_map, hU]
  exact Top_inner_pos hk (Real.log_lt_log hε hY) 0 ((map_ne_zero_iff U U.injective).2 hu)

/-- **The fidelity hierarchy for the balanced operator**: its eigenvalues are those of `T_PT`, the
eigenfunction of index `n` has exactly `n` zeros on `[ε,Y]`, all in the open interval, and
`F_0 > F_1 > ⋯` for every `λ > 0`. -/
theorem opB_hierarchy (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opB k ε Y) σ ψ) :
    σ = sigma k 0 (Real.log ε) (Real.log Y) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ n, HasNodes (efun (measK k ε Y) (kerB k) (σ n) (ψ n)) ε Y n) ∧
      ∀ lam, 0 < lam → StrictAnti fun n => fid (σ n) lam := by
  have hab := Real.log_lt_log hε hY
  have hS := isSubst_measK k hε hY
  have h2 : EigenSeq (Top k 0 (Real.log ε) (Real.log Y)) σ (hS.equiv ∘ ψ) := by
    refine he.transfer hS.equiv.symm fun u => ?_
    apply hS.equiv.injective
    rw [opB, hS.equiv_intOp (sqKer_kerB hk.le hε hY) (sqKer_aKer k 0 _ _) (aKer_zero_eq_kerB k)]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have h1 := gantmacher_krein (intervalMeasure_volume hab) (continuous_aKer k 0) (aKer_symm k 0)
    ((stp_aKer hk 0).mono (Set.subset_univ _)) h2
  refine ⟨sigma_unique hk hab h2, h1.1, he.pos, fun n => ?_, fun lam hl m n hmn => ?_⟩
  · refine (h1.2 n).of_subst (φ := Real.log) (χ := Real.exp)
      (r := fun y => Real.exp (-((k - 1) * Real.log y / 2)))
      (fun y hy => ⟨Real.log_le_log hε hy.1, Real.log_le_log (hε.trans_le hy.1) hy.2⟩)
      (fun x hx y _ hxy => Real.log_lt_log (hε.trans_le hx.1) hxy)
      (fun t ht => ⟨⟨(Real.log_lt_iff_lt_exp hε).1 ht.1, (Real.lt_log_iff_exp_lt
        (hε.trans hY)).1 ht.2⟩, Real.log_exp t⟩) (fun _ _ => Real.exp_pos _) fun y hy => ?_
    rw [comp_apply, hS.efun_equiv (aKer_zero_eq_kerB k), Real.exp_log (hε.trans_le hy.1),
      ← mul_assoc, ← Real.exp_add]
    simp
  · exact fid_lt_fid hl (he.pos n).le (h1.1 hmn)

/-! ### The comparison of `T_PT` and `T_K` depends on the position of the interval -/

/-- For an interval to the right of `0` the eigenvalues of `T_α` decrease in `α`. -/
theorem sigma_lt_sigma_of_alpha' (hk : 0 < k) (hab : a < b) (ha : 0 ≤ a) {α β : ℝ} (h : α < β)
    (n : ℕ) : sigma k β a b n < sigma k α a b n := by
  have key : ∀ γ, sigma k γ a b n = sigma k (-γ) (-b) (-a) n := by
    intro γ
    have h1 := sigma_reflect hk hab γ n
    have h2 := sigma_translate hk hab (-γ) (-(a + b)) n
    rw [show a + -(a + b) = -b by ring, show b + -(a + b) = -a by ring] at h2
    rw [h2, h1, ← mul_assoc, ← Real.exp_add, show - -γ * -(a + b) + γ * (a + b) = 0 by ring,
      Real.exp_zero, one_mul]
  rw [key α, key β]
  exact sigma_lt_sigma_of_alpha hk (neg_lt_neg hab) (by linarith) (neg_lt_neg h) n

end EichlerKernel
