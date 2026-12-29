/-
"Identity-Protected Recency Transport", Section 3: the equation `-u'' + ρ² u = f` on `[a, b]` with
square-integrable `f`, by variation of constants, and the boundary value problems for it.

For a boundary condition with the right number of linear equations the problem `(H - z) u = f` has a
solution for every `f`, as soon as the homogeneous problem has only the zero solution
(`exists_solution`). The paper refers to the general theory of boundary triplets for this. Here it
is linear algebra in the finite-dimensional space of solutions of the homogeneous equation.
-/
import RecencyTransport.Sobolev
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace RecencyTransport

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The two solutions of `u'' = ρ² u` -/

/-- `cosh (ρ t)`. -/
noncomputable def ch (ρ : ℂ) (t : ℝ) : ℂ := Complex.cosh (ρ * t)

/-- `sinh (ρ t) / ρ`, and `t` for `ρ = 0`. -/
noncomputable def sh (ρ : ℂ) (t : ℝ) : ℂ := if ρ = 0 then (t : ℂ) else Complex.sinh (ρ * t) / ρ

@[simp] lemma ch_zero (ρ : ℂ) : ch ρ 0 = 1 := by simp [ch]
@[simp] lemma sh_zero (ρ : ℂ) : sh ρ 0 = 0 := by simp [sh]

lemma mul_sh (ρ : ℂ) (t : ℝ) : ρ * sh ρ t = Complex.sinh (ρ * t) := by
  by_cases h : ρ = 0
  · simp [h]
  · rw [sh, ite_eq_right h, mul_div_cancel₀ _ h]

lemma hasDerivAt_ch (ρ : ℂ) (t : ℝ) : HasDerivAt (ch ρ) (ρ ^ 2 * sh ρ t) t := by
  have h1 : HasDerivAt (fun w : ℂ => ρ * w) ρ t := by simpa using (hasDerivAt_id _).const_mul ρ
  refine ((Complex.hasDerivAt_cosh (ρ * t)).comp (t : ℂ) h1).comp_ofReal.congr_deriv ?_
  rw [sq, mul_assoc, mul_sh]; ring

lemma hasDerivAt_sh (ρ : ℂ) (t : ℝ) : HasDerivAt (sh ρ) (ch ρ t) t := by
  by_cases h : ρ = 0
  · have e : sh ρ = fun t : ℝ => (t : ℂ) := funext fun t => by simp [sh, h]
    rw [e]
    simpa [ch, h] using (hasDerivAt_id t).ofReal_comp
  · have e : sh ρ = fun t : ℝ => Complex.sinh (ρ * t) / ρ := funext fun t => by simp [sh, h]
    have h1 : HasDerivAt (fun w : ℂ => ρ * w) ρ t := by
      simpa using (hasDerivAt_id _).const_mul ρ
    rw [e]
    refine (((Complex.hasDerivAt_sinh (ρ * t)).comp (t : ℂ) h1).div_const
      ρ).comp_ofReal.congr_deriv ?_
    rw [ch]; field_simp

@[fun_prop] lemma continuous_ch (ρ : ℂ) : Continuous (ch ρ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_ch ρ t).continuousAt

@[fun_prop] lemma continuous_sh (ρ : ℂ) : Continuous (sh ρ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_sh ρ t).continuousAt

lemma ch_sq (ρ : ℂ) (t : ℝ) : ch ρ t ^ 2 - ρ ^ 2 * sh ρ t ^ 2 = 1 := by
  rw [← mul_pow, mul_sh, ch, Complex.cosh_sq_sub_sinh_sq]

/-- The solution of `u'' = ρ² u` with `u(a) = x` and `u'(a) = y`. -/
noncomputable def hom (ρ : ℂ) (a : ℝ) (x y : E) (t : ℝ) : E :=
  ch ρ (t - a) • x + sh ρ (t - a) • y

/-- Its derivative. -/
noncomputable def hom' (ρ : ℂ) (a : ℝ) (x y : E) (t : ℝ) : E :=
  (ρ ^ 2 * sh ρ (t - a)) • x + ch ρ (t - a) • y

lemma hasDerivAt_hom (ρ : ℂ) (a : ℝ) (x y : E) (t : ℝ) :
    HasDerivAt (hom ρ a x y) (hom' ρ a x y t) t :=
  (((hasDerivAt_ch ρ (t - a)).comp_sub_const t a).smul_const x).add
    (((hasDerivAt_sh ρ (t - a)).comp_sub_const t a).smul_const y)

lemma hasDerivAt_hom' (ρ : ℂ) (a : ℝ) (x y : E) (t : ℝ) :
    HasDerivAt (hom' ρ a x y) (ρ ^ 2 • hom ρ a x y t) t := by
  refine ((((hasDerivAt_sh ρ (t - a)).comp_sub_const t a).const_mul (ρ ^ 2)).smul_const x).add
    (((hasDerivAt_ch ρ (t - a)).comp_sub_const t a).smul_const y) |>.congr_deriv ?_
  rw [hom]; module

@[simp] lemma hom_left (ρ : ℂ) (a : ℝ) (x y : E) : hom ρ a x y a = x := by simp [hom]
@[simp] lemma hom'_left (ρ : ℂ) (a : ℝ) (x y : E) : hom' ρ a x y a = y := by simp [hom']

variable [FiniteDimensional ℂ E] {a b α : ℝ} {u u' f : ℝ → E} {ρ z : ℂ}

omit [FiniteDimensional ℂ E] in
lemma continuous_hom (ρ : ℂ) (a : ℝ) (x y : E) : Continuous (hom ρ a x y) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_hom ρ a x y t).continuousAt

lemma h2_hom (hab : a ≤ b) (ρ : ℂ) (x y : E) : H2 a b (hom ρ a x y) (hom' ρ a x y) where
  hasDeriv t _ := (hasDerivAt_hom ρ a x y t).hasDerivWithinAt
  ac := ac_of_hasDerivAt hab (hasDerivAt_hom' ρ a x y)
    ((continuous_hom ρ a x y).const_smul (ρ ^ 2))
  sq := by
    rw [show deriv (hom' ρ a x y) = _ from funext fun t => (hasDerivAt_hom' ρ a x y t).deriv]
    exact memLp_of_continuousOn ((continuous_hom ρ a x y).const_smul (ρ ^ 2)).continuousOn

omit [FiniteDimensional ℂ E] in
lemma sch_hom (hρ : ρ ^ 2 = (α : ℂ) ^ 2 - z) (x y : E) (t : ℝ) :
    sch α (hom ρ a x y) (hom' ρ a x y) t = z • hom ρ a x y t := by
  rw [sch, (hasDerivAt_hom' ρ a x y t).deriv, hρ]; module

/-- A solution of the homogeneous equation is determined by its values at the left end. -/
theorem eq_hom (hab : a ≤ b) (hρ : ρ ^ 2 = (α : ℂ) ^ 2 - z) (h : H2 a b u u')
    (he : ∀ᵐ t ∂iv a b, sch α u u' t = z • u t) :
    ∀ t ∈ Icc a b, u t = hom ρ a (u a) (u' a) t ∧ u' t = hom' ρ a (u a) (u' a) t := by
  have dc : ∀ t, HasDerivAt (fun t => ch ρ (t - a)) (ρ ^ 2 * sh ρ (t - a)) t :=
    fun t => (hasDerivAt_ch ρ (t - a)).comp_sub_const t a
  have ds : ∀ t, HasDerivAt (fun t => sh ρ (t - a)) (ch ρ (t - a)) t :=
    fun t => (hasDerivAt_sh ρ (t - a)).comp_sub_const t a
  have ac : AbsolutelyContinuousOnInterval (fun t => ch ρ (t - a)) a b :=
    ac_of_hasDerivAt hab dc (by fun_prop)
  have as : AbsolutelyContinuousOnInterval (fun t => sh ρ (t - a)) a b :=
    ac_of_hasDerivAt hab ds (by fun_prop)
  have hd : ∀ᵐ t ∂iv a b, HasDerivAt u' (ρ ^ 2 • u t) t := by
    filter_upwards [h.ae_hasDerivAt' hab, he] with t h1 h2
    refine h1.congr_deriv ?_
    rw [sch] at h2
    rw [hρ, sub_smul, ← h2]; abel
  have h1 := ac_const_of_deriv hab ((ac.fun_smul (h.ac_fun hab)).sub (as.fun_smul h.ac)) <| by
    filter_upwards [h.ae_hasDerivAt, hd] with t h3 h4
    refine (((dc t).smul h3).sub ((ds t).smul h4)).congr_deriv ?_
    module
  have h2 := ac_const_of_deriv hab ((ac.fun_smul h.ac).sub
    ((as.fun_smul (h.ac_fun hab)).const_smul (ρ ^ 2))) <| by
    filter_upwards [h.ae_hasDerivAt, hd] with t h3 h4
    refine (((dc t).smul h4).sub (((ds t).smul h3).const_smul (ρ ^ 2))).congr_deriv ?_
    module
  intro t ht
  have h3 := h1 t ht
  have h4 := h2 t ht
  simp only [Pi.sub_apply, sub_self, ch_zero, sh_zero, one_smul, zero_smul, sub_zero,
    smul_zero] at h3 h4
  have h5 := ch_sq ρ (t - a)
  constructor
  · rw [hom, ← h3, ← h4]
    match_scalars <;> first | ring1 | linear_combination (-1 : ℂ) * h5
  · rw [hom', ← h3, ← h4]
    match_scalars <;> first | ring1 | linear_combination (-1 : ℂ) * h5

/-- The inhomogeneous equation `-u'' + ρ² u = f` has a solution with `u(a) = u'(a) = 0`. -/
theorem exists_particular (hab : a ≤ b) (α : ℝ) (z : ℂ) (hf : MemLp f 2 (iv a b)) :
    ∃ u u', H2 a b u u' ∧ u a = 0 ∧ u' a = 0 ∧ ∀ᵐ t ∂iv a b, sch α u u' t - z • u t = f t := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = (α : ℂ) ^ 2 - z := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have dc : ∀ t, HasDerivAt (fun t => ch ρ (t - a)) (ρ ^ 2 * sh ρ (t - a)) t :=
    fun t => (hasDerivAt_ch ρ (t - a)).comp_sub_const t a
  have ds : ∀ t, HasDerivAt (fun t => sh ρ (t - a)) (ch ρ (t - a)) t :=
    fun t => (hasDerivAt_sh ρ (t - a)).comp_sub_const t a
  have ac : AbsolutelyContinuousOnInterval (fun t => ch ρ (t - a)) a b :=
    ac_of_hasDerivAt hab dc (by fun_prop)
  have as : AbsolutelyContinuousOnInterval (fun t => sh ρ (t - a)) a b :=
    ac_of_hasDerivAt hab ds (by fun_prop)
  have hf1 : Integrable f (iv a b) := hf.integrable one_le_two
  have hbd : ∀ g : ℝ → ℂ, Continuous g → Integrable (fun t => g t • f t) (iv a b) := by
    intro g hg
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hg.continuousOn
    refine hf1.bdd_smul C hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  have ip := hbd (fun t => ch ρ (t - a)) (by fun_prop)
  have iq := hbd (fun t => sh ρ (t - a)) (by fun_prop)
  set p : ℝ → E := fun t => ∫ s in a..t, ch ρ (s - a) • f s with hp
  set q : ℝ → E := fun t => ∫ s in a..t, sh ρ (s - a) • f s with hq
  have ap : AbsolutelyContinuousOnInterval p a b := ac_primitive hab ip
  have aq : AbsolutelyContinuousOnInterval q a b := ac_primitive hab iq
  have dp : ∀ᵐ t ∂iv a b, HasDerivAt p (ch ρ (t - a) • f t) t := ae_hasDerivAt_primitive hab ip
  have dq : ∀ᵐ t ∂iv a b, HasDerivAt q (sh ρ (t - a) • f t) t := ae_hasDerivAt_primitive hab iq
  set u : ℝ → E := fun t => ch ρ (t - a) • q t - sh ρ (t - a) • p t with hu
  set u' : ℝ → E := fun t => ρ ^ 2 • sh ρ (t - a) • q t - ch ρ (t - a) • p t with hu'
  have au : AbsolutelyContinuousOnInterval u a b := (ac.fun_smul aq).sub (as.fun_smul ap)
  have au' : AbsolutelyContinuousOnInterval u' a b :=
    ((as.fun_smul aq).const_smul (ρ ^ 2)).sub (ac.fun_smul ap)
  have d1 : ∀ᵐ t ∂iv a b, HasDerivAt u (u' t) t := by
    filter_upwards [dp, dq] with t h1 h2
    refine (((dc t).smul h2).sub ((ds t).smul h1)).congr_deriv ?_
    simp only [hu']; module
  have d2 : ∀ᵐ t ∂iv a b, HasDerivAt u' (ρ ^ 2 • u t - f t) t := by
    filter_upwards [dp, dq] with t h1 h2
    refine ((((ds t).smul h2).const_smul (ρ ^ 2)).sub ((dc t).smul h1)).congr_deriv ?_
    have h5 := ch_sq ρ (t - a)
    simp only [hu]
    match_scalars <;> first | ring1 | linear_combination (-1 : ℂ) * h5
  have cu : ContinuousOn u (Icc a b) := by simpa [uIcc_of_le hab] using au.continuousOn
  have cu' : ContinuousOn u' (Icc a b) := by simpa [uIcc_of_le hab] using au'.continuousOn
  refine ⟨u, u', ⟨hasDerivWithinAt_of_ae hab au cu' d1, au', ?_⟩, by simp [hu, hp, hq],
    by simp [hu', hp, hq], ?_⟩
  · refine MemLp.ae_eq (d2.mono fun t ht => ht.deriv.symm) ?_
    exact ((memLp_of_continuousOn cu).const_smul (ρ ^ 2)).sub hf
  · filter_upwards [d2] with t ht
    rw [sch, ht.deriv, hρ]; module

/-! ### Boundary value problems -/

/-- The domain of an extension, for a boundary condition `(Γ₀ u, Γ₁ u) ∈ Θ`. Here `Θ` is a linear
relation in `ℂ² ⊗ E`. The condition `Γ₁ u = B Γ₀ u` is the case where `Θ` is the graph of `B`, and
the Dirichlet condition `Γ₀ u = 0` is `Θ = 0 × (ℂ² ⊗ E)`. -/
structure Dom (Θ : Submodule ℂ (Bd E × Bd E)) (a b : ℝ) (u u' : ℝ → E) : Prop where
  h2 : H2 a b u u'
  bc : (bv0 a b u, bv1 a b u') ∈ Θ

variable {Θ : Submodule ℂ (Bd E × Bd E)}

omit [FiniteDimensional ℂ E] in
lemma bv0_add_smul (a b : ℝ) (u v : ℝ → E) (c : ℂ) :
    bv0 a b (fun t => u t + c • v t) = bv0 a b u + c • bv0 a b v :=
  pair_ext (by simp [bv0]) (by simp [bv0])

omit [FiniteDimensional ℂ E] in
lemma bv1_add_smul (a b : ℝ) (u v : ℝ → E) (c : ℂ) :
    bv1 a b (fun t => u t + c • v t) = bv1 a b u + c • bv1 a b v :=
  pair_ext (by simp [bv1]) (by simp [bv1, add_comm])

lemma Dom.add_smul {v v' : ℝ → E} (h : Dom Θ a b u u') (h2 : Dom Θ a b v v') (c : ℂ) :
    Dom Θ a b (fun t => u t + c • v t) (fun t => u' t + c • v' t) where
  h2 := h.h2.add_smul h2.h2 c
  bc := by
    rw [bv0_add_smul, bv1_add_smul]
    exact Θ.add_mem h.bc (Θ.smul_mem c h2.bc)

/-- The boundary values `(Γ₀ u, Γ₁ u)` of the solution of the homogeneous equation with
`u(a) = x` and `u'(a) = y`, as a linear map. -/
noncomputable def bvHom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ρ : ℂ)
    (a b : ℝ) : E × E →ₗ[ℂ] Bd E × Bd E where
  toFun p := (bv0 a b (hom ρ a p.1 p.2), bv1 a b (hom' ρ a p.1 p.2))
  map_add' p q := by
    refine Prod.ext (pair_ext ?_ ?_) (pair_ext ?_ ?_) <;>
      simp only [bv0, bv1, hom, hom', pair_zero, pair_one, PiLp.add_apply, Prod.fst_add,
        Prod.snd_add] <;> module
  map_smul' c p := by
    refine Prod.ext (pair_ext ?_ ?_) (pair_ext ?_ ?_) <;>
      simp only [bv0, bv1, hom, hom', pair_zero, pair_one, PiLp.smul_apply, Prod.smul_fst,
        Prod.smul_snd, RingHom.id_apply] <;> module

lemma finrank_bd : Module.finrank ℂ (Bd E) = Module.finrank ℂ (E × E) := by
  rw [Module.finrank_prod, (WithLp.linearEquiv 2 ℂ (Fin 2 → E)).finrank_eq,
    Module.finrank_pi_fintype, Fin.sum_univ_two]

/-- Let `Θ` have the dimension of `ℂ² ⊗ E`. If the homogeneous problem has only the zero solution,
then `-u'' + α² u - z u = f` has a solution in the domain for every square-integrable `f`. -/
theorem exists_solution (hab : a < b) (α : ℝ) (z : ℂ)
    (hΘ : Module.finrank ℂ Θ = Module.finrank ℂ (Bd E))
    (hz : ∀ u u', Dom Θ a b u u' → (∀ᵐ t ∂iv a b, sch α u u' t = z • u t) → ∀ t ∈ Icc a b, u t = 0)
    (hf : MemLp f 2 (iv a b)) :
    ∃ u u', Dom Θ a b u u' ∧ ∀ᵐ t ∂iv a b, sch α u u' t - z • u t = f t := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = (α : ℂ) ^ 2 - z := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hinj : Function.Injective (Θ.mkQ ∘ₗ bvHom E ρ a b) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h1 : Dom Θ a b (hom ρ a p.1 p.2) (hom' ρ a p.1 p.2) :=
      ⟨h2_hom hab.le ρ p.1 p.2, (Submodule.Quotient.mk_eq_zero Θ).1 hp⟩
    have h2 := hz _ _ h1 (.of_forall fun t => sch_hom hρ p.1 p.2 t)
    have h3 : hom' ρ a p.1 p.2 a = 0 := by
      have h4 := h1.h2.hasDeriv a ⟨le_rfl, hab.le⟩
      exact (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩).eq_deriv _ h4
        ((hasDerivWithinAt_const a _ (0 : E)).congr h2 (h2 a ⟨le_rfl, hab.le⟩))
    have h4 := h2 a ⟨le_rfl, hab.le⟩
    rw [hom_left] at h4; rw [hom'_left] at h3
    exact Prod.ext h4 h3
  have hdim : Module.finrank ℂ (E × E) = Module.finrank ℂ ((Bd E × Bd E) ⧸ Θ) := by
    have h1 := Submodule.finrank_quotient_add_finrank Θ
    rw [Module.finrank_prod (M := Bd E) (M' := Bd E), hΘ] at h1
    rw [← finrank_bd]; omega
  obtain ⟨v, v', hv, hva, hva', hve⟩ := exists_particular hab.le α z hf
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
    (Θ.mkQ (-(bv0 a b v, bv1 a b v')))
  have h0 := h2_hom hab.le ρ p.1 p.2
  refine ⟨_, _, ⟨hv.add_smul h0 1, ?_⟩, ?_⟩
  · rw [bv0_add_smul, bv1_add_smul]
    have h1 := (Submodule.Quotient.eq Θ).1 hp
    rw [sub_neg_eq_add, add_comm] at h1
    simpa [bvHom] using h1
  · filter_upwards [hv.sch_add_smul h0 α 1, hve] with t h1 h2
    rw [h1, sch_hom hρ, ← h2]; module

end RecencyTransport
