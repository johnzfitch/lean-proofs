/-
"Identity-Protected Recency Transport", Theorem 3.5 and Remark 3.2: the eigenbasis of the Robin
operator `H_β` on `L²(a, b; E)`, the functions `F(H_β)` and the shadow `Sh_r`.

`L²(a, b; E)` is the orthogonal sum of the spaces `φ_n ⊗ E`, where the `φ_n` are the normalized
modes. Their completeness is taken from the library `RecencyOperator`. `F(H)` multiplies the
component in `φ_n ⊗ E` by `F(λ_n)`. The file proves that this is the functional calculus of the
operator `H`: `F(H) u = F(λ) u` for every eigenvector, and no other bounded operator has this
property. The map `F ↦ F(H)` is a homomorphism of `*`-algebras, and for `F(x) = 1 / (x - z)` one
gets the resolvent.
-/
import RecencyTransport.Diagonal
import RecencyTransport.Robin

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate Filter Topology
open RecencyOperator (eig mode dmode freq nmode IsL2Basis lebI)
open scoped InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a b α β L : ℝ}

/-! ### The normalized modes on `(a, b)` -/

/-- The normalized mode `φ_n` on `(a, b)`. On `(0, L)` it is `C_n u_n`. -/
noncomputable def phi (β a b : ℝ) (n : ℕ) (t : ℝ) : ℝ := nmode β (b - a) n (t - a)

@[fun_prop] lemma continuous_phi (β a b : ℝ) (n : ℕ) : Continuous (phi β a b n) :=
  (RecencyOperator.continuous_nmode β (b - a) n).comp (continuous_id.sub continuous_const)

lemma measurePreserving_shift (a b : ℝ) :
    MeasurePreserving (fun t => t - a) (iv a b) (lebI (b - a)) := by
  have h := (measurePreserving_sub_right (volume : Measure ℝ) a).restrict_preimage
    (measurableSet_Ioc (a := 0) (b := b - a))
  rwa [preimage_sub_const_Ioc, zero_add, sub_add_cancel] at h

/-- The normalized modes are an orthonormal basis of the real space `L²(a, b)`. -/
lemma isL2Basis_phi (β : ℝ) (hab : a < b) : IsL2Basis (iv a b) (phi β a b) := by
  have h := RecencyOperator.isL2Basis_nmode β (sub_pos.2 hab)
  have hp := measurePreserving_shift a b
  have he : MeasurableEmbedding fun t : ℝ => t - a := (Homeomorph.subRight a).measurableEmbedding
  refine ⟨fun n => (h.memLp n).comp_measurePreserving hp, fun m n => ?_, fun f hf h0 => ?_⟩
  · rw [← h.ortho m n]
    exact hp.integral_comp he (fun t => nmode β (b - a) m t * nmode β (b - a) n t)
  · have hp' : MeasurePreserving (fun t => t + a) (lebI (b - a)) (iv a b) := by
      have h := (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage
        (measurableSet_Ioc (a := a) (b := b))
      rwa [preimage_add_const_Ioc, sub_self] at h
    have h1 := h.complete _ (hf.comp_measurePreserving hp') fun n => by
      rw [← h0 n, ← hp.integral_comp he]
      simp [phi]
    have h2 := hp.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2] with t ht
    simpa using ht

lemma memLp_phi_smul (β : ℝ) (n : ℕ) (x : E) :
    MemLp (fun t => (phi β a b n t : ℂ) • x) 2 (iv a b) :=
  MemLp.of_bound (C := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t => (phi β a b n t : ℂ) • x) (by fun_prop) |>.choose) (by fun_prop) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (f := fun t => (phi β a b n t : ℂ) • x) (by fun_prop)).choose_spec t (Ioc_subset_Icc_self ht)

lemma inner_phi_smul (hab : a < b) (β : ℝ) (m n : ℕ) (x y : E) :
    inner ℂ ((memLp_phi_smul (a := a) (b := b) β m x).toLp _)
      ((memLp_phi_smul (a := a) (b := b) β n y).toLp _) = if m = n then inner ℂ x y else 0 := by
  rw [inner_toLp]
  have h : ∀ t, inner ℂ ((phi β a b m t : ℂ) • x) ((phi β a b n t : ℂ) • y) =
      ((phi β a b m t * phi β a b n t : ℝ) : ℂ) * inner ℂ x y := fun t => by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
  simp only [h]
  rw [integral_mul_const, integral_complex_ofReal, (isL2Basis_phi β hab).ortho]
  split_ifs <;> simp

variable (E) in
/-- The embedding `x ↦ φ_n ⊗ x` of `E` into `L²(a, b; E)`. -/
noncomputable def modeL (β : ℝ) (hab : a < b) (n : ℕ) : E →ₗᵢ[ℂ] L2 a b E where
  toFun x := (memLp_phi_smul β n x).toLp _
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => smul_add _ _ _)
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => smul_comm _ _ _)
  norm_map' x := by
    have h := inner_phi_smul hab β n n x x
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖(memLp_phi_smul (a := a) (b := b) β n x).toLp _‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

lemma modeL_ae (β : ℝ) (hab : a < b) (n : ℕ) (x : E) :
    modeL E β hab n x =ᵐ[iv a b] fun t => (phi β a b n t : ℂ) • x :=
  (memLp_phi_smul β n x).coeFn_toLp

variable [FiniteDimensional ℂ E]

/-- The coefficient `c_n(g) = ∫ φ_n g dt`, a vector of `E`. -/
noncomputable def coeff (β a b : ℝ) (n : ℕ) (g : ℝ → E) : E :=
  ∫ t, (phi β a b n t : ℂ) • g t ∂iv a b

omit [FiniteDimensional ℂ E] in
lemma integrable_phi_smul (β : ℝ) (n : ℕ) {g : ℝ → E} (hg : MemLp g 2 (iv a b)) :
    Integrable (fun t => (phi β a b n t : ℂ) • g t) (iv a b) := by
  have h : MemLp (fun t => (phi β a b n t : ℂ)) 2 (iv a b) := by
    simpa using memLp_phi_smul (a := a) (b := b) β n (1 : ℂ)
  have := MemLp.smul (p := 2) (q := 2) (r := 1) h hg
  exact memLp_one_iff_integrable.1 this

/-- The adjoint of `x ↦ φ_n ⊗ x` is the coefficient `c_n`. -/
lemma co_modeL (hab : a < b) (β : ℝ) (n : ℕ) (g : L2 a b E) :
    co (modeL E β hab) n g = coeff β a b n g := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine ext_inner_left ℂ fun x => ?_
  rw [inner_co, coeff, ← integral_inner (integrable_phi_smul β n (Lp.memLp g)), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [modeL_ae β hab n x] with t ht
  rw [ht, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- `L²(a, b; E)` is the orthogonal sum of the spaces `φ_n ⊗ E`. -/
theorem isSum_modeL (β : ℝ) (hab : a < b) : IsSum (modeL E β hab) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine IsHilbertSum.mk (fun m n hmn x y => ?_) ?_
  · exact (inner_phi_smul hab β m n x y).trans (by simp [hmn])
  · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have h1 : ∀ n, coeff β a b n g = 0 := fun n => by
      rw [← co_modeL hab]
      refine ext_inner_left ℂ fun x => ?_
      rw [inner_co, inner_zero_right]
      exact (Submodule.mem_orthogonal _ _).1 hg _
        (Submodule.mem_iSup_of_mem n (LinearMap.mem_range_self _ x))
    have h2 : ∀ i, (fun t => coordL i ((g : ℝ → E) t)) =ᵐ[iv a b] 0 := fun i => by
      refine (isL2Basis_phi β hab).complete _ ((coordL i).comp_memLp' (Lp.memLp g)) fun n => ?_
      have h3 := (coordL i).integral_comp_comm (integrable_phi_smul β n (Lp.memLp g))
      rw [show ∫ t, (phi β a b n t : ℂ) • (g : ℝ → E) t ∂iv a b = 0 from h1 n, map_zero] at h3
      rw [← h3]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [Complex.coe_smul, map_smul, smul_eq_mul, mul_comm]
    refine Lp.ext ?_
    filter_upwards [ae_all_iff.2 h2, Lp.coeFn_zero E 2 (iv a b)] with t h3 h4
    rw [h4, Pi.zero_apply, ← sum_coordL ((g : ℝ → E) t)]
    simp only [Pi.zero_apply] at h3
    simp [h3]

/-- Every square-integrable function is the sum of its components `φ_n c_n(g)`. -/
theorem hasSum_modes (β : ℝ) (hab : a < b) (g : L2 a b E) :
    HasSum (fun n => modeL E β hab n (coeff β a b n g)) g := by
  simpa only [co_modeL] using (isSum_modeL β hab).hasSum_proj g

/-! ### The operator in terms of the modes -/

lemma phi_eq (β a b : ℝ) (n : ℕ) (t : ℝ) : phi β a b n t =
    (√(∫ s in 0..b - a, mode β (b - a) n s ^ 2))⁻¹ * mode β (b - a) n (t - a) :=
  RecencyOperator.nmode_eq β (b - a) n (t - a)

/-- `φ_n ⊗ x` lies in the domain of `H_β`, and `H_β (φ_n ⊗ x) = λ_n φ_n ⊗ x`. -/
lemma extOp_modeL (hab : a < b) (α β : ℝ) (n : ℕ) (x : E) :
    ∃ h : modeL E β hab n x ∈ (HB α (robinB E β) a b).domain,
      HB α (robinB E β) a b ⟨_, h⟩ = (eig α β (b - a) n : ℂ) • modeL E β hab n x := by
  have h0 := dom_mode hab β n (((√(∫ s in 0..b - a, mode β (b - a) n s ^ 2))⁻¹ : ℂ) • x)
  have h1 : modeL E β hab n x =ᵐ[iv a b] fun t => (mode β (b - a) n (t - a) : ℂ) •
      (((√(∫ s in 0..b - a, mode β (b - a) n s ^ 2))⁻¹ : ℂ) • x) := by
    filter_upwards [modeL_ae β hab n x] with t ht
    rw [ht, phi_eq]; push_cast; module
  refine ⟨⟨_, _, h0, h1⟩, Lp.ext ?_⟩
  filter_upwards [ext_apply (α := α) ⟨_, _, _, h0, h1⟩ h0.h2 h1, h1,
    Lp.coeFn_smul (eig α β (b - a) n : ℂ) (modeL E β hab n x)] with t h2 h3 h4
  rw [h2, sch_mode hab, h4, Pi.smul_apply, h3]

/-- The operator multiplies the coefficient of number `n` by `λ_n`: `c_n(H g) = λ_n c_n(g)`. -/
lemma co_extOp (hab : a < b) (α β : ℝ) (n : ℕ) (g : (HB α (robinB E β) a b).domain) :
    co (modeL E β hab) n (HB α (robinB E β) a b g) =
      (eig α β (b - a) n : ℂ) • co (modeL E β hab) n (g : L2 a b E) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine ext_inner_left ℂ fun x => ?_
  obtain ⟨h, h1⟩ := extOp_modeL hab α β n x
  have h2 := isSymm_ext hab.le α (isSelfAdjRel_graph (robinB_symm β)) ⟨_, h⟩ g
  rw [inner_co, ← h2, h1, inner_smul_left, inner_smul_right, inner_co, Complex.conj_ofReal]

lemma eig_sub_ne {z : ℂ} (hz : ∀ n, z ≠ eig α β (b - a) n) (n : ℕ) :
    (eig α β (b - a) n : ℂ) - z ≠ 0 := sub_ne_zero.2 (hz n).symm

/-- For a number `z` that is not one of the `λ_n`, the numbers `1 / (λ_n - z)` tend to zero. -/
lemma tendsto_resolvent (hab : a < b) (α β : ℝ) (z : ℂ) :
    Tendsto (fun n => ((eig α β (b - a) n : ℂ) - z)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp ?_
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-‖z‖)
    (RecencyOperator.tendsto_eig α β (sub_pos.2 hab)))
  have h := norm_sub_norm_le (eig α β (b - a) n : ℂ) z
  rw [Complex.norm_real] at h
  exact (add_le_add_left (le_abs_self _) _).trans h

lemma bounded_of_tendsto {m : ℕ → ℂ} {c : ℂ} (h : Tendsto m atTop (𝓝 c)) :
    ∃ C, ∀ n, ‖m n‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.norm.bddAbove_range
  exact ⟨C, fun n => hC ⟨n, rfl⟩⟩

/-- `F(H_β)`: the operator that multiplies the component in `φ_n ⊗ E` by `F(λ_n)`. It is defined for
functions `F` that are bounded on the spectrum, and it is `0` by convention for the others. -/
noncomputable def fc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α β : ℝ) (hab : a < b) (F : ℝ → ℂ) : L2 a b E →L[ℂ] L2 a b E :=
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  (isSum_modeL β hab).diag fun n => F (eig α β (b - a) n)

/-- `F` is bounded on the spectrum of `H_β`. -/
def BddSpec (α β a b : ℝ) (F : ℝ → ℂ) : Prop := ∃ C, ∀ n, ‖F (eig α β (b - a) n)‖ ≤ C

lemma BddSpec.of_bounded {F : ℝ → ℂ} {C : ℝ} (h : ∀ x, ‖F x‖ ≤ C) : BddSpec α β a b F :=
  ⟨C, fun _ => h _⟩

variable {F G : ℝ → ℂ}

/-- **Theorem 3.5**, the functional calculus: `F(H) g = ∑ F(λ_n) φ_n c_n(g)`, with convergence in
`L²`. -/
theorem hasSum_fc (hab : a < b) (hF : BddSpec α β a b F) (g : L2 a b E) :
    HasSum (fun n => F (eig α β (b - a) n) • modeL E β hab n (coeff β a b n g))
      (fc E α β hab F g) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have h := (isSum_modeL β hab).hasSum_diag hF g
  simp only [proj_apply, co_modeL] at h
  exact h

/-- `F(H) u = F(λ) u` for every eigenvector `u` of `H` with eigenvalue `λ`. -/
theorem fc_eigenvector (hab : a < b) (hF : BddSpec α β a b F) {l : ℝ}
    (u : (HB α (robinB E β) a b).domain)
    (hu : HB α (robinB E β) a b u = (l : ℂ) • (u : L2 a b E)) :
    fc E α β hab F u = F l • (u : L2 a b E) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine (isSum_modeL β hab).ext_co fun n => ?_
  rw [fc, (isSum_modeL β hab).co_diag hF, map_smul]
  have h1 := co_extOp hab α β n u
  rw [hu, map_smul] at h1
  rcases eq_or_ne (eig α β (b - a) n) l with h | h
  · rw [h]
  · have h2 : (l : ℂ) - eig α β (b - a) n ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast h.symm
    have h3 : ((l : ℂ) - eig α β (b - a) n) • co (modeL E β hab) n (u : L2 a b E) = 0 := by
      rw [sub_smul, h1, sub_self]
    rw [(smul_eq_zero_iff_right h2).1 h3, smul_zero, smul_zero]

/-- **Theorem 3.5.** A bounded operator `A` with `A u = F(λ) u` for every eigenvector `u` of `H`
with eigenvalue `λ` is `F(H)`. So `F(H)` does not depend on the choice of a basis of
eigenvectors. -/
theorem fc_unique (hab : a < b) (hF : BddSpec α β a b F) {A : L2 a b E →L[ℂ] L2 a b E}
    (hA : ∀ (l : ℝ) (u : (HB α (robinB E β) a b).domain),
      HB α (robinB E β) a b u = (l : ℂ) • (u : L2 a b E) → A u = F l • (u : L2 a b E)) :
    A = fc E α β hab F := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine (isSum_modeL β hab).diag_unique hF fun n x => ?_
  obtain ⟨h, h1⟩ := extOp_modeL hab α β n x
  exact hA _ ⟨_, h⟩ h1

/-- `F ↦ F(H)` is a homomorphism of `*`-algebras, on the functions that are bounded on the
spectrum, and it does not increase the norm. -/
theorem fc_hom (hab : a < b) (hF : BddSpec α β a b F) (hG : BddSpec α β a b G) (c : ℂ) :
    fc E α β hab (fun x => F x + c * G x) = fc E α β hab F + c • fc E α β hab G ∧
    fc E α β hab (fun x => F x * G x) = fc E α β hab F ∘L fc E α β hab G ∧
    fc E α β hab (fun x => conj (F x)) = (fc E α β hab F)† ∧
    fc E α β hab (fun _ => 1) = 1 ∧
    ∀ C, (∀ n, ‖F (eig α β (b - a) n)‖ ≤ C) → ‖fc E α β hab F‖ ≤ C := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV := isSum_modeL (E := E) β hab
  exact ⟨hV.diag_add_smul hF hG c, hV.diag_mul hF hG, (hV.adjoint_diag hF).symm, hV.diag_one,
    fun C hC => hV.norm_diag_le hC⟩

/-- For `F(x) = 1 / (x - z)` the operator `F(H)` is the resolvent `(H - z)⁻¹`. -/
theorem fc_resolvent (hab : a < b) {z : ℂ} {R : L2 a b E →L[ℂ] L2 a b E}
    (hR : IsResolvent (HB α (robinB E β) a b) z R) (hz : ∀ n, z ≠ eig α β (b - a) n) :
    R = fc E α β hab fun x => ((x : ℂ) - z)⁻¹ := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine (isSum_modeL β hab).diag_unique (bounded_of_tendsto (tendsto_resolvent hab α β z))
    fun n x => ?_
  obtain ⟨h, h1⟩ := extOp_modeL hab α β n x
  have h2 := hR.left ⟨_, h⟩
  rw [h1, ← sub_smul, map_smul] at h2
  exact (eq_inv_smul_iff₀ (eig_sub_ne hz n)).2 h2

/-- **Theorem 3.5**: the operator has compact resolvent. -/
theorem isCompact_resolvent (hab : a < b) {z : ℂ} {R : L2 a b E →L[ℂ] L2 a b E}
    (hR : IsResolvent (HB α (robinB E β) a b) z R) : IsCompactOperator R := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  rcases subsingleton_or_nontrivial E with h | h
  · have : R = 0 := by
      ext1 f
      refine Lp.ext (.of_forall fun t => Subsingleton.elim _ _)
    rw [this]; exact isCompactOperator_zero
  have hz : ∀ n, z ≠ eig α β (b - a) n := fun n hn => by
    have h1 := ((isEigenvalue_robin (E := E) (α := α) (β := β) hab).2 ⟨n, hn⟩).mem_spec
    exact h1 ⟨R, hR⟩
  rw [fc_resolvent hab hR hz]
  exact (isSum_modeL β hab).isCompactOperator_diag (tendsto_resolvent hab α β z)

/-- **Theorem 3.5**, `H = ∑ λ_n P_n`. The domain consists of the `g` for which `∑ ‖λ_n c_n(g)‖²` is
finite, and there `H g = ∑ λ_n φ_n c_n(g)`, with convergence in `L²`. -/
theorem spectral_robin (hab : a < b) (α β : ℝ) (g : L2 a b E) :
    (g ∈ (HB α (robinB E β) a b).domain ↔
      Summable fun n => ‖(eig α β (b - a) n : ℂ) • coeff β a b n g‖ ^ 2) ∧
    ∀ h : g ∈ (HB α (robinB E β) a b).domain,
      HasSum (fun n => (eig α β (b - a) n : ℂ) • modeL E β hab n (coeff β a b n g))
        (HB α (robinB E β) a b ⟨g, h⟩) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV := isSum_modeL (E := E) β hab
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have := (hV.hasSum_norm_sq (HB α (robinB E β) a b ⟨g, h⟩)).summable
    simp only [co_extOp] at this
    simpa only [co_modeL] using this
  · obtain ⟨f, hf⟩ := hV.exists_co h
    have hz : ∀ n, Complex.I ≠ eig α β (b - a) n := fun n hn => by
      have := congrArg Complex.im hn
      simp at this
    have hI : ¬ IsEigenvalue (HB α (robinB E β) a b) Complex.I := fun h1 => by
      have := (isSymm_ext hab.le α (isSelfAdjRel_graph (robinB_symm β))).eigenvalue_real h1
      rw [Complex.conj_I, neg_eq_self] at this
      exact Complex.I_ne_zero this
    obtain ⟨R, hR⟩ := exists_resolvent_ext hab (isSelfAdjRel_graph (robinB_symm β)) hI
    have h1 : g = R (f - Complex.I • g) := by
      refine hV.ext_co fun n => ?_
      have h2 := congrArg (co (modeL E β hab) n) (hR.right (f - Complex.I • g))
      rw [map_sub, co_extOp, map_smul, ← sub_smul] at h2
      have h3 := eig_sub_ne hz n
      have h4 := hf n
      rw [← co_modeL hab] at h4
      have h5 : co (modeL E β hab) n (f - Complex.I • g) =
          ((eig α β (b - a) n : ℂ) - Complex.I) • co (modeL E β hab) n g := by
        rw [map_sub, map_smul, h4, ← sub_smul]
      rw [h5] at h2
      exact (smul_right_injective E h3 h2).symm
    rw [h1]; exact hR.mem _
  · have := hV.hasSum_proj (HB α (robinB E β) a b ⟨g, h⟩)
    simp only [co_extOp, map_smul] at this
    simpa only [co_modeL] using this

/-! ### The shadow -/

/-- The operator `H^id = H_α ⊗ I_E` on `L²(0, L; E)`: the Robin extension with the parameter
`β = α`, so that the domain is `{u ∈ H² : u'(0) = α u(0), u'(L) = α u(L)}`. -/
noncomputable abbrev Hid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α L : ℝ) : L2 0 L E →ₗ.[ℂ] L2 0 L E := HB α (robinB E α) 0 L

/-- The spectral projection `P_n` of `H^id`, onto `φ_n ⊗ E`. -/
noncomputable def specProj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α : ℝ) (hL : 0 < L) (n : ℕ) : L2 0 L E →L[ℂ] L2 0 L E :=
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  proj (modeL E α hL) n

/-- The shadow of rank `r`, `Sh_r = ∑_{n < r} P_n`. -/
noncomputable def Sh (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α : ℝ) (hL : 0 < L) (r : ℕ) : L2 0 L E →L[ℂ] L2 0 L E :=
  ∑ n ∈ Finset.range r, specProj E α hL n

/-- The vector `sh_r^L(g) = ∑_{n < r} φ_n(L) c_n(g)` at the recent end `t = L`. -/
noncomputable def cusp (α L : ℝ) (r : ℕ) (g : ℝ → E) : E :=
  ∑ n ∈ Finset.range r, (phi α 0 L n L : ℂ) • coeff α 0 L n g

lemma specProj_ae (hL : 0 < L) (α : ℝ) (n : ℕ) (g : L2 0 L E) :
    specProj E α hL n g =ᵐ[iv 0 L] fun t => (phi α 0 L n t : ℂ) • coeff α 0 L n g := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  rw [specProj, proj_apply, co_modeL]
  exact modeL_ae α hL n _

/-- **Theorem 3.5**: `P_n` is the orthogonal projection onto the space `φ_n ⊗ E`, which is the
eigenspace of `H^id` for `λ_n`. -/
theorem specProj_spec (hL : 0 < L) (α : ℝ) (n : ℕ) :
    IsSelfAdjoint (specProj E α hL n) ∧ IsIdempotentElem (specProj E α hL n) ∧
    (∀ g, g ∈ LinearMap.range (specProj E α hL n).toLinearMap ↔
      ∃ x : E, g =ᵐ[iv 0 L] fun t => (phi α 0 L n t : ℂ) • x) ∧
    ∀ g, g ∈ LinearMap.range (specProj E α hL n).toLinearMap ↔
      ∃ h : g ∈ (Hid E α L).domain, Hid E α L ⟨g, h⟩ = (eig α α L n : ℂ) • g := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV := isSum_modeL (E := E) α hL
  refine ⟨IsSum.isSelfAdjoint_proj n, ?_, fun g => ?_, fun g => ?_⟩
  · have := hV.proj_mul_proj n n
    rwa [ite_eq_left rfl] at this
  · rw [specProj, hV.range_proj]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, modeL_ae α hL n x⟩
    · rintro ⟨x, hx⟩; exact ⟨x, Lp.ext ((modeL_ae α hL n x).trans hx.symm)⟩
  · rw [specProj, hV.range_proj]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨h, h1⟩ := extOp_modeL hL α α n x
      rw [sub_zero] at h1
      exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩
      refine ⟨co (modeL E α hL) n g, hV.ext_co fun k => ?_⟩
      have h2 := co_extOp hL α α k ⟨g, h⟩
      rw [h1, map_smul, sub_zero] at h2
      refine (hV.co_apply _ _ _).trans ?_
      split_ifs with hk
      · rw [hk]
      · have h3 : (eig α α L n : ℂ) - eig α α L k ≠ 0 := by
          rw [sub_ne_zero]
          exact_mod_cast fun h4 => hk ((RecencyOperator.eig_strictMono α α hL).injective h4).symm
        have h4 : ((eig α α L n : ℂ) - eig α α L k) • co (modeL E α hL) k g = 0 := by
          rw [sub_smul, h2, sub_self]
        exact ((smul_eq_zero_iff_right h3).1 h4).symm

lemma co_Sh (hL : 0 < L) (α : ℝ) (r n : ℕ) (g : L2 0 L E) :
    co (modeL E α hL) n (Sh E α hL r g) = if n < r then co (modeL E α hL) n g else 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV := isSum_modeL (E := E) α hL
  simp only [Sh, specProj, _root_.sum_apply, map_sum, proj_apply]
  rw [Finset.sum_congr rfl fun i _ => hV.co_apply n i _]
  split_ifs with h
  · rw [Finset.sum_eq_single n (fun i _ hi => by simp [Ne.symm hi])
      (fun hi => absurd (Finset.mem_range.2 h) hi), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun i hi => by
      have : n ≠ i := fun hin => h (hin ▸ Finset.mem_range.1 hi)
      simp [this]

/-- **Theorem 3.5**, the shadow: `Sh_r = 1_{[0, Λ)}(H^id)` for every `Λ` with `λ_{r-1} < Λ ≤ λ_r`,
`r ≥ 1`. -/
theorem shadow_eq (hL : 0 < L) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) {Λ : ℝ} (h1 : eig α α L (r - 1) < Λ)
    (h2 : Λ ≤ eig α α L r) : Sh E α hL r = fc E α α hL ((Ico 0 Λ).indicator fun _ => 1) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV := isSum_modeL (E := E) α hL
  have hm := RecencyOperator.eig_strictMono α α hL
  have hb : BddSpec α α 0 L ((Ico 0 Λ).indicator fun _ => (1 : ℂ)) :=
    .of_bounded (C := 1) fun x => by
      by_cases h : x ∈ Ico 0 Λ <;> simp [h]
  ext1 g
  refine hV.ext_co fun n => ?_
  rw [co_Sh, fc, hV.co_diag hb, sub_zero]
  have h0 : eig α α L 0 = 0 := by simp [eig]
  split_ifs with h
  · rw [indicator_of_mem, one_smul]
    exact ⟨h0 ▸ hm.monotone (Nat.zero_le n), (hm.monotone (by omega)).trans_lt h1⟩
  · rw [indicator_of_notMem, zero_smul]
    exact fun h3 => absurd (h3.2.trans_le h2) (not_lt.2 (hm.monotone (by omega)))

/-- **Theorem 3.5**, the vector at the recent end: `Sh_r g` has exactly one continuous
representative on `[0, L]`, namely `∑_{n < r} φ_n(t) c_n(g)`, and its value at `t = L` is
`sh_r^L(g)`. -/
theorem shadow_cusp (hL : 0 < L) (α : ℝ) (r : ℕ) (g : L2 0 L E) :
    Sh E α hL r g =ᵐ[iv 0 L]
      (fun t => ∑ n ∈ Finset.range r, (phi α 0 L n t : ℂ) • coeff α 0 L n g) ∧
    ∀ f : ℝ → E, ContinuousOn f (Icc 0 L) → Sh E α hL r g =ᵐ[iv 0 L] f → f L = cusp α L r g := by
  have h1 : Sh E α hL r g =ᵐ[iv 0 L]
      fun t => ∑ n ∈ Finset.range r, (phi α 0 L n t : ℂ) • coeff α 0 L n g := by
    rw [Sh, _root_.sum_apply]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.2 fun n => specProj_ae hL α n g] with t ht
    simp [ht]
  refine ⟨h1, fun f hf h2 => ?_⟩
  refine sub_eq_zero.1 (eqOn_zero_of_ae hL (hf.sub (g := fun t =>
    ∑ n ∈ Finset.range r, (phi α 0 L n t : ℂ) • coeff α 0 L n g) (by fun_prop)) ?_ L
      ⟨hL.le, le_rfl⟩)
  filter_upwards [h1, h2] with t h3 h4
  rw [Pi.sub_apply, ← h4, h3, sub_self]

/-- **Theorem 3.5**, first part. `H^id` is self-adjoint and has compact resolvent: its spectrum is
the set of the numbers `λ_n`, and for every other `z` the operator `(H^id - z)⁻¹` exists and is
compact. -/
theorem Hid_spec [Nontrivial E] (hL : 0 < L) (α : ℝ) :
    IsSelfAdjoint (Hid E α L) ∧ Spec (Hid E α L) = Set.range (fun n => (eig α α L n : ℂ)) ∧
    ∀ z, z ∉ Spec (Hid E α L) → ∃ R, IsResolvent (Hid E α L) z R ∧ IsCompactOperator R := by
  refine ⟨isSelfAdjoint_robin hL α α, ?_, fun z hz => ?_⟩
  · rw [spec_ext hL α (isSelfAdjRel_graph (robinB_symm α))]
    ext z
    rw [mem_ofPred_eq, isEigenvalue_robin hL, sub_zero, mem_range]
    exact exists_congr fun n => eq_comm
  · obtain ⟨R, hR⟩ := not_not.1 hz
    exact ⟨R, hR, isCompact_resolvent hL hR⟩

/-! ### The flow -/

/-- The flow `e^{-s H^id}`. -/
noncomputable def flow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α : ℝ) (hL : 0 < L) (s : ℝ) : L2 0 L E →L[ℂ] L2 0 L E :=
  fc E α α hL fun x => (Real.exp (-s * x) : ℂ)

lemma eig_nonneg (hL : 0 < L) (α : ℝ) (n : ℕ) : 0 ≤ eig α α L n := by
  have h0 : eig α α L 0 = 0 := by simp [eig]
  exact h0 ▸ (RecencyOperator.eig_strictMono α α hL).monotone (Nat.zero_le n)

/-- **Remark 3.2.** For `s ≥ 0` the flow `e^{-s H}` multiplies the component in `P_n` by
`e^{-s λ_n}`. The component `n = 0` is not changed. The others decay at least as fast as
`e^{-s (α² + π²/L²)}`. -/
theorem flow_spec (hL : 0 < L) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) (g : L2 0 L E) :
    (∀ n, specProj E α hL n (flow E α hL s g) =
      (Real.exp (-s * eig α α L n) : ℂ) • specProj E α hL n g) ∧
    specProj E α hL 0 (flow E α hL s g) = specProj E α hL 0 g ∧
    ∀ n, 1 ≤ n → ‖specProj E α hL n (flow E α hL s g)‖ ≤
      Real.exp (-s * (α ^ 2 + Real.pi ^ 2 / L ^ 2)) * ‖specProj E α hL n g‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV := isSum_modeL (E := E) α hL
  have hb : BddSpec α α 0 L fun x => (Real.exp (-s * x) : ℂ) := ⟨1, fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, sub_zero]
    nlinarith [eig_nonneg hL α n]⟩
  have h1 : ∀ n, specProj E α hL n (flow E α hL s g) =
      (Real.exp (-s * eig α α L n) : ℂ) • specProj E α hL n g := fun n => by
    rw [specProj, proj_apply, proj_apply, flow, fc, hV.co_diag hb, map_smul, sub_zero]
  refine ⟨h1, ?_, fun n hn => ?_⟩
  · rw [h1]; simp [eig]
  · rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h2 := (RecencyOperator.eig_strictMono α α hL).monotone hn
    have h3 : eig α α L 1 = α ^ 2 + Real.pi ^ 2 / L ^ 2 := by simp [eig, freq, div_pow]
    rw [h3] at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 hs]

/-- **Remark 3.2**, the range of `P_0`: it consists of the functions `e^{α t} x`, `x ∈ E`, and its
dimension is `dim E`. The shadow `Sh_r` leaves the components `n < r` unchanged and removes the
others. -/
theorem range_specProj_zero (hL : 0 < L) (α : ℝ) :
    (∀ g, g ∈ LinearMap.range (specProj E α hL 0).toLinearMap ↔
      ∃ x : E, g =ᵐ[iv 0 L] fun t => (Real.exp (α * t) : ℂ) • x) ∧
    Module.finrank ℂ (LinearMap.range (specProj E α hL 0).toLinearMap) = Module.finrank ℂ E ∧
    ∀ (r n : ℕ) (g : L2 0 L E),
      specProj E α hL n (Sh E α hL r g) = if n < r then specProj E α hL n g else 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV := isSum_modeL (E := E) α hL
  have hc : ((√(∫ s in 0..L, mode α L 0 s ^ 2))⁻¹ : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 (RecencyOperator.integral_mode_sq_pos α hL 0)
    exact inv_ne_zero (by exact_mod_cast this.ne')
  refine ⟨fun g => ?_, ?_, fun r n g => ?_⟩
  · rw [(specProj_spec hL α 0).2.2.1]
    have h : ∀ t (x : E), (phi α 0 L 0 t : ℂ) • x = (Real.exp (α * t) : ℂ) •
        ((√(∫ s in 0..L, mode α L 0 s ^ 2))⁻¹ : ℂ) • x := fun t x => by
      rw [phi_eq, sub_zero, sub_zero, show mode α L 0 t = Real.exp (α * t) from rfl]
      push_cast; module
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, hx.trans (.of_forall fun t => h t x)⟩
    · rintro ⟨x, hx⟩
      refine ⟨((√(∫ s in 0..L, mode α L 0 s ^ 2))⁻¹ : ℂ)⁻¹ • x, hx.trans (.of_forall fun t => ?_)⟩
      simp only [h, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rw [specProj, hV.range_proj]
    exact LinearMap.finrank_range_of_inj (modeL E α hL 0).injective
  · rw [specProj, proj_apply, co_Sh, proj_apply]
    split_ifs <;> simp

end RecencyTransport
