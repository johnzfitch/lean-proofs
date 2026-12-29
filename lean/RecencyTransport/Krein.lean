/-
"Identity-Protected Recency Transport", Lemma 3.4: the `γ`-field, the Weyl function and Krein's
resolvent formula, for the fibre `E`.

With `ρ² = α² - z`, `γ(z) h` is the solution of `-u'' + α² u = z u` with the boundary values `h`,
and `M(z) h` are its boundary values under `Γ₁`. The paper refers to the literature for Krein's
formula. Here it is checked: `γ(z̄)* f = Γ₁ (H_D - z)⁻¹ f` by Green's identity, and then the right
side of the formula satisfies the boundary condition of `H_B`.

The formulas of the paper have the quotients `sinh(ρ t) / sinh(ρ L)` and `ρ / sinh(ρ L)`. They are
`0 / 0` for `z = α²`, which is not in the Dirichlet spectrum. The function `sh ρ t`, which is
`sinh(ρ t) / ρ` and `t` for `ρ = 0`, gives the right values there too. A change of the sign of `ρ`
changes nothing, so the branch of the square root does not matter.
-/
import RecencyTransport.Robin
import Mathlib.Analysis.Normed.Lp.Matrix

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate Filter Topology
open RecencyOperator (eig freq)
open scoped InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a b α β L : ℝ} {z ρ : ℂ}

/-! ### The `γ`-field and the Weyl function -/

/-- `ρ(z) = √(α² - z)`, the principal branch. -/
noncomputable def rho (α : ℝ) (z : ℂ) : ℂ := ((α : ℂ) ^ 2 - z) ^ (2⁻¹ : ℂ)

lemma rho_sq (α : ℝ) (z : ℂ) : rho α z ^ 2 = (α : ℂ) ^ 2 - z := Complex.cpow_ofNat_inv_pow _ 2

lemma rho_ne_zero {α : ℝ} {z : ℂ} (h : z ≠ (α : ℂ) ^ 2) : rho α z ≠ 0 := fun h0 => by
  have := rho_sq α z
  rw [h0, zero_pow two_ne_zero, eq_comm, sub_eq_zero] at this
  exact h this.symm

lemma sh_sub (ρ : ℂ) (x y : ℝ) : sh ρ (x - y) = sh ρ x * ch ρ y - ch ρ x * sh ρ y := by
  by_cases h : ρ = 0
  · simp [sh, ch, h]
  · simp only [sh, ch, ite_eq_right h]
    rw [Complex.ofReal_sub, mul_sub, Complex.sinh_sub]; ring

lemma sh_neg (ρ : ℂ) (t : ℝ) : sh (-ρ) t = sh ρ t := by
  by_cases h : ρ = 0
  · simp [h]
  · simp only [sh, ite_eq_right h, neg_eq_zero, neg_mul, Complex.sinh_neg, neg_div_neg_eq]

/-- `γ(z) h`, the function
`h₀ sinh ρ(b - t) / sinh ρ(b - a) + h₁ sinh ρ(t - a) / sinh ρ(b - a)`. -/
noncomputable def gammaFun (ρ : ℂ) (a b : ℝ) (h : Bd E) (t : ℝ) : E :=
  (sh ρ (b - t) / sh ρ (b - a)) • h 0 + (sh ρ (t - a) / sh ρ (b - a)) • h 1

/-- The formula of the paper for `γ(z) h`, on `(0, L)` and for `z ≠ α²`. -/
lemma gammaFun_eq (hρ : ρ ≠ 0) (L : ℝ) (h : Bd E) (t : ℝ) : gammaFun ρ 0 L h t =
    (Complex.sinh (ρ * (L - t)) / Complex.sinh (ρ * L)) • h 0 +
      (Complex.sinh (ρ * t) / Complex.sinh (ρ * L)) • h 1 := by
  simp only [gammaFun, sub_zero, sh, ite_eq_right hρ, div_div_div_cancel_right₀ hρ,
    Complex.ofReal_sub]

/-- The slope at the left end of the solution with the boundary values `h`. -/
noncomputable def slope (ρ : ℂ) (L : ℝ) (h : Bd E) : E := (sh ρ L)⁻¹ • (h 1 - ch ρ L • h 0)

lemma gammaFun_hom (hs : sh ρ (b - a) ≠ 0) (h : Bd E) :
    gammaFun ρ a b h = hom ρ a (h 0) (slope ρ (b - a) h) := by
  funext t
  have e : b - t = b - a - (t - a) := by ring
  rw [gammaFun, hom, slope, e, sh_sub]
  match_scalars <;> field_simp
  ring

/-- The Weyl function: the operator `M(z)` on `ℂ² ⊗ E`. For the matrix see `weylM_eq`. -/
noncomputable def weylM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ρ : ℂ) (L : ℝ) :
    Bd E →ₗ[ℂ] Bd E where
  toFun h := (sh ρ L)⁻¹ • pair (-ch ρ L • h 0 + h 1) (h 0 - ch ρ L • h 1)
  map_add' p q := by
    refine pair_ext ?_ ?_ <;>
      simp only [pair_zero, pair_one, PiLp.add_apply, PiLp.smul_apply] <;> module
  map_smul' c p := by
    refine pair_ext ?_ ?_ <;>
      simp only [pair_zero, pair_one, PiLp.smul_apply, RingHom.id_apply] <;> module

lemma weylM_apply (ρ : ℂ) (L : ℝ) (h : Bd E) :
    weylM E ρ L h = (sh ρ L)⁻¹ • pair (-ch ρ L • h 0 + h 1) (h 0 - ch ρ L • h 1) := rfl

/-- The matrix of the paper, `M(z) = ρ / sinh(ρ L) · ((-cosh ρ L, 1), (1, -cosh ρ L))`. -/
noncomputable def weylMat (ρ : ℂ) (L : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ρ / Complex.sinh (ρ * L)) • !![-Complex.cosh (ρ * L), 1; 1, -Complex.cosh (ρ * L)]

/-- For `E = ℂ` and `z ≠ α²` the operator `M(z)` has the matrix of the paper. -/
lemma weylM_eq (hρ : ρ ≠ 0) (L : ℝ) : weylM ℂ ρ L = Matrix.toEuclideanLin (weylMat ρ L) := by
  refine LinearMap.ext fun p => pair_ext ?_ ?_
  · simp [weylM_apply, weylMat, Matrix.toLpLin_apply, dotProduct, sh, hρ, ch,
      Fin.sum_univ_two]
    ring
  · simp [weylM_apply, weylMat, Matrix.toLpLin_apply, dotProduct, sh, hρ, ch,
      Fin.sum_univ_two]
    ring

/-- The boundary values of `γ(z) h` are `Γ₀ = h` and `Γ₁ = M(z) h`. -/
lemma bv_gamma (hs : sh ρ (b - a) ≠ 0) (h : Bd E) :
    bv0 a b (hom ρ a (h 0) (slope ρ (b - a) h)) = h ∧
      bv1 a b (hom' ρ a (h 0) (slope ρ (b - a) h)) = weylM E ρ (b - a) h := by
  have h1 := ch_sq ρ (b - a)
  refine ⟨pair_ext ?_ ?_, pair_ext ?_ ?_⟩
  · simp [bv0]
  · simp only [bv0, pair_one, hom, slope]
    rw [smul_inv_smul₀ hs]; abel
  · simp only [bv1, pair_zero, hom'_left, slope, weylM_apply, PiLp.smul_apply]
    module
  · simp only [bv1, pair_one, hom', slope, weylM_apply, PiLp.smul_apply]
    match_scalars
    · field_simp
      linear_combination h1
    · ring

variable [FiniteDimensional ℂ E]

/-- `γ(z)` as a bounded operator from `ℂ² ⊗ E` to `L²(a, b; E)`. -/
noncomputable def gammaL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (ρ : ℂ) (a b : ℝ) : Bd E →L[ℂ] L2 a b E :=
  have hm : ∀ h : Bd E, MemLp (gammaFun ρ a b h) 2 (iv a b) := fun h =>
    memLp_of_continuousOn (by unfold gammaFun; fun_prop)
  LinearMap.toContinuousLinearMap
    { toFun := fun h => (hm h).toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun t => ?_)
        simp only [gammaFun, Pi.add_apply, PiLp.add_apply]; module
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun t => ?_)
        simp only [gammaFun, Pi.smul_apply, PiLp.smul_apply]; module }

lemma gammaL_ae (ρ : ℂ) (a b : ℝ) (h : Bd E) : gammaL E ρ a b h =ᵐ[iv a b] gammaFun ρ a b h :=
  (memLp_of_continuousOn (by unfold gammaFun; fun_prop) :
    MemLp (gammaFun ρ a b h) 2 (iv a b)).coeFn_toLp

lemma h2_gamma (hab : a ≤ b) (hs : sh ρ (b - a) ≠ 0) (h : Bd E) :
    H2 a b (gammaFun ρ a b h) (hom' ρ a (h 0) (slope ρ (b - a) h)) := by
  rw [gammaFun_hom hs]; exact h2_hom hab ρ _ _

/-! ### The Dirichlet spectrum -/

/-- `z` is an eigenvalue of the Dirichlet operator exactly if `sinh(ρ L) / ρ = 0`. -/
lemma isEigenvalue_dirichlet [Nontrivial E] (hab : a < b) (hρ : ρ ^ 2 = (α : ℂ) ^ 2 - z) :
    IsEigenvalue (HD E α a b) z ↔ sh ρ (b - a) = 0 := by
  rw [isEigenvalue_iff hab]
  constructor
  · rintro ⟨u, u', hu, he, t, ht, h0⟩
    have h1 := eq_hom hab.le hρ hu.h2 he
    have hb := mem_dirichlet.1 hu.bc
    have ha : u a = 0 := congrArg (fun p : Bd E => p 0) hb
    have hb : u b = 0 := congrArg (fun p : Bd E => p 1) hb
    rw [ha] at h1
    have hx : u' a ≠ 0 := fun h => h0 (by rw [(h1 t ht).1, h]; simp [hom])
    have h2 := (h1 b ⟨hab.le, le_rfl⟩).1
    rw [hb, hom, smul_zero, zero_add, eq_comm] at h2
    exact (smul_eq_zero_iff_left hx).1 h2
  · intro hs
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have h1 : Dom (dirichlet E) a b (hom ρ a 0 x) (hom' ρ a 0 x) :=
      ⟨h2_hom hab.le ρ 0 x, mem_dirichlet.2 (pair_ext (by simp [bv0]) (by simp [bv0, hom, hs]))⟩
    refine ⟨_, _, h1, .of_forall fun t => sch_hom hρ 0 x t, ?_⟩
    by_contra! h2
    have h3 := h1.h2.hasDeriv a ⟨le_rfl, hab.le⟩
    have h4 := (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩).eq_deriv _ h3
      ((hasDerivWithinAt_const a _ (0 : E)).congr h2 (h2 a ⟨le_rfl, hab.le⟩))
    rw [hom'_left] at h4
    exact hx h4

/-- **Lemma 3.4**: the Dirichlet spectrum is `{α² + n² π² / L² : n ≥ 1}`. -/
theorem spec_dirichlet [Nontrivial E] (hL : 0 < L) (α : ℝ) : Spec (HD E α 0 L) =
    {z | ∃ n : ℕ, 1 ≤ n ∧ z = (α : ℂ) ^ 2 + n ^ 2 * Real.pi ^ 2 / (L : ℂ) ^ 2} := by
  rw [spec_ext hL α isSelfAdjRel_dirichlet]
  ext z
  rw [mem_ofPred_eq, isEigenvalue_dirichlet hL (rho_sq α z), sub_zero, sh_eq_zero_iff hL, rho_sq,
    mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, by omega, ?_⟩
    rw [freq] at hn
    push_cast at hn ⊢
    linear_combination -hn
  · rintro ⟨n, hn, h⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨m, ?_⟩
    rw [freq, h]
    push_cast
    ring

lemma sh_ne_zero_of_not_spec [Nontrivial E] (hab : a < b) (hz : z ∉ Spec (HD E α a b))
    (hρ : ρ ^ 2 = (α : ℂ) ^ 2 - z) : sh ρ (b - a) ≠ 0 := fun h =>
  hz ((isEigenvalue_dirichlet hab hρ).2 h).mem_spec

lemma sh_ne_zero_conj [Nontrivial E] (hab : a < b) (hz : z ∉ Spec (HD E α a b))
    (hρ : ρ ^ 2 = (α : ℂ) ^ 2 - conj z) : sh ρ (b - a) ≠ 0 := fun h => by
  rw [spec_ext hab α isSelfAdjRel_dirichlet] at hz
  exact not_isEigenvalue_conj hab.le isSelfAdjRel_dirichlet hz ((isEigenvalue_dirichlet hab hρ).2 h)

/-! ### Krein's formula -/

/-- `γ(z̄)* f = Γ₁ v` for the solution `v` of `(H_D - z) v = f`. -/
lemma adjoint_gamma (hab : a ≤ b) (hs : sh ρ (b - a) ≠ 0) (hρ : ρ ^ 2 = (α : ℂ) ^ 2 - conj z)
    {v v' : ℝ → E} (hv : Dom (dirichlet E) a b v v') {f : L2 a b E}
    (hf : ∀ᵐ t ∂iv a b, sch α v v' t - z • v t = f t) :
    ((gammaL E ρ a b)†) f = bv1 a b v' := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine ext_inner_left ℂ fun h => ?_
  have hu := h2_gamma hab hs h
  have he : ∀ t, sch α (gammaFun ρ a b h) (hom' ρ a (h 0) (slope ρ (b - a) h)) t =
      conj z • gammaFun ρ a b h t := by
    rw [gammaFun_hom hs]; exact sch_hom hρ _ _
  have hg := hu.green hab hv.h2 α
  have hv0 : bv0 a b v = 0 := mem_dirichlet.1 hv.bc
  rw [hv0, inner_zero_right, zero_sub, gammaFun_hom hs, (bv_gamma hs h).1, ← gammaFun_hom hs] at hg
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, ← neg_inj, ← hg]
  have h1 := integrable_inner_of_memLp hu.memLp hv.h2.memLp
  have h2 := integrable_inner_of_memLp hu.memLp (hv.h2.memLp_sch α)
  simp only [he, inner_smul_left, Complex.conj_conj]
  rw [← integral_neg, ← integral_sub (h1.const_mul z) h2]
  refine integral_congr_ae ?_
  filter_upwards [gammaL_ae ρ a b h, hf] with t h3 h4
  rw [h3, ← h4, inner_sub_right, inner_smul_right]; ring

variable {B : Bd E →ₗ[ℂ] Bd E}

/-- If `(B - M(z)) h = 0`, then `γ(z) h` lies in the domain of `H_B`. -/
lemma dom_gamma (hab : a ≤ b) (hs : sh ρ (b - a) ≠ 0) {h : Bd E}
    (hh : (B - weylM E ρ (b - a)) h = 0) :
    Dom B.graph a b (gammaFun ρ a b h) (hom' ρ a (h 0) (slope ρ (b - a) h)) := by
  refine ⟨h2_gamma hab hs h, mem_graph.2 ?_⟩
  rw [gammaFun_hom hs, (bv_gamma hs h).1, (bv_gamma hs h).2]
  rw [LinearMap.sub_apply, sub_eq_zero] at hh
  exact hh.symm

/-- A point `z` outside the Dirichlet spectrum is an eigenvalue of `H_B` if and only if `B - M(z)`
has a kernel. -/
lemma isEigenvalue_iff_ker (hab : a < b) (hs : sh ρ (b - a) ≠ 0) (hρ : ρ ^ 2 = (α : ℂ) ^ 2 - z) :
    IsEigenvalue (HB α B a b) z ↔ LinearMap.ker (B - weylM E ρ (b - a)) ≠ ⊥ := by
  rw [isEigenvalue_iff hab, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨u, u', hu, he, t, ht, h0⟩
    have h1 := eq_hom hab.le hρ hu.h2 he
    have h2 : u' a = slope ρ (b - a) (bv0 a b u) := by
      have h3 := (h1 b ⟨hab.le, le_rfl⟩).1
      rw [slope, bv0, pair_zero, pair_one, h3, hom, add_sub_cancel_left, inv_smul_smul₀ hs]
    have h3 : bv0 a b u = bv0 a b (hom ρ a (u a) (u' a)) :=
      pair_ext (h1 a ⟨le_rfl, hab.le⟩).1 (h1 b ⟨hab.le, le_rfl⟩).1
    have h4 : bv1 a b u' = bv1 a b (hom' ρ a (u a) (u' a)) :=
      pair_ext (h1 a ⟨le_rfl, hab.le⟩).2 (congrArg Neg.neg (h1 b ⟨hab.le, le_rfl⟩).2)
    refine ⟨bv0 a b u, ?_, fun h5 => h0 ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ← mem_graph.1 hu.bc, h4, h2]
      exact (bv_gamma hs (bv0 a b u)).2
    · have h6 : u a = 0 := congrArg (fun p : Bd E => p 0) h5
      rw [(h1 t ht).1, h2, h5, h6]
      simp [hom, slope]
  · rintro ⟨h, hh, h0⟩
    have h1 := dom_gamma hab.le hs (LinearMap.mem_ker.1 hh)
    refine ⟨_, _, h1, .of_forall fun t => ?_, ?_⟩
    · rw [gammaFun_hom hs]; exact sch_hom hρ _ _ t
    · by_contra! h2
      refine h0 ?_
      rw [← (bv_gamma (a := a) (b := b) hs h).1, ← gammaFun_hom hs]
      exact pair_ext (h2 a ⟨le_rfl, hab.le⟩) (h2 b ⟨hab.le, le_rfl⟩)

/-- **Lemma 3.4**, the eigenvalue criterion: a point `z` outside the Dirichlet spectrum is an
eigenvalue of `H_B` if and only if `det(B - M(z)) = 0`. -/
theorem eigenvalue_iff_det [Nontrivial E] (hab : a < b) (B : Bd E →ₗ[ℂ] Bd E)
    (hz : z ∉ Spec (HD E α a b)) :
    IsEigenvalue (HB α B a b) z ↔ LinearMap.det (B - weylM E (rho α z) (b - a)) = 0 := by
  rw [isEigenvalue_iff_ker hab (sh_ne_zero_of_not_spec hab hz (rho_sq α z)) (rho_sq α z), ne_eq,
    ← LinearMap.isUnit_iff_ker_eq_bot, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- **Lemma 3.4**, Krein's formula. For `z` outside the spectra of `H_D` and `H_B` the operator
`B - M(z)` is invertible, and
`(H_B - z)⁻¹ = (H_D - z)⁻¹ + γ(z) (B - M(z))⁻¹ γ(z̄)*`. -/
theorem krein [Nontrivial E] (hab : a < b) {RD RB : L2 a b E →L[ℂ] L2 a b E}
    (hD : IsResolvent (HD E α a b) z RD) (hB : IsResolvent (HB α B a b) z RB) :
    IsUnit (B - weylM E (rho α z) (b - a)) ∧
    RB = RD + gammaL E (rho α z) a b ∘L
      (LinearMap.toContinuousLinearMap (Ring.inverse (B - weylM E (rho α z) (b - a)))) ∘L
        (gammaL E (rho α (conj z)) a b)† := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hzD : z ∉ Spec (HD E α a b) := fun h => h ⟨RD, hD⟩
  have hs := sh_ne_zero_of_not_spec hab hzD (rho_sq α z)
  have hs' := sh_ne_zero_conj hab hzD (rho_sq α (conj z))
  have hU : IsUnit (B - weylM E (rho α z) (b - a)) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot]
    by_contra h
    exact ((isEigenvalue_iff_ker hab hs (rho_sq α z)).2 h).mem_spec ⟨RB, hB⟩
  refine ⟨hU, ContinuousLinearMap.ext fun f => ?_⟩
  obtain ⟨v, v', hv, hv1⟩ := hD.mem f
  have hvf : ∀ᵐ t ∂iv a b, sch α v v' t - z • v t = f t := by
    have h1 := hD.right f
    filter_upwards [ext_apply (α := α) ⟨RD f, hD.mem f⟩ hv.h2 hv1, hv1, Lp.coeFn_smul z (RD f),
      Lp.coeFn_sub (HD E α a b ⟨RD f, hD.mem f⟩) (z • RD f)] with t h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h4, Pi.smul_apply, h2, h3] at h5
    exact h5.symm
  have hw := adjoint_gamma hab.le hs' (rho_sq α (conj z)) hv hvf
  set k := Ring.inverse (B - weylM E (rho α z) (b - a)) (bv1 a b v') with hk
  have hk1 : (B - weylM E (rho α z) (b - a)) k = bv1 a b v' := by
    have := LinearMap.congr_fun (Ring.mul_inverse_cancel _ hU) (bv1 a b v')
    exact this
  have h2 := h2_gamma hab.le hs k
  have hu : Dom B.graph a b (fun t => v t + (1 : ℂ) • gammaFun (rho α z) a b k t)
      (fun t => v' t + (1 : ℂ) • hom' (rho α z) a (k 0) (slope (rho α z) (b - a) k) t) := by
    have hv0 : bv0 a b v = 0 := mem_dirichlet.1 hv.bc
    refine ⟨hv.h2.add_smul h2 1, mem_graph.2 ?_⟩
    rw [bv0_add_smul, bv1_add_smul, gammaFun_hom hs, (bv_gamma hs k).1, (bv_gamma hs k).2, hv0,
      zero_add, one_smul, one_smul, ← hk1, LinearMap.sub_apply, sub_add_cancel]
  have hR := hB.left (hu.toExt α)
  have h3 : HB α B a b (hu.toExt α) - z • ((hu.toExt α : (HB α B a b).domain) : L2 a b E) = f := by
    refine Lp.ext ?_
    filter_upwards [hu.ext_toExt (α := α), hu.coe_toExt (α := α), hvf,
      hv.h2.sch_add_smul h2 α 1,
      Lp.coeFn_smul z ((hu.toExt α : (HB α B a b).domain) : L2 a b E),
      Lp.coeFn_sub (HB α B a b (hu.toExt α))
        (z • ((hu.toExt α : (HB α B a b).domain) : L2 a b E))] with t h4 h5 h6 h7 h8 h9
    rw [h9, Pi.sub_apply, h8, Pi.smul_apply, h4, h5, h7, ← h6, gammaFun_hom hs,
      sch_hom (rho_sq α z)]
    module
  rw [h3] at hR
  rw [hR]
  refine Lp.ext ?_
  have h4 : (RD + gammaL E (rho α z) a b ∘L
      (LinearMap.toContinuousLinearMap (Ring.inverse (B - weylM E (rho α z) (b - a)))) ∘L
        (gammaL E (rho α (conj z)) a b)†) f = RD f + gammaL E (rho α z) a b k := by
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, hw,
      LinearMap.coe_toContinuousLinearMap', hk]
  rw [h4]
  filter_upwards [hu.coe_toExt (α := α), hv1, gammaL_ae (rho α z) a b k,
    Lp.coeFn_add (RD f) (gammaL E (rho α z) a b k)] with t h5 h6 h7 h8
  rw [h5, h8, Pi.add_apply, h6, h7, one_smul]

/-! ### The determinant for the Robin boundary matrices -/

omit [FiniteDimensional ℂ E] in
/-- **Lemma 3.4**, the determinant for `B = B_β`: `det(B_β - M(z)) = ρ(z)² - β² = λ_0 - z`, for the
matrices that the paper prints. The assumptions are that `z ≠ α²` and that `z` is not in the
Dirichlet spectrum. -/
theorem det_robin (hL : 0 < L) (β : ℝ) (hz : z ≠ (α : ℂ) ^ 2) (hD : z ∉ Spec (HD ℂ α 0 L)) :
    (Matrix.diagonal ![(β : ℂ), -β] - weylMat (rho α z) L).det = rho α z ^ 2 - (β : ℂ) ^ 2 ∧
      rho α z ^ 2 - (β : ℂ) ^ 2 = eig α β L 0 - z := by
  have h0 := rho_ne_zero hz
  have hs := sh_ne_zero_of_not_spec hL hD (rho_sq α z)
  rw [sub_zero, sh, ite_eq_right h0, div_ne_zero_iff] at hs
  have h1 := Complex.cosh_sq_sub_sinh_sq (rho α z * L)
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [weylMat, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one,
      Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), Matrix.cons_val',
      Matrix.cons_val_fin_one]
    have := hs.1
    field_simp
    linear_combination (rho α z) ^ 2 * h1
  · rw [rho_sq, eig]; push_cast; ring

/-- **Lemma 3.4**, the determinant for `B = B_β` without the restriction `z ≠ α²`. -/
theorem det_robin' (hL : 0 < L) (β : ℝ) (hD : z ∉ Spec (HD ℂ α 0 L)) :
    LinearMap.det (robinB ℂ β - weylM ℂ (rho α z) L) = eig α β L 0 - z := by
  have hs := sh_ne_zero_of_not_spec hL hD (rho_sq α z)
  rw [sub_zero] at hs
  have h1 := ch_sq (rho α z) L
  have e : robinB ℂ β - weylM ℂ (rho α z) L = Matrix.toEuclideanLin
      (Matrix.diagonal ![(β : ℂ), -β] -
        (sh (rho α z) L)⁻¹ • !![-ch (rho α z) L, 1; 1, -ch (rho α z) L]) := by
    rw [map_sub, ← robinB_eq]
    congr 1
    refine LinearMap.ext fun p => pair_ext ?_ ?_
    · simp [weylM_apply, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      ring
    · simp [weylM_apply, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      ring
  rw [e, LinearMap.det_toLpLin, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one,
    Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), Matrix.cons_val',
    Matrix.cons_val_fin_one]
  have h2 := rho_sq α z
  rw [eig]
  push_cast
  field_simp
  linear_combination h1 + sh (rho α z) L ^ 2 * h2

/-- The entry of `M(z)` outside the diagonal tends to infinity for `z → λ_n`, `n ≥ 1`. -/
lemma weyl_pole_offdiag (hL : 0 < L) (α : ℝ) (n : ℕ) :
    Tendsto (fun z => weylMat (rho α z) L 0 1) (𝓝[≠] (eig α 0 L (n + 1) : ℂ))
      (Bornology.cobounded ℂ) := by
  set l : ℂ := (eig α 0 L (n + 1) : ℂ) with hl
  have hf : (0 : ℝ) < freq L (n + 1) := RecencyOperator.freq_pos hL n
  have hl' : l - (α : ℂ) ^ 2 = ((freq L (n + 1) ^ 2 : ℝ) : ℂ) := by
    rw [hl, eig]; push_cast; ring
  -- a branch of `ρ` that is continuous near `l`
  set r : ℂ → ℂ := fun z => Complex.I * (z - (α : ℂ) ^ 2) ^ (2⁻¹ : ℂ) with hr
  have hr2 : ∀ z, r z ^ 2 = (α : ℂ) ^ 2 - z := fun z => by
    rw [hr, mul_pow, Complex.I_sq, Complex.cpow_ofNat_inv_pow]; ring
  have hsh : ∀ z, sh (rho α z) L = sh (r z) L := fun z => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((rho_sq α z).trans (hr2 z).symm) with h | h
    · rw [h]
    · rw [h, sh_neg]
  have hcr : ContinuousAt r l := by
    refine continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const ?_)
    rw [hl']
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  have hrl : r l ≠ 0 := fun h => by
    have := hr2 l
    rw [h, zero_pow two_ne_zero, eq_comm, ← neg_eq_zero, neg_sub, hl'] at this
    exact (by positivity : freq L (n + 1) ^ 2 ≠ 0) (by exact_mod_cast this)
  have h0 : sh (r l) L = 0 := by
    rw [sh_eq_zero_iff hL]
    refine ⟨n, ?_⟩
    rw [hr2, ← neg_sub, hl']; push_cast; ring
  have hc : ContinuousAt (fun z => sh (r z) L) l := by
    have h1 : ContinuousAt (fun z => Complex.sinh (r z * L) / r z) l :=
      ((Complex.continuous_sinh.continuousAt.comp (hcr.mul continuousAt_const))).div hcr hrl
    refine h1.congr ?_
    filter_upwards [hcr.eventually_ne hrl] with z hz
    rw [sh, ite_eq_right hz]
  -- no other zero nearby
  have hne : ∀ᶠ z in 𝓝[≠] l, sh (r z) L ≠ 0 := by
    have hd : (0 : ℝ) < Real.pi ^ 2 / L ^ 2 := by positivity
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds l hd)] with z hz hz2 h
    obtain ⟨m, hm⟩ := (sh_eq_zero_iff hL).1 h
    rw [hr2] at hm
    have h1 : z = (eig α 0 L (m + 1) : ℂ) := by
      rw [eig]; push_cast; linear_combination -hm
    have hmn : m ≠ n := by rintro rfl; exact hz h1
    rw [h1, Metric.mem_ball, hl, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hz2
    have h2 : eig α 0 L (m + 1) - eig α 0 L (n + 1) =
        (((m + 1 : ℕ) : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2 : ℤ) * (Real.pi ^ 2 / L ^ 2) := by
      simp only [eig, freq]; push_cast; field_simp; ring
    rw [h2, abs_mul, abs_of_pos hd, mul_lt_iff_lt_one_left hd] at hz2
    have h3 : |((m + 1 : ℕ) : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2| < 1 := by exact_mod_cast hz2
    rw [Int.abs_lt_one_iff, sub_eq_zero] at h3
    have h4 := (sq_eq_sq₀ (by positivity) (by positivity)).1 h3
    exact hmn (by omega)
  have hlim : Tendsto (fun z => sh (r z) L) (𝓝[≠] l) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hne⟩
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_inv₀_nhdsNE_zero.comp hlim).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hcr.eventually_ne hrl)] with z hz
  have h1 : rho α z ≠ 0 := fun h => by
    have := (rho_sq α z).trans (hr2 z).symm
    rw [h, zero_pow two_ne_zero, eq_comm] at this
    exact hz ((pow_eq_zero_iff two_ne_zero).1 this)
  rw [Function.comp_apply, ← hsh z, sh, ite_eq_right h1, inv_div]
  simp [weylMat]

/-- **Lemma 3.4**, last statement: the Weyl function has poles at the points
`λ_n = α² + n² π² / L²`, `n ≥ 1`. All four entries of the matrix `M(z)` tend to infinity when
`z → λ_n`. For the diagonal this follows from `M₀₀² = M₀₁² + ρ²`. -/
theorem weyl_pole (hL : 0 < L) (α : ℝ) (n : ℕ) (i j : Fin 2) :
    Tendsto (fun z => weylMat (rho α z) L i j) (𝓝[≠] (eig α 0 L (n + 1) : ℂ))
      (Bornology.cobounded ℂ) := by
  have h0 := weyl_pole_offdiag hL α n
  have h1 : ∀ᶠ z in 𝓝[≠] (eig α 0 L (n + 1) : ℂ), (weylMat (rho α z) L 0 0) ^ 2 =
      (weylMat (rho α z) L 0 1) ^ 2 + ((α : ℂ) ^ 2 - z) := by
    filter_upwards [h0.eventually_ne_cobounded 0] with z hz
    have hs : Complex.sinh (rho α z * L) ≠ 0 := fun h => hz (by simp [weylMat, h])
    have h2 := Complex.cosh_sq_sub_sinh_sq (rho α z * L)
    simp only [weylMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, smul_eq_mul, ← rho_sq]
    field_simp
    linear_combination (rho α z) ^ 2 * h2
  have h2 : Tendsto (fun z => ‖weylMat (rho α z) L 0 0‖) (𝓝[≠] (eig α 0 L (n + 1) : ℂ)) atTop := by
    have hb : Tendsto (fun z : ℂ => -‖(α : ℂ) ^ 2 - z‖) (𝓝[≠] (eig α 0 L (n + 1) : ℂ))
        (𝓝 (-‖(α : ℂ) ^ 2 - (eig α 0 L (n + 1) : ℂ)‖)) :=
      ((by fun_prop : Continuous fun z : ℂ => -‖(α : ℂ) ^ 2 - z‖).tendsto _).mono_left
        nhdsWithin_le_nhds
    have h3 := ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_norm_atTop_iff_cobounded.2 h0)).atTop_add hb
    have h4 := (Real.tendsto_sqrt_atTop.comp h3)
    refine tendsto_atTop_mono' _ ?_ h4
    filter_upwards [h1] with z hz
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    have h5 := norm_sub_norm_le ((weylMat (rho α z) L 0 1) ^ 2) (-((α : ℂ) ^ 2 - z))
    rw [sub_neg_eq_add, ← hz, norm_neg, norm_pow, norm_pow] at h5
    simp only [Function.comp_apply]
    linarith
  have h3 := tendsto_norm_atTop_iff_cobounded.1 h2
  fin_cases i <;> fin_cases j
  · exact h3
  · exact h0
  · refine h0.congr fun z => ?_
    simp [weylMat]
  · refine h3.congr fun z => ?_
    simp [weylMat]

/-- **Lemma 3.4** at the point `z = α²`, where the quotients in the formulas of the paper are
`0 / 0`. This point is not in the Dirichlet spectrum. There `γ(z) h` is the linear function with the
end values `h`, and `M(z) = L⁻¹ ((-1, 1), (1, -1))`. -/
theorem weyl_at_sq [Nontrivial E] (hL : 0 < L) (α : ℝ) (h : Bd E) :
    (α : ℂ) ^ 2 ∉ Spec (HD E α 0 L) ∧
    (∀ t, gammaFun (rho α ((α : ℂ) ^ 2)) 0 L h t =
      (((L - t) / L : ℝ) : ℂ) • h 0 + ((t / L : ℝ) : ℂ) • h 1) ∧
    weylM E (rho α ((α : ℂ) ^ 2)) L h = (L : ℂ)⁻¹ • pair (h 1 - h 0) (h 0 - h 1) := by
  have hr : rho α ((α : ℂ) ^ 2) = 0 := by
    have := rho_sq α ((α : ℂ) ^ 2)
    rwa [sub_self, sq_eq_zero_iff] at this
  have hs : ∀ t, sh 0 t = t := fun t => by simp [sh]
  have hc : ∀ t, ch 0 t = 1 := fun t => by simp [ch]
  refine ⟨?_, fun t => ?_, ?_⟩
  · rw [spec_dirichlet hL]
    rintro ⟨n, hn, h1⟩
    have h2 : (n : ℂ) ^ 2 * Real.pi ^ 2 / (L : ℂ) ^ 2 ≠ 0 := by
      have h3 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h4 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      have h5 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      positivity
    exact h2 (left_eq_add.1 h1)
  · rw [hr, gammaFun, hs, hs, hs, sub_zero, sub_zero]
    push_cast; rfl
  · rw [hr, weylM_apply, hs, hc, neg_smul, one_smul, one_smul, neg_add_eq_sub]

end RecencyTransport
