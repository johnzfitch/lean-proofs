/-
"Two Apparatuses", Theorem 3.2(iii)-(v) and Corollary 3.3: the weights of the oscillator
representation under the preimage `K̃` of `SO(2)`, their splitting by parity, and the pair
`(3/2, 1/2)`.

The element `k̃_θ` is `Mp.kUp θ` of the library `ThreeModels`, the lift of the rotation
`k(θ) = (cos θ, sin θ; -sin θ, cos θ) = exp(θJ)`, `J = E - F`, with the value `e^{-iθ/2}` of the
square root at `τ = i`. The paper exponentiates the eigenvalue equation of the harmonic oscillator
(proved in `Hermite.lean`); here the eigenvalue of `ω(k̃_θ)` on `h_n` is read off from the inner
products of `h_n` with the Gaussians, which form a generating function in `w`.
-/
import TwoApparatuses.ShaleWeil

namespace TwoApparatuses

open Complex MeasureTheory Filter Topology ComplexConjugate MatrixGroups ThreeModels
open scoped Real InnerProductSpace UpperHalfPlane

variable {a : ℝ}

/-! ### The group `K̃` -/

lemma continuous_kUp : Continuous Mp.kUp := by
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [Real.continuous_cos, Real.continuous_sin, Real.continuous_sin.neg,
      Real.continuous_cos]
  · simp only [Mp.root_kUp_I]
    fun_prop

/-- **Theorem 3.2(iii), the group `K̃`.** The preimage of `SO(2)` in the metaplectic group consists
of the elements `k̃_θ`, it is connected, and `k̃_θ = k̃_φ` if and only if `θ - φ` is in `4πℤ`; its
projection to `SO(2)` is `θ ↦ k(θ)`, with `k(θ) = k(φ)` if and only if `θ - φ` is in `2πℤ`. -/
theorem kTilde : (∀ g : Mp, g.mat ∈ Set.range Mp.kMat ↔ g ∈ Set.range Mp.kUp) ∧
    IsConnected (Set.range Mp.kUp) ∧
    (∀ θ φ : ℝ, Mp.kUp θ = Mp.kUp φ ↔ ∃ n : ℤ, θ = φ + n * (4 * π)) ∧
    ∀ θ φ : ℝ, Mp.kMat θ = Mp.kMat φ ↔ ∃ n : ℤ, θ = φ + n * (2 * π) := by
  have h2π : ∀ θ, Mp.kUp (θ + 2 * π) = Mp.kUp θ * Mp.eps := fun θ => by
    rw [Mp.kUp_add, Mp.kUp_two_pi]
  refine ⟨fun g => ⟨?_, ?_⟩, isConnected_range continuous_kUp, fun θ φ => ⟨fun h => ?_, ?_⟩,
    fun θ φ => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨θ, h⟩
    rcases Mp.eq_or_eq_mul_eps (g := g) (h := Mp.kUp θ) h.symm with h1 | h1
    · exact ⟨θ, h1.symm⟩
    · exact ⟨θ + 2 * π, by rw [h2π, h1]⟩
  · rintro ⟨θ, rfl⟩; exact ⟨θ, rfl⟩
  · have h1 := congrArg (fun g : Mp => g.root UpperHalfPlane.I) h
    simp only [Mp.root_kUp_I] at h1
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    refine ⟨-n, ?_⟩
    have h2 := congrArg im hn
    simp at h2
    push_cast; linarith
  · rintro ⟨n, rfl⟩
    refine Mp.ext_I (by rw [Mp.kUp_act, Mp.kUp_act]) ?_
    rw [Mp.root_kUp_I, Mp.root_kUp_I, exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩
  · have h1 : Real.cos θ = Real.cos φ := congrArg (fun g : SL(2, ℝ) => g 0 0) h
    have h2 : Real.sin θ = Real.sin φ := congrArg (fun g : SL(2, ℝ) => g 0 1) h
    have h3 : exp (θ * I) = exp (φ * I) := by
      rw [exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin, ← ofReal_sin, h1, h2]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
    refine ⟨n, ?_⟩
    have h4 := congrArg im hn
    simp at h4
    linarith
  · rintro ⟨n, rfl⟩
    refine Subtype.ext ?_
    simp [Mp.kMat, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-! ### The weights -/

/-- `ω(k̃_θ)` on the Gaussians `γ(w) = e^{-at²/2+wt}`. -/
lemma weil_kUp_gvec (ha : 0 < a) (θ : ℝ) (w : ℂ) :
    weil ha (Mp.kUp θ) (gvec ha UpperHalfPlane.I w) =
      (exp (-(θ / 2) * I) * exp ((1 - exp (-θ * I) ^ 2) * w ^ 2 / (4 * a))) •
        gvec ha UpperHalfPlane.I (exp (-θ * I) * w) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : (Mp.kUp θ).mat 1 0 = -Real.sin θ := rfl
  have hj : conj (jac (Mp.kUp θ).mat UpperHalfPlane.I) = exp (θ * I) := by
    change conj (jac (Mp.kMat θ) UpperHalfPlane.I) = _
    rw [Mp.jac_kMat, UpperHalfPlane.coe_I, map_sub, map_mul, conj_ofReal, conj_ofReal, conj_I,
      exp_mul_I, ofReal_cos, ofReal_sin]
    ring
  have hE : exp (θ * I) * exp (-θ * I) = 1 := by rw [← exp_add]; simp
  have hE' : (exp (θ * I))⁻¹ = exp (-θ * I) := by
    rw [neg_mul, exp_neg]
  have hs : (Real.sin θ : ℂ) * (2 * I) = exp (θ * I) - exp (-θ * I) := by
    rw [ofReal_sin, Complex.sin]
    linear_combination (exp (-θ * I) - exp (θ * I)) * I_sq
  rw [weil_gvec, hj, hc, Mp.kUp_act, Mp.root_kUp_I, div_eq_mul_inv w, hE', mul_comm w]
  congr 2
  · rw [← exp_conj, ← exp_neg]
    congr 1
    simp only [map_mul, map_neg, map_div₀, conj_ofReal, conj_I, map_ofNat]
    ring
  · congr 1
    rw [div_eq_mul_inv _ (exp (θ * I)), hE']
    generalize exp (θ * I) = e at *
    generalize exp (-θ * I) = e' at *
    push_cast at hs ⊢
    field_simp
    linear_combination (2 * w ^ 2 * e') * hs + 2 * w ^ 2 * hE

lemma inner_hvec_weil (ha : 0 < a) (θ : ℝ) (n : ℕ) (w : ℂ) :
    ⟪hvec ha n, weil ha (Mp.kUp θ) (gvec ha UpperHalfPlane.I w)⟫_ℂ =
      exp (-I * θ * (n + 1 / 2)) * ⟪hvec ha n, gvec ha UpperHalfPlane.I w⟫_ℂ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e0 : exp (-θ * I) * w / (√(2 * a) : ℝ) = exp (-θ * I) * (w / (√(2 * a) : ℝ)) :=
    mul_div_assoc _ _ _
  rw [weil_kUp_gvec, inner_smul_right, inner_hvec_gvec, inner_hvec_gvec, e0,
    mul_pow (exp (-θ * I)) (w / _)]
  have e1 : exp ((1 - exp (-θ * I) ^ 2) * w ^ 2 / (4 * a)) *
      exp ((exp (-θ * I) * w) ^ 2 / (4 * a)) = exp (w ^ 2 / (4 * a)) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(θ / 2) * I) * exp (-θ * I) ^ n = exp (-I * θ * (n + 1 / 2)) := by
    rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  rw [← e1, ← e2]
  ring

/-- The inverse of a unitary operator is its adjoint. -/
lemma weil_inner (ha : 0 < a) (g : Mp) (f f' : L2R) :
    ⟪weil ha g f, f'⟫_ℂ = ⟪f, weil ha g⁻¹ f'⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map (weil ha g) f]
  simp

lemma kUp_inv (θ : ℝ) : (Mp.kUp θ)⁻¹ = Mp.kUp (-θ) := by
  have h0 : Mp.kUp 0 = 1 := by
    have h := Mp.kUp_add 0 0
    rw [add_zero] at h
    exact (left_eq_mul.1 h)
  rw [inv_eq_iff_mul_eq_one, ← Mp.kUp_add, add_neg_cancel, h0]

/-- **Theorem 3.2(iii)**: `ω(k̃_θ) h_n = e^{-iθ(n+1/2)} h_n`, `h > 0`. -/
theorem weil_kUp_hvec (ha : 0 < a) (θ : ℝ) (n : ℕ) :
    weil ha (Mp.kUp θ) (hvec ha n) = exp (-I * θ * (n + 1 / 2)) • hvec ha n := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_gvec ha fun w => ?_
  rw [inner_sub_right, inner_smul_right, ← inner_conj_symm, weil_inner, kUp_inv, inner_hvec_weil,
    ← inner_conj_symm (gvec ha UpperHalfPlane.I w), map_mul, ← exp_conj, sub_eq_zero]
  congr 2
  simp only [map_mul, map_neg, map_add, map_div₀, conj_I, conj_ofReal, map_natCast, map_one,
    map_ofNat]
  push_cast; ring

/-- `ω(k̃_{2π}) = -1`: the oscillator representation does not descend to `SO(2)`. -/
theorem weil_two_pi (ha : 0 < a) (f : L2R) : weil ha (Mp.kUp (2 * π)) f = -f := by
  have h : (weilHom ha (Mp.kUp (2 * π))).toContinuousLinearMap = -ContinuousLinearMap.id ℂ L2R := by
    refine ext_gvec ha fun w => ?_
    change weil ha (Mp.kUp (2 * π)) (gvec ha UpperHalfPlane.I w) = -gvec ha UpperHalfPlane.I w
    have e1 : exp (-((2 * π : ℝ) : ℂ) * I) = 1 := by
      have : -((2 * π : ℝ) : ℂ) * I = -(2 * π * I) := by push_cast; ring
      rw [this, exp_neg, exp_two_pi_mul_I, inv_one]
    have e2 : exp (-(((2 * π : ℝ) : ℂ) / 2) * I) = -1 := by
      have : -(((2 * π : ℝ) : ℂ) / 2) * I = -(π * I) := by push_cast; ring
      rw [this, exp_neg, exp_pi_mul_I]; norm_num
    rw [weil_kUp_gvec, e1, e2]
    simp
  exact congrArg (fun T : L2R →L[ℂ] L2R => T f) h

/-! ### The isotypic decomposition -/

/-- The `K̃`-isotypic component `V_λ` of `L²(ℝ)` for the character `χ_λ(k̃_θ) = e^{-iθλ}`. -/
noncomputable def isotypic (ha : 0 < a) (l : ℝ) : Submodule ℂ L2R where
  carrier := {f | ∀ θ : ℝ, weil ha (Mp.kUp θ) f = exp (-I * θ * l) • f}
  add_mem' hf hg θ := by rw [map_add, hf θ, hg θ, smul_add]
  zero_mem' θ := by simp
  smul_mem' c f hf θ := by rw [map_smul, hf θ, smul_comm]

lemma mem_isotypic (ha : 0 < a) {l : ℝ} {f : L2R} :
    f ∈ isotypic ha l ↔ ∀ θ : ℝ, weil ha (Mp.kUp θ) f = exp (-I * θ * l) • f := Iff.rfl

lemma hvec_mem_isotypic (ha : 0 < a) (n : ℕ) : hvec ha n ∈ isotypic ha (n + 1 / 2) := fun θ => by
  rw [weil_kUp_hvec]; push_cast; rfl

/-- A vector of weight `λ` is orthogonal to every `h_m` with `m + 1/2 ≠ λ`. -/
lemma inner_hvec_of_mem (ha : 0 < a) {l : ℝ} {f : L2R} (hf : f ∈ isotypic ha l) {m : ℕ}
    (hm : l ≠ m + 1 / 2) : ⟪hvec ha m, f⟫_ℂ = 0 := by
  have hd : l - (m + 1 / 2) ≠ 0 := sub_ne_zero.2 hm
  set θ : ℝ := π / (l - (m + 1 / 2)) with hθ
  have hθ' : θ * (l - (m + 1 / 2)) = π := div_mul_cancel₀ _ hd
  have h1 : ⟪weil ha (Mp.kUp θ) (hvec ha m), weil ha (Mp.kUp θ) f⟫_ℂ = ⟪hvec ha m, f⟫_ℂ :=
    LinearIsometryEquiv.inner_map_map _ _ _
  rw [weil_kUp_hvec, hf θ, inner_smul_left, inner_smul_right, ← mul_assoc, ← exp_conj,
    ← exp_add] at h1
  have h2 : conj (-I * θ * (m + 1 / 2)) + -I * θ * l = -(π * I) := by
    have h3 : (θ : ℂ) * (l - (m + 1 / 2)) = π := by
      have h4 := congrArg (fun x : ℝ => (x : ℂ)) hθ'
      push_cast at h4
      exact h4
    simp only [map_mul, map_neg, map_add, map_div₀, conj_I, conj_ofReal, map_natCast, map_one,
      map_ofNat]
    linear_combination -I * h3
  rw [h2, exp_neg, exp_pi_mul_I] at h1
  have h3 : (2 : ℂ) * ⟪hvec ha m, f⟫_ℂ = 0 := by
    linear_combination -h1 + (by norm_num : ((-1 : ℂ)⁻¹ + 1) * ⟪hvec ha m, f⟫_ℂ = 0)
  simpa using h3

/-- **Theorem 3.2(iv)**: the isotypic component of weight `n + 1/2` is the line `ℂ h_n`. -/
theorem isotypic_eq (ha : 0 < a) (n : ℕ) :
    isotypic ha (n + 1 / 2) = Submodule.span ℂ {hvec ha n} := by
  refine le_antisymm (fun f hf => ?_) ?_
  · rw [Submodule.mem_span_singleton]
    refine ⟨⟪hvec ha n, f⟫_ℂ, ?_⟩
    rw [eq_comm, ← sub_eq_zero]
    refine eq_zero_of_inner_hvec ha fun m => ?_
    rw [inner_sub_right, inner_smul_right, orthonormal_iff_ite.1 (orthonormal_hvec ha) m n]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [ite_eq_right hmn, inner_hvec_of_mem ha hf fun h => hmn ?_]
      · simp
      · have : (n : ℝ) = m := by linarith
        exact_mod_cast this.symm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hvec_mem_isotypic ha n

lemma hvec_ne_zero (ha : 0 < a) (n : ℕ) : hvec ha n ≠ 0 := (orthonormal_hvec ha).ne_zero n

/-- **Theorem 3.2(iv), the weight set**: `V_λ ≠ 0` if and only if `λ` is one of `1/2`, `3/2`,
`5/2`, and so on. -/
theorem weight_set (ha : 0 < a) :
    {l : ℝ | isotypic ha l ≠ ⊥} = {l : ℝ | ∃ n : ℕ, l = n + 1 / 2} := by
  ext l
  constructor
  · intro h
    by_contra hn
    refine h ((Submodule.eq_bot_iff _).2 fun f hf => eq_zero_of_inner_hvec ha fun m => ?_)
    exact inner_hvec_of_mem ha hf fun hm => hn ⟨m, hm⟩
  · rintro ⟨n, rfl⟩ h
    exact hvec_ne_zero ha n ((Submodule.eq_bot_iff _).1 h _ (hvec_mem_isotypic ha n))

/-- **Theorem 3.2(iv)**: `L²(ℝ)` is the Hilbert sum of the isotypic components `V_{n+1/2}`,
`n = 0, 1, 2, …`. -/
theorem isHilbertSum_isotypic (ha : 0 < a) :
    IsHilbertSum ℂ (fun n : ℕ => isotypic ha (n + 1 / 2))
      fun n : ℕ => (isotypic ha (n + 1 / 2)).subtypeₗᵢ := by
  have hc : ∀ n : ℕ, CompleteSpace (isotypic ha (n + 1 / 2)) := fun n => by
    rw [isotypic_eq]; infer_instance
  refine IsHilbertSum.mkInternal _ ?_ ?_
  · intro m n hmn f f'
    obtain ⟨f, hf⟩ := f
    obtain ⟨f', hf'⟩ := f'
    rw [isotypic_eq, Submodule.mem_span_singleton] at hf hf'
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨c', rfl⟩ := hf'
    change ⟪c • hvec ha m, c' • hvec ha n⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 (orthonormal_hvec ha) m n,
      ite_eq_right hmn, mul_zero, mul_zero]
  · have h1 := (hermiteBasis ha).dense_span
    rw [← h1]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨n, rfl⟩
    rw [hermiteBasis_apply]
    exact Submodule.mem_iSup_of_mem n (hvec_mem_isotypic ha n)

/-! ### Parity -/

/-- The parity operator `(Π f)(t) = f(-t)` on `L²(ℝ)`. -/
noncomputable def parity : L2R →ₗᵢ[ℂ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => -t) (Measure.measurePreserving_neg volume)

lemma parity_ae (f : L2R) : parity f =ᵐ[volume] fun t => f (-t) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

lemma ae_neg {p : ℝ → Prop} (h : ∀ᵐ t, p t) : ∀ᵐ t, p (-t) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

lemma parity_hvec (ha : 0 < a) (n : ℕ) : parity (hvec ha n) = (-1 : ℂ) ^ n • hvec ha n := by
  ext1
  filter_upwards [parity_ae (hvec ha n), (memLp_herm ha n).coeFn_toLp,
    ae_neg (memLp_herm ha n).coeFn_toLp,
    Lp.coeFn_smul ((-1 : ℂ) ^ n) (hvec ha n)] with t h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, hvec, h2, h3, herm_neg ha, smul_eq_mul]
  push_cast; rfl

lemma parity_gvec (ha : 0 < a) (τ : ℍ) (w : ℂ) : parity (gvec ha τ w) = gvec ha τ (-w) := by
  ext1
  filter_upwards [parity_ae (gvec ha τ w), (memLp_gauss ha τ (-w)).coeFn_toLp,
    ae_neg (memLp_gauss ha τ w).coeFn_toLp] with t h1 h2 h3
  rw [h1, gvec, gvec, h2, h3, gauss, gauss]
  congr 1; push_cast; ring

/-- The oscillator representation commutes with the parity operator, so the even and the odd
functions are invariant subspaces. -/
theorem weil_parity (ha : 0 < a) (g : Mp) (f : L2R) :
    weil ha g (parity f) = parity (weil ha g f) := by
  have h : (weilHom ha g).comp parity = parity.comp (weilHom ha g) := by
    refine ext_isom ha fun w => ?_
    change weil ha g (parity _) = parity (weil ha g _)
    rw [parity_gvec, weil_gvec, weil_gvec, map_smul, parity_gvec, neg_sq, neg_div]
  exact congrArg (fun T : L2R →ₗᵢ[ℂ] L2R => T f) h

/-- The weights that occur in the even functions of `L²(ℝ)`. -/
def evenWeights (ha : 0 < a) : Set ℝ := {l | ∃ f ∈ isotypic ha l, f ≠ 0 ∧ parity f = f}

/-- The weights that occur in the odd functions of `L²(ℝ)`. -/
def oddWeights (ha : 0 < a) : Set ℝ := {l | ∃ f ∈ isotypic ha l, f ≠ 0 ∧ parity f = -f}

lemma weight_of_mem (ha : 0 < a) {l : ℝ} {f : L2R} (hf : f ∈ isotypic ha l) (h0 : f ≠ 0) :
    ∃ n : ℕ, l = n + 1 / 2 ∧ ∃ c : ℂ, c ≠ 0 ∧ f = c • hvec ha n := by
  have h1 : l ∈ {l : ℝ | isotypic ha l ≠ ⊥} := fun h =>
    h0 ((Submodule.eq_bot_iff _).1 h f hf)
  rw [weight_set] at h1
  obtain ⟨n, rfl⟩ := h1
  rw [isotypic_eq, Submodule.mem_span_singleton] at hf
  obtain ⟨c, rfl⟩ := hf
  exact ⟨n, rfl, c, fun hc => h0 (by rw [hc, zero_smul]), rfl⟩

lemma neg_self_ne {c : ℂ} (ha : 0 < a) (n : ℕ) (hc : c ≠ 0) : -(c • hvec ha n) ≠ c • hvec ha n := by
  intro h
  have h1 : (2 * c) • hvec ha n = 0 := by
    rw [two_mul, add_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_ne_zero (mul_ne_zero two_ne_zero hc) (hvec_ne_zero ha n)) h1

/-- **Theorem 3.2(v)**: the weights in the even functions are `n + 1/2` with `n` even, that is,
`1/2, 5/2, 9/2, …`. -/
theorem evenWeights_eq (ha : 0 < a) :
    evenWeights ha = {l : ℝ | ∃ n : ℕ, Even n ∧ l = n + 1 / 2} := by
  ext l
  constructor
  · rintro ⟨f, hf, h0, hp⟩
    obtain ⟨n, hn, c, hc, rfl⟩ := weight_of_mem ha hf h0
    refine ⟨n, ?_, hn⟩
    by_contra ho
    rw [map_smul, parity_hvec, (Nat.not_even_iff_odd.1 ho).neg_one_pow, neg_one_smul,
      smul_neg] at hp
    exact neg_self_ne ha n hc hp
  · rintro ⟨n, hn, rfl⟩
    exact ⟨hvec ha n, hvec_mem_isotypic ha n, hvec_ne_zero ha n, by
      rw [parity_hvec, hn.neg_one_pow, one_smul]⟩

/-- **Theorem 3.2(v)**: the weights in the odd functions are `n + 1/2` with `n` odd, that is,
`3/2, 7/2, 11/2, …`. -/
theorem oddWeights_eq (ha : 0 < a) :
    oddWeights ha = {l : ℝ | ∃ n : ℕ, Odd n ∧ l = n + 1 / 2} := by
  ext l
  constructor
  · rintro ⟨f, hf, h0, hp⟩
    obtain ⟨n, hn, c, hc, rfl⟩ := weight_of_mem ha hf h0
    refine ⟨n, ?_, hn⟩
    by_contra ho
    rw [map_smul, parity_hvec, (Nat.not_odd_iff_even.1 ho).neg_one_pow, one_smul] at hp
    exact neg_self_ne ha n hc hp.symm
  · rintro ⟨n, hn, rfl⟩
    exact ⟨hvec ha n, hvec_mem_isotypic ha n, hvec_ne_zero ha n, by
      rw [parity_hvec, hn.neg_one_pow, neg_one_smul]⟩

/-- **Theorem 3.2(v), the lowest weights**: `1/2` in the even sector and `3/2` in the odd sector. -/
theorem lowest_weights (ha : 0 < a) :
    IsLeast (evenWeights ha) (1 / 2) ∧ IsLeast (oddWeights ha) (3 / 2) := by
  rw [evenWeights_eq, oddWeights_eq]
  refine ⟨⟨⟨0, Even.zero, by norm_num⟩, ?_⟩, ⟨⟨1, odd_one, by norm_num⟩, ?_⟩⟩
  · rintro _ ⟨n, _, rfl⟩
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · rintro _ ⟨n, hn, rfl⟩
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn.pos
    linarith

/-! ### Corollary 3.3 -/

/-- **Corollary 3.3**: `(3/2, 1/2)` is the only pair `(k, 2-k)` such that `k` is the lowest weight
in the odd sector and `2-k` is the lowest weight in the even sector of `L²(ℝ)`. -/
theorem shadow_pair (ha : 0 < a) (k : ℝ) :
    (IsLeast (oddWeights ha) k ∧ IsLeast (evenWeights ha) (2 - k)) ↔ k = 3 / 2 := by
  obtain ⟨h1, h2⟩ := lowest_weights ha
  constructor
  · rintro ⟨h3, _⟩
    exact h3.unique h2
  · rintro rfl
    refine ⟨h2, ?_⟩
    have : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
    rw [this]; exact h1

/-- Corollary 3.3 fixes the order of the sectors: `k` in the odd one, `2-k` in the even one. Without
the order there are two pairs `(k, 2-k)` with both components lowest in their parity sectors:
`(3/2, 1/2)` and `(1/2, 3/2)`. -/
theorem shadow_pair_unordered (ha : 0 < a) (k : ℝ) :
    ((IsLeast (oddWeights ha) k ∨ IsLeast (evenWeights ha) k) ∧
      (IsLeast (oddWeights ha) (2 - k) ∨ IsLeast (evenWeights ha) (2 - k))) ↔
        k = 3 / 2 ∨ k = 1 / 2 := by
  obtain ⟨h1, h2⟩ := lowest_weights ha
  constructor
  · rintro ⟨h3 | h3, _⟩
    · exact Or.inl (h3.unique h2)
    · exact Or.inr (h3.unique h1)
  · rintro (rfl | rfl)
    · refine ⟨Or.inl h2, Or.inr ?_⟩
      have : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
      rw [this]; exact h1
    · refine ⟨Or.inr h1, Or.inl ?_⟩
      have : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
      rw [this]; exact h2

/-! ### The case `h < 0` -/

lemma star_hvec (ha : 0 < a) (n : ℕ) : star (hvec ha n) = hvec ha n := by
  ext1
  filter_upwards [Lp.coeFn_star (hvec ha n), (memLp_herm ha n).coeFn_toLp] with t h1 h2
  rw [h1, Pi.star_apply, hvec, h2, Complex.star_def, conj_ofReal]

/-- **Theorem 3.2(iii), the remark on `h < 0`**: the oscillator representation is the complex
conjugate of the one for `|h|`, and every weight changes sign: `ω(k̃_θ) h_n = e^{iθ(n+1/2)} h_n`,
where `h_n` is taken in the variable `√(2π|h|) t`. -/
theorem weilRep_neg_kUp (ha : a < 0) (θ : ℝ) (n : ℕ) :
    weilRep a ha.ne (Mp.kUp θ) (hvec (neg_pos.2 ha) n) =
      exp (I * θ * (n + 1 / 2)) • hvec (neg_pos.2 ha) n := by
  rw [weilRep_neg ha, star_hvec, weil_kUp_hvec, lstar_smul, star_hvec, ← exp_conj]
  congr 2
  simp only [map_mul, map_neg, map_add, map_div₀, conj_I, conj_ofReal, map_natCast, map_one,
    map_ofNat]
  ring

end TwoApparatuses
