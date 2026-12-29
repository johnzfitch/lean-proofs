/-
"The Triple Coincidence at c = 26", Theorem 8.4: the simplicity of the fixed algebra.

The paper uses a positive Hermitian form. The proof here uses integrals over a sphere. An ideal `I`
of `U` is closed under products with the states of `U`, under the Laplace operators and under taking
homogeneous parts. If `v = a + i b` is in `I`, then `|v|² = a² + b²` is in `I`. For a homogeneous
real polynomial the integral over the sphere of `Δ f` is a positive multiple of that of `f`. So the
`m`-th power of the Laplace operator maps `a² + b²`, of degree `2m`, to a nonzero constant, and the
vacuum is in `I`.
-/
import TripleCoincidence.BaseChange
import TripleCoincidence.FixedAlgebra

namespace TripleCoincidence

open MvPolynomial Matrix

/-! ### Powers of the Laplace operator -/

section lapl

variable {σ : Type*} [Fintype σ]

lemma pair_one_lapl {g : MvPolynomial σ ℝ} {n : ℕ} (hg : g.IsHomogeneous n) :
    pair σ 1 (lapl g) = -eig σ n * pair σ 1 g := by
  have h1 := pair_sphL 1 g
  have h2 : sphL σ (1 : MvPolynomial σ ℝ) = 0 := by
    rw [sphL_homogeneous (isHomogeneous_one σ ℝ), lapl_apply, eig]
    simp
  rw [h2, _root_.map_zero, LinearMap.zero_apply, sphL_homogeneous hg, _root_.map_add,
    _root_.map_smul, smul_eq_mul] at h1
  linarith

/-- If the integral of a homogeneous polynomial of degree `2m` over the sphere is not zero, then the
`m`-th power of the Laplace operator maps it to a nonzero constant. -/
lemma lapl_iterate (h2 : 2 ≤ Fintype.card σ) (m : ℕ) : ∀ g : MvPolynomial σ ℝ,
    g.IsHomogeneous (2 * m) → pair σ 1 g ≠ 0 → ∃ t ≠ 0, (lapl^[m]) g = C t := by
  induction m with
  | zero =>
    intro g hg h
    refine ⟨g.coeff 0, fun h0 => h ?_, ?_⟩
    · have : g = 0 := by
        rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hg.totalDegree_le), h0, C_0]
      rw [this, _root_.map_zero]
    · exact totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hg.totalDegree_le)
  | succ m ih =>
    intro g hg h
    have h1 : (lapl g).IsHomogeneous (2 * m) := by
      have := lapl_homogeneous hg
      rwa [show 2 * (m + 1) - 1 - 1 = 2 * m by omega] at this
    refine ih _ h1 ?_
    rw [pair_one_lapl hg]
    refine mul_ne_zero (neg_ne_zero.2 fun h3 => ?_) h
    have h4 : eig σ (2 * (m + 1)) = eig σ 0 := by rw [h3, eig]; simp
    have := eig_injective h2 h4
    omega

end lapl

/-! ### Ideals -/

variable {ι : Type*}

lemma component_cx (n : ℕ) (a b : Fock ι ℝ) :
    homogeneousComponent n (cx a + Complex.I • cx b) =
      cx (homogeneousComponent n a) + Complex.I • cx (homogeneousComponent n b) := by
  refine MvPolynomial.ext _ _ fun s => ?_
  simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul,
    cx, coeff_map]
  split_ifs <;> simp

/-- `u_(-1) 1 = u`. -/
theorem nprod_vacuum {k : Type*} [Field k] (u : Fock ι k) : nprod (-1) u 1 = u := by
  have h : Y u 1 = crePoly u * HahnSeries.C 1 := by
    induction u using MvPolynomial.induction_on with
    | C r =>
      rw [show (C r : Fock ι k) = r • 1 by rw [smul_eq_C_mul, mul_one], _root_.map_smul,
        LinearMap.smul_apply, Y_one, crePoly, coe_eval₂Hom, smul_eq_C_mul, mul_one, eval₂_C,
        RingHom.comp_apply, ← _root_.map_mul, mul_one]
      refine HahnSeries.ext (funext fun N => ?_)
      rw [HahnSeries.coeff_smul]
      by_cases hN : N = 0
      · rw [hN, coeff_C_zero', coeff_C_zero', smul_eq_C_mul, mul_one]
      · rw [coeff_C' _ _ hN, coeff_C' _ _ hN, smul_zero]
    | add p q hp hq => rw [_root_.map_add, LinearMap.add_apply, hp, hq, _root_.map_add, add_mul]
    | mul_X p a hp =>
      rw [mul_comm p, Y_X_mul a p (M := 0) fun m _ => by rw [pderiv_one], Finset.sum_range_zero,
        add_zero, hp, _root_.map_mul, mul_assoc]
      congr 1
      exact (eval₂_X _ _ _).symm
  rw [nprod_apply, h, neg_neg, sub_self, (coeff_crePoly u 1).2, mul_one]

variable [Fintype ι]

/-- A real subspace that is closed under the Laplace operators and contains `a² + b²`, for
homogeneous polynomials `a` and `b` of the same degree that are not both zero, contains the
vacuum. -/
lemma one_mem_of_sq {K : Submodule ℝ (Fock ι ℝ)} (hK : ∀ v ∈ K, ∀ p, lap p p v ∈ K) {m : ℕ}
    {a b : Fock ι ℝ} (ha : a.IsHomogeneous m) (hb : b.IsHomogeneous m) (h0 : a ≠ 0 ∨ b ≠ 0)
    (hab : a * a + b * b ∈ K) : (1 : Fock ι ℝ) ∈ K := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · set s := (a * a + b * b).coeff 0 with hs
    have h1 : a * a + b * b = s • 1 := by
      rw [smul_eq_C_mul, mul_one]; exact eq_C_of_isEmpty _
    refine (K.smul_mem_iff fun h => ?_).1 (h1 ▸ hab)
    have h2 : a = C (a.coeff 0) := eq_C_of_isEmpty _
    have h3 : b = C (b.coeff 0) := eq_C_of_isEmpty _
    rw [h, zero_smul, h2, h3, ← C_mul, ← C_mul, ← C_add] at h1
    have h4 := C_injective _ _ (h1.trans C_0.symm)
    have h7 := mul_self_nonneg (a.coeff 0)
    have h8 := mul_self_nonneg (b.coeff 0)
    have h5 : a.coeff 0 = 0 := by nlinarith
    have h6 : b.coeff 0 = 0 := by nlinarith
    rcases h0 with h0 | h0
    · exact h0 (by rw [h2, h5, C_0])
    · exact h0 (by rw [h3, h6, C_0])
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ a.vars ∪ b.vars, x.2 < M :=
    ⟨(a.vars ∪ b.vars).sup Prod.snd + 1, fun x hx =>
      Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hx)⟩
  let r := M + 2
  let φ : ι × Fin r → ι × ℕ := fun a => (a.1, a.2)
  have hφ : Function.Injective φ := fun a b h => by
    have h1 : (a.1, (a.2 : ℕ)) = (b.1, (b.2 : ℕ)) := h
    exact Prod.ext (Prod.mk.inj h1).1 (Fin.ext (Prod.mk.inj h1).2)
  have hr : ∀ x : ι × ℕ, x.2 < M → x ∈ Set.range φ := fun x hx =>
    ⟨(x.1, ⟨x.2, by omega⟩), rfl⟩
  obtain ⟨a', rfl⟩ := exists_rename_eq_of_vars_subset_range a φ hφ fun x hx =>
    hr x (hM x (Finset.mem_union_left _ hx))
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b φ hφ fun x hx =>
    hr x (hM x (Finset.mem_union_right _ hx))
  have ha' := (IsHomogeneous.rename_isHomogeneous_iff hφ).1 ha
  have hb' := (IsHomogeneous.rename_isHomogeneous_iff hφ).1 hb
  let K' := K.comap (rename φ : MvPolynomial (ι × Fin r) ℝ →ₐ[ℝ] _).toLinearMap
  have hK' : ∀ f ∈ K', lapl f ∈ K' := fun f hf => by
    change rename φ (lapl f) ∈ K
    rw [lapl_apply, _root_.map_sum, Fintype.sum_prod_type_right]
    refine K.sum_mem fun p _ => ?_
    have := hK _ hf p
    rw [lap_apply] at this
    refine (congrArg (· ∈ K) (Finset.sum_congr rfl fun i _ => ?_)).mp this
    change pderiv (φ (i, p)) (pderiv (φ (i, p)) (rename φ f)) = _
    rw [pderiv_rename hφ, pderiv_rename hφ]
  have h1 : a' * a' + b' * b' ∈ K' := by
    change rename φ (a' * a' + b' * b') ∈ K
    rwa [_root_.map_add, _root_.map_mul, _root_.map_mul]
  have h2 : 2 ≤ Fintype.card (ι × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    calc 2 ≤ 1 * r := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have hh : (a' * a' + b' * b').IsHomogeneous (2 * m) := by
    rw [two_mul]; exact (ha'.mul ha').add (hb'.mul hb')
  have hp : ∀ f : MvPolynomial (ι × Fin r) ℝ, 0 ≤ pair _ f f := fun f =>
    MeasureTheory.integral_nonneg fun x => by
      change 0 ≤ evS (f * f) x
      rw [_root_.map_mul]; exact mul_self_nonneg _
  have h3 : pair _ 1 (a' * a' + b' * b') ≠ 0 := fun h => by
    have e : pair _ 1 (a' * a' + b' * b') = pair _ a' a' + pair _ b' b' := by
      rw [_root_.map_add]; simp only [pair_apply, one_mul]
    rw [e] at h
    have h4 := pair_self_pos ha' (by linarith [hp a', hp b'])
    have h5 := pair_self_pos hb' (by linarith [hp a', hp b'])
    rcases h0 with h0 | h0
    · exact h0 (by rw [h4, _root_.map_zero])
    · exact h0 (by rw [h5, _root_.map_zero])
  obtain ⟨t, ht, h4⟩ := lapl_iterate h2 m _ hh h3
  have h5 : ∀ j, ∀ f ∈ K', (lapl^[j]) f ∈ K' := fun j => by
    induction j with
    | zero => exact fun f hf => hf
    | succ j ih => exact fun f hf => ih _ (hK' f hf)
  have h6 := h5 m _ h1
  rw [h4] at h6
  change rename φ (C t) ∈ K at h6
  rw [rename_C, show (C t : Fock ι ℝ) = t • 1 by rw [smul_eq_C_mul, mul_one]] at h6
  exact (K.smul_mem_iff ht).1 h6

/-- A vertex subalgebra of the Fock space over `ℂ` that contains all the states `x_p · x_q` and is
closed under complex conjugation is simple: a subspace `I` with `u_(n) v ∈ I` for `u ∈ U` and
`v ∈ I` is `0` or `U`. -/
theorem simple_of_dot {U : Submodule ℂ (Fock ι ℂ)} (hU : IsVertexSubalgebra U)
    (hd : ∀ p q, dot ι ℂ p q ∈ U)
    (hc : ∀ a b, cx a + Complex.I • cx b ∈ U → cx a - Complex.I • cx b ∈ U)
    {I : Submodule ℂ (Fock ι ℂ)} (hIU : I ≤ U)
    (hI : ∀ u ∈ U, ∀ v ∈ I, ∀ n, nprod n u v ∈ I) : I = ⊥ ∨ I = U := by
  classical
  by_cases h0 : I = ⊥
  · exact Or.inl h0
  refine Or.inr (le_antisymm hIU ?_)
  suffices h1 : (1 : Fock ι ℂ) ∈ I from fun u hu => by
    rw [← nprod_vacuum u]; exact hI u hu 1 h1 _
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hdI : ∀ v ∈ I, ∀ (p : ℕ) (n : ℤ), nprod n (dot ι ℂ p 0) v ∈ I := fun v hv p n =>
    hI _ (hd p 0) v hv n
  have hdU : ∀ v ∈ U, ∀ (p : ℕ) (n : ℤ), nprod n (dot ι ℂ p 0) v ∈ U := fun v hv p n =>
    hU.nprod_mem _ (hd p 0) v hv n
  obtain ⟨m, hm⟩ : ∃ m, homogeneousComponent m v ≠ 0 := by
    by_contra h
    push Not at h
    refine hv0 ?_
    rw [← sum_homogeneousComponent v]
    exact Finset.sum_eq_zero fun i _ => h i
  obtain ⟨a, b, rfl⟩ := exists_re_im v
  have h1 := component_mem I (fun v hv p => (mem_of_modes I (hdI v hv) p p).2.1) hv m
  rw [component_cx] at hm h1
  set a' := homogeneousComponent m a with ha
  set b' := homogeneousComponent m b with hb
  have h2 := mul_mem_of_modes hdU hdI (fun u hu v hv => hI u hu v hv _) (hc _ _ (hIU h1)) h1
  have h3 : (cx a' - Complex.I • cx b') * (cx a' + Complex.I • cx b') = cx (a' * a' + b' * b') := by
    rw [_root_.map_add, _root_.map_mul, _root_.map_mul]
    have h4 : (Complex.I • cx b') * (Complex.I • cx b') = -(cx b' * cx b') := by
      rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
    linear_combination -h4
  rw [h3] at h2
  have h5 : ∀ v ∈ realPart I, ∀ p, lap p p v ∈ realPart I := fun v hv p =>
    (mem_of_modes (realPart I) (fun p n => by
      change cx _ ∈ I
      rw [cx, ← nprod_map, map_dot]
      exact hdI _ hv p n) p p).2.2
  have h6 := one_mem_of_sq (K := realPart I) h5 (homogeneousComponent_isHomogeneous m a)
    (homogeneousComponent_isHomogeneous m b) (by
      by_contra h
      push Not at h
      refine hm ?_
      rw [ha, hb, h.1, h.2, _root_.map_zero, smul_zero, add_zero]) h2
  have h7 : cx 1 ∈ I := h6
  rwa [_root_.map_one] at h7

end TripleCoincidence
