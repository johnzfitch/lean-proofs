/-
"Identity-Protected Recency Transport", Proposition 3.3: the Robin extensions `H_β`, with
`u' = β u` at both ends, their spectrum and their modes.

A solution of `-u'' + α² u = z u` with `u'(a) = β u(a)` is `(cosh ρ(t - a) + β sinh ρ(t - a) / ρ) x`
with `ρ² = α² - z`. The condition at `b` becomes `(ρ² - β²) sinh(ρ L) / ρ = 0`. So `z` is one of the
numbers of the proposition. This works for complex `z`, and `ρ = 0` is not a special case. The
eigenvalues `eig α β L n` and the modes `mode β L n` are those of the library `RecencyOperator`.
-/
import RecencyOperator.Robin
import RecencyTransport.Extension
import Mathlib.Analysis.Matrix.Hermitian

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate
open RecencyOperator (eig mode dmode freq nmode)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a b α β L : ℝ} {z ρ : ℂ}
  {u u' : ℝ → E}

/-! ### The boundary matrix `B_β` -/

/-- The operator `B_β ⊗ I` on `ℂ² ⊗ E`, with `B_β = diag(β, -β)`. -/
noncomputable def robinB (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (β : ℝ) :
    Bd E →ₗ[ℂ] Bd E where
  toFun p := pair ((β : ℂ) • p 0) (-(β : ℂ) • p 1)
  map_add' p q := by
    refine pair_ext ?_ ?_ <;> simp only [pair_zero, pair_one, PiLp.add_apply] <;> module
  map_smul' c p := by
    refine pair_ext ?_ ?_ <;> simp only [pair_zero, pair_one, PiLp.smul_apply, RingHom.id_apply] <;>
      module

@[simp] lemma robinB_zero (p : Bd E) : robinB E β p 0 = (β : ℂ) • p 0 := rfl
@[simp] lemma robinB_one (p : Bd E) : robinB E β p 1 = -(β : ℂ) • p 1 := rfl

lemma robinB_symm (β : ℝ) : (robinB E β).IsSymmetric := fun p q => by
  simp only [inner_bd, robinB_zero, robinB_one, inner_smul_left, inner_smul_right, map_neg,
    Complex.conj_ofReal]

/-- For `E = ℂ` it is the matrix `diag(β, -β)`. -/
lemma robinB_eq (β : ℝ) : robinB ℂ β = Matrix.toEuclideanLin (Matrix.diagonal ![(β : ℂ), -β]) := by
  refine LinearMap.ext fun p => pair_ext ?_ ?_ <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- The domain of `H_β`: the functions of `H²` with `u' = β u` at both ends. -/
lemma dom_robin_iff : Dom (robinB E β).graph a b u u' ↔
    H2 a b u u' ∧ u' a = (β : ℂ) • u a ∧ u' b = (β : ℂ) • u b := by
  constructor
  · rintro ⟨h, hb⟩
    rw [mem_graph] at hb
    have h0 := congrArg (fun p : Bd E => p 0) hb
    have h1 := congrArg (fun p : Bd E => p 1) hb
    simp only [bv0, bv1, robinB_zero, robinB_one, pair_zero, pair_one, neg_smul, neg_inj] at h0 h1
    exact ⟨h, h0, h1⟩
  · rintro ⟨h, h0, h1⟩
    refine ⟨h, mem_graph.2 (pair_ext ?_ ?_)⟩
    · simpa [bv0, bv1] using h0
    · simp [bv0, bv1, h1]

/-! ### The modes -/

variable [FiniteDimensional ℂ E]

/-- The mode `u_n(t - a) x` lies in the domain of `H_β` on `(a, b)`. -/
lemma dom_mode (hab : a < b) (β : ℝ) (n : ℕ) (x : E) : Dom (robinB E β).graph a b
    (fun t => (mode β (b - a) n (t - a) : ℂ) • x)
    (fun t => (dmode β (b - a) n (t - a) : ℂ) • x) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have h1 : ∀ t, HasDerivAt (fun t => (mode β (b - a) n (t - a) : ℂ) • x)
      ((dmode β (b - a) n (t - a) : ℂ) • x) t := fun t =>
    ((RecencyOperator.hasDerivAt_mode β hL n (t - a)).comp_sub_const t a).ofReal_comp.smul_const x
  have h2 : ∀ t, HasDerivAt (fun t => (dmode β (b - a) n (t - a) : ℂ) • x)
      (((((0 : ℝ) ^ 2 - eig 0 β (b - a) n) * mode β (b - a) n (t - a) : ℝ) : ℂ) • x) t := fun t =>
    ((RecencyOperator.hasDerivAt_dmode 0 β hL n (t - a)).comp_sub_const
      t a).ofReal_comp.smul_const x
  have h3 : Continuous fun t =>
      ((((0 : ℝ) ^ 2 - eig 0 β (b - a) n) * mode β (b - a) n (t - a) : ℝ) : ℂ) • x := by fun_prop
  refine dom_robin_iff.2 ⟨⟨fun t _ => (h1 t).hasDerivWithinAt, ac_of_hasDerivAt hab.le h2 h3, ?_⟩,
    ?_, ?_⟩
  · rw [show deriv (fun t => (dmode β (b - a) n (t - a) : ℂ) • x) = _ from
      funext fun t => (h2 t).deriv]
    exact memLp_of_continuousOn h3.continuousOn
  · rw [sub_self, RecencyOperator.dmode_zero, Complex.ofReal_mul, mul_smul]
  · rw [RecencyOperator.dmode_length β hL, Complex.ofReal_mul, mul_smul]

omit [FiniteDimensional ℂ E] in
/-- The modes satisfy `-u'' + α² u = λ_n u`, at every point. -/
lemma sch_mode (hab : a < b) (α β : ℝ) (n : ℕ) (x : E) (t : ℝ) :
    sch α (fun t => (mode β (b - a) n (t - a) : ℂ) • x)
      (fun t => (dmode β (b - a) n (t - a) : ℂ) • x) t =
        (eig α β (b - a) n : ℂ) • (mode β (b - a) n (t - a) : ℂ) • x := by
  have h := (((RecencyOperator.hasDerivAt_dmode α β (sub_pos.2 hab) n (t - a)).comp_sub_const
    t a).ofReal_comp.smul_const x).deriv
  rw [sch, h]; push_cast; module

lemma mode_left (β L : ℝ) (n : ℕ) : mode β L n 0 = 1 := by cases n <;> simp [mode]

omit [FiniteDimensional ℂ E] in
/-- For `u'(a) = β u(a)` the value of `u' - β u` at `b` is `(ρ² - β²) sinh(ρ L) / ρ · u(a)`. -/
lemma robin_defect (x : E) : hom' ρ a x ((β : ℂ) • x) b - (β : ℂ) • hom ρ a x ((β : ℂ) • x) b =
    ((ρ ^ 2 - (β : ℂ) ^ 2) * sh ρ (b - a)) • x := by
  rw [hom, hom']; module

/-- `sinh(ρ L) / ρ` vanishes exactly for `ρ² = -(n π / L)²`, `n ≥ 1`. -/
lemma sh_eq_zero_iff (hL : 0 < L) : sh ρ L = 0 ↔ ∃ n : ℕ, ρ ^ 2 = -(freq L (n + 1) : ℂ) ^ 2 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  constructor
  · intro h
    have h0 : ρ ≠ 0 := by
      rintro rfl
      rw [sh, ite_eq_left rfl] at h
      exact hL' h
    have h1 : Complex.sinh (ρ * L) = 0 := by rw [← mul_sh, h, mul_zero]
    have h2 : Complex.sin (ρ * L * Complex.I) = 0 := by rw [Complex.sin_mul_I, h1, zero_mul]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h2
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul, mul_eq_zero, Complex.I_ne_zero, or_false] at hk
      exact hk.elim h0 hL'
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hk0)
    refine ⟨m, ?_⟩
    have h3 : (ρ * L) ^ 2 = -(k * Real.pi) ^ 2 := by
      rw [← hk, mul_pow _ Complex.I, Complex.I_sq]; ring
    have h4 : (k : ℂ) ^ 2 = ((m + 1 : ℕ) : ℂ) ^ 2 := by
      have := Int.natAbs_sq k
      rw [hm] at this
      exact_mod_cast this.symm
    rw [freq]
    push_cast at h4 ⊢
    rw [mul_pow, mul_pow, h4] at h3
    field_simp
    linear_combination h3
  · rintro ⟨n, hn⟩
    have hf : (freq L (n + 1) : ℂ) ≠ 0 := by exact_mod_cast (RecencyOperator.freq_pos hL n).ne'
    have h0 : ρ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, eq_comm, neg_eq_zero] at hn
      exact hf (pow_eq_zero_iff two_ne_zero |>.1 hn)
    have h1 : ρ = freq L (n + 1) * Complex.I ∨ ρ = -(freq L (n + 1) * Complex.I) := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, mul_pow, Complex.I_sq, hn]; ring
    have h2 : Complex.sin ((freq L (n + 1) * L : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, RecencyOperator.sin_freq_mul_length hL, Complex.ofReal_zero]
    push_cast at h2
    rw [sh, ite_eq_right h0, div_eq_zero_iff]
    left
    rcases h1 with rfl | rfl
    · rw [mul_right_comm, Complex.sinh_mul_I, h2, zero_mul]
    · rw [neg_mul, Complex.sinh_neg, mul_right_comm, Complex.sinh_mul_I, h2, zero_mul, neg_zero]

/-- **Proposition 3.3**: the solutions of the equation in the domain of `H_β` are the multiples of
the modes, so every eigenspace of `H_β` is `u_n ⊗ E`. -/
theorem eigenspace_robin (hab : a < b) (h : Dom (robinB E β).graph a b u u') {n : ℕ}
    (he : ∀ᵐ t ∂iv a b, sch α u u' t = (eig α β (b - a) n : ℂ) • u t) :
    ∀ t ∈ Icc a b, u t = (mode β (b - a) n (t - a) : ℂ) • u a := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = (α : ℂ) ^ 2 - (eig α β (b - a) n : ℂ) :=
    IsAlgClosed.exists_pow_nat_eq _ two_pos
  intro t ht
  have h1 := (eq_hom hab.le hρ h.h2 he t ht).1
  have h2 := (eq_hom hab.le hρ (dom_mode hab β n (u a)).h2
    (.of_forall fun t => sch_mode hab α β n (u a) t) t ht).1
  rw [h1, h2, (dom_robin_iff.1 h).2.1]
  simp [mode_left, RecencyOperator.dmode_zero]

/-- The eigenvalues of `H_β`, among all complex numbers. -/
theorem isEigenvalue_robin [Nontrivial E] (hab : a < b) :
    IsEigenvalue (HB α (robinB E β) a b) z ↔ ∃ n, z = eig α β (b - a) n := by
  have hL : 0 < b - a := sub_pos.2 hab
  rw [isEigenvalue_iff hab]
  constructor
  · rintro ⟨u, u', hu, he, t, ht, h0⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = (α : ℂ) ^ 2 - z := IsAlgClosed.exists_pow_nat_eq _ two_pos
    have h1 := eq_hom hab.le hρ hu.h2 he
    obtain ⟨-, ha, hb⟩ := dom_robin_iff.1 hu
    rw [ha] at h1
    have hx : u a ≠ 0 := fun h => h0 (by rw [(h1 t ht).1, h]; simp [hom])
    have h2 := robin_defect (ρ := ρ) (β := β) (a := a) (b := b) (u a)
    rw [← (h1 b ⟨hab.le, le_rfl⟩).1, ← (h1 b ⟨hab.le, le_rfl⟩).2, hb, sub_self, eq_comm,
      smul_eq_zero_iff_left hx, mul_eq_zero, sh_eq_zero_iff hL] at h2
    rcases h2 with h2 | ⟨n, h2⟩
    · exact ⟨0, by simp only [eig]; push_cast; linear_combination hρ - h2⟩
    · exact ⟨n + 1, by simp only [eig]; push_cast; linear_combination hρ - h2⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨_, _, dom_mode hab β n x, .of_forall fun t => sch_mode hab α β n x t, a,
      ⟨le_rfl, hab.le⟩, ?_⟩
    simpa [mode_left] using hx

/-- **Proposition 3.3**: `H_β` is self-adjoint. -/
theorem isSelfAdjoint_robin (hab : a < b) (α β : ℝ) :
    IsSelfAdjoint (HB α (robinB E β) a b) :=
  isSelfAdjoint_ext hab α (isSelfAdjRel_graph (robinB_symm β))

/-- **Proposition 3.3**, the spectrum. The spectrum of the Robin extension `H_β` on `(0, L)`
consists of `λ_0 = α² - β²` and `λ_n = α² + n² π² / L²`, `n ≥ 1`. The fibre may be any space
`E ≠ 0`. -/
theorem spec_robin [Nontrivial E] (hL : 0 < L) (α β : ℝ) :
    Spec (HB α (robinB E β) 0 L) =
      insert ((α : ℂ) ^ 2 - (β : ℂ) ^ 2)
        {z | ∃ n : ℕ, 1 ≤ n ∧ z = (α : ℂ) ^ 2 + n ^ 2 * Real.pi ^ 2 / (L : ℂ) ^ 2} := by
  rw [spec_ext hL α (isSelfAdjRel_graph (robinB_symm β))]
  ext z
  rw [mem_ofPred_eq, isEigenvalue_robin hL, sub_zero, mem_insert_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨_ | n, rfl⟩
    · left; simp [eig]
    · right
      refine ⟨n + 1, by omega, ?_⟩
      simp only [eig, freq]; push_cast; ring
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨0, by simp [eig]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      refine ⟨m + 1, ?_⟩
      simp only [eig, freq]; push_cast; ring

/-- **Proposition 3.3**, the modes as the paper prints them: `u_0 = e^{β t}`, and for `n ≥ 1`
`u_n = cos(n π t / L) + (β L / (n π)) sin(n π t / L)`. -/
theorem mode_formula (β L : ℝ) : (∀ t, mode β L 0 t = Real.exp (β * t)) ∧
    ∀ n, n ≠ 0 → ∀ t, mode β L n t = Real.cos (n * Real.pi * t / L) +
      β * L / (n * Real.pi) * Real.sin (n * Real.pi * t / L) :=
  ⟨fun _ => rfl, fun _ hn t => RecencyOperator.mode_eq β L hn t⟩

/-- **Proposition 3.3**, the modes. The function `u_n` lies in the domain of `H_β` on `(0, L)`, and
`H_β u_n = λ_n u_n`. Every solution of `H_β u = λ_n u` is a multiple of `u_n`. -/
theorem modes_robin (hL : 0 < L) (α β : ℝ) (n : ℕ) :
    (∃ v', Dom (robinB ℂ β).graph 0 L (fun t => (mode β L n t : ℂ)) v' ∧
      ∀ t, sch α (fun t => (mode β L n t : ℂ)) v' t = (eig α β L n : ℂ) * mode β L n t) ∧
    ∀ u u', Dom (robinB ℂ β).graph 0 L u u' →
      (∀ᵐ t ∂iv 0 L, sch α u u' t = (eig α β L n : ℂ) * u t) →
      ∃ c, ∀ t ∈ Icc 0 L, u t = c * mode β L n t := by
  refine ⟨?_, fun u u' hu he => ⟨u 0, fun t ht => ?_⟩⟩
  · have h1 := dom_mode (E := ℂ) hL β n 1
    have h2 := fun t => sch_mode (E := ℂ) hL α β n 1 t
    simp only [sub_zero, smul_eq_mul, mul_one] at h1 h2
    exact ⟨_, h1, h2⟩
  · have := eigenspace_robin hL hu (n := n) (by simpa using he) t ht
    simpa [mul_comm] using this

/-- **Proposition 3.3**, the protecting parameter: the recency-invariant mode `e^{α t}` lies in the
domain of `H_β` if and only if `β = α`, and then `λ_0 = 0`. -/
theorem protected_iff (hL : 0 < L) (α β : ℝ) {g : L2 0 L ℂ}
    (hg : g =ᵐ[iv 0 L] fun t => (Real.exp (α * t) : ℂ)) :
    (g ∈ (HB α (robinB ℂ β) 0 L).domain ↔ β = α) ∧ (β = α → eig α β L 0 = 0) := by
  have h0 := dom_mode (E := ℂ) hL α 0 1
  have e : (fun t : ℝ => (mode α (L - 0) 0 (t - 0) : ℂ) • (1 : ℂ)) =
      fun t => (Real.exp (α * t) : ℂ) := by funext t; simp [mode]
  rw [e] at h0
  refine ⟨⟨?_, ?_⟩, fun h => by simp [eig, h]⟩
  · rintro ⟨u, u', hu, h1⟩
    obtain ⟨h2, h3, -⟩ := h0.h2.ext hL hu.h2 (hg.symm.trans h1)
    have h4 := (dom_robin_iff.1 hu).2.1
    have h5 := (dom_robin_iff.1 h0).2.1
    have hm : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
    rw [← h2 0 hm, ← h3 0 hm, h5] at h4
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, smul_eq_mul, mul_one,
      Complex.ofReal_inj] at h4
    exact h4.symm
  · rintro rfl
    exact ⟨_, _, h0, hg⟩

/-- **Proposition 3.3**, the values at `k = 3/2`, that is `α = 1/4`: `λ_0 = 0` for `β = 1/4` and
`λ_0 = 1/16` for `β = 0`. -/
theorem robin_values (L : ℝ) : eig (1 / 4) (1 / 4) L 0 = 0 ∧ eig (1 / 4) 0 L 0 = 1 / 16 := by
  constructor <;> rw [eig] <;> norm_num

end RecencyTransport
