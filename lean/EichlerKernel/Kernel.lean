/-
The Eichler kernel on a bounded interval of log-recency: the operators `T_PT` and `T_α`.

`T_PT` is convolution by `(2 cosh((t-s)/2))^{-k}` on `L²([a,b], dt)`. The operator `T_α` of
"The Measure Deformation Bridge" (Definition 4.1) acts on `L²([a,b], e^{-αt} dt)`; after
multiplication by `e^{-αt/2}` it is the operator on `L²([a,b], dt)` with the kernel
`e^{-αt/2} (2 cosh((t-s)/2))^{-k} e^{-αs/2}`, which is taken as its definition here (`aKer`). The
file `Spaces.lean` proves that the operators in the original spaces have the same eigenvalues.
`α = 0` is `T_PT`, `α = 1` is `T_K`.

The kernel equals `e^{(k-α)t/2} (e^t + e^s)^{-k} e^{(k-α)s/2}`, so it is strictly totally positive,
and the theorem of Gantmacher and Krein applies: `sigma k α a b n` is the `n`-th eigenvalue,
`psi k α a b n` the eigenfunction in `L²`, `psiFun k α a b n` its continuous representative.
-/
import EichlerKernel.GantmacherKrein
import EichlerKernel.Injective
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-! ### The kernels -/

/-- The Eichler kernel `(2 cosh((t-s)/2))^{-k}` in the variable `t = log y`. -/
noncomputable def ptKer (k t s : ℝ) : ℝ := (2 * Real.cosh ((t - s) / 2)) ^ (-k)

/-- The kernel `e^{-αt/2} (2 cosh((t-s)/2))^{-k} e^{-αs/2}` of `T_α` on `L²([a,b], dt)`. -/
noncomputable def aKer (k α t s : ℝ) : ℝ :=
  Real.exp (-α * t / 2) * ptKer k t s * Real.exp (-α * s / 2)

lemma two_cosh_pos (x : ℝ) : 0 < 2 * Real.cosh x := mul_pos two_pos (Real.cosh_pos x)

lemma ptKer_pos (k t s : ℝ) : 0 < ptKer k t s := Real.rpow_pos_of_pos (two_cosh_pos _) _

lemma aKer_pos (k α t s : ℝ) : 0 < aKer k α t s :=
  mul_pos (mul_pos (Real.exp_pos _) (ptKer_pos k t s)) (Real.exp_pos _)

lemma ptKer_symm (k t s : ℝ) : ptKer k t s = ptKer k s t := by
  rw [ptKer, ptKer, ← Real.cosh_neg]; congr 3; ring

lemma aKer_symm (k α t s : ℝ) : aKer k α t s = aKer k α s t := by
  rw [aKer, aKer, ptKer_symm]; ring

@[simp] lemma aKer_zero (k t s : ℝ) : aKer k 0 t s = ptKer k t s := by simp [aKer]

lemma ptKer_add (k t s c : ℝ) : ptKer k (t + c) (s + c) = ptKer k t s := by
  rw [ptKer, ptKer]; congr 4; ring

lemma continuous_ptKer (k : ℝ) : Continuous (uncurry (ptKer k)) := by
  have : Continuous fun p : ℝ × ℝ => (2 * Real.cosh ((p.1 - p.2) / 2)) ^ (-k) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * Real.cosh ((p.1 - p.2) / 2)).rpow_const
      fun p => Or.inl (two_cosh_pos _).ne'
  exact this

lemma continuous_aKer (k α : ℝ) : Continuous (uncurry (aKer k α)) := by
  have h := continuous_ptKer k
  have : Continuous fun p : ℝ × ℝ =>
      Real.exp (-α * p.1 / 2) * uncurry (ptKer k) p * Real.exp (-α * p.2 / 2) := by fun_prop
  exact this

/-- `2 cosh((t-s)/2) = e^{-(t+s)/2} (e^t + e^s)`. -/
lemma two_cosh_eq (t s : ℝ) :
    2 * Real.cosh ((t - s) / 2) = Real.exp (-(t + s) / 2) * (Real.exp t + Real.exp s) := by
  rw [Real.cosh_eq, mul_add, ← Real.exp_add, ← Real.exp_add]
  rw [show -(t + s) / 2 + t = (t - s) / 2 by ring, show -(t + s) / 2 + s = -((t - s) / 2) by ring]
  ring

lemma ptKer_eq (k t s : ℝ) : ptKer k t s =
    Real.exp (k * t / 2) * (Real.exp t + Real.exp s) ^ (-k) * Real.exp (k * s / 2) := by
  have h : 0 < Real.exp t + Real.exp s := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [ptKer, two_cosh_eq, Real.mul_rpow (Real.exp_pos _).le h.le, ← Real.exp_mul]
  rw [show -(t + s) / 2 * -k = k * t / 2 + k * s / 2 by ring, Real.exp_add]
  ring

/-- `T_α` has the kernel `(e^t + e^s)^{-k}` with a positive weight on both sides. -/
lemma aKer_eq (k α t s : ℝ) : aKer k α t s = Real.exp ((k - α) * t / 2) *
    (Real.exp t + Real.exp s) ^ (-k) * Real.exp ((k - α) * s / 2) := by
  rw [aKer, ptKer_eq, show (k - α) * t / 2 = -α * t / 2 + k * t / 2 by ring,
    show (k - α) * s / 2 = k * s / 2 + -α * s / 2 by ring, Real.exp_add, Real.exp_add]
  ring

lemma ptKer_le {k : ℝ} (hk : 0 ≤ k) (t s : ℝ) : ptKer k t s ≤ 2 ^ (-k) :=
  Real.rpow_le_rpow_of_nonpos two_pos (by linarith [Real.one_le_cosh ((t - s) / 2)]) (by linarith)

/-- **Strict total positivity** ("Shadow Tokens: proofs", Theorem 4.1): all determinants
`det K(t_i, s_j)` with increasing points are positive. -/
theorem stp_aKer {k : ℝ} (hk : 0 < k) (α : ℝ) : STP Set.univ (aKer k α) := by
  have h := (stp_eichler hk).comp (S' := Set.univ) Real.exp_strictMono (fun t _ => Real.exp_pos t)
    (u := fun t => Real.exp ((k - α) * t / 2)) (v := fun s => Real.exp ((k - α) * s / 2))
    (fun t => Real.exp_pos _) (fun s => Real.exp_pos _)
  have e : aKer k α = fun t s => Real.exp ((k - α) * t / 2) *
    (Real.exp t + Real.exp s) ^ (-k) * Real.exp ((k - α) * s / 2) := by
      funext t s; exact aKer_eq k α t s
  rw [e]; exact h

/-- Strict total positivity of the kernel of `T_PT`. -/
theorem stp_ptKer {k : ℝ} (hk : 0 < k) : STP Set.univ (ptKer k) := by
  have := stp_aKer hk 0
  rwa [show aKer k 0 = ptKer k by funext t s; exact aKer_zero k t s] at this

/-! ### The operators -/

/-- Lebesgue measure on the interval; `L²` of it is `L²([a,b], dt)`. -/
noncomputable abbrev lebI (a b : ℝ) : Measure ℝ := volume.restrict (Set.Ioc a b)

/-- The operator `T_α` on `L²([a,b], dt)`; `T_PT` is `Top k 0 a b`. -/
noncomputable def Top (k α a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) :=
  intOp (lebI a b) (aKer k α)

variable {k α a b : ℝ}

/-- `L²` of a finite interval contains the continuous functions; this also holds for `b ≤ a`. -/
lemma sqKer_aKer (k α a b : ℝ) : SqKer (lebI a b) (aKer k α) := by
  rcases lt_or_ge a b with h | h
  · exact (intervalMeasure_volume h).sqKer (continuous_aKer k α)
  · have : lebI a b = 0 := by rw [lebI, Set.Ioc_eq_empty (not_lt.2 h), Measure.restrict_empty]
    rw [SqKer, this, Measure.zero_prod]
    exact memLp_measure_zero

/-- `(T_α f)(t) = ∫_a^b e^{-αt/2} (2cosh((t-s)/2))^{-k} e^{-αs/2} f(s) ds` for almost every `t`. -/
theorem Top_ae (f : Lp ℝ 2 (lebI a b)) :
    Top k α a b f =ᵐ[lebI a b] fun t => ∫ s in Set.Ioc a b, aKer k α t s * f s :=
  intOp_ae (sqKer_aKer k α a b) f

theorem Top_isSymmetric (k α a b : ℝ) : (Top k α a b).IsSymmetric :=
  intOp_isSymmetric (sqKer_aKer k α a b) (aKer_symm k α)

theorem Top_isCompact (k α a b : ℝ) : IsCompactOperator (Top k α a b) :=
  intOp_isCompact (sqKer_aKer k α a b)

/-- **`T_α` is injective** (for `T_K` this is Proposition 7.1 of "Shadow Tokens: proofs"). -/
theorem Top_injective (hk : 0 < k) (hab : a < b) {u : Lp ℝ 2 (lebI a b)}
    (h : Top k α a b u = 0) : u = 0 := by
  have hμ := intervalMeasure_volume hab
  refine eq_zero_of_eichler hμ hk (v := fun s => Real.exp ((k - α) * s / 2)) (by fun_prop)
    (fun s => Real.exp_pos _) fun t ht => ?_
  have h1 := Top_ae (k := k) (α := α) u
  rw [h] at h1
  have h2 := hμ.eq_of_ae (f := fun _ => 0) continuousOn_const
    (hμ.continuous_integral (continuous_aKer k α)
      ((Lp.memLp u).integrable one_le_two)).continuousOn
    ((Lp.coeFn_zero ℝ 2 (lebI a b)).symm.trans h1) t ht
  have h3 : ∫ s, aKer k α t s * u s ∂(lebI a b) = Real.exp ((k - α) * t / 2) *
      ∫ s, (Real.exp t + Real.exp s) ^ (-k) * (Real.exp ((k - α) * s / 2) * u s) ∂(lebI a b) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only [aKer_eq]; ring)
  rw [h3] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (Real.exp_pos _).ne'

/-! ### Eigenvalues and eigenfunctions -/

theorem exists_eigenSeq_Top (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ σ ψ, EigenSeq (Top k α a b) σ ψ :=
  exists_eigenSeq_of_stp (intervalMeasure_volume hab) (continuous_aKer k α) (aKer_symm k α)
    ((stp_aKer hk α).mono (Set.subset_univ _))

open Classical in
/-- The `n`-th eigenvalue `σ_n` of `T_α` on `[a,b]`, for `k > 0` and `a < b`. (For other
parameters the value `0` is a convention.) -/
noncomputable def sigma (k α a b : ℝ) : ℕ → ℝ :=
  if h : 0 < k ∧ a < b then (exists_eigenSeq_Top h.1 h.2 α).choose else 0

open Classical in
/-- An orthonormal eigenfunction `ψ_n` for `σ_n`, as an element of `L²`. -/
noncomputable def psi (k α a b : ℝ) : ℕ → Lp ℝ 2 (lebI a b) :=
  if h : 0 < k ∧ a < b then (exists_eigenSeq_Top h.1 h.2 α).choose_spec.choose else 0

/-- The continuous representative `σ_n⁻¹ ∫_a^b K(t,s) ψ_n(s) ds` of `ψ_n`. -/
noncomputable def psiFun (k α a b : ℝ) (n : ℕ) : ℝ → ℝ :=
  efun (lebI a b) (aKer k α) (sigma k α a b n) (psi k α a b n)

/-- `sigma` and `psi` are the complete list of eigenvalues and eigenfunctions of `T_α`. -/
theorem eigenSeq_sigma (hk : 0 < k) (hab : a < b) (α : ℝ) :
    EigenSeq (Top k α a b) (sigma k α a b) (psi k α a b) := by
  rw [sigma, psi, dite_eq_left ⟨hk, hab⟩, dite_eq_left ⟨hk, hab⟩]
  exact (exists_eigenSeq_Top hk hab α).choose_spec.choose_spec

/-- The eigenvalues do not depend on the choice of eigenfunctions. -/
theorem sigma_unique (hk : 0 < k) (hab : a < b) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI a b)}
    (h : EigenSeq (Top k α a b) σ ψ) : σ = sigma k α a b := h.unique (eigenSeq_sigma hk hab α)

lemma sigma_pos (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) : 0 < sigma k α a b n :=
  (eigenSeq_sigma hk hab α).pos n

lemma Top_psi (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    Top k α a b (psi k α a b n) = sigma k α a b n • psi k α a b n := (eigenSeq_sigma hk hab α).eig n

lemma continuous_psiFun (hab : a < b) (n : ℕ) : Continuous (psiFun k α a b n) :=
  continuous_efun (intervalMeasure_volume hab) (continuous_aKer k α) _ _

lemma psi_ae (hk : 0 < k) (hab : a < b) (n : ℕ) : psi k α a b n =ᵐ[lebI a b] psiFun k α a b n :=
  efun_ae (sqKer_aKer k α a b) (sigma_pos hk hab α n).ne' (Top_psi hk hab α n)

/-- The eigenvalue equation at every point. -/
theorem psiFun_eq (hk : 0 < k) (hab : a < b) (n : ℕ) (t : ℝ) :
    ∫ s in Set.Ioc a b, aKer k α t s * psiFun k α a b n s =
      sigma k α a b n * psiFun k α a b n t :=
  efun_eq (sqKer_aKer k α a b) (sigma_pos hk hab α n).ne' (Top_psi hk hab α n) t

/-- The eigenfunctions are orthonormal. -/
theorem psiFun_orthonormal (hk : 0 < k) (hab : a < b) (m n : ℕ) :
    ∫ s in Set.Ioc a b, psiFun k α a b m s * psiFun k α a b n s = if m = n then 1 else 0 := by
  rw [← (eigenSeq_sigma hk hab α).inner_eq m n, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [psi_ae (α := α) hk hab m, psi_ae (α := α) hk hab n] with s h1 h2
  rw [h1, h2]

/-- **The eigenvalues are simple and strictly decreasing**, for every `k > 0`, `α` and interval. -/
theorem sigma_strictAnti (hk : 0 < k) (hab : a < b) (α : ℝ) : StrictAnti (sigma k α a b) :=
  (gantmacher_krein (intervalMeasure_volume hab) (continuous_aKer k α) (aKer_symm k α)
    ((stp_aKer hk α).mono (Set.subset_univ _)) (eigenSeq_sigma hk hab α)).1

/-- **`ψ_n` has exactly `n` zeros** on `[a, b]`, all in `(a, b)`, and changes sign at each. -/
theorem psiFun_hasNodes (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    HasNodes (psiFun k α a b n) a b n :=
  (gantmacher_krein (intervalMeasure_volume hab) (continuous_aKer k α) (aKer_symm k α)
    ((stp_aKer hk α).mono (Set.subset_univ _)) (eigenSeq_sigma hk hab α)).2 n

/-- The number of zeros of `ψ_n` in `[a, b]` is `n`. -/
theorem psiFun_ncard_zeros (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    {t ∈ Set.Icc a b | psiFun k α a b n t = 0}.ncard = n := (psiFun_hasNodes hk hab α n).ncard_zeros

/-- The top eigenfunction has constant sign on the closed interval. -/
theorem psiFun_zero_sign (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (∀ t ∈ Set.Icc a b, 0 < psiFun k α a b 0 t) ∨ ∀ t ∈ Set.Icc a b, psiFun k α a b 0 t < 0 :=
  (psiFun_hasNodes hk hab α 0).of_zero

/-- The eigenvalues tend to `0`. -/
theorem sigma_tendsto_zero (hk : 0 < k) (hab : a < b) (α : ℝ) :
    Tendsto (sigma k α a b) atTop (𝓝 0) :=
  (eigenSeq_sigma hk hab α).tendsto (Top_isCompact k α a b)

/-- The numbers `σ_n` are all the eigenvalues, and `0` is none. -/
theorem eigenvalue_iff (hk : 0 < k) (hab : a < b) (α l : ℝ) :
    (∃ u ≠ 0, Top k α a b u = l • u) ↔ ∃ n, l = sigma k α a b n := by
  constructor
  · rintro ⟨u, hu, he⟩
    refine (eigenSeq_sigma hk hab α).exists_eq (Top_isCompact k α a b) (Top_isSymmetric k α a b)
      ?_ hu he
    rintro rfl
    rw [zero_smul] at he
    exact hu (Top_injective hk hab he)
  · rintro ⟨n, rfl⟩
    exact ⟨psi k α a b n, (eigenSeq_sigma hk hab α).orth.ne_zero n, Top_psi hk hab α n⟩

/-- Every eigenspace is a line. -/
theorem eigenspace_line (hk : 0 < k) (hab : a < b) {n : ℕ} {u : Lp ℝ 2 (lebI a b)}
    (h : Top k α a b u = sigma k α a b n • u) : ∃ c : ℝ, u = c • psi k α a b n :=
  ⟨_, (eigenSeq_sigma hk hab α).eq_smul_of_eigen (Top_isSymmetric k α a b)
    (sigma_strictAnti hk hab α) h⟩

/-- An eigenfunction that does not change its sign belongs to `σ_0`. -/
theorem eq_sigma_zero_of_constant_sign (hk : 0 < k) (hab : a < b) {l : ℝ}
    {u : Lp ℝ 2 (lebI a b)} (hu : u ≠ 0) (h : Top k α a b u = l • u)
    (h0 : (∀ᵐ t ∂(lebI a b), 0 ≤ u t) ∨ ∀ᵐ t ∂(lebI a b), u t ≤ 0) : l = sigma k α a b 0 := by
  have hμ := intervalMeasure_volume hab
  obtain ⟨n, rfl⟩ := (eigenvalue_iff hk hab α l).1 ⟨u, hu, h⟩
  have hl := (sigma_pos hk hab α n).ne'
  have hc := (continuous_efun hμ (continuous_aKer k α) (sigma k α a b n) u).continuousOn
    (s := Set.Icc a b)
  have hae := efun_ae (sqKer_aKer k α a b) hl h
  refine eigenvalue_eq_of_constant_sign hμ (continuous_aKer k α) (aKer_symm k α)
    ((stp_aKer hk α).mono (Set.subset_univ _)) (eigenSeq_sigma hk hab α) hl hu h ?_
  refine h0.imp (fun h0 t ht => ?_) fun h0 t ht => ?_
  · have h1 := hμ.eq_zero_of_ae (hc.inf (continuousOn_const (c := (0 : ℝ)))) (by
      filter_upwards [h0, hae] with s h2 h3
      rw [← h3]; exact inf_of_le_right h2) t ht
    exact inf_eq_right.1 h1
  · have h1 := hμ.eq_zero_of_ae (hc.sup (continuousOn_const (c := (0 : ℝ)))) (by
      filter_upwards [h0, hae] with s h2 h3
      rw [← h3]; exact sup_of_le_right h2) t ht
    exact sup_eq_right.1 h1

/-! ### Fidelities -/

/-- The fidelity `F = σ/(σ + λ)` with which a mode of eigenvalue `σ` is kept. -/
noncomputable def fid (σ lam : ℝ) : ℝ := σ / (σ + lam)

lemma fid_eq {σ lam : ℝ} (h : 0 < σ + lam) : fid σ lam = 1 - lam / (σ + lam) := by
  rw [fid]; field_simp; ring

/-- The fidelity is strictly increasing in the eigenvalue. -/
theorem fid_lt_fid {σ σ' lam : ℝ} (hl : 0 < lam) (hσ : 0 ≤ σ) (h : σ < σ') :
    fid σ lam < fid σ' lam := by
  rw [fid, fid, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem fid_le_fid {σ σ' lam : ℝ} (hl : 0 < lam) (hσ : 0 ≤ σ) (h : σ ≤ σ') :
    fid σ lam ≤ fid σ' lam := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (fid_lt_fid hl hσ h).le

/-- The fidelity is strictly decreasing in `λ`. -/
theorem fid_lt_fid_lam {σ lam lam' : ℝ} (hσ : 0 < σ) (hl : 0 < lam) (h : lam < lam') :
    fid σ lam' < fid σ lam := by
  rw [fid, fid, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma fid_pos {σ lam : ℝ} (hσ : 0 < σ) (hl : 0 < lam) : 0 < fid σ lam := by
  rw [fid]; positivity

lemma fid_lt_one {σ lam : ℝ} (hσ : 0 < σ) (hl : 0 < lam) : fid σ lam < 1 := by
  rw [fid, div_lt_one (by positivity)]; linarith

/-- **The fidelity hierarchy** `F_0 > F_1 > F_2 > ⋯` for all `λ > 0` ("Shadow Tokens: proofs",
Theorem 4.1; `α = 0` is `T_PT`, `α = 1` is `T_K`). -/
theorem fidelity_hierarchy (hk : 0 < k) (hab : a < b) (α : ℝ) {lam : ℝ} (hl : 0 < lam) :
    StrictAnti fun n => fid (sigma k α a b n) lam := fun _ _ hmn =>
  fid_lt_fid hl (sigma_pos hk hab α _).le (sigma_strictAnti hk hab α hmn)

end EichlerKernel
