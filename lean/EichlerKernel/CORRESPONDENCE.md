# The spectral theory of the Eichler kernel: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`shadow-tokens-proofs`](https://github.com/johnzfitch/shadow-tokens-proofs). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## The papers

This library serves several papers of the shadow series, which are called by the numbers of their
folders: 01 is *Every Context Casts a Shadow*, 01b is *Mock Modular Forms and the Geometry of Forgetting:
Classical Foundations for Spectral Memory*, 02 is *Shadow KV*, 02p is *Shadow Tokens: Mathematical Proofs*,
03 is *Scoped Spectral Memory*, 04 is *Ground-State Absoluteness*, 05 is *The Measure Deformation Bridge* and
06 is *The Substrate*. *Ramanujan's Completion Machine* is in [`ramanujans-completion-machine`](https://github.com/johnzfitch/ramanujans-completion-machine).
The entries follow 02p, and then the other papers. The operators are on `L²([a, b], dt)`, `[a, b] = [log ε, log Y]`, `L = b - a`, for every `k > 0`:
`T_PT` has the kernel `(2cosh((t-s)/2))^{-k}`, and `T_α ≅ D_α T_PT D_α`, `D_α = e^{-αt/2}`, has the kernel
`e^{-αt/2} (2cosh((t-s)/2))^{-k} e^{-αs/2}`; `T_1 ≅ T_K`. (Paper 05, Definitions 2.1 and 4.1; paper 01b,
Definitions 6.1 and 6.2.)

```lean
-- Operator.lean
def SqKer (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) : Prop := MemLp (uncurry K) 2 (μ.prod μ)

noncomputable def intOp (μ : Measure ℝ) [SFinite μ] (K : ℝ → ℝ → ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  if hK : SqKer μ K then
    LinearMap.mkContinuous
      { toFun := fun f => (hK.memLp_apply (Lp.memLp f)).toLp _
        map_add' := fun f g => by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [hK.memLp_right] with t ht
          rw [Pi.add_apply, ← integral_add (integrable_mul_of_sq ht (Lp.memLp f))
            (integrable_mul_of_sq ht (Lp.memLp g))]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with s hs
          rw [hs, Pi.add_apply, mul_add]
        map_smul' := fun c f => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ (Eventually.of_forall fun t => ?_)
          rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with s hs
          rw [hs, Pi.smul_apply, smul_eq_mul]; ring }
      (Real.sqrt (∫ t, ∫ s, K t s ^ 2 ∂μ ∂μ)) fun f => by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun t => integral_nonneg fun s => sq_nonneg _)]
        change ‖(hK.memLp_apply (Lp.memLp f)).toLp _‖ ^ 2 ≤ _
        rw [norm_sq_toLp, norm_sq_eq_integral, ← integral_mul_const]
        exact integral_mono_ae (hK.memLp_apply (Lp.memLp f)).integrable_sq
          (hK.integrable_row.mul_const _) (hK.apply_sq_le (Lp.memLp f))
  else 0

-- assumes [MeasureTheory.SFinite μ]
theorem intOp_ae (hK : SqKer μ K) (f : Lp ℝ 2 μ) :
    intOp μ K f =ᵐ[μ] fun t => ∫ s, K t s * f s ∂μ
```

```lean
-- Kernel.lean
noncomputable def ptKer (k t s : ℝ) : ℝ := (2 * Real.cosh ((t - s) / 2)) ^ (-k)

noncomputable def aKer (k α t s : ℝ) : ℝ :=
  Real.exp (-α * t / 2) * ptKer k t s * Real.exp (-α * s / 2)

noncomputable abbrev lebI (a b : ℝ) : Measure ℝ := volume.restrict (Set.Ioc a b)

noncomputable def Top (k α a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) :=
  intOp (lebI a b) (aKer k α)

theorem Top_ae (f : Lp ℝ 2 (lebI a b)) :
    Top k α a b f =ᵐ[lebI a b] fun t => ∫ s in Set.Ioc a b, aKer k α t s * f s
```

## The eigenvalues `σ_n`, the eigenfunctions `ψ_n` and the fidelities `F_n`

`σ_0 ≥ σ_1 ≥ ⋯` are the eigenvalues with multiplicity, `ψ_n` orthonormal eigenfunctions, and
`F_n = σ_n/(σ_n + λ)`. `EigenSeq` says what a complete list is. `sigma` and `psi` are one such list for
`T_α`. The list `sigma` is unique, it contains every eigenvalue, and the `ψ_n` are a Hilbert basis.
`psiFun` is the continuous function in the class of `ψ_n`.

```lean
-- Spectral.lean
structure EigenSeq (T : H →L[ℝ] H) (σ : ℕ → ℝ) (ψ : ℕ → H) : Prop where
  orth : Orthonormal ℝ ψ
  eig : ∀ n, T (ψ n) = σ n • ψ n
  anti : Antitone σ
  pos : ∀ n, 0 < σ n
  norm_le : ∀ n u, (∀ i < n, ⟪ψ i, u⟫_ℝ = 0) → ‖T u‖ ≤ σ n * ‖u‖
```

```lean
-- Kernel.lean
noncomputable def sigma (k α a b : ℝ) : ℕ → ℝ :=
  if h : 0 < k ∧ a < b then (exists_eigenSeq_Top h.1 h.2 α).choose else 0

noncomputable def psi (k α a b : ℝ) : ℕ → Lp ℝ 2 (lebI a b) :=
  if h : 0 < k ∧ a < b then (exists_eigenSeq_Top h.1 h.2 α).choose_spec.choose else 0

theorem eigenSeq_sigma (hk : 0 < k) (hab : a < b) (α : ℝ) :
    EigenSeq (Top k α a b) (sigma k α a b) (psi k α a b)

theorem sigma_unique (hk : 0 < k) (hab : a < b) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI a b)}
    (h : EigenSeq (Top k α a b) σ ψ) : σ = sigma k α a b

theorem eigenvalue_iff (hk : 0 < k) (hab : a < b) (α l : ℝ) :
    (∃ u ≠ 0, Top k α a b u = l • u) ↔ ∃ n, l = sigma k α a b n

theorem eigenspace_line (hk : 0 < k) (hab : a < b) {n : ℕ} {u : Lp ℝ 2 (lebI a b)}
    (h : Top k α a b u = sigma k α a b n • u) : ∃ c : ℝ, u = c • psi k α a b n

theorem sigma_tendsto_zero (hk : 0 < k) (hab : a < b) (α : ℝ) :
    Tendsto (sigma k α a b) atTop (𝓝 0)
```

```lean
-- PowerMethod.lean
noncomputable def efun (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (l : ℝ) (u : Lp ℝ 2 μ) (t : ℝ) : ℝ :=
  l⁻¹ * ∫ s, K t s * u s ∂μ
```

```lean
-- Kernel.lean
noncomputable def psiFun (k α a b : ℝ) (n : ℕ) : ℝ → ℝ :=
  efun (lebI a b) (aKer k α) (sigma k α a b n) (psi k α a b n)

lemma psi_ae (hk : 0 < k) (hab : a < b) (n : ℕ) : psi k α a b n =ᵐ[lebI a b] psiFun k α a b n

theorem psiFun_eq (hk : 0 < k) (hab : a < b) (n : ℕ) (t : ℝ) :
    ∫ s in Set.Ioc a b, aKer k α t s * psiFun k α a b n s =
      sigma k α a b n * psiFun k α a b n t

theorem psiFun_orthonormal (hk : 0 < k) (hab : a < b) (m n : ℕ) :
    ∫ s in Set.Ioc a b, psiFun k α a b m s * psiFun k α a b n s = if m = n then 1 else 0
```

```lean
-- Filter.lean
noncomputable def psiBasis (hk : 0 < k) (hab : a < b) (α : ℝ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (lebI a b)) :=
  (eigenSeq_sigma hk hab α).basis (Top_isCompact k α a b) fun _ => Top_injective hk hab

lemma psiBasis_apply (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    psiBasis hk hab α n = psi k α a b n
```

```lean
-- Kernel.lean
noncomputable def fid (σ lam : ℝ) : ℝ := σ / (σ + lam)
```

## The theorem of Gantmacher and Krein, cited in 01, 01b, 02, 02p and 05

If all minors `det K(x_i, y_j)` with increasing rows and columns of a continuous symmetric kernel on a
compact interval are positive, its eigenvalues are positive and simple, `σ_0 > σ_1 > ⋯ > 0`, and `ψ_n` has
exactly `n` zeros, all in the open interval, and changes its sign at each of them. The papers cite this
theorem. Here it is proved, for `L²` of any finite measure without atoms that charges every subinterval. In the
last theorem the kernel is continuous and symmetric on `[a, b]²` only.

```lean
-- STP.lean
def kmat (K : ℝ → ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => K (x i) (y j)

def STP (S : Set ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → StrictMono x → StrictMono y →
    0 < (kmat K x y).det
```

```lean
-- Interval.lean
structure IntervalMeasure (μ : Measure ℝ) (a b : ℝ) : Prop where
  lt : a < b
  finite : IsFiniteMeasure μ
  noAtoms : NullSingletonClass μ
  ae_mem : ∀ᵐ s ∂μ, s ∈ Icc a b
  pos : ∀ c d, a ≤ c → c < d → d ≤ b → μ (Ioo c d) ≠ 0

theorem intervalMeasure_volume {a b : ℝ} (h : a < b) :
    IntervalMeasure (volume.restrict (Ioc a b)) a b where
  lt
```

```lean
-- SignChange.lean
noncomputable def sgn (S : Finset ℝ) (t : ℝ) : ℝ := (-1) ^ #{z ∈ S | z < t}
```

```lean
-- GantmacherKrein.lean
def HasNodes (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ (S : Finset ℝ) (s' : ℝ), #S = n ∧ (∀ z ∈ S, z ∈ Set.Ioo a b ∧ f z = 0) ∧
    (s' = 1 ∨ s' = -1) ∧ ∀ t ∈ Set.Icc a b, t ∉ S → 0 < s' * sgn S t * f t

theorem HasNodes.ncard_zeros (h : HasNodes f a b n) : {t ∈ Set.Icc a b | f t = 0}.ncard = n

theorem HasNodes.zero_mem (h : HasNodes f a b n) {t : ℝ} (ht : t ∈ Set.Icc a b) (h0 : f t = 0) :
    t ∈ Set.Ioo a b

theorem HasNodes.sign_change (h : HasNodes f a b n) {z : ℝ} (hz : z ∈ Set.Icc a b) (h0 : f z = 0) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (z - ε) z, ∀ s ∈ Set.Ioo z (z + ε), f t * f s < 0

theorem HasNodes.of_zero (h : HasNodes f a b 0) :
    (∀ t ∈ Set.Icc a b, 0 < f t) ∨ ∀ t ∈ Set.Icc a b, f t < 0

theorem HasNodes.exists_neg_pos (h : HasNodes f a b n) (hn : n ≠ 0) :
    ∃ t ∈ Set.Icc a b, ∃ s ∈ Set.Icc a b, f t * f s < 0

-- assumes [MeasureTheory.SFinite μ]
theorem exists_eigenSeq_of_stp (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) :
    ∃ σ ψ, EigenSeq (intOp μ K) σ ψ

-- assumes [MeasureTheory.SFinite μ]
theorem gantmacher_krein (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
    (he : EigenSeq (intOp μ K) σ ψ) :
    StrictAnti σ ∧ ∀ n, HasNodes (efun μ K (σ n) (ψ n)) a b n

-- assumes [MeasureTheory.SFinite μ]
theorem eigenvalue_eq_of_constant_sign (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
    (he : EigenSeq (intOp μ K) σ ψ) {l : ℝ} (hl : l ≠ 0) {u : Lp ℝ 2 μ} (hu : u ≠ 0)
    (hu2 : intOp μ K u = l • u)
    (h0 : (∀ t ∈ Set.Icc a b, 0 ≤ efun μ K l u t) ∨ ∀ t ∈ Set.Icc a b, efun μ K l u t ≤ 0) :
    l = σ 0

-- assumes [MeasureTheory.SFinite μ]
theorem gantmacher_krein_on (hμ : IntervalMeasure μ a b)
    (hK : ContinuousOn (uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hs : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, K t s = K s t) (h : STP (Set.Icc a b) K) :
    (∃ σ ψ, EigenSeq (intOp μ K) σ ψ) ∧ ∀ {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ},
      EigenSeq (intOp μ K) σ ψ →
        StrictAnti σ ∧ ∀ n, HasNodes (efun μ K (σ n) (ψ n)) a b n
```

## 02p, Theorem 3.1(c) (RKHS regularity)

For every `g ∈ L²` the reconstruction `g_λ = T_PT (T_PT + λ)⁻¹ g` satisfies
`‖g_λ‖²_H = ∑_n σ_n/(σ_n + λ)² ⟨g, ψ_n⟩² ≤ ‖g‖²/4λ`, where `‖f‖²_H = ∑ σ_n⁻¹ ⟨f, ψ_n⟩²`. First for any
compact injective symmetric operator with a complete list of positive eigenvalues, then for `T_α` in the
variable `t`, then for the balanced operator, which is `T_PT` on `L²([ε, Y], y^{k-2} dy)`.

```lean
-- Filter.lean
noncomputable def filterOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  T * Ring.inverse (T + lam • (1 : H →L[ℝ] H))

theorem EigenSeq.regular [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (g : H) :
    (∀ n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n = σ n / (σ n + lam) ^ 2 * ⟪ψ n, g⟫_ℝ ^ 2) ∧
      Summable (fun n => ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n) ∧
      ∑' n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n ≤ ‖g‖ ^ 2 / (4 * lam)
```

```lean
-- Kernel.lean
theorem Top_isCompact (k α a b : ℝ) : IsCompactOperator (Top k α a b)

theorem Top_isSymmetric (k α a b : ℝ) : (Top k α a b).IsSymmetric
```

```lean
-- Balanced.lean
theorem opB_compact (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    IsCompactOperator (opB k ε Y) ∧ (opB k ε Y).IsSymmetric ∧
      ∀ u, u ≠ 0 → 0 < ⟪opB k ε Y u, u⟫_ℝ
```

```lean
-- Truncation.lean
theorem Top_regular (hk : 0 < k) (hab : a < b) (α : ℝ) (hl : 0 < lam) (g : Lp ℝ 2 (lebI a b)) :
    HasSum (fun n => ⟪psi k α a b n, filterOp (Top k α a b) lam g⟫_ℝ ^ 2 / sigma k α a b n)
        (∑' n, sigma k α a b n / (sigma k α a b n + lam) ^ 2 * ⟪psi k α a b n, g⟫_ℝ ^ 2) ∧
      ∑' n, sigma k α a b n / (sigma k α a b n + lam) ^ 2 * ⟪psi k α a b n, g⟫_ℝ ^ 2 ≤
        ‖g‖ ^ 2 / (4 * lam)

theorem opB_regular (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opB k ε Y) σ ψ) (hl : 0 < lam)
    (g : Lp ℝ 2 (measK k ε Y)) :
    HasSum (fun n => ⟪ψ n, filterOp (opB k ε Y) lam g⟫_ℝ ^ 2 / σ n)
        (∑' n, σ n / (σ n + lam) ^ 2 * ⟪ψ n, g⟫_ℝ ^ 2) ∧
      ∑' n, σ n / (σ n + lam) ^ 2 * ⟪ψ n, g⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 / (4 * lam)
```

## 01, Theorem 5.9: the reconstruction with the filter `T (T + λ)⁻¹` is optimal

The paper calls `g_λ = T (T + λ)⁻¹ g` the RKHS-optimal (Tikhonov) reconstruction. In Lean: for every `f` in the
reproducing kernel space `‖f - g‖² + λ‖f‖²_H = ‖g_λ - g‖² + λ‖g_λ‖²_H + ‖f - g_λ‖² + λ‖f - g_λ‖²_H`, so `g_λ` is the
only minimizer of `‖f - g‖² + λ‖f‖²_H`.

```lean
-- Truncation.lean
theorem EigenSeq.tikhonov_identity [CompleteSpace H] (h : EigenSeq T σ ψ)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam)
    (g : H) {f : H} (hf : Summable fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) :
    Summable (fun n => ⟪ψ n, f - filterOp T lam g⟫_ℝ ^ 2 / σ n) ∧
    ‖f - g‖ ^ 2 + lam * ∑' n, ⟪ψ n, f⟫_ℝ ^ 2 / σ n =
      ‖filterOp T lam g - g‖ ^ 2 + lam * ∑' n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n +
      (‖f - filterOp T lam g‖ ^ 2 + lam * ∑' n, ⟪ψ n, f - filterOp T lam g⟫_ℝ ^ 2 / σ n)

theorem EigenSeq.tikhonov [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (g : H) {f : H}
    (hf : Summable fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n) (hne : f ≠ filterOp T lam g) :
    ‖filterOp T lam g - g‖ ^ 2 + lam * ∑' n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n <
      ‖f - g‖ ^ 2 + lam * ∑' n, ⟪ψ n, f⟫_ℝ ^ 2 / σ n
```

## 02p, Theorem 4.1 (Fidelity hierarchy), Step 2: strict total positivity

`det[(y_i + y'_j)^{-k}] = Γ(k)^{-m} ∫_{0<s_1<⋯<s_m} det[e^{-y_i s_l}] det[e^{-y'_j s_l}] ∏ s_l^{k-1} ds > 0` for
`y_1 < ⋯ < y_m` and `y'_1 < ⋯ < y'_m`, by Andréief's identity, because both determinants have the sign
`(-1)^{m(m-1)/2}`. Positive factors do not change the sign of a minor, so the kernels of all `T_α` are strictly
totally positive.
(Also paper 01, Appendix C.1; paper 01b, Theorem 5.13(b); paper 05, Theorem 4.2(i).)

```lean
-- STP.lean
theorem andreief [SigmaFinite ν] (f g : Fin n → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun s => f i s * g j s) ν) :
    Integrable (fun s : Fin n → ℝ => (Matrix.of fun i l => f i (s l)).det *
        (Matrix.of fun j l => g j (s l)).det) (Measure.pi fun _ => ν) ∧
      ∫ s : Fin n → ℝ, (Matrix.of fun i l => f i (s l)).det * (Matrix.of fun j l => g j (s l)).det
        ∂(Measure.pi fun _ => ν) =
      (n.factorial : ℝ) * (Matrix.of fun i j => ∫ s, f i s * g j s ∂ν).det
```

```lean
-- Determinants.lean
-- assumes [MeasureTheory.SigmaFinite ν]
theorem andreief_strictMono [NullSingletonClass ν] (f g : Fin n → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun s => f i s * g j s) ν) :
    (Matrix.of fun i j => ∫ s, f i s * g j s ∂ν).det =
      ∫ s : Fin n → ℝ in {s | StrictMono s}, (Matrix.of fun i l => f i (s l)).det *
        (Matrix.of fun j l => g j (s l)).det ∂(Measure.pi fun _ => ν)

theorem exp_det_sign {m : ℕ} {y s : Fin m → ℝ} (hy : StrictMono y) (hs : StrictMono s) :
    0 < (-1) ^ (m * (m - 1) / 2) * (Matrix.of fun i l => Real.exp (-(y i * s l))).det

theorem det_eichler_eq {k : ℝ} (hk : 0 < k) {m : ℕ} {y y' : Fin m → ℝ} (hy : ∀ i, 0 < y i)
    (hy' : ∀ i, 0 < y' i) :
    (Matrix.of fun i j => (y i + y' j) ^ (-k)).det = (Real.Gamma k ^ m)⁻¹ *
      ∫ s : Fin m → ℝ in {s | (∀ l, 0 < s l) ∧ StrictMono s},
        (Matrix.of fun i l => Real.exp (-(y i * s l))).det *
          (Matrix.of fun j l => Real.exp (-(y' j * s l))).det * ∏ l, s l ^ (k - 1)
```

```lean
-- STP.lean
theorem stp_eichler {k : ℝ} (hk : 0 < k) : STP (Ioi 0) fun y y' => (y + y') ^ (-k)
```

```lean
-- Kernel.lean
theorem stp_aKer {k : ℝ} (hk : 0 < k) (α : ℝ) : STP Set.univ (aKer k α)

theorem stp_ptKer {k : ℝ} (hk : 0 < k) : STP Set.univ (ptKer k)
```

## 02p, Theorem 4.1; 02, Theorem A.3; 01, Theorem 5.9(b); 01b, Theorem 5.13(b); 03, Theorem 3.1(a)

`σ_0 > σ_1 > ⋯ > 0`, `ψ_n` has exactly `n` zeros, each a sign change, and `F_0 > F_1 > F_2 > ⋯` for every
`λ > 0`. First for `T_α` on `L²([a, b], dt)` (`α = 0` is `T_PT`), then for `T_K` on `L²([ε, Y], y^{k-2} dy)`.

```lean
-- Kernel.lean
lemma sigma_pos (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) : 0 < sigma k α a b n

theorem sigma_strictAnti (hk : 0 < k) (hab : a < b) (α : ℝ) : StrictAnti (sigma k α a b)

theorem psiFun_hasNodes (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    HasNodes (psiFun k α a b n) a b n

theorem psiFun_ncard_zeros (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    {t ∈ Set.Icc a b | psiFun k α a b n t = 0}.ncard = n

theorem fid_lt_fid {σ σ' lam : ℝ} (hl : 0 < lam) (hσ : 0 ≤ σ) (h : σ < σ') :
    fid σ lam < fid σ' lam

theorem fidelity_hierarchy (hk : 0 < k) (hab : a < b) (α : ℝ) {lam : ℝ} (hl : 0 < lam) :
    StrictAnti fun n => fid (sigma k α a b n) lam
```

```lean
-- Spaces.lean
noncomputable def measK (k ε Y : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc ε Y)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

noncomputable def kerK (k y y' : ℝ) : ℝ := (y + y') ^ (-k)

noncomputable def opK (k ε Y : ℝ) [SFinite (measK k ε Y)] :
    Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y) := intOp (measK k ε Y) (kerK k)

theorem opK_ae (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) (f : Lp ℝ 2 (measK k ε Y)) :
    opK k ε Y f =ᵐ[measK k ε Y] fun y => ∫ y', (y + y') ^ (-k) * f y' ∂(measK k ε Y)

theorem opK_unitary (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      ∀ f, U (opK k ε Y f) = Top k 1 (Real.log ε) (Real.log Y) (U f)

theorem exists_eigenSeq_opK (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ ψ, EigenSeq (opK k ε Y) (sigma k 1 (Real.log ε) (Real.log Y)) ψ

theorem opK_hierarchy (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opK k ε Y) σ ψ) :
    σ = sigma k 1 (Real.log ε) (Real.log Y) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ n, HasNodes (efun (measK k ε Y) (kerK k) (σ n) (ψ n)) ε Y n) ∧
      ∀ lam, 0 < lam → StrictAnti fun n => fid (σ n) lam
```

## 02p, Theorem 4.1, Step 1, and Remark 4.2; 01, Theorem 5.9(a) and (27)

The filter `T (T + λ)⁻¹` multiplies the mode `n` by `F_n`. The fidelity of a unit vector `φ` is
`F(φ) = ∑_j F_j ⟨φ, ψ_j⟩²`. `σ_0` is simple, `ψ_0` has one sign on `[a, b]`, and `F(φ) < F_0` unless
`φ = ±ψ_0`.

```lean
-- Filter.lean
theorem EigenSeq.isUnit_add [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) : IsUnit (T + lam • (1 : H →L[ℝ] H))

theorem EigenSeq.filterOp_apply [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) (n : ℕ) :
    filterOp T lam (ψ n) = fid (σ n) lam • ψ n

noncomputable def fidelity (σ : ℕ → ℝ) (ψ : ℕ → H) (lam : ℝ) (φ : H) : ℝ :=
  ∑' n, fid (σ n) lam * ⟪ψ n, φ⟫_ℝ ^ 2

theorem EigenSeq.fidelity_eq [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (φ : H) :
    fidelity σ ψ lam φ = ⟪filterOp T lam φ, φ⟫_ℝ

theorem EigenSeq.fidelity_mode (h : EigenSeq T σ ψ) (n : ℕ) :
    fidelity σ ψ lam (ψ n) = fid (σ n) lam

theorem EigenSeq.fidelity_le [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) {φ : H} (hφ : ‖φ‖ = 1) :
    fidelity σ ψ lam φ ≤ fid (σ 0) lam

theorem EigenSeq.fidelity_eq_iff [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (h01 : σ 1 < σ 0) {φ : H}
    (hφ : ‖φ‖ = 1) : fidelity σ ψ lam φ = fid (σ 0) lam ↔ φ = ψ 0 ∨ φ = -ψ 0
```

```lean
-- Kernel.lean
theorem psiFun_zero_sign (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (∀ t ∈ Set.Icc a b, 0 < psiFun k α a b 0 t) ∨ ∀ t ∈ Set.Icc a b, psiFun k α a b 0 t < 0
```

```lean
-- Filter.lean
theorem fidelity_lt_top (hk : 0 < k) (hab : a < b) (α : ℝ) (hl : 0 < lam)
    {φ : Lp ℝ 2 (lebI a b)} (hφ : ‖φ‖ = 1) (h1 : φ ≠ psi k α a b 0) (h2 : φ ≠ -psi k α a b 0) :
    fidelity (sigma k α a b) (psi k α a b) lam φ < fid (sigma k α a b 0) lam
```

## 02p, Theorem 5.1(c), second half

For `ĝ` in the reproducing kernel space of `T_PT`, that is `‖ĝ‖²_H = ∑ σ_n⁻¹ ⟨ĝ, ψ_n⟩² < ∞`, truncation in the
eigenbasis `{ψ_n}` leaves a tail `∑_{n ≥ r} ⟨ĝ, ψ_n⟩² ≤ σ_r ‖ĝ‖²_H`, which decays exponentially. The same holds for
`T_K` with its own eigenbasis and space.

```lean
-- Filter.lean
theorem EigenSeq.tail_le (h : EigenSeq T σ ψ) {g : H}
    (hg : Summable fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) (r : ℕ) :
    Summable (fun n => ⟪ψ (n + r), g⟫_ℝ ^ 2) ∧
      ∑' n, ⟪ψ (n + r), g⟫_ℝ ^ 2 ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n
```

```lean
-- Decay.lean
theorem sigma_geometric (hk : 0 < k) (hab : a < b) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, sigma k α a b n ≤ C * q ^ n

theorem sigma_le_geometric (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, sigma k α a b n ≤ C * q ^ n
```

```lean
-- Truncation.lean
noncomputable def trunc (ψ : ℕ → H) (r : ℕ) (g : H) : H := ∑ n ∈ range r, ⟪ψ n, g⟫_ℝ • ψ n

theorem EigenSeq.norm_sub_trunc_sq [CompleteSpace H] (h : EigenSeq T σ ψ)
    (hc : IsCompactOperator T) (hi : ∀ u, T u = 0 → u = 0) (r : ℕ) (g : H) :
    ‖g - trunc ψ r g‖ ^ 2 = ∑' n, ⟪ψ (n + r), g⟫_ℝ ^ 2

theorem EigenSeq.norm_sub_trunc_le [CompleteSpace H] (h : EigenSeq T σ ψ)
    (hc : IsCompactOperator T) (hi : ∀ u, T u = 0 → u = 0) {g : H}
    (hg : Summable fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) (r : ℕ) :
    ‖g - trunc ψ r g‖ ^ 2 ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n

theorem Top_trunc_le (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ g : Lp ℝ 2 (lebI a b),
      Summable (fun n => ⟪psi k α a b n, g⟫_ℝ ^ 2 / sigma k α a b n) → ∀ r,
        ‖g - trunc (psi k α a b) r g‖ ^ 2 ≤
            sigma k α a b r * ∑' n, ⟪psi k α a b n, g⟫_ℝ ^ 2 / sigma k α a b n ∧
          sigma k α a b r ≤ C * q ^ r

theorem opB_trunc_le (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)},
      EigenSeq (opB k ε Y) σ ψ → ∀ g, Summable (fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) → ∀ r,
        ‖g - trunc ψ r g‖ ^ 2 ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n ∧ σ r ≤ C * q ^ r

theorem opK_trunc_le (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measK k ε Y)},
      EigenSeq (opK k ε Y) σ ψ → ∀ g, Summable (fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) → ∀ r,
        ‖g - trunc ψ r g‖ ^ 2 ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n ∧ σ r ≤ C * q ^ r
```

```lean
-- Spaces.lean
theorem opK_compact (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    IsCompactOperator (opK k ε Y) ∧ (opK k ε Y).IsSymmetric ∧
      ∀ u, u ≠ 0 → 0 < ⟪opK k ε Y u, u⟫_ℝ
```

## 02p, Remark 5.2, first paragraph; 05, Proposition 6.3, first sentence (Galerkin)

The truncated Wiener filter is the Galerkin solution for the form `a(u, v) = ⟨T u, v⟩ + λ⟨u, v⟩` with right-hand
side `⟨T ĝ, v⟩` over `V_r = span{ψ_0, …, ψ_{r-1}}`: it multiplies mode `n` by `σ_n/(σ_n + λ)`. In 02p `T` is `T_PT`, in
05 it is `T_K`.

```lean
-- Truncation.lean
theorem EigenSeq.trunc_filterOp [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) (g : H) (r : ℕ) :
    trunc ψ r (filterOp T lam g) = ∑ n ∈ range r, (fid (σ n) lam * ⟪ψ n, g⟫_ℝ) • ψ n

theorem EigenSeq.galerkin [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) (g : H) (r : ℕ) :
    trunc ψ r (filterOp T lam g) ∈ Submodule.span ℝ (ψ '' Set.Iio r) ∧
      ∀ u ∈ Submodule.span ℝ (ψ '' Set.Iio r),
        (∀ v ∈ Submodule.span ℝ (ψ '' Set.Iio r),
          ⟪T u, v⟫_ℝ + lam * ⟪u, v⟫_ℝ = ⟪T g, v⟫_ℝ) ↔ u = trunc ψ r (filterOp T lam g)
```

## 02p, Proposition 7.1 (`T_K ≠ L_k⁻¹`); 02, Remark A.7

The proof: `L_k` has the eigenvalue `0`, while `T_K` is injective. The second half is here, for `T_K` and for
all `T_α`. The first half is in the library `RecencyOperator`. The products `σ_n λ_n`, which would be constant for
a Green's function, tend to `0` (02) and decay exponentially, for the eigenvalues and for the symbol values
(02p, Section 7.1).

```lean
-- Kernel.lean
theorem Top_injective (hk : 0 < k) (hab : a < b) {u : Lp ℝ 2 (lebI a b)}
    (h : Top k α a b u = 0) : u = 0
```

```lean
-- Spaces.lean
theorem opK_injective (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) : Injective (opK k ε Y)
```

```lean
-- Decay.lean
theorem sigma_mul_tendsto_zero (hk : 0 < k) (hab : a < b) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ => sigma k α a b n * ((k - 1) ^ 2 / 4 + n ^ 2 * Real.pi ^ 2 / (b - a) ^ 2))
      atTop (𝓝 0)

theorem sigma_mul_le_geometric (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      sigma k α a b n * ((k - 1) ^ 2 / 4 + n ^ 2 * (Real.pi ^ 2 / (b - a) ^ 2)) ≤ C * q ^ n
```

```lean
-- Symbol.lean
theorem symb_le_two_rpow {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    symb k ξ ≤ 2 ^ (k / 2 - |ξ|) * symb k 0
```

```lean
-- Decay.lean
theorem symb_mul_le_geometric (hk : 0 < k) {L : ℝ} (hL : 0 < L) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      symb k (n * Real.pi / L) * ((k - 1) ^ 2 / 4 + n ^ 2 * (Real.pi ^ 2 / L ^ 2)) ≤
        C * q ^ n
```

## 02p, Proposition 7.3, the symbol; 02, Theorem A.6(a); 01, Proposition 5.13; 01b, Proposition 5.17

`σ̂(ξ) = ∫_ℝ (2cosh(u/2))^{-k} e^{-iξu} du = B(k/2 - iξ, k/2 + iξ) = |Γ(k/2 + iξ)|²/Γ(k)`, and
`σ̂(0) = Γ(k/2)²/Γ(k)`. The functional calculus on the whole line is not part of this library.

```lean
-- Symbol.lean
noncomputable def symb (k ξ : ℝ) : ℝ := ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k

noncomputable def ptFun (k u : ℝ) : ℝ := (2 * Real.cosh (u / 2)) ^ (-k)

lemma ptKer_eq_ptFun (k t s : ℝ) : ptKer k t s = ptFun k (t - s)

theorem integral_ptFun_exp_eq_beta (k ξ : ℝ) :
    ∫ t : ℝ, (ptFun k t : ℂ) * exp (-(ξ * t) * I) =
      betaIntegral (k / 2 - ξ * I) (k / 2 + ξ * I)

theorem integral_ptFun_exp {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    ∫ u : ℝ, (ptFun k u : ℂ) * exp (-(ξ * u) * I) = (symb k ξ : ℂ)

theorem integral_ptFun {k : ℝ} (hk : 0 < k) : ∫ u, ptFun k u = symb k 0

theorem symb_zero (k : ℝ) : symb k 0 = Real.Gamma (k / 2) ^ 2 / Real.Gamma k

lemma symb_pos {k : ℝ} (hk : 0 < k) (ξ : ℝ) : 0 < symb k ξ

theorem symb_neg (k ξ : ℝ) : symb k (-ξ) = symb k ξ
```

## 02p, after Proposition 7.3; 01, Theorem 5.9 and Proposition 5.13: the balanced kernel

In the coordinate `y`, `T_PT` has the kernel `(yy')^{1/2} (y + y')^{-k}` on `L²(dμ_k)`. The unitary map
`(U f)(t) = e^{(k-1)t/2} f(e^t)` carries it to `T_PT`, and it carries `T_K` to the operator with the kernel
`e^{-(t+s)/2} (2cosh((t-s)/2))^{-k}`.

```lean
-- Balanced.lean
noncomputable def kerB (k y y' : ℝ) : ℝ := (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k)

noncomputable def opB (k ε Y : ℝ) : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y) :=
  intOp (measK k ε Y) (kerB k)

theorem opB_ae (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) (f : Lp ℝ 2 (measK k ε Y)) :
    opB k ε Y f =ᵐ[measK k ε Y]
      fun y => ∫ y', (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * f y' ∂(measK k ε Y)

theorem opB_unitary (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      (∀ f, U (opB k ε Y f) = Top k 0 (Real.log ε) (Real.log Y) (U f)) ∧
      ∀ f, U (opK k ε Y f) = Top k 1 (Real.log ε) (Real.log Y) (U f)

theorem opB_hierarchy (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opB k ε Y) σ ψ) :
    σ = sigma k 0 (Real.log ε) (Real.log Y) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ n, HasNodes (efun (measK k ε Y) (kerB k) (σ n) (ψ n)) ε Y n) ∧
      ∀ lam, 0 < lam → StrictAnti fun n => fid (σ n) lam
```

## 02p, Remark 7.4; 05, Corollary 4.3; 01b, Corollary 6.4; 02, Remark 6.2

`T_K ≅ D T_PT D` with `D = e^{-t/2}`. With `Y = 1` the fidelities of `T_PT` are lower bounds for those of `T_K` at
the same `λ`. In Lean `Y ≤ 1` is enough, and the inequality is strict. For `ε ≥ 1` the inequality is
reversed.

```lean
-- Spaces.lean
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
    mulD α a b f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t

theorem Top_factor (k α β a b : ℝ) :
    Top k (α + β) a b = mulD β a b ∘L Top k α a b ∘L mulD β a b

theorem fid_pt_lt_fid_K (hk : 0 < k) (hab : a < b) (hb : b ≤ 0) (hl : 0 < lam) (n : ℕ) :
    fid (sigma k 0 a b n) lam < fid (sigma k 1 a b n) lam
```

```lean
-- Balanced.lean
theorem sigma_lt_sigma_of_alpha' (hk : 0 < k) (hab : a < b) (ha : 0 ≤ a) {α β : ℝ} (h : α < β)
    (n : ℕ) : sigma k β a b n < sigma k α a b n
```

## 02p, Lemma 7.5 (Strict monotonicity); 02, Theorem A.6(a); 06, formula (11)

`σ̂(ξ) = |Γ(k/2 + iξ)|²/Γ(k)` is strictly decreasing for `ξ > 0`, and in `|ξ|`.

```lean
-- Symbol.lean
theorem norm_Gamma_lt {x ξ η : ℝ} (hx : 0 < x) (h : |ξ| < |η|) :
    ‖Gamma (x + η * I)‖ < ‖Gamma (x + ξ * I)‖

theorem symb_lt_symb {k ξ η : ℝ} (hk : 0 < k) (h : |ξ| < |η|) : symb k η < symb k ξ

theorem symb_strictAntiOn {k : ℝ} (hk : 0 < k) : StrictAntiOn (symb k) (Set.Ici 0)

theorem symb_le_zero {k : ℝ} (hk : 0 < k) (ξ : ℝ) : symb k ξ ≤ symb k 0
```

## 02p, Theorem 7.6(b), the parity of the eigenfunctions

The kernel of `T_PT` is unchanged by reflection in the midpoint, and each of its eigenfunctions is even or odd
about the midpoint. In Lean the parity is that of `n`. This is the step of the proof about `T_PT`; that `T_PT`
does not commute with `L_k` is `opB_not_commute` in the library `ShadowTokens`.

```lean
-- Spaces.lean
theorem psiFun_reflect (hk : 0 < k) (hab : a < b) (n : ℕ) (t : ℝ) :
    psiFun k 0 a b n (a + b - t) = (-1) ^ n * psiFun k 0 a b n t
```

## 02p, Theorem 7.6(i); 01, Theorem 5.9(c); 01b, Theorem 5.13(c): the eigenvalues as functions of `L`

`σ_n` depends on the interval only through `L`. It is continuous and strictly increasing in `L`, it is below
`σ̂(0)`, it tends to `0` as `L → 0` and to `σ̂(0)` as `L → ∞`.

```lean
-- Compare.lean
theorem sigma_zero_eq (hk : 0 < k) (hab : a < b) (n : ℕ) :
    sigma k 0 a b n = sigma k 0 0 (b - a) n

theorem sigma_lt_of_length (hk : 0 < k) {a' b' : ℝ} (hab : a < b) (h : b - a < b' - a') (n : ℕ) :
    sigma k 0 a b n < sigma k 0 a' b' n
```

```lean
-- Limits.lean
theorem sigma_lt_symb (hk : 0 < k) (hab : a < b) (n : ℕ) : sigma k 0 a b n < symb k 0

theorem sigma_le_length (hk : 0 < k) (hab : a < b) (n : ℕ) :
    sigma k 0 a b n ≤ 2 ^ (-k) * (b - a)

theorem sigma_tendsto_zero_length (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => sigma k 0 0 L n) (𝓝[>] 0) (𝓝 0)

theorem sigma_ge (hk : 0 < k) (hab : a < b) (n : ℕ) :
    symb k 0 - 16 * (n + 1) / (k ^ 2 * (b - a)) ≤ sigma k 0 a b n

theorem sigma_tendsto_symb (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => sigma k 0 0 L n) atTop (𝓝 (symb k 0))
```

```lean
-- Thresholds.lean
theorem sigma_continuousAt (hk : 0 < k) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ContinuousAt (fun L => sigma k 0 0 L n) L

theorem sigma_strictMonoOn (hk : 0 < k) (n : ℕ) :
    StrictMonoOn (fun L => sigma k 0 0 L n) (Set.Ioi 0)
```

## 02p, Theorem 7.6(ii); 02, Theorem A.6(b): geometric decay

If `ρ > 1` and `β = (ρ - ρ⁻¹)L/4 < π`, then `σ_n ≤ (2L/(ρ-1)) (2cos(β/2))^{-k} ρ^{1-n}` for `n ≥ 1`. The first
theorem is the bound for Chebyshev expansions that the paper cites. The last one is for `T_α` with `α ≥ 0`.

```lean
-- Chebyshev.lean
theorem hasSum_chebyshev (hρ : 1 < ρ)
    (hd : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ F ((w + w⁻¹) / 2))
    (hM : ∀ w : ℂ, ‖w‖ = ρ → ‖F ((w + w⁻¹) / 2)‖ ≤ M) :
    ∃ c : ℕ → ℂ, (∀ j, ‖c j‖ ≤ M * ρ⁻¹ ^ j) ∧ ∀ θ : ℝ,
      HasSum (fun j : ℕ => 2 * c j * Complex.cos (j * θ)) (F (Complex.cos θ) + c 0)

theorem exists_chebyshev_approx (hρ : 1 < ρ)
    (hd : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ F ((w + w⁻¹) / 2))
    (hM : ∀ w : ℂ, ‖w‖ = ρ → ‖F ((w + w⁻¹) / 2)‖ ≤ M) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F x = f x) {n : ℕ} (hn : n ≠ 0) :
    ∃ c : ℕ → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - ∑ j ∈ range n, c j * (Polynomial.Chebyshev.T ℝ j).eval x| ≤
        2 * M * ρ * ρ⁻¹ ^ n / (ρ - 1)
```

```lean
-- Decay.lean
theorem ptKer_approx (hk : 0 < k) (hab : a < b) (hρ : 1 < ρ)
    (hβ : (ρ - ρ⁻¹) * (b - a) / 4 < Real.pi) (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∃ c : ℕ → ℝ, ∀ t ∈ Set.Icc a b, |ptKer k t s - ∑ j ∈ range n, c j *
      (Polynomial.Chebyshev.T ℝ j).eval ((2 * t - a - b) / (b - a))| ≤
        2 * (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k) * ρ * ρ⁻¹ ^ n / (ρ - 1)

theorem sigma_decay (hk : 0 < k) (hab : a < b) (hρ : 1 < ρ)
    (hβ : (ρ - ρ⁻¹) * (b - a) / 4 < Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    sigma k 0 a b n ≤ 2 * (b - a) / (ρ - 1) *
      (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k) * ρ ^ (1 - n : ℤ)

theorem sigma_alpha_decay (hk : 0 < k) (hab : a < b) {α : ℝ} (hα : 0 ≤ α) (hρ : 1 < ρ)
    (hβ : (ρ - ρ⁻¹) * (b - a) / 4 < Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    sigma k α a b n ≤ Real.exp (-α * a) * (2 * (b - a) / (ρ - 1) *
      (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k) * ρ ^ (1 - n : ℤ))
```

## 01, Theorem 5.9(c); 01b, Theorem 5.13(c) and Corollary 5.15; 01, Corollary 5.11: the thresholds

For `0 < λ < σ̂(0)`, `L*_n(λ) = min {L > 0 : F_n(L, λ) ≥ 1/2}` exists, it solves `σ_n(L) = λ`, and `F_n ≥ 1/2`
exactly when `L ≥ L*_n(λ)`. `L*_0 < L*_1 < ⋯`. The number of resolved modes `#{n : F_n ≥ 1/2}` is non-decreasing
in `L` and non-increasing in `λ`. `F_0 - F_n → 0` as `L → ∞`.

```lean
-- Thresholds.lean
lemma half_le_fid {σ lam : ℝ} (hσ : 0 < σ) (hl : 0 < lam) : 1 / 2 ≤ fid σ lam ↔ lam ≤ σ

noncomputable def Lstar (k lam : ℝ) (n : ℕ) : ℝ :=
  sInf {L | 0 < L ∧ 1 / 2 ≤ fid (sigma k 0 0 L n) lam}

theorem Lstar_isLeast (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (hl2 : lam < symb k 0) (n : ℕ) :
    IsLeast {L | 0 < L ∧ 1 / 2 ≤ fid (sigma k 0 0 L n) lam} (Lstar k lam n)

theorem Lstar_spec (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (hl2 : lam < symb k 0) (n : ℕ) :
    0 < Lstar k lam n ∧ sigma k 0 0 (Lstar k lam n) n = lam ∧
      ∀ L, 0 < L → (1 / 2 ≤ fid (sigma k 0 0 L n) lam ↔ Lstar k lam n ≤ L)

theorem Lstar_strictMono (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (hl2 : lam < symb k 0) :
    StrictMono (Lstar k lam)

theorem resolved_finite (hk : 0 < k) {L lam : ℝ} (hL : 0 < L) (hl : 0 < lam) :
    {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam}.Finite

theorem resolved_ncard_mono (hk : 0 < k) {L L' lam lam' : ℝ} (hL : 0 < L) (hLL : L ≤ L')
    (hl' : 0 < lam') (hll : lam' ≤ lam) :
    {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam}.ncard ≤
      {n | 1 / 2 ≤ fid (sigma k 0 0 L' n) lam'}.ncard

theorem fid_sub_tendsto_zero (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (m n : ℕ) :
    Tendsto (fun L => fid (sigma k 0 0 L m) lam - fid (sigma k 0 0 L n) lam) atTop (𝓝 0)
```

## 01, Appendix C.1: the counting law

`#{n : σ_n(L) ≥ λ} = (ξ_λ/π) L + o(L)`, where `σ̂(ξ_λ) = λ`, `ξ_λ > 0`. Equivalently `σ_n(L) → σ̂(πx)` if
`L → ∞` and `n/L → x`. (This is also the last statement of Corollary 5.11.) The first two theorems are bounds
with an index shift `r` that does not depend on `n` or `L`.

```lean
-- Counting.lean
theorem symb_sub_le_sigma (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ r R : ℕ, 0 < R ∧ ∀ L : ℝ, (R : ℝ) ≤ L → ∀ n : ℕ,
      symb k ((n + r : ℕ) * Real.pi / L) - ε ≤ sigma k 0 0 L n

theorem sigma_le_symb_add (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ r R : ℕ, 0 < R ∧ ∀ L : ℝ, (R : ℝ) ≤ L → ∀ n : ℕ,
      sigma k 0 0 L (n + r) ≤ symb k (n * Real.pi / L) + ε

theorem sigma_tendsto_of_ratio (hk : 0 < k) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {L : ι → ℝ}
    {x : ℝ} (hL : Tendsto L l atTop) (hn : Tendsto (fun i => n i / L i) l (𝓝 x)) :
    Tendsto (fun i => sigma k 0 0 (L i) (n i)) l (𝓝 (symb k (x * Real.pi)))

theorem exists_unique_xi (hk : 0 < k) (hl : 0 < lam) (hl2 : lam < symb k 0) :
    ∃! ξ, 0 < ξ ∧ symb k ξ = lam

theorem resolved_ncard_div_tendsto (hk : 0 < k) (hl : 0 < lam) {ξ : ℝ} (hξ : 0 < ξ)
    (h : symb k ξ = lam) :
    Tendsto (fun L => ({n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam}.ncard : ℝ) / L) atTop
      (𝓝 (ξ / Real.pi))
```

## 01, Appendix C.1: the determinants of the eigenfunctions

With suitable signs of the `ψ_i`, `det[ψ_i(t_j)]_{i,j=0}^n > 0` for all `n` and `a < t_0 < ⋯ < t_n < b`. The paper
quotes this. In Lean the points can be in the closed interval.

```lean
-- Determinants.lean
-- assumes [MeasureTheory.SFinite μ]
theorem exists_sign_det_pos (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) (he : EigenSeq (intOp μ K) σ ψ) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc a b) →
        0 < (Matrix.of fun i j : Fin n => e i * efun μ K (σ i) (ψ i) (t j)).det

theorem psiFun_det_pos {k a b : ℝ} (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc a b) →
        0 < (Matrix.of fun i j : Fin n => e i * psiFun k α a b i (t j)).det
```

## 01, Theorem 5.9(c), formula (28)

`lim L*_n(λ)/n = π/ξ_λ`.

```lean
-- Counting.lean
theorem Lstar_tendsto_atTop (hk : 0 < k) (hl : 0 < lam) (hl2 : lam < symb k 0) :
    Tendsto (Lstar k lam) atTop atTop

theorem Lstar_div_tendsto (hk : 0 < k) (hl : 0 < lam) {ξ : ℝ} (hξ : 0 < ξ) (h : symb k ξ = lam) :
    Tendsto (fun n : ℕ => Lstar k lam n / n) atTop (𝓝 (Real.pi / ξ))
```

## 01, Section 8.8, item (iv), and Remark 5.14; 01b, Section 10.7, item (iv), and Remark 5.18; 05, Section 3.1; *Ramanujan's Completion Machine*, Remark 16.23: no commuting differential operator for `k ≠ 1`

For `0 < k ≠ 1` no differential operator of positive order with smooth coefficients commutes with `T_PT`; the proofs are in
Remark 5.14 of 01 and Remark 5.18 of 01b, and 05, which states it for `k > 1`, refers to 01. This holds for every `k > 0` other than `1` and every bounded interval. `T` is `Tint k a b`. The operator is `L = ∑_{j ≤ N} c_j D^j` with real coefficients `c_j` of class `C^j` on
`(a, b)`. If `L T f = T L f` for the smooth functions `f` with compact support in `(a, b)`, then all `c_j` are constant. If
this holds on a set `D` of functions that contains the test functions and that `T` maps into itself, then `L` is a
multiple of the identity. For order at most two this is known (Grabovsky and Hovsepyan, arXiv:2107.03016,
Theorem 1). The papers allow complex coefficients.
The kernel and the `ψ_n` are real, so the real and the imaginary part of such an operator have the same
property, and the Lean statement applies to both.

```lean
-- DiffOperators.lean
noncomputable def Tint (k a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in a..b, ptKer k x s * f s

noncomputable def diffOp (N : ℕ) (c : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), c j x * iteratedDeriv j f x

structure IsTest (a b : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  supp : tsupport f ⊆ Set.Ioo a b

def KerId (N : ℕ) (k a b : ℝ) (c : ℕ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
    ∑ j ∈ range (N + 1), c j x * iteratedDeriv j (ptFun k) (x - y) =
      ∑ j ∈ range (N + 1), (-1) ^ j * iteratedDeriv j (fun s => c j s * ptFun k (x - s)) y

theorem kerId_of_commute
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b))
    (h : ∀ f, IsTest a b f → ∀ x ∈ Set.Ioo a b,
      diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) : KerId N k a b c
```

```lean
-- NoCommuting.lean
noncomputable def diffOp2 (p q r f : ℝ → ℝ) (x : ℝ) : ℝ :=
  p x * deriv (deriv f) x + q x * deriv f x + r x * f x

theorem const_of_commute_two (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {p q r : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioo a b)) (hq : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (hr : ContinuousOn r (Set.Ioo a b))
    (h : ∀ f, IsTest a b f → ∀ x ∈ Set.Ioo a b,
      diffOp2 p q r (Tint k a b f) x = Tint k a b (diffOp2 p q r f) x) :
    ∃ P Q R : ℝ, ∀ x ∈ Set.Ioo a b, p x = P ∧ q x = Q ∧ r x = R

theorem no_commuting_order_two (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {p q r : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioo a b)) (hq : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (hr : ContinuousOn r (Set.Ioo a b)) {D : Set (ℝ → ℝ)} (hD : ∀ f, IsTest a b f → f ∈ D)
    (hT : ∀ f ∈ D, Tint k a b f ∈ D)
    (h : ∀ f ∈ D, ∀ x ∈ Set.Ioo a b,
      diffOp2 p q r (Tint k a b f) x = Tint k a b (diffOp2 p q r f) x) :
    ∃ R : ℝ, ∀ x ∈ Set.Ioo a b, p x = 0 ∧ q x = 0 ∧ r x = R

theorem no_commuting_order_two_smooth (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {p q r : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioo a b)) (hq : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (hr : ContinuousOn r (Set.Ioo a b))
    (h : ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ Set.Ioo a b,
      diffOp2 p q r (Tint k a b f) x = Tint k a b (diffOp2 p q r f) x) :
    ∃ R : ℝ, ∀ x ∈ Set.Ioo a b, p x = 0 ∧ q x = 0 ∧ r x = R
```

```lean
-- EndConditions.lean
theorem scalar_of_const (hk : 0 < k) (hab : a < b) {N : ℕ} {c : ℕ → ℝ → ℝ} {C : ℕ → ℝ}
    (hc : ∀ j ≤ N, ∀ x ∈ Set.Ioo a b, c j x = C j) {D : Set (ℝ → ℝ)}
    (hD : ∀ f, IsTest a b f → f ∈ D) (hT : ∀ f ∈ D, Tint k a b f ∈ D)
    (h : ∀ f ∈ D, ∀ x ∈ Set.Ioo a b,
      diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) :
    ∀ j, 1 ≤ j → j ≤ N → C j = 0
```

```lean
-- ConstantCoefficients.lean
theorem no_ode (hk : 0 < k) (hk1 : k ≠ 1) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ((Real.pi : ℂ) * Complex.I) ≠ 0 ∨ deriv f ((Real.pi : ℂ) * Complex.I) ≠ 0)
    {n : ℕ} {C : ℕ → ℂ} (hC : C n ≠ 0) {l m : ℝ} (hlm : l < m)
    (h : ∀ x ∈ Set.Ioo l m, ∑ j ∈ range (n + 1),
      C j * iteratedDeriv j (fun t : ℝ => f t * ptC k t) x = 0) : False
```

```lean
-- NoCommutingOrder.lean
theorem const_of_commute (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {c : ℕ → ℝ → ℝ}
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b))
    (h : ∀ f, IsTest a b f → ∀ x ∈ Set.Ioo a b,
      diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) :
    ∃ C : ℕ → ℝ, ∀ j ≤ N, ∀ x ∈ Set.Ioo a b, c j x = C j

theorem no_commuting (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {c : ℕ → ℝ → ℝ}
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) {D : Set (ℝ → ℝ)}
    (hD : ∀ f, IsTest a b f → f ∈ D) (hT : ∀ f ∈ D, Tint k a b f ∈ D)
    (h : ∀ f ∈ D, ∀ x ∈ Set.Ioo a b,
      diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioo a b, c 0 x = C ∧ ∀ j, 1 ≤ j → j ≤ N → c j x = 0

theorem exists_commuting_iff (hk : 0 < k) (hab : a < b) :
    (∃ (N : ℕ) (c : ℕ → ℝ → ℝ), (∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) ∧
      (∃ j, 1 ≤ j ∧ j ≤ N ∧ ∃ x ∈ Set.Ioo a b, c j x ≠ 0) ∧
      ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ Set.Ioo a b,
        diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) ↔ k = 1
```

## 01, Section 8.8, item (iv), and Remark 5.14; 05, Section 3.1: no common differential equation for the eigenfunctions of `T_PT` for `k ≠ 1`

For `0 < k ≠ 1` no differential operator of positive order has all eigenfunctions `ψ_n` of `T_PT` as eigenfunctions; the proof is
in Remark 5.14 of 01, and 05, which states it for `k > 1`, refers to it. If one operator `L = ∑_{j ≤ N} c_j D^j`, with real coefficients `c_j` of class `C^j` on `(a, b)`, satisfies
`L ψ_n = m_n ψ_n` for all eigenfunctions `ψ_n` of `T_PT`, then `L` commutes with `T_PT` on the test functions, for every
`k > 0`, and for `k ≠ 1` it is a multiple of the identity. `psiFun k 0 a b n` is `ψ_n`.

```lean
-- CommonEquation.lean
theorem commute_of_eigen (hk : 0 < k) (hab : a < b)
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) {m : ℕ → ℝ}
    (h : ∀ n, ∀ x ∈ Set.Ioo a b, diffOp N c (psiFun k 0 a b n) x = m n * psiFun k 0 a b n x)
    {f : ℝ → ℝ} (hf : IsTest a b f) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x

theorem no_common_equation (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b)
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) {m : ℕ → ℝ}
    (h : ∀ n, ∀ x ∈ Set.Ioo a b, diffOp N c (psiFun k 0 a b n) x = m n * psiFun k 0 a b n x) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioo a b, c 0 x = C ∧ ∀ j, 1 ≤ j → j ≤ N → c j x = 0

theorem common_equation_iff (hk : 0 < k) (hab : a < b) :
    (∃ (N : ℕ) (c : ℕ → ℝ → ℝ) (m : ℕ → ℝ), (∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b)) ∧
      (∃ j, 1 ≤ j ∧ j ≤ N ∧ ∃ x ∈ Set.Ioo a b, c j x ≠ 0) ∧
      ∀ n, ∀ x ∈ Set.Ioo a b, diffOp N c (psiFun k 0 a b n) x = m n * psiFun k 0 a b n x) ↔
    k = 1
```

## The same places: a commuting operator for the weighted kernel, for every `k > 0`

This is not in the papers. With `ρ(t) = cosh(b-a) - cosh(2t-a-b)` and the weight `w = ρ^{(k-1)/2}`, the operator
`(T_w f)(t) = ∫_a^b (2cosh((t-s)/2))^{-k} w(s) f(s) ds` commutes with
`𝓛 f = ρ f'' - (k+1) sinh(2t-a-b) f' - (k(k+2)/4) cosh(2t-a-b) f` on `C²([a, b])`. Every continuous eigenfunction of
`T_w` for an eigenvalue `σ ≠ 0` satisfies `𝓛 f = m f`. The eigenvalues are positive and simple, and the `n`-th eigenfunction has `n` zeros.

```lean
-- WeightedCommuting.lean
noncomputable def rho (a b t : ℝ) : ℝ := Real.cosh (b - a) - Real.cosh (2 * t - a - b)

noncomputable def wgt (k a b t : ℝ) : ℝ := rho a b t ^ ((k - 1) / 2)

noncomputable def slOp (k a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  rho a b t * deriv (deriv f) t - (k + 1) * Real.sinh (2 * t - a - b) * deriv f t -
    k * (k + 2) / 4 * Real.cosh (2 * t - a - b) * f t

noncomputable def Twgt (k a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..b, ptKer k t s * wgt k a b s * f s

theorem slOp_kernel (k a b t s : ℝ) :
    rho a b t * iteratedDeriv 2 (ptFun k) (t - s) -
        (k + 1) * Real.sinh (2 * t - a - b) * iteratedDeriv 1 (ptFun k) (t - s) -
        k * (k + 2) / 4 * Real.cosh (2 * t - a - b) * ptFun k (t - s) =
      rho a b s * iteratedDeriv 2 (ptFun k) (t - s) +
        (k + 1) * Real.sinh (2 * s - a - b) * iteratedDeriv 1 (ptFun k) (t - s) -
        k * (k + 2) / 4 * Real.cosh (2 * s - a - b) * ptFun k (t - s)

theorem slOp_commute (hk : 0 < k) (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (t : ℝ) : slOp k a b (Twgt k a b f) t = Twgt k a b (slOp k a b f) t

theorem slOp_eigen_on (hk : 0 < k) (hab : a < b) {σ : ℝ} (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ t ∈ Set.Icc a b, Twgt k a b f t = σ * f t) :
    ∃ m : ℝ, ∀ t ∈ Set.Ioo a b, slOp k a b f t = m * f t

noncomputable abbrev wMeas (k a b : ℝ) : Measure ℝ :=
  (lebI a b).withDensity fun t => ENNReal.ofReal (wgt k a b t)

theorem weighted_modes (hk : 0 < k) (hab : a < b) :
    ∃ (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (wMeas k a b)),
      EigenSeq (intOp (wMeas k a b) (ptKer k)) σ ψ ∧ StrictAnti σ ∧
      ∀ n, HasNodes (efun (wMeas k a b) (ptKer k) (σ n) (ψ n)) a b n ∧
        ∃ m : ℝ, ∀ t, slOp k a b (efun (wMeas k a b) (ptKer k) (σ n) (ψ n)) t =
          m * efun (wMeas k a b) (ptKer k) (σ n) (ψ n) t
```

## The same places: the result of Gaillac and Gautier for `k = 1`

For `k = 1` the operator `T_PT` commutes with a singular Sturm-Liouville operator, and its eigenfunctions satisfy a
differential equation. Here it is `𝓛 f = (ρ f')' - (3/4) cosh(2t-a-b) f`, `ρ(t) = cosh(b-a) - cosh(2t-a-b)`.

```lean
-- WeightedCommuting.lean
theorem slOp_one (a b : ℝ) {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ (deriv f) t) :
    slOp 1 a b f t = deriv (fun t => rho a b t * deriv f t) t -
      3 / 4 * Real.cosh (2 * t - a - b) * f t

theorem gaillac_gautier (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (t : ℝ) :
    slOp 1 a b (Tint 1 a b f) t = Tint 1 a b (slOp 1 a b f) t

theorem psiFun_slOp (hab : a < b) (n : ℕ) :
    ∃ m : ℝ, ∀ t, slOp 1 a b (psiFun 1 0 a b n) t = m * psiFun 1 0 a b n t
```

## 03, Theorem 3.1(b), (e) and Proposition 5.1(a), (b), (c)

If `r ≥ 1` modes are kept, the truncation error in the coefficient on `ψ_0` is zero. Among all unit profiles `ψ_0` is reconstructed with the largest fidelity (see 01, Theorem 5.9(a) above). The
filter has the norm `F_0`, and `F_0 < σ̂(0)/(σ̂(0) + λ) < 1` whatever the span. `F_0` is strictly decreasing in
`k` and in `λ`. If the true coefficients have mean zero and variance `τ²σ_n` and are observed with uncorrelated
errors of mean zero and variance `ν²`, then `λ* = ν²/τ²` minimizes the mean-square error of every mode, among all
multipliers.

```lean
-- Truncation.lean
theorem EigenSeq.inner_sub_trunc (h : EigenSeq T σ ψ) {n r : ℕ} (hn : n < r) (g : H) :
    ⟪ψ n, g - trunc ψ r g⟫_ℝ = 0
```

```lean
-- Filter.lean
theorem EigenSeq.norm_filterOp [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) :
    ‖filterOp T lam‖ = fid (σ 0) lam

theorem norm_filterOp_Top (hk : 0 < k) (hab : a < b) (α : ℝ) (hl : 0 < lam) :
    ‖filterOp (Top k α a b) lam‖ = fid (sigma k α a b 0) lam

theorem fid_zero_lt (hk : 0 < k) (hab : a < b) (hl : 0 < lam) (n : ℕ) :
    fid (sigma k 0 a b n) lam < fid (symb k 0) lam ∧ fid (symb k 0) lam < 1
```

```lean
-- Compare.lean
theorem sigma_zero_lt_of_weight {k k' : ℝ} (hk : 0 < k) (h : k < k') (hab : a < b) (α : ℝ) :
    sigma k' α a b 0 < sigma k α a b 0
```

```lean
-- Filter.lean
theorem fid_zero_strictAnti {k k' lam lam' : ℝ} (hk : 0 < k) (hkk : k ≤ k') (hab : a < b)
    (α : ℝ) (hl : 0 < lam) (hll : lam ≤ lam') (hne : k < k' ∨ lam < lam') :
    fid (sigma k' α a b 0) lam' < fid (sigma k α a b 0) lam
```

```lean
-- Truncation.lean
theorem wiener_optimum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c e : Ω → ℝ} {σ τ ν : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hc : MemLp c 2 P) (he : MemLp e 2 P)
    (hc0 : ∫ x, c x ∂P = 0) (he0 : ∫ x, e x ∂P = 0)
    (hcv : ProbabilityTheory.variance c P = τ ^ 2 * σ)
    (hev : ProbabilityTheory.variance e P = ν ^ 2)
    (hce : ProbabilityTheory.covariance c e P = 0) {f : ℝ} (hf : f ≠ fid σ (ν ^ 2 / τ ^ 2)) :
    ∫ x, (fid σ (ν ^ 2 / τ ^ 2) * (c x + e x) - c x) ^ 2 ∂P <
      ∫ x, (f * (c x + e x) - c x) ^ 2 ∂P
```

## 04, Theorem 2.8(d) (Bound for the kernel modes)

Let `R_n` be the coefficient of `R` on `ψ_n`, and suppose `B = ∑ R_n²/σ_n` is finite. Then `R_n² ≤ σ_n B` for every
`n ≥ 0`, and `∑_{n ≥ 1} R_n² ≤ σ_1 B`.

```lean
-- Truncation.lean
theorem EigenSeq.coeff_sq_le (h : EigenSeq T σ ψ) {R : H}
    (hR : Summable fun n => ⟪ψ n, R⟫_ℝ ^ 2 / σ n) :
    (∀ n, ⟪ψ n, R⟫_ℝ ^ 2 ≤ σ n * ∑' m, ⟪ψ m, R⟫_ℝ ^ 2 / σ m) ∧
      ∑' n, ⟪ψ (n + 1), R⟫_ℝ ^ 2 ≤ σ 1 * ∑' m, ⟪ψ m, R⟫_ℝ ^ 2 / σ m
```

## 04, Corollary 3.2(i) and (ii)

(i) `F_n ≥ 1/2` exactly when `σ_n ≥ λ`, the `σ_n` are distinct and strictly increasing in `L`. So the modes fall
below `1/2` one at a time as `λ → ∞` or `L → 0`, and the mode `0` falls last (`half_le_fid`, `sigma_strictAnti`,
`Lstar_spec` and `Lstar_strictMono` above). (ii) `ψ_0` does not change sign, and it is the only mode with this
property.

```lean
-- Kernel.lean
theorem eq_sigma_zero_of_constant_sign (hk : 0 < k) (hab : a < b) {l : ℝ}
    {u : Lp ℝ 2 (lebI a b)} (hu : u ≠ 0) (h : Top k α a b u = l • u)
    (h0 : (∀ᵐ t ∂(lebI a b), 0 ≤ u t) ∨ ∀ᵐ t ∂(lebI a b), u t ≤ 0) : l = sigma k α a b 0
```

## 05, Definition 4.1 (Deformation family); 01b, Definition 6.2

`(T_α f)(t) = ∫_a^b (2cosh((t-s)/2))^{-k} f(s) e^{-αs} ds` on `L²([a, b], e^{-αt} dt)`. `T_0 = T_PT`, and `T_1 ≅ T_K`.
Each `T_α` is self-adjoint, compact and positive.

```lean
-- Spaces.lean
noncomputable def measA (α a b : ℝ) : Measure ℝ :=
  (lebI a b).withDensity fun t => ENNReal.ofReal (Real.exp (-α * t))

noncomputable def opA (k α a b : ℝ) : Lp ℝ 2 (measA α a b) →L[ℝ] Lp ℝ 2 (measA α a b) :=
  intOp (measA α a b) (ptKer k)

theorem opA_ae (hab : a < b) (f : Lp ℝ 2 (measA α a b)) :
    opA k α a b f =ᵐ[measA α a b]
      fun t => ∫ s in Set.Ioc a b, ptKer k t s * f s * Real.exp (-α * s)

theorem opA_unitary (k α : ℝ) (hab : a < b) :
    ∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (opA k α a b f) = Top k α a b (U f)

theorem opK_unitary_opA (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (measA 1 (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[measA 1 (Real.log ε) (Real.log Y)]
        fun t => Real.exp (k * t / 2) * f (Real.exp t)) ∧
      ∀ f, U (opK k ε Y f) = opA k 1 (Real.log ε) (Real.log Y) (U f)

theorem opA_compact (hk : 0 < k) (α : ℝ) (hab : a < b) :
    IsCompactOperator (opA k α a b) ∧ (opA k α a b).IsSymmetric ∧
      ∀ u, u ≠ 0 → 0 < ⟪opA k α a b u, u⟫_ℝ
```

## 05, Theorem 4.2 (hierarchy invariance); 01b, Theorem 6.3

(i), (ii) `σ_0(α) > σ_1(α) > ⋯ > 0` and `F_0 > F_1 > ⋯`. (iii) `σ_n(α)` is strictly increasing in `α`. (iv) As
`L → ∞`, `σ_n(0) → σ̂(0)` (see above) and `σ_n(α) → ∞` for `α > 0`. In Lean (i) and (ii) are for every real `α`,
and (iii) is for `b ≤ 0`; the paper has `b = 0`.

```lean
-- Spaces.lean
theorem exists_eigenSeq_opA (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ ψ, EigenSeq (opA k α a b) (sigma k α a b) ψ

theorem opA_hierarchy (hk : 0 < k) (hab : a < b) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (measA α a b)}
    (he : EigenSeq (opA k α a b) σ ψ) :
    σ = sigma k α a b ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ n, HasNodes (efun (measA α a b) (ptKer k) (σ n) (ψ n)) a b n) ∧
      ∀ lam, 0 < lam → StrictAnti fun n => fid (σ n) lam
```

```lean
-- Compare.lean
theorem sigma_lt_sigma_of_alpha (hk : 0 < k) (hab : a < b) (hb : b ≤ 0) (h : α < β) (n : ℕ) :
    sigma k α a b n < sigma k β a b n
```

```lean
-- Limits.lean
theorem sigma_tendsto_atTop (hk : 0 < k) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Tendsto (fun L => sigma k α (-L) 0 n) atTop atTop
```

## 05, Proposition 4.4 (Midpoint factorization)

`T_α ≅ D_{α/2} T_{α/2} D_{α/2}`, and `T_{α/2} ≅ D_{α/2} T_0 D_{α/2}`.

```lean
-- Spaces.lean
theorem mulD_add (α β a b : ℝ) : mulD (α + β) a b = mulD α a b ∘L mulD β a b

theorem Top_midpoint (k α a b : ℝ) :
    Top k α a b = mulD (α / 2) a b ∘L Top k (α / 2) a b ∘L mulD (α / 2) a b ∧
    Top k (α / 2) a b = mulD (α / 2) a b ∘L Top k 0 a b ∘L mulD (α / 2) a b
```

## 05, Proposition 4.6 (Reflection symmetry); 01b, Proposition 6.5

`σ_n(T_α) = e^{αL} σ_n(T_{-α})` on `[-L, 0]`, for all `n` and all `k > 0`. The first two theorems are for general
intervals.

```lean
-- Compare.lean
theorem sigma_translate (hk : 0 < k) (hab : a < b) (α c : ℝ) (n : ℕ) :
    sigma k α (a + c) (b + c) n = Real.exp (-α * c) * sigma k α a b n

theorem sigma_reflect (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    sigma k (-α) a b n = Real.exp (α * (a + b)) * sigma k α a b n

theorem sigma_reflect' (hk : 0 < k) {L : ℝ} (hL : 0 < L) (α : ℝ) (n : ℕ) :
    sigma k α (-L) 0 n = Real.exp (α * L) * sigma k (-α) (-L) 0 n
```

## 05, Proposition 4.7 (Ground-state gap amplification); 01b, Proposition 6.6

`ρ_L(α) = σ_0(α)/σ_1(α)`. (i) `ρ_L(-α) = ρ_L(α)`. (ii) `ρ_L(0) → 1` as `L → ∞`, while for `α ≠ 0` the limit of
`ρ_L(α)` exists and exceeds `1`. So `ρ_L(α) > ρ_L(0)` once `L` is large enough. `sigma_one_lt_of_pos` is the theorem
of Jentzsch that the proof cites.

```lean
-- Ratio.lean
noncomputable def gapRatio (k α L : ℝ) : ℝ := sigma k α (-L) 0 0 / sigma k α (-L) 0 1

theorem one_lt_gapRatio (hk : 0 < k) (α : ℝ) {L : ℝ} (hL : 0 < L) : 1 < gapRatio k α L

theorem gapRatio_neg (hk : 0 < k) (α : ℝ) {L : ℝ} (hL : 0 < L) :
    gapRatio k (-α) L = gapRatio k α L

theorem gapRatio_zero_tendsto (hk : 0 < k) : Tendsto (gapRatio k 0) atTop (𝓝 1)

-- assumes [MeasureTheory.SFinite μ]
theorem sigma_one_lt_of_pos (hK : SqKer μ K) (hs : ∀ t s, K t s = K s t)
    (hpos : ∀ᵐ p ∂(μ.prod μ), 0 < K p.1 p.2) (he : EigenSeq (intOp μ K) σ ψ) : σ 1 < σ 0

theorem gapRatio_tendsto (hk : 0 < k) {α : ℝ} (hα : α ≠ 0) :
    ∃ ρ, 1 < ρ ∧ Tendsto (gapRatio k α) atTop (𝓝 ρ)

theorem gapRatio_zero_lt (hk : 0 < k) {α : ℝ} (hα : α ≠ 0) :
    ∀ᶠ L in atTop, gapRatio k 0 L < gapRatio k α L
```
