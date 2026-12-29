# Shadow Tokens: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`shadow-tokens-proofs`](https://github.com/johnzfitch/shadow-tokens-proofs). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Notation and the libraries used

The entries follow 02p, *Shadow Tokens: Mathematical Proofs*, and then 02, *Shadow KV*. The operator `L_k`
(`recencyOp`, `RecencyDom`), its eigenvalues `λ_n` (`lam`), its normalized eigenfunctions `v_n(y)` (`phi`) and the measure
`μ_k` (`muP`) are from the library `RecencyOperator`. The operators `T_PT` (`Top k 0 a b` in the variable `t`,
`opB` in the variable `y`) and `T_K` (`Top k 1 a b`, `opK`), their eigenvalues `σ_n` (`sigma`, `EigenSeq`) and the
fidelity `σ/(σ+λ)` (`fid`) are from the library `EichlerKernel`. `psiY` is the eigenfunction `ψ_n` of `T_PT` as a
function of `y`. Shadows have values in `ℝ^d`.

```lean
-- KernelModes.lean
noncomputable def psiY (k ε Y : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ (-((k - 1) / 2)) * psiFun k 0 (Real.log ε) (Real.log Y) n (Real.log y)

theorem exists_eigenSeq_psiY (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ ψ : ℕ → Lp ℝ 2 (measK k ε Y),
      EigenSeq (opB k ε Y) (sigma k 0 (Real.log ε) (Real.log Y)) ψ ∧
        ∀ n, ψ n =ᵐ[measK k ε Y] psiY k ε Y n

theorem psiY_orthonormal (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (m n : ℕ) :
    ∫ y in ε..Y, psiY k ε Y m y * psiY k ε Y n y * y ^ (k - 2) = if m = n then 1 else 0

theorem psiY_eigen (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ z in ε..Y, (y * z) ^ (1 / 2 : ℝ) * (y + z) ^ (-k) * psiY k ε Y n z * z ^ (k - 2) =
      sigma k 0 (Real.log ε) (Real.log Y) n * psiY k ε Y n y
```

## Section 1, formulas (1) and (2)

Under `t = log y`, `U f(t) = e^{(k-1)t/2} f(e^t)`: `U L_k U⁻¹ = -∂_t² + V_0`, `V_0 = (k-1)²/4`, and the
Neumann conditions become the Robin conditions `v'(a) = ((k-1)/2) v(a)`, `v'(b) = ((k-1)/2) v(b)`.

```lean
-- Modes.lean
noncomputable def V0 (k : ℝ) : ℝ := (k - 1) ^ 2 / 4

noncomputable def liouU (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := exp ((k - 1) * t / 2) * f (exp t)

theorem schrodinger_form {k : ℝ} {f f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ y in 𝓝 (exp t), HasDerivAt f (f' y) y) (hf' : DifferentiableAt ℝ f' (exp t)) :
    liouU k (recencyOp k f') t = -deriv (deriv (liouU k f)) t + V0 k * liouU k f t

theorem robin_iff_neumann {k : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' (exp t)) :
    deriv (liouU k f) t = (k - 1) / 2 * liouU k f t ↔ f' = 0
```

## Definition 1.1, formulas (3) and (4), and the norms after it

The eigenfunctions of `-∂_t² + V_0` with the conditions (2) are
`v_n(t) = cos(nπ(t-a)/L) + ((k-1)L/(2nπ)) sin(nπ(t-a)/L)` for `n ≥ 1` and `v_0(t) = e^{(k-1)(t-a)/2}`, with
eigenvalues `λ_0 = 0` and `λ_n = (k-1)²/4 + n²π²/L²`. `‖v_0‖² = (e^{(k-1)L} - 1)/(k-1)`,
`‖v_n‖² = (L/2)(1 + (k-1)²L²/(4n²π²))`. `v_n(y)` is the normalized `U⁻¹ v_n`; `v_0(y)` is constant.

```lean
-- Modes.lean
noncomputable def robinMode (k a L : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then exp ((k - 1) * (t - a) / 2) else
    cos (n * π * (t - a) / L) + (k - 1) * L / (2 * n * π) * sin (n * π * (t - a) / L)

theorem robinMode_eigen (k : ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    (∀ t, -deriv (deriv (robinMode k a (b - a) n)) t + V0 k * robinMode k a (b - a) n t =
      (if n = 0 then 0 else (k - 1) ^ 2 / 4 + n ^ 2 * π ^ 2 / (b - a) ^ 2) *
        robinMode k a (b - a) n t) ∧
      deriv (robinMode k a (b - a) n) a = (k - 1) / 2 * robinMode k a (b - a) n a ∧
      deriv (robinMode k a (b - a) n) b = (k - 1) / 2 * robinMode k a (b - a) n b

theorem recency_eigenvalues {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (l : ℝ) :
    (∃ u u', RecencyDom k ε Y u u' ∧ (∃ y ∈ Icc ε Y, u y ≠ 0) ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = l * u y) ↔
      l = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ l = (k - 1) ^ 2 / 4 + n ^ 2 * π ^ 2 / log (Y / ε) ^ 2

theorem recency_eigenfunctions {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (n : ℕ) :
    (∃ u', RecencyDom k ε Y (phi k ε Y n) u' ∧ ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recencyOp k u' y = lam k (log (Y / ε)) n * phi k ε Y n y) ∧
    ∀ u u', RecencyDom k ε Y u u' → (∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recencyOp k u' y = lam k (log (Y / ε)) n * u y) →
      ∃ c : ℝ, ∀ y ∈ Icc ε Y, u y = c * phi k ε Y n y

theorem robinMode_norms (k : ℝ) {a b : ℝ} (hab : a < b) :
    (k ≠ 1 → ∫ t in a..b, robinMode k a (b - a) 0 t ^ 2 =
      (exp ((k - 1) * (b - a)) - 1) / (k - 1)) ∧
    ∀ n : ℕ, n ≠ 0 → ∫ t in a..b, robinMode k a (b - a) n t ^ 2 =
      (b - a) / 2 * (1 + (k - 1) ^ 2 * (b - a) ^ 2 / (4 * n ^ 2 * π ^ 2))

theorem phi_eq_robinMode {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    phi k ε Y n y = y ^ (-((k - 1) / 2)) * (robinMode k (log ε) (log Y - log ε) n (log y) /
      √(∫ t in log ε..log Y, robinMode k (log ε) (log Y - log ε) n t ^ 2))

theorem phi_zero_const {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {y y' : ℝ} (hy : 0 < y)
    (hy' : 0 < y') : phi k ε Y 0 y = phi k ε Y 0 y'
```

## Section 1, the paragraph "Two ground states"

The recency-invariant mode `v_0` of `L_k` is not `ψ_0`, and on long histories the reconstruction with `T_PT` keeps `v_0` with a
smaller fidelity than `v_1`. The paper gives the length, about `8.5`, at `k = 3/2` and `λ = 0.1`; this number and the
overlap `0.935` are numerical and are not formalized.

In Lean `opB k ε Y` is `T_PT`, `ground` is `v_0`, `recMode … n` is `v_n`, and the fidelity of a unit vector `v` is
`⟨T(T+λ)⁻¹ v, v⟩ = ∑_j F_j |⟨v, ψ_j⟩|²`. The statement holds for every `k > 0` with `k ≠ 1`, every `λ > 0` and every `v_n`,
`n ≥ 1`, in place of `v_1`. The second theorem gives the limits, and the third says that on short histories the order
is the other one. For `k > 1` and `v_1` this is also `robin_crossing` in the library `ContextShadow`.

```lean
-- LongHistory.lean
noncomputable def recMode (k : ℝ) (hε : 0 < ε) (hY : ε < Y) (n : ℕ) : Lp ℝ 2 (measK k ε Y) :=
  ((RecencyOperator.isL2Basis_phi (k := k) hε hY).memLp n).toLp _

lemma recMode_zero (hε : 0 < ε) (hY : ε < Y) : recMode k hε hY 0 = ground k hε hY

noncomputable def groundForm (k : ℝ) : ℝ := ∫ u, ptFun k u * Real.exp (-(|k - 1| / 2 * |u|))

theorem ground_not_best_kept (hk : 0 < k) (hk1 : k ≠ 1) (hl : 0 < lam) {n : ℕ} (hn : n ≠ 0) :
    ∃ L₀ : ℝ, ∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y), L₀ ≤ Real.log (Y / ε) →
      ⟪filterOp (opB k ε Y) lam (ground k hε hY), ground k hε hY⟫_ℝ <
        ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ

theorem long_history_limits (hk : 0 < k) (hk1 : k ≠ 1) (hl : 0 < lam) :
    fid (groundForm k) lam < fid (symb k 0) lam ∧
      (∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y),
        ⟪filterOp (opB k ε Y) lam (ground k hε hY), ground k hε hY⟫_ℝ ≤
          fid (groundForm k) lam) ∧
      ∀ {n : ℕ}, n ≠ 0 → ∀ c < fid (symb k 0) lam, ∃ L₀ : ℝ,
        ∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y), L₀ ≤ Real.log (Y / ε) →
          c < ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ ∧
          ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ <
            fid (symb k 0) lam

theorem ground_best_kept_short (hk : 0 < k) (hl : 0 < lam) :
    ∃ L₁ > 0, ∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y), Real.log (Y / ε) ≤ L₁ → ∀ n, n ≠ 0 →
      ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ <
        ⟪filterOp (opB k ε Y) lam (ground k hε hY), ground k hε hY⟫_ℝ
```

## Remark 1.2 (Neumann cosines as test functions)

For `n ≥ 1` the normalized overlap is `|⟨v_n, φ_n⟩| = (1 + (k-1)²L²/(4n²π²))^{-1/2} = 1 - O((k-1)²L²/(n²π²))`. The
two families agree for `n ≫ (k-1)L` and separate as `L` grows at fixed `n`.

```lean
-- Modes.lean
noncomputable def neumannCos (a L : ℝ) (n : ℕ) (t : ℝ) : ℝ := cos (n * π * (t - a) / L)

noncomputable def overlap (k a b : ℝ) (n : ℕ) : ℝ :=
  (∫ t in a..b, robinMode k a (b - a) n t * neumannCos a (b - a) n t) /
    (√(∫ t in a..b, robinMode k a (b - a) n t ^ 2) * √(∫ t in a..b, neumannCos a (b - a) n t ^ 2))

theorem overlap_eq (k : ℝ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    |overlap k a b n| = (1 + (k - 1) ^ 2 * (b - a) ^ 2 / (4 * n ^ 2 * π ^ 2)) ^ (-(1 / 2) : ℝ)

theorem overlap_bounds (k : ℝ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    1 - (k - 1) ^ 2 * (b - a) ^ 2 / (8 * n ^ 2 * π ^ 2) ≤ |overlap k a b n| ∧
      |overlap k a b n| ≤ 1

theorem overlap_limits (k : ℝ) :
    (∀ {a b : ℝ}, a < b → Tendsto (fun n => |overlap k a b n|) atTop (𝓝 1)) ∧
      (k ≠ 1 → ∀ {n : ℕ}, n ≠ 0 → Tendsto (fun L => |overlap k 0 L n|) atTop (𝓝 0))
```

## Theorem 2.1 (exact accumulation)

Let `g(y) = ∑_j h_j 1_{[y_{j-1}, y_j)}(y)`. The accumulator `ĉ_n = ∑_j h_j ∫_{y_{j-1}}^{y_j} v_n(y) y^{k-2} dy`
satisfies `ĉ_n = ⟨g, v_n⟩` exactly, and the same holds with `ψ_n`, or any other bounded function, in place of
`v_n`.

```lean
-- Accumulate.lean
noncomputable def stepShadow (y : ℕ → ℝ) (h : Fin N → EuclideanSpace ℝ (Fin d)) :
    ℝ → EuclideanSpace ℝ (Fin d) := step (fun j : Fin N => y j) (fun j => y (j + 1)) h

noncomputable def coeff (k ε Y : ℝ) (v : ℝ → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ∫ z in ε..Y, (v z * z ^ (k - 2)) • g z

noncomputable def mass (k : ℝ) (v : ℝ → ℝ) (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∫ z in y j..y (j + 1), v z * z ^ (k - 2)

noncomputable def accumulator (k : ℝ) (v : ℝ → ℝ) (y : ℕ → ℝ)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, mass k v y j • h j

structure IsPartition (ε Y : ℝ) (N : ℕ) (y : ℕ → ℝ) : Prop where
  left : ε ≤ y 0
  mono : ∀ j < N, y j ≤ y (j + 1)
  right : y N ≤ Y

lemma stepShadow_eq {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) {z : ℝ}
    (hz : z ∈ Ico (y j) (y (j + 1))) : stepShadow y h z = h j

theorem accumulation_of_integrable (hY : ε ≤ Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {v : ℝ → ℝ}
    (hv : IntegrableOn (fun z => v z * z ^ (k - 2)) (Ioc ε Y)) :
    IntervalIntegrable (fun z => (v z * z ^ (k - 2)) • stepShadow y h z) volume ε Y ∧
      coeff k ε Y v (stepShadow y h) = accumulator k v y h

theorem accumulation (hε : 0 < ε) (hY : ε ≤ Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {v : ℝ → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc ε Y))) (hC : ∀ z ∈ Icc ε Y, |v z| ≤ C) :
    coeff k ε Y v (stepShadow y h) = accumulator k v y h

theorem accumulation_robin (hε : 0 < ε) (hY : ε < Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    coeff k ε Y (phi k ε Y n) (stepShadow y h) = accumulator k (phi k ε Y n) y h

theorem accumulation_kernel (hε : 0 < ε) (hY : ε < Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    coeff k ε Y (psiY k ε Y n) (stepShadow y h) = accumulator k (psiY k ε Y n) y h
```

## Corollary 2.2 (incremental computation)

Update: `ĉ_n ← ĉ_n + h_j Φ_{n,j}` with `Φ_{n,j} = ∫_{y_{j-1}}^{y_j} v_n(y) y^{k-2} dy`. The cost is not formalized.

```lean
-- Accumulate.lean
theorem accumulator_succ (v : ℝ → ℝ) (y : ℕ → ℝ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    accumulator k v y h =
      accumulator k v y (fun j : Fin N => h j.castSucc) + mass k v y N • h (Fin.last N)

theorem coeff_succ (hε : 0 < ε) (hY : ε ≤ Y) {y : ℕ → ℝ} (hy : IsPartition ε Y (N + 1) y)
    (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) {v : ℝ → ℝ} (hv : ContinuousOn v (Icc ε Y)) :
    coeff k ε Y v (stepShadow y h) =
      coeff k ε Y v (stepShadow y fun j : Fin N => h j.castSucc) +
        mass k v y N • h (Fin.last N)
```

## Theorem 3.1(a) (quadrature)

Let `y_1 < ⋯ < y_N` be the `(j-1/2)/N` quantiles of the normalized measure `μ_k` on `[ε, Y]`,
`w_j = y_j^{2-k}/∑_i y_i^{2-k}`, and `δ` the largest spacing. For `φ ∈ C²`,
`∑_j w_j φ(y_j) = (1/(Y-ε)) ∫_ε^Y φ dy + O(δ²)`.

```lean
-- Quantiles.lean
noncomputable def cdf (p : ℝ → ℝ) (ε Y y : ℝ) : ℝ := (∫ z in ε..y, p z) / ∫ z in ε..Y, p z

def IsQuantiles (p : ℝ → ℝ) (ε Y : ℝ) (N : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ j < N, y j ∈ Set.Icc ε Y ∧ cdf p ε Y (y j) = (j + 1 / 2) / N

theorem exists_isQuantiles (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (N : ℕ) : ∃ y, IsQuantiles p ε Y N y

theorem IsQuantiles.unique (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) {N : ℕ} {y y' : ℕ → ℝ} (h : IsQuantiles p ε Y N y)
    (h' : IsQuantiles p ε Y N y') : ∀ j < N, y j = y' j

theorem IsQuantiles.lt (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) {N : ℕ} {y : ℕ → ℝ} (h : IsQuantiles p ε Y N y) {i j : ℕ}
    (hij : i < j) (hj : j < N) : y i < y j

theorem tendsto_mean_quantiles (hY : ε < Y) (hp : ContinuousOn p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (hF : ContinuousOn F (Set.Icc ε Y)) {y : ℕ → ℕ → ℝ}
    (h : ∀ N, IsQuantiles p ε Y N (y N)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ range N, F (y N j)) atTop
      (𝓝 ((∫ z in ε..Y, F z * p z) / ∫ z in ε..Y, p z))

theorem quantile_error (hY : ε < Y) (hp : ContDiffOn ℝ 1 p (Set.Icc ε Y))
    (hp0 : ∀ y ∈ Set.Icc ε Y, 0 < p y) (hF : ContDiffOn ℝ 2 F (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ), N ≠ 0 → IsQuantiles p ε Y N y →
      |(N : ℝ)⁻¹ * ∑ j ∈ range N, F (y j) - (∫ z in ε..Y, F z * p z) / ∫ z in ε..Y, p z| ≤
        C / N ^ 2
```

```lean
-- Weights.lean
def spacings (y : ℕ → ℝ) (N : ℕ) : Set ℝ := {s | ∃ j, j + 1 < N ∧ s = y (j + 1) - y j}

theorem petersson_quadrature (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles (fun y => y ^ (k - 2)) ε Y N y →
      IsGreatest (spacings y N) δ →
      |∑ j ∈ range N, y j ^ (2 - k) / (∑ i ∈ range N, y i ^ (2 - k)) * φ (y j) -
        1 / (Y - ε) * ∫ z in ε..Y, φ z| ≤ C * δ ^ 2

theorem petersson_quadrature_card (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ), N ≠ 0 → IsQuantiles (fun y => y ^ (k - 2)) ε Y N y →
      |∑ j ∈ range N, y j ^ (2 - k) / (∑ i ∈ range N, y i ^ (2 - k)) * φ (y j) -
        1 / (Y - ε) * ∫ z in ε..Y, φ z| ≤ C / N ^ 2
```

## Theorem 3.1(b) (uniqueness)

Among the weights `ω(y_j)/∑_i ω(y_i)` with `ω` continuous and positive, those with `ω(y) = const · y^{2-k}` are the only
ones for which `∑_j w_j φ(y_j)` tends to the mean of `φ` with respect to `dy` for every continuous `φ`.

```lean
-- Weights.lean
theorem petersson_unique (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Set.Icc ε Y)) (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y) {y : ℕ → ℕ → ℝ}
    (h : ∀ N, IsQuantiles (fun y => y ^ (k - 2)) ε Y N (y N)) :
    (∀ φ, ContinuousOn φ (Set.Icc ε Y) →
      Tendsto (fun N => ∑ j ∈ range N, ω (y N j) / (∑ i ∈ range N, ω (y N i)) * φ (y N j)) atTop
        (𝓝 (1 / (Y - ε) * ∫ z in ε..Y, φ z))) ↔
      ∃ c > 0, ∀ z ∈ Set.Icc ε Y, ω z = c * z ^ (2 - k)
```

## Theorem 3.1(c) (RKHS regularity)

For every `g ∈ L²(μ_k)`, in particular for a weighted combination of session shadows, `g_λ = T_PT (T_PT + λ)⁻¹ g`
satisfies `‖g_λ‖²_H = ∑_n σ_n/(σ_n+λ)² ‖c_n‖² ≤ ‖g‖²/(4λ)`, where `c_n = ⟨g, ψ_n⟩` and `H` is the reproducing kernel
space of `T_PT`. The space `H` is a space of functions with the reproducing kernel, `‖f‖²_H = ∑ σ_n⁻¹ ⟨f, ψ_n⟩²`, and
it exists. The regularization is needed: the step shadow
has jumps, and is not in `H`.

```lean
-- Mercer.lean
def IsKernelSpace (K : ℝ → ℝ → ℝ) (a b : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ] : Prop :=
  ∀ s t : Set.Icc a b, RKHS.kernel H s t 1 = K s t

-- assumes [CompleteSpace H]; hμ : IntervalMeasure μ a b;
--   hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b); hH : IsKernelSpace K a b H;
--   [MeasureTheory.SFinite μ]; hq : SqKer μ K;
--   hs : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, K s t = K t s; he : EigenSeq (intOp μ K) σ ψ;
--   hi : ∀ (u : ↥(MeasureTheory.Lp ℝ 2 μ)), (intOp μ K) u = 0 → u = 0
theorem kernelSpace_norm_sq (f : H) :
    HasSum (fun n => ⟪ψ n, inclusion hμ hK hH f⟫_ℝ ^ 2 / σ n) (‖f‖ ^ 2)

-- assumes [CompleteSpace H]; hμ : IntervalMeasure μ a b;
--   hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b); hH : IsKernelSpace K a b H;
--   [MeasureTheory.SFinite μ]; hq : SqKer μ K;
--   hs : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, K s t = K t s; he : EigenSeq (intOp μ K) σ ψ;
--   hi : ∀ (u : ↥(MeasureTheory.Lp ℝ 2 μ)), (intOp μ K) u = 0 → u = 0
theorem exists_mem_kernelSpace {g : Lp ℝ 2 μ} (hg : Summable fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) :
    ∃! f : H, inclusion hμ hK hH f = g

-- assumes [CompleteSpace H]; hμ : IntervalMeasure μ a b;
--   hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b); hH : IsKernelSpace K a b H;
--   [MeasureTheory.SFinite μ]; hq : SqKer μ K;
--   hs : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, K s t = K t s; he : EigenSeq (intOp μ K) σ ψ;
--   hi : ∀ (u : ↥(MeasureTheory.Lp ℝ 2 μ)), (intOp μ K) u = 0 → u = 0
theorem mercer {t s : ℝ} (ht : t ∈ Set.Icc a b) (hs' : s ∈ Set.Icc a b) :
    HasSum (fun n => σ n * (efun μ K (σ n) (ψ n) t * efun μ K (σ n) (ψ n) s)) (K t s)
```

```lean
-- Analytic.lean
theorem exists_kernelSpace_y (hk : 0 < k) (hε : 0 < ε) (Y : ℝ) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc ε Y) ℝ), IsKernelSpace (kerK k) ε Y H) ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc ε Y) ℝ), IsKernelSpace (kerB k) ε Y H
```

```lean
-- Hierarchy.lean
noncomputable def component (hg : MemLp g 2 μ) (i : Fin d) : Lp ℝ 2 μ :=
  (memLp_piLp_iff.1 hg i).toLp _

noncomputable def modeCoeff (ψ : ℕ → Lp ℝ 2 μ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) := ∫ y, ψ n y • g y ∂μ

noncomputable def combination {N : ℕ} (w : Fin N → ℝ) (g : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (y : ℝ) : EuclideanSpace ℝ (Fin d) := ∑ j, w j • g j y

noncomputable def tikhonov (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (lam : ℝ) (hg : MemLp g 2 μ)
    (i : Fin d) : Lp ℝ 2 μ := filterOp T lam (component hg i)

-- assumes [CompleteSpace H]
theorem petersson_regularity (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hH : IsKernelSpace (kerB k) ε Y H) (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 (measK k ε Y)) :
    ∃ f : Fin d → H,
      (∀ i, ∀ᵐ y ∂(measK k ε Y), ∀ hy : y ∈ Set.Icc ε Y,
        f i ⟨y, hy⟩ = tikhonov (opB k ε Y) lam hg i y) ∧
      HasSum (fun n => σ n / (σ n + lam) ^ 2 * ‖modeCoeff ψ g n‖ ^ 2) (∑ i, ‖f i‖ ^ 2) ∧
      ∑ i, ‖f i‖ ^ 2 ≤ (∫ y in ε..Y, ‖g y‖ ^ 2 * y ^ (k - 2)) / (4 * lam)

-- assumes [CompleteSpace H]
theorem petersson_regularity_combination (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hH : IsKernelSpace (kerB k) ε Y H) (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam)
    {N : ℕ} {M : Fin N → ℕ} (w : Fin N → ℝ) (y : Fin N → ℕ → ℝ)
    (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d)) :
    ∃ f : Fin d → H,
      (∀ i, ∀ᵐ z ∂(measK k ε Y), ∀ hz : z ∈ Set.Icc ε Y, f i ⟨z, hz⟩ =
        tikhonov (opB k ε Y) lam
          (memLp_combination w fun j => memLp_stepShadow hε hY (y j) (h j)) i z) ∧
      HasSum (fun n => σ n / (σ n + lam) ^ 2 *
        ‖∑ j, w j • modeCoeff ψ (stepShadow (y j) (h j)) n‖ ^ 2) (∑ i, ‖f i‖ ^ 2) ∧
      ∑ i, ‖f i‖ ^ 2 ≤ (∫ z in ε..Y,
        ‖combination w (fun j => stepShadow (y j) (h j)) z‖ ^ 2 * z ^ (k - 2)) / (4 * lam)

-- assumes [CompleteSpace H]
theorem stepShadow_not_mem_kernelSpace {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (uncurry K) (Set.Icc ε Y ×ˢ Set.Icc ε Y)) (hH : IsKernelSpace K ε Y H)
    {N : ℕ} {y : ℕ → ℝ} (hy : IsPartition ε Y N y) (h : Fin N → EuclideanSpace ℝ (Fin d))
    {i j : Fin N} (hij : (j : ℕ) = i + 1) (h1 : y i < y (i + 1)) (h2 : y (i + 1) < y (i + 2))
    (hne : h i ≠ h j) :
    ∃ l, ¬ ∃ f : H, ∀ᵐ z ∂volume.restrict (Set.Ioc ε Y), ∀ hz : z ∈ Set.Icc ε Y,
      f ⟨z, hz⟩ = stepShadow y h z l
```

## Remark 3.2 (equally spaced sessions)

Sessions equally spaced in time have density `dy/y`, and for them the same argument gives the weights `y_j^{k-1}` for
the mean with respect to `μ_k`. These agree with `y_j^{2-k}` exactly at `k = 3/2`.

```lean
-- Weights.lean
theorem isQuantiles_equal_spacing_iff (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} :
    IsQuantiles (fun y => 1 / y) ε Y N y ↔ ∀ j < N, 0 < y j ∧
      Real.log (y j) = Real.log ε + (j + 1 / 2) / N * (Real.log Y - Real.log ε)

theorem equal_spacing_quadrature (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles (fun y => 1 / y) ε Y N y →
      IsGreatest (spacings y N) δ →
      |∑ j ∈ range N, y j ^ (k - 1) / (∑ i ∈ range N, y i ^ (k - 1)) * φ (y j) -
        (∫ z in ε..Y, φ z * z ^ (k - 2)) / ∫ z in ε..Y, z ^ (k - 2)| ≤ C * δ ^ 2

theorem equal_spacing_unique (hε : 0 < ε) (hY : ε < Y) (k : ℝ) {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Set.Icc ε Y)) (hω0 : ∀ y ∈ Set.Icc ε Y, 0 < ω y) {y : ℕ → ℕ → ℝ}
    (h : ∀ N, IsQuantiles (fun y => 1 / y) ε Y N (y N)) :
    (∀ φ, ContinuousOn φ (Set.Icc ε Y) →
      Tendsto (fun N => ∑ j ∈ range N, ω (y N j) / (∑ i ∈ range N, ω (y N i)) * φ (y N j)) atTop
        (𝓝 ((∫ z in ε..Y, φ z * z ^ (k - 2)) / ∫ z in ε..Y, z ^ (k - 2)))) ↔
      ∃ c > 0, ∀ z ∈ Set.Icc ε Y, ω z = c * z ^ (k - 1)

theorem equal_spacing_eq_petersson_iff (hε : 0 < ε) (hY : ε < Y) (k : ℝ) :
    ((∃ c, ∀ y ∈ Set.Icc ε Y, y ^ (k - 1) = c * y ^ (2 - k)) ↔ k = 3 / 2) ∧
      (k = 3 / 2 → ∀ y : ℝ, y ^ (k - 1) = y ^ (2 - k))
```

## Theorem 4.1 (fidelity hierarchy)

Let `ĝ = ∑_j w_j g_j` be the Petersson-weighted combination. `F_n = σ_n/(σ_n+λ)` satisfies `F_0 > F_1 > F_2 > ⋯` for
every `λ > 0`. (Step 1 of the proof: the filter multiplies the coefficient on `ψ_n` by `F_n`; the weights change the
coefficients only. Step 2 is the theorem of Gantmacher and Krein in the library `EichlerKernel`.)

```lean
-- Hierarchy.lean
theorem fidelity_hierarchy_shadow (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam) {N : ℕ} (w : Fin N → ℝ)
    {g : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hg : ∀ j, MemLp (g j) 2 (measK k ε Y)) :
    (∀ n, modeCoeff ψ (combination w g) n = ∑ j, w j • modeCoeff ψ (g j) n) ∧
      (∀ n i, ⟪ψ n, tikhonov (opB k ε Y) lam (memLp_combination w hg) i⟫_ℝ =
        fid (σ n) lam * modeCoeff ψ (combination w g) n i) ∧
      StrictAnti σ ∧ (∀ n, 0 < σ n) ∧ StrictAnti fun n => fid (σ n) lam

theorem fidelity_hierarchy_shadow_K (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opK k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam) {N : ℕ} (w : Fin N → ℝ)
    {g : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hg : ∀ j, MemLp (g j) 2 (measK k ε Y)) :
    (∀ n, modeCoeff ψ (combination w g) n = ∑ j, w j • modeCoeff ψ (g j) n) ∧
      (∀ n i, ⟪ψ n, tikhonov (opK k ε Y) lam (memLp_combination w hg) i⟫_ℝ =
        fid (σ n) lam * modeCoeff ψ (combination w g) n i) ∧
      StrictAnti σ ∧ (∀ n, 0 < σ n) ∧ StrictAnti fun n => fid (σ n) lam
```

## Remark 4.2

A unit vector `φ` is kept with fidelity `∑_j F_j |⟨φ, ψ_j⟩|²`, which is below `F_0` unless `φ = ±ψ_0`.

```lean
-- Hierarchy.lean
theorem fidelity_of_unit_vector (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam) {φ : Lp ℝ 2 (measK k ε Y)}
    (hφ : ‖φ‖ = 1) :
    HasSum (fun j => fid (σ j) lam * |⟪φ, ψ j⟫_ℝ| ^ 2) ⟪filterOp (opB k ε Y) lam φ, φ⟫_ℝ ∧
      ⟪filterOp (opB k ε Y) lam φ, φ⟫_ℝ ≤ fid (σ 0) lam ∧
      (⟪filterOp (opB k ε Y) lam φ, φ⟫_ℝ = fid (σ 0) lam ↔ φ = ψ 0 ∨ φ = -ψ 0)
```

## Theorem 5.1(a) (Parseval)

`‖ĝ - ĝ^{(r)}‖² = ∑_{n≥r} ‖ĉ_n‖²` for the truncation `ĝ^{(r)} = ∑_{n<r} ĉ_n v_n`.

```lean
-- Truncation.lean
noncomputable def normSq (k ε Y : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in ε..Y, ‖g y‖ ^ 2 * y ^ (k - 2)

noncomputable def robinCoeff (k ε Y : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) := coeff k ε Y (phi k ε Y n) g

noncomputable def robinTrunc (k ε Y : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := ∑ n ∈ Finset.range r, phi k ε Y n y • robinCoeff k ε Y g n

theorem truncation_parseval (hε : 0 < ε) (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (muP k ε Y)) (r : ℕ) :
    HasSum (fun n => ‖robinCoeff k ε Y g (n + r)‖ ^ 2)
      (normSq k ε Y fun y => g y - robinTrunc k ε Y g r y)
```

## Theorem 5.1(b)

For `ĝ ∈ dom(L_k^m)`, `m ≥ 1` and `r ≥ 1`: `‖ĝ - ĝ^{(r)}‖² ≤ λ_r^{-2m} ‖L_k^m ĝ‖²`. For `r = 0` the inequality is
false for every `m ≥ 1`, and the last theorem gives the counterexample.

```lean
-- Truncation.lean
theorem truncation_bound (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
      (lam k (log (Y / ε)) r ^ (2 * m))⁻¹ * normSq k ε Y w

theorem truncation_bound_one (hε : 0 < ε) (hY : ε < Y) {r : ℕ} (hr : 1 ≤ r)
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, RecencyDom k ε Y (fun y => g y i) (fun y => g' y i)) :
    normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
      (lam k (log (Y / ε)) r ^ 2)⁻¹ *
        ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2)

theorem truncation_bound_zero (hε : 0 < ε) (hY : ε < Y) {m : ℕ} (hm : 1 ≤ m) :
    ∃ g w : ℝ → EuclideanSpace ℝ (Fin 1), (∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) ∧
      ∀ C : ℝ, C * normSq k ε Y w < normSq k ε Y fun y => g y - robinTrunc k ε Y g 0 y
```

## Theorem 5.1(c)

For `r ≥ 1`, `λ_r = (k-1)²/4 + r²π²/L²`, so the bound in (b) is `O(r^{-4m})`. For `ĝ` in the reproducing kernel space `H` of `T_PT`,
truncation in the basis `ψ_n` leaves a tail `∑_{n≥r} ‖⟨ĝ, ψ_n⟩‖² ≤ σ_r ‖ĝ‖²_H`, which decays exponentially. The same
holds for `T_K` with its own basis and space.

```lean
-- Truncation.lean
theorem truncation_rate (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    lam k (log (Y / ε)) r = (k - 1) ^ 2 / 4 + r ^ 2 * π ^ 2 / log (Y / ε) ^ 2 ∧
      normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
        (log (Y / ε) / π) ^ (4 * m) * normSq k ε Y w / r ^ (4 * m)
```

```lean
-- Hierarchy.lean
noncomputable def modeTrunc (ψ : ℕ → Lp ℝ 2 μ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := ∑ n ∈ Finset.range r, ψ n y • modeCoeff ψ g n

-- assumes [CompleteSpace H]
theorem truncation_kernelSpace (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hH : IsKernelSpace (kerB k) ε Y H) (he : EigenSeq (opB k ε Y) σ ψ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ (∀ r, σ r ≤ C * q ^ r) ∧
      ∀ (f : Fin d → H) (g : ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ y (hy : y ∈ Set.Icc ε Y) i, g y i = f i ⟨y, hy⟩) → ∀ r,
        HasSum (fun n => ‖modeCoeff ψ g (n + r)‖ ^ 2)
          (∫ y in ε..Y, ‖g y - modeTrunc ψ g r y‖ ^ 2 * y ^ (k - 2)) ∧
        ∑' n, ‖modeCoeff ψ g (n + r)‖ ^ 2 ≤ σ r * ∑ i, ‖f i‖ ^ 2

-- assumes [CompleteSpace H]
theorem truncation_kernelSpace_K (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hH : IsKernelSpace (kerK k) ε Y H) (he : EigenSeq (opK k ε Y) σ ψ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ (∀ r, σ r ≤ C * q ^ r) ∧
      ∀ (f : Fin d → H) (g : ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ y (hy : y ∈ Set.Icc ε Y) i, g y i = f i ⟨y, hy⟩) → ∀ r,
        HasSum (fun n => ‖modeCoeff ψ g (n + r)‖ ^ 2)
          (∫ y in ε..Y, ‖g y - modeTrunc ψ g r y‖ ^ 2 * y ^ (k - 2)) ∧
        ∑' n, ‖modeCoeff ψ g (n + r)‖ ^ 2 ≤ σ r * ∑ i, ‖f i‖ ^ 2
```

## Remark 5.2 (Galerkin)

The truncated Wiener filter is the Galerkin solution for `a(u,v) = ⟨T_PT u, v⟩ + λ⟨u, v⟩` with right-hand side
`⟨T_PT ĝ, v⟩` over `V_r = span{ψ_0, …, ψ_{r-1}}`: the solution multiplies mode `n` by `σ_n/(σ_n+λ)`.

```lean
-- Hierarchy.lean
theorem galerkin_solution (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam) (g : Lp ℝ 2 (measK k ε Y)) (r : ℕ) :
    ∀ u ∈ Submodule.span ℝ (ψ '' Set.Iio r),
      (∀ v ∈ Submodule.span ℝ (ψ '' Set.Iio r),
        ⟪opB k ε Y u, v⟫_ℝ + lam * ⟪u, v⟫_ℝ = ⟪opB k ε Y g, v⟫_ℝ) ↔
        u = ∑ n ∈ Finset.range r, (σ n / (σ n + lam) * ⟪ψ n, g⟫_ℝ) • ψ n

theorem galerkin_mem (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (measK k ε Y)) (lam : ℝ)
    (g : Lp ℝ 2 (measK k ε Y)) (r : ℕ) :
    ∑ n ∈ Finset.range r, (σ n / (σ n + lam) * ⟪ψ n, g⟫_ℝ) • ψ n ∈
      Submodule.span ℝ (ψ '' Set.Iio r)
```

## Remark 5.3 (the domain hypothesis)

The step shadow has jumps and is not in `dom(L_k)`. Its tail is `O(r^{-1})`: `∫_{y_{j-1}}^{y_j} v_n dμ_k = -λ_n^{-1}
[y^k v_n']`. A smooth shadow that misses the Neumann conditions has `ĉ_n = O(n^{-2})` and tail `O(r^{-3})`. The rate
`O(r^{-4})` needs a shadow that satisfies them.

```lean
-- Boundary.lean
theorem stepShadow_not_mem {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N} (hij : (j : ℕ) = i + 1)
    (h1 : y i < y (i + 1)) (h2 : y (i + 1) < y (i + 2)) (hne : h i ≠ h j) :
    ∃ l, ¬ ∃ u u', RecencyDom k ε Y u u' ∧
      (fun z => stepShadow y h z l) =ᵐ[volume.restrict (Ioc ε Y)] u

theorem integral_mode_piece (hε : 0 < ε) (hY : ε < Y) {n : ℕ} (hn : n ≠ 0) {v' : ℝ → ℝ}
    (h : RecencyDom k ε Y (phi k ε Y n) v') {p q : ℝ} (hp : ε ≤ p) (hpq : p ≤ q) (hq : q ≤ Y) :
    ∫ y in p..q, phi k ε Y n y * y ^ (k - 2) =
      -(lam k (log (Y / ε)) n)⁻¹ * (q ^ k * v' q - p ^ k * v' p)

theorem stepShadow_tail (hε : 0 < ε) (hY : ε < Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, (∀ n : ℕ, n ≠ 0 → ‖robinCoeff k ε Y (stepShadow y h) n‖ ≤ C / n) ∧
      ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun z => stepShadow y h z -
        robinTrunc k ε Y (stepShadow y h) r z) ≤ C / r

theorem smooth_tail (hε : 0 < ε) (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 2 g (Icc ε Y)) :
    ∃ C : ℝ, (∀ n : ℕ, n ≠ 0 → ‖robinCoeff k ε Y g n‖ ≤ C / n ^ 2) ∧
      ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤ C / r ^ 3

theorem neumann_of_rate (hε : 0 < ε) (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 2 g (Icc ε Y)) {C : ℝ}
    (hC : ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤ C / r ^ 4)
    (i : Fin d) : derivWithin (fun y => g y i) (Icc ε Y) ε = 0 ∧
      derivWithin (fun y => g y i) (Icc ε Y) Y = 0
```

## Theorem 6.1 (ground-state protection)

Let `R = R_0 v_0 + R_⊥`. (a) `‖R_0‖ ≤ ‖R‖`. (b) `‖R_⊥‖² ≤ λ_1^{-1} ⟨L_k R, R⟩` for `R` in the form domain. (c)
`λ_1 ≥ (k-1)²/4 > 0` for all `L`, `k > 1`. (d) For `r ≥ 1`, truncation contributes zero ground-state error.

```lean
-- Truncation.lean
theorem ground_state_bessel (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : MemLp R 2 (muP k ε Y)) : ‖robinCoeff k ε Y R 0‖ ≤ √(normSq k ε Y R)

theorem perp_orthogonal (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : MemLp R 2 (muP k ε Y)) :
    robinCoeff k ε Y (fun y => R y - phi k ε Y 0 y • robinCoeff k ε Y R 0) 0 = 0

theorem ground_state_gap (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : FormDom k ε Y R) :
    normSq k ε Y (fun y => R y - phi k ε Y 0 y • robinCoeff k ε Y R 0) ≤
      (lam k (log (Y / ε)) 1)⁻¹ * energy k ε Y R

theorem energy_eq_inner_op (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, RecencyDom k ε Y (fun y => R y i) (fun y => R' y i)) :
    FormDom k ε Y R ∧ energy k ε Y R =
      ∑ i, ∫ y in ε..Y, recencyOp k (fun y => R' y i) y * R y i * y ^ (k - 2)

theorem geometric_gap {L : ℝ} (hL : 0 < L) (hk : 1 < k) :
    lam k L 1 = (k - 1) ^ 2 / 4 + π ^ 2 / L ^ 2 ∧ (k - 1) ^ 2 / 4 ≤ lam k L 1 ∧
      0 < (k - 1) ^ 2 / 4

theorem ground_state_retained (hε : 0 < ε) (hY : ε < Y) {g gt : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (muP k ε Y)) (hgt : MemLp gt 2 (muP k ε Y)) {r : ℕ} (hr : 1 ≤ r) :
    robinCoeff k ε Y (fun y => g y - robinTrunc k ε Y g r y) 0 = 0 ∧
      robinCoeff k ε Y (fun y => robinTrunc k ε Y g r y - gt y) 0 =
        robinCoeff k ε Y (fun y => g y - gt y) 0
```

## The text after Theorem 6.1

The gap does not bound `R_0`, which has zero energy. Truncation in the basis `ψ_n` with `r ≥ 1` keeps the coefficient on
`ψ_0` exactly, and `F_0 > F_n`.

```lean
-- Truncation.lean
theorem ground_state_energy_zero (hε : 0 < ε) (hY : ε < Y) (c : EuclideanSpace ℝ (Fin d)) :
    energy k ε Y (fun y => phi k ε Y 0 y • c) = 0 ∧
      robinCoeff k ε Y (fun y => phi k ε Y 0 y • c) 0 = c
```

```lean
-- Hierarchy.lean
theorem identity_retained (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (he : EigenSeq (opB k ε Y) σ ψ) {lam : ℝ} (hl : 0 < lam)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 (measK k ε Y)) {r : ℕ} (hr : 1 ≤ r) :
    modeCoeff ψ (modeTrunc ψ g r) 0 = modeCoeff ψ g 0 ∧
      ∀ n, 1 ≤ n → fid (σ n) lam < fid (σ 0) lam
```

## Proposition 7.1 (`T_K` is not the Green's function of `L_k`)

`L_k` has the eigenvalue `λ_0 = 0`, so it has no inverse, while `T_K` is injective.

```lean
-- Bounded.lean
noncomputable def ground (k : ℝ) (hε : 0 < ε) (hY : ε < Y) : Lp ℝ 2 (measK k ε Y) :=
  ((RecencyOperator.isL2Basis_phi (k := k) hε hY).memLp 0).toLp _

def IsLeftInverse (k ε Y : ℝ) (G : Lp ℝ 2 (measK k ε Y) → Lp ℝ 2 (measK k ε Y)) : Prop :=
  ∀ u u' : ℝ → ℝ, RecencyDom k ε Y u u' → ∀ U W : Lp ℝ 2 (measK k ε Y), U =ᵐ[measK k ε Y] u →
    W =ᵐ[measK k ε Y] recencyOp k u' → G W = U

def IsRightInverse (k ε Y : ℝ) (G : Lp ℝ 2 (measK k ε Y) → Lp ℝ 2 (measK k ε Y)) : Prop :=
  ∀ f : Lp ℝ 2 (measK k ε Y), ∃ u u' : ℝ → ℝ, RecencyDom k ε Y u u' ∧ G f =ᵐ[measK k ε Y] u ∧
    f =ᵐ[measK k ε Y] recencyOp k u'

theorem not_isLeftInverse (hε : 0 < ε) (hY : ε < Y)
    (G : Lp ℝ 2 (measK k ε Y) →ₗ[ℝ] Lp ℝ 2 (measK k ε Y)) : ¬ IsLeftInverse k ε Y G

theorem not_isRightInverse (hε : 0 < ε) (hY : ε < Y)
    (G : Lp ℝ 2 (measK k ε Y) → Lp ℝ 2 (measK k ε Y)) : ¬ IsRightInverse k ε Y G

theorem eichler_ne_green (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    (∃ u', RecencyDom k ε Y (phi k ε Y 0) u' ∧ recencyOp k u' =ᵐ[measK k ε Y] 0) ∧
      ground k hε hY ≠ 0 ∧ Injective (opK k ε Y) ∧
      ¬ IsLeftInverse k ε Y (opK k ε Y) ∧ ¬ IsRightInverse k ε Y (opK k ε Y)
```

## The text after Proposition 7.1

The products `σ_n λ_n` tend to zero, while a Green's function would make them constant. They decay exponentially, for the
eigenvalues `σ_n` on the interval and for the values `σ̂(nπ/L)`. The table is not formalized.

```lean
-- Bounded.lean
theorem sigma_mul_lam_tendsto_zero (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n => sigma k α (Real.log ε) (Real.log Y) n * lam k (Real.log (Y / ε)) n) atTop
      (𝓝 0) ∧ ∀ n, 1 ≤ n →
        0 < sigma k α (Real.log ε) (Real.log Y) n * lam k (Real.log (Y / ε)) n

theorem sigma_mul_lam_decay (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (α : ℝ) :
    (∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, sigma k α (Real.log ε) (Real.log Y) n *
      lam k (Real.log (Y / ε)) n ≤ C * q ^ n) ∧
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      ‖Complex.Gamma (k / 2 + (n * Real.pi / Real.log (Y / ε) : ℝ) * Complex.I)‖ ^ 2 /
        Real.Gamma k * lam k (Real.log (Y / ε)) n ≤ C * q ^ n
```

## Remark 7.2 (analytic regularity)

Matérn spectral densities decay polynomially, while `|Γ(k/2+iξ)|²` decays exponentially, so a comparison with a Matérn
kernel fails. The sentences on the spaces of functions are Theorem 7.6(iii) below.

`maternFun ν ℓ` is the Matérn covariance function, with the Bessel function `K_ν` given by its integral. Its Fourier
transform is `maternDensity ν ℓ`, which is of the order `|ξ|^{-(2ν+1)}`.

```lean
-- Matern.lean
noncomputable def besselK (ν z : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-(z * Real.cosh u)) * Real.cosh (ν * u)

noncomputable def maternFun (ν ℓ t : ℝ) : ℝ :=
  if t = 0 then 1 else 2 ^ (1 - ν) / Real.Gamma ν * (√(2 * ν) * |t| / ℓ) ^ ν *
    besselK ν (√(2 * ν) * |t| / ℓ)

noncomputable def maternDensity (ν ℓ ξ : ℝ) : ℝ :=
  2 * √Real.pi * Real.Gamma (ν + 1 / 2) * (2 * ν) ^ ν / (Real.Gamma ν * ℓ ^ (2 * ν)) *
    (2 * ν / ℓ ^ 2 + ξ ^ 2) ^ (-(ν + 1 / 2))

theorem integral_maternFun_exp (hν : 0 < ν) (hℓ : 0 < ℓ) (ξ : ℝ) :
    ∫ t : ℝ, (maternFun ν ℓ t : ℂ) * Complex.exp (-(ξ * t) * Complex.I) =
      (maternDensity ν ℓ ξ : ℂ)

theorem maternDensity_isEquivalent (hν : 0 < ν) (hℓ : 0 < ℓ) :
    Asymptotics.IsEquivalent (cocompact ℝ) (maternDensity ν ℓ) fun ξ =>
      2 * √Real.pi * Real.Gamma (ν + 1 / 2) * (2 * ν) ^ ν / (Real.Gamma ν * ℓ ^ (2 * ν)) *
        |ξ| ^ (-(2 * ν + 1))

theorem symb_mul_rpow_tendsto_zero {k : ℝ} (hk : 0 < k) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun ξ => symb k ξ * (c + ξ ^ 2) ^ s) (cocompact ℝ) (𝓝 0)

theorem symb_div_maternDensity_tendsto_zero {k : ℝ} (hk : 0 < k) (hν : 0 < ν) (hℓ : 0 < ℓ) :
    Tendsto (fun ξ => symb k ξ / maternDensity ν ℓ ξ) (cocompact ℝ) (𝓝 0)

theorem matern_comparison {k : ℝ} (hk : 0 < k) (hν : 0 < ν) (hℓ : 0 < ℓ) :
    (∃ C, ∀ ξ, symb k ξ ≤ C * maternDensity ν ℓ ξ) ∧
      (∀ C > 0, ∃ᶠ ξ in cocompact ℝ, symb k ξ < C * maternDensity ν ℓ ξ) ∧
      ∀ c : ℝ, ∃ u, ptFun k u ≠ c * maternFun ν ℓ u
```

## Proposition 7.3 (functional calculus on `ℝ`)

On the whole line let `T_PT` be the convolution by `(2cosh(u/2))^{-k}` on `L²(ℝ, dt)`. Then `T_PT = h(U L_k U⁻¹)` in the
Borel functional calculus, with `h(λ) = |Γ(k/2 + i√(λ-V_0))|²/Γ(k)`.

In Lean the operator `U L_k U⁻¹ = -∂_t² + V_0` is given by its graph (`IsSchrodinger`), and `T_PT = h(U L_k U⁻¹)` is stated
in two ways: on the Fourier side (`functional_calculus_fourier`), and with `R = (U L_k U⁻¹ + 1)⁻¹` as
`T_PT = H(R)`, `H(x) = h(1/x - 1)`, in the continuous functional calculus of Mathlib (`functional_calculus`).

```lean
-- Fourier.lean
abbrev L2C : Type := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def fourierL2 : L2C ≃ₗᵢ[ℂ] L2C := Lp.fourierTransformₗᵢ ℝ ℂ
```

```lean
-- WholeLine.lean
noncomputable def hfun (k l : ℝ) : ℂ :=
  Complex.Gamma (k / 2 + ((l - V0 k : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.I) *
    Complex.Gamma (k / 2 - ((l - V0 k : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.I) / Complex.Gamma k

theorem hfun_of_le {l : ℝ} (hl : V0 k ≤ l) :
    hfun k l =
      ((‖Complex.Gamma (k / 2 + √(l - V0 k) * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)

theorem hfun_sq_add (k ξ : ℝ) : hfun k (ξ ^ 2 + V0 k) = (symb k ξ : ℂ)

def IsConvolution (k : ℝ) (T : L2C →L[ℂ] L2C) : Prop :=
  ∀ f, T f =ᵐ[volume] fun t => ∫ s, (((2 * Real.cosh ((t - s) / 2)) ^ (-k) : ℝ) : ℂ) * f s

theorem isConvolution_lineOp (hk : 0 < k) : IsConvolution k (lineOp hk)

def IsSchrodinger (k : ℝ) (f g : L2C) : Prop :=
  -Δ (f : 𝓢'(ℝ, ℂ)) + (V0 k : ℂ) • (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))

theorem isSchrodinger_schwartz (k : ℝ) (f g : 𝓢(ℝ, ℂ))
    (hg : ∀ t, g t = -deriv (deriv f) t + V0 k * f t) :
    IsSchrodinger k (f.toLp 2) (g.toLp 2)

theorem isSchrodinger_iff (k : ℝ) (f g : L2C) :
    IsSchrodinger k f g ↔ fourierL2 g =ᵐ[volume]
      fun ξ => (((2 * Real.pi * ξ) ^ 2 + V0 k : ℝ) : ℂ) * fourierL2 f ξ

theorem IsSchrodinger.symm {f g f' g' : L2C} (h : IsSchrodinger k f g)
    (h' : IsSchrodinger k f' g') : ⟪g, f'⟫_ℂ = ⟪f, g'⟫_ℂ

def IsResolvent (k : ℝ) (R : L2C →L[ℂ] L2C) : Prop :=
  (∀ g, IsSchrodinger k (R g) (g - R g)) ∧ ∀ f g, IsSchrodinger k f g → R (g + f) = f

theorem isResolvent_multiplier (k : ℝ) : IsResolvent k (multiplier (resBcf k))

theorem IsResolvent.unique {R R' : L2C →L[ℂ] L2C} (h : IsResolvent k R) (h' : IsResolvent k R') :
    R = R'

noncomputable def hres (k x : ℝ) : ℝ := if x ≤ 0 then 0 else symb k √(x⁻¹ - 1 - V0 k)

theorem hres_eq {x : ℝ} (hx : 0 < x) (hx1 : x ≤ (1 + V0 k)⁻¹) :
    (hres k x : ℂ) = hfun k (1 / x - 1)

noncomputable def hresC (k : ℝ) (z : ℂ) : ℂ := (hres k z.re : ℂ)

theorem spectrum_resolvent {R : L2C →L[ℂ] L2C} (hR : IsResolvent k R) :
    spectrum ℂ R ⊆ (fun x : ℝ => (x : ℂ)) '' Set.Icc 0 (1 + V0 k)⁻¹

theorem functional_calculus (hk : 0 < k) {T R : L2C →L[ℂ] L2C} (hT : IsConvolution k T)
    (hR : IsResolvent k R) : IsSelfAdjoint R ∧ T = cfc (hresC k) R

theorem betaIntegral_eq_symb (hk : 0 < k) (ξ : ℝ) :
    Complex.betaIntegral (k / 2 - ξ * Complex.I) (k / 2 + ξ * Complex.I) =
      ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)

theorem functional_calculus_fourier (hk : 0 < k) {T : L2C →L[ℂ] L2C} (hT : IsConvolution k T) :
    (∀ f g, IsSchrodinger k f g ↔ fourierL2 g =ᵐ[volume]
      fun ξ => (((2 * Real.pi * ξ) ^ 2 + V0 k : ℝ) : ℂ) * fourierL2 f ξ) ∧
    HasSymbol T (fun ξ => hfun k (ξ ^ 2 + V0 k)) ∧
    ∀ ξ : ℝ, hfun k (ξ ^ 2 + V0 k) =
        ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ) ∧
      ∫ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) * Complex.exp (-(ξ * u) * Complex.I) =
        hfun k (ξ ^ 2 + V0 k)
```

## The text after Proposition 7.3

In log coordinates the kernel of `T_K` carries the extra factor `e^{-(t+s)/2}` and is not translation invariant. Below `V_0`
read `|Γ|²` as `Γ(k/2+iξ)Γ(k/2-iξ)`; then `h(0) = Γ(1/2)Γ(k-1/2)/Γ(k)`.

```lean
-- WholeLine.lean
theorem kernel_K_translate (k t s c : ℝ) :
    aKer k 1 (t + c) (s + c) = Real.exp (-c) * aKer k 1 t s ∧
      (c ≠ 0 → aKer k 1 (t + c) (s + c) ≠ aKer k 1 t s)

theorem operator_K_translate (k : ℝ) :
    (∀ (f : ℝ → ℝ) (t c : ℝ),
      ∫ s, aKer k 1 t s * f (s - c) = Real.exp (-c) * ∫ s, aKer k 1 (t - c) s * f s) ∧
    ∀ t c : ℝ, c ≠ 0 →
      ∫ s, aKer k 1 t s * (Set.Icc (0 : ℝ) 1).indicator 1 (s - c) ≠
        ∫ s, aKer k 1 (t - c) s * (Set.Icc (0 : ℝ) 1).indicator 1 s

theorem hfun_zero (hk : 1 ≤ k) :
    hfun k 0 = ((Real.Gamma (1 / 2) * Real.Gamma (k - 1 / 2) / Real.Gamma k : ℝ) : ℂ)
```

## Remark 7.4 (bounded interval)

On `[ε, Y]` neither kernel operator shares an eigenbasis with `L_k`. `T_K ≅ D T_PT D` with `D = e^{-t/2}`. The strict order
`F_0 > F_1 > ⋯` holds along the whole deformation. With `Y = 1` the fidelities of `T_PT` are lower bounds for those of
`T_K` at the same `λ`. The numerical values are not formalized.

```lean
-- Bounded.lean
def IsRecencyEigenvector (k ε Y : ℝ) (V : Lp ℝ 2 (measK k ε Y)) : Prop :=
  V ≠ 0 ∧ ∃ (l : ℝ) (u u' : ℝ → ℝ), RecencyDom k ε Y u u' ∧ V =ᵐ[measK k ε Y] u ∧
    recencyOp k u' =ᵐ[measK k ε Y] fun y => l * u y

theorem exists_recency_eigenbasis (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    ∃ e : HilbertBasis ℕ ℝ (Lp ℝ 2 (measK k ε Y)), ∀ n, IsRecencyEigenvector k ε Y (e n) ∧
      e n =ᵐ[measK k ε Y] phi k ε Y n

theorem no_common_eigenbasis (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) {ι : Type*}
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (measK k ε Y))) (he : ∀ i, IsRecencyEigenvector k ε Y (e i)) :
    (∃ i, ∀ c : ℝ, opB k ε Y (e i) ≠ c • e i) ∧ ∃ i, ∀ c : ℝ, opK k ε Y (e i) ≠ c • e i

theorem deformation_bridge (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      (∀ f, mulD 1 (Real.log ε) (Real.log Y) f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp (-t / 2) * f t) ∧
      ∀ f, U (opK k ε Y f) = mulD 1 (Real.log ε) (Real.log Y)
        (Top k 0 (Real.log ε) (Real.log Y) (mulD 1 (Real.log ε) (Real.log Y) (U f)))

theorem hierarchy_along_deformation (hk : 0 < k) (hab : a < b) (α : ℝ) {l : ℝ} (hl : 0 < l) :
    Top k α a b = mulD α a b ∘L Top k 0 a b ∘L mulD α a b ∧
      StrictAnti fun n => fid (sigma k α a b n) l

theorem fidelity_lower_bound (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (hY1 : Y ≤ 1) {l : ℝ}
    (hl : 0 < l) (n : ℕ) :
    sigma k 0 (Real.log ε) (Real.log Y) n < sigma k 1 (Real.log ε) (Real.log Y) n ∧
      fid (sigma k 0 (Real.log ε) (Real.log Y) n) l <
        fid (sigma k 1 (Real.log ε) (Real.log Y) n) l
```

## Lemma 7.5 (strict monotonicity)

`σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` is strictly decreasing for `ξ > 0`. In the proof: (7) `(d/dξ) log σ̂(ξ) = -2 Im ψ(k/2+iξ)`, with
the digamma function `ψ`, and (8) `Im ψ(k/2+iξ) = ∑_{n≥0} ξ/((n+k/2)²+ξ²) > 0` for `ξ > 0`.

```lean
-- Bounded.lean
theorem symbol_strictAnti (hk : 0 < k) :
    StrictAntiOn (fun ξ : ℝ => ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k)
      (Set.Ici 0) ∧ ∀ ξ η : ℝ, |ξ| < |η| →
        ‖Complex.Gamma (k / 2 + η * Complex.I)‖ ^ 2 / Real.Gamma k <
          ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k
```

```lean
-- Asymptotics.lean
theorem deriv_log_symbol {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    HasDerivAt (fun ξ : ℝ => Real.log (‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k))
      (-2 * (digamma (k / 2 + ξ * I)).im) ξ

theorem im_digamma {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    HasSum (fun n : ℕ => ξ / ((n + k / 2) ^ 2 + ξ ^ 2)) (digamma (k / 2 + ξ * I)).im ∧
      (0 < ξ → 0 < (digamma (k / 2 + ξ * I)).im)
```

## Theorem 7.6(a) (whole line)

`T_PT` is the unique bounded operator on `L²(ℝ, dt)` that commutes with translations and has symbol
`σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)`. It equals `h(U L_k U⁻¹)`, and `σ̂` is strictly decreasing in `|ξ|`. (Proof: a bounded
operator that commutes with translations is multiplication by its symbol on the Fourier side, so the symbol
determines it.)

```lean
-- Fourier.lean
noncomputable def translate (a : ℝ) : L2C →L[ℂ] L2C :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => t - a)
    (measurePreserving_sub_right volume a)).toContinuousLinearMap

def CommutesWithTranslations (S : L2C →L[ℂ] L2C) : Prop :=
  ∀ a f, S (translate a f) = translate a (S f)

def HasSymbol (S : L2C →L[ℂ] L2C) (m : ℝ → ℂ) : Prop :=
  ∀ f, fourierL2 (S f) =ᵐ[volume] fun ξ => m (2 * Real.pi * ξ) * fourierL2 f ξ

theorem HasSymbol.unique {S S' : L2C →L[ℂ] L2C} {m : ℝ → ℂ} (h : HasSymbol S m)
    (h' : HasSymbol S' m) : S = S'

theorem HasSymbol.commutes {S : L2C →L[ℂ] L2C} {m : ℝ → ℂ} (h : HasSymbol S m) :
    CommutesWithTranslations S

theorem exists_symbol {S : L2C →L[ℂ] L2C} (hS : CommutesWithTranslations S) :
    ∃ m : ℝ → ℂ, StronglyMeasurable m ∧ (∀ᵐ ξ, ‖m ξ‖ ≤ ‖S‖) ∧ HasSymbol S m

theorem symbol_unique {S : L2C →L[ℂ] L2C} {m m' : ℝ → ℂ} (h : HasSymbol S m) (h' : HasSymbol S m') :
    m =ᵐ[volume] m'
```

```lean
-- WholeLine.lean
theorem convolution_iff (hk : 0 < k) (T : L2C →L[ℂ] L2C) :
    IsConvolution k T ↔ CommutesWithTranslations T ∧ HasSymbol T fun ξ =>
      ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)

theorem whole_line (hk : 0 < k) :
    (∃! T : L2C →L[ℂ] L2C, IsConvolution k T) ∧ (∃! R : L2C →L[ℂ] L2C, IsResolvent k R) ∧
      (∀ T : L2C →L[ℂ] L2C, IsConvolution k T ↔ CommutesWithTranslations T ∧ HasSymbol T fun ξ =>
        ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
      (∀ T R : L2C →L[ℂ] L2C, IsConvolution k T → IsResolvent k R → T = cfc (hresC k) R) ∧
      ∀ ξ η : ℝ, |ξ| < |η| → ‖Complex.Gamma (k / 2 + η * Complex.I)‖ ^ 2 / Real.Gamma k <
        ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k
```

## Theorem 7.6(b) (bounded history)

On `[a, b]` the operator `T_PT` is the compression of the operator in (a) to `L²([a, b], dt)`. It does not commute with
`L_k`, so it is not a function of `L_k`, and neither is `T_K`. The theorems below for `T_PT` have
`k ≠ 1`. The case `k = 1` is Theorem B.1(d) of 02, at the end of this file.

```lean
-- WholeLine.lean
lemma memLp_extend {a b : ℝ} (u : Lp ℝ 2 (lebI a b)) :
    MemLp ((Set.Ioc a b).indicator fun t => (u t : ℂ)) 2 volume

theorem compression {T : L2C →L[ℂ] L2C} (hT : IsConvolution k T) {a b : ℝ}
    (u : Lp ℝ 2 (lebI a b)) :
    ∀ᵐ t ∂(lebI a b), T ((memLp_extend u).toLp _) t = (Top k 0 a b u t : ℂ)
```

```lean
-- Bounded.lean
def CommutesWithRecency (k ε Y : ℝ) (T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y)) : Prop :=
  ∀ u u' : ℝ → ℝ, RecencyDom k ε Y u u' → ∀ U W : Lp ℝ 2 (measK k ε Y), U =ᵐ[measK k ε Y] u →
    W =ᵐ[measK k ε Y] recencyOp k u' → ∃ v v' : ℝ → ℝ, RecencyDom k ε Y v v' ∧
      T U =ᵐ[measK k ε Y] v ∧ T W =ᵐ[measK k ε Y] recencyOp k v'

def IsFunctionOfRecency (k ε Y : ℝ) (T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y)) : Prop :=
  ∃ f : ℝ → ℝ, ∀ n, ∀ V : Lp ℝ 2 (measK k ε Y), V =ᵐ[measK k ε Y] phi k ε Y n →
    T V = f (lam k (Real.log (Y / ε)) n) • V

theorem CommutesWithRecency.ground_eigen (hε : 0 < ε) (hY : ε < Y)
    {T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y)} (hT : CommutesWithRecency k ε Y T) :
    ∃ c : ℝ, T (ground k hε hY) = c • ground k hε hY

theorem ground_not_eigen_opB (hk : 0 < k) (hk1 : k ≠ 1) (hε : 0 < ε) (hY : ε < Y) (c : ℝ) :
    opB k ε Y (ground k hε hY) ≠ c • ground k hε hY

theorem strictAntiOn_opK_one (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    StrictAntiOn (fun y => ∫ y' in ε..Y, (y + y') ^ (-k) * y' ^ (k - 2)) (Set.Ioi 0)

theorem ground_not_eigen_opK (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (c : ℝ) :
    opK k ε Y (ground k hε hY) ≠ c • ground k hε hY

theorem opB_not_commute (hk : 0 < k) (hk1 : k ≠ 1) (hε : 0 < ε) (hY : ε < Y) :
    ¬ CommutesWithRecency k ε Y (opB k ε Y) ∧ ¬ IsFunctionOfRecency k ε Y (opB k ε Y)

theorem opK_not_commute (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ CommutesWithRecency k ε Y (opK k ε Y) ∧ ¬ IsFunctionOfRecency k ε Y (opK k ε Y)
```

## Theorem 7.6(i)

The eigenvalues are simple and `F_n` is strictly decreasing. Each `σ_n` is below `σ̂(0)`, increases with `L`, and tends to
`σ̂(0)` as `L → ∞`.

```lean
-- Bounded.lean
theorem bounded_spectrum (hk : 0 < k) (hab : a < b) {l : ℝ} (hl : 0 < l) :
    StrictAnti (sigma k 0 a b) ∧ (∀ n, 0 < sigma k 0 a b n) ∧
      (∀ n u, Top k 0 a b u = sigma k 0 a b n • u → ∃ c : ℝ, u = c • psi k 0 a b n) ∧
      StrictAnti (fun n => fid (sigma k 0 a b n) l) ∧
      (∀ n, sigma k 0 a b n < Real.Gamma (k / 2) ^ 2 / Real.Gamma k) ∧
      (∀ n a' b', b' - a' = b - a → sigma k 0 a' b' n = sigma k 0 a b n) ∧
      (∀ n a' b', b - a < b' - a' → sigma k 0 a b n < sigma k 0 a' b' n) ∧
      ∀ n, Tendsto (fun L => sigma k 0 a (a + L) n) atTop
        (𝓝 (Real.Gamma (k / 2) ^ 2 / Real.Gamma k))
```

## Theorem 7.6(ii)

If `ρ > 1` and `β = (ρ - ρ⁻¹)L/4 < π`, then for `n ≥ 1`: `σ_n ≤ (2L/(ρ-1)) (2cos(β/2))^{-k} ρ^{1-n}`.

```lean
-- Bounded.lean
theorem geometric_decay (hk : 0 < k) (hab : a < b) {ρ β : ℝ} (hρ : 1 < ρ)
    (hβ : β = (ρ - ρ⁻¹) * (b - a) / 4) (hβ1 : β < Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    sigma k 0 a b n ≤
      2 * (b - a) / (ρ - 1) * (2 * Real.cos (β / 2)) ^ (-k) * ρ ^ (1 - n : ℤ)
```

## Theorem 7.6(iii)

The reproducing kernel spaces of `T_PT` and `T_K` consist of functions analytic in the strip of half-width `π/2` in the
`t`-coordinate.

```lean
-- Analytic.lean
theorem exists_kernelSpace_log (hk : 0 < k) (α a b : ℝ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc a b) ℝ), IsKernelSpace (aKer k α) a b H

-- assumes [CompleteSpace H]
theorem IsKernelSpace.unique {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] [RKHS ℝ H' (Set.Icc a b) ℝ] (hH : IsKernelSpace K a b H)
    (hH' : IsKernelSpace K a b H') : ∃ e : H ≃ₗᵢ[ℝ] H', ∀ f t, e f t = f t

theorem kernelSpace_analytic (hk : 0 < k) (α : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]
    (hH : IsKernelSpace (aKer k α) a b H) (f : H) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {t | |t.im| < Real.pi / 2} ∧
      ∀ t : Set.Icc a b, F (t : ℝ) = f t

theorem kernelSpace_analyticOnNhd (hk : 0 < k) (α : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]
    (hH : IsKernelSpace (aKer k α) a b H) (f : H) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {t | |t.im| < Real.pi / 2} ∧
      ∀ t : Set.Icc a b, F (t : ℝ) = f t

theorem kernelSpace_K_holomorphic (hk : 0 < k) (hε : 0 < ε) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc ε Y) ℝ]
    (hH : IsKernelSpace (kerK k) ε Y H) (f : H) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {y | 0 < y.re} ∧ ∀ y : Set.Icc ε Y, F (y : ℝ) = f y

theorem kernelSpace_B_holomorphic (hk : 0 < k) (hε : 0 < ε) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc ε Y) ℝ]
    (hH : IsKernelSpace (kerB k) ε Y H) (f : H) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {y | 0 < y.re} ∧ ∀ y : Set.Icc ε Y, F (y : ℝ) = f y
```

## The text after Theorem 7.6

On the whole line `σ̂(ξ) ~ 2π Γ(k)⁻¹ |ξ|^{k-1} e^{-π|ξ|}`. The eigenvalues `σ_n` on a bounded interval do not follow this law as
`n → ∞` at fixed `L`.

In Lean: with `J = ∫_0^{L/2} -log tanh(u/2) du < π²/4`, `σ_n ≥ c/(n+1) · e^{-n(4J/L + δ e^{-a})}` for `0 < δ ≤ 1`, with an explicit `c > 0`.
The symbol at `nπ/L` is, up to a constant factor, about `n^{k-1} e^{-nπ²/L}`, and `4J/L < π²/L`, so `σ_n/σ̂(nπ/L) → ∞`. This is a lower
bound for `σ_n` and not an asymptotic formula, and the constant `4J/L` is not sharp. The statements hold for every
`k > 0` and for all operators `T_α`; `T_PT` is `α = 0`.

The paper adds that the values `σ̂(nπ/L)` approximate `σ_n` for fixed `n` and long intervals only. For fixed `n` and `L → ∞` the
quotient tends to `1` (the last theorem). A rate is `sigma_symb_isBigO` in the library `ScopedMemory`.

```lean
-- Asymptotics.lean
theorem norm_Gamma_sq_isEquivalent {x : ℝ} (hx : 0 < x) :
    Asymptotics.IsEquivalent (cocompact ℝ) (fun ξ : ℝ => ‖Gamma (x + ξ * I)‖ ^ 2)
      fun ξ => 2 * Real.pi * |ξ| ^ (2 * x - 1) * Real.exp (-(Real.pi * |ξ|))

theorem symbol_isEquivalent {k : ℝ} (hk : 0 < k) :
    Asymptotics.IsEquivalent (cocompact ℝ)
      (fun ξ : ℝ => ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k)
      fun ξ => 2 * Real.pi * (Real.Gamma k)⁻¹ * |ξ| ^ (k - 1) * Real.exp (-(Real.pi * |ξ|))
```

```lean
-- LogTanh.lean
noncomputable def logTanh (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-u)) - Real.log (1 - Real.exp (-u))

lemma logTanh_eq {u : ℝ} (hu : 0 < u) : logTanh u = -Real.log (Real.tanh (u / 2))

theorem integral_logTanh : ∫ u in Ioi (0 : ℝ), logTanh u = Real.pi ^ 2 / 4
```

```lean
-- CauchyDet.lean
noncomputable def cauchyMat {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (x i + y j)⁻¹

lemma det_cauchy_succ {n : ℕ} (x y : Fin (n + 1) → ℝ) (h : ∀ i j, x i + y j ≠ 0) :
    (cauchyMat x y).det = (x 0 + y 0)⁻¹ *
      ((∏ i : Fin n, (x i.succ - x 0) / (x i.succ + y 0)) *
        ((∏ j : Fin n, (y j.succ - y 0) / (x 0 + y j.succ)) *
          (cauchyMat (fun i => x i.succ) fun j => y j.succ).det))
```

```lean
-- Compound.lean
-- assumes [MeasureTheory.SFinite μ]
theorem le_sigma_of_bordered [NullSingletonClass μ] (hμ : IntervalMeasure μ a b)
    (hK : Continuous (uncurry K)) (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K)
    (he : EigenSeq (intOp μ K) σ ψ) (n : ℕ) {r : ℝ}
    (hr : ∀ t s : Fin n → ℝ, (∀ i, t i ∈ Set.Icc a b) → (∀ i, s i ∈ Set.Icc a b) →
      ENNReal.ofReal r * ‖(kmat K t s).det‖ₑ ≤
        ∫⁻ τ, ∫⁻ ρ, ‖(kmat K (Fin.cons τ t : Fin (n + 1) → ℝ) (Fin.cons ρ s)).det‖ₑ ∂μ ∂μ) :
    r ≤ (n + 1) * μ.real Set.univ * σ n
```

```lean
-- CauchyLower.lean
noncomputable def expShift (δ t : ℝ) : ℝ := Real.exp t + δ / 2

noncomputable def lowerExp (a b δ : ℝ) : ℝ :=
  4 * (∫ u in (0 : ℝ)..((b - a) / 2), logTanh u) / (b - a) + δ * Real.exp (-a)

theorem le_eigenvalue_cauchy (hab : a < b) (hδ : 0 ≤ δ) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI a b)}
    (he : EigenSeq (intOp (lebI a b) (cauchyKer (expShift δ))) σ ψ) (n : ℕ) :
    (b - a) / (2 * (n + 1) * expShift δ b) * Real.exp (-(n * lowerExp a b δ)) ≤ σ n
```

```lean
-- LowerDecay.lean
noncomputable def lowerWeight (k α a b : ℝ) : ℝ := 2 * Real.exp b + |k - α| * max |a| |b|

noncomputable def lowerConst (k α a b δ : ℝ) : ℝ :=
  δ * (b - a) / (2 * Real.Gamma k * expShift δ b) * Real.exp (-lowerWeight k α a b)

theorem le_sigma (hk : 0 < k) (hab : a < b) (α : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    lowerConst k α a b δ / (n + 1) * Real.exp (-(n * lowerExp a b δ)) ≤ sigma k α a b n

theorem le_sigma_geometric (hk : 0 < k) (hab : a < b) (α : ℝ) {m : ℝ} (hm : lowerExp a b 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * Real.exp (-(n * m)) ≤ sigma k α a b n

theorem sigma_two_sided (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ c C q₁ q₂ : ℝ, 0 < c ∧ 0 < q₁ ∧ q₁ < 1 ∧ 0 < q₂ ∧ q₂ < 1 ∧
      ∀ n, c * q₁ ^ n ≤ sigma k α a b n ∧ sigma k α a b n ≤ C * q₂ ^ n

theorem symb_le_sigma (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ c r : ℝ, 0 < c ∧ 1 < r ∧
      ∀ n : ℕ, c * r ^ n * symb k (n * Real.pi / (b - a)) ≤ sigma k α a b n

theorem sigma_div_symb_tendsto (hk : 0 < k) (hab : a < b) (α : ℝ) :
    Tendsto (fun n : ℕ => sigma k α a b n / symb k (n * Real.pi / (b - a))) atTop atTop

theorem not_isBigO_symb (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ¬ (sigma k α a b) =O[atTop] fun n : ℕ => symb k (n * Real.pi / (b - a))

theorem not_isEquivalent_symb (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ¬ Asymptotics.IsEquivalent atTop (sigma k α a b)
      fun n : ℕ => symb k (n * Real.pi / (b - a))

theorem sigma_div_symb_tendsto_one (hk : 0 < k) (a : ℝ) (n : ℕ) :
    Tendsto (fun L : ℝ => sigma k 0 a (a + L) n / symb k (n * Real.pi / L)) atTop (𝓝 1)
```

## Theorem 8.1 (main result), (i) to (vi)

(i) `ĉ_n = c_n` for piecewise constant shadows, in the basis `v_n` or `ψ_n`. (ii) For nodes equidistributed for `μ_k`, the
Petersson weights are the only ones that give the mean with respect to `dy`. (iii) `F_0 > F_1 > ⋯` for every `λ > 0`.
(iv) `‖ĝ - ĝ^{(r)}‖² ≤ λ_r^{-2} ‖L_k ĝ‖²` for `ĝ ∈ dom(L_k)`, `r ≥ 1`. (v) For `r ≥ 1`, zero truncation error in the
recency-invariant mode; gap `≥ (k-1)²/4`. (vi) On the whole line `T_PT` is the unique translation-invariant operator with symbol
`|Γ(k/2+iξ)|²/Γ(k)`; on a bounded history it is the compression of that operator, with strictly ordered eigenvalues.
(vii), on storage, is not formalized.

```lean
-- Guarantee.lean
noncomputable def combined (k : ℝ) (N : ℕ) (y : ℕ → ℝ) {M : Fin N → ℕ} (z : Fin N → ℕ → ℝ)
    (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  combination (fun j : Fin N => nodeWeight (fun x => x ^ (2 - k)) y N j)
    fun j => stepShadow (z j) (h j)

lemma memLp_combined (hε : 0 < ε) (hY : ε < Y) (y : ℕ → ℝ) {M : Fin N → ℕ} (z : Fin N → ℕ → ℝ)
    (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d)) :
    MemLp (combined k N y z h) 2 (measK k ε Y)

theorem coeff_combined (hε : 0 < ε) (hY : ε < Y) (y : ℕ → ℝ) {M : Fin N → ℕ} {z : Fin N → ℕ → ℝ}
    (hz : ∀ j, IsPartition ε Y (M j) (z j)) (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d))
    {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc ε Y)) :
    coeff k ε Y v (combined k N y z h) =
      ∑ j : Fin N, nodeWeight (fun x => x ^ (2 - k)) y N j • accumulator k v (z j) (h j)

theorem shadow_token_guarantee (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) :
    -- (i)
    (∀ (N : ℕ) (y : ℕ → ℝ) (h : Fin N → EuclideanSpace ℝ (Fin d)), IsPartition ε Y N y → ∀ n,
      accumulator k (phi k ε Y n) y h = coeff k ε Y (phi k ε Y n) (stepShadow y h) ∧
        accumulator k (psiY k ε Y n) y h = coeff k ε Y (psiY k ε Y n) (stepShadow y h)) ∧
    -- (ii)
    (∀ (ω : ℝ → ℝ) (y : ℕ → ℕ → ℝ), ContinuousOn ω (Set.Icc ε Y) →
      (∀ x ∈ Set.Icc ε Y, 0 < ω x) →
      (∀ N, IsQuantiles (fun x => x ^ (k - 2)) ε Y N (y N)) →
      ((∀ φ, ContinuousOn φ (Set.Icc ε Y) → Tendsto (fun N => ∑ j ∈ Finset.range N,
          ω (y N j) / (∑ i ∈ Finset.range N, ω (y N i)) * φ (y N j)) atTop
            (𝓝 (1 / (Y - ε) * ∫ x in ε..Y, φ x))) ↔
        ∃ c > 0, ∀ x ∈ Set.Icc ε Y, ω x = c * x ^ (2 - k))) ∧
    -- (iii)
    ((∀ n y, 0 < y → ∫ x in ε..Y, (y * x) ^ (1 / 2 : ℝ) * (y + x) ^ (-k) * psiY k ε Y n x *
        x ^ (k - 2) = sigma k 0 (Real.log ε) (Real.log Y) n * psiY k ε Y n y) ∧
      ∀ l : ℝ, 0 < l → StrictAnti fun n => fid (sigma k 0 (Real.log ε) (Real.log Y) n) l) ∧
    -- (iv)
    (∀ (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ), 1 ≤ r →
      (∀ i, RecencyDom k ε Y (fun y => g y i) fun y => g' y i) →
      normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
        (lam k (Real.log (Y / ε)) r ^ 2)⁻¹ *
          ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2)) ∧
    -- (v)
    ((∀ (N : ℕ) (y : ℕ → ℝ) (M : Fin N → ℕ) (z : Fin N → ℕ → ℝ)
        (h : ∀ j, Fin (M j) → EuclideanSpace ℝ (Fin d)) (r : ℕ), 1 ≤ r →
        robinCoeff k ε Y (fun x => combined k N y z h x -
          robinTrunc k ε Y (combined k N y z h) r x) 0 = 0) ∧
      (k - 1) ^ 2 / 4 ≤ lam k (Real.log (Y / ε)) 1 ∧ 0 < (k - 1) ^ 2 / 4) ∧
    -- (vi)
    (∃! T : L2C →L[ℂ] L2C, IsConvolution k T) ∧
    ∀ T : L2C →L[ℂ] L2C,
      (IsConvolution k T ↔ CommutesWithTranslations T ∧ HasSymbol T fun ξ =>
        ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
      (IsConvolution k T →
        (∀ u, ∀ᵐ t ∂(lebI (Real.log ε) (Real.log Y)),
          T ((memLp_extend u).toLp _) t = (Top k 0 (Real.log ε) (Real.log Y) u t : ℂ)) ∧
        StrictAnti (sigma k 0 (Real.log ε) (Real.log Y)))
```

## Section 9, the accumulator for a smooth shadow

The second row of the table of errors: for a smooth shadow with the values at the midpoints of the intervals, the error of
the accumulator is at most `C_n δ²`. The paper gives no proof.

```lean
-- Midpoint.lean
theorem accumulation_midpoint (hε : 0 < ε) (hY : ε < Y) {v : ℝ → ℝ}
    (hv : ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |v z - v w| ≤ K * |z - w|)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : ContDiffOn ℝ 2 g (Icc ε Y)) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsPartition ε Y N y → y 0 = ε → y N = Y →
      (∀ j < N, y (j + 1) - y j ≤ δ) →
      ‖accumulator k v y (fun j : Fin N => g ((y j + y (j + 1)) / 2)) - coeff k ε Y v g‖ ≤
        C * δ ^ 2

lemma lipschitz_phi (hε : 0 < ε) (n : ℕ) :
    ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |phi k ε Y n z - phi k ε Y n w| ≤ K * |z - w|

lemma lipschitz_psiY (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (n : ℕ) :
    ∃ K, ∀ z ∈ Icc ε Y, ∀ w ∈ Icc ε Y, |psiY k ε Y n z - psiY k ε Y n w| ≤ K * |z - w|

theorem accumulation_midpoint_modes (hε : 0 < ε) (hY : ε < Y)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : ContDiffOn ℝ 2 g (Icc ε Y)) (n : ℕ) :
    ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsPartition ε Y N y → y 0 = ε → y N = Y →
      (∀ j < N, y (j + 1) - y j ≤ δ) →
      ‖accumulator k (phi k ε Y n) y (fun j : Fin N => g ((y j + y (j + 1)) / 2)) -
        coeff k ε Y (phi k ε Y n) g‖ ≤ C * δ ^ 2 ∧
      (0 < k → ‖accumulator k (psiY k ε Y n) y (fun j : Fin N => g ((y j + y (j + 1)) / 2)) -
        coeff k ε Y (psiY k ε Y n) g‖ ≤ C * δ ^ 2)
```

## 02, Section 2 (the modes)

The eigenfunction `ψ_0` of `T_PT` is positive on the whole recency axis, `ψ_n` changes its sign exactly `n` times, and the zero of
`ψ_1` is the midpoint of the log-recency axis. On long histories the recency-invariant mode `v_0` is no longer the best-kept
mode of `L_k`.

```lean
-- ShadowKV.lean
theorem kv_modes (hk : 0 < k) {a b : ℝ} (hab : a < b) :
    ((∀ t ∈ Set.Icc a b, 0 < psiFun k 0 a b 0 t) ∨ ∀ t ∈ Set.Icc a b, psiFun k 0 a b 0 t < 0) ∧
      (∀ n, HasNodes (psiFun k 0 a b n) a b n) ∧
      ∀ t ∈ Set.Icc a b, psiFun k 0 a b 1 t = 0 ↔ t = (a + b) / 2
```

```lean
-- LongHistory.lean
theorem ground_not_best_kept (hk : 0 < k) (hk1 : k ≠ 1) (hl : 0 < lam) {n : ℕ} (hn : n ≠ 0) :
    ∃ L₀ : ℝ, ∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y), L₀ ≤ Real.log (Y / ε) →
      ⟪filterOp (opB k ε Y) lam (ground k hε hY), ground k hε hY⟫_ℝ <
        ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ

theorem ground_best_kept_short (hk : 0 < k) (hl : 0 < lam) :
    ∃ L₁ > 0, ∀ {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y), Real.log (Y / ε) ≤ L₁ → ∀ n, n ≠ 0 →
      ⟪filterOp (opB k ε Y) lam (recMode k hε hY n), recMode k hε hY n⟫_ℝ <
        ⟪filterOp (opB k ε Y) lam (ground k hε hY), ground k hε hY⟫_ℝ
```

## 02, Remark 6.2 (conservative fidelity estimates)

In log coordinates `T_K` is `D T_PT D` with `D = e^{-t/2}`, and `D ≥ 1` because the newest session has `y = 1`. Hence
`σ_n(T_K) ≥ σ_n(T_PT)`, and at the same `λ` the tables are lower bounds on the fidelities `F_n(T_K)`.

```lean
-- ShadowKV.lean
theorem kv_conservative (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (hY1 : Y ≤ 1) :
    Top k 1 (Real.log ε) (Real.log Y) = mulD 1 (Real.log ε) (Real.log Y) ∘L
        Top k 0 (Real.log ε) (Real.log Y) ∘L mulD 1 (Real.log ε) (Real.log Y) ∧
      ∀ l : ℝ, 0 < l → ∀ n,
        sigma k 0 (Real.log ε) (Real.log Y) n < sigma k 1 (Real.log ε) (Real.log Y) n ∧
          fid (sigma k 0 (Real.log ε) (Real.log Y) n) l <
            fid (sigma k 1 (Real.log ε) (Real.log Y) n) l
```

## 02, Section 7.2

The ratio of the dilation spectral densities of two layers, `M(ξ) = |Γ(k₁/2+iξ)|²/|Γ(k₂/2+iξ)|²`, satisfies
`M(ξ) ~ C ξ^{k₁-k₂}` for large `ξ`. The constant is `C = 1`.

```lean
-- Asymptotics.lean
theorem layer_ratio_isEquivalent {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    Asymptotics.IsEquivalent (cocompact ℝ)
      (fun ξ : ℝ => ‖Gamma (k₁ / 2 + ξ * I)‖ ^ 2 / ‖Gamma (k₂ / 2 + ξ * I)‖ ^ 2)
      fun ξ => |ξ| ^ (k₁ - k₂)
```

## 02, Theorem A.1

For `g_S = ∑_j h_j 1_{[y_{j-1}, y_j)}`: `ĉ_n = ∑_j h_j ∫_{y_{j-1}}^{y_j} ψ_n y^{k-2} dy = c_n` exactly, and likewise with `v_n` in
place of `ψ_n`.

```lean
-- ShadowKV.lean
theorem kv_accumulation (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (∑ j : Fin N, (∫ z in y j..y (j + 1), psiY k ε Y n z * z ^ (k - 2)) • h j =
      ∫ z in ε..Y, (psiY k ε Y n z * z ^ (k - 2)) • stepShadow y h z) ∧
    ∑ j : Fin N, (∫ z in y j..y (j + 1), phi k ε Y n z * z ^ (k - 2)) • h j =
      ∫ z in ε..Y, (phi k ε Y n z * z ^ (k - 2)) • stepShadow y h z
```

## 02, Theorem A.2 and the text after it

With the Petersson weights at the `(j-1/2)/N` quantiles of `μ_k`, `∑_j w_j φ(y_j)` is the mean of `φ ∈ C²` with respect to
`dy`, up to `O(δ²)`. Among weights proportional to a continuous positive function of `y_j` they are the only ones whose sums
tend to that mean for every continuous `φ`. For sessions equally spaced in time the weights `y_j^{k-1}` give the mean
with respect to `dμ_k`, and these are the Petersson weights exactly at `k = 3/2`.

```lean
-- ShadowKV.lean
theorem kv_weights (hε : 0 < ε) (hY : ε < Y) (k : ℝ) :
    (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Icc ε Y) →
      ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles (fun y => y ^ (k - 2)) ε Y N y →
        IsGreatest (spacings y N) δ →
        |∑ j ∈ Finset.range N, y j ^ (2 - k) / (∑ i ∈ Finset.range N, y i ^ (2 - k)) * φ (y j) -
          1 / (Y - ε) * ∫ z in ε..Y, φ z| ≤ C * δ ^ 2) ∧
    ∀ (ω : ℝ → ℝ) (y : ℕ → ℕ → ℝ), ContinuousOn ω (Set.Icc ε Y) →
      (∀ x ∈ Set.Icc ε Y, 0 < ω x) →
      (∀ N, IsQuantiles (fun x => x ^ (k - 2)) ε Y N (y N)) →
      ((∀ φ, ContinuousOn φ (Set.Icc ε Y) → Tendsto (fun N => ∑ j ∈ Finset.range N,
          ω (y N j) / (∑ i ∈ Finset.range N, ω (y N i)) * φ (y N j)) atTop
            (𝓝 (1 / (Y - ε) * ∫ x in ε..Y, φ x))) ↔
        ∃ c > 0, ∀ x ∈ Set.Icc ε Y, ω x = c * x ^ (2 - k))

theorem kv_equal_spacing (hε : 0 < ε) (hY : ε < Y) (k : ℝ) :
    (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Icc ε Y) →
      ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles (fun y => 1 / y) ε Y N y →
        IsGreatest (spacings y N) δ →
        |∑ j ∈ Finset.range N, y j ^ (k - 1) / (∑ i ∈ Finset.range N, y i ^ (k - 1)) * φ (y j) -
          (∫ z in ε..Y, φ z * z ^ (k - 2)) / ∫ z in ε..Y, z ^ (k - 2)| ≤ C * δ ^ 2) ∧
    ((∃ c, ∀ y ∈ Set.Icc ε Y, y ^ (k - 1) = c * y ^ (2 - k)) ↔ k = 3 / 2)
```

## 02, Theorem A.3

`F_n = σ_n/(σ_n+λ)` is strictly decreasing in `n` for every `λ > 0`. (Proof: the eigenvalues are positive and simple, and
the `n`-th eigenfunction has exactly `n` zeros, for `T_K` and for `T_PT`.)

```lean
-- ShadowKV.lean
theorem kv_hierarchy (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} :
    (EigenSeq (opB k ε Y) σ ψ → (∀ n, 0 < σ n) ∧ StrictAnti σ ∧
      (∀ n, HasNodes (efun (measK k ε Y) (kerB k) (σ n) (ψ n)) ε Y n) ∧
        ∀ l, 0 < l → StrictAnti fun n => σ n / (σ n + l)) ∧
    (EigenSeq (opK k ε Y) σ ψ → (∀ n, 0 < σ n) ∧ StrictAnti σ ∧
      (∀ n, HasNodes (efun (measK k ε Y) (kerK k) (σ n) (ψ n)) ε Y n) ∧
        ∀ l, 0 < l → StrictAnti fun n => σ n / (σ n + l))
```

## 02, Theorem A.4, and the text after it

For `ĝ ∈ dom(L_k)` and `r ≥ 1`, `‖ĝ - ĝ^{(r)}‖² ≤ λ_r^{-2} ‖L_k ĝ‖²` with `λ_r = (k-1)²/4 + r²π²/L²`. The error decays as
`O(r^{-4})`. For `r = 0` the inequality is false. The step shadow of Theorem A.1 has jumps and is not in
`dom(L_k)`; its truncation error is `O(r^{-1})`.

```lean
-- ShadowKV.lean
theorem kv_truncation (hε : 0 < ε) (hY : ε < Y) {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, RecencyDom k ε Y (fun y => g y i) fun y => g' y i) :
    (∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
      (((k - 1) ^ 2 / 4 + r ^ 2 * Real.pi ^ 2 / Real.log (Y / ε) ^ 2) ^ 2)⁻¹ *
        ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2)) ∧
    ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤ C / r ^ 4

theorem kv_truncation_false_at_zero (hε : 0 < ε) (hY : ε < Y) :
    ∃ g g' : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ i, RecencyDom k ε Y (fun y => g y i) fun y => g' y i) ∧
      ∀ C : ℝ, C * ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2) <
        normSq k ε Y fun y => g y - robinTrunc k ε Y g 0 y

theorem kv_step_shadow (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∀ i j : Fin N, (j : ℕ) = i + 1 → y i < y (i + 1) → y (i + 1) < y (i + 2) → h i ≠ h j →
      ∃ l, ¬ ∃ u u', RecencyDom k ε Y u u' ∧
        (fun z => stepShadow y h z l) =ᵐ[volume.restrict (Set.Ioc ε Y)] u) ∧
    ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun z => stepShadow y h z -
      robinTrunc k ε Y (stepShadow y h) r z) ≤ C / r
```

## 02, Theorem A.5 and the text after it

Decompose `R = R_0 v_0 + R_⊥`. (a) `‖R_0‖ ≤ ‖R‖`; (b) `‖R_⊥‖² ≤ λ_1^{-1} ⟨L_k R, R⟩` for `R` in the form domain; (c)
`λ_1 ≥ (k-1)²/4`; (d) for `r ≥ 1`, truncation contributes zero ground-state error. Truncation in the basis `ψ_n` with
`r ≥ 1` keeps the coefficient on `ψ_0` exactly, and `F_0 > F_n`.

```lean
-- ShadowKV.lean
theorem kv_ground_state (hε : 0 < ε) (hY : ε < Y) :
    (∀ R : ℝ → EuclideanSpace ℝ (Fin d), MemLp R 2 (muP k ε Y) →
      ‖robinCoeff k ε Y R 0‖ ≤ √(normSq k ε Y R)) ∧
    (∀ R : ℝ → EuclideanSpace ℝ (Fin d), FormDom k ε Y R →
      normSq k ε Y (fun y => R y - phi k ε Y 0 y • robinCoeff k ε Y R 0) ≤
        (lam k (Real.log (Y / ε)) 1)⁻¹ * energy k ε Y R) ∧
    (∀ R R' : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ i, RecencyDom k ε Y (fun y => R y i) fun y => R' y i) → FormDom k ε Y R ∧
        energy k ε Y R =
          ∑ i, ∫ y in ε..Y, recencyOp k (fun y => R' y i) y * R y i * y ^ (k - 2)) ∧
    (k - 1) ^ 2 / 4 ≤ lam k (Real.log (Y / ε)) 1 ∧
    ∀ R : ℝ → EuclideanSpace ℝ (Fin d), MemLp R 2 (muP k ε Y) → ∀ r : ℕ, 1 ≤ r →
      robinCoeff k ε Y (fun y => R y - robinTrunc k ε Y R r y) 0 = 0

theorem kv_subject (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opB k ε Y) σ ψ) {l : ℝ} (hl : 0 < l)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 (measK k ε Y)) {r : ℕ} (hr : 1 ≤ r) :
    modeCoeff ψ (modeTrunc ψ g r) 0 = modeCoeff ψ g 0 ∧ ∀ n, 1 ≤ n → fid (σ n) l < fid (σ 0) l
```

## 02, Theorem A.6(a)

On the whole line, `T_PT` is the unique bounded operator that commutes with translations and has symbol `σ̂`. It equals
`h(L_k)` with `h(λ) = |Γ(k/2+i√(λ-V_0))|²/Γ(k)`, `V_0 = (k-1)²/4`, and `σ̂` is strictly decreasing in `|ξ|`.

```lean
-- ShadowKV.lean
theorem kv_symbol (hk : 0 < k) :
    (∃! T : L2C →L[ℂ] L2C, IsConvolution k T) ∧ (∃! R : L2C →L[ℂ] L2C, IsResolvent k R) ∧
      (∀ T : L2C →L[ℂ] L2C, IsConvolution k T ↔ CommutesWithTranslations T ∧ HasSymbol T fun ξ =>
        ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
      (∀ T R : L2C →L[ℂ] L2C, IsConvolution k T → IsResolvent k R → T = cfc (hresC k) R) ∧
      (∀ x : ℝ, 0 < x → x ≤ (1 + V0 k)⁻¹ → hresC k x = ((‖Complex.Gamma (k / 2 +
        √(1 / x - 1 - V0 k) * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
      ∀ ξ η : ℝ, |ξ| < |η| → ‖Complex.Gamma (k / 2 + η * Complex.I)‖ ^ 2 / Real.Gamma k <
        ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k
```

## 02, Theorem A.6(b)

On `[a, b]`, `T_PT` is the compression of that operator. Its eigenvalues are simple and decay geometrically, and they are
strictly ordered. It does not commute with `L_k`, and neither does `T_K`.

```lean
-- ShadowKV.lean
theorem kv_bounded (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) :
    (∀ T : L2C →L[ℂ] L2C, IsConvolution k T → ∀ u, ∀ᵐ t ∂(lebI (Real.log ε) (Real.log Y)),
      T ((memLp_extend u).toLp _) t = (Top k 0 (Real.log ε) (Real.log Y) u t : ℂ)) ∧
    (∀ n u, Top k 0 (Real.log ε) (Real.log Y) u = sigma k 0 (Real.log ε) (Real.log Y) n • u →
      ∃ c : ℝ, u = c • psi k 0 (Real.log ε) (Real.log Y) n) ∧
    StrictAnti (sigma k 0 (Real.log ε) (Real.log Y)) ∧
    (∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, sigma k 0 (Real.log ε) (Real.log Y) n ≤ C * q ^ n) ∧
    ¬ CommutesWithRecency k ε Y (opB k ε Y) ∧ ¬ CommutesWithRecency k ε Y (opK k ε Y)
```

## 02, Theorem A.6(c)

The reproducing kernel spaces of `T_PT` and `T_K` consist of functions analytic in the strip `|Im t| < π/2`.

```lean
-- ShadowKV.lean
theorem kv_analytic (hk : 0 < k) {a b : ℝ} (α : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]
    (hH : IsKernelSpace (aKer k α) a b H) (f : H) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {t | |t.im| < Real.pi / 2} ∧
      ∀ t : Set.Icc a b, F (t : ℝ) = f t
```

## 02, Remark A.7 (`T_K` is not the Green's function of `L_k`)

The Green's function of `L_k` has eigenvalues `1/λ_n`, while `σ_n λ_n → 0`, at least geometrically. The numerical values are
not formalized.

```lean
-- ShadowKV.lean
theorem kv_not_green (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ IsLeftInverse k ε Y (opK k ε Y) ∧ ¬ IsRightInverse k ε Y (opK k ε Y) ∧
      ∀ σ ψ, EigenSeq (opK k ε Y) σ ψ →
        Tendsto (fun n => σ n * lam k (Real.log (Y / ε)) n) atTop (𝓝 0) ∧
          ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, σ n * lam k (Real.log (Y / ε)) n ≤ C * q ^ n
```

## 02, Theorem B.1(d) (the weight 1)

At `k = 1` the ground state `v_0` of `L_1` is constant. `T_PT` does not take it to a multiple of itself, because
`∫_a^b (2cosh((t-s)/2))^{-1} ds` is larger at the midpoint `t = (a+b)/2` than at `t = a`. So `T_PT` does not commute with `L_1`, and it is not a
function of `L_1`. `opB_not_commute_all` joins this with the case `k ≠ 1`, so the statement holds for every `k > 0`. For `T_K` it is
`opK_not_commute`, for every `k > 0`. The formulas of the paper for `T_PT 1` and `T_K 1` are not formalized.

```lean
-- WeightOne.lean
lemma ptKer_one_eq (t s : ℝ) : ptKer 1 t s = (2 * Real.cosh ((t - s) / 2))⁻¹

lemma ptKer_one_integral_lt {a b : ℝ} (hab : a < b) :
    ∫ s in a..b, ptKer 1 a s < ∫ s in a..b, ptKer 1 ((a + b) / 2) s

theorem ground_not_eigen_opB_one {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (c : ℝ) :
    opB 1 ε Y (ground 1 hε hY) ≠ c • ground 1 hε hY

theorem opB_not_commute_one {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ¬ CommutesWithRecency 1 ε Y (opB 1 ε Y) ∧ ¬ IsFunctionOfRecency 1 ε Y (opB 1 ε Y)

theorem opB_not_commute_all {k ε Y : ℝ} (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ CommutesWithRecency k ε Y (opB k ε Y) ∧ ¬ IsFunctionOfRecency k ε Y (opB k ε Y)
```

## 02, Theorem B.1(a), (b), (c) and (e), and Proposition B.2 (the weight 1)

These are cases `k = 1` of theorems above, as far as they are formalized. (a) `kv_symbol`, with the closed form of the symbol
`σ̂(ξ) = |Γ(1/2+iξ)|² = π/cosh(πξ)`, which is the lemma printed here. (b) `compression` and `kv_hierarchy`. (c) `bounded_spectrum`, `progressive_resolution` in
[`ContextShadow`](../ContextShadow/CORRESPONDENCE.md) for the continuity in `L` and the limit `0`, and `hasSum_sigma_zero` in
[`KernelCertificates`](../KernelCertificates/CORRESPONDENCE.md) for `∑ σ_n = 2^{-k} L`, which is `L/2` here. (e) Only that the functions of the two spaces are analytic
in the strip, `kv_analytic`. Proposition B.2: `kv_accumulation`, `kv_weights`, `kv_hierarchy`, `kv_truncation`, `kv_ground_state` and `kv_conservative`. Not formalized are
the sum of the squares and the explicit bound in (c), the Hardy space and the minimizer in (e), and the tables.

```lean
-- Asymptotics.lean
lemma norm_Gamma_half_sq (ξ : ℝ) :
    ‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * ξ)
```
