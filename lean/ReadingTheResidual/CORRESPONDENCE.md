# Reading the Residual: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`kl-shampoo-gindikin-bridge`](https://github.com/johnzfitch/kl-shampoo-gindikin-bridge). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Equation (1) (the Thompson metric)

`d_T(A,B) = ‖log(A^{-1/2} B A^{-1/2})‖_op`, the largest `|log λ|` over the eigenvalues of the argument; the worst relative discrepancy over all directions. The Lean file also proves that it is a metric.

```lean
-- Thompson.lean
noncomputable def thompson (A B : Matrix n n ℝ) : ℝ :=
  ‖CFC.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)‖

theorem isGreatest_norm_log [Nonempty n] (hM : M.PosDef) :
    IsGreatest ((fun x => |Real.log x|) '' spectrum ℝ M) ‖CFC.log M‖

theorem thompson_directions (hA : A.PosDef) (hB : B.PosDef) (v : n → ℝ) :
    Real.exp (-thompson A B) * (v ⬝ᵥ A *ᵥ v) ≤ v ⬝ᵥ B *ᵥ v ∧
      v ⬝ᵥ B *ᵥ v ≤ Real.exp (thompson A B) * (v ⬝ᵥ A *ᵥ v)

theorem thompson_le_iff (hA : A.PosDef) (hB : B.PosDef) {η : ℝ} (hη : 0 ≤ η) :
    thompson A B ≤ η ↔ Real.exp (-η) • A ≤ B ∧ B ≤ Real.exp η • A

theorem thompson_comm (hA : A.PosDef) (hB : B.PosDef) : thompson A B = thompson B A

theorem thompson_eq_zero_iff (hA : A.PosDef) (hB : B.PosDef) : thompson A B = 0 ↔ A = B

theorem thompson_triangle (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    thompson A C ≤ thompson A B + thompson B C
```

## Equation (2) (congruence invariance)

`d_T(G A Gᵀ, G B Gᵀ) = d_T(A,B)` for any invertible `G`.

```lean
-- Thompson.lean
theorem thompson_congruence (hA : A.PosDef) (hB : B.PosDef) (hG : IsUnit G) :
    thompson (G * A * Gᵀ) (G * B * Gᵀ) = thompson A B
```

## Theorem 2.1 (exact backward certificate, and the universal factor 1/2)

Let `S, W` be positive definite. Then `W` is the exact inverse square root of `W^{-2}`; (3) `d_T(S, W^{-2}) = ‖log(WSW)‖_op`; (4) `d_T(W, S^{-1/2}) ≤ ½ ‖log(WSW)‖_op`, with equality whenever `W` commutes with `S`.

```lean
-- Certificate.lean
theorem isInvSqrt (hW : W.PosDef) : (CFC.sqrt (W ^ 2)⁻¹)⁻¹ = W

theorem thompson_backward (hS : S.PosDef) (hW : W.PosDef) :
    thompson S (W ^ 2)⁻¹ = ‖CFC.log (W * S * W)‖

theorem thompson_forward (hS : S.PosDef) (hW : W.PosDef) :
    thompson W (CFC.sqrt S)⁻¹ ≤ 1 / 2 * ‖CFC.log (W * S * W)‖

theorem thompson_forward_eq (hS : S.PosDef) (hW : W.PosDef) (h : Commute W S) :
    thompson W (CFC.sqrt S)⁻¹ = 1 / 2 * ‖CFC.log (W * S * W)‖

theorem chain_not_equality : ∃ S W : Matrix (Fin 1) (Fin 1) ℝ,
    S.PosDef ∧ W.PosDef ∧ Commute W S ∧ (W ^ 2)⁻¹ ≠ Real.exp (thompson S (W ^ 2)⁻¹) • S
```

## Equation (5) (the gain of classical Newton-Schulz)

For `f(p) = ¼ p (3-p)²`, `d log f / d log p = 3(1-p)/(3-p)`. It tends to `1` as `p ↓ 0` and first reaches `½` at `p = 3/5`.

```lean
-- Iteration.lean
noncomputable def schulz (p : ℝ) : ℝ := 1 / 4 * p * (3 - p) ^ 2

noncomputable def logGain (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  deriv (fun t => Real.log (f (Real.exp t))) (Real.log p)

theorem logGain_eq {f : ℝ → ℝ} {f' p : ℝ} (hp : 0 < p) (hf : HasDerivAt f f' p) (h0 : f p ≠ 0) :
    logGain f p = p * f' / f p

theorem logGain_schulz {p : ℝ} (hp : 0 < p) (h3 : p ≠ 3) :
    logGain schulz p = 3 * (1 - p) / (3 - p)

theorem tendsto_logGain_schulz : Tendsto (logGain schulz) (𝓝[>] 0) (𝓝 1)

theorem logGain_schulz_strictAntiOn : StrictAntiOn (logGain schulz) (Set.Ioo 0 3)

theorem logGain_schulz_half :
    logGain schulz (3 / 5) = 1 / 2 ∧ ∀ p, 0 < p → p < 3 / 5 → 1 / 2 < logGain schulz p
```

## Equation (6) (the coupled scheme)

`Y₀ = S/L`, `Z₀ = I`, `P_k = Z_k Y_k`, `Q_k = a_k I + b_k P_k`, `Y_{k+1} = Y_k Q_k`, `Z_{k+1} = Q_k Z_k`; and `W_k = Z_k/√L`.

```lean
-- Iteration.lean
noncomputable def coupled (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) :
    ℕ → Matrix n n ℝ × Matrix n n ℝ
  | 0 => (L⁻¹ • S, 1)
  | k + 1 =>
    ((coupled S L a b k).1 * (a k • 1 + b k • ((coupled S L a b k).2 * (coupled S L a b k).1)),
      (a k • 1 + b k • ((coupled S L a b k).2 * (coupled S L a b k).1)) * (coupled S L a b k).2)

noncomputable def iterY (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  (coupled S L a b k).1

noncomputable def iterZ (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  (coupled S L a b k).2

noncomputable def iterP (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  iterZ S L a b k * iterY S L a b k

noncomputable def iterQ (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  a k • 1 + b k • iterP S L a b k

noncomputable def iterW (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) : Matrix n n ℝ :=
  (√L)⁻¹ • iterZ S L a b k
```

## Lemma 2.2 (the invariant and the residual)

`Y_k = (S/L) Z_k` for every `k`; (7) `P_k = W_k S W_k` and `P_{k+1} = P_k Q_k²`.

```lean
-- Iteration.lean
theorem iterY_eq : iterY S L a b k = (L⁻¹ • S) * iterZ S L a b k

theorem iterP_eq_residual (hL : 0 < L) :
    iterP S L a b k = iterW S L a b k * S * iterW S L a b k

theorem iterP_succ : iterP S L a b (k + 1) = iterP S L a b k * iterQ S L a b k ^ 2
```

## Text after Lemma 2.2

`P_k` is the residual of Theorem 2.1, and every eigenvalue of `P` evolves independently under the scalar map `p ↦ p (a_k + b_k p)²`.

```lean
-- Iteration.lean
noncomputable def step (a b : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ := P * (a • 1 + b • P) ^ 2

def scalarStep (a b p : ℝ) : ℝ := p * (a + b * p) ^ 2

theorem iterP_succ_eq_step (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    iterP S L a b (k + 1) = step (a k) (b k) (iterP S L a b k)

theorem step_mulVec (a b : ℝ) {P : Matrix n n ℝ} {v : n → ℝ} {p : ℝ} (h : P *ᵥ v = p • v) :
    step a b P *ᵥ v = scalarStep a b p • v

theorem step_eq_cfc (a b : ℝ) {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    step a b P = cfc (scalarStep a b) P

theorem spectrum_iterP_succ {S : Matrix n n ℝ} (hS : S.IsHermitian) (L : ℝ) (a b : ℕ → ℝ)
    (k : ℕ) : spectrum ℝ (iterP S L a b (k + 1)) =
      scalarStep (a k) (b k) '' spectrum ℝ (iterP S L a b k)

def orbit (a b : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | k + 1 => scalarStep (a k) (b k) (orbit a b p k)

theorem spectrum_iterP {S : Matrix n n ℝ} (hS : S.IsHermitian) (L : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    spectrum ℝ (iterP S L a b k) = (fun p => orbit a b p k) '' spectrum ℝ (L⁻¹ • S)

theorem iterP_mulVec (S : Matrix n n ℝ) (L : ℝ) (a b : ℕ → ℝ) {v : n → ℝ} {p : ℝ}
    (h : (L⁻¹ • S) *ᵥ v = p • v) (k : ℕ) : iterP S L a b k *ᵥ v = orbit a b p k • v
```

```lean
-- Certificate.lean
theorem thompson_coupled (hS : S.PosDef) {L : ℝ} (hL : 0 < L) (a b : ℕ → ℝ) (k : ℕ)
    (hW : (iterW S L a b k).PosDef) :
    thompson S (iterW S L a b k ^ 2)⁻¹ = ‖CFC.log (iterP S L a b k)‖ ∧
      thompson (iterW S L a b k) (CFC.sqrt S)⁻¹ = 1 / 2 * ‖CFC.log (iterP S L a b k)‖

theorem posDef_iterW (S : Matrix n n ℝ) {L : ℝ} (hL : 0 < L) (a b : ℕ → ℝ) (k : ℕ)
    (hQ : ∀ j < k, (iterQ S L a b j).PosDef) : (iterW S L a b k).PosDef
```

## Equation (8) (the surrogate) and the text after it

If `δ = ‖I - R‖_op < 1` then `‖log R‖_op ≤ -log(1-δ)`, and `‖I-R‖_op ≤ ‖I-R‖_F`. The first bound exceeds the true value by at most the factor `-log(1-δ)/log(1+δ) = 1 + δ + O(δ²)`; the second can lose a factor up to `√d`.

```lean
-- Frobenius.lean
def frobSq (M : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

noncomputable def frob (M : Matrix m n ℝ) : ℝ := √(frobSq M)

theorem frob_eq_norm (M : Matrix m n ℝ) : frob M = ‖M‖
```

```lean
-- Certificate.lean
theorem norm_log_le_surrogate (hR : R.IsHermitian) (h : ‖1 - R‖ < 1) :
    ‖CFC.log R‖ ≤ -Real.log (1 - ‖1 - R‖)

theorem norm_le_frob (M : Matrix n n ℝ) : ‖M‖ ≤ frob M

theorem norm_log_le_frob (hR : R.IsHermitian) (h : frob (1 - R) < 1) :
    ‖CFC.log R‖ ≤ -Real.log (1 - frob (1 - R))

theorem log_le_norm_log (hR : R.IsHermitian) (h : ‖1 - R‖ < 1) :
    Real.log (1 + ‖1 - R‖) ≤ ‖CFC.log R‖

theorem surrogate_le_factor_mul (hR : R.IsHermitian) (h : ‖1 - R‖ < 1) (h0 : 1 ≠ R) :
    -Real.log (1 - ‖1 - R‖) ≤
      -Real.log (1 - ‖1 - R‖) / Real.log (1 + ‖1 - R‖) * ‖CFC.log R‖

theorem surrogate_factor :
    (fun δ : ℝ => -Real.log (1 - δ) / Real.log (1 + δ) - (1 + δ)) =O[𝓝[>] 0] fun δ => δ ^ 2

theorem frob_le_sqrt_card_mul_norm (M : Matrix n n ℝ) :
    frob M ≤ √(Fintype.card n) * ‖M‖

theorem frob_one : frob (1 : Matrix n n ℝ) = √(Fintype.card n)
```

## Sections 3.1 and 3.2 (the floor in exact arithmetic)

In exact arithmetic the ten steps bottom out at `5.89·10^-5` for `κ` from `10²` to `10^6`, and at `3.39·10^-5` for `S = I`. One more classical step brings this to `2.6·10^-9` and `8.61·10^-10`.

```lean
-- Schedule.lean
noncomputable def scheduleFloor (N : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun p => |Real.log (orbit cansA cansB p N)|) '' Icc (1 / (1.01 * κ)) (1 / 1.01))

theorem cans_floor {κ : ℝ} (h1 : 100 ≤ κ) (h2 : κ ≤ 10 ^ 6) :
    |scheduleFloor 10 κ - 5.89e-5| < 5e-8 ∧ |scheduleFloor 11 κ - 2.6e-9| < 1e-11

theorem cans_floor_identity :
    |(|Real.log (orbit cansA cansB (1 / 1.01) 10)|) - 3.39e-5| < 5e-8 ∧
      |(|Real.log (orbit cansA cansB (1 / 1.01) 11)|) - 8.61e-10| < 5e-13

theorem cans_backward_error {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {L : ℝ} (hL : 0 < L)
    (h : spectrum ℝ (L⁻¹ • S) ⊆ Icc (1 / (1.01 * 10 ^ 6)) (1 / 1.01)) :
    (iterW S L cansA cansB 10).PosDef ∧
      thompson S (iterW S L cansA cansB 10 ^ 2)⁻¹ ≤ 5.895e-5 ∧
      thompson (iterW S L cansA cansB 10) (CFC.sqrt S)⁻¹ ≤ 5.895e-5 / 2
```

## Section 3.2 (one classical step)

The step `(3/2, -1/2)` squares the error: `E ↦ -¾ E²`.

```lean
-- Iteration.lean
theorem step_classical (E : Matrix n n ℝ) :
    step (3 / 2) (-1 / 2) (1 + E) = 1 - (3 / 4 : ℝ) • E ^ 2 + (1 / 4 : ℝ) • E ^ 3
```

## Section 3.3 (fixed points and the slope at the origin)

`P = I` is a fixed point of step `k` iff `(a_k + b_k)² = 1`, that is `a_k + b_k = ±1`. The slope of the composite at the origin is `∏ a_k²`.

```lean
-- Iteration.lean
theorem step_one_iff [Nonempty n] (a b : ℝ) :
    step a b (1 : Matrix n n ℝ) = 1 ↔ (a + b) ^ 2 = 1

theorem step_one_iff' [Nonempty n] (a b : ℝ) :
    step a b (1 : Matrix n n ℝ) = 1 ↔ a + b = 1 ∨ a + b = -1

theorem deriv_orbit_zero (a b : ℕ → ℝ) (N : ℕ) :
    deriv (fun x => orbit a b x N) 0 = ∏ j ∈ range N, a j ^ 2
```

## Section 3.3 (the ten steps) and equation (9)

`P = I` is a fixed point of the last step only, and approximately of the second-to-last. (9) `max |d log F / d log p| ≈ 0.172` over `p₀ ∈ [10^-6, 1/1.01]`. The slope at the origin is `∏ a_k² = 9 317 915.9`, and at `p₀ = 1/F'(0)` the composite returns `F = 0.6357`, an error of `20.3%` in the root.

```lean
-- Schedule.lean
noncomputable def cansA : ℕ → ℝ
  | 0 => 5.182503604966906
  | 1 => 2.586120737395915
  | 2 => 2.567364126726186
  | 3 => 2.520560084348265
  | 4 => 2.410759275435182
  | 5 => 2.1883348130094173
  | 6 => 1.8595760874873613
  | 7 => 1.589020160467417
  | 8 => 1.5051653981684994
  | _ => 1.5

noncomputable def cansB : ℕ → ℝ
  | 0 => -5.178098480082684
  | 1 => -0.6479542005271643
  | 2 => -0.6454968804392178
  | 3 => -0.6393528082067044
  | 4 => -0.6248683598710716
  | 5 => -0.5952022073798908
  | 6 => -0.5504490972723968
  | 7 => -0.5126569802066718
  | 8 => -0.5007377068751799
  | _ => -0.5

theorem cans_fixed_point {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    (hk : k < 10) : step (cansA k) (cansB k) (1 : Matrix n n ℝ) = 1 ↔ k = 9

theorem cans_near_fixed_point : |cansA 8 + cansB 8 - 1| < 0.005 ∧
    ∀ k < 8, 0.07 < |cansA k + cansB k - 1|

theorem cans_gain :
    (∀ p ∈ Icc (10 ^ (-6 : ℤ) : ℝ) (1 / 1.01),
      |logGain (fun q => orbit cansA cansB q 10) p| ≤ 0.1725) ∧
    ∃ p ∈ Icc (10 ^ (-6 : ℤ) : ℝ) (1 / 1.01),
      0.1715 ≤ |logGain (fun q => orbit cansA cansB q 10) p|

theorem cans_slope :
    deriv (fun p => orbit cansA cansB p 10) 0 = ∏ j ∈ Finset.range 10, cansA j ^ 2 ∧
      |deriv (fun p => orbit cansA cansB p 10) 0 - 9317915.9| < 0.05

theorem cans_at_inverse_slope :
    |orbit cansA cansB (1 / ∏ j ∈ Finset.range 10, cansA j ^ 2) 10 - 0.6357| < 0.00005 ∧
      |1 - √(orbit cansA cansB (1 / ∏ j ∈ Finset.range 10, cansA j ^ 2) 10) - 0.203| < 0.0005
```

## Equation (10) and the text after it (reach at a tolerance)

`κ_max(ε) = sup {κ : sup |log F(p)| ≤ 2ε over p ∈ [1/(1.01κ), 1/1.01]}`. The ten steps are worth `21` classical steps at `ε = 10^-2, 10^-3, 10^-4, 5·10^-5`, and `20` at `ε = 10^-1`.

```lean
-- Schedule.lean
def reachSet (F : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {κ : ℝ | ∀ p ∈ Set.Icc (1 / (1.01 * κ)) (1 / 1.01), |Real.log (F p)| ≤ 2 * ε}

noncomputable def reach (F : ℝ → ℝ) (ε : ℝ) : ℝ := sSup (reachSet F ε)

noncomputable def classical (n : ℕ) (p : ℝ) : ℝ := orbit (fun _ => 3 / 2) (fun _ => -1 / 2) p n

theorem cans_worth_21 {ε : ℝ} (hε : ε ∈ ({1e-2, 1e-3, 1e-4, 5e-5} : Set ℝ)) (n : ℕ) :
    reach (fun p => orbit cansA cansB p 10) ε ≤ reach (classical n) ε ↔ 21 ≤ n

theorem cans_worth_20 (n : ℕ) :
    reach (fun p => orbit cansA cansB p 10) 1e-1 ≤ reach (classical n) 1e-1 ↔ 20 ≤ n
```

## Remark 3.1 (a note on perturbation gains)

`Λ_k = ∏_{j≥k} (a_j + 3b_j p_j)/(a_j + b_j p_j)` is the gain of an infinitesimal relative perturbation of one eigenvalue. The Fréchet derivative of `F(P) = P(aI+bP)²` acts diagonally on the modes `E_{ij}` with multiplier `μ(p_i,p_j) = a² + 2ab(p_i+p_j) + b²(p_i² + p_i p_j + p_j²)`; the scalar law is the case `i = j` in log coordinates. An absolute perturbation of size `u‖P_k‖_F` has the relative size `u‖P_k‖_F/λ_min(P_k) ≥ u κ(P_k)` at the bottom of the spectrum.

```lean
-- Iteration.lean
theorem logGain_scalarStep {a b p : ℝ} (hp : 0 < p) (h : a + b * p ≠ 0) :
    logGain (scalarStep a b) p = (a + 3 * b * p) / (a + b * p)

def compositeFrom (a b : ℕ → ℝ) (k N : ℕ) (p : ℝ) : ℝ :=
  orbit (fun j => a (k + j)) (fun j => b (k + j)) p N

theorem logGain_composite (a b : ℕ → ℝ) {p : ℝ} (k N : ℕ) (hp : 0 < orbit a b p k)
    (h : ∀ j ∈ range N, a (k + j) + b (k + j) * orbit a b p (k + j) ≠ 0) :
    logGain (compositeFrom a b k N) (orbit a b p k) =
      ∏ j ∈ range N, (a (k + j) + 3 * b (k + j) * orbit a b p (k + j)) /
        (a (k + j) + b (k + j) * orbit a b p (k + j))

def multiplier (a b p q : ℝ) : ℝ :=
  a ^ 2 + 2 * a * b * (p + q) + b ^ 2 * (p ^ 2 + p * q + q ^ 2)

noncomputable def stepDeriv (a b : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun H := H * (a • 1 + b • P) ^ 2 +
    P * ((b • H) * (a • 1 + b • P) + (a • 1 + b • P) * (b • H))
  map_add' H K := by simp only [add_mul, mul_add, smul_add]; abel
  map_smul' c H := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, RingHom.id_apply, smul_comm b c]
    rw [← smul_add c, mul_smul_comm]

theorem hasFDerivAt_step (a b : ℝ) (P : Matrix n n ℝ) :
    HasFDerivAt (step a b) (LinearMap.toContinuousLinearMap (stepDeriv a b P)) P

theorem fderiv_step_mode (a b : ℝ) {P : Matrix n n ℝ} {u v : n → ℝ} {p q : ℝ}
    (hu : P *ᵥ u = p • u) (hv : v ᵥ* P = q • v) :
    fderiv ℝ (step a b) P (vecMulVec u v) = multiplier a b p q • vecMulVec u v

theorem fderiv_step_eigenbasis (a b : ℝ) {P : Matrix n n ℝ} (hP : P.IsHermitian) (i j : n) :
    fderiv ℝ (step a b) P (vecMulVec (hP.eigenvectorBasis i) (hP.eigenvectorBasis j)) =
      multiplier a b (hP.eigenvalues i) (hP.eigenvalues j) •
        vecMulVec (hP.eigenvectorBasis i) (hP.eigenvectorBasis j)

theorem multiplier_self {a b p : ℝ} (hp : 0 < p) (h : a + b * p ≠ 0) :
    p * multiplier a b p p / scalarStep a b p = (a + 3 * b * p) / (a + b * p) ∧
      multiplier a b p p = deriv (scalarStep a b) p
```

```lean
-- Certificate.lean
theorem relative_size_frob {P : Matrix n n ℝ} (hP : P.PosDef) {lo hi : ℝ}
    (hlo : IsLeast (spectrum ℝ P) lo) (hhi : IsGreatest (spectrum ℝ P) hi) :
    hi / lo ≤ frob P / lo ∧ frob P / lo ≤ √(Fintype.card n) * (hi / lo)
```

## Equations (11) and (12) (the Cauchy decomposition)

`Sym(mn) = (Sym_m ⊗ Sym_n) ⊕ (Skew_m ⊗ Skew_n)`, the `+1` and `-1` eigenspaces of partial transpose on the symmetric matrices. They are Frobenius-orthogonal, and the dimensions close.

```lean
-- Parity.lean
def pt1 (M : Matrix (m × n) (m × n) ℝ) : Matrix (m × n) (m × n) ℝ :=
  Matrix.of fun p q => M (q.1, p.2) (p.1, q.2)

def evenSpan (m n : Type*) : Submodule ℝ (Matrix (m × n) (m × n) ℝ) :=
  Submodule.span ℝ {K | ∃ (A : Matrix m m ℝ) (B : Matrix n n ℝ), A.IsSymm ∧ B.IsSymm ∧ K = A ⊗ₖ B}

def oddSpan (m n : Type*) : Submodule ℝ (Matrix (m × n) (m × n) ℝ) :=
  Submodule.span ℝ {K | ∃ (A : Matrix m m ℝ) (B : Matrix n n ℝ), Aᵀ = -A ∧ Bᵀ = -B ∧ K = A ⊗ₖ B}

def symSpace (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {K | K.IsSymm}
  add_mem' := IsSymm.add
  zero_mem' := isSymm_zero
  smul_mem' c _ h := IsSymm.smul h c

theorem cauchy_decomposition [Finite m] [Finite n] :
    evenSpan m n ⊔ oddSpan m n = symSpace (m × n) ∧ Disjoint (evenSpan m n) (oddSpan m n)

theorem sectors_invariant {m' n' : Type*} [Fintype m] [Fintype n] (G : Matrix m' m ℝ)
    (H : Matrix n' n ℝ) :
    (∀ K ∈ evenSpan m n, (G ⊗ₖ H) * K * (G ⊗ₖ H)ᵀ ∈ evenSpan m' n') ∧
      ∀ K ∈ oddSpan m n, (G ⊗ₖ H) * K * (G ⊗ₖ H)ᵀ ∈ oddSpan m' n'

theorem mem_evenSpan_iff [Finite m] [Finite n] :
    K ∈ evenSpan m n ↔ K.IsSymm ∧ pt1 K = K

theorem mem_oddSpan_iff [Finite m] [Finite n] :
    K ∈ oddSpan m n ↔ K.IsSymm ∧ pt1 K = -K

theorem sectors_orthogonal (hM : M ∈ evenSpan m n) (hN : N ∈ oddSpan m n) :
    ∑ p, ∑ q, M p q * N p q = 0

lemma finrank_symSpace :
    Module.finrank ℝ (symSpace m) = Fintype.card m * (Fintype.card m + 1) / 2

theorem finrank_evenSpan : Module.finrank ℝ (evenSpan m n) =
    (Fintype.card m * (Fintype.card m + 1) / 2) * (Fintype.card n * (Fintype.card n + 1) / 2)

theorem finrank_oddSpan : Module.finrank ℝ (oddSpan m n) =
    (Fintype.card m * (Fintype.card m - 1) / 2) * (Fintype.card n * (Fintype.card n - 1) / 2)

theorem dimensions_close (a b : ℝ) :
    a * (a + 1) * b * (b + 1) / 4 + a * (a - 1) * b * (b - 1) / 4 = a * b * (a * b + 1) / 2
```

## Theorem 4.1 (the parity obstruction)

With `Π₋Σ = ½(Σ - T₁Σ)` and `Π₊Σ = ½(Σ + T₁Σ)`: (13) `inf_{K ∈ 𝓔} ‖Σ - K‖_F = ‖Π₋Σ‖_F`, attained at `K = Π₊Σ`. If `Π₋Σ ≠ 0`, no sum of Kronecker products of symmetric factors equals `Σ`, and the bound persists under `K ≻ 0` or bounded Kronecker rank.

```lean
-- Parity.lean
noncomputable def oddPart (M : Matrix (m × n) (m × n) ℝ) : Matrix (m × n) (m × n) ℝ :=
  (1 / 2 : ℝ) • (M - pt1 M)

noncomputable def evenPart (M : Matrix (m × n) (m × n) ℝ) : Matrix (m × n) (m × n) ℝ :=
  (1 / 2 : ℝ) • (M + pt1 M)

theorem parity_obstruction (hM : M.IsSymm) :
    IsLeast ((fun K => frob (M - K)) '' (evenSpan m n : Set (Matrix (m × n) (m × n) ℝ)))
      (frob (oddPart M)) ∧
    ∀ K ∈ evenSpan m n, frob (M - K) = frob (oddPart M) ↔ K = evenPart M

theorem parity_iInf (hM : M.IsSymm) :
    ⨅ K : evenSpan m n, frob (M - (K : Matrix (m × n) (m × n) ℝ)) = frob (oddPart M)

theorem not_sum_kronecker [Finite m] [Finite n] (h : oddPart M ≠ 0) {ι : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (hA : ∀ i ∈ s, (A i).IsSymm)
    (hB : ∀ i ∈ s, (B i).IsSymm) :
    ∑ i ∈ s, A i ⊗ₖ B i ≠ M

theorem parity_bound_subset (F : Set (Matrix (m × n) (m × n) ℝ)) (hF : F ⊆ evenSpan m n)
    [Nonempty F] : frob (oddPart M) ≤ ⨅ K : F, frob (M - (K : Matrix (m × n) (m × n) ℝ))

theorem parity_bound_constrained :
    (∀ K ∈ evenSpan m n, K.PosDef → frob (oddPart M) ≤ frob (M - K)) ∧
    ∀ (r : ℕ) (A : Fin r → Matrix m m ℝ) (B : Fin r → Matrix n n ℝ), (∀ i, (A i).IsSymm) →
      (∀ i, (B i).IsSymm) → frob (oddPart M) ≤ frob (M - ∑ i, A i ⊗ₖ B i)
```

## Figure 2, left

The odd sector is `(m-1)(n-1)/(2(mn+1))` of the symmetric dimensions, rising to one half, and zero for vector-shaped parameters.

```lean
-- Parity.lean
theorem odd_share [Nonempty m] [Nonempty n] :
    (Module.finrank ℝ (oddSpan m n) : ℝ) / Module.finrank ℝ (symSpace (m × n)) =
      ((Fintype.card m : ℝ) - 1) * ((Fintype.card n : ℝ) - 1) /
        (2 * (Fintype.card m * Fintype.card n + 1))

theorem tendsto_odd_share :
    Tendsto (fun x : ℝ × ℝ => (x.1 - 1) * (x.2 - 1) / (2 * (x.1 * x.2 + 1))) (atTop ×ˢ atTop)
      (𝓝 (1 / 2))

theorem oddSpan_eq_bot_iff [Nonempty m] [Nonempty n] :
    oddSpan m n = ⊥ ↔ Fintype.card m = 1 ∨ Fintype.card n = 1

theorem oddPart_eq_zero_of_vector [Nonempty m] [Nonempty n] (hM : M.IsSymm)
    (h : Fintype.card m = 1 ∨ Fintype.card n = 1) : oddPart M = 0
```

## Figure 2, right

For `u = c M v + √(1-c²) ξ` with independent standard Gaussian `v`, `ξ`, `M` the `12 × 10` identity and `B = 8` tokens, the odd share of the energy of `Σ` is `441c⁴/(24+28c²+1336c⁴)`.

```lean
-- Generator.lean
structure IsGaussianInput (P : Measure Ω) (v : τ → Ω → n → ℝ) (ξ : τ → Ω → m → ℝ) : Prop where
  indep : iIndepFun (fun (x : τ × (n ⊕ m)) ω => Sum.elim (v x.1 ω) (ξ x.1 ω) x.2) P
  law : ∀ x : τ × (n ⊕ m),
    HasLaw (fun ω => Sum.elim (v x.1 ω) (ξ x.1 ω) x.2) (gaussianReal 0 1) P

theorem isGaussianInput_infinitePi (τ m n : Type*) :
    IsGaussianInput (Measure.infinitePi fun _ : τ × (n ⊕ m) => gaussianReal 0 1)
      (fun t ω k => ω (t, Sum.inl k)) (fun t ω i => ω (t, Sum.inr i))

noncomputable def errorVec [Fintype n] (c : ℝ) (M : Matrix m n ℝ) (v : τ → Ω → n → ℝ)
    (ξ : τ → Ω → m → ℝ) (t : τ) (ω : Ω) : m → ℝ :=
  c • M *ᵥ v t ω + √(1 - c ^ 2) • ξ t ω

def idZ (i : Fin 12) (k : Fin 10) : ℤ := if (i : ℕ) = k then 1 else 0

def idMat : Matrix (Fin 12) (Fin 10) ℝ := Matrix.of fun i k => (idZ i k : ℝ)

-- assumes hi : ProbabilityTheory.iIndepFun y P;
--   hl : ∀ (a : κ), ProbabilityTheory.HasLaw (y a) (ProbabilityTheory.gaussianReal 0 1) P
theorem integral_four [DecidableEq κ] (a b c d : κ) :
    ∫ ω, y a ω * y b ω * (y c ω * y d ω) ∂P =
      (if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0)

theorem gradCov_generator [Finite m] (h : IsGaussianInput P v ξ) {c : ℝ} (hc : c ^ 2 ≤ 1)
    (M : Matrix m n ℝ) (i : m) (k : n) (j : m) (l : n) :
    gradCov P (errorVec c M v ξ) v (i, k) (j, l) =
      (Fintype.card τ : ℝ) ^ 2 * (c ^ 2 * (M i k * M j l)) + Fintype.card τ *
        ((c ^ 2 * (M * Mᵀ) i j + (1 - c ^ 2) * (1 : Matrix m m ℝ) i j) *
          (1 : Matrix n n ℝ) k l + c ^ 2 * (M i l * M j k))

theorem odd_energy_curve (h : IsGaussianInput P v ξ) (hc : c ^ 2 ≤ 1) :
    frobSq (oddPart (gradCov P (errorVec c idMat v ξ) v)) /
      frobSq (gradCov P (errorVec c idMat v ξ) v) =
        441 * c ^ 4 / (24 + 28 * c ^ 2 + 1336 * c ^ 4)
```

## Equation (14) (what fills the odd sector)

For `g = ∑_t u_t ⊗ v_t`, `Π₋(ggᵀ) = ½ ∑_{t<s} (u_t ∧ u_s) ⊗ (v_t ∧ v_s)`. It vanishes for a single token.

```lean
-- Interference.lean
def layerGrad (u : τ → m → ℝ) (v : τ → n → ℝ) : Matrix m n ℝ := ∑ t, vecMulVec (u t) (v t)

def vecRow (G : Matrix m n ℝ) : m × n → ℝ := fun p => G p.1 p.2

def wedge (u u' : m → ℝ) : Matrix m m ℝ := vecMulVec u u' - vecMulVec u' u

theorem oddPart_wedge [LinearOrder τ] (u : τ → m → ℝ) (v : τ → n → ℝ) :
    oddPart (vecMulVec (vecRow (layerGrad u v)) (vecRow (layerGrad u v))) =
      (1 / 2 : ℝ) • ∑ x : τ × τ with x.1 < x.2,
        wedge (u x.1) (u x.2) ⊗ₖ wedge (v x.1) (v x.2)

theorem oddPart_single_token [Subsingleton τ] (u : τ → m → ℝ) (v : τ → n → ℝ) :
    oddPart (vecMulVec (vecRow (layerGrad u v)) (vecRow (layerGrad u v))) = 0
```

## Equation (15) (the expectation)

For independent and identically distributed token pairs, `Π₋Σ = ½ B(B-1) Λ²C` with `C = E[uvᵀ]` and `Λ²C` the matrix of `2×2` minors. For independent tokens with different laws, `Π₋Σ = ½(Λ²(∑_t C_t) - ∑_t Λ²C_t)`.

```lean
-- Interference.lean
noncomputable def expect {ι κ Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Matrix ι κ ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => ∫ ω, X ω i j ∂P

noncomputable def gradCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : τ → Ω → m → ℝ)
    (v : τ → Ω → n → ℝ) : Matrix (m × n) (m × n) ℝ :=
  expect P fun ω => vecMulVec (vecRow (layerGrad (fun t => u t ω) fun t => v t ω))
    (vecRow (layerGrad (fun t => u t ω) fun t => v t ω))

def compound2 (C : Matrix m n ℝ) : Matrix (m × n) (m × n) ℝ :=
  Matrix.of fun p q => C p.1 p.2 * C q.1 q.2 - C p.1 q.2 * C q.1 p.2

theorem oddPart_gradCov_indep
    (hind : Pairwise fun t s => IndepFun (fun ω => (u t ω, v t ω)) (fun ω => (u s ω, v s ω)) P)
    (hL : ∀ t i k, MemLp (fun ω => u t ω i * v t ω k) 2 P) :
    oddPart (gradCov P u v) = (1 / 2 : ℝ) •
      (compound2 (∑ t, expect P fun ω => vecMulVec (u t ω) (v t ω)) -
        ∑ t, compound2 (expect P fun ω => vecMulVec (u t ω) (v t ω)))

theorem oddPart_gradCov
    (hind : iIndepFun (fun t ω => (u t ω, v t ω)) P)
    (hid : ∀ t, IdentDistrib (fun ω => (u t ω, v t ω)) (fun ω => (U ω, V ω)) P P')
    (hL : ∀ i k, MemLp (fun ω => U ω i * V ω k) 2 P') :
    oddPart (gradCov P u v) = ((Fintype.card τ : ℝ) * (Fintype.card τ - 1) / 2) •
      compound2 (expect P' fun ω => vecMulVec (U ω) (V ω))
```

## Equation (16) (the rank criterion)

`Π₋Σ = 0` iff `rank C ≤ 1` or `B = 1`. Independent zero-mean `u` and `v` give `C = 0`. The two examples show that the criterion needs a common law of the tokens.

```lean
-- Interference.lean
theorem oddPart_gradCov_eq_zero_iff [Fintype n] [Nonempty τ] {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {u : τ → Ω → m → ℝ} {v : τ → Ω → n → ℝ} {U : Ω' → m → ℝ} {V : Ω' → n → ℝ}
    (hind : iIndepFun (fun t ω => (u t ω, v t ω)) P)
    (hid : ∀ t, IdentDistrib (fun ω => (u t ω, v t ω)) (fun ω => (U ω, V ω)) P P')
    (hL : ∀ i k, MemLp (fun ω => U ω i * V ω k) 2 P') :
    oddPart (gradCov P u v) = 0 ↔
      (expect P' fun ω => vecMulVec (U ω) (V ω)).rank ≤ 1 ∨ Fintype.card τ = 1

theorem compound2_eq_zero_iff [Fintype n] (C : Matrix m n ℝ) : compound2 C = 0 ↔ C.rank ≤ 1

theorem expect_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → m → ℝ}
    {V : Ω → n → ℝ} (h : IndepFun U V P) (hU : AEStronglyMeasurable U P)
    (hV : AEStronglyMeasurable V P) (h0 : ∀ i, ∫ ω, U ω i ∂P = 0) :
    (expect P fun ω => vecMulVec (U ω) (V ω)) = 0

theorem rank_criterion_needs_identical_laws :
    ∃ (P : Measure (Fin 2)) (u v : Fin 2 → Fin 2 → Fin 2 → ℝ), IsProbabilityMeasure P ∧
      IndepFun (fun ω => (u 0 ω, v 0 ω)) (fun ω => (u 1 ω, v 1 ω)) P ∧
      (expect P fun ω => vecMulVec (u 0 ω) (v 0 ω)).rank = 2 ∧
      (∑ t, expect P fun ω => vecMulVec (u t ω) (v t ω)).rank = 2 ∧
      oddPart (gradCov P u v) = 0

theorem rank_criterion_needs_identical_laws' :
    ∃ (P : Measure Unit) (u v : Fin 2 → Unit → Fin 2 → ℝ), IsProbabilityMeasure P ∧
      IndepFun (fun ω => (u 0 ω, v 0 ω)) (fun ω => (u 1 ω, v 1 ω)) P ∧
      (∀ t, (expect P fun ω => vecMulVec (u t ω) (v t ω)).rank ≤ 1) ∧
      oddPart (gradCov P u v) ≠ 0
```

## Section 4.3 (only symmetric-factor products are even)

`Skew ⊗ Skew` is a Kronecker product, is a symmetric matrix, and lies in the odd sector.

```lean
-- Parity.lean
theorem skew_kronecker_skew {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    (A ⊗ₖ B).IsSymm ∧ pt1 (A ⊗ₖ B) = -(A ⊗ₖ B) ∧ A ⊗ₖ B ∈ oddSpan m n
```

## Section 4.3 (exact equality under a strict divergence)

A nonzero odd part rules out exact equality under any strict divergence. Here: `KL(N(0,Σ) ‖ N(0,K)) > 0` for every positive definite even `K`.

```lean
-- Divergence.lean
theorem klDiv_pos_of_oddPart_ne_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {M K : Matrix (m × n) (m × n) ℝ} (hM : M.PosDef) (hK : K.PosDef)
    (hodd : oddPart M ≠ 0) (hKe : K ∈ evenSpan m n) :
    0 < klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K)
```

## Equation (17) (evenness is not preserved by inversion)

For `K = I + t(A⊗B + C⊗D)` with symmetric `A,B,C,D`, `Π₋K⁻¹ = (t²/2) [A,C]⊗[B,D] + O(t³)`. The inverse of a single product of symmetric factors is even.

```lean
-- Interference.lean
def comm {ι : Type*} [Fintype ι] (A C : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * C - C * A

def evenModel (A C : Matrix m m ℝ) (B D : Matrix n n ℝ) (t : ℝ) : Matrix (m × n) (m × n) ℝ :=
  1 + t • (A ⊗ₖ B + C ⊗ₖ D)

theorem oddPart_inv_evenModel (hA : A.IsSymm) (hC : C.IsSymm) :
    (fun t : ℝ => oddPart (evenModel A C B D t)⁻¹ - (t ^ 2 / 2) • (comm A C ⊗ₖ comm B D))
      =O[𝓝 0] fun t => t ^ 3

theorem oddPart_inv_evenModel_ne_zero (hA : A.IsSymm) (hC : C.IsSymm) (h1 : comm A C ≠ 0)
    (h2 : comm B D ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), oddPart (evenModel A C B D t)⁻¹ ≠ 0
```

```lean
-- Parity.lean
theorem oddPart_inv_kronecker [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (B : Matrix n n ℝ) : oddPart (A ⊗ₖ B)⁻¹ = 0
```

## Section 4.3 (the natural completion)

`(A⊗B) vec(N) = vec(A N Bᵀ)`. A general odd tensor may need up to `min(m(m-1)/2, n(n-1)/2)` products of antisymmetric factors. A correction `H` keeps positivity iff `η λ_min(K₀^{-1/2} H K₀^{-1/2}) > -1`. The skew sandwich is not an infinitesimal rotation `N ↦ XN + NYᵀ`.

```lean
-- Interference.lean
theorem kronecker_mulVec_vecRow [Fintype m] [Fintype n] (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (N : Matrix m n ℝ) : (A ⊗ₖ B) *ᵥ vecRow N = vecRow (A * N * Bᵀ)
```

```lean
-- OddTerms.lean
def IsSkewSum (r : ℕ) (M : Matrix (m × n) (m × n) ℝ) : Prop :=
  ∃ (A : Fin r → Matrix m m ℝ) (B : Fin r → Matrix n n ℝ),
    (∀ k, (A k)ᵀ = -A k) ∧ (∀ k, (B k)ᵀ = -B k) ∧ M = ∑ k, A k ⊗ₖ B k

theorem isSkewSum_of_mem_oddSpan {M : Matrix (m × n) (m × n) ℝ} (hM : M ∈ oddSpan m n) :
    IsSkewSum (min ((Fintype.card m).choose 2) ((Fintype.card n).choose 2)) M

theorem exists_odd_many_terms : ∃ M ∈ oddSpan m n, ∀ (r : ℕ) (A : Fin r → Matrix m m ℝ)
    (B : Fin r → Matrix n n ℝ), M = ∑ k, A k ⊗ₖ B k →
      min ((Fintype.card m).choose 2) ((Fintype.card n).choose 2) ≤ r
```

```lean
-- Gauge.lean
theorem posDef_correction_iff {K₀ H : Matrix n n ℝ} (hK : K₀.PosDef) (hH : H.IsHermitian)
    (η : ℝ) : (K₀ + η • H).PosDef ↔
      ∀ x ∈ spectrum ℝ ((CFC.sqrt K₀)⁻¹ * H * (CFC.sqrt K₀)⁻¹), -1 < η * x
```

```lean
-- Parity.lean
theorem skew_sandwich_not_rotation [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ}
    {B : Matrix n n ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (X : Matrix m m ℝ) (Y : Matrix n n ℝ) : A ⊗ₖ B ≠ X ⊗ₖ 1 + 1 ⊗ₖ Y
```

## Equation (18) (the log-determinant divergence)

`2 KL(N(0,Σ) ‖ N(0,K)) = tr(K⁻¹Σ) - log det(K⁻¹Σ) - d`, and this is invariant under `(Σ,K) ↦ (GΣGᵀ, GKGᵀ)`.

```lean
-- Gauge.lean
noncomputable def burg (M K : Matrix n n ℝ) : ℝ :=
  (K⁻¹ * M).trace - Real.log (K⁻¹ * M).det - Fintype.card n

theorem congruence_similarity {G : Matrix n n ℝ} (hG : IsUnit G) (M K : Matrix n n ℝ) :
    (G * K * Gᵀ)⁻¹ * (G * M * Gᵀ) = (Gᵀ)⁻¹ * (K⁻¹ * M) * Gᵀ

theorem burg_congruence {G : Matrix n n ℝ} (hG : IsUnit G) (M K : Matrix n n ℝ) :
    burg (G * M * Gᵀ) (G * K * Gᵀ) = burg M K
```

```lean
-- Divergence.lean
theorem klDiv_gaussian {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) :
    klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K) =
      ENNReal.ofReal (burg M K / 2)

theorem two_klDiv_gaussian {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) :
    klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K) ≠ ∞ ∧ 0 ≤ burg M K ∧
      2 * (klDiv (multivariateGaussian 0 M) (multivariateGaussian 0 K)).toReal =
        (K⁻¹ * M).trace - Real.log (K⁻¹ * M).det - Fintype.card ι

theorem burg_nonneg {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) : 0 ≤ burg M K

theorem burg_eq_zero_iff {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) :
    burg M K = 0 ↔ M = K
```

## Equation (19) (the gauge) and the text after it

`(S_a, S_b)` and `(S_a', S_b')` have the same product `S_b ⊗ S_a` iff `(S_a', S_b') = (c S_a, c⁻¹ S_b)` with `c > 0`. The update `S_a^{-1/2} N S_b^{-1/2}` is invariant. The ridge breaks the gauge, unless both factors are multiples of the identity. Every gauge class has one symmetric point.

```lean
-- Gauge.lean
theorem kronecker_eq_iff [Nonempty m] [Nonempty n] {Sa Sa' : Matrix m m ℝ} {Sb Sb' : Matrix n n ℝ}
    (ha : Sa.PosDef) (hb : Sb.PosDef) (ha' : Sa'.PosDef) :
    Sb ⊗ₖ Sa = Sb' ⊗ₖ Sa' ↔ ∃ c : ℝ, 0 < c ∧ Sa' = c • Sa ∧ Sb' = c⁻¹ • Sb

theorem update_gauge {Sa : Matrix m m ℝ} {Sb : Matrix n n ℝ} (ha : Sa.PosDef) (hb : Sb.PosDef)
    (N : Matrix m n ℝ) {c : ℝ} (hc : 0 < c) :
    (CFC.sqrt (c • Sa))⁻¹ * N * (CFC.sqrt (c⁻¹ • Sb))⁻¹ =
      (CFC.sqrt Sa)⁻¹ * N * (CFC.sqrt Sb)⁻¹

theorem ridge_gauge_iff [Nonempty n] {Sa : Matrix m m ℝ} {Sb : Matrix n n ℝ} (ha : Sa.PosDef)
    (hb : Sb.PosDef) (hs : ∀ a : ℝ, Sa ≠ a • 1) {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    (∀ N : Matrix m n ℝ, (CFC.sqrt (c • Sa + ε • 1))⁻¹ * N * (CFC.sqrt (c⁻¹ • Sb + ε • 1))⁻¹ =
      (CFC.sqrt (Sa + ε • 1))⁻¹ * N * (CFC.sqrt (Sb + ε • 1))⁻¹) ↔ ε = 0 ∨ c = 1

theorem ridge_gauge_scalar {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε)
    (N : Matrix m n ℝ) :
    (CFC.sqrt ((b / a) • a • (1 : Matrix m m ℝ) + ε • 1))⁻¹ * N *
        (CFC.sqrt ((b / a)⁻¹ • b • (1 : Matrix n n ℝ) + ε • 1))⁻¹ =
      (CFC.sqrt (a • (1 : Matrix m m ℝ) + ε • 1))⁻¹ * N *
        (CFC.sqrt (b • (1 : Matrix n n ℝ) + ε • 1))⁻¹

theorem ridge_factor_iff [Nonempty m] (S : Matrix m m ℝ) (c ε : ℝ) :
    c • S + ε • (1 : Matrix m m ℝ) = c • (S + ε • 1) ↔ ε = 0 ∨ c = 1

theorem symmetric_gauge [Nonempty m] [Nonempty n] {Sa : Matrix m m ℝ} {Sb : Matrix n n ℝ}
    (ha : Sa.PosDef) (hb : Sb.PosDef) :
    ∃! c : ℝ, 0 < c ∧ (c • Sa).trace / Fintype.card m = (c⁻¹ • Sb).trace / Fintype.card n
```

## Section 5.2 (the EMA update equations are equivariant)

With `S_a ← β S_a + ((1-β)/n) G S_b⁻¹ Gᵀ` and `S_b ← β S_b + ((1-β)/m) Gᵀ S_a⁻¹ G`, the run from `(c S_a, c⁻¹ S_b)` is `(c S_{a,t}, c⁻¹ S_{b,t})` at every step, and all updates are the same. The paper does not print this rule; it is the one of its script `r5_gauge_burg.py`. With a ridge the step is equivariant only for `ε = 0` or `c = 1`. The rule `S ← β S + ((1-β)/n) A Aᵀ` of Section 5.3, with `A ≠ 0` that does not depend on the other factor and `β ≠ 1`, is not equivariant.

```lean
-- Updates.lean
noncomputable def emaPair (β : ℝ) (G : Matrix m n ℝ) (S : Matrix m m ℝ × Matrix n n ℝ) :
    Matrix m m ℝ × Matrix n n ℝ :=
  (β • S.1 + ((1 - β) / Fintype.card n) • ((G * (CFC.sqrt S.2)⁻¹) * (G * (CFC.sqrt S.2)⁻¹)ᵀ),
   β • S.2 + ((1 - β) / Fintype.card m) • (((CFC.sqrt S.1)⁻¹ * G)ᵀ * ((CFC.sqrt S.1)⁻¹ * G)))

theorem emaPair_eq (β : ℝ) (G : Matrix m n ℝ) {S : Matrix m m ℝ × Matrix n n ℝ}
    (h1 : S.1.PosDef) (h2 : S.2.PosDef) :
    emaPair β G S = (β • S.1 + ((1 - β) / Fintype.card n) • (G * S.2⁻¹ * Gᵀ),
      β • S.2 + ((1 - β) / Fintype.card m) • (Gᵀ * S.1⁻¹ * G))

theorem emaPair_posDef {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (G : Matrix m n ℝ)
    {S : Matrix m m ℝ × Matrix n n ℝ} (ha : S.1.PosDef) (hb : S.2.PosDef) :
    (emaPair β G S).1.PosDef ∧ (emaPair β G S).2.PosDef

theorem emaPair_gauge (β : ℝ) (G : Matrix m n ℝ) {S : Matrix m m ℝ × Matrix n n ℝ}
    (ha : S.1.PosDef) (hb : S.2.PosDef) {c : ℝ} (hc : 0 < c) :
    emaPair β G (c • S.1, c⁻¹ • S.2) = (c • (emaPair β G S).1, c⁻¹ • (emaPair β G S).2)

noncomputable def emaRun (β : ℝ) (G : ℕ → Matrix m n ℝ) (S₀ : Matrix m m ℝ × Matrix n n ℝ) :
    ℕ → Matrix m m ℝ × Matrix n n ℝ
  | 0 => S₀
  | t + 1 => emaPair β (G t) (emaRun β G S₀ t)

theorem emaRun_gauge {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (G : ℕ → Matrix m n ℝ)
    {S₀ : Matrix m m ℝ × Matrix n n ℝ} (ha : S₀.1.PosDef) (hb : S₀.2.PosDef) {c : ℝ} (hc : 0 < c)
    (t : ℕ) : emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t =
      (c • (emaRun β G S₀ t).1, c⁻¹ • (emaRun β G S₀ t).2)

theorem emaRun_update {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (G : ℕ → Matrix m n ℝ)
    {S₀ : Matrix m m ℝ × Matrix n n ℝ} (ha : S₀.1.PosDef) (hb : S₀.2.PosDef) {c : ℝ} (hc : 0 < c)
    (t : ℕ) :
    (emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t).2 ⊗ₖ (emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t).1 =
        (emaRun β G S₀ t).2 ⊗ₖ (emaRun β G S₀ t).1 ∧
      ∀ N : Matrix m n ℝ,
        (CFC.sqrt (emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t).1)⁻¹ * N *
            (CFC.sqrt (emaRun β G (c • S₀.1, c⁻¹ • S₀.2) t).2)⁻¹ =
          (CFC.sqrt (emaRun β G S₀ t).1)⁻¹ * N * (CFC.sqrt (emaRun β G S₀ t).2)⁻¹

noncomputable def emaRidge (β ε : ℝ) (G : Matrix m n ℝ) (S : Matrix m m ℝ × Matrix n n ℝ) :
    Matrix m m ℝ × Matrix n n ℝ :=
  ((emaPair β G S).1 + ε • 1, (emaPair β G S).2 + ε • 1)

theorem emaRidge_gauge_iff [Nonempty m] (β ε : ℝ) (G : Matrix m n ℝ)
    {S : Matrix m m ℝ × Matrix n n ℝ} (ha : S.1.PosDef) (hb : S.2.PosDef) {c : ℝ} (hc : 0 < c) :
    emaRidge β ε G (c • S.1, c⁻¹ • S.2) = (c • (emaRidge β ε G S).1, c⁻¹ • (emaRidge β ε G S).2) ↔
      ε = 0 ∨ c = 1

theorem emaRidge_kronecker_iff [Nonempty m] [Nonempty n] {β ε : ℝ} (h0 : 0 < β) (h1 : β ≤ 1)
    (hε : 0 ≤ ε) (G : Matrix m n ℝ) {S : Matrix m m ℝ × Matrix n n ℝ} (ha : S.1.PosDef)
    (hb : S.2.PosDef) (hs : ∀ a : ℝ, (emaPair β G S).1 ≠ a • 1) {c : ℝ} (hc : 0 < c) :
    (emaRidge β ε G (c • S.1, c⁻¹ • S.2)).2 ⊗ₖ (emaRidge β ε G (c • S.1, c⁻¹ • S.2)).1 =
        (emaRidge β ε G S).2 ⊗ₖ (emaRidge β ε G S).1 ↔ ε = 0 ∨ c = 1

theorem one_sided_gauge_iff [Nonempty n] {β : ℝ} (hβ : β ≠ 1) {A : Matrix m n ℝ} (hA : A ≠ 0)
    (S : Matrix m m ℝ) (c : ℝ) :
    emaRec β (c • S) (fun _ => A) 1 = c • emaRec β S (fun _ => A) 1 ↔ c = 1
```

## Section 5.2 (the warm start fixes the gauge)

The warm start, before the ridge, has `tr S_a/m = tr S_b/n = ‖G₀‖_F/√(mn)`, and this is the symmetric point `c = 1`.

```lean
-- Updates.lean
noncomputable def warmStart (G : Matrix m n ℝ) : Matrix m m ℝ × Matrix n n ℝ :=
  ((√(Fintype.card m / Fintype.card n) / frob G) • (G * Gᵀ),
   (√(Fintype.card n / Fintype.card m) / frob G) • (Gᵀ * G))

theorem trace_warmStart [Nonempty m] [Nonempty n] (G : Matrix m n ℝ) :
    (warmStart G).1.trace / Fintype.card m =
        frob G / √((Fintype.card m : ℝ) * Fintype.card n) ∧
      (warmStart G).2.trace / Fintype.card n =
        frob G / √((Fintype.card m : ℝ) * Fintype.card n)

theorem warmStart_gauge_iff {G : Matrix m n ℝ} (hG : G ≠ 0) {c : ℝ} (hc : 0 < c) :
    (c • (warmStart G).1).trace / Fintype.card m = (c⁻¹ • (warmStart G).2).trace / Fintype.card n ↔
      c = 1
```

## Remark 5.1 (exponent is not gauge)

For `S_a = diag(1,16)`, `S_a^{-1/2} = diag(1,¼)` and `S_a^{-1/4} = diag(1,½)`, and no scalar relates them. `S^{-α}` is defined for every real `α` by the spectral calculus.

```lean
-- Gauge.lean
noncomputable def spectralPow (S : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ :=
  cfc (fun x : ℝ => x ^ α) S

theorem spectralPow_neg_half {S : Matrix n n ℝ} (hS : S.PosDef) :
    spectralPow S (-(1 / 2)) = (CFC.sqrt S)⁻¹

theorem exponent_not_gauge_example :
    spectralPow (diagonal ![1, 16]) (-(1 / 2)) = diagonal ![1, 1 / 4] ∧
    spectralPow (diagonal ![1, 16]) (-(1 / 4)) = diagonal ![1, 1 / 2] ∧
    (∀ c : ℝ, ((c • spectralPow (diagonal ![1, 16]) (-(1 / 2))) 0 0 =
        spectralPow (diagonal ![1, 16]) (-(1 / 4)) 0 0 ↔ c = 1) ∧
      ((c • spectralPow (diagonal ![1, 16]) (-(1 / 2))) 1 1 =
        spectralPow (diagonal ![1, 16]) (-(1 / 4)) 1 1 ↔ c = 2)) ∧
    ¬ ∃ c : ℝ, c • spectralPow (diagonal ![1, 16]) (-(1 / 2)) =
      spectralPow (diagonal ![1, 16]) (-(1 / 4))

theorem exponent_not_gauge {S : Matrix n n ℝ} (hS : S.PosDef) {x y : ℝ} (hx : x ∈ spectrum ℝ S)
    (hy : y ∈ spectrum ℝ S) (hxy : x ≠ y) {α β : ℝ} (hαβ : α ≠ β) (c : ℝ) :
    c • spectralPow S α ≠ spectralPow S β
```

## Section 5.3 (the recursion and the rank)

`S_t = β S_{t-1} + ((1-β)/n) A_t A_tᵀ`. For positive weights of any shape the rank of `∑_t w_t A_t A_tᵀ` is `min(m, nT)` almost surely. At `m = 4`, `n = 1`, `β = 0.1`, `T = 4` the matrix is almost surely of full rank.

```lean
-- MovingAverage.lean
structure IsStdGaussian (P : Measure Ω) (A : T → Ω → Matrix m n ℝ) : Prop where
  indep : iIndepFun (fun (x : T × m × n) ω => A x.1 ω x.2.1 x.2.2) P
  law : ∀ t i j, HasLaw (fun ω => A t ω i j) (gaussianReal 0 1) P

theorem isStdGaussian_infinitePi (T m n : Type*) :
    IsStdGaussian (Measure.infinitePi fun _ : T × m × n => gaussianReal 0 1)
      (fun t ω i j => ω (t, i, j))

def stationaryWeight (β : ℝ) (t : ℕ) : ℝ := (1 - β) * β ^ t

noncomputable def emaRec (β : ℝ) (S₀ : Matrix m m ℝ) (B : ℕ → Matrix m n ℝ) : ℕ → Matrix m m ℝ
  | 0 => S₀
  | t + 1 => β • emaRec β S₀ B t + ((1 - β) / Fintype.card n) • (B t * (B t)ᵀ)

theorem emaRec_eq (β : ℝ) (S₀ : Matrix m m ℝ) (B : ℕ → Matrix m n ℝ) (N : ℕ) :
    emaRec β S₀ B N = β ^ N • S₀ + ∑ j ∈ Finset.range N,
      (stationaryWeight β j / Fintype.card n) • (B (N - 1 - j) * (B (N - 1 - j))ᵀ)
```

```lean
-- Rank.lean
noncomputable def stacked (c : T → ℝ) (B : T → Matrix m n ℝ) : Matrix m (T × n) ℝ :=
  Matrix.of fun i x => √(c x.1) * B x.1 i x.2

theorem rank_sum_le {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t) (B : T → Matrix m n ℝ) :
    (∑ t, c t • (B t * (B t)ᵀ)).rank = (stacked c B).rank ∧
      (∑ t, c t • (B t * (B t)ᵀ)).rank ≤
        min (Fintype.card m) (Fintype.card n * Fintype.card T)

theorem ae_rank_sum (hA : IsStdGaussian P A) [IsProbabilityMeasure P] {c : T → ℝ}
    (h0 : ∀ t, 0 < c t) :
    ∀ᵐ ω ∂P, (∑ t, c t • (A t ω * (A t ω)ᵀ)).rank =
      min (Fintype.card m) (Fintype.card n * Fintype.card T)

theorem ae_posDef_sum (hA : IsStdGaussian P A) [IsProbabilityMeasure P] {c : T → ℝ}
    (h0 : ∀ t, 0 < c t) (h : Fintype.card m ≤ Fintype.card n * Fintype.card T) :
    ∀ᵐ ω ∂P, (∑ t, c t • (A t ω * (A t ω)ᵀ)).PosDef

theorem ae_rank_emaRec {A : ℕ → Ω → Matrix m n ℝ} (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (N : ℕ) :
    ∀ᵐ ω ∂P, (emaRec β 0 (fun t => A t ω) N).rank =
      min (Fintype.card m) (Fintype.card n * N)

theorem ae_posDef_example {A : ℕ → Ω → Matrix (Fin 4) (Fin 1) ℝ} (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] : ∀ᵐ ω ∂P, (emaRec 0.1 0 (fun t => A t ω) 4).PosDef
```

## Proposition 5.1 (the exact law, equation (20))

For independent standard Gaussian `A_t ∈ ℝ^{m×n}`, weights `w_t` with sum `1` and `S = ∑_t w_t A_t A_tᵀ / n`, `E exp(tr(ΘS)) = ∏_t det(I - (2w_t/n)Θ)^{-n/2}` for symmetric `Θ` near zero. For the stationary weights `w_t = (1-β)β^t` it is the power `-n/2` of the `q`-Pochhammer determinant `∏_{t≥0} det(I - q^t X)` with `q = β` and `X = (2(1-β)/n) Θ`.

```lean
-- MovingAverage.lean
noncomputable def movingAverage (w : T → ℝ) (A : T → Ω → Matrix m n ℝ) (ω : Ω) : Matrix m m ℝ :=
  ∑' t, (w t / Fintype.card n) • (A t ω * (A t ω)ᵀ)

theorem ae_summable_movingAverage [Finite m] [Countable T] (hA : IsStdGaussian P A) {w : T → ℝ}
    (h0 : ∀ t, 0 ≤ w t) (hw : Summable w) :
    ∀ᵐ ω ∂P, Summable fun t => (w t / Fintype.card n) • (A t ω * (A t ω)ᵀ)

theorem mgf_movingAverage [DecidableEq m] [Countable T] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t) (hw : Summable w)
    (h : ∀ t, (1 - (2 * w t / Fintype.card n) • Θ).PosDef) :
    Integrable (fun ω => Real.exp (Θ * movingAverage w A ω).trace) P ∧
      ∫ ω, Real.exp (Θ * movingAverage w A ω).trace ∂P =
        ∏' t, (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)

theorem mgf_movingAverage_near_zero [DecidableEq m] [Countable T] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1)
    (h : ‖Θ‖ < Fintype.card n / 2) :
    Integrable (fun ω => Real.exp (Θ * movingAverage w A ω).trace) P ∧
      (Multipliable fun t =>
        (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)) ∧
      ∫ ω, Real.exp (Θ * movingAverage w A ω).trace ∂P =
        ∏' t, (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)

theorem mgf_movingAverage_fintype [DecidableEq m] [Fintype T] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t)
    (h : ∀ t, (1 - (2 * w t / Fintype.card n) • Θ).PosDef) :
    ∫ ω, Real.exp (Θ * ∑ t, (w t / Fintype.card n) • (A t ω * (A t ω)ᵀ)).trace ∂P =
      ∏ t, (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)

theorem mgf_term [DecidableEq m] [Countable T] (hA : IsStdGaussian P A) [IsProbabilityMeasure P]
    (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t) (t : T)
    (h : (1 - (2 * w t / Fintype.card n) • Θ).PosDef) :
    Integrable (fun ω =>
        Real.exp (Θ * ((w t / Fintype.card n) • (A t ω * (A t ω)ᵀ))).trace) P ∧
      ∫ ω, Real.exp (Θ * ((w t / Fintype.card n) • (A t ω * (A t ω)ᵀ))).trace ∂P =
        (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)

noncomputable def qPochhammerDet [DecidableEq m] (X : Matrix m m ℝ) (q : ℝ) : ℝ :=
  ∏' t : ℕ, (1 - q ^ t • X).det

theorem mgf_stationary [DecidableEq m] {A : ℕ → Ω → Matrix m n ℝ} (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1)
    (h : ‖Θ‖ < Fintype.card n / 2) :
    Integrable (fun ω => Real.exp (Θ * movingAverage (stationaryWeight β) A ω).trace) P ∧
      (Multipliable fun t : ℕ =>
        (1 - β ^ t • ((2 * (1 - β) / Fintype.card n) • Θ)).det) ∧
      ∫ ω, Real.exp (Θ * movingAverage (stationaryWeight β) A ω).trace ∂P =
        qPochhammerDet ((2 * (1 - β) / Fintype.card n) • Θ) β ^ (-(Fintype.card n : ℝ) / 2)
```

## Proposition 5.1 (the cumulants, equation (21))

Matching the first two cumulants fixes `ν_eff = n/∑_t w_t²`, and then `κ_k/κ_k^ESS = ∑_t w_t^k / (∑_t w_t²)^{k-1}`.

```lean
-- Cumulants.lean
noncomputable def cumulant (P : Measure Ω) (S : Ω → Matrix m m ℝ) (Θ : Matrix m m ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (cgf (fun ω => (Θ * S ω).trace) P) 0

noncomputable def wishartCgf (ν σ : ℝ) (Θ : Matrix m m ℝ) (s : ℝ) : ℝ :=
  -(ν / 2) * Real.log (1 - (2 * σ * s) • Θ).det

noncomputable def wishartCumulant (ν σ : ℝ) (Θ : Matrix m m ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (wishartCgf ν σ Θ) 0

theorem wishartCumulant_eq (hΘ : Θ.IsSymm) (ν σ : ℝ) {k : ℕ} (hk : k ≠ 0) :
    wishartCumulant ν σ Θ k =
      (k - 1).factorial * 2 ^ (k - 1) * ν * σ ^ k * (Θ ^ k).trace

theorem cumulant_wishart [Nonempty n] {A : Unit → Ω → Matrix m n ℝ} (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {k : ℕ} (hk : k ≠ 0) :
    cumulant P (fun ω => (Fintype.card n : ℝ)⁻¹ • (A () ω * (A () ω)ᵀ)) Θ k =
      wishartCumulant (Fintype.card n) (Fintype.card n : ℝ)⁻¹ Θ k

theorem cumulant_movingAverage [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {k : ℕ}
    (hk : k ≠ 0) :
    cumulant P (movingAverage w A) Θ k = (k - 1).factorial * 2 ^ (k - 1) *
      Fintype.card n * (Fintype.card n : ℝ)⁻¹ ^ k * (∑' t, w t ^ k) * (Θ ^ k).trace

noncomputable def effDof (n : ℝ) (w : T → ℝ) : ℝ := n / ∑' t, w t ^ 2

theorem match_two_cumulants_iff [Countable T] [Nonempty n] [Nonempty m] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {ν σ : ℝ} (hν : 0 < ν) :
    (∀ Θ : Matrix m m ℝ, Θ.IsSymm →
        wishartCumulant ν σ Θ 1 = cumulant P (movingAverage w A) Θ 1 ∧
          wishartCumulant ν σ Θ 2 = cumulant P (movingAverage w A) Θ 2) ↔
      σ = ν⁻¹ ∧ ν = effDof (Fintype.card n) w

theorem cumulant_eq_ratio_mul [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {k : ℕ}
    (hk : k ≠ 0) :
    cumulant P (movingAverage w A) Θ k =
      (∑' t, w t ^ k) / (∑' t, w t ^ 2) ^ (k - 1) *
        wishartCumulant (effDof (Fintype.card n) w) (effDof (Fintype.card n) w)⁻¹ Θ k

theorem cumulant_ratio [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) {k : ℕ}
    (hk : k ≠ 0) (htr : (Θ ^ k).trace ≠ 0) :
    cumulant P (movingAverage w A) Θ k /
        wishartCumulant (effDof (Fintype.card n) w) (effDof (Fintype.card n) w)⁻¹ Θ k =
      (∑' t, w t ^ k) / (∑' t, w t ^ 2) ^ (k - 1)

theorem one_le_ratio (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1) (k : ℕ) :
    1 ≤ (∑' t, w t ^ (k + 1)) / (∑' t, w t ^ 2) ^ k
```

## Proposition 5.1 (the stationary weights, equation (22))

The ratio equals `(1-β)(1+β)^{k-1}/(1-β^k)`, which tends to `2^{k-1}/k` as `β → 1`.

```lean
-- Cumulants.lean
noncomputable def stationaryRatio (β : ℝ) (k : ℕ) : ℝ :=
  (1 - β) * (1 + β) ^ (k - 1) / (1 - β ^ k)

theorem effDof_stationary (h0 : 0 ≤ β) (h1 : β < 1) (n : ℝ) :
    effDof n (stationaryWeight β) = n * (1 + β) / (1 - β)

theorem ratio_stationary (h0 : 0 ≤ β) (h1 : β < 1) {k : ℕ} (hk : k ≠ 0) :
    (∑' t, stationaryWeight β t ^ k) / (∑' t, stationaryWeight β t ^ 2) ^ (k - 1) =
      stationaryRatio β k

theorem cumulant_ratio_stationary {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Nonempty n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix m n ℝ} (hA : IsStdGaussian P A) {Θ : Matrix m m ℝ} (hΘ : Θ.IsSymm)
    (h0 : 0 ≤ β) (h1 : β < 1) {k : ℕ} (hk : k ≠ 0) (htr : (Θ ^ k).trace ≠ 0) :
    cumulant P (movingAverage (stationaryWeight β) A) Θ k /
        wishartCumulant (Fintype.card n * (1 + β) / (1 - β))
          (Fintype.card n * (1 + β) / (1 - β))⁻¹ Θ k = stationaryRatio β k

theorem tendsto_stationaryRatio {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun β => stationaryRatio β k) (𝓝[≠] 1) (𝓝 (2 ^ (k - 1) / k))

theorem one_lt_stationaryRatio (h0 : 0 < β) (h1 : β < 1) {k : ℕ} (hk : 3 ≤ k) :
    1 < stationaryRatio β k
```

## Text after Proposition 5.1 and Figure 3

At `β = 0.9482` the third, fourth and sixth cumulants are `1.33`, `2.00` and `5.32` times the surrogate's. For `β ≥ 0.9` the ratio is within `1%` of its limit up to `k = 6`. The pole of the transform is at `n/(2(1-β))`, the surrogate's at `ν_eff/2`, and their ratio is `1+β`.

```lean
-- Cumulants.lean
theorem stationaryRatio_published :
    |stationaryRatio 0.9482 3 - 1.33| < 0.005 ∧ |stationaryRatio 0.9482 4 - 2| < 0.005 ∧
      |stationaryRatio 0.9482 6 - 5.32| < 0.005

theorem stationaryRatio_near_limit (h0 : 0.9 ≤ β) (h1 : β < 1) {k : ℕ} (hk0 : k ≠ 0)
    (hk : k ≤ 6) :
    0.99 * (2 ^ (k - 1) / k) ≤ stationaryRatio β k ∧ stationaryRatio β k ≤ 2 ^ (k - 1) / k
```

```lean
-- Surrogate.lean
theorem lintegral_exp_eq_top [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.PosSemidef) {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t)
    (hc : Summable c) {t : T} (ht : ¬ (1 - (2 * c t) • Θ).PosDef) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Θ * ∑' t, c t • (A t ω * (A t ω)ᵀ)).trace) ∂P = ∞

theorem integrable_exp_iff [Countable T] [Nonempty n] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.PosSemidef) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t)
    (hw : Summable w) :
    Integrable (fun ω => Real.exp (Θ * movingAverage w A ω).trace) P ↔
      ∀ t, (1 - (2 * w t / Fintype.card n) • Θ).PosDef

theorem pole_movingAverage [Nonempty m] [Nonempty n] {A : ℕ → Ω → Matrix m n ℝ}
    (hA : IsStdGaussian P A) [IsProbabilityMeasure P] {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp ((θ • (1 : Matrix m m ℝ)) *
      movingAverage (stationaryWeight β) A ω).trace) P ↔
        θ < Fintype.card n / (2 * (1 - β))

theorem pole_wishart [Nonempty m] {ν : ℝ} (hν : 0 < ν) :
    (∀ θ : ℝ, (1 - (2 * ν⁻¹) • (θ • (1 : Matrix m m ℝ))).PosDef ↔ θ < ν / 2) ∧
      Tendsto (fun θ : ℝ => (1 - (2 * ν⁻¹) • (θ • (1 : Matrix m m ℝ))).det ^ (-ν / 2))
        (𝓝[<] (ν / 2)) atTop

theorem pole_ratio {β n : ℝ} (hn : 0 < n) (h0 : 0 ≤ β) (h1 : β < 1) :
    effDof n (stationaryWeight β) / 2 / (n / (2 * (1 - β))) = 1 + β
```

## Section 5.4 (Gindikin's theorem)

The Wishart law `W_m(ν, Σ)` exists as a probability law exactly for `ν` in the Wallach set `{0, 1, …, m-1} ∪ (m-1, ∞)`. Here `Σ` is positive definite and `m ≥ 1`. For a singular `Σ ≠ 0` the rank of `Σ` takes the place of `m`. The law is defined by its transform near zero; it is unique, it lives on the positive semidefinite matrices, and the transform holds on the whole domain.

```lean
-- Wishart.lean
structure IsWishart (ν : ℝ) (M : Matrix ι ι ℝ) (μ : Measure (Matrix ι ι ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  symm : ∀ᵐ S ∂μ, S.IsSymm
  transform : ∀ᶠ Θ in 𝓝 (0 : Matrix ι ι ℝ), Θ.IsSymm →
    Integrable (fun S => Real.exp (Θ * S).trace) μ ∧
      ∫ S, Real.exp (Θ * S).trace ∂μ = (1 - (2 : ℝ) • (Θ * M)).det ^ (-ν / 2)

structure IsStandardWishart (ν : ℝ) (μ : Measure (Matrix ι ι ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  posSemidef : ∀ᵐ S ∂μ, S.PosSemidef
  transform : ∀ Θ : Matrix ι ι ℝ, Θ.IsSymm → (1 - (2 : ℝ) • Θ).PosDef →
    ∫⁻ S, ENNReal.ofReal (Real.exp (Θ * S).trace) ∂μ =
      ENNReal.ofReal ((1 - (2 : ℝ) • Θ).det ^ (-ν / 2))

theorem IsWishart.unique {ν : ℝ} {M : Matrix ι ι ℝ} {μ μ' : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν M μ) (h' : IsWishart ν M μ') : μ = μ'

theorem IsWishart.conj [Fintype κ] [DecidableEq κ] {ν : ℝ} {M : Matrix ι ι ℝ}
    {μ : Measure (Matrix ι ι ℝ)} (h : IsWishart ν M μ) (B : Matrix κ ι ℝ) :
    IsWishart ν (B * M * Bᵀ) (μ.map fun S => B * S * Bᵀ)

theorem IsWishart.add {ν ν' : ℝ} {M : Matrix ι ι ℝ} {μ μ' : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν M μ) (h' : IsWishart ν' M μ') :
    IsWishart (ν + ν') M ((μ.prod μ').map fun p => p.1 + p.2)

theorem isStandardWishart_gaussian {T n Ω : Type*} [Fintype n] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : T → Ω → Matrix ι n ℝ} (hA : IsStdGaussian P A) (t : T) :
    IsStandardWishart (Fintype.card n) (P.map fun ω => A t ω * (A t ω)ᵀ)
```

```lean
-- WishartReal.lean
theorem exists_isStandardWishart_nat (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∃ μ : Measure (Matrix ι ι ℝ), IsStandardWishart k μ

theorem exists_isStandardWishart_real {ν : ℝ} (h : (Fintype.card ι : ℝ) - 1 < ν) :
    ∃ μ : Measure (Matrix ι ι ℝ), IsStandardWishart ν μ
```

```lean
-- WishartMoments.lean
theorem exists_minor_formula {k : ℕ} {f : Fin k → ι} (hf : Function.Injective f) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ν : ℝ) (μ : Measure (Matrix ι ι ℝ)), IsWishart ν 1 μ →
      Integrable (fun S => (S.submatrix f f).det) μ ∧
        ∫ S, (S.submatrix f f).det ∂μ = c * ∏ i ∈ Finset.range k, (ν - i)
```

```lean
-- Gindikin.lean
def wallachSet (m : ℕ) : Set ℝ := {ν | ∃ k : ℕ, k < m ∧ ν = k} ∪ Set.Ioi ((m : ℝ) - 1)

theorem exists_isStandardWishart {ν : ℝ} (h : ν ∈ wallachSet (Fintype.card ι)) :
    ∃ μ : Measure (Matrix ι ι ℝ), IsStandardWishart ν μ

theorem IsWishart.mem_wallachSet_one [Nonempty ι] {ν : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν 1 μ) : ν ∈ wallachSet (Fintype.card ι)

theorem gindikin [Nonempty ι] (hM : M.PosDef) (ν : ℝ) :
    (∃ μ : Measure (Matrix ι ι ℝ), IsWishart ν M μ) ↔ ν ∈ wallachSet (Fintype.card ι)

theorem gindikin_rank {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (h0 : M ≠ 0) (ν : ℝ) :
    (∃ μ : Measure (Matrix ι ι ℝ), IsWishart ν M μ) ↔ ν ∈ wallachSet M.rank

theorem gindikin_singular_example :
    (¬∃ μ : Measure (Matrix (Fin 3) (Fin 3) ℝ), IsWishart (1 / 2) 1 μ) ∧
      ∃ μ : Measure (Matrix (Fin 3) (Fin 3) ℝ), IsWishart (1 / 2) (diagonal ![1, 0, 0]) μ

theorem IsWishart.ae_posSemidef [Nonempty ι] (hM : M.PosDef) {ν : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν M μ) : ∀ᵐ S ∂μ, S.PosSemidef

theorem IsWishart.transform_of_posDef [Nonempty ι] (hM : M.PosDef) {ν : ℝ}
    {μ : Measure (Matrix ι ι ℝ)} (h : IsWishart ν M μ) {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsSymm)
    (hp : (M⁻¹ - (2 : ℝ) • Θ).PosDef) : Integrable (fun S => Real.exp (Θ * S).trace) μ ∧
      ∫ S, Real.exp (Θ * S).trace ∂μ = (1 - (2 : ℝ) • (Θ * M)).det ^ (-ν / 2)

theorem IsWishart.cgf_eq {ν σ : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν (σ • (1 : Matrix ι ι ℝ)) μ) {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsSymm) :
    cgf (fun S => (Θ * S).trace) μ =ᶠ[𝓝 0] wishartCgf ν σ Θ
```

## Section 5.4 (the steps at which the surrogate does not exist)

The surrogate does not exist at any step where `ν_eff(T) < m-1` is not an integer. At `β = 0.9482` these are no steps for the square block, the steps `2` to `4` for the second block, step `2` for the third and the steps `2` to `44` for the last.

```lean
-- Gindikin.lean
theorem surrogate_not_exists {m : ℕ} (hm : 0 < m) {n β : ℝ} {N : ℕ}
    (h1 : effDof n (warmupWeight β N) < m - 1)
    (h2 : ∀ k : ℕ, effDof n (warmupWeight β N) ≠ k) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) :
    ¬∃ μ : Measure (Matrix (Fin m) (Fin m) ℝ), IsWishart (effDof n (warmupWeight β N)) M μ

theorem surrogate_table {N : ℕ} (hN : N ≠ 0) :
    (∀ M : Matrix (Fin 2048) (Fin 2048) ℝ, M.PosDef →
      ∃ μ, IsWishart (effDof 2048 (warmupWeight 0.9482 N)) M μ) ∧
    (∀ M : Matrix (Fin 2048) (Fin 2048) ℝ, M.PosDef →
      ((∃ μ, IsWishart (effDof 512 (warmupWeight 0.9482 N)) M μ) ↔ N = 1 ∨ 5 ≤ N)) ∧
    (∀ M : Matrix (Fin 5504) (Fin 5504) ℝ, M.PosDef →
      ((∃ μ, IsWishart (effDof 2048 (warmupWeight 0.9482 N)) M μ) ↔ N = 1 ∨ 3 ≤ N)) ∧
    (∀ M : Matrix (Fin 64000) (Fin 64000) ℝ, M.PosDef →
      ((∃ μ, IsWishart (effDof 2048 (warmupWeight 0.9482 N)) M μ) ↔ N = 1 ∨ 45 ≤ N))
```

## Section 5.4 (where positivity does bind)

The table of steps until `ν_eff > m - 1` and until full rank, at `β = 0.9482`; the matrix is rank-deficient until `nT ≥ m`; `Γ₄(ν/2) < 0` for `ν ∈ (2,3)`. For `ν ≥ 0` the poles of `Γ_m(ν/2)` are `0, …, m-1`.

```lean
-- Surrogate.lean
noncomputable def warmupWeight (β : ℝ) (N : ℕ) (t : Fin N) : ℝ :=
  stationaryWeight β t / (1 - β ^ N)

theorem effDof_warmup {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {N : ℕ} (hN : N ≠ 0) (n : ℝ) :
    effDof n (warmupWeight β N) =
      n * ((1 + β) * (1 - β ^ N)) / ((1 - β) * (1 + β ^ N))

theorem window_table {N : ℕ} (hN : N ≠ 0) :
    ((2048 : ℝ) - 1 < effDof 2048 (warmupWeight 0.9482 N) ↔ 1 ≤ N) ∧
    ((2048 : ℝ) - 1 < effDof 512 (warmupWeight 0.9482 N) ↔ 5 ≤ N) ∧
    ((5504 : ℝ) - 1 < effDof 2048 (warmupWeight 0.9482 N) ↔ 3 ≤ N) ∧
    ((64000 : ℝ) - 1 < effDof 2048 (warmupWeight 0.9482 N) ↔ 45 ≤ N)

theorem full_rank_table (N : ℕ) :
    (2048 ≤ 2048 * N ↔ 1 ≤ N) ∧ (2048 ≤ 512 * N ↔ 4 ≤ N) ∧ (5504 ≤ 2048 * N ↔ 3 ≤ N) ∧
      (64000 ≤ 2048 * N ↔ 32 ≤ N)

noncomputable def gindikinGamma (m : ℕ) (s : ℝ) : ℝ :=
  Real.pi ^ ((m : ℝ) * (m - 1) / 4) * ∏ j ∈ Finset.range m, Real.Gamma (s - j / 2)

theorem gindikinGamma_poles (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    (∃ j ∈ Finset.range m, ∃ k : ℕ, ν / 2 - j / 2 = -k) ↔ ∃ i ∈ Finset.range m, ν = i

theorem gindikinGamma_pole_neg {m : ℕ} (hm : 2 ≤ m) :
    ∃ j ∈ Finset.range m, ∃ k : ℕ, (-1 : ℝ) / 2 - j / 2 = -k

theorem gindikinGamma_four_neg {ν : ℝ} (h2 : 2 < ν) (h3 : ν < 3) :
    gindikinGamma 4 (ν / 2) < 0
```

```lean
-- Rank.lean
theorem det_sum_eq_zero [DecidableEq m] {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t) (B : T → Matrix m n ℝ)
    (h : Fintype.card n * Fintype.card T < Fintype.card m) :
    (∑ t, c t • (B t * (B t)ᵀ)).det = 0
```
