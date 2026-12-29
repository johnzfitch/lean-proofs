# Bohr–Sommerfeld Asymptotics for Limit-Circle Jacobi Matrices: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`limit-circle-jacobi-asymptotics`](https://github.com/johnzfitch/limit-circle-jacobi-asymptotics). `README.md` in this
folder says where the two differ.

## Section 2.1: the Jacobi equation (2) and the regular solution

Paper: `a_k u_{k-1} + b_k u_k + a_{k+1} u_{k+1} = λ u_k` for `k ≥ 0`, with `a_0 := 0`, links `a_k > 0` (`k ≥ 1`) and a real diagonal; `J_0` is the matrix with the same links and `b ≡ 0`; the regular solution `p(λ)` has `p_{-1} = 0`, `p_0 = 1` and spans the solutions of the equation at all sites. Lean: `Jacobi` holds `a`, `b` with `a 0 = 0` and `0 < a k` for `k ≥ 1`; `act J u k` is `(Ju)_k` and `SolvesAt J lam u k` is the equation at the site `k` (at `k = 0` the first term vanishes); `reg J lam` is `p(λ)`. `solvesAt_reg`: `p` solves at every site. `eq_reg_of_solvesAt`: a solution at all sites is `u_0 p`. `eq_of_solvesAt`: a solution on the sites `k ≥ 1` is determined by `u_0`, `u_1`. All statements are about sequences (the explicit matrix); no operator on `ℓ²` is defined.

```lean
-- Basic.lean
structure Jacobi where
  /-- The links `a_k`. -/
  a : ℕ → ℝ
  /-- The diagonal `b_k`. -/
  b : ℕ → ℝ
  a_zero : a 0 = 0
  a_pos : ∀ k, 1 ≤ k → 0 < a k

def Jacobi.zeroDiag : Jacobi := { J with b := fun _ => 0 }

def Jacobi.act (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  J.a k * u (k - 1) + J.b k * u k + J.a (k + 1) * u (k + 1)

def Jacobi.SolvesAt (lam : ℝ) (u : ℕ → ℝ) (k : ℕ) : Prop := J.act u k = lam * u k

noncomputable def Jacobi.reg (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (lam - J.b 0) / J.a 1
  | k + 2 => ((lam - J.b (k + 1)) * reg lam (k + 1) - J.a (k + 1) * reg lam k) / J.a (k + 2)

lemma Jacobi.solvesAt_zero_iff {lam : ℝ} {u : ℕ → ℝ} :
    J.SolvesAt lam u 0 ↔ J.b 0 * u 0 + J.a 1 * u 1 = lam * u 0

lemma Jacobi.solvesAt_succ_iff {lam : ℝ} {u : ℕ → ℝ} {k : ℕ} :
    J.SolvesAt lam u (k + 1) ↔
      J.a (k + 1) * u k + J.b (k + 1) * u (k + 1) + J.a (k + 2) * u (k + 2) = lam * u (k + 1)

theorem Jacobi.eq_of_solvesAt {lam : ℝ} {u v : ℕ → ℝ} (hu : ∀ k, J.SolvesAt lam u (k + 1))
    (hv : ∀ k, J.SolvesAt lam v (k + 1)) (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v

theorem Jacobi.solvesAt_reg (lam : ℝ) (k : ℕ) : J.SolvesAt lam (J.reg lam) k

theorem Jacobi.eq_reg_of_solvesAt {lam : ℝ} {u : ℕ → ℝ} (hu : ∀ k, J.SolvesAt lam u k) :
    u = fun k => u 0 * J.reg lam k
```

## Equation (3): the Wronskian and the Green identity

Paper: `W_k(f,g) = a_{k+1}(f_k g_{k+1} - f_{k+1} g_k)` is independent of `k` when `f`, `g` solve (2) with the same `λ`; in the proof of Theorem 2.2, `W_k(f,h) - W_{k-1}(f,h) = f_k (Jh)_k - h_k (Jf)_k` and `W_k(p,g) - W_{k-1}(p,g) = -(λ - b_k) p_k g_k` for a solution `g` of `J_0 g = 0`. Lean: `W_succ` (one step) and `W_eq_W_zero` (constancy on the sites `k ≥ 1`); `W_succ_sub` and `W_zero` (Green identity for arbitrary sequences, at the sites `k ≥ 1` and at `0`); `W_succ_sub_of_solvesAt` (two spectral parameters); `W_succ_sub_of_solvesAt_zeroDiag` (the second display); `W_reg_reg`: `W_k(p(λ), p(λ')) = (λ' - λ) Σ_{j ≤ k} p_j(λ) p_j(λ')`.

```lean
-- Basic.lean
def Jacobi.W (f g : ℕ → ℝ) (k : ℕ) : ℝ := J.a (k + 1) * (f k * g (k + 1) - f (k + 1) * g k)

theorem Jacobi.W_succ {lam : ℝ} {f g : ℕ → ℝ} {k : ℕ} (hf : J.SolvesAt lam f (k + 1))
    (hg : J.SolvesAt lam g (k + 1)) : J.W f g (k + 1) = J.W f g k

theorem Jacobi.W_eq_W_zero {lam : ℝ} {f g : ℕ → ℝ} (hf : ∀ k, J.SolvesAt lam f (k + 1))
    (hg : ∀ k, J.SolvesAt lam g (k + 1)) (k : ℕ) : J.W f g k = J.W f g 0

theorem Jacobi.W_succ_sub (f h : ℕ → ℝ) (k : ℕ) :
    J.W f h (k + 1) - J.W f h k =
      f (k + 1) * J.act h (k + 1) - h (k + 1) * J.act f (k + 1)

theorem Jacobi.W_zero (f h : ℕ → ℝ) : J.W f h 0 = f 0 * J.act h 0 - h 0 * J.act f 0

theorem Jacobi.W_succ_sub_of_solvesAt {lam lam' : ℝ} {f g : ℕ → ℝ} {k : ℕ}
    (hf : J.SolvesAt lam f (k + 1)) (hg : J.SolvesAt lam' g (k + 1)) :
    J.W f g (k + 1) - J.W f g k = (lam' - lam) * (f (k + 1) * g (k + 1))

theorem Jacobi.W_succ_sub_of_solvesAt_zeroDiag {lam : ℝ} {f g : ℕ → ℝ} {k : ℕ}
    (hf : J.SolvesAt lam f (k + 1)) (hg : J.zeroDiag.SolvesAt 0 g (k + 1)) :
    J.W f g (k + 1) - J.W f g k = -(lam - J.b (k + 1)) * (f (k + 1) * g (k + 1))

theorem Jacobi.W_reg_reg (lam lam' : ℝ) (k : ℕ) :
    J.W (J.reg lam) (J.reg lam') k =
      (lam' - lam) * ∑ j ∈ range (k + 1), J.reg lam j * J.reg lam' j
```

## Equation (4): the solutions at λ = 0

Paper: the zero-diagonal recurrence at `λ = 0` has the solutions `P` (`P_0 = 1`, `P_1 = 0`) and `R` (`R_0 = 0`, `R_1 = 1/a_1`); `P_{2m} = (-1)^m ∏_{i=1}^m a_{2i-1}/a_{2i}`, `R_{2m+1} = ((-1)^m/a_1) ∏_{i=1}^m a_{2i}/a_{2i+1}`, `P_{2m+1} = R_{2m} = 0`, so `a_{2m+1} P_{2m} R_{2m+1} = 1` and `W(P,R) = 1`. Lean: `P`, `R` are defined by the recurrence `u_{k+2} = -(a_{k+1}/a_{k+2}) u_k`; `solvesAt_P`, `solvesAt_R` say that they solve the zero-diagonal equation; the products are written over `i = 0, …, m-1` (the paper's product after `i ↦ i+1`). `P_even_pos`, `R_odd_pos` give the signs `(-1)^m`. `eq_P_R_of_solvesAt`: every solution on the sites `k ≥ 1` is `u_0 P + a_1 u_1 R`.

```lean
-- Basic.lean
noncomputable def Jacobi.P : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k + 2 => -(J.a (k + 1) / J.a (k + 2)) * P k

noncomputable def Jacobi.R : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / J.a 1
  | k + 2 => -(J.a (k + 1) / J.a (k + 2)) * R k

theorem Jacobi.solvesAt_P (k : ℕ) : J.zeroDiag.SolvesAt 0 J.P k

theorem Jacobi.solvesAt_R (k : ℕ) : J.zeroDiag.SolvesAt 0 J.R (k + 1)

@[simp] theorem Jacobi.P_odd (m : ℕ) : J.P (2 * m + 1) = 0

@[simp] theorem Jacobi.R_even (m : ℕ) : J.R (2 * m) = 0

theorem Jacobi.P_even (m : ℕ) :
    J.P (2 * m) = (-1) ^ m * ∏ i ∈ range m, J.a (2 * i + 1) / J.a (2 * i + 2)

theorem Jacobi.R_odd (m : ℕ) :
    J.R (2 * m + 1) = (-1) ^ m / J.a 1 * ∏ i ∈ range m, J.a (2 * i + 2) / J.a (2 * i + 3)

theorem Jacobi.P_even_pos (m : ℕ) : 0 < (-1) ^ m * J.P (2 * m)

theorem Jacobi.R_odd_pos (m : ℕ) : 0 < (-1) ^ m * J.R (2 * m + 1)

theorem Jacobi.a_mul_P_mul_R (m : ℕ) : J.a (2 * m + 1) * J.P (2 * m) * J.R (2 * m + 1) = 1

theorem Jacobi.W_P_R (k : ℕ) : J.W J.P J.R k = 1

theorem Jacobi.eq_P_R_of_solvesAt {u : ℕ → ℝ} (hu : ∀ k, J.zeroDiag.SolvesAt 0 u (k + 1)) :
    u = fun k => u 0 * J.P k + J.a 1 * u 1 * J.R k
```

## Equation (8): the ratio of consecutive blocks

Paper: with `ε_m = (1/2)(log a_{2m+3} - 2 log a_{2m+2} + log a_{2m+1})` and `A_m = a_{2m+1}`, `A_{m+1} P_{2m+2}² / (A_m P_{2m}²) = a_{2m+3} a_{2m+1} / a_{2m+2}² = e^{2ε_m}`. Lean: `eps` is `ε_m`; `exp_two_mul_eps` is the second equality; `a_mul_P_sq_succ` is the first, written without the division: `a_{2m+3} P_{2m+2}² = e^{2ε_m} a_{2m+1} P_{2m}²`.

```lean
-- Basic.lean
noncomputable def Jacobi.eps (m : ℕ) : ℝ :=
  (1 / 2) * (log (J.a (2 * m + 3)) - 2 * log (J.a (2 * m + 2)) + log (J.a (2 * m + 1)))

theorem Jacobi.exp_two_mul_eps (m : ℕ) :
    exp (2 * J.eps m) = J.a (2 * m + 3) * J.a (2 * m + 1) / J.a (2 * m + 2) ^ 2

theorem Jacobi.a_mul_P_sq_succ (m : ℕ) :
    J.a (2 * m + 3) * J.P (2 * m + 2) ^ 2 =
      exp (2 * J.eps m) * (J.a (2 * m + 1) * J.P (2 * m) ^ 2)
```

## The normalised solutions; Proposition 2.1(c), the Wronskian

Paper: `P̃ = P/√ϖ`, `R̃ = R√ϖ` with `ϖ = lim A_m P_{2m}² N_m^{2κ'}`, and `W(P̃, R̃) = 1`. Lean: `ϖ` is a real parameter of `Pt`, `Rt`; `W_Pt_Rt` holds for every `ϖ > 0`. The limit that defines the paper's `ϖ`, and the other identities of (c), are not in this file.

```lean
-- Basic.lean
noncomputable def Jacobi.Pt (ϖ : ℝ) (k : ℕ) : ℝ := J.P k / √ϖ

noncomputable def Jacobi.Rt (ϖ : ℝ) (k : ℕ) : ℝ := J.R k * √ϖ

theorem Jacobi.solvesAt_Pt (ϖ : ℝ) (k : ℕ) : J.zeroDiag.SolvesAt 0 (J.Pt ϖ) k

theorem Jacobi.solvesAt_Rt (ϖ : ℝ) (k : ℕ) : J.zeroDiag.SolvesAt 0 (J.Rt ϖ) (k + 1)

theorem Jacobi.W_Pt_Rt {ϖ : ℝ} (hϖ : 0 < ϖ) (k : ℕ) : J.W (J.Pt ϖ) (J.Rt ϖ) k = 1
```

## The limit-circle condition

Paper: by Weyl's alternative at `λ = 0` the matrix is in the limit-circle case exactly when every solution at `λ = 0` is square-summable. Lean: this condition on the solutions is the definition. `IsLimitCircle J`: every solution of (2) at `λ = 0` on the sites `k ≥ 1` is square-summable. `IsLimitCircle₀ J`: `P` and `R` are square-summable. `isLimitCircle₀_iff`: the second is the first for the zero-diagonal matrix. The equivalence with `J_min` not being self-adjoint is a statement on operators and is not formalized.

```lean
-- Basic.lean
def Jacobi.IsLimitCircle : Prop :=
  ∀ u : ℕ → ℝ, (∀ k, J.SolvesAt 0 u (k + 1)) → Summable fun k => u k ^ 2

def Jacobi.IsLimitCircle₀ : Prop := Summable (fun k => J.P k ^ 2) ∧ Summable (fun k => J.R k ^ 2)

theorem Jacobi.isLimitCircle₀_iff : J.IsLimitCircle₀ ↔ J.zeroDiag.IsLimitCircle
```

## Hypotheses 2.1 to 2.3 and the links of Proposition 2.1

Paper: Hypothesis 2.2: `r_n → 0`, `|r_{n+1} - r_n| ≤ C n^{-1-δ}`, `δ ∈ (0,1]`. Proposition 2.1 assumes `a_n = c n^α (1 + κ'(-1)^n/n + r_n)` with such `r`, and says that this class contains Hypothesis 2.1 (`a_n = c n^α(1 + (κ + κ'(-1)^n)/n + e_n)`, `|e_n| ≤ C_e n^{-1-δ}`). Hypothesis 2.3: `|b_n| ≤ C_b (1+n)^β`. Lean: `SlowlyVarying r δ`, `Dimerised J c α κ' r` (for all large `n`), `SmallDiagonal J β`. `dimerised_of_hypD` and `slowlyVarying_of_bound`: links as in Hypothesis 2.1 are of the form of Proposition 2.1 with `r_n = κ/n + e_n`, and this `r` satisfies Hypothesis 2.2. `exists_dimerised`: for `c > 0`, any `α`, `κ'`, `b` and any `r → 0` such Jacobi data exist.

```lean
-- Basic.lean
structure SlowlyVarying (r : ℕ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  tendsto : Tendsto r atTop (𝓝 0)
  diff : ∃ C, ∀ᶠ n : ℕ in atTop, |r (n + 1) - r n| ≤ C * (n : ℝ) ^ (-1 - δ)

def Jacobi.Dimerised (c α κ' : ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, J.a n = c * (n : ℝ) ^ α * (1 + κ' * (-1) ^ n / n + r n)

def Jacobi.SmallDiagonal (β : ℝ) : Prop := ∃ C, ∀ n : ℕ, |J.b n| ≤ C * (1 + (n : ℝ)) ^ β

theorem Jacobi.dimerised_of_hypD {c α κ κ' : ℝ} {e : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, J.a n = c * (n : ℝ) ^ α * (1 + (κ + κ' * (-1) ^ n) / n + e n)) :
    J.Dimerised c α κ' fun n => κ / n + e n

theorem slowlyVarying_of_bound {κ δ : ℝ} {e : ℕ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : ∃ C, ∀ᶠ n : ℕ in atTop, |e n| ≤ C * (n : ℝ) ^ (-1 - δ)) :
    SlowlyVarying (fun n => κ / n + e n) δ

theorem exists_dimerised {c : ℝ} (hc : 0 < c) (α κ' : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (b : ℕ → ℝ) :
    ∃ J : Jacobi, J.b = b ∧ J.Dimerised c α κ' r
```

## Section 2.3: shears and the canonical increment

Paper: `L(γ) = (1 0; γ 1)`, `U(γ) = (1 -γ; 0 1)`; a matrix `S` moves the angle `ϑ` of a unit vector `v` to `ϑ + δ_S(ϑ)`, `δ_S(ϑ) = atan2(det[v,Sv], ⟨v,Sv⟩)`; for the shears `det[v,Sv] = γ cos²ϑ` or `γ sin²ϑ`, `δ_S ∈ (-π, π)`, `δ_S` has the sign of `γ` and depends continuously on `(γ, ϑ)`. Lean: `incr S θ` is the argument of `⟨v,Sv⟩ + i det[v,Sv]`. `mulVec_cos_sin`: `S (cos ϑ, sin ϑ) = |S v| (cos(ϑ + δ), sin(ϑ + δ))`. `incr_shearL`, `incr_shearU`: the two formulas. The sign is stated exactly: `δ > 0` iff `γ cos²ϑ > 0` (resp. `γ sin²ϑ > 0`), and the same for `< 0`.

```lean
-- Basic.lean
def shearL (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; γ, 1]

def shearU (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -γ; 0, 1]

noncomputable def incr (S : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  Complex.arg
    ⟨cos θ * (S 0 0 * cos θ + S 0 1 * sin θ) + sin θ * (S 1 0 * cos θ + S 1 1 * sin θ),
      cos θ * (S 1 0 * cos θ + S 1 1 * sin θ) - sin θ * (S 0 0 * cos θ + S 0 1 * sin θ)⟩

theorem mulVec_cos_sin (S : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    S *ᵥ ![cos θ, sin θ] =
      √((S *ᵥ ![cos θ, sin θ]) 0 ^ 2 + (S *ᵥ ![cos θ, sin θ]) 1 ^ 2) •
        ![cos (θ + incr S θ), sin (θ + incr S θ)]

lemma incr_shearL (γ θ : ℝ) :
    incr (shearL γ) θ = Complex.arg ⟨1 + γ * cos θ * sin θ, γ * cos θ ^ 2⟩

lemma incr_shearU (γ θ : ℝ) :
    incr (shearU γ) θ = Complex.arg ⟨1 - γ * cos θ * sin θ, γ * sin θ ^ 2⟩

theorem incr_shearL_mem_Ioo (γ θ : ℝ) : incr (shearL γ) θ ∈ Set.Ioo (-π) π

theorem incr_shearU_mem_Ioo (γ θ : ℝ) : incr (shearU γ) θ ∈ Set.Ioo (-π) π

theorem incr_shearL_pos_iff (γ θ : ℝ) : 0 < incr (shearL γ) θ ↔ 0 < γ * cos θ ^ 2

theorem incr_shearL_neg_iff (γ θ : ℝ) : incr (shearL γ) θ < 0 ↔ γ * cos θ ^ 2 < 0

theorem incr_shearU_pos_iff (γ θ : ℝ) : 0 < incr (shearU γ) θ ↔ 0 < γ * sin θ ^ 2

theorem incr_shearU_neg_iff (γ θ : ℝ) : incr (shearU γ) θ < 0 ↔ γ * sin θ ^ 2 < 0

theorem continuous_incr_shearL : Continuous fun p : ℝ × ℝ => incr (shearL p.1) p.2

theorem continuous_incr_shearU : Continuous fun p : ℝ × ℝ => incr (shearU p.1) p.2
```

## Equation (9) and the phase

Paper: `γ_k(λ) = (λ - b_k) P̃_k²` (`k` even), `(λ - b_k) R̃_k²` (`k` odd); `v_{-1} = (1,0)`, `v_k = L(γ_k) v_{k-1}` (`k` even), `U(γ_k) v_{k-1}` (`k` odd); `ψ_k(λ)` is the sum of the first `k+1` canonical increments, starting from the angle `0`; `ψ = lim ψ_k`. Lean: `gam`, `shear`, `vec`, `psiPartial`, `psi` with the constant `ϖ` as a parameter and the paper's indices (`vec J ϖ lam k` is `v_k`, `psiPartial J ϖ lam k` is `ψ_k`); `psi` is the limit where it exists. `gam_eq`: `γ_k = (λ - b_k)(P̃_k² + R̃_k²)` for every `k`. `vec_ne_zero` and `vec_eq_smul`: `v_k ≠ 0` and `v_k = |v_k| (cos ψ_k, sin ψ_k)`, so `ψ_k` is a lift of the angle of `v_k`. Convergence, monotonicity and the eigenvalue criterion (Theorem 2.2) are not in this file.

```lean
-- Basic.lean
noncomputable def Jacobi.gam (ϖ lam : ℝ) (k : ℕ) : ℝ :=
  if Even k then (lam - J.b k) * J.Pt ϖ k ^ 2 else (lam - J.b k) * J.Rt ϖ k ^ 2

noncomputable def Jacobi.shear (ϖ lam : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Even k then shearL (J.gam ϖ lam k) else shearU (J.gam ϖ lam k)

noncomputable def Jacobi.vec (ϖ lam : ℝ) : ℕ → Fin 2 → ℝ
  | 0 => J.shear ϖ lam 0 *ᵥ ![1, 0]
  | k + 1 => J.shear ϖ lam (k + 1) *ᵥ vec ϖ lam k

noncomputable def Jacobi.psiPartial (ϖ lam : ℝ) : ℕ → ℝ
  | 0 => incr (J.shear ϖ lam 0) 0
  | k + 1 => psiPartial ϖ lam k + incr (J.shear ϖ lam (k + 1)) (psiPartial ϖ lam k)

noncomputable def Jacobi.psi (ϖ lam : ℝ) : ℝ := limUnder atTop (J.psiPartial ϖ lam)

lemma Jacobi.gam_eq (ϖ lam : ℝ) (k : ℕ) :
    J.gam ϖ lam k = (lam - J.b k) * (J.Pt ϖ k ^ 2 + J.Rt ϖ k ^ 2)

@[simp] lemma Jacobi.det_shear (ϖ lam : ℝ) (k : ℕ) : (J.shear ϖ lam k).det = 1

theorem Jacobi.vec_ne_zero (ϖ lam : ℝ) (k : ℕ) : J.vec ϖ lam k ≠ 0

theorem Jacobi.vec_eq_smul (ϖ lam : ℝ) (k : ℕ) :
    J.vec ϖ lam k = √(J.vec ϖ lam k 0 ^ 2 + J.vec ϖ lam k 1 ^ 2) •
      ![cos (J.psiPartial ϖ lam k), sin (J.psiPartial ϖ lam k)]
```
