# Certified eigenvalues of the Eichler kernel: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in `shadow-series`. `README.md` in this
folder says where the two differ.

## The papers

This library serves the numerical tables of several papers of the shadow series, which are called by the
numbers of their folders: 01 is *Every Context Casts a Shadow*, 01b is *Mock Modular Forms and the Geometry of
Forgetting: Classical Foundations for Spectral Memory*, 02 is *Shadow KV*, 02p is *Shadow Tokens: Mathematical
Proofs*, 03 is *Scoped Spectral Memory*, 04 is *Ground-State Absoluteness* and 05 is *The Measure Deformation Bridge*. `sigma k α a b n` is the eigenvalue `σ_n` of the operator `T_α` with the kernel
`e^{-αt/2} (2cosh((t-s)/2))^{-k} e^{-αs/2}` on `L²([a, b], dt)`, and `fid σ λ = σ/(σ + λ)`; both are defined in the library
`EichlerKernel`. `α = 0` is `T_PT`. All papers use `k = 3/2`, except for two levels in 03. `ptFid L λ n` is the
fidelity `F_n` of `T_PT` at `k = 3/2` on an interval of length `L`.

```lean
-- Fidelity.lean
noncomputable def ptFid (L lam : ℝ) (n : ℕ) : ℝ := fid (sigma (3 / 2) 0 0 L n) lam
```

## The separable form of the kernel

`2^k e^{-αt/2} (2cosh((t-s)/2))^{-k} e^{-αs/2} = ∑_l c_l f_l(t) f_l(s)` with
`f_l(t) = e^{-αt/2} cosh(t/2)^{-k} tanh(t/2)^l` and `c_l = k(k+1)⋯(k+l-1)/l! > 0`. The quadratic form of `T_α` is a sum of squares,
and the trace of `2^k T_α` is `∫_a^b e^{-αt} dt`. This is not in the papers; it is the tool for the tables.

```lean
-- Separable.lean
noncomputable def cf (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => cf k l * (k + l) / (l + 1)

noncomputable def feat (k α : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-α * t / 2) * Real.cosh (t / 2) ^ (-k) * Real.tanh (t / 2) ^ l

theorem hasSum_binomial (k : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun l => cf k l * x ^ l) ((1 - x) ^ (-k))

theorem hasSum_aKer (k α t s : ℝ) :
    HasSum (fun l => cf k l * (feat k α l t * feat k α l s)) (2 ^ k * aKer k α t s)
```

```lean
-- Moments.lean
noncomputable def featL {a b : ℝ} (hab : a < b) (k α : ℝ) (l : ℕ) : Lp ℝ 2 (lebI a b) :=
  ((intervalMeasure_volume hab).memLp (continuous_feat k α l)).toLp (feat k α l)
```

```lean
-- KernelBound.lean
theorem hasSum_form_Top (hk : 0 < k) (hab : a < b) (α : ℝ) (u : Lp ℝ 2 (lebI a b)) :
    HasSum (fun l => cf k l * ⟪featL hab k α l, u⟫_ℝ ^ 2)
      (2 ^ k * ⟪EichlerKernel.Top k α a b u, u⟫_ℝ)

theorem hasSum_trace_Top (hk : 0 < k) (hab : a < b) (α : ℝ) :
    HasSum (fun l => cf k l * ‖featL hab k α l‖ ^ 2) (∫ t in a..b, Real.exp (-α * t))
```

## The bounds for `σ_n` from finitely many terms

The upper bound is a trace argument: what the first `M` terms and the `m` test functions miss is at most the trace of
the operator minus the trace of the finite matrix. The first two theorems are for orthonormal functions, the other two
for vectors that are only nearly orthonormal.

```lean
-- KernelBound.lean
theorem sigma_le_separable (hk : 0 < k) (hab : a < b) (α : ℝ) {m n : ℕ} (hn : n ≤ m)
    {e : Fin m → Lp ℝ 2 (lebI a b)} (he : Orthonormal ℝ e) (M : ℕ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hA : ∀ x : Fin m → ℝ, (∀ j : Fin m, j < n → x j = 0) →
      ∑ l ∈ range M, cf k l * ⟪featL hab k α l, ∑ i, x i • e i⟫_ℝ ^ 2 ≤ μ * ∑ i, x i ^ 2) :
    2 ^ k * sigma k α a b n ≤ μ + ((∫ t in a..b, Real.exp (-α * t)) -
      ∑ i, ∑ l ∈ range M, cf k l * ⟪featL hab k α l, e i⟫_ℝ ^ 2)

theorem le_sigma_separable (hk : 0 < k) (hab : a < b) (α : ℝ) {n : ℕ}
    {e : Fin (n + 1) → Lp ℝ 2 (lebI a b)} (he : Orthonormal ℝ e) (M : ℕ) {ν : ℝ}
    (hA : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → ν * ∑ i, x i ^ 2 <
      ∑ l ∈ range M, cf k l * ⟪featL hab k α l, ∑ i, x i • e i⟫_ℝ ^ 2) :
    ν ≤ 2 ^ k * sigma k α a b n
```

```lean
-- SeparableBound.lean
theorem le_sigma_of_separable (h : EigenSeq T σ ψ) (hκ : 0 < κ)
    (hform : ∀ u, HasSum (fun l => c l * ⟪F l, u⟫_ℝ ^ 2) (κ * ⟪T u, u⟫_ℝ)) {M : ℕ}
    (hc : ∀ l, 0 ≤ c l) (hd : ∀ l < M, d l ≤ c l) {n : ℕ} (e : Fin (n + 1) → H) {ν : ℝ}
    (hA : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → ν * ‖∑ i, x i • e i‖ ^ 2 <
      ∑ l ∈ range M, d l * ⟪F l, ∑ i, x i • e i⟫_ℝ ^ 2) : ν ≤ κ * σ n

theorem sigma_le_of_separable (h : EigenSeq T σ ψ) (hκ : 0 < κ)
    (hform : ∀ u, HasSum (fun l => c l * ⟪F l, u⟫_ℝ ^ 2) (κ * ⟪T u, u⟫_ℝ))
    (htr : HasSum (fun l => c l * ‖F l‖ ^ 2) τ) {M : ℕ} (hc : ∀ l, 0 ≤ c l)
    (hd0 : ∀ l < M, 0 ≤ d l) (hd : ∀ l < M, d l ≤ c l) {m n : ℕ} (hn : n ≤ m) (e : Fin m → H)
    {γ μ : ℝ} (hγ : 0 < γ) (hG : ∀ x : Fin m → ℝ, ‖∑ i, x i • e i‖ ^ 2 ≤ γ * ∑ i, x i ^ 2)
    (hμ : 0 ≤ μ) (hA : ∀ x : Fin m → ℝ, (∀ j : Fin m, j < n → ⟪e j, ∑ i, x i • e i⟫_ℝ = 0) →
      ∑ l ∈ range M, d l * ⟪F l, ∑ i, x i • e i⟫_ℝ ^ 2 ≤ μ * ‖∑ i, x i • e i‖ ^ 2) :
    κ * σ n ≤ μ + τ - (∑ i, ∑ l ∈ range M, d l * ⟪F l, e i⟫_ℝ ^ 2) / γ
```

## The inner products of the `f_l`

On `[-L/2, L/2]` the inner product of `f_l` and `f_m` depends on `l + m` only, and these moments satisfy a recursion.

```lean
-- Moments.lean
noncomputable def momFun (k α : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-α * t) * Real.cosh (t / 2) ^ (-(2 * k)) * Real.tanh (t / 2) ^ s

noncomputable def mom (k α L : ℝ) (s : ℕ) : ℝ := ∫ t in (-L / 2)..(L / 2), momFun k α s t

lemma inner_featL {L : ℝ} (hL : -L / 2 < L / 2) (k α : ℝ) (l m : ℕ) :
    ⟪featL hL k α l, featL hL k α m⟫_ℝ = mom k α L (l + m)

theorem mom_rec (k α L : ℝ) (n : ℕ) :
    (n + 1) * mom k α L n = 2 * α * mom k α L (n + 1) + (n + 1 + 2 * k) * mom k α L (n + 2) +
      2 * (momFun k α (n + 1) (L / 2) - momFun k α (n + 1) (-L / 2))

theorem abs_mom_le {k α L W : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hW : L * Real.exp (|α| * L / 2) ≤ W) (s : ℕ) :
    |mom k α L s| ≤ Real.tanh (L / 4) ^ s * W
```

## The computation

A certificate is a list of integers: enclosures of `tanh(L/4)`, of the boundary terms and of the trace, and a matrix `Q` of
coefficients of test functions in the `f_l`. `check` computes the moments with error bounds from the recursion, then the two finite
matrices, and tests that some symmetric matrices are diagonally dominant. All steps are operations with integers, and
Lean evaluates them in its kernel. `Params.Fits` says that the enclosures are correct for the length `L`; it is proved for every
certificate. `Cert.sigma_zero_bounds` is the result for `T_PT` and any `k`, `Cert.sigma_alpha_bounds` the one for `T_α` on
`[-L, 0]` at `k = 3/2`.

```lean
-- Program.lean
structure Ball where
  mid : ℤ
  rad : ℕ

structure Params where
  p : ℕ
  q : ℕ
  an : ℕ
  ad : ℕ
  S : ℕ
  Sc : ℕ
  x : Ball
  be : Ball
  bo : Ball
  W : ℕ

def nextMom (P : Params) (s : ℕ) (A B b : Ball) : Ball :=
  ⟨(((2 * P.an * P.q : ℕ) : ℤ) * A.mid + (((s * P.q + 2 * P.p) * P.ad : ℕ) : ℤ) * B.mid +
      ((2 * P.ad * P.q : ℕ) : ℤ) * b.mid) / ((s * P.ad * P.q : ℕ) : ℤ),
    (2 * P.an * P.q * A.rad + (s * P.q + 2 * P.p) * P.ad * B.rad + 2 * P.ad * P.q * b.rad) /
      (s * P.ad * P.q) + 2⟩

def moms (P : Params) : ℕ → ℕ → Ball → Ball → Ball → List Ball
  | 0, _, pw, _, _ =>
    [⟨0, P.W * (pw.mid.natAbs + pw.rad)⟩, ⟨0, P.W * (pw.mid.natAbs + pw.rad)⟩]
  | n + 1, s, pw, b, b' =>
    match moms P n (s + 1) (pw.mulR P.S P.x) b' b with
    | A :: B :: l =>
      nextMom P (s + 1) A B ((pw.mulR P.S P.x).mulR P.S b') :: A :: B :: l
    | _ => []

structure Cert extends Params where
  steps : ℕ
  M : ℕ
  R : ℕ
  Q : List (List ℤ)
  g : ℕ
  tr : ℕ
  K : ℕ
  r : ℕ

def check0 (C : Cert) : Bool :=
  Nat.blt 0 C.p && Nat.blt 0 C.q && Nat.blt 0 C.ad && Nat.blt 0 C.S && Nat.blt 0 C.Sc &&
    Nat.blt 0 C.K && Nat.blt 0 C.g && maxRad C.R C.balls &&
    C.Q.all fun q => Nat.ble (q.length + C.M) (C.steps + 2) && Nat.ble q.length C.M

def checkG (C : Cert) : Bool :=
  allB (fun i => decide
    (sumZ (fun j => (((entry C.gram i j).natAbs + C.errG i j : ℕ) : ℤ)) C.m ≤ C.g)) C.m

def checkT (C : Cert) : Bool :=
  decide ((C.tr : ℤ) ≤ sumZ (fun i => entry C.form i i - C.errA i i) C.m)

def checkLo (C : Cert) (n lo : ℕ) : Bool :=
  Nat.blt n C.m && allB (fun i => decide (0 < sumZ (fun j => cond (Nat.beq i j)
    (-C.cell lo i j - C.errC lo i j)
    (-(((C.cell lo i j).natAbs + C.errC lo i j : ℕ) : ℤ))) (n + 1))) (n + 1)

def checkUp (C : Cert) (n mu : ℕ) : Bool :=
  Nat.ble n C.m && allB (fun i => decide (0 ≤ sumZ (fun j => cond (Nat.beq i j)
    (C.cell (C.pen n mu i j) i j - C.errC (C.pen n mu i j) i j)
    (-(((C.cell (C.pen n mu i j) i j).natAbs + C.errC (C.pen n mu i j) i j : ℕ) : ℤ))) C.m)) C.m

def checkAll (C : Cert) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, b :: l => C.checkLo n b.1 && C.checkUp n b.2 && C.checkAll (n + 1) l

def check (C : Cert) (l : List (ℕ × ℕ)) : Bool :=
  C.check0 && C.checkG && C.checkT && C.checkAll 0 l
```

```lean
-- MomentBounds.lean
structure Params.Fits (P : Params) (L : ℝ) : Prop where
  pos : 0 < L
  p : 0 < P.p
  q : 0 < P.q
  ad : 0 < P.ad
  S : 0 < P.S
  hx : Near P.S (Real.tanh (L / 4)) P.x
  he : Near P.S (bdry P.k P.α L 0) P.be
  ho : Near P.S (bdry P.k P.α L 1) P.bo
  hW : L * Real.exp (P.α * L / 2) ≤ P.W
```

```lean
-- Enclosure.lean
lemma Cert.sigma_zero_bounds {C : Cert} {l : List (ℕ × ℕ)} {k L L₂ t₁ t₂ lo hi : ℝ}
    (h : C.check l = true) (hL : C.toParams.Fits L) (hL₂ : L ≤ L₂) (hk : C.k = k)
    (han : C.an = 0) (ht : t₁ ≤ 2 ^ k ∧ 2 ^ k ≤ t₂) (n : ℕ) (hn : n < l.length) (hlo : 0 ≤ lo)
    (hhi : 0 ≤ hi) (h1 : lo * t₂ ≤ (l.getD n (0, 0)).1 / C.K)
    (h2 : (l.getD n (0, 0)).2 / C.K + L₂ - C.tr / (C.Sc * C.S * C.g) ≤ hi * t₁) :
    lo ≤ sigma k 0 0 L n ∧ sigma k 0 0 L n ≤ hi

lemma Cert.sigma_pt_bounds {C : Cert} {l : List (ℕ × ℕ)} {L L₂ lo hi : ℝ}
    (h : C.check l = true) (hL : C.toParams.Fits L) (hL₂ : L ≤ L₂) (hp : C.p = 3) (hq : C.q = 2)
    (han : C.an = 0) (n : ℕ) (hn : n < l.length) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo * 2.828427124746191 ≤ (l.getD n (0, 0)).1 / C.K)
    (h2 : (l.getD n (0, 0)).2 / C.K + L₂ - C.tr / (C.Sc * C.S * C.g) ≤ hi * 2.828427124746190) :
    sigma (3 / 2) 0 0 L n ∈ Set.Icc lo hi

lemma Cert.sigma_alpha_bounds {C : Cert} {l : List (ℕ × ℕ)} {α L w₁ w₂ lo hi : ℝ}
    (h : C.check l = true) (hL : C.toParams.Fits L) (hp : C.p = 3) (hq : C.q = 2)
    (hα : C.α = α) (hα0 : 0 < α)
    (hw : w₁ ≤ Real.exp (α * L / 2) ∧ Real.exp (α * L / 2) ≤ w₂)
    (n : ℕ) (hn : n < l.length) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo * 2.828427124746191 ≤ w₁ * ((l.getD n (0, 0)).1 / C.K))
    (h2 : w₂ * ((l.getD n (0, 0)).2 / C.K + (w₂ - w₂⁻¹) / α - C.tr / (C.Sc * C.S * C.g)) ≤
      hi * 2.828427124746190) : sigma (3 / 2) α (-L) 0 n ∈ Set.Icc lo hi
```

## The eigenvalues of `T_PT` at `k = 3/2`

One file for each length. The files `Threshold….lean` are for the lengths `0.005` below and above the thresholds of 01.

```lean
-- Data/Pt069.lean
theorem sigma_pt069 :
    sigma (3 / 2) 0 0 (0.69 : ℝ) 0 ∈ Set.Icc (0.2404231 : ℝ) 0.2404232 ∧
    sigma (3 / 2) 0 0 (0.69 : ℝ) 1 ∈ Set.Icc (0.0034944 : ℝ) 0.0034945 ∧
    sigma (3 / 2) 0 0 (0.69 : ℝ) 2 ∈ Set.Icc (0.0000340 : ℝ) 0.0000341 ∧
    sigma (3 / 2) 0 0 (0.69 : ℝ) 3 ∈ Set.Icc (0.0000002 : ℝ) 0.0000003
```

```lean
-- Data/Pt070.lean
theorem sigma_pt070 :
    sigma (3 / 2) 0 0 (0.7 : ℝ) 0 ∈ Set.Icc (0.2438059 : ℝ) 0.2438060 ∧
    sigma (3 / 2) 0 0 (0.7 : ℝ) 1 ∈ Set.Icc (0.0036445 : ℝ) 0.0036446 ∧
    sigma (3 / 2) 0 0 (0.7 : ℝ) 2 ∈ Set.Icc (0.0000365 : ℝ) 0.0000366 ∧
    sigma (3 / 2) 0 0 (0.7 : ℝ) 3 ∈ Set.Icc (0.0000003 : ℝ) 0.0000004
```

```lean
-- Data/PtLogTwo.lean
theorem sigma_ptLogTwo :
    sigma (3 / 2) 0 0 (Real.log 2) 0 ∈ Set.Icc (0.2414881 : ℝ) 0.2414882 ∧
    sigma (3 / 2) 0 0 (Real.log 2) 1 ∈ Set.Icc (0.0035412 : ℝ) 0.0035413 ∧
    sigma (3 / 2) 0 0 (Real.log 2) 2 ∈ Set.Icc (0.0000347 : ℝ) 0.0000348 ∧
    sigma (3 / 2) 0 0 (Real.log 2) 3 ∈ Set.Icc (0.0000003 : ℝ) 0.0000004
```

```lean
-- Data/Pt150.lean
theorem sigma_pt150 :
    sigma (3 / 2) 0 0 (1.5 : ℝ) 0 ∈ Set.Icc (0.4973873 : ℝ) 0.4973874 ∧
    sigma (3 / 2) 0 0 (1.5 : ℝ) 1 ∈ Set.Icc (0.0315268 : ℝ) 0.0315269 ∧
    sigma (3 / 2) 0 0 (1.5 : ℝ) 2 ∈ Set.Icc (0.0013611 : ℝ) 0.0013612 ∧
    sigma (3 / 2) 0 0 (1.5 : ℝ) 3 ∈ Set.Icc (0.0000527 : ℝ) 0.0000528
```

```lean
-- Data/Pt266.lean
theorem sigma_pt266 :
    sigma (3 / 2) 0 0 (2.66 : ℝ) 0 ∈ Set.Icc (0.7913831 : ℝ) 0.7913832 ∧
    sigma (3 / 2) 0 0 (2.66 : ℝ) 1 ∈ Set.Icc (0.1317928 : ℝ) 0.1317929 ∧
    sigma (3 / 2) 0 0 (2.66 : ℝ) 2 ∈ Set.Icc (0.0154735 : ℝ) 0.0154736 ∧
    sigma (3 / 2) 0 0 (2.66 : ℝ) 3 ∈ Set.Icc (0.0016232 : ℝ) 0.0016233
```

```lean
-- Data/Pt4605.lean
theorem sigma_pt4605 :
    sigma (3 / 2) 0 0 (4.605 : ℝ) 0 ∈ Set.Icc (1.1103839 : ℝ) 1.1103850 ∧
    sigma (3 / 2) 0 0 (4.605 : ℝ) 1 ∈ Set.Icc (0.3867556 : ℝ) 0.3867567 ∧
    sigma (3 / 2) 0 0 (4.605 : ℝ) 2 ∈ Set.Icc (0.1009023 : ℝ) 0.1009035 ∧
    sigma (3 / 2) 0 0 (4.605 : ℝ) 3 ∈ Set.Icc (0.0234835 : ℝ) 0.0234846 ∧
    sigma (3 / 2) 0 0 (4.605 : ℝ) 4 ∈ Set.Icc (0.0051830 : ℝ) 0.0051841
```

```lean
-- Data/PtLogHundred.lean
theorem sigma_ptLogHundred :
    sigma (3 / 2) 0 0 (Real.log 100) 0 ∈ Set.Icc (1.1104046 : ℝ) 1.1104057 ∧
    sigma (3 / 2) 0 0 (Real.log 100) 1 ∈ Set.Icc (0.3867791 : ℝ) 0.3867802 ∧
    sigma (3 / 2) 0 0 (Real.log 100) 2 ∈ Set.Icc (0.1009132 : ℝ) 0.1009143 ∧
    sigma (3 / 2) 0 0 (Real.log 100) 3 ∈ Set.Icc (0.0234871 : ℝ) 0.0234882 ∧
    sigma (3 / 2) 0 0 (Real.log 100) 4 ∈ Set.Icc (0.0051841 : ℝ) 0.0051852
```

```lean
-- Data/Pt461.lean
theorem sigma_pt461 :
    sigma (3 / 2) 0 0 (4.61 : ℝ) 0 ∈ Set.Icc (1.1109927 : ℝ) 1.1109938 ∧
    sigma (3 / 2) 0 0 (4.61 : ℝ) 1 ∈ Set.Icc (0.3874460 : ℝ) 0.3874471 ∧
    sigma (3 / 2) 0 0 (4.61 : ℝ) 2 ∈ Set.Icc (0.1012222 : ℝ) 0.1012233 ∧
    sigma (3 / 2) 0 0 (4.61 : ℝ) 3 ∈ Set.Icc (0.0235905 : ℝ) 0.0235917 ∧
    sigma (3 / 2) 0 0 (4.61 : ℝ) 4 ∈ Set.Icc (0.0052138 : ℝ) 0.0052150
```

```lean
-- Data/PtLogThousand.lean
theorem sigma_ptLogThousand :
    sigma (3 / 2) 0 0 (Real.log 1000) 0 ∈ Set.Icc (1.3183476 : ℝ) 1.3185352 ∧
    sigma (3 / 2) 0 0 (Real.log 1000) 1 ∈ Set.Icc (0.6833954 : ℝ) 0.6835830 ∧
    sigma (3 / 2) 0 0 (Real.log 1000) 2 ∈ Set.Icc (0.2816754 : ℝ) 0.2818631 ∧
    sigma (3 / 2) 0 0 (Real.log 1000) 3 ∈ Set.Icc (0.1040322 : ℝ) 0.1042198
```

```lean
-- Data/Pt691.lean
theorem sigma_pt691 :
    sigma (3 / 2) 0 0 (6.91 : ℝ) 0 ∈ Set.Icc (1.3184952 : ℝ) 1.3185405 ∧
    sigma (3 / 2) 0 0 (6.91 : ℝ) 1 ∈ Set.Icc (0.6836558 : ℝ) 0.6837011 ∧
    sigma (3 / 2) 0 0 (6.91 : ℝ) 2 ∈ Set.Icc (0.2818733 : ℝ) 0.2819185 ∧
    sigma (3 / 2) 0 0 (6.91 : ℝ) 3 ∈ Set.Icc (0.1041456 : ℝ) 0.1041909 ∧
    sigma (3 / 2) 0 0 (6.91 : ℝ) 4 ∈ Set.Icc (0.0364280 : ℝ) 0.0364733
```

```lean
-- Data/Pt1000Bounds.lean
theorem sigma_pt1000 :
    sigma (3 / 2) 0 0 (10 : ℝ) 0 ∈ Set.Icc (1.462952 : ℝ) 1.463203 ∧
    sigma (3 / 2) 0 0 (10 : ℝ) 1 ∈ Set.Icc (0.979792 : ℝ) 0.980043 ∧
    sigma (3 / 2) 0 0 (10 : ℝ) 2 ∈ Set.Icc (0.553451 : ℝ) 0.553702 ∧
    sigma (3 / 2) 0 0 (10 : ℝ) 3 ∈ Set.Icc (0.283428 : ℝ) 0.283680
```

```lean
-- Data/Pt1025Bounds.lean
theorem sigma_pt1025 :
    sigma (3 / 2) 0 0 (10.25 : ℝ) 0 ∈ Set.Icc (1.470909 : ℝ) 1.471619 ∧
    sigma (3 / 2) 0 0 (10.25 : ℝ) 1 ∈ Set.Icc (0.998825 : ℝ) 0.999535
```

```lean
-- Data/Pt1035Bounds.lean
theorem sigma_pt1035 :
    sigma (3 / 2) 0 0 (10.35 : ℝ) 0 ∈ Set.Icc (1.4739 : ℝ) 1.4808 ∧
    sigma (3 / 2) 0 0 (10.35 : ℝ) 1 ∈ Set.Icc (1.0061 : ℝ) 1.0131
```

```lean
-- Data/ThresholdShort.lean
theorem sigma_thr0275 :
    sigma (3 / 2) 0 0 (0.275 : ℝ) 0 ∈ Set.Icc (0.0969984 : ℝ) 0.0969985

theorem sigma_thr0285 :
    sigma (3 / 2) 0 0 (0.285 : ℝ) 0 ∈ Set.Icc (0.1005081 : ℝ) 0.1005082

theorem sigma_thr2355 :
    sigma (3 / 2) 0 0 (2.355 : ℝ) 0 ∈ Set.Icc (0.7227906 : ℝ) 0.7227913 ∧
    sigma (3 / 2) 0 0 (2.355 : ℝ) 1 ∈ Set.Icc (0.0993920 : ℝ) 0.0993927

theorem sigma_thr2365 :
    sigma (3 / 2) 0 0 (2.365 : ℝ) 0 ∈ Set.Icc (0.7251349 : ℝ) 0.7251355 ∧
    sigma (3 / 2) 0 0 (2.365 : ℝ) 1 ∈ Set.Icc (0.1003956 : ℝ) 0.1003963
```

```lean
-- Data/ThresholdTwo.lean
theorem sigma_thr4585 :
    sigma (3 / 2) 0 0 (4.585 : ℝ) 0 ∈ Set.Icc (1.1079398 : ℝ) 1.1079532 ∧
    sigma (3 / 2) 0 0 (4.585 : ℝ) 1 ∈ Set.Icc (0.3839934 : ℝ) 0.3840067 ∧
    sigma (3 / 2) 0 0 (4.585 : ℝ) 2 ∈ Set.Icc (0.0996274 : ℝ) 0.0996407

theorem sigma_thr4595 :
    sigma (3 / 2) 0 0 (4.595 : ℝ) 0 ∈ Set.Icc (1.1091636 : ℝ) 1.1091774 ∧
    sigma (3 / 2) 0 0 (4.595 : ℝ) 1 ∈ Set.Icc (0.3853746 : ℝ) 0.3853884 ∧
    sigma (3 / 2) 0 0 (4.595 : ℝ) 2 ∈ Set.Icc (0.1002640 : ℝ) 0.1002777
```

```lean
-- Data/ThresholdThree.lean
theorem sigma_thr6815 :
    sigma (3 / 2) 0 0 (6.815 : ℝ) 0 ∈ Set.Icc (1.3121764 : ℝ) 1.3123900 ∧
    sigma (3 / 2) 0 0 (6.815 : ℝ) 1 ∈ Set.Icc (0.6726095 : ℝ) 0.6728231 ∧
    sigma (3 / 2) 0 0 (6.815 : ℝ) 2 ∈ Set.Icc (0.2735569 : ℝ) 0.2737705 ∧
    sigma (3 / 2) 0 0 (6.815 : ℝ) 3 ∈ Set.Icc (0.0996692 : ℝ) 0.0998828

theorem sigma_thr6825 :
    sigma (3 / 2) 0 0 (6.825 : ℝ) 0 ∈ Set.Icc (1.3128483 : ℝ) 1.3131790 ∧
    sigma (3 / 2) 0 0 (6.825 : ℝ) 1 ∈ Set.Icc (0.6737777 : ℝ) 0.6741085 ∧
    sigma (3 / 2) 0 0 (6.825 : ℝ) 2 ∈ Set.Icc (0.2744243 : ℝ) 0.2747551 ∧
    sigma (3 / 2) 0 0 (6.825 : ℝ) 3 ∈ Set.Icc (0.1001356 : ℝ) 0.1004664
```

## The eigenvalues of `T_α` at `k = 3/2`, `L = 4.605`, and of `T_PT` at `k = 1.9` and `k = 1.75`

```lean
-- Data/Bridge02.lean
theorem sigma_bridge02 :
    sigma (3 / 2) (1 / 5) (-4.605) 0 0 ∈ Set.Icc (1.8588004 : ℝ) 1.8588005 ∧
    sigma (3 / 2) (1 / 5) (-4.605) 0 1 ∈ Set.Icc (0.6069585 : ℝ) 0.6069587 ∧
    sigma (3 / 2) (1 / 5) (-4.605) 0 2 ∈ Set.Icc (0.1591751 : ℝ) 0.1591752 ∧
    sigma (3 / 2) (1 / 5) (-4.605) 0 3 ∈ Set.Icc (0.0371454 : ℝ) 0.0371456 ∧
    sigma (3 / 2) (1 / 5) (-4.605) 0 4 ∈ Set.Icc (0.0082067 : ℝ) 0.0082068
```

```lean
-- Data/Bridge05.lean
theorem sigma_bridge05 :
    sigma (3 / 2) (1 / 2) (-4.605) 0 0 ∈ Set.Icc (4.7682603 : ℝ) 4.7682604 ∧
    sigma (3 / 2) (1 / 2) (-4.605) 0 1 ∈ Set.Icc (1.1904764 : ℝ) 1.1904766 ∧
    sigma (3 / 2) (1 / 2) (-4.605) 0 2 ∈ Set.Icc (0.3105656 : ℝ) 0.3105658 ∧
    sigma (3 / 2) (1 / 2) (-4.605) 0 3 ∈ Set.Icc (0.0733376 : ℝ) 0.0733378 ∧
    sigma (3 / 2) (1 / 2) (-4.605) 0 4 ∈ Set.Icc (0.0162905 : ℝ) 0.0162907
```

```lean
-- Data/Bridge08.lean
theorem sigma_bridge08 :
    sigma (3 / 2) (4 / 5) (-4.605) 0 0 ∈ Set.Icc (13.8774070 : ℝ) 13.8774072 ∧
    sigma (3 / 2) (4 / 5) (-4.605) 0 1 ∈ Set.Icc (2.4852650 : ℝ) 2.4852651 ∧
    sigma (3 / 2) (4 / 5) (-4.605) 0 2 ∈ Set.Icc (0.6025683 : ℝ) 0.6025685 ∧
    sigma (3 / 2) (4 / 5) (-4.605) 0 3 ∈ Set.Icc (0.1434752 : ℝ) 0.1434754 ∧
    sigma (3 / 2) (4 / 5) (-4.605) 0 4 ∈ Set.Icc (0.0321733 : ℝ) 0.0321735
```

```lean
-- Data/Bridge10.lean
theorem sigma_bridge10 :
    sigma (3 / 2) 1 (-4.605) 0 0 ∈ Set.Icc (29.4980222 : ℝ) 29.4980228 ∧
    sigma (3 / 2) 1 (-4.605) 0 1 ∈ Set.Icc (4.2626179 : ℝ) 4.2626185 ∧
    sigma (3 / 2) 1 (-4.605) 0 2 ∈ Set.Icc (0.9471526 : ℝ) 0.9471532 ∧
    sigma (3 / 2) 1 (-4.605) 0 3 ∈ Set.Icc (0.2236291 : ℝ) 0.2236296 ∧
    sigma (3 / 2) 1 (-4.605) 0 4 ∈ Set.Icc (0.0504838 : ℝ) 0.0504843
```

```lean
-- Data/UserLevel.lean
theorem sigma_userLevel :
    sigma (19 / 10) 0 0 (Real.log 1000) 0 ∈ Set.Icc (0.9081141 : ℝ) 0.9084503 ∧
    sigma (19 / 10) 0 0 (Real.log 1000) 1 ∈ Set.Icc (0.5314103 : ℝ) 0.5317466 ∧
    sigma (19 / 10) 0 0 (Real.log 1000) 2 ∈ Set.Icc (0.2485451 : ℝ) 0.2488813 ∧
    sigma (19 / 10) 0 0 (Real.log 1000) 3 ∈ Set.Icc (0.1020890 : ℝ) 0.1024253
```

```lean
-- Data/RoleLevel.lean
theorem sigma_roleLevel :
    sigma (7 / 4) 0 0 (Real.log 1000) 0 ∈ Set.Icc (1.0423797 : ℝ) 1.0426537 ∧
    sigma (7 / 4) 0 0 (Real.log 1000) 1 ∈ Set.Icc (0.5860046 : ℝ) 0.5862786 ∧
    sigma (7 / 4) 0 0 (Real.log 1000) 2 ∈ Set.Icc (0.2624288 : ℝ) 0.2627028 ∧
    sigma (7 / 4) 0 0 (Real.log 1000) 3 ∈ Set.Icc (0.1038060 : ℝ) 0.1040800
```

## 01 and 01b, Table 1

The fidelities `F_0, …, F_3` at `k = 3/2`, `λ = 0.1`, and the number of resolved bands:

| `L` | `e^L` | `F_0` | `F_1` | `F_2` | `F_3` | resolved bands |
|---|---|---|---|---|---|---|
| 0.69 | 2 | 0.71 | 0.03 | 0.00 | 0.00 | 1 |
| 2.66 | 14 | 0.89 | 0.57 | 0.13 | 0.02 | 2 |
| 4.61 | 100 | 0.92 | 0.79 | 0.50 | 0.19 | 3 |
| 6.91 | 1000 | 0.93 | 0.87 | 0.74 | 0.51 | 4 |

`IsRow L λ r d N` says that the four fidelities at the length `L` differ from the entries of `r` by at most `d`, and that
`F_n ≥ 1/2` holds exactly for `n < N`.

```lean
-- Fidelity.lean
def IsRow (L lam : ℝ) (r : Fin 4 → ℝ) (d : ℝ) (N : ℕ) : Prop :=
  (∀ i : Fin 4, |ptFid L lam i - r i| ≤ d) ∧ ∀ n, 1 / 2 ≤ ptFid L lam n ↔ n < N
```

```lean
-- TableOne.lean
theorem table_one :
    IsRow 0.69 0.1 ![0.71, 0.03, 0.00, 0.00] 0.005 1 ∧
    IsRow 2.66 0.1 ![0.89, 0.57, 0.13, 0.02] 0.005 2 ∧
    IsRow 4.61 0.1 ![0.92, 0.79, 0.50, 0.19] 0.005 3 ∧
    IsRow 6.91 0.1 ![0.93, 0.87, 0.74, 0.51] 0.005 4

theorem table_one_log :
    IsRow (Real.log 2) 0.1 ![0.71, 0.03, 0, 0] 0.005 1 ∧
    IsRow (Real.log 100) 0.1 ![0.92, 0.79, 0.50, 0.19] 0.005 3 ∧
    IsRow (Real.log 1000) 0.1 ![0.93, 0.87, 0.74, 0.51] 0.005 4

theorem table_one_two {L : ℝ} (hL : L ∈ Icc 0.69 (Real.log 2)) :
    IsRow L 0.1 ![0.71, 0.03, 0, 0] 0.005 1

theorem table_one_fourteen : IsRow 2.66 0.1 ![0.89, 0.57, 0.13, 0.02] 0.005 2

theorem table_one_hundred {L : ℝ} (hL : L ∈ Icc 4.605 4.61) :
    IsRow L 0.1 ![0.92, 0.79, 0.50, 0.19] 0.005 3

theorem table_one_thousand {L : ℝ} (hL : L ∈ Icc (Real.log 1000) 6.91) :
    IsRow L 0.1 ![0.93, 0.87, 0.74, 0.51] 0.005 4
```

## 01, the text after Theorem 5.9, and 01b, the text after Theorem 5.13

For `k = 3/2` and `λ = 0.1` the resolution thresholds are `L*_0, …, L*_3 ≈ 0.28, 2.36, 4.59, 6.82`. 01b: the gap `F_0 - F_1` is `0.12` at
`L = 4.6` and `0.06` at `L = 6.9`. 01, the remark on the two axes of memory quality: at `L ≈ 2` a single band is resolved. `Lstar k λ n` is the
smallest length with `F_n ≥ 1/2`; it is defined in `EichlerKernel`.

```lean
-- Thresholds.lean
theorem thresholds :
    |Lstar (3 / 2) 0.1 0 - 0.28| ≤ 0.005 ∧ |Lstar (3 / 2) 0.1 1 - 2.36| ≤ 0.005 ∧
    |Lstar (3 / 2) 0.1 2 - 4.59| ≤ 0.005 ∧ |Lstar (3 / 2) 0.1 3 - 6.82| ≤ 0.005

theorem threshold_gaps :
    |Lstar (3 / 2) 0.1 1 - Lstar (3 / 2) 0.1 0 - 2.08| ≤ 0.01 ∧
    |Lstar (3 / 2) 0.1 2 - Lstar (3 / 2) 0.1 1 - 2.23| ≤ 0.01 ∧
    |Lstar (3 / 2) 0.1 3 - Lstar (3 / 2) 0.1 2 - 2.23| ≤ 0.01

theorem resolved_bands (L : ℝ) :
    (L ∈ Ico 0.285 2.355 → ∀ n, 1 / 2 ≤ ptFid L 0.1 n ↔ n < 1) ∧
    (L ∈ Ico 2.365 4.585 → ∀ n, 1 / 2 ≤ ptFid L 0.1 n ↔ n < 2) ∧
    (L ∈ Ico 4.595 6.815 → ∀ n, 1 / 2 ≤ ptFid L 0.1 n ↔ n < 3)
```

```lean
-- TableOne.lean
theorem fidelity_gap {L : ℝ} :
    (L ∈ Icc 4.595 4.61 → |ptFid L 0.1 0 - ptFid L 0.1 1 - 0.12| ≤ 0.005) ∧
    (L ∈ Icc 6.825 6.91 → |ptFid L 0.1 0 - ptFid L 0.1 1 - 0.06| ≤ 0.005)
```

## 04, before Corollary 3.2; 02p, Remark 4.2; 01b, Remark 5.8

A history that goes back to recency `1/100`, `L = log 100`, at `k = 3/2`, `λ = 0.1`. 04: "Then `F_0 = 0.917` and `F_1 = 0.795`". 02p and 01b
print the same `F_0`. The other fidelities in the two remarks are for eigenfunctions of `L_k` and are not formalized.

```lean
-- TableOne.lean
theorem example_history {L : ℝ} (hL : L ∈ Icc 4.605 4.61) :
    |ptFid L 0.1 0 - 0.917| ≤ 0.0005 ∧ |ptFid L 0.1 1 - 0.795| ≤ 0.0005

lemma log_hundred_mem : Real.log 100 ∈ Icc (4.605 : ℝ) 4.61
```

## 02, Section 3, the four tables

The fidelities `F_0, …, F_3` at `k = 3/2`, with three decimals, for `λ = 0.01, 0.1, 0.5, 1`, and the last column of the tables.

```lean
-- DesignTables.lean
theorem design_light :
    IsRow 0.69 0.01 ![0.960, 0.259, 0.003, 0] 0.0005 1 ∧
    IsRow 1.5 0.01 ![0.980, 0.759, 0.120, 0.005] 0.0005 2 ∧
    IsRow 2.66 0.01 ![0.988, 0.929, 0.607, 0.140] 0.0005 3 ∧
    IsRow 4.61 0.01 ![0.991, 0.975, 0.910, 0.702] 0.0005 4

theorem design_moderate :
    IsRow 0.69 0.1 ![0.706, 0.034, 0, 0] 0.0005 1 ∧
    IsRow 1.5 0.1 ![0.833, 0.240, 0.013, 0.001] 0.0005 1 ∧
    IsRow 2.66 0.1 ![0.888, 0.569, 0.134, 0.016] 0.0005 2 ∧
    IsRow 4.61 0.1 ![0.917, 0.795, 0.503, 0.191] 0.0005 3 ∧
    IsRow 6.91 0.1 ![0.930, 0.872, 0.738, 0.510] 0.0005 4

theorem design_heavy :
    IsRow 0.69 0.5 ![0.325, 0.007, 0, 0] 0.0005 0 ∧
    IsRow 2.66 0.5 ![0.613, 0.209, 0.030, 0.003] 0.0005 1 ∧
    IsRow 4.61 0.5 ![0.690, 0.437, 0.168, 0.045] 0.0005 1 ∧
    IsRow 6.91 0.5 ![0.725, 0.578, 0.361, 0.172] 0.0005 2 ∧
    IsRow 10 0.5 ![0.745, 0.662, 0.525, 0.362] 0.0005 3

theorem design_extreme :
    IsRow 0.69 1 ![0.194, 0.003, 0, 0] 0.0005 0 ∧
    IsRow 2.66 1 ![0.442, 0.116, 0.015, 0.002] 0.0005 0 ∧
    IsRow 4.61 1 ![0.526, 0.279, 0.092, 0.023] 0.0005 1 ∧
    IsRow 6.91 1 ![0.569, 0.406, 0.220, 0.094] 0.0005 1 ∧
    IsRow 10 1 ![0.594, 0.495, 0.356, 0.221] 0.0005 1
```

## 02, Section 3, the text

The row computed by hand at `L = 2.66`; the ratios `F_0/F_1`; and for `λ = 1`: "Direction crosses `F_1 = 0.5` at `L ≈ 10.3`". The last theorem
is about the sentence "At `λ = 0.01`, `F_0/F_1` is `1.29` at `L = 1.5` and `1.02`–`1.06` for `L ≥ 2.66`", which stood in the paper before 25 December 2026 and does not hold for all `L ≥ 2.66`.

```lean
-- DesignTables.lean
theorem worked_row :
    |sigma (3 / 2) 0 0 2.66 0 - 0.791| ≤ 0.0005 ∧ |sigma (3 / 2) 0 0 2.66 1 - 0.132| ≤ 0.0005 ∧
    |sigma (3 / 2) 0 0 2.66 2 - 0.0155| ≤ 0.00005

theorem design_ratios :
    |ptFid 1.5 0.01 0 / ptFid 1.5 0.01 1 - 1.29| ≤ 0.005 ∧
    |ptFid 2.66 0.01 0 / ptFid 2.66 0.01 1 - 1.06| ≤ 0.005 ∧
    |ptFid 4.61 0.01 0 / ptFid 4.61 0.01 1 - 1.02| ≤ 0.005 ∧
    |ptFid 2.66 0.1 0 / ptFid 2.66 0.1 1 - 1.56| ≤ 0.005 ∧
    |ptFid 4.61 0.1 0 / ptFid 4.61 0.1 1 - 1.15| ≤ 0.005 ∧
    |ptFid 6.91 0.1 0 / ptFid 6.91 0.1 1 - 1.07| ≤ 0.005
```

```lean
-- Thresholds.lean
theorem threshold_direction : |Lstar (3 / 2) 1 1 - 10.3| ≤ 0.05
```

```lean
-- DesignTables.lean
theorem design_ratio_long : |ptFid 6.91 0.01 0 / ptFid 6.91 0.01 1 - 1.007| ≤ 0.0005
```

## 03, Appendix B, the two tables

The user level `k = 1.9`, `λ = 0.5` and the role level `k = 1.75`, `λ = 0.3` at `L = log 1000`; the project level `k = 1.5`, `λ = 0.1` and the session level
`k = 1.5`, `λ = 0.01` at `L = log 100`; and the fidelities and ratios for `λ = 0.01, 0.1, 0.5, 1` at `k = 1.5`, `L = log 100`. `role_level` is printed with Section 5 below.
The columns `F_3` and `F_4` are `lambda_table_F3_F4`, for the project and the session level and for the four values of `λ`, and `role_user_columns` for the user and the role
level. `F_4 = 0.07` at the user level and `F_4 = 0.11` at the role level are not proved.

```lean
-- ScopedTables.lean
theorem user_level :
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 0) 0.5 - 0.64| ≤ 0.005 ∧
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 1) 0.5 - 0.52| ≤ 0.005 ∧
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5 - 0.33| ≤ 0.005 ∧
    ∀ n, 1 / 2 ≤ fid (sigma (19 / 10) 0 0 (Real.log 1000) n) 0.5 ↔ n < 2

theorem project_level :
    |ptFid (Real.log 100) 0.1 0 - 0.92| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.1 1 - 0.79| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.1 2 - 0.50| ≤ 0.005 ∧
    ∀ n, 1 / 2 ≤ ptFid (Real.log 100) 0.1 n ↔ n < 3

theorem session_level :
    |ptFid (Real.log 100) 0.01 0 - 0.99| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.01 1 - 0.97| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.01 2 - 0.91| ≤ 0.005 ∧
    ∀ n, 1 / 2 ≤ ptFid (Real.log 100) 0.01 n ↔ n < 4

theorem lambda_table :
    (|ptFid (Real.log 100) 0.01 0 - 0.99| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.01 1 - 0.97| ≤ 0.005 ∧
      |ptFid (Real.log 100) 0.01 2 - 0.91| ≤ 0.005) ∧
    (|ptFid (Real.log 100) 0.1 0 - 0.92| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.1 1 - 0.79| ≤ 0.005 ∧
      |ptFid (Real.log 100) 0.1 2 - 0.50| ≤ 0.005) ∧
    (|ptFid (Real.log 100) 0.5 0 - 0.69| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.5 1 - 0.44| ≤ 0.005 ∧
      |ptFid (Real.log 100) 0.5 2 - 0.17| ≤ 0.005) ∧
    (|ptFid (Real.log 100) 1 0 - 0.53| ≤ 0.005 ∧ |ptFid (Real.log 100) 1 1 - 0.28| ≤ 0.005 ∧
      |ptFid (Real.log 100) 1 2 - 0.09| ≤ 0.005)

theorem lambda_ratios :
    |ptFid (Real.log 100) 0.01 0 / ptFid (Real.log 100) 0.01 1 - 1.02| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.1 0 / ptFid (Real.log 100) 0.1 1 - 1.15| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.5 0 / ptFid (Real.log 100) 0.5 1 - 1.58| ≤ 0.005 ∧
    |ptFid (Real.log 100) 1 0 / ptFid (Real.log 100) 1 1 - 1.89| ≤ 0.005
```

```lean
-- ScopedColumns.lean
theorem lambda_table_F3_F4 :
    |ptFid (Real.log 100) 0.01 3 - 0.70| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.1 3 - 0.19| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.5 3 - 0.04| ≤ 0.005 ∧ |ptFid (Real.log 100) 1 3 - 0.02| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.01 4 - 0.34| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.1 4 - 0.05| ≤ 0.005

theorem role_user_columns :
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 1) 0.3 - 0.66| ≤ 0.005 ∧
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 3) 0.3 - 0.26| ≤ 0.005 ∧
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 3) 0.5 - 0.17| ≤ 0.005
```

## 03, Sections 2, 3 and 5.4, examples

Section 2, the project level by hand: `σ_0 = 1.110`, `σ_1 = 0.387`, `σ_2 = 0.101`, `F_3 = 0.19`. Section 3: `F_0` is `0.78` at the role level, `0.92` at the
project level and `0.99` at the session level, and a change of the user shadow of norm 1 changes the reconstruction of the role by at most `0.78`,
that of the project by at most `0.71` and that of the session by at most `0.71`. Section 5.4: the trace is `∑_n σ_n = 2^{-k} L`; at `k = 1.5`, `L = 0.7` the
sum is `0.247`, and `σ_0` alone is `0.244`.

```lean
-- ScopedTables.lean
theorem project_by_hand :
    |sigma (3 / 2) 0 0 (Real.log 100) 0 - 1.110| ≤ 0.0005 ∧
    |sigma (3 / 2) 0 0 (Real.log 100) 1 - 0.387| ≤ 0.0005 ∧
    |sigma (3 / 2) 0 0 (Real.log 100) 2 - 0.101| ≤ 0.0005 ∧
    |ptFid (Real.log 100) 0.1 3 - 0.19| ≤ 0.005

theorem change_bounds :
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 0) 0.3 * ptFid (Real.log 100) 0.1 0 - 0.71| ≤ 0.005 ∧
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 0) 0.3 * ptFid (Real.log 100) 0.1 0 *
      ptFid (Real.log 100) 0.01 0 - 0.71| ≤ 0.005
```

```lean
-- TraceSum.lean
theorem hasSum_sigma_exp (hk : 0 < k) (hab : a < b) (α : ℝ) :
    HasSum (fun n => 2 ^ k * sigma k α a b n) (∫ t in a..b, Real.exp (-α * t))

theorem hasSum_sigma_zero (hk : 0 < k) {L : ℝ} (hL : 0 < L) :
    HasSum (fun n => sigma k 0 0 L n) (2 ^ (-k) * L)
```

```lean
-- ScopedTables.lean
theorem short_span :
    HasSum (fun n => sigma (3 / 2) 0 0 0.7 n) (2 ^ (-(3 / 2) : ℝ) * 0.7) ∧
    |(2 : ℝ) ^ (-(3 / 2) : ℝ) * 0.7 - 0.247| ≤ 0.0005 ∧
    |sigma (3 / 2) 0 0 0.7 0 - 0.244| ≤ 0.0005
```

## 03, Section 5, numbers in the text

`σ_0/σ_1 = 2.87` at `k = 1.5`, `L ≈ 4.6`. At `k = 1.9`, `L ≈ 6.9`: `F_0 = 0.48` for `λ = 1`; at `λ = 0.5`, `k = 1.5` gives `F_0 = 0.73`. The ratio
`F_0/F_1` is `1.25`–`1.26` for all `k ∈ [1.2, 2.0]`; proved for two values of `k`. Token budget: "The next tokens go to the role level
(`F_2 = 0.47`), then to the session level (`F_4 = 0.34`) and the user level (`F_2 = 0.33`)." Section 5.4: if `r` modes are resolved, then
`σ_r < λ ≤ σ_{r-1}`, and the fidelity of the last resolved mode lies between `1/2` and `σ_{r-1}/(σ_{r-1}+σ_r)`. For `r = 4` at `k = 1.5`, `L = log 100` the upper end is `0.82`.

```lean
-- ScopedTables.lean
theorem eigenvalue_ratio_log_hundred :
    |sigma (3 / 2) 0 0 (Real.log 100) 0 / sigma (3 / 2) 0 0 (Real.log 100) 1 - 2.87| ≤ 0.005

theorem user_level_choice :
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 0) 1 - 0.48| ≤ 0.005 ∧
    fid (sigma (19 / 10) 0 0 (Real.log 1000) 0) 1 < 1 / 2 ∧
    |ptFid (Real.log 1000) 0.5 0 - 0.73| ≤ 0.005

theorem ratio_two_exponents :
    ptFid (Real.log 1000) 0.5 0 / ptFid (Real.log 1000) 0.5 1 ∈ Icc 1.25 1.26 ∧
    fid (sigma (19 / 10) 0 0 (Real.log 1000) 0) 0.5 /
      fid (sigma (19 / 10) 0 0 (Real.log 1000) 1) 0.5 ∈ Icc 1.25 1.26

theorem role_level :
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 0) 0.3 - 0.78| ≤ 0.005 ∧
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 2) 0.3 - 0.47| ≤ 0.005 ∧
    ∀ n, 1 / 2 ≤ fid (sigma (7 / 4) 0 0 (Real.log 1000) n) 0.3 ↔ n < 2

theorem next_tokens :
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 2) 0.3 - 0.47| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.01 4 - 0.34| ≤ 0.005 ∧
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5 - 0.33| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.1 3 - 0.19| ≤ 0.005 ∧
    ptFid (Real.log 100) 0.1 3 < fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5 ∧
    fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5 < ptFid (Real.log 100) 0.01 4 ∧
    ptFid (Real.log 100) 0.01 4 < fid (sigma (7 / 4) 0 0 (Real.log 1000) 2) 0.3
```

```lean
-- ScopedColumns.lean
theorem last_resolved_fid {s s' lam : ℝ} (hs' : 0 < s') (h1 : s' < lam) (h2 : lam ≤ s) :
    1 / 2 ≤ s / (s + lam) ∧ s / (s + lam) < s / (s + s')

theorem last_resolved_bound_log_hundred :
    |sigma (3 / 2) 0 0 (Real.log 100) 3 /
        (sigma (3 / 2) 0 0 (Real.log 100) 3 + sigma (3 / 2) 0 0 (Real.log 100) 4) - 0.82| ≤
      0.005
```

## 05, Section 2 and Appendix A, and 01b, Section 6: the eigenvalues at `k = 3/2`, `L = 4.605`

| `α` | `σ_0` | `σ_1` | `σ_2` | `σ_3` | `σ_4` | `σ_0/σ_1` |
|---|---|---|---|---|---|---|
| 0.0 | 1.110 | 0.387 | 0.101 | 0.023 | 0.005 | 2.87 |
| 0.2 | 1.859 | 0.607 | 0.159 | 0.037 | 0.008 | 3.06 |
| 0.5 | 4.768 | 1.190 | 0.311 | 0.073 | 0.016 | 4.01 |
| 0.8 | 13.88 | 2.485 | 0.603 | 0.143 | 0.032 | 5.58 |
| 1.0 | 29.50 | 4.263 | 0.947 | 0.224 | 0.050 | 6.92 |

`bridge_operators` says that these are the eigenvalues of the operators of the papers: of `T_α` on `L²([-L, 0], e^{-αt} dt)` and, for `α = 1`,
of `T_K` on `L²([ε, 1], y^{k-2} dy)`, `ε = e^{-L}`. `opA`, `opK` and `EigenSeq` are defined in `EichlerKernel`.

```lean
-- Bridge.lean
noncomputable def bridgeSigma (α : ℝ) (n : ℕ) : ℝ := sigma (3 / 2) α (-4.605) 0 n

noncomputable def bridgeRho (α : ℝ) : ℝ := bridgeSigma α 0 / bridgeSigma α 1

theorem bridge_operators :
    (∀ α, ∃ ψ, EigenSeq (opA (3 / 2) α (-4.605) 0) (bridgeSigma α) ψ) ∧
    ∃ ψ, EigenSeq (opK (3 / 2) (Real.exp (-4.605)) 1) (bridgeSigma 1) ψ

theorem table_alpha_zero :
    |bridgeSigma 0 0 - 1.110| ≤ 0.0005 ∧ |bridgeSigma 0 1 - 0.387| ≤ 0.0005 ∧
    |bridgeSigma 0 2 - 0.101| ≤ 0.0005 ∧ |bridgeSigma 0 3 - 0.023| ≤ 0.0005 ∧
    |bridgeSigma 0 4 - 0.005| ≤ 0.0005

theorem table_alpha_two :
    |bridgeSigma (1 / 5) 0 - 1.859| ≤ 0.0005 ∧ |bridgeSigma (1 / 5) 1 - 0.607| ≤ 0.0005 ∧
    |bridgeSigma (1 / 5) 2 - 0.159| ≤ 0.0005 ∧ |bridgeSigma (1 / 5) 3 - 0.037| ≤ 0.0005 ∧
    |bridgeSigma (1 / 5) 4 - 0.008| ≤ 0.0005

theorem table_alpha_five :
    |bridgeSigma (1 / 2) 0 - 4.768| ≤ 0.0005 ∧ |bridgeSigma (1 / 2) 1 - 1.190| ≤ 0.0005 ∧
    |bridgeSigma (1 / 2) 2 - 0.311| ≤ 0.0005 ∧ |bridgeSigma (1 / 2) 3 - 0.073| ≤ 0.0005 ∧
    |bridgeSigma (1 / 2) 4 - 0.016| ≤ 0.0005

theorem table_alpha_eight :
    |bridgeSigma (4 / 5) 0 - 13.88| ≤ 0.005 ∧ |bridgeSigma (4 / 5) 1 - 2.485| ≤ 0.0005 ∧
    |bridgeSigma (4 / 5) 2 - 0.603| ≤ 0.0005 ∧ |bridgeSigma (4 / 5) 3 - 0.143| ≤ 0.0005 ∧
    |bridgeSigma (4 / 5) 4 - 0.032| ≤ 0.0005

theorem table_alpha_one :
    |bridgeSigma 1 0 - 29.50| ≤ 0.005 ∧ |bridgeSigma 1 1 - 4.263| ≤ 0.0005 ∧
    |bridgeSigma 1 2 - 0.947| ≤ 0.0005 ∧ |bridgeSigma 1 3 - 0.224| ≤ 0.0005 ∧
    |bridgeSigma 1 4 - 0.050| ≤ 0.0005

theorem gap_ratios :
    |bridgeRho 0 - 2.87| ≤ 0.005 ∧ |bridgeRho (1 / 5) - 3.06| ≤ 0.005 ∧
    |bridgeRho (1 / 2) - 4.01| ≤ 0.005 ∧ |bridgeRho (4 / 5) - 5.58| ≤ 0.005 ∧
    |bridgeRho 1 - 6.92| ≤ 0.005
```

## 05, the text after Proposition 4.7, and Remark 4.8

At `k = 3/2`, `L = 4.605` the gap ratio grows from `2.87` to `6.92`, by the factor `2.4`. The second gap ratio `σ_1/σ_2` is not monotone in `α`.
That `ρ_L` increases on all of `[0, 1]` is open in the paper and is not proved here.

```lean
-- Bridge.lean
theorem gap_ratio_grows :
    bridgeRho 0 < bridgeRho (1 / 5) ∧ bridgeRho (1 / 5) < bridgeRho (1 / 2) ∧
    bridgeRho (1 / 2) < bridgeRho (4 / 5) ∧ bridgeRho (4 / 5) < bridgeRho 1 ∧
    |bridgeRho 1 / bridgeRho 0 - 2.4| ≤ 0.05

theorem second_gap_not_monotone :
    bridgeSigma (1 / 5) 1 / bridgeSigma (1 / 5) 2 < bridgeSigma 0 1 / bridgeSigma 0 2 ∧
    bridgeSigma 0 1 / bridgeSigma 0 2 < bridgeSigma 1 1 / bridgeSigma 1 2 ∧
    ¬ MonotoneOn (fun α => bridgeSigma α 1 / bridgeSigma α 2) (Icc 0 1) ∧
    ¬ AntitoneOn (fun α => bridgeSigma α 1 / bridgeSigma α 2) (Icc 0 1)
```

## 05, Corollary 4.9

At matched `F_0 = 0.92`: `F_0/F_1 = 1.15` for `α = 0` and `1.47` for `α = 1`, which is `1.28` times as large. The gap ratios `2.87` and `6.92` are
`gap_ratios`.

```lean
-- Bridge.lean
theorem conservative_ratio {lam lam' : ℝ} (hl : 0 < lam) (hl' : 0 < lam')
    (h : fid (bridgeSigma 0 0) lam = 0.92) (h' : fid (bridgeSigma 1 0) lam' = 0.92) :
    |fid (bridgeSigma 0 0) lam / fid (bridgeSigma 0 1) lam - 1.15| ≤ 0.005 ∧
    |fid (bridgeSigma 1 0) lam' / fid (bridgeSigma 1 1) lam' - 1.47| ≤ 0.005 ∧
    |fid (bridgeSigma 1 0) lam' / fid (bridgeSigma 1 1) lam' /
      (fid (bridgeSigma 0 0) lam / fid (bridgeSigma 0 1) lam) - 1.28| ≤ 0.005

theorem exists_matched (α : ℝ) : ∃! lam : ℝ, 0 < lam ∧ fid (bridgeSigma α 0) lam = 0.92
```

## 05, Appendix B

The eigenvalues of `T_PT` relative to the mode 1 are `0.26, 0.061, 0.013` for `n = 2, 3, 4`.

```lean
-- Bridge.lean
theorem elman_ratios :
    |bridgeSigma 0 2 / bridgeSigma 0 1 - 0.26| ≤ 0.005 ∧
    |bridgeSigma 0 3 / bridgeSigma 0 1 - 0.061| ≤ 0.0005 ∧
    |bridgeSigma 0 4 / bridgeSigma 0 1 - 0.013| ≤ 0.0005
```
