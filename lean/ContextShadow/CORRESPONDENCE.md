# Every Context Casts a Shadow: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`every-context-casts-a-shadow`](https://github.com/johnzfitch/every-context-casts-a-shadow). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## The ray integral, the Eichler integral `g*` and the completion

`rayInt G a` is `∫_a^{i∞} G(z) dz` along the vertical ray `z = a + it`. `form` is the integrand `conj(g(-z̄)) (z+τ)^{-k}`, with the principal branch. `eichler` is the completion term `g*(τ) = c_k ∫_{-τ̄}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz`, `c_k = (2i)^{k-1}`, and `completion` is `F̂ = f + g*`, equation (9). A shadow is a function `g : ℂ → ℂ` of which only the values on the upper half-plane matter. `ShadowDecay` is the condition under which the integrals converge near `i∞`; it holds for cusp forms, and for all modular forms if `k > 1` (see the next entry).

```lean
-- Ray.lean
noncomputable def rayInt (h : ℂ → ℂ) (a : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), h (a + s * I) * I
```

```lean
-- Eichler.lean
noncomputable def ck (k : ℝ) : ℂ := (2 * I) ^ ((k : ℂ) - 1)

noncomputable def form (k : ℝ) (g : ℂ → ℂ) (τ z : ℂ) : ℂ :=
  conj (g (-conj z)) * (z + τ) ^ (-(k : ℂ))

noncomputable def eichler (k : ℝ) (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ck k * rayInt (form k g τ) (-conj τ)

noncomputable def completion (k : ℝ) (f g : ℂ → ℂ) (τ : ℂ) : ℂ := f τ + eichler k g τ

structure ShadowDecay (k : ℝ) (g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ g upperHalfPlaneSet
  decay : ∃ C r : ℝ, 1 < k + r ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖g τ‖ ≤ C * τ.im ^ (-r)
```

```lean
-- Ray.lean
theorem hasDerivAt_rayInt {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet) {ρ : ℝ}
    (hρ : 1 < ρ)
    (hd : ∀ X : ℝ, ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ X → 1 ≤ w.im → ‖h w‖ ≤ C * w.im ^ (-ρ)) {a : ℂ}
    (ha : 0 < a.im) : HasDerivAt (rayInt h) (-h a) a
```

## Definition 3.1 (i) and Remark 3.2: modular forms of real weight with a multiplier

`den γ τ = cτ+d`, `act γ τ = γτ`. Mathlib has modular forms of integer weight without a multiplier; here the weight is real and the multiplier is a function on the group with values of modulus one. A modular form of Mathlib is one in this sense. A cusp form decays exponentially at every cusp (this is proved, not assumed), and the integrals converge for cusp forms, and for all modular forms if `k > 1`.

```lean
-- Cocycle.lean
def den (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)

noncomputable def act (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / den γ τ
```

```lean
-- Modular.lean
noncomputable def atCusp (w : ℝ) (g : ℂ → ℂ) (A : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  den A τ ^ (-(w : ℂ)) * g (act A τ)

structure IsModular (w : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ g upperHalfPlaneSet
  norm_mult : ∀ γ ∈ Γ, ‖ν γ‖ = 1
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → g (act γ τ) = ν γ * den γ τ ^ (w : ℂ) * g τ
  bdd : ∀ A : SL(2, ℤ), ∃ C Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im → ‖atCusp w g A τ‖ ≤ C

structure IsCuspForm (w : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (g : ℂ → ℂ) : Prop
    extends IsModular w ν Γ g where
  zero : ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im → ‖atCusp w g A τ‖ ≤ ε

theorem IsCuspForm.exp_decay {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {g : ℂ → ℂ} (h : IsCuspForm w ν Γ g) (A : SL(2, ℤ)) {y₁ : ℝ} (hy : 0 < y₁) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ τ : ℂ, y₁ ≤ τ.im →
      ‖atCusp w g A τ‖ ≤ C * Real.exp (-c * τ.im)

theorem IsModular.shadowDecay {k w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] {g : ℂ → ℂ} (h : IsModular w ν Γ g) (hk : IsCuspForm w ν Γ g ∨ 1 < k) :
    ShadowDecay k g

noncomputable def ext (F : UpperHalfPlane → ℂ) : ℂ → ℂ := F ∘ UpperHalfPlane.ofComplex

theorem isModular_of_mathlib {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {w : ℤ}
    (F : ModularForm Γ w) : IsModular (w : ℝ) (fun _ => 1) Γ (ext F)

theorem isCuspForm_of_mathlib {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {w : ℤ}
    (F : CuspForm Γ w) : IsCuspForm (w : ℝ) (fun _ => 1) Γ (ext F)
```

## Section 2.2: hyperbolic distance of the sessions, and bounded value vectors

With `y_j = e^{-α(t_N-t_j)}` of equation (3) the points `iy_i`, `iy_j` have the hyperbolic distance `α|t_i-t_j|`. If the coefficients are bounded, `Σ_{ℓ≤X} ‖a_ℓ‖²` is `O(X)`, and the asymptotics (5) of Hypothesis 2.4 fails for every `k > 1`. The last theorem is the step of Section 8.2 that turns the growth `X^{1+2α}` into the weight `k = 1+2α`; it uses (5) as a hypothesis. The next entry has the same conclusions for cusp forms without that hypothesis.

```lean
-- SessionMesh.lean
def onAxis (y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨⟨0, y⟩, hy⟩

theorem session_dist {α : ℝ} (hα : 0 < α) (T s t : ℝ) :
    dist (onAxis (exp (-α * (T - s))) (exp_pos _)) (onAxis (exp (-α * (T - t))) (exp_pos _)) =
      α * |s - t|
```

```lean
-- CoefficientGrowth.lean
theorem softmax_norm_le {ι : Type*} [Fintype ι] {p : ι → ℝ} {v : ι → E} {B : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hv : ∀ j, ‖v j‖ ≤ B) : ‖∑ j, p j • v j‖ ≤ B

theorem bounded_values_growth {a : ℕ → E} {B : ℝ} (ha : ∀ l, 1 ≤ l → ‖a l‖ ≤ B) :
    (∀ X : ℕ, ∑ l ∈ Finset.Icc 1 X, ‖a l‖ ^ 2 ≤ B ^ 2 * X) ∧
      ∀ C k : ℝ, 0 < C → 1 < k → ¬ (fun X : ℕ => ∑ l ∈ Finset.Icc 1 X, ‖a l‖ ^ 2) ~[atTop]
        fun X => C * (X : ℝ) ^ k

theorem growth_exponent_unique {S : ℕ → ℝ} {C C' p k : ℝ} (hC : 0 < C) (hC' : 0 < C')
    (h : S ~[atTop] fun X : ℕ => C * (X : ℝ) ^ p) (h' : S ~[atTop] fun X : ℕ => C' * (X : ℝ) ^ k) :
    k = p
```

## Equation (5): the order of growth of the coefficients of a cusp form

The paper cites the asymptotic formula `Σ_{ℓ≤X} |a_ℓ|² ~ C X^k` for a nonzero cusp form of weight `k` from Rankin. `coeff_growth_two_sided` is weaker: the sum lies between two positive multiples of `X^k` for all large `X`. It holds for every real `k > 0`, every multiplier of modulus one and every subgroup of finite index of `SL(2,ℤ)`, for a form with an expansion in `e^{2πinτ}`, `n ≥ 1`. It is enough for the text after Hypothesis 2.4 and for Section 8.2: a nonzero cusp form of weight `k > 1` does not have bounded coefficients, and the exponent of the growth is the weight. The first three statements are the steps of the proof: Parseval's identity on a horizontal line, the bound of `|f|² y^k` at all cusps, and a band on which this function is not small at any cusp. The sequence `b` is indexed by `n - 1`.

```lean
-- CuspBounds.lean
lemma IsQSeries.parseval (h : IsQSeries b g) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => ‖b n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n + 1 : ℕ) * y)))
      (∫ x in (0 : ℝ)..1, ‖g (x + y * I)‖ ^ 2)

lemma IsCuspForm.exists_bound [Γ.FiniteIndex] (hk : 0 < k) (hf : IsCuspForm k ν Γ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SL(2, ℤ)) (w : ℂ), 0 < w.im →
      ‖atCusp k f A w‖ ^ 2 * w.im ^ k ≤ C

lemma IsModular.exists_band [Γ.FiniteIndex] (hf : IsModular k ν Γ f)
    (hne : ∃ τ : ℂ, 0 < τ.im ∧ f τ ≠ 0) : ∃ H δ : ℝ, 1 < H ∧ 0 < δ ∧ ∀ (A : SL(2, ℤ)) (w : ℂ),
      H ≤ w.im → w.im ≤ 32 * H → δ ≤ ‖atCusp k f A w‖ ^ 2 * w.im ^ k
```

```lean
-- CoefficientBounds.lean
theorem coeff_growth_two_sided [Γ.FiniteIndex] (hk : 0 < k) (hf : IsCuspForm k ν Γ f)
    (h : IsQSeries b f) (hb : ∃ n, b n ≠ 0) : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ^ k ≤ ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 ∧
        ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 ≤ C * (X : ℝ) ^ k

theorem cuspForm_coeff_not_bounded [Γ.FiniteIndex] (hk : 1 < k) (hf : IsCuspForm k ν Γ f)
    (h : IsQSeries b f) (hb : ∃ n, b n ≠ 0) : ¬ ∃ B : ℝ, ∀ n, ‖b n‖ ≤ B

theorem cuspForm_weight_of_growth [Γ.FiniteIndex] (hk : 0 < k) (hf : IsCuspForm k ν Γ f)
    (h : IsQSeries b f) (hb : ∃ n, b n ≠ 0) {C p : ℝ} (hC : 0 < C)
    (hS : Asymptotics.IsEquivalent atTop (fun X : ℕ => ∑ n ∈ Finset.range X, ‖b n‖ ^ 2)
      fun X : ℕ => C * (X : ℝ) ^ p) : k = p
```

## Theorem 2.5 and equations (6), (7)

`slash` is `F|_k γ`, `cocycle` is `P_γ(τ) = c_k ∫_{d/c}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz` (and `0` for `c = 0`), and `periodFun` is `Φ_m`. For a mock modular form `f` with shadow `g`, where `g` is a cusp form or `k > 1`, `f|_k γ_m - f = Φ_m`.

```lean
-- Mock.lean
noncomputable def slash (k : ℝ) (ν : SL(2, ℤ) → ℂ) (F : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  (ν γ)⁻¹ * den γ τ ^ (-(k : ℂ)) * F (act γ τ)

noncomputable def cocycle (k : ℝ) (g : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  if γ 1 0 = 0 then 0 else ck k * rayInt (form k g τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ)

noncomputable def periodFun (k : ℝ) (g : ℂ → ℂ) (m : ℕ) (τ : ℂ) : ℂ :=
  ck k * rayInt (form k g τ) ((1 / m : ℝ) : ℂ)

def shift (m : ℕ) : SL(2, ℤ) := ⟨!![1, 0; (m : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩

structure IsMock (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (f g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ f upperHalfPlaneSet
  shadow : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
    completion k f g (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * completion k f g τ

theorem period_defect [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k ν f (shift m) τ - f τ = periodFun k g m τ

theorem shift_defect [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    f (τ / (1 + m * τ)) = ν (shift m) * (1 + m * τ) ^ (k : ℂ) * (f τ + periodFun k g m τ)
```

## Section 2.3: when the period function is a polynomial

For `k = -n ≤ 0` and a cusp form `g` the period function `Φ_m`, and every `P_γ`, is a polynomial in `τ` of degree at most `n`. For `k > 0`, in particular for `k = 3/2`, no polynomial agrees with `Φ_m`, unless `g = 0`. `P_γ` tends to zero along a vertical line, so a polynomial would be zero, and the Stieltjes transform of the shadow is injective.

```lean
-- PeriodPolynomial.lean
theorem cocycle_polynomial [Γ.FiniteIndex] {n : ℕ} (hk : k = -n)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = P.eval τ

theorem period_polynomial [Γ.FiniteIndex] {n : ℕ} (hk : k = -n)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) {m : ℕ} (hm : 1 ≤ m) (hγ : shift m ∈ Γ) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ τ : ℂ, 0 < τ.im → periodFun k g m τ = P.eval τ
```

```lean
-- PeriodNotPolynomial.lean
theorem stieltjes_injective {k : ℝ} (hk : 0 < k) {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioi 0))
    (hi : ∀ w : ℝ, 0 < w → IntegrableOn (fun t => φ t * (t + w) ^ (-k)) (Ioi 0))
    (h0 : ∀ w : ℝ, 0 < w → ∫ t in Ioi 0, φ t * (t + w) ^ (-k) = 0) {t : ℝ} (ht : 0 < t) :
    φ t = 0

theorem shadow_eq_zero_of_cocycle_polynomial [Γ.FiniteIndex] (hk : 0 < k)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hcusp : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (hc : γ 1 0 ≠ 0) {P : ℂ[X]} (hP : ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = P.eval τ) {τ : ℂ}
    (hτ : 0 < τ.im) : g τ = 0

theorem period_not_polynomial [Γ.FiniteIndex] (hk : 0 < k)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hcusp : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k)
    (hg : ∃ τ : ℂ, 0 < τ.im ∧ g τ ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hγ : shift m ∈ Γ) :
    ¬ ∃ P : ℂ[X], ∀ τ : ℂ, 0 < τ.im → periodFun k g m τ = P.eval τ
```

## Remark 2.6: the integrand is carried to itself

With `γ' = (a, -b; -c, d)` one has `form_{γτ}(γ'w) = ν (cτ+d)^k (-cw+d)² form_τ(w)`, so the powers of `-cw+d` cancel against `d(γ'w) = (-cw+d)^{-2} dw` and the differential form of `γτ` is `ν(cτ+d)^k` times the one of `τ`. The second theorem is the transformation of the integral, with the path moved to the vertical ray.

```lean
-- Cocycle.lean
def flip (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    linarith⟩

def ShadowLaw (k : ℝ) (ν : ℂ) (γ : SL(2, ℤ)) (g g₁ : ℂ → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → g (act γ τ) = conj ν * den γ τ ^ ((2 - k : ℝ) : ℂ) * g₁ τ

lemma form_act {k : ℝ} {ν : ℂ} {γ : SL(2, ℤ)} {g g₁ : ℂ → ℂ} (hg : ShadowLaw k ν γ g g₁) {w τ : ℂ}
    (hw : 0 < w.im) (hτ : 0 < τ.im) : form k g (act γ τ) (act (flip γ) w) =
      ν * den γ τ ^ (k : ℂ) * den (flip γ) w ^ 2 * form k g₁ τ w

theorem rayInt_act {k : ℝ} {ν : ℂ} {γ : SL(2, ℤ)} {g g₁ : ℂ → ℂ} (h : ShadowDecay k g)
    (h₁ : ShadowDecay k g₁) (hν : ‖ν‖ = 1) (hg : ShadowLaw k ν γ g g₁) {τ : ℂ} (hτ : 0 < τ.im) :
    rayInt (form k g (act γ τ)) (-conj (act γ τ)) = ν * den γ τ ^ (k : ℂ) *
      (rayInt (form k g₁ τ) (-conj τ) -
        if γ 1 0 = 0 then 0 else rayInt (form k g₁ τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ))
```

## Remark 2.7: the period data determine the shadow

Two cusp forms of weight `2-k` with the same multiplier and the same periods `P_γ`, `γ ∈ Γ`, are equal, for every real `k`. This follows from Proposition 7.4. Haberland's formula is not formalized.

```lean
-- CocycleModule.lean
theorem shadow_eq_of_cocycle_eq [Γ.FiniteIndex] {g₁ g₂ : ℂ → ℂ}
    (h₁ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁)
    (h₂ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂)
    (h : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g₁ γ τ = cocycle k g₂ γ τ) {τ : ℂ}
    (hτ : 0 < τ.im) : g₁ τ = g₂ τ
```

## Definition 3.1, conditions (i) to (iii)

`IsMock k ν Γ f g`: `f` is holomorphic, `g` is a modular form of weight `2-k` with the conjugate multiplier, and `F̂ = f + g*` has the transformation law of weight `k`. The definition is that of the entry on Theorem 2.5. Two conditions of the paper are not in it: that `g` is a cusp form if `k ≤ 1`, and that `F̂` has at most linear exponential growth at each cusp. They are hypotheses of the theorems that need them. The theorem here shows that the growth condition does not follow from the others: for `f = exp(j)` with `g = 0` the completion is not a harmonic Maass form.

```lean
-- Examples.lean
noncomputable def jFun (τ : ℂ) : ℂ :=
  ext E₄ τ ^ 3 / ext ModularForm.discriminant τ

theorem isMock_exp_jFun (u : ℂ) :
    IsMock 0 (fun _ => 1) ⊤ (fun τ => exp (u * jFun τ)) (fun _ => 0)

theorem exp_jFun_not_isHarmonicMaass :
    IsMock 0 (fun _ => 1) ⊤ (fun τ => exp (jFun τ)) (fun _ => 0) ∧
    IsCuspForm (2 - 0) (fun _ => conj (1 : ℂ)) ⊤ (fun _ => 0) ∧
    ¬ IsHarmonicMaass 0 (fun _ => 1) ⊤
      (completion 0 (fun τ => exp (jFun τ)) (fun _ => 0))
```

## The hypothesis `g` cusp form or `k > 1`

Condition (i) of Definition 3.1 asks for a cusp form if `k ≤ 1`. The condition is needed: if `g` has a constant term at `i∞` and `k ≤ 1`, the integral `g*` does not converge. An instance is the Eisenstein series `E₄`, which has weight `2-k` for `k = -2`.

```lean
-- Examples.lean
theorem not_integrableOn_form {k : ℝ} (hk : k ≤ 1) {g : ℂ → ℂ} {τ l : ℂ} (hl : l ≠ 0)
    (hg : Tendsto (fun s : ℝ => g (τ + s * I)) atTop (𝓝 l)) (hτ : 0 < τ.im) :
    ¬ IntegrableOn (fun s : ℝ => form k g τ (-conj τ + s * I)) (Ioi 0)

theorem eisenstein_diverges : IsModular (2 - (-2)) (fun _ => 1) ⊤ (ext E₄) ∧
    ∀ τ : ℂ, 0 < τ.im →
      ¬ IntegrableOn (fun s : ℝ => form (-2) (ext E₄) τ (-conj τ + s * I)) (Ioi 0)
```

## The operators `Δ_k` and `ξ_k`: equations (11), (12), (13), and Remark 3.3

The partial derivatives `∂_x`, `∂_y` are derivatives along lines, `∂_τ` and `∂_{τ̄}` the Wirtinger derivatives. Equation (12) is the complex form of the Laplacian. The last two theorems are Remark 3.3: with Zagier's constant `(i/2)^{k-1}` the operator `ξ_k` gives `-4^{1-k} g`, and the constant of the implementation has modulus `(4π)^{1-k}`.

```lean
-- Maass.lean
noncomputable def dx (F : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ F τ 1

noncomputable def dy (F : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ F τ I

noncomputable def dtau (F : ℂ → ℂ) (τ : ℂ) : ℂ := (dx F τ - I * dy F τ) / 2

noncomputable def dbar (F : ℂ → ℂ) (τ : ℂ) : ℂ := (dx F τ + I * dy F τ) / 2

noncomputable def laplacian (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(τ.im : ℂ) ^ 2 * (dx (dx F) τ + dy (dy F) τ) + I * k * τ.im * dx F τ - k * τ.im * dy F τ

noncomputable def xi (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  2 * I * ((τ.im ^ k : ℝ) : ℂ) * conj (dbar F τ)

theorem laplacian_eq_complex (k : ℝ) {F : ℂ → ℂ} {τ : ℂ} (hF : ContDiffAt ℝ 2 F τ) :
    laplacian k F τ = -4 * (τ.im : ℂ) ^ 2 * dtau (dbar F) τ + 2 * I * k * τ.im * dbar F τ

theorem xi_zagier {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (fun τ => (I / 2) ^ ((k : ℂ) - 1) * rayInt (form k g τ) (-conj τ)) τ =
      -((4 ^ (1 - k) : ℝ) : ℂ) * g τ

theorem norm_implementation_constant (k : ℝ) :
    ‖conj ((I / (4 * Real.pi)) ^ ((k : ℂ) - 1))‖ = (4 * Real.pi) ^ (1 - k)
```

## Definition 3.4 and Remark 3.5: harmonic Maass forms

If the holomorphic part has at most linear exponential growth at the cusps, on vertical strips, the completion of a mock modular form is a harmonic Maass form. The growth of `f` is a hypothesis; the growth of `g*` is proved. So the hypothesis is the same as condition (iii) of Definition 3.1, which is about `F̂`.

```lean
-- HarmonicMaass.lean
structure IsHarmonicMaass (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (F : ℂ → ℂ) :
    Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F upperHalfPlaneSet
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → F (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * F τ
  harmonic : ∀ τ : ℂ, 0 < τ.im → laplacian k F τ = 0
  growth : ∀ A : SL(2, ℤ), ∃ C c Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
    ‖atCusp k F A τ‖ ≤ C * Real.exp (c * τ.im)

def StripGrowth (k : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ A : SL(2, ℤ), ∀ X : ℝ, ∃ C c Y : ℝ, ∀ τ : ℂ, |τ.re| ≤ X → Y ≤ τ.im →
    ‖atCusp k f A τ‖ ≤ C * Real.exp (c * τ.im)

theorem eichler_growth (hg : ∀ A : SL(2, ℤ), ShadowDecay k (atCusp (2 - k) g A)) :
    StripGrowth k (eichler k g)

theorem IsMock.isHarmonicMaass [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) (hgr : StripGrowth k f) :
    IsHarmonicMaass k ν Γ (completion k f g)
```

## Theorem 3.6 (Harmonicity), Remark 3.7 (Factorization) and Theorem 3.8 (`ξ_k F̂ = -g`)

`Δ_k = -ξ_{2-k} ∘ ξ_k` on twice continuously differentiable functions, `∂g*/∂τ̄ = c_k conj(g(τ)) (2iy)^{-k}` (equation (14)), `ξ_k g* = -g`, `Δ_k F̂ = 0` and `ξ_k F̂ = -g`. First for every `g` for which the integral converges, then for mock modular forms.

```lean
-- Maass.lean
theorem laplacian_eq_xi_xi (k : ℝ) {F : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) (hF : ContDiffAt ℝ 2 F τ) :
    laplacian k F τ = -xi (2 - k) (xi k F) τ

theorem dbar_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    dbar (eichler k g) τ = ck k * conj (g τ) * (2 * I * τ.im) ^ (-(k : ℂ))

theorem dtau_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    dtau (eichler k g) τ = -k * ck k * rayInt (form (k + 1) g τ) (-conj τ)

theorem contDiffOn_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (eichler k g) upperHalfPlaneSet

theorem contDiffOn_completion {k : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (h : ShadowDecay k g) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (completion k f g) upperHalfPlaneSet

theorem xi_eichler {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (eichler k g) τ = -g τ

theorem laplacian_completion {k : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) : laplacian k (completion k f g) τ = 0

theorem xi_completion {k : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (completion k f g) τ = xi k (eichler k g) τ ∧ xi k (completion k f g) τ = -g τ
```

```lean
-- Mock.lean
theorem IsMock.laplacian_eq_zero [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (completion k f g) τ = 0

theorem IsMock.xi_eq [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (completion k f g) τ = xi k (eichler k g) τ ∧ xi k (completion k f g) τ = -g τ
```

## Theorem 3.9 (Modularity of the completion)

`g*|_k γ - g* = -P_γ`, so the completion has the transformation law exactly when the defect of `f` is the period integral `P_γ` of the shadow.

```lean
-- Mock.lean
theorem slash_eichler (h : ShadowDecay k g) {γ : SL(2, ℤ)} (hν : ‖ν γ‖ = 1)
    (hg : ShadowLaw k (ν γ) γ g g) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k ν (eichler k g) γ τ - eichler k g τ = -cocycle k g γ τ

theorem slash_completion_iff [Γ.FiniteIndex] (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) {τ : ℂ}
    (hτ : 0 < τ.im) : slash k ν (completion k f g) γ τ = completion k f g τ ↔
      slash k ν f γ τ - f τ = cocycle k g γ τ

theorem isMock_iff [Γ.FiniteIndex]
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) :
    IsMock k ν Γ f g ↔ DifferentiableOn ℂ f upperHalfPlaneSet ∧
      IsModular (2 - k) (fun γ => conj (ν γ)) Γ g ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → slash k ν f γ τ - f τ = cocycle k g γ τ
```

## Remark 3.10: the cocycle relation

`P_{AB} = P_A|_k B + P_B` for a multiplier system.

```lean
-- Mock.lean
def IsMultiplier (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) : Prop :=
  ∀ A ∈ Γ, ∀ B ∈ Γ, ∀ τ : ℂ, 0 < τ.im → ν (A * B) * den (A * B) τ ^ (k : ℂ) =
    ν A * den A (act B τ) ^ (k : ℂ) * (ν B * den B τ ^ (k : ℂ))

theorem cocycle_mul [Γ.FiniteIndex] (hm : IsMultiplier k ν Γ)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {A B : SL(2, ℤ)} (hA : A ∈ Γ)
    (hB : B ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    cocycle k g (A * B) τ = slash k ν (cocycle k g A) B τ + cocycle k g B τ
```

## Theorem 4.1 (Petersson weights) and equation (18)

`petM` is `y^{k-2} dy` on `[ε, Y]` and `petLaw` its normalized law. For recencies drawn independently from it, the sums `Σ_j w_j φ(y_j)` with `w_j = y_j^{2-k}/Σ y^{2-k}` converge almost surely to the mean of `φ` against `dy`, for every continuous `φ` with values in a separable Banach space. A continuous weight with the change of measure property is a multiple of `y^{2-k}`.

```lean
-- Weights.lean
noncomputable def petM (k ε Y : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc ε Y)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

noncomputable def petLaw (k ε Y : ℝ) : Measure ℝ := (petM k ε Y univ)⁻¹ • petM k ε Y

noncomputable def petWeight {ι : Type*} (s : Finset ι) (k : ℝ) (y : ι → ℝ) (j : ι) : ℝ :=
  y j ^ (2 - k) / ∑ i ∈ s, y i ^ (2 - k)

theorem integral_petLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hε : 0 < ε)
    (φ : ℝ → E) : ∫ y, y ^ (2 - k) • φ y ∂petLaw k ε Y =
      (petM k ε Y univ)⁻¹.toReal • ∫ y in Ioc ε Y, φ y

theorem petersson_weights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (hε : 0 < ε) (hY : ε < Y) {y : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (y j)) (hindep : Pairwise fun i j => IndepFun (y i) (y j) P)
    (hlaw : ∀ j, P.map (y j) = petLaw k ε Y) {φ : ℝ → E} (hφ : Continuous φ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      petWeight (Finset.range n) k (fun j => y j ω) j • φ (y j ω)) atTop
      (𝓝 ((Y - ε)⁻¹ • ∫ t in Ioc ε Y, φ t))

theorem petersson_weights_unique (hε : 0 < ε) (hY : ε < Y) {ρ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc ε Y)) {c : ℝ}
    (h : ∀ φ : ℝ → ℝ, Continuous φ → ∫ y, ρ y * φ y ∂petM k ε Y = c * ∫ y in Ioc ε Y, φ y) :
    ∀ y ∈ Icc ε Y, ρ y = c * y ^ (2 - k)
```

## Remark 4.2

The derivative of the averages in `k` is minus the covariance with log-recency; it vanishes at an interior extremum of the distortion; the weights are uniform for `k = 2`; and `y^{k-1}` and `y^{2-k}` give the same weights exactly for `k = 3/2`.

```lean
-- Weights.lean
def covW {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) : ℝ :=
  ∑ j ∈ s, w j * (a j * b j) - (∑ j ∈ s, w j * a j) * ∑ j ∈ s, w j * b j

theorem hasDerivAt_petWeight {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {y : ι → ℝ}
    (hy : ∀ j ∈ s, 0 < y j) (D : ι → ℝ) (k : ℝ) :
    HasDerivAt (fun k => ∑ j ∈ s, petWeight s k y j * D j)
      (-covW s (petWeight s k y) (fun j => Real.log (y j)) D) k

theorem covW_eq_zero_of_isLocalExtr {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {y : ι → ℝ}
    (hy : ∀ j ∈ s, 0 < y j) (D : ι → ℝ) {k : ℝ}
    (hk : IsLocalExtr (fun k => ∑ j ∈ s, petWeight s k y j * D j) k) :
    covW s (petWeight s k y) (fun j => Real.log (y j)) D = 0

theorem petWeight_two {ι : Type*} (s : Finset ι) (y : ι → ℝ) (j : ι) :
    petWeight s 2 y j = (s.card : ℝ)⁻¹

theorem weights_agree_iff (k : ℝ) :
    (∀ y : ℝ, 0 < y → y ^ (k - 1) = y ^ (2 - k)) ↔ k = 3 / 2
```

## Theorem 4.3 (Strict positive definiteness), equation (15), and the text after it

The matrix `((y_i+y_j)^{-k})` is positive definite over `ℂ` for distinct `y_i > 0` and `k > 0`; `gammaM` is the measure `t^{k-1} dt/Γ(k)`. `laplace_posDef` is the statement of the text for the Laplace transform of a measure that is not carried by a finite set, and the last two theorems show with a point mass that a condition of this kind is needed.

```lean
-- Kernel.lean
theorem laplace_quadratic_form {μ : Measure ℝ} {y : n → ℝ}
    (hint : ∀ i j, Integrable (fun t => Real.exp (-((y i + y j) * t))) μ) (a : n → ℂ) :
    ∑ i, ∑ j, a i * conj (a j) * ((∫ t, Real.exp (-((y i + y j) * t)) ∂μ : ℝ) : ℂ) =
      ((∫ t, ‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2 ∂μ : ℝ) : ℂ)

theorem laplace_posDef {n : Type*} [Finite n] {μ : Measure ℝ}
    (hμ : ∀ S : Set ℝ, S.Finite → μ Sᶜ ≠ 0) {y : n → ℝ}
    (hy : Function.Injective y)
    (hint : ∀ i j, Integrable (fun t => Real.exp (-((y i + y j) * t))) μ) :
    (Matrix.of fun i j => ((∫ t, Real.exp (-((y i + y j) * t)) ∂μ : ℝ) : ℂ)).PosDef

noncomputable def gammaM (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (t ^ (k - 1) / Real.Gamma k)

theorem laplace_eichler {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    ∫ t, Real.exp (-(s * t)) ∂gammaM k = s ^ (-k)

theorem eichler_posDef {n : Type*} [Finite n] {k : ℝ} (hk : 0 < k) {y : n → ℝ}
    (hy : Function.Injective y) (hpos : ∀ i, 0 < y i) :
    (Matrix.of fun i j => (((y i + y j) ^ (-k) : ℝ) : ℂ)).PosDef

theorem eichler_quadratic_form {k : ℝ} (hk : 0 < k) {y : n → ℝ} (hy : Function.Injective y)
    (hpos : ∀ i, 0 < y i) (a : n → ℂ) :
    ∑ i, ∑ j, a i * conj (a j) * (((y i + y j) ^ (-k) : ℝ) : ℂ) =
      (((Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (k - 1) * ‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∧
    (a ≠ 0 → 0 < (Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (k - 1) * ‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2)

theorem exp_kernel_rank_le (y : n → ℝ) :
    (Matrix.of fun i j => (Real.exp (-(y i + y j)) : ℂ)).rank ≤ 1

theorem exp_kernel_not_posDef (y : n → ℝ) (hn : 1 < Fintype.card n) :
    ¬ (Matrix.of fun i j => (Real.exp (-(y i + y j)) : ℂ)).PosDef
```

## The text after Theorem 4.3: completely monotone functions (Bernstein's theorem)

The paper says that the argument applies to `φ(y+y')` for every completely monotone `φ` and cites Widder and Berg, Christensen and Ressel. `bernstein` is the theorem behind it: a smooth function on `(0,∞)` with `(-1)^n φ^{(n)} ≥ 0` for all `n` is `∫ e^{-yt} dμ(t)` with a measure `μ` on `[0,∞)`. The converse holds, and `μ` is unique. The kernel `φ(y+y')` is positive semidefinite for every completely monotone `φ`. It is strictly positive definite if `φ` is not a finite sum `Σ c_s e^{-sy}` with `s, c_s ≥ 0`. By `finite_support_iff` this means that `μ` is not carried by a finite set, which is the paper's condition that the measure has infinite support.

```lean
-- Bernstein.lean
structure CompletelyMonotone (φ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ φ (Ioi 0)
  sign : ∀ n : ℕ, ∀ y, 0 < y → 0 ≤ (-1) ^ n * iteratedDeriv n φ y

theorem bernstein (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (h : ∀ n : ℕ, ∀ y, 0 < y → 0 ≤ (-1) ^ n * iteratedDeriv n φ y) :
    ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∀ y, 0 < y →
      Integrable (fun t => Real.exp (-(y * t))) μ ∧ φ y = ∫ t, Real.exp (-(y * t)) ∂μ
```

```lean
-- CompletelyMonotone.lean
theorem completelyMonotone_iff : CompletelyMonotone φ ↔
    ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∀ y, 0 < y →
      Integrable (fun t => Real.exp (-(y * t))) μ ∧ φ y = ∫ t, Real.exp (-(y * t)) ∂μ

theorem laplace_unique {μ ν : Measure ℝ} (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    (hμ : ∀ y, 0 < y → Integrable (fun t => Real.exp (-(y * t))) μ)
    (hν : ∀ y, 0 < y → Integrable (fun t => Real.exp (-(y * t))) ν)
    (h : ∀ y, 0 < y → ∫ t, Real.exp (-(y * t)) ∂μ = ∫ t, Real.exp (-(y * t)) ∂ν) : μ = ν

theorem finite_support_iff {μ : Measure ℝ} (h0 : μ (Iio 0) = 0)
    (hμ : ∀ y, 0 < y → Integrable (fun t => Real.exp (-(y * t))) μ ∧
      φ y = ∫ t, Real.exp (-(y * t)) ∂μ) :
    (∃ S : Set ℝ, S.Finite ∧ μ Sᶜ = 0) ↔
      ∃ (S : Finset ℝ) (c : ℝ → ℝ), (∀ s ∈ S, 0 ≤ s ∧ 0 ≤ c s) ∧
        ∀ x, 0 < x → φ x = ∑ s ∈ S, c s * Real.exp (-(x * s))

theorem completelyMonotone_posSemidef {n : Type*} [Finite n] (hφ : CompletelyMonotone φ)
    {y : n → ℝ} (hpos : ∀ i, 0 < y i) :
    (Matrix.of fun i j => ((φ (y i + y j) : ℝ) : ℂ)).PosSemidef

theorem completelyMonotone_posDef {n : Type*} [Finite n] (hφ : CompletelyMonotone φ)
    (hfin : ¬ ∃ (S : Finset ℝ) (c : ℝ → ℝ), (∀ s ∈ S, 0 ≤ s ∧ 0 ≤ c s) ∧
      ∀ x, 0 < x → φ x = ∑ s ∈ S, c s * Real.exp (-(x * s)))
    {y : n → ℝ} (hy : Function.Injective y) (hpos : ∀ i, 0 < y i) :
    (Matrix.of fun i j => ((φ (y i + y j) : ℝ) : ℂ)).PosDef
```

## Corollary 4.4 (The reproducing kernel space) and equation (16)

On an interval `[ε, Y]`. A reproducing kernel space of the kernel exists and is unique, its functions are continuous, the inclusion in `L²(y^{k-2} dy)` is compact and has dense range, the space is the image of the square root of the integral operator, `‖f‖²_H = Σ |c_n|²/σ_n ≥ ‖f‖²/σ_0`, and there is no reverse inequality. On the half-line the inclusion is not bounded (`rkhs_half_line_unbounded`).

```lean
-- ReproducingKernel.lean
noncomputable def eichlerMat (k : ℝ) (X : Set ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun y y' => ((y : ℝ) + y') ^ (-k) • ContinuousLinearMap.id ℝ ℝ

theorem eichlerMat_posSemidef (hk : 0 < k) {X : Set ℝ} (hX : X ⊆ Ioi 0) :
    (eichlerMat k X).PosSemidef

theorem rkhs_exists (hk : 0 < k) {X : Set ℝ} (hX : X ⊆ Ioi 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ), RKHS.kernel H = eichlerMat k X

-- assumes [CompleteSpace H]; [CompleteSpace H']
theorem rkhs_unique (h : RKHS.kernel H = eichlerMat k X) (h' : RKHS.kernel H' = eichlerMat k X) :
    ∃ e : H ≃ₗᵢ[ℝ] H', ∀ f : H, ⇑(e f) = f

-- assumes [CompleteSpace H]
noncomputable def incl (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y)
    (hker : RKHS.kernel H = eichlerMat k (Icc ε Y)) : H →L[ℝ] Lp ℝ 2 (measK k ε Y) :=
  haveI := (intervalMeasure_measK k hε hY).finite
  LinearMap.mkContinuous
    { toFun := fun h => (memLp_extend hk hε hY hker h).toLp
      map_add' := fun g h => by
        rw [← MemLp.toLp_add]
        congr 1
        ext y
        simp [extend]
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        congr 1
        ext y
        simp [extend] }
    ((measureUnivNNReal (measK k ε Y) : ℝ) ^ ((2 : ENNReal).toReal⁻¹) * √((2 * ε) ^ (-k)))
    fun h => by
      rw [mul_assoc]
      refine Lp.norm_le_of_ae_bound (by positivity) ?_
      filter_upwards [(memLp_extend hk hε hY hker h).coeFn_toLp] with y hy
      rw [LinearMap.coe_mk, AddHom.coe_mk, hy]
      exact rkhs_bound hk hε hker h _

-- assumes [CompleteSpace H]; hk : 0 < k; hε : 0 < ε; hY : ε < Y;
--   hker : RKHS.kernel H = eichlerMat k (Set.Icc ε Y); he : EigenSeq (opK k ε Y) σ ψ
noncomputable def rkhsBasis : HilbertBasis ℕ ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_rkhsVec hk hε hY hker he) <| by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have h1 : ∀ n, ⟪ψ n, incl hk hε hY hker h⟫_ℝ = 0 := fun n => by
      have h2 := (Submodule.mem_orthogonal _ _).1 hh _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [inner_rkhsVec] at h2
      exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (Real.sqrt_pos.2 (he.pos n)).ne')
    have h2 := he.eq_zero (opK_compact hk hε hY).1
      (fun u hu => opK_injective hk hε hY (by rw [hu, map_zero])) h1
    exact incl_injective hk hε hY hker (by rw [h2, map_zero])

-- assumes [CompleteSpace H]; hk : 0 < k; hε : 0 < ε; hY : ε < Y;
--   hker : RKHS.kernel H = eichlerMat k (Set.Icc ε Y)
theorem rkhs_inclusion :
    (∀ h : H, Continuous h ∧ incl hk hε hY hker h =ᵐ[measK k ε Y] extend hY h) ∧
      Function.Injective (incl hk hε hY hker) ∧
      incl hk hε hY hker ∘L adjoint (incl hk hε hY hker) = opK k ε Y ∧
      IsCompactOperator (opK k ε Y) ∧ Function.Injective (opK k ε Y)

-- assumes [CompleteSpace H]; hk : 0 < k; hε : 0 < ε; hY : ε < Y;
--   hker : RKHS.kernel H = eichlerMat k (Set.Icc ε Y); he : EigenSeq (opK k ε Y) σ ψ
theorem rkhs_norm_series :
    (∀ h : H, HasSum (fun n => ⟪ψ n, incl hk hε hY hker h⟫_ℝ ^ 2 / σ n) (‖h‖ ^ 2)) ∧
      ∀ f, (∃ h, incl hk hε hY hker h = f) ↔ Summable fun n => ⟪ψ n, f⟫_ℝ ^ 2 / σ n

-- assumes [CompleteSpace H]; hk : 0 < k; hε : 0 < ε; hY : ε < Y;
--   hker : RKHS.kernel H = eichlerMat k (Set.Icc ε Y); he : EigenSeq (opK k ε Y) σ ψ
theorem rkhs_sqrt :
    ∃ S : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y),
      S.IsSymmetric ∧ (∀ u, 0 ≤ ⟪S u, u⟫_ℝ) ∧ S ∘L S = opK k ε Y ∧ Function.Injective S ∧
      (∀ n, S (ψ n) = √(σ n) • ψ n) ∧ range S = range (incl hk hε hY hker) ∧
      ∀ (h : H) g, S g = incl hk hε hY hker h → ‖h‖ = ‖g‖

-- assumes [CompleteSpace H]; hk : 0 < k; hε : 0 < ε; hY : ε < Y;
--   hker : RKHS.kernel H = eichlerMat k (Set.Icc ε Y)
theorem rkhs_inclusion_compact :
    IsCompactOperator (incl hk hε hY hker) ∧ DenseRange (incl hk hε hY hker)

-- assumes [CompleteSpace H]; hk : 0 < k; hε : 0 < ε; hY : ε < Y;
--   hker : RKHS.kernel H = eichlerMat k (Set.Icc ε Y)
theorem rkhs_norm_ge :
    0 < ‖opK k ε Y‖ ∧
      ∀ h : H, ‖opK k ε Y‖⁻¹ * ‖incl hk hε hY hker h‖ ^ 2 ≤ ‖h‖ ^ 2

-- assumes [CompleteSpace H]; hk : 0 < k; hε : 0 < ε; hY : ε < Y;
--   hker : RKHS.kernel H = eichlerMat k (Set.Icc ε Y)
theorem rkhs_norm_strictly_stronger (C : ℝ) :
    ∃ h : H, C * ‖incl hk hε hY hker h‖ < ‖h‖

theorem rkhs_ratio (hk : 1 < k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Ioi (0 : ℝ)) ℝ] (hker : RKHS.kernel H = eichlerMat k (Ioi 0))
    (y₀ : Ioi (0 : ℝ)) :
    (∀ y : Ioi (0 : ℝ), RKHS.kerFun H y₀ 1 y = ((y : ℝ) + y₀) ^ (-k)) ∧
      (∫ y in Ioi (0 : ℝ), ((y + y₀) ^ (-k)) ^ 2 * y ^ (k - 2)) / ‖RKHS.kerFun H y₀ (1 : ℝ)‖ ^ 2 =
        2 ^ k * realBeta (k - 1) (k + 1) / y₀

theorem rkhs_half_line_unbounded (hk : 1 < k) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Ioi (0 : ℝ)) ℝ]
    (hker : RKHS.kernel H = eichlerMat k (Ioi 0)) (C : ℝ) :
    ∃ y₀ : Ioi (0 : ℝ), C * ‖RKHS.kerFun H y₀ (1 : ℝ)‖ ^ 2 <
      ∫ y in Ioi (0 : ℝ), ((y + y₀) ^ (-k)) ^ 2 * y ^ (k - 2)
```

## Definition 4.5 (Session shadow), equations (17), (19), and the text after it

The session shadow is the step function with the value `h_j` on `[y_{j-1}, y_j)`, on the imaginary axis. The session period integral is the sum (19), which is the integral of the step function. The last theorem is the text after the definition: if the intervals have equal mass for `y^{k-2} dy` and length at most `δ`, their lengths are `(y_N-y_0) w_j`, with the Petersson weights `w_j`, up to factors between `e^{-2cδ}` and `e^{2cδ}`, `c = |k-2|/y_0`.

```lean
-- Sessions.lean
noncomputable def sessionShadow (N : ℕ) (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ ι) (t : ℝ) :
    EuclideanSpace ℂ ι :=
  ∑ j ∈ Finset.range N, (Ico (r j) (r (j + 1))).indicator (fun _ => h (j + 1)) t

noncomputable def sessionIntegral (k : ℝ) (N : ℕ) (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ ι)
    (y : ℝ) : EuclideanSpace ℂ ι :=
  (ck k * I ^ (1 - (k : ℂ))) •
    ∑ j ∈ Finset.range N, ((∫ t in r j..r (j + 1), (t + y) ^ (-k) : ℝ) : ℂ) • conjVec (h (j + 1))

theorem sessionIntegral_eq (h0 : 0 ≤ r 0) (hr : StrictMonoOn r (Iic N)) {y : ℝ} (hy : 0 < y) :
    sessionIntegral k N r h y = (ck k * I ^ (1 - (k : ℂ))) •
      ∫ t in Ioi (0 : ℝ), (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (sessionShadow N r h t)
```

```lean
-- SessionMesh.lean
theorem length_eq_weight {k δ m : ℝ} {N : ℕ} {y : ℕ → ℝ} (h0 : 0 < y 0)
    (hy : ∀ j < N, y j < y (j + 1)) (hδ : ∀ j < N, y (j + 1) - y j ≤ δ)
    (hm : ∀ j < N, ∫ t in y j..y (j + 1), t ^ (k - 2) = m) {j : ℕ} (hj : j < N) :
    let w := petWeight (Finset.range N) k (fun i => y (i + 1)) j
    let c := |k - 2| / y 0
    (y N - y 0) * w * exp (-(2 * c * δ)) ≤ y (j + 1) - y j ∧
      y (j + 1) - y j ≤ (y N - y 0) * w * exp (2 * c * δ)
```

## Theorem 4.6 (Unconditional Eichler integral)

`‖𝒢_S(iy)‖ ≤ |c_k| max_j ‖h_j‖ y^{-k}` for `0 ≤ y_0 < ⋯ < y_N = 1` and `k ≥ 0`. For `k < 0` it is false: `N = 1`, `h = 1`, `k = -1`, `y = 1/10`.

```lean
-- Sessions.lean
theorem session_bound (hk : 0 ≤ k) (hN : 1 ≤ N) (h0 : 0 ≤ r 0) (hr : StrictMonoOn r (Iic N))
    (h1 : r N = 1) {y : ℝ} (hy : 0 < y) :
    (∀ j < N, IntervalIntegrable (fun t : ℝ => (t + y) ^ (-k)) volume (r j) (r (j + 1))) ∧
    ‖sessionIntegral k N r h y‖ ≤ ‖ck k‖ *
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.2 hN) (fun j => ‖h j‖) * y ^ (-k)

theorem session_bound_fails : ∃ (r : ℕ → ℝ) (h : ℕ → EuclideanSpace ℂ (Fin 1)) (y : ℝ), 0 < y ∧
    0 ≤ r 0 ∧ StrictMonoOn r (Iic 1) ∧ r 1 = 1 ∧ ‖sessionIntegral (-1) 1 r h y‖ =
      3 / 5 * ‖ck (-1)‖ ∧ ‖ck (-1)‖ * ‖h 1‖ * y ^ (-(-1) : ℝ) = 1 / 10 * ‖ck (-1)‖ ∧
    ‖ck (-1)‖ * ‖h 1‖ * y ^ (-(-1) : ℝ) < ‖sessionIntegral (-1) 1 r h y‖
```

## Propositions 4.7 and 4.15, equation (8): the defect depends only on the shadow

The defect `f|_k γ_m - f` of a mock modular form has the norm of `Φ_m`, and two mock modular forms with the same shadow have the same defect.

```lean
-- Mock.lean
noncomputable def intervalNormSq (k ε Y : ℝ) (F : ℂ → ℂ) : ℝ :=
  ∫ y in Ioc ε Y, ‖F (y * I)‖ ^ 2 * y ^ (k - 2)

theorem defect_norm [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) {ε : ℝ} (hε : 0 ≤ ε) (Y : ℝ) :
    intervalNormSq k ε Y (fun τ => slash k ν f (shift m) τ - f τ) =
      intervalNormSq k ε Y (periodFun k g m)

theorem defect_norm_indep [Γ.FiniteIndex] {f₁ f₂ : ℂ → ℂ} (h₁ : IsMock k ν Γ f₁ g)
    (h₂ : IsMock k ν Γ f₂ g) (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ}
    (hm : 1 ≤ m) (hγ : shift m ∈ Γ) {ε : ℝ} (hε : 0 ≤ ε) (Y : ℝ) :
    intervalNormSq k ε Y (fun τ => slash k ν f₁ (shift m) τ - f₁ τ) =
      intervalNormSq k ε Y (fun τ => slash k ν f₂ (shift m) τ - f₂ τ)
```

## Theorem 4.8 (Convergence of the trapezoidal sum)

`eF` is the integrand `conj(g(it)) i^{1-k} (t+y)^{-k}`, `IsMesh` a partition of `[ε, Y]` with steps at most `δ`, `axisIntegral k g 0 y` the integral `c_k ∫_0^∞`. For a cusp form on `Γ₀(N)`, `k ≥ 0`, and a multiplier that is `1` at the two parabolic elements `(1,1;0,1)` and `(1,0;-N,1)`, the error is at most `|c_k| (Y-ε)/12 ζ δ² + C (y^{-k} e^{-2πY} + e^{-2π/(Nε)})`. The second theorem is the case of a cusp form of Mathlib. For `k < 0` the bound is false: `g = Δ`, `k = -10`, `N = 1`, `y = 1`.

```lean
-- Trapezoid.lean
noncomputable def trapWeight (M : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((if j < M then r (j + 1) - r j else 0) + (if 0 < j then r j - r (j - 1) else 0)) / 2

noncomputable def trapSum (M : ℕ) (r : ℕ → ℝ) (F : ℝ → E) : E :=
  ∑ j ∈ Finset.range (M + 1), trapWeight M r j • F (r j)

structure IsMesh (M : ℕ) (r : ℕ → ℝ) (ε Y δ : ℝ) : Prop where
  left : r 0 = ε
  right : r M = Y
  mono : ∀ j < M, r j < r (j + 1)
  step : ∀ j < M, r (j + 1) - r j ≤ δ

-- assumes [CompleteSpace E]
theorem trap_error {F F₁ F₂ : ℝ → E} {M : ℕ} {r : ℕ → ℝ} {ε Y δ ζ : ℝ} (hr : IsMesh M r ε Y δ)
    (h1 : ∀ t ∈ Icc ε Y, HasDerivAt F (F₁ t) t) (h2 : ∀ t ∈ Icc ε Y, HasDerivAt F₁ (F₂ t) t)
    (hc : ContinuousOn F₂ (Icc ε Y)) (hζ : ∀ t ∈ Icc ε Y, ‖F₂ t‖ ≤ ζ) :
    ‖trapSum M r F - ∫ t in ε..Y, F t‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2
```

```lean
-- Integrand.lean
noncomputable def eF (k p : ℝ) (g : ℂ → ℂ) (y t : ℝ) : ℂ :=
  conj (g (t * I)) * I ^ (1 - (k : ℂ)) * (((t + y) ^ (-p) : ℝ) : ℂ)
```

```lean
-- Mock.lean
noncomputable def axisIntegral (k : ℝ) (g : ℂ → ℂ) (a y : ℝ) : ℂ :=
  ck k * ∫ t in Ioi a, conj (g (t * I)) * I ^ (1 - (k : ℂ)) * ((t + y : ℝ) : ℂ) ^ (-(k : ℂ))
```

```lean
-- Axis.lean
def IsQSeries (b : ℕ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → HasSum (fun n : ℕ => b n * exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)) (g τ)

theorem IsCuspForm.exists_qSeries (h : IsCuspForm w ν Γ g) (hT : ModularGroup.T ∈ Γ)
    (hνT : ν ModularGroup.T = 1) : ∃ b : ℕ → ℂ, IsQSeries b g

def lowerN (N : ℕ) : SL(2, ℤ) := ⟨!![1, 0; -(N : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩

theorem IsCuspForm.axis_decay {k : ℝ} (h : IsCuspForm (2 - k) ν Γ g) {N : ℕ} (hN : 0 < N)
    (hT : ModularGroup.T ∈ Γ) (hνT : ν ModularGroup.T = 1) (hL : lowerN N ∈ Γ)
    (hνL : ν (lowerN N) = 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖g (t * I)‖ ≤ C * Real.exp (-(2 * Real.pi * t)) ∧
      ‖g (t * I)‖ ≤ C * (t ^ (k - 2) * Real.exp (-(2 * Real.pi / (N * t))))
```

```lean
-- Convergence.lean
def AxisDecay (k : ℝ) (N : ℕ) (g : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ‖g (t * I)‖ ≤ C * Real.exp (-(2 * Real.pi * t)) ∧
    ‖g (t * I)‖ ≤ C * (t ^ (k - 2) * Real.exp (-(2 * Real.pi / (N * t))))

theorem eF_residual (hk : 0 ≤ k) (hp : k ≤ p) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {y : ℝ}
    (hy : 0 < y) {ε Y δ ζ : ℝ} (hε : 0 < ε) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ)
    (hζ : ∀ t ∈ Icc ε Y, ‖eF₂ k p g y t‖ ≤ ζ) :
    ‖trapSum M r (eF k p g y) - ∫ t in Ioi 0, eF k p g y t‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2 +
      (C * y ^ (-p) * (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * Y)) +
        C * y ^ (k - p) * (N / (2 * Real.pi)) * Real.exp (-(2 * Real.pi / (N * ε))))

theorem trapezoid_convergence {k : ℝ} (hk : 0 ≤ k) {N : ℕ} (hN : 0 < N)
    {ν : SL(2, ℤ) → ℂ} {g : ℂ → ℂ} (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g)
    (hνT : ν ModularGroup.T = 1) (hνL : ν (lowerN N) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → IntegrableOn (eF k k g y) (Ioi 0) ∧
      ∀ (ε Y δ ζ : ℝ) (M : ℕ) (r : ℕ → ℝ), 0 < ε → IsMesh M r ε Y δ →
        (∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (eF k k g y) t‖ ≤ ζ) →
        ‖ck k * trapSum M r (eF k k g y) - axisIntegral k g 0 y‖ ≤
          ‖ck k‖ * ((Y - ε) / 12 * ζ * δ ^ 2) + ‖ck k‖ * C *
            (y ^ (-k) * Real.exp (-(2 * Real.pi * Y)) +
              Real.exp (-(2 * Real.pi / (N * ε))))

theorem trapezoid_convergence_mathlib {k : ℤ} (hk : 0 ≤ k) {N : ℕ} [NeZero N]
    (F : CuspForm (CongruenceSubgroup.Gamma0 N) (2 - k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → ∀ (ε Y δ ζ : ℝ) (M : ℕ) (r : ℕ → ℝ), 0 < ε →
      IsMesh M r ε Y δ → (∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (eF k k (ext F) y) t‖ ≤ ζ) →
        ‖ck k * trapSum M r (eF k k (ext F) y) - axisIntegral k (ext F) 0 y‖ ≤
          ‖ck k‖ * ((Y - ε) / 12 * ζ * δ ^ 2) + ‖ck k‖ * C *
            (y ^ (-(k : ℝ)) * Real.exp (-(2 * Real.pi * Y)) +
              Real.exp (-(2 * Real.pi / (N * ε))))
```

```lean
-- DeltaExample.lean
noncomputable def deltaForm : CuspForm (CongruenceSubgroup.Gamma0 1) (2 - (-10 : ℤ)) where
  toFun := ModularForm.discriminant
  slash_action_eq' γ hγ := by
    obtain ⟨A, -, rfl⟩ := hγ
    exact CuspForm.discriminant.slash_action_eq' _ ⟨A, rfl⟩
  holo' := CuspForm.discriminant.holo'
  zero_at_cusps' := by
    intro c hc
    refine CuspForm.discriminant.zero_at_cusps' ?_
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

theorem trapezoid_convergence_fails :
    IsCuspForm (2 - (-10 : ℝ)) (fun _ => 1) (CongruenceSubgroup.Gamma0 1) (ext deltaForm) ∧
    ¬ ∃ C' : ℝ, ∀ (ε Y δ ζ : ℝ) (M : ℕ) (r : ℕ → ℝ), 0 < ε → IsMesh M r ε Y δ →
      (∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (eF (-10) (-10) (ext deltaForm) 1) t‖ ≤ ζ) →
      ‖ck (-10) * trapSum M r (eF (-10) (-10) (ext deltaForm) 1) -
        axisIntegral (-10) (ext deltaForm) 0 1‖ ≤ ‖ck (-10)‖ * ((Y - ε) / 12 * ζ * δ ^ 2) +
          C' * (Real.exp (-(2 * Real.pi * Y)) +
            Real.exp (-(2 * Real.pi / ((1 : ℕ) * ε))))
```

## Remark 4.9: the period integral and the completion

`𝒢(iy) = c_k ∫_0^{i∞}` is the value `P_S(iy)` of the cocycle at `S`; the completion term is the part of the integral over `[y, ∞)`; and the defect of a mock modular form under `S` is the whole integral. For the session shadow the completion term equals the session period integral for `y ≤ y_0` and is zero for `y ≥ y_N`.

```lean
-- Mock.lean
theorem axisIntegral_eq_cocycle (k : ℝ) (g : ℂ → ℂ) {y : ℝ} (hy : 0 < y) :
    axisIntegral k g 0 y = cocycle k g ModularGroup.S (y * I)

theorem eichler_axis (k : ℝ) (g : ℂ → ℂ) {y : ℝ} (hy : 0 < y) :
    eichler k g (y * I) = axisIntegral k g y y

theorem defect_S [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) (hS : ModularGroup.S ∈ Γ) {y : ℝ}
    (hy : 0 < y) : (ν ModularGroup.S)⁻¹ * (y * I) ^ (-(k : ℂ)) * f (-1 / (y * I)) - f (y * I) =
      axisIntegral k g 0 y
```

```lean
-- SessionMesh.lean
theorem session_completion {ι : Type*} [Fintype ι] {k : ℝ} {N : ℕ} {r : ℕ → ℝ}
    {h : ℕ → EuclideanSpace ℂ ι} (h0 : 0 ≤ r 0) (hr : StrictMonoOn r (Iic N)) {y : ℝ} :
    (0 < y → y ≤ r 0 → (ck k * I ^ (1 - (k : ℂ))) •
      ∫ t in Ioi y, (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (sessionShadow N r h t) =
        sessionIntegral k N r h y) ∧
      (r N ≤ y → (ck k * I ^ (1 - (k : ℂ))) •
        ∫ t in Ioi y, (((t + y) ^ (-k) : ℝ) : ℂ) • conjVec (sessionShadow N r h t) = 0)
```

## Remark 4.10 (Exponential convergence for analytic integrands)

On a mesh that is uniform in `t` the error of the trapezoidal rule divided by `δ²` tends to `(F'(Y) - F'(ε))/12`, so the rate `O(δ²)` is sharp when the two derivatives differ. `StripDecay.trap_error` is the trapezoidal rule on the line for a function that is analytic in the strip `|Im z| ≤ a` and at most `M e^{-|Re z|}` there: the error is at most `4M/(e^{2πa/δ} - 1)`. `logIntegrand` is `F(e^s) e^s`. For a cusp form of any real weight the full sum over the mesh with the step `δ ≤ 1` in `log t` has an error `≤ K e^{-2πa/δ}` for every `a < π/2`, uniformly for `y` in a compact set. For the points between `ε` and `Y = ε e^{Mδ}`, and `k ≥ 0`, the error is at most `K (e^{-2πa/δ} + e^{-2πY} + e^{-2π/(Nε)})`. The step is called `h` in the paper.

```lean
-- TrapezoidSharp.lean
-- assumes [CompleteSpace E]
theorem trap_rate_sharp {F F₁ F₂ : ℝ → E} {ε Y : ℝ} (hY : ε < Y)
    (h1 : ∀ t ∈ Icc ε Y, HasDerivAt F (F₁ t) t) (h2 : ∀ t ∈ Icc ε Y, HasDerivAt F₁ (F₂ t) t)
    (hc : ContinuousOn F₂ (Icc ε Y)) :
    Tendsto (fun M : ℕ => (((Y - ε) / M) ^ 2)⁻¹ •
      (trapSum M (fun j => ε + j * ((Y - ε) / M)) F - ∫ t in ε..Y, F t)) atTop
        (𝓝 ((1 / 12 : ℝ) • (F₁ Y - F₁ ε)))
```

```lean
-- StripTrapezoid.lean
structure StripDecay (f : ℂ → ℂ) (a M : ℝ) : Prop where
  holo : DifferentiableOn ℂ f {z | |z.im| ≤ a}
  bound : ∀ z : ℂ, |z.im| ≤ a → ‖f z‖ ≤ M * Real.exp (-|z.re|)

theorem StripDecay.trap_error (h : StripDecay f a M) (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Summable (fun n : ℤ => f ((s + n * δ : ℝ) : ℂ)) ∧
      ‖δ * ∑' n : ℤ, f ((s + n * δ : ℝ) : ℂ) - ∫ x : ℝ, f x‖ ≤
        4 * M / (Real.exp (2 * Real.pi * a / δ) - 1)
```

```lean
-- LogMesh.lean
lemma IsCuspForm.sector_decay [Γ.FiniteIndex] (h : IsCuspForm (2 - k) ν Γ g) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ w : ℂ, 0 < ‖w‖ → κ * ‖w‖ ≤ w.im →
      (1 ≤ ‖w‖ → ‖g w‖ ≤ C * Real.exp (-(c * ‖w‖))) ∧
      (‖w‖ ≤ 1 → ‖g w‖ ≤ C * (‖w‖ ^ (k - 2) * Real.exp (-(c * ‖w‖⁻¹))))

noncomputable def logIntegrand (k : ℝ) (g : ℂ → ℂ) (y : ℝ) (s : ℂ) : ℂ :=
  form k g (y * I) (exp s * I) * I * exp s

lemma logIntegrand_ofReal (k : ℝ) (g : ℂ → ℂ) {y : ℝ} (hy : 0 < y) (s : ℝ) :
    logIntegrand k g y s = eF k k g y (Real.exp s) * (Real.exp s : ℂ)

theorem log_mesh_convergence [Γ.FiniteIndex] (h : IsCuspForm (2 - k) ν Γ g) {a : ℝ} (ha : 0 < a)
    (ha' : a < Real.pi / 2) {y₁ : ℝ} (hy : 0 < y₁) (y₂ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Icc y₁ y₂, ∀ s δ : ℝ, 0 < δ → δ ≤ 1 →
      Summable (fun n : ℤ => eF k k g y (Real.exp (s + n * δ)) * (Real.exp (s + n * δ) : ℂ)) ∧
      ‖δ * ∑' n : ℤ, eF k k g y (Real.exp (s + n * δ)) * (Real.exp (s + n * δ) : ℂ) -
        ∫ t in Ioi 0, eF k k g y t‖ ≤ K * Real.exp (-(2 * Real.pi * a / δ))

theorem log_mesh_truncated (hk : 0 ≤ k) {N : ℕ} (hN : 0 < N)
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {a : ℝ} (ha : 0 < a) (ha' : a < Real.pi / 2) {y₁ : ℝ} (hy : 0 < y₁)
    (y₂ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Icc y₁ y₂, ∀ (ε δ : ℝ) (M : ℕ), 0 < ε → 0 < δ → δ ≤ 1 →
      ‖δ * ∑ j ∈ Finset.range (M + 1), eF k k g y (ε * Real.exp (j * δ)) *
          ((ε * Real.exp (j * δ) : ℝ) : ℂ) - ∫ t in Ioi 0, eF k k g y t‖ ≤
        K * (Real.exp (-(2 * Real.pi * a / δ)) +
          Real.exp (-(2 * Real.pi * (ε * Real.exp (M * δ)))) +
            Real.exp (-(2 * Real.pi / (N * ε))))
```

## Proposition 4.11 (Imaginary-axis embedding)

`axis_expansion`: at `x = 0` the integrand is a sum of fixed coefficients times positive functions of `t`, for arbitrary `b_n`. `same_phase`: if `b_n ≥ 0`, the terms of the quadrature sum have one common phase. `kernel_phase_const_iff`: for `k ≠ 0` the phase of the kernel is constant along the path exactly when `x = 0`. The other theorems are about the second derivative of the integrand `vertIntegrand` on the path `x + it`. For `k > 0` and a single term it is largest at `x = 0` (`single_second_deriv_lt_axis`), which is the last sentence of the proposition. More generally, for `k ≥ 0` and `b_n ≥ 0` it is largest at `x = 0`, for every `t > 0`, and strictly larger there than at `x ≠ 0` if `k > 0`. `absSecond` is the bound of `|F''|` by the absolute values of the terms, which holds for every `x` and all coefficients.

```lean
-- Sessions.lean
theorem same_phase {J : Type*} (s : Finset J) (k : ℝ) {g : ℂ → ℂ} {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hg : ∀ t : ℝ, 0 < t → g (t * I) = ((∑' n, b n * Real.exp (-(2 * π * n * t)) : ℝ) : ℂ))
    {t Δ : J → ℝ} (ht : ∀ j ∈ s, 0 < t j) (hΔ : ∀ j ∈ s, 0 ≤ Δ j) {y : ℝ} (hy : 0 < y) :
    ‖∑ j ∈ s, conj (g (t j * I)) * I ^ (1 - (k : ℂ)) * (((t j + y) ^ (-k) : ℝ) : ℂ) * Δ j‖ =
      ∑ j ∈ s, ‖conj (g (t j * I)) * I ^ (1 - (k : ℂ)) * (((t j + y) ^ (-k) : ℝ) : ℂ)‖ * Δ j

theorem kernel_phase_const_iff {k : ℝ} (hk : k ≠ 0) {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    (∃ u : ℂ, ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧
      ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ)) = r * u) ↔ x = 0
```

```lean
-- AxisPhase.lean
theorem axis_expansion (k : ℝ) (h : IsQSeries b g) {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    (∀ n : ℕ, 0 < Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) * (t + y) ^ (-k)) ∧
    HasSum (fun n : ℕ => conj (b n) * I ^ (1 - (k : ℂ)) *
        ((Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) * (t + y) ^ (-k) : ℝ) : ℂ))
      (conj (g (t * I)) * I ^ (1 - (k : ℂ)) * (((t + y) ^ (-k) : ℝ) : ℂ))

noncomputable def vertIntegrand (k : ℝ) (g : ℂ → ℂ) (y x t : ℝ) : ℂ :=
  conj (g (((-x : ℝ) : ℂ) + t * I)) * ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ))

lemma vertIntegrand_eq_form (k : ℝ) (g : ℂ → ℂ) (y x t : ℝ) :
    vertIntegrand k g y x t = form k g (y * I) (x + t * I)

noncomputable def absSeries (b : ℕ → ℂ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t))

noncomputable def absSecond (k : ℝ) (b : ℕ → ℂ) (t r : ℝ) : ℝ :=
  absSeries b 2 t * r ^ (-k) + 2 * k * (absSeries b 1 t * r ^ (-k - 1)) +
    k * (k + 1) * (absSeries b 0 t * r ^ (-k - 1 - 1))

theorem norm_second_deriv_le (hk : 0 ≤ k) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (h : IsQSeries b g) (x : ℝ) {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ ≤
      absSecond k b t ‖(x : ℂ) + ((t + y : ℝ) : ℂ) * I‖

theorem norm_second_deriv_axis (hk : 0 ≤ k) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (h : IsQSeries (fun n => (β n : ℂ)) g) {t y : ℝ} (ht : 0 < t)
    (hy : 0 ≤ y) : ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖ =
      absSecond k (fun n => (β n : ℂ)) t (t + y)

theorem norm_second_deriv_le_axis (hk : 0 ≤ k) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (h : IsQSeries (fun n => (β n : ℂ)) g) (x : ℝ) {t y : ℝ}
    (ht : 0 < t) (hy : 0 ≤ y) :
    ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ ≤
      ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖

theorem norm_second_deriv_lt_axis (hk : 0 < k) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (h : IsQSeries (fun n => (β n : ℂ)) g) {m : ℕ} (hm : 0 < β m)
    {x : ℝ} (hx : x ≠ 0) {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ <
      ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖

theorem single_second_deriv_lt_axis (hk : 0 < k) (m : ℕ) {x : ℝ} (hx : x ≠ 0) {t y : ℝ}
    (ht : 0 < t) (hy : 0 ≤ y) :
    ‖iteratedDeriv 2
        (vertIntegrand k (fun τ => exp (2 * Real.pi * I * (m + 1 : ℕ) * τ)) y x) t‖ <
      ‖iteratedDeriv 2
        (vertIntegrand k (fun τ => exp (2 * Real.pi * I * (m + 1 : ℕ) * τ)) y 0) t‖
```

## Proposition 4.11, whole cusp forms: the size of `F''` and the conditioning of the integral

The proof of the proposition says "For a whole cusp form we make no such comparison" of `|F''|` on and off the axis. Both directions occur. For every nonzero shadow, `k > 0` and a given `x ≠ 0`, `|F''(t)|` is larger at `x = 0` than at `x` for all large `t`; how large depends on `x`. For `g = η(24τ)`, `k = 3/2`, `y = 1` it is at most `45` at `x = 0` for all `t ≥ 1/25` and at least `88` at `x = 1/48`, `t = 1/25`. What the axis gives is in the conditioning, and needs a condition on the sign: if the shadow has a constant sign on the axis, the absolute value of the integral, or of a quadrature sum with weights `≥ 0`, is the integral or sum of the absolute values. On every other path the absolute value of the integral is strictly smaller, for every nonzero shadow; by how much is not stated. The sign condition holds for the combinations of the `η(24tτ)` with coefficients `≥ 0`. For `η(24τ) - c η(48τ)` with a suitable `c > 0` it fails, and a quadrature sum with two nodes is zero on the axis. The paper does not have these statements.

```lean
-- AxisConditioning.lean
theorem second_deriv_axis_larger_eventually (hk : 0 < k) {x y : ℝ} (hy : 0 ≤ y) (hx : x ≠ 0)
    (h : IsQSeries b g) (hb : ∃ n, b n ≠ 0) : ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ <
        ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖
```

```lean
-- AxisEta.lean
noncomputable def etaCoeff : ℕ → ℂ :=
  Function.extend (fun k : ℤ => (6 * k - 1).natAbs ^ 2 - 1) (fun k => ((k.negOnePow : ℤ) : ℂ)) 0

theorem eta_isQSeries : IsQSeries etaCoeff (fun τ => ModularForm.eta (24 * τ))
```

```lean
-- AxisSize.lean
theorem second_deriv_axis_smaller :
    (∀ t : ℝ, 1 / 25 ≤ t → ‖iteratedDeriv 2 (vertIntegrand (3 / 2)
      (fun τ => ModularForm.eta (24 * τ)) 1 0) t‖ ≤ 45) ∧
    88 ≤ ‖iteratedDeriv 2 (vertIntegrand (3 / 2)
      (fun τ => ModularForm.eta (24 * τ)) 1 (1 / 48)) (1 / 25)‖
```

```lean
-- AxisConditioning.lean
theorem axis_no_cancellation {y : ℝ} {ζ : ℂ} {r : ℝ → ℝ} (hy : 0 ≤ y)
    (hr : ∀ t, 0 < t → 0 ≤ r t) (hg : ∀ t : ℝ, 0 < t → g (t * I) = r t * ζ)
    {J : Type*} (s : Finset J) {t w : J → ℝ} (ht : ∀ j ∈ s, 0 < t j) (hw : ∀ j ∈ s, 0 ≤ w j) :
    ‖∑ j ∈ s, (w j : ℂ) * vertIntegrand k g y 0 (t j)‖ =
      ∑ j ∈ s, w j * ‖vertIntegrand k g y 0 (t j)‖

theorem axis_no_cancellation_integral {y : ℝ} {ζ : ℂ} {r : ℝ → ℝ} (hy : 0 ≤ y)
    (hr : ∀ t, 0 < t → 0 ≤ r t) (hg : ∀ t : ℝ, 0 < t → g (t * I) = r t * ζ)
    {ε Y : ℝ} (hε : 0 < ε) (hY : ε ≤ Y) :
    ‖∫ t in ε..Y, vertIntegrand k g y 0 t‖ = ∫ t in ε..Y, ‖vertIntegrand k g y 0 t‖

theorem integrand_phase_not_const (hk : k ≠ 0) {x y : ℝ} (hy : 0 ≤ y) (hx : x ≠ 0)
    (h : IsQSeries b g) (hb : ∃ n, b n ≠ 0) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {u : ℂ}
    (hu : u ≠ 0) : ¬ ∀ t ∈ Icc ε Y, (u * vertIntegrand k g y x t).im = 0

theorem offaxis_cancellation (hk : k ≠ 0) {x y : ℝ} (hy : 0 ≤ y) (hx : x ≠ 0)
    (h : IsQSeries b g) (hb : ∃ n, b n ≠ 0) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ‖∫ t in ε..Y, vertIntegrand k g y x t‖ < ∫ t in ε..Y, ‖vertIntegrand k g y x t‖
```

```lean
-- AxisEta.lean
theorem eta_axis_pos {t : ℕ} (ht : t ≠ 0) {y : ℝ} (hy : 0 < y) : 0 < etaAxis t y

theorem eta_sum_no_cancellation (k : ℝ) (S : Finset ℕ) (hS : ∀ t ∈ S, t ≠ 0) {c : ℕ → ℝ}
    (hc : ∀ t ∈ S, 0 ≤ c t) {y ε Y : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) (hY : ε ≤ Y) :
    ‖∫ s in ε..Y, vertIntegrand k
        (fun τ => ∑ t ∈ S, (c t : ℂ) * ModularForm.eta (24 * t * τ)) y 0 s‖ =
      ∫ s in ε..Y, ‖vertIntegrand k
        (fun τ => ∑ t ∈ S, (c t : ℂ) * ModularForm.eta (24 * t * τ)) y 0 s‖

theorem axis_cancellation_of_sign_change (hk : 0 < k) {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    ∃ Y > ε, ∀ w₀ w₁ : ℝ, 0 < w₀ → 0 < w₁ → ∃ c : ℝ, 0 < c ∧
      let F := vertIntegrand k
        (fun τ => ModularForm.eta (24 * τ) - c * ModularForm.eta (48 * τ)) y
      F 0 ε ≠ 0 ∧ F 0 Y ≠ 0 ∧ w₀ * F 0 ε + w₁ * F 0 Y = 0 ∧
        w₀ * F 1 ε + w₁ * F 1 Y ≠ 0
```

## Definition 4.12 and Remark 4.14: the mock modular approximation

`modular_finite`: the space `M_k` of the modular forms of real weight `k` on a subgroup of finite index has finite dimension. The paper cites the theorem of Riemann and Roch; the proof here uses Cauchy's estimate and the theorem of Phragmen and Lindelöf. For a mock modular form `h₀` with shadow `g` the minimum (20) over `h₀ + M_k` exists and is attained at one function on the upper half-plane. Every function in `h₀ + M_k` is a mock modular form with shadow `g`, so the constraint `ξ_k(h+g*) = -g` holds.

```lean
-- FiniteDimension.lean
theorem modular_finite (k : ℝ) {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) : ∃ (n : ℕ) (b : Fin n → ℂ → ℂ), (∀ i, IsModular k ν Γ (b i)) ∧
      ∀ v, IsModular k ν Γ v → ∃ c : Fin n → ℂ, ∀ τ : ℂ, 0 < τ.im → v τ = ∑ i, c i * b i τ
```

```lean
-- Projection.lean
theorem IsMock.add_modular {h₀ v : ℂ → ℂ} (h : IsMock k ν Γ h₀ g) (hv : IsModular k ν Γ v) :
    IsMock k ν Γ (fun τ => h₀ τ + v τ) g

theorem approximation_wellposed [Γ.FiniteIndex] {h₀ : ℂ → ℂ} (h0 : IsMock k ν Γ h₀ g)
    (hε : 0 < ε) (hY : ε < Y)
    (hf : MemLp (fun y : ℝ => f (y * I)) 2 (petM k ε Y)) :
    ∃ fs : ℂ → ℂ, IsModular k ν Γ (fun τ => fs τ - h₀ τ) ∧ IsMock k ν Γ fs g ∧
      ∀ h : ℂ → ℂ, IsModular k ν Γ (fun τ => h τ - h₀ τ) →
        intervalNormSq k ε Y (fun τ => fs τ - f τ) ≤ intervalNormSq k ε Y (fun τ => h τ - f τ) ∧
        (intervalNormSq k ε Y (fun τ => h τ - f τ) ≤ intervalNormSq k ε Y (fun τ => fs τ - f τ) →
          ∀ τ : ℂ, 0 < τ.im → h τ = fs τ)
```

## Remark 4.14: the formula for the dimension needs an even weight

The remark states `dim M_k(Γ₀(N)) ~ (k-1)ψ(N)/12` as `N → ∞` for even `k ≥ 2`. Since `-1 ∈ Γ₀(N)`, a form of weight `k` without multiplier is zero if `k` is not an even integer. So the formula fails for odd `k`, and for `k = 3/2` the space needs a multiplier. The formula itself is not proved. The remark uses only that the dimension is finite, which is the previous entry.

```lean
-- DimensionRemark.lean
theorem modularForm_odd_eq_zero {N : ℕ} {k : ℤ} (hk : Odd k)
    (f : ModularForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    f = 0

theorem dim_asymptotic_fails_odd {k : ℤ} (hk : Odd k) (ψ : ℕ → ℝ) :
    ¬ Filter.Tendsto (fun N : ℕ => (Module.finrank ℂ (ModularForm
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) : ℝ) /
        ((k - 1) / 12 * ψ N)) Filter.atTop (nhds 1)

theorem trivial_multiplier_eq_zero {k : ℝ} (hk : ∀ m : ℤ, k ≠ 2 * m) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : -1 ∈ Γ) {g : ℂ → ℂ} (h : IsModular k (fun _ => 1) Γ g) {τ : ℂ} (hτ : 0 < τ.im) :
    g τ = 0
```

## Theorem 4.16 (Well-posedness) and equation (23)

The Tikhonov objective `‖A σ - G‖² + λ‖σ‖²` for a bounded linear map `A` between real Hilbert spaces: it is strictly convex, `AᵀA + λI` is invertible, and `(AᵀA + λI)⁻¹ AᵀG` is the only minimizer. For the sum of `r` tokens the minimizer is `G/(r+λ)` for each token.

```lean
-- Sessions.lean
def tokenObjective (A : E →L[ℝ] F) (G : F) (l : ℝ) (σ : E) : ℝ := ‖A σ - G‖ ^ 2 + l * ‖σ‖ ^ 2

-- assumes [CompleteSpace E]; [CompleteSpace F]
noncomputable def normalOp (A : E →L[ℝ] F) (l : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint A).comp A + l • ContinuousLinearMap.id ℝ E

-- assumes [CompleteSpace E]; [CompleteSpace F]
theorem isUnit_normalOp (A : E →L[ℝ] F) {l : ℝ} (hl : 0 < l) : IsUnit (normalOp A l)

-- assumes [CompleteSpace E]; [CompleteSpace F]
noncomputable def tokenMin (A : E →L[ℝ] F) (G : F) (l : ℝ) : E :=
  Ring.inverse (normalOp A l) (ContinuousLinearMap.adjoint A G)

-- assumes [CompleteSpace E]; [CompleteSpace F]
theorem token_wellposed (A : E →L[ℝ] F) (G : F) {l : ℝ} (hl : 0 < l) :
    StrictConvexOn ℝ univ (tokenObjective A G l) ∧ IsUnit (normalOp A l) ∧
    (∀ σ, tokenObjective A G l (tokenMin A G l) ≤ tokenObjective A G l σ) ∧
    ∀ σ, (∀ ρ, tokenObjective A G l σ ≤ tokenObjective A G l ρ) → σ = tokenMin A G l

noncomputable def sumTokens (r : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    PiLp 2 (fun _ : Fin r => V) →L[ℝ] V :=
  ∑ c, PiLp.proj 2 (fun _ : Fin r => V) c

-- assumes [CompleteSpace F]
theorem tokenMin_sumTokens (r : ℕ) (G : F) {l : ℝ} (hl : 0 < l) (c : Fin r) :
    tokenMin (sumTokens r F) G l c = ((r : ℝ) + l)⁻¹ • G
```

## Definition 5.1, Remarks 5.2, 5.3 and 5.4: the operator `L_k`, equation (24)

The operator and its spectrum are those of the library `RecencyOperator`. Here: `L_k` is `Δ_k` on functions of `y`; the eigenvalues are `λ_0 = 0` and `λ_n = (k-1)²/4 + (nπ/L)²`, each with a one-dimensional eigenspace; they decrease with the length to `(k-1)²/4`; and the substitution `v = y^{(k-1)/2} u` gives `-v'' + ((k-1)²/4) v` with Robin conditions and the stated eigenfunctions.

```lean
-- Recency.lean
theorem recency_operator (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    (∀ u u' w w', RecencyDom k ε Y u u' → RecencyDom k ε Y w w' →
        pip k ε Y (recencyOp k u') w = pip k ε Y u (recencyOp k w')) ∧
      (∀ w g, MemLp w 2 (muP k ε Y) → MemLp g 2 (muP k ε Y) →
        (∀ u u', RecencyDom k ε Y u u' → pip k ε Y (recencyOp k u') w = pip k ε Y u g) →
        ∃ u u', RecencyDom k ε Y u u' ∧ w =ᵐ[volume.restrict (Ioc ε Y)] u ∧
          recencyOp k u' =ᵐ[volume.restrict (Ioc ε Y)] g) ∧
      IsL2Basis (muP k ε Y) (phi k ε Y) ∧
      (∀ n, ∃ u', RecencyDom k ε Y (phi k ε Y n) u' ∧ ∀ᵐ y ∂volume.restrict (Ioc ε Y),
        recencyOp k u' y = lam k (log (Y / ε)) n * phi k ε Y n y) ∧
      lam k (log (Y / ε)) 0 = 0 ∧ StrictMono (lam k (log (Y / ε))) ∧
      Tendsto (lam k (log (Y / ε))) atTop atTop

theorem laplacian_of_im (k : ℝ) {u u' : ℝ → ℝ} {u'' : ℝ} {τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ᶠ y in 𝓝 τ.im, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' τ.im) :
    laplacian k (fun z => (u z.im : ℂ)) τ = recencyOp k u' τ.im ∧
      recencyOp k u' τ.im = -τ.im ^ 2 * u'' - k * τ.im * u' τ.im

theorem recency_spectrum (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    (∀ l, (∃ u u', RecencyDom k ε Y u u' ∧ (∃ y ∈ Icc ε Y, u y ≠ 0) ∧
        ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = l * u y) ↔
        l = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ l = (k - 1) ^ 2 / 4 + (n * π / log (Y / ε)) ^ 2) ∧
      (∀ u u' n, RecencyDom k ε Y u u' → (∀ᵐ y ∂volume.restrict (Ioc ε Y),
        recencyOp k u' y = lam k (log (Y / ε)) n * u y) →
        ∃ a : ℝ, ∀ y ∈ Icc ε Y, u y = a * ymode k ε Y n y) ∧
      ∀ n ≠ 0, (k - 1) ^ 2 / 4 < lam k (log (Y / ε)) n

theorem lam_antitone_length (k : ℝ) {n : ℕ} (hn : n ≠ 0) :
    StrictAntiOn (fun L => lam k L n) (Ioi 0) ∧
      Tendsto (fun L => lam k L n) atTop (𝓝 ((k - 1) ^ 2 / 4))

theorem liouville_robin (k : ℝ) {u u' : ℝ → ℝ} {t : ℝ}
    (hu : ∀ᶠ y in 𝓝 (exp t), HasDerivAt u (u' y) y) (hu' : DifferentiableAt ℝ u' (exp t)) :
    let v : ℝ → ℝ := fun t => exp t ^ ((k - 1) / 2) * u (exp t)
    exp t ^ ((k - 1) / 2) * recencyOp k u' (exp t) =
        -deriv (deriv v) t + (k - 1) ^ 2 / 4 * v t ∧
      deriv v t - (k - 1) / 2 * v t = exp t ^ ((k - 1) / 2) * (exp t * u' (exp t)) ∧
      (u' (exp t) = 0 ↔ deriv v t = (k - 1) / 2 * v t)

theorem robin_eigenfunctions (k : ℝ) (hε : 0 < ε) :
    (∀ y, 0 < y → ymode k ε Y 0 y = 1) ∧
      (∀ t, exp (t - log ε) ^ ((k - 1) / 2) * ymode k ε Y 0 (exp t) =
        exp ((k - 1) / 2 * (t - log ε))) ∧
      ∀ n ≠ 0, ∀ t, exp (t - log ε) ^ ((k - 1) / 2) * ymode k ε Y n (exp t) =
        cos (n * π * (t - log ε) / log (Y / ε)) + (k - 1) * log (Y / ε) / (2 * n * π) *
          sin (n * π * (t - log ε) / log (Y / ε))
```

## Remark 5.4, the crossing of the first two fidelities

`F` is the fidelity of the filter `T_PT (T_PT+λ)⁻¹` and `v_0`, `v_1` are the two lowest Robin eigenfunctions, for `k > 1` and every `λ > 0`: on short intervals `F(v_0) > F(v_1)`, on long intervals `F(v_0) < F(v_1)`.

```lean
-- ModeFidelity.lean
noncomputable def fidFun (k a b lam : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI a b)) : ℝ :=
  ⟪filterOp (Top k 0 a b) lam (hf.toLp f), hf.toLp f⟫_ℝ / ‖hf.toLp f‖ ^ 2

lemma fidFun_eq {f : ℝ → ℝ} (hf : MemLp f 2 (lebI a b)) : fidFun k a b lam hf =
    ⟪filterOp (Top k 0 a b) lam (‖hf.toLp f‖⁻¹ • hf.toLp f), ‖hf.toLp f‖⁻¹ • hf.toLp f⟫_ℝ

theorem fidFun_bounds (hk : 0 < k) (hl : 0 < lam) {L : ℝ} (hL : 0 < L) (a : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hN : 0 < ∫ t in 0..L, f (t + a) ^ 2) :
    let N := ∫ t in 0..L, f (t + a) ^ 2
    let J := ∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * f (t + a) * f (s + a)
    let Q := ∫ t in 0..L, (∫ s in 0..L, ptFun k (t - s) * f (s + a)) ^ 2
    let F := fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL) hf)
    F ≤ J / N / lam ∧ J / N / lam - Q / N / lam ^ 2 ≤ F ∧ J / N / (symb k 0 + lam) ≤ F ∧
      F ≤ symb k 0 / (symb k 0 + lam) ∧ ∀ m, 0 ≤ m → J ≤ m * N → F ≤ m / (m + lam)

theorem ptFun_expansion (hk : 0 ≤ k) (hu : |u| ≤ 1) :
    |ptFun k u - 2 ^ (-k) * (1 - k / 8 * u ^ 2)| ≤ (k + k ^ 2) * u ^ 4
```

```lean
-- Crossing.lean
noncomputable def decayRate (k β : ℝ) : ℝ := 2 * ∫ u in Ioi 0, ptFun k u * Real.exp (-β * u)

lemma decayRate_lt (hk : 0 < k) {β : ℝ} (hβ : 0 < β) : decayRate k β < symb k 0

noncomputable def robinFun (L M t : ℝ) : ℝ :=
  Real.cos (Real.pi / L * t) + M * Real.sin (Real.pi / L * t)

noncomputable def robinMode₀ (k t : ℝ) : ℝ := Real.exp ((k - 1) * t / 2)

noncomputable def robinMode₁ (k a L t : ℝ) : ℝ :=
  Real.cos (Real.pi * (t - a) / L) +
    (k - 1) * L / (2 * Real.pi) * Real.sin (Real.pi * (t - a) / L)

noncomputable def longBound (k L : ℝ) : ℝ :=
  2 * (∫ u in 0..L, ptFun k u) - 4 * (∫ u in Ioi 0, ptFun k u * u ^ 1) / L -
    2 * Real.pi ^ 2 * (∫ u in Ioi 0, ptFun k u * u ^ 2) / L ^ 2

theorem robin_long (hk : 1 < k) (hl : 0 < lam) :
    decayRate k ((k - 1) / 2) < symb k 0 ∧
      (∀ (a L : ℝ) (hL : 0 < L), fidFun k a (a + L) lam
        (memLp_lebI (lt_add_of_pos_right a hL) (continuous_robinMode₀ k)) ≤
          decayRate k ((k - 1) / 2) / (decayRate k ((k - 1) / 2) + lam)) ∧
      ∀ e > 0, ∃ L₁ > 0, ∀ (a L : ℝ) (hL : 0 < L), L₁ ≤ L →
        |fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
          (continuous_robinMode₁ k a L)) - symb k 0 / (symb k 0 + lam)| < e

theorem robin_short (hk : 1 < k) (hl : 0 < lam) :
    ∃ L₀ > 0, ∀ (a L : ℝ) (hL : 0 < L), L < L₀ →
      fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
        (continuous_robinMode₁ k a L)) <
      fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL) (continuous_robinMode₀ k))

theorem robin_crossing (hk : 1 < k) (hl : 0 < lam) :
    ∃ L₀ > 0, ∃ L₁ > 0, ∀ (a L : ℝ) (hL : 0 < L),
      let F₀ := fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
        (continuous_robinMode₀ k))
      let F₁ := fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
        (continuous_robinMode₁ k a L))
      (L < L₀ → F₁ < F₀) ∧ (L₁ ≤ L → F₀ < F₁)
```

## Lemma 5.5 (Graph-norm control of the shadow residual)

Let `R = 𝒢_M - 𝒢` be the residual of Theorem 4.8 on `[ε, Y]`, `k ≥ 0` and `S = δ² + e^{-2πY} + e^{-2π/(Nε)}`. Then `‖R‖² + E(R) + ‖L_k R‖² ≤ Q S²` with the constant

`Q = |c_k|² (Y-ε) Y^k (Q_k²/ε² + k² Q_{k+1}² + (k² Y Q_{k+1} + k(k+1) Y² Q_{k+2})²/ε²)`, `Q_p = (Y-ε)/12 ζ_p + C_g ε^{-p}/(2π) + C_g N ε^{k-p}/(2π)`, `ζ_p = e^{-2πε} (2ε)^{-p} (B_2 + p B_1/ε + p(p+1) B_0/(4ε²))`.

With the series `B_j` of Lemma A.1, `Q ≤ C₀ (1+Y)^{k+7} (1+1/ε)^{2k+14}`, where `C₀` depends only on `k`, `N` and `g`.

In Lean `normSq` is `‖R‖²`, `recOp` is `L_k R`, `H2Dom` the `H²` functions, `graphNormSq = ‖R‖² + E(R) + ‖L_k R‖²` and `errScale = S`. The constants `ζ_p`, `Q_p`, `Q` and `C₀` are `zetaConst`, `residConst`, `graphConst` and `polyConst`, and `|c_k|² = 4^{k-1}` by `norm_ck`. The lemma in full, for a cusp form, is `graph_norm_residual_polynomial`. `graph_norm_residual_explicit` has the first inequality for every `g` that is holomorphic on the upper half-plane and satisfies `|g(it)| ≤ C_g e^{-2πt}` and `|g(it)| ≤ C_g t^{k-2} e^{-2π/(Nt)}` for `t > 0` (`AxisDecay`) and the bounds `B_j` (`AxisBound`). `graph_norm_residual_poly` has the second for coefficients with `|b_n| ≤ A n^m`; the paper calls this exponent `r`, and `m = 0` gives `2k+12` for bounded coefficients. Lean's `b n` is the paper's `b_{n+1}`. `graph_norm_residual` holds for every real `k`, with a constant that is not specified.

```lean
-- ErrorSpectrum.lean
noncomputable def normSq (k ε Y : ℝ) (R : ℝ → E) : ℝ := ∫ y in ε..Y, ‖R y‖ ^ 2 * y ^ (k - 2)

noncomputable def coef (k ε Y : ℝ) (R : ℝ → E) (n : ℕ) : E :=
  ∫ y in ε..Y, y ^ (k - 2) • phi k ε Y n y • R y

noncomputable def recOp (k : ℝ) (R' : ℝ → E) (y : ℝ) : E :=
  -(y ^ (2 - k) • deriv (fun z => z ^ k • R' z) y)

structure H2Dom (k ε Y : ℝ) (R R' : ℝ → E) : Prop where
  hasDeriv : ∀ y ∈ Icc ε Y, HasDerivWithinAt R (R' y) (Icc ε Y) y
  ac : AbsolutelyContinuousOnInterval (fun y => y ^ k • R' y) ε Y
  sq : MemLp (recOp k R') 2 (muP k ε Y)

noncomputable def graphNormSq (k ε Y : ℝ) (R R' : ℝ → E) : ℝ :=
  normSq k ε Y R + energy k ε Y R + normSq k ε Y (recOp k R')
```

```lean
-- Residual.lean
noncomputable def resid (k p : ℝ) (g : ℂ → ℂ) (M : ℕ) (r : ℕ → ℝ) (y : ℝ) : ℂ :=
  trapSum M r (eF k p g y) - ∫ t in Ioi 0, eF k p g y t

noncomputable def shadowResidual (k : ℝ) (g : ℂ → ℂ) (M : ℕ) (r : ℕ → ℝ) (y : ℝ) : ℂ :=
  ck k * trapSum M r (eF k k g y) - axisIntegral k g 0 y

noncomputable def errScale (N : ℕ) (ε Y δ : ℝ) : ℝ :=
  δ ^ 2 + Real.exp (-(2 * Real.pi * Y)) + Real.exp (-(2 * Real.pi / (N * ε)))

theorem graph_norm_residual (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
      H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
      graphNormSq k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ≤
        K * errScale N ε Y δ ^ 2
```

```lean
-- GraphNormConstant.lean
noncomputable def zetaConst (B : ℕ → ℝ) (p ε : ℝ) : ℝ :=
  (B 2 + p * B 1 / ε + p * (p + 1) * B 0 / (4 * ε ^ 2)) / (2 * ε) ^ p *
    Real.exp (-(2 * Real.pi * ε))

noncomputable def residConst (N : ℕ) (C : ℝ) (B : ℕ → ℝ) (k p ε Y : ℝ) : ℝ :=
  (Y - ε) / 12 * zetaConst B p ε + C / (2 * Real.pi) * ε ^ (-p) +
    C * N / (2 * Real.pi) * ε ^ (k - p)

noncomputable def graphConst (N : ℕ) (C : ℝ) (B : ℕ → ℝ) (k ε Y : ℝ) : ℝ :=
  4 ^ (k - 1) * (Y - ε) * Y ^ k *
    (residConst N C B k k ε Y ^ 2 / ε ^ 2 + k ^ 2 * residConst N C B k (k + 1) ε Y ^ 2 +
      (k ^ 2 * Y * residConst N C B k (k + 1) ε Y +
        k * (k + 1) * Y ^ 2 * residConst N C B k (k + 2) ε Y) ^ 2 / ε ^ 2)

lemma norm_ck (k : ℝ) : ‖ck k‖ = 2 ^ (k - 1)

theorem resid_le_residConst (hk : 0 ≤ k) (hp : k ≤ p) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {ε Y δ : ℝ}
    (hε : 0 < ε) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) {y : ℝ}
    (hy : y ∈ Icc ε Y) :
    ‖resid k p g M r y‖ ≤ residConst N C B k p ε Y * errScale N ε Y δ

theorem residual_pointwise (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {ε Y δ : ℝ}
    (hε : 0 < ε) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) {y : ℝ}
    (hy : y ∈ Icc ε Y) :
    ‖shadowResidual k g M r y‖ ≤ 2 ^ (k - 1) * residConst N C B k k ε Y * errScale N ε Y δ ∧
    ‖deriv (shadowResidual k g M r) y‖ ≤
      2 ^ (k - 1) * (k * residConst N C B k (k + 1) ε Y) * errScale N ε Y δ ∧
    ‖recOp k (deriv (shadowResidual k g M r)) y‖ ≤
      2 ^ (k - 1) * (k ^ 2 * Y * residConst N C B k (k + 1) ε Y +
        k * (k + 1) * Y ^ 2 * residConst N C B k (k + 2) ε Y) * errScale N ε Y δ

theorem graph_norm_residual_explicit (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) {ε Y δ : ℝ}
    (hε : 0 < ε) (hY : ε < Y) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ}
    (hr : IsMesh M r ε Y δ) :
    H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
    graphNormSq k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ≤
      graphConst N C B k ε Y * errScale N ε Y δ ^ 2
```

```lean
-- GraphNormPolynomial.lean
noncomputable def polyZ (A : ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  A * ((2 * Real.pi) ^ 2 * (m + 2)! + 2 * Real.pi * p * (m + 1)! + p * (p + 1) * m ! / 4) / 2 ^ p

noncomputable def polyH (N : ℕ) (C A : ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  polyZ A m p / 12 + C * (1 + N) / (2 * Real.pi)

noncomputable def polyConst (N : ℕ) (C A : ℝ) (m : ℕ) (k : ℝ) : ℝ :=
  4 ^ (k - 1) * (polyH N C A m k ^ 2 + k ^ 2 * polyH N C A m (k + 1) ^ 2 +
    (k ^ 2 * polyH N C A m (k + 1) + k * (k + 1) * polyH N C A m (k + 2)) ^ 2)

theorem graphConst_le (hk : 0 ≤ k) (hC : 0 ≤ C) (hA : 0 ≤ A) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y)
    (hB : ∀ j ≤ 2, 0 ≤ B j ∧ B j ≤ A * (2 * Real.pi) ^ j * (m + j)! * (1 + 1 / ε) ^ (m + j + 1)) :
    graphConst N C B k ε Y ≤
      polyConst N C A m k * (1 + Y) ^ (k + 7) * (1 + 1 / ε) ^ (2 * (k + m + 6))

theorem graph_norm_residual_poly (hk : 0 ≤ k) (hN : 0 < N) (hC : 0 ≤ C) (h : AxisDecay k N g C)
    {b : ℕ → ℂ} (hb : IsQSeries b g) (hbA : ∀ n : ℕ, ‖b n‖ ≤ A * ((n + 1 : ℕ) : ℝ) ^ m)
    {ε Y δ : ℝ} (hε : 0 < ε) (hY : ε < Y) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) :
    H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
    graphNormSq k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ≤
      polyConst N C A m k * (1 + Y) ^ (k + 7) * (1 + 1 / ε) ^ (2 * (k + m + 6)) *
        errScale N ε Y δ ^ 2

theorem graph_norm_residual_polynomial (hk : 0 ≤ k) (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) :
    ∃ (C : ℝ) (b : ℕ → ℂ) (C₀ : ℝ), 0 ≤ C ∧ AxisDecay k N g C ∧ IsQSeries b g ∧ 0 ≤ C₀ ∧
      ∀ ε Y : ℝ, 0 < ε → ε < Y → AxisBound g ε Y (qBound b ε) ∧
        graphConst N C (qBound b ε) k ε Y ≤
          C₀ * (1 + Y) ^ (k + 7) * (1 + 1 / ε) ^ (2 * k + 14) ∧
        ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
          H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
          graphNormSq k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ≤
            graphConst N C (qBound b ε) k ε Y * errScale N ε Y δ ^ 2
```

## After Lemma 5.5, the example `g(τ) = η(24τ)` with `k = 3/2` and `N = 576`

`η(24τ)` is a cusp form of weight `2 - 3/2` for `Γ₀(576)` with a multiplier of modulus one that is `1` at `T` and at `(1,0;-576,1)`. So the hypotheses of Theorem 4.8 and of Lemma 5.5 hold for it (`eta_24_hypotheses`). Its coefficients are bounded, and the constant of the lemma is at most `C₀ (1+Y)^{17/2} (1+1/ε)^{15}` (`graph_norm_residual_eta`). The numbers of the example are not in Lean.

```lean
-- EtaGraphNorm.lean
lemma eta_24_lower {τ : ℂ} (hτ : 0 < τ.im) : eta (24 * act (lowerN 576) τ) =
    den (lowerN 576) τ ^ ((1 / 2 : ℝ) : ℂ) * eta (24 * τ)

theorem eta_24_hypotheses : ∃ ν : SL(2, ℤ) → ℂ,
    IsCuspForm (2 - (3 / 2 : ℝ)) ν (CongruenceSubgroup.Gamma0 576) (fun τ => eta (24 * τ)) ∧
      ν ModularGroup.T = 1 ∧ ν (lowerN 576) = 1

theorem graph_norm_residual_eta : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε Y : ℝ, 0 < ε → ε < Y →
    ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
      H2Dom (3 / 2) ε Y (shadowResidual (3 / 2) (fun τ => eta (24 * τ)) M r)
        (deriv (shadowResidual (3 / 2) (fun τ => eta (24 * τ)) M r)) ∧
      graphNormSq (3 / 2) ε Y (shadowResidual (3 / 2) (fun τ => eta (24 * τ)) M r)
        (deriv (shadowResidual (3 / 2) (fun τ => eta (24 * τ)) M r)) ≤
          C₀ * (1 + Y) ^ (17 / 2 : ℝ) * (1 + 1 / ε) ^ (15 : ℝ) * errScale 576 ε Y δ ^ 2
```

## Theorem 5.6 (Spectral concentration) and equation (25)

`Σ_{λ_n>Λ} |c_n|² ≤ Λ⁻¹ E(R)`, and with the Neumann conditions `≤ Λ⁻² ‖L_k R‖²`. `spectral_concentration_explicit` is the complete chain (25) for the residual of Theorem 4.8, with the constant `Q` of Lemma 5.5. `spectral_concentration_polynomial` is the chain for a cusp form, with `C₀ (1+Y)^{k+7} (1+1/ε)^{2k+14}` in the place of `Q`. `spectral_concentration` holds for every real `k`, with a constant that is not specified. Without the Neumann conditions the second rate fails: for `R(y) = y` the tail is between two multiples of `Λ^{-3/2}`.

```lean
-- ErrorSpectrum.lean
-- assumes [FiniteDimensional ℝ E]
theorem hasSum_energy (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) :
    HasSum (fun n => lam k (log (Y / ε)) n * ‖coef k ε Y R n‖ ^ 2) (energy k ε Y R)

-- assumes [FiniteDimensional ℝ E]
theorem hasSum_normSq (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : MemLp R 2 (muP k ε Y)) :
    HasSum (fun n => ‖coef k ε Y R n‖ ^ 2) (normSq k ε Y R)

-- assumes [FiniteDimensional ℝ E]
theorem spectral_tail (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    Summable ({n | Λ < lam k (log (Y / ε)) n}.indicator fun n => ‖coef k ε Y R n‖ ^ 2) ∧
    ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤
      Λ⁻¹ * energy k ε Y R

-- assumes [FiniteDimensional ℝ E]
theorem coef_recOp (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') (n : ℕ) :
    lam k (log (Y / ε)) n • coef k ε Y R n = coef k ε Y (recOp k R') n +
      (phi k ε Y n Y • Y ^ k • R' Y - phi k ε Y n ε • ε ^ k • R' ε)

-- assumes [FiniteDimensional ℝ E]
theorem spectral_tail_neumann (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) {Λ : ℝ} (hΛ : 0 < Λ) :
    Summable ({n | Λ < lam k (log (Y / ε)) n}.indicator fun n => ‖coef k ε Y R n‖ ^ 2) ∧
    ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤
      (Λ ^ 2)⁻¹ * normSq k ε Y (recOp k R')
```

```lean
-- Residual.lean
theorem spectral_concentration (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ → ∀ Λ : ℝ, 0 < Λ →
      ∑' n, {n | Λ < lam k (Real.log (Y / ε)) n}.indicator
          (fun n => ‖coef k ε Y (shadowResidual k g M r) n‖ ^ 2) n ≤
        Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ∧
      Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ≤ K * Λ⁻¹ * errScale N ε Y δ ^ 2
```

```lean
-- GraphNormConstant.lean
theorem spectral_concentration_explicit (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C)
    {ε Y δ : ℝ} (hε : 0 < ε) (hY : ε < Y) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ}
    (hr : IsMesh M r ε Y δ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑' n, {n | Λ < lam k (Real.log (Y / ε)) n}.indicator
        (fun n => ‖coef k ε Y (shadowResidual k g M r) n‖ ^ 2) n ≤
      Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ∧
    Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ≤
      graphConst N C B k ε Y * Λ⁻¹ * errScale N ε Y δ ^ 2
```

```lean
-- GraphNormPolynomial.lean
theorem spectral_concentration_polynomial (hk : 0 ≤ k) (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε Y : ℝ, 0 < ε → ε < Y → ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ),
      IsMesh M r ε Y δ → ∀ Λ : ℝ, 0 < Λ →
      ∑' n, {n | Λ < lam k (Real.log (Y / ε)) n}.indicator
          (fun n => ‖coef k ε Y (shadowResidual k g M r) n‖ ^ 2) n ≤
        Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ∧
      Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ≤
        C₀ * (1 + Y) ^ (k + 7) * (1 + 1 / ε) ^ (2 * k + 14) * Λ⁻¹ * errScale N ε Y δ ^ 2
```

```lean
-- ErrorHierarchy.lean
theorem neumann_needed (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    H2Dom k ε Y (fun y : ℝ => y) (fun _ => (1 : ℝ)) ∧
    ¬ ∃ C : ℝ, ∀ Λ : ℝ, 0 < Λ → ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator
      (fun n => ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2) n ≤ C * (Λ ^ 2)⁻¹
```

```lean
-- TailOrder.lean
theorem identity_tail_order (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    ∃ c > 0, ∃ C > 0, ∀ Λ, lam k (log (Y / ε)) 1 ≤ Λ →
      let S := ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator
        (fun n => ‖coef k ε Y (fun y : ℝ => y) n‖ ^ 2) n
      c * Λ ^ (-(3 / 2) : ℝ) ≤ S ∧ S ≤ C * Λ ^ (-(3 / 2) : ℝ)
```

## Corollary 5.7 (Gap-protected stability of the ground state) and equation (26)

`‖R - R̄‖² ≤ λ_1⁻¹ E(R)`, with `λ_1 > (k-1)²/4`, and `E(R) = 0` only for constants.

```lean
-- ErrorHierarchy.lean
noncomputable def nonHarmonic (k ε Y : ℝ) (R : ℝ → E) (y : ℝ) : E :=
  R y - phi k ε Y 0 y • coef k ε Y R 0

-- assumes [FiniteDimensional ℝ E]
theorem gap_coercivity (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) :
    normSq k ε Y (nonHarmonic k ε Y R) ≤ (lam k (log (Y / ε)) 1)⁻¹ * energy k ε Y R

theorem gap_lower_bound (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    (k - 1) ^ 2 / 4 < lam k (log (Y / ε)) 1

theorem harmonic_iff (hε : 0 < ε) (hY : ε < Y) {u : ℝ → ℝ} :
    IsGround k ε Y u ↔ ∃ c, ∀ y ∈ Icc ε Y, u y = c * phi k ε Y 0 y

-- assumes [FiniteDimensional ℝ E]
theorem energy_eq_inner_recOp (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) :
    energy k ε Y R = ∫ y in ε..Y, inner ℝ (recOp k R' y) (R y) * y ^ (k - 2)
```

## Corollary 5.8 (Spectral hierarchy of the reconstruction error)

(i) `|c_n| ≤ C λ_n⁻¹ η`, with `C = 1` under the Neumann conditions; (ii) the nonconstant part; (iii) the tail. `mode_le_eta` is the text after the corollary: `|c_0| ≤ η` for the coefficient of the ground state.

```lean
-- ErrorHierarchy.lean
noncomputable def modeC (k ε Y : ℝ) : ℝ :=
  1 + √(2 / log (Y / ε)) * (Y ^ (-shift k) + ε ^ (-shift k)) *
    ((Y - ε)⁻¹ * √(∫ y in ε..Y, y ^ k) + √(∫ y in ε..Y, y ^ (k - 2)))

-- assumes [FiniteDimensional ℝ E]
theorem mode_decay (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) {n : ℕ} (hn : n ≠ 0) :
    ‖coef k ε Y R n‖ ≤ modeC k ε Y * (lam k (log (Y / ε)) n)⁻¹ * η

-- assumes [FiniteDimensional ℝ E]
theorem mode_decay_neumann (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) {η : ℝ} (hη : √(graphNormSq k ε Y R R') ≤ η) {n : ℕ}
    (hn : n ≠ 0) : ‖coef k ε Y R n‖ ≤ (lam k (log (Y / ε)) n)⁻¹ * η

-- assumes [FiniteDimensional ℝ E]
theorem nonharmonic_le (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) :
    Summable (fun n => ‖coef k ε Y R (n + 1)‖ ^ 2) ∧
      ∑' n, ‖coef k ε Y R (n + 1)‖ ^ 2 ≤ (lam k (log (Y / ε)) 1)⁻¹ * η ^ 2

-- assumes [FiniteDimensional ℝ E]
theorem tail_le_eta (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤
      Λ⁻¹ * η ^ 2

-- assumes [FiniteDimensional ℝ E]
theorem mode_le_eta (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') {η : ℝ}
    (hη : √(graphNormSq k ε Y R R') ≤ η) (n : ℕ) : ‖coef k ε Y R n‖ ≤ η
```

## Theorem 5.9 (Fidelity hierarchy) and equations (27), (28)

`σ_n` and `ψ_n` are the eigenvalues and eigenfunctions of the kernel `(2cosh((t-s)/2))^{-k}` of the library `EichlerKernel`, which is unitarily equivalent to the balanced kernel (`balanced_conjugate`). (a) `ψ_0` has one sign and `F(φ) < F_0` for every other unit vector; (b) the fidelities are strictly decreasing and `ψ_n` has exactly `n` zeros; (c) the fidelities increase with the length, the thresholds have the spacing `π/ξ_λ`, and `F_0 - F_n → 0`.

```lean
-- Fidelity.lean
theorem kernel_operator (hk : 0 < k) (hab : a < b) :
    (∀ f, Top k 0 a b f =ᵐ[lebI a b]
        fun t => ∫ s in Ioc a b, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s) ∧
      (∀ l, (∃ u ≠ 0, Top k 0 a b u = l • u) ↔ ∃ n, l = sigma k 0 a b n) ∧
      Orthonormal ℝ (psi k 0 a b) ∧
      (∀ n, Top k 0 a b (psi k 0 a b n) = sigma k 0 a b n • psi k 0 a b n) ∧
      ∀ f, HasSum (fun n => ⟪psi k 0 a b n, f⟫_ℝ • psi k 0 a b n) f

theorem balanced_conjugate {ε Y : ℝ} (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      ∀ f, U (opB k ε Y f) = Top k 0 (Real.log ε) (Real.log Y) (U f)

theorem tikhonov_filter (hk : 0 < k) (hab : a < b) (hl : 0 < lam) (g : Lp ℝ 2 (lebI a b)) :
    IsUnit (Top k 0 a b + lam • (1 : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b))) ∧
      Summable (fun n => ⟪psi k 0 a b n, filterOp (Top k 0 a b) lam g⟫_ℝ ^ 2 / sigma k 0 a b n) ∧
      ∀ f, Summable (fun n => ⟪psi k 0 a b n, f⟫_ℝ ^ 2 / sigma k 0 a b n) →
        f ≠ filterOp (Top k 0 a b) lam g →
        ‖filterOp (Top k 0 a b) lam g - g‖ ^ 2 +
            lam * ∑' n, ⟪psi k 0 a b n, filterOp (Top k 0 a b) lam g⟫_ℝ ^ 2 / sigma k 0 a b n <
          ‖f - g‖ ^ 2 + lam * ∑' n, ⟪psi k 0 a b n, f⟫_ℝ ^ 2 / sigma k 0 a b n

theorem fidelity_formula (hk : 0 < k) (hab : a < b) (hl : 0 < lam) :
    (∀ φ, HasSum (fun j => sigma k 0 a b j / (sigma k 0 a b j + lam) * ⟪psi k 0 a b j, φ⟫_ℝ ^ 2)
        ⟪filterOp (Top k 0 a b) lam φ, φ⟫_ℝ) ∧
      (∀ φ, fidelity (sigma k 0 a b) (psi k 0 a b) lam φ =
        ⟪filterOp (Top k 0 a b) lam φ, φ⟫_ℝ) ∧
      ∀ n, fidelity (sigma k 0 a b) (psi k 0 a b) lam (psi k 0 a b n) =
        sigma k 0 a b n / (sigma k 0 a b n + lam)

theorem identity_preserved_best (hk : 0 < k) (hab : a < b) (hl : 0 < lam) :
    (∀ u, Top k 0 a b u = sigma k 0 a b 0 • u → ∃ c : ℝ, u = c • psi k 0 a b 0) ∧
      psi k 0 a b 0 =ᵐ[lebI a b] psiFun k 0 a b 0 ∧ Continuous (psiFun k 0 a b 0) ∧
      ((∀ t ∈ Icc a b, 0 < psiFun k 0 a b 0 t) ∨ ∀ t ∈ Icc a b, psiFun k 0 a b 0 t < 0) ∧
      ∀ φ, ‖φ‖ = 1 → (∀ c : ℝ, φ ≠ c • psi k 0 a b 0) →
        fidelity (sigma k 0 a b) (psi k 0 a b) lam φ <
          fidelity (sigma k 0 a b) (psi k 0 a b) lam (psi k 0 a b 0)

theorem full_hierarchy (hk : 0 < k) (hab : a < b) (hl : 0 < lam) :
    StrictAnti (sigma k 0 a b) ∧ (∀ n, 0 < sigma k 0 a b n) ∧
      (∀ n u, Top k 0 a b u = sigma k 0 a b n • u → ∃ c : ℝ, u = c • psi k 0 a b n) ∧
      Tendsto (sigma k 0 a b) atTop (𝓝 0) ∧
      (StrictAnti fun n => sigma k 0 a b n / (sigma k 0 a b n + lam)) ∧
      ∀ n, psi k 0 a b n =ᵐ[lebI a b] psiFun k 0 a b n ∧ Continuous (psiFun k 0 a b n) ∧
        HasNodes (psiFun k 0 a b n) a b n

theorem progressive_resolution (hk : 0 < k) (n : ℕ) :
    (∀ a b, a < b → sigma k 0 a b n = sigma k 0 0 (b - a) n) ∧
      ContinuousOn (fun L => sigma k 0 0 L n) (Ioi 0) ∧
      StrictMonoOn (fun L => sigma k 0 0 L n) (Ioi 0) ∧
      Tendsto (fun L => sigma k 0 0 L n) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun L => sigma k 0 0 L n) atTop (𝓝 (Real.Gamma (k / 2) ^ 2 / Real.Gamma k))

theorem resolution_thresholds (hk : 0 < k) (hl : 0 < lam)
    (hl2 : lam < Real.Gamma (k / 2) ^ 2 / Real.Gamma k) :
    ∃ Ls : ℕ → ℝ, 0 < Ls 0 ∧ StrictMono Ls ∧
      (∀ n a b, a < b →
        (1 / 2 ≤ sigma k 0 a b n / (sigma k 0 a b n + lam) ↔ Ls n ≤ b - a)) ∧
      ∃! ξ, (0 < ξ ∧ symb k ξ = lam) ∧
        Tendsto (fun n : ℕ => Ls n / n) atTop (𝓝 (Real.pi / ξ))

theorem fidelity_gap_closes (hk : 0 < k) (hl : 0 < lam) (n : ℕ) :
    Tendsto (fun L => sigma k 0 0 L n / (sigma k 0 0 L n + lam)) atTop
        (𝓝 (symb k 0 / (symb k 0 + lam))) ∧
      Tendsto (fun L => sigma k 0 0 L 0 / (sigma k 0 0 L 0 + lam) -
        sigma k 0 0 L n / (sigma k 0 0 L n + lam)) atTop (𝓝 0)
```

## Corollary 5.11 (Progressive spectral resolution) and equation (29)

The minimum in the definition of `L*_n` exists, the thresholds increase, and the number of modes with `F_n ≥ 1/2` is finite, monotone in `L` and `λ`, and grows like `ξ_λ L/π`.

```lean
-- Fidelity.lean
theorem resolution_threshold_isLeast (hk : 0 < k) (hl : 0 < lam)
    (hl2 : lam < Real.Gamma (k / 2) ^ 2 / Real.Gamma k) :
    (∀ n, IsLeast {L | 0 < L ∧ 1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam)}
        (Lstar k lam n)) ∧
      StrictMono (Lstar k lam) ∧
      ∀ n L, 0 < L →
        (1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam) ↔ Lstar k lam n ≤ L)

theorem resolved_count (hk : 0 < k) :
    (∀ L lam : ℝ, 0 < L → 0 < lam →
        {n | 1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam)}.Finite) ∧
      (∀ L L' lam lam' : ℝ, 0 < L → L ≤ L' → 0 < lam' → lam' ≤ lam →
        {n | 1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam)}.ncard ≤
          {n | 1 / 2 ≤ sigma k 0 0 L' n / (sigma k 0 0 L' n + lam')}.ncard) ∧
      ∀ lam ξ : ℝ, 0 < lam → 0 < ξ → symb k ξ = lam →
        Tendsto (fun L : ℝ =>
          ({n | 1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam)}.ncard : ℝ) / L) atTop
            (𝓝 (ξ / Real.pi))
```

## Proposition 5.13 (The kernel is spectrally low-pass): the Mellin symbol

(i) `L_k(y^s) = -s(s+k-1) y^s`, and the eigenvalue is positive for `-(k-1) < s < 0`; (ii) `∫_0^∞ (y+y')^{-k} y'^s dμ_k(y') = B(s+k-1, 1-s) y^{s-1}` for `-(k-1) < s < 1`.

```lean
-- Mellin.lean
theorem recencyOp_rpow (k s : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y ^ s) (s * y ^ (s - 1)) y ∧
      recencyOp k (fun y => s * y ^ (s - 1)) y = -(s * (s + k - 1)) * y ^ s

theorem mellin_eigenvalue_pos {s : ℝ} (h1 : -(k - 1) < s) (h2 : s < 0) :
    0 < -(s * (s + k - 1))

noncomputable def realBeta (a b : ℝ) : ℝ := Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

theorem mellin_kernel {s : ℝ} (h1 : -(k - 1) < s) (h2 : s < 1) {y : ℝ} (hy : 0 < y) :
    ∫ y' in Ioi 0, (y + y') ^ (-k) * y' ^ (s + k - 2) =
      realBeta (s + k - 1) (1 - s) * y ^ (s - 1)
```

## Proposition 5.13, the unitary equivalence, and Remarks 5.14 and 5.15

`(U f)(t) = e^{(k-1)t/2} f(e^t)` is unitary from `L²((0,∞), y^{k-2} dy)` to `L²(ℝ)`; it carries `L_k` to `-d²/dt² + (k-1)²/4` and the balanced kernel to the convolution with `(2cosh(t/2))^{-k}`, whose symbol `|Γ(k/2+iξ)|²/Γ(k)` decreases in `|ξ|`. On the line both operators are functions of the frequency (Remark 5.14). On `[ε, Y]` they do not commute: the constant function is the ground state of `L_k`, and its image under the balanced operator is not constant. `normalized_kernel` is Remark 5.15.

```lean
-- Mellin.lean
noncomputable def halfM (k : ℝ) : Measure ℝ := muOn k (Ioi 0)

noncomputable def halfU (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((k - 1) * t / 2) * f (Real.exp t)

theorem halfU_unitary (k : ℝ) : ∃ U : Lp ℝ 2 (halfM k) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ),
    ∀ f : Lp ℝ 2 (halfM k), U f =ᵐ[volume] halfU k f

theorem halfU_recencyOp (k : ℝ) {f f' : ℝ → ℝ} (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hf' : ∀ y, 0 < y → DifferentiableAt ℝ f' y) (t : ℝ) :
    halfU k (recencyOp k f') t =
      -deriv (deriv (halfU k f)) t + (k - 1) ^ 2 / 4 * halfU k f t

theorem halfU_kernel (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    halfU k (fun y => ∫ y', (y + y') ^ (-k) * f y' ∂halfM k) t =
      ∫ s, Real.exp (-(t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) ^ (-k) * halfU k f s

theorem halfU_balanced (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    halfU k (fun y => ∫ y', (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * f y' ∂halfM k) t =
      ∫ s, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * halfU k f s

theorem halfU_balanced' (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Real.exp (k * t / 2) * (∫ y' in Ioi 0, (Real.exp t + y') ^ (-k) * f y' * y' ^ (k - 1)) =
      ∫ s, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * (Real.exp (k * s / 2) * f (Real.exp s))

theorem symbol_low_pass (hk : 0 < k) :
    (∀ ξ : ℝ, ∫ u : ℝ, (((2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) *
        Complex.exp (-(ξ * u) * Complex.I) =
      ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
    (∀ ξ, 0 < symb k ξ) ∧ (∀ ξ, symb k (-ξ) = symb k ξ) ∧
    ∀ ξ η : ℝ, |ξ| < |η| → symb k η < symb k ξ

theorem fourier_kernel (hk : 0 < k) {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    𝓕 (fun t => ∫ s, (((2 * Real.cosh ((t - s) / 2)) ^ (-k) : ℝ) : ℂ) * f s) ξ =
      (symb k (2 * Real.pi * ξ) : ℂ) * 𝓕 f ξ

theorem fourier_recency (k : ℝ) {f f' f'' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t) (h0 : Integrable f) (h1 : Integrable f')
    (h2 : Integrable f'') (ξ : ℝ) :
    𝓕 (fun t => -f'' t + ((k - 1) ^ 2 / 4 : ℝ) * f t) ξ =
      (((2 * Real.pi * ξ) ^ 2 + (k - 1) ^ 2 / 4 : ℝ) : ℂ) * 𝓕 f ξ

theorem normalized_kernel (k : ℝ) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    (y * y') ^ (k / 2) * ((y + y') / 2) ^ (-k) = Real.cosh (Real.log (y / y') / 2) ^ (-k)
```

```lean
-- Commutation.lean
noncomputable def balancedOp (k ε Y : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in ε..Y, (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) * u y' * y' ^ (k - 2)

theorem balancedOp_one_not_const (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ ∃ c, ∀ y ∈ Icc ε Y, balancedOp k ε Y (fun _ => 1) y = c

theorem recencyOp_not_commute (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ ∀ u u', RecencyDom k ε Y u u' → ∃ w', RecencyDom k ε Y (balancedOp k ε Y u) w' ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k w' y =
        balancedOp k ε Y (recencyOp k u') y
```

## The entropy of a Gaussian vector

`diffEntropy μ = -∫ log(dμ/dx) dμ` for a law on `ℝ^d`, and the value `½ log((2πe)^d det Σ)` for a Gaussian law, which the paper uses. `condDiffEntropy` is the average of the entropies of the conditional laws.

```lean
-- Entropy.lean
noncomputable def diffEntropy {E : Type*} [MeasureSpace E] (μ : Measure E) : ℝ :=
  -∫ x, log (μ.rnDeriv volume x).toReal ∂μ

theorem diffEntropy_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    diffEntropy (multivariateGaussian m S) = 1 / 2 * log ((2 * π * exp 1) • S).det
```

```lean
-- InformationLoss.lean
noncomputable def condDiffEntropy {E F : Type*} [MeasurableSpace E] [MeasureSpace F]
    [StandardBorelSpace F] [Nonempty F] (Y : Ω → F) (X : Ω → E) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ :=
  ∫ x, diffEntropy (condDistrib Y X P x) ∂(P.map X)
```

## Theorem 6.5 (Correlated sessions) and equation (31)

`centroid` is `s = Σ_j w_j h_j`. The embeddings are jointly Gaussian with mean zero and `Cov(h_i, h_j) = ρ_ij Σ` (`S` in Lean), `ρ` and `Σ` are positive definite, and `w`, `w'` are not proportional. The first theorems give the covariance of the centroids and the conditional distribution of `s'` given `s`.

```lean
-- InformationLoss.lean
noncomputable def centroid (w : J → ℝ) (h : J → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    EuclideanSpace ℝ ι := ∑ j, w j • h j ω

theorem covariance_centroid [IsFiniteMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (hcov : ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] = ρ i j * S a b)
    (u v : J → ℝ) (x y : EuclideanSpace ℝ ι) :
    cov[fun ω => ⟪x, centroid u h ω⟫, fun ω => ⟪y, centroid v h ω⟫; P] =
      (u ⬝ᵥ ρ *ᵥ v) * (x ⬝ᵥ S *ᵥ y)

theorem map_centroid [IsFiniteMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (h0 : ∀ j, ∫ ω, h j ω ∂P = 0)
    (hcov : ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] = ρ i j * S a b)
    (hS : S.PosSemidef) (u : J → ℝ) (hu : 0 ≤ u ⬝ᵥ ρ *ᵥ u) :
    P.map (centroid u h) = multivariateGaussian 0 ((u ⬝ᵥ ρ *ᵥ u) • S)

theorem condDistrib_centroid [IsProbabilityMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (h0 : ∀ j, ∫ ω, h j ω ∂P = 0)
    (hcov : ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] = ρ i j * S a b)
    (hS : S.PosSemidef) (hρ : ρ.PosSemidef) (w w' : J → ℝ) (hw : 0 < w ⬝ᵥ ρ *ᵥ w) :
    0 ≤ w' ⬝ᵥ ρ *ᵥ w' - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / (w ⬝ᵥ ρ *ᵥ w) ∧
    ∀ᵐ x ∂(P.map (centroid w h)), condDistrib (centroid w' h) (centroid w h) P x =
      multivariateGaussian (((w ⬝ᵥ ρ *ᵥ w') / (w ⬝ᵥ ρ *ᵥ w)) • x)
        ((w' ⬝ᵥ ρ *ᵥ w' - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / (w ⬝ᵥ ρ *ᵥ w)) • S)

theorem info_loss_correlated [IsProbabilityMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (h0 : ∀ j, ∫ ω, h j ω ∂P = 0)
    (hcov : ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] = ρ i j * S a b)
    (hS : S.PosDef) (hρ : ρ.PosDef) {w w' : J → ℝ} (hw : LinearIndependent ℝ ![w, w']) :
    let q : (J → ℝ) → (J → ℝ) → ℝ := fun u v => u ⬝ᵥ ρ *ᵥ v
    let sinSq : ℝ := 1 - q w w' ^ 2 / (q w w * q w' w')
    0 < q w' w' * sinSq ∧
      condDiffEntropy (centroid w' h) (centroid w h) P =
        Fintype.card ι / 2 * log (q w' w' * sinSq) + 1 / 2 * log ((2 * π * exp 1) • S).det
```

## Theorem 6.3 (Information loss) and equation (30)

The case of independent sessions, `ρ = 1`. The second theorem is the sentence after the theorem: the passage of time alone does not change the weights.

```lean
-- InformationLoss.lean
lemma iid_covariance [Finite J] [DecidableEq J] (hind : iIndepFun h P)
    (hlaw : ∀ j, HasLaw (h j) (multivariateGaussian 0 S) P) (hS : S.PosSemidef) :
    HasGaussianLaw (fun ω j => h j ω) P ∧ (∀ j, ∫ ω, h j ω ∂P = 0) ∧
      ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] =
        (1 : Matrix J J ℝ) i j * S a b

theorem info_loss {N d : ℕ} [IsProbabilityMeasure P] {h : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hind : iIndepFun h P)
    (hlaw : ∀ j, HasLaw (h j) (multivariateGaussian 0 S) P) (hS : S.PosDef)
    {w w' : EuclideanSpace ℝ (Fin N)} (hw : LinearIndependent ℝ ![w, w']) :
    0 < ‖w'‖ ^ 2 * sin (InnerProductGeometry.angle w w') ^ 2 ∧
      condDiffEntropy (centroid w' h) (centroid w h) P =
        d / 2 * log (‖w'‖ ^ 2 * sin (InnerProductGeometry.angle w w') ^ 2) +
          1 / 2 * log ((2 * π * exp 1) • S).det
```

```lean
-- SessionMesh.lean
theorem petWeight_scale {ι : Type*} (s : Finset ι) (k : ℝ) {y : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hy : ∀ j, 0 < y j) (j : ι) : petWeight s k (fun i => c * y i) j = petWeight s k y j
```

## Remark 6.4 (Theorem 6.3 in spectral coordinates)

`sampling_operator`: the average of `f` over a session interval is `(A c)_j = Σ_n c_n μ_k(I_j)^{-1} ∫_{I_j} φ_n dμ_k`, with the coefficients `c_n` of `f` in the eigenbasis of `L_k`. `centroid_spectral`: the weighted sum of these averages is `wᵀ A c`. The last sentences of the remark are the next entry.

```lean
-- SpectralValues.lean
noncomputable def intervalMean (k a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ y in a..b, y ^ (k - 2))⁻¹ * ∫ y in a..b, y ^ (k - 2) * f y

theorem sampling_operator (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ} (hf : MemLp f 2 (muP k ε Y))
    {a b : ℝ} (ha : ε ≤ a) (hab : a ≤ b) (hb : b ≤ Y) :
    HasSum (fun n => intervalMean k a b (phi k ε Y n) * coef k ε Y f n) (intervalMean k a b f)

theorem centroid_spectral (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ} (hf : MemLp f 2 (muP k ε Y))
    {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0) (hy : ∀ j < N, y j ≤ y (j + 1)) (hN : y N ≤ Y)
    (w : ℕ → ℝ) : HasSum
      (fun n => (∑ j ∈ Finset.range N, w j * intervalMean k (y j) (y (j + 1)) (phi k ε Y n)) *
        coef k ε Y f n)
      (∑ j ∈ Finset.range N, w j * intervalMean k (y j) (y (j + 1)) f)
```

## Remark 6.4, the last sentences: in which modes two weight profiles disagree

`modeWeight` is `W_n = Σ_j w_j μ_k(I_j)^{-1} ∫_{I_j} φ_n dμ_k`, the coefficient of the mode `φ_n` in `wᵀ A c`. The remark says that slowly varying modes are captured similarly by both profiles. This is true in the following sense: for profiles with the same sum `|W_n - W'_n| ≤ (λ_n ∫_ε^Y y^{-k} dy)^{1/2} Σ_j |w_j - w'_j|`. Which modes carry most of the disagreement depends on the sessions. The squares `(W_n - W'_n)²` have the finite sum `Σ_j (w_j - w'_j)²/μ_k(I_j)`, so they tend to zero. For `k > 1` and two sessions of equal logarithmic length the share of the slowest nonconstant mode is `4a coth(aL/2)/(L λ_1)`, `a = (k-1)/2`, `L = log(Y/ε)`. For `k = 3/2` and `Y/ε = 100` this is more than `3/4`; the paper gives the value 79 percent. For two sessions `[ε, m)`, `[m, Y)` of which the older one is short, the rapidly varying modes carry it: for every `M` the share of the first `M` modes tends to zero as `m → ε` (`short_session_share`).

```lean
-- ModeDisagreement.lean
noncomputable def mass (k a b : ℝ) : ℝ := ∫ y in a..b, y ^ (k - 2)

noncomputable def modeWeight (k ε Y : ℝ) (N : ℕ) (y w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, w j * intervalMean k (y j) (y (j + 1)) (phi k ε Y n)

theorem slow_modes_agree (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0)
    (hy : ∀ j < N, y j < y (j + 1)) (hN : y N ≤ Y) {w w' : ℕ → ℝ}
    (hw : ∑ j ∈ Finset.range N, w j = ∑ j ∈ Finset.range N, w' j) (n : ℕ) :
    |modeWeight k ε Y N y w n - modeWeight k ε Y N y w' n| ≤
      √(lam k (log (Y / ε)) n * ∫ y in ε..Y, y ^ (-k)) *
        ∑ j ∈ Finset.range N, |w j - w' j|

theorem mode_disagreement_sum (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0)
    (hy : ∀ j < N, y j < y (j + 1)) (hN : y N ≤ Y) (w w' : ℕ → ℝ) :
    HasSum (fun n => (modeWeight k ε Y N y w n - modeWeight k ε Y N y w' n) ^ 2)
      (∑ j ∈ Finset.range N, (w j - w' j) ^ 2 / mass k (y j) (y (j + 1)))

theorem rapid_modes_agree (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0)
    (hy : ∀ j < N, y j < y (j + 1)) (hN : y N ≤ Y) (w w' : ℕ → ℝ) :
    Filter.Tendsto (fun n => modeWeight k ε Y N y w n - modeWeight k ε Y N y w' n) Filter.atTop
      (nhds 0)

theorem modeOne_share (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) {y : ℕ → ℝ} (h0 : y 0 = ε)
    (h1 : y 1 = √(ε * Y)) (h2 : y 2 = Y) {w w' : ℕ → ℝ} (hw : w 0 + w 1 = w' 0 + w' 1)
    (hne : w 0 ≠ w' 0) :
    (modeWeight k ε Y 2 y w 1 - modeWeight k ε Y 2 y w' 1) ^ 2 /
        ∑' n, (modeWeight k ε Y 2 y w n - modeWeight k ε Y 2 y w' n) ^ 2 =
      4 * shift k * (cosh (shift k * log (Y / ε) / 2) / sinh (shift k * log (Y / ε) / 2)) /
        (log (Y / ε) * lam k (log (Y / ε)) 1)

theorem modeOne_share_gt (hε : 0 < ε) (hY : Y = 100 * ε) {y : ℕ → ℝ} (h0 : y 0 = ε)
    (h1 : y 1 = √(ε * Y)) (h2 : y 2 = Y) {w w' : ℕ → ℝ} (hw : w 0 + w 1 = w' 0 + w' 1)
    (hne : w 0 ≠ w' 0) :
    3 / 4 < (modeWeight (3 / 2) ε Y 2 y w 1 - modeWeight (3 / 2) ε Y 2 y w' 1) ^ 2 /
        ∑' n, (modeWeight (3 / 2) ε Y 2 y w n - modeWeight (3 / 2) ε Y 2 y w' n) ^ 2

noncomputable def twoSessions (ε m Y : ℝ) (j : ℕ) : ℝ := if j = 0 then ε else if j = 1 then m else Y

theorem short_session_share (hε : 0 < ε) (hY : ε < Y) {w w' : ℕ → ℝ}
    (hw : w 0 + w 1 = w' 0 + w' 1) (hne : w 0 ≠ w' 0) (M : ℕ) :
    Filter.Tendsto (fun m => (∑ n ∈ Finset.range M, (modeWeight k ε Y 2 (twoSessions ε m Y) w n -
        modeWeight k ε Y 2 (twoSessions ε m Y) w' n) ^ 2) /
      ∑' n, (modeWeight k ε Y 2 (twoSessions ε m Y) w n -
        modeWeight k ε Y 2 (twoSessions ε m Y) w' n) ^ 2) (nhdsWithin ε (Ioi ε)) (nhds 0)
```

## Remark 6.6: correlation can increase or decrease the loss

`sin²θ_ρ` for equicorrelated sessions: it can increase with the correlation, and it tends to zero as the correlation tends to one.

```lean
-- InformationLoss.lean
noncomputable def equiSinSq {N : ℕ} (r : ℝ) (w w' : Fin N → ℝ) : ℝ :=
  let ρ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => if i = j then 1 else r
  1 - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / ((w ⬝ᵥ ρ *ᵥ w) * (w' ⬝ᵥ ρ *ᵥ w'))

theorem correlation_not_monotone :
    equiSinSq 0 ![12, 1, 1, 1] ![6, 1, 1, 1] < equiSinSq (1 / 10) ![12, 1, 1, 1] ![6, 1, 1, 1] ∧
      ∀ (N : ℕ) (w w' : Fin N → ℝ), ∑ i, w i ≠ 0 → ∑ i, w' i ≠ 0 →
        Filter.Tendsto (fun r => equiSinSq r w w') (nhdsWithin 1 (Set.Iio 1)) (nhds 0)
```

## Proposition 6.7 (Boundary-trace reduction)

`|R(Y)| ≤ C_sob (‖R‖² + E(R))^{1/2} ≤ C_sob √Q (δ² + e^{-2πY} + e^{-2π/(Nε)})` with the constant `Q` of Lemma 5.5. `sobC` is the constant `C_sob` that the paper writes out after the proposition. `boundary_trace_polynomial` is the bound for a cusp form, with `C₁ (1+Y)^{(k+7)/2} (1+1/ε)^{k+7}` in the place of `√Q`. `boundary_trace` holds for every real `k`, with a constant that is not specified.

```lean
-- ErrorHierarchy.lean
noncomputable def sobC (k ε Y : ℝ) : ℝ :=
  (Y - ε)⁻¹ * √(∫ y in ε..Y, y ^ (2 - k)) + √(∫ y in ε..Y, y ^ (-k))

-- assumes [FiniteDimensional ℝ E]
theorem trace_le (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) {z : ℝ}
    (hz : z ∈ Icc ε Y) : ‖R z‖ ≤ sobC k ε Y * √(normSq k ε Y R + energy k ε Y R)
```

```lean
-- Residual.lean
theorem boundary_trace (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
      ‖shadowResidual k g M r Y‖ ≤ sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
        energy k ε Y (shadowResidual k g M r)) ∧
      sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
        energy k ε Y (shadowResidual k g M r)) ≤ sobC k ε Y * (K * errScale N ε Y δ)
```

```lean
-- GraphNormConstant.lean
theorem boundary_trace_explicit (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C)
    {ε Y δ : ℝ} (hε : 0 < ε) (hY : ε < Y) (hB : AxisBound g ε Y B) {M : ℕ} {r : ℕ → ℝ}
    (hr : IsMesh M r ε Y δ) :
    ‖shadowResidual k g M r Y‖ ≤ sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
      energy k ε Y (shadowResidual k g M r)) ∧
    sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
      energy k ε Y (shadowResidual k g M r)) ≤
        sobC k ε Y * (√(graphConst N C B k ε Y) * errScale N ε Y δ)
```

```lean
-- GraphNormPolynomial.lean
theorem boundary_trace_polynomial (hk : 0 ≤ k) (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε Y : ℝ, 0 < ε → ε < Y → ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ),
      IsMesh M r ε Y δ →
      ‖shadowResidual k g M r Y‖ ≤ sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
        energy k ε Y (shadowResidual k g M r)) ∧
      sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
        energy k ε Y (shadowResidual k g M r)) ≤ sobC k ε Y *
          (C₁ * (1 + Y) ^ ((k + 7) / 2) * (1 + 1 / ε) ^ (k + 7) * errScale N ε Y δ)
```

## Definition 7.1 and Theorem 7.2 (Mock packaging), equation (32)

The slash action of mixed weight, the matrix `M_g(γ,τ) = (1, φ_g; 0, 1)` with `φ_g = (cτ+d)^k r_γ(τ)/g(γτ)`, and the identity at every `τ` with `g(τ) ≠ 0`.

```lean
-- HarmonicMaass.lean
noncomputable def autD {p : Type*} [DecidableEq p] (ks : p → ℝ) (νs : p → SL(2, ℤ) → ℂ)
    (γ : SL(2, ℤ)) (τ : ℂ) : Matrix p p ℂ :=
  Matrix.diagonal fun i => νs i γ * den γ τ ^ (ks i : ℂ)

noncomputable def vvSlash {p : Type*} [Fintype p] [DecidableEq p] (ks : p → ℝ)
    (νs : p → SL(2, ℤ) → ℂ) (ρ : SL(2, ℤ) → Matrix p p ℂ) (F : ℂ → p → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) :
    p → ℂ :=
  Matrix.mulVec ((autD ks νs γ τ)⁻¹ * (ρ γ)⁻¹) (F (act γ τ))

noncomputable def packPhi (k : ℝ) (ν : SL(2, ℤ) → ℂ) (f g : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ν γ * den γ τ ^ (k : ℂ) * (slash k ν f γ τ - f τ) / g (act γ τ)

theorem mock_packaging (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) (h0 : g τ ≠ 0) :
    vvSlash ![k, 2 - k] ![ν, fun γ => conj (ν γ)] (fun γ => !![1, packPhi k ν f g γ τ; 0, 1])
      (fun τ => ![f τ, g τ]) γ τ = ![f τ, g τ]
```

## Proposition 7.4 (Indecomposability of the extension class)

The extension class of a cocycle with values in a module of functions is trivial exactly when the cocycle is a coboundary `P_γ = p|_k γ - p`. For every real `k` and every cusp form `g` of weight `2-k` this holds for a holomorphic `p` of polynomial growth (`PolyGrowth`, the module of Knopp and Mawi) if and only if `g = 0`; for `k = -n ≤ 0` the same is true with the polynomials of degree at most `n`. `cocycle_mem_module`: the values `P_γ` lie in this module. The last theorem is the statement for the packaging: `f - p` is modular for some such `p` if and only if `g = 0`.

The proof does not use the cited theorems of Eichler, Shimura, Knopp and Mawi. It integrates `∂/∂τ̄` of the sum of `((p+g*) g)|A` over the cosets of `Γ` over the region above the unit arc, by Green's formula.

```lean
-- Splitting.lean
def PolyGrowth (p : ℂ → ℂ) : Prop := ∃ K ρ σ : ℝ, 0 ≤ K ∧ 0 ≤ ρ ∧ 0 ≤ σ ∧
  ∀ τ : ℂ, 0 < τ.im → ‖p τ‖ ≤ K * (‖τ‖ ^ ρ + τ.im ^ (-σ))
```

```lean
-- CocycleModule.lean
theorem cocycle_mem_module [Γ.FiniteIndex] (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    DifferentiableOn ℂ (cocycle k g γ) upperHalfPlaneSet ∧ PolyGrowth (cocycle k g γ)
```

```lean
-- Green.lean
noncomputable def arcMap (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + ((√(1 - p.1 ^ 2) + p.2 : ℝ) : ℂ) * I

noncomputable def arcFactor (x : ℝ) : ℂ := I + ((x / √(1 - x ^ 2) : ℝ) : ℂ)

theorem green_weight_two {S : ℂ → ℂ} (hS : ContDiffOn ℝ 1 S upperHalfPlaneSet)
    (hT : ∀ τ : ℂ, 0 < τ.im → S (τ + 1) = S τ) (hI : ∀ τ : ℂ, 0 < τ.im → S (-1 / τ) = τ ^ 2 * S τ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ∫ s in (0 : ℝ)..R, 2 * dbar S (arcMap (x, s)) =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), arcFactor x * S (arcMap (x, R))
```

```lean
-- CosetSum.lean
noncomputable def slash₂ (H : ℂ → ℂ) (A : SL(2, ℤ)) (τ : ℂ) : ℂ := (den A τ ^ 2)⁻¹ * H (act A τ)

noncomputable def cosetSum (Γ : Subgroup SL(2, ℤ)) [Fintype (SL(2, ℤ) ⧸ Γ)] (H : ℂ → ℂ) (τ : ℂ) :
    ℂ := ∑ q : SL(2, ℤ) ⧸ Γ, slash₂ H (Quotient.out q)⁻¹ τ

theorem cosetSum_act [Fintype (SL(2, ℤ) ⧸ Γ)]
    (hH : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → H (act γ τ) = den γ τ ^ 2 * H τ) (B : SL(2, ℤ)) {τ : ℂ}
    (hτ : 0 < τ.im) : cosetSum Γ H (act B τ) = den B τ ^ 2 * cosetSum Γ H τ

theorem vanishing [Γ.FiniteIndex] (hC : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    (hH : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → H (act γ τ) = den γ τ ^ 2 * H τ) {h : ℂ → ℝ}
    (h0 : ∀ τ : ℂ, 0 < τ.im → 0 ≤ h τ) (hd : ∀ τ : ℂ, 0 < τ.im → dbar H τ = -(I / 2) * h τ)
    (hlim : ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ R₀ : ℝ, ∀ x ∈ Icc (-(1 / 2)) (1 / 2 : ℝ), ∀ s, R₀ ≤ s →
      ‖slash₂ H A (arcMap (x, s))‖ ≤ ε) (q : SL(2, ℤ) ⧸ Γ) {x s : ℝ}
    (hx : x ∈ Ioo (-(1 / 2)) (1 / 2 : ℝ)) (hs : 0 < s) :
    h (act (Quotient.out q)⁻¹ (arcMap (x, s))) = 0
```

```lean
-- Splitting.lean
theorem IsMock.shadow_eq_zero [Γ.FiniteIndex] (hf : IsMock k ν Γ p g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) (hp : PolyGrowth p) :
    ∀ τ : ℂ, 0 < τ.im → g τ = 0

theorem extension_trivial_iff [Γ.FiniteIndex]
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∃ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet ∧ PolyGrowth p ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = slash k ν p γ τ - p τ) ↔
    ∀ τ : ℂ, 0 < τ.im → g τ = 0

theorem extension_trivial_iff_polynomial [Γ.FiniteIndex] {n : ℕ} (hk : k = -n)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∀ γ ∈ Γ, ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
      ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = P.eval τ) ∧
    ((∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      cocycle k g γ τ = slash k ν (fun w => P.eval w) γ τ - P.eval τ) ↔
      ∀ τ : ℂ, 0 < τ.im → g τ = 0)

theorem packaging_decomposable_iff [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∃ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet ∧ PolyGrowth p ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → slash k ν (fun w => f w - p w) γ τ = f τ - p τ) ↔
    ∀ τ : ℂ, 0 < τ.im → g τ = 0
```

## Definition 7.5 and Theorem 7.6 (Bisection space)

The bisection function is the sum of the two completions, and it is a harmonic Maass form on `Γ₀(lcm(N_A, N_B))`. The two forms have the same multiplier, each shadow is a cusp form or `k > 1`, and the holomorphic parts have at most linear exponential growth at the cusps.

```lean
-- HarmonicMaass.lean
noncomputable def bisection (k : ℝ) (fA gA fB gB : ℂ → ℂ) (τ : ℂ) : ℂ :=
  fA τ + fB τ + ck k * rayInt (fun z =>
    (conj (gA (-conj z)) + conj (gB (-conj z))) * (z + τ) ^ (-(k : ℂ))) (-conj τ)

theorem bisection_eq_add {fA gA fB gB : ℂ → ℂ} (hA : ShadowDecay k gA) (hB : ShadowDecay k gB)
    {τ : ℂ} (hτ : 0 < τ.im) :
    bisection k fA gA fB gB τ = completion k fA gA τ + completion k fB gB τ

theorem Gamma0_inf (M N : ℕ) : CongruenceSubgroup.Gamma0 M ⊓ CongruenceSubgroup.Gamma0 N =
    CongruenceSubgroup.Gamma0 (Nat.lcm M N)

theorem bisection_isHarmonicMaass {NA NB : ℕ} [NeZero NA] [NeZero NB] {fA gA fB gB : ℂ → ℂ}
    (hA : IsMock k ν (CongruenceSubgroup.Gamma0 NA) fA gA)
    (hB : IsMock k ν (CongruenceSubgroup.Gamma0 NB) fB gB)
    (hcA : IsCuspForm (2 - k) (fun γ => conj (ν γ)) (CongruenceSubgroup.Gamma0 NA) gA ∨ 1 < k)
    (hcB : IsCuspForm (2 - k) (fun γ => conj (ν γ)) (CongruenceSubgroup.Gamma0 NB) gB ∨ 1 < k)
    (hgA : StripGrowth k fA) (hgB : StripGrowth k fB) :
    IsHarmonicMaass k ν (CongruenceSubgroup.Gamma0 (Nat.lcm NA NB)) (bisection k fA gA fB gB)
```

## Proposition 8.2 (Sum over the heads) and equation (33)

A head of rate `t` with the profile `φ` gives the distance `δ` the weight `t φ(tδ)`. `head_mass`: the factor `t` keeps the total weight of the head. `head_sum`: if the heads are spread over the rates by `t^{k-2} dt`, their sum is `δ^{-k} ∫ u^{k-1} φ(u) du`. The Lean statement holds for every function `φ`; where the integral does not converge, both sides are zero by the convention of Mathlib. `head_sum_one` is the case `k = 1`, `1/δ` for every profile of mass one. `head_sum_exp`: exponential heads with the cutoff `e^{-tδ₀}` give `Γ(k)(δ+δ₀)^{-k}`. `head_sum_range`, not in the paper, is the sum for `k = 1` if the rates lie between `a` and `b`.

```lean
-- HeadSum.lean
theorem head_mass (φ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ δ in Ioi (0 : ℝ), t * φ (t * δ) = ∫ u in Ioi (0 : ℝ), φ u

theorem head_sum (φ : ℝ → ℝ) (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (0 : ℝ), t * φ (t * δ) * t ^ (k - 2) = δ ^ (-k) * ∫ u in Ioi (0 : ℝ), u ^ (k - 1) * φ u

theorem head_sum_one (φ : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (0 : ℝ), t * φ (t * δ) * t⁻¹ = (∫ u in Ioi (0 : ℝ), φ u) / δ

theorem head_sum_exp {k δ δ₀ : ℝ} (hk : 0 < k) (h : 0 < δ + δ₀) :
    ∫ t in Ioi (0 : ℝ), t * exp (-(t * δ)) * (exp (-(t * δ₀)) * t ^ (k - 2)) = Gamma k * (δ + δ₀) ^ (-k)

theorem head_sum_range {a b δ : ℝ} (hδ : δ ≠ 0) :
    ∫ t in a..b, exp (-(t * δ)) = (exp (-(a * δ)) - exp (-(b * δ))) / δ
```

## Proposition 8.3 (Null baseline) and equation (34)

`closureResidual` is `η = ‖(I-Π)[R_S,R_T]‖/‖[R_S,R_T]‖` in the Frobenius norm, `Π` the projection onto `span {R_S, R_T, R_ST}`. For independent matrices with independent centred Gaussian entries and `R_ST = P_S P_T - I`, `η → 1/√2` in probability as `d → ∞`. The bound for a fixed `d` holds for all entries with a finite fourth moment. If the commutator lies in the span, `η = 0`, and conversely. Equation (35) belongs to Hypothesis 8.4 and is not formalized.

```lean
-- NullBaseline.lean
noncomputable def fro : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def closureResidual (RS RT RST : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let c := fro (RS * RT - RT * RS)
  ‖c - (Submodule.span ℝ {fro RS, fro RT, fro RST}).starProjection c‖ / ‖c‖
```

```lean
-- RandomMatrix.lean
structure Standardized (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  mean : ∫ t, t ∂ν = 0
  var : ∫ t, t ^ 2 ∂ν = 1
  fourth : Integrable (fun t => t ^ 4) ν

noncomputable abbrev iidLaw (ν : Measure ℝ) (P : Type*) [Fintype P] : Measure (P → ℝ) :=
  Measure.pi fun _ => ν

-- assumes hν : Standardized ν
theorem linear_form (m : P → ℝ) :
    Integrable (fun x => (∑ p, m p * x p) ^ 2) (iidLaw ν P) ∧
      ∫ x, (∑ p, m p * x p) ^ 2 ∂(iidLaw ν P) = ∑ p, m p ^ 2

-- assumes hν : Standardized ν
theorem quadratic_form (M : P → P → ℝ) :
    Integrable (fun x => (∑ p, ∑ q, M p q * (x p * x q) - ∑ p, M p p) ^ 2) (iidLaw ν P) ∧
      ∫ x, (∑ p, ∑ q, M p q * (x p * x q) - ∑ p, M p p) ^ 2 ∂(iidLaw ν P) ≤
        2 * (∫ t, t ^ 4 ∂ν + 1) * ∑ p, ∑ q, M p q ^ 2

-- assumes hν : Standardized ν
theorem norm_moments :
    (Integrable (fun x : P → ℝ => ∑ p, x p ^ 2) (iidLaw ν P) ∧
      ∫ x : P → ℝ, ∑ p, x p ^ 2 ∂(iidLaw ν P) = Fintype.card P) ∧
    Integrable (fun x : P → ℝ => (∑ p, x p ^ 2) ^ 2) (iidLaw ν P) ∧
      ∫ x : P → ℝ, (∑ p, x p ^ 2) ^ 2 ∂(iidLaw ν P) ≤
        (4 * (∫ t, t ^ 4 ∂ν + 1) + 2) * (Fintype.card P : ℝ) ^ 2
```

```lean
-- NullBaseline.lean
theorem closureResidual_eq_zero {RS RT RST : Matrix (Fin d) (Fin d) ℝ}
    (h : RS * RT - RT * RS ∈ Submodule.span ℝ {RS, RT, RST}) : closureResidual RS RT RST = 0

theorem mem_span_of_closureResidual_eq_zero {RS RT RST : Matrix (Fin d) (Fin d) ℝ}
    (h0 : RS * RT - RT * RS ≠ 0) (h : closureResidual RS RT RST = 0) :
    RS * RT - RT * RS ∈ Submodule.span ℝ {RS, RT, RST}

theorem null_baseline_bound (hν : Standardized ν) (hd : 0 < d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 20) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    pairLaw ν d {z | 12 * δ < |closureResidual (s • mat z.1) (t • mat z.2)
      ((1 + s • mat z.1) * (1 + t • mat z.2) - 1) - 1 / √2|} ≤ 11 * nullBound ν d δ

theorem null_baseline {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)] {P : ∀ d, Measure (Ω d)}
    [∀ d, IsProbabilityMeasure (P d)] {RS RT : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ}
    {v w : ℕ → NNReal} (hv : ∀ d, v d ≠ 0) (hw : ∀ d, w d ≠ 0)
    (hS : ∀ d i j, HasLaw (fun ω => RS d ω i j) (gaussianReal 0 (v d)) (P d))
    (hT : ∀ d i j, HasLaw (fun ω => RT d ω i j) (gaussianReal 0 (w d)) (P d))
    (hind : ∀ d, iIndepFun (fun (u : (Fin d × Fin d) ⊕ (Fin d × Fin d)) ω =>
      Sum.elim (fun p => RS d ω p.1 p.2) (fun p => RT d ω p.1 p.2) u) (P d))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d => P d {ω | ε ≤ |closureResidual (RS d ω) (RT d ω)
      ((1 + RS d ω) * (1 + RT d ω) - 1) - 1 / √2|}) atTop (𝓝 0)
```

## Lemmas A.1, B.1, B.2 and B.3

The bounds for the derivatives of the integrand. `AxisBound g ε Y B` says that `g` and its first two derivatives on the axis are at most `B_j e^{-2πt}` on `[ε, Y]`. `qBound` is the series `B_j = Σ_n |b_n| (2πn)^j e^{-2π(n-1)ε}` of the paper; it converges, and it has this property (`IsQSeries.bound`). The coefficients of a cusp form of real weight `w` satisfy Hecke's bound `|b_n|² ≤ C n^w` (`IsCuspForm.coeff_sq_le`), and if `|b_n| ≤ A n^m`, then `B_j ≤ A (2π)^j (m+j)! (1 + 1/(2πε))^{m+j+1}` (`qBound_le`); this is Step 5 of the proof of Lemma 5.5. Lemmas A.1, B.1 and B.2 are proved for `k ≥ 0`. For `k < 0` their right sides can be negative (`integrand_bounds_fail`, with constants `B_j` that satisfy `AxisBound`). The display of Lemma B.3 is `differentiated_trapezoid`, for every real `k`, and `differentiated_trapezoid_explicit` puts in the bounds of Lemma B.2. `recOp_eq` is the relation `L_k R = -y² R'' - k y R'`. The `j`-th derivative of the residual `R` is `c_k` times the trapezoidal sum of `∂_y^j F` minus its integral over `(0, ∞)` (`iteratedDeriv_shadowResidual`), and `differentiated_residual` bounds that difference, with the parts of the integral outside `[ε, Y]`.

```lean
-- Axis.lean
noncomputable def qBound (b : ℕ → ℂ) (ε : ℝ) (j : ℕ) : ℝ :=
  ∑' n : ℕ, ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * n * ε))

theorem IsQSeries.bound {b : ℕ → ℂ} {g : ℂ → ℂ} (h : IsQSeries b g) {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    Summable (fun n : ℕ =>
      ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * n * ε))) ∧
    ∀ t : ℝ, ε ≤ t →
      ‖_root_.iteratedDeriv j g (t * I)‖ ≤ qBound b ε j * Real.exp (-(2 * Real.pi * t))
```

```lean
-- Integrand.lean
def AxisBound (g : ℂ → ℂ) (ε Y : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ j ≤ 2, ∀ t ∈ Icc ε Y, ‖iteratedDeriv j g (t * I)‖ ≤ B j * Real.exp (-(2 * Real.pi * t))

theorem second_derivative_bound {k : ℝ} (hk : 0 ≤ k) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {ε Y : ℝ} {B : ℕ → ℝ} (h : AxisBound g ε Y B)
    (hε : 0 < ε) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc ε Y) :
    ‖iteratedDeriv 2 (eF k k g y) t‖ ≤
      (B 2 + 2 * k * B 1 * (ε + y)⁻¹ + k * (k + 1) * B 0 * (ε + y)⁻¹ ^ 2) /
        (ε + y) ^ k * Real.exp (-(2 * Real.pi * ε))

theorem iteratedDeriv_eF_y (k : ℝ) (g : ℂ → ℂ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv j (fun y => eF k k g y t) y = yCoeff k j * eF k (k + j) g y t

theorem differentiated_integrand_bounds {k : ℝ} (hk : 0 ≤ k) {g : ℂ → ℂ} {ε Y : ℝ} {B : ℕ → ℝ}
    (h : AxisBound g ε Y B) (hε : 0 < ε) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc ε Y) :
    ‖deriv (fun y => eF k k g y t) y‖ ≤
        k * (ε + y) ^ (-k - 1) * B 0 * Real.exp (-(2 * Real.pi * ε)) ∧
      ‖iteratedDeriv 2 (fun y => eF k k g y t) y‖ ≤
        k * (k + 1) * (ε + y) ^ (-k - 2) * B 0 * Real.exp (-(2 * Real.pi * ε))

theorem mixed_partial_bounds {k : ℝ} (hk : 0 ≤ k) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {ε Y : ℝ} {B : ℕ → ℝ} (h : AxisBound g ε Y B)
    (hε : 0 < ε) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc ε Y) :
    ‖iteratedDeriv 2 (fun t => eF k k g y t) t‖ ≤
        (B 2 + 2 * k * B 1 * (ε + y)⁻¹ + k * (k + 1) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ k * Real.exp (-(2 * Real.pi * ε)) ∧
      ‖iteratedDeriv 2 (fun t => deriv (fun y => eF k k g y t) y) t‖ ≤
        k * (B 2 + 2 * (k + 1) * B 1 * (ε + y)⁻¹ + (k + 1) * (k + 2) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ (k + 1) * Real.exp (-(2 * Real.pi * ε)) ∧
      ‖iteratedDeriv 2 (fun t => iteratedDeriv 2 (fun y => eF k k g y t) y) t‖ ≤
        k * (k + 1) *
          (B 2 + 2 * (k + 2) * B 1 * (ε + y)⁻¹ + (k + 2) * (k + 3) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ (k + 2) * Real.exp (-(2 * Real.pi * ε))

theorem integrand_bounds_fail {k : ℝ} (hk : k < 0) {ε Y y : ℝ} (hε : 0 < ε) (hy : 0 < y) :
    (∃ B : ℕ → ℝ, AxisBound 0 ε Y B ∧
      (B 2 + 2 * k * B 1 * (ε + y)⁻¹ + k * (k + 1) * B 0 * (ε + y)⁻¹ ^ 2) / (ε + y) ^ k *
        Real.exp (-(2 * Real.pi * ε)) < ‖iteratedDeriv 2 (eF k k 0 y) ε‖) ∧
    (∀ (g : ℂ → ℂ) (B : ℕ → ℝ) (t : ℝ), 0 < B 0 →
      k * (ε + y) ^ (-k - 1) * B 0 * Real.exp (-(2 * Real.pi * ε)) <
        ‖deriv (fun y => eF k k g y t) y‖) ∧
    ∃ B : ℕ → ℝ, AxisBound 0 ε Y B ∧
      k * (B 2 + 2 * (k + 1) * B 1 * (ε + y)⁻¹ + (k + 1) * (k + 2) * B 0 * (ε + y)⁻¹ ^ 2) /
        (ε + y) ^ (k + 1) * Real.exp (-(2 * Real.pi * ε)) <
          ‖iteratedDeriv 2 (fun t => deriv (fun y => eF k k 0 y t) y) ε‖

theorem differentiated_trapezoid (k : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (j : ℕ) {ε Y δ ζ : ℝ} (hε : 0 < ε) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) {y : ℝ}
    (hy : 0 < y)
    (hζ : ∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (fun t => iteratedDeriv j (fun y => eF k k g y t) y) t‖
      ≤ ζ) :
    ‖trapSum M r (fun t => iteratedDeriv j (fun y => eF k k g y t) y) -
      ∫ t in ε..Y, iteratedDeriv j (fun y => eF k k g y t) y‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2
```

```lean
-- HeckeBound.lean
lemma IsCuspForm.exists_bound_real [Γ.FiniteIndex] (hf : IsCuspForm w ν Γ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SL(2, ℤ)) (z : ℂ), 0 < z.im →
      ‖atCusp w f A z‖ ^ 2 * z.im ^ w ≤ C

theorem IsCuspForm.coeff_sq_le [Γ.FiniteIndex] (hf : IsCuspForm w ν Γ f) (h : IsQSeries b f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖b n‖ ^ 2 ≤ C * ((n + 1 : ℕ) : ℝ) ^ w

theorem IsCuspForm.coeff_le [Γ.FiniteIndex] (hf : IsCuspForm w ν Γ f) (h : IsQSeries b f) {m : ℕ}
    (hm : w ≤ 2 * m) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ‖b n‖ ≤ A * ((n + 1 : ℕ) : ℝ) ^ m

theorem qBound_le {A : ℝ} {m : ℕ} (hb : ∀ n : ℕ, ‖b n‖ ≤ A * ((n + 1 : ℕ) : ℝ) ^ m) {ε : ℝ}
    (hε : 0 < ε) (j : ℕ) : qBound b ε j ≤
      A * (2 * Real.pi) ^ j * (m + j)! * (1 + 1 / (2 * Real.pi * ε)) ^ (m + j + 1)
```

```lean
-- DifferentiatedResidual.lean
theorem recOp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℝ) {R' : ℝ → E} {R'' : E} {y : ℝ} (hy : 0 < y)
    (h : HasDerivAt R' R'' y) : recOp k R' y = -(y ^ 2 • R'') - (k * y) • R' y

theorem iteratedDeriv_shadowResidual (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ i ≤ M, 0 ≤ r i) (j : ℕ) {y : ℝ}
    (hy : 0 < y) : iteratedDeriv j (shadowResidual k g M r) y =
      ck k * (trapSum M r (fun t => iteratedDeriv j (fun y => eF k k g y t) y) -
        ∫ t in Ioi 0, iteratedDeriv j (fun y => eF k k g y t) y)

theorem recOp_shadowResidual_derivs (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C)
    (h : AxisDecay k N g C) {M : ℕ} {r : ℕ → ℝ} (hr : ∀ i ≤ M, 0 ≤ r i) {y : ℝ} (hy : 0 < y) :
    recOp k (deriv (shadowResidual k g M r)) y =
      -(y ^ 2 • iteratedDeriv 2 (shadowResidual k g M r) y) -
        (k * y) • deriv (shadowResidual k g M r) y

theorem differentiated_residual (hk : 0 ≤ k) (hN : 0 < N)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : 0 ≤ C) (h : AxisDecay k N g C) (j : ℕ)
    {y : ℝ} (hy : 0 < y) {ε Y δ ζ : ℝ} (hε : 0 < ε) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ)
    (hζ : ∀ t ∈ Icc ε Y, ‖iteratedDeriv 2 (fun t => iteratedDeriv j (fun y => eF k k g y t) y) t‖
      ≤ ζ) :
    ‖trapSum M r (fun t => iteratedDeriv j (fun y => eF k k g y t) y) -
      ∫ t in Ioi 0, iteratedDeriv j (fun y => eF k k g y t) y‖ ≤ (Y - ε) / 12 * ζ * δ ^ 2 +
        |yCoeff k j| * (C * y ^ (-(k + j)) * (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * Y)) +
          C * y ^ (-(j : ℝ)) * (N / (2 * Real.pi)) * Real.exp (-(2 * Real.pi / (N * ε))))

theorem differentiated_trapezoid_explicit (hk : 0 ≤ k)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {ε Y δ : ℝ} {B : ℕ → ℝ} (h : AxisBound g ε Y B)
    (hε : 0 < ε) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) {y : ℝ} (hy : 0 < y) :
    ‖trapSum M r (fun t => deriv (fun y => eF k k g y t) y) -
      ∫ t in ε..Y, deriv (fun y => eF k k g y t) y‖ ≤ (Y - ε) / 12 *
        (k * (B 2 + 2 * (k + 1) * B 1 * (ε + y)⁻¹ + (k + 1) * (k + 2) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ (k + 1) * Real.exp (-(2 * Real.pi * ε))) * δ ^ 2 ∧
    ‖trapSum M r (fun t => iteratedDeriv 2 (fun y => eF k k g y t) y) -
      ∫ t in ε..Y, iteratedDeriv 2 (fun y => eF k k g y t) y‖ ≤ (Y - ε) / 12 *
        (k * (k + 1) *
          (B 2 + 2 * (k + 2) * B 1 * (ε + y)⁻¹ + (k + 2) * (k + 3) * B 0 * (ε + y)⁻¹ ^ 2) /
          (ε + y) ^ (k + 2) * Real.exp (-(2 * Real.pi * ε))) * δ ^ 2
```

## Appendix C.1: total positivity and the counting law

The determinants of the kernel, their formula, the determinants of the eigenfunctions, and `#{n : σ_n(L) ≥ λ} ~ ξ_λ L/π`.

```lean
-- Fidelity.lean
theorem kernel_det_pos (hk : 0 < k) {m : ℕ} :
    (∀ x z : Fin m → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < z i) → StrictMono x → StrictMono z →
        0 < (Matrix.of fun i j => (x i + z j) ^ (-k)).det) ∧
      ∀ t s : Fin m → ℝ, StrictMono t → StrictMono s →
        0 < (Matrix.of fun i j => (2 * Real.cosh ((t i - s j) / 2)) ^ (-k)).det

theorem kernel_det_formula (hk : 0 < k) {m : ℕ} :
    (∀ x z : Fin m → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < z i) →
        (Matrix.of fun i j => (x i + z j) ^ (-k)).det = (Real.Gamma k ^ m)⁻¹ *
          ∫ u : Fin m → ℝ in {u | (∀ l, 0 < u l) ∧ StrictMono u},
            (Matrix.of fun i l => Real.exp (-(x i * u l))).det *
              (Matrix.of fun j l => Real.exp (-(z j * u l))).det * ∏ l, u l ^ (k - 1)) ∧
      ∀ x u : Fin m → ℝ, StrictMono x → StrictMono u →
        0 < (-1) ^ (m * (m - 1) / 2) * (Matrix.of fun i l => Real.exp (-(x i * u l))).det

theorem eigenfunction_det_pos (hk : 0 < k) (hab : a < b) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Icc a b) →
        0 < (Matrix.of fun i j : Fin n => e i * psiFun k 0 a b i (t j)).det

theorem counting_law (hk : 0 < k) :
    (∀ lam ξ : ℝ, 0 < lam → 0 < ξ → symb k ξ = lam →
        (fun L : ℝ => ({n | lam ≤ sigma k 0 0 L n}.ncard : ℝ) - ξ / Real.pi * L)
          =o[atTop] fun L => L) ∧
      ∀ (n : ℕ → ℕ) (L : ℕ → ℝ) (x : ℝ), Tendsto L atTop atTop →
        Tendsto (fun i => n i / L i) atTop (𝓝 x) →
        Tendsto (fun i => sigma k 0 0 (L i) (n i)) atTop (𝓝 (symb k (Real.pi * x)))
```

## Appendix C.2: the cosine modes

The formula for the Rayleigh quotients of the cosines, `σ̄(χ_1) < σ̄(χ_0)` on every interval, and the reversal: for every `k > 0` and `λ > 0`, `F(χ_2) < F(χ_3)` on all sufficiently short intervals.

```lean
-- CosineModes.lean
noncomputable def rayleighCos (k a L : ℝ) (n : ℕ) : ℝ :=
  (∫ t in a..a + L, ∫ s in a..a + L, (2 * Real.cosh ((t - s) / 2)) ^ (-k) *
    Real.cos (n * Real.pi * (t - a) / L) * Real.cos (n * Real.pi * (s - a) / L)) /
    ∫ t in a..a + L, Real.cos (n * Real.pi * (t - a) / L) ^ 2

theorem fold_square (hL : 0 ≤ L) {K f : ℝ → ℝ} (hK : Continuous K) (hKe : ∀ u, K (-u) = K u)
    (hf : Continuous f) : ∫ t in 0..L, ∫ s in 0..L, K (t - s) * f t * f s =
      2 * ∫ u in 0..L, K u * ∫ t in u..L, f t * f (t - u)

theorem rayleighCos_zero (k a : ℝ) (hL : 0 < L) : rayleighCos k a L 0 =
    2 / L * ∫ u in 0..L, (2 * Real.cosh (u / 2)) ^ (-k) * (L - u)

theorem rayleighCos_formula (k a : ℝ) (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) : rayleighCos k a L n =
    2 / L * ∫ u in 0..L, (2 * Real.cosh (u / 2)) ^ (-k) *
      ((L - u) * Real.cos (n * Real.pi * u / L) -
        L / (n * Real.pi) * Real.sin (n * Real.pi * u / L))

theorem fejer_pos {u : ℝ} (hu : u ∈ Ioo 0 L) :
    0 < (L - u) * (1 - Real.cos (Real.pi * u / L)) + L / Real.pi * Real.sin (Real.pi * u / L)

theorem rayleighCos_one_lt_zero (k a : ℝ) (hL : 0 < L) :
    rayleighCos k a L 0 - rayleighCos k a L 1 =
      2 / L * ∫ u in 0..L, (2 * Real.cosh (u / 2)) ^ (-k) *
        ((L - u) * (1 - Real.cos (Real.pi * u / L)) + L / Real.pi * Real.sin (Real.pi * u / L)) ∧
    rayleighCos k a L 1 < rayleighCos k a L 0
```

```lean
-- CosineOrder.lean
theorem short_interval (hk : 0 ≤ k) (hL : 0 < L) (hL1 : L ≤ 1) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (h1 : ∀ t, |χ t| ≤ 1) (h0 : ∫ t in 0..L, χ t = 0) :
    |(∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * χ t * χ s) -
        2 ^ (-k) * (k / 4) * (∫ t in 0..L, t * χ t) ^ 2| ≤ (k + k ^ 2) * L ^ 6 ∧
      ∫ t in 0..L, (∫ s in 0..L, ptFun k (t - s) * χ s) ^ 2 ≤ (2 * k + k ^ 2) ^ 2 * L ^ 7

noncomputable def cosMode (a L : ℝ) (n : ℕ) (t : ℝ) : ℝ := Real.cos (n * Real.pi * (t - a) / L)

theorem cosine_order_reversed (hk : 0 < k) (hl : 0 < lam) :
    ∃ L₀ > 0, ∀ (a L : ℝ) (hL : 0 < L), L < L₀ →
      fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL) (continuous_cosMode a L 2)) <
        fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
          (continuous_cosMode a L 3))
```

## Appendix C.3: the first eigenvalues

For `k = 3/2`, `ε = 0.01`, `Y = 1` the first three positive eigenvalues of `L_k` are `0.528`, `1.924` and `4.251`, up to `0.0005`. The overlaps are not formalized. The table of fidelities is proved in the library `KernelCertificates`
(`table_one`, `table_one_log`).

```lean
-- SpectralValues.lean
theorem spectral_values : |lam (3 / 2) (log (1 / 0.01)) 1 - 0.528| < 0.0005 ∧
    |lam (3 / 2) (log (1 / 0.01)) 2 - 1.924| < 0.0005 ∧
    |lam (3 / 2) (log (1 / 0.01)) 3 - 4.251| < 0.0005
```

## Proposition D.1 (Density of the forms `η(24tτ)`)

For `t ≥ 1` the function `η(24tτ)` is a cusp form of weight `1/2` for `Γ₀(24t)`, with a multiplier of modulus one. The span of the functions `y ↦ η(24tiy)`, `t = 1, 2, …`, is dense in the continuous functions on `[ε, Y]`, and in `L²(y^{k-2} dy)`. Every finite combination of these functions is a cusp form of weight `1/2` for some subgroup of finite index of `SL(2,ℤ)` (`eta_combination_isCuspForm`). The paper says that it lies in `S_{1/2}(Γ₁(M))`; neither the group nor the multiplier is computed.

```lean
-- EtaCusp.lean
def EtaLaw (γ : SL(2, ℤ)) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ τ : ℂ, 0 < τ.im → eta (act γ τ) = u * den γ τ ^ ((1 / 2 : ℝ) : ℂ) * eta τ

theorem etaLaw (γ : SL(2, ℤ)) : EtaLaw γ

theorem eta_isCuspForm {N : ℕ} (hN : 0 < N) : ∃ ν : SL(2, ℤ) → ℂ,
    IsCuspForm (1 / 2) ν (CongruenceSubgroup.Gamma0 N) (fun τ => eta (N * τ))

theorem eta_24_isCuspForm (t : ℕ+) : ∃ ν : SL(2, ℤ) → ℂ,
    IsCuspForm (1 / 2) ν (CongruenceSubgroup.Gamma0 (24 * t)) (fun τ => eta (24 * t * τ))
```

```lean
-- EtaCombination.lean
theorem eta_combination_isCuspForm (S : Finset ℕ) (hS : ∀ t ∈ S, t ≠ 0) (c : ℕ → ℂ) :
    ∃ (Γ : Subgroup SL(2, ℤ)) (ν : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
      IsCuspForm (1 / 2) ν Γ (fun τ => ∑ t ∈ S, c t * eta (24 * t * τ))

theorem eta_sub_isCuspForm (c : ℂ) : ∃ (Γ : Subgroup SL(2, ℤ)) (ν : SL(2, ℤ) → ℂ),
    Γ.FiniteIndex ∧ IsCuspForm (1 / 2) ν Γ (fun τ => eta (24 * τ) - c * eta (48 * τ))
```

```lean
-- EtaDense.lean
noncomputable def etaAxis (t : ℕ) (y : ℝ) : ℝ :=
  (ModularForm.eta (24 * t * (Complex.I * y))).re

theorem etaAxis_spec {t : ℕ} (ht : t ≠ 0) {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => ((k.negOnePow : ℤ) : ℝ) *
        Real.exp (-2 * Real.pi * y) ^ (t * (6 * k - 1).natAbs ^ 2)) (etaAxis t y) ∧
      (etaAxis t y : ℂ) = ModularForm.eta (24 * t * (Complex.I * y))

theorem eta_dense (hε : 0 < ε) (Y : ℝ) :
    (Submodule.span ℝ (range (etaMode hε Y))).topologicalClosure = ⊤

theorem eta_dense_L2 (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    ∃ E : ℕ+ → Lp ℝ 2 (EichlerKernel.measK k ε Y),
      (∀ t, E t =ᵐ[EichlerKernel.measK k ε Y] etaAxis t) ∧
        (Submodule.span ℝ (range E)).topologicalClosure = ⊤
```

