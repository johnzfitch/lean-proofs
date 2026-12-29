/-
"The Shadow Line", Lemma 3.1, the first sentence: the orbits of codimension one of the closed
subgroups of `AN` form a one-parameter family. This is Berndt's classification for the solvable
model of `ℂHⁿ`, `n = m + 2`.

Let `H` be a closed subgroup of `AN` and `𝔥` its Lie algebra, the vectors `X` with `exp(sX) ∈ H`
for all `s`. It is a subspace that is closed under the bracket (`lieAlg`, `lieAlg_br`). If it has
codimension one, it contains the centre of `𝔫`, since otherwise the bracket of two of its elements
is a central element outside it. So it is the kernel of a functional `f₀ a + Re⟨w, x⟩`
(`subalgebra_codimOne`). For `w = 0` the connected group with this Lie algebra is the Heisenberg
group, whose orbits are the horospheres centred at `p_∞`. For `w ≠ 0` it is the group `eqd ξ q`
with the equation `Re⟨ξ, β⟩ = q(e^τ - 1)`, and its orbits are congruent to the hypersurfaces `M_r`,
`r ≥ 0` (`eqd_orbit`).
-/
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import ShadowLine.SolvableGroup
import ShadowLine.ReebFlow

namespace ShadowLine

open Complex ComplexConjugate Filter Topology Module

variable {m : ℕ}

/-! ### The Lie algebra and the exponential map -/

/-- The function `(e^a - 1)/a`, with the value 1 at `a = 0`. -/
noncomputable def phiE (a : ℝ) : ℝ := dslope Real.exp 0 a

lemma mul_phiE (a : ℝ) : a * phiE a = Real.exp a - 1 := by
  have := sub_smul_dslope Real.exp 0 a
  rwa [sub_zero, smul_eq_mul, Real.exp_zero] at this

lemma phiE_zero : phiE 0 = 1 := by rw [phiE, dslope_same]; simp

lemma phiE_pos (a : ℝ) : 0 < phiE a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have h1 := mul_phiE a
    have h2 := Real.exp_lt_one_iff.2 h
    by_contra h3
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le (not_lt.1 h3)]
  · rw [phiE_zero]; exact one_pos
  · have h1 := mul_phiE a
    have h2 := Real.one_lt_exp_iff.2 h
    exact pos_of_mul_pos_right (by rw [h1]; linarith) h.le

lemma phiE_two (a : ℝ) : 2 * phiE (2 * a) = phiE a * (Real.exp a + 1) := by
  by_cases h : a = 0
  · subst h; rw [mul_zero, phiE_zero, Real.exp_zero]; norm_num
  · have h1 := mul_phiE (2 * a)
    have h2 := mul_phiE a
    have h3 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [two_mul, Real.exp_add]
    apply mul_left_cancel₀ h
    linear_combination h1 - (Real.exp a + 1) * h2 + h3

lemma continuous_phiE : Continuous phiE := continuous_iff_continuousAt.2 fun a => by
  by_cases h : a = 0
  · subst h; exact continuousAt_dslope_same.2 Real.differentiableAt_exp
  · exact (continuousAt_dslope_of_ne h).2 Real.continuous_exp.continuousAt

/-- The Lie algebra of `AN`, as a real vector space: `(a, x, c)` in `𝔞 ⊕ 𝔳 ⊕ 𝔷`. -/
abbrev LAN (m : ℕ) : Type := ℝ × (Fin (m + 1) → ℂ) × ℝ

/-- The dimension of `AN` is `2n = 2m + 4`. -/
theorem finrank_LAN : finrank ℝ (LAN m) = 2 * (m + 2) := by
  rw [finrank_prod, finrank_prod, finrank_self, finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- The exponential map of `AN`. -/
noncomputable def anExp (X : LAN m) : AN m :=
  ⟨X.1, (phiE X.1 : ℂ) • X.2.1, phiE (2 * X.1) * X.2.2⟩

lemma phiE_add (a s t : ℝ) : phiE ((s + t) * a) * (s + t) =
    Real.exp (s * a) * (phiE (t * a) * t) + phiE (s * a) * s := by
  by_cases h : a = 0
  · subst h; simp only [mul_zero, phiE_zero, Real.exp_zero]; ring
  · have h1 := mul_phiE ((s + t) * a)
    have h2 := mul_phiE (s * a)
    have h3 := mul_phiE (t * a)
    rw [add_mul, Real.exp_add] at h1
    apply mul_left_cancel₀ h
    rw [add_mul]
    linear_combination h1 - h2 - Real.exp (s * a) * h3

/-- The curves `s ↦ exp(sX)` are one-parameter groups. -/
theorem anExp_add (X : LAN m) (s t : ℝ) :
    anExp ((s + t) • X) = anExp (s • X) * anExp (t • X) := by
  obtain ⟨a, x, c⟩ := X
  simp only [anExp, AN.mul_def, Prod.smul_mk, smul_eq_mul]
  refine AN.ext (add_mul _ _ _) ?_ ?_
  · change ((phiE ((s + t) * a) : ℝ) : ℂ) • (s + t) • x =
      ((Real.exp (s * a) : ℝ) : ℂ) • ((phiE (t * a) : ℝ) : ℂ) • t • x +
        ((phiE (s * a) : ℝ) : ℂ) • s • x
    simp only [← Complex.coe_smul, smul_smul, ← ofReal_mul, ← add_smul, ← ofReal_add]
    rw [phiE_add]
  · change phiE (2 * ((s + t) * a)) * ((s + t) * c) = Real.exp (s * a) ^ 2 *
      (phiE (2 * (t * a)) * (t * c)) + phiE (2 * (s * a)) * (s * c) + _
    have h1 := phiE_add (2 * a) s t
    have h2 : Real.exp (s * (2 * a)) = Real.exp (s * a) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : (hip ((phiE (s * a) : ℂ) • s • x)
        ((Real.exp (s * a) : ℂ) • (phiE (t * a) : ℂ) • t • x)).im = 0 := by
      simp only [← Complex.coe_smul, hip_smul_left, hip_smul_right, conj_ofReal, hip_self,
        ← ofReal_mul, ofReal_im]
    rw [h3, show 2 * ((s + t) * a) = (s + t) * (2 * a) by ring,
      show 2 * (t * a) = t * (2 * a) by ring, show 2 * (s * a) = s * (2 * a) by ring]
    rw [h2] at h1
    linear_combination c * h1

/-- The adjoint representation of `AN`. -/
noncomputable def adAN (g : AN m) (X : LAN m) : LAN m :=
  (X.1, (Real.exp g.τ : ℂ) • X.2.1 - (X.1 : ℂ) • g.β,
    Real.exp g.τ ^ 2 * X.2.2 - 2 * X.1 * g.b + 2 * Real.exp g.τ * (hip g.β X.2.1).im)

/-- `g exp(X) g⁻¹ = exp(Ad(g)X)`. -/
theorem conj_anExp (g : AN m) (X : LAN m) : g * anExp X * g⁻¹ = anExp (adAN g X) := by
  obtain ⟨τ, β, b⟩ := g
  obtain ⟨a, x, c⟩ := X
  rw [mul_inv_eq_iff_eq_mul]
  simp only [anExp, adAN, AN.mul_def]
  have h1 := mul_phiE a
  have h2 := mul_phiE (2 * a)
  have h3 := phiE_two a
  have h4 : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  refine AN.ext (add_comm _ _) ?_ ?_
  · change (Real.exp τ : ℂ) • (phiE a : ℂ) • x + β =
      (Real.exp a : ℂ) • β + (phiE a : ℂ) • ((Real.exp τ : ℂ) • x - (a : ℂ) • β)
    have h1' : (a : ℂ) * phiE a = Real.exp a - 1 := by exact_mod_cast h1
    rw [show (Real.exp a : ℂ) = a * phiE a + 1 by rw [h1']; ring]
    module
  · change Real.exp τ ^ 2 * (phiE (2 * a) * c) + b + (hip β ((Real.exp τ : ℂ) • (phiE a : ℂ) •
      x)).im = Real.exp a ^ 2 * b + phiE (2 * a) * (Real.exp τ ^ 2 * c - 2 * a * b +
        2 * Real.exp τ * (hip β x).im) + (hip ((phiE a : ℂ) • ((Real.exp τ : ℂ) • x -
          (a : ℂ) • β)) ((Real.exp a : ℂ) • β)).im
    have h5 : (hip x β).im = -(hip β x).im := by rw [← hip_conj, conj_im]
    have h6 : (hip ((phiE a : ℂ) • ((Real.exp τ : ℂ) • x - (a : ℂ) • β))
        ((Real.exp a : ℂ) • β)).im = -(phiE a * Real.exp a * Real.exp τ * (hip β x).im) := by
      rw [sub_eq_add_neg, ← neg_smul, ← ofReal_neg, hip_smul_left, hip_smul_right, hip_add_left,
        hip_smul_left, hip_smul_left, hip_self]
      simp only [conj_ofReal, im_ofReal_mul, add_im, ofReal_im, h5]
      ring
    rw [h6, hip_smul_right, hip_smul_right, im_ofReal_mul, im_ofReal_mul]
    rw [h4] at h2
    linear_combination b * h2 - Real.exp τ * (hip β x).im * h3

/-- The bracket of the Lie algebra of `AN`. -/
noncomputable def brAN (X Y : LAN m) : LAN m :=
  (0, (X.1 : ℂ) • Y.2.1 - (Y.1 : ℂ) • X.2.1,
    2 * X.1 * Y.2.2 - 2 * Y.1 * X.2.2 + 2 * (hip X.2.1 Y.2.1).im)

/-- The difference quotient of `s ↦ Ad(exp(sX))Y` at 0, extended to `s = 0`. -/
noncomputable def adQ (X Y : LAN m) (s : ℝ) : LAN m :=
  (0, (phiE (s * X.1) : ℂ) • ((X.1 : ℂ) • Y.2.1 - (Y.1 : ℂ) • X.2.1),
    phiE (2 * (s * X.1)) * (2 * X.1 * Y.2.2 - 2 * Y.1 * X.2.2) +
      2 * Real.exp (s * X.1) * phiE (s * X.1) * (hip X.2.1 Y.2.1).im)

lemma adQ_zero (X Y : LAN m) : adQ X Y 0 = brAN X Y := by
  simp only [adQ, brAN, zero_mul, mul_zero, phiE_zero, Real.exp_zero, ofReal_one, one_smul, one_mul,
    mul_one]

lemma continuous_adQ (X Y : LAN m) : Continuous (adQ X Y) := by
  have h1 : Continuous fun s : ℝ => phiE (s * X.1) := continuous_phiE.comp (by fun_prop)
  have h2 : Continuous fun s : ℝ => phiE (2 * (s * X.1)) := continuous_phiE.comp (by fun_prop)
  unfold adQ
  fun_prop

lemma adAN_exp (X Y : LAN m) (s : ℝ) : adAN (anExp (s • X)) Y = Y + s • adQ X Y s := by
  obtain ⟨a, x, c⟩ := X
  obtain ⟨a', x', c'⟩ := Y
  have h1 := mul_phiE (s * a)
  have h2 := mul_phiE (2 * (s * a))
  have h3 : Real.exp (2 * (s * a)) = Real.exp (s * a) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [h3] at h2
  simp only [anExp, adAN, adQ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have h1' : ((s * a : ℝ) : ℂ) * phiE (s * a) = Real.exp (s * a) - 1 := by exact_mod_cast h1
    change (Real.exp (s * a) : ℂ) • x' - (a' : ℂ) • (phiE (s * a) : ℂ) • s • x =
      x' + s • (phiE (s * a) : ℂ) • ((a : ℂ) • x' - (a' : ℂ) • x)
    rw [show (Real.exp (s * a) : ℂ) = (s * a : ℝ) * phiE (s * a) + 1 by rw [h1']; ring]
    simp only [← Complex.coe_smul, ofReal_mul]
    module
  · change Real.exp (s * a) ^ 2 * c' - 2 * a' * (phiE (2 * (s * a)) * (s * c)) +
      2 * Real.exp (s * a) * (hip ((phiE (s * a) : ℂ) • s • x) x').im = c' + s * _
    rw [← Complex.coe_smul, hip_smul_left, hip_smul_left, conj_ofReal, conj_ofReal, im_ofReal_mul,
      im_ofReal_mul]
    linear_combination -c' * h2

/-- The bracket is the derivative of the adjoint representation. -/
theorem hasDerivAt_adAN (X Y : LAN m) :
    HasDerivAt (fun s : ℝ => adAN (anExp (s • X)) Y) (brAN X Y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← adQ_zero]
  refine (((continuous_adQ X Y).tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [adAN_exp, adAN_exp, zero_add, zero_smul, add_zero, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

/-! ### The Lie algebra of a closed subgroup -/

lemma anExp_zero : anExp (0 : LAN m) = 1 := by
  refine AN.ext rfl ?_ ?_
  · change (_ : ℂ) • (0 : Fin (m + 1) → ℂ) = 0; rw [smul_zero]
  · change _ * (0 : ℝ) = 0; rw [mul_zero]

lemma anExp_nsmul (X : LAN m) (k : ℕ) : anExp ((k : ℝ) • X) = anExp X ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_smul, anExp_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, anExp_add, ih, one_smul, pow_succ]

lemma continuous_anExp : Continuous (anExp (m := m)) := continuous_induced_rng.2 (by
  have h1 := continuous_phiE
  change Continuous fun X : LAN m => (X.1, (phiE X.1 : ℂ) • X.2.1, phiE (2 * X.1) * X.2.2)
  fun_prop)

/-- `u⁻¹ log(exp(uX) exp(uY))`, extended to `u = 0`. -/
noncomputable def logQ (X Y : LAN m) (u : ℝ) : LAN m :=
  (X.1 + Y.1, ((phiE (u * (X.1 + Y.1)))⁻¹ : ℂ) • ((Real.exp (u * X.1) : ℂ) •
      (phiE (u * Y.1) : ℂ) • Y.2.1 + (phiE (u * X.1) : ℂ) • X.2.1),
    (phiE (2 * (u * (X.1 + Y.1))))⁻¹ * (Real.exp (u * X.1) ^ 2 * (phiE (2 * (u * Y.1)) * Y.2.2) +
      phiE (2 * (u * X.1)) * X.2.2 +
      u * (hip ((phiE (u * X.1) : ℂ) • X.2.1) ((Real.exp (u * X.1) : ℂ) •
        (phiE (u * Y.1) : ℂ) • Y.2.1)).im))

lemma logQ_zero (X Y : LAN m) : logQ X Y 0 = X + Y := by
  simp only [logQ, zero_mul, mul_zero, phiE_zero, Real.exp_zero, ofReal_one, one_smul, inv_one,
    one_pow, one_mul, add_zero]
  rw [add_comm Y.2.1, add_comm Y.2.2]; rfl

lemma continuous_logQ (X Y : LAN m) : Continuous (logQ X Y) := by
  have h : ∀ a : ℝ, Continuous fun u : ℝ => phiE (u * a) := fun a =>
    continuous_phiE.comp (by fun_prop)
  have h' : ∀ a : ℝ, Continuous fun u : ℝ => phiE (2 * (u * a)) := fun a =>
    continuous_phiE.comp (by fun_prop)
  have h1 := h X.1
  have h2 := h Y.1
  have h3 := h' X.1
  have h4 := h' Y.1
  have h5 : Continuous fun u : ℝ => ((phiE (u * (X.1 + Y.1)))⁻¹ : ℂ) :=
    (continuous_ofReal.comp (h _)).inv₀ fun u => ofReal_ne_zero.2 (phiE_pos _).ne'
  have h6 : Continuous fun u : ℝ => (phiE (2 * (u * (X.1 + Y.1))))⁻¹ :=
    (h' _).inv₀ fun u => (phiE_pos _).ne'
  unfold logQ hip
  fun_prop

lemma anExp_logQ (X Y : LAN m) (u : ℝ) :
    anExp (u • logQ X Y u) = anExp (u • X) * anExp (u • Y) := by
  obtain ⟨a, x, c⟩ := X
  obtain ⟨a', x', c'⟩ := Y
  simp only [anExp, logQ, AN.mul_def, Prod.smul_mk, smul_eq_mul]
  have h1 := (phiE_pos (u * (a + a'))).ne'
  have h2 := (phiE_pos (2 * (u * (a + a')))).ne'
  refine AN.ext (mul_add _ _ _) ?_ ?_
  · have h1' : (phiE (u * (a + a')) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1
    change (phiE (u * (a + a')) : ℂ) • u • ((phiE (u * (a + a')))⁻¹ : ℂ) • ((Real.exp (u * a) : ℂ) •
      (phiE (u * a') : ℂ) • x' + (phiE (u * a) : ℂ) • x) = (Real.exp (u * a) : ℂ) •
        (phiE (u * a') : ℂ) • u • x' + (phiE (u * a) : ℂ) • u • x
    rw [smul_comm u, smul_smul, mul_inv_cancel₀ h1', one_smul]
    simp only [← Complex.coe_smul]
    module
  · have key : ∀ A : ℝ, phiE (2 * (u * (a + a'))) * (u * ((phiE (2 * (u * (a + a'))))⁻¹ * A)) =
        u * A := fun A => by
      rw [mul_left_comm u, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    simp only [← Complex.coe_smul, hip_smul_left, hip_smul_right, conj_ofReal, im_ofReal_mul]
    rw [key]; ring

/-- The Lie algebra of a closed subgroup `H` of `AN`: the vectors `X` with `exp(sX) ∈ H` for all
`s`. That this set is a subspace is proved with the product formula. -/
noncomputable def lieAlg (H : Subgroup (AN m)) (hH : IsClosed (H : Set (AN m))) :
    Submodule ℝ (LAN m) where
  carrier := {X | ∀ s : ℝ, anExp (s • X) ∈ H}
  zero_mem' s := by rw [smul_zero, anExp_zero]; exact H.one_mem
  smul_mem' r X hX s := by rw [smul_smul]; exact hX _
  add_mem' {X Y} hX hY t := by
    have h1 : Tendsto (fun k : ℕ => anExp (t • logQ X Y (t / ((k : ℝ) + 1)))) atTop
        (𝓝 (anExp (t • (X + Y)))) := by
      have h2 : Tendsto (fun k : ℕ => t / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [← logQ_zero]
      exact (continuous_anExp.tendsto _).comp
        ((((continuous_logQ X Y).tendsto 0).comp h2).const_smul t)
    refine hH.mem_of_tendsto h1 (Eventually.of_forall fun k => ?_)
    have h3 : ((k + 1 : ℕ) : ℝ) • (t / ((k : ℝ) + 1)) • logQ X Y (t / ((k : ℝ) + 1)) =
        t • logQ X Y (t / ((k : ℝ) + 1)) := by
      rw [smul_smul]; congr 1; push_cast; field_simp
    rw [← h3, anExp_nsmul, anExp_logQ]
    exact H.pow_mem (H.mul_mem (hX _) (hY _)) _

/-- The Lie algebra of a closed subgroup is closed under the bracket. -/
theorem lieAlg_br {H : Subgroup (AN m)} {hH : IsClosed (H : Set (AN m))} {X Y : LAN m}
    (hX : X ∈ lieAlg H hH) (hY : Y ∈ lieAlg H hH) : brAN X Y ∈ lieAlg H hH := by
  have h1 : ∀ s : ℝ, adAN (anExp (s • X)) Y ∈ lieAlg H hH := fun s u => by
    have h2 : ∀ g : AN m, u • adAN g Y = adAN g (u • Y) := fun g => by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change u • ((Real.exp g.τ : ℂ) • Y.2.1 - (Y.1 : ℂ) • g.β) = (Real.exp g.τ : ℂ) • u • Y.2.1 -
          ((u * Y.1 : ℝ) : ℂ) • g.β
        simp only [← Complex.coe_smul, ofReal_mul]; module
      · change u * _ = Real.exp g.τ ^ 2 * (u * Y.2.2) - 2 * (u * Y.1) * g.b +
          2 * Real.exp g.τ * (hip g.β (u • Y.2.1)).im
        rw [← Complex.coe_smul, hip_smul_right, im_ofReal_mul]; simp only [adAN]; ring
    rw [h2, ← conj_anExp]
    exact H.mul_mem (H.mul_mem (hX s) (hY u)) (H.inv_mem (hX s))
  have h3 : ∀ s : ℝ, s ≠ 0 → adQ X Y s ∈ lieAlg H hH := fun s hs => by
    have h4 := (lieAlg H hH).smul_mem s⁻¹ ((lieAlg H hH).sub_mem (h1 s) hY)
    rwa [adAN_exp, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul] at h4
  have h5 : IsClosed (lieAlg H hH : Set (LAN m)) := Submodule.closed_of_finiteDimensional _
  rw [← adQ_zero]
  refine h5.mem_of_tendsto (((continuous_adQ X Y).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using h3 s hs

/-! ### The subalgebras of codimension one -/

/-- A subspace of codimension one is the kernel of a functional. -/
lemma exists_functional {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {p : Submodule ℝ V} (hp : finrank ℝ p + 1 = finrank ℝ V) :
    ∃ f : V →ₗ[ℝ] ℝ, f ≠ 0 ∧ p = LinearMap.ker f := by
  obtain ⟨f, hf, h⟩ := p.exists_le_ker_of_lt_top (lt_of_le_of_ne le_top fun h => by
    rw [h, finrank_top] at hp; omega)
  refine ⟨f, hf, Submodule.eq_of_le_of_finrank_eq h ?_⟩
  have h1 := f.finrank_range_add_finrank_ker
  have h2 : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective hf)
  rw [h2, finrank_top, finrank_self] at h1
  omega

/-- A real functional on `𝔞 ⊕ 𝔳 ⊕ 𝔷` in coordinates. -/
lemma functional_eq (f : LAN m →ₗ[ℝ] ℝ) : ∃ w : Fin (m + 1) → ℂ, ∀ X : LAN m,
    f X = X.1 * f (1, 0, 0) + (hip w X.2.1).re + X.2.2 * f (0, 0, 1) := by
  refine ⟨fun j => (f (0, Pi.single j 1, 0) : ℂ) + (f (0, Pi.single j I, 0) : ℂ) * I,
    fun ⟨a, x, c⟩ => ?_⟩
  have h1 : (a, x, c) = a • ((1, 0, 0) : LAN m) +
      (∑ j, ((x j).re • ((0, Pi.single j 1, 0) : LAN m) +
        (x j).im • ((0, Pi.single j I, 0) : LAN m)) + c • ((0, 0, 1) : LAN m)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_mk, smul_zero,
        zero_add, add_zero]
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
        exact (re_add_im _).symm
      · intro j _ hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne' hj, smul_zero, add_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp [Prod.snd_sum]
  change f (a, x, c) = a * _ + (hip _ x).re + c * _
  conv_lhs => rw [h1]
  rw [map_add, map_add, map_sum, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← add_assoc]
  congr 2
  rw [hip, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_add, map_mul, conj_ofReal,
    conj_ofReal, conj_I]
  simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im]
  ring

/-- **Lemma 3.1**, on the level of the Lie algebra: a subspace of codimension one of `𝔞 ⊕ 𝔫` that
is closed under the bracket is `𝔫`, or it consists of the vectors `(a, x, c)` with
`Re⟨ξ, x⟩ = q a`, for a unit vector `ξ` of `𝔳` and a number `q`. -/
theorem subalgebra_codimOne {p : Submodule ℝ (LAN m)} (hp : finrank ℝ p + 1 = finrank ℝ (LAN m))
    (hb : ∀ X ∈ p, ∀ Y ∈ p, brAN X Y ∈ p) :
    (∀ X, X ∈ p ↔ X.1 = 0) ∨ ∃ (ξ : Fin (m + 1) → ℂ) (q : ℝ), nsq ξ = 1 ∧
      ∀ X, X ∈ p ↔ (hip ξ X.2.1).re = q * X.1 := by
  obtain ⟨f, hf, rfl⟩ := exists_functional hp
  obtain ⟨w, hw⟩ := functional_eq f
  set f₀ := f (1, 0, 0)
  set f₂ := f (0, 0, 1)
  -- the centre lies in the subalgebra
  have h2 : f₂ = 0 := by
    by_contra h2
    have h3 : ∀ x : Fin (m + 1) → ℂ, ((0, x, -(hip w x).re / f₂) : LAN m) ∈ LinearMap.ker f :=
      fun x => by rw [LinearMap.mem_ker, hw]; field_simp; ring
    have h4 := hb _ (h3 (Pi.single 0 1)) _ (h3 (Pi.single 0 I))
    have h5 : hip (Pi.single 0 1) (Pi.single 0 I : Fin (m + 1) → ℂ) = I := by
      rw [hip, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [LinearMap.mem_ker, hw] at h4
    simp only [brAN, h5, I_im, ofReal_zero, zero_smul, sub_zero, AN.hip_zero_right, zero_re,
      mul_zero, zero_mul, zero_add, mul_one] at h4
    exact h2 (by linarith)
  simp only [h2, mul_zero, add_zero] at hw
  by_cases h0 : nsq w = 0
  · left
    have h1 : w = 0 := funext fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖w j‖).1 h0 j
        (Finset.mem_univ j)
      simpa using this
    simp only [h1, AN.hip_zero_left, zero_re, add_zero] at hw
    have h3 : f₀ ≠ 0 := fun h => hf (LinearMap.ext fun X => by rw [hw, h, mul_zero]; rfl)
    intro X
    rw [LinearMap.mem_ker, hw, mul_eq_zero, or_iff_left h3]
  · right
    have h1 : 0 < nsq w := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm h0)
    have h3 : 0 < √(nsq w) := Real.sqrt_pos.2 h1
    refine ⟨(((√(nsq w))⁻¹ : ℝ) : ℂ) • w, -(√(nsq w))⁻¹ * f₀, ?_, fun X => ?_⟩
    · rw [nsq_ofReal_smul, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h0]
    · rw [LinearMap.mem_ker, hw, hip_smul_left, conj_ofReal, re_ofReal_mul]
      constructor
      · intro h; linear_combination (√(nsq w))⁻¹ * h
      · intro h
        apply mul_left_cancel₀ (inv_pos.2 h3).ne'
        linear_combination h

/-! ### The subgroups and their orbits -/

/-- The subgroup of `AN` with the equation `Re⟨ξ, β⟩ = q(e^τ - 1)`. -/
noncomputable def eqd (ξ : Fin (m + 1) → ℂ) (q : ℝ) : Subgroup (AN m) where
  carrier := {g | (hip ξ g.β).re = q * (Real.exp g.τ - 1)}
  one_mem' := by
    change (hip ξ 0).re = q * (Real.exp 0 - 1)
    rw [AN.hip_zero_right, Real.exp_zero, zero_re]; ring
  mul_mem' {g h} hg hh := by
    change (hip ξ ((Real.exp g.τ : ℂ) • h.β + g.β)).re = q * (Real.exp (g.τ + h.τ) - 1)
    rw [hip_add_right, hip_smul_right, add_re, re_ofReal_mul, Real.exp_add,
      show (hip ξ h.β).re = _ from hh, show (hip ξ g.β).re = _ from hg]; ring
  inv_mem' {g} hg := by
    change (hip ξ ((-Real.exp (-g.τ) : ℂ) • g.β)).re = q * (Real.exp (-g.τ) - 1)
    rw [← ofReal_neg, hip_smul_right, re_ofReal_mul, show (hip ξ g.β).re = _ from hg]
    linear_combination -q * exp_neg_mul g.τ

lemma mem_eqd {ξ : Fin (m + 1) → ℂ} {q : ℝ} {g : AN m} :
    g ∈ eqd ξ q ↔ (hip ξ g.β).re = q * (Real.exp g.τ - 1) := Iff.rfl

/-- Every element of `AN` is `exp X` for one `X`. -/
lemma anExp_surj (g : AN m) :
    anExp (g.τ, ((phiE g.τ)⁻¹ : ℂ) • g.β, (phiE (2 * g.τ))⁻¹ * g.b) = g := by
  refine AN.ext rfl ?_ ?_
  · change (phiE g.τ : ℂ) • ((phiE g.τ)⁻¹ : ℂ) • g.β = g.β
    rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.2 (phiE_pos _).ne'), one_smul]
  · change phiE (2 * g.τ) * ((phiE (2 * g.τ))⁻¹ * g.b) = g.b
    rw [← mul_assoc, mul_inv_cancel₀ (phiE_pos _).ne', one_mul]

/-- **Lemma 3.1**: let `H` be a closed subgroup of `AN` of dimension `2n - 1`. Then the connected
group with the Lie algebra of `H`, the set of the elements `exp X`, is the Heisenberg group or one
of the groups `eqd ξ q` with a unit vector `ξ` and `q ∈ ℝ`. -/
theorem closed_codimOne {H : Subgroup (AN m)} (hH : IsClosed (H : Set (AN m)))
    (hd : finrank ℝ (lieAlg H hH) + 1 = finrank ℝ (LAN m)) :
    anExp '' (lieAlg H hH : Set (LAN m)) = heis m ∨ ∃ (ξ : Fin (m + 1) → ℂ) (q : ℝ), nsq ξ = 1 ∧
      anExp '' (lieAlg H hH : Set (LAN m)) = eqd ξ q := by
  rcases subalgebra_codimOne hd fun X hX Y hY => lieAlg_br hX hY with h | ⟨ξ, q, h1, h⟩
  · refine Or.inl (Set.ext fun g => ⟨?_, fun hg => ⟨_, (h _).2 (mem_heis.1 hg), anExp_surj g⟩⟩)
    rintro ⟨X, hX, rfl⟩
    exact (h X).1 hX
  · refine Or.inr ⟨ξ, q, h1, Set.ext fun g => ⟨?_, fun hg => ⟨_, (h _).2 ?_, anExp_surj g⟩⟩⟩
    · rintro ⟨X, hX, rfl⟩
      have h2 := (h X).1 hX
      change (hip ξ ((phiE X.1 : ℂ) • X.2.1)).re = q * (Real.exp X.1 - 1)
      rw [hip_smul_right, re_ofReal_mul, h2, ← mul_phiE]; ring
    · have h2 : (hip ξ g.β).re = q * (Real.exp g.τ - 1) := hg
      rw [← ofReal_inv, hip_smul_right, re_ofReal_mul, h2, ← mul_phiE]
      have := (phiE_pos g.τ).ne'
      field_simp

/-- The groups `eqd ξ q` are closed. -/
theorem isClosed_eqd (ξ : Fin (m + 1) → ℂ) (q : ℝ) : IsClosed (eqd ξ q : Set (AN m)) := by
  have h : Continuous fun g : AN m => (g.τ, g.β, g.b) := continuous_induced_dom
  have h1 : Continuous fun g : AN m => g.β := continuous_fst.comp (continuous_snd.comp h)
  have h2 : Continuous fun g : AN m => g.τ := continuous_fst.comp h
  have h3 : Continuous fun g : AN m => (hip ξ g.β).re := by unfold hip; fun_prop
  exact isClosed_eq h3 (by fun_prop)

lemma finrank_ker_add_one {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) : finrank ℝ (LinearMap.ker f) + 1 = finrank ℝ V := by
  have h1 := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hf), finrank_top, finrank_self] at h1
  omega

/-- The groups of `closed_codimOne` have the dimension `2n - 1`, so all of them occur. -/
theorem finrank_lieAlg (h : IsClosed (heis m : Set (AN m))) {ξ : Fin (m + 1) → ℂ}
    (hξ : nsq ξ = 1) (q : ℝ) :
    finrank ℝ (lieAlg (heis m) h) + 1 = finrank ℝ (LAN m) ∧
      finrank ℝ (lieAlg (eqd ξ q) (isClosed_eqd ξ q)) + 1 = finrank ℝ (LAN m) := by
  constructor
  · have hf : LinearMap.fst ℝ ℝ ((Fin (m + 1) → ℂ) × ℝ) ≠ 0 := fun h => by
      have := LinearMap.congr_fun h (1, 0, 0)
      exact one_ne_zero (α := ℝ) this
    suffices he : lieAlg (heis m) h = LinearMap.ker _ by rw [he]; exact finrank_ker_add_one hf
    refine Submodule.ext fun X => ⟨fun hX => ?_, fun hX (s : ℝ) => ?_⟩
    · have h1 : 1 * X.1 = 0 := hX 1
      rwa [one_mul] at h1
    · change s * X.1 = 0
      rw [show X.1 = 0 from hX, mul_zero]
  · let f : LAN m →ₗ[ℝ] ℝ :=
      { toFun := fun X => (hip ξ X.2.1).re - q * X.1
        map_add' := fun X Y => by
          simp only [Prod.fst_add, Prod.snd_add, hip_add_right, add_re]; ring
        map_smul' := fun c X => by
          simp only [Prod.smul_fst, Prod.smul_snd, ← Complex.coe_smul, hip_smul_right,
            re_ofReal_mul, smul_eq_mul, RingHom.id_apply]; ring }
    have hf : f ≠ 0 := fun h => by
      have h1 : (hip ξ ξ).re - q * 0 = 0 := LinearMap.congr_fun h (0, ξ, 0)
      rw [hip_self, hξ] at h1; norm_num at h1
    suffices he : lieAlg (eqd ξ q) (isClosed_eqd ξ q) = LinearMap.ker f by
      rw [he]; exact finrank_ker_add_one hf
    refine Submodule.ext fun X => ⟨fun hX => ?_, fun hX (s : ℝ) => ?_⟩
    · have h1 : (hip ξ ((phiE (1 * X.1) : ℂ) • (1 : ℝ) • X.2.1)).re =
        q * (Real.exp (1 * X.1) - 1) := hX 1
      rw [one_mul, one_smul, hip_smul_right, re_ofReal_mul, ← mul_phiE] at h1
      apply mul_left_cancel₀ (phiE_pos X.1).ne'
      change phiE X.1 * ((hip ξ X.2.1).re - q * X.1) = phiE X.1 * 0
      linear_combination h1
    · have h1 : (hip ξ X.2.1).re - q * X.1 = 0 := hX
      change (hip ξ ((phiE (s * X.1) : ℂ) • s • X.2.1)).re = q * (Real.exp (s * X.1) - 1)
      rw [← Complex.coe_smul, hip_smul_right, hip_smul_right, re_ofReal_mul, re_ofReal_mul,
        ← mul_phiE]
      linear_combination phiE (s * X.1) * s * h1

/-- For a unit vector `ξ` there is a unitary map of `ℂ^{n-1}` that maps `ξ` to `e₀`. -/
lemma exists_unitary {ξ : Fin (m + 1) → ℂ} (hξ : nsq ξ = 1) :
    ∃ U : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ), (∀ x y, hip (U x) (U y) = hip x y) ∧
      ∀ x, U x 0 = hip ξ x := by
  have hin : ∀ x y : EuclideanSpace ℂ (Fin (m + 1)), inner ℂ x y = hip x.ofLp y.ofLp :=
    fun x y => by
      rw [PiLp.inner_apply, hip]
      exact Finset.sum_congr rfl fun j _ => by rw [RCLike.inner_apply]; exact mul_comm _ _
  have ho : Orthonormal ℂ (({0} : Set (Fin (m + 1))).domRestrict
      fun _ => (WithLp.toLp 2 ξ : EuclideanSpace ℂ (Fin (m + 1)))) := by
    constructor
    · rintro ⟨i, hi⟩
      rw [Set.domRestrict_apply, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.norm_sq_eq]
      exact hξ
    · rintro ⟨i, rfl⟩ ⟨j, rfl⟩ hij; exact absurd rfl hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(WithLp.linearEquiv 2 ℂ (Fin (m + 1) → ℂ)).toLinearMap ∘ₗ
    b.repr.toLinearEquiv.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℂ (Fin (m + 1) → ℂ)).symm.toLinearMap, fun x y => ?_, fun x => ?_⟩
  · have h1 := b.repr.inner_map_map (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    rw [hin, hin] at h1
    exact h1
  · have h1 := b.repr_apply_apply (WithLp.toLp 2 x) 0
    rw [hb 0 rfl, hin] at h1
    exact h1

/-- The points of `M_r` in horospherical coordinates. -/
lemma mem_Mr_lift {a : ℂ} (ha : ‖a‖ = 1) (r t v : ℝ) (ζ : Fin (m + 1) → ℂ) :
    a • lift t ζ v ∈ Mr m r ↔ (ζ 0).re = Real.exp t * Real.sinh r := by
  refine ⟨fun ⟨a', t', ζ', v', ha', h, h1⟩ => ?_, fun h => ⟨a, t, ζ, v, ha, rfl, h⟩⟩
  obtain ⟨rfl, rfl, rfl⟩ := coords_unique ha ha' h
  exact h1

/-- The form is not degenerate. -/
lemma form_nondeg {n : ℕ} {x : Fin (n + 1) → ℂ} (h : ∀ y, form x y = 0) : x = 0 := by
  have h1 := h (Fin.cons (-x 0) fun i => x i.succ)
  simp only [form, Fin.cons_zero, Fin.cons_succ, mul_neg, neg_neg, conj_mul'] at h1
  have h2 : ‖x 0‖ ^ 2 + ∑ i : Fin n, ‖x i.succ‖ ^ 2 = 0 := by exact_mod_cast h1
  have h3 : 0 ≤ ∑ i : Fin n, ‖x i.succ‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 := sq_nonneg ‖x 0‖
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖x i.succ‖).1
    (show ∑ i : Fin n, ‖x i.succ‖ ^ 2 = 0 by linarith)
  refine funext (Fin.cases ?_ fun i => ?_)
  · simpa using show ‖x 0‖ ^ 2 = 0 by linarith
  · simpa using h5 i (Finset.mem_univ i)

/-- **Lemma 3.1**: the orbits of the groups `eqd ξ q` are congruent to the hypersurfaces `M_r`. For
every point `z` there are a number `r ≥ 0` and a linear map `Φ` that preserves the form and `p_∞`
and maps the orbit of `z` onto `M_r`. -/
theorem eqd_orbit {ξ : Fin (m + 1) → ℂ} (hξ : nsq ξ = 1) (q : ℝ) {z : Fin (m + 2 + 1) → ℂ}
    (hz : form z z = -1) : ∃ r : ℝ, 0 ≤ r ∧
      ∃ Φ : (Fin (m + 2 + 1) → ℂ) →ₗ[ℂ] (Fin (m + 2 + 1) → ℂ),
        (∀ x y, form (Φ x) (Φ y) = form x y) ∧ Φ pInf = pInf ∧ Function.Bijective Φ ∧
        ∀ w, (∃ g ∈ eqd ξ q, ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act z) ↔ Φ w ∈ Mr m r := by
  obtain ⟨a, t, ζ, v, ha, rfl⟩ := exists_coords hz
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
  -- the case of a nonnegative distance
  have key : ∀ (ξ : Fin (m + 1) → ℂ) (q : ℝ), nsq ξ = 1 → 0 ≤ (hip ξ ζ).re + q →
      ∃ r : ℝ, 0 ≤ r ∧ ∃ Φ : (Fin (m + 2 + 1) → ℂ) →ₗ[ℂ] (Fin (m + 2 + 1) → ℂ),
        (∀ x y, form (Φ x) (Φ y) = form x y) ∧ Φ pInf = pInf ∧ Function.Bijective Φ ∧
        ∀ w, (∃ g ∈ eqd ξ q, ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act (a • lift t ζ v)) ↔
          Φ w ∈ Mr m r := by
    intro ξ q hξ hq
    obtain ⟨U, hU, hU0⟩ := exists_unitary hξ
    have hUn : ∀ x, nsq (U x) = nsq x := fun x => by
      have := hU x x
      rw [hip_self, hip_self] at this
      exact_mod_cast this
    let P : (Fin (m + 2 + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
      LinearMap.funLeft ℂ ℂ fun j : Fin (m + 1) => j.succ.succ
    let R : (Fin (m + 2 + 1) → ℂ) →ₗ[ℂ] (Fin (m + 2 + 1) → ℂ) :=
      { toFun := fun x => siegel ((x 0 + x 1) / √2) (U (P x)) ((x 0 - x 1) / √2)
        map_add' := fun x y => by
          rw [siegel_add, map_add, map_add]; congr 1 <;> simp only [Pi.add_apply] <;> ring
        map_smul' := fun c x => by
          rw [RingHom.id_apply, siegel_smul, map_smul, map_smul]
          congr 1 <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring }
    have hR : ∀ (u w : ℂ) (Z : Fin (m + 1) → ℂ), R (siegel u Z w) = siegel u (U Z) w := by
      intro u w Z
      have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
      change siegel (((u + w) / √2 + (u - w) / √2) / √2) (U Z)
        (((u + w) / √2 - (u - w) / √2) / √2) = _
      congr 1
      · field_simp; rw [h2]; ring
      · field_simp; rw [h2]; ring
    let S : (Fin (m + 2 + 1) → ℂ) →ₗ[ℂ] (Fin (m + 2 + 1) → ℂ) :=
      { toFun := fun x => an 0 ((q : ℂ) • ξ) 0 x
        map_add' := fun x y => by
          have := an_linear 0 ((q : ℂ) • ξ) 0 1 1 x y
          rwa [one_smul, one_smul, one_smul, one_smul] at this
        map_smul' := fun c x => an_smul _ _ _ c x }
    have hf : ∀ x y, form ((R ∘ₗ S) x) ((R ∘ₗ S) y) = form x y := fun x y => by
      have h1 : ∀ x y, form (R x) (R y) = form x y := fun x y => by
        obtain ⟨u, Z, w, rfl⟩ := siegel_surj x
        obtain ⟨u', Z', w', rfl⟩ := siegel_surj y
        rw [hR, hR, form_siegel, form_siegel, hU]
      exact (h1 _ _).trans (an_form _ _ _ _ _)
    have hP : ∀ (t' v' : ℝ) (ζ' : Fin (m + 1) → ℂ), ∃ v'' : ℝ,
        (R ∘ₗ S) (lift t' ζ' v') = lift t' (U (ζ' + (q : ℂ) • ξ)) v'' := fun t' v' ζ' => by
      refine ⟨Real.exp 0 ^ 2 * v' + 0 + (hip ((q : ℂ) • ξ) ((Real.exp 0 : ℂ) • ζ')).im, ?_⟩
      change R (an 0 ((q : ℂ) • ξ) 0 (lift t' ζ' v')) = _
      rw [an_lift, Real.exp_zero, ofReal_one, one_smul, add_zero, lift, lift, map_smul, hR, ucoord,
        ucoord, hUn]
    refine ⟨Real.arsinh (Real.exp (-t) * ((hip ξ ζ).re + q)),
      Real.arsinh_nonneg_iff.2 (mul_nonneg (Real.exp_pos _).le hq), R ∘ₗ S, hf, ?_, ?_, ?_⟩
    · change R (an 0 ((q : ℂ) • ξ) 0 pInf) = _
      rw [pInf, an_siegel, hR]
      simp [AN.hip_zero_right]
    · have hi : Function.Injective (R ∘ₗ S) := (injective_iff_map_eq_zero _).2 fun x hx =>
        form_nondeg fun y => by rw [← hf, hx]; simp [form]
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    · have hk : ∀ (g : AN m) (c : ℂ), ‖c‖ = 1 → ((R ∘ₗ S) (c • g.act (a • lift t ζ v)) ∈
          Mr m (Real.arsinh (Real.exp (-t) * ((hip ξ ζ).re + q))) ↔ g ∈ eqd ξ q) := by
        intro g c hc
        rw [AN.act_smul, smul_smul, AN.act, an_lift, map_smul]
        obtain ⟨v'', h1⟩ := hP (t + g.τ)
          (Real.exp g.τ ^ 2 * v + g.b + (hip g.β ((Real.exp g.τ : ℂ) • ζ)).im)
          ((Real.exp g.τ : ℂ) • ζ + g.β)
        rw [h1, mem_Mr_lift (by rw [norm_mul, hc, ha, one_mul]), Real.sinh_arsinh, hU0,
          hip_add_right, hip_add_right, hip_smul_right, hip_smul_right, hip_self, hξ, add_re,
          add_re, re_ofReal_mul, ofReal_one, mul_one, ofReal_re, mem_eqd, Real.exp_add]
        have h2 := exp_neg_mul t
        constructor
        · intro h; linear_combination h + Real.exp g.τ * ((hip ξ ζ).re + q) * h2
        · intro h; linear_combination h - Real.exp g.τ * ((hip ξ ζ).re + q) * h2
      intro w
      constructor
      · rintro ⟨g, hg, c, hc, rfl⟩
        exact (hk g c hc).2 hg
      · intro hw
        have h1 : form w w = -1 := by
          obtain ⟨a', t', ζ', v', ha', h, -⟩ := hw
          rw [← hf, h, form_unit_smul ha', lift_point]
        obtain ⟨g, ⟨c, hc, h2⟩, -⟩ := an_simply_transitive hz h1
        exact ⟨g, (hk g c hc).1 (h2 ▸ hw), c, hc, h2⟩
  rcases le_or_gt 0 ((hip ξ ζ).re + q) with h | h
  · exact key ξ q hξ h
  · have h1 : hip (-ξ) ζ = -hip ξ ζ := by
      rw [← neg_one_smul ℂ, hip_smul_left, map_neg, map_one, neg_one_mul]
    have h2 : nsq (-ξ) = 1 := by rw [← hξ]; simp [nsq]
    have h3 : eqd (-ξ) (-q) = eqd ξ q := by
      ext g
      rw [mem_eqd, mem_eqd, ← neg_one_smul ℂ, hip_smul_left, map_neg, map_one, neg_one_mul, neg_re]
      constructor <;> intro h <;> linarith
    have h4 := key (-ξ) (-q) h2 (by rw [h1, neg_re]; linarith)
    rwa [h3] at h4

end ShadowLine
