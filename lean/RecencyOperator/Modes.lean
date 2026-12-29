/-
The operator `-∂² + α²` on `[0, L]` with the Robin condition `v' = β v` at both ends: its
eigenvalues and eigenfunctions in closed form.

For `α = β = (k - 1) / 2` this is the recency operator `L_k` of the shadow series in the coordinate
`t = log (y / ε)`. The file defines the eigenvalues and eigenfunctions and proves the differential
equation, the boundary conditions, the orthogonality and the norms. That the list is complete is
proved in `Spectrum.lean`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace RecencyOperator

open Real Set MeasureTheory

/-! ### Eigenvalues -/

/-- Half the weight shift, `c = (k - 1) / 2`. -/
noncomputable def shift (k : ℝ) : ℝ := (k - 1) / 2

/-- The frequency `μ_n = n π / L`. -/
noncomputable def freq (L : ℝ) (n : ℕ) : ℝ := n * π / L

/-- The eigenvalues of `-∂² + α²` on `[0, L]` with `v' = β v` at both ends:
`α² - β²`, and `α² + (n π / L)²` for `n ≥ 1`. -/
noncomputable def eig (α β L : ℝ) : ℕ → ℝ
  | 0 => α ^ 2 - β ^ 2
  | n + 1 => α ^ 2 + freq L (n + 1) ^ 2

/-- The eigenvalue `λ_n` of the recency operator `L_k` on an interval of logarithmic length `L`:
`λ_0 = 0`, and `λ_n = (k - 1)² / 4 + n² π² / L²` for `n ≥ 1`. -/
noncomputable def lam (k L : ℝ) (n : ℕ) : ℝ := eig (shift k) (shift k) L n

@[simp] lemma lam_zero (k L : ℝ) : lam k L 0 = 0 := by simp [lam, eig]

lemma lam_succ (k L : ℝ) (n : ℕ) :
    lam k L (n + 1) = (k - 1) ^ 2 / 4 + ((n + 1 : ℕ) * π / L) ^ 2 := by
  simp only [lam, eig, freq, shift]; ring

/-- The formula for `λ_n`, `n ≥ 1`. It does not hold for `n = 0`, where `λ_0 = 0`. -/
lemma lam_of_ne_zero (k L : ℝ) {n : ℕ} (hn : n ≠ 0) :
    lam k L n = (k - 1) ^ 2 / 4 + n ^ 2 * π ^ 2 / L ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, lam_succ]; ring

lemma freq_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < freq L (n + 1) := by
  rw [freq]; positivity

lemma freq_mul_length {L : ℝ} (hL : L ≠ 0) (n : ℕ) : freq L n * L = n * π := by
  rw [freq]; field_simp

lemma freq_strictMono {L : ℝ} (hL : 0 < L) : StrictMono (freq L) := by
  intro m n h
  rw [freq, freq]
  have := pi_pos
  gcongr

/-- The eigenvalues are strictly increasing, so they are pairwise different. -/
theorem eig_strictMono (α β : ℝ) {L : ℝ} (hL : 0 < L) : StrictMono (eig α β L) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero =>
    have h := pow_pos (freq_pos hL 0) 2
    simp only [eig]
    nlinarith [sq_nonneg β]
  | succ n =>
    simp only [eig]
    have h1 := freq_pos hL n
    have h2 := freq_strictMono hL (Nat.lt_succ_self (n + 1))
    have := pow_lt_pow_left₀ h2 h1.le two_ne_zero
    linarith

theorem lam_strictMono (k : ℝ) {L : ℝ} (hL : 0 < L) : StrictMono (lam k L) :=
  eig_strictMono _ _ hL

lemma lam_pos (k : ℝ) {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) : 0 < lam k L n := by
  simpa using lam_strictMono k hL (Nat.pos_of_ne_zero hn)

/-- `λ_n > (k - 1)² / 4` for every `n ≥ 1`. For `n = 1` this is the gap of the recency operator. -/
theorem lt_lam (k : ℝ) {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) :
    (k - 1) ^ 2 / 4 < lam k L n := by
  rw [lam_of_ne_zero k L hn]
  have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have : 0 < (n : ℝ) ^ 2 * π ^ 2 / L ^ 2 := by positivity
  linarith

/-- The eigenvalues tend to infinity. -/
theorem tendsto_eig (α β : ℝ) {L : ℝ} (hL : 0 < L) :
    Filter.Tendsto (eig α β L) Filter.atTop Filter.atTop := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine Filter.tendsto_atTop_add_const_left _ _ ?_
  refine (Filter.tendsto_pow_atTop two_ne_zero).comp ?_
  refine ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    |>.atTop_mul_const (div_pos pi_pos hL)).congr fun n => ?_
  simp only [Function.comp, freq]; ring

/-! ### Eigenfunctions -/

/-- The eigenfunctions, normalized by `v_n(0) = 1`: `v_0 = e^{β t}` and
`v_n = cos (n π t / L) + (β L / (n π)) sin (n π t / L)` for `n ≥ 1`. -/
noncomputable def mode (β L : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => exp (β * t)
  | n + 1 => fun t => cos (freq L (n + 1) * t) + β / freq L (n + 1) * sin (freq L (n + 1) * t)

/-- The formula as the papers print it. -/
lemma mode_eq (β L : ℝ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    mode β L n t = cos (n * π * t / L) + β * L / (n * π) * sin (n * π * t / L) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Nat.succ_eq_add_one, mode, freq]
  rw [show ((m + 1 : ℕ) : ℝ) * π / L * t = (m + 1 : ℕ) * π * t / L by ring, div_div_eq_mul_div]

/-- The derivatives of the eigenfunctions. -/
noncomputable def dmode (β L : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => β * exp (β * t)
  | n + 1 => fun t => β * cos (freq L (n + 1) * t) - freq L (n + 1) * sin (freq L (n + 1) * t)

lemma hasDerivAt_mode (β : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ) :
    HasDerivAt (mode β L n) (dmode β L n t) t := by
  cases n with
  | zero =>
    have := ((hasDerivAt_id t).const_mul β).exp
    simpa [mode, dmode, mul_comm] using! this
  | succ n =>
    have hμ := (freq_pos hL n).ne'
    have h := (hasDerivAt_id t).const_mul (freq L (n + 1))
    convert! h.cos.add (h.sin.const_mul (β / freq L (n + 1))) using 1
    simp only [dmode, id]
    field_simp
    ring

/-- The eigenvalue equation `-v'' + α² v = λ v` for the eigenfunctions, in the form
`(v')' = (α² - λ) v`. -/
lemma hasDerivAt_dmode (α β : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ) :
    HasDerivAt (dmode β L n) ((α ^ 2 - eig α β L n) * mode β L n t) t := by
  cases n with
  | zero =>
    have := (((hasDerivAt_id t).const_mul β).exp).const_mul β
    convert! this using 1
    simp only [eig, mode, id]; ring
  | succ n =>
    have hμ := (freq_pos hL n).ne'
    have h := (hasDerivAt_id t).const_mul (freq L (n + 1))
    convert! (h.cos.const_mul β).sub (h.sin.const_mul (freq L (n + 1))) using 1
    simp only [eig, mode, id]
    field_simp
    ring

lemma dmode_zero (β L : ℝ) (n : ℕ) : dmode β L n 0 = β * mode β L n 0 := by
  cases n <;> simp [dmode, mode]

lemma sin_freq_mul_length {L : ℝ} (hL : 0 < L) (n : ℕ) : sin (freq L n * L) = 0 := by
  rw [freq_mul_length hL.ne']; exact sin_nat_mul_pi n

lemma dmode_length (β : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    dmode β L n L = β * mode β L n L := by
  cases n with
  | zero => rfl
  | succ n => simp [dmode, mode, sin_freq_mul_length hL]

@[fun_prop] lemma continuous_mode (β L : ℝ) (n : ℕ) : Continuous (mode β L n) := by
  cases n <;> simp only [mode] <;> fun_prop

@[fun_prop] lemma continuous_dmode (β L : ℝ) (n : ℕ) : Continuous (dmode β L n) := by
  cases n <;> simp only [dmode] <;> fun_prop

/-- `v_n' - β v_n` is a multiple of `sin (n π t / L)`. It vanishes for `n = 0`. -/
lemma dmode_sub_mode (β : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ) :
    dmode β L (n + 1) t - β * mode β L (n + 1) t =
      -((freq L (n + 1) ^ 2 + β ^ 2) / freq L (n + 1)) * sin (freq L (n + 1) * t) := by
  have hμ := (freq_pos hL n).ne'
  simp only [dmode, mode]
  field_simp
  ring

/-! ### Orthogonality and norms -/

/-- Two solutions of `f'' = a f` and `g'' = b g` with `a ≠ b` are orthogonal if the boundary terms
of Green's identity vanish. -/
lemma integral_mul_eq_zero {L a b : ℝ} {f f' g g' : ℝ → ℝ} (hab : a ≠ b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (a * f t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (b * g t) t)
    (h0 : f' 0 * g 0 = f 0 * g' 0) (hL : f' L * g L = f L * g' L) :
    ∫ t in 0..L, f t * g t = 0 := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have h : ∫ t in 0..L, (a - b) * (f t * g t) =
      (f' L * g L - f L * g' L) - (f' 0 * g 0 - f 0 * g' 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => f' t * g t - f t * g' t) (fun t _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    convert! ((hf' t).mul (hg t)).sub ((hf t).mul (hg' t)) using 1
    ring
  rw [h0, hL, sub_self, sub_self, sub_self, intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hab)

/-- Different eigenfunctions are orthogonal. -/
theorem integral_mode_mul_mode (β : ℝ) {L : ℝ} (hL : 0 < L) {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in 0..L, mode β L m t * mode β L n t = 0 := by
  refine integral_mul_eq_zero (a := 0 ^ 2 - eig 0 β L m) (b := 0 ^ 2 - eig 0 β L n) ?_
    (hasDerivAt_mode β hL m) (hasDerivAt_dmode 0 β hL m) (hasDerivAt_mode β hL n)
    (hasDerivAt_dmode 0 β hL n) ?_ ?_
  · exact fun h => hmn ((eig_strictMono 0 β hL).injective (by linarith))
  · rw [dmode_zero, dmode_zero]; ring
  · rw [dmode_length β hL, dmode_length β hL]; ring

/-- The squared norm of `v_n`, `n ≥ 1`. -/
theorem integral_mode_sq (β : ℝ) {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) :
    ∫ t in 0..L, mode β L n t ^ 2 = L / 2 * (1 + β ^ 2 * L ^ 2 / (n ^ 2 * π ^ 2)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one]
  set μ := freq L (n + 1) with hμdef
  have hμ : μ ≠ 0 := (freq_pos hL n).ne'
  have hs : sin (μ * L) = 0 := sin_freq_mul_length hL _
  have h : ∫ t in 0..L, mode β L (n + 1) t ^ 2 =
      ((1 + (β / μ) ^ 2) / 2 * L + (1 - (β / μ) ^ 2) / (2 * μ) * (sin (μ * L) * cos (μ * L)) +
        β / μ ^ 2 * sin (μ * L) ^ 2) -
      ((1 + (β / μ) ^ 2) / 2 * 0 + (1 - (β / μ) ^ 2) / (2 * μ) * (sin (μ * 0) * cos (μ * 0)) +
        β / μ ^ 2 * sin (μ * 0) ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1 + (β / μ) ^ 2) / 2 * t + (1 - (β / μ) ^ 2) / (2 * μ) *
        (sin (μ * t) * cos (μ * t)) + β / μ ^ 2 * sin (μ * t) ^ 2) (fun t _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h := (hasDerivAt_id t).const_mul μ
    convert! (((hasDerivAt_id t).const_mul ((1 + (β / μ) ^ 2) / 2)).add
      ((h.sin.mul h.cos).const_mul ((1 - (β / μ) ^ 2) / (2 * μ)))).add
      ((h.sin.pow 2).const_mul (β / μ ^ 2)) using 1
    simp only [mode, ← hμdef, id]
    have := sin_sq_add_cos_sq (μ * t)
    have hc : cos (μ * t) ^ 2 = 1 - sin (μ * t) ^ 2 := by linarith
    field_simp
    ring_nf
    rw [hc]; ring
  rw [h, hs, hμdef, freq]
  simp
  field_simp

/-- The squared norm of `v_0 = e^{β t}` for `β ≠ 0`. -/
theorem integral_mode_zero_sq {β : ℝ} (hβ : β ≠ 0) (L : ℝ) :
    ∫ t in 0..L, mode β L 0 t ^ 2 = (exp (2 * β * L) - 1) / (2 * β) := by
  have h : ∫ t in 0..L, mode β L 0 t ^ 2 =
      exp (2 * β * L) / (2 * β) - exp (2 * β * 0) / (2 * β) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => exp (2 * β * t) / (2 * β)) (fun t _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    convert! (((hasDerivAt_id t).const_mul (2 * β)).exp).div_const (2 * β) using 1
    simp only [mode, id, ← exp_nat_mul]
    field_simp
    congr 1; push_cast; ring
  rw [h]; simp [sub_div]

/-- The squared norm of `v_0` for `β = 0`, that is `k = 1`: the limit of the previous formula. -/
theorem integral_mode_zero_sq_zero (L : ℝ) : ∫ t in 0..L, mode 0 L 0 t ^ 2 = L := by
  simp [mode]

lemma integral_mode_sq_pos (β : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    0 < ∫ t in 0..L, mode β L n t ^ 2 := by
  refine intervalIntegral.integral_pos hL (by fun_prop) (fun t _ => sq_nonneg _)
    ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
  cases n <;> simp [mode]

/-- The normalized eigenfunctions. -/
noncomputable def nmode (β L : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  mode β L n t / √(∫ s in 0..L, mode β L n s ^ 2)

@[fun_prop] lemma continuous_nmode (β L : ℝ) (n : ℕ) : Continuous (nmode β L n) :=
  (continuous_mode β L n).div_const _

/-- The normalized eigenfunctions are orthonormal. -/
theorem integral_nmode_mul_nmode (β : ℝ) {L : ℝ} (hL : 0 < L) (m n : ℕ) :
    ∫ t in 0..L, nmode β L m t * nmode β L n t = if m = n then 1 else 0 := by
  simp only [nmode, div_mul_div_comm, intervalIntegral.integral_div]
  split_ifs with h
  · subst h
    have h := integral_mode_sq_pos β hL m
    rw [mul_self_sqrt h.le]
    simp only [← sq]
    exact div_self h.ne'
  · rw [integral_mode_mul_mode β hL h, zero_div]

end RecencyOperator
