/-
"Ramanujan's Completion Machine", Proposition 6.2(2) (Appell / Mordell face): the
transformation law of the normalized Appell-Lerch sum under `τ ↦ -1/τ`,
`(1/√(-iτ)) e^{πi(u - v)²/τ} μ(u/τ, v/τ; -1/τ) + μ(u, v; τ) = (1/2i) h(u - v; τ)`,
with Mordell's integral `h` as the defect.

The paper quotes this from Zwegers. The proof here follows his: for fixed `v` the difference `G`
of the two sides is holomorphic in `u` off the lattice `ℤ + ℤτ`, the residues of the two
Appell-Lerch sums at `u = 0` cancel, and `G(u + 1) = -G(u)`,
`G(u + τ) = -e^{2πi(u - v) + πiτ} G(u)`. Then `G(u) ϑ(u - v)` is an entire function with the
periods `1` and `τ`, so it is constant, and it vanishes at `u = v`
(`quasiElliptic_eq_zero`). The same argument, applied to the Appell-Lerch sum itself, shows
that `ϑ(v; τ)` does not vanish off the lattice (`zwegersTheta_ne_zero`), so that `μ` is defined
there.

The last theorem, `appell_completion_of_defect`, is the part of Theorem 7.3(3)(a) that follows
from Proposition 6.2(2): if a function `R(w; τ)` has, at `w = u - v`, the three properties that
Zwegers proves for his nonholomorphic function `R`, then `μ + (i/2) R(u - v; τ)` has no defect under
`u ↦ u + 1`, `u ↦ u + τ` and `τ ↦ -1/τ`. The function `R` itself is not constructed here.
-/
import CompletionMachine.AppellSum
import CompletionMachine.MordellIntegral

namespace CompletionMachine

open Complex Filter Topology Set Function TwoApparatuses
open scoped Real

/-- The zeros of `ϑ(·; τ)` lie on the lattice: `ϑ(v; τ) ≠ 0` for `v ∉ ℤ + ℤτ`. So the
Appell-Lerch sum `μ(u, v; τ)` is defined for `u` and `v` off the lattice. -/
theorem zwegersTheta_ne_zero {τ v : ℂ} (hτ : 0 < τ.im) (hv : v ∉ periodLattice τ) :
    zwegersTheta v τ ≠ 0 := by
  intro h0
  have h2 : ∀ u ∉ periodLattice τ, appellSum (u + τ) v τ =
      -cexp (2 * π * I * (u - v) + π * I * τ) * appellSum u v τ := by
    intro u hu
    have h3 := appellSum_add_tau hτ hu v
    rw [h0, mul_zero] at h3
    have e : cexp (2 * π * I * (u - v) + π * I * τ) *
        cexp (-(2 * π * I * (u - v)) - π * I * τ) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      ring
    linear_combination cexp (2 * π * I * (u - v) + π * I * τ) * h3 - appellSum (u + τ) v τ * e
  have hz : ∀ u ∉ periodLattice τ, appellSum u v τ = 0 := fun u hu =>
    quasiElliptic_eq_zero hτ hv (differentiableOn_appellSum hτ v)
      (fun u _ => appellSum_add_one u v τ) h2 (tendsto_mul_appellSum hτ v)
      (by rw [h0, mul_zero]) hu
  have h4 : Tendsto (fun u => u * appellSum u v τ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_notMem_periodLattice hτ).mono fun u hu => by
      simp only [hz u hu, mul_zero])
  have h5 := tendsto_nhds_unique (tendsto_mul_appellSum hτ v) h4
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact inv_ne_zero h2πI (neg_eq_zero.1 h5)

/-- `μ(u + 1, v) = -μ(u, v)`. -/
theorem appellMu_add_one (u v τ : ℂ) : appellMu (u + 1) v τ = -appellMu u v τ := by
  rw [appellMu, appellMu, appellSum_add_one, neg_div]

/-- `μ(u, v) + e^{-2πi(u - v) - πiτ} μ(u + τ, v) = -i e^{-πi(u - v) - πiτ/4}`. -/
theorem appellMu_add_tau {τ u v : ℂ} (hτ : 0 < τ.im) (hu : u ∉ periodLattice τ)
    (hv : v ∉ periodLattice τ) :
    appellMu u v τ + cexp (-(2 * π * I * (u - v)) - π * I * τ) * appellMu (u + τ) v τ =
      -I * cexp (-(π * I * (u - v)) - π * I * τ / 4) := by
  have hθ := zwegersTheta_ne_zero hτ hv
  rw [appellMu, appellMu, ← mul_div_assoc, ← add_div, div_eq_iff hθ]
  exact appellSum_add_tau hτ hu v

/-- `u μ(u, v; τ) → -1/(2πi ϑ(v; τ))` as `u → 0`. -/
theorem tendsto_mul_appellMu {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    Tendsto (fun u => u * appellMu u v τ) (𝓝[≠] 0)
      (𝓝 (-(2 * π * I)⁻¹ / zwegersTheta v τ)) :=
  ((tendsto_mul_appellSum hτ v).div_const _).congr fun u => by rw [appellMu, mul_div_assoc]

lemma one_div_two_mul_I : (1 : ℂ) / (2 * I) = -I / 2 := by
  rw [div_eq_div_iff (by simp) (by norm_num)]
  linear_combination 2 * I_sq

/-- **Proposition 6.2(2)** (Appell / Mordell). For `Im τ > 0` and `u`, `v` off the lattice
`ℤ + ℤτ`, the normalized Appell-Lerch sum `μ(u, v; τ)` of equation (25) satisfies
`(1/√(-iτ)) e^{πi(u - v)²/τ} μ(u/τ, v/τ; -1/τ) + μ(u, v; τ) = (1/2i) h(u - v; τ)`,
where `h(w; τ) = ∫ e^{πiτx² - 2πwx}/cosh(πx) dx` is Mordell's integral. -/
theorem appell_mordell {τ u v : ℂ} (hτ : 0 < τ.im) (hu : u ∉ periodLattice τ)
    (hv : v ∉ periodLattice τ) :
    1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (u - v) ^ 2 / τ) *
        appellMu (u / τ) (v / τ) (-1 / τ) + appellMu u v τ =
      1 / (2 * I) * mordell (u - v) τ := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hτ' := im_neg_inv_pos hτ
  have hI := one_div_two_mul_I
  set r : ℂ := (-I * τ) ^ (1 / 2 : ℂ) with hr
  have hr0 : r ≠ 0 := sqrt_ne_zero hτ
  have hr2 : r ^ 2 = -I * τ := by
    rw [hr, ← cpow_nat_mul]
    norm_num
  have hθ := zwegersTheta_ne_zero hτ hv
  have hdiv : ∀ {w : ℂ}, w ∉ periodLattice τ → w / τ ∉ periodLattice (-1 / τ) :=
    fun hw h => hw ((div_mem_periodLattice hτ0).1 h)
  have hopen : IsOpen (periodLattice τ)ᶜ := (isClosed_periodLattice hτ).isOpen_compl
  have hopen' : IsOpen (periodLattice (-1 / τ))ᶜ := (isClosed_periodLattice hτ').isOpen_compl
  set m : ℂ → ℂ := fun u =>
    1 / r * cexp (π * I * (u - v) ^ 2 / τ) * appellMu (u / τ) (v / τ) (-1 / τ) with hm
  set G : ℂ → ℂ := fun u => m u + appellMu u v τ - 1 / (2 * I) * mordell (u - v) τ with hG
  suffices h : G u = 0 by
    simp only [hG, hm] at h
    linear_combination h
  have hG1 : ∀ u ∉ periodLattice τ, G (u + 1) = -G u := by
    intro u hu
    have hμ := appellMu_add_tau hτ' (hdiv (mt add_one_mem_periodLattice.1 hu)) (hdiv hv)
    rw [show (u + 1) / τ + -1 / τ = u / τ by ring] at hμ
    have hH := mordell_add_one (u - v) hτ
    rw [← hr] at hH
    have ea : cexp (π * I * (u - v + 1) ^ 2 / τ) *
        cexp (-(2 * π * I * ((u + 1) / τ - v / τ)) - π * I * (-1 / τ)) =
        cexp (π * I * (u - v) ^ 2 / τ) := by
      rw [← Complex.exp_add]
      congr 1
      field_simp
      ring
    have eb : cexp (π * I * (u - v + 1) ^ 2 / τ) *
        cexp (-(π * I * ((u + 1) / τ - v / τ)) - π * I * (-1 / τ) / 4) =
        cexp (π * I * (u - v + 1 / 2) ^ 2 / τ) := by
      rw [← Complex.exp_add]
      congr 1
      field_simp
      ring
    simp only [hG, hm]
    rw [appellMu_add_one, show u + 1 - v = u - v + 1 by ring, hI]
    linear_combination 1 / r * cexp (π * I * (u - v + 1) ^ 2 / τ) * hμ -
      1 / r * appellMu (u / τ) (v / τ) (-1 / τ) * ea - I / r * eb + I / 2 * hH
  have hG2 : ∀ u ∉ periodLattice τ,
      G (u + τ) = -cexp (2 * π * I * (u - v) + π * I * τ) * G u := by
    intro u hu
    have hμ := appellMu_add_tau hτ hu hv
    have hH := mordell_add_tau (u - v) hτ
    have ew : cexp (2 * π * I * (u - v) + π * I * τ) *
        cexp (-(2 * π * I * (u - v)) - π * I * τ) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      ring
    have ec : cexp (π * I * (u - v + τ) ^ 2 / τ) =
        cexp (2 * π * I * (u - v) + π * I * τ) * cexp (π * I * (u - v) ^ 2 / τ) := by
      rw [← Complex.exp_add]
      congr 1
      field_simp
      ring
    simp only [hG, hm]
    rw [show (u + τ) / τ = u / τ + 1 by field_simp, appellMu_add_one,
      show u + τ - v = u - v + τ by ring, hI]
    linear_combination -(1 / r) * appellMu (u / τ) (v / τ) (-1 / τ) * ec +
      cexp (2 * π * I * (u - v) + π * I * τ) * hμ - appellMu (u + τ) v τ * ew +
      I / 2 * cexp (2 * π * I * (u - v) + π * I * τ) * hH - I / 2 * mordell (u - v + τ) τ * ew
  have hGd : DifferentiableOn ℂ G (periodLattice τ)ᶜ := by
    intro u hu
    have h1 : DifferentiableAt ℂ (fun w => appellMu w (v / τ) (-1 / τ)) (u / τ) :=
      ((differentiableOn_appellSum hτ' (v / τ) (u / τ) (hdiv hu)).differentiableAt
        (hopen'.mem_nhds (hdiv hu))).div_const _
    have h2 : DifferentiableAt ℂ (fun u => appellMu (u / τ) (v / τ) (-1 / τ)) u :=
      DifferentiableAt.comp (g := fun w => appellMu w (v / τ) (-1 / τ)) u h1 (by fun_prop)
    have h3 : DifferentiableAt ℂ m u :=
      (by fun_prop : DifferentiableAt ℂ
        (fun u : ℂ => 1 / r * cexp (π * I * (u - v) ^ 2 / τ)) u).mul h2
    have h4 : DifferentiableAt ℂ (fun u => appellMu u v τ) u :=
      ((differentiableOn_appellSum hτ v u hu).differentiableAt (hopen.mem_nhds hu)).div_const _
    have h5 : DifferentiableAt ℂ (fun u => mordell (u - v) τ) u :=
      DifferentiableAt.comp (g := fun z => mordell z τ) u (differentiable_mordell hτ _)
        (by fun_prop)
    exact ((h3.add h4).sub (h5.const_mul _)).differentiableWithinAt
  have alg : ∀ r e ϑ k τ : ℂ, r ≠ 0 → e ≠ 0 → ϑ ≠ 0 → r ^ 2 = -I * τ →
      1 / r * e * τ * (-k / (-I * r * e * ϑ)) + -k / ϑ = 0 := by
    intro r e ϑ k τ hr he hϑ h2
    have hI0 : I ≠ 0 := I_ne_zero
    have hτ : τ = I * r ^ 2 := by
      rw [h2]
      linear_combination τ * I_sq
    subst hτ
    field_simp
    ring
  have hG0 : Tendsto (fun u => u * G u) (𝓝[≠] 0) (𝓝 0) := by
    have t1 := tendsto_mul_appellMu hτ v
    have hmap : Tendsto (fun u : ℂ => u / τ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun u : ℂ => u / τ) (𝓝 0) (𝓝 (0 / τ)) :=
          (continuous_id.div_const τ).tendsto 0
        rw [zero_div] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact div_ne_zero hu hτ0
    have t2' := (tendsto_mul_appellMu hτ' (v / τ)).comp hmap
    have hE : Tendsto (fun u : ℂ => 1 / r * cexp (π * I * (u - v) ^ 2 / τ) * τ) (𝓝[≠] 0)
        (𝓝 (1 / r * cexp (π * I * (0 - v) ^ 2 / τ) * τ)) :=
      ((by fun_prop : Continuous fun u : ℂ =>
        1 / r * cexp (π * I * (u - v) ^ 2 / τ) * τ).tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun u => u * m u) (𝓝[≠] 0)
        (𝓝 (1 / r * cexp (π * I * (0 - v) ^ 2 / τ) * τ *
          (-(2 * π * I)⁻¹ / zwegersTheta (v / τ) (-1 / τ)))) :=
      (hE.mul t2').congr fun u => by
        simp only [hm, comp]
        field_simp
    have hmc : Continuous fun z => mordell z τ := (differentiable_mordell hτ).continuous
    have hc : Continuous fun u : ℂ => u * (1 / (2 * I) * mordell (u - v) τ) :=
      continuous_id.mul (continuous_const.mul (hmc.comp (continuous_id.sub continuous_const)))
    have t3 : Tendsto (fun u : ℂ => u * (1 / (2 * I) * mordell (u - v) τ)) (𝓝[≠] 0)
        (𝓝 (0 * (1 / (2 * I) * mordell (0 - v) τ))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := ((t2.add t1).sub t3).congr fun u =>
      show u * m u + u * appellMu u v τ - u * (1 / (2 * I) * mordell (u - v) τ) = u * G u by
        simp only [hG]
        ring
    convert h using 2
    rw [zwegersTheta_inv v hτ, ← hr, zero_sub, neg_sq, zero_mul, sub_zero]
    exact (alg r _ _ _ τ hr0 (Complex.exp_ne_zero _) hθ hr2).symm
  exact quasiElliptic_eq_zero hτ hv hGd hG1 hG2 hG0 (zero_mul _) hu

/-- **Theorem 7.3(3)(a)** (Appell face), reduced to the properties of `R`. Let `u`, `v` be off
the lattice `ℤ + ℤτ`, put `w = u - v`, and let `R(·; ·)` be a function with
`R(w + 1) = -R(w)`, `R(w) + e^{-2πiw - πiτ} R(w + τ) = 2 e^{-πiw - πiτ/4}` and
`(1/√(-iτ)) e^{πiw²/τ} R(w/τ; -1/τ) + R(w; τ) = h(w; τ)`. Then
`μ̂(u, v; τ) = μ(u, v; τ) + (i/2) R(u - v; τ)` satisfies `μ̂(u + 1, v) = -μ̂(u, v)`,
`μ̂(u + τ, v) = -e^{2πi(u - v) + πiτ} μ̂(u, v)` and
`μ̂(u/τ, v/τ; -1/τ) = -√(-iτ) e^{-πi(u - v)²/τ} μ̂(u, v; τ)`: the defects of `μ` and of
`(i/2) R` cancel. -/
theorem appell_completion_of_defect {R : ℂ → ℂ → ℂ} {τ u v : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ periodLattice τ) (hv : v ∉ periodLattice τ)
    (hR1 : R (u - v + 1) τ = -R (u - v) τ)
    (hR2 : R (u - v) τ + cexp (-(2 * π * I * (u - v)) - π * I * τ) * R (u - v + τ) τ =
      2 * cexp (-(π * I * (u - v)) - π * I * τ / 4))
    (hR3 : 1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (u - v) ^ 2 / τ) *
      R ((u - v) / τ) (-1 / τ) + R (u - v) τ = mordell (u - v) τ) :
    appellMu (u + 1) v τ + I / 2 * R (u + 1 - v) τ = -(appellMu u v τ + I / 2 * R (u - v) τ) ∧
      appellMu (u + τ) v τ + I / 2 * R (u + τ - v) τ =
        -cexp (2 * π * I * (u - v) + π * I * τ) * (appellMu u v τ + I / 2 * R (u - v) τ) ∧
      appellMu (u / τ) (v / τ) (-1 / τ) + I / 2 * R (u / τ - v / τ) (-1 / τ) =
        -(-I * τ) ^ (1 / 2 : ℂ) * cexp (-(π * I * (u - v) ^ 2 / τ)) *
          (appellMu u v τ + I / 2 * R (u - v) τ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [appellMu_add_one, show u + 1 - v = u - v + 1 by ring, hR1]
    ring
  · have h1 := appellMu_add_tau hτ hu hv
    have h2 := hR2
    have ew : cexp (2 * π * I * (u - v) + π * I * τ) *
        cexp (-(2 * π * I * (u - v)) - π * I * τ) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      ring
    rw [show u + τ - v = u - v + τ by ring]
    linear_combination cexp (2 * π * I * (u - v) + π * I * τ) * h1 -
      appellMu (u + τ) v τ * ew + I / 2 * cexp (2 * π * I * (u - v) + π * I * τ) * h2 -
      I / 2 * R (u - v + τ) τ * ew
  · have hr0 := sqrt_ne_zero hτ
    have h1 := appell_mordell hτ hu hv
    rw [one_div_two_mul_I] at h1
    have h2 := hR3
    generalize (-I * τ) ^ (1 / 2 : ℂ) = r at hr0 h1 h2 ⊢
    have hrr : r * (1 / r) = 1 := mul_one_div_cancel hr0
    have ee : cexp (π * I * (u - v) ^ 2 / τ) * cexp (-(π * I * (u - v) ^ 2 / τ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [← sub_div]
    linear_combination r * cexp (-(π * I * (u - v) ^ 2 / τ)) * h1 +
      r * cexp (-(π * I * (u - v) ^ 2 / τ)) * (I / 2) * h2 -
      (appellMu (u / τ) (v / τ) (-1 / τ) + I / 2 * R ((u - v) / τ) (-1 / τ)) *
        cexp (π * I * (u - v) ^ 2 / τ) * cexp (-(π * I * (u - v) ^ 2 / τ)) * hrr -
      (appellMu (u / τ) (v / τ) (-1 / τ) + I / 2 * R ((u - v) / τ) (-1 / τ)) * ee

end CompletionMachine
