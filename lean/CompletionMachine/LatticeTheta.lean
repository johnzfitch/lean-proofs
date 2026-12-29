/-
"Ramanujan's Completion Machine", Section 11.3 (Appell / Mordell face), preparations for
Proposition 6.2(2): the lattice `ℤ + ℤτ`, Liouville's theorem for functions with the periods
`1` and `τ`, and the Jacobi theta function
`ϑ(v; τ) = ∑_{ν ∈ ℤ + 1/2} e^{πiν²τ + 2πiν(v + 1/2)}` of equation (25).

The paper uses `ϑ` in the definition of the Appell-Lerch sum. The
laws of `ϑ` under `v ↦ v + 1`, `v ↦ v + τ`, `v ↦ -v` and `(v, τ) ↦ (v/τ, -1/τ)` are read off from
those of Mathlib's `jacobiTheta₂`, since `ϑ(v; τ) = e^{πiτ/4 + πi(v + 1/2)} θ(v + 1/2 + τ/2, τ)`.
The last theorem, `quasiElliptic_eq_zero`, is the uniqueness argument behind
Proposition 6.2(2): a function `G` that is holomorphic off the lattice, has no pole at the
lattice after multiplication by `ϑ(u - w)`, and satisfies `G(u + 1) = -G(u)` and
`G(u + τ) = -e^{2πi(u - w) + πiτ} G(u)`, is zero. The proof multiplies `G` by `ϑ(u - w)`,
removes the singularities, and applies Liouville's theorem.
-/
import CompletionMachine.ThetaConstants
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

namespace CompletionMachine

open Complex Filter Topology Set Function
open scoped Real

/-! ### The lattice -/

/-- The lattice `ℤ + ℤτ`. -/
def periodLattice (τ : ℂ) : Set ℂ := {u | ∃ m n : ℤ, u = m + n * τ}

lemma zero_mem_periodLattice (τ : ℂ) : (0 : ℂ) ∈ periodLattice τ := ⟨0, 0, by simp⟩

lemma add_one_mem_periodLattice {τ u : ℂ} : u + 1 ∈ periodLattice τ ↔ u ∈ periodLattice τ := by
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m - 1, n, by push_cast; linear_combination h⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m + 1, n, by push_cast; linear_combination h⟩

lemma add_tau_mem_periodLattice {τ u : ℂ} : u + τ ∈ periodLattice τ ↔ u ∈ periodLattice τ := by
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n - 1, by push_cast; linear_combination h⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m, n + 1, by push_cast; linear_combination h⟩

lemma neg_mem_periodLattice {τ u : ℂ} : -u ∈ periodLattice τ ↔ u ∈ periodLattice τ := by
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨-m, -n, by push_cast; linear_combination -h⟩
  · rintro ⟨m, n, h⟩
    exact ⟨-m, -n, by push_cast; linear_combination -h⟩

/-- `u/τ` lies in the lattice of `-1/τ` exactly if `u` lies in the lattice of `τ`. -/
lemma div_mem_periodLattice {τ u : ℂ} (hτ : τ ≠ 0) :
    u / τ ∈ periodLattice (-1 / τ) ↔ u ∈ periodLattice τ := by
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨-n, m, ?_⟩
    rw [div_eq_iff hτ] at h
    rw [h]; push_cast; field_simp; ring
  · rintro ⟨m, n, h⟩
    refine ⟨n, -m, ?_⟩
    rw [h]; push_cast; field_simp; ring

lemma mem_periodLattice_iff {τ u : ℂ} (hτ : 0 < τ.im) : u ∈ periodLattice τ ↔
    u.im / τ.im ∈ range ((↑) : ℤ → ℝ) ∧ u.re - u.im / τ.im * τ.re ∈ range ((↑) : ℤ → ℝ) := by
  constructor
  · rintro ⟨m, n, rfl⟩
    have h1 : ((m : ℂ) + n * τ).im / τ.im = n := by simp [hτ.ne']
    exact ⟨⟨n, h1.symm⟩, ⟨m, by rw [h1]; simp⟩⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simp only [add_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero]
      rw [hm, hn]; ring
    · simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hn]; field_simp

lemma isClosed_periodLattice {τ : ℂ} (hτ : 0 < τ.im) : IsClosed (periodLattice τ) := by
  have h : periodLattice τ = (fun u : ℂ => u.im / τ.im) ⁻¹' range ((↑) : ℤ → ℝ) ∩
      (fun u : ℂ => u.re - u.im / τ.im * τ.re) ⁻¹' range ((↑) : ℤ → ℝ) :=
    Set.ext fun u => mem_periodLattice_iff hτ
  rw [h]
  exact (Real.isClosed_range_intCast.preimage (by fun_prop)).inter
    (Real.isClosed_range_intCast.preimage (by fun_prop))

/-- A point of the lattice of norm less than `1` and less than `Im τ` is `0`. -/
lemma eq_zero_of_mem_periodLattice {τ u : ℂ} (hτ : 0 < τ.im) (hu : u ∈ periodLattice τ)
    (h1 : ‖u‖ < 1) (h2 : ‖u‖ < τ.im) : u = 0 := by
  obtain ⟨m, n, rfl⟩ := hu
  have hn : n = 0 := by
    have h3 : |((m : ℂ) + n * τ).im| < τ.im := (abs_im_le_norm _).trans_lt h2
    have h4 : ((m : ℂ) + n * τ).im = n * τ.im := by simp
    rw [h4, abs_mul, abs_of_pos hτ] at h3
    have h5 : |(n : ℝ)| < 1 := by
      by_contra h
      nlinarith [not_lt.1 h]
    have h6 : |n| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 h6
  subst hn
  have hm : m = 0 := by
    have h3 : ‖(m : ℂ)‖ < 1 := by simpa using h1
    rw [Complex.norm_intCast] at h3
    have h6 : |m| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 h6
  subst hm
  simp

/-! ### Functions with the periods `1` and `τ` -/

lemma periodic_lattice {τ : ℂ} {E : ℂ → ℂ} (h1 : ∀ u, E (u + 1) = E u)
    (h2 : ∀ u, E (u + τ) = E u) (m n : ℤ) (u : ℂ) : E (u + (m + n * τ)) = E u := by
  have p1 : Function.Periodic E 1 := h1
  have p2 : Function.Periodic E τ := h2
  have e1 := p1.int_mul m (u + n * τ)
  have e2 := p2.int_mul n u
  rw [mul_one] at e1
  rw [show u + (m + n * τ) = u + n * τ + m by ring, e1, e2]

/-- **Liouville's theorem for doubly periodic functions.** An entire function with the periods
`1` and `τ`, `Im τ > 0`, is constant. -/
theorem elliptic_const {τ : ℂ} (hτ : 0 < τ.im) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (h1 : ∀ u, E (u + 1) = E u) (h2 : ∀ u, E (u + τ) = E u) (u w : ℂ) : E u = E w := by
  refine hE.apply_eq_apply_of_bounded ?_ u w
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * τ) '' (Icc 0 1 ×ˢ Icc 0 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := (hK.image hE.continuous).isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro _ ⟨z, rfl⟩
  set y : ℝ := z.im / τ.im with hy
  set x : ℝ := z.re - y * τ.re with hx
  have hz : z = (Int.fract x : ℝ) + (Int.fract y : ℝ) * τ + ((⌊x⌋ : ℤ) + (⌊y⌋ : ℤ) * τ) := by
    have h3 : z = (x : ℂ) + y * τ := by
      refine Complex.ext ?_ ?_
      · simp [hx]
      · simp [hy, hτ.ne']
    have h4 : (x : ℂ) = (Int.fract x : ℝ) + (⌊x⌋ : ℤ) := by
      rw [← Int.fract_add_floor x]; push_cast; simp
    have h5 : (y : ℂ) = (Int.fract y : ℝ) + (⌊y⌋ : ℤ) := by
      rw [← Int.fract_add_floor y]; push_cast; simp
    rw [h3]
    conv_lhs => rw [h4, h5]
    ring
  rw [hz, periodic_lattice h1 h2]
  exact hC _ ⟨_, ⟨(Int.fract x, Int.fract y),
    ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩⟩,
    rfl⟩, rfl⟩

/-- Near `0`, the only point of the lattice is `0`. -/
lemma eq_zero_of_mem_ball {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (min 1 τ.im)) (hL : z ∈ periodLattice τ) : z = 0 := by
  have hz' : ‖z‖ < min 1 τ.im := by simpa using hz
  exact eq_zero_of_mem_periodLattice hτ hL (hz'.trans_le (min_le_left _ _))
    (hz'.trans_le (min_le_right _ _))

lemma eventually_notMem_periodLattice {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ periodLattice τ := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min one_pos hτ)),
    self_mem_nhdsWithin] with u hu hu0 hL
  exact hu0 (eq_zero_of_mem_ball hτ hu hL)

/-- **Liouville's theorem for doubly periodic functions, with removable singularities.** A
function that is holomorphic off the lattice `ℤ + ℤτ`, has the periods `1` and `τ` there, and
satisfies `u E(u) → 0` as `u → 0`, takes the same value at all points off the lattice. -/
theorem elliptic_const_of_tendsto {τ : ℂ} (hτ : 0 < τ.im) {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E (periodLattice τ)ᶜ)
    (h1 : ∀ u ∉ periodLattice τ, E (u + 1) = E u)
    (h2 : ∀ u ∉ periodLattice τ, E (u + τ) = E u)
    (h0 : Tendsto (fun u => u * E u) (𝓝[≠] 0) (𝓝 0)) {u w : ℂ}
    (hu : u ∉ periodLattice τ) (hw : w ∉ periodLattice τ) : E u = E w := by
  classical
  set ℓ : ℂ := limUnder (𝓝[≠] (0 : ℂ)) E with hℓ
  set F : ℂ → ℂ := fun u => if u ∈ periodLattice τ then ℓ else E u with hF
  have hF1 : ∀ u, F (u + 1) = F u := fun u => by
    by_cases hu : u ∈ periodLattice τ
    · simp [hF, hu, add_one_mem_periodLattice.2 hu]
    · simp [hF, hu, mt add_one_mem_periodLattice.1 hu, h1 u hu]
  have hF2 : ∀ u, F (u + τ) = F u := fun u => by
    by_cases hu : u ∈ periodLattice τ
    · simp [hF, hu, add_tau_mem_periodLattice.2 hu]
    · simp [hF, hu, mt add_tau_mem_periodLattice.1 hu, h2 u hu]
  have hopen : IsOpen (periodLattice τ)ᶜ := (isClosed_periodLattice hτ).isOpen_compl
  have hr0 : 0 < min 1 τ.im := lt_min one_pos hτ
  have hd0 : DifferentiableAt ℂ F 0 := by
    have hd : DifferentiableOn ℂ E (Metric.ball 0 (min 1 τ.im) \ {0}) :=
      hE.mono fun z hz hL => hz.2 (eq_zero_of_mem_ball hτ hz.1 hL)
    have ho : (fun z => E z - E 0) =o[𝓝[≠] (0 : ℂ)] fun z => (z - 0)⁻¹ := by
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with z hz h
        rw [sub_zero, inv_eq_zero] at h
        exact absurd h hz)]
      have h3 : Tendsto (fun z : ℂ => z * E 0) (𝓝[≠] 0) (𝓝 0) := by
        have h4 : Tendsto (fun z : ℂ => z * E 0) (𝓝 0) (𝓝 (0 * E 0)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      have h5 := h0.sub h3
      rw [sub_zero] at h5
      refine h5.congr fun z => ?_
      rw [sub_zero, div_inv_eq_mul]
      ring
    refine ((Complex.differentiableOn_update_limUnder_of_isLittleO (Metric.ball_mem_nhds 0 hr0)
      hd ho).differentiableAt (Metric.ball_mem_nhds 0 hr0)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [hF, zero_mem_periodLattice, hℓ]
    · have hzL : z ∉ periodLattice τ := fun hL => hz0 (eq_zero_of_mem_ball hτ hz hL)
      simp [hF, hzL, update_of_ne hz0]
  have hdiff : Differentiable ℂ F := by
    intro z
    by_cases hz : z ∈ periodLattice τ
    · obtain ⟨m, n, rfl⟩ := hz
      have e : F = fun u => F (u - (m + n * τ)) := funext fun u => by
        have h3 := periodic_lattice hF1 hF2 m n (u - (m + n * τ))
        rw [sub_add_cancel] at h3
        exact h3
      rw [e]
      exact DifferentiableAt.comp (g := F) _ (by simpa using hd0) (by fun_prop)
    · refine ((hE z hz).differentiableAt (hopen.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with y hy
      simp [hF, show y ∉ periodLattice τ from hy]
  have h7 := elliptic_const hτ hdiff hF1 hF2 u w
  simpa [hF, hu, hw] using h7

/-! ### The theta function -/

/-- The Jacobi theta function `ϑ(v; τ) = ∑_{ν ∈ ℤ + 1/2} e^{πiν²τ + 2πiν(v + 1/2)}` in the
definition (25) of the Appell-Lerch sum, with `ν = n + 1/2`. -/
noncomputable def zwegersTheta (v τ : ℂ) : ℂ :=
  ∑' n : ℤ, cexp (π * I * (n + 1 / 2) ^ 2 * τ + 2 * π * I * (n + 1 / 2) * (v + 1 / 2))

/-- `ϑ(v; τ) = e^{πiτ/4 + πi(v + 1/2)} θ(v + 1/2 + τ/2, τ)` with Mathlib's
`θ(z, τ) = ∑_n e^{2πinz + πin²τ}`. -/
theorem zwegersTheta_eq (v τ : ℂ) : zwegersTheta v τ =
    cexp (π * I * τ / 4 + π * I * (v + 1 / 2)) * jacobiTheta₂ (v + 1 / 2 + τ / 2) τ := by
  rw [zwegersTheta, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- `ϑ(v + 1) = -ϑ(v)`. -/
theorem zwegersTheta_add_one (v τ : ℂ) : zwegersTheta (v + 1) τ = -zwegersTheta v τ := by
  rw [zwegersTheta_eq, zwegersTheta_eq, show v + 1 + 1 / 2 + τ / 2 = v + 1 / 2 + τ / 2 + 1 by ring,
    jacobiTheta₂_add_left, show (π : ℂ) * I * τ / 4 + π * I * (v + 1 + 1 / 2) =
      π * I * τ / 4 + π * I * (v + 1 / 2) + π * I by ring, exp_add_pi_mul_I]
  ring

/-- `ϑ(v + τ) = -e^{-πiτ - 2πiv} ϑ(v)`. -/
theorem zwegersTheta_add_tau (v τ : ℂ) :
    zwegersTheta (v + τ) τ = -cexp (-π * I * τ - 2 * π * I * v) * zwegersTheta v τ := by
  rw [zwegersTheta_eq, zwegersTheta_eq, show v + τ + 1 / 2 + τ / 2 = v + 1 / 2 + τ / 2 + τ by ring,
    jacobiTheta₂_add_left', ← mul_assoc, ← mul_assoc, ← Complex.exp_add, neg_mul,
    ← exp_sub_pi_mul_I, ← Complex.exp_add]
  congr 2
  ring

/-- `ϑ(-v) = -ϑ(v)`. -/
theorem zwegersTheta_neg (v τ : ℂ) : zwegersTheta (-v) τ = -zwegersTheta v τ := by
  rw [zwegersTheta, zwegersTheta, ← tsum_neg, ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Equiv.subLeft_apply, ← exp_sub_pi_mul_I,
    ← Complex.exp_periodic.sub_int_mul_eq (-n)]
  congr 1
  push_cast
  ring

theorem zwegersTheta_zero (τ : ℂ) : zwegersTheta 0 τ = 0 := by
  have h := zwegersTheta_neg 0 τ
  rw [neg_zero] at h
  exact self_eq_neg.1 h

theorem differentiable_zwegersTheta {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ fun v => zwegersTheta v τ := by
  rw [funext fun v => zwegersTheta_eq v τ]
  intro v
  have h1 : DifferentiableAt ℂ (fun z => jacobiTheta₂ z τ) (v + 1 / 2 + τ / 2) :=
    differentiableAt_jacobiTheta₂_fst _ hτ
  have h2 : DifferentiableAt ℂ (fun v : ℂ => v + 1 / 2 + τ / 2) v := by fun_prop
  exact (by fun_prop : DifferentiableAt ℂ
    (fun v : ℂ => cexp (π * I * τ / 4 + π * I * (v + 1 / 2))) v).mul
    (DifferentiableAt.comp (g := fun z => jacobiTheta₂ z τ) v h1 h2)

/-- `ϑ(·; τ)` is not identically zero: its value at `-1/2 - τ/2` is a multiple of `θ(0, τ)`. -/
theorem zwegersTheta_ne_zero_at {τ : ℂ} (hτ : 0 < τ.im) :
    zwegersTheta (-(1 / 2) - τ / 2) τ ≠ 0 := by
  rw [zwegersTheta_eq, show -(1 / 2 : ℂ) - τ / 2 + 1 / 2 + τ / 2 = 0 by ring,
    ← jacobiTheta_eq_jacobiTheta₂]
  exact mul_ne_zero (Complex.exp_ne_zero _) (jacobiTheta_ne_zero hτ)

/-- `ϑ(v/τ; -1/τ) = -i √(-iτ) e^{πiv²/τ} ϑ(v; τ)`. -/
theorem zwegersTheta_inv (v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zwegersTheta (v / τ) (-1 / τ) =
      -I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * v ^ 2 / τ) * zwegersTheta v τ := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hr : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    simp [hτ0]
  set z : ℂ := v + 1 / 2 + τ / 2 with hz
  have h1 := jacobiTheta₂_functional_equation z τ
  have h2 := jacobiTheta₂_add_left' (z / τ) (-1 / τ)
  have h3 : jacobiTheta₂ (z / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta₂ z τ := by
    rw [h1, show cexp (π * I * z ^ 2 / τ) = (cexp (-π * I * z ^ 2 / τ))⁻¹ by
      rw [← Complex.exp_neg]; congr 1; ring]
    field_simp
  rw [zwegersTheta_eq, zwegersTheta_eq, show v / τ + 1 / 2 + -1 / τ / 2 = z / τ + -1 / τ by
    rw [hz]; field_simp; ring, h2, h3, ← hz]
  have e : cexp (π * I * (-1 / τ) / 4 + π * I * (v / τ + 1 / 2)) *
      (cexp (-π * I * (-1 / τ + 2 * (z / τ))) * cexp (π * I * z ^ 2 / τ)) =
      -I * cexp (π * I * v ^ 2 / τ) * cexp (π * I * τ / 4 + π * I * (v + 1 / 2)) := by
    rw [← exp_neg_pi_div_two_mul_I, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    rw [hz]
    field_simp
    ring
  linear_combination (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ z τ * e

/-! ### Uniqueness -/

/-- Let `w` be a point off the lattice `ℤ + ℤτ`. Let `G` be holomorphic off the lattice, with
`G(u + 1) = -G(u)` and `G(u + τ) = -e^{2πi(u - w) + πiτ} G(u)`, and with `u G(u) → c` as
`u → 0`, where `c ϑ(w; τ) = 0`. Then `G` is zero off the lattice. -/
theorem quasiElliptic_eq_zero {τ w : ℂ} (hτ : 0 < τ.im) (hw : w ∉ periodLattice τ) {G : ℂ → ℂ}
    {c : ℂ} (hG : DifferentiableOn ℂ G (periodLattice τ)ᶜ)
    (h1 : ∀ u ∉ periodLattice τ, G (u + 1) = -G u)
    (h2 : ∀ u ∉ periodLattice τ,
      G (u + τ) = -cexp (2 * π * I * (u - w) + π * I * τ) * G u)
    (h0 : Tendsto (fun u => u * G u) (𝓝[≠] 0) (𝓝 c)) (hc : c * zwegersTheta w τ = 0)
    {u : ℂ} (hu : u ∉ periodLattice τ) : G u = 0 := by
  have hθ : Differentiable ℂ fun u => zwegersTheta (u - w) τ :=
    (differentiable_zwegersTheta hτ).comp (differentiable_id.sub_const w)
  set E : ℂ → ℂ := fun u => G u * zwegersTheta (u - w) τ with hE
  have hopen : IsOpen (periodLattice τ)ᶜ := (isClosed_periodLattice hτ).isOpen_compl
  have hEd : DifferentiableOn ℂ E (periodLattice τ)ᶜ := hG.mul hθ.differentiableOn
  have hE1 : ∀ u ∉ periodLattice τ, E (u + 1) = E u := fun u hu => by
    simp only [hE]
    rw [h1 u hu, show u + 1 - w = u - w + 1 by ring, zwegersTheta_add_one]
    ring
  have hE2 : ∀ u ∉ periodLattice τ, E (u + τ) = E u := fun u hu => by
    simp only [hE]
    rw [h2 u hu, show u + τ - w = u - w + τ by ring, zwegersTheta_add_tau]
    have e : cexp (2 * π * I * (u - w) + π * I * τ) *
        cexp (-π * I * τ - 2 * π * I * (u - w)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      ring
    linear_combination G u * zwegersTheta (u - w) τ * e
  have hE0 : Tendsto (fun u => u * E u) (𝓝[≠] 0) (𝓝 0) := by
    have h3 : Tendsto (fun u => zwegersTheta (u - w) τ) (𝓝[≠] 0)
        (𝓝 (zwegersTheta (0 - w) τ)) :=
      (hθ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := h0.mul h3
    rw [zero_sub, zwegersTheta_neg, mul_neg, hc, neg_zero] at h4
    refine h4.congr fun u => ?_
    simp only [hE]
    ring
  have hconst : ∀ z ∉ periodLattice τ, E z = 0 := fun z hz => by
    rw [elliptic_const_of_tendsto hτ hEd hE1 hE2 hE0 hz hw]
    simp only [hE, sub_self, zwegersTheta_zero, mul_zero]
  have hne : ∀ᶠ z in 𝓝[≠] u, zwegersTheta (z - w) τ ≠ 0 := by
    rcases (hθ.analyticAt u).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h5 : (fun u => zwegersTheta (u - w) τ) = fun _ => 0 :=
        AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hθ.analyticAt z)
          (fun z _ => analyticAt_const) h
      have h6 := congrFun h5 (w + (-(1 / 2) - τ / 2))
      simp only [add_sub_cancel_left] at h6
      exact zwegersTheta_ne_zero_at hτ h6
    · exact h
  have hev : ∀ᶠ z in 𝓝[≠] u, G z = 0 := by
    filter_upwards [hne, nhdsWithin_le_nhds (hopen.mem_nhds hu)] with z hz hzL
    have h7 := hconst z hzL
    simp only [hE] at h7
    exact (mul_eq_zero.1 h7).resolve_right hz
  have hcont : Tendsto G (𝓝[≠] u) (𝓝 (G u)) :=
    ((hG u hu).continuousWithinAt.continuousAt (hopen.mem_nhds hu)).tendsto.mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm))

end CompletionMachine
