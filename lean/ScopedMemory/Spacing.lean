/-
"Scoped Spectral Memory", Section 7.4: the average spacing of the thresholds `L*_n`.

The library `EichlerKernel` proves `L*_n / n → π/ξ_*`, where `σ̂(ξ_*) = λ`. The paper's statement
follows: the average of the first `n` differences `L*_{i+1} - L*_i` tends to `π/ξ_*`. This file adds
what this says about the single differences: if they converge, the limit is `π/ξ_*`. That they
converge is not proved, and the paper does not claim it.
-/
import EichlerKernel.Counting
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace ScopedMemory

open EichlerKernel Finset Filter Topology

/-- **The average spacing of the thresholds** (Section 7.4): the mean of the first `n` differences
`L*_{i+1} - L*_i` tends to `π/ξ_*`, where `σ̂(ξ_*) = λ` and `ξ_* > 0`. -/
theorem Lstar_mean_spacing {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {ξ : ℝ} (hξ : 0 < ξ)
    (h : symb k ξ = lam) :
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, (Lstar k lam (i + 1) - Lstar k lam i)) atTop
      (𝓝 (Real.pi / ξ)) := by
  have h1 := (Lstar_div_tendsto hk hl hξ h).sub (tendsto_const_div_atTop_nhds_zero_nat
    (Lstar k lam 0))
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  rw [sum_range_sub (Lstar k lam)]
  ring

/-- **The single differences** (not in the paper), for a scope with `λ < σ̂(0)`: if the difference
`L*_{n+1} - L*_n` converges for `n → ∞`, its limit is `π/ξ_*` with `σ̂(ξ_*) = λ` and `ξ_* > 0`. The
convergence is a hypothesis; only the convergence of the mean of the differences is proved
(`Lstar_mean_spacing`). -/
theorem Lstar_spacing_of_tendsto {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {ξ : ℝ} (hξ : 0 < ξ)
    (h : symb k ξ = lam) {d : ℝ}
    (hd : Tendsto (fun n => Lstar k lam (n + 1) - Lstar k lam n) atTop (𝓝 d)) :
    d = Real.pi / ξ :=
  tendsto_nhds_unique hd.cesaro (Lstar_mean_spacing hk hl hξ h)

end ScopedMemory
