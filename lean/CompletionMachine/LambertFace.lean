/-
"Ramanujan's Completion Machine", Proposition 6.2(1) and Section 11.2, the Lambert / Bessel-Voronoi
face: the smoothed Voronoi identity for the Lambert divisor distribution
`𝒱_θ = ∑_{m,n ≥ 1} sin(2πnθ) δ_{mn}`, and what is proved of Ramanujan's `J₁`-Bessel identity.

The paper quotes the smoothed identity from the companion paper "Two Apparatuses". It is the
theorem `TwoApparatuses.voronoi` of the library `TwoApparatuses`. This file states it in the form of
Section 11.2: with the Mellin transform `Φ̂(1)`, the value `Φ(0)`, the transform
`(𝒲Φ)(y) = 2π ∫_0^∞ Φ(t) J₀(4π√(ty)) dt` and the iterated sum over `m ≥ 1` and `r ≥ 0`. The two
residue terms of Definition 6.1 are the residues of `Φ̂(s) X^s ζ(s) P_θ(s)` at `s = 1` and `s = 0`.

For the sharp cutoff `Φ = 1_{(0,1]}` the file has the kernel `(𝒲Φ)(t) = J₁(4π√t)/√t`, and
Ramanujan's identity in two smoothed forms: after integration against a smooth function of `x`, and
at each point `x > 0` with the terms replaced by their means near `x`. That the double sum of the
terms themselves converges in the order `mn → ∞` is a theorem of Berndt, Kim and Zaharescu, which
the paper quotes. It is not proved here.
-/
import TwoApparatuses.Entry
import TwoApparatuses.Residues

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology SchwartzMap TwoApparatuses HurwitzZeta
open scoped Real ContDiff

variable {θ X : ℝ}

/-- **Proposition 6.2(1)** (Lambert / Bessel-Voronoi face), the smoothed identity of Section 11.2.
Let `0 < θ < 1`, `X > 0`, and let `Φ` be a function on `(0,∞)` that is the restriction of a Schwartz
function on `ℝ`, with the limit `Φ(0)` at `0`. The pairing of the Lambert divisor distribution
`𝒱_θ = ∑_{m,n ≥ 1} sin(2πnθ) δ_{mn}` with `Φ(·/X)` is

  `∑_{m,n ≥ 1} sin(2πnθ) Φ(mn/X) = πX(1/2-θ) Φ̂(1) - (1/4) cot(πθ) Φ(0)`
  `    + (X/2) ∑_{m ≥ 1} ∑_{r ≥ 0} [(𝒲Φ)(Xm(r+θ)) - (𝒲Φ)(Xm(r+1-θ))]`,

a residue term plus the sum of the transform `𝒲Φ` over the dual set `{m(r+θ), m(r+1-θ)}`. The sum
on the left converges absolutely, and so does the double sum on the right, so that it is equal to
the iterated sum. -/
theorem lambert_voronoi (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) {Φ : ℝ → ℂ}
    (hΦ : IsMellinSchwartz Φ) {Φ0 : ℂ} (hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 Φ0)) :
    Summable (fun p : ℕ+ × ℕ+ => (Real.sin (2 * π * p.2 * θ) : ℂ) * Φ (p.1 * p.2 / X)) ∧
    Summable (fun p : ℕ+ × ℕ => weylHankel Φ (X * (p.1 * (p.2 + θ))) -
      weylHankel Φ (X * (p.1 * (p.2 + 1 - θ)))) ∧
    ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * Φ (p.1 * p.2 / X) =
      π * X * (1 / 2 - θ) * mellin Φ 1 - 1 / 4 * Real.cot (π * θ) * Φ0 +
        X / 2 * ∑' m : ℕ+, ∑' r : ℕ, (weylHankel Φ (X * (m * (r + θ))) -
          weylHankel Φ (X * (m * (r + 1 - θ)))) := by
  obtain ⟨s1, s2, h⟩ := voronoi h0 h1 hX hΦ hΦ0
  exact ⟨s1, s2, by rw [h, s2.tsum_prod]⟩

/-- **Proposition 6.2(1)** for a Schwartz function `φ` on `ℝ`: here `Φ̂(1) = ∫_0^∞ φ` and `Φ(0)` is
the value `φ(0)`. -/
theorem lambert_voronoi_schwartz (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) (φ : 𝓢(ℝ, ℂ)) :
    ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * φ (p.1 * p.2 / X) =
      π * X * (1 / 2 - θ) * (∫ t in Ioi (0 : ℝ), φ t) - 1 / 4 * Real.cot (π * θ) * φ 0 +
        X / 2 * ∑' m : ℕ+, ∑' r : ℕ, (weylHankel φ (X * (m * (r + θ))) -
          weylHankel φ (X * (m * (r + 1 - θ)))) := by
  have hc : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
    (φ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (lambert_voronoi h0 h1 hX ⟨φ, fun _ _ => rfl⟩ hc).2.2
  have hM : mellin (φ : ℝ → ℂ) 1 = ∫ t in Ioi (0 : ℝ), φ t := by simp [mellin]
  rwa [hM] at h

/-- **Definition 6.1, degree zero** (the residue map). The two residue terms
`πX(1/2-θ) Φ̂(1)` and `-(1/4) cot(πθ) Φ(0)` of `lambert_voronoi` are the residues at `s = 1` and
`s = 0` of `G(s) = M(s) X^s ζ(s) P_θ(s)`. Here `M` is the continuation of the Mellin transform `Φ̂`
to `Re s > -1`, `s ≠ 0`, and `P_θ(s) = ∑_{n ≥ 1} sin(2πnθ) n^{-s}`, continued to an entire function;
`G` is holomorphic for `Re s > -1` outside these two points. -/
theorem lambert_residues (h0 : 0 < θ) (h1 : θ < 1) (hX : 0 < X) {Φ : ℝ → ℂ}
    (hΦ : IsMellinSchwartz Φ) {Φ0 : ℂ} (hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 Φ0)) : ∃ M : ℂ → ℂ,
    (∀ s : ℂ, 0 < s.re → M s = mellin Φ s) ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => Real.sin (2 * π * θ * n) / (n : ℂ) ^ s) (sinZeta θ s)) ∧
    (∀ s : ℂ, -1 < s.re → s ≠ 0 → s ≠ 1 →
      DifferentiableAt ℂ (fun s => M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s) s) ∧
    Tendsto (fun s => (s - 1) * (M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s)) (𝓝[≠] 1)
      (𝓝 (π * X * (1 / 2 - θ) * mellin Φ 1)) ∧
    Tendsto (fun s => (s - 0) * (M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s)) (𝓝[≠] 0)
      (𝓝 (-(1 / 4 * Real.cot (π * θ) * Φ0))) := by
  obtain ⟨M, hM, -, hP, hG, r1, r0⟩ := voronoi_residues h0 h1 hX hΦ hΦ0
  exact ⟨M, hM, hP, hG, r1, r0⟩

/-- **Section 11.2**, the kernel of the sharp cutoff: for `Φ = 1_{(0,1]}` and `t > 0`,
`(𝒲Φ)(t) = J₁(4π√t)/√t`. -/
theorem lambert_cutoff_kernel {t : ℝ} (ht : 0 < t) :
    weylHankel ((Ioc 0 1).indicator 1) t = J1 (4 * π * √t) / √t :=
  weylHankel_cutoff ht

/-- **Proposition 6.2(1)**, Ramanujan's `J₁`-Bessel identity **in the sense of distributions in
`x`**. Let `0 < θ < 1`, and let `F(y) = ⌊y⌋` for `y ∉ ℤ` and `F(y) = y - 1/2` for `y ∈ ℤ`. For every
smooth function `φ` on `ℝ` with compact support,

  `∫_0^∞ φ(x) ∑_{n ≥ 1} F(x/n) sin(2πnθ) dx =`
  `∫_0^∞ φ(x) (πx(1/2-θ) - (1/4) cot πθ) dx + ∑_{m ≥ 1, r ≥ 0} ∫_0^∞ φ(x) E_{m,r}(x) dx`,

with the terms
`E_{m,r}(x) = (√x/2) [J₁(4π√(m(r+θ)x))/√(m(r+θ)) - J₁(4π√(m(r+1-θ)x))/√(m(r+1-θ))]` of the identity.
The series of the integrals converges absolutely. The identity of the paper is the one without
`φ`, at each `x > 0`, with the double sum in the order `mn → ∞`; it is not proved here. -/
theorem ramanujan_bessel_distribution (h0 : 0 < θ) (h1 : θ < 1) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Summable (fun p : ℕ+ × ℕ => ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x) ∧
    ∫ x in Ioi (0 : ℝ), φ x * lambertSum θ x =
      (∫ x in Ioi (0 : ℝ), φ x * (π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) : ℝ)) +
        ∑' p : ℕ+ × ℕ, ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x :=
  entry_distribution h0 h1 hφ hc

/-- **Proposition 6.2(1)**, Ramanujan's `J₁`-Bessel identity **at a point `x > 0`, with smoothed
terms**. For `0 < θ < 1` and `x > 0` there is a `δ > 0` such that for every smooth even function `ρ`
with `∫ ρ = 1` that vanishes outside `(-δ, δ)`,

  `∑_{n ≥ 1} F(x/n) sin(2πnθ) = πx(1/2-θ) - (1/4) cot πθ + ∑_{m ≥ 1, r ≥ 0} ∫ ρ(t) E_{m,r}(x+t) dt`,

and the double series converges absolutely. In the identity of the paper the terms are
`E_{m,r}(x)` themselves and the double sum is taken in the order `mn → ∞`; that this sum converges
is not proved here. -/
theorem ramanujan_bessel_mean (h0 : 0 < θ) (h1 : θ < 1) {x : ℝ} (hx : 0 < x) : ∃ δ : ℝ, 0 < δ ∧
    ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ t, δ ≤ |t| → ρ t = 0) → (∀ t, ρ (-t) = ρ t) →
      ∫ t, ρ t = 1 →
        Summable (fun p : ℕ+ × ℕ => ∫ t, ρ t * entryTerm θ p (x + t)) ∧
        lambertSum θ x = π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) +
          ∑' p : ℕ+ × ℕ, ∫ t, ρ t * entryTerm θ p (x + t) :=
  entry_mean h0 h1 hx

end CompletionMachine
