/-
The fidelities `F_n = σ_n/(σ_n + λ)` of `T_PT` at `k = 3/2`, and what it takes to check a printed
row of a table. The papers print a number `r` with `j` decimals; here this is read as
`|F_n - r| ≤ 10^{-j}/2`. A mode is called resolved if `F_n ≥ 1/2`, and the number of resolved modes
is part of the row.

`σ_n` increases with the length `L` (`EichlerKernel.sigma_strictMonoOn`). So bounds for `σ_n` at
`L₁` and `L₂` give the row for every `L` between `L₁` and `L₂`. This is used where a paper prints
both `L` and a rounded `e^L`: the row is then right for both readings.
-/
import EichlerKernel.Thresholds
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel Set

/-- The fidelity `F_n = σ_n/(σ_n + λ)` for `T_PT` with `k = 3/2` on an interval of length `L`. -/
noncomputable def ptFid (L lam : ℝ) (n : ℕ) : ℝ := fid (sigma (3 / 2) 0 0 L n) lam

/-- **A row of a table**: `F_0, …, F_3` agree with the printed numbers `r` up to `d`, and exactly
the first `N` modes have `F_n ≥ 1/2`. -/
def IsRow (L lam : ℝ) (r : Fin 4 → ℝ) (d : ℝ) (N : ℕ) : Prop :=
  (∀ i : Fin 4, |ptFid L lam i - r i| ≤ d) ∧ ∀ n, 1 / 2 ≤ ptFid L lam n ↔ n < N

lemma sigma_mono_length {L₁ L₂ : ℝ} (h0 : 0 < L₁) (h : L₁ ≤ L₂) (n : ℕ) :
    sigma (3 / 2) 0 0 L₁ n ≤ sigma (3 / 2) 0 0 L₂ n :=
  (sigma_strictMonoOn (by norm_num) n).monotoneOn h0 (h0.trans_le h) h

/-- `|F - r| ≤ d` from `lo ≤ σ ≤ hi`, with the divisions removed. -/
lemma abs_fid_sub_le {σ lo hi lam r d : ℝ} (hl : 0 < lam) (h0 : 0 ≤ lo) (h1 : lo ≤ σ)
    (h2 : σ ≤ hi) (h3 : (r - d) * (lo + lam) ≤ lo) (h4 : hi ≤ (r + d) * (hi + lam)) :
    |fid σ lam - r| ≤ d := by
  obtain ⟨h5, h6⟩ := fid_bounds hl h0 ⟨h1, h2⟩
  rw [← le_div_iff₀ (by linarith)] at h3
  rw [← div_le_iff₀ (by linarith)] at h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The number of modes with `σ_n ≥ λ` is `N` if `σ_N < λ` and, for `N > 0`, `λ ≤ σ_{N-1}`. -/
lemma resolved_iff {L lam : ℝ} (hL : 0 < L) (hl : 0 < lam) {N : ℕ}
    (h1 : ∀ n < N, lam ≤ sigma (3 / 2) 0 0 L n) (h2 : sigma (3 / 2) 0 0 L N < lam) (n : ℕ) :
    1 / 2 ≤ ptFid L lam n ↔ n < N := by
  rw [ptFid, half_le_fid (sigma_pos (by norm_num) hL 0 n) hl]
  refine ⟨fun h => ?_, h1 n⟩
  by_contra! hn
  exact absurd h (not_le.2 (((sigma_strictAnti (by norm_num) hL 0).antitone hn).trans_lt h2))

/-- A row for all `L` between `L₁` and `L₂`. -/
lemma isRow_of_bounds {L₁ L₂ L lam d : ℝ} {r lo hi : Fin 4 → ℝ} {N : ℕ} (h0 : 0 < L₁)
    (hL : L ∈ Icc L₁ L₂) (hl : 0 < lam) (hlo : ∀ i, 0 ≤ lo i)
    (h1 : ∀ i : Fin 4, lo i ≤ sigma (3 / 2) 0 0 L₁ i)
    (h2 : ∀ i : Fin 4, sigma (3 / 2) 0 0 L₂ i ≤ hi i)
    (h3 : ∀ i, (r i - d) * (lo i + lam) ≤ lo i ∧ hi i ≤ (r i + d) * (hi i + lam))
    (hN : ∀ n < N, lam ≤ sigma (3 / 2) 0 0 L₁ n) (hN' : sigma (3 / 2) 0 0 L₂ N < lam) :
    IsRow L lam r d N := by
  have hL0 := h0.trans_le hL.1
  exact ⟨fun i => abs_fid_sub_le hl (hlo i) ((h1 i).trans (sigma_mono_length h0 hL.1 i))
    ((sigma_mono_length hL0 hL.2 i).trans (h2 i)) (h3 i).1 (h3 i).2,
    resolved_iff hL0 hl (fun n hn => (hN n hn).trans (sigma_mono_length h0 hL.1 n))
      ((sigma_mono_length hL0 hL.2 N).trans_lt hN')⟩

/-- Bounds for a quotient of two fidelities. -/
lemma abs_fid_div_sub_le {σ τ lo hi lo' hi' lam r d : ℝ} (hl : 0 < lam) (h0 : 0 ≤ lo)
    (h0' : 0 < lo') (h : σ ∈ Icc lo hi) (h' : τ ∈ Icc lo' hi')
    (h1 : (r - d) * (hi' / (hi' + lam)) ≤ lo / (lo + lam))
    (h2 : hi / (hi + lam) ≤ (r + d) * (lo' / (lo' + lam))) (hr : 0 ≤ r - d) (hd : 0 ≤ d) :
    |fid σ lam / fid τ lam - r| ≤ d := by
  obtain ⟨a1, a2⟩ := fid_bounds hl h0 h
  obtain ⟨b1, b2⟩ := fid_bounds hl h0'.le h'
  have h3 : 0 < fid τ lam := lt_of_lt_of_le (by positivity) b1
  have h4 : r - d ≤ fid σ lam / fid τ lam := by
    rw [le_div_iff₀ h3]
    exact ((mul_le_mul_of_nonneg_left b2 hr).trans h1).trans a1
  have h5 : fid σ lam / fid τ lam ≤ r + d := by
    rw [div_le_iff₀ h3]
    exact (a2.trans h2).trans (mul_le_mul_of_nonneg_left b1 (by linarith))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Bounds for a quotient of two eigenvalues. -/
lemma abs_div_sub_le {σ τ lo hi lo' hi' r d : ℝ} (h0' : 0 < lo') (h : σ ∈ Icc lo hi)
    (h' : τ ∈ Icc lo' hi') (h1 : (r - d) * hi' ≤ lo) (h2 : hi ≤ (r + d) * lo') (hr : 0 ≤ r - d)
    (hd : 0 ≤ d) : |σ / τ - r| ≤ d := by
  have h3 : 0 < τ := h0'.trans_le h'.1
  have h4 : r - d ≤ σ / τ := by
    rw [le_div_iff₀ h3]
    exact ((mul_le_mul_of_nonneg_left h'.2 hr).trans h1).trans h.1
  have h5 : σ / τ ≤ r + d := by
    rw [div_le_iff₀ h3]
    exact (h.2.trans h2).trans (mul_le_mul_of_nonneg_left h'.1 (by linarith))
  exact abs_le.2 ⟨by linarith, by linarith⟩

end KernelCertificates
