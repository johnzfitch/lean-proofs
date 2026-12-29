/-
"The Measure Deformation Bridge": the eigenvalues of `T_α` at `k = 3/2`, `L = 4.605` in Section 2
and in Appendix A, the gap ratios `ρ_L(0) = 2.87` and `ρ_L(1) = 6.92`, and Corollary 4.9. The same
table and the eigenvalues of the two operators are in Section 6 of "Mock Modular Forms and the
Geometry of Forgetting: Classical Foundations".

The interval is `[-L, 0]`, as in the paper. `α = 0` is `T_PT`, and `α = 1` is `T_K` in the variable
`t = log y`. All entries of the table in Appendix A are proved to the printed decimals. The
statements about all `α` in `[0, 1]`, for example that `ρ_L` is increasing, are not proved; here
are the five values of `α` of the table.
-/
import EichlerKernel.Spaces
import KernelCertificates.Data.Pt4605
import KernelCertificates.Data.Bridge02
import KernelCertificates.Data.Bridge05
import KernelCertificates.Data.Bridge08
import KernelCertificates.Data.Bridge10
import KernelCertificates.Fidelity

namespace KernelCertificates

open EichlerKernel Set

/-- The eigenvalue `σ_n(α)` of `T_α` on `[-L, 0]` at `k = 3/2`, `L = 4.605`. -/
noncomputable def bridgeSigma (α : ℝ) (n : ℕ) : ℝ := sigma (3 / 2) α (-4.605) 0 n

/-- The gap ratio `ρ_L(α) = σ_0(α)/σ_1(α)` at `k = 3/2`, `L = 4.605`. -/
noncomputable def bridgeRho (α : ℝ) : ℝ := bridgeSigma α 0 / bridgeSigma α 1

/-- **The operators of the paper.** The numbers `bridgeSigma α n` are the eigenvalues of `T_α` on
`L²([-L, 0], e^{-αt} dt)` (Definition 4.1), and for `α = 1` also the eigenvalues of `T_K` on
`L²([ε, 1], y^{k-2} dy)` with `ε = e^{-L}` (Definition 2.1, Operator 1). -/
theorem bridge_operators :
    (∀ α, ∃ ψ, EigenSeq (opA (3 / 2) α (-4.605) 0) (bridgeSigma α) ψ) ∧
    ∃ ψ, EigenSeq (opK (3 / 2) (Real.exp (-4.605)) 1) (bridgeSigma 1) ψ := by
  refine ⟨fun α => exists_eigenSeq_opA (by norm_num) (by norm_num) α, ?_⟩
  have h := exists_eigenSeq_opK (k := 3 / 2) (by norm_num) (Real.exp_pos (-4.605))
    (Real.exp_lt_one_iff.2 (by norm_num))
  rw [Real.log_exp, Real.log_one] at h
  exact h

lemma bridgeSigma_zero (n : ℕ) : bridgeSigma 0 n = sigma (3 / 2) 0 0 4.605 n := by
  rw [bridgeSigma, sigma_zero_eq (by norm_num) (by norm_num)]
  norm_num

lemma bridge_zero : bridgeSigma 0 0 ∈ Icc (1.1103839 : ℝ) 1.1103850 ∧
    bridgeSigma 0 1 ∈ Icc (0.3867556 : ℝ) 0.3867567 ∧
    bridgeSigma 0 2 ∈ Icc (0.1009023 : ℝ) 0.1009035 ∧
    bridgeSigma 0 3 ∈ Icc (0.0234835 : ℝ) 0.0234846 ∧
    bridgeSigma 0 4 ∈ Icc (0.0051830 : ℝ) 0.0051841 := by
  simp only [bridgeSigma_zero]
  exact sigma_pt4605

/-- Bounds in the form of a rounded number. -/
lemma abs_sub_le_of_mem {x lo hi r d : ℝ} (h : x ∈ Icc lo hi) (h1 : r - d ≤ lo)
    (h2 : hi ≤ r + d) : |x - r| ≤ d :=
  abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Appendix A, `α = 0`, and Section 2, Operator 2**: at `k = 3/2`, `L = 4.605` the eigenvalues
`σ_0, …, σ_4` of `T_PT` are `1.110, 0.387, 0.101, 0.023, 0.005`. -/
theorem table_alpha_zero :
    |bridgeSigma 0 0 - 1.110| ≤ 0.0005 ∧ |bridgeSigma 0 1 - 0.387| ≤ 0.0005 ∧
    |bridgeSigma 0 2 - 0.101| ≤ 0.0005 ∧ |bridgeSigma 0 3 - 0.023| ≤ 0.0005 ∧
    |bridgeSigma 0 4 - 0.005| ≤ 0.0005 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := bridge_zero
  exact ⟨abs_sub_le_of_mem a0 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a1 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a2 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a3 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a4 (by norm_num) (by norm_num)⟩

/-- **Appendix A, `α = 0.2`**. -/
theorem table_alpha_two :
    |bridgeSigma (1 / 5) 0 - 1.859| ≤ 0.0005 ∧ |bridgeSigma (1 / 5) 1 - 0.607| ≤ 0.0005 ∧
    |bridgeSigma (1 / 5) 2 - 0.159| ≤ 0.0005 ∧ |bridgeSigma (1 / 5) 3 - 0.037| ≤ 0.0005 ∧
    |bridgeSigma (1 / 5) 4 - 0.008| ≤ 0.0005 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_bridge02
  exact ⟨abs_sub_le_of_mem a0 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a1 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a2 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a3 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a4 (by norm_num) (by norm_num)⟩

/-- **Appendix A, `α = 0.5`**. -/
theorem table_alpha_five :
    |bridgeSigma (1 / 2) 0 - 4.768| ≤ 0.0005 ∧ |bridgeSigma (1 / 2) 1 - 1.190| ≤ 0.0005 ∧
    |bridgeSigma (1 / 2) 2 - 0.311| ≤ 0.0005 ∧ |bridgeSigma (1 / 2) 3 - 0.073| ≤ 0.0005 ∧
    |bridgeSigma (1 / 2) 4 - 0.016| ≤ 0.0005 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_bridge05
  exact ⟨abs_sub_le_of_mem a0 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a1 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a2 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a3 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a4 (by norm_num) (by norm_num)⟩

/-- **Appendix A, `α = 0.8`**. The first number has two decimals. -/
theorem table_alpha_eight :
    |bridgeSigma (4 / 5) 0 - 13.88| ≤ 0.005 ∧ |bridgeSigma (4 / 5) 1 - 2.485| ≤ 0.0005 ∧
    |bridgeSigma (4 / 5) 2 - 0.603| ≤ 0.0005 ∧ |bridgeSigma (4 / 5) 3 - 0.143| ≤ 0.0005 ∧
    |bridgeSigma (4 / 5) 4 - 0.032| ≤ 0.0005 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_bridge08
  exact ⟨abs_sub_le_of_mem a0 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a1 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a2 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a3 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a4 (by norm_num) (by norm_num)⟩

/-- **Appendix A, `α = 1`, and Section 2, Operator 1**: at `k = 3/2`, `L = 4.605` the eigenvalues
`σ_0, …, σ_4` of `T_K` are `29.50, 4.263, 0.947, 0.224, 0.050`. The first number has two
decimals. -/
theorem table_alpha_one :
    |bridgeSigma 1 0 - 29.50| ≤ 0.005 ∧ |bridgeSigma 1 1 - 4.263| ≤ 0.0005 ∧
    |bridgeSigma 1 2 - 0.947| ≤ 0.0005 ∧ |bridgeSigma 1 3 - 0.224| ≤ 0.0005 ∧
    |bridgeSigma 1 4 - 0.050| ≤ 0.0005 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_bridge10
  exact ⟨abs_sub_le_of_mem a0 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a1 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a2 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a3 (by norm_num) (by norm_num),
    abs_sub_le_of_mem a4 (by norm_num) (by norm_num)⟩

/-- **Appendix A, the last column**: the gap ratios `σ_0/σ_1` are `2.87, 3.06, 4.01, 5.58, 6.92` for
`α = 0, 0.2, 0.5, 0.8, 1`. The first and the last are the two ratios of Corollary 4.9. -/
theorem gap_ratios :
    |bridgeRho 0 - 2.87| ≤ 0.005 ∧ |bridgeRho (1 / 5) - 3.06| ≤ 0.005 ∧
    |bridgeRho (1 / 2) - 4.01| ≤ 0.005 ∧ |bridgeRho (4 / 5) - 5.58| ≤ 0.005 ∧
    |bridgeRho 1 - 6.92| ≤ 0.005 := by
  obtain ⟨a0, a1, -⟩ := bridge_zero
  obtain ⟨b0, b1, -⟩ := sigma_bridge02
  obtain ⟨c0, c1, -⟩ := sigma_bridge05
  obtain ⟨d0, d1, -⟩ := sigma_bridge08
  obtain ⟨e0, e1, -⟩ := sigma_bridge10
  refine ⟨abs_div_sub_le ?_ a0 a1 ?_ ?_ ?_ ?_, abs_div_sub_le ?_ b0 b1 ?_ ?_ ?_ ?_,
    abs_div_sub_le ?_ c0 c1 ?_ ?_ ?_ ?_, abs_div_sub_le ?_ d0 d1 ?_ ?_ ?_ ?_,
    abs_div_sub_le ?_ e0 e1 ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- **The gap ratio grows along the table**: `ρ_L(0) < ρ_L(0.2) < ρ_L(0.5) < ρ_L(0.8) < ρ_L(1)`,
and `ρ_L(1)/ρ_L(0) = 2.4` (text after Proposition 4.7). The paper observes numerically that `ρ_L`
is increasing on the whole of `[0, 1]`; this is not proved here. -/
theorem gap_ratio_grows :
    bridgeRho 0 < bridgeRho (1 / 5) ∧ bridgeRho (1 / 5) < bridgeRho (1 / 2) ∧
    bridgeRho (1 / 2) < bridgeRho (4 / 5) ∧ bridgeRho (4 / 5) < bridgeRho 1 ∧
    |bridgeRho 1 / bridgeRho 0 - 2.4| ≤ 0.05 := by
  obtain ⟨a, b, c, d, e⟩ := gap_ratios
  rw [abs_le] at a b c d e
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  exact abs_div_sub_le (lo := 6.915) (hi := 6.925) (lo' := 2.865) (hi' := 2.875) (by norm_num)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **Remark 4.8**: the second gap ratio `σ_1/σ_2` is not monotone in `α` at `k = 3/2`,
`L = 4.605`. It is smaller at `α = 0.2` than at `α = 0`, and larger at `α = 1`. -/
theorem second_gap_not_monotone :
    bridgeSigma (1 / 5) 1 / bridgeSigma (1 / 5) 2 < bridgeSigma 0 1 / bridgeSigma 0 2 ∧
    bridgeSigma 0 1 / bridgeSigma 0 2 < bridgeSigma 1 1 / bridgeSigma 1 2 ∧
    ¬ MonotoneOn (fun α => bridgeSigma α 1 / bridgeSigma α 2) (Icc 0 1) ∧
    ¬ AntitoneOn (fun α => bridgeSigma α 1 / bridgeSigma α 2) (Icc 0 1) := by
  obtain ⟨-, a1, a2, -⟩ := bridge_zero
  obtain ⟨-, b1, b2, -⟩ := sigma_bridge02
  obtain ⟨-, c1, c2, -⟩ := sigma_bridge10
  have ha := abs_le.1 (abs_div_sub_le (r := 3.833) (d := 0.001) (by norm_num) a1 a2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hb := abs_le.1 (abs_div_sub_le (r := 3.813) (d := 0.001) (by norm_num) b1 b2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc := abs_le.1 (abs_div_sub_le (r := 4.5) (d := 0.001) (by norm_num) c1 c2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h1 : bridgeSigma (1 / 5) 1 / bridgeSigma (1 / 5) 2 <
      bridgeSigma 0 1 / bridgeSigma 0 2 := by
    change sigma _ _ _ _ _ / sigma _ _ _ _ _ < _
    linarith [ha.1, hb.2]
  have h2 : bridgeSigma 0 1 / bridgeSigma 0 2 < bridgeSigma 1 1 / bridgeSigma 1 2 := by
    change _ < sigma _ _ _ _ _ / sigma _ _ _ _ _
    linarith [ha.2, hc.1]
  refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
  · exact absurd (h (a := 0) (b := 1 / 5) (by norm_num) (by norm_num) (by norm_num)) (not_le.2 h1)
  · exact absurd (h (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)) (not_le.2 h2)

lemma bridgeSigma_pos (α : ℝ) (n : ℕ) : 0 < bridgeSigma α n :=
  sigma_pos (by norm_num) (by norm_num) α n

/-- With `F_0` given, `F_0/F_1 = F_0 + (1 - F_0) σ_0/σ_1`. -/
lemma fid_ratio_of_fid {σ τ lam F : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hl : 0 < lam)
    (h : fid σ lam = F) : fid σ lam / fid τ lam = F + (1 - F) * (σ / τ) := by
  rw [← h, fid, fid]
  field_simp
  ring

/-- **Corollary 4.9** at `k = 3/2`, `L = 4.605`. Let `λ` and `λ'` be such that the first fidelity is
`F_0 = 0.92` for `T_PT` with `λ` and for `T_K` (`α = 1`) with `λ'`. Then `F_0/F_1` is `1.15` for
`T_PT` and `1.47` for `T_K`, and the second number is `1.28` times the first. -/
theorem conservative_ratio {lam lam' : ℝ} (hl : 0 < lam) (hl' : 0 < lam')
    (h : fid (bridgeSigma 0 0) lam = 0.92) (h' : fid (bridgeSigma 1 0) lam' = 0.92) :
    |fid (bridgeSigma 0 0) lam / fid (bridgeSigma 0 1) lam - 1.15| ≤ 0.005 ∧
    |fid (bridgeSigma 1 0) lam' / fid (bridgeSigma 1 1) lam' - 1.47| ≤ 0.005 ∧
    |fid (bridgeSigma 1 0) lam' / fid (bridgeSigma 1 1) lam' /
      (fid (bridgeSigma 0 0) lam / fid (bridgeSigma 0 1) lam) - 1.28| ≤ 0.005 := by
  obtain ⟨a, -, -, -, b⟩ := gap_ratios
  rw [abs_le] at a b
  rw [fid_ratio_of_fid (bridgeSigma_pos 0 0) (bridgeSigma_pos 0 1) hl h,
    fid_ratio_of_fid (bridgeSigma_pos 1 0) (bridgeSigma_pos 1 1) hl' h']
  change |_ + _ * bridgeRho 0 - _| ≤ _ ∧ |_ + _ * bridgeRho 1 - _| ≤ _ ∧
    |(_ + _ * bridgeRho 1) / (_ + _ * bridgeRho 0) - _| ≤ _
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  exact abs_div_sub_le (lo := 1.4732) (hi := 1.474) (lo' := 1.1492) (hi' := 1.15) (by norm_num)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The two regularizations of `conservative_ratio` exist: `F_0 = 0.92` holds for exactly one
positive `λ`, for every `α`. -/
theorem exists_matched (α : ℝ) : ∃! lam : ℝ, 0 < lam ∧ fid (bridgeSigma α 0) lam = 0.92 := by
  have hs := bridgeSigma_pos α 0
  refine ⟨bridgeSigma α 0 * (0.08 / 0.92), ⟨by positivity, ?_⟩, fun lam h => ?_⟩
  · rw [fid]; field_simp; norm_num
  · obtain ⟨hl, h⟩ := h
    rw [fid, div_eq_iff (by positivity)] at h
    field_simp
    linarith

/-- **Appendix B**: the ratios `σ_2/σ_1, σ_3/σ_1, σ_4/σ_1` of the eigenvalues of `T_PT` at
`k = 3/2`, `L = 4.605` are `0.26, 0.061, 0.013`. -/
theorem elman_ratios :
    |bridgeSigma 0 2 / bridgeSigma 0 1 - 0.26| ≤ 0.005 ∧
    |bridgeSigma 0 3 / bridgeSigma 0 1 - 0.061| ≤ 0.0005 ∧
    |bridgeSigma 0 4 / bridgeSigma 0 1 - 0.013| ≤ 0.0005 := by
  obtain ⟨-, a1, a2, a3, a4⟩ := bridge_zero
  refine ⟨abs_div_sub_le ?_ a2 a1 ?_ ?_ ?_ ?_, abs_div_sub_le ?_ a3 a1 ?_ ?_ ?_ ?_,
    abs_div_sub_le ?_ a4 a1 ?_ ?_ ?_ ?_⟩ <;> norm_num

end KernelCertificates
