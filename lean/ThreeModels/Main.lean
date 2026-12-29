/-
"Three Models, One Forcing", the collected statements: Theorem 6.11 (the transfer datum at weight
`3/2`), Theorem 7.3 (the three symbols and the family `π_{s,3/2}`), and Theorem 7.4, whose informal
version is Theorem 1.2.

The parts are proved in the other files. New here are only the action of the non-trivial element of
the kernel of `Mp₂(ℝ) → SL₂(ℝ)` on the whole principal series, and the comparison of the dilations
of Theorem 5.9 with the group action.
-/
import ThreeModels.Cocycle
import ThreeModels.Comparison
import ThreeModels.Continuation
import ThreeModels.FourierD
import ThreeModels.Representations
import ThreeModels.SelfAdjoint

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology EichlerKernel
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups

/-! ### The kernel of the cover -/

/-- **The non-trivial element of the kernel of `Mp₂(ℝ) → SL₂(ℝ)`**, which is `k̃(2π)`, acts on
`π_{s,k}` by `e^{2πik}`, for every vector and not only the `K̃`-finite ones. -/
theorem inPS_eps {s : ℂ} {k : ℝ} {v : Mp → ℂ} (h : InPS s k v) (g : Mp) :
    v (g * Mp.eps) = exp (2 * Real.pi * k * I) * v g := by
  have h1 : g * Mp.eps = Mp.kUp Real.pi * (Mp.kUp Real.pi * g) := by
    rw [← mul_assoc, ← Mp.kUp_add, ← two_mul, Mp.kUp_two_pi, Mp.eps_comm]
  rw [h1, h.2, h.2, ← mul_assoc, ← exp_add]
  congr 2; ring

/-- On `π_{s,3/2}` it acts by `e^{2πi·3/2} = -1`, so `π_{s,3/2}` does not descend to `SL₂(ℝ)`. -/
theorem inPS_eps_three_halves {s : ℂ} {v : Mp → ℂ} (h : InPS s (3 / 2) v) (g : Mp) :
    v (g * Mp.eps) = -v g := by
  rw [inPS_eps h, show (2 * Real.pi * ((3 / 2 : ℝ) : ℂ) * I) = Real.pi * I + 2 * Real.pi * I by
    push_cast; ring, exp_periodic, exp_pi_mul_I, neg_one_mul]

/-- **The dilations of Theorem 5.9 are the action of `A`**: `(F|ã(r))(τ) = r^{k/2} F(rτ)`,
`k = m/2`. -/
theorem slash_aUp (m : ℤ) {r : ℝ} (hr : 0 < r) (F : ℂ → ℂ) (τ : ℍ) :
    slash m (Mp.aUp r hr) (fun τ => F τ) τ = dil (m / 2) r F τ := by
  rw [slash, Mp.root_aUp, Mp.aUp_act, dil, ← ofReal_zpow, ← Real.rpow_intCast,
    ← Real.rpow_mul hr.le]
  congr 3; push_cast; ring

/-! ### Theorem 7.4 -/

/-- **Theorem 7.4 (the trinity at `k = 3/2`)**, and Theorem 1.2: the formulas (K) for `ξ ≠ 0`, (N)
for `n > 0` and (A), and the statement that none of the representations involved descends to
`SL₂(ℝ)`. The non-trivial element of the kernel of `Mp₂(ℝ) → SL₂(ℝ)` acts by `-1` on `π_{s,3/2}`,
for every `s`, and on `D_{3/2}`, and neither representation is the pullback of a representation of
`SL₂(ℝ)`. For the criterion see `descends_iff`, for the relation of the three symbols to the family
see `unified`. -/
theorem mp2_trinity :
    (∀ ξ : ℝ, ξ ≠ 0 → cStd (1 / 2 + ξ * I) (3 / 2) = Real.pi * 2 ^ (1 - 2 * ξ * I) *
      Gamma (2 * ξ * I) / (Gamma (5 / 4 + ξ * I) * Gamma (-1 / 4 + ξ * I))) ∧
    (∀ n : ℝ, 0 < n → sigma (3 / 2) n = exp (Real.pi / 4 * I) / (√(2 * n) : ℝ)) ∧
    (∀ ξ : ℝ, symb (3 / 2) ξ = ‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2)) ∧
    (∀ (s : ℂ) (v : Mp → ℂ), InPS s (3 / 2) v → ∀ g, v (g * Mp.eps) = -v g) ∧
    (∀ F : ℍ → ℂ, InDH 3 F → lrep 3 Mp.eps F = fun τ => -F τ) ∧
    (∀ s : ℂ, ¬ ∃ ρ : SL(2, ℝ) →* Module.End ℂ (PS s (3 / 2)),
      psRep s (3 / 2) = ρ.comp Mp.proj) ∧
    ¬ ∃ ρ : SL(2, ℝ) →* Module.End ℂ (DS 3), dsRep 3 = ρ.comp Mp.proj :=
  ⟨fun ξ _ => cStd_three_halves ξ, fun _ hn => (sigma_three_halves hn).2, symb_three_halves,
    fun _ _ h => inPS_eps_three_halves h, fun F _ => by rw [lrep_eps]; funext τ; norm_num,
    psRep_three_halves, dsRep_three_halves⟩

/-! ### Theorem 7.3 -/

/-- **Theorem 7.3 (the unified principal series at `k = 3/2`)**, the five parts.

(1) For `Re s > 1/2`, where the integrals converge,
`𝒥_0 v_{s,3/2} = e^{-3πi/4} c(s,3/2) v_{1-s,3/2}` with the closed form of `c`, which is its
continuation, and for `n ≠ 0` the function `𝒥_n v_{s,3/2}` is the Whittaker function with the
constant (N-C). For the values on the unitary axis see
`jacquet_continuation`, `whitVec_three_halves_pos` and `whitVec_three_halves_neg`.
(2) `c(3/4,3/2) = 0`, the `K̃`-finite part of the kernel of `𝒥_0` on `π_{3/4,3/2}` is spanned by the
vectors of the `K̃`-types `3/2 + 2j`, `j ≥ 0`, and the boundary value at `∞` maps the `K̃`-finite
vectors of `D_{3/2}` bijectively onto it; this map commutes with the group.
(3) Every `F` in `D_{3/2}` is `∫_0^∞ φ(n) e^{2πinz} dn`, the Eichler operator multiplies `φ(n)` by
`σ(3/2,n)`, and `∫ |F|² y^{-1/2} dx dy = (2i)^{-1/2} ∫_0^∞ σ(3/2,n) |φ(n)|² dn`.
(4) `⟨U_{e^u} F_0, F_0⟩` is `√2` times the Fourier integral of the `A`-side symbol.
(5) The Mellin pairing of `W_{3/4,iξ}` and `W_{3/4,1/4}` is the `A`-side symbol. -/
theorem unified :
    ((∀ s : ℂ, 1 / 2 < s.re → jacquet 0 (vec s 3) =
        (exp (-(3 * Real.pi / 4) * I) * cStd s (3 / 2)) • vec (1 - s) 3) ∧
      ∀ s : ℂ, 1 / 2 < s.re → ∀ n : ℝ, n ≠ 0 → jacquet n (vec s 3) = whitVec n s 3) ∧
    (cFn (3 / 4) (3 / 2) = 0 ∧
      kerJ = (Submodule.span ℂ (range fun j : ℕ => vec (3 / 4) (3 + 4 * j)) : Set (Mp → ℂ)) ∧
      ∃ Φ : DK 3 →ₗ[ℂ] (Mp → ℂ), (∀ F : DK 3, HasBval 3 F (Φ F)) ∧ Function.Injective Φ ∧
        range Φ = kerJ ∧
        ∀ (h : Mp) (F G : DK 3), (G : ℍ → ℂ) = lrep 3 h F → Φ G = fun g => Φ F (g * h)) ∧
    (∀ F : ℂ → ℂ, InD (3 / 2) F → ∃ φ : ℝ → ℂ, InPhi (3 / 2) φ ∧
      (∀ z : ℂ, 0 < z.im → F z = synth φ z) ∧
      (∀ τ : ℂ, 0 < τ.im →
        eichler (3 / 2) F τ = synth (fun n => sigma (3 / 2) n * φ n) τ) ∧
      ((∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (2 * I) ^ (-1 / 2 : ℂ) *
        ∫ n in Ioi (0 : ℝ), sigma (3 / 2) n * ((‖φ n‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ u : ℝ, ipD (3 / 2) (dil (3 / 2) (Real.exp u) (lowF (3 / 2))) (lowF (3 / 2)) =
      (√2 : ℝ) * ∫ ξ : ℝ, (symb (3 / 2) ξ : ℂ) * exp (ξ * u * I)) ∧
    ∀ ξ : ℝ, ((‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) : ℝ) : ℂ) =
      (√Real.pi : ℝ) / Real.Gamma (3 / 2) * ∫ t in Ioi (0 : ℝ),
        whittaker (3 / 4) (ξ * I) t * whittaker (3 / 4) (1 / 4) t *
          (t : ℂ) ^ (-1 / 2 : ℂ) / t := by
  refine ⟨⟨fun s hs => (cFn_continuation _).2 s hs ▸ jacquet_zero_three_halves s,
    fun s hs n hn => ?_⟩, ⟨?_, ker_jacquet_zero, ?_⟩, fun F hF => ?_, fun u => ?_,
    symbol_eq_pairing⟩
  · funext g; exact jacquet_vec hs 3 hn g
  · have h := (cFn_zero_iff 0).2 (le_refl 0)
    simpa using h
  · obtain ⟨Φ, h1, h2, h3, -⟩ := kernel_eq_lowest_weight
    refine ⟨Φ, h1, h2, h3, fun h F G hG => ?_⟩
    have h4 := (h1 F).lrep h
    rw [← hG] at h4
    exact (h1 G).unique h4
  · obtain ⟨φ, h1, h2, h3, h4⟩ := n_side hF
    exact ⟨φ, h1, h2, fun τ hτ => (h3 τ hτ).2, h4⟩
  · rw [spectral_density (by norm_num)]
    congr 2
    rw [show (1 - 3 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    ring

/-! ### Theorem 6.11 -/

/-- **Theorem 6.11 (the transfer datum at weight `3/2`)**, the eight items.

(1) The vector `v_{s,3/2}` has the right type `e^{3iθ/2}`, and the kernel of the cover acts on it by
`-1`. (2) The value on the unitary axis of the continuation of `𝒥_n v_{s,3/2}` is a non-zero
multiple of `e^{2πinx} e^{3iθ/2} W_{sgn(n)3/4,iξ}(4π|n|y)`. (3), (4) `𝓜_{3/2}` diagonalizes the
Casimir operator `-y²∂_y² - (3/2)y∂_y + 3/16` with the symbol `ξ² + 1/4`. (5) `𝓜_{3/2}` diagonalizes
`T̃_{3/2}` with the symbol `|Γ(3/4+iξ)|²/Γ(3/2)`. (6) The bridge for `n ≠ 0`. (7) The zero mode, for
`ξ ≠ 0`. (8) The defect. -/
theorem transfer_datum (ξ : ℝ) :
    (∀ s : ℂ, RightType (3 / 2) (vec s 3) ∧ ∀ g, vec s 3 (g * Mp.eps) = -vec s 3 g) ∧
    (∀ n x y θ : ℝ, n ≠ 0 → ∀ hy : 0 < y, jacquetConst n (1 / 2 + ξ * I) (3 / 2) ≠ 0 ∧
      whitVec n (1 / 2 + ξ * I) 3 (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
        jacquetConst n (1 / 2 + ξ * I) (3 / 2) * (exp (2 * Real.pi * n * x * I) *
          exp (3 / 2 * θ * I) * whittaker (kap (3 / 2) n) (ξ * I) (4 * Real.pi * |n| * y))) ∧
    (∀ (f : (PA (3 / 2)).domain) (hf : PA (3 / 2) f ∈ (PA (3 / 2)).domain),
      Mk (3 / 2) (PA (3 / 2) ⟨PA (3 / 2) f, hf⟩ + (1 / 4 : ℂ) • (f : HA (3 / 2))) =ᵐ[volume]
        fun ξ : ℝ => ((ξ : ℂ) ^ 2 + 1 / 4) * Mk (3 / 2) (f : HA (3 / 2)) ξ) ∧
    (∀ f : ℝ → ℂ, TwiceDiff f → ∀ y : ℝ, 0 < y →
      pA (3 / 2) (pA (3 / 2) f) y + 1 / 4 * f y = -(y : ℂ) ^ 2 * deriv (deriv f) y -
        3 / 2 * y * deriv f y + 3 / 16 * f y) ∧
    (∃ T : HA (3 / 2) →L[ℂ] HA (3 / 2), (∀ f, T f =ᵐ[petM (3 / 2)] tKer (3 / 2) f) ∧
      ∀ f, Mk (3 / 2) (T f) =ᵐ[volume] fun ξ =>
        ((‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) : ℝ) : ℂ) * Mk (3 / 2) f ξ) ∧
    (∀ (n : ℝ) (u : ℂ), n ≠ 0 → -1 / 2 < u.re →
      ∫ y in Ioi (0 : ℝ), exp (-(2 * Real.pi * |n| * y)) *
        whittaker (kap (3 / 2) n) (ξ * I) (4 * Real.pi * |n| * y) * (y : ℂ) ^ (u - 1) =
        ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) * (Gamma (u + 1 / 2 + ξ * I) *
          Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 1 - kap (3 / 2) n))) ∧
    (ξ ≠ 0 → ∀ w w' w'' : ℝ → ℂ, (∀ y, 0 < y → HasDerivAt w (w' y) y) →
      (∀ y, 0 < y → HasDerivAt w' (w'' y) y) →
      ((∀ y : ℝ, 0 < y → -(y : ℂ) ^ 2 * w'' y = ((ξ : ℂ) ^ 2 + 1 / 4) * w y) ↔
        ∃ C D : ℂ, ∀ y : ℝ, 0 < y →
          w y = C * (y : ℂ) ^ (1 / 2 + ξ * I) + D * (y : ℂ) ^ (1 / 2 - ξ * I))) ∧
    ((symb (3 / 2) ξ : ℂ) = defect ξ * cRaw ξ * cRawS ξ ∧ defect 0 ≠ 1) := by
  have h32 : (((3 : ℤ) : ℝ) / 2) = 3 / 2 := by norm_num
  have hs : ∀ ξ : ℝ, (1 / 2 + ξ * I : ℂ) * (1 - (1 / 2 + ξ * I)) = (ξ : ℂ) ^ 2 + 1 / 4 := by
    intro ξ
    linear_combination -(ξ : ℂ) ^ 2 * I_sq
  refine ⟨fun s => ⟨?_, fun g => ?_⟩, fun n x y θ hn hy => ⟨?_, ?_⟩, fun f hf => ?_,
    fun f hf y hy => ?_,
    ?_, fun n u hn hu => whittaker_mellin_bridge hn _ ξ hu, fun hξ w w' w'' h1 h2 => ?_,
    symb_eq_defect_mul ξ, defect_ne_one⟩
  · have := vec_right s 3
    rwa [h32] at this
  · rw [rightType_eps (vec_right s 3)]; norm_num
  · have := jacquetConst_unitary_ne_zero hn ξ (m := 3) (by decide)
    rwa [h32] at this
  · rw [whitVec_unitary, h32]
    push_cast; ring
  · refine (Mk_casimir f hf).trans (.of_forall fun ξ => ?_)
    simp only
    rw [hs]
  · rw [casimir_eq _ hf hy, recL, V0]
    push_cast; ring
  · obtain ⟨T, h1, h2, -⟩ := beta_diagonalization (k := 3 / 2) (by norm_num)
    refine ⟨T, h1, fun f => (h2 f).trans (.of_forall fun ξ => ?_)⟩
    simp only
    rw [symb_three_halves]
  · have hs' : (1 / 2 + ξ * I : ℂ) ≠ 1 / 2 := fun h => by
      have h3 : (ξ : ℂ) * I = 0 := by linear_combination h
      exact hξ (by simpa using h3)
    have h3 := zero_mode hs' h1 h2
    rw [hs, show (1 - (1 / 2 + ξ * I) : ℂ) = 1 / 2 - ξ * I by ring] at h3
    exact h3

end ThreeModels
