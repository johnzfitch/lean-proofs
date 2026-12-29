/-
"The Weight-Four Datum", Section "Open problems", (O2), first half: the sharp lower bound for
`η` is `-2`. For linearly independent `a, b, c` in `V`, over `ℝ`,

  `-2 ≤ η = M₁/M₀`,  equivalently `w₂₇₃ ≤ ¾ M₀`,  equivalently `w₁₀₅₃ ≥ ¼ M₀`,

and equality holds for `a = diag(0, 1, -1)` and `b`, `c` with the entries `1` and `u` in the place
`(1, 2)` (rows and columns counted from 0), `u` an imaginary unit. Together with Theorem H.2 the
values of `η` on linearly independent triples are exactly the interval `[-2, ½]` (`eta_range`).

The paper proves the bound for orthonormal `a, b, c` from `‖D x‖ ≤ ‖D‖ ‖x‖` (Lemma 6.2). The proof
here is that of Theorem H.2 with another combination of the moments. In the good frame of
`exists_good_basis` and `exists_frame`, with `σ = ∑ δᵢ²`, `sᵢ`, `tᵢ`, `zᵢ` as in `Moments.lean`,
`M₁ + 2 M₀` is the expression in `formula_lower`. There `βᵢ₊₁ γᵢ₊₂ + βᵢ₊₂ γᵢ₊₁` is at least
`2 (sᵢ₊₁ sᵢ₊₂ + tᵢ₊₁ tᵢ₊₂)`, `|zᵢ - sᵢ₊₁ sᵢ₊₂|` is at most `tᵢ₊₁ tᵢ₊₂`, and `3 δᵢ² ≤ 2 σ`; the terms
`sᵢ₊₁ sᵢ₊₂` cancel and what is left is nonnegative.
-/
import WeightFourDatum.Eighth
import Mathlib.Topology.Order.IntermediateValue

namespace WeightFourDatum

noncomputable section

open Albert
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The estimate in the good frame -/

/-- `M₁ + 2 M₀` for a traceless diagonal `a` and `b`, `c` with zero diagonal. -/
theorem formula_lower (α : Fin 3 → ℝ) (b c : Fin 3 → Oct) (hα : α 0 + α 1 + α 2 = 0) :
    M1A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) +
        2 * M0A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) =
      4 / 3 * ∑ i, (2 * (∑ j, del α j ^ 2) - 3 * del α i ^ 2) *
        (nsq b i * nsq c i - sip b c i ^ 2) +
      ∑ i, (19 / 6 * (∑ j, del α j ^ 2) - del α i ^ 2) *
        (nsq b (i + 1) * nsq c (i + 2) + nsq b (i + 2) * nsq c (i + 1)) -
      ∑ i, (34 / 3 * (∑ j, del α j ^ 2) - 14 * del α i ^ 2) *
        (sip b c (i + 1) * sip b c (i + 2)) +
      ∑ i, (5 * (∑ j, del α j ^ 2) - 12 * del α i ^ 2) * zip b c i := by
  have h : α 2 = -(α 0 + α 1) := by linarith
  rw [M0A_eq, M1A_eq, inner_CA, inner_CA, inner_U, inner_U, inner_UV, inner_BC, inner_dd_zd]
  simp only [sip_comm b c, zip_comm b c, Fin.sum_univ_three, zero_add, Fin.isValue,
    show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl, del, h]
  ring

/-- `M₁ + 2 M₀ ≥ 0` for a traceless diagonal `a` and `b`, `c` with zero diagonal. -/
theorem moments_lower (α : Fin 3 → ℝ) (b c : Fin 3 → Oct) (hα : α 0 + α 1 + α 2 = 0) :
    0 ≤ M1A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) +
      2 * M0A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) := by
  rw [formula_lower α b c hα]
  set t : Fin 3 → ℝ := fun i => √(nsq b i * nsq c i - sip b c i ^ 2) with ht
  have h1 : ∀ i, nsq b i * nsq c i - sip b c i ^ 2 = t i ^ 2 := fun i => by
    rw [ht, Real.sq_sqrt]
    have := real_inner_mul_inner_self_le (b i) (c i)
    rw [nsq, nsq, sip]; linarith
  have ht0 : ∀ i, 0 ≤ t i := fun i => Real.sqrt_nonneg _
  set σ := ∑ j, del α j ^ 2 with hσ
  have h3 : ∀ i, 3 * del α i ^ 2 ≤ 2 * σ := fun i => by
    have h : del α i + del α (i + 1) + del α (i + 2) = 0 := by
      simp only [del, add_one_one, add_one_two, add_two_one, add_two_two]; ring
    rw [hσ, sum_three i]
    have h' : del α i = -(del α (i + 1) + del α (i + 2)) := by linarith
    rw [h']
    nlinarith [sq_nonneg (del α (i + 1) - del α (i + 2))]
  have key : ∀ i, 0 ≤ (19 / 6 * σ - del α i ^ 2) *
        (nsq b (i + 1) * nsq c (i + 2) + nsq b (i + 2) * nsq c (i + 1)) -
      (34 / 3 * σ - 14 * del α i ^ 2) * (sip b c (i + 1) * sip b c (i + 2)) +
      (5 * σ - 12 * del α i ^ 2) * zip b c i := fun i => by
    have a1 : 2 * (sip b c (i + 1) * sip b c (i + 2) + t (i + 1) * t (i + 2)) ≤
        nsq b (i + 1) * nsq c (i + 2) + nsq b (i + 2) * nsq c (i + 1) :=
      two_mul_le real_inner_self_nonneg real_inner_self_nonneg
        real_inner_self_nonneg real_inner_self_nonneg (by linarith [h1 (i + 1)])
        (by linarith [h1 (i + 2)])
    have a2 := zip_le b c i
    have a3 : -zip b c i ≤ -(sip b c (i + 1) * sip b c (i + 2)) + t (i + 1) * t (i + 2) := by
      have := inner_mul_le (b (i + 1)) (c (i + 2)) (-c (i + 1)) (b (i + 2))
      simpa [neg_mul, inner_neg_right, zip, sip, nsq, ht] using this
    change zip b c i ≤ sip b c (i + 1) * sip b c (i + 2) + t (i + 1) * t (i + 2) at a2
    have hs := h3 i
    have hd := sq_nonneg (del α i)
    have hp : 0 ≤ t (i + 1) * t (i + 2) := mul_nonneg (ht0 _) (ht0 _)
    have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 19 / 6 * σ - del α i ^ 2 by linarith)
    generalize sip b c (i + 1) * sip b c (i + 2) = S at *
    generalize t (i + 1) * t (i + 2) = p at *
    generalize del α i ^ 2 = d at *
    rcases le_total 0 (5 * σ - 12 * d) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left a3 h, mul_nonneg (show 0 ≤ σ by linarith) hp,
        mul_nonneg hd hp]
    · nlinarith [mul_le_mul_of_nonpos_left a2 h, mul_nonneg (show 0 ≤ 2 * σ - 3 * d by linarith) hp,
        mul_nonneg (show 0 ≤ σ by linarith) hp]
  have k0 : 0 ≤ ∑ i, (2 * σ - 3 * del α i ^ 2) * (nsq b i * nsq c i - sip b c i ^ 2) :=
    Finset.sum_nonneg fun i _ => by
      rw [h1]; exact mul_nonneg (by linarith [h3 i]) (sq_nonneg _)
  have k1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => key i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at k1
  linarith

/-! ### The lower bound -/

/-- The lower bound for the good basis. -/
lemma lower_frame {e : Fin 3 → V} (he : Orthonormal ℝ e)
    (h1 : (inner ℝ ((e 0 : Albert) * e 0) (e 1 : Albert) : ℝ) = 0)
    (h2 : (inner ℝ ((e 0 : Albert) * e 0) (e 2 : Albert) : ℝ) = 0) :
    0 ≤ inner ℝ (Ob (e 0) (e 1) (e 2)) (cross (Ob (e 0) (e 1) (e 2))) +
      2 * ‖Ob (e 0) (e 1) (e 2)‖ ^ 2 := by
  have n0 : ((e 0 : V) : Albert) ≠ 0 := fun h => he.ne_zero 0 (Subtype.ext h)
  have o : ∀ i j, i ≠ j → (inner ℝ (e i) (e j) : ℝ) = 0 := fun i j h => he.2 h
  obtain ⟨g, hg, α, x, y, hα, ga, gb, gc⟩ := exists_frame n0 (V.tr_eq _) (V.tr_eq _) (V.tr_eq _)
    (o 0 1 (by decide)) (o 0 2 (by decide)) h1 h2
  rw [norm_Ob_eq, moment_Ob_eq, ← M0A_map hg, ← M1A_map hg, ga, gb, gc]
  exact moments_lower α x y hα

/-- Section "Open problems", (O2), first half: let `a, b, c` in `V` be linearly independent. Then
`η = M₁/M₀ ≥ -2`, and equivalently `w₂₇₃ ≤ ¾ M₀` and `w₁₀₅₃ ≥ ¼ M₀`. The upper bound
`η ≤ ½` is Theorem H.2 (`eighth`); `eta_lower_sharp` shows that `-2` is attained. This is for the
real space `V`. -/
theorem eta_lower (a b c : V) (h : LinearIndependent ℝ ![a, b, c]) :
    -2 ≤ inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2 ∧
      w273 (Ob a b c) ≤ 3 / 4 * ‖Ob a b c‖ ^ 2 ∧ 1 / 4 * ‖Ob a b c‖ ^ 2 ≤ w1053 (Ob a b c) := by
  obtain ⟨e, r, -, he, h1, h2, h3⟩ := exists_good_basis h
  have h5 := lower_frame he h1 h2
  have h6 : Ob a b c = r • Ob (e 0) (e 1) (e 2) := by
    rw [← ObL_wedge, h3, map_smul, ObL_wedge]
  have h7 := (eighth a b c h).1
  have h8 : 0 < ‖Ob a b c‖ ^ 2 := by positivity
  have h9 : 0 ≤ inner ℝ (Ob a b c) (cross (Ob a b c)) + 2 * ‖Ob a b c‖ ^ 2 := by
    rw [h6, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    have := mul_nonneg (sq_nonneg r) h5
    linarith
  have h10 : -2 ≤ inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2 := by
    rw [le_div_iff₀ h8]; linarith
  obtain ⟨w1, w2⟩ := weights_Ob a b c h7
  rw [div_eq_iff h8.ne'] at w1 w2
  refine ⟨h10, ?_, ?_⟩
  · rw [w1]; exact mul_le_mul_of_nonneg_right (by linarith) h8.le
  · rw [w2]; exact mul_le_mul_of_nonneg_right (by linarith) h8.le

/-! ### All values between the bounds -/

/-- `a = diag(s, 1, -1 - s)`. For `s = 0` and `s = 1` it is the `a` of the two extremal triples. -/
def pa (s : ℝ) : V := ⟨diag ![s, 1, -1 - s], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp; ring⟩

/-- `b` with zero diagonal and the entries `1, s, 2s`. -/
def pb (s : ℝ) : V := ⟨Albert.mk 0 ![1, s • 1, (2 * s) • 1], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

/-- `c` with zero diagonal and the entries `u, s u, 2s u`. -/
def pc (s : ℝ) : V := ⟨Albert.mk 0 ![uo, s • uo, (2 * s) • uo], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

lemma path_independent (s : ℝ) : LinearIndependent ℝ ![pa s, pb s, pc s] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hg' : g 0 • (pa s : Albert) + g 1 • (pb s : Albert) + g 2 • (pc s : Albert) = 0 :=
    congrArg Subtype.val hg
  have e1 : g 0 * 1 + g 1 * 0 + g 2 * 0 = 0 := congrArg (fun x : Albert => x.d 1) hg'
  have e2 : g 0 • (0 : Oct) + g 1 • (1 : Oct) + g 2 • uo = 0 :=
    congrArg (fun x : Albert => x.o 0) hg'
  have e3 := congrArg (fun x : Oct => (inner ℝ (Oct.u 0) x : ℝ)) e2
  have e4 := congrArg (fun x : Oct => (inner ℝ uo x : ℝ)) e2
  rw [uo, ← Oct.u_zero] at e3 e4
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right, Oct.inner_u_u] at e3 e4
  norm_num at e1 e3 e4
  intro i
  fin_cases i
  · exact e1
  · exact e3
  · exact e4

/-- The moments along the path. -/
lemma path_moments (s : ℝ) :
    M0A (pa s) (pb s) (pc s) = 6 * (11 * s ^ 6 + s ^ 5 + 9 * s ^ 4 + s ^ 3 + 3 * s ^ 2 + s + 1) ∧
      M1A (pa s) (pb s) (pc s) = -30 * s ^ 6 + 96 * s ^ 5 - 39 / 2 * s ^ 4 + 24 * s ^ 3 +
        69 / 2 * s ^ 2 - 12 * s - 12 := by
  have h0 : (![s, 1, -1 - s] : Fin 3 → ℝ) 0 + (![s, 1, -1 - s] : Fin 3 → ℝ) 1 +
      (![s, 1, -1 - s] : Fin 3 → ℝ) 2 = 0 := by simp; ring
  have h := formula_seven ![s, 1, -1 - s] ![1, s • 1, (2 * s) • 1]
    ![uo, s • uo, (2 * s) • uo] h0
  have h' := formula_lower ![s, 1, -1 - s] ![1, s • 1, (2 * s) • 1]
    ![uo, s • uo, (2 * s) • uo] h0
  have hu : (inner ℝ uo uo : ℝ) = 1 := by rw [uo, Oct.inner_u_u]; simp
  have h1u : (inner ℝ (1 : Oct) uo : ℝ) = 0 := by
    have h1 : (1 : Oct) = Oct.u 0 := Oct.u_zero.symm
    rw [h1, uo, Oct.inner_u_u]; simp
  have h1 := Oct.inner_one_one
  simp only [Fin.sum_univ_three, del, nsq, sip, zip, zero_add, Fin.isValue,
    show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl, Matrix.cons_val,
    real_inner_smul_left, real_inner_smul_right, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, hu, h1u, h1] at h h'
  change M0A (pa s) (pb s) (pc s) - 2 * M1A (pa s) (pb s) (pc s) = _ at h
  change M1A (pa s) (pb s) (pc s) + 2 * M0A (pa s) (pb s) (pc s) = _ at h'
  constructor
  · linear_combination 1 / 5 * h + 2 / 5 * h'
  · linear_combination 1 / 5 * h' - 2 / 5 * h

/-- (O2), first half, sharpness: `η = -2` for the linearly independent triple `a = diag(0, 1, -1)`,
`b` and `c` with the entries `1` and `u` in the place `(1, 2)`. Then `w₂₇₃ = ¾ M₀`. -/
theorem eta_lower_sharp : LinearIndependent ℝ ![pa 0, pb 0, pc 0] ∧
    inner ℝ (Ob (pa 0) (pb 0) (pc 0)) (cross (Ob (pa 0) (pb 0) (pc 0))) =
      -2 * ‖Ob (pa 0) (pb 0) (pc 0)‖ ^ 2 ∧
    w273 (Ob (pa 0) (pb 0) (pc 0)) = 3 / 4 * ‖Ob (pa 0) (pb 0) (pc 0)‖ ^ 2 := by
  have h1 := path_independent 0
  have h2 : inner ℝ (Ob (pa 0) (pb 0) (pc 0)) (cross (Ob (pa 0) (pb 0) (pc 0))) =
      -2 * ‖Ob (pa 0) (pb 0) (pc 0)‖ ^ 2 := by
    obtain ⟨m0, m1⟩ := path_moments 0
    rw [norm_Ob_eq, moment_Ob_eq, m0, m1]; norm_num
  refine ⟨h1, h2, ?_⟩
  have h3 := (eighth _ _ _ h1).1
  have h8 : 0 < ‖Ob (pa 0) (pb 0) (pc 0)‖ ^ 2 := by positivity
  have h4 := (weights_Ob _ _ _ h3).1
  rw [h2, mul_div_cancel_right₀ _ h8.ne', div_eq_iff h8.ne'] at h4
  rw [h4]; norm_num

/-- The values of `η` on the linearly independent triples in the real space `V` are exactly the
numbers in `[-2, ½]`. The bounds are `eta_lower` and Theorem H.2; the values between them occur on
the path `a = diag(s, 1, -1 - s)`, `b = (1, s, 2s)`, `c = b u` with `0 ≤ s ≤ 1`. -/
theorem eta_range : {η : ℝ | ∃ a b c : V, LinearIndependent ℝ ![a, b, c] ∧
    η = inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2} = Set.Icc (-2) (1 / 2) := by
  refine Set.Subset.antisymm ?_ fun η hη => ?_
  · rintro _ ⟨a, b, c, h, rfl⟩
    exact ⟨(eta_lower a b c h).1, (eighth a b c h).2.1⟩
  · let P : ℝ → ℝ := fun s => 6 * (11 * s ^ 6 + s ^ 5 + 9 * s ^ 4 + s ^ 3 + 3 * s ^ 2 + s + 1)
    let Q : ℝ → ℝ := fun s => -30 * s ^ 6 + 96 * s ^ 5 - 39 / 2 * s ^ 4 + 24 * s ^ 3 +
      69 / 2 * s ^ 2 - 12 * s - 12
    have hP : ∀ s, P s ≠ 0 := fun s h => by
      have h1 := (eighth _ _ _ (path_independent s)).1
      have h2 : ‖Ob (pa s) (pb s) (pc s)‖ ^ 2 = 0 := by
        rw [norm_Ob_eq, (path_moments s).1]; exact h
      exact h1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
    have hc : ContinuousOn (fun s => Q s / P s) (Set.Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun s _ => hP s
    have h0 : Q 0 / P 0 = -2 := by norm_num [P, Q]
    have h1 : Q 1 / P 1 = 1 / 2 := by norm_num [P, Q]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hc (by rw [h0, h1]; exact hη)
    refine ⟨pa s, pb s, pc s, path_independent s, ?_⟩
    rw [norm_Ob_eq, moment_Ob_eq, (path_moments s).1, (path_moments s).2]
    exact hs.symm

end

end WeightFourDatum
