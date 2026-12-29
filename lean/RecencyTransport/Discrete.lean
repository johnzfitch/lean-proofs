/-
"Identity-Protected Recency Transport", two statements about the spectrum that are not in the
numbered results.

* The resolvent of every self-adjoint extension `H_B` is compact. Theorem 3.5 has this for `H^id`.
* Section 5: the numbers `ξ_n = nπ/L`, `n ≥ 1`, with `λ_n = α² + ξ_n²`, have the constant density
  `L/π`.
-/
import RecencyTransport.Calculus
import RecencyTransport.Krein

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate
open RecencyOperator (eig freq)
open scoped InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {a b α : ℝ} {z : ℂ} {B : Bd E →ₗ[ℂ] Bd E}

/-! ### Compact resolvents -/

/-- An operator that factors through the finite-dimensional space `ℂ² ⊗ E` is compact. -/
lemma isCompact_finrank {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (S : Bd E →L[ℂ] X) (T : X →L[ℂ] Bd E) : IsCompactOperator (S ∘L T) := by
  have : ProperSpace (Bd E) := FiniteDimensional.proper ℂ _
  exact (isCompactOperator_of_locallyCompactSpace_rng S).comp_clm T

/-- One resolvent of an operator is compact if another one is. -/
lemma IsResolvent.isCompact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} {w : ℂ} {R S : H →L[ℂ] H} (hR : IsResolvent A z R) (hS : IsResolvent A w S)
    (hc : IsCompactOperator R) : IsCompactOperator S := by
  have h : S = R + (w - z) • (R ∘L S) := by
    ext1 f
    have h1 := hR.left ⟨S f, hS.mem f⟩
    have h2 := hS.right f
    have h3 : A ⟨S f, hS.mem f⟩ - z • S f = f + (w - z) • S f := by
      rw [sub_eq_iff_eq_add] at h2 ⊢
      rw [h2, sub_smul]; abel
    simp only [h3] at h1
    rw [map_add, map_smul] at h1
    exact h1.symm
  rw [h]
  exact hc.add ((hc.comp_clm S).smul (w - z))

/-- **Section 3**: for `B = B*` the resolvents of the extension `H_B` are compact. By Krein's
formula the resolvents of two extensions differ by an operator of finite rank, and for `B = 0` the
resolvent is compact by `isCompact_resolvent`. -/
theorem isCompact_resolvent_HB (hab : a < b) (hB : B.IsSymmetric) {R : L2 a b E →L[ℂ] L2 a b E}
    (hR : IsResolvent (HB α B a b) z R) : IsCompactOperator R := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  rcases subsingleton_or_nontrivial E with h | h
  · have : R = 0 := by
      ext1 f
      exact Lp.ext (.of_forall fun t => Subsingleton.elim _ _)
    rw [this]; exact isCompactOperator_zero
  have hI : ∀ {Θ : Submodule ℂ (Bd E × Bd E)}, IsSelfAdjRel Θ →
      ∃ R, IsResolvent (extOp α Θ a b) Complex.I R := fun {Θ} hΘ =>
    exists_resolvent_ext hab hΘ fun h1 => by
      have := (isSymm_ext hab.le α hΘ).eigenvalue_real h1
      rw [Complex.conj_I, neg_eq_self] at this
      exact Complex.I_ne_zero this
  obtain ⟨RD, hD⟩ := hI isSelfAdjRel_dirichlet
  obtain ⟨R0, h0⟩ := hI (isSelfAdjRel_graph (robinB_symm (E := E) 0))
  obtain ⟨RB, h1⟩ := hI (isSelfAdjRel_graph hB)
  have h2 : IsCompactOperator RD := by
    rw [← add_sub_cancel_right RD, ← (krein hab hD h0).2]
    exact (isCompact_resolvent hab h0).sub (isCompact_finrank _ _)
  refine h1.isCompact hR ?_
  rw [(krein hab hD h1).2]
  exact h2.add (isCompact_finrank _ _)

/-! ### The density of the tower -/

/-- **Section 5**: in the variable `ξ` with `λ = α² + ξ²` the eigenvalues `λ_n` are the numbers
`ξ_n = nπ/L`, of constant density `L/π`. The number of the `n ≥ 1` with `ξ_n ≤ x` is the integral
part of `(L/π) x`. -/
theorem tower_density {L : ℝ} (hL : 0 < L) (α β : ℝ) :
    (∀ n, 1 ≤ n → eig α β L n = α ^ 2 + (n * Real.pi / L) ^ 2) ∧
    ∀ x, 0 ≤ x → {n : ℕ | 1 ≤ n ∧ n * Real.pi / L ≤ x}.ncard = ⌊L / Real.pi * x⌋₊ := by
  refine ⟨fun n hn => ?_, fun x hx => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [eig, freq]
  · have hpi := Real.pi_pos
    have h : {n : ℕ | 1 ≤ n ∧ n * Real.pi / L ≤ x} = Finset.Icc 1 ⌊L / Real.pi * x⌋₊ := by
      ext n
      rw [Finset.coe_Icc, mem_Icc, mem_ofPred_eq, Nat.le_floor_iff (by positivity),
        div_le_iff₀ hL, ← le_div_iff₀ hpi]
      refine and_congr_right fun _ => ?_
      rw [show L / Real.pi * x = x * L / Real.pi by ring]
    rw [h, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]

end RecencyTransport
