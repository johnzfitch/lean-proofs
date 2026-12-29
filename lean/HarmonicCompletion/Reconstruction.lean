/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 2.5: when the completion
`F̂ = f̂* + g*` of a Wiener reconstruction by a prescribed shadow is a harmonic Maass form.

The extension `f̂*`, its cocycle, the zero shadow and `Δ_k F̂ = 0` are in `ClassicalFoundations`,
with the theorem that `F̂` is not a harmonic Maass form if the reconstruction is not zero, which the
note states. This file adds that `F̂` is a harmonic Maass form exactly when its residual modularity
defect vanishes. The growth at the cusps follows from the polynomial growth of `f̂*`. It also adds
what the condition amounts to: the defect vanishes for all of `Γ` only if `f̂* = 0` and `g = 0`. The
first is the theorem of `ClassicalFoundations`. Then `g*` alone has the transformation law, so all
periods of `g` vanish, and `g = 0`.
-/
import ClassicalFoundations.Extension
import ClassicalFoundations.Uniqueness

namespace HarmonicCompletion

open Complex Set Filter Topology ComplexConjugate MatrixGroups ContextShadow ClassicalFoundations
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] {k : ℝ} {α : ι → ℂ} {y : ι → ℝ}
  {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {g p : ℂ → ℂ}

/-! ### The Wiener filter -/

/-- The coefficients of the Wiener filter for the data `F_i` at the points `y_i`:
`α = (K + λ)⁻¹ F` with the matrix `K = ((y_i + y_j)^{-k})`. -/
noncomputable def wienerCoeff [DecidableEq ι] (k l : ℝ) (y : ι → ℝ) (F : ι → ℂ) : ι → ℂ :=
  Matrix.mulVec
    ((Matrix.of fun i j => (((y i + y j) ^ (-k) : ℝ) : ℂ)) + (l : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ F

/-- For `k > 0`, `λ ≥ 0` and distinct points `y_i > 0` the matrix `K + λ` is invertible, and the
reconstruction `f*(t) = ∑ α_j (t + y_j)^{-k}` of the filter satisfies
`f*(y_i) + λ α_i = F_i`. -/
theorem wiener_filter [DecidableEq ι] (hk : 0 < k) {l : ℝ} (hl : 0 ≤ l) (hy : ∀ j, 0 < y j)
    (hinj : Function.Injective y) (F : ι → ℂ) (i : ι) :
    reconstruction k (wienerCoeff k l y F) y (y i) + l * wienerCoeff k l y F i = F i := by
  set K : Matrix ι ι ℂ := Matrix.of fun i j => (((y i + y j) ^ (-k) : ℝ) : ℂ) with hK
  have h1 : (K + (l : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    refine (eichler_posDef hk hinj hy).add_posSemidef ?_
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast hl)
  have h2 : IsUnit (K + (l : ℂ) • (1 : Matrix ι ι ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 h1.isUnit
  have h3 : Matrix.mulVec (K + (l : ℂ) • (1 : Matrix ι ι ℂ)) (wienerCoeff k l y F) = F := by
    rw [wienerCoeff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h2, Matrix.one_mulVec]
  have h4 := congrFun h3 i
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h4
  rw [← h4, reconstruction, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hK, Matrix.of_apply, mul_comm]

/-! ### The criterion -/

/-- A holomorphic function of polynomial growth has at most linear exponential growth at each cusp,
on vertical strips. -/
lemma stripGrowth_of_polyGrowth (hp : PolyGrowth p) (k : ℝ) : StripGrowth k p := by
  intro A X
  obtain ⟨C, n, hC, hn, h⟩ := hp.atCusp k A
  refine ⟨C * (2 + |X|) ^ n, n, 1, fun τ hX hτ => (h τ hτ).trans ?_⟩
  have h0 : 0 ≤ τ.im := zero_le_one.trans hτ
  have h1 : ‖τ‖ ≤ |X| + τ.im := by
    refine (norm_le_abs_re_add_abs_im τ).trans ?_
    rw [abs_of_nonneg h0]
    linarith [hX.trans (le_abs_self X)]
  have h2 : 2 + ‖τ‖ ≤ (2 + |X|) * Real.exp τ.im := by
    have h3 := Real.add_one_le_exp τ.im
    nlinarith [abs_nonneg X, mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 + |X|)]
  have h3 : (2 + ‖τ‖) ^ n ≤ (2 + |X|) ^ n * Real.exp (n * τ.im) := by
    refine (Real.rpow_le_rpow (by positivity) h2 hn).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm n]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hC

/-- **Section 2.5: the residual modularity defect decides whether `F̂` is a harmonic Maass form.**
Let `g` be a modular form of weight `2 - k` with the conjugate multiplier, and a cusp form or
`k > 1`, so that `g*` exists. The completion `F̂ = f̂* + g*` is a harmonic Maass form of weight `k`
for `Γ` if and only if `F̂|_k γ - F̂ = 0` for all `γ ∈ Γ`. -/
theorem completion_isHarmonicMaass_iff [Γ.FiniteIndex] (hk : 0 ≤ k) (hy : ∀ j, 0 < y j)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) :
    IsHarmonicMaass k ν Γ (completion k (extension k α y) g) ↔ ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      slash k ν (completion k (extension k α y) g) γ τ -
        completion k (extension k α y) g τ = 0 := by
  have hν : ∀ γ ∈ Γ, ν γ ≠ 0 := fun γ hγ h => by simpa [h] using (hg.shadowLaw hγ).1
  constructor
  · intro h γ hγ τ hτ
    rw [(slash_eq_iff (hν γ hγ) hτ).2 (h.law γ hγ τ hτ), sub_self]
  · intro h
    have h1 : IsMock k ν Γ (extension k α y) g :=
      ⟨extension_differentiableOn hy, hg, fun γ hγ τ hτ =>
        (slash_eq_iff (hν γ hγ) hτ).1 (sub_eq_zero.1 (h γ hγ τ hτ))⟩
    exact h1.isHarmonicMaass hc
      (stripGrowth_of_polyGrowth (defect_mem_module (ν := ν) hk hy 1).1.2 k)

/-- **Section 2.5: the condition holds only in the trivial case.** Let `g` be a modular form of
weight `2 - k`, `k > 0`, and a cusp form or `k > 1`. The completion `f̂* + g*` is a harmonic Maass
form if and only if `f̂* = 0` and `g = 0` on the upper half-plane. So the residual modularity defect
never vanishes for a reconstruction that is not zero, whatever shadow is prescribed. -/
theorem completion_isHarmonicMaass_iff_zero [Γ.FiniteIndex] (hk : 0 < k) (hy : ∀ j, 0 < y j)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) :
    IsHarmonicMaass k ν Γ (completion k (extension k α y) g) ↔
      (∀ τ : ℂ, 0 < τ.im → extension k α y τ = 0) ∧ ∀ τ : ℂ, 0 < τ.im → g τ = 0 := by
  constructor
  · intro h
    -- the reconstruction is zero, by the theorem of `ClassicalFoundations`
    have h1 : ∀ t : ℝ, 0 < t → reconstruction k α y t = 0 := by
      by_contra hcon
      push Not at hcon
      exact completion_not_isHarmonicMaass hk hy hcon hg hc h
    have h2 : ∀ τ : ℂ, 0 < τ.im → extension k α y τ = 0 := fun τ hτ =>
      (extension_unique (F := fun _ => 0) hy (differentiableOn_const _)
        (fun t ht => (h1 t ht).symm) hτ).symm
    -- so the periods of `g` vanish
    have h3 : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = 0 := fun γ hγ τ hτ => by
      have h4 := (completion_isHarmonicMaass_iff hk.le hy hg hc).1 h γ hγ τ hτ
      rw [← (slash_completion_iff hg hc hγ hτ).1 (sub_eq_zero.1 h4), slash, h2 _ (act_im_pos γ hτ),
        h2 τ hτ]
      simp
    refine ⟨h2, ?_⟩
    rcases hc with hc | hc
    · exact (extension_trivial_iff hc).1 ⟨fun _ => 0, differentiableOn_const _,
        ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun τ _ => by simp⟩, fun γ hγ τ hτ => by
          rw [h3 γ hγ τ hτ, slash]; simp⟩
    · exact eq_zero_of_cocycle_eq_zero hc hg h3
  · rintro ⟨h1, h2⟩
    refine (completion_isHarmonicMaass_iff hk.le hy hg hc).2 fun γ hγ τ hτ => ?_
    rw [sub_eq_zero, slash_completion_iff hg hc hγ hτ, cocycle_of_zero h2, slash,
      h1 _ (act_im_pos γ hτ), h1 τ hτ]
    simp

/-- **Section 2.5: the zero shadow.** Let `g` be a modular form of weight `2 - k`, `k > 0`, and a
cusp form or `k > 1`. If the cocycle of `g` is the modularity defect `f̂*|_k γ - f̂*` of the
reconstruction on `Γ`, then `g = 0`, and `f̂* = 0` as well. So no form other than zero has the
cocycle of a reconstruction, and the cocycle does not provide a shadow. For cusp forms
`ClassicalFoundations.shadow_of_extension_eq_zero` gives `g = 0` also if the two cocycles agree up
to a coboundary only. -/
theorem shadow_eq_zero_of_cocycle_eq_defect [Γ.FiniteIndex] (hk : 0 < k) (hy : ∀ j, 0 < y j)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k)
    (h : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = defect k ν α y γ τ) :
    (∀ τ : ℂ, 0 < τ.im → g τ = 0) ∧ ∀ τ : ℂ, 0 < τ.im → extension k α y τ = 0 := by
  refine ((completion_isHarmonicMaass_iff_zero hk hy hg hc).1
    ((completion_isHarmonicMaass_iff hk.le hy hg hc).2 fun γ hγ τ hτ => ?_)).symm
  rw [sub_eq_zero, slash_completion_iff hg hc hγ hτ, h γ hγ τ hτ, defect]

/-- **Section 2.5, for the Wiener filter.** Let `k > 1`, `λ ≥ 0`, let the points `y_i > 0` be
distinct and the data `F` not all zero, and let `f̂*` be the extension of the reconstruction of the
filter. For every modular form `g` of weight `2 - k` with the conjugate multiplier the completion
`F̂ = f̂* + g*` satisfies `Δ_k F̂ = 0`, and it is not a harmonic Maass form. -/
theorem wiener_completion [DecidableEq ι] [Γ.FiniteIndex] (hk : 1 < k) {l : ℝ} (hl : 0 ≤ l)
    (hy : ∀ j, 0 < y j) (hinj : Function.Injective y) {F : ι → ℂ} (hF : F ≠ 0)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∀ τ : ℂ, 0 < τ.im →
      laplacian k (completion k (extension k (wienerCoeff k l y F) y) g) τ = 0) ∧
    ¬ IsHarmonicMaass k ν Γ (completion k (extension k (wienerCoeff k l y F) y) g) := by
  have hk0 : 0 < k := one_pos.trans hk
  refine ⟨fun τ hτ => completion_harmonic hy (hg.shadowDecay (.inr hk)) hτ, ?_⟩
  refine completion_not_isHarmonicMaass hk0 hy (reconstruction_ne_zero hk0 hy hinj fun h => hF ?_)
    hg (.inr hk)
  funext i
  have h1 := wiener_filter hk0 hl hy hinj F i
  rw [h] at h1
  simpa [reconstruction] using h1.symm

end HarmonicCompletion
