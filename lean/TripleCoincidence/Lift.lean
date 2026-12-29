/-
"The Triple Coincidence at c = 26", Section 8.6, over the real numbers: Theorem 8.4 for the cubic
state `W_d` of the cubic norm on `J₀`. The general theorem of `Eiconal.lean` is applied to the
product `x * y` on `J₀`. The matrices of its automorphisms in an orthonormal basis are the matrices
of the elements of `F₄` (`autMat_eic`).

The constant is `C = 28/3` (`contraction_J`), and `W_(1) W - (2/3) T_(-1) T = 4 x₁ · x₃`
(`nprod_difference_J`).
-/
import TripleCoincidence.Eiconal
import TripleCoincidence.CubicInvariant
import TripleCoincidence.Frame

namespace TripleCoincidence

open MvPolynomial Matrix AlbertPairChannels EiconalAlgebra.MetricAlgebra
open Module (finrank)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-- The coefficients `d_{ijl} = d(e_i, e_j, e_l)` of the polarized cubic norm in an orthonormal
basis of `J₀`. -/
noncomputable def dJ (i j l : ι) : ℝ := dForm (e i) (e j) (e l)

/-- The matrix of `g ∈ F₄` on `J₀` in an orthonormal basis. -/
noncomputable def matF (g : F4) : Matrix ι ι ℝ :=
  LinearMap.toMatrix e.toBasis e.toBasis (F4.onV g).toLinearEquiv.toLinearMap

/-- The group `F₄` as a set of matrices. -/
def grpF : Set (Matrix ι ι ℝ) := Set.range (matF e)

omit [DecidableEq ι] in
lemma dE_eic : dE eic e.toBasis = dJ e := by
  funext i j l
  rw [dE, dJ, dForm_eq, OrthonormalBasis.coe_toBasis]; rfl

lemma orthon_eic : Orthon eic e.toBasis := fun i j => by
  rw [eic_B, OrthonormalBasis.coe_toBasis, OrthonormalBasis.inner_eq_ite]

omit [DecidableEq ι] in
include e in
lemma card_basis : Fintype.card ι = 26 := by
  rw [← finrank_V, Module.finrank_eq_card_basis e.toBasis]

/-- The sum `∑ e_i * e_i` vanishes, because `J₀` has no fixed vector. -/
lemma rho_eic (hB : eic.B.Nondegenerate) : eic.rho hB = 0 := by
  refine fixed_V fun g => ?_
  refine eq_of_form (E := eic.toMetricAlgebra) hB fun x => ?_
  obtain ⟨y, rfl⟩ := (F4.onV g).surjective x
  have h1 : eic.B (F4.onV g (eic.rho hB)) (F4.onV g y) = eic.B (eic.rho hB) y := by
    rw [eic_B, eic_B, LinearIsometryEquiv.inner_map_map]
  rw [h1, form_rho, form_rho]
  let G := (F4.onV g).toLinearEquiv
  have h2 : eic.L (G y) = G.conj (eic.L y) := LinearMap.ext fun z => by
    obtain ⟨w, rfl⟩ := G.surjective z
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact F4.vm_map g y w
  change _ = LinearMap.trace ℝ V (eic.L (G y))
  rw [h2, LinearMap.trace_conj']

/-- The automorphisms of the algebra `J₀` with the product `x * y` are the elements of `F₄`. -/
theorem autMat_eic : autMat eic e.toBasis = grpF e := by
  ext M
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨g, hg⟩ := exists_aut (h := φ.isometryOfInner fun x y => aut_form hφ x y)
      fun x y => (hφ x y).symm
    exact ⟨g, by rw [matF, hg]; rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(F4.onV g).toLinearEquiv, fun x y => (F4.vm_map g x y).symm, rfl⟩

lemma grpF_orthogonal : ∀ g ∈ grpF e, gᵀ * g = 1 := fun g hg => by
  rw [← autMat_eic, autMat_eq_stab (orthon_eic e)] at hg
  exact hg.1

omit [DecidableEq ι] in
lemma dJ_swap (i j l : ι) : dJ e i j l = dJ e j i l := d_swap _ _ _

omit [DecidableEq ι] in
lemma dJ_swap' (i j l : ι) : dJ e i j l = dJ e i l j := d_swap' _ _ _

omit [DecidableEq ι] in
/-- `d_{ijl} δ^{jl} = 0`, a step in the proof of **Theorem 8.3** (ii). -/
theorem dJ_trace (i : ι) : ∑ j, dJ e i j j = 0 := by
  classical
  have h1 := form_rho (E := eic.toMetricAlgebra) (orthon_eic e).nondegenerate (e i)
  rw [rho_eic, map_zero, LinearMap.zero_apply,
    trace_eq_sum (orthon_eic e).nondegenerate e.toBasis, (orthon_eic e).dualBasis] at h1
  have h2 : ∀ j, dJ e i j j = 2 * eic.B (eic.L (e i) (e.toBasis j)) (e.toBasis j) := fun j => by
    rw [dJ, dForm_eq, OrthonormalBasis.coe_toBasis]; rfl
  simp only [h2, ← Finset.mul_sum]
  rw [← h1, mul_zero]

/-- **Step 1** in the proof of Theorem 8.4: `d_{imn} d_{jmn} = (28/3) δ_{ij}`. -/
theorem contraction_J (i j : ι) :
    ∑ m, ∑ n, dJ e i m n * dJ e j m n = if i = j then 28 / 3 else 0 := by
  have h := contraction_d (orthon_eic e) (rho_eic _) i j
  rw [dE_eic, card_basis e] at h
  rw [h]; norm_num

omit [DecidableEq ι] in
/-- `|x × x|² = (2/3) |x|⁴` for the states. -/
lemma eiconal_J : ∑ l, (∑ i, ∑ j, dJ e l i j • (X (i, 0) * X (j, 0) : Fock ι ℝ)) ^ 2 =
    (2 / 3 : ℝ) • dot ι ℝ 0 0 ^ 2 := by
  classical
  have h := eiconal_d (orthon_eic e)
  rwa [dE_eic] at h

omit [DecidableEq ι] in
/-- `W_(3) W = (28/3) T` over `ℝ`. -/
theorem nprod_three_J : nprod 3 (cubicState (dJ e)) (cubicState (dJ e)) =
    (28 / 3 : ℝ) • stateT ι ℝ := by
  classical exact nprod_three_cubic (dJ_swap e) (dJ_swap' e) (contraction_J e)

omit [DecidableEq ι] in
/-- `W_(1) W = (1/6) (x₁ · x₁)² + (14/3) x₁ · x₃` over `ℝ`. -/
theorem nprod_one_J : nprod 1 (cubicState (dJ e)) (cubicState (dJ e)) =
    (6⁻¹ : ℝ) • dot ι ℝ 0 0 ^ 2 + (14 / 3 : ℝ) • dot ι ℝ 2 0 := by
  classical
  rw [nprod_one_cubic (dJ_swap e) (dJ_swap' e) (contraction_J e) (eiconal_J e)]
  norm_num

omit [DecidableEq ι] in
/-- `W_(1) W - (2/3) T_(-1) T = 4 x₁ · x₃` over `ℝ`. -/
theorem nprod_difference_J : nprod 1 (cubicState (dJ e)) (cubicState (dJ e)) -
    (2 / 3 : ℝ) • nprod (-1) (stateT ι ℝ) (stateT ι ℝ) = (4 : ℝ) • dot ι ℝ 2 0 := by
  classical
  rw [nprod_difference (dJ_swap e) (dJ_swap' e) (contraction_J e) (eiconal_J e)]
  norm_num

/-- **Theorem 8.4** over `ℝ`: the vertex algebra generated by `W_d` is the algebra of the states
that are fixed by `F₄`. -/
theorem canonical_lift_real : generated {cubicState (dJ e)} = fixedBy (grpF e) := by
  have h := generated_eq_fixed_eiconal (orthon_eic e) (rho_eic _) (by rw [card_basis e]; norm_num)
  rwa [dE_eic, autMat_eic] at h

end TripleCoincidence
