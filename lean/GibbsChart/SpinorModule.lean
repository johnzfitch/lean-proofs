/-
"Softmax Beyond the Simplex", Corollary 9.22, the spinor module of the norm form of `𝕆`. The
vector `x` of the Clifford algebra acts on `𝕆 × 𝕆` by `(a, b) ↦ (x b, conj x a)`. This is a module
of the Clifford algebra because `x (conj x a) = |x|² a`. The file proves that the Clifford algebra
of the norm form is the algebra of all linear maps of `𝕆 × 𝕆` (`spinor_bijective`). So `𝕆 × 𝕆` is
the simple module of the Clifford algebra, of dimension `16 = 2⁴`, and its two summands are the
spaces of the half-spinors.

The grade involution is the conjugation with `(a, b) ↦ (a, -b)`. So the even elements preserve the
two summands, and the kernel of the module is an ideal that is stable under the grade involution.
Such an ideal is zero (`clifford_ideal_eq_bot`), and the two algebras have dimension `256`. The
reversion of the Clifford algebra is the adjoint for the norm on `𝕆 × 𝕆`.

Mathlib's convention is `ι(x)² = Q(x)`, here with `Q` the norm, a positive definite form.
-/
import GibbsChart.TrialityCover
import GibbsChart.CliffordCenter

namespace GibbsChart

open CliffordAlgebra Module
open EiconalAlgebra (Oct)

/-! ### The norm form of the octonions and its spinor module -/

/-- The norm of the octonions as a quadratic form. -/
noncomputable def octQ : QuadraticForm ℝ (Oct ℝ) := (Oct.form ℝ).toQuadraticMap

lemma octQ_apply (x : Oct ℝ) : octQ x = Oct.form ℝ x x := rfl

/-- In the coordinates of `𝕆` the norm is the sum of the eight squares. -/
lemma octQ_octOf (c : Fin 8 → ℝ) : octQ (octOf c) = ∑ i, c i ^ 2 := by
  rw [octQ_apply, Oct.form_apply, EiconalAlgebra.quatForm_apply, EiconalAlgebra.quatForm_apply,
    Fin.sum_univ_eight]
  change c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3 +
    (c 4 * c 4 + c 5 * c 5 + c 6 * c 6 + c 7 * c 7) = _
  ring

lemma octQ_polar (x y : Oct ℝ) : QuadraticMap.polar octQ x y = 2 * Oct.form ℝ x y := by
  rw [QuadraticMap.polar, octQ_apply, octQ_apply, octQ_apply, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply, Oct.form_symm y x]
  ring

/-- The coordinates of the basis of `𝕆` are contractions with the polar form of the norm. -/
lemma octBasis_coord (i : Fin 8) :
    ∃ (t : ℝ) (x : Oct ℝ), octBasis.coord i = t • octQ.polarBilin x := by
  refine ⟨2⁻¹, octBasis i, octBasis.ext fun j => ?_⟩
  rw [Basis.coord_apply, Basis.repr_self, LinearMap.smul_apply,
    QuadraticMap.polarBilin_apply_apply, octQ_polar, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ two_ne_zero, one_mul, Finsupp.single_apply]
  rcases eq_or_ne j i with rfl | h
  · rw [ite_eq_left rfl, ← octQ_apply, octBasis_apply, octQ_octOf, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · rw [ite_eq_right h, octBasis_orth i j h.symm]

/-- The action of an octonion `x` on `𝕆 × 𝕆`: it maps `(a, b)` to `(x b, conj x a)`. -/
noncomputable def spinorι : Oct ℝ →ₗ[ℝ] Module.End ℝ (Oct ℝ × Oct ℝ) :=
  LinearMap.mk₂ ℝ (fun x p => (x * p.2, star x * p.1))
    (fun x y p => Prod.ext (add_mul ..)
      (by change star (x + y) * _ = _; rw [star_add, add_mul]; rfl))
    (fun t x p => Prod.ext (Oct.smul_mul ..)
      (by change star (t • x) * _ = _; rw [Oct.star_smul', Oct.smul_mul]; rfl))
    (fun x p q => Prod.ext (mul_add ..) (mul_add ..))
    (fun t x p => Prod.ext (Oct.mul_smul ..) (Oct.mul_smul ..))

lemma spinorι_apply (x a b : Oct ℝ) : spinorι x (a, b) = (x * b, star x * a) := rfl

lemma spinorι_sq (x : Oct ℝ) : spinorι x * spinorι x = algebraMap ℝ _ (octQ x) := by
  refine LinearMap.ext fun p => ?_
  obtain ⟨a, b⟩ := p
  have h := Oct.star_mul_mul (star x) a
  rw [Oct.star_star', oct_form_star] at h
  rw [Module.End.mul_apply, spinorι_apply, spinorι_apply, h, Oct.star_mul_mul,
    Module.algebraMap_end_apply]
  rfl

/-- The spinor module `𝕆 × 𝕆` of the Clifford algebra of the norm of `𝕆`: the vector `x` maps
`(a, b)` to `(x b, conj x a)`. It has dimension `16 = 2⁴`. -/
noncomputable def spinor : CliffordAlgebra octQ →ₐ[ℝ] Module.End ℝ (Oct ℝ × Oct ℝ) :=
  CliffordAlgebra.lift octQ ⟨spinorι, spinorι_sq⟩

lemma spinor_ι (x a b : Oct ℝ) : spinor (ι octQ x) (a, b) = (x * b, star x * a) := by
  rw [spinor, lift_ι_apply]; rfl

/-- The grade involution of the Clifford algebra is the conjugation of the spinor module with
`(a, b) ↦ (a, -b)`. -/
lemma spinor_involute (g : CliffordAlgebra octQ) (a b : Oct ℝ) :
    spinor (involute g) (a, -b) = ((spinor g (a, b)).1, -(spinor g (a, b)).2) := by
  induction g using CliffordAlgebra.induction generalizing a b with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
    exact Prod.ext rfl (smul_neg r b)
  | ι x =>
    rw [involute_ι, map_neg, LinearMap.neg_apply, spinor_ι, spinor_ι]
    exact Prod.ext (by change -(x * -b) = x * b; rw [mul_neg, neg_neg]) rfl
  | mul g h hg hh =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hh, hg]
  | add g h hg hh =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hg, hh]
    exact Prod.ext rfl (neg_add _ _).symm

lemma oct_eq_zero_of_eq_neg {x : Oct ℝ} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma spinor_even_fst {g : CliffordAlgebra octQ} (hg : g ∈ evenOdd octQ 0) (a : Oct ℝ) :
    (spinor g (a, 0)).2 = 0 := by
  have h := spinor_involute g a 0
  rw [involute_eq_of_mem_even hg, neg_zero] at h
  exact oct_eq_zero_of_eq_neg (congrArg Prod.snd h)

lemma spinor_even_snd {g : CliffordAlgebra octQ} (hg : g ∈ evenOdd octQ 0) (b : Oct ℝ) :
    (spinor g (0, b)).1 = 0 := by
  have h := spinor_involute g 0 b
  have h1 : ((0 : Oct ℝ), -b) = -((0 : Oct ℝ), b) := Prod.ext neg_zero.symm rfl
  rw [involute_eq_of_mem_even hg, h1, map_neg] at h
  exact oct_eq_zero_of_eq_neg (congrArg Prod.fst h).symm

/-! ### The spinor module is the whole matrix algebra -/

lemma oct_form_one : Oct.form ℝ (1 : Oct ℝ) 1 = 1 := EiconalAlgebra.Herm3.form_one_one

lemma finrank_clifford_octQ : Module.finrank ℝ (CliffordAlgebra octQ) = 256 := by
  rw [(equivExterior octQ).finrank_eq, Module.finrank_eq_card_basis octBasis.ExteriorAlgebra,
    Fintype.card_finset, Fintype.card_fin]
  norm_num

lemma spinor_injective : Function.Injective spinor := by
  have h := clifford_ideal_eq_bot octBasis octBasis_coord
    (S := LinearMap.ker spinor.toLinearMap) ?_ ?_ ?_ ?_
  · exact LinearMap.ker_eq_bot.1 h
  · intro x a ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha ⊢
    rw [map_mul, ha, mul_zero]
  · intro x a ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha ⊢
    rw [map_mul, ha, zero_mul]
  · intro a ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha ⊢
    refine LinearMap.ext fun p => ?_
    obtain ⟨p, q⟩ := p
    have h1 := spinor_involute a p (-q)
    rw [neg_neg, ha] at h1
    rw [h1]
    exact Prod.ext rfl neg_zero
  · intro h1
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_one] at h1
    have h2 := congrArg (fun A : Module.End ℝ (Oct ℝ × Oct ℝ) => Oct.form ℝ (A (1, 0)).1 1) h1
    simp only [Module.End.one_apply, LinearMap.zero_apply, Prod.fst_zero, map_zero,
      oct_form_one] at h2
    exact one_ne_zero h2

/-- The Clifford algebra of the norm form of `𝕆` is the algebra of all linear maps of `𝕆 × 𝕆`.
So `𝕆 × 𝕆` is the simple module of the Clifford algebra, the spinor module, and its two summands
carry the two half-spin representations of the spin group. -/
theorem spinor_bijective : Function.Bijective spinor := by
  have h1 : Module.finrank ℝ (CliffordAlgebra octQ) =
      Module.finrank ℝ (Module.End ℝ (Oct ℝ × Oct ℝ)) := by
    rw [finrank_clifford_octQ, Module.finrank_linearMap, Module.finrank_prod, Oct.finrank_eq]
  have : FiniteDimensional ℝ (CliffordAlgebra octQ) :=
    Module.finite_of_finrank_pos (by rw [finrank_clifford_octQ]; norm_num)
  exact ⟨spinor_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1
    (f := spinor.toLinearMap)).1 spinor_injective⟩

/-! ### The reversion -/

/-- The reversion of the Clifford algebra is the adjoint on the spinor module. -/
lemma spinor_reverse (g : CliffordAlgebra octQ) (p q : Oct ℝ × Oct ℝ) :
    Oct.form ℝ (spinor g p).1 q.1 + Oct.form ℝ (spinor g p).2 q.2 =
      Oct.form ℝ p.1 (spinor (reverse g) q).1 + Oct.form ℝ p.2 (spinor (reverse g) q).2 := by
  induction g using CliffordAlgebra.induction generalizing p q with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply]
  | ι x =>
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    have h1 := oct_form_mul x a d
    have h2 := oct_form_mul (star x) b c
    rw [Oct.star_star'] at h2
    rw [reverse_ι, spinor_ι, spinor_ι]
    change Oct.form ℝ (x * b) c + Oct.form ℝ (star x * a) d =
      Oct.form ℝ a (x * d) + Oct.form ℝ b (star x * c)
    rw [h1, h2, add_comm]
  | mul g h hg hh =>
    rw [reverse.map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg, hh]
  | add g h hg hh =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
    linarith [hg p q, hh p q]

end GibbsChart
