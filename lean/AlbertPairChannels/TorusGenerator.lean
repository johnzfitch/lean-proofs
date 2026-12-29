/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.1(2): the Lie algebra of the torus of `F₄`.

The torus `torF t`, `t ∈ ℝ⁴`, multiplies the twelve complex coordinates of `J = ℝ³ ⊕ ℂ¹²` by
`e^{i α(t)}`. Its generators `torGen τ` multiply them by `i α(τ)`. They are derivations, the
torus is their exponential, and they are all the derivations that commute with the torus. For the
element `τ₀ = (20, 1, 3, 9)` the twelve numbers `α(τ₀)²` are different and not zero. Then every
element of the torus is a polynomial in `torGen τ₀`, so an operator that commutes with this one
generator commutes with the torus.
-/
import AlbertPairChannels.ClassTorus
import Mathlib.LinearAlgebra.Lagrange

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### The generators of the torus -/

/-- The generator of the one-parameter group `s ↦ torF (s τ)`: in the coordinates `torE` it is zero
on `ℝ³` and multiplies the complex coordinate of the plane `p` by `i α_p(τ)`. -/
noncomputable def torGenE (τ : Fin 4 → ℝ) : Module.End ℝ J :=
  torE.symm.conj (LinearMap.prodMap 0
    (mulV fun p => (RotationSeparation.ang p τ : ℂ) * Complex.I))

lemma torE_torF (t : Fin 4 → ℝ) (x : J) : torE (torF t x) =
    ((torE x).1, fun p => circ (RotationSeparation.ang p t) * (torE x).2 p) :=
  Prod.ext (dg_torAut t x) (funext fun p => en_torAut t x p.1 p.2)

lemma torE_torGenE (τ : Fin 4 → ℝ) (x : J) : torE (torGenE τ x) =
    (0, fun p => (RotationSeparation.ang p τ : ℂ) * Complex.I * (torE x).2 p) := by
  rw [torGenE, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm]
  rfl

/-- The generator is the derivative of the one-parameter group at zero. -/
lemma hasDerivAt_torF_zero (τ : Fin 4 → ℝ) (x : J) :
    HasDerivAt (fun s : ℝ => torF (s • τ) x) (torGenE τ x) 0 := by
  have h1 : ∀ p : Pl, HasDerivAt (fun s : ℝ => circ (RotationSeparation.ang p (s • τ)) *
      (torE x).2 p) ((RotationSeparation.ang p τ : ℂ) * Complex.I * (torE x).2 p) 0 := fun p => by
    have h3 : HasDerivAt (fun s : ℝ => ((s * RotationSeparation.ang p τ : ℝ) : ℂ) * Complex.I)
        ((RotationSeparation.ang p τ : ℂ) * Complex.I) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const
        (RotationSeparation.ang p τ)).ofReal_comp).mul_const Complex.I
      simpa using this
    have h4 := h3.cexp
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at h4
    simp only [ang_smul, circ]
    exact h4.mul_const _
  have h5 : HasDerivAt (fun s : ℝ => torE (torF (s • τ) x)) (torE (torGenE τ x)) 0 := by
    simp only [torE_torF, torE_torGenE]
    exact (hasDerivAt_const _ _).prodMk (hasDerivAt_pi.2 h1)
  have h6 := (LinearMap.toContinuousLinearMap
    (torE.symm : _ →ₗ[ℝ] J)).hasFDerivAt.comp_hasDerivAt 0 h5
  have h7 : ∀ y : J, LinearMap.toContinuousLinearMap (torE.symm : _ →ₗ[ℝ] J) (torE y) = y :=
    fun y => torE.symm_apply_apply y
  simp only [Function.comp_def, h7] at h6
  exact h6

/-- The derivative of the one-parameter group at every point. -/
lemma hasDerivAt_torF (τ : Fin 4 → ℝ) (x : J) (s : ℝ) :
    HasDerivAt (fun r : ℝ => torF (r • τ) x) (torGenE τ (torF (s • τ) x)) s := by
  have h0 : HasDerivAt (fun r : ℝ => torF (r • τ) (torF (s • τ) x))
      (torGenE τ (torF (s • τ) x)) (s - s) := by
    rw [sub_self]; exact hasDerivAt_torF_zero τ _
  have h1 := h0.comp_sub_const s s
  have h2 : (fun r : ℝ => torF ((r - s) • τ) (torF (s • τ) x)) = fun r => torF (r • τ) x :=
    funext fun r => by rw [← F4.mul_apply, ← torF_add, ← add_smul, sub_add_cancel]
  rwa [h2] at h1

lemma torGenE_mem (τ : Fin 4 → ℝ) : torGenE τ ∈ DerJ := fun x y => by
  have h1 := hasDerivAt_torF_zero τ (x * y)
  have h2 : HasDerivAt (fun s : ℝ => torF (s • τ) x * torF (s • τ) y)
      (torGenE τ x * y + x * torGenE τ y) 0 := by
    have h3 := (mulC.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_torF_zero τ x)).clm_apply
      (hasDerivAt_torF_zero τ y)
    simpa [torF_zero] using h3
  have h4 : (fun s : ℝ => torF (s • τ) (x * y)) = fun s => torF (s • τ) x * torF (s • τ) y :=
    funext fun s => F4.map_mul _ _ _
  rw [h4] at h1
  exact h1.unique h2

/-- The generators of the torus, as a linear map of `ℝ⁴` to the derivations. -/
noncomputable def torGen : (Fin 4 → ℝ) →ₗ[ℝ] DerJ where
  toFun τ := ⟨torGenE τ, torGenE_mem τ⟩
  map_add' τ τ' := Subtype.ext (LinearMap.ext fun x => torE.injective (by
    change torE (torGenE (τ + τ') x) = torE (torGenE τ x + torGenE τ' x)
    rw [map_add, torE_torGenE, torE_torGenE, torE_torGenE]
    refine Prod.ext (by simp) (funext fun p => ?_)
    simp [ang_add]; ring))
  map_smul' r τ := Subtype.ext (LinearMap.ext fun x => torE.injective (by
    change torE (torGenE (r • τ) x) = torE (r • torGenE τ x)
    rw [map_smul, torE_torGenE, torE_torGenE]
    refine Prod.ext (by simp) (funext fun p => ?_)
    simp [ang_smul]; ring))

lemma torGen_apply (τ : Fin 4 → ℝ) (x : J) : (torGen τ : Module.End ℝ J) x = torGenE τ x := rfl

lemma torF_torGenE (t τ : Fin 4 → ℝ) (x : J) : torF t (torGenE τ x) = torGenE τ (torF t x) :=
  torE.injective (by
    rw [torE_torF, torE_torGenE, torE_torGenE, torE_torF]
    refine Prod.ext rfl (funext fun p => ?_)
    simp only; ring)

/-- The generators commute with the torus. -/
lemma torGen_mem_torDer (τ : Fin 4 → ℝ) : torGen τ ∈ torDer := fun t =>
  Subtype.ext (LinearMap.ext fun x => by
    rw [AdJ_apply, torGen_apply, torF_torGenE, F4.apply_inv]; rfl)

/-- The torus is the exponential of its generators. -/
theorem toCLM_torF (τ : Fin 4 → ℝ) :
    F4.toCLM (torF τ) = NormedSpace.exp (toC (torGenE τ)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ => NormedSpace.exp (r • -toC (torGenE τ)) (torF (r • τ) x)) 0 s := fun s => by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-toC (torGenE τ)) s).clm_apply
      (hasDerivAt_torF τ x s)
    convert h1 using 1
    change (0 : J) = NormedSpace.exp (s • -toC (torGenE τ)) (-torGenE τ (torF (s • τ) x)) +
      NormedSpace.exp (s • -toC (torGenE τ)) (torGenE τ (torF (s • τ) x))
    rw [map_neg, neg_add_cancel]
  have h2 := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) 1 0
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, torF_zero] at h2
  have h3 := congrArg (fun y => NormedSpace.exp (toC (torGenE τ)) y) h2
  have h4 := exp_neg_apply (-toC (torGenE τ)) (torF τ x)
  rw [neg_neg] at h4
  rw [h4] at h3
  exact h3

/-- A generator is zero only for `τ = 0`. -/
lemma torGen_injective : Function.Injective torGen := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro τ h
  have h1 : ∀ p, RotationSeparation.ang p τ = 0 := fun p => by
    have h2 := congrArg (fun D : DerJ =>
      (torE ((D : Module.End ℝ J) (torE.symm (0, fun _ => 1)))).2 p) h
    simp only [torGen_apply, torE_torGenE, LinearEquiv.apply_symm_apply] at h2
    simpa using h2
  obtain ⟨-, -, -, -, -, -, a7, a8, a9, a10, a11, a12⟩ := ang_values τ
  have b7 := h1 (0, 2)
  have b8 := h1 (1, 2)
  have b9 := h1 (2, 2)
  have b10 := h1 (0, 3)
  rw [a7] at b7
  rw [a8] at b8
  rw [a9] at b9
  rw [a10] at b10
  funext i
  fin_cases i
  · change τ 0 = 0; linarith
  · change τ 1 = 0; linarith
  · change τ 2 = 0; linarith
  · change τ 3 = 0; linarith

/-- The derivations that commute with the torus are the generators of the torus. -/
theorem range_torGen : LinearMap.range torGen = torDer := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨τ, rfl⟩
    exact torGen_mem_torDer τ
  · rw [LinearMap.finrank_range_of_inj torGen_injective, Module.finrank_fin_fun]
    exact finrank_torDer_le

/-- The derivations that commute with the torus commute with its generators. -/
lemma commute_torGenE {D : DerJ} (hD : D ∈ torDer) (τ : Fin 4 → ℝ) :
    Commute (D : Module.End ℝ J) (torGenE τ) := LinearMap.ext fun x => by
  have h1 := (toC (D : Module.End ℝ J)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_torF_zero τ x)
  have h2 : (toC (D : Module.End ℝ J) ∘ fun s : ℝ => torF (s • τ) x) =
      fun s : ℝ => torF (s • τ) ((D : Module.End ℝ J) x) :=
    funext fun s => torDer_apply hD (s • τ) x
  rw [h2] at h1
  exact h1.unique (hasDerivAt_torF_zero τ _)

/-! ### A regular element -/

/-- The integer coordinates of a regular element of `ℝ⁴`. -/
def regZ : Fin 4 → ℤ := ![20, 1, 3, 9]

/-- A regular element of `ℝ⁴`: the twelve angles `α_p(τ₀)` have different squares, none zero. -/
noncomputable def tau0 : Fin 4 → ℝ := fun a => regZ a

/-- The angles of the regular element. -/
def regAng (p : Pl) : ℤ := ∑ a, wt p a * regZ a

lemma ang_tau0 (p : Pl) : RotationSeparation.ang p tau0 = regAng p := by
  simp [RotationSeparation.ang, dotR, tau0, regAng]

/-- The eigenvalues of the square of the generator `torGen tau0`: zero and the twelve numbers
`-α_p(τ₀)²`. -/
def regNode (o : Option Pl) : ℤ := o.elim 0 fun p => -regAng p ^ 2

lemma regNode_injective : Function.Injective regNode := by decide

lemma regAng_ne_zero (p : Pl) : regAng p ≠ 0 := by revert p; decide

open Polynomial in
/-- Every element of the torus is a polynomial in the generator of the regular element. -/
theorem exists_aeval_torGenE (t : Fin 4 → ℝ) :
    ∃ P : ℝ[X], aeval (torGenE tau0) P = F4.toEnd (torF t) := by
  classical
  let v : Option Pl → ℝ := fun o => (regNode o : ℝ)
  have hv : Set.InjOn v (univ : Finset (Option Pl)) := fun a _ b _ h =>
    regNode_injective (Int.cast_injective (α := ℝ) h)
  let rA : Option Pl → ℝ := fun o => o.elim 1 fun p => Real.cos (RotationSeparation.ang p t)
  let rB : Option Pl → ℝ := fun o =>
    o.elim 0 fun p => Real.sin (RotationSeparation.ang p t) / regAng p
  have hA0 : (Lagrange.interpolate univ v rA).eval 0 = 1 := by
    have := Lagrange.eval_interpolate_at_node rA hv (mem_univ none)
    simpa [v, regNode, rA] using this
  have hA : ∀ p, (Lagrange.interpolate univ v rA).eval (-(regAng p : ℝ) ^ 2) =
      Real.cos (RotationSeparation.ang p t) := fun p => by
    have := Lagrange.eval_interpolate_at_node rA hv (mem_univ (some p))
    simpa [v, regNode, rA] using this
  have hB : ∀ p, (Lagrange.interpolate univ v rB).eval (-(regAng p : ℝ) ^ 2) =
      Real.sin (RotationSeparation.ang p t) / regAng p := fun p => by
    have := Lagrange.eval_interpolate_at_node rB hv (mem_univ (some p))
    simpa [v, regNode, rB] using this
  refine ⟨(Lagrange.interpolate univ v rA).comp (X ^ 2) +
    X * (Lagrange.interpolate univ v rB).comp (X ^ 2), ?_⟩
  have e1 : ∀ h : Module.End ℝ ((Fin 3 → ℝ) × (Pl → ℂ)),
      torE.symm.conj h = torE.symm.conjAlgEquiv ℝ h := fun h => rfl
  have e2 : ∀ (f : Module.End ℝ (Fin 3 → ℝ)) (g : Module.End ℝ (Pl → ℂ)),
      LinearMap.prodMap f g = LinearMap.prodMapAlgHom ℝ (Fin 3 → ℝ) (Pl → ℂ) (f, g) :=
    fun f g => rfl
  rw [torF_eq, torGenE, e1, e1, aeval_algHom_apply, e2, e2, aeval_algHom_apply, aeval_prod_apply]
  congr 2
  refine Prod.ext ?_ ?_
  · change aeval (0 : Module.End ℝ (Fin 3 → ℝ)) _ = LinearMap.id
    rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero]
    simp only [eval_add, eval_comp, eval_pow, eval_X, eval_mul, zero_mul, add_zero]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, hA0, map_one]
    rfl
  · change aeval (mulV _) _ = mulV _
    rw [aeval_mulV]
    congr 1
    funext p
    have hz : ((regAng p : ℝ) : ℂ) * Complex.I * (((regAng p : ℝ) : ℂ) * Complex.I) =
        algebraMap ℝ ℂ (-(regAng p : ℝ) ^ 2) := by
      rw [Complex.coe_algebraMap]
      push_cast
      linear_combination ((regAng p : ℂ)) ^ 2 * Complex.I_mul_I
    have h0 : (regAng p : ℂ) ≠ 0 := by
      exact_mod_cast regAng_ne_zero p
    rw [ang_tau0, eval_map_algebraMap, map_add, map_mul, aeval_X, aeval_comp, aeval_comp,
      map_pow, aeval_X, pow_two, hz, aeval_algebraMap_apply_eq_algebraMap_eval,
      aeval_algebraMap_apply_eq_algebraMap_eval, hA, hB, circ_eq_add, Complex.coe_algebraMap]
    push_cast
    field_simp

/-- An operator that commutes with the generator of the regular element commutes with the torus. -/
theorem commute_torF_of_commute {M : Module.End ℝ J} (h : Commute M (torGenE tau0))
    (t : Fin 4 → ℝ) : Commute M (F4.toEnd (torF t)) := by
  have key : ∀ P : Polynomial ℝ, Commute M (Polynomial.aeval (torGenE tau0) P) := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_right a M).mul_right (h.pow_right n)
  obtain ⟨P, hP⟩ := exists_aeval_torGenE t
  rw [← hP]
  exact key P

/-- A derivation that commutes with the generator of the regular element commutes with the
torus. -/
theorem mem_torDer_of_commute {D : DerJ} (h : Commute (D : Module.End ℝ J) (torGenE tau0)) :
    D ∈ torDer := fun t => Subtype.ext (LinearMap.ext fun x => by
  have h1 := LinearMap.congr_fun (commute_torF_of_commute h t) ((torF t)⁻¹ x)
  change (D : Module.End ℝ J) (torF t ((torF t)⁻¹ x)) =
    torF t ((D : Module.End ℝ J) ((torF t)⁻¹ x)) at h1
  rw [F4.apply_inv] at h1
  rw [AdJ_apply, ← h1])

end AlbertPairChannels
