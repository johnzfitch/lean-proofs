/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6.5: the spectrum of the operators that are, in suitable coordinates of a real vector
space of dimension 27, the identity on `ℝ³` and the multiplication of twelve complex coordinates
by the numbers `w₁ w̄₂, w₂ w̄₃, w₃ w̄₁` and `w̄₁, w̄₂, w̄₃` (three times each).

The characteristic polynomial, the trace, the determinant of `1 + f`, the function
`e₂₄(f - 1)`, the dimension of the fixed space and an annihilating polynomial of degree 13.
-/
import AlbertPairChannels.BlockSpectrum
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace AlbertPairChannels

open Finset Matrix
open scoped ComplexConjugate

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The indices of the twelve complex coordinates. -/
abbrev CIx : Type := Fin 3 ⊕ Fin 3 × Fin 3

/-- The space `ℝ³ ⊕ ℂ¹²` of coordinates. -/
abbrev Mod27 : Type := (Fin 3 → ℝ) × (CIx → ℂ)

/-- The twelve factors: `w_i w̄_j` and `w̄_k`. -/
def cf (w : Fin 3 → ℂ) : CIx → ℂ :=
  Sum.elim (fun k => w (k + 1) * conj (w (k + 2))) fun p => conj (w p.1)

/-- The operator with the given factors: the identity on `ℝ³` and `z ↦ (c_i z_i)` on `ℂ¹²`. -/
noncomputable def modA (c : CIx → ℂ) : Module.End ℝ Mod27 :=
  LinearMap.prodMap LinearMap.id (mulV c)

/-- `f` is the operator with the eigenvalues belonging to `w₁, w₂, w₃` in suitable coordinates. -/
def HasSpec (f : Module.End ℝ E) (w : Fin 3 → ℂ) : Prop :=
  ∃ e : E ≃ₗ[ℝ] Mod27, f = e.symm.conj (modA (cf w))

/-! ### The characteristic polynomial, the trace and the determinant -/

section spec

variable {f : Module.End ℝ E} {w : Fin 3 → ℂ}

/-- A product over the twelve factors. -/
lemma prod_cf {M : Type*} [CommMonoid M] (F : ℂ → M) (hF : ∀ z, F (conj z) = F z)
    (w : Fin 3 → ℂ) :
    ∏ i, F (cf w i) = (∏ k, F (w (k + 1) * conj (w (k + 2)))) * (∏ k, F (w k)) ^ 3 := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [cf, Sum.elim_inr, Sum.elim_inl, hF, prod_const, card_univ, Fintype.card_fin]
  rw [Finset.prod_pow]

lemma charpoly_modA (c : CIx → ℂ) :
    (modA c).charpoly = (Polynomial.X - 1) ^ 3 * ∏ i, quadP (c i) := by
  have h1 : (LinearMap.id : Module.End ℝ (Fin 3 → ℝ)).charpoly = (Polynomial.X - 1) ^ 3 := by
    have := LinearMap.charpoly_one (R := ℝ) (M := Fin 3 → ℝ)
    rwa [Module.finrank_fin_fun] at this
  rw [modA, LinearMap.charpoly_prodMap, charpoly_mulV, h1]

open Polynomial in
/-- **Proposition 6.14**, the real eigenvalue multiplicities: the eigenvalue `1` has multiplicity
three, each of the three pairs `w_k, w̄_k` has multiplicity three (real multiplicity six), and each
of the three pairs `w_i w̄_j, w̄_i w_j` has multiplicity one (real multiplicity two). -/
theorem HasSpec.charpoly [Module.Finite ℝ E] (h : HasSpec f w) : f.charpoly =
    (X - 1) ^ 3 * ((∏ k, quadP (w (k + 1) * conj (w (k + 2)))) * (∏ k, quadP (w k)) ^ 3) := by
  obtain ⟨e, rfl⟩ := h
  rw [LinearEquiv.charpoly_conj, charpoly_modA, prod_cf _ quadP_conj]

/-- The trace of the operator. -/
theorem HasSpec.trace (h : HasSpec f w) : LinearMap.trace ℝ E f =
    3 + 2 * ∑ k, (w (k + 1) * conj (w (k + 2))).re + 6 * ∑ k, (w k).re := by
  obtain ⟨e, rfl⟩ := h
  rw [LinearMap.trace_conj', modA, LinearMap.trace_prodMap', trace_mulV, LinearMap.trace_id,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [cf, Sum.elim_inr, Sum.elim_inl, sum_const, card_univ, Fintype.card_fin,
    Complex.conj_re, Fin.sum_univ_three, Module.finrank_fin_fun]
  push_cast
  ring

lemma modA_one_add (c : CIx → ℂ) : 1 + modA c =
    LinearMap.prodMap ((2 : ℝ) • LinearMap.id) (mulV fun i => 1 + c i) := by
  refine LinearMap.ext fun x => Prod.ext (funext fun k => ?_) (funext fun i => ?_)
  · change x.1 k + x.1 k = 2 * x.1 k; ring
  · change x.2 i + c i * x.2 i = (1 + c i) * x.2 i; ring

lemma modA_sub_one (c : CIx → ℂ) : modA c - 1 =
    LinearMap.prodMap 0 (mulV fun i => c i - 1) := by
  refine LinearMap.ext fun x => Prod.ext (funext fun k => ?_) (funext fun i => ?_)
  · change x.1 k - x.1 k = 0; ring
  · change c i * x.2 i - x.2 i = (c i - 1) * x.2 i; ring

/-- The determinant of `1 + 𝒰` on `J`. -/
theorem HasSpec.det_one_add (h : HasSpec f w) : LinearMap.det (1 + f) =
    8 * ((∏ k, Complex.normSq (1 + w (k + 1) * conj (w (k + 2)))) *
      (∏ k, Complex.normSq (1 + w k)) ^ 3) := by
  obtain ⟨e, rfl⟩ := h
  have h1 : 1 + e.symm.conj (modA (cf w)) = e.symm.conj (1 + modA (cf w)) := by
    rw [map_add]; congr 1; exact (e.symm.conj_id).symm
  have h2 : ∀ z : ℂ, Complex.normSq (1 + conj z) = Complex.normSq (1 + z) := fun z => by
    rw [← Complex.normSq_conj, map_add, map_one, Complex.conj_conj]
  rw [h1]
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, modA_one_add,
    LinearMap.det_prodMap, det_mulV, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_fin_fun, prod_cf (fun z => Complex.normSq (1 + z)) h2]
  norm_num

/-- The elementary symmetric function `e₂₄` of the eigenvalues of `f - 1`, up to the sign `+1` the
coefficient of `T³` in the characteristic polynomial of `f - 1` (`e24_eq_esymm`). -/
noncomputable def e24 [Module.Finite ℝ E] (f : Module.End ℝ E) : ℝ := (f - 1).charpoly.coeff 3

/-- `e₂₄(𝒰 - 1)` is the product of the twenty-four numbers `μ - 1`, where `μ` runs over the
eigenvalues other than the three permanent eigenvalues `1`. -/
theorem HasSpec.e24 [Module.Finite ℝ E] (h : HasSpec f w) : e24 f =
    (∏ k, Complex.normSq (w (k + 1) * conj (w (k + 2)) - 1)) *
      (∏ k, Complex.normSq (w k - 1)) ^ 3 := by
  obtain ⟨e, rfl⟩ := h
  have h1 : e.symm.conj (modA (cf w)) - 1 = e.symm.conj (modA (cf w) - 1) := by
    rw [map_sub]; congr 1; exact (e.symm.conj_id).symm
  have h2 : ∀ z : ℂ, Complex.normSq (conj z - 1) = Complex.normSq (z - 1) := fun z => by
    rw [← Complex.normSq_conj, map_sub, map_one, Complex.conj_conj]
  have h3 : (0 : Module.End ℝ (Fin 3 → ℝ)).charpoly = Polynomial.X ^ 3 := by
    rw [LinearMap.charpoly_zero, Module.finrank_fin_fun]
  rw [AlbertPairChannels.e24, h1, LinearEquiv.charpoly_conj, modA_sub_one,
    LinearMap.charpoly_prodMap, charpoly_mulV, h3, Polynomial.coeff_X_pow_mul',
    ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp only [quadP_eval_zero]
  exact prod_cf (fun z => Complex.normSq (z - 1)) h2 w

/-- The dimension of the fixed space: `3` plus two for every coincidence of two of the numbers
`w_k`, plus six for every `w_k` that is equal to `1`. -/
theorem HasSpec.finrank_fix (hw : ∀ k, w k * conj (w k) = 1) (h : HasSpec f w) :
    Module.finrank ℝ (LinearMap.ker (f - 1)) =
      3 + 2 * #{k | w (k + 1) = w (k + 2)} + 6 * #{k | w k = 1} := by
  obtain ⟨e, rfl⟩ := h
  have h1 : e.symm.conj (modA (cf w)) - 1 = e.symm.conj (modA (cf w) - 1) := by
    rw [map_sub]; congr 1; exact (e.symm.conj_id).symm
  have h2 : LinearMap.ker (e.symm.conj (modA (cf w) - 1)) =
      (LinearMap.ker (modA (cf w) - 1)).map e.symm.toLinearMap := by
    ext x
    rw [LinearMap.mem_ker, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      LinearEquiv.map_eq_zero_iff, Submodule.mem_map]
    exact ⟨fun h => ⟨e x, h, e.symm_apply_apply x⟩, fun ⟨y, hy, h⟩ => by
      rw [← h]; change (modA (cf w) - 1) (e (e.symm y)) = 0; rw [e.apply_symm_apply]; exact hy⟩
  have h3 : modA (cf w) - 1 = LinearMap.prodMap 0 (mulV (cf w) - LinearMap.id) := by
    rw [modA_sub_one]
    congr 1
    refine LinearMap.ext fun z => funext fun i => ?_
    change (cf w i - 1) * z i = cf w i * z i - z i; ring
  let e3 : LinearMap.ker (modA (cf w) - 1) ≃ₗ[ℝ]
      (Fin 3 → ℝ) × LinearMap.ker (mulV (cf w) - LinearMap.id) :=
    { toFun := fun z => (z.1.1, ⟨z.1.2, by
        have := LinearMap.congr_fun h3 z.1
        rw [LinearMap.mem_ker.1 z.2] at this; exact (congrArg Prod.snd this).symm⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨(p.1, p.2.1), by
        rw [h3]; exact Prod.ext rfl p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h4 : ∀ k, cf w (Sum.inl k) = 1 ↔ w (k + 1) = w (k + 2) := fun k => by
    change w (k + 1) * conj (w (k + 2)) = 1 ↔ _
    constructor
    · intro h
      linear_combination w (k + 2) * h - w (k + 1) * hw (k + 2)
    · intro h; rw [h]; exact hw _
  have h5 : ∀ p : Fin 3 × Fin 3, cf w (Sum.inr p) = 1 ↔ w p.1 = 1 := fun p => by
    change conj (w p.1) = 1 ↔ _
    exact map_eq_one_iff _ (RingHom.injective _)
  have h6 : #{i | cf w i = 1} = #{k | w (k + 1) = w (k + 2)} + 3 * #{k | w k = 1} := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [h4, h5, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.mul_sum]
  rw [h1, h2, LinearEquiv.finrank_map_eq, e3.finrank_eq, Module.finrank_prod, finrank_fix_mulV,
    Module.finrank_fin_fun, h6]
  ring

/-! ### The annihilating polynomial of degree 13 -/

open Polynomial in
/-- The polynomial `(T - 1) ∏ (T - w_i w̄_j)(T - w̄_i w_j) ∏ (T - w_k)(T - w̄_k)`. -/
noncomputable def annP (w : Fin 3 → ℂ) : ℝ[X] :=
  (X - 1) * ((∏ k, quadP (w (k + 1) * conj (w (k + 2)))) * ∏ k, quadP (w k))

lemma annP_monic (w : Fin 3 → ℂ) : (annP w).Monic :=
  (Polynomial.monic_X_sub_C (1 : ℝ)).mul
    ((Polynomial.monic_prod_of_monic _ _ fun _ _ => quadP_monic _).mul
      (Polynomial.monic_prod_of_monic _ _ fun _ _ => quadP_monic _))

lemma annP_natDegree (w : Fin 3 → ℂ) : (annP w).natDegree = 13 := by
  have h1 : (∏ k, quadP (w (k + 1) * conj (w (k + 2)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => quadP_monic _
  have h2 : (∏ k, quadP (w k)).Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => quadP_monic _
  have h3 : (Polynomial.X - 1 : Polynomial ℝ).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have h4 : (Polynomial.X - 1 : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C 1
  rw [annP, h4.natDegree_mul (h1.mul h2), h1.natDegree_mul h2,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ => quadP_monic _,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ => quadP_monic _]
  simp only [quadP_natDegree, sum_const, card_univ, Fintype.card_fin, h3]
  rfl

lemma aeval_modA (c : CIx → ℂ) (p : Polynomial ℝ) :
    Polynomial.aeval (modA c) p = LinearMap.prodMap (p.eval 1 • LinearMap.id)
      (Polynomial.aeval (mulV c) p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine LinearMap.ext fun z => Prod.ext ?_ ?_ <;> simp [Module.algebraMap_end_apply]
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add]
    refine LinearMap.ext fun z => Prod.ext ?_ ?_ <;> simp [add_smul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, h, map_mul (Polynomial.aeval (mulV c)) _ Polynomial.X,
      Polynomial.aeval_X, Polynomial.aeval_X]
    refine LinearMap.ext fun z => Prod.ext ?_ ?_ <;> simp [modA]

/-- **Corollary 6.17**: the operator satisfies a polynomial equation of degree `13`. -/
theorem HasSpec.aeval_annP (h : HasSpec f w) : Polynomial.aeval f (annP w) = 0 := by
  obtain ⟨e, rfl⟩ := h
  have h1 : e.symm.conj (modA (cf w)) = e.symm.conjAlgEquiv ℝ (modA (cf w)) := rfl
  have h2 : Polynomial.aeval (modA (cf w)) (annP w) = 0 := by
    have h3 : (annP w).eval 1 = 0 := by simp [annP]
    have h4 : ∀ i, ((annP w).map (algebraMap ℝ ℂ)).eval (cf w i) = 0 := fun i => by
      rw [annP, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.map_prod, Polynomial.map_prod, Polynomial.eval_prod, Polynomial.eval_prod]
      rcases i with k | p
      · rw [Finset.prod_eq_zero (mem_univ k) (quadP_root _), zero_mul, mul_zero]
      · have h5 : ((quadP (w p.1)).map (algebraMap ℝ ℂ)).eval (cf w (Sum.inr p)) = 0 := by
          rw [← quadP_conj]; exact quadP_root _
        rw [mul_eq_zero, mul_eq_zero]
        exact Or.inr (Or.inr (Finset.prod_eq_zero (mem_univ p.1) h5))
    rw [aeval_modA, aeval_mulV, h3]
    refine LinearMap.ext fun z => Prod.ext (zero_smul ℝ _) (funext fun i => ?_)
    exact (congrArg (· * z.2 i) (h4 i)).trans (zero_mul _)
  rw [h1, ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply, h2, map_zero]

/-- **Corollary 6.17**: the minimal polynomial has degree at most `13`. -/
theorem HasSpec.minpoly_le (h : HasSpec f w) : (minpoly ℝ f).natDegree ≤ 13 := by
  rw [← annP_natDegree w]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd ℝ f h.aeval_annP) (annP_monic w).ne_zero

/-- **Corollary 6.17**: there are at most `13` distinct eigenvalues over `ℂ`. -/
theorem HasSpec.card_roots_le [Module.Finite ℝ E] (h : HasSpec f w) :
    (f.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.card ≤ 13 := by
  have h1 : (f.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset ⊆
      ((annP w).map (algebraMap ℝ ℂ)).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def] at hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((annP_monic w).map _).ne_zero,
      Polynomial.IsRoot.def]
    have hz2 := hz.2
    rw [h.charpoly] at hz2
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow,
      mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hz2
    rw [annP]
    simp only [Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero]
    exact hz2
  refine (Finset.card_le_card h1).trans ((Multiset.toFinset_card_le _).trans ?_)
  refine (Polynomial.card_roots' _).trans ?_
  rw [(annP_monic w).natDegree_map, annP_natDegree]

end spec

/-! ### Polynomials of degree at most twelve -/

/-- The polynomials of degree at most twelve in `f`. -/
noncomputable def poly12 (f : Module.End ℝ E) : Submodule ℝ (Module.End ℝ E) :=
  (Polynomial.degreeLT ℝ 13).map (Polynomial.aeval f).toLinearMap

lemma mem_poly12 {f g : Module.End ℝ E} :
    g ∈ poly12 f ↔ ∃ p : Polynomial ℝ, p.degree < 13 ∧ g = Polynomial.aeval f p := by
  rw [poly12, Submodule.mem_map]
  exact exists_congr fun p => and_congr Polynomial.mem_degreeLT eq_comm

/-- **Corollary 6.17**: every polynomial in the operator, in particular every power, is a
polynomial of degree at most twelve in the operator. -/
theorem HasSpec.aeval_mem {f : Module.End ℝ E} {w : Fin 3 → ℂ} (h : HasSpec f w)
    (p : Polynomial ℝ) : Polynomial.aeval f p ∈ poly12 f := by
  refine mem_poly12.2 ⟨p %ₘ annP w, ?_, ?_⟩
  · have := Polynomial.degree_modByMonic_lt p (annP_monic w)
    rwa [Polynomial.degree_eq_natDegree (annP_monic w).ne_zero, annP_natDegree] at this
  · conv_lhs => rw [← Polynomial.modByMonic_add_div p (annP w)]
    rw [map_add, map_mul, h.aeval_annP, zero_mul, add_zero]

/-- **Corollary 6.17**, the recurrence for the traces: its coefficients are those of a polynomial
that annihilates the operator, for example of the minimal polynomial. -/
theorem trace_recurrence {f : Module.End ℝ E} {p : Polynomial ℝ} (hp : Polynomial.aeval f p = 0)
    (m : ℕ) : ∑ i ∈ range (p.natDegree + 1), p.coeff i * LinearMap.trace ℝ E (f ^ (m + i)) = 0 := by
  have h1 : f ^ m * Polynomial.aeval f p = 0 := by rw [hp, mul_zero]
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at h1
  have h2 := congrArg (LinearMap.trace ℝ E) h1
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, ← pow_add, smul_eq_mul]

end AlbertPairChannels
