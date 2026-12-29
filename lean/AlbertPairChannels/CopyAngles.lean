/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.15(3), for an arbitrary isomorphism onto `H₃(ℂ)`.

Let `χ` be an isomorphism of `H₃(ℂ)` onto the fixed algebra `B` of the stabilizer of a generic pair,
and `W` the unitary factor computed with it. The eigenvalues of `𝒰(q, K)` are those of the
paper for the eigenvalues `w₁, w₂, w₃` of `W`, and two isomorphisms give the same eigenvalues or the
complex conjugate ones. The proof uses two numbers that do not depend on the isomorphism:
`2 Re tr W = 2 tr((S^{-1/2} q^{1/2}) K^{1/2})`, because every isomorphism preserves the trace, and
`|tr W|²`, which is the trace of the restriction of `𝒰(q, K)` to `B`. They determine `tr W` up to
complex conjugation, hence the characteristic polynomial of `W`.
-/
import AlbertPairChannels.CopyIso
import AlbertPairChannels.ClassAngles

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-! ### An isomorphism preserves the trace -/

/-- The diagonal idempotent `e_i` of `H₃(ℂ)`. -/
def hE (i : Fin 3) : Herm3 := ⟨diagonal (Pi.single i 1), by
  change (diagonal _)ᴴ = _
  rw [diagonal_conjTranspose]
  congr 1
  funext j
  by_cases h : j = i
  · rw [h]; simp
  · simp [h]⟩

lemma hsq_hE (i : Fin 3) : hsq (hE i) = hE i := Subtype.ext (by
  change diagonal (Pi.single i 1) * diagonal (Pi.single i 1) = diagonal (Pi.single i (1 : ℂ))
  rw [diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = i
  · rw [h]; simp
  · simp [h])

lemma herm_diag_re (y : Herm3) (i : Fin 3) : (y : M3) i i = (((y : M3) i i).re : ℂ) :=
  (Complex.conj_eq_iff_re.1 (congrFun (congrFun (show (y : M3)ᴴ = y from y.2) i) i)).symm

lemma hconj_hE (i : Fin 3) (y : Herm3) : hconj (hE i) y = ((y : M3) i i).re • hE i :=
  Subtype.ext (by
    have h := herm_diag_re y i
    change diagonal (Pi.single i 1) * (y : M3) * (hE i : M3)ᴴ =
      ((y : M3) i i).re • diagonal (Pi.single i (1 : ℂ))
    rw [show (hE i : M3)ᴴ = diagonal (Pi.single i 1) from (hE i).2]
    ext j k
    rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply]
    by_cases hj : j = i
    · by_cases hk : k = i
      · subst hj; subst hk; simp [← h]
      · subst hj; simp [hk, Ne.symm hk]
    · simp [hj])

lemma sum_hmul_hE (y : Herm3) : ∑ i, hmul (hE i) y = y := Subtype.ext (by
  have h1 : ∑ i, (hE i : M3) = 1 := by
    change ∑ i, diagonal (Pi.single i (1 : ℂ)) = 1
    ext j k
    simp only [Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
    by_cases h : j = k
    · subst h; simp [Pi.single_apply]
    · simp [h]
  rw [Submodule.coe_sum]
  change ∑ i, (1 / 2 : ℝ) • ((hE i : M3) * y + (y : M3) * hE i) = y
  rw [← smul_sum, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, one_mul, mul_one]
  module)

lemma tr_P (a x : J) : tr (P a x) = tr ((a * a) * x) := by
  rw [P_apply, map_sub, map_smul, tr_assoc, smul_eq_mul]; ring

section
variable {χ : Herm3 →ₗ[ℝ] J}

/-- The trace is invariant: `tr χ(a y a) = tr χ(a² ∘ y)`. -/
lemma IsCopy.tr_hconj (h : IsCopy χ) (a y : Herm3) :
    tr (χ (hconj a y)) = tr (χ (hmul (hsq a) y)) := by
  rw [← h.map_P, tr_P, h.map_mul, h.map_sq]

lemma IsCopy.tr_hE (h : IsCopy χ) (i : Fin 3) : tr (χ (hE i)) = 1 := by
  -- the permutation matrices exchange the idempotents
  have key : ∀ i j : Fin 3, tr (χ (hE i)) = tr (χ (hE j)) := by
    intro i j
    have hs : ((Equiv.swap i j).permMatrix ℂ).IsHermitian := by
      rw [IsHermitian, conjTranspose_permMatrix, Equiv.swap_inv]
    have h2 : (Equiv.swap i j).permMatrix ℂ * (Equiv.swap i j).permMatrix ℂ = 1 := by
      rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]
    have h3 : hconj ((Equiv.swap i j).permMatrix ℂ) (hE i) = hE j := by
      refine Subtype.ext ?_
      change (Equiv.swap i j).permMatrix ℂ * diagonal (Pi.single i 1) *
        ((Equiv.swap i j).permMatrix ℂ)ᴴ = diagonal (Pi.single j 1)
      rw [hs.eq, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      ext a b
      rw [submatrix_apply, submatrix_apply, diagonal_apply, diagonal_apply, id, id,
        Equiv.symm_swap]
      simp only [EmbeddingLike.apply_eq_iff_eq]
      congr 1
      rw [Pi.single_apply, Pi.single_apply]
      congr 1
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have h4 := h.tr_hconj ⟨(Equiv.swap i j).permMatrix ℂ, hs⟩ (hE i)
    have h5 : hmul (hsq ⟨(Equiv.swap i j).permMatrix ℂ, hs⟩) (hE i) = hE i := by
      refine Subtype.ext ?_
      change (1 / 2 : ℝ) • ((Equiv.swap i j).permMatrix ℂ * (Equiv.swap i j).permMatrix ℂ *
        (hE i : M3) + (hE i : M3) * ((Equiv.swap i j).permMatrix ℂ *
          (Equiv.swap i j).permMatrix ℂ)) = hE i
      rw [h2, one_mul, mul_one]; module
    rw [h5] at h4
    rw [← h4]; exact congrArg (fun z => tr (χ z)) h3
  have h1 : ∑ i, tr (χ (hE i)) = 3 := by
    have h2 : ∑ i, hE i = hone := Subtype.ext (by
      rw [Submodule.coe_sum]
      change ∑ i, diagonal (Pi.single i (1 : ℂ)) = 1
      ext j k
      simp only [Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
      by_cases h : j = k
      · subst h; simp [Pi.single_apply]
      · simp [h])
    rw [← map_sum, ← map_sum, h2, h.map_one, tr_one]
  rw [Fin.sum_univ_three, key 1 0, key 2 0] at h1
  rw [key i 0]; linarith

/-- Every copy of `H₃(ℂ)` preserves the trace. -/
lemma IsCopy.tr_map (h : IsCopy χ) (y : Herm3) : (tr (χ y) : ℂ) = (y : M3).trace := by
  have h1 : ∀ i, tr (χ (hmul (hE i) y)) = ((y : M3) i i).re := fun i => by
    have := h.tr_hconj (hE i) y
    rw [hsq_hE, hconj_hE, map_smul, map_smul, h.tr_hE, smul_eq_mul, mul_one] at this
    exact this.symm
  have h2 : tr (χ y) = ∑ i, ((y : M3) i i).re := by
    conv_lhs => rw [← sum_hmul_hE y]
    rw [map_sum, map_sum]; exact sum_congr rfl fun i _ => h1 i
  rw [h2, Matrix.trace]
  push_cast
  exact sum_congr rfl fun i _ => (herm_diag_re y i).symm

end

/-! ### The real part of the trace of the unitary factor -/

/-- `P(x) x⁻¹ = x` for an invertible element. -/
lemma P_apply_invJ {x : J} (hx : nrm x ≠ 0) : P x (invJ x) = x := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  have h0 : ∀ i, d i ≠ 0 := by
    rw [← F4.nrm_map g, hd, nrm_diag] at hx
    exact fun i => prod_ne_zero_iff.1 hx i (mem_univ i)
  refine F4.injective g ?_
  rw [← F4.P_map, invJ_of hd hx, hd]
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_P_diag, dg_diag, dg_diag]
    have := h0 k
    field_simp
  · rw [en_P_diag, en_diag, en_diag, smul_zero]

section
variable {χ : Herm3 →ₗ[ℝ] J}

lemma herm_inv {s : M3} (hs : s.IsHermitian) : (s⁻¹).IsHermitian := by
  rw [IsHermitian, conjTranspose_nonsing_inv, hs.eq]

lemma IsCopy.invJ_map (h : IsCopy χ) {s : Herm3} (hs : (s : M3).PosDef) :
    invJ (χ s) = χ ⟨(s : M3)⁻¹, herm_inv s.2⟩ := by
  have hd : IsUnit (s : M3).det := (isUnit_iff_isUnit_det _).1 hs.isUnit
  have h0 := h.nrm_ne_zero hs.isUnit
  have h1 : P (χ s) (χ ⟨(s : M3)⁻¹, herm_inv s.2⟩) = χ s := by
    rw [h.map_P]
    congr 1
    refine Subtype.ext ?_
    change (s : M3) * (s : M3)⁻¹ * (s : M3)ᴴ = s
    rw [mul_nonsing_inv _ hd, one_mul]; exact s.2
  have h2 := P_apply_invJ h0
  have h3 := congrArg (P (invJ (χ s))) (h2.trans h1.symm)
  rwa [← Module.End.mul_apply, ← Module.End.mul_apply, P_invJ_mul h0] at h3

/-- `2 Re tr W` is the number `s` of the pair, for every copy of `H₃(ℂ)`. -/
theorem IsCopy.sPair_eq (h : IsCopy χ) {a b s : Herm3} {W : M3} (ha : (a : M3).PosDef)
    (hb : (b : M3).PosDef) (hs : (s : M3).PosDef) (hW : W ∈ unitaryGroup (Fin 3) ℂ)
    (hp : (a : M3) * b = (s : M3) * W) : sPair (χ (hsq a)) (χ (hsq b)) = 2 * W.trace.re := by
  have h2 := (polar_factor ha hb hs hW hp).1
  have ea : (a : M3)ᴴ = a := a.2
  have eb : (b : M3)ᴴ = b := b.2
  have es : (s : M3)ᴴ = s := s.2
  have hd : IsUnit (s : M3).det := (isUnit_iff_isUnit_det _).1 hs.isUnit
  have hS : starJ (χ (hsq a)) (χ (hsq b)) = χ (hsq s) := by
    rw [starJ, Ps, h.sqrt_sq ha, h.map_P]
    congr 1
    refine Subtype.ext ?_
    change (a : M3) * ((b : M3) * b) * (a : M3)ᴴ = (s : M3) * s
    rw [ea, h2]
  have h5 : (s : M3)⁻¹ * a * b = W := by
    rw [mul_assoc, hp, ← mul_assoc, nonsing_inv_mul _ hd, one_mul]
  have h6 : ((a : M3) * (s : M3)⁻¹ * b).trace = conj W.trace := by
    have : ((a : M3) * (s : M3)⁻¹ * b).trace =
        (((s : M3)⁻¹ * (a : M3) * (b : M3))ᴴ).trace := by
      rw [conjTranspose_mul, conjTranspose_mul, ea, eb, (herm_inv s.2).eq, trace_mul_comm (b : M3)]
    rw [this, trace_conjTranspose, h5]; rfl
  rw [sPair, hS, h.sqrt_sq hs, h.sqrt_sq ha, h.sqrt_sq hb, h.invJ_map hs, ← h.map_mul, ← h.map_mul]
  have h7 := h.tr_map (hmul (hmul ⟨(s : M3)⁻¹, herm_inv s.2⟩ a) b)
  have h8 : ((hmul (hmul ⟨(s : M3)⁻¹, herm_inv s.2⟩ a) b : Herm3) : M3).trace =
      ((W.trace.re : ℝ) : ℂ) := by
    change ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((s : M3)⁻¹ * a + (a : M3) * (s : M3)⁻¹) * (b : M3) +
      (b : M3) * ((1 / 2 : ℝ) • ((s : M3)⁻¹ * a + (a : M3) * (s : M3)⁻¹)))).trace = _
    rw [trace_smul, trace_add, trace_mul_comm (b : M3), smul_mul_assoc, trace_smul, add_mul,
      trace_add, h6, h5, Complex.add_conj, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  rw [h8] at h7
  rw [Complex.ofReal_injective h7]

end

/-! ### The trace of the restriction -/

/-- The map `y ↦ W y W*` of `H₃(ℂ)`. -/
def hconjL (W : M3) : Module.End ℝ Herm3 where
  toFun := hconj W
  map_add' x y := Subtype.ext (by
    change W * ((x : M3) + y) * Wᴴ = W * (x : M3) * Wᴴ + W * (y : M3) * Wᴴ
    rw [mul_add, add_mul])
  map_smul' r x := Subtype.ext (by
    change W * (r • (x : M3)) * Wᴴ = r • (W * (x : M3) * Wᴴ)
    rw [mul_smul_comm, smul_mul_assoc])

lemma hconjL_mul (V W : M3) : hconjL (V * W) = hconjL V * hconjL W :=
  LinearMap.ext fun y => Subtype.ext (by
    change V * W * y * (V * W)ᴴ = V * (W * y * Wᴴ) * Vᴴ
    rw [conjTranspose_mul]; simp only [mul_assoc])

/-- Coordinates of the hermitian matrices. -/
noncomputable def hermEquiv : Herm3 ≃ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℂ) where
  toFun y := (fun i => ((y : M3) i i).re, fun k => (y : M3) (k + 1) (k + 2))
  map_add' x y := rfl
  map_smul' r x := Prod.ext (funext fun i => by
    change ((r • (x : M3)) i i).re = r * ((x : M3) i i).re
    rw [Matrix.smul_apply, Complex.smul_re, smul_eq_mul]) rfl
  invFun p := ⟨!![(p.1 0 : ℂ), p.2 2, conj (p.2 1); conj (p.2 2), p.1 1, p.2 0;
    p.2 1, conj (p.2 0), p.1 2], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose]⟩
  left_inv y := Subtype.ext (by
    have h : ∀ i j, conj ((y : M3) i j) = (y : M3) j i := fun i j =>
      congrFun (congrFun (show (y : M3)ᴴ = y from y.2) j) i
    ext i j
    fin_cases i <;> fin_cases j
    · exact (herm_diag_re y 0).symm
    · rfl
    · exact h 2 0
    · exact h 0 1
    · exact (herm_diag_re y 1).symm
    · rfl
    · rfl
    · exact h 1 2
    · exact (herm_diag_re y 2).symm)
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> simp
    · fin_cases i <;> rfl

/-- The trace of `y ↦ W y W*` on `H₃(ℂ)` is `|tr W|²`. -/
theorem trace_hconjL (W : SU3) :
    LinearMap.trace ℝ Herm3 (hconjL W) = Complex.normSq (W : M3).trace := by
  obtain ⟨w, -, hw⟩ := exists_isEig W
  obtain ⟨ht, V, hV⟩ := hw.exists_conj
  have h1 : (W : M3) = V * diagonal w * (V : M3)ᴴ := congrArg Subtype.val hV
  have h2 : LinearMap.trace ℝ Herm3 (hconjL W) = LinearMap.trace ℝ Herm3 (hconjL (diagonal w)) := by
    rw [h1, hconjL_mul, LinearMap.trace_mul_comm, ← hconjL_mul, ← mul_assoc, V.star_mul, one_mul]
  have h3 : hconjL (diagonal w) = hermEquiv.symm.conj (LinearMap.prodMap LinearMap.id
      (mulV fun k => w (k + 1) * conj (w (k + 2)))) := by
    refine LinearMap.ext fun y => ?_
    rw [LinearEquiv.conj_apply_apply]
    refine hermEquiv.injective ?_
    rw [LinearEquiv.apply_symm_apply]
    have h4 : ∀ i j, ((hconj (diagonal w) y : Herm3) : M3) i j =
        w i * (y : M3) i j * conj (w j) := fun i j => by
      change (diagonal w * (y : M3) * (diagonal w)ᴴ) i j = _
      rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · change (((hconj (diagonal w) y : Herm3) : M3) i i).re = ((y : M3) i i).re
      rw [h4, show w i * (y : M3) i i * conj (w i) = w i * conj (w i) * (y : M3) i i by ring,
        ht.1, one_mul]
    · change ((hconj (diagonal w) y : Herm3) : M3) (k + 1) (k + 2) =
        w (k + 1) * conj (w (k + 2)) * (y : M3) (k + 1) (k + 2)
      rw [h4]; ring
  rw [h2, h3, LinearMap.trace_conj', LinearMap.trace_prodMap', trace_mulV, LinearMap.trace_id,
    Module.finrank_fin_fun, hw.trace, sw]
  have h5 := re_sum_ratio w ht
  rw [← mul_sum]
  push_cast
  linarith [Complex.re_sum univ w]

/-! ### The angles -/

variable {q K : J}

/-- The number `|tr W|²` is the trace of the restriction of `𝒰(q, K)` to `B`, so it is the same for
all isomorphisms. -/
lemma trace_restrict {χ χ' : Herm3 ≃ₗ[ℝ] fixStab q K} {W W' : SU3}
    (h : ∀ y : Herm3, Uc q K (χ y) = χ (hconj W y))
    (h' : ∀ y : Herm3, Uc q K (χ' y) = χ' (hconj W' y)) :
    Complex.normSq (W : M3).trace = Complex.normSq (W' : M3).trace := by
  rw [← trace_hconjL, ← trace_hconjL]
  have e : hconjL (W' : M3) = (χ.trans χ'.symm).conj (hconjL (W : M3)) := by
    refine LinearMap.ext fun y => ?_
    rw [LinearEquiv.conj_apply_apply]
    refine χ'.injective (Subtype.ext ?_)
    change ((χ' (hconj W' y) : fixStab q K) : J) =
      χ' (χ'.symm (χ (hconj W (χ.symm (χ' y)))))
    rw [LinearEquiv.apply_symm_apply, ← h', ← h, LinearEquiv.apply_symm_apply]
  rw [e, LinearMap.trace_conj']

/-- Two elements of `SU(3)` whose traces have the same real part and the same modulus have the same
eigenvalues up to a common complex conjugation. -/
lemma eig_or_conj {W W' : SU3} (h1 : (W : M3).trace.re = (W' : M3).trace.re)
    (h2 : Complex.normSq (W : M3).trace = Complex.normSq (W' : M3).trace) {w : Fin 3 → ℂ}
    (hw : IsEig W w) : IsEig W' w ∨ IsEig W' fun k => (w k)⁻¹ := by
  obtain ⟨w', ht', hw'⟩ := exists_isEig W'
  have ht := hw.isTor
  have hc : (fun k => (w k)⁻¹) = fun k => conj (w k) :=
    funext fun k => (eq_inv_of_mul_eq_one_right (ht.1 k)).symm
  rw [hw.trace, hw'.trace] at h1 h2
  have h3 : (sw w).im ^ 2 = (sw w').im ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply, h1] at h2
    linear_combination h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
  · left
    rw [IsEig, hw', ht'.prod_X_sub, ht.prod_X_sub, Complex.ext h1 h4]
  · right
    have h5 : sw (fun k => conj (w k)) = sw w' := by
      rw [sw, ← map_sum]
      change conj (sw w) = sw w'
      refine Complex.ext (by rw [Complex.conj_re]; exact h1) ?_
      rw [Complex.conj_im, h4, neg_neg]
    rw [hc, IsEig, hw', ht'.prod_X_sub, ht.conj'.prod_X_sub, h5]

/-- **Theorem 6.15**(3), for every isomorphism `χ` of `H₃(ℂ)` onto `B`. Let `(q, K)` be a generic
pair of the cone, `q = χ(a²)`, `K = χ(b²)`, `a b = s W` the polar decomposition, and `w₁, w₂, w₃`
the eigenvalues of `W`. Then

* `𝒰(q, K)` is conjugate in `F₄` to the element `(W, 1)` of `SU(3) × SU(3)`;
* its eigenvalues are `1`, three times, the ratios `w_i / w_j`, `i ≠ j`, once, and the numbers `w_k`
  and `w_k⁻¹`, three times;
* the unitary factor `W'` for another isomorphism has the eigenvalues `w_k` or the eigenvalues
  `w_k⁻¹`. -/
theorem generic_Uc_angles (hq : q ∈ Om) (hK : K ∈ Om) (hg : IsGeneric q K)
    (χ : Herm3 ≃ₗ[ℝ] fixStab q K) (hχ : IsCopy ((fixStab q K).subtype ∘ₗ χ.toLinearMap))
    {a b s : Herm3} {W : SU3} (ha : (a : M3).PosDef) (hb : (b : M3).PosDef)
    (hs : (s : M3).PosDef) (hqa : q = χ (hsq a)) (hKb : K = χ (hsq b))
    (hp : (a : M3) * b = (s : M3) * W) {w : Fin 3 → ℂ} (hw : IsEig W w) :
    (∃ g : F4, g * Uc q K * g⁻¹ = act (W, 1)) ∧
    (F4.toEnd (Uc q K)).charpoly.map (algebraMap ℝ ℂ) = (Polynomial.X - 1) ^ 3 *
      ((∏ k, ((Polynomial.X - Polynomial.C (w (k + 1) / w (k + 2))) *
        (Polynomial.X - Polynomial.C (w (k + 2) / w (k + 1))))) *
      (∏ k, ((Polynomial.X - Polynomial.C (w k)) *
        (Polynomial.X - Polynomial.C (w k)⁻¹))) ^ 3) ∧
    ∀ (χ' : Herm3 ≃ₗ[ℝ] fixStab q K), IsCopy ((fixStab q K).subtype ∘ₗ χ'.toLinearMap) →
      ∀ (a' b' s' : Herm3) (W' : SU3), (a' : M3).PosDef → (b' : M3).PosDef → (s' : M3).PosDef →
        q = χ' (hsq a') → K = χ' (hsq b') → (a' : M3) * b' = (s' : M3) * W' →
        IsEig W' w ∨ IsEig W' fun k => (w k)⁻¹ := by
  have h1 : ∀ y : Herm3, Uc q K (χ y) = χ (hconj W y) := fun y => by
    have := (hχ.Uc_apply ha hb hs W.2.1 hp).2.2 y
    change Uc (χ (hsq a)) (χ (hsq b)) (χ y) = χ (hconj W y) at this
    rwa [← hqa, ← hKb] at this
  have h2 : sPair q K = 2 * (W : M3).trace.re := by
    have := hχ.sPair_eq ha hb hs W.2.1 hp
    change sPair (χ (hsq a)) (χ (hsq b)) = _ at this
    rwa [← hqa, ← hKb] at this
  -- the comparison of two isomorphisms
  have key : ∀ (χ' : Herm3 ≃ₗ[ℝ] fixStab q K),
      IsCopy ((fixStab q K).subtype ∘ₗ χ'.toLinearMap) → ∀ (a' b' s' : Herm3) (W' : SU3),
      (a' : M3).PosDef → (b' : M3).PosDef → (s' : M3).PosDef → q = χ' (hsq a') →
      K = χ' (hsq b') → (a' : M3) * b' = (s' : M3) * W' →
      IsEig W' w ∨ IsEig W' fun k => (w k)⁻¹ := by
    intro χ' hχ' a' b' s' W' ha' hb' hs' hqa' hKb' hp'
    have h1' : ∀ y : Herm3, Uc q K (χ' y) = χ' (hconj W' y) := fun y => by
      have := (hχ'.Uc_apply ha' hb' hs' W'.2.1 hp').2.2 y
      change Uc (χ' (hsq a')) (χ' (hsq b')) (χ' y) = χ' (hconj W' y) at this
      rwa [← hqa', ← hKb'] at this
    have h2' : sPair q K = 2 * (W' : M3).trace.re := by
      have := hχ'.sPair_eq ha' hb' hs' W'.2.1 hp'
      change sPair (χ' (hsq a')) (χ' (hsq b')) = _ at this
      rwa [← hqa', ← hKb'] at this
    exact eig_or_conj (by linarith) (trace_restrict h1 h1') hw
  -- the standard copy
  obtain ⟨g, χ₀, hχ₀, hg₀⟩ := fixStab_iso hg
  obtain ⟨a₀, b₀, s₀, W₀, ha₀, hb₀, hs₀, hq₀, hK₀, hp₀, -, hW₀, -⟩ := generic_Uc_iso hq hK χ₀ hχ₀
  have hP : ∀ v, IsEig ⟨W₀, hW₀⟩ v → PolarEig q K v := fun v hv => by
    refine ⟨g, a₀, b₀, s₀, ⟨W₀, hW₀⟩, ha₀, hb₀, hs₀, hp₀, ?_, ?_, hv⟩
    · conv_lhs => rw [hq₀, hg₀, F4.apply_inv]
      rfl
    · conv_lhs => rw [hK₀, hg₀, F4.apply_inv]
      rfl
  have ht := hw.isTor
  have hc : (fun k => (w k)⁻¹) = fun k => conj (w k) :=
    funext fun k => (eq_inv_of_mul_eq_one_right (ht.1 k)).symm
  have h3 : PolarEig q K w ∨ PolarEig q K fun k => (w k)⁻¹ :=
    (key χ₀ hχ₀ a₀ b₀ s₀ ⟨W₀, hW₀⟩ ha₀ hb₀ hs₀ hq₀ hK₀ hp₀).imp (hP _) (hP _)
  refine ⟨?_, ?_, key⟩
  · obtain ⟨_, V, hV⟩ := hw.exists_conj
    have h4 : act (W, 1) = act (V, 1) * act (dS w ht, 1) * (act (V, 1))⁻¹ := by
      rw [hV, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      exact Prod.ext rfl (by simp)
    rcases h3 with h3 | h3
    · obtain ⟨g', hg'⟩ := h3.conj_dS
      refine ⟨act (V, 1) * g'⁻¹, ?_⟩
      rw [h4, hg']; group
    · rw [hc] at h3
      obtain ⟨g', hg'⟩ := h3.conj_dS
      refine ⟨act (V, 1) * kap⁻¹ * g'⁻¹, ?_⟩
      rw [h4, hg', ← kap_act ht]; group
  · rcases h3 with h3 | h3
    · exact polar_charpoly h3
    · rw [polar_charpoly h3]
      have e1 : ∀ i j, (w i)⁻¹ / (w j)⁻¹ = w j / w i := fun i j => by
        rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
      simp only [e1, inv_inv]
      exact congrArg₂ (fun x y => (Polynomial.X - 1) ^ 3 * (x * y ^ 3))
        (prod_congr rfl fun k _ => mul_comm _ _) (prod_congr rfl fun k _ => mul_comm _ _)

end AlbertPairChannels
