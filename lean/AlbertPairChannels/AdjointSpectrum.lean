/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.14 (the statements on the derivations) and Lemma 6.23: the adjoint action of the
compact factor on the Lie algebra of the derivations of `J`.

In the coordinates `f = h ⊕ h' ⊕ m` of Proposition 6.12 the element `(W, 1)` acts by
`(Z, X, S) ↦ (W Z W*, X, W S Wᵀ)`. For diagonal `W` this multiplies the entries of `Z` by `w_i w̄_j`
and those of the three symmetric matrices `S` by `w_i w_j`. So the characteristic polynomial of
the adjoint action and the dimension of the centralizer can be read off.
-/
import AlbertPairChannels.PolarSpectrum
import AlbertPairChannels.Minors
import AlbertPairChannels.TraceAlgebra

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The model of the adjoint action -/

/-- The indices of the complex coordinates of `h' ⊕ m`. -/
abbrev DIx : Type := Fin 3 ⊕ Fin 3 × Fin 6

/-- The space of coordinates: `(ℝ² ⊕ su(3)) ⊕ ℂ²¹`. -/
abbrev Mod52 : Type := ((ℝ × ℝ) × su3) × (DIx → ℂ)

/-- The factors `w_i w̄_j`, `i < j`, and `w_i w_j`, `i ≤ j` (three times). -/
def df (w : Fin 3 → ℂ) : DIx → ℂ :=
  Sum.elim ![w 0 * conj (w 1), w 0 * conj (w 2), w 1 * conj (w 2)]
    fun p => ![w 0 * w 0, w 0 * w 1, w 0 * w 2, w 1 * w 1, w 1 * w 2, w 2 * w 2] p.2

/-- The coordinates of the data of a derivation. -/
noncomputable def derE : DerData ≃ₗ[ℝ] Mod52 where
  toFun p := (((su3Equiv.symm p.1.1).1, p.1.2),
    Sum.elim (su3Equiv.symm p.1.1).2 fun i => symEquiv.symm (p.2 i.1) i.2)
  map_add' p q := by
    refine Prod.ext (Prod.ext ?_ rfl) (funext fun i => ?_)
    · change (su3Equiv.symm (p.1.1 + q.1.1)).1 = _
      rw [map_add]; rfl
    · rcases i with k | i
      · change (su3Equiv.symm (p.1.1 + q.1.1)).2 k = _
        rw [map_add]; rfl
      · change symEquiv.symm (p.2 i.1 + q.2 i.1) i.2 = _
        rw [map_add]; rfl
  map_smul' r p := by
    refine Prod.ext (Prod.ext ?_ rfl) (funext fun i => ?_)
    · change (su3Equiv.symm (r • p.1.1)).1 = _
      rw [map_smul]; rfl
    · rcases i with k | i
      · change (su3Equiv.symm (r • p.1.1)).2 k = _
        rw [map_smul]; rfl
      · change symEquiv.symm (r • p.2 i.1) i.2 = _
        rw [map_smul]; rfl
  invFun m := ((su3Equiv (m.1.1, fun k => m.2 (Sum.inl k)), m.1.2),
    fun l => symEquiv fun j => m.2 (Sum.inr (l, j)))
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ rfl) (funext fun l => ?_)
    · exact su3Equiv.apply_symm_apply _
    · exact symEquiv.apply_symm_apply _
  right_inv m := by
    refine Prod.ext (Prod.ext ?_ rfl) (funext fun i => ?_)
    · change (su3Equiv.symm (su3Equiv _)).1 = _
      rw [su3Equiv.symm_apply_apply]
    · rcases i with k | i
      · change (su3Equiv.symm (su3Equiv _)).2 k = _
        rw [su3Equiv.symm_apply_apply]
      · change symEquiv.symm (symEquiv _) i.2 = _
        rw [symEquiv.symm_apply_apply]

lemma derE_conj (w : Fin 3 → ℂ) (h : IsTor w) (p : DerData) :
    derE (conjData (dS w h) p) = ((derE p).1, mulV (df w) (derE p).2) := by
  have h1 : ∀ i j, ((dS w h : M3) * (p.1.1 : M3) * (dS w h : M3)ᴴ) i j =
      w i * (p.1.1 : M3) i j * conj (w j) := fun i j => by
    rw [dS_val, diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
  have h2 : ∀ l i j, ((dS w h : M3) * (p.2 l : M3) * (dS w h : M3)ᵀ) i j =
      w i * (p.2 l : M3) i j * w j := fun l i j => by
    rw [dS_val, diagonal_transpose, mul_diagonal, diagonal_mul]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) (funext fun i => ?_)
  · change (((dS w h : M3) * (p.1.1 : M3) * (dS w h : M3)ᴴ) 0 0).im = ((p.1.1 : M3) 0 0).im
    rw [h1, show w 0 * (p.1.1 : M3) 0 0 * conj (w 0) = (p.1.1 : M3) 0 0 * (w 0 * conj (w 0)) by
      ring, h.1, mul_one]
  · change (((dS w h : M3) * (p.1.1 : M3) * (dS w h : M3)ᴴ) 1 1).im = ((p.1.1 : M3) 1 1).im
    rw [h1, show w 1 * (p.1.1 : M3) 1 1 * conj (w 1) = (p.1.1 : M3) 1 1 * (w 1 * conj (w 1)) by
      ring, h.1, mul_one]
  · rcases i with k | ⟨l, j⟩
    · fin_cases k
      · exact (h1 0 1).trans (by change _ = w 0 * conj (w 1) * (p.1.1 : M3) 0 1; ring)
      · exact (h1 0 2).trans (by change _ = w 0 * conj (w 2) * (p.1.1 : M3) 0 2; ring)
      · exact (h1 1 2).trans (by change _ = w 1 * conj (w 2) * (p.1.1 : M3) 1 2; ring)
    · fin_cases j
      · exact (h2 l 0 0).trans (by change _ = w 0 * w 0 * (p.2 l : M3) 0 0; ring)
      · exact (h2 l 0 1).trans (by change _ = w 0 * w 1 * (p.2 l : M3) 0 1; ring)
      · exact (h2 l 0 2).trans (by change _ = w 0 * w 2 * (p.2 l : M3) 0 2; ring)
      · exact (h2 l 1 1).trans (by change _ = w 1 * w 1 * (p.2 l : M3) 1 1; ring)
      · exact (h2 l 1 2).trans (by change _ = w 1 * w 2 * (p.2 l : M3) 1 2; ring)
      · exact (h2 l 2 2).trans (by change _ = w 2 * w 2 * (p.2 l : M3) 2 2; ring)

/-- The adjoint action of the compact factor in suitable coordinates. -/
lemma PolarEig.adjoint {q K : J} {w : Fin 3 → ℂ} (h : PolarEig q K w) :
    ∃ e : DerJ ≃ₗ[ℝ] Mod52, (AdJ (Uc q K)).toLinearMap =
      e.symm.conj (LinearMap.prodMap LinearMap.id (mulV (df w))) := by
  obtain ⟨g, W, h1, hw⟩ := h.conj
  obtain ⟨ht, V, rfl⟩ := hw.exists_conj
  obtain ⟨k, hk⟩ : ∃ k : F4, k = (act (V, 1))⁻¹ * g := ⟨_, rfl⟩
  have h2 : k * Uc q K = act (dS w ht, 1) * k := by
    have h3 : act (V * dS w ht * V⁻¹, 1) = act (V, 1) * act (dS w ht, 1) * (act (V, 1))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]; simp
    rw [h3] at h1
    rw [hk]
    have h4 := congrArg (fun x => (act (V, 1))⁻¹ * x * g) h1
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h4
  refine ⟨(AdJ k).trans (derEquiv.symm.trans derE), LinearMap.ext fun D => ?_⟩
  rw [LinearEquiv.conj_apply_apply]
  obtain ⟨p, hp⟩ := derEquiv.surjective (AdJ k D)
  change AdJ (Uc q K) D = (AdJ k).symm (derEquiv (derE.symm
    (LinearMap.prodMap LinearMap.id (mulV (df w)) (derE (derEquiv.symm (AdJ k D))))))
  rw [← hp, derEquiv.symm_apply_apply]
  have h5 : LinearMap.prodMap LinearMap.id (mulV (df w)) (derE p) =
      derE (conjData (dS w ht) p) := (derE_conj w ht p).symm
  rw [h5, derE.symm_apply_apply, derEquiv_apply, ← AdJ_act, ← derEquiv_apply, hp, ← AdJ_mul, ← h2,
    AdJ_mul, LinearEquiv.symm_apply_apply]

variable {q K : J} {w : Fin 3 → ℂ}

/-- The product over the twenty-one factors. -/
lemma prod_df (h : IsTor w) : ∏ i, quadP (df w i) =
    (∏ k, quadP (w (k + 1) * conj (w (k + 2)))) * (∏ k, quadP (w k ^ 2) * quadP (w k)) ^ 3 := by
  obtain ⟨c0, c1, c2⟩ := h.conj_eq
  have e0 : quadP (w 1 * w 2) = quadP (w 0) := by rw [← c0, quadP_conj]
  have e1 : quadP (w 0 * w 2) = quadP (w 1) := by rw [mul_comm, ← c1, quadP_conj]
  have e2 : quadP (w 0 * w 1) = quadP (w 2) := by rw [← c2, quadP_conj]
  have e3 : quadP (w 0 * conj (w 2)) = quadP (w 2 * conj (w 0)) := by
    rw [← quadP_conj, _root_.map_mul conj, Complex.conj_conj, mul_comm]
  have h1 : ∏ j : Fin 3, quadP (df w (Sum.inl j)) =
      ∏ k, quadP (w (k + 1) * conj (w (k + 2))) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [df, Sum.elim_inl, Matrix.cons_val, e3, zero_add, Fin.isValue, Fin.reduceAdd]
    ring
  have h2 : ∀ l : Fin 3, ∏ j : Fin 6, quadP (df w (Sum.inr (l, j))) =
      ∏ k, quadP (w k ^ 2) * quadP (w k) := fun l => by
    rw [Fin.prod_univ_six, Fin.prod_univ_three]
    simp only [df, Sum.elim_inr, Matrix.cons_val, e0, e1, e2, ← pow_two, Fin.isValue]
    ring
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, h1]
  simp only [h2, prod_const, card_univ, Fintype.card_fin]

lemma finrank_torus_part : Module.finrank ℝ ((ℝ × ℝ) × su3) = 10 := by
  rw [Module.finrank_prod, Module.finrank_prod, finrank_su3, Module.finrank_self]

lemma charpoly_model52 (c : DIx → ℂ) :
    (LinearMap.prodMap (LinearMap.id : Module.End ℝ ((ℝ × ℝ) × su3)) (mulV c)).charpoly =
      (Polynomial.X - 1) ^ 10 * ∏ i, quadP (c i) := by
  have h := charpoly_id_prodMap (F := (ℝ × ℝ) × su3) c
  rwa [finrank_torus_part] at h

open Polynomial in
/-- **Proposition 6.14**, the weights on the derivations: the characteristic polynomial of the
adjoint action of `𝒰(q, K)`. The factor `(T - 1)¹⁰` belongs to `h` and to the diagonal torus of
`h'`; on `h'` the other eigenvalues are `w_i w̄_j`, `i ≠ j`, and on `m` they are `w_k^{±1}` and
`w_k^{±2}`, each with multiplicity three. -/
theorem charpoly_Ad (h : PolarEig q K w) : (AdJ (Uc q K)).toLinearMap.charpoly =
    (X - 1) ^ 10 * ((∏ k, quadP (w (k + 1) * conj (w (k + 2)))) *
      (∏ k, quadP (w k ^ 2) * quadP (w k)) ^ 3) := by
  obtain ⟨e, he⟩ := h.adjoint
  rw [← prod_df h.isTor, ← charpoly_model52]
  exact (congrArg LinearMap.charpoly he).trans (LinearEquiv.charpoly_conj e.symm _)

/-- The centralizer of an automorphism in the Lie algebra of the derivations. -/
noncomputable def zDer (U : F4) : Submodule ℝ DerJ :=
  LinearMap.ker ((AdJ U).toLinearMap - LinearMap.id)

lemma mem_zDer {U : F4} {D : DerJ} : D ∈ zDer U ↔ AdJ U D = D := by
  rw [zDer, LinearMap.mem_ker]; exact sub_eq_zero

/-- **Lemma 6.23**, `z_f(𝒰) = h ⊕ z_{h'}(𝒰) ⊕ m^𝒰`, for the element `𝒰 = (W, 1)`: the derivation
with the data `(Z, X, S)` commutes with it exactly if `W Z W* = Z` and `W S_l Wᵀ = S_l`. -/
theorem mem_zDer_act (W : SU3) (p : DerData) : cder p ∈ zDer (act (W, 1)) ↔
    (W : M3) * p.1.1 * (W : M3)ᴴ = p.1.1 ∧ ∀ l, (W : M3) * p.2 l * (W : M3)ᵀ = p.2 l := by
  rw [mem_zDer, AdJ_act, cder_injective.eq_iff]
  constructor
  · intro h
    exact ⟨congrArg (fun p : DerData => (p.1.1 : M3)) h,
      fun l => congrArg (fun p : DerData => (p.2 l : M3)) h⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Prod.ext (Subtype.ext h1) rfl) (funext fun l => Subtype.ext (h2 l))

/-- **Lemma 6.23**, the dimension of the centralizer of the compact factor. The terms are
`8 + 2` for `h` and the torus of `h'`, `2` for every coincidence of two of the `w_k`, and on `m`
the number `6` for every `w_k = 1` and for every `w_k² = 1`. -/
theorem finrank_zDer (h : PolarEig q K w) : Module.finrank ℝ (zDer (Uc q K)) =
    10 + 2 * #{k | w (k + 1) = w (k + 2)} + 6 * (#{k | w k = 1} + #{k | w k ^ 2 = 1}) := by
  obtain ⟨e, he⟩ := h.adjoint
  rw [zDer, he, finrank_ker_conj, finrank_fix_id_prodMap, finrank_torus_part]
  obtain ⟨c0, c1, c2⟩ := h.isTor.conj_eq
  have h4 : ∀ i j, w i * conj (w j) = 1 ↔ w i = w j := fun i j => by
    constructor
    · intro h1; linear_combination w j * h1 - w i * h.mul_conj j
    · intro h1; rw [h1]; exact h.mul_conj _
  have h5 : ∀ k, conj (w k) = 1 ↔ w k = 1 := fun k => map_eq_one_iff _ (RingHom.injective _)
  have h1 : #{i | df w i = 1} = #{k | w (k + 1) = w (k + 2)} +
      3 * (#{k | w k = 1} + #{k | w k ^ 2 = 1}) := by
    rw [card_filter, card_filter, card_filter, card_filter, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    have e2 : ∀ l : Fin 3, ∑ j, (if df w (Sum.inr (l, j)) = 1 then 1 else 0) =
        ∑ k, (if w k = 1 then 1 else 0) + ∑ k, if w k ^ 2 = 1 then 1 else 0 := fun l => by
      rw [Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
      change (if w 0 * w 0 = 1 then 1 else 0) + (if w 0 * w 1 = 1 then 1 else 0) +
        (if w 0 * w 2 = 1 then 1 else 0) + (if w 1 * w 1 = 1 then 1 else 0) +
        (if w 1 * w 2 = 1 then 1 else 0) + (if w 2 * w 2 = 1 then 1 else 0) = _
      rw [mul_comm (w 0) (w 2), ← c0, ← c1, ← c2]
      simp only [h5, pow_two]
      ring
    have e1 : ∑ j, (if df w (Sum.inl j) = 1 then 1 else 0) =
        ∑ k, if w (k + 1) = w (k + 2) then 1 else 0 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      change (if w 0 * conj (w 1) = 1 then 1 else 0) + (if w 0 * conj (w 2) = 1 then 1 else 0) +
        (if w 1 * conj (w 2) = 1 then 1 else 0) = (if w 1 = w 2 then 1 else 0) +
        (if w 2 = w 0 then 1 else 0) + (if w 0 = w 1 then 1 else 0)
      simp only [h4, eq_comm (a := w 2) (b := w 0)]
      ring
    simp only [e1, e2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h1]; ring

/-- **Lemma 6.23**: the centralizer of the compact factor has dimension at least `10`. -/
theorem ten_le_finrank_zDer (hq : q ∈ Om) (hK : K ∈ Om) :
    10 ≤ Module.finrank ℝ (zDer (Uc q K)) := by
  obtain ⟨w, h⟩ := exists_polarEig hq hK
  rw [finrank_zDer h]; omega

/-! ### Strong regularity -/

/-- **Definition 6.18**: the compact factor of `(q, K)` is ambiently strongly regular if
its angles `t₁, t₂, t₃`, `w_k = e^{2πi t_k}`, satisfy `t_i - t_j ∉ ℤ` for `i ≠ j` and
`t_k ∉ ½ℤ`. -/
def StronglyRegular (q K : J) : Prop :=
  ∃ t : Fin 3 → ℝ, PolarEig q K (tor t) ∧ (∀ i j, i ≠ j → ¬ ∃ n : ℤ, t i - t j = n) ∧
    ∀ k, ¬ ∃ n : ℤ, t k = n / 2

lemma tor_ratio (t : Fin 3 → ℝ) (i j : Fin 3) : tor t i * conj (tor t j) =
    Complex.exp ((2 * Real.pi * (t i - t j) : ℝ) * Complex.I) := by
  rw [tor, tor, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma tor_eq_iff (t : Fin 3 → ℝ) (i j : Fin 3) :
    tor t i = tor t j ↔ ∃ n : ℤ, t i - t j = n := by
  rw [← exp_eq_one_iff_int, ← tor_ratio]
  constructor
  · intro h; rw [h]; exact tor_mul_conj t j
  · intro h; linear_combination tor t j * h - tor t i * tor_mul_conj t j

lemma tor_sq_eq_one_iff (t : Fin 3 → ℝ) (k : Fin 3) :
    tor t k ^ 2 = 1 ↔ ∃ n : ℤ, t k = n / 2 := by
  have h : tor t k ^ 2 = Complex.exp ((2 * Real.pi * (2 * t k) : ℝ) * Complex.I) := by
    rw [tor, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h, exp_eq_one_iff_int]
  exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The three conditions in terms of the numbers `w_k`. -/
lemma zDer_eq_ten_iff (h : PolarEig q K w) : Module.finrank ℝ (zDer (Uc q K)) = 10 ↔
    (∀ i j, i ≠ j → w i ≠ w j) ∧ ∀ k, w k ^ 2 ≠ 1 := by
  rw [finrank_zDer h, ← ne_ratio_iff]
  constructor
  · intro h2
    have h3 : #{k | w (k + 1) = w (k + 2)} = 0 := by omega
    have h4 : #{k | w k ^ 2 = 1} = 0 := by omega
    rw [card_eq_zero, filter_eq_empty_iff] at h3 h4
    exact ⟨fun k => h3 (mem_univ k), fun k => h4 (mem_univ k)⟩
  · rintro ⟨h2, h3⟩
    have h4 : ∀ k, w k ≠ 1 := fun k h5 => h3 k (by rw [h5, one_pow])
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h2 k),
      card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h3 k),
      card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h4 k)]

/-- **Lemma 6.23**, (a) ⟺ (b). -/
theorem stronglyRegular_iff_ten (hq : q ∈ Om) (hK : K ∈ Om) :
    StronglyRegular q K ↔ Module.finrank ℝ (zDer (Uc q K)) = 10 := by
  constructor
  · rintro ⟨t, h, h1, h2⟩
    rw [zDer_eq_ten_iff h]
    exact ⟨fun i j hij => fun h3 => h1 i j hij ((tor_eq_iff t i j).1 h3),
      fun k h3 => h2 k ((tor_sq_eq_one_iff t k).1 h3)⟩
  · intro h1
    obtain ⟨w, h⟩ := exists_polarEig hq hK
    obtain ⟨t, -, rfl⟩ := h.isTor.exists_angles
    rw [zDer_eq_ten_iff h] at h1
    exact ⟨t, h, fun i j hij h3 => h1.1 i j hij ((tor_eq_iff t i j).2 h3),
      fun k h3 => h1.2 k ((tor_sq_eq_one_iff t k).2 h3)⟩

/-- Strong regularity in terms of any choice of the numbers `w_k`. -/
theorem PolarEig.stronglyRegular_iff (hq : q ∈ Om) (hK : K ∈ Om) (h : PolarEig q K w) :
    StronglyRegular q K ↔ (∀ i j, i ≠ j → w i ≠ w j) ∧ ∀ k, w k ^ 2 ≠ 1 := by
  rw [stronglyRegular_iff_ten hq hK, zDer_eq_ten_iff h]

/-- The dimension of the range of `Ad_𝒰 - 1`, the tangent space of the conjugacy class. -/
lemma finrank_range_Ad (U : F4) :
    Module.finrank ℝ (LinearMap.range ((AdJ U).toLinearMap - LinearMap.id)) +
      Module.finrank ℝ (zDer U) = 52 := by
  have h := LinearMap.finrank_range_add_finrank_ker ((AdJ U).toLinearMap - LinearMap.id)
  exact h.trans finrank_DerJ

/-- **Lemma 6.23**, (a) ⟺ (c): strong regularity means that `Ad_𝒰 - 1` has rank at least
`42`. -/
theorem stronglyRegular_iff_rank (hq : q ∈ Om) (hK : K ∈ Om) : StronglyRegular q K ↔
    42 ≤ Module.finrank ℝ (LinearMap.range ((AdJ (Uc q K)).toLinearMap - LinearMap.id)) := by
  rw [stronglyRegular_iff_ten hq hK]
  have h1 := finrank_range_Ad (Uc q K)
  have h2 := ten_le_finrank_zDer hq hK
  omega

/-- **Lemma 6.23**, (a) ⟺ (d): strong regularity means that the sum of the squares of the
`42 × 42` minors of the matrix of `Ad_𝒰 - 1` in a basis of the derivations is not zero. -/
theorem stronglyRegular_iff_minors (hq : q ∈ Om) (hK : K ∈ Om)
    (b : Module.Basis (Fin 52) ℝ DerJ) : StronglyRegular q K ↔
    minorSum (LinearMap.toMatrix b b ((AdJ (Uc q K)).toLinearMap - LinearMap.id)) 42 ≠ 0 := by
  rw [stronglyRegular_iff_rank hq hK, ← le_rank_iff_minorSum,
    Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix]

end AlbertPairChannels
