/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 2.10, item (5) of Proposition 2.9 and the Gram matrix of Proposition 2.3.

The spectra of `L_x`, `P(x)` on `J` and of `M_x z = π₀(x ∘ z)` on `V`, with multiplicities, are
given as characteristic polynomials. By the diagonal form it is enough to take `x = diag(λ)`. Then
`L_x` and `P(x)` are diagonal in the packed coordinates, and `M_x` is diagonal on the entries and
a matrix of size two and trace zero on the diagonal. The contractions of Proposition 2.9 (5)
follow from `tr M_x = 0` and the polarized eikonal identity. The paper uses the decomposition of
`Λ²V` for the last one. Here the symmetry of `tr (M_x M_y M_z)` is enough.
-/
import AlbertPairChannels.Traceless
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.InnerProductSpace.Trace

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### The packed basis -/

/-- The basis `1, i, j, k` of the quaternions. -/
noncomputable def quatB : Module.Basis (Fin 4) ℝ (Quaternion ℝ) :=
  QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)

lemma quatB_repr (q : Quaternion ℝ) : ⇑(quatB.repr q) = ![q.re, q.imI, q.imJ, q.imK] :=
  QuaternionAlgebra.coe_basisOneIJK_repr _ _ _ q

lemma quatB_coords (s : Fin 4) : (quatB s).re = (if s = 0 then 1 else 0) ∧
    (quatB s).imI = (if s = 1 then 1 else 0) ∧ (quatB s).imJ = (if s = 2 then 1 else 0) ∧
    (quatB s).imK = if s = 3 then 1 else 0 := by
  have h := quatB_repr (quatB s)
  rw [quatB.repr_self] at h
  have h' : ∀ t, (Finsupp.single s (1 : ℝ)) t = if t = s then 1 else 0 := fun t => by
    rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl
  have e := fun t => (h' t).symm.trans (congrFun h t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (e 0).symm.trans (if_congr eq_comm rfl rfl)
  · exact (e 1).symm.trans (if_congr eq_comm rfl rfl)
  · exact (e 2).symm.trans (if_congr eq_comm rfl rfl)
  · exact (e 3).symm.trans (if_congr eq_comm rfl rfl)

/-- The basis of the octonions that consists of the quaternion units in the two components. -/
noncomputable def octB : Module.Basis (Fin 4 ⊕ Fin 4) ℝ Oct := quatB.prod quatB

lemma octB_inl (s : Fin 4) : octB (Sum.inl s) = Oct.mk (quatB s) 0 :=
  Prod.ext (quatB.prod_apply_inl_fst quatB s) (quatB.prod_apply_inl_snd quatB s)
lemma octB_inr (s : Fin 4) : octB (Sum.inr s) = Oct.mk 0 (quatB s) :=
  Prod.ext (quatB.prod_apply_inr_fst quatB s) (quatB.prod_apply_inr_snd quatB s)

/-- The inner product of octonions in the eight coordinates. -/
lemma inn_coords (a b : Oct) : inn a b = a.fst.re * b.fst.re + a.fst.imI * b.fst.imI +
    a.fst.imJ * b.fst.imJ + a.fst.imK * b.fst.imK + a.snd.re * b.snd.re + a.snd.imI * b.snd.imI +
    a.snd.imJ * b.snd.imJ + a.snd.imK * b.snd.imK := by
  simp only [inn, Fin.sum_univ_four, cpt, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The basis is orthonormal. -/
lemma inn_octB (s t : Fin 4 ⊕ Fin 4) : inn (octB s) (octB t) = if s = t then 1 else 0 := by
  rcases s with s | s <;> rcases t with t | t <;> rw [inn_coords] <;>
    simp only [octB_inl, octB_inr, Oct.fst_mk, Oct.snd_mk, quatB_coords, Quaternion.re_zero,
      Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] <;>
    fin_cases s <;> fin_cases t <;> simp

/-- The packed basis of `J`: the three diagonal idempotents and the 24 entries. -/
noncomputable def packB : Module.Basis (Fin 3 ⊕ Fin 3 × (Fin 4 ⊕ Fin 4)) ℝ J :=
  (((Pi.basisFun ℝ (Fin 3)).prod (Pi.basis fun _ : Fin 3 => octB)).map packL.symm).reindex
    ((Equiv.refl _).sumCongr (Equiv.sigmaEquivProd _ _))

lemma packB_inl (k : Fin 3) : packB (Sum.inl k) = E k := by
  rw [packB, Module.Basis.reindex_apply, Module.Basis.map_apply]
  change packL.symm (((Pi.basisFun ℝ (Fin 3)).prod (Pi.basis fun _ : Fin 3 => octB))
    (Sum.inl k)) = _
  rw [LinearEquiv.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · rw [Module.Basis.prod_apply_inl_fst, Pi.basisFun_apply]
    exact funext fun i => (dg_diag _ i).symm
  · rw [Module.Basis.prod_apply_inl_snd]; exact funext fun i => (en_diag _ i).symm

lemma packB_inr (k : Fin 3) (s : Fin 4 ⊕ Fin 4) : packB (Sum.inr (k, s)) = cell k (octB s) := by
  rw [packB, Module.Basis.reindex_apply, Module.Basis.map_apply]
  change packL.symm (((Pi.basisFun ℝ (Fin 3)).prod (Pi.basis fun _ : Fin 3 => octB))
    (Sum.inr ⟨k, s⟩)) = _
  rw [LinearEquiv.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · rw [Module.Basis.prod_apply_inr_fst]; exact funext fun i => (dg_cell _ _ i).symm
  · rw [Module.Basis.prod_apply_inr_snd, Pi.basis_apply]
    exact funext fun i => (en_mk _ _ i).symm

/-- **Proposition 2.3**: in the packed coordinates the Gram matrix of the trace form is
`diag(1, 1, 1, 2 I₂₄)`. -/
theorem gram (i j : Fin 3 ⊕ Fin 3 × (Fin 4 ⊕ Fin 4)) : inner ℝ (packB i) (packB j) =
    if i = j then (if i.isLeft then 1 else 2) else 0 := by
  rw [inner_coord]
  rcases i with i | ⟨i, s⟩ <;> rcases j with j | ⟨j, t⟩
  · simp [packB_inl, dg_E, inn_zero_left, eq_comm]
  · simp [packB_inl, packB_inr, inn_zero_left]
  · simp [packB_inl, packB_inr, inn_zero_right]
  · by_cases h : i = j
    · subst h
      simp only [packB_inr, dg_cell, mul_zero, sum_const_zero, zero_add]
      rw [sum_eq_single i]
      · simp [inn_octB]
      · intro k _ hk; rw [en_cell, ite_eq_right hk, inn_zero_left]
      · simp
    · have : ∀ k, inn ((packB (Sum.inr (i, s))).en k) ((packB (Sum.inr (j, t))).en k) = 0 :=
        fun k => by
          rw [packB_inr, packB_inr, en_cell, en_cell]
          by_cases hk : k = i
          · rw [ite_eq_right (fun hj => h (hk.symm.trans hj)), inn_zero_right]
          · rw [ite_eq_right hk, inn_zero_left]
      rw [sum_eq_zero fun k _ => this k]
      simp [packB_inr, h]

/-! ### Characteristic polynomials -/

section charpoly

open Polynomial

/-- The map that multiplies the three entries by `β`. -/
noncomputable def scaleL (β : Fin 3 → ℝ) : (Fin 3 → Oct) →ₗ[ℝ] (Fin 3 → Oct) :=
  LinearMap.pi fun k => β k • LinearMap.proj k

lemma scaleL_apply (β : Fin 3 → ℝ) (o : Fin 3 → Oct) (k : Fin 3) : scaleL β o k = β k • o k := rfl

lemma toMatrix_scaleL (β : Fin 3 → ℝ) :
    LinearMap.toMatrix (Pi.basis fun _ : Fin 3 => octB) (Pi.basis fun _ : Fin 3 => octB)
      (scaleL β) = Matrix.diagonal fun p => β p.1 := by
  ext p q
  rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
  have h : scaleL β ((Pi.basis fun _ : Fin 3 => octB) q) =
      β q.1 • (Pi.basis fun _ : Fin 3 => octB) q := by
    obtain ⟨k, s⟩ := q
    funext i
    rw [scaleL_apply, Pi.smul_apply, Pi.basis_apply]
    by_cases hi : i = k
    · rw [hi]
    · rw [Pi.single_eq_of_ne hi, smul_zero, smul_zero]
  rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases hpq : p = q
  · rw [hpq]; simp
  · rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq), mul_zero]

lemma prod_sigma_const {M : Type*} [CommMonoid M] (f : Fin 3 → M) :
    ∏ p : (_ : Fin 3) × (Fin 4 ⊕ Fin 4), f p.1 = (∏ k, f k) ^ 8 := by
  rw [Fintype.prod_sigma, ← prod_pow]
  exact prod_congr rfl fun k _ => (prod_const (f k)).trans rfl

lemma sum_sigma_const (f : Fin 3 → ℝ) :
    ∑ p : (_ : Fin 3) × (Fin 4 ⊕ Fin 4), f p.1 = 8 * ∑ k, f k := by
  rw [Fintype.sum_sigma, mul_sum]
  exact sum_congr rfl fun k _ => (sum_const (f k)).trans ((nsmul_eq_mul _ _).trans rfl)

lemma charpoly_scaleL (β : Fin 3 → ℝ) :
    (scaleL β).charpoly = (∏ k, (X - C (β k))) ^ 8 := by
  rw [← LinearMap.charpoly_toMatrix (scaleL β) (Pi.basis fun _ : Fin 3 => octB), toMatrix_scaleL,
    Matrix.charpoly_diagonal]
  exact prod_sigma_const fun k => X - C (β k)

lemma trace_scaleL (β : Fin 3 → ℝ) : LinearMap.trace ℝ _ (scaleL β) = 8 * ∑ k, β k := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basis fun _ : Fin 3 => octB), toMatrix_scaleL,
    Matrix.trace_diagonal]
  exact sum_sigma_const β

lemma det_scaleL (β : Fin 3 → ℝ) : LinearMap.det (scaleL β) = (∏ k, β k) ^ 8 := by
  rw [← LinearMap.det_toMatrix (Pi.basis fun _ : Fin 3 => octB), toMatrix_scaleL,
    Matrix.det_diagonal]
  exact prod_sigma_const β

/-- A linear map of `J` that multiplies the diagonal by `α` and the entries by `β`. -/
structure Scales (f : J →ₗ[ℝ] J) (α β : Fin 3 → ℝ) : Prop where
  diag : ∀ x k, (f x).dg k = α k * x.dg k
  entry : ∀ x k, (f x).en k = β k • x.en k

lemma Scales.conj {f : J →ₗ[ℝ] J} {α β : Fin 3 → ℝ} (h : Scales f α β) :
    packL.conj f = LinearMap.prodMap (Matrix.toLin' (Matrix.diagonal α)) (scaleL β) := by
  refine LinearMap.ext fun p => ?_
  rw [LinearEquiv.conj_apply_apply]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · change (f (packL.symm p)).dg k = Matrix.toLin' (Matrix.diagonal α) p.1 k
    rw [h.diag, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    congr 1; exact congrFun (dg_mk _ _) k
  · change (f (packL.symm p)).en k = β k • p.2 k
    rw [h.entry]
    congr 1; exact en_mk _ _ k

lemma Scales.charpoly {f : J →ₗ[ℝ] J} {α β : Fin 3 → ℝ} (h : Scales f α β) :
    f.charpoly = (∏ k, (X - C (α k))) * (∏ k, (X - C (β k))) ^ 8 := by
  rw [← LinearEquiv.charpoly_conj packL f, h.conj, LinearMap.charpoly_prodMap, charpoly_scaleL,
    ← Matrix.charpoly_diagonal α, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin 3))]
  congr 2
  exact LinearMap.toMatrix'_toLin' _

lemma Scales.trace {f : J →ₗ[ℝ] J} {α β : Fin 3 → ℝ} (h : Scales f α β) :
    LinearMap.trace ℝ J f = ∑ k, α k + 8 * ∑ k, β k := by
  rw [← LinearMap.trace_conj' f packL, h.conj, LinearMap.trace_prodMap', trace_scaleL,
    Matrix.trace_toLin'_eq, Matrix.trace_diagonal]

lemma Scales.det {f : J →ₗ[ℝ] J} {α β : Fin 3 → ℝ} (h : Scales f α β) :
    LinearMap.det f = (∏ k, α k) * (∏ k, β k) ^ 8 := by
  rw [← LinearMap.det_conj f packL]
  have := h.conj
  rw [LinearEquiv.conj_apply] at this
  rw [← LinearMap.comp_assoc, this, LinearMap.det_prodMap, det_scaleL,
    LinearMap.det_toLin', Matrix.det_diagonal]

/-! ### The spectra of `L_x` and `P(x)` -/

lemma scales_L (l : Fin 3 → ℝ) :
    Scales (L (diag l)) l fun k => (l (k + 1) + l (k + 2)) / 2 :=
  ⟨fun x k => dg_diag_mul l x k, fun x k => en_diag_mul l x k⟩

lemma scales_P (l : Fin 3 → ℝ) :
    Scales (P (diag l)) (fun k => l k ^ 2) fun k => l (k + 1) * l (k + 2) :=
  ⟨fun x k => dg_P_diag l x k, fun x k => en_P_diag l x k⟩

lemma L_map (g : F4) (x : J) : L (g x) = g.1.conj (L x) := LinearMap.ext fun y => by
  rw [LinearEquiv.conj_apply_apply, L_apply, L_apply]
  change _ = g (x * g⁻¹ y)
  rw [F4.map_mul, F4.apply_inv]

lemma P_conj (g : F4) (x : J) : P (g x) = g.1.conj (P x) := LinearMap.ext fun y => by
  rw [LinearEquiv.conj_apply_apply]
  change _ = g (P x (g⁻¹ y))
  rw [← F4.P_map, F4.apply_inv]

/-- The spectral theorem: every `x` is a combination `∑ λ_i e_i` of a Jordan frame. -/
theorem exists_frame (x : J) :
    ∃ (e : Fin 3 → J) (l : Fin 3 → ℝ), IsFrame e ∧ x = ∑ i, l i • e i := by
  obtain ⟨g, l, h⟩ := exists_diag x
  refine ⟨fun i => g⁻¹ (E i), l, isFrame_E.map g⁻¹, F4.injective g ?_⟩
  rw [h, diag_eq_sum, F4.map_sum]
  exact sum_congr rfl fun i _ => by rw [F4.map_smul, F4.apply_inv]

/-- An element that is diagonal in a frame is moved to `diag(λ)`. -/
lemma IsFrame.exists_map_diag {e : Fin 3 → J} (he : IsFrame e) :
    ∃ g : F4, ∀ l : Fin 3 → ℝ, g (∑ i, l i • e i) = diag l := by
  obtain ⟨g, hg⟩ := frame_conj he
  refine ⟨g, fun l => ?_⟩
  rw [F4.map_sum, diag_eq_sum]
  exact sum_congr rfl fun i _ => by rw [F4.map_smul, hg]

/-- **Proposition 2.10**, the spectrum of `L_x` for `x = ∑ λ_i e_i` in a Jordan frame: the
eigenvalues `λ_i`, and `(λ_i + λ_j) / 2` with multiplicity `8`. -/
theorem charpoly_L {e : Fin 3 → J} (he : IsFrame e) (l : Fin 3 → ℝ) :
    (L (∑ i, l i • e i)).charpoly =
      (∏ k, (X - C (l k))) * (∏ k, (X - C ((l (k + 1) + l (k + 2)) / 2))) ^ 8 := by
  obtain ⟨g, hg⟩ := he.exists_map_diag
  rw [← (scales_L l).charpoly, ← hg l, L_map, LinearEquiv.charpoly_conj]

/-- **Proposition 2.10**, the spectrum of `P(x)` for `x = ∑ λ_i e_i` in a Jordan frame: the
eigenvalues `λ_i²`, and `λ_i λ_j` with multiplicity `8`. -/
theorem charpoly_P {e : Fin 3 → J} (he : IsFrame e) (l : Fin 3 → ℝ) :
    (P (∑ i, l i • e i)).charpoly =
      (∏ k, (X - C (l k ^ 2))) * (∏ k, (X - C (l (k + 1) * l (k + 2)))) ^ 8 := by
  obtain ⟨g, hg⟩ := he.exists_map_diag
  rw [← (scales_P l).charpoly, ← hg l, P_conj, LinearEquiv.charpoly_conj]

/-- **Proposition 2.10**: `tr L_x = 9 tr x`. -/
theorem trace_L (x : J) : LinearMap.trace ℝ J (L x) = 9 * tr x := by
  obtain ⟨g, l, h⟩ := exists_diag x
  rw [← LinearMap.trace_conj' (L x) g.1, ← L_map, ← F4.tr_map g, h, (scales_L l).trace, tr_diag]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  ring

/-- **Proposition 2.10**: `det P(x) = N(x)¹⁸`. -/
theorem det_P (x : J) : LinearMap.det (P x) = nrm x ^ 18 := by
  obtain ⟨g, l, h⟩ := exists_diag x
  rw [← LinearMap.det_conj (P x) g.1, ← LinearMap.comp_assoc, ← LinearEquiv.conj_apply, ← P_conj,
    ← F4.nrm_map g, h, (scales_P l).det, nrm_diag]
  simp only [Fin.prod_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  ring

lemma conj_cube {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (e : M ≃ₗ[ℝ] N) (f : Module.End ℝ M) : e.conj (f ^ 3) = e.conj f ^ 3 :=
  LinearMap.ext fun x => by
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply]

/-- **Proposition 2.10**: `tr L_x³ = 0` for `x ∈ V`. -/
theorem trace_L_cube (x : V) : LinearMap.trace ℝ J (L (x : J) ^ 3) = 0 := by
  obtain ⟨g, l, h⟩ := exists_diag (x : J)
  have hs : Scales (L (diag l) ^ 3) (fun k => l k ^ 3)
      fun k => ((l (k + 1) + l (k + 2)) / 2) ^ 3 := by
    constructor
    · intro y k
      change (diag l * (diag l * (diag l * y))).dg k = _
      rw [dg_diag_mul, dg_diag_mul, dg_diag_mul]; ring
    · intro y k
      change (diag l * (diag l * (diag l * y))).en k = _
      rw [en_diag_mul, en_diag_mul, en_diag_mul]; module
  have h0 : l 0 + l 1 + l 2 = 0 := by
    rw [← Fin.sum_univ_three, ← tr_diag, ← h, F4.tr_map, tr_coe]
  rw [← LinearMap.trace_conj' _ g.1, conj_cube, ← L_map, h, hs.trace]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  have e2 : l 2 = -l 0 - l 1 := by linarith
  rw [e2]; ring

/-! ### The spectrum of `M_x` on `V` -/

/-- Coordinates of `V`: the first two diagonal entries and the three octonions. -/
noncomputable def packV : V ≃ₗ[ℝ] (Fin 2 → ℝ) × (Fin 3 → Oct) where
  toFun x := (![(x : J).dg 0, (x : J).dg 1], (x : J).en)
  map_add' x y := Prod.ext (funext fun i => by fin_cases i <;> simp) rfl
  map_smul' r x := Prod.ext (funext fun i => by fin_cases i <;> simp) rfl
  invFun p := ⟨J.mk ![p.1 0, p.1 1, -p.1 0 - p.1 1] p.2, by rw [mem_V, tr_eq]; simp⟩
  left_inv x := Subtype.ext (J.ext (fun k => by
    have h := tr_coe x
    rw [tr_eq] at h
    rw [dg_mk]
    fin_cases k
    · rfl
    · rfl
    · change -(x : J).dg 0 - (x : J).dg 1 = (x : J).dg 2
      linarith) fun k => en_mk _ _ k)
  right_inv p := Prod.ext (funext fun i => by fin_cases i <;> simp) (funext fun k => en_mk _ _ k)

/-- The matrix of `M_x` on the diagonal of `V`, for `x = diag(λ)`. -/
noncomputable def planeM (l : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![l 0 - (l 0 - l 2) / 3, -(l 1 - l 2) / 3; -(l 0 - l 2) / 3, l 1 - (l 1 - l 2) / 3]

lemma conj_vm {x : V} {l : Fin 3 → ℝ} (h : (x : J) = diag l) : packV.conj (vm x) =
    LinearMap.prodMap (Matrix.toLin' (planeM l))
      (scaleL fun k => (l (k + 1) + l (k + 2)) / 2) := by
  refine LinearMap.ext fun p => ?_
  rw [LinearEquiv.conj_apply_apply]
  set z := packV.symm p with hz
  have h0 : (z : J).dg 0 = p.1 0 := by
    have := congrFun (congrArg Prod.fst (packV.apply_symm_apply p)) 0; exact this
  have h1 : (z : J).dg 1 = p.1 1 := by
    have := congrFun (congrArg Prod.fst (packV.apply_symm_apply p)) 1; exact this
  have h2 : (z : J).dg 2 = -p.1 0 - p.1 1 := by
    have := tr_coe z
    rw [tr_eq, h0, h1] at this; linarith
  have he : (z : J).en = p.2 := congrArg Prod.snd (packV.apply_symm_apply p)
  have ht : inner ℝ x z = l 0 * p.1 0 + l 1 * p.1 1 + l 2 * (-p.1 0 - p.1 1) := by
    rw [Submodule.coe_inner, inner_eq, h, tr_eq, dg_diag_mul, dg_diag_mul, dg_diag_mul, h0, h1, h2]
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · change (![(vm x z : J).dg 0, (vm x z : J).dg 1] : Fin 2 → ℝ) i = Matrix.toLin' _ p.1 i
    rw [Matrix.toLin'_apply, coe_vm, ht, h]
    fin_cases i
    · simp [planeM, dg_diag_mul, h0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [planeM, dg_diag_mul, h1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · change (vm x z : J).en k = ((l (k + 1) + l (k + 2)) / 2) • p.2 k
    rw [coe_vm, h, J.en_sub, en_diag_mul, J.en_smul, en_one, he, smul_zero, sub_zero]

lemma vm_conj (g : F4) (x : V) : vm (F4.onV g x) = (F4.onV g).toLinearEquiv.conj (vm x) :=
  LinearMap.ext fun y => by
    rw [LinearEquiv.conj_apply_apply]
    change _ = F4.onV g (vm x (F4.onV g⁻¹ y))
    rw [← F4.vm_map, F4.onV_apply_inv]

/-- The square of the length of a diagonal element of trace zero. -/
lemma inner_diag_self {x : V} {l : Fin 3 → ℝ} (h : (x : J) = diag l) :
    inner ℝ x x = l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 ∧ l 0 + l 1 + l 2 = 0 := by
  constructor
  · rw [Submodule.coe_inner, inner_eq, h, diag_mul_diag, tr_diag, Fin.sum_univ_three]
    simp only [Pi.mul_apply]; ring
  · rw [← Fin.sum_univ_three, ← tr_diag, ← h, tr_coe]

lemma charpoly_planeM {l : Fin 3 → ℝ} (h : l 0 + l 1 + l 2 = 0) :
    (planeM l).charpoly = X ^ 2 - C ((l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2) / 6) := by
  have e2 : l 2 = -l 0 - l 1 := by linarith
  have t0 : (planeM l).trace = 0 := by
    rw [Matrix.trace_fin_two]
    change l 0 - (l 0 - l 2) / 3 + (l 1 - (l 1 - l 2) / 3) = 0
    linarith
  have t1 : (planeM l).det = -((l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2) / 6) := by
    rw [Matrix.det_fin_two]
    change (l 0 - (l 0 - l 2) / 3) * (l 1 - (l 1 - l 2) / 3) -
      -(l 1 - l 2) / 3 * (-(l 0 - l 2) / 3) = _
    rw [e2]; ring
  rw [Matrix.charpoly_fin_two, t0, t1, map_zero, map_neg]; ring

lemma charpoly_vm_diag {x : V} {l : Fin 3 → ℝ} (h : (x : J) = diag l) :
    (vm x).charpoly =
      (X ^ 2 - C (inner ℝ x x / 6)) * (∏ k, (X + C (l k / 2))) ^ 8 := by
  obtain ⟨h1, h2⟩ := inner_diag_self h
  have h4 : (Matrix.toLin' (planeM l)).charpoly = (planeM l).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' (planeM l)) (Pi.basisFun ℝ (Fin 2))]
    exact congrArg _ (LinearMap.toMatrix'_toLin' _)
  rw [← LinearEquiv.charpoly_conj packV, conj_vm h, LinearMap.charpoly_prodMap, charpoly_scaleL,
    h4, charpoly_planeM h2, h1]
  congr 2
  refine prod_congr rfl fun k _ => ?_
  have h3 : l k + l (k + 1) + l (k + 2) = 0 := by
    rw [← sum_cyc l k, Fin.sum_univ_three, h2]
  rw [show (l (k + 1) + l (k + 2)) / 2 = -(l k / 2) by linarith, map_neg, sub_neg_eq_add]

/-- **Proposition 2.10**, the spectrum of `M_x` on `V` for `x = ∑ λ_i e_i ∈ V` in a Jordan frame:
the eigenvalues `±√(q(x, x) / 6)`, and `-λ_k / 2` with multiplicity `8`. -/
theorem charpoly_vm {e : Fin 3 → J} (he : IsFrame e) (l : Fin 3 → ℝ) (x : V)
    (hx : (x : J) = ∑ i, l i • e i) :
    (vm x).charpoly =
      ((X - C √(inner ℝ x x / 6)) * (X + C √(inner ℝ x x / 6))) *
        (∏ k, (X + C (l k / 2))) ^ 8 := by
  obtain ⟨g, hg⟩ := he.exists_map_diag
  have h := charpoly_vm_diag (x := F4.onV g x) (l := l) (by rw [F4.coe_onV, hx, hg])
  rw [vm_conj, LinearEquiv.charpoly_conj, LinearIsometryEquiv.inner_map_map] at h
  rw [h]
  congr 1
  have h0 : 0 ≤ inner ℝ x x / 6 := div_nonneg real_inner_self_nonneg (by norm_num)
  calc _ = X ^ 2 - C (√(inner ℝ x x / 6) ^ 2) := by rw [Real.sq_sqrt h0]
    _ = _ := by rw [map_pow]; ring

lemma trace_vm (x : V) : LinearMap.trace ℝ V (vm x) = 0 := by
  obtain ⟨g, l, h⟩ := exists_diag (x : J)
  have h' : ((F4.onV g x : V) : J) = diag l := h
  obtain ⟨-, h2⟩ := inner_diag_self h'
  rw [← LinearMap.trace_conj' (vm x) (F4.onV g).toLinearEquiv, ← vm_conj,
    ← LinearMap.trace_conj' _ packV, conj_vm h', LinearMap.trace_prodMap', trace_scaleL,
    Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
  simp only [planeM, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

/-- **Proposition 2.10**: `N(x) = -tr_V(M_x³) / 3` for `x ∈ V`. -/
theorem nrm_eq_trace (x : V) :
    nrm (x : J) = -(1 / 3) * LinearMap.trace ℝ V ((vm x) ^ 3) := by
  obtain ⟨g, l, h⟩ := exists_diag (x : J)
  have h' : ((F4.onV g x : V) : J) = diag l := h
  obtain ⟨-, h2⟩ := inner_diag_self h'
  have hc : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (β : Fin 3 → ℝ),
      (LinearMap.prodMap (Matrix.toLin' A) (scaleL β)) ^ 3 =
        LinearMap.prodMap (Matrix.toLin' (A * (A * A))) (scaleL fun k => β k ^ 3) := by
    intro A β
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    refine LinearMap.ext fun p => Prod.ext rfl (funext fun k => ?_)
    change β k • β k • β k • p.2 k = β k ^ 3 • p.2 k
    module
  rw [← F4.nrm_map g, h, nrm_diag, ← LinearMap.trace_conj' _ (F4.onV g).toLinearEquiv, conj_cube,
    ← vm_conj, ← LinearMap.trace_conj' _ packV, conj_cube, conj_vm h', hc,
    LinearMap.trace_prodMap', trace_scaleL, Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
  have e2 : l 2 = -l 0 - l 1 := by linarith
  simp only [planeM, Fin.sum_univ_three, Fin.prod_univ_three, Fin.isValue, Fin.reduceAdd,
    zero_add, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [e2]; ring

end charpoly

/-! ### Contractions -/

section contractions

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

lemma eq_of_inner {x y : V} (h : ∀ z, inner ℝ x z = inner ℝ y z) : x = y :=
  ext_inner_right ℝ h

/-- **Proposition 2.9** (5): `∑ b_i * b_i = 0`. -/
theorem contraction_one : ∑ i, vm (b i) (b i) = 0 := by
  refine eq_of_inner fun z => ?_
  rw [inner_zero_left, sum_inner, ← trace_vm z, LinearMap.trace_eq_sum_inner (vm z) b]
  exact sum_congr rfl fun i _ => by rw [inner_vm, vm_comm]

/-- `dim V = 26`. -/
theorem finrank_V : Module.finrank ℝ V = 26 := by
  rw [packV.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype]
  simp [finrank_Oct]

/-- **Proposition 2.9** (5): `∑ b_i * (x * b_i) = (7 / 3) x`. -/
theorem contraction_two (x : V) : ∑ i, vm (b i) (vm x (b i)) = (7 / 3 : ℝ) • x := by
  have h : ∀ i, (2 : ℝ) • vm (b i) (vm x (b i)) + vm x (vm (b i) (b i)) =
      (1 / 6 : ℝ) • ((2 : ℝ) • inner ℝ (b i) x • b i + (1 : ℝ) • x) := fun i => by
    have := eikonal_polarized x (b i) (b i)
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, vm_comm (vm x (b i)),
      vm_comm (vm (b i) (b i)), vm_comm (vm (b i) x), vm_comm (b i) x, real_inner_comm] at this
    rw [show (2 : ℝ) • inner ℝ (b i) x • b i + (1 : ℝ) • x =
      inner ℝ (b i) x • b i + (1 : ℝ) • x + inner ℝ (b i) x • b i by module, ← this]
    module
  have hs := sum_congr rfl fun i (_ : i ∈ univ) => h i
  rw [sum_add_distrib, ← smul_sum, ← map_sum, contraction_one, map_zero, add_zero, ← smul_sum,
    sum_add_distrib, ← smul_sum, b.sum_repr', sum_const, card_univ,
    ← Module.finrank_eq_card_basis b.toBasis, finrank_V] at hs
  have : (2 : ℝ) • ∑ i, vm (b i) (vm x (b i)) = (2 : ℝ) • (7 / 3 : ℝ) • x := by
    rw [hs]; module
  exact smul_right_injective V two_ne_zero this

/-- `tr (M_x M_y M_z)` in the orthonormal basis `b`. -/
private noncomputable def t3 (x y z : V) : ℝ := ∑ i, inner ℝ (vm x (vm y (vm z (b i)))) (b i)

private lemma t3_rev (x y z : V) : t3 b x y z = t3 b z y x :=
  sum_congr rfl fun i _ => by rw [inner_vm, inner_vm, inner_vm, real_inner_comm]

private lemma t3_cyc (x y z : V) : t3 b x y z = t3 b y z x := by
  have h1 := LinearMap.trace_mul_comm ℝ (vm x) (vm y * vm z)
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b] at h1
  refine Eq.trans (sum_congr rfl fun i _ => real_inner_comm _ _) (h1.trans ?_)
  exact sum_congr rfl fun i _ => real_inner_comm _ _

/-- **Proposition 2.9** (5): `∑ b_i * (x * (y * b_i)) = -(x * y)`. -/
theorem contraction_three (x y : V) : ∑ i, vm (b i) (vm x (vm y (b i))) = -vm x y := by
  have hT : ∀ x y z, inner ℝ (∑ i, vm (b i) (vm x (vm y (b i)))) z = t3 b z x y :=
    fun x y z => by
      rw [sum_inner]
      exact sum_congr rfl fun i _ => by rw [inner_vm, vm_comm (b i) z, ← inner_vm]
  have hs : ∑ i, vm (b i) (vm x (vm y (b i))) = ∑ i, vm (b i) (vm y (vm x (b i))) :=
    eq_of_inner fun z => by
      rw [hT, hT]; exact (t3_cyc b z x y).trans (t3_rev b x y z)
  have h : ∀ i, vm (b i) (vm (vm x y) (b i)) + vm (b i) (vm x (vm y (b i))) +
      vm (b i) (vm y (vm x (b i))) = (1 / 6 : ℝ) • (inner ℝ x y • vm (b i) (b i) +
        vm (inner ℝ (b i) y • b i) x + vm (inner ℝ (b i) x • b i) y) := fun i => by
    have := congrArg (vm (b i)) (eikonal_polarized x y (b i))
    simp only [map_add, map_smul] at this
    rw [vm_comm (vm y (b i)) x, vm_comm (vm (b i) x) y, vm_comm (b i) x] at this
    rw [this, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, vm_comm (b i) x,
      real_inner_comm (b i) y]
  have h' := sum_congr rfl fun i (_ : i ∈ univ) => h i
  have e1 : ∀ x y : V, ∑ i, vm (inner ℝ (b i) y • b i) x = vm y x := fun x y => by
    rw [← LinearMap.sum_apply, ← map_sum, b.sum_repr']
  rw [sum_add_distrib, sum_add_distrib, contraction_two, ← hs, ← smul_sum, sum_add_distrib,
    sum_add_distrib, ← smul_sum, contraction_one, e1, e1, vm_comm y x] at h'
  have : (2 : ℝ) • ∑ i, vm (b i) (vm x (vm y (b i))) = (2 : ℝ) • -vm x y := by
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']; module
  exact smul_right_injective V two_ne_zero this

/-- **Proposition 2.9** (5): `∑ (x * b_i) * (y * b_i) = -(x * y)`. -/
theorem contraction_four (x y : V) : ∑ i, vm (vm x (b i)) (vm y (b i)) = -vm x y := by
  rw [← contraction_three b x y]
  refine eq_of_inner fun z => ?_
  rw [sum_inner, sum_inner]
  have h2 : ∀ i, inner ℝ (vm (vm x (b i)) (vm y (b i))) z =
      inner ℝ (vm x (vm z (vm y (b i)))) (b i) := fun i => by
    rw [vm_comm, inner_vm, inner_vm x, vm_comm (vm y (b i)) z, real_inner_comm]
  have h3 : ∀ i, inner ℝ (vm (b i) (vm x (vm y (b i)))) z =
      inner ℝ (vm z (vm x (vm y (b i)))) (b i) := fun i => by
    rw [inner_vm, vm_comm (b i) z, ← inner_vm]
  simp only [h2, h3]
  change t3 b x z y = t3 b z x y
  rw [t3_rev, t3_cyc]

end contractions

end AlbertPairChannels
