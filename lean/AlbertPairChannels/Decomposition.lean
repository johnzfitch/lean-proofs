/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.12: the decomposition `f = h ⊕ h' ⊕ m` of the Lie algebra of the derivations.

Every derivation of `J` is the sum of the actions of a pair `(Z, X)` of elements of `su(3)` and of
a triple of symmetric complex matrices, in exactly one way; the dimensions are `8 + 8 + 36 = 52`.
The element `(W, 1)` of `SU(3) × SU(3)` acts on these data by
`(Z, X, S) ↦ (W Z W*, X, W S Wᵀ)`.
-/
import AlbertPairChannels.CopyDerRuleB

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Dimensions -/

/-- The parameters of an element of `su(3)`. -/
def su3Mk (p : (ℝ × ℝ) × (Fin 3 → ℂ)) : M3 :=
  !![p.1.1 * Complex.I, p.2 0, p.2 1; -conj (p.2 0), p.1.2 * Complex.I, p.2 2;
    -conj (p.2 1), -conj (p.2 2), -(p.1.1 + p.1.2) * Complex.I]

lemma su3Mk_mem (p : (ℝ × ℝ) × (Fin 3 → ℂ)) : su3Mk p ∈ su3 := by
  refine mem_su3.2 ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [su3Mk]
  · simp [su3Mk, Matrix.trace, Fin.sum_univ_three]; ring

lemma su3_apply {Z : M3} (hZ : Z ∈ su3) (i j : Fin 3) : conj (Z i j) = -Z j i := by
  have h := congrFun (congrFun hZ.1 j) i
  exact h

lemma su3_diag {Z : M3} (hZ : Z ∈ su3) (i : Fin 3) : Z i i = ((Z i i).im : ℂ) * Complex.I := by
  have h := congrArg Complex.re (su3_apply hZ i i)
  rw [Complex.conj_re, Complex.neg_re] at h
  apply Complex.ext
  · simp; linarith
  · simp

lemma su3_trace {Z : M3} (hZ : Z ∈ su3) : Z 0 0 + Z 1 1 + Z 2 2 = 0 := by
  have h := hZ.2
  rwa [Matrix.trace, Fin.sum_univ_three] at h

/-- Coordinates of `su(3)`. -/
noncomputable def su3Equiv : ((ℝ × ℝ) × (Fin 3 → ℂ)) ≃ₗ[ℝ] su3 where
  toFun p := ⟨su3Mk p, su3Mk_mem p⟩
  invFun Z := ((((Z : M3) 0 0).im, ((Z : M3) 1 1).im), ![(Z : M3) 0 1, (Z : M3) 0 2, (Z : M3) 1 2])
  map_add' p q := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su3Mk] <;> ring)
  map_smul' r p := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su3Mk] <;> ring)
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · simp [su3Mk]
    · simp [su3Mk]
    · fin_cases i <;> simp [su3Mk]
  right_inv Z := Subtype.ext (by
    have h1 := su3_apply Z.2
    have h2 := su3_diag Z.2
    have h3 : (Z : M3) 2 2 = -((((Z : M3) 0 0).im : ℂ) + (((Z : M3) 1 1).im : ℂ)) * Complex.I := by
      linear_combination su3_trace Z.2 - h2 0 - h2 1
    ext i j
    fin_cases i <;> fin_cases j
    · exact (h2 0).symm
    · rfl
    · rfl
    · change -conj ((Z : M3) 0 1) = _; rw [h1, neg_neg]; rfl
    · exact (h2 1).symm
    · rfl
    · change -conj ((Z : M3) 0 2) = _; rw [h1, neg_neg]; rfl
    · change -conj ((Z : M3) 1 2) = _; rw [h1, neg_neg]; rfl
    · exact h3.symm)

/-- `su(3)` has dimension `8`. -/
theorem finrank_su3 : Module.finrank ℝ su3 = 8 := by
  rw [← su3Equiv.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]

/-- Coordinates of the symmetric matrices. -/
noncomputable def symEquiv : (Fin 6 → ℂ) ≃ₗ[ℝ] Sym3 where
  toFun p := ⟨!![p 0, p 1, p 2; p 1, p 3, p 4; p 2, p 4, p 5], by
    ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  invFun S := ![(S : M3) 0 0, (S : M3) 0 1, (S : M3) 0 2, (S : M3) 1 1, (S : M3) 1 2, (S : M3) 2 2]
  map_add' p q := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_smul' r p := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv S := Subtype.ext (by
    have h : ∀ i j, (S : M3) i j = (S : M3) j i := fun i j => congrFun (congrFun S.2 j) i
    ext i j
    fin_cases i <;> fin_cases j
    exacts [rfl, rfl, rfl, h 0 1, rfl, rfl, h 0 2, h 1 2, rfl])

lemma finrank_Sym3 : Module.finrank ℝ Sym3 = 12 := by
  rw [← symEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]

/-! ### The derivations -/

/-- The data of a derivation: two elements of `su(3)` and three symmetric matrices. -/
abbrev DerData : Type := (su3 × su3) × (Fin 3 → Sym3)

lemma dactL_add (Z X Z' X' : M3) : dactL (Z + Z') (X + X') = dactL Z X + dactL Z' X' :=
  LinearMap.ext fun x => by
    change phi _ + psi _ = (phi _ + psi _) + (phi _ + psi _)
    simp only [cj_add, conjTranspose_add, mul_add, add_mul, map_add]; abel

lemma dactL_smul (r : ℝ) (Z X : M3) : dactL (r • Z) (r • X) = r • dactL Z X :=
  LinearMap.ext fun x => by
    change phi _ + psi _ = r • (phi _ + psi _)
    simp only [cj_rsmul, conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc, map_add,
      map_smul, smul_add]

/-- The derivation with the data `(Z, X, S)`. -/
noncomputable def cder : DerData →ₗ[ℝ] DerJ where
  toFun p := ⟨dactL p.1.1 p.1.2 + mactL fun l => p.2 l,
    DerJ.add_mem (dactL_mem p.1.1.2 p.1.2.2) (mactL_mem fun l => (p.2 l).2)⟩
  map_add' p q := Subtype.ext (by
    change dactL ((p.1.1 : M3) + q.1.1) ((p.1.2 : M3) + q.1.2) +
      mactL ((fun l => (p.2 l : M3)) + fun l => (q.2 l : M3)) = (_ + _) + (_ + _)
    rw [dactL_add, map_add]; abel)
  map_smul' r p := Subtype.ext (by
    change dactL (r • (p.1.1 : M3)) (r • (p.1.2 : M3)) + mactL (r • fun l => (p.2 l : M3)) =
      r • (_ + _)
    rw [dactL_smul, map_smul, smul_add])

lemma cder_apply (p : DerData) {y : M3} (hy : y.IsHermitian) (m : M3) :
    (cder p : Module.End ℝ J) (phi y + psi m) =
      phi (p.1.1 * y + y * (p.1.1 : M3)ᴴ + mY (fun l => p.2 l) m) +
        psi (cj p.1.1 * m + m * (p.1.2 : M3)ᴴ +
          (mM (fun l => p.2 l) y + mN (fun l => p.2 l) m)) := by
  change dactL _ _ _ + mactL _ _ = _
  rw [dactL_coord _ _ hy, mactL_coord _ hy]
  simp only [map_add]; abel

lemma hermE (i : Fin 3) : (Matrix.single i i 1 : M3).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_single, star_one]

lemma commute_scalar {Z : M3} (h : ∀ y : M3, y.IsHermitian → Z * y = y * Z) (hZ : Z.trace = 0) :
    Z = 0 := by
  have h1 := h !![1, 0, 0; 0, 0, 0; 0, 0, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h2 := h !![0, 1, 0; 1, 0, 0; 0, 0, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h3 := h !![0, 0, 0; 0, 0, 1; 0, 1, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have e : ∀ {A B : M3}, A = B → ∀ i j, A i j = B i j := fun h i j => by rw [h]
  have a01 : Z 1 0 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using e h1 1 0
  have a02 : Z 2 0 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using e h1 2 0
  have a10 : 0 = Z 0 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using e h1 0 1
  have a20 : 0 = Z 0 2 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using e h1 0 2
  have b0 : Z 0 0 = Z 1 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using e h2 0 1
  have b2 : 0 = Z 1 2 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using e h2 0 2
  have b3 : Z 2 1 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using e h2 2 0
  have c0 : Z 1 1 = Z 2 2 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using e h3 1 2
  rw [Matrix.trace, Fin.sum_univ_three] at hZ
  change Z 0 0 + Z 1 1 + Z 2 2 = 0 at hZ
  have d0 : Z 0 0 = 0 := by linear_combination (1 / 3 : ℂ) * hZ + (2 / 3 : ℂ) * b0 + (1 / 3) * c0
  have d1 : Z 1 1 = 0 := by rw [← b0, d0]
  have d2 : Z 2 2 = 0 := by rw [← c0, d1]
  ext i j
  fin_cases i <;> fin_cases j
  exacts [d0, a10.symm, a20.symm, a01, d1, b2.symm, a02, b3, d2]

lemma sym_zero {S : M3} (hS : S ∈ Sym3) (h : ∀ y : M3, y.IsHermitian → axv (S * yᵀ) = 0) :
    S = 0 := by
  obtain ⟨a, b, c, d, e, f, rfl⟩ := sym_eq hS
  have h1 := h !![1, 0, 0; 0, 0, 0; 0, 0, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h2 := h !![0, 0, 0; 0, 1, 0; 0, 0, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h3 := h !![0, 1, 0; 1, 0, 0; 0, 0, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h4 := h !![0, Complex.I, 0; -Complex.I, 0, 0; 0, 0, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h5 := h !![0, 0, 0; 0, 0, 1; 0, 1, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hc : c = 0 := by simpa [axv, Matrix.mul_apply, Fin.sum_univ_three] using congrFun h1 1
  have hb : b = 0 := by simpa [axv, Matrix.mul_apply, Fin.sum_univ_three] using congrFun h1 2
  have he : e = 0 := by simpa [axv, Matrix.mul_apply, Fin.sum_univ_three] using congrFun h2 0
  have h6 : a - d = 0 := by simpa [axv, Matrix.mul_apply, Fin.sum_univ_three] using congrFun h3 2
  have h7 : -(a * Complex.I) - d * Complex.I = 0 := by
    simpa [axv, Matrix.mul_apply, Fin.sum_univ_three] using congrFun h4 2
  have h8 : d - f = 0 := by simpa [axv, Matrix.mul_apply, Fin.sum_univ_three] using congrFun h5 0
  have h9 : a + d = 0 := by linear_combination Complex.I * h7 + (a + d) * Complex.I_sq
  have ha : a = 0 := by linear_combination (1 / 2 : ℂ) * h6 + (1 / 2 : ℂ) * h9
  have hd : d = 0 := by linear_combination h9 - ha
  have hf : f = 0 := by linear_combination hd - h8
  rw [ha, hb, hc, hd, he, hf]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mY_zero (S : Fin 3 → M3) : mY S 0 = 0 := by
  have h := mY_smul S 0 0
  rwa [zero_smul, zero_smul] at h
lemma mM_zero (S : Fin 3 → M3) : mM S 0 = 0 := by
  have h := mM_smul S 0 0
  rwa [zero_smul, zero_smul] at h
lemma mN_zero (S : Fin 3 → M3) : mN S 0 = 0 := by
  have h := mN_smul S 0 0
  rwa [zero_smul, zero_smul] at h

lemma cder_phi (p : DerData) {y : M3} (hy : y.IsHermitian) :
    (cder p : Module.End ℝ J) (phi y) =
      phi (p.1.1 * y + y * (p.1.1 : M3)ᴴ) + psi (mM (fun l => p.2 l) y) := by
  have h := cder_apply p hy 0
  rwa [map_zero, add_zero, mY_zero, mN_zero, mul_zero, zero_mul, add_zero, zero_add,
    zero_add, add_zero] at h

lemma cder_psi (p : DerData) (m : M3) :
    (cder p : Module.End ℝ J) (psi m) =
      phi (mY (fun l => p.2 l) m) +
        psi (cj p.1.1 * m + m * (p.1.2 : M3)ᴴ + mN (fun l => p.2 l) m) := by
  have h := cder_apply p (y := 0) (by simp [Matrix.IsHermitian]) m
  rwa [map_zero, zero_add, mM_zero, mul_zero, zero_mul, add_zero, zero_add, zero_add] at h

lemma phi_psi_inj {y y' m m' : M3} (hy : y.IsHermitian) (hy' : y'.IsHermitian)
    (h : phi y + psi m = phi y' + psi m') : y = y' ∧ m = m' :=
  ⟨by rw [← yp_add_psi hy m, h, yp_add_psi hy'], by rw [← mp_add_psi y m, h, mp_add_psi]⟩

/-- A derivation that maps the copy of `H₃(ℂ)` to itself has no part in the symmetric matrices. -/
lemma snd_eq_zero_of {p : DerData}
    (h : ∀ y : M3, y.IsHermitian → (cder p : Module.End ℝ J) (phi y) ∈ HC) : p.2 = 0 := by
  funext l
  refine Subtype.ext (sym_zero (p.2 l).2 fun y hy => ?_)
  have h1 := h y hy
  rw [cder_phi p hy, mem_HC, mp_add_psi] at h1
  funext k
  exact congrFun (congrFun h1 k) l

lemma zero_eq_phi_psi : (0 : J) = phi 0 + psi 0 := by rw [map_zero, map_zero, add_zero]

lemma cder_injective : Function.Injective cder := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h0 : ∀ x, (cder p : Module.End ℝ J) x = 0 := fun x => by rw [hp]; rfl
  have h1 : p.2 = 0 := snd_eq_zero_of fun y _ => by rw [h0]; exact HC.zero_mem
  have h2 : p.1.1 = 0 := by
    refine Subtype.ext (commute_scalar (fun y hy => ?_) p.1.1.2.2)
    have h3 := cder_phi p hy
    rw [h0, zero_eq_phi_psi] at h3
    have h4 := (phi_psi_inj (by simp [Matrix.IsHermitian]) (herm_ad _ hy) h3).1
    rw [p.1.1.2.1, mul_neg] at h4
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h4.symm)
  have h3 : p.1.2 = 0 := by
    have h4 := cder_psi p 1
    rw [h0, zero_eq_phi_psi, h1, h2] at h4
    have h5 := (phi_psi_inj (by simp [Matrix.IsHermitian]) (mY_herm _ _) h4).2
    have h6 : cj ((0 : su3) : M3) = 0 := by ext i j; simp [cj]
    have h7 : mN (fun l => (((0 : Fin 3 → Sym3) l : Sym3) : M3)) 1 = 0 := by
      have := mN_smul_left (0 : Fin 3 → M3) 1 0
      rwa [zero_smul, zero_smul] at this
    rw [h6, h7, zero_mul, zero_add, add_zero, one_mul] at h5
    exact Subtype.ext (conjTranspose_eq_zero.1 h5.symm)
  exact Prod.ext (Prod.ext h2 h3) h1

/-- **Proposition 6.12**, the decomposition of the Lie algebra: the derivations of `J` are the data
`(Z, X, S)` with `Z, X` in `su(3)` and three symmetric matrices `S`. -/
noncomputable def derEquiv : DerData ≃ₗ[ℝ] DerJ :=
  LinearEquiv.ofBijective cder ⟨cder_injective, by
    have h : Module.finrank ℝ DerData = Module.finrank ℝ DerJ := by
      rw [finrank_DerJ, Module.finrank_prod, Module.finrank_prod, finrank_su3,
        Module.finrank_pi_fintype]
      simp [finrank_Sym3]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 cder_injective⟩

lemma derEquiv_apply (p : DerData) : derEquiv p = cder p := rfl

/-! ### The action of the group -/

/-- The data of the conjugate derivation. -/
def conjData (W : SU3) : DerData →ₗ[ℝ] DerData where
  toFun p := ((⟨W * p.1.1 * (W : M3)ᴴ, by
      refine ⟨?_, ?_⟩
      · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, p.1.1.2.1]
        noncomm_ring
      · rw [Matrix.trace_mul_comm, ← mul_assoc, W.star_mul, one_mul, p.1.1.2.2]⟩, p.1.2),
    fun l => ⟨W * p.2 l * (W : M3)ᵀ, by
      rw [mem_Sym3, transpose_mul, transpose_mul, transpose_transpose, (p.2 l).2, mul_assoc]⟩)
  map_add' p q := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (funext fun l => Subtype.ext ?_)
    · change (W : M3) * ((p.1.1 : M3) + q.1.1) * (W : M3)ᴴ = _
      rw [mul_add, add_mul]; rfl
    · change (W : M3) * ((p.2 l : M3) + q.2 l) * (W : M3)ᵀ = _
      rw [mul_add, add_mul]; rfl
  map_smul' r p := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (funext fun l => Subtype.ext ?_)
    · change (W : M3) * (r • (p.1.1 : M3)) * (W : M3)ᴴ = _
      rw [mul_smul_comm, smul_mul_assoc]; rfl
    · change (W : M3) * (r • (p.2 l : M3)) * (W : M3)ᵀ = _
      rw [mul_smul_comm, smul_mul_assoc]; rfl

lemma axv_conj (W A : M3) : axv (W * A * Wᵀ) = (adjugate W)ᵀ *ᵥ axv A := by
  rw [adjugate_fin_three]
  funext i
  fin_cases i <;>
    simp [axv, Matrix.mul_apply, Fin.sum_univ_three, mulVec, dotProduct] <;> ring

lemma skw_conj (W : M3) (u : Fin 3 → ℂ) : Wᵀ * skw (W *ᵥ u) * W = W.det • skw u := by
  rw [det_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skw, Matrix.mul_apply, Fin.sum_univ_three, mulVec, dotProduct] <;> ring

/-- The equivariance of the action of the derivations under the first factor of
`SU(3) × SU(3)`. -/
theorem act_cder (W : SU3) (p : DerData) (x : J) :
    act (W, 1) ((cder p : Module.End ℝ J) x) =
      (cder (conjData W p) : Module.End ℝ J) (act (W, 1) x) := by
  have e1 : ((1 : SU3) : M3)ᴴ = 1 := conjTranspose_one
  have ha : ∀ {y : M3}, y.IsHermitian → ∀ m, act (W, 1) (phi y + psi m) =
      phi ((W : M3) * y * (W : M3)ᴴ) + psi (cj (W : M3) * m) := fun {y} hy m => by
    rw [act_apply, yp_add_psi hy, mp_add_psi, e1, mul_one]
  obtain ⟨y, m, hy, rfl⟩ : ∃ y m, y.IsHermitian ∧ x = phi y + psi m :=
    ⟨yp x, mp x, yp_herm x, (phi_add_psi x).symm⟩
  obtain ⟨⟨Z, X⟩, S⟩ := p
  have e2 : (W : M3)ᵀ * cj (W : M3) = 1 := W.transpose_mul_cj
  have e3 : (W : M3)ᴴ * (W : M3) = 1 := W.star_mul
  have e4 : (adjugate (W : M3))ᵀ = cj (W : M3) := by rw [W.adjugate_eq, transpose_star]
  have k1 : ∀ S : Fin 3 → M3, mM (fun l => (W : M3) * S l * (W : M3)ᵀ)
      ((W : M3) * y * (W : M3)ᴴ) = cj (W : M3) * mM S y := fun S => by
    funext k l
    have h : (W : M3) * S l * (W : M3)ᵀ * ((W : M3) * y * (W : M3)ᴴ)ᵀ =
        (W : M3) * (S l * yᵀ) * (W : M3)ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_star]
      calc _ = (W : M3) * S l * ((W : M3)ᵀ * cj (W : M3)) * (yᵀ * (W : M3)ᵀ) := by
            simp only [mul_assoc]
        _ = _ := by rw [e2, mul_one]; simp only [mul_assoc]
    change axv _ k = _
    rw [h, axv_conj, e4]; rfl
  have k2 : ∀ S : Fin 3 → M3, mY (fun l => (W : M3) * S l * (W : M3)ᵀ) (cj (W : M3) * m) =
      (W : M3) * mY S m * (W : M3)ᴴ := fun S => by
    have h : mQ (fun l => (W : M3) * S l * (W : M3)ᵀ) (cj (W : M3) * m) =
        (W : M3) * mQ S m * (W : M3)ᴴ := by
      rw [mQ, mQ, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : (fun k => conj ((cj (W : M3) * m) k l)) = (W : M3) *ᵥ fun k => conj (m k l) := by
        funext k; simp [cj, Matrix.mul_apply, mulVec, dotProduct]
      have h2 := skw_conj (W : M3) fun k => conj (m k l)
      rw [W.det_eq, one_smul, ← h1] at h2
      rw [← h2]
      calc _ = (W : M3) * S l * (W : M3)ᵀ * skw (fun k => conj ((cj (W : M3) * m) k l)) *
            ((W : M3) * (W : M3)ᴴ) := by rw [W.mul_star, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [mY, mY, h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_neg,
      neg_mul, mul_add, add_mul, mul_assoc (W : M3) (mQ S m)ᴴ]
  have k3 : ∀ S : Fin 3 → M3, mN (fun l => (W : M3) * S l * (W : M3)ᵀ) (cj (W : M3) * m) =
      cj (W : M3) * mN S m := fun S => by
    have h : ∀ p k q, ∑ a, conj (((W : M3) * S p * (W : M3)ᵀ) k a) *
        conj ((cj (W : M3) * m) a q) =
        ∑ j, conj ((W : M3) k j) * ∑ a, conj (S p j a) * conj (m a q) := fun p k q => by
      have h1 : (W : M3) * S p * (W : M3)ᵀ * (cj (W : M3) * m) = (W : M3) * (S p * m) := by
        calc _ = (W : M3) * S p * ((W : M3)ᵀ * cj (W : M3)) * m := by simp only [mul_assoc]
          _ = _ := by rw [e2, mul_one, mul_assoc]
      have h2 := congrArg conj (congrFun (congrFun h1 k) q)
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum] at h2
      simp only [map_mul, Matrix.mul_apply (M := S p), map_sum] at h2 ⊢
      exact h2
    funext k l
    rw [mN]
    simp only [h]
    rw [Matrix.mul_apply]
    fin_cases l <;> simp [axv, mN, cj, Fin.sum_univ_three] <;> ring
  rw [cder_apply _ hy, ha ((herm_ad _ hy).add (mY_herm _ _)), ha hy, cder_apply _ (herm_conj _ hy)]
  change _ = phi ((W : M3) * (Z : M3) * (W : M3)ᴴ * ((W : M3) * y * (W : M3)ᴴ) +
      (W : M3) * y * (W : M3)ᴴ * ((W : M3) * (Z : M3) * (W : M3)ᴴ)ᴴ +
      mY (fun l => (W : M3) * S l * (W : M3)ᵀ) (cj (W : M3) * m)) +
    psi (cj ((W : M3) * (Z : M3) * (W : M3)ᴴ) * (cj (W : M3) * m) + cj (W : M3) * m * (X : M3)ᴴ +
      (mM (fun l => (W : M3) * S l * (W : M3)ᵀ) ((W : M3) * y * (W : M3)ᴴ) +
        mN (fun l => (W : M3) * S l * (W : M3)ᵀ) (cj (W : M3) * m)))
  rw [k1 fun l => (S l : M3), k2 fun l => (S l : M3), k3 fun l => (S l : M3)]
  have c1 : ∀ A B : M3, A * (W : M3)ᴴ * ((W : M3) * B) = A * B := fun A B => by
    calc _ = A * ((W : M3)ᴴ * (W : M3)) * B := by simp only [mul_assoc]
      _ = _ := by rw [e3, mul_one]
  congr 2
  · rw [mul_add, add_mul, mul_add, add_mul]
    congr 2
    · rw [mul_assoc (W : M3) y, c1]; simp only [mul_assoc]
    · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, c1]
      simp only [mul_assoc]
  · rw [mul_add, mul_add, mul_add]
    congr 2
    · have : cj (W : M3)ᴴ * cj (W : M3) = 1 := by rw [← cj_mul, e3, cj_one]
      rw [cj_mul, cj_mul]
      calc _ = cj (W : M3) * cj Z * (cj (W : M3)ᴴ * cj (W : M3)) * m := by
            rw [this, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    · simp only [mul_assoc]

end AlbertPairChannels
