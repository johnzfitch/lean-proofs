/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.12 and Theorem 6.15(1): the centralizer of the stabilizer of a generic pair.

Let `H` be the second factor and `H'` the first factor of `SU(3) × SU(3)`. The automorphisms that
commute with `H` are the elements of `H'`, and the derivations that commute with the Lie algebra
`h` are those of `h'`. For a generic pair the stabilizer is conjugate to `H`. The compact factor
commutes with it, so it lies in the conjugate of `H'`, and its logarithm in the conjugate of `h'`.
The proof does not use root systems: an automorphism that commutes with `H` preserves the fixed
space `H₃(ℂ)` of `H` and acts on the complement `M₃(ℂ)` by a left multiplication.
-/
import AlbertPairChannels.Complement

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The Lie algebra -/

/-- The imaginary multiple of the traceless part of a hermitian matrix is in `su(3)`. -/
lemma herm_su3 {y : M3} (hy : y.IsHermitian) :
    Complex.I • (y - (y.trace / 3) • (1 : M3)) ∈ su3 := by
  have h1 : conj y.trace = y.trace := by
    have := congrArg Matrix.trace hy
    rwa [trace_conjTranspose] at this
  refine mem_su3.2 ⟨?_, ?_⟩
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hy]
    change (conj Complex.I) • (y - (conj (y.trace / 3)) • (1 : M3)) = _
    rw [Complex.conj_I, neg_smul, map_div₀, h1, map_ofNat]
  · rw [trace_smul, trace_sub, trace_smul, trace_one]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring

/-- An element of `su(3)` that commutes with `su(3)` is zero. -/
lemma su3_center {Z : M3} (hZ : Z ∈ su3) (h : ∀ X ∈ su3, Z * X = X * Z) : Z = 0 := by
  refine commute_scalar (fun y hy => ?_) hZ.2
  have h1 := h _ (herm_su3 hy)
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul] at h1
  have h2 := smul_right_injective M3 Complex.I_ne_zero h1
  exact sub_left_injective h2

lemma hInc_phi (X : su3) (y : M3) :
    (hInc X : Module.End ℝ J) (phi y) = 0 := by
  have h := (mem_range_hInc (D := hInc X)).1 ⟨X, rfl⟩ (phi y) (phi_mem_HC y)
  exact h

lemma mN_zero_left (m : M3) : mN (fun l => (((0 : Fin 3 → Sym3) l : Sym3) : M3)) m = 0 := by
  have := mN_smul_left (0 : Fin 3 → M3) m 0
  rwa [zero_smul, zero_smul] at this

lemma mY_zero_left (m : M3) : mY (fun l => (((0 : Fin 3 → Sym3) l : Sym3) : M3)) m = 0 := by
  have := mY_smul_left (0 : Fin 3 → M3) m 0
  rwa [zero_smul, zero_smul] at this

lemma mM_zero_left (y : M3) : mM (fun l => (((0 : Fin 3 → Sym3) l : Sym3) : M3)) y = 0 := by
  have := mM_smul_left (0 : Fin 3 → M3) y 0
  rwa [zero_smul, zero_smul] at this

lemma hInc_psi (X : su3) (m : M3) :
    (hInc X : Module.End ℝ J) (psi m) = psi (m * (X : M3)ᴴ) := by
  have hc : cj ((0 : su3) : M3) = 0 := by ext i j; simp [cj]
  rw [hInc_apply, cder_psi, mY_zero_left, mN_zero_left, map_zero, zero_add, add_zero]
  change psi (cj ((0 : su3) : M3) * m + _) = _
  rw [hc, zero_mul, zero_add]

/-- The brackets of `h ⊕ h'` with `h`. -/
lemma cder_split (p : DerData) : cder p = hInc' p.1.1 + hInc p.1.2 + mInc p.2 := by
  rw [hInc'_apply, hInc_apply, mInc_apply, ← map_add, ← map_add]
  congr 1
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change p.1.1 = p.1.1 + 0 + 0; rw [add_zero, add_zero]
  · change p.1.2 = 0 + p.1.2 + 0; rw [add_zero, zero_add]
  · change p.2 = 0 + 0 + p.2; rw [add_zero, zero_add]

/-- A derivation whose action on `ψ(M₃(ℂ))` commutes with a set of right multiplications and that
preserves the copy of `H₃(ℂ)` has no part in `h` if only the scalars commute with the set. -/
lemma mem_range_hInc' {p : DerData} (h1 : p.2 = 0) (h2 : p.1.2 = 0) :
    cder p ∈ LinearMap.range hInc' :=
  ⟨p.1.1, by rw [hInc'_apply]; congr 1; exact Prod.ext (Prod.ext rfl h2.symm) h1.symm⟩

lemma hInc'_psi (Z : su3) (m : M3) :
    (hInc' Z : Module.End ℝ J) (psi m) = psi (cj (Z : M3) * m) := by
  rw [hInc'_apply, cder_psi, mY_zero_left, mN_zero_left, map_zero, zero_add, add_zero]
  change psi (_ + m * (0 : M3)ᴴ) = _
  rw [conjTranspose_zero, mul_zero, add_zero]

lemma hInc'_phi (Z : su3) {y : M3} (hy : y.IsHermitian) :
    (hInc' Z : Module.End ℝ J) (phi y) = phi ((Z : M3) * y + y * (Z : M3)ᴴ) := by
  rw [hInc'_apply, cder_phi _ hy, mM_zero_left, map_zero, add_zero]

/-- **Proposition 6.12**, `C_f(h) = h'`: a derivation commutes with the Lie algebra `h` exactly if
it lies in `h'`. -/
theorem centralizer_h {D : DerJ} :
    (∀ X, ⁅D, hInc X⁆ = 0) ↔ D ∈ LinearMap.range hInc' := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := derEquiv.surjective D
    rw [derEquiv_apply] at h ⊢
    have hc : ∀ X x, (cder p : Module.End ℝ J) ((hInc X : Module.End ℝ J) x) =
        (hInc X : Module.End ℝ J) ((cder p : Module.End ℝ J) x) := fun X x => by
      have h1 := congrArg (fun D : DerJ => (D : Module.End ℝ J) x) (h X)
      exact sub_eq_zero.1 h1
    have h1 : p.2 = 0 := by
      refine snd_eq_zero_of fun y hy => ?_
      have h2 : ∀ X : su3, mp ((cder p : Module.End ℝ J) (phi y)) * (X : M3) = 0 := fun X => by
        have h3 := hc (-X) (phi y)
        rw [hInc_phi, map_zero, ← phi_add_psi ((cder p : Module.End ℝ J) (phi y)), map_add,
          hInc_phi, zero_add, hInc_psi] at h3
        have h4 := congrArg mp h3
        rw [map_zero, mp_psi, mem_su3.1 (-X).2 |>.1] at h4
        change 0 = _ * -(-(X : M3)) at h4
        rw [neg_neg] at h4; exact h4.symm
      have h5 : ∀ z : M3, z.IsHermitian → mp ((cder p : Module.End ℝ J) (phi y)) *
          (z - (z.trace / 3) • (1 : M3)) = 0 := fun z hz => by
        have := h2 ⟨_, herm_su3 hz⟩
        rw [mul_smul_comm] at this
        exact (smul_eq_zero.1 this).resolve_left Complex.I_ne_zero
      obtain ⟨A, hA⟩ : ∃ A, A = mp ((cder p : Module.End ℝ J) (phi y)) := ⟨_, rfl⟩
      rw [mem_HC, ← hA]
      rw [← hA] at h5
      have h6 := h5 !![1, 0, 0; 0, -1, 0; 0, 0, 0] (by
        ext i j; fin_cases i <;> fin_cases j <;> simp)
      have h7 := h5 !![0, 0, 0; 0, 1, 0; 0, 0, -1] (by
        ext i j; fin_cases i <;> fin_cases j <;> simp)
      have t1 : (!![1, 0, 0; 0, -1, 0; 0, 0, 0] : M3).trace = 0 := by
        simp [Matrix.trace, Fin.sum_univ_three]
      have t2 : (!![0, 0, 0; 0, 1, 0; 0, 0, -1] : M3).trace = 0 := by
        simp [Matrix.trace, Fin.sum_univ_three]
      rw [t1, zero_div, zero_smul, sub_zero] at h6
      rw [t2, zero_div, zero_smul, sub_zero] at h7
      have e6 : ∀ i j, (A * !![1, 0, 0; 0, -1, 0; 0, 0, 0] : M3) i j = 0 := fun i j => by
        rw [h6]; rfl
      have e7 : ∀ i j, (A * !![0, 0, 0; 0, 1, 0; 0, 0, -1] : M3) i j = 0 := fun i j => by
        rw [h7]; rfl
      ext i j
      fin_cases j
      · have := e6 i 0; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
      · have := e7 i 1; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
      · have := e7 i 2; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
    refine mem_range_hInc' h1 (Subtype.ext (su3_center p.1.2.2 fun X hX => ?_))
    have h2 := hc ⟨X, hX⟩ (psi 1)
    rw [hInc_psi, cder_psi, cder_psi, h1, mY_zero_left, mY_zero_left, mN_zero_left, mN_zero_left,
      map_zero, zero_add, zero_add, add_zero, add_zero, hInc_psi] at h2
    have h3 := psi_injective h2
    rw [one_mul, one_mul, mul_one, add_mul, add_right_inj, ← conjTranspose_mul,
      ← conjTranspose_mul] at h3
    exact conjTranspose_injective h3
  · rintro ⟨Z, rfl⟩ X
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    change (hInc' Z : Module.End ℝ J) ((hInc X : Module.End ℝ J) x) -
      (hInc X : Module.End ℝ J) ((hInc' Z : Module.End ℝ J) x) = 0
    rw [← phi_add_psi x]
    simp only [map_add (hInc X : Module.End ℝ J), map_add (hInc' Z : Module.End ℝ J), hInc_phi,
      hInc_psi, hInc'_psi, hInc'_phi _ (yp_herm _), mul_assoc, zero_add, sub_self]

/-- The dimension of the centralizer of `h`. -/
theorem finrank_range_hInc' : Module.finrank ℝ (LinearMap.range hInc') = 8 := by
  rw [LinearMap.finrank_range_of_inj hInc'_injective, finrank_su3]

/-- The dimension of `m`. -/
theorem finrank_range_mInc : Module.finrank ℝ (LinearMap.range mInc) = 36 := by
  rw [LinearMap.finrank_range_of_inj mInc_injective, Module.finrank_pi_fintype]
  simp [finrank_Sym3]

/-! ### The group -/

/-- An automorphism that commutes with the second factor preserves the decomposition
`J = H₃(ℂ) ⊕ M₃(ℂ)` and acts on the complement by a left multiplication. -/
lemma commute_coord {g : F4} (hg : ∀ h : SU3, g * act (1, h) = act (1, h) * g) :
    (∀ x ∈ HC, g x ∈ HC) ∧ ∃ A : M3, ∀ m, g (psi m) = psi (A * m) := by
  have hc : ∀ h x, g (act (1, h) x) = act (1, h) (g x) := fun h x => by
    rw [← F4.mul_apply, hg, F4.mul_apply]
  have h0 : ∀ x ∈ HC, g x ∈ HC := fun x hx =>
    mp_eq_zero_iff.2 fun h => by rw [← hc, mp_eq_zero_iff.1 hx h]
  have hc' : ∀ h : SU3, g⁻¹ * act (1, h) = act (1, h) * g⁻¹ := fun h => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_assoc, mul_inv_cancel, mul_one]
  have h0' : ∀ x ∈ HC, g⁻¹ x ∈ HC := fun x hx =>
    mp_eq_zero_iff.2 fun h => by
      rw [← F4.mul_apply, ← hc', F4.mul_apply, mp_eq_zero_iff.1 hx h]
  have h1 : ∀ m, yp (g (psi m)) = 0 := fun m => by
    obtain ⟨y, hy⟩ : ∃ y, y = yp (g (psi m)) := ⟨_, rfl⟩
    have h2 : ⟪phi y, g (psi m)⟫ = 0 := by
      have h3 := h0' _ (phi_mem_HC y)
      rw [← F4.inner_map g⁻¹, F4.inv_apply, eq_phi h3, inner_phi_psi]
    rw [← phi_add_psi (g (psi m)), ← hy, inner_add_right, inner_phi_psi, add_zero,
      inner_self_eq_zero] at h2
    have h3 := congrArg yp h2
    rwa [yp_phi (by rw [hy]; exact yp_herm _), map_zero, hy] at h3
  let T : M3 →ₗ[ℝ] M3 := mp ∘ₗ g.1.toLinearMap ∘ₗ psi
  have hT : ∀ m, g (psi m) = psi (T m) := fun m => by
    conv_lhs => rw [← phi_add_psi (g (psi m)), h1, map_zero, zero_add]
    rfl
  have e1 : cj ((1 : SU3) : M3) = 1 := cj_one
  have h2 : ∀ (a : SU3) (m : M3), T (m * a) = T m * a := fun a m => by
    have h3 := hc a⁻¹ (psi m)
    have e2 : ((a⁻¹ : SU3) : M3)ᴴ = a := by rw [SU3.val_inv, conjTranspose_conjTranspose]
    rw [act_psi, hT, hT, act_psi, e1, one_mul, one_mul, e2] at h3
    exact psi_injective h3
  exact ⟨h0, T 1, fun m => by rw [hT, left_mul_of_commute h2]⟩

open scoped ComplexOrder in
/-- **Proposition 6.12** for the group: the automorphisms that commute with the second factor of
`SU(3) × SU(3)` are the elements of the first factor. -/
theorem centralizer_H {g : F4} :
    (∀ h : SU3, g * act (1, h) = act (1, h) * g) ↔ ∃ W : SU3, g = act (W, 1) := by
  constructor
  · intro hg
    obtain ⟨h0, A, hA⟩ := commute_coord hg
    -- the square of `ψ(1)` gives that the adjoint of `A` is the adjugate of `A`
    have h1 : Aᴴ = adjugate A := by
      have h2 := congrArg mp (congrArg g (psi_sq 1))
      have e2 : ((1 : M3).map conj) = 1 := cj_one
      have h3 : ∀ y, mp (g (phi y)) = 0 := fun y => h0 _ (phi_mem_HC y)
      rw [F4.map_mul, hA, psi_sq, F4.map_sub, hA, map_sub mp, map_sub mp, mp_phi, h3, mp_psi,
        mp_psi, zero_sub, zero_sub, neg_inj, adjugate_one, transpose_one, e2, mul_one] at h2
      conv_lhs => rw [← h2]
      ext i j; simp
    -- so `A A* = det A`, and the determinant is `0` or `1`
    have h2 : A * Aᴴ = A.det • (1 : M3) := by rw [h1, mul_adjugate]
    have h3 : A.det * conj A.det = A.det ^ 3 := by
      have := congrArg Matrix.det h2
      rwa [det_mul, det_conjTranspose, det_smul, det_one, mul_one, Fintype.card_fin] at this
    have h4 : conj A.det = A.det := by
      have h5 := herm_mul_conjTranspose A
      rw [h2] at h5
      have h6 := congrFun (congrFun h5 0) 0
      simpa using h6
    have h5 : A.det ≠ 0 := by
      intro h5
      rw [h5, zero_smul, self_mul_conjTranspose_eq_zero] at h2
      have h6 := hA 1
      rw [h2, zero_mul, map_zero, ← F4.map_zero g] at h6
      have h7 := F4.injective g h6
      rw [← map_zero psi] at h7
      exact one_ne_zero (psi_injective h7)
    have h6 : A.det = 1 := by
      rw [h4] at h3
      have h7 : A.det ^ 2 * (A.det - 1) = 0 := by linear_combination -h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (pow_ne_zero 2 h5))
    rw [h6, one_smul] at h2
    have h7 : cj A ∈ specialUnitaryGroup (Fin 3) ℂ := by
      refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
      · change cj A * cj Aᴴ = 1
        rw [← cj_mul, h2, cj_one]
      · have : (cj A).det = conj A.det := (RingHom.map_det _ _).symm
        rw [this, h6, map_one]
    -- the quotient by `act (cj A, 1)` is the identity
    refine ⟨⟨cj A, h7⟩, ?_⟩
    obtain ⟨V, hV⟩ : ∃ V : SU3, V = ⟨cj A, h7⟩ := ⟨_, rfl⟩
    rw [← hV]
    have hV' : cj (V : M3) = A := by rw [hV]; exact cj_cj A
    have e1 : ((1 : SU3) : M3)ᴴ = 1 := conjTranspose_one
    have k1 : ∀ m, act (V, 1) (psi m) = g (psi m) := fun m => by
      rw [act_psi, hA, e1, mul_one, hV']
    refine F4.ext fun x => ?_
    rw [← phi_add_psi x, F4.map_add, F4.map_add, k1]
    congr 1
    have hy := yp_herm x
    have k2 := h0 _ (phi_mem_HC (yp x))
    have k3 : act (V, 1) (phi (yp x)) = phi (V * yp x * (V : M3)ᴴ) := act_phi _ _ hy
    have k4 : g (phi (yp x)) * psi A = act (V, 1) (phi (yp x)) * psi A := by
      have k5 : psi A = g (psi 1) := by rw [hA, mul_one]
      rw [k5, ← F4.map_mul, ← k1, ← F4.map_mul, phi_mul_psi hy, k1]
    rw [eq_phi k2, k3, phi_mul_psi (yp_herm _), phi_mul_psi (herm_conj _ hy)] at k4
    have k5 := smul_right_injective M3 (by norm_num : (1 / 2 : ℝ) ≠ 0) (psi_injective k4)
    have k6 : ∀ a b : M3, a * A = b * A → a = b := fun a b h => by
      have := congrArg (· * Aᴴ) h
      simp only [mul_assoc] at this
      rwa [h2, mul_one, mul_one] at this
    have k7 := k6 _ _ k5
    have k8 : ∀ a b : M3, a.trace • (1 : M3) - aᵀ = b.trace • (1 : M3) - bᵀ → a = b :=
      fun a b h => by
        have h8 := congrArg Matrix.trace h
        rw [trace_sub, trace_sub, trace_smul, trace_smul, trace_one, trace_transpose,
          trace_transpose, Fintype.card_fin] at h8
        have h9 : a.trace = b.trace := by
          simp only [smul_eq_mul] at h8
          push_cast at h8
          linear_combination (1 / 2) * h8
        rw [h9] at h
        exact transpose_injective (sub_right_injective h)
    rw [k3, eq_phi k2, k8 _ _ k7]
  · rintro ⟨W, rfl⟩ h
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one, one_mul]

/-- A derivation that is fixed by the conjugation with the elements of the second factor lies in
the Lie algebra `h'` of the first factor. -/
theorem fixed_by_H {D : DerJ} (h : ∀ a : SU3, AdJ (act (1, a)) D = D) :
    D ∈ LinearMap.range hInc' := by
  obtain ⟨p, rfl⟩ := derEquiv.surjective D
  rw [derEquiv_apply] at h ⊢
  have hc : ∀ a x, act (1, a) ((cder p : Module.End ℝ J) x) =
      (cder p : Module.End ℝ J) (act (1, a) x) := fun a x => by
    have h1 := congrArg (fun D : DerJ => (D : Module.End ℝ J) (act (1, a) x)) (h a)
    simp only [AdJ_apply, F4.inv_apply] at h1
    exact h1
  have h1 : p.2 = 0 := snd_eq_zero_of fun y _ => mp_eq_zero_iff.2 fun a => by
    rw [hc, mp_eq_zero_iff.1 (phi_mem_HC y) a]
  refine mem_range_hInc' h1 (Subtype.ext ?_)
  let A : Submodule ℝ M3 :=
    { carrier := {a | (p.1.2 : M3) * a = a * p.1.2}
      zero_mem' := by change _ * (0 : M3) = 0 * _; rw [mul_zero, zero_mul]
      add_mem' := fun {a b} ha hb => by
        change _ * (a + b) = (a + b) * _
        rw [mul_add, add_mul]; exact congrArg₂ (· + ·) ha hb
      smul_mem' := fun r a ha => by
        change _ * (r • a) = (r • a) * _
        rw [mul_smul_comm, smul_mul_assoc]; exact congrArg (r • ·) ha }
  refine commute_scalar (fun y hy => ?_) p.1.2.2.2
  refine herm_mem_of_SU3 (A := A) (fun a => ?_) hy
  have h2 := hc a (psi 1)
  have e1 : cj ((1 : SU3) : M3) = 1 := cj_one
  rw [act_psi, cder_psi, cder_psi, h1, mY_zero_left, mY_zero_left, mN_zero_left, mN_zero_left,
    map_zero, zero_add, zero_add, add_zero, add_zero, act_psi] at h2
  have h3 := psi_injective h2
  rw [e1, one_mul, one_mul, one_mul, mul_one, one_mul, add_mul, add_right_inj,
    ← conjTranspose_mul, ← conjTranspose_mul] at h3
  exact (conjTranspose_injective h3).symm

/-! ### The Lie algebra of the conjugates -/

lemma lie_apply' (D E : DerJ) (x : J) : ((⁅D, E⁆ : DerJ) : Module.End ℝ J) x =
    (D : Module.End ℝ J) ((E : Module.End ℝ J) x) -
      (E : Module.End ℝ J) ((D : Module.End ℝ J) x) := rfl

lemma AdJ_lie (g : F4) (D E : DerJ) : AdJ g ⁅D, E⁆ = ⁅AdJ g D, AdJ g E⁆ :=
  Subtype.ext (LinearMap.ext fun x => by
    simp only [AdJ_apply, lie_apply', F4.inv_apply, F4.map_sub])

/-- `h` is a copy of `su(3)`. -/
lemma hInc_lie (X Y Z : su3) (h : (Z : M3) = X * Y - Y * X) : ⁅hInc X, hInc Y⁆ = hInc Z :=
  Subtype.ext (LinearMap.ext fun x => by
    rw [lie_apply', ← phi_add_psi x]
    simp only [map_add, hInc_phi, hInc_psi, zero_add]
    rw [← map_sub, h, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, mul_sub, mul_assoc,
      mul_assoc])

/-- `h'` is a copy of `su(3)`. -/
lemma hInc'_lie (X Y Z : su3) (h : (Z : M3) = X * Y - Y * X) : ⁅hInc' X, hInc' Y⁆ = hInc' Z :=
  Subtype.ext (LinearMap.ext fun x => by
    have hy := yp_herm x
    have e : cj ((X : M3) * Y - Y * X) = cj X * cj Y - cj Y * cj X := by
      rw [← cj_mul, ← cj_mul]; exact Matrix.ext fun i j => map_sub conj _ _
    rw [lie_apply', ← phi_add_psi x]
    simp only [map_add (hInc' X : Module.End ℝ J), map_add (hInc' Y : Module.End ℝ J),
      map_add (hInc' Z : Module.End ℝ J), hInc'_phi _ hy, hInc'_psi, hInc'_phi _ (herm_ad _ hy)]
    rw [add_sub_add_comm, ← map_sub, ← map_sub, h, e]
    congr 2
    · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]; noncomm_ring
    · noncomm_ring)

/-- The centralizer of the Lie algebra of the stabilizer of a pair. -/
noncomputable def cenDer (q K : J) : Submodule ℝ DerJ where
  carrier := {D | ∀ E ∈ stabDer q K, ⁅D, E⁆ = 0}
  zero_mem' E _ := zero_lie E
  add_mem' {D D'} h h' E hE := by rw [add_lie, h E hE, h' E hE, add_zero]
  smul_mem' r D h E hE := by rw [smul_lie, h E hE, smul_zero]

/-- **Proposition 6.12** and **Theorem 6.3**: let `(q, K)` be a generic pair. There is an
automorphism `g` that maps the pair into the standard copy of `H₃(ℂ)` such that

* the stabilizer `H` of the pair is the conjugate of the second factor of `SU(3) × SU(3)`;
* the automorphisms that commute with `H` are the conjugates of the elements of the first factor;
* the derivations that annihilate the pair are the conjugates of those of `h`;
* the derivations that commute with these are the conjugates of those of `h'`. -/
theorem generic_pair_factors {q K : J} (h : IsGeneric q K) : ∃ g : F4, g q ∈ HC ∧ g K ∈ HC ∧
    (∀ f, f ∈ stabPair q K ↔ ∃ a : SU3, f = g⁻¹ * act (1, a) * g) ∧
    (∀ f, (∀ a ∈ stabPair q K, f * a = a * f) ↔ ∃ W : SU3, f = g⁻¹ * act (W, 1) * g) ∧
    (∀ D, D ∈ stabDer q K ↔ ∃ X, D = AdJ g⁻¹ (hInc X)) ∧
    (∀ D, D ∈ cenDer q K ↔ ∃ Z, D = AdJ g⁻¹ (hInc' Z)) := by
  obtain ⟨⟨g, h1, h2, h3⟩, -⟩ := generic_stabilizer h
  have hA : ∀ D, AdJ g⁻¹ (AdJ g D) = D := fun D => by
    rw [← AdJ_mul, inv_mul_cancel]
    exact Subtype.ext (LinearMap.ext fun x => rfl)
  have hA' : ∀ D, AdJ g (AdJ g⁻¹ D) = D := fun D => by
    rw [← AdJ_mul, mul_inv_cancel]
    exact Subtype.ext (LinearMap.ext fun x => rfl)
  have h5 : ∀ D, D ∈ stabDer q K ↔ ∃ X, D = AdJ g⁻¹ (hInc X) := fun D => by
    have e : D ∈ stabDer q K ↔ AdJ g D ∈ stabDer (g q) (g K) := by
      rw [mem_stabDer, mem_stabDer, AdJ_apply, AdJ_apply, F4.inv_apply, F4.inv_apply]
      exact ⟨fun h => ⟨by rw [h.1, F4.map_zero], by rw [h.2, F4.map_zero]⟩, fun h =>
        ⟨F4.injective g (h.1.trans (F4.map_zero g).symm),
          F4.injective g (h.2.trans (F4.map_zero g).symm)⟩⟩
    rw [e, stabDer_copy h1 h2 ((isGeneric_map g).2 h)]
    exact ⟨fun ⟨X, hX⟩ => ⟨X, by rw [hX, hA]⟩, fun ⟨X, hX⟩ => ⟨X, by rw [hX, hA']⟩⟩
  refine ⟨g, h1, h2, h3, fun f => ?_, h5, fun D => ?_⟩
  · have e : (∀ a ∈ stabPair q K, f * a = a * f) ↔
        ∀ a : SU3, (g * f * g⁻¹) * act (1, a) = act (1, a) * (g * f * g⁻¹) := by
      constructor
      · intro hf a
        have := congrArg (fun x => g * x * g⁻¹) (hf _ ((h3 _).2 ⟨a, rfl⟩))
        simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using this
      · intro hf a ha
        obtain ⟨a, rfl⟩ := (h3 a).1 ha
        have := congrArg (fun x => g⁻¹ * x * g) (hf a)
        simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using this
    rw [e, centralizer_H]
    refine exists_congr fun W => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h]; group
    · rw [h]; group
  · have e : D ∈ cenDer q K ↔ ∀ X, ⁅AdJ g D, hInc X⁆ = 0 := by
      constructor
      · intro hD X
        have h6 := hD _ ((h5 _).2 ⟨X, rfl⟩)
        have h7 := congrArg (AdJ g) h6
        rwa [AdJ_lie, hA', map_zero] at h7
      · intro hD E hE
        obtain ⟨X, rfl⟩ := (h5 E).1 hE
        have h7 := congrArg (AdJ g⁻¹) (hD X)
        rwa [AdJ_lie, hA, map_zero] at h7
    rw [e, centralizer_h]
    exact ⟨fun ⟨X, hX⟩ => ⟨X, by rw [hX, hA]⟩, fun ⟨X, hX⟩ => ⟨X, by rw [hX, hA']⟩⟩

/-- The compact factor commutes with the stabilizer of the pair. -/
theorem Uc_commutes {q K : J} {f : F4} (hf : f ∈ stabPair q K) : f * Uc q K = Uc q K * f := by
  have h := Uc_map f q K
  rw [hf.1, hf.2] at h
  conv_rhs => rw [h]
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- **Proposition 6.12**, the logarithm: for a generic pair and for every chart of the logarithm,
`log 𝒰(q, K)` is a derivation that commutes with the Lie algebra of the stabilizer. -/
theorem log_Uc_mem {q K : J} (h : IsGeneric q K) {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) :
    ∃ D ∈ cenDer q K, toC (D : Module.End ℝ J) = logF B (Uc q K) := by
  obtain ⟨g, -, -, h3, -, -, h6⟩ := generic_pair_factors h
  have h1 := logF_mem hB (Uc q K)
  obtain ⟨D, hD⟩ : ∃ D : DerJ, toC (D : Module.End ℝ J) = logF B (Uc q K) :=
    ⟨⟨(logF B (Uc q K)).toLinearMap, h1⟩, ContinuousLinearMap.ext fun _ => rfl⟩
  refine ⟨D, (h6 D).2 ?_, hD⟩
  have h2 : ∀ f ∈ stabPair q K, AdJ f D = D := fun f hf => by
    have h7 := logF_conj hB f (Uc q K)
    rw [Uc_commutes hf, mul_assoc, mul_inv_cancel, mul_one, ← hD] at h7
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    exact (DFunLike.congr_fun h7 x).symm
  have h4 : ∀ a : SU3, AdJ (act (1, a)) (AdJ g D) = AdJ g D := fun a => by
    have h8 := congrArg (AdJ g) (h2 _ ((h3 _).2 ⟨a, rfl⟩))
    rw [← AdJ_mul] at h8
    rw [← AdJ_mul, ← h8]
    congr 2; group
  obtain ⟨Z, hZ⟩ := fixed_by_H h4
  refine ⟨Z, ?_⟩
  rw [hZ, ← AdJ_mul, inv_mul_cancel]
  exact Subtype.ext (LinearMap.ext fun x => rfl)

/-- **Proposition 6.12**, the dimensions `52 = 8 + 8 + 36`. -/
theorem cenDer_finrank {q K : J} (h : IsGeneric q K) :
    Module.finrank ℝ (stabDer q K) = 8 ∧ Module.finrank ℝ (cenDer q K) = 8 := by
  refine ⟨(generic_pair_dims h).1, ?_⟩
  obtain ⟨g, -, -, -, -, -, h6⟩ := generic_pair_factors h
  have e : cenDer q K = (LinearMap.range hInc').map (AdJ g⁻¹).toLinearMap := by
    ext D
    rw [h6, Submodule.mem_map]
    exact ⟨fun ⟨Z, hZ⟩ => ⟨_, ⟨Z, rfl⟩, hZ.symm⟩,
      fun ⟨_, ⟨Z, hZ⟩, h⟩ => ⟨Z, by rw [hZ]; exact h.symm⟩⟩
  rw [e]
  exact (LinearEquiv.finrank_map_eq (AdJ g⁻¹) _).trans finrank_range_hInc'

/-! ### The fixed algebra of the stabilizer -/

/-- The fixed space of the stabilizer of a pair. -/
def fixStab (q K : J) : Submodule ℝ J where
  carrier := {x | ∀ f ∈ stabPair q K, f x = x}
  zero_mem' f _ := F4.map_zero f
  add_mem' {x y} h h' f hf := by rw [F4.map_add, h f hf, h' f hf]
  smul_mem' r x h f hf := by rw [F4.map_smul, h f hf]

/-- **Theorem 6.15**(1): for a generic pair the fixed space `B` of the stabilizer is a subalgebra
of dimension nine that contains `e`, `q` and `K`, and an automorphism of `J` maps it onto the
standard copy of `H₃(ℂ)`. -/
theorem fixStab_generic {q K : J} (h : IsGeneric q K) :
    (∃ g : F4, ∀ x, x ∈ fixStab q K ↔ g x ∈ HC) ∧ Module.finrank ℝ (fixStab q K) = 9 ∧
    1 ∈ fixStab q K ∧ q ∈ fixStab q K ∧ K ∈ fixStab q K ∧
    ∀ x ∈ fixStab q K, ∀ y ∈ fixStab q K, x * y ∈ fixStab q K := by
  obtain ⟨⟨g, -, -, h3⟩, -⟩ := generic_stabilizer h
  have h4 : ∀ x, x ∈ fixStab q K ↔ g x ∈ HC := fun x => by
    rw [mem_HC, mp_eq_zero_iff]
    constructor
    · intro hx a
      have := congrArg g (hx _ ((h3 _).2 ⟨a, rfl⟩))
      rwa [F4.mul_apply, F4.mul_apply, F4.apply_inv] at this
    · intro hx f hf
      obtain ⟨a, rfl⟩ := (h3 f).1 hf
      rw [F4.mul_apply, F4.mul_apply, hx, F4.inv_apply]
  refine ⟨⟨g, h4⟩, ?_, fun f _ => F4.map_one f, fun f hf => hf.1, fun f hf => hf.2,
    fun x hx y hy f hf => by rw [F4.map_mul, hx f hf, hy f hf]⟩
  have e : HC = (fixStab q K).map g.1.toLinearMap := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · intro hx
      exact ⟨g⁻¹ x, (h4 _).2 (by rwa [F4.apply_inv]), F4.apply_inv g x⟩
    · rintro ⟨y, hy, rfl⟩
      exact (h4 y).1 hy
  rw [← finrank_HC, e]
  exact (LinearEquiv.finrank_map_eq g.1 _).symm

end AlbertPairChannels
