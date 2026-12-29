/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Definition 2.2: the automorphism group `F₄ = Aut(J)` of the Albert algebra and the automorphisms
that the later files use.

An automorphism preserves the unit, the trace, the trace form, the adjoint and the determinant.
The explicit automorphisms are the cyclic shift `cyc` and the transposition `swap` of the frame,
the rotation `rot φ` in the coordinates 1, 2, and the multiplications of the three entries by a
unit octonion (`exists_mult`).
-/
import AlbertPairChannels.Identities

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-- The automorphism group of the Albert algebra, which the paper denotes by `F₄`. -/
def F4 : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x y, g (x * y) = g x * g y}
  mul_mem' {f g} hf hg x y := by
    change f (g (x * y)) = f (g x) * f (g y)
    rw [hg, hf]
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    change g.symm (x * y) = g.symm x * g.symm y
    rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

instance : CoeFun F4 fun _ => J → J := ⟨fun g => g.1⟩

lemma mem_F4 {g : J ≃ₗ[ℝ] J} : g ∈ F4 ↔ ∀ x y, g (x * y) = g x * g y := Iff.rfl

namespace F4

variable (g h : F4) (x y : J)

lemma map_mul : g (x * y) = g x * g y := g.2 x y
lemma map_add : g (x + y) = g x + g y := _root_.map_add g.1 x y
lemma map_sub : g (x - y) = g x - g y := _root_.map_sub g.1 x y
lemma map_neg : g (-x) = -g x := _root_.map_neg g.1 x
lemma map_zero : g 0 = 0 := _root_.map_zero g.1
lemma map_smul (r : ℝ) : g (r • x) = r • g x := _root_.map_smul g.1 r x
lemma map_sum {ι : Type*} (s : Finset ι) (f : ι → J) : g (∑ i ∈ s, f i) = ∑ i ∈ s, g (f i) :=
  _root_.map_sum g.1 f s
@[simp] lemma mul_apply : (g * h) x = g (h x) := rfl
@[simp] lemma one_apply : (1 : F4) x = x := rfl
@[simp] lemma inv_apply : g⁻¹ (g x) = x := g.1.symm_apply_apply x
@[simp] lemma apply_inv : g (g⁻¹ x) = x := g.1.apply_symm_apply x
lemma injective : Function.Injective g := g.1.injective

@[ext] lemma ext {g h : F4} (H : ∀ x, g x = h x) : g = h := Subtype.ext (LinearEquiv.ext H)

lemma map_one : g 1 = 1 := by
  have h : ∀ z, g 1 * z = z := fun z => by
    rw [← apply_inv g z, ← map_mul, one_mul]
  have := h 1
  rwa [mul_one] at this

/-- An automorphism as an element of the group of `RotationSeparation`. -/
def toAut : RotationSeparation.AutJ .O := ⟨g.1, g.2⟩

/-- An element of the group of `RotationSeparation` as an automorphism of `J`. -/
def ofAut (f : RotationSeparation.AutJ .O) : F4 := ⟨f.1, f.2⟩

/-- An automorphism preserves the trace. -/
theorem tr_map : tr (g x) = tr x := by
  have h := RotationSeparation.AutJ.tr_map (toAut g) x
  rw [RotationSeparation.tr_eq, RotationSeparation.tr_eq, Fin.sum_univ_three,
    Fin.sum_univ_three] at h
  exact h

/-- An automorphism preserves the trace form. -/
theorem inner_map : inner ℝ (g x) (g y) = inner ℝ x y := by
  rw [inner_eq, inner_eq, ← map_mul, tr_map]

lemma norm_map : ‖g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_map]

lemma inner_map_left : inner ℝ (g x) y = inner ℝ x (g⁻¹ y) := by
  rw [← inner_map g x, apply_inv]

lemma inner_map_right : inner ℝ x (g y) = inner ℝ (g⁻¹ x) y := by
  rw [← inner_map g _ y, apply_inv]

lemma sig_map : sig (g x) = sig x := by rw [sig, sig, tr_map, ← map_mul, tr_map]

lemma sharp_map : sharp (g x) = g (sharp x) := by
  rw [sharp_eq, sharp_eq, sig_map, tr_map, map_add, map_sub, map_smul, map_smul, map_mul, map_one]

/-- An automorphism preserves the determinant. -/
theorem nrm_map : nrm (g x) = nrm x := by
  rw [newton, newton, tr_map, ← map_mul, ← map_mul, tr_map, tr_map]

lemma cross_map : cross (g x) (g y) = g (cross x y) := by
  rw [cross, cross, map_sub, map_sub, ← map_add, sharp_map, sharp_map, sharp_map]

lemma dN_map (z : J) : dN (g x) (g y) (g z) = dN x y z := by rw [dN, dN, cross_map, inner_map]

lemma P_map : P (g x) (g y) = g (P x y) := by
  rw [P_apply, P_apply, map_sub, map_smul, map_mul, map_mul, map_mul, map_mul]

/-- An automorphism as a linear isometry for the trace form. -/
noncomputable def toLI : J ≃ₗᵢ[ℝ] J where
  toLinearEquiv := g.1
  norm_map' := norm_map g

@[simp] lemma toLI_apply : toLI g x = g x := rfl

end F4

/-- A linear map with a linear inverse that preserves squares is an automorphism. -/
noncomputable def F4.mk (f f' : J →ₗ[ℝ] J) (h1 : ∀ x, f (f' x) = x) (h2 : ∀ x, f' (f x) = x)
    (h : ∀ x y, f (x * y) = f x * f y) : F4 :=
  ⟨LinearEquiv.ofLinearMap f f' (LinearMap.ext h1) (LinearMap.ext h2), h⟩

/-! ### The permutations of the frame -/

/-- The cyclic shift of the diagonal and of the entries, as a linear map. -/
noncomputable def cycL (j : Fin 3) : J →ₗ[ℝ] J where
  toFun x := J.mk (fun k => x.dg (k + j)) (fun k => x.en (k + j))
  map_add' x y := J.ext (fun k => by simp) fun k => by simp
  map_smul' r x := J.ext (fun k => by simp) fun k => by simp

/-- The cyclic shift by `j`. -/
noncomputable def cyc (j : Fin 3) : F4 := F4.mk (cycL j) (cycL (-j))
  (fun x => J.ext (fun k => by simp [cycL]) fun k => by simp [cycL])
  (fun x => J.ext (fun k => by simp [cycL]) fun k => by simp [cycL])
  (fun x y => J.ext
    (fun k => by simp only [cycL, LinearMap.coe_mk, AddHom.coe_mk, dg_mk, en_mk, dg_mul,
      add_right_comm k _ j])
    fun k => by simp only [cycL, LinearMap.coe_mk, AddHom.coe_mk, dg_mk, en_mk, en_mul,
      add_right_comm k _ j])

@[simp] lemma dg_cyc (j : Fin 3) (x : J) (k : Fin 3) : (cyc j x).dg k = x.dg (k + j) :=
  congrFun (dg_mk _ _) k
@[simp] lemma en_cyc (j : Fin 3) (x : J) (k : Fin 3) : (cyc j x).en k = x.en (k + j) := en_mk _ _ k

/-- The exchange of the coordinates `1` and `2`, as a linear map. -/
noncomputable def swapL : J →ₗ[ℝ] J where
  toFun x := J.mk (fun k => x.dg (-k)) (fun k => star (x.en (-k)))
  map_add' x y := J.ext (fun k => by simp) fun k => by simp
  map_smul' r x := J.ext (fun k => by simp) fun k => by simp [oct_star_smul]

/-- The exchange of the coordinates `1` and `2`: the diagonal `(a₁, a₃, a₂)` and the entries
`(ā, c̄, b̄)`. -/
noncomputable def swap : F4 := F4.mk swapL swapL
  (fun x => J.ext (fun k => by simp [swapL]) fun k => by simp [swapL])
  (fun x => J.ext (fun k => by simp [swapL]) fun k => by simp [swapL])
  (fun x y => by
    have e1 : ∀ k : Fin 3, -(k + 1) = -k + 2 := by decide
    have e2 : ∀ k : Fin 3, -(k + 2) = -k + 1 := by decide
    have h : ∀ a b, inn (star a) (star b) = inn a b := fun a b => by
      rw [← re_mul_star, star_star, re_star_mul]
    refine J.ext (fun k => ?_) fun k => ?_
    · simp only [swapL, LinearMap.coe_mk, AddHom.coe_mk, dg_mk, en_mk, dg_mul, e1, e2, h]; ring
    · simp only [swapL, LinearMap.coe_mk, AddHom.coe_mk, dg_mk, en_mk, en_mul, e1, e2,
        oct_star_smul, star_add, star_mul, star_star]
      module)

@[simp] lemma dg_swap (x : J) (k : Fin 3) : (swap x).dg k = x.dg (-k) := congrFun (dg_mk _ _) k
@[simp] lemma en_swap (x : J) (k : Fin 3) : (swap x).en k = star (x.en (-k)) := en_mk _ _ k

/-! ### The rotation in the coordinates 1, 2 -/

lemma ofR_eq_smul (r : ℝ) : ofR r = r • (1 : Oct) := by rw [← ofR_one, ofR_smul, mul_one]

/-- The automorphism `x ↦ R x Rᵀ` for the rotation `R` by `φ` in the coordinates 1, 2. -/
noncomputable def rot (φ : ℝ) : F4 := F4.ofAut (refRot .O φ)

lemma mat_eq (x : J) : x.mat = !![ofR (x.dg 0), x.en 2, star (x.en 1);
    star (x.en 2), ofR (x.dg 1), x.en 0; x.en 1, star (x.en 0), ofR (x.dg 2)] := by
  conv_lhs => rw [← mk_eta x, mat_mk]

lemma rot_mat (φ : ℝ) (x : J) (i j : Fin 3) :
    (rot φ x).mat i j = ∑ b, ∑ a, (Rmat φ i a * Rmat φ j b) • x.mat a b :=
  rotR_apply _ _ i j

section rot

variable (φ : ℝ) (x : J)

lemma dg_eq_mat (x : J) (i : Fin 3) : x.dg i = (x.mat i i).re := rfl
lemma en_eq_mat (x : J) (i : Fin 3) : x.en i = x.mat (i + 1) (i + 2) := rfl

lemma dg_rot_zero : (rot φ x).dg 0 = Real.cos φ ^ 2 * x.dg 0 + Real.sin φ ^ 2 * x.dg 1 -
    2 * (Real.cos φ * Real.sin φ) * (x.en 2).re := by
  rw [dg_eq_mat, rot_mat, mat_eq]
  simp [Fin.sum_univ_three, Rmat]
  ring

lemma dg_rot_one : (rot φ x).dg 1 = Real.sin φ ^ 2 * x.dg 0 + Real.cos φ ^ 2 * x.dg 1 +
    2 * (Real.cos φ * Real.sin φ) * (x.en 2).re := by
  rw [dg_eq_mat, rot_mat, mat_eq]
  simp [Fin.sum_univ_three, Rmat]
  ring

lemma dg_rot_two : (rot φ x).dg 2 = x.dg 2 := by
  rw [dg_eq_mat, rot_mat, mat_eq]
  simp [Fin.sum_univ_three, Rmat]

lemma en_rot_zero : (rot φ x).en 0 =
    Real.cos φ • x.en 0 + Real.sin φ • star (x.en 1) := by
  rw [en_eq_mat, rot_mat, mat_eq]
  simp [Fin.sum_univ_three, Rmat, add_comm]

lemma en_rot_one : (rot φ x).en 1 =
    Real.cos φ • x.en 1 - Real.sin φ • star (x.en 0) := by
  rw [en_eq_mat, rot_mat, mat_eq]
  simp [Fin.sum_univ_three, Rmat, sub_eq_add_neg]

lemma en_rot_two : (rot φ x).en 2 = ofR (Real.cos φ * Real.sin φ * (x.dg 0 - x.dg 1)) +
    Real.cos φ ^ 2 • x.en 2 - Real.sin φ ^ 2 • star (x.en 2) := by
  rw [en_eq_mat, rot_mat, mat_eq]
  simp only [Fin.sum_univ_three, Rmat, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Fin.reduceAdd, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_smul, mul_zero, zero_mul, add_zero, ofR_smul]
  simp only [ofR_eq_smul]
  module

end rot

end AlbertPairChannels
