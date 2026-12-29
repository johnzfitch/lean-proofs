/-
"How many points can a rotation separate?", the Jordan algebras `J = H₃(K)` of `3 × 3` Hermitian
matrices over `K = ℂ, ℍ, 𝕆`, their automorphisms, and the trace of an automorphism on the trace-free
part `V` (Sections 1 and 8.1).

A Hermitian matrix is given by its three real diagonal entries and by the entries `(2,3)`,
`(3,1)`, `(1,2)`, each of them four complex numbers `(z₀ + z₁ j) + (z₂ + z₃ j) l`. The coordinate
`co (k, s)` is the number `z_s` of the entry opposite to `k`; these are the turning planes of
`Weights.lean`.
-/
import RotationSeparation.Octonion
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace RotationSeparation

open Quaternion Oct Finset

/-- `3 × 3` matrices of octonions. -/
abbrev M3O := Matrix (Fin 3) (Fin 3) Oct

/-- `H₃(K)`: the Hermitian matrices with entries in `K`. -/
noncomputable def H3 (K : Alg) : Submodule ℝ M3O where
  carrier := {x | x.conjTranspose = x ∧ ∀ i j, x i j ∈ K.sub}
  zero_mem' := ⟨by simp, fun _ _ => K.sub.zero_mem⟩
  add_mem' hx hy := ⟨by rw [Matrix.conjTranspose_add, hx.1, hy.1],
    fun i j => K.sub.add_mem (hx.2 i j) (hy.2 i j)⟩
  smul_mem' r x hx := ⟨by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun hx.1 i) j
    rw [Matrix.conjTranspose_apply] at h ⊢
    rw [Matrix.smul_apply, Matrix.smul_apply, ← h]
    ext1 <;> simp, fun i j => K.sub.smul_mem r (hx.2 i j)⟩

variable {K : Alg}

/-- The Jordan product `x ∘ y = (xy + yx) / 2`. -/
noncomputable def jmul (x y : M3O) : M3O := (1 / 2 : ℝ) • (x * y + y * x)

lemma jmul_comm (x y : M3O) : jmul x y = jmul y x := by rw [jmul, jmul, add_comm]

lemma jmul_self (x : M3O) : jmul x x = x * x := by
  rw [jmul, ← two_smul ℝ (x * x), smul_smul]; norm_num

lemma jmul_mem {x y : M3O} (hx : x ∈ H3 K) (hy : y ∈ H3 K) : jmul x y ∈ H3 K := by
  refine (H3 K).smul_mem _ ⟨?_, fun i j => ?_⟩
  · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hx.1, hy.1,
      add_comm]
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact K.sub.add_mem (K.sub.sum_mem fun l _ => K.mul_mem (hx.2 i l) (hy.2 l j))
      (K.sub.sum_mem fun l _ => K.mul_mem (hy.2 i l) (hx.2 l j))

/-! ### Coordinates -/

/-- A real number as an octonion. -/
noncomputable def ofR (r : ℝ) : Oct := Oct.mk (r : ℍ[ℝ]) 0

@[simp] lemma fst_ofR (r : ℝ) : (ofR r).fst = (r : ℍ[ℝ]) := rfl
@[simp] lemma snd_ofR (r : ℝ) : (ofR r).snd = 0 := rfl

/-- The octonion with the four complex coordinates `z₀, z₁, z₂, z₃`. -/
noncomputable def oct (z : Fin 4 → ℂ) : Oct :=
  Oct.mk ⟨(z 0).re, (z 0).im, (z 1).re, (z 1).im⟩ ⟨(z 2).re, (z 2).im, (z 3).re, (z 3).im⟩

/-- The complex coordinates of an octonion. -/
noncomputable def cpt : Fin 4 → Oct → ℂ
  | 0 => fun x => ⟨x.fst.re, x.fst.imI⟩
  | 1 => fun x => ⟨x.fst.imJ, x.fst.imK⟩
  | 2 => fun x => ⟨x.snd.re, x.snd.imI⟩
  | 3 => fun x => ⟨x.snd.imJ, x.snd.imK⟩

lemma cpt_oct (s : Fin 4) (z : Fin 4 → ℂ) : cpt s (oct z) = z s := by fin_cases s <;> rfl

lemma oct_cpt (x : Oct) : oct (fun s => cpt s x) = x := rfl

lemma cpt_add (s : Fin 4) (x y : Oct) : cpt s (x + y) = cpt s x + cpt s y := by
  fin_cases s <;> rfl

lemma cpt_smul (s : Fin 4) (r : ℝ) (x : Oct) : cpt s (r • x) = r • cpt s x := by
  fin_cases s <;> (refine Complex.ext ?_ ?_ <;> simp [cpt])

lemma oct_zero : oct (fun _ => 0) = 0 := rfl

/-- The matrix with the diagonal `d` and the entries `o 0, o 1, o 2` at `(2,3), (3,1), (1,2)`. -/
noncomputable def lit (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : M3O :=
  !![ofR (d 0), o 2, star (o 1); star (o 2), ofR (d 1), o 0; o 1, star (o 0), ofR (d 2)]

/-- The diagonal of a matrix. -/
def dg (x : M3O) (i : Fin 3) : ℝ := (x i i).re

/-- The complex coordinate of `x` that belongs to the plane `w`. -/
noncomputable def co (w : Pl) (x : M3O) : ℂ := cpt w.2 (x (w.1 + 1) (w.1 + 2))

/-- The matrix with given coordinates. -/
noncomputable def bld (d : Fin 3 → ℝ) (z : Pl → ℂ) : M3O := lit d fun k => oct fun s => z (k, s)

lemma star_eq_self {x : Oct} (h : star x = x) : x = ofR x.re := by
  have h1 := congrArg Oct.fst h
  have h2 := congrArg Oct.snd h
  rw [fst_star] at h1
  rw [snd_star] at h2
  ext1
  · exact Quaternion.star_eq_self.1 h1
  · rw [snd_ofR]
    have h3 : (2 : ℝ) • x.snd = 0 := by rw [two_smul]; nth_rw 1 [← h2]; simp
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

lemma lit_eq {x : M3O} (hx : x.conjTranspose = x) :
    lit (dg x) (fun k => x (k + 1) (k + 2)) = x := by
  have h : ∀ i j, star (x j i) = x i j := fun i j => congrFun (congrFun hx i) j
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (star_eq_self (h 0 0)).symm
  · rfl
  · exact h 0 2
  · exact h 1 0
  · exact (star_eq_self (h 1 1)).symm
  · rfl
  · rfl
  · exact h 2 1
  · exact (star_eq_self (h 2 2)).symm

lemma bld_eq {x : M3O} (hx : x.conjTranspose = x) : bld (dg x) (fun w => co w x) = x := by
  conv_rhs => rw [← lit_eq hx]
  rfl

lemma star_ofR (r : ℝ) : star (ofR r) = ofR r := by ext1 <;> simp

lemma lit_herm (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : (lit d o).conjTranspose = lit d o := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [lit, Matrix.conjTranspose_apply, star_ofR]

lemma dg_lit (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : dg (lit d o) = d := by
  funext i; fin_cases i <;> simp [dg, lit]

lemma dg_bld (d : Fin 3 → ℝ) (z : Pl → ℂ) : dg (bld d z) = d := dg_lit _ _

lemma lit_entry (d : Fin 3 → ℝ) (o : Fin 3 → Oct) (k : Fin 3) : lit d o (k + 1) (k + 2) = o k := by
  fin_cases k <;> rfl

lemma co_bld (d : Fin 3 → ℝ) (z : Pl → ℂ) (w : Pl) : co w (bld d z) = z w := by
  rw [co, bld, lit_entry, cpt_oct]

lemma ofR_mem (K : Alg) (r : ℝ) : ofR r ∈ K.sub := by
  have : ofR r = r • (1 : Oct) := by
    ext1
    · simp only [fst_ofR, fst_smul, fst_one]; ext <;> simp
    · simp
  rw [this]; exact K.sub.smul_mem r K.one_mem

lemma cpt_eq_zero {x : Oct} (hx : x ∈ K.sub) {s : Fin 4} (hs : ¬ s.val < K.h) : cpt s x = 0 := by
  cases K with
  | C =>
    obtain ⟨h1, h2, h3⟩ := mem_sub_C.1 hx
    fin_cases s
    · exact absurd (by decide) hs
    · exact Complex.ext h2 h3
    · simp [cpt, h1]; rfl
    · simp [cpt, h1]; rfl
  | H =>
    have h1 := mem_sub_H.1 hx
    fin_cases s
    · exact absurd (by decide) hs
    · exact absurd (by decide) hs
    · simp [cpt, h1]; rfl
    · simp [cpt, h1]; rfl
  | O => exact absurd s.isLt hs

lemma oct_mem {z : Fin 4 → ℂ} (h : ∀ s : Fin 4, ¬ s.val < K.h → z s = 0) : oct z ∈ K.sub := by
  cases K with
  | C =>
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    rw [mem_sub_C]
    simp only [oct, h1, h2, h3, snd_mk, fst_mk, Complex.zero_re, Complex.zero_im, and_true]
    rfl
  | H =>
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    rw [mem_sub_H]
    simp only [oct, h2, h3, snd_mk, Complex.zero_re, Complex.zero_im]
    rfl
  | O => trivial

lemma mem_planes {w : Pl} : w ∈ planes K ↔ w.2.val < K.h := by simp [planes]

/-- An element of `H₃(K)` has the coordinate `0` in every plane that is not one of `K`. -/
lemma co_eq_zero {x : M3O} (hx : x ∈ H3 K) {w : Pl} (hw : w ∉ planes K) : co w x = 0 :=
  cpt_eq_zero (hx.2 _ _) fun h => hw (mem_planes.2 h)

lemma bld_mem {d : Fin 3 → ℝ} {z : Pl → ℂ} (h : ∀ w ∉ planes K, z w = 0) : bld d z ∈ H3 K := by
  have ho : ∀ k, oct (fun s => z (k, s)) ∈ K.sub := fun k =>
    oct_mem fun s hs => h (k, s) fun hm => hs (mem_planes.1 hm)
  refine ⟨lit_herm _ _, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact ofR_mem K _
  · exact ho 2
  · exact K.star_mem (ho 1)
  · exact K.star_mem (ho 2)
  · exact ofR_mem K _
  · exact ho 0
  · exact ho 1
  · exact K.star_mem (ho 0)
  · exact ofR_mem K _

/-- Extension of coordinates by `0`. -/
def ext0 (z : planes K → ℂ) (w : Pl) : ℂ := if h : w ∈ planes K then z ⟨w, h⟩ else 0

lemma co_add (w : Pl) (x y : M3O) : co w (x + y) = co w x + co w y := cpt_add _ _ _
lemma co_smul (w : Pl) (r : ℝ) (x : M3O) : co w (r • x) = r • co w x := cpt_smul _ _ _
lemma dg_add (x y : M3O) (i : Fin 3) : dg (x + y) i = dg x i + dg y i := by simp [dg]
lemma dg_smul (r : ℝ) (x : M3O) (i : Fin 3) : dg (r • x) i = r * dg x i := by simp [dg]

/-- `H₃(K)` in coordinates: a real vector space of dimension `3 + 3 d`. -/
noncomputable def coordEquiv (K : Alg) : H3 K ≃ₗ[ℝ] (Fin 3 → ℝ) × (planes K → ℂ) where
  toFun x := (dg x.1, fun w => co w.1 x.1)
  map_add' x y := Prod.ext (funext fun i => dg_add _ _ _) (funext fun w => co_add _ _ _)
  map_smul' r x := Prod.ext (funext fun i => dg_smul _ _ _) (funext fun w => co_smul _ _ _)
  invFun p := ⟨bld p.1 (ext0 p.2), bld_mem fun w hw => dite_eq_right hw⟩
  left_inv x := by
    refine Subtype.ext ?_
    conv_rhs => rw [← bld_eq x.2.1]
    refine congrArg (bld (dg x.1)) (funext fun w => ?_)
    unfold ext0
    split
    · rfl
    · rename_i h; exact (co_eq_zero x.2 h).symm
  right_inv p := by
    refine Prod.ext (dg_bld _ _) (funext fun w => ?_)
    change co w.1 (bld p.1 (ext0 p.2)) = _
    rw [co_bld]
    exact dite_eq_left w.2

/-- The element of `H₃(K)` with given coordinates. -/
noncomputable def elt (d : Fin 3 → ℝ) (z : Pl → ℂ) (h : ∀ w ∉ planes K, z w = 0) : H3 K :=
  ⟨bld d z, bld_mem h⟩

/-- The diagonal matrix unit `E_ii`. -/
noncomputable def unitD (K : Alg) (i : Fin 3) : H3 K := elt (Pi.single i 1) 0 fun _ _ => rfl

/-- The element with the coordinate `ζ` in the plane `w` and `0` elsewhere. -/
noncomputable def unitP (w : planes K) (ζ : ℂ) : H3 K :=
  elt 0 (Pi.single w.1 ζ) fun _ hv => Pi.single_eq_of_ne (fun h => hv (by rw [h]; exact w.2)) _

lemma ext0_single (w : planes K) (ζ : ℂ) : ext0 (Pi.single w ζ) = Pi.single w.1 ζ := by
  funext v
  unfold ext0
  split
  · rename_i h
    by_cases hv : v = w.1
    · subst hv; simp
    · rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne fun h' => hv (congrArg Subtype.val h')]
  · rename_i h
    rw [Pi.single_eq_of_ne]; intro h'; exact h (by rw [h']; exact w.2)

lemma coordEquiv_symm_inl (i : Fin 3) :
    (coordEquiv K).symm (Pi.single i 1, 0) = unitD K i := by
  refine Subtype.ext (congrArg (bld _) (funext fun w => ?_))
  unfold ext0; split <;> rfl

lemma coordEquiv_symm_inr (w : planes K) (ζ : ℂ) :
    (coordEquiv K).symm (0, Pi.single w ζ) = unitP w ζ :=
  Subtype.ext (congrArg (bld _) (ext0_single w ζ))

/-- The trace of an operator on `H₃(K)` in coordinates. -/
lemma trace_eq_coords (f : H3 K →ₗ[ℝ] H3 K) :
    LinearMap.trace ℝ (H3 K) f = ∑ i, dg (f (unitD K i)).1 i +
      ∑ w : planes K, ((co w.1 (f (unitP w 1)).1).re + (co w.1 (f (unitP w Complex.I)).1).im) := by
  set b := ((Pi.basisFun ℝ (Fin 3)).prod (Pi.basis fun _ : planes K => Complex.basisOneI)).map
    (coordEquiv K).symm with hb
  rw [LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  have hrepr : ∀ x, b.repr x = ((Pi.basisFun ℝ (Fin 3)).prod
      (Pi.basis fun _ : planes K => Complex.basisOneI)).repr (coordEquiv K x) := fun x => by
    rw [hb, Module.Basis.map_repr]; rfl
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr]
    have h1 : b (Sum.inl i) = unitD K i := by
      rw [hb, Module.Basis.map_apply, ← coordEquiv_symm_inl]
      refine congrArg _ (Prod.ext ?_ (Module.Basis.prod_apply_inl_snd _ _ _))
      rw [Module.Basis.prod_apply_inl_fst, Pi.basisFun_apply]
    rw [h1, Module.Basis.prod_repr_inl, Pi.basisFun_repr]; rfl
  · refine sum_congr rfl fun w _ => ?_
    have h1 : ∀ s : Fin 2, b (Sum.inr ⟨w, s⟩) = unitP w (Complex.basisOneI s) := fun s => by
      rw [hb, Module.Basis.map_apply, ← coordEquiv_symm_inr]
      refine congrArg _ (Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _) ?_)
      rw [Module.Basis.prod_apply_inr_snd, Pi.basis_apply]
    rw [Fin.sum_univ_two]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, h1, Module.Basis.prod_repr_inr,
      Pi.basis_repr, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rfl

end RotationSeparation
