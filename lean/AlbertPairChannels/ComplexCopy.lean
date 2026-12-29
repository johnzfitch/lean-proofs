/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: a copy of `H₃(ℂ)` in the Albert algebra, its orthogonal complement `M₃(ℂ)`, and the
action of `SU(3) × SU(3)`.

The octonions are written as `ℂ ⊕ ℂ³` with the product
`(z, v)(w, u) = (z w - ⟨v, u⟩, z u + w̄ v + conj(v × u))`. Entry by entry this gives
`J = H₃(ℂ) ⊕ M₃(ℂ)`: the hermitian matrix `y` is embedded by `phi`, and the rows of the matrix `m`
are the parts in `ℂ³` of the three entries of `psi m`. In these coordinates the square of an
element, the operators `L` and `P` of the elements of `H₃(ℂ)`, and the action
`(W, h) : y ↦ W y W*, m ↦ conj(W) m h*` of `SU(3) × SU(3)` by automorphisms are formulas for
complex matrices. In this action the first factor is the group `H'` of Proposition 6.12 and the
second factor the group `H`. In display (6.1) of the paper the parts in `ℂ³` are the columns of `m`,
so the matrix `m` of the paper is the transpose of the one here.
-/
import AlbertPairChannels.Quadratic
import AlbertPairChannels.Automorphisms
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

/-! ### The octonions as `ℂ ⊕ ℂ³` -/

/-- The complex `3 × 3` matrices. -/
abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- The octonion with the coordinates `(z, v)` in `ℂ ⊕ ℂ³`. -/
def oc (z : ℂ) (v : Fin 3 → ℂ) : Oct :=
  Oct.mk ⟨z.re, z.im, (v 0).re, (v 0).im⟩ ⟨(v 1).re, (v 1).im, (v 2).re, -(v 2).im⟩

/-- The coordinate in `ℂ`. -/
def ocz (a : Oct) : ℂ := ⟨a.fst.re, a.fst.imI⟩

/-- The coordinates in `ℂ³`. -/
def ocv (a : Oct) : Fin 3 → ℂ :=
  ![⟨a.fst.imJ, a.fst.imK⟩, ⟨a.snd.re, a.snd.imI⟩, ⟨a.snd.imJ, -a.snd.imK⟩]

@[simp] lemma ocz_oc (z : ℂ) (v : Fin 3 → ℂ) : ocz (oc z v) = z := rfl

@[simp] lemma ocv_oc (z : ℂ) (v : Fin 3 → ℂ) : ocv (oc z v) = v := by
  funext i; fin_cases i <;> simp [ocv, oc]

@[simp] lemma oc_eta (a : Oct) : oc (ocz a) (ocv a) = a := by
  ext1 <;> ext <;> simp [oc, ocz, ocv]

lemma ocz_add (a b : Oct) : ocz (a + b) = ocz a + ocz b := rfl
lemma ocz_smul (r : ℝ) (a : Oct) : ocz (r • a) = r • ocz a := by
  apply Complex.ext <;> simp [ocz]
lemma ocv_add (a b : Oct) : ocv (a + b) = ocv a + ocv b := by
  funext i; fin_cases i <;> apply Complex.ext <;> simp [ocv]; ring
lemma ocv_smul (r : ℝ) (a : Oct) : ocv (r • a) = r • ocv a := by
  funext i; fin_cases i <;> apply Complex.ext <;> simp [ocv]

lemma oc_add (z w : ℂ) (v u : Fin 3 → ℂ) : oc z v + oc w u = oc (z + w) (v + u) := by
  ext1 <;> ext <;> simp [oc]; ring

lemma oc_smul (r : ℝ) (z : ℂ) (v : Fin 3 → ℂ) : r • oc z v = oc (r • z) (r • v) := by
  ext1 <;> ext <;> simp [oc]

lemma oc_neg (z : ℂ) (v : Fin 3 → ℂ) : -oc z v = oc (-z) (-v) := by
  ext1 <;> ext <;> simp [oc]

lemma oc_sub (z w : ℂ) (v u : Fin 3 → ℂ) : oc z v - oc w u = oc (z - w) (v - u) := by
  rw [sub_eq_add_neg, oc_neg, oc_add, ← sub_eq_add_neg, ← sub_eq_add_neg]

lemma oc_zero : oc 0 0 = 0 := by
  ext1 <;> ext <;> simp [oc]

lemma star_oc (z : ℂ) (v : Fin 3 → ℂ) : star (oc z v) = oc (conj z) (-v) := by
  ext1 <;> ext <;> simp [oc]

/-- The product of the octonions in the coordinates of `ℂ ⊕ ℂ³`. -/
lemma oc_mul (z w : ℂ) (v u : Fin 3 → ℂ) : oc z v * oc w u =
    oc (z * w - ∑ i, v i * conj (u i)) (fun i => z * u i + conj w * v i +
      conj (v (i + 1) * u (i + 2) - v (i + 2) * u (i + 1))) := by
  ext1 <;> ext <;> simp [oc, Fin.sum_univ_three] <;> ring

lemma inn_oc (z w : ℂ) (v u : Fin 3 → ℂ) :
    inn (oc z v) (oc w u) = (z * conj w + ∑ i, v i * conj (u i)).re := by
  rw [← re_mul_star, star_oc, oc_mul]
  simp [oc, Fin.sum_univ_three]; ring

/-! ### The decomposition `J = H₃(ℂ) ⊕ M₃(ℂ)` -/

/-- The copy of `H₃(ℂ)`: the element of `J` with the entries of the hermitian matrix `y`. -/
noncomputable def phi : M3 →ₗ[ℝ] J where
  toFun y := J.mk (fun k => (y k k).re) fun k => oc (y (k + 1) (k + 2)) 0
  map_add' x y := J.ext (fun k => by simp) fun k => by simp [oc_add]
  map_smul' r y := J.ext (fun k => by simp) fun k => by simp [oc_smul]

/-- The complement `M₃(ℂ)`: the element of `J` whose three entries have the rows of `m` as their
parts in `ℂ³`. -/
noncomputable def psi : M3 →ₗ[ℝ] J where
  toFun m := J.mk 0 fun k => oc 0 (m k)
  map_add' x y := J.ext (fun k => by simp) fun k => by simp [oc_add]; rfl
  map_smul' r y := J.ext (fun k => by simp) fun k => by simp [oc_smul]; rfl

@[simp] lemma dg_phi (y : M3) (k : Fin 3) : (phi y).dg k = (y k k).re := congrFun (dg_mk _ _) k
@[simp] lemma en_phi (y : M3) (k : Fin 3) : (phi y).en k = oc (y (k + 1) (k + 2)) 0 := en_mk _ _ k
@[simp] lemma dg_psi (m : M3) (k : Fin 3) : (psi m).dg k = 0 := congrFun (dg_mk _ _) k
@[simp] lemma en_psi (m : M3) (k : Fin 3) : (psi m).en k = oc 0 (m k) := en_mk _ _ k

/-- The hermitian matrix of an element of `J`. -/
noncomputable def yp : J →ₗ[ℝ] M3 where
  toFun x := !![(x.dg 0 : ℂ), ocz (x.en 2), conj (ocz (x.en 1));
    conj (ocz (x.en 2)), (x.dg 1 : ℂ), ocz (x.en 0);
    ocz (x.en 1), conj (ocz (x.en 0)), (x.dg 2 : ℂ)]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ocz_add]
  map_smul' r x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ocz_smul]

/-- The part of an element of `J` in `M₃(ℂ)`. -/
noncomputable def mp : J →ₗ[ℝ] M3 where
  toFun x := fun k => ocv (x.en k)
  map_add' x y := funext fun k => by rw [J.en_add, ocv_add]; rfl
  map_smul' r x := funext fun k => by rw [J.en_smul, ocv_smul]; rfl

lemma mp_apply (x : J) (k : Fin 3) : mp x k = ocv (x.en k) := rfl

lemma yp_herm (x : J) : (yp x).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yp]

lemma phi_add_psi (x : J) : phi (yp x) + psi (mp x) = x := by
  refine J.ext (fun k => ?_) fun k => ?_
  · fin_cases k <;> simp [yp]
  · rw [J.en_add, en_phi, en_psi, oc_add, zero_add, add_zero, mp_apply]
    conv_rhs => rw [← oc_eta (x.en k)]
    congr 1
    fin_cases k <;> simp [yp]

lemma herm_apply {y : M3} (hy : y.IsHermitian) (i j : Fin 3) : conj (y i j) = y j i := hy.apply j i

lemma herm_diag {y : M3} (hy : y.IsHermitian) (i : Fin 3) : ((y i i).re : ℂ) = y i i :=
  Complex.conj_eq_iff_re.1 (herm_apply hy i i)

lemma yp_phi {y : M3} (hy : y.IsHermitian) : yp (phi y) = y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yp, herm_diag hy, herm_apply hy]

lemma mp_phi (y : M3) : mp (phi y) = 0 := by ext i j; simp [mp_apply]
lemma yp_psi (m : M3) : yp (psi m) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [yp]
lemma mp_psi (m : M3) : mp (psi m) = m := by ext i j; simp [mp_apply]

lemma phi_injective {y y' : M3} (hy : y.IsHermitian) (hy' : y'.IsHermitian) (h : phi y = phi y') :
    y = y' := by rw [← yp_phi hy, h, yp_phi hy']

lemma psi_injective : Function.Injective psi := fun m m' h => by rw [← mp_psi m, h, mp_psi]

/-! ### The product -/

lemma herm_eq {y : M3} (hy : y.IsHermitian) : ∃ (a b c : ℝ) (u v w : ℂ),
    y = !![(a : ℂ), u, conj v; conj u, (b : ℂ), w; v, conj w, (c : ℂ)] := by
  refine ⟨(y 0 0).re, (y 1 1).re, (y 2 2).re, y 0 1, y 2 0, y 1 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm_diag hy, herm_apply hy]

/-- The product of two elements of `H₃(ℂ)` is the product `(y y' + y' y) / 2` of matrices. -/
theorem phi_mul {y y' : M3} (hy : y.IsHermitian) (hy' : y'.IsHermitian) :
    phi y * phi y' = phi ((1 / 2 : ℝ) • (y * y' + y' * y)) := by
  obtain ⟨a, b, c, u, v, w, rfl⟩ := herm_eq hy
  obtain ⟨a', b', c', u', v', w', rfl⟩ := herm_eq hy'
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_mul]
    simp only [dg_phi, en_phi, inn_oc]
    fin_cases k <;> simp <;> ring
  · rw [en_mul]
    simp only [dg_phi, en_phi, oc_mul, star_oc, oc_smul, oc_add]
    congr 1
    · fin_cases k <;> simp <;> ring
    · funext i; simp

/-- The product of an element of `H₃(ℂ)` and an element of the complement. -/
theorem phi_mul_psi {y : M3} (hy : y.IsHermitian) (m : M3) :
    phi y * psi m = psi ((1 / 2 : ℝ) • ((y.trace • (1 : M3) - yᵀ) * m)) := by
  obtain ⟨a, b, c, u, v, w, rfl⟩ := herm_eq hy
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_mul]
    simp [inn_oc]
  · rw [en_mul]
    simp only [dg_phi, en_phi, dg_psi, en_psi, oc_mul, star_oc, oc_smul, oc_add]
    congr 1
    · simp
    · funext i
      fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace, Matrix.one_apply]
        <;> ring

/-- The square of an element of the complement. -/
theorem psi_sq (m : M3) : psi m * psi m =
    phi ((m * mᴴ).trace • (1 : M3) - (m * mᴴ)ᵀ) - psi ((adjugate m)ᵀ.map conj) := by
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_mul]
    simp only [dg_psi, en_psi, inn_oc, J.dg_sub, dg_phi]
    fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace] <;> ring
  · rw [en_mul]
    simp only [dg_psi, en_psi, oc_mul, star_oc, oc_smul, oc_add, J.en_sub, en_phi, oc_sub]
    congr 1
    · fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace] <;> ring
    · funext i
      rw [Matrix.adjugate_fin_three]
      fin_cases k <;> fin_cases i <;> simp <;> ring

lemma herm_mul_conjTranspose (m : M3) : (m * mᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

lemma herm_one : (1 : M3).IsHermitian := Matrix.isHermitian_one

lemma herm_rsmul (r : ℝ) {y : M3} (hy : y.IsHermitian) : (r • y).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, hy.eq, star_trivial]

lemma herm_trace {y : M3} (hy : y.IsHermitian) : ∃ r : ℝ, y.trace = r :=
  ⟨y.trace.re, (Complex.conj_eq_iff_re.1 (by
    have h := congrArg Matrix.trace hy.eq
    rwa [trace_conjTranspose] at h)).symm⟩

lemma herm_trace_smul {y z : M3} (hy : y.IsHermitian) (hz : z.IsHermitian) :
    (y.trace • z).IsHermitian := by
  obtain ⟨r, hr⟩ := herm_trace hy
  rw [hr]; exact herm_rsmul r hz

/-- The part in `H₃(ℂ)` of the square of `phi y + psi m`. -/
noncomputable def sqY (y m : M3) : M3 := y * y + ((m * mᴴ).trace • (1 : M3) - (m * mᴴ)ᵀ)

/-- The part in `M₃(ℂ)` of the square of `phi y + psi m`. -/
noncomputable def sqM (y m : M3) : M3 := (y.trace • (1 : M3) - yᵀ) * m - (adjugate m)ᵀ.map conj

/-- The square of an element of `J` in the coordinates of `H₃(ℂ) ⊕ M₃(ℂ)`. -/
theorem sq_eq {y : M3} (hy : y.IsHermitian) (m : M3) :
    (phi y + psi m) * (phi y + psi m) = phi (sqY y m) + psi (sqM y m) := by
  have h1 : (1 / 2 : ℝ) • (y * y + y * y) = y * y := by module
  rw [add_mul, mul_add, mul_add, mul_comm (psi m) (phi y), phi_mul hy hy, h1, phi_mul_psi hy,
    psi_sq, sqY, sqM]
  simp only [map_add, map_sub, map_smul]
  module

/-! ### The action of `SU(3) × SU(3)` -/

/-- The group `SU(3)`. -/
abbrev SU3 : Type := Matrix.specialUnitaryGroup (Fin 3) ℂ

lemma SU3.mul_star (W : SU3) : (W : M3) * (W : M3)ᴴ = 1 := (mem_unitaryGroup_iff.1 W.2.1 :)
lemma SU3.star_mul (W : SU3) : (W : M3)ᴴ * (W : M3) = 1 := (mem_unitaryGroup_iff'.1 W.2.1 :)
lemma SU3.det_eq (W : SU3) : (W : M3).det = 1 := (mem_specialUnitaryGroup_iff.1 W.2).2

lemma SU3.adjugate_eq (W : SU3) : adjugate (W : M3) = (W : M3)ᴴ := by
  have h : (W : M3)ᴴ * ((W : M3) * adjugate (W : M3)) = (W : M3)ᴴ := by
    rw [mul_adjugate, W.det_eq, one_smul, mul_one]
  rwa [← mul_assoc, W.star_mul, one_mul] at h

/-- The entrywise conjugate of a matrix. -/
def cj (m : M3) : M3 := m.map conj

lemma cj_mul (a b : M3) : cj (a * b) = cj a * cj b := Matrix.map_mul
lemma cj_cj (a : M3) : cj (cj a) = a := by ext i j; simp [cj]
lemma cj_one : cj 1 = 1 := by ext i j; by_cases h : i = j <;> simp [cj, Matrix.one_apply, h]
lemma transpose_cj (a : M3) : (cj a)ᵀ = aᴴ := rfl
lemma cj_transpose (a : M3) : cj aᵀ = aᴴ := rfl
lemma transpose_star (a : M3) : aᴴᵀ = cj a := rfl
lemma cj_add (a b : M3) : cj (a + b) = cj a + cj b := by ext i j; simp [cj]
lemma cj_smul (r : ℂ) (a : M3) : cj (r • a) = conj r • cj a := by ext i j; simp [cj]
lemma cj_rsmul (r : ℝ) (a : M3) : cj (r • a) = r • cj a := by ext i j; simp [cj]
lemma cj_conjTranspose (a : M3) : cj aᴴ = aᵀ := by ext i j; simp [cj]
lemma conjTranspose_cj (a : M3) : (cj a)ᴴ = aᵀ := by ext i j; simp [cj]
lemma cj_herm {y : M3} (hy : y.IsHermitian) : cj y = yᵀ := by
  ext i j; simp [cj, herm_apply hy]
lemma cj_adjugate (a : M3) : cj (adjugate a) = adjugate (cj a) := by
  rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp [cj]

lemma SU3.cj_mul_transpose (W : SU3) : cj (W : M3) * (W : M3)ᵀ = 1 := by
  rw [← cj_conjTranspose, ← cj_mul, W.mul_star, cj_one]
lemma SU3.transpose_mul_cj (W : SU3) : (W : M3)ᵀ * cj (W : M3) = 1 := by
  rw [← cj_conjTranspose, ← cj_mul, W.star_mul, cj_one]

/-- The action of `(W, h)`: `y ↦ W y W*` on `H₃(ℂ)` and `m ↦ conj(W) m h*` on `M₃(ℂ)`. -/
noncomputable def actL (W h : M3) : J →ₗ[ℝ] J where
  toFun x := phi (W * yp x * Wᴴ) + psi (cj W * mp x * hᴴ)
  map_add' x y := by
    simp only [map_add, mul_add, add_mul]; abel
  map_smul' r x := by
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply]

lemma actL_apply (W h : M3) (x : J) :
    actL W h x = phi (W * yp x * Wᴴ) + psi (cj W * mp x * hᴴ) := rfl

lemma herm_conj (W : M3) {y : M3} (hy : y.IsHermitian) : (W * y * Wᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hy.eq,
    mul_assoc]

lemma yp_add_psi {y : M3} (hy : y.IsHermitian) (m : M3) : yp (phi y + psi m) = y := by
  rw [map_add, yp_phi hy, yp_psi, add_zero]
lemma mp_add_psi (y m : M3) : mp (phi y + psi m) = m := by
  rw [map_add, mp_phi, mp_psi, zero_add]

lemma actL_coord {W h y : M3} (hy : y.IsHermitian) (m : M3) :
    actL W h (phi y + psi m) = phi (W * y * Wᴴ) + psi (cj W * m * hᴴ) := by
  rw [actL_apply, yp_add_psi hy, mp_add_psi]

lemma actL_mul (W h W' h' : M3) (x : J) : actL W h (actL W' h' x) = actL (W * W') (h * h') x := by
  rw [actL_apply W', actL_coord (herm_conj W' (yp_herm x)), actL_apply, cj_mul,
    conjTranspose_mul, conjTranspose_mul]
  simp only [mul_assoc]

lemma actL_one (x : J) : actL 1 1 x = x := by
  rw [actL_apply, cj_one, conjTranspose_one, one_mul, one_mul, mul_one, mul_one, phi_add_psi]

/-- The action is compatible with squares. -/
lemma actL_sq (W h : SU3) (x : J) :
    actL W h (x * x) = actL W h x * actL W h x := by
  have hy := yp_herm x
  obtain ⟨y, hy'⟩ : ∃ y, y = yp x := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = mp x := ⟨_, rfl⟩
  have hx : x = phi y + psi m := by rw [hy', hm, phi_add_psi]
  rw [← hy'] at hy
  have hs : (sqY y m).IsHermitian := by
    rw [sqY]
    have h1 : (y * y).IsHermitian := by
      have := herm_mul_conjTranspose y
      rwa [hy.eq] at this
    exact h1.add ((herm_trace_smul (herm_mul_conjTranspose m) herm_one).sub
      (herm_mul_conjTranspose m).transpose)
  rw [hx, sq_eq hy, actL_coord hs, actL_coord hy, sq_eq (herm_conj _ hy)]
  have e1 : cj (W : M3) * m * (h : M3)ᴴ * (cj (W : M3) * m * (h : M3)ᴴ)ᴴ =
      cj (W : M3) * (m * mᴴ) * (W : M3)ᵀ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_cj]
    calc _ = cj (W : M3) * m * ((h : M3)ᴴ * (h : M3)) * (mᴴ * (W : M3)ᵀ) := by
          simp only [mul_assoc]
      _ = _ := by rw [h.star_mul, mul_one]; simp only [mul_assoc]
  have e2 : (cj (W : M3) * (m * mᴴ) * (W : M3)ᵀ).trace = (m * mᴴ).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, W.transpose_mul_cj, one_mul]
  have e3 : ((W : M3) * y * (W : M3)ᴴ).trace = y.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, W.star_mul, one_mul]
  congr 2
  · rw [sqY, sqY, e1, e2, mul_add, add_mul, mul_sub, sub_mul]
    congr 1
    · calc _ = (W : M3) * y * ((W : M3)ᴴ * (W : M3)) * (y * (W : M3)ᴴ) := by
            rw [W.star_mul, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    · congr 1
      · rw [mul_smul_comm, smul_mul_assoc, mul_one, W.mul_star]
      · rw [transpose_mul, transpose_mul, transpose_transpose, transpose_mul (cj (W : M3)),
          transpose_cj, transpose_mul]
        simp only [mul_assoc]
  · rw [sqM, sqM, e3, mul_sub, sub_mul]
    congr 1
    · rw [transpose_mul, transpose_mul, transpose_star, sub_mul, sub_mul, mul_sub, sub_mul]
      congr 1
      · simp only [smul_mul_assoc, mul_smul_comm, one_mul]
      · calc _ = cj (W : M3) * yᵀ * m * (h : M3)ᴴ := by simp only [mul_assoc]
          _ = cj (W : M3) * yᵀ * ((W : M3)ᵀ * cj (W : M3)) * m * (h : M3)ᴴ := by
            rw [W.transpose_mul_cj, mul_one]
          _ = _ := by simp only [mul_assoc]
    · change _ = cj (adjugate _)ᵀ
      have e4 : (adjugate m)ᵀ.map conj = cj (adjugate m)ᵀ := rfl
      have e5 : adjugate (cj (W : M3)) = (W : M3)ᵀ := by
        rw [← cj_adjugate, W.adjugate_eq, cj_conjTranspose]
      have e6 : adjugate (h : M3)ᴴ = (h : M3) := by
        rw [← adjugate_conjTranspose, h.adjugate_eq, conjTranspose_conjTranspose]
      rw [e4, adjugate_mul_distrib, adjugate_mul_distrib, e5, e6, transpose_mul, transpose_mul,
        transpose_transpose, cj_mul, cj_mul, cj_transpose (h : M3)]

lemma SU3.val_inv (W : SU3) : ((W⁻¹ : SU3) : M3) = (W : M3)ᴴ := rfl

/-- The automorphism of `J` that belongs to a pair of elements of `SU(3)`. -/
noncomputable def actF (W h : SU3) : F4 :=
  F4.mk (actL W h) (actL (W : M3)ᴴ (h : M3)ᴴ)
    (fun x => by rw [actL_mul, W.mul_star, h.mul_star, actL_one])
    (fun x => by rw [actL_mul, W.star_mul, h.star_mul, actL_one])
    (fun x y => by
      have h1 := actL_sq W h (x + y)
      simp only [add_mul, mul_add, map_add, actL_sq, mul_comm y x,
        mul_comm (actL W h y) (actL W h x)] at h1
      have h2 : (2 : ℝ) • actL W h (x * y) = (2 : ℝ) • (actL W h x * actL W h y) := by
        rw [two_smul, two_smul]
        have h3 := sub_eq_zero.2 h1
        rw [← sub_eq_zero, ← h3]; abel
      exact smul_right_injective J two_ne_zero h2)

lemma actF_apply (W h : SU3) (x : J) : actF W h x = actL W h x := rfl

/-- The action of `SU(3) × SU(3)` on `J` by automorphisms. -/
noncomputable def act : SU3 × SU3 →* F4 where
  toFun p := actF p.1 p.2
  map_one' := F4.ext fun x => by
    rw [actF_apply]; exact actL_one x
  map_mul' p p' := F4.ext fun x => by
    rw [F4.mul_apply, actF_apply, actF_apply, actF_apply, actL_mul]; rfl

lemma act_apply (W h : SU3) (x : J) :
    act (W, h) x = phi ((W : M3) * yp x * (W : M3)ᴴ) + psi (cj (W : M3) * mp x * (h : M3)ᴴ) := rfl

lemma act_phi (W h : SU3) {y : M3} (hy : y.IsHermitian) :
    act (W, h) (phi y) = phi ((W : M3) * y * (W : M3)ᴴ) := by
  rw [act_apply, yp_phi hy, mp_phi, mul_zero, zero_mul, map_zero, add_zero]

lemma act_psi (W h : SU3) (m : M3) :
    act (W, h) (psi m) = psi (cj (W : M3) * m * (h : M3)ᴴ) := by
  rw [act_apply, yp_psi, mp_psi, mul_zero, zero_mul, map_zero, zero_add]

/-! ### The operators `P` of the elements of `H₃(ℂ)` -/

/-- The adjugate of a `3 × 3` matrix by the Cayley–Hamilton theorem. -/
lemma adjugate_eq_three (a : M3) :
    adjugate a = a * a - a.trace • a + ((a.trace ^ 2 - (a * a).trace) / 2) • (1 : M3) := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace] <;> ring

lemma herm_sq {y : M3} (hy : y.IsHermitian) : (y * y).IsHermitian := by
  have := herm_mul_conjTranspose y
  rwa [hy.eq] at this

lemma herm_jordan {y z : M3} (hy : y.IsHermitian) (hz : z.IsHermitian) :
    ((1 / 2 : ℝ) • (y * z + z * y)).IsHermitian := by
  refine herm_rsmul _ ?_
  rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hy.eq, hz.eq,
    add_comm]

/-- On `H₃(ℂ)` the operator `P(x)` is `y ↦ x y x`. -/
theorem P_phi {x y : M3} (hx : x.IsHermitian) (hy : y.IsHermitian) :
    P (phi x) (phi y) = phi (x * y * x) := by
  have h1 : (1 / 2 : ℝ) • (x * x + x * x) = x * x := by module
  rw [P_apply, phi_mul hx hy, phi_mul hx (herm_jordan hx hy), phi_mul hx hx, h1,
    phi_mul (herm_sq hx) hy, ← map_smul, ← map_sub]
  congr 1
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, mul_assoc]
  module

/-- On the complement the operator `P(x)` is the multiplication by the conjugate of `x#`. -/
theorem P_phi_psi {x : M3} (hx : x.IsHermitian) (m : M3) :
    P (phi x) (psi m) = psi (cj (adjugate x) * m) := by
  have h1 : (1 / 2 : ℝ) • (x * x + x * x) = x * x := by module
  rw [P_apply, phi_mul_psi hx, phi_mul_psi hx, phi_mul hx hx, h1, phi_mul_psi (herm_sq hx),
    ← map_smul, ← map_sub]
  congr 1
  have e1 : cj (adjugate x) = adjugate xᵀ := by rw [cj_adjugate, cj_herm hx]
  rw [e1, adjugate_eq_three, trace_transpose, ← transpose_mul, trace_transpose, transpose_mul]
  set t := x.trace
  set r := (x * x).trace
  simp only [sub_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, smul_sub,
    mul_assoc]
  module

end AlbertPairChannels
