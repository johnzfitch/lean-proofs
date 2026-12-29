/-
"The Weight-Four Datum", Section "Open problems", (O2), second half: over `ℂ`
the intersection `Gr(3, V) ∩ ℙ(1053 ⊕ 1274)` is not empty.

Theorem H.2 says that over `ℝ` no `a ∧ b ∧ c ≠ 0` lies in `1053 ⊕ 1274`. Over `ℂ` one lies in the
**1274** alone. Let `n = e₁ + √-1 e₂` with two orthogonal imaginary units of the octonions, so that
`n² = 0`, and let `x`, `y`, `z` have the entry `n` in the places `(1, 2)`, `(2, 0)`, `(0, 1)` and
zeros elsewhere. This is the example in the paper, which also takes weight vectors for three weights
in general. The complex bilinear extension of `D` is zero on the pairs `(x, y)`, `(y, z)`, `(z, x)`,
which in real and imaginary parts are the identities `dd_re` and `dd_im`, so the cyclic tensor of
`x`, `y`, `z` is zero.

The complex objects. `VC = ℂ ⊗ V`; `Λ³` is the exterior power of `VC` over `ℂ`; `cx` is the natural
map from `Λ³V` to it; and the complexification of a real subspace `S` of `Λ³V` is the complex span
`cplx S` of `cx S`. The complexified channels have the dimensions 273, 1053, 1274 and span
everything (`channels_complex`), so they decompose `Λ³(ℂ ⊗ V)`.
-/
import WeightFourDatum.Eighth
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

namespace WeightFourDatum

noncomputable section

open Albert
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Complexification -/

/-- The complexification `ℂ ⊗ V` of `V`. -/
abbrev VC : Type := ℂ ⊗[ℝ] V

/-- The element `x ∧ y ∧ z` of the third exterior power of `ℂ ⊗ V` over `ℂ`. -/
def wedgeC (x y z : VC) : ⋀[ℂ]^3 VC := exteriorPower.ιMulti ℂ 3 ![x, y, z]

lemma wedgeC_add_left (x x' y z : VC) : wedgeC (x + x') y z = wedgeC x y z + wedgeC x' y z :=
  (exteriorPower.ιMulti ℂ 3).toMultilinearMap.cons_add ![y, z] x x'

lemma wedgeC_smul_left (r : ℂ) (x y z : VC) : wedgeC (r • x) y z = r • wedgeC x y z :=
  (exteriorPower.ιMulti ℂ 3).toMultilinearMap.cons_smul ![y, z] r x

lemma wedgeC_rotate (x y z : VC) : wedgeC y z x = wedgeC x y z := by
  have h := (exteriorPower.ιMulti ℂ 3).map_perm ![x, y, z] (finRotate 3)
  have h1 : (![x, y, z] ∘ finRotate 3 : Fin 3 → VC) = ![y, z, x] := by
    funext i; fin_cases i <;> rfl
  rw [h1] at h
  rw [wedgeC, wedgeC, h, sign_finRotate]
  simp

lemma wedgeC_self (x z : VC) : wedgeC x x z = 0 :=
  (exteriorPower.ιMulti ℂ 3).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

/-- The natural map `Λ³V → Λ³(ℂ ⊗ V)`, `a ∧ b ∧ c ↦ (1 ⊗ a) ∧ (1 ⊗ b) ∧ (1 ⊗ c)`. -/
def cx : ⋀[ℝ]^3 V →ₗ[ℝ] ⋀[ℂ]^3 VC :=
  liftWedge (fun a b c => wedgeC (1 ⊗ₜ a) (1 ⊗ₜ b) (1 ⊗ₜ c))
    (fun a a' b c => by rw [TensorProduct.tmul_add, wedgeC_add_left])
    (fun r a b c => by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ r ((1 : ℂ) ⊗ₜ[ℝ] a), wedgeC_smul_left,
        algebraMap_smul])
    (fun a b c => wedgeC_rotate _ _ _) (fun a c => wedgeC_self _ _)

@[simp] lemma cx_wedge (a b c : V) :
    cx (wedge a b c) = wedgeC (1 ⊗ₜ a) (1 ⊗ₜ b) (1 ⊗ₜ c) := liftWedge_apply _ _ _ _ _ a b c

/-- The complexification of a subspace of `Λ³V`, as a subspace of `Λ³(ℂ ⊗ V)`: the complex span of
its image. -/
def cplx (S : Submodule ℝ (⋀[ℝ]^3 V)) : Submodule ℂ (⋀[ℂ]^3 VC) := Submodule.span ℂ (cx '' S)

lemma cplx_mono {S S' : Submodule ℝ (⋀[ℝ]^3 V)} (h : S ≤ S') : cplx S ≤ cplx S' :=
  Submodule.span_mono (Set.image_mono h)

lemma cplx_sup_le (S S' : Submodule ℝ (⋀[ℝ]^3 V)) : cplx (S ⊔ S') ≤ cplx S ⊔ cplx S' := by
  rw [cplx, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨v, hv, rfl⟩))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨w, hw, rfl⟩))

lemma finrank_VC : finrank ℂ VC = 26 := by
  change finrank ℂ (ℂ ⊗[ℝ] V) = 26
  rw [Module.finrank_baseChange, finrank_V]

lemma cplx_top : cplx ⊤ = ⊤ := by
  have h1 : Submodule.span ℂ (Set.range fun a : V => (1 : ℂ) ⊗ₜ[ℝ] a) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      rw [show r ⊗ₜ[ℝ] a = r • ((1 : ℂ) ⊗ₜ[ℝ] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | add x y hx hy => exact add_mem hx hy
  rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span ℂ 3 _ h1, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  choose w hw using fun i => hv ⟨i, rfl⟩
  have h2 : v = ![(1 : ℂ) ⊗ₜ[ℝ] w 0, (1 : ℂ) ⊗ₜ[ℝ] w 1, (1 : ℂ) ⊗ₜ[ℝ] w 2] := by
    funext i; rw [← hw]; fin_cases i <;> rfl
  rw [h2]
  exact Submodule.subset_span ⟨wedge (w 0) (w 1) (w 2), trivial, cx_wedge _ _ _⟩

lemma finrank_cplx_le (S : Submodule ℝ (⋀[ℝ]^3 V)) : finrank ℂ (cplx S) ≤ finrank ℝ S := by
  let b := Module.finBasis ℝ S
  have h : cplx S ≤ Submodule.span ℂ (Set.range fun i => cx (b i)) := by
    rw [cplx, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have h1 := b.sum_repr ⟨u, hu⟩
    have h2 : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i : ⋀[ℝ]^3 V) := by
      have h3 := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at h3
      exact h3.symm
    rw [h2, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine (Submodule.finrank_mono h).trans ((finrank_range_le_card _).trans ?_)
  rw [Fintype.card_fin]

/-- The complexified channels of `Λ³(ℂ ⊗ V)` have the dimensions 273, 1053 and 1274, and together
they span it. As `273 + 1053 + 1274 = 2600` is the dimension of `Λ³(ℂ ⊗ V)`, the sum is direct. -/
theorem channels_complex : finrank ℂ (cplx La273) = 273 ∧ finrank ℂ (cplx La1053) = 1053 ∧
    finrank ℂ (cplx La1274) = 1274 ∧ cplx La273 ⊔ cplx La1053 ⊔ cplx La1274 = ⊤ ∧
    finrank ℂ (⋀[ℂ]^3 VC) = 2600 := by
  have h0 : cplx La273 ⊔ cplx La1053 ⊔ cplx La1274 = ⊤ := by
    rw [eq_top_iff, ← cplx_top, ← sup_La]
    exact (cplx_sup_le _ _).trans (sup_le_sup_right (cplx_sup_le _ _) _)
  have h : finrank ℂ (⋀[ℂ]^3 VC) = 2600 := by
    rw [exteriorPower.finrank_eq, finrank_VC]; rfl
  obtain ⟨d1, d2, d3⟩ := finrank_La
  have e1 := finrank_cplx_le La273
  have e2 := finrank_cplx_le La1053
  have e3 := finrank_cplx_le La1274
  have e4 := Submodule.finrank_add_le_finrank_add_finrank (cplx La273 ⊔ cplx La1053) (cplx La1274)
  have e5 := Submodule.finrank_add_le_finrank_add_finrank (cplx La273) (cplx La1053)
  rw [h0, finrank_top, h] at e4
  refine ⟨by omega, by omega, by omega, h0, h⟩

/-! ### The triple -/

/-- The real part of the entry `n` in the place `i`: the unit octonion `e₁`. -/
def pr (i : Fin 3) : V := ⟨off i (Oct.u 1), by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

/-- The imaginary part of the entry `n` in the place `i`: the unit octonion `e₂`. -/
def pi (i : Fin 3) : V := ⟨off i (Oct.u 2), by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

/-- `x`, `y`, `z` for `i = 0, 1, 2`: the element of `ℂ ⊗ V` with the entry `n = e₁ + √-1 e₂` in the
place `i` and zeros elsewhere. -/
def nil (i : Fin 3) : VC := (1 : ℂ) ⊗ₜ[ℝ] pr i + Complex.I ⊗ₜ[ℝ] pi i

lemma inner_dd_off (i : Fin 3) (j k l m : Fin 8) :
    (inner ℝ (dd (off i (Oct.u j)) (off (i + 1) (Oct.u k)))
      (dd (off i (Oct.u l)) (off (i + 1) (Oct.u m))) : ℝ) =
      2⁻¹ * ((if j = l then 1 else 0) * if k = m then 1 else 0) -
        4⁻¹ * (Table.sg j m * Table.sg l k * if Table.xr j m = Table.xr l k then 1 else 0) := by
  have h1 : ∀ x y : Oct, off (i + 1) x * off i y = (2⁻¹ : ℝ) • off (i + 2) (star (y * x)) :=
    fun x y => by rw [mul_comm, off_mul_off_succ]
  have n2 : i + 1 ≠ i + 2 := (ne_three i).2.2
  have n3 : i + 1 ≠ i := (ne_three i).1
  have n4 : i + 2 ≠ i := (ne_three i).2.1
  rw [inner_dd_dd, off_mul_off_self, off_mul_off_self, off_mul_off_succ, h1]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_E_E, inner_off_off, ite_true, Oct.inner_star_star, Oct.u_mul_u, Oct.inner_u_u,
    add_one_one, add_one_two, n2, n3, n4, ite_false]
  split_ifs <;> ring

/-- `D_{x,y} = 0`, the real part. -/
lemma dd_re (i : Fin 3) : dd (pr i : Albert) (pr (i + 1)) = dd (pi i : Albert) (pi (i + 1)) := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  simp only [inner_sub_left, inner_sub_right, pr, pi, inner_dd_off,
    show Table.xr 2 1 = Table.xr 1 2 by decide]
  norm_num [Table.sg, Table.sgT]

/-- `D_{x,y} = 0`, the imaginary part. -/
lemma dd_im (i : Fin 3) : dd (pr i : Albert) (pi (i + 1)) = -dd (pi i : Albert) (pr (i + 1)) := by
  rw [← sub_eq_zero, sub_neg_eq_add, ← inner_self_eq_zero (𝕜 := ℝ)]
  simp only [inner_add_left, inner_add_right, pr, pi, inner_dd_off,
    show Table.xr 2 2 = Table.xr 1 1 by decide]
  norm_num [Table.sg, Table.sgT]

/-- The real and the imaginary part of `x ∧ y ∧ z`. -/
def reW : ⋀[ℝ]^3 V := wedge (pr 0) (pr 1) (pr 2) - wedge (pr 0) (pi 1) (pi 2) -
  wedge (pi 0) (pr 1) (pi 2) - wedge (pi 0) (pi 1) (pr 2)

@[inherit_doc reW]
def imW : ⋀[ℝ]^3 V := wedge (pi 0) (pr 1) (pr 2) + wedge (pr 0) (pi 1) (pr 2) +
  wedge (pr 0) (pr 1) (pi 2) - wedge (pi 0) (pi 1) (pi 2)

/-- Both parts lie in the **1274**. -/
lemma parts_mem : reW ∈ La1274 ∧ imW ∈ La1274 := by
  have r0 := dd_re 0
  have r1 := dd_re 1
  have r2 := dd_re 2
  have i0 := dd_im 0
  have i1 := dd_im 1
  have i2 := dd_im 2
  simp only [zero_add, Fin.isValue, show (1 + 1 : Fin 3) = 2 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl] at r0 r1 r2 i0 i1 i2
  simp only [← ker_ObL, LinearMap.mem_ker, reW, imW, map_add, map_sub, ObL_wedge, Ob, r0, r1, r2,
    i0, i1, i2, TensorProduct.neg_tmul]
  constructor <;> abel

/-- `x ∧ y ∧ z` in real and imaginary parts. -/
lemma wedgeC_nil : wedgeC (nil 0) (nil 1) (nil 2) = cx reW + Complex.I • cx imW := by
  have h : ∀ i, nil i = (1 : ℂ) ⊗ₜ[ℝ] pr i + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] pi i) := fun i => by
    rw [nil, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have a2 : ∀ x y y' z, wedgeC x (y + y') z = wedgeC x y z + wedgeC x y' z := fun x y y' z => by
    have := wedgeC_add_left y y' z x
    rwa [wedgeC_rotate x, wedgeC_rotate x, wedgeC_rotate x] at this
  have a3 : ∀ x y z z', wedgeC x y (z + z') = wedgeC x y z + wedgeC x y z' := fun x y z z' => by
    have := wedgeC_add_left z z' x y
    rwa [← wedgeC_rotate _ x y, ← wedgeC_rotate _ x y, ← wedgeC_rotate _ x y] at this
  have s2 : ∀ (r : ℂ) x y z, wedgeC x (r • y) z = r • wedgeC x y z := fun r x y z => by
    have := wedgeC_smul_left r y z x
    rwa [wedgeC_rotate x, wedgeC_rotate x] at this
  have s3 : ∀ (r : ℂ) x y z, wedgeC x y (r • z) = r • wedgeC x y z := fun r x y z => by
    have := wedgeC_smul_left r z x y
    rwa [← wedgeC_rotate _ x y, ← wedgeC_rotate _ x y] at this
  simp only [h, reW, imW, map_add, map_sub, cx_wedge, wedgeC_add_left, wedgeC_smul_left, a2, a3,
    s2, s3, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul, smul_neg]
  abel

/-- The complex linear form on `ℂ ⊗ V` that reads off the coordinate at `e₁` of the entry in the
place `j`. -/
def readC (j : Fin 3) : Module.Dual ℂ VC := LinearMap.liftBaseChange ℂ
  (Complex.ofRealCLM.toLinearMap ∘ₗ
    ((2⁻¹ : ℝ) • (innerₗ Albert (off j (Oct.u 1)) ∘ₗ V.subtype)))

lemma readC_nil (i j : Fin 3) : readC j (nil i) = if i = j then 1 else 0 := by
  have h1 : (inner ℝ (off j (Oct.u 1)) (pr i : Albert) : ℝ) = if i = j then 2 else 0 := by
    rw [pr, inner_off_off, Oct.inner_u_u]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]
  have h2 : (inner ℝ (off j (Oct.u 1)) (pi i : Albert) : ℝ) = 0 := by
    rw [pi, inner_off_off, Oct.inner_u_u]; simp
  rw [nil, map_add, readC, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
  simp [h1, h2]
  split_ifs <;> simp

lemma wedgeC_nil_ne_zero : wedgeC (nil 0) (nil 1) (nil 2) ≠ 0 := by
  intro h
  have h1 := congrArg (exteriorPower.pairingDual ℂ VC 3 (exteriorPower.ιMulti ℂ 3 readC)) h
  rw [wedgeC, exteriorPower.pairingDual_ιMulti_ιMulti, map_zero, Matrix.det_fin_three] at h1
  simp [readC_nil] at h1

/-- Section "Open problems", (O2), second half: over `ℂ` the intersection of the Grassmannian
`Gr(3, ℂ ⊗ V)` with `ℙ(1053 ⊕ 1274)` is not empty. There are `x, y, z` in `ℂ ⊗ V`, linearly
independent over `ℂ`, such that `x ∧ y ∧ z ≠ 0` lies in the complexified **1274**, and so in the
complexification of `1053 ⊕ 1274`. Over `ℝ` this is impossible, by `grassmannian`. The dimension or
the shape of the intersection is not determined here. -/
theorem complex_grassmannian : ∃ x y z : VC, LinearIndependent ℂ ![x, y, z] ∧
    wedgeC x y z ≠ 0 ∧ wedgeC x y z ∈ cplx La1274 ∧ wedgeC x y z ∈ cplx (La1053 ⊔ La1274) := by
  have h : wedgeC (nil 0) (nil 1) (nil 2) ∈ cplx La1274 := by
    rw [wedgeC_nil]
    exact add_mem (Submodule.subset_span ⟨_, parts_mem.1, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, parts_mem.2, rfl⟩))
  refine ⟨nil 0, nil 1, nil 2, ?_, wedgeC_nil_ne_zero, h, cplx_mono le_sup_right h⟩
  by_contra hd
  exact wedgeC_nil_ne_zero ((exteriorPower.ιMulti ℂ 3).map_linearDependent _ hd)

end

end WeightFourDatum
