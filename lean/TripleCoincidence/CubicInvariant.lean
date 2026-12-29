/-
"The Triple Coincidence at c = 26", Proposition 8.1 (Unique cubic invariant), and the parts of
Proposition 5.2 and Remark 5.2 that concern the module `J₀` itself.

As in the paper, an invariant form is determined by its values on the traceless diagonal matrices,
since every element of `J₀` is moved to one of them by an automorphism. The values of a cubic form
on the plane of diagonal matrices are found with two transpositions.

Remark 5.2 says that the subgroup of `O(26)` that fixes the cubic norm is `F₄`. This is proved here
(`fixes_norm_iff`), and with it that the normalizer of `F₄` in `O(J₀)` is `F₄ × {±1}`
(`normalizer_iff`). The paper takes the second fact from the automorphisms of the group `F₄`; here
it follows from the uniqueness of the cubic form.
-/
import TripleCoincidence.FixedLine

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (Oct ofR)
open Module (finrank)

/-! ### The polarized cubic norm -/

/-- The product `x * y`, the traceless part of `x ∘ y`, paired with `z`, as a trilinear form. -/
noncomputable def dForm : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (innerₗ V ((2 : ℝ) • vm x y)))
    (fun x y z => by rw [map_add, LinearMap.add_apply, smul_add, map_add])
    (fun r x y => by rw [map_smul vm, LinearMap.smul_apply, smul_comm, map_smul (innerₗ V)])
    (fun x y z => by rw [map_add, smul_add, map_add])
    (fun r x y => by rw [map_smul (vm x), smul_comm, map_smul (innerₗ V)])

/-- The symmetric trilinear form `d` of Section 8: `d(x, y, z) = 2 ⟨x * y, z⟩`. By `d_self` it is
the polarization of the cubic norm with `d(x, x, x) = 6 N(x)`. -/
lemma dForm_eq (x y z : V) : dForm x y z = 2 * dV x y z := by
  change inner ℝ ((2 : ℝ) • vm x y) z = _
  rw [real_inner_smul_left]; rfl

/-- `d(x, x, x) = 6 N(x)`. -/
theorem d_self (x : V) : dForm x x x = 6 * nrm (x : J) := by
  rw [dForm_eq, AlbertPairChannels.d_self]; ring

/-- `d(x, y, z) = 2 ⟨x ∘ y, z⟩` on `J₀`. -/
theorem d_eq_inner (x y z : V) : dForm x y z = 2 * inner ℝ ((x : J) * y) (z : J) := by
  rw [dForm_eq, dV, inner_vm_left]

lemma d_swap (x y z : V) : dForm x y z = dForm y x z := by
  rw [dForm_eq, dForm_eq, d_comm]

lemma d_rot (x y z : V) : dForm x y z = dForm y z x := by
  rw [dForm_eq, dForm_eq, d_rotate]

lemma d_swap' (x y z : V) : dForm x y z = dForm x z y := by
  rw [d_rot x y z, d_swap y z x, d_rot z y x, d_swap y x z, d_rot x y z, d_swap y z x,
    ← d_rot x z y]

/-- `d` is invariant under `F₄`. -/
lemma d_map (g : F4) (x y z : V) :
    dForm (F4.onV g x) (F4.onV g y) (F4.onV g z) = dForm x y z := by
  rw [dForm_eq, dForm_eq, dV, dV, F4.vm_map, LinearIsometryEquiv.inner_map_map]

/-! ### Diagonal matrices in `J₀` -/

/-- The traceless diagonal matrix `diag(t) - (∑ t / 3) 1`. -/
noncomputable def diagV : (Fin 3 → ℝ) →ₗ[ℝ] V := pi0 ∘ₗ diagL

lemma coe_diagV {t : Fin 3 → ℝ} (h : ∑ i, t i = 0) : (diagV t : J) = diag t := by
  change ((pi0 (diag t) : V) : J) = _
  rw [coe_pi0, tr_diag, h, zero_div, zero_smul, sub_zero]

/-- Every element of `J₀` is moved to a traceless diagonal matrix. -/
lemma exists_diagV (x : V) :
    ∃ (g : F4) (t : Fin 3 → ℝ), ∑ i, t i = 0 ∧ F4.onV g x = diagV t := by
  obtain ⟨g, t, h⟩ := exists_diag (x : J)
  have h1 : ∑ i, t i = 0 := by rw [← tr_diag, ← h, F4.tr_map, tr_coe]
  exact ⟨g, t, h1, Subtype.ext (by rw [F4.coe_onV, h, coe_diagV h1])⟩

/-- The permutations of the diagonal are given by automorphisms. -/
lemma exists_permV (σ : Equiv.Perm (Fin 3)) :
    ∃ g : F4, ∀ t, F4.onV g (diagV t) = diagV (t ∘ σ) := by
  obtain ⟨g, hg⟩ := exists_perm σ
  refine ⟨g, fun t => ?_⟩
  change F4.onV g (pi0 (diag t)) = pi0 (diag (t ∘ σ))
  rw [← F4.pi0_map, hg]

lemma nrm_diagV {t : Fin 3 → ℝ} (h : ∑ i, t i = 0) : nrm (diagV t : J) = t 0 * t 1 * t 2 := by
  rw [coe_diagV h, nrm_diag, Fin.prod_univ_three]

lemma inner_diagV {t : Fin 3 → ℝ} (h : ∑ i, t i = 0) :
    inner ℝ (diagV t) (diagV t) = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := by
  rw [Submodule.coe_inner, coe_diagV h, inner_eq, diag_mul_diag, tr_diag, Fin.sum_univ_three]
  simp only [Pi.mul_apply]; ring

/-! ### The cubic invariant -/

/-- The space of symmetric trilinear forms on `J₀` that are invariant under `F₄`, the space
`(Sym³ 26)^{F₄}` of Proposition 8.1. -/
def cubicInvariants : Submodule ℝ (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  carrier := {T | (∀ x y z, T x y z = T y x z) ∧ (∀ x y z, T x y z = T x z y) ∧
    ∀ (g : F4) (x y z), T (F4.onV g x) (F4.onV g y) (F4.onV g z) = T x y z}
  zero_mem' := by simp
  add_mem' {S T} hS hT := by
    refine ⟨fun x y z => ?_, fun x y z => ?_, fun g x y z => ?_⟩
    · simp only [LinearMap.add_apply]; rw [hS.1 x, hT.1 x]
    · simp only [LinearMap.add_apply]; rw [hS.2.1 x, hT.2.1 x]
    · simp only [LinearMap.add_apply]; rw [hS.2.2, hT.2.2]
  smul_mem' r T hT := by
    refine ⟨fun x y z => ?_, fun x y z => ?_, fun g x y z => ?_⟩
    · simp only [LinearMap.smul_apply]; rw [hT.1 x]
    · simp only [LinearMap.smul_apply]; rw [hT.2.1 x]
    · simp only [LinearMap.smul_apply]; rw [hT.2.2]

lemma d_mem : dForm ∈ cubicInvariants := ⟨d_swap, d_swap', d_map⟩

/-- A symmetric trilinear form that vanishes on the diagonal is zero. -/
lemma trilinear_ext {U : Type*} [AddCommGroup U] [Module ℝ U] {T : U →ₗ[ℝ] U →ₗ[ℝ] U →ₗ[ℝ] ℝ}
    (h1 : ∀ x y z, T x y z = T y x z) (h2 : ∀ x y z, T x y z = T x z y)
    (h : ∀ x, T x x x = 0) : T = 0 := by
  have h3 : ∀ x y, T x x y = 0 := fun x y => by
    have e1 := h (x + y)
    have e2 := h (x - y)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at e1 e2
    rw [h x, h y, h1 y x x, h2 x y x, h1 y x y, h2 y y x, h1 y x y] at e1 e2
    have e3 := h (x + (2 : ℝ) • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e3
    rw [h x, h y, h1 y x x, h2 x y x, h1 y x y, h2 y y x, h1 y x y] at e3
    linarith
  ext x y z
  have e1 := h3 (x + y) z
  simp only [map_add, LinearMap.add_apply] at e1
  rw [h3 x, h3 y, h1 y x z] at e1
  change T x y z = 0
  linarith

/-- An invariant cubic form is a multiple of `d`. -/
theorem cubic_eq {T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hT : T ∈ cubicInvariants) :
    ∃ c : ℝ, T = c • dForm := by
  obtain ⟨h1, h2, h3⟩ := hT
  set a := diagV ![1, 0, -1] with ha
  set b := diagV ![0, 1, -1] with hb
  obtain ⟨g, hg⟩ := exists_permV (Equiv.swap 0 2)
  obtain ⟨k, hk⟩ := exists_permV (Equiv.swap 1 2)
  have ga : F4.onV g a = -a := by
    rw [ha, hg, ← map_neg]; congr 1; funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have gb : F4.onV g b = b - a := by
    rw [ha, hb, hg, ← map_sub]; congr 1; funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have kb : F4.onV k b = -b := by
    rw [hb, hk, ← map_neg]; congr 1; funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have eaaa : T a a a = 0 := by
    have := h3 g a a a
    simp only [ga, map_neg, LinearMap.neg_apply] at this
    linarith
  have ebbb : T b b b = 0 := by
    have := h3 k b b b
    simp only [kb, map_neg, LinearMap.neg_apply] at this
    linarith
  have eab : T b b a = T a a b := by
    have := h3 g b b a
    simp only [ga, gb, map_neg, map_sub, LinearMap.sub_apply] at this
    rw [eaaa, h1 b a a, h2 a b a] at this
    linarith
  refine ⟨-(T a a b / 2), ?_⟩
  rw [← sub_eq_zero]
  refine trilinear_ext (fun x y z => ?_) (fun x y z => ?_) fun x => ?_
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply]; rw [h1 x, d_swap x]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply]; rw [h2 x, d_swap' x]
  · obtain ⟨f, t, ht, hx⟩ := exists_diagV x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← h3 f, ← d_map f, hx, d_self, nrm_diagV ht]
    have h4 : diagV t = t 0 • a + t 1 • b := by
      rw [ha, hb, ← map_smul, ← map_smul, ← map_add]; congr 1; funext i
      rw [Fin.sum_univ_three] at ht
      fin_cases i <;> simp
      linarith
    rw [h4]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [eaaa, ebbb, h1 b a a, h2 a b a, h1 a b b, h2 b a b, eab]
    rw [Fin.sum_univ_three] at ht
    rw [show t 2 = -t 0 - t 1 by linarith]
    ring

/-- The cubic form is not zero. -/
lemma d_ne_zero : dForm ≠ 0 := fun h => by
  have ht : ∑ i, (![1, 1, -2] : Fin 3 → ℝ) i = 0 := by
    rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have h1 := d_self (diagV ![1, 1, -2])
  rw [h, nrm_diagV ht] at h1
  simp at h1

/-- **Proposition 8.1** (Unique cubic invariant): the space of `F₄`-invariant symmetric trilinear
forms on `J₀` is one-dimensional, spanned by `d`, the polarization of `N` with
`d(x, x, x) = 6 N(x)`. -/
theorem unique_cubic : cubicInvariants = Submodule.span ℝ {dForm} ∧
    finrank ℝ cubicInvariants = 1 := by
  have h : cubicInvariants = Submodule.span ℝ {dForm} := by
    refine le_antisymm (fun T hT => ?_) ?_
    · obtain ⟨c, rfl⟩ := cubic_eq hT
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]; exact d_mem
  exact ⟨h, by rw [h, finrank_span_singleton d_ne_zero]⟩

/-! ### Schur's lemma on `J₀` and the invariant quadratic form -/

/-- The elements that are fixed by every automorphism that fixes `E₁` are combinations of `1` and
`E₁`. -/
lemma fixed_stab {x : J} (h : ∀ g : F4, (∀ i, g (E i) = E i) → g x = x) (h' : swap x = x) :
    x = (x.dg 0 - x.dg 1) • E 0 + x.dg 1 • (1 : J) := by
  have h1 : ∀ k, x.en k = 0 := fun k => by
    obtain ⟨f, A, hf, hA⟩ := exists_sign (k + 1)
    have h2 := congrArg (fun y => J.en y k) (h f hf.map_E)
    change (f x).en k = x.en k at h2
    rw [hf.entry, hA] at h2
    have h3 : ∀ k, sgn (k + 1) k = -1 := by decide
    rw [h3 k, ← sub_eq_zero] at h2
    have h4 : (-2 : ℝ) • x.en k = 0 := by rw [← h2]; push_cast; module
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have h2 : x.dg 2 = x.dg 1 := by
    have := congrArg (fun y => J.dg y 1) h'
    change (swap x).dg 1 = x.dg 1 at this
    rwa [dg_swap] at this
  refine J.ext (fun i => ?_) fun i => ?_
  · rw [J.dg_add, J.dg_smul, J.dg_smul, dg_E, J.dg_one]
    fin_cases i
    · simp
    · simp
    · simpa using h2
  · rw [h1, J.en_add, J.en_smul, J.en_smul, en_E, J.en_one]; simp

/-- Schur's lemma for `J₀`: a linear map of `J₀` that commutes with `F₄` is a real multiple of the
identity. -/
theorem schur {φ : V →ₗ[ℝ] V} (h : ∀ (g : F4) x, φ (F4.onV g x) = F4.onV g (φ x)) :
    ∃ c : ℝ, φ = c • LinearMap.id := by
  have ht : ∑ i, (![2, -1, -1] : Fin 3 → ℝ) i = 0 := by
    rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  set w := diagV ![2, -1, -1] with hw
  have hw' : (w : J) = (3 : ℝ) • E 0 - 1 := by
    rw [hw, coe_diagV ht]
    refine J.ext (fun i => ?_) fun i => by simp
    rw [dg_diag, J.dg_sub, J.dg_smul, dg_E, J.dg_one]
    fin_cases i <;> norm_num
  have fix : ∀ g : F4, g (E 0) = E 0 → g (φ w : J) = φ w := fun g hg => by
    rw [← F4.coe_onV, ← h]
    congr 2
    exact Subtype.ext (by rw [F4.coe_onV, hw', F4.map_sub, F4.map_smul, F4.map_one, hg])
  have h1 := fixed_stab (x := (φ w : J)) (fun g hg => fix g (hg 0)) (fix swap (J.ext (fun i => by
    rw [dg_swap, dg_E, dg_E]; fin_cases i <;> simp) fun i => by simp))
  set r := (φ w : J).dg 0 - (φ w : J).dg 1
  set s := (φ w : J).dg 1
  have h2 : r + 3 * s = 0 := by
    have := congrArg tr h1
    rw [tr_coe, map_add, map_smul, map_smul, tr_E, tr_one, smul_eq_mul, smul_eq_mul] at this
    linarith
  refine ⟨r / 3, ?_⟩
  -- the eigenspace is invariant and not zero
  have h3 : w ∈ LinearMap.ker (φ - (r / 3) • LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    refine Subtype.ext ?_
    rw [h1, Submodule.coe_smul, hw', show s = -(r / 3) by linarith]
    module
  rcases invariant_subspace (W := LinearMap.ker (φ - (r / 3) • LinearMap.id)) (fun g x hx => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx ⊢
    rw [h, hx, map_smul]) with h4 | h4
  · rw [h4, Submodule.mem_bot] at h3
    have h5 := congrArg (fun x : V => (x : J).dg 0) h3
    simp only [hw', J.dg_sub, J.dg_smul, dg_E, J.dg_one, Submodule.coe_zero, J.dg_zero] at h5
    norm_num at h5
  · rw [LinearMap.ker_eq_top] at h4
    exact sub_eq_zero.1 h4

/-- An `F₄`-invariant bilinear form on `J₀` is a multiple of the trace form. -/
theorem bilinear_eq {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h : ∀ (g : F4) x y, B (F4.onV g x) (F4.onV g y) = B x y) :
    ∃ c : ℝ, ∀ x y, B x y = c * inner ℝ x y := by
  let D := InnerProductSpace.toDual ℝ V
  let φ : V →ₗ[ℝ] V :=
    { toFun := fun x => D.symm (LinearMap.toContinuousLinearMap (B x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by rw [map_smul, map_smul, D.symm.map_smulₛₗ]; rfl }
  have hφ : ∀ x y, inner ℝ (φ x) y = B x y := fun x y =>
    InnerProductSpace.toDual_symm_apply
  obtain ⟨c, hc⟩ := schur (φ := φ) fun g x => ext_inner_right ℝ fun y => by
    rw [hφ, ← F4.onV_apply_inv g y, h, LinearIsometryEquiv.inner_map_map, hφ]
  refine ⟨c, fun x y => ?_⟩
  rw [← hφ, hc, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]

/-- The part of **Proposition 5.2** (ii) that concerns the compact form: an `F₄`-invariant bilinear
form on `J₀` is positive definite, negative definite or zero, so it has no signature `(25, 1)`. -/
theorem invariant_form_definite {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h : ∀ (g : F4) x y, B (F4.onV g x) (F4.onV g y) = B x y) :
    (∀ x ≠ 0, 0 < B x x) ∨ (∀ x ≠ 0, B x x < 0) ∨ B = 0 := by
  obtain ⟨c, hc⟩ := bilinear_eq h
  rcases lt_trichotomy c 0 with h1 | h1 | h1
  · refine Or.inr (Or.inl fun x hx => ?_)
    rw [hc]; exact mul_neg_of_neg_of_pos h1 (real_inner_self_pos.2 hx)
  · refine Or.inr (Or.inr ?_)
    ext x y; rw [hc, h1, zero_mul]; rfl
  · refine Or.inl fun x hx => ?_
    rw [hc]; exact mul_pos h1 (real_inner_self_pos.2 hx)

/-! ### The stabilizer of the cubic form and the normalizer of `F₄` -/

/-- The extension `a 1 + x ↦ a 1 + f x` of a linear map of `J₀` to `J`. -/
noncomputable def extJ (f : V →ₗ[ℝ] V) : J →ₗ[ℝ] J :=
  tr.smulRight ((1 / 3 : ℝ) • (1 : J)) + V.subtype ∘ₗ f ∘ₗ pi0

lemma eq_tr_add (z : J) : z = (tr z / 3) • (1 : J) + (pi0 z : J) := by rw [coe_pi0]; abel

lemma extJ_apply (f : V →ₗ[ℝ] V) (a : ℝ) (x : V) :
    extJ f (a • (1 : J) + x) = a • (1 : J) + f x := by
  change tr (a • (1 : J) + (x : J)) • (1 / 3 : ℝ) • (1 : J) +
    (f (pi0 (a • (1 : J) + (x : J))) : J) = _
  rw [map_add, map_smul, tr_one, tr_coe, map_add, map_smul, pi0_one, pi0_coe, smul_zero, zero_add,
    smul_eq_mul, add_zero, smul_smul]
  congr 2; ring

lemma extJ_mul {f : V ≃ₗᵢ[ℝ] V} (hf : ∀ x y, vm (f x) (f y) = f (vm x y)) (x y : J) :
    extJ f.toLinearEquiv.toLinearMap (x * y) =
      extJ f.toLinearEquiv.toLinearMap x * extJ f.toLinearEquiv.toLinearMap y := by
  rw [eq_tr_add x, eq_tr_add y]
  generalize tr x / 3 = a
  generalize tr y / 3 = b
  generalize pi0 x = u
  generalize pi0 y = v
  have h1 : (a * b + inner ℝ u v / 3) • (1 : J) + a • (v : J) + b • (u : J) + (vm u v : J) =
      (a * b + inner ℝ u v / 3) • (1 : J) + ((a • v + b • u + vm u v : V) : J) := by
    simp only [Submodule.coe_add, Submodule.coe_smul]; abel
  have h2 : ∀ z, f.toLinearEquiv.toLinearMap z = f z := fun _ => rfl
  rw [reconstruction, h1, extJ_apply, extJ_apply, extJ_apply, reconstruction, h2, h2, h2,
    LinearIsometryEquiv.inner_map_map, hf, map_add, map_add, map_smul, map_smul]
  simp only [Submodule.coe_add, Submodule.coe_smul]; abel

/-- An orthogonal map of `J₀` that preserves the product `x * y` comes from an automorphism. -/
theorem exists_aut {h : V ≃ₗᵢ[ℝ] V} (hm : ∀ x y, vm (h x) (h y) = h (vm x y)) :
    ∃ g : F4, F4.onV g = h := by
  have inv : ∀ f f' : V ≃ₗᵢ[ℝ] V, (∀ x, f (f' x) = x) → ∀ z : J,
      extJ f.toLinearEquiv.toLinearMap (extJ f'.toLinearEquiv.toLinearMap z) = z := by
    intro f f' hff z
    conv_lhs => rw [eq_tr_add z, extJ_apply, extJ_apply]
    conv_rhs => rw [eq_tr_add z]
    exact congrArg (fun w : V => (tr z / 3) • (1 : J) + (w : J)) (hff _)
  refine ⟨F4.mk (extJ h.toLinearEquiv.toLinearMap) (extJ h.symm.toLinearEquiv.toLinearMap)
    (inv _ _ h.apply_symm_apply) (inv _ _ h.symm_apply_apply) (extJ_mul hm), ?_⟩
  ext x
  change extJ h.toLinearEquiv.toLinearMap (x : J) = (h x : J)
  have := extJ_apply h.toLinearEquiv.toLinearMap 0 x
  rw [zero_smul, zero_add, zero_add] at this
  exact this

/-- **Remark 5.2** and Step 4 of the proof of Theorem 8.4: the elements of `O(J₀)` that preserve the
cubic norm are the elements of `F₄`. -/
theorem fixes_norm_iff {h : V ≃ₗᵢ[ℝ] V} :
    (∀ x : V, nrm (h x : J) = nrm (x : J)) ↔ ∃ g : F4, F4.onV g = h := by
  constructor
  · intro hn
    refine exists_aut fun x y => ext_inner_right ℝ fun z => ?_
    let H : V →ₗ[ℝ] V := h.toLinearEquiv.toLinearMap
    let T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      (LinearMap.lcomp ℝ (V →ₗ[ℝ] ℝ) H ∘ₗ dForm ∘ₗ H).compr₂ (LinearMap.lcomp ℝ ℝ H)
    have hT : ∀ x y z, T x y z = dForm (h x) (h y) (h z) := fun _ _ _ => rfl
    have h1 : T - dForm = 0 := by
      refine trilinear_ext (fun x y z => ?_) (fun x y z => ?_) fun x => ?_
      · simp only [LinearMap.sub_apply, hT]; rw [d_swap (h x), d_swap x]
      · simp only [LinearMap.sub_apply, hT]; rw [d_swap' (h x), d_swap' x]
      · simp only [LinearMap.sub_apply, hT]; rw [d_self, d_self, hn, sub_self]
    obtain ⟨z, rfl⟩ := h.surjective z
    have h2 := congrArg (fun S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ => S x y z) h1
    simp only [LinearMap.sub_apply, hT, LinearMap.zero_apply] at h2
    rw [dForm_eq, dForm_eq, dV, dV] at h2
    rw [LinearIsometryEquiv.inner_map_map]
    linarith
  · rintro ⟨g, rfl⟩ x
    rw [F4.coe_onV, F4.nrm_map]

/-- The normalizer of `F₄` in `O(J₀)` is `F₄ × {±1}`, a step in the proof of **Proposition 5.2**
(i). -/
theorem normalizer_iff {h : V ≃ₗᵢ[ℝ] V} :
    (∀ g : F4, ∃ g' : F4, ∀ x, h (F4.onV g x) = F4.onV g' (h x)) ↔
      ∃ g : F4, (∀ x, h x = F4.onV g x) ∨ ∀ x, h x = -F4.onV g x := by
  constructor
  · intro hn
    let H : V →ₗ[ℝ] V := h.toLinearEquiv.toLinearMap
    let T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      (LinearMap.lcomp ℝ (V →ₗ[ℝ] ℝ) H ∘ₗ dForm ∘ₗ H).compr₂ (LinearMap.lcomp ℝ ℝ H)
    have hT : ∀ x y z, T x y z = dForm (h x) (h y) (h z) := fun _ _ _ => rfl
    obtain ⟨c, hc⟩ := cubic_eq (T := T) ⟨fun x y z => by rw [hT, hT, d_swap],
      fun x y z => by rw [hT, hT, d_swap'], fun g x y z => by
        obtain ⟨g', hg'⟩ := hn g
        rw [hT, hT, hg', hg', hg', d_map]⟩
    have h1 : ∀ x y, vm (h x) (h y) = c • h (vm x y) := fun x y => ext_inner_right ℝ fun z => by
      obtain ⟨z, rfl⟩ := h.surjective z
      have h2 := congrArg (fun S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ => S x y z) hc
      simp only [LinearMap.smul_apply, hT, smul_eq_mul] at h2
      rw [dForm_eq, dForm_eq, dV, dV] at h2
      rw [real_inner_smul_left, LinearIsometryEquiv.inner_map_map]
      linarith
    have h3 : c ^ 2 = 1 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      have h4 := inner_vm_vm (h x)
      rw [h1, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
        LinearIsometryEquiv.inner_map_map, inner_vm_vm] at h4
      have h5 : inner ℝ x x ≠ (0 : ℝ) := (real_inner_self_pos.2 hx).ne'
      have h6 : (c ^ 2 - 1) * inner ℝ x x ^ 2 = 0 := by linarith
      have := (mul_eq_zero.1 h6).resolve_right (pow_ne_zero 2 h5)
      linarith
    rcases sq_eq_one_iff.1 h3 with rfl | rfl
    · obtain ⟨g, hg⟩ := exists_aut (h := h) fun x y => by rw [h1, one_smul]
      exact ⟨g, Or.inl fun x => by rw [hg]⟩
    · obtain ⟨g, hg⟩ := exists_aut (h := h.trans (LinearIsometryEquiv.neg ℝ)) fun x y => by
        change vm (-h x) (-h y) = -h (vm x y)
        rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, h1, neg_one_smul]
      refine ⟨g, Or.inr fun x => ?_⟩
      rw [hg]
      change h x = - -h x
      rw [neg_neg]
  · rintro ⟨k, hk⟩ g
    refine ⟨k * g * k⁻¹, fun x => ?_⟩
    rcases hk with hk | hk
    · rw [hk, hk, F4.onV_mul, F4.onV_mul, F4.onV_inv_apply]
    · rw [hk, hk, map_neg, F4.onV_mul, F4.onV_mul, F4.onV_inv_apply]

end TripleCoincidence
