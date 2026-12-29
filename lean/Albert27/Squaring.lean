/-
"Albert 27", Proposition 5.4: the square of the 16-dimensional Peirce space.

For a primitive idempotent `p = ⅓(1 + w)` the Jordan product gives a map from `Sym² V_½(p)` to `J`.
Its image is `ℝ(1 + p) ⊕ (V₀(p) ∩ V)`; for `n = 26` the dimensions are 136 = 10 + 126. The image is
found from squares: for a frame `(w, b, c)` and `u` in `V₁₂` or `V₁₃` the square of `u` is a
combination of `1 + p` and `b - c`, and every vector of `V₀(p) ∩ V` is a multiple of such a
`b - c`. The equivariant maps from `Sym² V_½(p)` to the two summands are multiples of the two
components of the product. That the 126-dimensional kernel is irreducible is proved in
`SpinorKernel.lean`.
-/
import Albert27.PeirceAt
import Albert27.Reconstruction
import Albert27.SymTensor

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open TensorProduct

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- The product `u ⊗ v ↦ u∘v` on `V_½(w) ⊗ V_½(w)`. -/
noncomputable def sqMap (E : EiconalAlgebra ℝ V) (w : V) : half E w ⊗[ℝ] half E w →ₗ[ℝ] E.J :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun u v => J.ofV E u * J.ofV E v)
    (fun u u' v => by simp [add_mul]) (fun a u v => by simp [smul_mul_assoc])
    (fun u v v' => by simp [mul_add]) (fun a u v => by simp [mul_smul_comm]))

lemma sqMap_tmul (w : V) (u v : half E w) : sqMap E w (u ⊗ₜ v) = J.ofV E u * J.ofV E v := by
  simp [sqMap]

/-- The product of two vectors of `V_½(w)`, resolved into the two summands. -/
lemma half_mul (w : V) (u v : V) : J.ofV E u * J.ofV E v =
    (4⁻¹ * E.B u v) • (1 + idemOf E w) + J.ofV E (E.mul u v - (12⁻¹ * E.B u v) • w) := by
  ext
  · simp [idemOf]; ring
  · simp only [idemOf, J.mul_im, J.add_im, J.smul_im, J.one_im, J.ofV_im, J.ofV_re]
    module

/-- The space `ℝ(1 + p) ⊕ (V₀(p) ∩ V)`. -/
noncomputable def sqTarget (E : EiconalAlgebra ℝ V) (w : V) : Submodule ℝ E.J :=
  Submodule.span ℝ {1 + idemOf E w} ⊔ (neg E w).map (J.ofV E)

lemma sqTarget_disjoint (w : V) :
    Disjoint (Submodule.span ℝ {1 + idemOf E w}) ((neg E w).map (J.ofV E)) := by
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y, hy, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
  have h := congrArg J.re ha
  simp only [idemOf, J.smul_re, J.add_re, J.one_re, J.ofV_re] at h
  have h1 : a = 0 := by linarith
  rw [← ha, h1, zero_smul]

lemma sqMap_mem {w : V} (hw : IsIdem E w) (t : half E w ⊗[ℝ] half E w) :
    sqMap E w t ∈ sqTarget E w := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [sqMap_tmul, half_mul w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.mem_map_of_mem (hw.half_mul_half u.2 v.2))
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- The two squares of a frame: `u∘u = ¼|u|²(1+p) ± (|u|²/12)(b-c)` for `u` in `V₁₂`, `V₁₃`. -/
lemma sq_block (f : Frame E) {u : V} (hu : u ∈ f.U) :
    sqNeg E f.a u = (E.B u u / 12) • (f.b - f.c) := by
  have hc := f.U_le_neg hu
  rw [sqNeg, f.hc.neg_mul_neg hc hc, f.c_eq]
  module

variable (hE : IsCarrier E)

include hE

/-- A block is not 0. -/
lemma IsCarrier.exists_block (f : Frame E) : ∃ u ∈ f.U, 0 < E.B u u := by
  have h1 := hE.finrank_U f
  have h2 := hE.three_le
  have := hE.finite
  obtain ⟨u, hu, h⟩ := hE.exists_form_eq f.U (by omega) (c := 1) (by norm_num)
  exact ⟨u, hu, by rw [h]; norm_num⟩

/-- The squares span `ℝ(1 + p) ⊕ (V₀(p) ∩ V)`. -/
lemma IsCarrier.target_le {w : V} (hw : IsIdem E w) :
    sqTarget E w ≤ (symTensor ℝ (half E w)).map (sqMap E w) := by
  set R := (symTensor ℝ (half E w)).map (sqMap E w)
  have hs : ∀ u : half E w, J.ofV E u * J.ofV E u ∈ R := fun u =>
    ⟨u ⊗ₜ u, mem_symTensor.2 (TensorProduct.comm_tmul _ _ _ _ _), sqMap_tmul w u u⟩
  have key : ∀ f : Frame E, f.a = w → 1 + idemOf E w ∈ R ∧ J.ofV E (f.b - f.c) ∈ R := by
    rintro f rfl
    obtain ⟨u, hu, hu0⟩ := hE.exists_block f
    let f' : Frame E := f.rot.swap.rot.rot
    have ha : f'.a = f.a := rfl
    obtain ⟨v, hv, hv0⟩ := hE.exists_block f'
    have h1 := hs ⟨u, hu.1⟩
    have h2 := hs ⟨v, hv.1⟩
    rw [half_mul f.a, show E.mul u u - (12⁻¹ * E.B u u) • f.a = (E.B u u / 12) • (f.b - f.c) from
      sq_block f hu] at h1
    rw [half_mul f.a, show E.mul v v - (12⁻¹ * E.B v v) • f.a = (E.B v v / 12) • (f.c - f.b) from
      sq_block f' hv] at h2
    have h3 := R.smul_mem (E.B u u)⁻¹ h1
    have h4 := R.smul_mem (E.B v v)⁻¹ h2
    have e1 : (E.B u u)⁻¹ * E.B u u = 1 := inv_mul_cancel₀ hu0.ne'
    have e2 : (E.B v v)⁻¹ * E.B v v = 1 := inv_mul_cancel₀ hv0.ne'
    have h5 : (E.B u u)⁻¹ • ((4⁻¹ * E.B u u) • (1 + idemOf E f.a) +
        J.ofV E ((E.B u u / 12) • (f.b - f.c))) =
          (4⁻¹ : ℝ) • (1 + idemOf E f.a) + (12⁻¹ : ℝ) • J.ofV E (f.b - f.c) := by
      rw [map_smul, smul_add, smul_smul, smul_smul]
      congr 2 <;> [linear_combination 4⁻¹ * e1; linear_combination 12⁻¹ * e1]
    have h6 : (E.B v v)⁻¹ • ((4⁻¹ * E.B v v) • (1 + idemOf E f.a) +
        J.ofV E ((E.B v v / 12) • (f.c - f.b))) =
          (4⁻¹ : ℝ) • (1 + idemOf E f.a) - (12⁻¹ : ℝ) • J.ofV E (f.b - f.c) := by
      rw [map_smul, smul_add, smul_smul, smul_smul, ← neg_sub f.b, map_neg, smul_neg,
        ← sub_eq_add_neg]
      congr 2 <;> [linear_combination 4⁻¹ * e2; linear_combination 12⁻¹ * e2]
    change (E.B u u)⁻¹ • ((4⁻¹ * E.B u u) • (1 + idemOf E f.a) + _) ∈ R at h3
    change (E.B v v)⁻¹ • ((4⁻¹ * E.B v v) • (1 + idemOf E f.a) + _) ∈ R at h4
    rw [h5] at h3
    rw [h6] at h4
    constructor
    · have h7 := R.smul_mem (2 : ℝ) (add_mem h3 h4)
      convert h7 using 1; module
    · have h7 := R.smul_mem (6 : ℝ) (sub_mem h3 h4)
      convert h7 using 1; module
  refine sup_le ?_ ?_
  · obtain ⟨f, hf⟩ := hE.exists_frame hw
    rw [Submodule.span_singleton_le_iff_mem]
    exact (key f hf).1
  · rintro _ ⟨y, hy, rfl⟩
    by_cases h0 : y = 0
    · rw [h0]; exact (map_zero (J.ofV E)).symm ▸ zero_mem R
    · obtain ⟨t, ht, htt⟩ := hE.exists_unit h0 (c := 9 / 2) (by norm_num)
      have h1 := (key (frameOf hw ((neg E w).smul_mem t hy) htt) rfl).2
      have h2 : (frameOf hw ((neg E w).smul_mem t hy) htt).b -
          (frameOf hw ((neg E w).smul_mem t hy) htt).c = (2 * t) • y := by
        change (-((2⁻¹ : ℝ) • w) + t • y) - (-((2⁻¹ : ℝ) • w) - t • y) = _
        module
      rw [h2, map_smul] at h1
      exact (R.smul_mem_iff (by positivity)).1 h1

omit hE in
/-- The symmetric tensors are spanned by the squares `u ⊗ u`. -/
lemma symTensor_span {W : Type*} [AddCommGroup W] [Module ℝ W] {t : W ⊗[ℝ] W}
    (ht : t ∈ symTensor ℝ W) : t ∈ Submodule.span ℝ (Set.range fun u : W => u ⊗ₜ[ℝ] u) := by
  set S := Submodule.span ℝ (Set.range fun u : W => u ⊗ₜ[ℝ] u)
  have key : ∀ t : W ⊗[ℝ] W, t + TensorProduct.comm ℝ W W t ∈ S := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      have h : ∀ u : W, u ⊗ₜ[ℝ] u ∈ S := fun u => Submodule.subset_span ⟨u, rfl⟩
      have h1 := sub_mem (sub_mem (h (u + v)) (h u)) (h v)
      convert h1 using 1
      rw [TensorProduct.comm_tmul, add_tmul, tmul_add, tmul_add]
      abel
    | add s t hs ht =>
      have h1 := add_mem hs ht
      rw [map_add]
      convert h1 using 1; abel
  have h := S.smul_mem (2⁻¹ : ℝ) (key t)
  rw [mem_symTensor.1 ht] at h
  convert h using 1; module

omit hE in
/-- Two linear maps that agree on the squares `u ⊗ u` agree on the symmetric tensors. -/
lemma symTensor_ext {W M : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup M] [Module ℝ M]
    {φ ψ : W ⊗[ℝ] W →ₗ[ℝ] M} (h : ∀ u, φ (u ⊗ₜ u) = ψ (u ⊗ₜ u)) {t : W ⊗[ℝ] W}
    (ht : t ∈ symTensor ℝ W) : φ t = ψ t :=
  LinearMap.eqOn_span (f := φ) (g := ψ) (by rintro _ ⟨u, rfl⟩; exact h u) (symTensor_span ht)

/-- The stabilizer of `w` in `Aut(J)`, which is the stabilizer of `p`. For `n = 26` it is the group
the paper calls `Spin(9)`. -/
def idemStab (E : EiconalAlgebra ℝ V) (w : V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {g | g ∈ Aut E ∧ g w = w}
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, by
    change g (h w) = w; rw [hh.2, hg.2]⟩
  one_mem' := ⟨one_mem _, rfl⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, by
    change g.symm w = w; rw [LinearEquiv.symm_apply_eq, hg.2]⟩

/-- The action of the stabilizer of `w` on `V_½(w)`. -/
noncomputable def halfRep (E : EiconalAlgebra ℝ V) (w : V) :
    Representation ℝ (idemStab E w) (half E w) where
  toFun g := g.1.toLinearMap.restrict fun v hv => by
    have h := Aut.mem_half g.2.1 hv
    rwa [g.2.2] at h
  map_one' := rfl
  map_mul' _ _ := rfl

omit hE in
lemma halfRep_apply (w : V) (g : idemStab E w) (u : half E w) : (halfRep E w g u : V) = g.1 u := rfl

/-- The action of the stabilizer of `w` on `V_½(w) ⊗ V_½(w)`. -/
noncomputable def sqRep (E : EiconalAlgebra ℝ V) (w : V) :
    Representation ℝ (idemStab E w) (half E w ⊗[ℝ] half E w) :=
  (halfRep E w).tprod (halfRep E w)

omit hE in
lemma sqRep_tmul (w : V) (g : idemStab E w) (u v : half E w) :
    sqRep E w g (u ⊗ₜ v) = halfRep E w g u ⊗ₜ halfRep E w g v := rfl

omit hE in
lemma sqRep_sym (w : V) (g : idemStab E w) {t : half E w ⊗[ℝ] half E w}
    (ht : t ∈ symTensor ℝ (half E w)) : sqRep E w g t ∈ symTensor ℝ (half E w) := by
  have h : ∀ t, TensorProduct.comm ℝ _ _ (sqRep E w g t) =
      sqRep E w g (TensorProduct.comm ℝ _ _ t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul u v => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [mem_symTensor, h, mem_symTensor.1 ht]

omit hE in
/-- The product is equivariant. -/
lemma sqMap_equivariant (w : V) (g : idemStab E w) (t : half E w ⊗[ℝ] half E w) :
    sqMap E w (sqRep E w g t) = extend g.1 (sqMap E w t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [sqRep_tmul, sqMap_tmul, sqMap_tmul, extend_mem g.2.1]; rfl
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- The kernel of the product on `Sym² V_½(p)`. -/
noncomputable def sqKer (E : EiconalAlgebra ℝ V) (w : V) :
    Submodule ℝ (half E w ⊗[ℝ] half E w) :=
  symTensor ℝ (half E w) ⊓ LinearMap.ker (sqMap E w)

omit hE in
lemma sqKer_invariant (w : V) (g : idemStab E w) {t : half E w ⊗[ℝ] half E w}
    (ht : t ∈ sqKer E w) : sqRep E w g t ∈ sqKer E w := by
  refine ⟨sqRep_sym w g ht.1, ?_⟩
  change sqMap E w _ = 0
  rw [sqMap_equivariant, LinearMap.mem_ker.1 ht.2, map_zero]

/-- Proposition 5.4 (spinor squaring), dimensions. The Jordan product maps `Sym² V_½(p)` onto
`ℝ(1 + p) ⊕ (V₀(p) ∩ V)`, commutes with the stabilizer of `p`, and for `n = 26` the space
`Sym² V_½(p)` has dimension 136, the image has dimension `1 + 9`, and the kernel has dimension
126. -/
theorem IsCarrier.spinor_square {w : V} (hw : IsIdem E w) :
    (symTensor ℝ (half E w)).map (sqMap E w) = sqTarget E w ∧
    Disjoint (Submodule.span ℝ {1 + idemOf E w}) ((neg E w).map (J.ofV E)) ∧
    (∀ (g : idemStab E w) t, sqMap E w (sqRep E w g t) = extend g.1 (sqMap E w t)) ∧
    finrank ℝ (sqTarget E w) = 1 + finrank ℝ (neg E w) ∧
    finrank ℝ (sqTarget E w) + finrank ℝ (sqKer E w) = finrank ℝ (symTensor ℝ (half E w)) ∧
    (finrank ℝ V = 26 → finrank ℝ (symTensor ℝ (half E w)) = 136 ∧
      finrank ℝ (sqTarget E w) = 10 ∧ finrank ℝ (sqKer E w) = 126) := by
  have := hE.finite
  have h1 : (symTensor ℝ (half E w)).map (sqMap E w) = sqTarget E w :=
    le_antisymm (by rintro _ ⟨t, -, rfl⟩; exact sqMap_mem hw t) (hE.target_le hw)
  have h2 : finrank ℝ (sqTarget E w) = 1 + finrank ℝ (neg E w) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {1 + idemOf E w})
      ((neg E w).map (J.ofV E))
    have hne : 1 + idemOf E w ≠ 0 := fun h => by
      have h0 := congrArg J.re h
      simp only [idemOf, J.add_re, J.one_re, J.zero_re] at h0
      norm_num at h0
    rw [(sqTarget_disjoint w).eq_bot, finrank_bot, add_zero, finrank_span_singleton hne,
      ← (Submodule.equivMapOfInjective _ J.ofV_injective (neg E w)).finrank_eq] at h
    exact h
  have h3 : finrank ℝ (sqTarget E w) + finrank ℝ (sqKer E w) =
      finrank ℝ (symTensor ℝ (half E w)) := by
    have h := LinearMap.finrank_range_add_finrank_ker
      ((sqMap E w).domRestrict (symTensor ℝ (half E w)))
    rw [LinearMap.range_domRestrict, h1] at h
    have h4 : finrank ℝ (LinearMap.ker ((sqMap E w).domRestrict (symTensor ℝ (half E w)))) =
        finrank ℝ (sqKer E w) := by
      rw [LinearMap.ker_domRestrict, sqKer, ← Submodule.map_comap_subtype]
      exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
    rw [h4] at h
    exact h
  refine ⟨h1, sqTarget_disjoint w, sqMap_equivariant w, h2, h3, fun hn => ?_⟩
  have h4 := hE.finrank_half hw
  have h5 := hE.finrank_neg hw
  have h6 := finrank_symTensor (k := ℝ) (W := half E w)
  have h7 : finrank ℝ (half E w) = 16 := by omega
  rw [h7] at h6
  omega

/-- Proposition 5.4, multiplicity of the trivial module in `Sym² V_½(p)`: every linear form that is
invariant under the stabilizer of `p` is a multiple of the trace of the product. -/
theorem IsCarrier.square_mult_one {w : V} (hw : IsIdem E w)
    (φ : half E w ⊗[ℝ] half E w →ₗ[ℝ] ℝ) (hφ : ∀ g t, φ (sqRep E w g t) = φ t) :
    ∃ c : ℝ, ∀ t ∈ symTensor ℝ (half E w), φ t = c * E.tr (sqMap E w t) := by
  have := hE.finite
  have h1 := hE.finrank_half hw
  have h2 := hE.three_le
  obtain ⟨u, hu, hu1⟩ := hE.exists_form_eq (half E w) (by omega) (c := 1) (by norm_num)
  refine ⟨φ (⟨u, hu⟩ ⊗ₜ ⟨u, hu⟩), fun t ht => ?_⟩
  have key : ∀ v : half E w, φ (v ⊗ₜ v) = φ (⟨u, hu⟩ ⊗ₜ ⟨u, hu⟩) * E.B v v := fun v => by
    obtain ⟨g, hg, gw, gu⟩ := hE.half_sphere hw ((half E w).smul_mem (√(E.B v v)) hu) v.2 (by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hu1, mul_one]
      exact Real.mul_self_sqrt (hE.nonneg _))
    have h3 : v ⊗ₜ v = sqRep E w ⟨g, hg, gw⟩ ((√(E.B v v) • (⟨u, hu⟩ : half E w)) ⊗ₜ
        (√(E.B v v) • (⟨u, hu⟩ : half E w))) := by
      rw [sqRep_tmul]
      have h4 : halfRep E w ⟨g, hg, gw⟩ (√(E.B v v) • (⟨u, hu⟩ : half E w)) = v := Subtype.ext gu
      rw [h4]
    rw [h3, hφ, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, map_smul,
      Real.mul_self_sqrt (hE.nonneg _), smul_eq_mul, mul_comm]
  refine symTensor_ext (φ := φ)
    (ψ := φ (⟨u, hu⟩ ⊗ₜ ⟨u, hu⟩) • (E.tr ∘ₗ sqMap E w)) (fun v => ?_) ht
  rw [key, LinearMap.smul_apply, LinearMap.comp_apply, sqMap_tmul]
  simp only [EiconalAlgebra.tr_apply, J.mul_re, J.ofV_re, J.ofV_im, smul_eq_mul]
  ring

/-- Proposition 5.4, multiplicity of the module `V₀(p) ∩ V` in `Sym² V_½(p)`: every linear map from
`Sym² V_½(p)` to `V₀(p) ∩ V` that commutes with the stabilizer of `p` is a multiple of the
`V₀(p) ∩ V`-component of the product. The component of `z = sqMap t` is `z - ¾ (z.re) (1 + p)`,
with imaginary part `z.im - ¼ (z.re) w`. -/
theorem IsCarrier.square_mult_neg {w : V} (hw : IsIdem E w)
    (φ : half E w ⊗[ℝ] half E w →ₗ[ℝ] V) (hn : ∀ t, φ t ∈ neg E w)
    (hφ : ∀ g t, φ (sqRep E w g t) = g.1 (φ t)) :
    ∃ c : ℝ, ∀ t ∈ symTensor ℝ (half E w),
      φ t = c • ((sqMap E w t).im - (4⁻¹ * (sqMap E w t).re) • w) := by
  obtain ⟨f, rfl⟩ := hE.exists_frame hw
  obtain ⟨u, hu, hu0⟩ := hE.exists_block f
  let u₀ : half E f.a := ⟨u, hu.1⟩
  -- the value at `u ⊗ u` is a multiple of `b - c`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, φ (u₀ ⊗ₜ u₀) = r • sqNeg E f.a u := by
    obtain ⟨y, hy, h⟩ := f.neg_decomp (hn (u₀ ⊗ₜ u₀))
    obtain ⟨hc, ha, hb⟩ := refl_frame f.rot.rot
    have hc : refl f.hc f.c = f.c := hc
    have ha : refl f.hc f.a = f.a := ha
    have hb : refl f.hc f.b = f.b := hb
    have h1 := hφ ⟨refl f.hc, refl_mem f.hc, ha⟩ (u₀ ⊗ₜ u₀)
    have h2 : halfRep E f.a ⟨refl f.hc, refl_mem f.hc, ha⟩ u₀ = u₀ :=
      Subtype.ext (reflMap_neg f.hc (f.U_le_neg hu))
    rw [sqRep_tmul, h2, h] at h1
    change _ = refl f.hc _ at h1
    rw [map_add, map_smul, map_sub, hb, hc,
      show refl f.hc y = -y from reflMap_half f.hc hy.2] at h1
    have h3 : y = 0 := by
      have h4 : (2 : ℝ) • y = 0 := by linear_combination (norm := module) h1
      exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
    refine ⟨E.B f.b (φ (u₀ ⊗ₜ u₀)) / 9 * (12 / E.B u u), ?_⟩
    rw [sq_block f hu, smul_smul, mul_assoc, div_mul_div_cancel₀ hu0.ne',
      div_self (by norm_num), mul_one]
    conv_lhs => rw [h, h3, add_zero]
  refine ⟨r, fun t ht => ?_⟩
  let ψ : half E f.a ⊗[ℝ] half E f.a →ₗ[ℝ] V :=
    r • ((J.imL E) ∘ₗ sqMap E f.a - ((4⁻¹ : ℝ) • (3⁻¹ : ℝ) • E.tr ∘ₗ sqMap E f.a).smulRight f.a)
  have hψ : ∀ t, ψ t = r • ((sqMap E f.a t).im - (4⁻¹ * (sqMap E f.a t).re) • f.a) := fun t => by
    simp [ψ]
  rw [← hψ]
  refine symTensor_ext (φ := φ) (ψ := ψ) (fun v => ?_) ht
  have h1 : ψ (v ⊗ₜ v) = r • sqNeg E f.a v := by
    rw [hψ, sqMap_tmul, sqNeg]
    simp only [J.mul_im, J.mul_re, J.ofV_re, J.ofV_im]
    congr 2
    · simp
    · congr 1; ring
  rw [h1]
  have hs : 0 ≤ E.B v v / E.B u u := div_nonneg (hE.nonneg _) hu0.le
  obtain ⟨g, hg, gw, gu⟩ := hE.half_sphere f.ha
    ((half E f.a).smul_mem (√(E.B v v / E.B u u)) hu.1) v.2 (by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, Real.mul_self_sqrt hs, div_mul_cancel₀ _ hu0.ne'])
  have h3 : v ⊗ₜ v = sqRep E f.a ⟨g, hg, gw⟩ ((√(E.B v v / E.B u u) • u₀) ⊗ₜ
      (√(E.B v v / E.B u u) • u₀)) := by
    rw [sqRep_tmul]
    have h4 : halfRep E f.a ⟨g, hg, gw⟩ (√(E.B v v / E.B u u) • u₀) = v := Subtype.ext gu
    rw [h4]
  have h5 : sqNeg E f.a v = g ((E.B v v / E.B u u) • sqNeg E f.a u) := by
    have h6 := sqNeg_map hg f.a (√(E.B v v / E.B u u) • u)
    rw [gw, gu] at h6
    rw [h6, sqNeg_smul, Real.sq_sqrt hs]
  rw [h3, hφ, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, map_smul,
    Real.mul_self_sqrt hs, hr, h5]
  change g _ = _
  rw [← map_smul]
  congr 1
  rw [smul_comm]

end Real

end Albert27
