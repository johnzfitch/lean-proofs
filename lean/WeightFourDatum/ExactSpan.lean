/-
"The Weight-Four Datum", Lemma 4.1 for the carriers with a field `B` in the **273**: there the span
of the descendants and composites has exactly the content `{1, 26, 52, 273, 324}`.

`CompositeSpan.lean` shows that the span `M` is a sum of images of copies of `1`, `V`, `𝔣₄`, the
**273** and `S324`. Here it is proved that the maps in question commute with `F₄`
(`span_maps_equivariant`, `transl_B_equivariant`), and that the five modules do occur in the
carriers of Theorem 5.3 of "The Albert-Griess Carrier" if the central charge `c` is not `-6`
(`span_exact`). The vectors `L_{-1}² w`, `L_{-1}² X_a`, `L_{-1} A_D`, `L_{-1} B_u` are not zero
because `w`, `X_a`, `A_D`, `B_u` have nonzero weights. For the **324** one applies `X_a(3)`: if `x`
in `S324` is the sum of the `c ⊗ d`, then

  `X_a(3) ∑ X_c(-1) X_d = (2 r + 4 m - 1/6) ∑ ⟨a, c⟩ X_d`,

where `r`, `m` are the constants of `XProducts`. With `r = c/24` and `m = 1/6` the factor is
`(c + 6)/12`.
-/
import WeightFourDatum.CompositeSpan

namespace WeightFourDatum

noncomputable section

open Albert VertexAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The maps commute with `F₄` -/

lemma onV_adj (g : F4) (x y : V) :
    (inner ℝ (F4.onV g x) y : ℝ) = inner ℝ x (F4.onV g⁻¹ y) := by
  have h : F4.onV g (F4.onV g⁻¹ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  conv_lhs => rw [← h]
  exact F4.inner_map g x _

/-- `∑ β(g vᵢ, g vᵢ) = ∑ β(vᵢ, vᵢ)` for an orthonormal basis `vᵢ` of `V`. -/
lemma sum_onV {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] (v : OrthonormalBasis ι ℝ V)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] M) (g : F4) :
    ∑ i, β (F4.onV g (v i)) (F4.onV g (v i)) = ∑ i, β (v i) (v i) := by
  have h := sum_adj v (β ∘ₗ F4.onV g) (onV_adj g)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]

/-- The tensor `t₀` is invariant and the map `c ↦ ∑ vᵢ ⊗ (vᵢ * c)` is equivariant. -/
theorem onVV_tens (g : F4) :
    onVV g tens0 = tens0 ∧ ∀ c, onVV g (tens26 c) = tens26 (F4.onV g c) := by
  constructor
  · rw [tens0, map_sum]
    exact sum_onV _ (TensorProduct.mk ℝ V V) g
  · intro c
    rw [tens26_apply, tens26_apply, map_sum]
    have h := sum_onV (stdOrthonormalBasis ℝ V)
      ((TensorProduct.mk ℝ V V).compl₂ (starV.flip (F4.onV g c))) g
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    rw [onVV_tmul, onV_starV]; rfl

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]
variable {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U} {w : U} {r m : ℝ}
variable {ρ : Representation ℝ F4 U}

lemma Acts.compX (hρ : Acts ρ X A w) (g : F4) (x : V ⊗[ℝ] V) :
    ρ g (WeightFourDatum.compX X x) = WeightFourDatum.compX X (onVV g x) := by
  have h : ρ g ∘ₗ WeightFourDatum.compX X = WeightFourDatum.compX X ∘ₗ onVV g :=
    TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, onVV_tmul, compX_tmul, compX_tmul, hρ.prod,
        hρ.X, hρ.X]
  exact LinearMap.congr_fun h x

/-- The generators in `composite_span` are images of `1`, `V`, `S324` and `𝔣₄` under maps that
commute with `F₄`. For the **273** see `transl_B_equivariant`. -/
theorem span_maps_equivariant (hρ : Acts ρ X A w) (g : F4) :
    ρ g (prod (-1) w w) = prod (-1) w w ∧ ρ g (transl (transl w)) = transl (transl w) ∧
    ρ g (compX X tens0) = compX X tens0 ∧
    (∀ a, ρ g (prod (-1) w (X a)) = prod (-1) w (X (F4.onV g a))) ∧
    (∀ a, ρ g (transl (transl (X a))) = transl (transl (X (F4.onV g a)))) ∧
    (∀ c, ρ g (compX X (tens26 c)) = compX X (tens26 (F4.onV g c))) ∧
    (∀ x ∈ S324, onVV g x ∈ S324 ∧ ρ g (compX X x) = compX X (onVV g x)) ∧
    ∀ D, ρ g (transl (A D)) = transl (A (F4.onF g D)) := by
  refine ⟨by rw [hρ.prod, hρ.w], by rw [hρ.transl, hρ.transl, hρ.w], ?_, fun a => ?_, fun a => ?_,
    fun c => ?_, fun x hx => ⟨onVV_S324 g hx, hρ.compX g x⟩, fun D => by rw [hρ.transl, hρ.A]⟩
  · rw [hρ.compX, (onVV_tens g).1]
  · rw [hρ.prod, hρ.w, hρ.X]
  · rw [hρ.transl, hρ.transl, hρ.X]
  · rw [hρ.compX, (onVV_tens g).2]

/-- The map `u ↦ L_{-1} B_u` on the **273** commutes with `F₄`. This follows from the relation for
the composites; no equivariance of `B` is assumed. -/
theorem transl_B_equivariant (h : XProducts X A B w r m) (hρ : Acts ρ X A w) (g : F4)
    (x : ⋀[ℝ]^2 V) : ρ g (transl (B (pi273 x))) = transl (B (pi273 (F4.on2 g x))) := by
  have h1 : ρ g ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ B ∘ₗ pi273 =
      (transl : U →ₗ[ℝ] U) ∘ₗ B ∘ₗ pi273 ∘ₗ F4.on2 g := wedge2_ext fun a b => by
    have h2 : ∀ a b : V, transl (B (pi273 (wedge2 a b))) =
        prod (-1) (X a) (X b) - prod (-1) (X b) (X a) - transl (A (dd (a : Albert) b)) :=
      fun a b => by rw [composite_commutator h, add_sub_cancel_left]
    simp only [LinearMap.comp_apply]
    rw [F4.on2_wedge2, h2, h2, map_sub, map_sub, hρ.prod, hρ.prod, hρ.X, hρ.X, hρ.transl, hρ.A,
      F4.onF_dd]
    rfl
  exact LinearMap.congr_fun h1 x

/-! ### The 324 -/

/-- The contraction `c ⊗ d ↦ ⟨a, c⟩ d`. -/
def contrV (a : V) : V ⊗[ℝ] V →ₗ[ℝ] V :=
  TensorProduct.lift ((LinearMap.lsmul ℝ V : ℝ →ₗ[ℝ] V →ₗ[ℝ] V) ∘ₗ innerₗ V a)

@[simp] lemma contrV_tmul (a c d : V) : contrV a (c ⊗ₜ[ℝ] d) = (inner ℝ a c : ℝ) • d := rfl

/-- A tensor whose contractions are all zero is zero. -/
lemma eq_zero_of_contrV {x : V ⊗[ℝ] V} (hx : ∀ a, contrV a x = 0) : x = 0 := by
  let v := stdOrthonormalBasis ℝ V
  have h : (LinearMap.id : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V) =
      ∑ i, TensorProduct.mk ℝ V V (v i) ∘ₗ contrV (v i) := TensorProduct.ext' fun c d => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, contrV_tmul, TensorProduct.mk_apply, LinearMap.id_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    rw [v.sum_repr' c]
  have h1 := LinearMap.congr_fun h x
  rw [LinearMap.sum_apply, Finset.sum_eq_zero fun i _ => by
    rw [LinearMap.comp_apply, hx, map_zero]] at h1
  exact h1

/-- The product `X_a(3) X_c(-1) X_d`. The hypotheses are the products `A_D(2) X_a = X_{Da}` and
`B_u(2) X_a = 0` of Theorem 5.3 of the companion paper, and that `w_(1) X_a = 2 X_a`. -/
lemma prod_three_comp (h : XProducts X A B w r m) (hw : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hA : ∀ (D : f4) (a : V), prod 2 (A D) (X a) = X (act D a))
    (hB : ∀ u a, prod 2 (B u) (X a) = 0) (a c d : V) :
    prod 3 (X a) (prod (-1) (X c) (X d)) = X ((r * inner ℝ a d : ℝ) • c +
      ((r + 4 * m) * inner ℝ a c : ℝ) • d + (2 : ℝ) • starV (starV a c) d +
      act (dd (a : Albert) c) d) + (2 * m * inner ℝ (starV a c) d : ℝ) • w := by
  rw [commutator 3 (-1) (X a) (X c) (X d) (N := 4) fun k hk => h.prod_ge_four k a c (by simpa)]
  have c2 : Ring.choose (3 : ℤ) 2 = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
  have c3 : Ring.choose (3 : ℤ) 3 = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, h.prod_zero, h.prod_one, h.prod_two, h.prod_three, c2, c3,
    Ring.choose_zero_right, Ring.choose_one_right, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, transl_prod, hA, hB, map_zero, LinearMap.zero_apply, smul_zero, add_zero,
    show (3 + -1 - 0 : ℤ) = 2 from rfl, show (3 + -1 - 1 : ℤ) = 1 from rfl,
    show (3 + -1 - 3 : ℤ) = -1 from rfl, show (2 - 1 : ℤ) = 1 from rfl, prod_vac, vac_prod, hw,
    ite_true, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  module

/-- `X_a(3)` on the composites from `S324`:
`X_a(3) ∑ X_c(-1) X_d = (2 r + 4 m - 1/6) ∑ ⟨a, c⟩ X_d` if `∑ c ⊗ d` lies in `S324`. -/
theorem prod_three_S324 (h : XProducts X A B w r m) (hw : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hA : ∀ (D : f4) (a : V), prod 2 (A D) (X a) = X (act D a))
    (hB : ∀ u a, prod 2 (B u) (X a) = 0) (a : V) {x : V ⊗[ℝ] V} (hx : x ∈ S324) :
    prod 3 (X a) (compX X x) = (2 * r + 4 * m - 6⁻¹ : ℝ) • X (contrV a x) := by
  -- the map `c ⊗ d ↦ c * (d * a)`
  obtain ⟨Q, hQ⟩ : ∃ Q : V ⊗[ℝ] V →ₗ[ℝ] V, ∀ c d, Q (c ⊗ₜ[ℝ] d) = starV c (starV d a) :=
    ⟨mulV ∘ₗ TensorProduct.map LinearMap.id (starV.flip a), fun c d => by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, mulV_tmul, LinearMap.id_apply,
        LinearMap.flip_apply]⟩
  obtain ⟨h1, h2, h3⟩ := mem_S324.1 hx
  -- `2 Q = ⅓ ⟨a, ·⟩` on `S324`
  have e1 : Q + Q ∘ₗ swapV + starV a ∘ₗ mulV = (6⁻¹ : ℝ) • (contrV a + contrV a ∘ₗ swapV +
      (LinearMap.toSpanSingleton ℝ V a) ∘ₗ formV) := TensorProduct.ext' fun c d => by
    have h4 := starV_polar a c d
    simp only [LinearMap.add_apply, LinearMap.comp_apply, swapV_tmul, hQ, mulV_tmul,
      LinearMap.smul_apply, contrV_tmul, formV_tmul, LinearMap.toSpanSingleton_apply]
    rw [starV_comm c a, real_inner_comm d a]
    linear_combination (norm := module) h4
  have e2 := LinearMap.congr_fun e1 x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, h1, h2, h3, map_zero,
    add_zero] at e2
  -- the product
  have e3 : prod 3 (X a) ∘ₗ compX X = X ∘ₗ ((r - 3⁻¹ : ℝ) • (contrV a ∘ₗ swapV) +
      (r + 4 * m : ℝ) • contrV a + (2 : ℝ) • (Q ∘ₗ swapV) + starV a ∘ₗ mulV - Q +
      (3⁻¹ : ℝ) • ((LinearMap.toSpanSingleton ℝ V a) ∘ₗ formV)) +
      (2 * m : ℝ) • (LinearMap.toSpanSingleton ℝ U w ∘ₗ innerₗ V a ∘ₗ mulV) :=
    TensorProduct.ext' fun c d => by
      have h4 : (inner ℝ (starV a c) d : ℝ) = inner ℝ a (starV c d) := by
        rw [starV_comm, starV_symm, real_inner_comm, starV_symm, real_inner_comm]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, swapV_tmul, hQ,
        mulV_tmul, LinearMap.smul_apply, contrV_tmul, formV_tmul, LinearMap.toSpanSingleton_apply,
        compX_tmul, prod_three_comp h hw hA hB, act_dd_starV, innerₗ_apply_apply]
      rw [h4, starV_comm (starV a c) d, starV_comm a c, starV_comm a d]
      simp only [map_add, map_sub, map_smul]
      module
  have e4 := LinearMap.congr_fun e3 x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    h1, h2, h3, map_zero, smul_zero, add_zero] at e4
  have e5 : Q x = (6⁻¹ : ℝ) • contrV a x := by
    linear_combination (norm := module) (2⁻¹ : ℝ) • e2
  rw [e4, e5]
  simp only [map_add, map_sub, map_smul]
  module

/-! ### The exact content -/

/-- A vector `u` of nonzero weight has `L_{-1} u ≠ 0`, so an injective map into a space of nonzero
weight stays injective after `L_{-1}`. -/
lemma transl_comp_injective {E : Type*} [AddCommGroup E] [Module ℝ E] {F : E →ₗ[ℝ] U}
    (hF : Function.Injective F) {l : ℝ} (hl : l ≠ 0) (hw : ∀ u, prod 1 w (F u) = l • F u) :
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ F) := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => ?_)
  exact hF ((eq_zero_of_transl_eq_zero hl (hw u) hu).trans (map_zero F).symm)

/-- `L_{-1}` raises the weight by one. -/
lemma weight_transl (hw0 : ∀ u, prod 0 w u = transl u) {u : U} {l : ℝ}
    (hu : prod 1 w u = l • u) : prod 1 w (transl u) = (l + 1) • transl u := by
  have h := transl_prod_right 1 w u
  rw [transl_prod, one_smul, sub_self, hw0, hu, map_smul] at h
  linear_combination (norm := module) -h

/-- Lemma 4.1 for the carriers with a field `B`. Let `w` be a vector with `w_(0) = L_{-1}` and
`w_(1) w = 2 w`, let `X`, `A`, `B` be injective of the weights 2, 3, 3, with `A_D(2) X_a = X_{Da}`
and `B_u(2) X_a = 0`, and let `2 r + 4 m ≠ 1/6`. Then all the modules in `composite_span` occur in
the span `M`: `L_{-1}² w ≠ 0`, and the maps `a ↦ L_{-1}² X_a`, `D ↦ L_{-1} A_D`, `u ↦ L_{-1} B_u`
and `∑ c ⊗ d ↦ ∑ X_c(-1) X_d` on `V`, `𝔣₄`, the **273** and `S324` are injective. So the content of
`M` is exactly `{1, 26, 52, 273, 324}`.

The hypotheses are those of the carriers in Theorem 5.3 of "The Albert-Griess Carrier" with the
central charge `c`, where `r = c/24` and `m = 1/6`; the last one says `c ≠ -6`. That such carriers
exist is not proved here. -/
theorem span_exact (h : XProducts X A B w r m) (hX : Function.Injective X)
    (hA : Function.Injective A) (hB : Function.Injective B)
    (hw0 : ∀ u, prod 0 w u = transl u) (hww : prod 1 w w = (2 : ℝ) • w)
    (hwX : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a) (hwA : ∀ D, prod 1 w (A D) = (3 : ℝ) • A D)
    (hwB : ∀ u, prod 1 w (B u) = (3 : ℝ) • B u)
    (hA2 : ∀ (D : f4) (a : V), prod 2 (A D) (X a) = X (act D a))
    (hB2 : ∀ u a, prod 2 (B u) (X a) = 0) (hr : 2 * r + 4 * m ≠ 6⁻¹) :
    transl (transl w) ≠ 0 ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ A) ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ B) ∧ ∀ x ∈ S324, compX X x = 0 → x = 0 := by
  refine ⟨fun h0 => ?_, ?_, transl_comp_injective hA three_ne_zero hwA,
    transl_comp_injective hB three_ne_zero hwB, fun x hx h0 => ?_⟩
  · have h1 : w = 0 := eq_zero_of_transl_eq_zero two_ne_zero hww
      (eq_zero_of_transl_eq_zero (w := w) (r := 2 + 1) (by norm_num) (weight_transl hw0 hww) h0)
    obtain ⟨a, ha⟩ : ∃ a : V, a ≠ 0 := by
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_V]; norm_num)
      exact exists_ne 0
    have h2 := hwX a
    rw [h1, map_zero, LinearMap.zero_apply, eq_comm, smul_eq_zero, or_iff_right two_ne_zero] at h2
    exact ha (hX (h2.trans (map_zero X).symm))
  · exact transl_comp_injective (l := 2 + 1) (transl_comp_injective hX two_ne_zero hwX)
      (by norm_num) fun a => weight_transl hw0 (hwX a)
  · refine eq_zero_of_contrV fun a => hX ?_
    have h1 := prod_three_S324 h hwX hA2 hB2 a hx
    rw [h0, map_zero, eq_comm, smul_eq_zero, or_iff_right (sub_ne_zero.2 hr)] at h1
    rw [h1, map_zero]

end

end WeightFourDatum
