/-
"The Weight-Four Datum", Lemma 4.1 (Composite and descendant span).

The lemma says that the `L_{-1}`-descendants of `ω`, `X`, `A`, `B` and the `X × X` composites of
weight four span a space with content in `{1, 26, 52, 273, 324}`, and that its **273** consists of
the `L_{-1} B_u`. Before its correction the paper said "exactly the content `{1, 26, 52, 324}`", for
the fields `X` and `A` alone; that is false, see the last point. Here `U` is a vertex algebra with
fields `X_a`, `A_D`, a vector `w` (the paper's `ω`) and a field `B` in the **273**, with the
products `X_a(n) X_b` of the carriers for `n ≥ 0` (`XProducts`). `B = 0` is allowed; the carriers
that exist have `B ≠ 0`. The span `M` is that of the vectors in the paper's proof: `X_a(-1) X_b`,
`w(-1) w`, `w(-1) X_a`, `L_{-1}² X_a`, `L_{-1}² w`, `L_{-1} A_D`, and `L_{-1} B_u` (`fourSpan`).
Proved are

* `X_a(-1) X_b - X_b(-1) X_a = L_{-1} A_{D_{a,b}} + L_{-1} B_{π(a ∧ b)}` (`composite_commutator`);
* `M` is a sum of images of copies of `1`, `V`, `𝔣₄`, the **273** and `S324`, and the **273** is not
  needed for `B = 0` (`composite_span`). If `F₄` acts, then every equivariant map from `M` to a
  representation on which `C₂` is a scalar different from `0, 12, 18, 24, 26` is zero, and for
  `B = 0` this holds for `24` too (`no_other_channel`). In particular `M` contains no **1053**, and
  no **273** if `B = 0` (`no_1053`, `no_273`). So the content is contained in `{1, 26, 52, 324}` for
  `B = 0`, and in `{1, 26, 52, 273, 324}` in general;
* it is never exactly `{1, 26, 52, 324}`. For `B = 0` the relation for `X_a(0) X_b` forces
  `L_{-1} A_D = 0` (`transl_A_eq_zero`), so the **52** does not occur (`no_52`). If the `X_a` and
  `A_D` also have the weights 2 and 3 with respect to `w`, then they are zero, and `M` is spanned by
  `w(-1) w` and `L_{-1}² w` (`span_minimal`). For `B ≠ 0` the composites contain the vectors
  `L_{-1} B_u` (`transl_B_mem`), which are not all zero if the `B_u` have a nonzero weight
  (`transl_B_ne_zero`), so the **273** occurs.
-/
import WeightFourDatum.NoCarrier
import WeightFourDatum.SymSquareV

namespace WeightFourDatum

noncomputable section

open Albert VertexAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]

/-- The products `X_a(n) X_b` for `n ≥ 0`, as in Theorem 5.3 of "The Albert-Griess Carrier", with
the constants `r` and `m` left free. There `r = c/24` and `m = 1/6`, and `B` is the field in the
**273** that Proposition 7.4 speaks of. The fields `X` and `A` alone are the case `B = 0`. -/
structure XProducts (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B : W273 →ₗ[ℝ] U) (w : U) (r m : ℝ) :
    Prop where
  prod_ge_four : ∀ (n : ℤ) (a b : V), 4 ≤ n → prod n (X a) (X b) = 0
  prod_three : ∀ a b : V, prod 3 (X a) (X b) = (r * inner ℝ a b : ℝ) • vac
  prod_two : ∀ a b : V, prod 2 (X a) (X b) = 0
  prod_one : ∀ a b : V, prod 1 (X a) (X b) = X (starV a b) + (m * inner ℝ a b : ℝ) • w
  prod_zero : ∀ a b : V, prod 0 (X a) (X b) = (2⁻¹ : ℝ) • transl (X (starV a b) +
    (m * inner ℝ a b : ℝ) • w) + A (dd (a : Albert) b) + B (pi273 (wedge2 a b))

variable {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U} {w : U} {r m : ℝ}

/-- The antisymmetric part of the composite `X_a(-1) X_b`:
`X_a(-1) X_b - X_b(-1) X_a = L_{-1} A_{D_{a,b}} + L_{-1} B_{π(a ∧ b)}`. -/
theorem composite_commutator (h : XProducts X A B w r m) (a b : V) :
    prod (-1) (X a) (X b) - prod (-1) (X b) (X a) =
      transl (A (dd (a : Albert) b)) + transl (B (pi273 (wedge2 a b))) := by
  have h1 := skew (-1) (X a) (X b) (N := 5) fun k hk => h.prod_ge_four k a b (by omega)
  have he : ((-1 : ℤ).negOnePow : ℤ) = -1 := by
    rw [Int.negOnePow_odd (-1) (by decide)]; rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, he, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, show (-1 + 1 : ℤ) = 0 from rfl, show (-1 + 2 : ℤ) = 1 from rfl,
    show (-1 + 3 : ℤ) = 2 from rfl, show (-1 + 4 : ℤ) = 3 from rfl, h.prod_zero, h.prod_one,
    h.prod_two, h.prod_three, map_zero, map_smul, pow_succ, pow_zero, Module.End.mul_apply,
    Module.End.one_apply, transl_vac, smul_zero, add_zero, zero_add, one_mul, map_add,
    Nat.factorial] at h1
  rw [h1]
  push_cast
  module

/-! ### The span -/

/-- The composites `X_a(-1) X_b`, as a linear map on `V ⊗ V`. -/
def compX (X : V →ₗ[ℝ] U) : V ⊗[ℝ] V →ₗ[ℝ] U :=
  TensorProduct.lift ((prod (-1) ∘ₗ X).compl₂ X)

@[simp] lemma compX_tmul (a b : V) : compX X (a ⊗ₜ[ℝ] b) = prod (-1) (X a) (X b) := rfl

/-- The span `M` of the `X × X` composites and of the other vectors of weight four in the paper's
proof: the composites `w(-1) w`, `w(-1) X_a` and the descendants `L_{-1}² X_a`, `L_{-1}² w`,
`L_{-1} A_D`, `L_{-1} B_u`. -/
def fourSpan (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B : W273 →ₗ[ℝ] U) (w : U) : Submodule ℝ U :=
  LinearMap.range (compX X) ⊔ Submodule.span ℝ {prod (-1) w w, transl (transl w)} ⊔
    LinearMap.range (prod (-1) w ∘ₗ X) ⊔
      LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) ⊔
        LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ A) ⊔ LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ B)

/-- The kinds of generators of `M`. -/
lemma mem_fourSpan (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B : W273 →ₗ[ℝ] U) (w : U) :
    (∀ x, compX X x ∈ fourSpan X A B w) ∧ prod (-1) w w ∈ fourSpan X A B w ∧
      transl (transl w) ∈ fourSpan X A B w ∧ (∀ a, prod (-1) w (X a) ∈ fourSpan X A B w) ∧
      (∀ a, transl (transl (X a)) ∈ fourSpan X A B w) ∧
      (∀ D, transl (A D) ∈ fourSpan X A B w) ∧ ∀ u, transl (B u) ∈ fourSpan X A B w := by
  refine ⟨fun x => ?_, ?_, ?_, fun a => ?_, fun a => ?_, fun D => ?_, fun u => ?_⟩
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨x, rfl⟩))))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (by simp))))))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (by simp))))))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_right ⟨a, rfl⟩)))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨a, rfl⟩))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨D, rfl⟩)
  · exact Submodule.mem_sup_right ⟨u, rfl⟩

/-- Induction over the generators of `M`. -/
lemma fourSpan_le {S : Submodule ℝ U} (h1 : ∀ a b, prod (-1) (X a) (X b) ∈ S)
    (h2 : prod (-1) w w ∈ S) (h3 : transl (transl w) ∈ S) (h4 : ∀ a, prod (-1) w (X a) ∈ S)
    (h5 : ∀ a, transl (transl (X a)) ∈ S) (h6 : ∀ D, transl (A D) ∈ S)
    (h7 : ∀ u, transl (B u) ∈ S) : fourSpan X A B w ≤ S := by
  refine sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact h1 a b
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact h2
    · exact h3
  · rintro _ ⟨a, rfl⟩; exact h4 a
  · rintro _ ⟨a, rfl⟩; exact h5 a
  · rintro _ ⟨D, rfl⟩; exact h6 D
  · rintro _ ⟨u, rfl⟩; exact h7 u

/-- The summands of `M` other than the images of `𝔣₄` and of the **273**. -/
def fourSpan0 (X : V →ₗ[ℝ] U) (w : U) : Submodule ℝ U :=
  Submodule.span ℝ {prod (-1) w w, transl (transl w), compX X tens0} ⊔
    LinearMap.range (prod (-1) w ∘ₗ X) ⊔
      LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) ⊔
        LinearMap.range (compX X ∘ₗ tens26) ⊔ S324.map (compX X)

/-- Lemma 4.1, first part. The span `M` is the sum of the images of three copies of the trivial
module, spanned by `w(-1) w`, `L_{-1}² w`, `∑ Xᵢ(-1) Xᵢ`, of three copies of `V`, by the
maps `w(-1) X_c`, `L_{-1}² X_c`, `∑ Xᵢ(-1) X_{vᵢ * c}`, and of the space `S324` of dimension 324
(`fourSpan0`), of `𝔣₄`, by `L_{-1} A_D`, and of the **273**, by `L_{-1} B_u`. Hence the content of
`M` is contained in `{1, 26, 52, 324}` if there is no field `B`, and in `{1, 26, 52, 273, 324}`
otherwise. It is never exactly the first set (`no_52`, `transl_B_ne_zero`). -/
theorem composite_span (h : XProducts X A B w r m) : fourSpan X A B w = fourSpan0 X w ⊔
    LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ A) ⊔ LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ B) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := mem_fourSpan X A B w
  have hl : ∀ {x}, x ∈ fourSpan0 X w → x ∈ fourSpan0 X w ⊔
      LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ A) ⊔ LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ B) :=
    fun hx => Submodule.mem_sup_left (Submodule.mem_sup_left hx)
  have hs : ∀ {x}, x ∈ ({prod (-1) w w, transl (transl w), compX X tens0} : Set U) →
      x ∈ fourSpan0 X w := fun hx => Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span hx))))
  apply le_antisymm
  · refine fourSpan_le (fun a b => ?_) (hl (hs (by simp))) (hl (hs (by simp))) (fun a => hl ?_)
      (fun a => hl ?_) (fun D => ?_) fun u => ?_
    · have h1 : compX X (a ⊗ₜ[ℝ] b) = (2⁻¹ : ℝ) • transl (A (dd (a : Albert) b)) +
          (2⁻¹ : ℝ) • transl (B (pi273 (wedge2 a b))) +
          compX X ((2⁻¹ : ℝ) • (a ⊗ₜ[ℝ] b + b ⊗ₜ[ℝ] a)) := by
        rw [← smul_add, ← composite_commutator h a b, map_smul, map_add, compX_tmul, compX_tmul]
        module
      obtain ⟨u, hu, h2⟩ := sym_decomp (x := (2⁻¹ : ℝ) • (a ⊗ₜ[ℝ] b + b ⊗ₜ[ℝ] a)) (by
        rw [map_smul, map_add, swapV_tmul, swapV_tmul, add_comm])
      rw [← compX_tmul, h1, h2, map_add, map_add, map_smul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (hl (Submodule.add_mem _
        (Submodule.add_mem _ ?_ ?_) ?_))
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨_, rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨_, rfl⟩)
      · exact Submodule.smul_mem _ _ (hs (by simp))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨_, rfl⟩)
      · exact Submodule.mem_sup_right ⟨u, hu, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right ⟨a, rfl⟩)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨a, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨D, rfl⟩)
    · exact Submodule.mem_sup_right ⟨u, rfl⟩
  · refine sup_le (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl | rfl)
      · exact g2
      · exact g3
      · exact g1 _
    · rintro _ ⟨a, rfl⟩; exact g4 a
    · rintro _ ⟨a, rfl⟩; exact g5 a
    · rintro _ ⟨a, rfl⟩; exact g1 _
    · rintro _ ⟨x, -, rfl⟩; exact g1 x
    · rintro _ ⟨D, rfl⟩; exact g6 D
    · rintro _ ⟨u, rfl⟩; exact g7 u

/-- The vectors `L_{-1} B_u`, `u` in the **273**, are combinations of the antisymmetrized composites
`X_a(-1) X_b - X_b(-1) X_a`. -/
theorem transl_B_mem (h : XProducts X A B w r m) (u : W273) : transl (B u) ∈
    Submodule.span ℝ {x | ∃ a b : V, x = prod (-1) (X a) (X b) - prod (-1) (X b) (X a)} := by
  let S := Submodule.span ℝ {x : U | ∃ a b : V,
    x = prod (-1) (X a) (X b) - prod (-1) (X b) (X a)}
  have h1 : ∀ x : ⋀[ℝ]^2 V, transl (A (D2 x)) + transl (B (pi273 x)) ∈ S := fun x => by
    have hx : x ∈ Submodule.span ℝ {x | ∃ a b : V, x = wedge2 a b} := by
      rw [span_wedge2]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      rw [D2_wedge2, ← composite_commutator h]
      exact Submodule.subset_span ⟨a, b, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add]
      convert S.add_mem hx hy using 1
      abel
    | smul c x _ hx =>
      simp only [map_smul, ← smul_add]
      exact S.smul_mem c hx
  have h2 := h1 u
  have h3 : pi273 (u : ⋀[ℝ]^2 V) = u := Subtype.ext (by
    rw [coe_pi273, LinearMap.mem_ker.1 u.2, map_zero, smul_zero, sub_zero])
  rwa [LinearMap.mem_ker.1 u.2, map_zero, map_zero, zero_add, h3] at h2

/-! ### Equivariant maps -/

/-- `F₄` acts on `U` by automorphisms of the vertex algebra, the fields `X` and `A` are equivariant,
and `w` is invariant. -/
structure Acts (ρ : Representation ℝ F4 U) (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (w : U) : Prop where
  prod : ∀ g n a b, ρ g (prod n a b) = VertexAlgebra.prod n (ρ g a) (ρ g b)
  vac : ∀ g, ρ g VertexAlgebra.vac = VertexAlgebra.vac
  X : ∀ g a, ρ g (X a) = X (F4.onV g a)
  A : ∀ g D, ρ g (A D) = A (F4.onF g D)
  w : ∀ g, ρ g w = w

variable {ρ : Representation ℝ F4 U}

lemma Acts.transl (hρ : Acts ρ X A w) (g : F4) (u : U) :
    ρ g (VertexAlgebra.transl u) = VertexAlgebra.transl (ρ g u) := by
  rw [transl_apply, transl_apply, hρ.prod, hρ.vac]

/-- `M` is invariant. For the vectors `L_{-1} B_u` this follows from `transl_B_mem`, and no
equivariance of `B` is assumed. -/
lemma Acts.fourSpan (h : XProducts X A B w r m) (hρ : Acts ρ X A w) (g : F4) {x : U}
    (hx : x ∈ fourSpan X A B w) : ρ g x ∈ fourSpan X A B w := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := mem_fourSpan X A B w
  have h1 : ∀ a b, VertexAlgebra.prod (-1) (X a) (X b) ∈
      (WeightFourDatum.fourSpan X A B w).comap (ρ g) := fun a b => by
    rw [Submodule.mem_comap, hρ.prod, hρ.X, hρ.X]; exact g1 (_ ⊗ₜ[ℝ] _)
  refine (fourSpan_le (S := (WeightFourDatum.fourSpan X A B w).comap (ρ g)) h1 ?_ ?_
    (fun a => ?_) (fun a => ?_) (fun D => ?_) (fun u => ?_) : _ ≤ _) hx
  · rw [Submodule.mem_comap, hρ.prod, hρ.w]; exact g2
  · rw [Submodule.mem_comap, hρ.transl, hρ.transl, hρ.w]; exact g3
  · rw [Submodule.mem_comap, hρ.prod, hρ.w, hρ.X]; exact g4 _
  · rw [Submodule.mem_comap, hρ.transl, hρ.transl, hρ.X]; exact g5 _
  · rw [Submodule.mem_comap, hρ.transl, hρ.A]; exact g6 _
  · refine Submodule.span_le.2 ?_ (transl_B_mem h u)
    rintro _ ⟨a, b, rfl⟩
    exact Submodule.sub_mem _ (h1 a b) (h1 b a)

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] {σ : Representation ℝ F4 R} {l : ℝ}

/-- The common part of `no_other_channel` and `no_52`. -/
lemma hom_fourSpan (h : XProducts X A B w r m) (hρ : Acts ρ X A w) (hσ : HasCasimir σ l)
    (h0 : l ≠ 0) (h12 : l ≠ 12) (h26 : l ≠ 26) (h18 : l ≠ 18 ∨ ∀ D, transl (A D) = 0)
    (h24 : l ≠ 18 ∧ l ≠ 24 ∨ B = 0) (φ : fourSpan X A B w →ₗ[ℝ] R)
    (hφ : ∀ g (x : fourSpan X A B w), φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = σ g (φ x)) : φ = 0 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := mem_fourSpan X A B w
  -- the equivariance on a vector
  have key : ∀ g (x y : U) (hx : x ∈ fourSpan X A B w) (hy : y ∈ fourSpan X A B w),
      ρ g x = y → σ g (φ ⟨x, hx⟩) = φ ⟨y, hy⟩ := fun g x y hx hy hxy => by
    rw [← hφ g ⟨x, hx⟩]
    exact congrArg φ (Subtype.ext hxy)
  have k2 : φ ⟨_, g2⟩ = 0 := hσ.hom_one (fun g => key g _ _ _ _ (by rw [hρ.prod, hρ.w])) h0
  have k3 : φ ⟨_, g3⟩ = 0 :=
    hσ.hom_one (fun g => key g _ _ _ _ (by rw [hρ.transl, hρ.transl, hρ.w])) h0
  have k4 : φ ∘ₗ LinearMap.codRestrict _ (prod (-1) w ∘ₗ X) g4 = 0 :=
    hσ.hom_V (fun g a => key g _ _ (g4 a) (g4 _) (by rw [hρ.prod, hρ.w, hρ.X])) h12
  have k5 : φ ∘ₗ LinearMap.codRestrict _
      ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) g5 = 0 :=
    hσ.hom_V (fun g a => key g _ _ (g5 a) (g5 _) (by rw [hρ.transl, hρ.transl, hρ.X])) h12
  have k6 : ∀ D, φ ⟨_, g6 D⟩ = 0 := fun D => by
    rcases h18 with h18 | hA
    · have h1 : φ ∘ₗ LinearMap.codRestrict _ ((transl : U →ₗ[ℝ] U) ∘ₗ A) g6 = 0 :=
        hσ.hom_f4 (fun g D => key g _ _ (g6 D) (g6 _) (by rw [hρ.transl, hρ.A])) h18
      exact LinearMap.congr_fun h1 D
    · rw [show (⟨_, g6 D⟩ : fourSpan X A B w) = 0 from Subtype.ext (hA D), map_zero]
  -- the composites
  let β : V →ₗ[ℝ] V →ₗ[ℝ] R :=
    (TensorProduct.mk ℝ V V).compr₂ (φ ∘ₗ LinearMap.codRestrict _ (compX X) g1)
  have hβ : ∀ a b, β a b = φ ⟨compX X (a ⊗ₜ[ℝ] b), g1 _⟩ := fun a b => rfl
  have hc : ∀ g a b, ρ g (compX X (a ⊗ₜ[ℝ] b)) = compX X (F4.onV g a ⊗ₜ[ℝ] F4.onV g b) :=
    fun g a b => by rw [compX_tmul, compX_tmul, hρ.prod, hρ.X, hρ.X]
  have hβg : ∀ g a b, σ g (β a b) = β (F4.onV g a) (F4.onV g b) := fun g a b =>
    key g _ _ (g1 _) (g1 _) (hc g a b)
  have hd : ∀ a b, β a b - β b a = φ ⟨_, g7 (pi273 (wedge2 a b))⟩ := fun a b => by
    rw [hβ, hβ, ← map_sub, ← sub_eq_zero, ← map_sub, ← k6 (dd (a : Albert) b)]
    refine congrArg φ (Subtype.ext ?_)
    exact sub_eq_iff_eq_add.2 (composite_commutator h a b)
  have hs : ∀ a b, β a b = β b a := fun a b => by
    rw [← sub_eq_zero]
    rcases h24 with ⟨h18, h24⟩ | hB
    · have h1 : β - β.flip = 0 := by
        refine hσ.hom_alt (fun a b => ?_) (fun g a b => ?_) h18 h24
        · exact (neg_sub _ _).symm
        · simp only [LinearMap.sub_apply, LinearMap.flip_apply, map_sub, hβg]
      exact LinearMap.congr_fun (LinearMap.congr_fun h1 a) b
    · have h1 : transl (B (pi273 (wedge2 a b))) = 0 := by
        rw [hB, LinearMap.zero_apply, map_zero]
      rw [hd, show (⟨_, g7 (pi273 (wedge2 a b))⟩ : fourSpan X A B w) = 0 from Subtype.ext h1,
        map_zero]
  have k1 : β = 0 := hσ.hom_sym hs hβg h0 h12 h26
  -- the kernel of `φ` contains all generators
  have h1 : ∀ a b, prod (-1) (X a) (X b) ∈ (LinearMap.ker φ).map (fourSpan X A B w).subtype :=
    fun a b => ⟨⟨_, g1 (a ⊗ₜ[ℝ] b)⟩, LinearMap.congr_fun (LinearMap.congr_fun k1 a) b, rfl⟩
  have h2 : fourSpan X A B w ≤ (LinearMap.ker φ).map (fourSpan X A B w).subtype := by
    refine fourSpan_le h1 ⟨_, k2, rfl⟩ ⟨_, k3, rfl⟩ (fun a => ?_) (fun a => ?_)
      (fun D => ⟨_, k6 D, rfl⟩) fun u => ?_
    · exact ⟨⟨_, g4 a⟩, LinearMap.congr_fun k4 a, rfl⟩
    · exact ⟨⟨_, g5 a⟩, LinearMap.congr_fun k5 a, rfl⟩
    · refine Submodule.span_le.2 ?_ (transl_B_mem h u)
      rintro _ ⟨a, b, rfl⟩
      exact Submodule.sub_mem _ (h1 a b) (h1 b a)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, hy, hxy⟩ := h2 x.2
  rw [← show y = x from Subtype.ext hxy]
  exact hy

/-- Lemma 4.1, second part. Let `F₄` act on `U` by automorphisms, with `X`, `A`
equivariant and `w` fixed. An equivariant map from the span `M` to a representation of `F₄` on which
the Casimir operator is a scalar `l` is zero, unless `l` is one of the values `0`, `12`, `18`, `24`,
`26` of `1`, **26**, **52**, **273** and **324**. Without the field `B` the value `24` can be
omitted. -/
theorem no_other_channel (h : XProducts X A B w r m) (hρ : Acts ρ X A w) (hσ : HasCasimir σ l)
    (h0 : l ≠ 0) (h12 : l ≠ 12) (h18 : l ≠ 18) (h26 : l ≠ 26) (h24 : l ≠ 24 ∨ B = 0)
    (φ : fourSpan X A B w →ₗ[ℝ] R)
    (hφ : ∀ g (x : fourSpan X A B w), φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = σ g (φ x)) : φ = 0 :=
  hom_fourSpan h hρ hσ h0 h12 h26 (.inl h18) (h24.imp_left fun h => ⟨h18, h⟩) φ hφ

/-- Lemma 4.1: the `X × X` composites and the descendants contain no **1053**. Every
equivariant map from their span `M` to the channel **1053** of `𝔣₄ ⊗ V` is zero, with or without a
field `B`. -/
theorem no_1053 (h : XProducts X A B w r m) (hρ : Acts ρ X A w)
    (φ : fourSpan X A B w →ₗ[ℝ] (repT 1).toSubmodule) (hφ : ∀ g (x : fourSpan X A B w),
      φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = (repT 1).toRepresentation g (φ x)) : φ = 0 :=
  no_other_channel h hρ (hasCasimir_repT 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (.inl (by norm_num)) φ hφ

/-- Lemma 4.1: without a field `B` the span `M` contains no **273**. -/
theorem no_273 (h : XProducts X A 0 w r m) (hρ : Acts ρ X A w)
    (φ : fourSpan X A 0 w →ₗ[ℝ] (repT (-3)).toSubmodule) (hφ : ∀ g (x : fourSpan X A 0 w),
      φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = (repT (-3)).toRepresentation g (φ x)) : φ = 0 :=
  no_other_channel h hρ (hasCasimir_repT (-3)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (.inr rfl) φ hφ

/-! ### Why the content is not exactly `{1, 26, 52, 324}` -/

/-- The Casimir operator is `18` on `𝔣₄`. -/
lemma hasCasimir_onF : HasCasimir F4.onF 18 :=
  ⟨fun Z => LieAlgebra.ad ℝ f4 Z, hasDerivAt_onF, fun X => by
    rw [neg_smul]; exact sum_lie_lie _ X⟩

/-- For the fields `X` and `A` alone the content is not exactly `{1, 26, 52, 324}`: `L_{-1} A_D = 0`
for all `D`, and if `F₄` acts, then every equivariant map from the span `M` to `𝔣₄` is zero. So the
**52** does not occur in `M`. -/
theorem no_52 (h : XProducts X A 0 w r m) : (∀ D, transl (A D) = 0) ∧
    ∀ (ρ : Representation ℝ F4 U) (hρ : Acts ρ X A w) (φ : fourSpan X A 0 w →ₗ[ℝ] f4),
      (∀ g (x : fourSpan X A 0 w), φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = F4.onF g (φ x)) → φ = 0 := by
  have h1 : ∀ D, transl (A D) = 0 := transl_A_eq_zero X A w m fun a b => by
    have h2 := h.prod_zero a b
    rwa [LinearMap.zero_apply, add_zero] at h2
  exact ⟨h1, fun ρ hρ φ hφ => hom_fourSpan h hρ hasCasimir_onF (by norm_num) (by norm_num)
    (by norm_num) (.inr h1) (.inr rfl) φ hφ⟩

/-- The fields `X` and `A` alone, with `w` the conformal vector: if the `X_a` are primary of weight
2 and the `A_D` have weight 3, then `X = 0` and `A = 0` (`no_carrier`), and the span `M` consists of
the combinations of `w(-1) w` and `L_{-1}² w`. So its content is at most `{1}`. -/
theorem span_minimal (h : XProducts X A 0 w r m)
    (hw0 : ∀ a, prod 0 w (X a) = transl (X a)) (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hw2 : ∀ (n : ℤ) (a : V), 2 ≤ n → prod n w (X a) = 0)
    (hA : ∀ D, prod 1 w (A D) = (3 : ℝ) • A D) : X = 0 ∧ A = 0 ∧
      fourSpan X A 0 w = Submodule.span ℝ {prod (-1) w w, transl (transl w)} := by
  obtain ⟨rfl, rfl⟩ := no_carrier X A w m (fun a b => by
    have h2 := h.prod_zero a b
    rwa [LinearMap.zero_apply, add_zero] at h2) hw0 hw1 hw2 hA
  refine ⟨rfl, rfl, le_antisymm ?_ ?_⟩
  · refine fourSpan_le (fun a b => ?_) (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)) (fun a => ?_) (fun a => ?_) (fun D => ?_) fun u => ?_ <;>
    · simp only [LinearMap.zero_apply, map_zero]
      exact Submodule.zero_mem _
  · obtain ⟨-, g2, g3, -⟩ := mem_fourSpan (0 : V →ₗ[ℝ] U) 0 0 w
    rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact g2
    · exact g3

/-- If the `B_u` have a nonzero weight `r` for some vector `v`, `v_(1) B_u = r B_u` (in the paper
the conformal vector, with weight 3), then `L_{-1} B_u` is zero only if `B_u` is. So for `B ≠ 0` the
composites `X_a(-1) X_b` contain a nonzero image of the **273** under `u ↦ L_{-1} B_u`. This is the
**273** in Lemma 4.1. -/
theorem transl_B_ne_zero (B : W273 →ₗ[ℝ] U) (hB : B ≠ 0) {v : U} {r : ℝ} (hr : r ≠ 0)
    (hv : ∀ u, prod 1 v (B u) = r • B u) : (∀ u, transl (B u) = 0 → B u = 0) ∧
      ∃ u, transl (B u) ≠ 0 := by
  have h1 : ∀ u, transl (B u) = 0 → B u = 0 := fun u => eq_zero_of_transl_eq_zero hr (hv u)
  refine ⟨h1, ?_⟩
  by_contra hn
  push Not at hn
  exact hB (LinearMap.ext fun u => h1 u (hn u))

end

end WeightFourDatum
