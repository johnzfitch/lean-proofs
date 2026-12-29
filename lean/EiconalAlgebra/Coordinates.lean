/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 10.13 (Octonion coordinates) and the text after
it, and Definition 2.1: octonions from the condition `ρ = 0`.

Over an algebraically closed field let `ρ = 0` and `n = 26`. A frame splits `V` into a plane and
three spaces `V₁₂`, `V₂₃`, `V₃₁` of dimension 8, the `V₃`, `V₁`, `V₂` of the paper. Vectors `u₃` in
`V₁₂` and `u₂` in `V₃₁` with `B(u,u) = 2` turn `V₂₃` into a unital composition algebra, with the
product `8 (u₃⋆x)⋆(u₂⋆y)`, the identity `2 u₂⋆u₃` and the form `½ B`. By `CompAlg.exists_oct` it is
the algebra of octonions, and this gives coordinates in which `V` is the model `albertModel`. So the
unitization of `V` is `H₃(𝕆)`. No classification theorem is used.

Consequence: in dimension 26, `J` is an Albert algebra in the sense of Definition 2.1 if and only if
`K ⊗ J ≅ H₃(𝕆_K)` for an algebraically closed extension field `K`.
-/
import EiconalAlgebra.Hurwitz
import EiconalAlgebra.AlbertModel

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra
open TensorProduct

universe u v w

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

/-! ### The composition algebra on `V₂₃` -/

namespace Frame

variable (f : Frame E)

/-- `V₃₁⋆V₂₃ ⊆ V₁₂`. -/
lemma mul_mem₁₂ {x y : V} (hx : x ∈ f.rot.rot.U) (hy : y ∈ f.rot.U) : E.mul x y ∈ f.U := by
  rw [E.comm]; exact f.rot.mul_mem hy hx

/-- `V₃₁⋆V₁₂ ⊆ V₂₃`. -/
lemma mul_mem₂₃ {x y : V} (hx : x ∈ f.rot.rot.U) (hy : y ∈ f.U) : E.mul x y ∈ f.rot.U :=
  f.rot.rot.mul_mem hx hy

/-- The composition law for `x` in `V₃₁` and `y` in `V₁₂` or `V₂₃`. -/
lemma comp₃₁ {x y : V} (hx : x ∈ f.rot.rot.U) (hy : y ∈ half E f.b) :
    E.mul x (E.mul x y) = (8⁻¹ * E.B x x) • y := f.rot.rot.comp hx hy

variable {u₂ u₃ : V} (h₂ : u₂ ∈ f.rot.rot.U) (h₃ : u₃ ∈ f.U) (b₂ : E.B u₂ u₂ = 2)
  (b₃ : E.B u₃ u₃ = 2)

include h₂ b₂ in
lemma u₂_sq {y : V} (hy : y ∈ half E f.b) : E.mul u₂ (E.mul u₂ y) = (4⁻¹ : k) • y := by
  rw [f.comp₃₁ h₂ hy, b₂]; congr 1; norm_num

include h₃ b₃ in
lemma u₃_sq {y : V} (hy : y ∈ half E f.c) : E.mul u₃ (E.mul u₃ y) = (4⁻¹ : k) • y := by
  rw [f.comp h₃ hy, b₃]; congr 1; norm_num

/-- Theorem 10.13 (i): the unital composition algebra on `V₂₃` given by two vectors `u₂` in `V₃₁`
and `u₃` in `V₁₂` with `B(u,u) = 2`: the product is `8 (u₃⋆x)⋆(u₂⋆y)`, the identity `2 u₂⋆u₃`, the
form `½ B`. -/
def compAlg : CompAlg k f.rot.U where
  n := (2⁻¹ : k) • E.B.restrict f.rot.U
  m := LinearMap.mk₂ k (fun x y => ⟨(8 : k) • E.mul (E.mul u₃ x) (E.mul u₂ y),
      f.rot.U.smul_mem _ (f.mul_mem₂₃ (f.mul_mem h₃ x.2) (f.mul_mem₁₂ h₂ y.2))⟩)
    (fun x x' y => by ext1; simp)
    (fun a x y => by ext1; simp [smul_comm a])
    (fun x y y' => by ext1; simp)
    (fun a x y => by ext1; simp [smul_comm a])
  o := ⟨(2 : k) • E.mul u₂ u₃, f.rot.U.smul_mem _ (f.mul_mem₂₃ h₂ h₃)⟩
  symm x y := by
    change 2⁻¹ * E.B (x : V) y = 2⁻¹ * E.B (y : V) x
    rw [E.symm]
  one_mul x := by
    ext1
    change (8 : k) • E.mul (E.mul u₃ ((2 : k) • E.mul u₂ u₃)) (E.mul u₂ x) = x
    rw [map_smul, E.comm u₂ u₃, f.u₃_sq h₃ b₃ h₂.1, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, f.u₂_sq h₂ b₂ x.2.1]
    module
  mul_one x := by
    ext1
    change (8 : k) • E.mul (E.mul u₃ x) (E.mul u₂ ((2 : k) • E.mul u₂ u₃)) = x
    rw [map_smul, f.u₂_sq h₂ b₂ h₃.2, map_smul, map_smul, E.comm _ u₃, f.u₃_sq h₃ b₃ x.2.2]
    module
  norm_one := by
    change 2⁻¹ * E.B ((2 : k) • E.mul u₂ u₃) ((2 : k) • E.mul u₂ u₃) = 1
    rw [map_smul, map_smul, LinearMap.smul_apply, E.mul_adj, f.u₂_sq h₂ b₂ h₃.2, map_smul, b₃]
    norm_num
  comp x y := by
    have hp := f.mul_mem h₃ x.2
    have hq := f.mul_mem₁₂ h₂ y.2
    change 2⁻¹ * E.B ((8 : k) • E.mul (E.mul u₃ x) (E.mul u₂ y))
      ((8 : k) • E.mul (E.mul u₃ x) (E.mul u₂ y)) =
        (2⁻¹ * E.B (x : V) x) * (2⁻¹ * E.B (y : V) y)
    rw [map_smul, map_smul, LinearMap.smul_apply, E.mul_adj, f.comp₃₁ hp hq.2, map_smul,
      E.mul_adj u₃, f.u₃_sq h₃ b₃ x.2.2, E.mul_adj u₂, f.u₂_sq h₂ b₂ y.2.1, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring

/-! ### Coordinates of `V` -/

/-- Octonion coordinates for the three components of a frame: maps `g₁`, `g₂`, `g₃` from the
octonions to `V₂₃`, `V₃₁`, `V₁₂` with `B(gᵢ x, gᵢ y) = 2 n(x,y)` and
`g₁ x ⋆ g₂ y = ½ g₃(conj(xy))`, with the two cyclic permutations. -/
structure Coord where
  /-- the coordinates of `V₂₃` -/
  g₁ : Oct k →ₗ[k] V
  /-- the coordinates of `V₃₁` -/
  g₂ : Oct k →ₗ[k] V
  /-- the coordinates of `V₁₂` -/
  g₃ : Oct k →ₗ[k] V
  mem₁ : ∀ x, g₁ x ∈ f.rot.U
  mem₂ : ∀ x, g₂ x ∈ f.rot.rot.U
  mem₃ : ∀ x, g₃ x ∈ f.U
  form₁ : ∀ x y, E.B (g₁ x) (g₁ y) = 2 * Oct.form k x y
  form₂ : ∀ x y, E.B (g₂ x) (g₂ y) = 2 * Oct.form k x y
  form₃ : ∀ x y, E.B (g₃ x) (g₃ y) = 2 * Oct.form k x y
  mul₁ : ∀ x y, E.mul (g₂ x) (g₃ y) = (2⁻¹ : k) • g₁ (star (x * y))
  mul₂ : ∀ x y, E.mul (g₃ x) (g₁ y) = (2⁻¹ : k) • g₂ (star (x * y))
  mul₃ : ∀ x y, E.mul (g₁ x) (g₂ y) = (2⁻¹ : k) • g₃ (star (x * y))

/-- Octonion coordinates exist over an algebraically closed field, for `ρ = 0` and `n = 26`. -/
theorem exists_coord [IsAlgClosed k] [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h0 : E.rho hB = 0) (hn : finrank k V = 26) : Nonempty f.Coord := by
  have d1 := f.finrank_U hB h0
  have d2 := f.rot.finrank_U hB h0
  have d3 := f.rot.rot.finrank_U hB h0
  have n1 : Good E f.U := fun x hx h => f.U_nondeg hB hx h
  have n2 : Good E f.rot.U := fun x hx h => f.rot.U_nondeg hB hx h
  have n3 : Good E f.rot.rot.U := fun x hx h => f.rot.rot.U_nondeg hB hx h
  obtain ⟨z₃, hz₃, bz₃⟩ := n1.exists_ne (by omega)
  obtain ⟨z₂, hz₂, bz₂⟩ := n3.exists_ne (by omega)
  obtain ⟨u₃, h₃, b₃⟩ := exists_form_eq hz₃ bz₃ 2
  obtain ⟨u₂, h₂, b₂⟩ := exists_form_eq hz₂ bz₂ 2
  let A := f.compAlg h₂ h₃ b₂ b₃
  have hA : A.n.Nondegenerate := by
    have key : ∀ x : f.rot.U, (∀ y, A.n x y = 0) → x = 0 := fun x h => by
      ext1
      refine n2 x x.2 fun y hy => ?_
      have h1 : 2⁻¹ * E.B (x : V) y = 0 := h ⟨y, hy⟩
      simpa using h1
    exact ⟨key, fun y hy => key y fun x => by rw [A.symm]; exact hy x⟩
  obtain ⟨θ, hθ, hθ'⟩ := A.exists_oct hA (by omega)
  have fθ : ∀ x y, E.B (θ x : V) (θ y : V) = 2 * Oct.form k x y := fun x y => by
    rw [← hθ' x y]
    change _ = 2 * (2⁻¹ * E.B (θ x : V) (θ y : V))
    ring
  have mθ : ∀ x y, (θ (x * y) : V) = (8 : k) • E.mul (E.mul u₃ (θ x)) (E.mul u₂ (θ y)) :=
    fun x y => by rw [hθ]; rfl
  have sθ : ∀ y ∈ f.rot.U, ∃ x, (θ x : V) = y := fun y hy =>
    ⟨θ.symm ⟨y, hy⟩, by rw [LinearEquiv.apply_symm_apply]⟩
  let st : Oct k →ₗ[k] Oct k :=
    { toFun := star
      map_add' := Oct.star_add'
      map_smul' := Oct.star_smul' }
  let i : f.rot.U →ₗ[k] V := f.rot.U.subtype
  let g₁ : Oct k →ₗ[k] V := i ∘ₗ θ.toLinearMap ∘ₗ st
  let g₂ : Oct k →ₗ[k] V := (2 : k) • (E.L u₃ ∘ₗ i ∘ₗ θ.toLinearMap)
  let g₃ : Oct k →ₗ[k] V := (2 : k) • (E.L u₂ ∘ₗ i ∘ₗ θ.toLinearMap)
  have a₁ : ∀ x, g₁ x = θ (star x) := fun _ => rfl
  have a₂ : ∀ x, g₂ x = (2 : k) • E.mul u₃ (θ x) := fun _ => rfl
  have a₃ : ∀ x, g₃ x = (2 : k) • E.mul u₂ (θ x) := fun _ => rfl
  have m₁ : ∀ x, g₁ x ∈ f.rot.U := fun x => (θ (star x)).2
  have m₂ : ∀ x, g₂ x ∈ f.rot.rot.U := fun x => by
    rw [a₂]; exact Submodule.smul_mem _ _ (f.mul_mem h₃ (θ x).2)
  have m₃ : ∀ x, g₃ x ∈ f.U := fun x => by
    rw [a₃]; exact Submodule.smul_mem _ _ (f.mul_mem₁₂ h₂ (θ x).2)
  have fs : ∀ x y : Oct k, Oct.form k (star x) (star y) = Oct.form k x y := fun x y => by
    have h := Oct.form_cyc x 1 (star y)
    rwa [Oct.mul_one', Oct.one_mul', star_star] at h
  have b₁ : ∀ x y, E.B (g₁ x) (g₁ y) = 2 * Oct.form k x y := fun x y => by
    rw [a₁, a₁, fθ, fs]
  have b₂' : ∀ x y, E.B (g₂ x) (g₂ y) = 2 * Oct.form k x y := fun x y => by
    rw [a₂, a₂, map_smul, map_smul, LinearMap.smul_apply, E.mul_adj, f.u₃_sq h₃ b₃ (θ y).2.2,
      map_smul, fθ]
    simp only [smul_eq_mul]; ring
  have b₃' : ∀ x y, E.B (g₃ x) (g₃ y) = 2 * Oct.form k x y := fun x y => by
    rw [a₃, a₃, map_smul, map_smul, LinearMap.smul_apply, E.mul_adj, f.u₂_sq h₂ b₂ (θ y).2.1,
      map_smul, fθ]
    simp only [smul_eq_mul]; ring
  have s₂ : ∀ y ∈ f.rot.rot.U, ∃ x, g₂ x = y := fun y hy => by
    obtain ⟨x, hx⟩ := sθ _ (f.rot.U.smul_mem (2 : k) (f.mul_mem' h₃ hy))
    refine ⟨x, ?_⟩
    rw [a₂, hx, map_smul, f.u₃_sq h₃ b₃ hy.1]; module
  have s₃ : ∀ y ∈ f.U, ∃ x, g₃ x = y := fun y hy => by
    obtain ⟨x, hx⟩ := sθ _ (f.rot.U.smul_mem (2 : k) (f.mul_mem₂₃ h₂ hy))
    refine ⟨x, ?_⟩
    rw [a₃, hx, map_smul, f.u₂_sq h₂ b₂ hy.2]; module
  have p₁ : ∀ x y, E.mul (g₂ x) (g₃ y) = (2⁻¹ : k) • g₁ (star (x * y)) := fun x y => by
    rw [a₁, star_star, mθ, a₂, a₃, map_smul, map_smul, LinearMap.smul_apply]; module
  have p₂ : ∀ x y, E.mul (g₃ x) (g₁ y) = (2⁻¹ : k) • g₂ (star (x * y)) := fun x y => by
    rw [← sub_eq_zero]
    refine n3 _ (Submodule.sub_mem _ (f.mul_mem (m₃ x) (m₁ y))
      (Submodule.smul_mem _ _ (m₂ _))) fun z hz => ?_
    obtain ⟨w, rfl⟩ := s₂ z hz
    rw [map_sub, LinearMap.sub_apply, E.mul_adj, E.comm (g₃ x), p₁, map_smul, map_smul,
      LinearMap.smul_apply, b₁, b₂', Oct.form_cyc, Oct.form_symm x, Oct.form_cyc]
    simp
  have p₃ : ∀ x y, E.mul (g₁ x) (g₂ y) = (2⁻¹ : k) • g₃ (star (x * y)) := fun x y => by
    rw [← sub_eq_zero]
    refine n1 _ (Submodule.sub_mem _ (f.rot.mul_mem (m₁ x) (m₂ y))
      (Submodule.smul_mem _ _ (m₃ _))) fun z hz => ?_
    obtain ⟨w, rfl⟩ := s₃ z hz
    rw [map_sub, LinearMap.sub_apply, E.assoc_form, p₁, map_smul, map_smul,
      LinearMap.smul_apply, b₁, b₃', Oct.form_cyc]
    simp
  exact ⟨⟨g₁, g₂, g₃, m₁, m₂, m₃, b₁, b₂', b₃', p₁, p₂, p₃⟩⟩

namespace Coord

variable {f} (G : f.Coord)

/-- The map from the space of `albertModel` to `V`:
`(a, b, x₁, x₂, x₃) ↦ ⅓(a a₀ + b b₀ - (a+b) c₀) + g₁ x₁ + g₂ x₂ + g₃ x₃` for the frame
`a₀, b₀, c₀`. -/
def map : (k × k × Oct k × Oct k × Oct k) →ₗ[k] V where
  toFun x := (3⁻¹ * x.1) • f.a + (3⁻¹ * x.2.1) • f.b - (3⁻¹ * (x.1 + x.2.1)) • f.c +
    G.g₁ x.2.2.1 + G.g₂ x.2.2.2.1 + G.g₃ x.2.2.2.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]; module
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; module

lemma map_apply (x : k × k × Oct k × Oct k × Oct k) : G.map x =
    (3⁻¹ * x.1) • f.a + (3⁻¹ * x.2.1) • f.b - (3⁻¹ * (x.1 + x.2.1)) • f.c +
      G.g₁ x.2.2.1 + G.g₂ x.2.2.2.1 + G.g₃ x.2.2.2.2 := rfl

/-- The coordinates respect the forms. -/
theorem map_form (x y : k × k × Oct k × Oct k × Oct k) :
    E.B (G.map x) (G.map y) = (albertModel k).B x y := by
  have hba : E.B f.b f.a = -3 := by rw [E.symm, f.form_ab]
  have hbc : E.B f.b f.c = -3 := f.rot.form_ab
  have hcb : E.B f.c f.b = -3 := by rw [E.symm, hbc]
  have hca : E.B f.c f.a = -3 := f.rot.rot.form_ab
  have hac : E.B f.a f.c = -3 := by rw [E.symm, hca]
  have a1 : ∀ x, E.B f.a (G.g₁ x) = 0 := fun x => f.ha.form_neg (f.rot.U_le_neg (G.mem₁ x))
  have a2 : ∀ x, E.B f.a (G.g₂ x) = 0 := fun x => f.ha.form_half (G.mem₂ x).2
  have a3 : ∀ x, E.B f.a (G.g₃ x) = 0 := fun x => f.ha.form_half (G.mem₃ x).1
  have b1 : ∀ x, E.B f.b (G.g₁ x) = 0 := fun x => f.hb.form_half (G.mem₁ x).1
  have b2 : ∀ x, E.B f.b (G.g₂ x) = 0 := fun x => f.hb.form_neg (f.rot.rot.U_le_neg (G.mem₂ x))
  have b3 : ∀ x, E.B f.b (G.g₃ x) = 0 := fun x => f.hb.form_half (G.mem₃ x).2
  have c1 : ∀ x, E.B f.c (G.g₁ x) = 0 := fun x => f.hc.form_half (G.mem₁ x).2
  have c2 : ∀ x, E.B f.c (G.g₂ x) = 0 := fun x => f.hc.form_half (G.mem₂ x).1
  have c3 : ∀ x, E.B f.c (G.g₃ x) = 0 := fun x => f.hc.form_neg (f.U_le_neg (G.mem₃ x))
  have e31 : ∀ x y, E.B (G.g₃ x) (G.g₁ y) = 0 := fun x y => f.form_U_rot (G.mem₃ x) (G.mem₁ y)
  have e32 : ∀ x y, E.B (G.g₃ x) (G.g₂ y) = 0 := fun x y => f.form_U_rot' (G.mem₃ x) (G.mem₂ y)
  have e12 : ∀ x y, E.B (G.g₁ x) (G.g₂ y) = 0 :=
    fun x y => f.rot.form_U_rot (G.mem₁ x) (G.mem₂ y)
  have e13 : ∀ x y, E.B (G.g₁ x) (G.g₃ y) = 0 := fun x y => by rw [E.symm, e31]
  have e23 : ∀ x y, E.B (G.g₂ x) (G.g₃ y) = 0 := fun x y => by rw [E.symm, e32]
  have e21 : ∀ x y, E.B (G.g₂ x) (G.g₁ y) = 0 := fun x y => by rw [E.symm, e12]
  change _ = hermForm (compEight k) x y
  have hn : ∀ x y, (compEight k).n x y = Oct.form k x y := fun x y => rfl
  simp only [map_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, f.ha.form, f.hb.form, f.hc.form, f.form_ab, hba, hbc, hcb,
    hca, hac, a1, a2, a3, b1, b2, b3, c1, c2, c3, E.symm (G.g₁ _) f.a, E.symm (G.g₂ _) f.a,
    E.symm (G.g₃ _) f.a, E.symm (G.g₁ _) f.b, E.symm (G.g₂ _) f.b, E.symm (G.g₃ _) f.b,
    E.symm (G.g₁ _) f.c, E.symm (G.g₂ _) f.c, E.symm (G.g₃ _) f.c, e12, e13, e21, e23, e31, e32,
    G.form₁, G.form₂, G.form₃, hermForm_apply, hn]
  ring

/-- The coordinates respect the products. -/
theorem map_mul (x y : k × k × Oct k × Oct k × Oct k) :
    G.map ((albertModel k).mul x y) = E.mul (G.map x) (G.map y) := by
  have hab : E.mul f.a f.b = -f.a - f.b := by rw [f.mul_ab, f.c_eq]
  have hba : E.mul f.b f.a = -f.a - f.b := by rw [E.comm, hab]
  have a1 : ∀ x, E.mul f.a (G.g₁ x) = -G.g₁ x := fun x => mem_neg.1 (f.rot.U_le_neg (G.mem₁ x))
  have a2 : ∀ x, E.mul f.a (G.g₂ x) = (2⁻¹ : k) • G.g₂ x := fun x => mem_half.1 (G.mem₂ x).2
  have a3 : ∀ x, E.mul f.a (G.g₃ x) = (2⁻¹ : k) • G.g₃ x := fun x => mem_half.1 (G.mem₃ x).1
  have b1 : ∀ x, E.mul f.b (G.g₁ x) = (2⁻¹ : k) • G.g₁ x := fun x => mem_half.1 (G.mem₁ x).1
  have b2 : ∀ x, E.mul f.b (G.g₂ x) = -G.g₂ x :=
    fun x => mem_neg.1 (f.rot.rot.U_le_neg (G.mem₂ x))
  have b3 : ∀ x, E.mul f.b (G.g₃ x) = (2⁻¹ : k) • G.g₃ x := fun x => mem_half.1 (G.mem₃ x).2
  have a1' : ∀ x, E.mul (G.g₁ x) f.a = -G.g₁ x := fun x => by rw [E.comm, a1]
  have a2' : ∀ x, E.mul (G.g₂ x) f.a = (2⁻¹ : k) • G.g₂ x := fun x => by rw [E.comm, a2]
  have a3' : ∀ x, E.mul (G.g₃ x) f.a = (2⁻¹ : k) • G.g₃ x := fun x => by rw [E.comm, a3]
  have b1' : ∀ x, E.mul (G.g₁ x) f.b = (2⁻¹ : k) • G.g₁ x := fun x => by rw [E.comm, b1]
  have b2' : ∀ x, E.mul (G.g₂ x) f.b = -G.g₂ x := fun x => by rw [E.comm, b2]
  have b3' : ∀ x, E.mul (G.g₃ x) f.b = (2⁻¹ : k) • G.g₃ x := fun x => by rw [E.comm, b3]
  have e11 : ∀ x y, E.mul (G.g₁ x) (G.g₁ y) = -((3⁻¹ * Oct.form k x y) • f.a) := fun x y => by
    rw [f.ha.neg_mul_neg (f.rot.U_le_neg (G.mem₁ x)) (f.rot.U_le_neg (G.mem₁ y)), G.form₁]
    module
  have e22 : ∀ x y, E.mul (G.g₂ x) (G.g₂ y) = -((3⁻¹ * Oct.form k x y) • f.b) := fun x y => by
    rw [f.hb.neg_mul_neg (f.rot.rot.U_le_neg (G.mem₂ x)) (f.rot.rot.U_le_neg (G.mem₂ y)), G.form₂]
    module
  have e33 : ∀ x y, E.mul (G.g₃ x) (G.g₃ y) = (3⁻¹ * Oct.form k x y) • (f.a + f.b) :=
    fun x y => by
      rw [f.hc.neg_mul_neg (f.U_le_neg (G.mem₃ x)) (f.U_le_neg (G.mem₃ y)), G.form₃, f.c_eq]
      module
  have e32 : ∀ x y, E.mul (G.g₃ x) (G.g₂ y) = (2⁻¹ : k) • G.g₁ (star (y * x)) := fun x y => by
    rw [E.comm, G.mul₁]
  have e13 : ∀ x y, E.mul (G.g₁ x) (G.g₃ y) = (2⁻¹ : k) • G.g₂ (star (y * x)) := fun x y => by
    rw [E.comm, G.mul₂]
  have e21 : ∀ x y, E.mul (G.g₂ x) (G.g₁ y) = (2⁻¹ : k) • G.g₃ (star (y * x)) := fun x y => by
    rw [E.comm, G.mul₃]
  change G.map (hermMul (compEight k) x y) = _
  have hn : ∀ x y, (compEight k).n x y = Oct.form k x y := fun x y => rfl
  simp only [map_apply, hermMul_apply, hermForm_apply, compEight_P, hn, f.c_eq, map_add, map_sub,
    map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, f.ha.2, f.hb.2, hab, hba, a1, a2, a3, b1, b2, b3, a1', a2', a3', b1',
    b2', b3', e11, e22, e33, G.mul₁, G.mul₂, G.mul₃, e32, e13, e21]
  module

end Coord

end Frame

/-! ### The Albert algebra over an algebraically closed field -/

/-- Over an algebraically closed field of characteristic zero there is one nondegenerate eiconal
algebra of dimension 26 with `ρ = 0`, up to isomorphism: it is the model `albertModel` on the
trace-zero hermitian `3 × 3` matrices over the octonions. -/
theorem exists_coordinates [IsAlgClosed k] [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h0 : E.rho hB = 0) (hn : finrank k V = 26) :
    ∃ G : (k × k × Oct k × Oct k × Oct k) ≃ₗ[k] V,
      (∀ x y, E.B (G x) (G y) = (albertModel k).B x y) ∧
      ∀ x y, G ((albertModel k).mul x y) = E.mul (G x) (G y) := by
  obtain ⟨f⟩ := exists_frame hB h0 (by omega)
  obtain ⟨G⟩ := f.exists_coord hB h0 hn
  have hinj : Function.Injective G.map := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine (albertModel_nondegenerate k).1 x fun y => ?_
    rw [← G.map_form, hx, map_zero, LinearMap.zero_apply]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by rw [finrank_albertModel, hn]),
    G.map_form, G.map_mul⟩

/-- Theorem 10.13, last sentence: over an algebraically closed field of characteristic zero, if
`ρ = 0` and `n = 26` then `J ≅ H₃(𝕆)`. -/
theorem herm3_of_rho_zero [IsAlgClosed k] [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h0 : E.rho hB = 0) (hn : finrank k V = 26) : Nonempty (JordanEquiv k E.J (Herm3 k)) := by
  obtain ⟨G, h1, h2⟩ := exists_coordinates hB h0 hn
  exact ⟨(mapJ G h1 h2).symm.trans (albertModelEquiv k)⟩

section Extension

variable [FiniteDimensional k V] (hB : E.B.Nondegenerate) (hn : finrank k V = 26)

include hB hn

/-- An Albert algebra `J = ke ⊕ V` of dimension 27 stays an Albert algebra under every extension of
scalars. That `K` has characteristic zero follows from the other hypotheses; it is written down for
the statement to typecheck. -/
theorem isAlbert_baseChange (ha : IsAlbert k E.J) (K : Type w) [Field K] [CharZero K]
    [Algebra k K] : IsAlbert K (E.baseChange K).J := by
  refine (isAlbert_iff_rho (baseChange_nondegenerate K hB) ?_).2
    (baseChange_rho_eq_zero K hB ((isAlbert_iff_rho hB hn).1 ha))
  rw [finrank_baseChange, hn]

/-- The second sentence of Definition 2.1 for the algebras of the paper: for `dim V = 26` and an
algebraically closed extension field `K` of `k`, `J = ke ⊕ V` is an Albert algebra, that is simple
and exceptional, if and only if `K ⊗ J` is isomorphic to `H₃(𝕆)` over `K`. The octonions are those
of the sum of eight squares; over `K` this is the split algebra. -/
theorem isAlbert_iff_herm3 (K : Type w) [Field K] [Algebra k K] [IsAlgClosed K] :
    IsAlbert k E.J ↔ Nonempty (JordanEquiv K (K ⊗[k] E.J) (Herm3 K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hBK := baseChange_nondegenerate K hB
  have hnK : finrank K (K ⊗[k] V) = 26 := by rw [finrank_baseChange, hn]
  rw [isAlbert_iff_rho hB hn]
  constructor
  · intro h0
    obtain ⟨e⟩ := herm3_of_rho_zero hBK (baseChange_rho_eq_zero K hB h0) hnK
    exact ⟨(baseChangeIso E K).trans e⟩
  · rintro ⟨e⟩
    by_contra hr
    have h1 := isSpinBranch_of_rho_ne hBK (by omega) (baseChange_rho_ne_zero hB K hr)
    refine h1.not_isSimpleRing ?_
    have h2 : IsSimpleRing (albertModel K).J := (albert_branch_occurs K).2.2.1.simple
    exact IsSimpleRing.of_ringEquiv
      ((albertModelEquiv K).trans (e.symm.trans (baseChangeIso E K))).toRingEquiv h2

end Extension

end EiconalAlgebra
