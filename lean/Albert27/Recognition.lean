/-
"Albert 27", Lemma 7.1: recognition of `H₃(𝕆)` from a positive definite form and a cubic form.

The paper quotes Cartan's classification of the isoparametric cubics and Tkachev's correspondence.
Here nothing is quoted. A symmetric trilinear form `d` on a Euclidean space `(V, q)` gives a
commutative product `*` by `q(x*y, z) = d(x,y,z)`, and the eiconal equation for the cubic
`Φ = √6 d(x,x,x)` says that `(V, q, *)` is an eiconal algebra. "One of Cartan's irreducible cubics"
is read as: `Φ` is harmonic and `dim V ≥ 3`. The unitization is simple by the library
`EiconalAlgebra`. For `dim V = 26` a frame has three Peirce spaces of dimension 8, and one of them
is a composition algebra with positive definite norm. Hurwitz's doubling works over `ℝ`, because
unit vectors exist in every subspace, and gives octonion coordinates. So over `ℝ` there is only one
carrier of dimension 26.
-/
import Albert27.Spectral
import EiconalAlgebra.Coordinates
import EiconalAlgebra.Degree
import EiconalAlgebra.Dichotomy

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)

/-! ### Composition algebras with positive definite norm -/

section Comp

variable {C : Type*} [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C] (A : CompAlg ℝ C)
  (hp : ∀ x, x ≠ 0 → 0 < A.n x x)

include hp

lemma exists_unit_pos (S : Submodule ℝ C) (hd : 0 < finrank ℝ S) : ∃ x ∈ S, A.n x x = 1 := by
  obtain ⟨⟨x, hx⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hd
  have h : 0 < A.n x x := hp x fun h => hx0 (Subtype.ext h)
  refine ⟨(√(A.n x x))⁻¹ • x, S.smul_mem _ hx, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- A composition algebra over `ℝ` with positive definite norm, of dimension at least 5, contains a
triple `i, j, l` as in Hurwitz's doubling. -/
theorem exists_triple_pos (hd : 5 ≤ finrank ℝ C) : ∃ i j l, A.IsTriple i j l := by
  have d0 : finrank ℝ (⊤ : Submodule ℝ C) = finrank ℝ C := finrank_top ℝ C
  have d1 := A.finrank_inf ⊤ A.o
  obtain ⟨i, hi, ii⟩ := exists_unit_pos A hp (⊤ ⊓ LinearMap.ker (A.n A.o)) (by omega)
  have d2 := A.finrank_inf (⊤ ⊓ LinearMap.ker (A.n A.o)) i
  obtain ⟨j, hj, jj⟩ := exists_unit_pos A hp
    (⊤ ⊓ LinearMap.ker (A.n A.o) ⊓ LinearMap.ker (A.n i)) (by omega)
  have d3 := A.finrank_inf (⊤ ⊓ LinearMap.ker (A.n A.o) ⊓ LinearMap.ker (A.n i)) j
  have d4 := A.finrank_inf (⊤ ⊓ LinearMap.ker (A.n A.o) ⊓ LinearMap.ker (A.n i) ⊓
    LinearMap.ker (A.n j)) (A.m i j)
  obtain ⟨l, hl, ll⟩ := exists_unit_pos A hp (⊤ ⊓ LinearMap.ker (A.n A.o) ⊓ LinearMap.ker (A.n i) ⊓
    LinearMap.ker (A.n j) ⊓ LinearMap.ker (A.n (A.m i j))) (by omega)
  exact ⟨i, j, l, hi.2, hj.1.2, hl.1.1.1.2, ii, jj, ll, hj.2, hl.1.1.2, hl.1.2, hl.2⟩

/-- A composition algebra over `ℝ` of dimension 8 with positive definite norm is the algebra of
octonions. -/
theorem exists_oct_pos (hd : finrank ℝ C = 8) : ∃ θ : Oct ℝ ≃ₗ[ℝ] C,
    (∀ x y, θ (x * y) = A.m (θ x) (θ y)) ∧ ∀ x y, A.n (θ x) (θ y) = Oct.form ℝ x y := by
  have hn : A.n.Nondegenerate := by
    have key : ∀ x, (∀ y, A.n x y = 0) → x = 0 := fun x h => by
      by_contra hx; exact (hp x hx).ne' (h x)
    exact ⟨key, fun x h => key x fun y => by rw [A.symm]; exact h y⟩
  obtain ⟨i, j, l, t⟩ := exists_triple_pos A hp (by omega)
  have hinj : Function.Injective (A.ofOct i j l) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine Oct.form_nondegenerate.1 x fun y => ?_
    rw [← t.form_ofOct hn, hx, map_zero, LinearMap.zero_apply]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by rw [Oct.finrank_eq, hd]),
    t.ofOct_mul hn, t.form_ofOct hn⟩

end Comp

/-! ### Coordinates of a carrier of dimension 26 -/

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- Octonion coordinates for a frame of a carrier of dimension 26. -/
theorem IsCarrier.exists_coord (hn : finrank ℝ V = 26) (f : Frame E) : Nonempty f.Coord := by
  have := hE.finite
  have d1 := hE.finrank_U f
  have d2 := hE.finrank_U f.rot
  have d3 := hE.finrank_U f.rot.rot
  obtain ⟨u₃, h₃, b₃⟩ := hE.exists_form_eq f.U (by omega) (c := 2) (by norm_num)
  obtain ⟨u₂, h₂, b₂⟩ := hE.exists_form_eq f.rot.rot.U (by omega) (c := 2) (by norm_num)
  let A := f.compAlg h₂ h₃ b₂ b₃
  have hA : ∀ x, x ≠ 0 → 0 < A.n x x := fun x hx => by
    change 0 < 2⁻¹ * E.B (x : V) x
    have := hE.pos (x : V) fun h => hx (Subtype.ext h)
    linarith
  obtain ⟨θ, hθ, hθ'⟩ := exists_oct_pos A hA (by omega)
  have fθ : ∀ x y, E.B (θ x : V) (θ y : V) = 2 * Oct.form ℝ x y := fun x y => by
    rw [← hθ' x y]
    change _ = 2 * (2⁻¹ * E.B (θ x : V) (θ y : V))
    ring
  have mθ : ∀ x y, (θ (x * y) : V) = (8 : ℝ) • E.mul (E.mul u₃ (θ x)) (E.mul u₂ (θ y)) :=
    fun x y => by rw [hθ]; rfl
  have sθ : ∀ y ∈ f.rot.U, ∃ x, (θ x : V) = y := fun y hy =>
    ⟨θ.symm ⟨y, hy⟩, by rw [LinearEquiv.apply_symm_apply]⟩
  let st : Oct ℝ →ₗ[ℝ] Oct ℝ :=
    { toFun := star
      map_add' := Oct.star_add'
      map_smul' := Oct.star_smul' }
  let i : f.rot.U →ₗ[ℝ] V := f.rot.U.subtype
  let g₁ : Oct ℝ →ₗ[ℝ] V := i ∘ₗ θ.toLinearMap ∘ₗ st
  let g₂ : Oct ℝ →ₗ[ℝ] V := (2 : ℝ) • (E.L u₃ ∘ₗ i ∘ₗ θ.toLinearMap)
  let g₃ : Oct ℝ →ₗ[ℝ] V := (2 : ℝ) • (E.L u₂ ∘ₗ i ∘ₗ θ.toLinearMap)
  have a₁ : ∀ x, g₁ x = θ (star x) := fun _ => rfl
  have a₂ : ∀ x, g₂ x = (2 : ℝ) • E.mul u₃ (θ x) := fun _ => rfl
  have a₃ : ∀ x, g₃ x = (2 : ℝ) • E.mul u₂ (θ x) := fun _ => rfl
  have m₁ : ∀ x, g₁ x ∈ f.rot.U := fun x => (θ (star x)).2
  have m₂ : ∀ x, g₂ x ∈ f.rot.rot.U := fun x => by
    rw [a₂]; exact Submodule.smul_mem _ _ (f.mul_mem h₃ (θ x).2)
  have m₃ : ∀ x, g₃ x ∈ f.U := fun x => by
    rw [a₃]; exact Submodule.smul_mem _ _ (f.mul_mem₁₂ h₂ (θ x).2)
  have fs : ∀ x y : Oct ℝ, Oct.form ℝ (star x) (star y) = Oct.form ℝ x y := fun x y => by
    have h := Oct.form_cyc x 1 (star y)
    rwa [Oct.mul_one', Oct.one_mul', star_star] at h
  have b₁ : ∀ x y, E.B (g₁ x) (g₁ y) = 2 * Oct.form ℝ x y := fun x y => by
    rw [a₁, a₁, fθ, fs]
  have b₂' : ∀ x y, E.B (g₂ x) (g₂ y) = 2 * Oct.form ℝ x y := fun x y => by
    rw [a₂, a₂, map_smul, map_smul, LinearMap.smul_apply, E.mul_adj, f.u₃_sq h₃ b₃ (θ y).2.2,
      map_smul, fθ]
    simp only [smul_eq_mul]; ring
  have b₃' : ∀ x y, E.B (g₃ x) (g₃ y) = 2 * Oct.form ℝ x y := fun x y => by
    rw [a₃, a₃, map_smul, map_smul, LinearMap.smul_apply, E.mul_adj, f.u₂_sq h₂ b₂ (θ y).2.1,
      map_smul, fθ]
    simp only [smul_eq_mul]; ring
  have s₂ : ∀ y ∈ f.rot.rot.U, ∃ x, g₂ x = y := fun y hy => by
    obtain ⟨x, hx⟩ := sθ _ (f.rot.U.smul_mem (2 : ℝ) (f.mul_mem' h₃ hy))
    refine ⟨x, ?_⟩
    rw [a₂, hx, map_smul, f.u₃_sq h₃ b₃ hy.1]; module
  have s₃ : ∀ y ∈ f.U, ∃ x, g₃ x = y := fun y hy => by
    obtain ⟨x, hx⟩ := sθ _ (f.rot.U.smul_mem (2 : ℝ) (f.mul_mem₂₃ h₂ hy))
    refine ⟨x, ?_⟩
    rw [a₃, hx, map_smul, f.u₂_sq h₂ b₂ hy.2]; module
  have p₁ : ∀ x y, E.mul (g₂ x) (g₃ y) = (2⁻¹ : ℝ) • g₁ (star (x * y)) := fun x y => by
    rw [a₁, star_star, mθ, a₂, a₃, map_smul, map_smul, LinearMap.smul_apply]; module
  have hz : ∀ v : V, E.B v v = 0 → v = 0 := fun v => hE.eq_zero
  have p₂ : ∀ x y, E.mul (g₃ x) (g₁ y) = (2⁻¹ : ℝ) • g₂ (star (x * y)) := fun x y => by
    have hm := Submodule.sub_mem _ (f.mul_mem (m₃ x) (m₁ y))
      (Submodule.smul_mem _ (2⁻¹ : ℝ) (m₂ (star (x * y))))
    rw [← sub_eq_zero]
    refine hz _ ?_
    obtain ⟨w, hw⟩ := s₂ _ hm
    nth_rewrite 2 [← hw]
    rw [map_sub, LinearMap.sub_apply, E.mul_adj, E.comm (g₃ x), p₁, map_smul, map_smul,
      LinearMap.smul_apply, b₁, b₂', Oct.form_cyc, Oct.form_symm x, Oct.form_cyc]
    simp
  have p₃ : ∀ x y, E.mul (g₁ x) (g₂ y) = (2⁻¹ : ℝ) • g₃ (star (x * y)) := fun x y => by
    have hm : E.mul (g₁ x) (g₂ y) - (2⁻¹ : ℝ) • g₃ (star (x * y)) ∈ f.U :=
      Submodule.sub_mem _ (by rw [E.comm]; exact f.mul_mem₁₂ (m₂ y) (m₁ x))
        (Submodule.smul_mem _ (2⁻¹ : ℝ) (m₃ (star (x * y))))
    rw [← sub_eq_zero]
    refine hz _ ?_
    obtain ⟨w, hw⟩ := s₃ _ hm
    nth_rewrite 2 [← hw]
    rw [map_sub, LinearMap.sub_apply, E.assoc_form, p₁, map_smul, map_smul,
      LinearMap.smul_apply, b₁, b₃', Oct.form_cyc]
    simp
  exact ⟨⟨g₁, g₂, g₃, m₁, m₂, m₃, b₁, b₂', b₃', p₁, p₂, p₃⟩⟩

/-- Over `ℝ` there is only one carrier of dimension 26, up to isomorphism: the model `carrierO` on
the hermitian `3 × 3` matrices of trace zero over the octonions. -/
theorem IsCarrier.exists_model (hn : finrank ℝ V = 26) : ∃ G : VO ≃ₗ[ℝ] V,
    (∀ x y, E.B (G x) (G y) = carrierO.B x y) ∧
      ∀ x y, G (carrierO.mul x y) = E.mul (G x) (G y) := by
  have := hE.finite
  obtain ⟨-, x, hx⟩ : True ∧ ∃ x : V, x ≠ 0 := ⟨trivial, by
    have := hE.nontrivial; exact exists_ne 0⟩
  obtain ⟨w, -, hw, -⟩ := hE.exists_idem hx
  obtain ⟨f, -⟩ := hE.exists_frame hw
  obtain ⟨G⟩ := hE.exists_coord hn f
  have hinj : Function.Injective G.map := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine (albertModel_nondegenerate ℝ).1 x fun y => ?_
    rw [← G.map_form, hx, map_zero, LinearMap.zero_apply]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by rw [finrank_albertModel, hn]),
    G.map_form, G.map_mul⟩

/-- The unitization of a carrier of dimension 26 is the Jordan algebra `H₃(𝕆)` over `ℝ`. -/
theorem IsCarrier.herm3 (hn : finrank ℝ V = 26) : Nonempty (JordanEquiv ℝ E.J (Herm3 ℝ)) := by
  obtain ⟨G, h1, h2⟩ := hE.exists_model hn
  exact ⟨(mapJ G h1 h2).symm.trans (albertModelEquiv ℝ)⟩

omit hE in
/-- **Lemma 7.1 (Metric-cubic recognition).** Let `q` be a positive definite form on a real space
`V` of finite dimension, `d` a symmetric trilinear form and `*` the product with
`q(x*y, z) = d(x,y,z)`. Suppose that the cubic `Φ = √6 d(x,x,x)` satisfies the Cartan–Münzner
equations `|∇Φ|² = 9|x|⁴`, `ΔΦ = 0` of Theorem 4.2 (i), in the form `q(x*x, x*x) = ⅙ q(x,x)²` and
`Tr(y ↦ x*y) = 0`, and that `dim V ≥ 3`. Then `(V, q, *)` is an eiconal algebra `E` whose
unitization `E.J = ℝ1 ⊕ V` has the product stated in the lemma, and `E.J` is a Jordan algebra,
simple, of degree 3, with the positive definite associative trace form `T`. If `dim J = 27` then
`J` is isomorphic to `H₃(𝕆)`.

The dimension of `V` is then 5, 8, 14 or 26. "Harmonic and of dimension at least 3" stands for the
words "one of Cartan's irreducible cubics" of the paper. In dimension 2 the cubic `Re z³` satisfies
the two equations, and its unitization `ℝ³` is not simple. -/
theorem metric_cubic_recognition [FiniteDimensional ℝ V] (q : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, q x y = q y x) (hp : ∀ x, x ≠ 0 → 0 < q x x) (d : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : ∀ x y z, d x y z = d y x z) (h2 : ∀ x y z, d x y z = d x z y)
    (m : V →ₗ[ℝ] V →ₗ[ℝ] V) (hm : ∀ x y z, q (m x y) z = d x y z)
    (heik : ∀ x, q (m x x) (m x x) = 1 / 6 * q x x ^ 2) (hharm : ∀ x, trace ℝ V (m x) = 0)
    (hd : 3 ≤ finrank ℝ V) :
    ∃ E : EiconalAlgebra ℝ V, E.B = q ∧ E.mul = m ∧ IsCarrier E ∧
      (∀ (a b : ℝ) (x y : V), (a • (1 : E.J) + J.ofV E x) * (b • (1 : E.J) + J.ofV E y) =
        (a * b + 1 / 3 * q x y) • (1 : E.J) + J.ofV E (a • y + b • x + m x y)) ∧
      IsCommJordan E.J ∧ IsSimpleRing E.J ∧ genericDegree ℝ E.J = 3 ∧
      (∀ z : E.J, z ≠ 0 → 0 < E.tr (z * z)) ∧
      (∀ x y z : E.J, E.tr (x * y * z) = E.tr (x * (y * z))) ∧
      finrank ℝ E.J ∈ ({6, 9, 15, 27} : Finset ℕ) ∧
      (finrank ℝ E.J = 27 → Nonempty (JordanEquiv ℝ E.J (Herm3 ℝ))) := by
  have hB : q.Nondegenerate := by
    have key : ∀ x, (∀ y, q x y = 0) → x = 0 := fun x h => by
      by_contra hx; exact (hp x hx).ne' (h x)
    exact ⟨key, fun x h => key x fun y => by rw [hs]; exact h y⟩
  let A : MetricAlgebra ℝ V :=
    { B := q
      mul := m
      symm := hs
      comm := fun x y => by
        rw [← sub_eq_zero]
        exact hB.1 _ fun z => by rw [map_sub, LinearMap.sub_apply, hm, hm, h1, sub_self]
      assoc_form := fun x y z => by rw [hm, hs, hm, h1, h2, h1, h2, h1] }
  have hA := (A.eiconal_iff hB).2 fun x g hg => by
    rw [hg.unique hB (A.hasGradient_C x)]
    exact (heik x).trans (by ring)
  let E : EiconalAlgebra ℝ V := { A with eiconal := hA }
  have hE : IsCarrier E := ⟨inferInstance, hp, hharm, hd⟩
  have hf : finrank ℝ E.J = finrank ℝ V + 1 := J.finrank_eq
  refine ⟨E, rfl, rfl, hE, fun a b x y => ?_, inferInstance, ?_, ?_, fun z hz => ?_,
    fun x y z => ?_, ?_, fun h => hE.herm3 (by omega)⟩
  · ext
    · simp [E, A]
    · simp [E, A]
  · exact isSimpleRing_of_rho hE.nondeg hE.rho hd
  · exact genericDegree_eq_three hE.nondeg (by omega)
  · rw [← E.traceForm_eq_tr, E.traceForm_apply]
    by_cases h : z.im = 0
    · have h3 : z.re ≠ 0 := fun h3 => hz (J.ext h3 h)
      rw [h]; simp only [map_zero, add_zero]
      nlinarith [mul_self_pos.2 h3]
    · nlinarith [hE.pos _ h, mul_self_nonneg z.re]
  · rw [← E.traceForm_eq_tr, ← E.traceForm_eq_tr, E.traceForm_assoc]
  · have := hE.finrank_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega

end Real

end Albert27
