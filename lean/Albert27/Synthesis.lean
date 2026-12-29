/-
"Albert 27", Theorem 1.1 (reconstruction and relocation): the two finite parts in one statement.

Part (i) collects Theorems 7.2 and 7.4, part (ii) Theorem 7.8 and Corollary 7.9, without the kernel
of the Jacobi operator of `𝕆P²`. Part (iii) is a table that refers to the theorems of the second
half of the paper; the rows are `cubic_primary` (the Heisenberg algebra), `univ_null_levels`
(`L_6(e₆)` and `L_{-3}(e₆)`), and Theorem 9.4 for `L_9(f₄)`, which is not formalized.
-/
import Albert27.Channels
import Albert27.Envelope
import Albert27.Irreducible
import Albert27.Reconstruction

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open TensorProduct

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The form and the cubic tensor determine the eiconal algebra. -/
lemma eq_of_tensor {E E' : EiconalAlgebra ℝ V} (hE : E.B.Nondegenerate) (hB : E'.B = E.B)
    (hc : ∀ x y z, E'.c x y z = E.c x y z) : E' = E := by
  have hm : E'.mul = E.mul := LinearMap.ext fun x => LinearMap.ext fun y =>
    mul_unique hE (fun x y => E'.mul x y) (fun x y z => by
      rw [← hc x y z, ← hB]; rfl) x y
  obtain ⟨⟨B, m, h1, h2, h3⟩, h4⟩ := E
  obtain ⟨⟨B', m', h1', h2', h3'⟩, h4'⟩ := E'
  obtain rfl : B' = B := hB
  obtain rfl : m' = m := hm
  rfl

/-- **Theorem 1.1 (i)** (finite reconstruction), for every carrier. The metric `q` and the cubic `d`
determine the product `*` and with it the whole structure: the product of `J = ℝ1 ⊕ V` is
`(a + x)(b + y) = (ab + ⅓q(x,y)) + (ay + bx + x*y)`, the envelope `Der(J) ⊕ V` has the bracket
`[x,z] = D_{x,z} = [L_x, L_z]` on `V`, and the curvature operator `R(x,z)y = -[[x,z],y]` is the
associator `(x∘y)∘z - x∘(y∘z)` of `J`. -/
theorem IsCarrier.finite_reconstruction {E : EiconalAlgebra ℝ V} (hE : IsCarrier E) :
    (∀ E' : EiconalAlgebra ℝ V, E'.B = E.B → (∀ x y z, E'.c x y z = E.c x y z) → E' = E) ∧
    (∀ m : V → V → V, (∀ x y z, E.B (m x y) z = E.c x y z) → ∀ x y, m x y = E.mul x y) ∧
    (∀ (a b : ℝ) (x y : V), (a • (1 : E.J) + J.ofV E x) * (b • (1 : E.J) + J.ofV E y) =
      (a * b + 1 / 3 * E.B x y) • (1 : E.J) + J.ofV E (a • y + b • x + E.mul x y)) ∧
    (∀ x z, ⁅(Env.mk 0 x : Env hE), (Env.mk 0 z : Env hE)⁆ =
      Env.mk ⟨E.delta x z, delta_mem_kerDefect hE.nondeg x z⟩ 0) ∧
    ∀ x y z : V, ∃ r : V, -⁅⁅(Env.mk 0 x : Env hE), (Env.mk 0 z : Env hE)⁆, (Env.mk 0 y : Env hE)⁆ =
        Env.mk 0 r ∧
      J.ofV E r = (J.ofV E x * J.ofV E y) * J.ofV E z - J.ofV E x * (J.ofV E y * J.ofV E z) :=
  ⟨fun _ h h' => eq_of_tensor hE.nondeg h h', mul_unique hE.nondeg, hE.reconstruction.2.2.1,
    fun x z => (Env.killing_vec hE x z).1, fun x y z => ⟨_, Env.curvature hE x y z⟩⟩

/-- **Theorem 1.1 (ii)** (complementary motion), for every carrier, without the kernel of the Jacobi
operator: `ker D ≅ T_d(O(V,q)·d)`, where the tangent space is the image of `A ↦ A·d` on `so(V)`. The
isomorphism is `t ↦ A_t·d` with the skew operator `A_t` of `t` in `Λ²V` (`extEquiv`), and it
commutes with `Aut(J)`. The dimensions are 7, 20, 70, 273 for `dim V = 5, 8, 14, 26`, and except for
`dim V = 8` the module is irreducible. -/
theorem IsCarrier.complementary_motion {E : EiconalAlgebra ℝ V} (hE : IsCarrier E) :
    (∃ e : LinearMap.ker (curv hE) ≃ₗ[ℝ] LinearMap.range E.DcSo,
      (∀ t, (e t : E.Tri) = E.DcSo (extEquiv hE t.1)) ∧
      ∀ g ∈ Aut E, ∀ t t' : LinearMap.ker (curv hE),
        t'.1 = exteriorPower.map 2 g.toLinearMap t.1 → (e t' : E.Tri) = triRep E g (e t)) ∧
    (finrank ℝ V ≠ 8 → ∀ U : Submodule ℝ E.Tri, U ≤ LinearMap.range E.DcSo →
      (∀ g ∈ Aut E, ∀ F ∈ U, triRep E g F ∈ U) → U = ⊥ ∨ U = LinearMap.range E.DcSo) ∧
    (finrank ℝ V = 5 → finrank ℝ (LinearMap.ker (curv hE)) = 7) ∧
    (finrank ℝ V = 8 → finrank ℝ (LinearMap.ker (curv hE)) = 20) ∧
    (finrank ℝ V = 14 → finrank ℝ (LinearMap.ker (curv hE)) = 70) ∧
    (finrank ℝ V = 26 → finrank ℝ (LinearMap.ker (curv hE)) = 273) := by
  obtain ⟨⟨e₁, e₂, k1, k2⟩, k3, -⟩ := hE.two_seventy_three
  obtain ⟨-, -, h1, h2, h3, h4⟩ := hE.ladder
  have key : ∀ t, ((e₁.trans e₂) t : E.Tri) = E.DcSo (extEquiv hE t.1) := fun t => by
    rw [LinearEquiv.trans_apply, k1, k2]
  refine ⟨⟨e₁.trans e₂, key, fun g hg t t' h => ?_⟩, hE.irreducible_tangent,
    fun h => e₁.finrank_eq.trans (h1 h).2.2, fun h => e₁.finrank_eq.trans (h2 h).2.2,
    fun h => e₁.finrank_eq.trans (h3 h).2.2, fun h => e₁.finrank_eq.trans (h4 h).2.2⟩
  rw [key, key, h, (k3 g hg).1, (k3 g hg).2.2]

/-- **Theorem 1.1**, parts (i) and (ii) for the Albert cubic carrier, the trace-free part of
`H₃(𝕆)`. The envelope has dimension `78 = 52 + 26`, and `Λ²V` has dimension `325 = 52 + 273` with
`ker D ≅ T_d(O(26)·d)` irreducible of dimension 273, where the isomorphism is `t ↦ A_t·d`. The
fourth space of the paper, the kernel of the Jacobi operator of `𝕆P²`, is not treated. -/
theorem synthesis :
    ((∀ E' : EiconalAlgebra ℝ VO, E'.B = carrierO.B →
        (∀ x y z, E'.c x y z = carrierO.c x y z) → E' = carrierO) ∧
      (∀ x y z : VO, ∃ r : VO,
        -⁅⁅(Env.mk 0 x : Env isCarrier_O), (Env.mk 0 z : Env isCarrier_O)⁆,
          (Env.mk 0 y : Env isCarrier_O)⁆ = Env.mk 0 r ∧
        J.ofV carrierO r = (J.ofV carrierO x * J.ofV carrierO y) * J.ofV carrierO z -
          J.ofV carrierO x * (J.ofV carrierO y * J.ofV carrierO z)) ∧
      finrank ℝ carrierO.kerDefect = 52 ∧ finrank ℝ (Env isCarrier_O) = 78) ∧
    (finrank ℝ (⋀[ℝ]^2 VO) = 325 ∧ Function.Surjective (curv isCarrier_O) ∧
      (∃ e : LinearMap.ker (curv isCarrier_O) ≃ₗ[ℝ] LinearMap.range carrierO.DcSo,
        ∀ t, (e t : carrierO.Tri) = carrierO.DcSo (extEquiv isCarrier_O t.1)) ∧
      (∀ U : Submodule ℝ carrierO.Tri, U ≤ LinearMap.range carrierO.DcSo →
        (∀ g ∈ Aut carrierO, ∀ F ∈ U, triRep carrierO g F ∈ U) →
          U = ⊥ ∨ U = LinearMap.range carrierO.DcSo) ∧
      finrank ℝ (LinearMap.ker (curv isCarrier_O)) = 273) := by
  obtain ⟨a, -, -, -, b⟩ := isCarrier_O.finite_reconstruction
  obtain ⟨⟨c, c', -⟩, i, -, -, -, d⟩ := isCarrier_O.complementary_motion
  obtain ⟨e, -, -, -, -, f⟩ := isCarrier_O.channels_antisymmetric
  exact ⟨⟨a, b, (f finrank_VO).2.1, (Env.finrank_eq isCarrier_O).2.2.2.2.2 finrank_VO⟩,
    (f finrank_VO).1, e, ⟨c, c'⟩, i (by rw [finrank_VO]; norm_num), d finrank_VO⟩

end

end Albert27
