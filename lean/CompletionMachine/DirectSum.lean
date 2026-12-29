/-
"Ramanujan's Completion Machine", Section 9: the direct sum of two broken-lattice data
(Definition 9.1), the factorization of its broken object and the defect of a product
(Proposition 9.2), and the invariance of a product at the common level (Corollary 9.3).

The factorization is proved for broken objects that converge absolutely. The defect of a product is
proved for any bilinear product that is compatible with the actions, and then for functions with two
slash actions, where the product is slashed factor by factor.
-/
import CompletionMachine.Datum
import CompletionMachine.Slash
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

namespace CompletionMachine

open Module Complex MulOpposite

/-! ### The direct sum of two data -/

section Datum

variable {ι κ V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The form `B_A ⊕ B_B` on `V_A ⊕ V_B`. -/
noncomputable def formProd (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm ℝ (V × W) :=
  B.compl₁₂ (LinearMap.fst ℝ V W) (LinearMap.fst ℝ V W) +
    C.compl₁₂ (LinearMap.snd ℝ V W) (LinearMap.snd ℝ V W)

lemma formProd_apply (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W) (x y : V × W) :
    formProd B C x y = B x.1 y.1 + C x.2 y.2 := rfl

lemma level_lcm {a b : ℕ} {x : ℝ} (h : ∃ n : ℤ, (a : ℝ) * x = n) :
    ∃ n : ℤ, (Nat.lcm a b : ℝ) * x = n := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨c, hc⟩ := Nat.dvd_lcm_left a b
  exact ⟨c * n, by rw [hc]; push_cast; rw [← hn]; ring⟩

/-- **Definition 9.1**: the direct sum `𝔇_A ⊕ 𝔇_B`, with the walls of both data extended by zero and
with the level `lcm(N_A, N_B)`. That the direct sum is admissible at this level, the first statement
of **Proposition 9.2**, is `Datum.IsLevel.sum` in `Level.lean`; the fields `level_pos` and
`level_wall` are the part of it that belongs to the structure `Datum`. -/
noncomputable def Datum.sum (A : Datum ι V) (B : Datum κ W) : Datum (ι ⊕ κ) (V × W) where
  lat := A.lat.prod B.lat
  isLattice := by
    obtain ⟨m, b, hb⟩ := A.isLattice
    obtain ⟨n, c, hc⟩ := B.isLattice
    refine ⟨m + n, (b.prod c).reindex finSumFinEquiv, ?_⟩
    rw [Basis.range_reindex, hb, hc]
    have h : Set.range (b.prod c) = (LinearMap.inl ℤ V W) '' Set.range b ∪
        (LinearMap.inr ℤ V W) '' Set.range c := by
      ext x
      simp only [Set.mem_range, Sum.exists, Set.mem_union, Set.mem_image, exists_exists_eq_and,
        Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp]
      rfl
    rw [h, LinearMap.span_inl_union_inr]
  form := formProd A.form B.form
  form_symm x y := by rw [formProd_apply, formProd_apply, A.form_symm, B.form_symm]
  form_nondeg x h := by
    refine Prod.ext (A.form_nondeg _ fun y => ?_) (B.form_nondeg _ fun y => ?_)
    · simpa [formProd_apply] using h (y, 0)
    · simpa [formProd_apply] using h (0, y)
  form_integral x hx y hy := by
    obtain ⟨m, hm⟩ := A.form_integral _ hx.1 _ hy.1
    obtain ⟨n, hn⟩ := B.form_integral _ hx.2 _ hy.2
    exact ⟨m + n, by rw [formProd_apply, hm, hn]; push_cast; rfl⟩
  neg := A.neg.prod B.neg
  wall := Sum.elim (fun i => A.wall i ∘ₗ LinearMap.fst ℝ V W)
    (fun j => B.wall j ∘ₗ LinearMap.snd ℝ V W)
  wall_rational := by
    rintro (i | j) x hx
    · exact A.wall_rational i _ hx.1
    · exact B.wall_rational j _ hx.2
  deco := Sum.elim A.deco B.deco
  par := Sum.elim A.par B.par
  level := Nat.lcm A.level B.level
  level_pos := Nat.lcm_pos A.level_pos B.level_pos
  level_wall := by
    rintro (i | j) x hx
    · exact level_lcm (A.level_wall i _ hx.1)
    · rw [Nat.lcm_comm]; exact level_lcm (B.level_wall j _ hx.2)

lemma Datum.sum_level (A : Datum ι V) (B : Datum κ W) :
    (A.sum B).level = Nat.lcm A.level B.level := rfl

variable [Fintype ι] [Fintype κ]

/-- The wall kernel of the direct sum is `𝓑_A ⊗ 𝓑_B`. -/
theorem Datum.kernel_sum (A : Datum ι V) (B : Datum κ W) (τ : ℂ) (x : V × W) :
    (A.sum B).kernel τ x = A.kernel τ x.1 * B.kernel τ x.2 := Fintype.prod_sum_type _

/-- The terms of the broken object of the direct sum are the products of the terms. -/
theorem Datum.term_sum (A : Datum ι V) (B : Datum κ W) (τ : ℂ) (z : V × V) (w : W × W)
    (x : V × W) :
    (A.sum B).term τ ((z.1, w.1), (z.2, w.2)) x = A.term τ z x.1 * B.term τ w x.2 := by
  have h1 : (A.sum B).quad x = A.quad x.1 + B.quad x.2 := by
    rw [Datum.quad, Datum.quad, Datum.quad, ← add_div]; rfl
  have h2 : ∀ y : V × W, (A.sum B).form x y = A.form x.1 y.1 + B.form x.2 y.2 := fun _ => rfl
  rw [Datum.term, Datum.term, Datum.term, Datum.kernel_sum, h1, h2, h2]
  push_cast
  rw [mul_add, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * I * ((A.form x.1 z.1 + B.form x.2 w.1 : ℂ) +
      (A.form x.1 z.2 + B.form x.2 w.2) * I) =
      2 * Real.pi * I * (A.form x.1 z.1 + A.form x.1 z.2 * I) +
      2 * Real.pi * I * (B.form x.2 w.1 + B.form x.2 w.2 * I) by ring, Complex.exp_add]
  ring

/-- The terms of the broken object `F_{𝔇,μ}(τ, z)` are absolutely summable. -/
def Datum.Converges (D : Datum ι V) (μ : V) (τ : ℂ) (z : V × V) : Prop :=
  Summable fun x : D.lat => ‖D.term τ z (x + μ)‖

/-- **Proposition 9.2**, the factorization. If the broken objects of `𝔇_A` and `𝔇_B` converge
absolutely at `(τ, z_A)` and `(τ, z_B)`, then that of `𝔇_A ⊕ 𝔇_B` converges absolutely at
`(τ, (z_A, z_B))`, and `F_{𝔇_A ⊕ 𝔇_B}(τ, z_A, z_B) = F_{𝔇_A}(τ, z_A) F_{𝔇_B}(τ, z_B)`. -/
theorem Datum.broken_sum (A : Datum ι V) (B : Datum κ W) {μ : V} {ν : W} {τ : ℂ} {z : V × V}
    {w : W × W} (hA : A.Converges μ τ z) (hB : B.Converges ν τ w) :
    (A.sum B).Converges (μ, ν) τ ((z.1, w.1), (z.2, w.2)) ∧
      (A.sum B).broken (μ, ν) τ ((z.1, w.1), (z.2, w.2)) = A.broken μ τ z * B.broken ν τ w := by
  let e : A.lat × B.lat ≃ (A.sum B).lat :=
    { toFun := fun p => ⟨((p.1 : V), (p.2 : W)), p.1.2, p.2.2⟩
      invFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩) }
  have he : ∀ p : A.lat × B.lat, (A.sum B).term τ ((z.1, w.1), (z.2, w.2))
      ((e p : V × W) + (μ, ν)) = A.term τ z (p.1 + μ) * B.term τ w (p.2 + ν) :=
    fun p => A.term_sum B τ z w _
  constructor
  · have h : Summable ((fun x : (A.sum B).lat =>
        ‖(A.sum B).term τ ((z.1, w.1), (z.2, w.2)) ((x : V × W) + (μ, ν))‖) ∘ e) :=
      (hA.mul_norm hB).congr fun p => (congrArg _ (he p)).symm
    exact e.summable_iff.1 h
  · have h := e.tsum_eq (fun x : (A.sum B).lat =>
      (A.sum B).term τ ((z.1, w.1), (z.2, w.2)) ((x : V × W) + (μ, ν)))
    refine h.symm.trans ((tsum_congr he).trans ?_)
    exact (tsum_mul_tsum_of_summable_norm hA hB).symm

end Datum

/-! ### The defect of a product -/

section Product

variable {G M N P : Type*} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [DistribMulAction Gᵐᵒᵖ M] [DistribMulAction Gᵐᵒᵖ N] [DistribMulAction Gᵐᵒᵖ P]

/-- **Proposition 9.2**, formula for the defect of a product, for any biadditive product `m` with
`m(a|g, b|g) = m(a, b)|g`:
`D_g(F_A F_B) = D_g(F_A) F_B + F_A D_g(F_B) + D_g(F_A) D_g(F_B)`. -/
theorem defect_product (m : M →+ N →+ P) {g : G}
    (hm : ∀ a b, m (op g • a) (op g • b) = op g • m a b) (a : M) (b : N) :
    defect (m a b) g = m (defect a g) b + m a (defect b g) + m (defect a g) (defect b g) := by
  simp only [defect, ← hm, map_sub, AddMonoidHom.sub_apply]
  abel

/-- **Corollary 9.3**, first statement: if `F_A` is invariant under `G_A` and `F_B` under `G_B`,
then `F_A F_B` is invariant under `G_A ∩ G_B`. -/
theorem product_invariant (m : M →+ N →+ P)
    (hm : ∀ (g : G) a b, m (op g • a) (op g • b) = op g • m a b) {GA GB : Subgroup G} {a : M}
    {b : N}
    (ha : ∀ g ∈ GA, op g • a = a) (hb : ∀ g ∈ GB, op g • b = b) :
    ∀ g ∈ GA ⊓ GB, op g • m a b = m a b := by
  intro g hg
  rw [← hm, ha g hg.1, hb g hg.2]

end Product

section Slash

variable {G X : Type*} [Group G] [MulAction G X] {J J' : G → X → ℂˣ}

/-- The product of two automorphy factors is an automorphy factor. -/
lemma IsAutomorphyFactor.mul (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J') :
    IsAutomorphyFactor fun g x => J g x * J' g x := fun g h x => by
  change J (g * h) x * J' (g * h) x = _
  rw [hJ, hJ']; exact mul_mul_mul_comm _ _ _ _

/-- The pointwise product of functions with two slash actions, as a function with the slash action
of the product `J J'`. -/
noncomputable def slashMul (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J') :
    SlashFun hJ →+ SlashFun hJ' →+ SlashFun (hJ.mul hJ') :=
  AddMonoidHom.mk' (fun F => AddMonoidHom.mk' (fun F' x => F x * F' x)
    fun _ _ => funext fun _ => mul_add _ _ _)
    fun _ _ => AddMonoidHom.ext fun _ => funext fun _ => add_mul _ _ _

lemma slashMul_apply (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J') (F : SlashFun hJ)
    (F' : SlashFun hJ') (x : X) : slashMul hJ hJ' F F' x = F x * F' x := rfl

/-- The product is slashed factor by factor: `(F_A F_B)|g = (F_A|g)(F_B|g)`. -/
theorem slashMul_smul (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J') (g : G)
    (F : SlashFun hJ) (F' : SlashFun hJ') :
    slashMul hJ hJ' (op g • F) (op g • F') = op g • slashMul hJ hJ' F F' := by
  funext x
  rw [slashMul_apply, slash_apply, slash_apply, slash_apply, slashMul_apply]
  push_cast
  rw [mul_inv]; ring

/-- **Proposition 9.2**, formula for the defect of the merged object, for functions with two slash
actions. -/
theorem slash_defect_product (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J') (g : G)
    (F : SlashFun hJ) (F' : SlashFun hJ') (x : X) :
    defect (slashMul hJ hJ' F F') g x =
      defect F g x * F' x + F x * defect F' g x + defect F g x * defect F' g x :=
  congrFun (defect_product (slashMul hJ hJ') (slashMul_smul hJ hJ' g) F F') x

/-- **Corollary 9.3**, first statement, for functions with two slash actions. -/
theorem slash_product_invariant (hJ : IsAutomorphyFactor J) (hJ' : IsAutomorphyFactor J')
    {GA GB : Subgroup G} {F : SlashFun hJ} {F' : SlashFun hJ'} (hF : ∀ g ∈ GA, op g • F = F)
    (hF' : ∀ g ∈ GB, op g • F' = F') :
    ∀ g ∈ GA ⊓ GB, op g • slashMul hJ hJ' F F' = slashMul hJ hJ' F F' :=
  product_invariant _ (slashMul_smul hJ hJ') hF hF'

end Slash

/-- **Corollary 9.3**, second statement: `Γ₀(N_A) ∩ Γ₀(N_B) = Γ₀(lcm(N_A, N_B))`. -/
theorem Gamma0_inf (M N : ℕ) : CongruenceSubgroup.Gamma0 M ⊓ CongruenceSubgroup.Gamma0 N =
    CongruenceSubgroup.Gamma0 (Nat.lcm M N) := by
  ext g
  rw [Subgroup.mem_inf, CongruenceSubgroup.Gamma0_mem, CongruenceSubgroup.Gamma0_mem,
    CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]

end CompletionMachine
