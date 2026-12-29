/-
The minimal coefficient module of the half-lattice projector on Γ₁(4f²).
Distinct translates are a permutation basis. The defect span is the kernel of
coefficient summation in this basis, and has no invariant complement.
-/
import CompletionMachine.RepresentationLift
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace CompletionMachine
open Set MulOpposite CongruenceSubgroup
noncomputable section

section Orbit
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [DistribMulAction Gᵐᵒᵖ V] [SMulCommClass Gᵐᵒᵖ ℂ V] (P : V)

variable (G) in
/-- The set of distinct translates, without multiplicity. -/
def translates : Set V := range fun g : G => op g • P

omit [Module ℂ V] [SMulCommClass Gᵐᵒᵖ ℂ V] in
lemma self_mem_translates : P ∈ translates G P := ⟨1, by simp⟩

variable {P}

omit [SMulCommClass Gᵐᵒᵖ ℂ V] in
lemma orbit_functional (hi : LinearIndepOn ℂ id (translates G P)) (w : V → ℂ) :
    ∃ L : V →ₗ[ℂ] ℂ, ∀ x ∈ translates G P, L x = w x := by
  classical
  let B := Module.Basis.extend hi
  refine ⟨B.constr ℂ (fun i => w (B i)), fun x hx => ?_⟩
  let i := (⟨x, hi.subset_extend (subset_univ _) hx⟩ : hi.extend (subset_univ _))
  have hi' : B i = x := Module.Basis.extend_apply_self hi i
  rw [← hi']
  rw [B.constr_basis]

omit [SMulCommClass Gᵐᵒᵖ ℂ V] in
/-- Augmentation takes each translate to one. Its kernel on the orbit span
is precisely the smallest coefficient module of Section 7. -/
theorem augmentation_exact (hi : LinearIndepOn ℂ id (translates G P)) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ x ∈ translates G P, L x = 1) ∧
      Submodule.span ℂ (range (defect (G := G) P)) =
        Submodule.span ℂ (translates G P) ⊓ LinearMap.ker L := by
  obtain ⟨L, hL⟩ := orbit_functional hi (fun _ => 1)
  have hP := self_mem_translates (G := G) P
  refine ⟨L, hL, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · rintro _ ⟨g, rfl⟩
    have hg : op g • P ∈ translates G P := ⟨g, rfl⟩
    exact ⟨sub_mem (Submodule.subset_span hg) (Submodule.subset_span hP),
      LinearMap.mem_ker.2 (by rw [defect, map_sub, hL _ hg, hL _ hP, sub_self])⟩
  · rintro x ⟨hx, h0⟩
    have h : x - L x • P ∈ Submodule.span ℂ (range (defect (G := G) P)) := by
      clear h0
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rw [hL x hx, one_smul]
        obtain ⟨g, rfl⟩ := hx
        exact Submodule.subset_span ⟨g, rfl⟩
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, add_smul, add_sub_add_comm]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [map_smul, smul_assoc, ← smul_sub]
        exact Submodule.smul_mem _ c hx
    rwa [LinearMap.mem_ker.1 h0, zero_smul, sub_zero] at h

/-- A vector in the algebraic span of an infinite permutation orbit cannot
be fixed unless it is zero. -/
theorem orbit_fixed_zero (hi : LinearIndepOn ℂ id (translates G P))
    (hinf : (translates G P).Infinite) {x : V}
    (hx : x ∈ Submodule.span ℂ (translates G P)) (hf : ∀ g : G, op g • x = x) :
    x = 0 := by
  classical
  choose L hL using fun y : V => orbit_functional hi (fun z => if z = y then 1 else 0)
  have hfin : {y | L y x ≠ 0}.Finite := by
    clear hf
    induction hx using Submodule.span_induction with
    | mem v hv =>
      refine (finite_singleton v).subset fun y hy => ?_
      by_contra h
      exact hy (by rw [hL _ _ hv, ite_eq_right (Ne.symm h)])
    | zero => simp
    | add v w _ _ hv hw =>
      refine (hv.union hw).subset fun y hy => ?_
      by_contra! h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      exact hy (by rw [map_add, h.1, h.2, add_zero])
    | smul c v _ hv =>
      refine hv.subset fun y hy h => hy ?_
      rw [map_smul, h, smul_zero]
  obtain ⟨z, ⟨g, rfl⟩, hz⟩ := hinf.exists_notMem_finite hfin
  have hzero : L (op g • P) x = 0 := not_ne_iff.mp hz
  have hcoeff (y : V) (hy : y ∈ translates G P) : L y x = 0 := by
    obtain ⟨h, rfl⟩ := hy
    let k := op (h⁻¹ * g)
    have hk : k • (op h • P) = op g • P := by
      rw [smul_smul, ← op_mul, mul_inv_cancel_left]
    have he : L (op h • P) x = L (op g • P) (k • x) := by
      clear hf hzero hz hfin
      induction hx using Submodule.span_induction with
      | mem v hv =>
        have hv' : k • v ∈ translates G P := by
          obtain ⟨a, rfl⟩ := hv
          exact ⟨a * (h⁻¹ * g), by dsimp only; rw [op_mul, mul_smul]⟩
        rw [hL _ _ hv, hL _ _ hv', ← hk, (MulAction.injective k).eq_iff]
      | zero => simp
      | add v w _ _ hv hw => rw [smul_add, map_add, map_add, hv, hw]
      | smul c v _ hv => rw [smul_comm k c, map_smul, map_smul, hv]
    exact he.trans ((congrArg (L (op g • P)) (hf _)).trans hzero)
  obtain ⟨s, hs, hsx⟩ := Submodule.mem_span_finite_of_mem_span hx
  have hsum : ∑ y ∈ s, L y x • y = x := by
    clear hf hzero hz hfin hx hcoeff
    induction hsx using Submodule.span_induction with
    | mem v hv =>
      have hv' : v ∈ s := hv
      simp [hL _ _ (hs hv), Finset.sum_ite_eq, hv']
    | zero => simp
    | add v w _ _ hv hw => simp only [map_add, add_smul, Finset.sum_add_distrib, hv, hw]
    | smul c v _ hv => simp only [map_smul, smul_assoc, ← Finset.smul_sum, hv]
  exact hsum.symm.trans (Finset.sum_eq_zero fun y hy => by rw [hcoeff y (hs hy), zero_smul])

/-- The augmentation on the orbit span is equivariant and onto. A section
would have to send one to a fixed vector in the fibre over one. -/
theorem augmentation_nonsplit (hi : LinearIndepOn ℂ id (translates G P))
    (hinf : (translates G P).Infinite) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ x ∈ translates G P, L x = 1) ∧
      Submodule.span ℂ (range (defect (G := G) P)) =
        Submodule.span ℂ (translates G P) ⊓ LinearMap.ker L ∧
      (∀ x ∈ Submodule.span ℂ (translates G P), ∀ g : G, L (op g • x) = L x) ∧
      (∀ c : ℂ, ∃ x ∈ Submodule.span ℂ (translates G P), L x = c) ∧
      ¬ ∃ x ∈ Submodule.span ℂ (translates G P), L x = 1 ∧ ∀ g : G, op g • x = x := by
  obtain ⟨L, hL, hker⟩ := augmentation_exact hi
  refine ⟨L, hL, hker, ?_, ?_, ?_⟩
  · intro x hx g
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [hL _ hx]
      apply hL
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a * g, by dsimp only; rw [op_mul, mul_smul]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, map_add, map_add, hx, hy]
    | smul c x _ hx => rw [smul_comm (op g) c, map_smul L c, map_smul L c, hx]
  · intro c
    have hp := self_mem_translates (G := G) P
    exact ⟨c • P, Submodule.smul_mem _ c (Submodule.subset_span hp),
      by rw [map_smul, hL _ hp, smul_eq_mul, mul_one]⟩
  · rintro ⟨x, hx, h1, hf⟩
    rw [orbit_fixed_zero hi hinf hx hf, map_zero] at h1
    exact zero_ne_one h1

theorem orbit_obstruction (hi : LinearIndepOn ℂ id (translates G P))
    (hinf : (translates G P).Infinite) :
    P ∉ Submodule.span ℂ (range (defect (G := G) P)) ∧
    defClass (isCoefficientModule_span (G := G) (K := ℂ) P) ≠ 0 := by
  obtain ⟨L, hL, hker⟩ := augmentation_exact hi
  have hp := self_mem_translates (G := G) P
  have hn : P ∉ Submodule.span ℂ (range (defect (G := G) P)) := by
    rw [hker]
    exact fun h => one_ne_zero ((hL _ hp).symm.trans (LinearMap.mem_ker.1 h.2))
  refine ⟨hn, fun h => ?_⟩
  obtain ⟨A, hA⟩ := (nonempty_Comp_iff (isCoefficientModule_span (G := G) (K := ℂ) P)).2 h
  obtain ⟨ha, hf⟩ := mem_Comp_iff.1 hA
  have ha' := ha
  rw [hker] at ha'
  have hz := orbit_fixed_zero hi hinf (add_mem (Submodule.subset_span hp) ha'.1) hf
  apply hn
  exact (show -A ∈ Submodule.span ℂ (range (defect (G := G) P)) from neg_mem ha) |>
    fun hmem => (congrArg (· ∈ Submodule.span ℂ (range (defect (G := G) P)))
      (eq_neg_of_add_eq_zero_left hz)).mpr hmem
end Orbit

section Arithmetic
variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

local notation "N" => (4 * f ^ 2)

/-- The subgroup is taken inside Γ₀ so its action is the restriction of the
existing slash, with the same multiplier. -/
scoped instance gammaOneSlash {n : ℕ} {J : Gamma0 n → UpperHalfPlane → ℂˣ}
    (hJ : IsAutomorphyFactor J) : DistribMulAction (Gamma1' n)ᵐᵒᵖ (SlashFun hJ) :=
  DistribMulAction.compHom _ (Gamma1' n).subtype.op

scoped instance gammaOneComm {n : ℕ} {J : Gamma0 n → UpperHalfPlane → ℂˣ}
    (hJ : IsAutomorphyFactor J) : SMulCommClass (Gamma1' n)ᵐᵒᵖ ℂ (SlashFun hJ) :=
  ⟨fun g c v => smul_comm (op (g.unop : Gamma0 n)) c v⟩

lemma same_cusp_gammaOne (g h : Gamma1' N)
    (e : g.1.1.1 1 0 * h.1.1.1 1 1 = h.1.1.1 1 0 * g.1.1.1 1 1) :
    op g • halfProj χ = op h • halfProj χ := by
  have hc : (g.1 * h.1⁻¹).1.1 1 0 = 0 := by
    change (g.1.1 * h.1.1⁻¹).1 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  have hd : (g.1 * h.1⁻¹).1.1 1 1 = 1 := by
    rcases diag_of_lowerLeft hc with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact h1
    have hm := ((Gamma1_to_Gamma0_mem _).1 (g * h⁻¹).property).2.1
    change (((g.1 * h.1⁻¹).1.1 1 1 : ℤ) : ZMod N) = 1 at hm
    rw [h1, Int.cast_neg, Int.cast_one] at hm
    have h2 : (2 : ZMod N) = 0 := by
      exact (show (2 : ZMod N) = 1 + 1 by norm_num).trans (eq_neg_iff_add_eq_zero.mp hm.symm)
    have he : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).1 (by simpa using h2)
    have hf : 0 < f ^ 2 := pow_pos (NeZero.pos f) _
    have := Nat.le_of_dvd (by decide : 0 < 2) he
    omega
  change op g.1 • halfProj χ = op h.1 • halfProj χ
  calc
    _ = op h.1 • op (g.1 * h.1⁻¹) • halfProj χ := by
      rw [smul_smul, ← op_mul, inv_mul_cancel_right]
    _ = _ := by rw [slash_halfProj_translation χ _ hc hd]

/-- On Γ₁ equal cusps now mean equal translates, so Remark 20.4
applies to the subtype of distinct orbit points itself. -/
theorem gammaOne_independent (hodd : χ.Odd) :
    LinearIndepOn ℂ id (translates (Gamma1' N) (halfProj χ)) := by
  let X := translates (Gamma1' N) (halfProj χ)
  choose g hg using fun x : X => (show ∃ g : Gamma1' N, op g • halfProj χ = x.val from x.property)
  have ht := linearIndependent_slash_halfProj χ hodd (fun x => (g x).1)
    (fun i j hij he => hij (Subtype.ext ((hg i).symm.trans
      ((same_cusp_gammaOne χ _ _ he).trans (hg j)))))
  change LinearIndependent ℂ (fun i : X => i.val)
  convert ht using 1
  exact funext fun i => (hg i).symm

lemma gammaOne_infinite (hodd : χ.Odd) :
    (translates (Gamma1' N) (halfProj χ)).Infinite := by
  have hindex : (Gamma1' N).index ≠ 0 := by
    rw [Gamma1', ← MonoidHom.ker_toHomUnits]
    exact Subgroup.FiniteIndex.index_ne_zero
  exact fun h => halfProj_span_infinite_of_finiteIndex χ hodd _ hindex
    (FiniteDimensional.span_of_finite ℂ h)

/-- Coordinates in the free vector space on distinct translates. -/
def gammaOneCoordinates (hodd : χ.Odd) :
    Submodule.span ℂ (translates (Gamma1' N) (halfProj χ)) ≃ₗ[ℂ]
      (translates (Gamma1' N) (halfProj χ) →₀ ℂ) := by
  let X := translates (Gamma1' N) (halfProj χ)
  have hi : LinearIndependent ℂ (fun x : X => x.val) := gammaOne_independent χ hodd
  have he : range (fun x : X => x.val) = X := Subtype.range_coe
  exact (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) he.symm)).trans
    (Module.Basis.span hi).repr

/-- Answer to the question following Theorem 7.5. -/
theorem halfProj_notMem_gammaOne_defects (hodd : χ.Odd) :
    halfProj χ ∉ Submodule.span ℂ (range (defect (G := Gamma1' N) (halfProj χ))) :=
  (orbit_obstruction (gammaOne_independent χ hodd) (gammaOne_infinite χ hodd)).1

/-- Nonvanishing in the actual quotient H¹ of Section 7. -/
theorem halfProj_gammaOne_obstruction (hodd : χ.Odd) :
    defClass (isCoefficientModule_span (G := Gamma1' N) (K := ℂ) (halfProj χ)) ≠ 0 :=
  (orbit_obstruction (gammaOne_independent χ hodd) (gammaOne_infinite χ hodd)).2

end Arithmetic
end
end CompletionMachine
