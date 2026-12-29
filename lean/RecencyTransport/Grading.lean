/-
"Identity-Protected Recency Transport", Proposition 4.1: which boundary conditions commute with a
grading of the fibre.

The projectors of the grading are operators `Q` of the fibre `E`. The operator `I ⊗ Q` of
`L²(a, b; E)` is `liftQ Q`, and the operator `I ⊗ Q` of `ℂ² ⊗ E` is `tId Q`. The results hold for
every bounded operator `Q` of `E`, and for every family of such operators. For the
`(ℤ/2)³`-grading of the Albert algebra see `Selection.lean`, and for the channels `Channels.lean`.

* `H_B` commutes with `I ⊗ Q` if and only if `B` does.
* By Krein's formula `[(H_B - z)⁻¹, I ⊗ Q] = γ(z) [(B - M(z))⁻¹, I ⊗ Q] γ(z̄)*`, and this is
  `-γ(z) (B - M(z))⁻¹ [B, I ⊗ Q] (B - M(z))⁻¹ γ(z̄)*`.
* The boundary matrix `B_β ⊗ I` commutes with every `I ⊗ Q`, and so do the functions of `H^id`.
* The `B` that commute with a family of operators which are not all scalar form a null set.
-/
import Mathlib.LinearAlgebra.Center
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RecencyTransport.Calculus
import RecencyTransport.Krein

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate
open RecencyOperator (eig)
open scoped InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a b α β L : ℝ} {z ρ : ℂ}

/-! ### The operators `I ⊗ Q` -/

/-- `I ⊗ Q` on `ℂ² ⊗ E`. -/
def tId (Q : E →L[ℂ] E) : Bd E →ₗ[ℂ] Bd E where
  toFun p := pair (Q (p 0)) (Q (p 1))
  map_add' _ _ := pair_ext (map_add Q _ _) (map_add Q _ _)
  map_smul' _ _ := pair_ext (map_smul Q _ _) (map_smul Q _ _)

@[simp] lemma tId_zero (Q : E →L[ℂ] E) (p : Bd E) : tId Q p 0 = Q (p 0) := rfl
@[simp] lemma tId_one (Q : E →L[ℂ] E) (p : Bd E) : tId Q p 1 = Q (p 1) := rfl

lemma bv0_map (Q : E →L[ℂ] E) (u : ℝ → E) :
    bv0 a b (fun t => Q (u t)) = tId Q (bv0 a b u) := rfl

lemma bv1_map (Q : E →L[ℂ] E) (u' : ℝ → E) :
    bv1 a b (fun t => Q (u' t)) = tId Q (bv1 a b u') := pair_ext rfl (map_neg Q _).symm

/-- `I ⊗ Q` on `L²(a, b; E)`: the operator `Q` is applied at every point. -/
noncomputable def liftQ (Q : E →L[ℂ] E) : L2 a b E →L[ℂ] L2 a b E := Q.compLpL 2 (iv a b)

lemma liftQ_ae (Q : E →L[ℂ] E) (f : L2 a b E) : liftQ Q f =ᵐ[iv a b] fun t => Q (f t) :=
  ContinuousLinearMap.coeFn_compLpL Q f

/-- The unbounded operator `A` commutes with the bounded operator `T`: `T` maps the domain of `A`
into itself, and `A T = T A` there. -/
def Commutes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →ₗ.[ℂ] H)
    (T : H →L[ℂ] H) : Prop :=
  ∀ u : A.domain, ∃ h : T u ∈ A.domain, A ⟨T u, h⟩ = T (A u)

/-- An operator commutes with `T` if and only if its resolvent does. -/
theorem commutes_iff_resolvent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} {R : H →L[ℂ] H} (hR : IsResolvent A z R) (T : H →L[ℂ] H) :
    Commutes A T ↔ R ∘L T = T ∘L R := by
  constructor
  · intro h
    ext1 f
    obtain ⟨h1, h2⟩ := h ⟨R f, hR.mem f⟩
    have h3 := hR.left ⟨_, h1⟩
    rw [h2] at h3
    have h4 : T (A ⟨R f, hR.mem f⟩) - z • T (R f) = T f := by
      rw [← map_smul, ← map_sub, hR.right]
    change R (T (A ⟨R f, hR.mem f⟩) - z • T (R f)) = T (R f) at h3
    rwa [h4] at h3
  · intro h u
    have h1 : ∀ f, R (T f) = T (R f) := fun f => congrArg (fun S : H →L[ℂ] H => S f) h
    have h2 : T u = R (T (A u - z • (u : H))) := by rw [h1, hR.left]
    have h3 : T u ∈ A.domain := h2 ▸ hR.mem _
    refine ⟨h3, ?_⟩
    have h4 := hR.right (T (A u - z • (u : H)))
    have h5 : (⟨T u, h3⟩ : A.domain) = ⟨R (T (A u - z • (u : H))), hR.mem _⟩ := Subtype.ext h2
    rw [h5, sub_eq_iff_eq_add.1 h4, ← h2, map_sub, map_smul, sub_add_cancel]

variable [FiniteDimensional ℂ E] {Θ : Submodule ℂ (Bd E × Bd E)}

/-! ### The criterion -/

/-- If the relation `Θ` is invariant under `I ⊗ Q`, then the extension commutes with `I ⊗ Q`. -/
lemma commutes_extOp (hab : a ≤ b) (α : ℝ) {Q : E →L[ℂ] E}
    (hQ : ∀ p ∈ Θ, (tId Q p.1, tId Q p.2) ∈ Θ) : Commutes (extOp α Θ a b) (liftQ Q) := by
  rintro ⟨g, u, u', hu, hg⟩
  have h1 : Dom Θ a b (fun t => Q (u t)) (fun t => Q (u' t)) := ⟨hu.h2.map hab Q, by
    rw [bv0_map, bv1_map]; exact hQ _ hu.bc⟩
  have h2 : liftQ Q g =ᵐ[iv a b] fun t => Q (u t) := by
    filter_upwards [liftQ_ae Q g, hg] with t h3 h4
    rw [h3, h4]
  refine ⟨⟨_, _, h1, h2⟩, Lp.ext ?_⟩
  filter_upwards [ext_apply (α := α) (Θ := Θ) ⟨_, _, _, h1, h2⟩ h1.h2 h2, hu.h2.sch_map hab Q α,
    liftQ_ae Q (extOp α Θ a b ⟨g, u, u', hu, hg⟩),
    ext_apply (α := α) (Θ := Θ) ⟨g, u, u', hu, hg⟩ hu.h2 hg] with t h3 h4 h5 h6
  rw [h3, h4, h5, h6]

/-- **Proposition 4.1**, the criterion for one operator `Q` of the fibre: the extension `H_B`
commutes with `I ⊗ Q` if and only if the boundary matrix `B` does. -/
theorem commutes_iff (hab : a < b) (α : ℝ) (B : Bd E →ₗ[ℂ] Bd E) (Q : E →L[ℂ] E) :
    Commutes (HB α B a b) (liftQ Q) ↔ B ∘ₗ tId Q = tId Q ∘ₗ B := by
  constructor
  · intro h
    refine LinearMap.ext fun p => ?_
    obtain ⟨u, u', hu, h0, h1⟩ := H2.traces_surjective hab p (B p)
    have hd : Dom B.graph a b u u' := ⟨hu, mem_graph.2 (by rw [h0, h1])⟩
    obtain ⟨⟨v, v', hv, hv1⟩, -⟩ := h (hd.toExt α)
    have h2 : v =ᵐ[iv a b] fun t => Q (u t) := by
      filter_upwards [hv1, liftQ_ae Q ((hd.toExt α : (HB α B a b).domain) : L2 a b E),
        hd.coe_toExt (α := α)] with t h3 h4 h5
      rw [← h3, h4, h5]
    obtain ⟨h3, h4, -⟩ := hv.h2.ext hab (hu.map hab.le Q) h2
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have h5 : bv0 a b v = tId Q p := by
      rw [← h0, ← bv0_map]; exact pair_ext (h3 a ha) (h3 b hb)
    have h6 : bv1 a b v' = tId Q (B p) := by
      rw [← h1, ← bv1_map]; exact pair_ext (h4 a ha) (congrArg Neg.neg (h4 b hb))
    have h7 : bv1 a b v' = B (bv0 a b v) := mem_graph.1 hv.bc
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h5, ← h7, h6]
  · intro h
    refine commutes_extOp hab.le α fun p hp => mem_graph.2 ?_
    have h1 := LinearMap.congr_fun h p.1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← mem_graph.1 hp] at h1
    exact h1.symm

/-- **Proposition 4.1**, the criterion for a family `Q_g`, for example the projectors of a
grading. -/
theorem grading_iff {ι : Type*} (hab : a < b) (α : ℝ) (B : Bd E →ₗ[ℂ] Bd E) (Q : ι → E →L[ℂ] E) :
    (∀ g, Commutes (HB α B a b) (liftQ (Q g))) ↔ ∀ g, B ∘ₗ tId (Q g) = tId (Q g) ∘ₗ B :=
  forall_congr' fun g => commutes_iff hab α B (Q g)

/-! ### The leakage commutator -/

omit [FiniteDimensional ℂ E] in
/-- `M(z)` is scalar in the fibre. -/
lemma weylM_comm (ρ : ℂ) (L : ℝ) (Q : E →L[ℂ] E) :
    weylM E ρ L ∘ₗ tId Q = tId Q ∘ₗ weylM E ρ L := by
  refine LinearMap.ext fun p => pair_ext ?_ ?_ <;>
    simp [weylM_apply, map_add, map_sub, map_smul]

/-- `γ(z)` is scalar in the fibre. -/
lemma gammaL_comm (ρ : ℂ) (a b : ℝ) (Q : E →L[ℂ] E) (p : Bd E) :
    liftQ Q (gammaL E ρ a b p) = gammaL E ρ a b (tId Q p) := by
  refine Lp.ext ?_
  filter_upwards [liftQ_ae Q (gammaL E ρ a b p), gammaL_ae ρ a b p, gammaL_ae ρ a b (tId Q p)]
    with t h1 h2 h3
  rw [h1, h2, h3, gammaFun, gammaFun, map_add, map_smul, map_smul, tId_zero, tId_one]

/-- `γ(z)*` is scalar in the fibre. -/
lemma adjoint_gammaL_comm (ρ : ℂ) (a b : ℝ) (Q : E →L[ℂ] E) (f : L2 a b E) :
    have : CompleteSpace E := FiniteDimensional.complete ℂ E
    ((gammaL E ρ a b)†) (liftQ Q f) = tId Q (((gammaL E ρ a b)†) f) := by
  intro
  refine ext_inner_left ℂ fun h => ?_
  have h1 : inner ℂ h (tId Q (((gammaL E ρ a b)†) f)) =
      inner ℂ (tId (Q†) h) (((gammaL E ρ a b)†) f) := by
    rw [inner_bd, inner_bd]
    simp only [tId_zero, tId_one, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← gammaL_comm, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [liftQ_ae Q f, liftQ_ae (Q†) (gammaL E ρ a b h)] with t h2 h3
  rw [h2, h3, ContinuousLinearMap.adjoint_inner_left]

variable {B : Bd E →ₗ[ℂ] Bd E}

/-- **Proposition 4.1**, the leakage commutator. The commutator of the resolvent of `H_B` with
`I ⊗ Q` is `γ(z) [(B - M(z))⁻¹, I ⊗ Q] γ(z̄)*`: all the mixing comes from `(B - M(z))⁻¹`. -/
theorem leakage [Nontrivial E] (hab : a < b) {RD RB : L2 a b E →L[ℂ] L2 a b E}
    (hD : IsResolvent (HD E α a b) z RD) (hB : IsResolvent (HB α B a b) z RB) (Q : E →L[ℂ] E) :
    have : CompleteSpace E := FiniteDimensional.complete ℂ E
    RB ∘L liftQ Q - liftQ Q ∘L RB = gammaL E (rho α z) a b ∘L
      (LinearMap.toContinuousLinearMap
        (Ring.inverse (B - weylM E (rho α z) (b - a)) ∘ₗ tId Q -
          tId Q ∘ₗ Ring.inverse (B - weylM E (rho α z) (b - a)))) ∘L
        (gammaL E (rho α (conj z)) a b)† := by
  intro
  have h1 : Commutes (HD E α a b) (liftQ Q) := commutes_extOp hab.le α fun p hp => by
    rw [mem_dirichlet] at hp ⊢
    simp only [hp, map_zero]
  have h2 := (commutes_iff_resolvent hD _).1 h1
  obtain ⟨-, h3⟩ := krein hab hD hB
  ext1 f
  have h4 : RD (liftQ Q f) = liftQ Q (RD f) := congrArg (fun S : L2 a b E →L[ℂ] _ => S f) h2
  rw [h3]
  simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, map_add, map_sub, gammaL_comm,
    adjoint_gammaL_comm, h4]
  abel

omit [FiniteDimensional ℂ E] in
/-- **Proposition 4.1**: `(B - M(z))⁻¹` commutes with `I ⊗ Q` if and only if `B` does. -/
theorem inverse_comm_iff (ρ : ℂ) (L : ℝ) (hU : IsUnit (B - weylM E ρ L)) (Q : E →L[ℂ] E) :
    Ring.inverse (B - weylM E ρ L) ∘ₗ tId Q = tId Q ∘ₗ Ring.inverse (B - weylM E ρ L) ↔
      B ∘ₗ tId Q = tId Q ∘ₗ B := by
  obtain ⟨U, hU⟩ := hU
  have h1 : Commute (↑U⁻¹ : Module.End ℂ (Bd E)) (tId Q) ↔
      Commute (U : Module.End ℂ (Bd E)) (tId Q) := Commute.units_inv_left_iff
  have h2 : Commute (weylM E ρ L : Module.End ℂ (Bd E)) (tId Q) := weylM_comm ρ L Q
  rw [← hU, Ring.inverse_unit]
  refine h1.trans ⟨fun h => ?_, fun h => ?_⟩
  · have := h.add_left h2
    rwa [hU, sub_add_cancel] at this
  · rw [hU]; exact Commute.sub_left h h2

omit [FiniteDimensional ℂ E] in
/-- The commutator of `(B - M(z))⁻¹` with `I ⊗ Q` is
`-(B - M(z))⁻¹ [B, I ⊗ Q] (B - M(z))⁻¹`. -/
theorem inverse_commutator (ρ : ℂ) (L : ℝ) (hU : IsUnit (B - weylM E ρ L)) (Q : E →L[ℂ] E) :
    Ring.inverse (B - weylM E ρ L) ∘ₗ tId Q - tId Q ∘ₗ Ring.inverse (B - weylM E ρ L) =
      -(Ring.inverse (B - weylM E ρ L) ∘ₗ (B ∘ₗ tId Q - tId Q ∘ₗ B) ∘ₗ
        Ring.inverse (B - weylM E ρ L)) := by
  have h1 := Ring.inverse_mul_cancel _ hU
  have h2 := Ring.mul_inverse_cancel _ hU
  have h3 : weylM E ρ L * tId Q = tId Q * weylM E ρ L := weylM_comm ρ L Q
  have h4 : B * tId Q - tId Q * B =
      (B - weylM E ρ L) * tId Q - tId Q * (B - weylM E ρ L) := by
    rw [sub_mul, mul_sub, h3]; abel
  set X := B - weylM E ρ L
  change Ring.inverse X * tId Q - tId Q * Ring.inverse X =
    -(Ring.inverse X * ((B * tId Q - tId Q * B) * Ring.inverse X))
  rw [h4, sub_mul, mul_sub, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc (tId Q), h2, mul_one,
    neg_sub]

/-- **Proposition 4.1**, the leakage commutator `[B, I ⊗ Q]` in the resolvent:
`[(H_B - z)⁻¹, I ⊗ Q] = -γ(z) (B - M(z))⁻¹ [B, I ⊗ Q] (B - M(z))⁻¹ γ(z̄)*`. The left side is zero
only if `[B, I ⊗ Q]` is zero. -/
theorem leakage_commutator [Nontrivial E] (hab : a < b) {RD RB : L2 a b E →L[ℂ] L2 a b E}
    (hD : IsResolvent (HD E α a b) z RD) (hB : IsResolvent (HB α B a b) z RB) (Q : E →L[ℂ] E) :
    have : CompleteSpace E := FiniteDimensional.complete ℂ E
    RB ∘L liftQ Q - liftQ Q ∘L RB = -(gammaL E (rho α z) a b ∘L
      (LinearMap.toContinuousLinearMap (Ring.inverse (B - weylM E (rho α z) (b - a)) ∘ₗ
        (B ∘ₗ tId Q - tId Q ∘ₗ B) ∘ₗ Ring.inverse (B - weylM E (rho α z) (b - a)))) ∘L
        (gammaL E (rho α (conj z)) a b)†) ∧
    (RB ∘L liftQ Q - liftQ Q ∘L RB = 0 ↔ B ∘ₗ tId Q - tId Q ∘ₗ B = 0) := by
  intro
  refine ⟨?_, ?_⟩
  · rw [leakage hab hD hB Q, inverse_commutator _ _ (krein hab hD hB).1, map_neg,
      ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
  · rw [sub_eq_zero, sub_eq_zero, ← commutes_iff_resolvent hB, commutes_iff hab]

/-! ### The protecting boundary condition -/

omit [FiniteDimensional ℂ E] in
/-- `B_β ⊗ I` is scalar in the fibre. -/
lemma robinB_comm (β : ℝ) (Q : E →L[ℂ] E) : robinB E β ∘ₗ tId Q = tId Q ∘ₗ robinB E β :=
  LinearMap.ext fun _ => pair_ext (map_smul Q _ _).symm (map_smul Q _ _).symm

lemma co_liftQ (hab : a < b) (β : ℝ) (n : ℕ) (Q : E →L[ℂ] E) (g : L2 a b E) :
    co (modeL E β hab) n (liftQ Q g) = Q (co (modeL E β hab) n g) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  rw [co_modeL, co_modeL, coeff, coeff,
    ← Q.integral_comp_comm (integrable_phi_smul β n (Lp.memLp g))]
  refine integral_congr_ae ?_
  filter_upwards [liftQ_ae Q g] with t ht
  rw [ht, map_smul]

/-- **Proposition 4.1**, the protecting boundary condition: `H^id` commutes with every operator
`I ⊗ Q` of the fibre, and so do the functions `F(H^id)`, the spectral projections `P_n` and the
shadow `Sh_r`. -/
theorem protected_commutes (hL : 0 < L) (α : ℝ) (Q : E →L[ℂ] E) :
    Commutes (Hid E α L) (liftQ Q) ∧
    (∀ F, BddSpec α α 0 L F → fc E α α hL F ∘L liftQ Q = liftQ Q ∘L fc E α α hL F) ∧
    (∀ n, specProj E α hL n ∘L liftQ Q = liftQ Q ∘L specProj E α hL n) ∧
    ∀ r, Sh E α hL r ∘L liftQ Q = liftQ Q ∘L Sh E α hL r := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV := isSum_modeL (E := E) α hL
  refine ⟨(commutes_iff hL α _ Q).2 (robinB_comm α Q), fun F hF => ?_, fun n => ?_, fun r => ?_⟩
  · refine ContinuousLinearMap.ext fun g => hV.ext_co fun k => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, co_liftQ, fc,
      hV.co_diag hF, hV.co_diag hF, co_liftQ, map_smul]
  · refine ContinuousLinearMap.ext fun g => hV.ext_co fun k => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, co_liftQ, specProj,
      proj_apply, proj_apply, hV.co_apply, hV.co_apply, co_liftQ]
    split_ifs <;> simp
  · refine ContinuousLinearMap.ext fun g => hV.ext_co fun k => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, co_liftQ, co_Sh, co_Sh,
      co_liftQ]
    split_ifs <;> simp

omit [FiniteDimensional ℂ E] in
/-- The values of `u` lie in `S` almost everywhere if and only if the orthogonal projection onto `S`
fixes `u`. -/
lemma ae_mem_iff (S : Submodule ℂ E) [S.HasOrthogonalProjection] (u : L2 a b E) :
    (∀ᵐ t ∂iv a b, u t ∈ S) ↔ liftQ S.starProjection u = u := by
  constructor
  · intro h
    refine Lp.ext ?_
    filter_upwards [liftQ_ae S.starProjection u, h] with t h1 h2
    rw [h1, Submodule.starProjection_eq_self_iff.2 h2]
  · intro h
    filter_upwards [liftQ_ae S.starProjection u] with t h1
    rw [h] at h1
    rw [h1]
    exact Submodule.starProjection_apply_mem _ _

/-- The functions of `H^id` preserve the space of the `u` whose values lie in a given subspace `S`
of the fibre almost everywhere, and so do the `P_n` and the shadow `Sh_r`. -/
theorem protected_invariant (hL : 0 < L) (α : ℝ) (S : Submodule ℂ E) {u : L2 0 L E}
    (hu : ∀ᵐ t ∂iv 0 L, u t ∈ S) :
    (∀ F, BddSpec α α 0 L F → ∀ᵐ t ∂iv 0 L, fc E α α hL F u t ∈ S) ∧
    (∀ n, ∀ᵐ t ∂iv 0 L, specProj E α hL n u t ∈ S) ∧
    ∀ r, ∀ᵐ t ∂iv 0 L, Sh E α hL r u t ∈ S := by
  have h := protected_commutes hL α (E := E) S.starProjection
  have h1 := (ae_mem_iff S u).1 hu
  have h2 : ∀ {A : L2 0 L E →L[ℂ] L2 0 L E},
      A ∘L liftQ S.starProjection = liftQ S.starProjection ∘L A → ∀ᵐ t ∂iv 0 L, A u t ∈ S :=
    fun {A} hA => (ae_mem_iff S (A u)).2 <| by
      have h3 := congrArg (fun B : L2 0 L E →L[ℂ] L2 0 L E => B u) hA
      simp only [ContinuousLinearMap.comp_apply, h1] at h3
      exact h3.symm
  exact ⟨fun F hF => h2 (h.2.1 F hF), fun n => h2 (h.2.2.1 n), fun r => h2 (h.2.2.2 r)⟩

/-! ### Almost every boundary matrix leaks -/

/-- The self-adjoint boundary matrices: a real vector space of finite dimension. -/
abbrev SelfAdj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Type _ :=
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  selfAdjoint.submodule ℝ (Bd E →L[ℂ] Bd E)

/-- The self-adjoint boundary matrices that commute with every `I ⊗ Q_g`. -/
def compat {ι : Type*} (Q : ι → E →L[ℂ] E) : Submodule ℝ (SelfAdj E) where
  carrier := {B | ∀ g, B.1.toLinearMap ∘ₗ tId (Q g) = tId (Q g) ∘ₗ B.1.toLinearMap}
  add_mem' {A B} hA hB g := by
    have h1 := hA g
    have h2 := hB g
    refine LinearMap.ext fun p => ?_
    have h3 := LinearMap.congr_fun h1 p
    have h4 := LinearMap.congr_fun h2 p
    simp only [LinearMap.comp_apply] at h3 h4 ⊢
    change A.1 _ + B.1 _ = tId (Q g) (A.1 p + B.1 p)
    rw [map_add]
    exact congrArg₂ _ h3 h4
  zero_mem' g := LinearMap.ext fun p => (map_zero (tId (Q g))).symm
  smul_mem' c B hB g := by
    refine LinearMap.ext fun p => ?_
    have h3 := LinearMap.congr_fun (hB g) p
    simp only [LinearMap.comp_apply] at h3 ⊢
    change c • B.1 _ = tId (Q g) (c • B.1 p)
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    exact congrArg _ h3

/-- If `Q` is not a multiple of the identity, then some self-adjoint boundary matrix does not
commute with `I ⊗ Q`. It is `I ⊗ P`, where `P` is the orthogonal projection onto a line that `Q`
does not map into itself. -/
lemma exists_leaking {Q : E →L[ℂ] E} (hQ : ∀ c : ℂ, Q ≠ c • 1) :
    ∃ B : SelfAdj E, B.1.toLinearMap ∘ₗ tId Q ≠ tId Q ∘ₗ B.1.toLinearMap := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨v, hv⟩ : ∃ v, Q v ∉ Submodule.span ℂ {v} := by
    by_contra! h
    obtain ⟨c, hc⟩ := Q.toLinearMap.exists_eq_smul_id_of_forall_notLinearIndependent fun v hv => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h v)
      have := LinearIndependent.pair_iff.1 hv c (-1) (by rw [hc]; simp)
      exact one_ne_zero (neg_eq_zero.1 this.2)
    exact hQ c (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hc v)
  set P : E →L[ℂ] E := (Submodule.span ℂ {v}).starProjection with hP
  have hPs : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y) :=
    Submodule.starProjection_isSymmetric (K := Submodule.span ℂ {v})
  have hB : IsSelfAdjoint (LinearMap.toContinuousLinearMap (tId P)) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun p q => by
      change inner ℂ (tId P p) q = inner ℂ p (tId P q)
      rw [inner_bd, inner_bd]
      simp only [tId_zero, tId_one, hPs]
  refine ⟨⟨_, hB⟩, fun h => hv ?_⟩
  have h1 := congrArg (fun p : Bd E => p 0) (LinearMap.congr_fun h (pair v v))
  change P (Q v) = Q (P v) at h1
  have h2 : P v = v :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self v)
  rw [h2] at h1
  rw [← h1]
  exact Submodule.starProjection_apply_mem _ _

/-- **Proposition 4.1**, the last statement: almost every other extension `H_B` leaks. If the
operators `Q_g` are not all multiples of the identity, then the self-adjoint boundary
matrices that commute with all `I ⊗ Q_g` form a proper linear subspace. So this set has measure
zero, and for almost every self-adjoint `B` the extension `H_B` does not commute with all
`I ⊗ Q_g`. -/
theorem almost_all_leak {ι : Type*} (hab : a < b) (α : ℝ) {Q : ι → E →L[ℂ] E}
    (hQ : ∃ g, ∀ c : ℂ, Q g ≠ c • 1) [MeasurableSpace (SelfAdj E)] [BorelSpace (SelfAdj E)]
    (μ : Measure (SelfAdj E)) [μ.IsAddHaarMeasure] :
    compat Q ≠ ⊤ ∧ μ (compat Q) = 0 ∧
      ∀ᵐ B ∂μ, ∃ g, ¬ Commutes (HB α B.1.toLinearMap a b) (liftQ (Q g)) := by
  obtain ⟨g, hg⟩ := hQ
  obtain ⟨B, hB⟩ := exists_leaking hg
  have h1 : compat Q ≠ ⊤ := fun h => hB ((h ▸ Submodule.mem_top : B ∈ compat Q) g)
  have h2 := Measure.addHaar_submodule μ _ h1
  refine ⟨h1, h2, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with B' hB'
  by_contra! h3
  exact hB' ((grading_iff hab α _ Q).1 h3)

end RecencyTransport
