/-
"Ramanujan's Completion Machine", Definition 2.5 and Remark 2.6: auxiliary lattice extensions of a
broken-lattice datum, and the effective rank `d_eff` of an extension.

An extension `Λ → Λ̃` with projection `π : Λ̃ → Λ` is given by linear maps of the real vector
spaces. The broken object of the datum is the part of the broken object of the extension over the
sublattice `Λ` (`Datum.Extension.term_incl`, `Datum.Extension.broken_incl`). So it converges
absolutely if that of the extension does (`Datum.Extension.converges_of_converges`).

The other conditions of the definition do not fix `d_eff`: they do not mention the subspace `Ṽ₋`,
and there are two equal walls on `ℤ` whose lifts to `ℤ²` have rank `2` (`ExtensionExamples.lean`,
`HyperbolicExtension.lean`). The condition that fixes it is that the lifted walls have the same rank
on `Ṽ₋` as the walls have on `V₋` (`Datum.Extension.SameRank`). A sufficient condition, which also
keeps the whole shadow tower, is that they have the same linear relations
(`Datum.Extension.SameRelations`). The file has three cases in which this holds.
-/
import CompletionMachine.DirectSum
import CompletionMachine.Kunneth
import CompletionMachine.Level
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

namespace CompletionMachine

open Module Complex

/-! ### Extensions -/

variable {ι V W : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Definition 2.5**: the datum `E` on `Ṽ = Λ̃ ⊗ ℝ` is an extension of the datum `D`. The
inclusion `Λ → Λ̃` respects the quadratic forms, the lifted walls extend the walls and have the same
decorations, and `π : Λ̃ → Λ` is a left inverse of the inclusion. The subspace `Ṽ₋` is `E.neg`, the
anomaly sector of the datum `E`; it can be any subspace. Condition (i) of the definition, the
convergence, and condition (iii) on the rank of the walls, `Datum.Extension.SameRank`, are not part
of this structure. Condition (ii) is `Datum.Extension.broken_incl`. -/
structure Datum.Extension (D : Datum ι V) (E : Datum ι W) where
  /-- The inclusion `V → Ṽ`. -/
  incl : V →ₗ[ℝ] W
  /-- The projection `π : Ṽ → V`. -/
  proj : W →ₗ[ℝ] V
  incl_lat : ∀ x ∈ D.lat, incl x ∈ E.lat
  proj_lat : ∀ x ∈ E.lat, proj x ∈ D.lat
  proj_incl : ∀ x, proj (incl x) = x
  quad_eq : ∀ x ∈ D.lat, E.quad (incl x) = D.quad x
  wall_incl : ∀ i x, E.wall i (incl x) = D.wall i x
  deco_eq : E.deco = D.deco
  par_eq : E.par = D.par

section

variable {D : Datum ι V} {E : Datum ι W} (X : D.Extension E)

omit [Fintype ι] in
lemma Datum.Extension.incl_injective : Function.Injective X.incl :=
  Function.LeftInverse.injective X.proj_incl

omit [Fintype ι] in
/-- The projection maps `Λ̃` onto `Λ`. -/
theorem Datum.Extension.map_proj_lat : E.lat.map (X.proj.restrictScalars ℤ) = D.lat := by
  refine le_antisymm ?_ fun x hx => ⟨X.incl x, X.incl_lat x hx, X.proj_incl x⟩
  rintro _ ⟨x, hx, rfl⟩
  exact X.proj_lat x hx

omit [Fintype ι] in
/-- The inclusion respects the bilinear forms on `V`. -/
theorem Datum.Extension.form_incl (x y : V) : E.form (X.incl x) (X.incl y) = D.form x y := by
  have h1 : ∀ x ∈ D.lat, ∀ y ∈ D.lat, E.form (X.incl x) (X.incl y) = D.form x y := by
    intro x hx y hy
    have h := X.quad_eq _ (add_mem hx hy)
    have hx' := X.quad_eq x hx
    have hy' := X.quad_eq y hy
    simp only [Datum.quad, map_add, LinearMap.add_apply] at h hx' hy'
    linarith [E.form_symm (X.incl x) (X.incl y), D.form_symm x y]
  have h2 : E.form.compl₁₂ X.incl X.incl = D.form := by
    refine LinearMap.ext_on D.span_lat fun x hx => ?_
    refine LinearMap.ext_on D.span_lat fun y hy => ?_
    exact h1 x hx y hy
  exact LinearMap.congr_fun (LinearMap.congr_fun h2 x) y

/-- **Definition 2.5**(ii): the terms of the broken object of the extension at the vectors of `V`
are the terms of the broken object of the datum. -/
theorem Datum.Extension.term_incl (τ : ℂ) (z : V × V) (x : V) :
    E.term τ (X.incl z.1, X.incl z.2) (X.incl x) = D.term τ z x := by
  have hq : E.quad (X.incl x) = D.quad x := by rw [Datum.quad, X.form_incl]; rfl
  rw [Datum.term, Datum.term, X.form_incl, X.form_incl, hq, Datum.kernel, Datum.kernel, X.deco_eq,
    X.par_eq]
  simp only [X.wall_incl]

/-- **Definition 2.5**(ii): the broken object `F_{𝔇,μ}(τ, z)` is the sum of the terms of the broken
object of the extension over the vectors of `Λ̃` that are in `Λ`. In the elliptic variables these
are the terms that do not depend on the new variables, if the new directions are orthogonal to `V`.
-/
theorem Datum.Extension.broken_incl (μ : V) (τ : ℂ) (z : V × V) :
    D.broken μ τ z =
      ∑' x : D.lat, E.term τ (X.incl z.1, X.incl z.2) (X.incl x + X.incl μ) := by
  rw [Datum.broken]
  exact tsum_congr fun x => by rw [← map_add, X.term_incl]

omit [Fintype ι] in
/-- The projection of `w ∈ Ṽ` to `V` along the orthogonal complement of `V`: the vector `y ∈ V` with
`B(v, y) = B̃(v, w)` for all `v ∈ V`. -/
lemma Datum.Extension.exists_orthProj (w : W) :
    ∃ y : V, ∀ v, D.form v y = E.form (X.incl v) w := by
  have := D.finite
  have h1 : Function.Injective D.form.flip := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => D.form_nondeg y fun v => ?_
    rw [D.form_symm]
    exact LinearMap.congr_fun hy v
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 h1 (E.form.flip w ∘ₗ X.incl)
  exact ⟨y, fun v => LinearMap.congr_fun hy v⟩

/-- If the broken object of the extension converges absolutely at `(τ, w)`, then that of the datum
converges absolutely at `(τ, z)`, where `z` is the orthogonal projection of `w`, because its terms
are terms of the first series. So an extension in the sense of **Definition 2.5** does not produce
convergence. The series that the extension makes convergent, as in the expansion of an Appell
function, have new walls in the new directions. -/
theorem Datum.Extension.converges_of_converges {μ : V} {τ : ℂ} {w : W × W}
    (h : E.Converges (X.incl μ) τ w) :
    ∃ z : V × V, (∀ v, D.form v z.1 = E.form (X.incl v) w.1 ∧
      D.form v z.2 = E.form (X.incl v) w.2) ∧ D.Converges μ τ z := by
  obtain ⟨y₁, h₁⟩ := X.exists_orthProj w.1
  obtain ⟨y₂, h₂⟩ := X.exists_orthProj w.2
  refine ⟨(y₁, y₂), fun v => ⟨h₁ v, h₂ v⟩, ?_⟩
  have hinj : Function.Injective fun x : D.lat => (⟨X.incl x, X.incl_lat x x.2⟩ : E.lat) :=
    fun x y hxy => Subtype.ext (X.incl_injective (congrArg Subtype.val hxy))
  refine (h.comp_injective hinj).congr fun x => ?_
  have hq : E.quad (X.incl (x + μ)) = D.quad (x + μ) := by rw [Datum.quad, X.form_incl]; rfl
  change ‖E.term τ w (X.incl x + X.incl μ)‖ = _
  rw [← map_add, Datum.term, Datum.term, h₁, h₂, hq, Datum.kernel, Datum.kernel, X.deco_eq,
    X.par_eq]
  simp only [X.wall_incl]

/-! ### The condition on the walls -/

/-- **Definition 2.5**(iii), which fixes the effective rank: the lifted walls have the same rank on
the subspace `Ṽ₋` of the extension as the walls have on `V₋`. -/
def Datum.Extension.SameRank (_ : D.Extension E) : Prop :=
  (Set.range fun i => E.wall i ∘ₗ E.neg.subtype).finrank ℝ =
    (Set.range fun i => D.wall i ∘ₗ D.neg.subtype).finrank ℝ

/-- The lifted walls satisfy on `Ṽ₋` the same linear relations as the walls on `V₋`. -/
def Datum.Extension.SameRelations (_ : D.Extension E) : Prop :=
  ∀ a : ι → ℝ, (∀ w ∈ E.neg, ∑ i, a i * E.wall i w = 0) ↔ ∀ v ∈ D.neg, ∑ i, a i * D.wall i v = 0

/-- **Remark 2.6**: the condition on the rank says that `d_eff(𝔇̃) = d_eff(𝔇)`. -/
theorem Datum.Extension.sameRank_iff : X.SameRank ↔ E.wallData.deff = D.wallData.deff := by
  rw [WallData.deff_eq, WallData.deff_eq]; rfl

/-- **Remark 2.6**: `d_eff` is the same for every extension with the condition on the rank. The two
extensions can be on different lattices. -/
theorem Datum.Extension.deff_eq_of_sameRank {W' : Type*} [AddCommGroup W'] [Module ℝ W']
    {E' : Datum ι W'} (X' : D.Extension E') (h : X.SameRank) (h' : X'.SameRank) :
    E.wallData.deff = E'.wallData.deff := by
  rw [X.sameRank_iff.1 h, X'.sameRank_iff.1 h']

end

/-- The kernel of `ρ_𝔇` is the space of linear relations of the walls on `V₋`. -/
lemma Datum.mem_ker_rho (D : Datum ι V) (a : ι → ℝ) :
    a ∈ LinearMap.ker D.wallData.rho ↔ ∀ v ∈ D.neg, ∑ i, a i * D.wall i v = 0 := by
  rw [LinearMap.mem_ker, WallData.rho, Fintype.linearCombination_apply]
  refine ⟨fun h v hv => ?_, fun h => LinearMap.ext fun v => ?_⟩
  · have := LinearMap.congr_fun h ⟨v, hv⟩
    simpa [Datum.wallData] using this
  · simpa [Datum.wallData] using h v v.2

section

variable {D : Datum ι V} {E : Datum ι W} (X : D.Extension E)

lemma Datum.Extension.sameRelations_iff :
    X.SameRelations ↔ LinearMap.ker E.wallData.rho = LinearMap.ker D.wallData.rho := by
  rw [SetLike.ext_iff]
  exact forall_congr' fun a => by rw [Datum.mem_ker_rho, Datum.mem_ker_rho]

lemma Datum.Extension.finrank_ker_add (D : Datum ι V) :
    D.wallData.deff + finrank ℝ (LinearMap.ker D.wallData.rho) = Fintype.card ι := by
  rw [WallData.deff, WallData.S, LinearMap.finrank_range_add_finrank_ker, finrank_pi]

/-- An addition to **Remark 2.6**: if the lifted walls have the same linear relations, then they
have the same rank. -/
theorem Datum.Extension.SameRelations.sameRank {X : D.Extension E} (h : X.SameRelations) :
    X.SameRank := by
  have h1 := finrank_ker_add E
  rw [X.sameRelations_iff.1 h] at h1
  exact X.sameRank_iff.2 (by have := finrank_ker_add D; omega)

/-- An addition to **Remark 2.6**: if the lifted walls have the same linear relations, then the
ideal `𝓘_ρ` of Proposition 4.1 and so the exterior algebra of the shadow tower are the same. -/
theorem Datum.Extension.SameRelations.rhoIdeal_eq {X : D.Extension E} (h : X.SameRelations) :
    E.wallData.rhoIdeal = D.wallData.rhoIdeal := by
  rw [WallData.rhoIdeal, WallData.rhoIdeal, X.sameRelations_iff.1 h]

/-- An addition to **Remark 2.6**: if the lifted walls have the same linear relations, then `S_𝔇̃ ≅
S_𝔇`, with `L̃_i⁻ ↦ L_i⁻`. -/
theorem Datum.Extension.SameRelations.exists_equiv {X : D.Extension E} (h : X.SameRelations) :
    ∃ e : E.wallData.S ≃ₗ[ℝ] D.wallData.S, ∀ i,
      (e ⟨E.wallData.wall i, E.wallData.wall_mem_S i⟩ : Dual ℝ D.neg) = D.wallData.wall i := by
  classical
  let e1 := E.wallData.rho.quotKerEquivRange
  let e2 := D.wallData.rho.quotKerEquivRange
  let e0 := Submodule.quotEquivOfEq _ _ (X.sameRelations_iff.1 h)
  refine ⟨(e1.symm.trans e0).trans e2, fun i => ?_⟩
  have h1 : e1 (Submodule.Quotient.mk (Pi.single i 1)) =
      ⟨E.wallData.wall i, E.wallData.wall_mem_S i⟩ :=
    Subtype.ext ((LinearMap.quotKerEquivRange_apply_mk _ _).trans (E.wallData.rho_single i))
  have h2 := e1.symm_apply_eq.2 h1.symm
  exact (congrArg (fun t => (e2 (e0 t) : Dual ℝ D.neg)) h2).trans
    ((LinearMap.quotKerEquivRange_apply_mk _ _).trans (D.wallData.rho_single i))

/-- The dimensions of the shadow tower are the same for every extension with the condition on the
rank. -/
theorem Datum.Extension.SameRank.finrank_Sh {X : D.Extension E} (h : X.SameRank) (j : ℕ) :
    finrank ℝ (E.wallData.Sh j) = finrank ℝ (D.wallData.Sh j) := by
  rw [WallData.finrank_Sh, WallData.finrank_Sh, X.sameRank_iff.1 h]

/-! ### Extensions with `V₋ ⊆ Ṽ₋` -/

/-- If `V₋ ⊆ Ṽ₋`, then every linear relation of the lifted walls on `Ṽ₋` holds for the walls on
`V₋`. -/
lemma Datum.Extension.ker_le_of_subset (hsub : ∀ v ∈ D.neg, X.incl v ∈ E.neg) :
    LinearMap.ker E.wallData.rho ≤ LinearMap.ker D.wallData.rho := fun a ha =>
  (D.mem_ker_rho a).2 fun v hv => by
    simpa only [X.wall_incl] using (E.mem_ker_rho a).1 ha _ (hsub v hv)

include X in
/-- An addition to **Remark 2.6**: if `V₋ ⊆ Ṽ₋`, then `d_eff(𝔇) ≤ d_eff(𝔇̃)`. -/
theorem Datum.Extension.deff_le_of_subset (hsub : ∀ v ∈ D.neg, X.incl v ∈ E.neg) :
    D.wallData.deff ≤ E.wallData.deff := by
  have h := Submodule.finrank_mono (X.ker_le_of_subset hsub)
  have h1 := finrank_ker_add E
  have h2 := finrank_ker_add D
  omega

/-- An addition to **Remark 2.6**: if `V₋ ⊆ Ṽ₋`, then the condition on the rank says that every
linear relation of the walls on `V₋` holds for the lifted walls on `Ṽ₋`. -/
theorem Datum.Extension.sameRank_iff_of_subset (hsub : ∀ v ∈ D.neg, X.incl v ∈ E.neg) :
    X.SameRank ↔ ∀ a : ι → ℝ, (∀ v ∈ D.neg, ∑ i, a i * D.wall i v = 0) →
      ∀ w ∈ E.neg, ∑ i, a i * E.wall i w = 0 := by
  have hle := X.ker_le_of_subset hsub
  constructor
  · intro h
    have h1 := finrank_ker_add E
    have h2 := finrank_ker_add D
    have h3 := X.sameRank_iff.1 h
    have h4 := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    exact fun a ha => (E.mem_ker_rho a).1 (h4 ▸ (D.mem_ker_rho a).2 ha)
  · intro h
    refine SameRelations.sameRank (X.sameRelations_iff.2 (le_antisymm hle fun a ha => ?_))
    exact (E.mem_ker_rho a).2 (h a ((D.mem_ker_rho a).1 ha))

/-- **Remark 2.6**: if `Ṽ₋ = V₋`, then the condition holds for every lift of the walls. For an
indefinite datum with a maximal negative subspace `V₋` this choice is possible if the form is
positive on the new directions. -/
theorem Datum.Extension.sameRelations_of_neg_eq (h : E.neg = D.neg.map X.incl) :
    X.SameRelations := by
  intro a
  rw [h]
  refine ⟨fun h v hv => ?_, ?_⟩
  · simpa only [X.wall_incl] using h _ ⟨v, hv, rfl⟩
  · rintro h _ ⟨v, hv, rfl⟩
    simpa only [X.wall_incl] using h v hv

/-! ### Lifts along the projection -/

include X in
/-- An addition to **Remark 2.6**: if the lifted walls are the pullbacks `L_i ∘ π` and `π(Ṽ₋) ⊆ V₋`,
then `d_eff(𝔇̃) ≤ d_eff(𝔇)`. -/
theorem Datum.Extension.deff_le_of_pullback (hw : ∀ i, E.wall i = D.wall i ∘ₗ X.proj)
    (hmap : ∀ w ∈ E.neg, X.proj w ∈ D.neg) : E.wallData.deff ≤ D.wallData.deff := by
  have h : LinearMap.ker D.wallData.rho ≤ LinearMap.ker E.wallData.rho := fun a ha =>
    (E.mem_ker_rho a).2 fun w hw' => by
      simpa only [hw, LinearMap.comp_apply] using (D.mem_ker_rho a).1 ha _ (hmap w hw')
  have h := Submodule.finrank_mono h
  have h1 := finrank_ker_add E
  have h2 := finrank_ker_add D
  omega

/-- An addition to **Remark 2.6**: if the lifted walls are the pullbacks `L_i ∘ π` and `π(Ṽ₋) = V₋`,
then they have the same linear relations as the walls, and the condition holds. -/
theorem Datum.Extension.sameRelations_of_pullback (hw : ∀ i, E.wall i = D.wall i ∘ₗ X.proj)
    (hmap : E.neg.map X.proj = D.neg) : X.SameRelations := by
  intro a
  rw [← hmap]
  refine ⟨?_, fun h w hw' => ?_⟩
  · rintro h _ ⟨w, hw', rfl⟩
    simpa only [hw, LinearMap.comp_apply] using h w hw'
  · simpa only [hw, LinearMap.comp_apply] using h _ ⟨w, hw', rfl⟩

end

/-! ### Definite data with isotropic lifts -/

/-- The form of the datum is negative definite on the subspace `U`. -/
def Datum.IsNegOn (D : Datum ι V) (U : Submodule ℝ V) : Prop := ∀ x ∈ U, x ≠ 0 → D.form x x < 0

/-- `U` is a maximal negative subspace. -/
def Datum.IsMaxNeg (D : Datum ι V) (U : Submodule ℝ V) : Prop :=
  D.IsNegOn U ∧ ∀ U', U ≤ U' → D.IsNegOn U' → U' = U

omit [Fintype ι] in
/-- The orthogonal complement of a maximal negative subspace has no nonzero isotropic vector. -/
theorem Datum.IsMaxNeg.eq_zero_of_isotropic {D : Datum ι V} {U : Submodule ℝ V} (h : D.IsMaxNeg U)
    {v : V} (hv : ∀ u ∈ U, D.form v u = 0) (h0 : D.form v v = 0) : v = 0 := by
  have := D.finite
  by_contra hne
  obtain ⟨y, hy⟩ : ∃ y, D.form v y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (D.form_nondeg v hc)
  have hr : D.form.IsRefl := fun a b hab => by rw [D.form_symm, hab]
  have hU : Disjoint U (LinearMap.BilinForm.orthogonal D.form U) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    by_contra hx0
    exact absurd (hx' x hx) (h.1 x hx hx0).ne
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hr).2 hU
  obtain ⟨n, hn, y', hy', rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := y))
  have hy0 : ∀ u ∈ U, D.form y' u = 0 := fun u hu => by rw [D.form_symm]; exact hy' u hu
  rw [map_add, hv n hn, zero_add] at hy
  set c := D.form v y' with hcdef
  set d := D.form y' y' with hddef
  let s : ℝ := (|d| + 1)⁻¹
  have hs : 0 < s := inv_pos.2 (by positivity)
  have hsd : s * d < 1 := by
    have h1 : s * (|d| + 1) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [le_abs_self d]
  let u : V := v + (-(c * s)) • y'
  have huu : D.form u u < 0 := by
    have h1 : D.form u u = c ^ 2 * s * (s * d - 2) := by
      simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0,
        D.form_symm y' v, ← hcdef, ← hddef]
      ring
    rw [h1]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hu : ∀ x ∈ U, D.form x u = 0 := fun x hx => by
    rw [D.form_symm]
    simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv x hx, hy0 x hx,
      smul_zero, add_zero]
  have hneg : D.IsNegOn (U ⊔ Submodule.span ℝ {u}) := by
    intro x hx hx0
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have h1 : D.form (m + r • u) (m + r • u) = D.form m m + r ^ 2 * D.form u u := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu m hm,
        D.form_symm u m]
      ring
    rw [h1]
    by_cases hm0 : m = 0
    · have hr0 : r ≠ 0 := by rintro rfl; simp [hm0] at hx0
      have h2 : D.form m m = 0 := by simp [hm0]
      linarith [mul_neg_of_pos_of_neg (by positivity : 0 < r ^ 2) huu]
    · have := h.1 m hm hm0
      nlinarith [mul_nonneg (sq_nonneg r) (neg_nonneg.2 huu.le)]
  have hmem : u ∈ U := by
    rw [← h.2 _ le_sup_left hneg]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  exact absurd (hu u hmem) huu.ne

omit [Fintype ι] in
/-- Let the vectors `e_i` span an isotropic subspace. A linear relation of the covectors `B(e_i, ·)`
on a maximal negative subspace is a relation of the vectors `e_i`, and so it holds on the whole
space. -/
theorem Datum.IsMaxNeg.relation_iff {D : Datum ι V} {U : Submodule ℝ V} (h : D.IsMaxNeg U)
    {κ : Type*} [Fintype κ] {e : κ → V} (h0 : ∀ i j, D.form (e i) (e j) = 0) (a : κ → ℝ) :
    (∀ u ∈ U, ∑ i, a i * D.form (e i) u = 0) ↔ ∀ x, ∑ i, a i * D.form (e i) x = 0 := by
  have hsum : ∀ x, ∑ i, a i * D.form (e i) x = D.form (∑ i, a i • e i) x := fun x => by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨fun h1 x => ?_, fun h1 u _ => h1 u⟩
  have hz : ∑ i, a i • e i = 0 := by
    refine h.eq_zero_of_isotropic (fun u hu => by rw [← hsum]; exact h1 u hu) ?_
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h0, smul_zero,
      Finset.sum_const_zero]
  rw [hsum, hz, map_zero, LinearMap.zero_apply]

/-- An addition to **Remark 2.6**, definite data. Let `V₋ = V`, let the lifted walls be the
pullbacks `L_i ∘ π`, and let `Ṽ₋` be a maximal negative subspace. Suppose that `L_i ∘ π = B̃(e_i,
·)`, where the vectors `e_i` span an isotropic subspace. Then the lifted walls have on `Ṽ₋` the same
linear relations as the walls on `V`, and the condition holds. This is the position of the walls
when the denominators of an Appell function are expanded into geometric series: each denominator
gives one new direction `e_i`. If the form of `D` is positive definite and `V ≠ 0`, then `Ṽ₋` does
not contain `V₋`. -/
theorem Datum.Extension.sameRelations_of_isotropic {D : Datum ι V} {E : Datum ι W}
    (X : D.Extension E) (hD : D.neg = ⊤) (hw : ∀ i, E.wall i = D.wall i ∘ₗ X.proj) (e : ι → W)
    (he : ∀ i w, E.wall i w = E.form (e i) w) (h0 : ∀ i j, E.form (e i) (e j) = 0)
    (hN : E.IsMaxNeg E.neg) : X.SameRelations := by
  intro a
  simp only [he]
  rw [hN.relation_iff h0 a]
  simp only [← he, hw, LinearMap.comp_apply]
  exact ⟨fun h v _ => by simpa only [X.proj_incl] using h (X.incl v),
    fun h w => h _ (hD ▸ Submodule.mem_top)⟩

/-! ### The effective rank and the dimension of `V₋` -/

omit [Fintype ι] in
/-- `d_eff` is at most the dimension of `V₋`. -/
lemma Datum.deff_le_finrank_neg [Fintype ι] (D : Datum ι V) :
    D.wallData.deff ≤ finrank ℝ D.neg := by
  have := D.finite
  exact (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq

/-- If `0` is the only vector of `V₋` on all walls, then `d_eff = dim V₋`. -/
lemma Datum.deff_eq_finrank_neg (D : Datum ι V)
    (h : ∀ u ∈ D.neg, (∀ i, D.wall i u = 0) → u = 0) : D.wallData.deff = finrank ℝ D.neg := by
  have := D.finite
  have h1 : D.wallData.S.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_dualCoannihilator] at hu
    exact Subtype.ext (h u u.2 fun i => hu _ (D.wallData.wall_mem_S i))
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq D.wallData.S
  rwa [h1, finrank_bot, add_zero] at h2

/-- If the form of the extension is positive definite, then `0` is its only negative subspace.
With `Ṽ₋ = 0` the condition holds only if `d_eff(𝔇) = 0`. So for definite data `Ṽ₋` has to be
chosen as in Definition 2.1(i), as the whole space `Ṽ`. -/
theorem Datum.Extension.sameRank_iff_of_posDef {D : Datum ι V} {E : Datum ι W} (X : D.Extension E)
    (hE : ∀ w, w ≠ 0 → 0 < E.form w w) (hneg : E.IsNegOn E.neg) :
    E.neg = ⊥ ∧ (X.SameRank ↔ D.wallData.deff = 0) := by
  have h : E.neg = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    by_contra h0
    exact absurd (hE w h0) (hneg w hw h0).not_gt
  refine ⟨h, ?_⟩
  have h1 : E.wallData.deff = 0 :=
    Nat.le_zero.1 (E.deff_le_finrank_neg.trans_eq (by rw [h, finrank_bot]))
  rw [X.sameRank_iff, h1]
  exact eq_comm

/-! ### The effective rank without the condition -/

/-- The datum with another negative subspace. -/
def Datum.withNeg (D : Datum ι V) (U : Submodule ℝ V) : Datum ι V := { D with neg := U }

/-- A datum with another negative subspace is an extension of the datum, with `Λ̃ = Λ`. -/
def Datum.withNegExtension (D : Datum ι V) (U : Submodule ℝ V) : D.Extension (D.withNeg U) where
  incl := LinearMap.id
  proj := LinearMap.id
  incl_lat _ h := h
  proj_lat _ h := h
  proj_incl _ := rfl
  quad_eq _ _ := rfl
  wall_incl _ _ := rfl
  deco_eq := rfl
  par_eq := rfl

/-- **Remark 2.6**: the broken object does not depend on the subspace `V₋`, so conditions (i)
and (ii) of Definition 2.5 say nothing about it. With `Ṽ₋ = 0` the effective rank is `0`. -/
theorem Datum.withNeg_spec (D : Datum ι V) (U : Submodule ℝ V) :
    (D.withNeg U).broken = D.broken ∧ (D.withNeg U).Converges = D.Converges ∧
      (D.withNeg ⊥).wallData.deff = 0 :=
  ⟨rfl, rfl, Nat.le_zero.1 ((D.withNeg ⊥).deff_le_finrank_neg.trans_eq (finrank_bot ℝ V))⟩

end CompletionMachine
