/-
Proposition 5.1 of "A Mapping Calculus for the Hyperbolic Atlas", the space `ℍ^∞_ℝ` as the
homogeneous space `O(∞,1) / (O(∞) O(1))`.

`O(∞,1)` is the group of the linear automorphisms of `ℝ × ℓ²` that preserve the Lorentz form and are
the identity on all coordinates from some index on; it is the increasing union of the groups
`O(n,1)`. In the same way `O(∞) = ⋃ O(n)`. `O(∞,1)` acts on `ℍ^∞` by `p ↦ ± g p`, with the sign for
which the time coordinate is positive. It acts by isometries. The action is transitive, since the
reflection in `p - q` exchanges `p` and `q`, and the stabilizer of the base point `(1, 0)` is
`O(∞) × O(1)`.
-/
import AtlasMapping.Infinity

namespace AtlasMapping

open Real
open scoped RealInnerProductSpace

section Lor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lor_comm (u v : ℝ × E) : lor u v = lor v u := by
  rw [lor, lor, real_inner_comm, mul_comm]

theorem lor_add_left (u v w : ℝ × E) : lor (u + v) w = lor u w + lor v w := by
  simp only [lor, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

theorem lor_smul_left (c : ℝ) (u v : ℝ × E) : lor (c • u) v = c * lor u v := by
  simp only [lor, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
  ring

theorem lor_sub_left (u v w : ℝ × E) : lor (u - v) w = lor u w - lor v w := by
  simp only [lor, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

theorem lor_sub_right (u v w : ℝ × E) : lor u (v - w) = lor u v - lor u w := by
  rw [lor_comm, lor_sub_left, lor_comm v, lor_comm w]

theorem lor_smul_right (c : ℝ) (u v : ℝ × E) : lor u (c • v) = c * lor u v := by
  rw [lor_comm, lor_smul_left, lor_comm]

/-- The reflection `v ↦ v - 2 (L(v, w) / L(w, w)) w`. -/
noncomputable def lorReflection (w : ℝ × E) (hw : lor w w ≠ 0) : (ℝ × E) ≃ₗ[ℝ] (ℝ × E) :=
  LinearEquiv.ofInvolutive
    { toFun := fun v => v - (2 * lor v w / lor w w) • w
      map_add' := fun u v => by
        rw [lor_add_left]
        module
      map_smul' := fun c v => by
        rw [lor_smul_left, RingHom.id_apply]
        module } (fun v => by
      change v - (2 * lor v w / lor w w) • w -
        (2 * lor (v - (2 * lor v w / lor w w) • w) w / lor w w) • w = v
      rw [lor_sub_left, lor_smul_left, div_mul_cancel₀ _ hw, sub_sub, ← add_smul, ← add_div]
      rw [show 2 * lor v w + 2 * (lor v w - 2 * lor v w) = 0 by ring]
      simp)

theorem lorReflection_apply (w : ℝ × E) (hw : lor w w ≠ 0) (v : ℝ × E) :
    lorReflection w hw v = v - (2 * lor v w / lor w w) • w := rfl

theorem lor_lorReflection (w : ℝ × E) (hw : lor w w ≠ 0) (u v : ℝ × E) :
    lor (lorReflection w hw u) (lorReflection w hw v) = lor u v := by
  rw [lorReflection_apply, lorReflection_apply, lor_sub_left, lor_smul_left, lor_sub_right,
    lor_sub_right, lor_smul_right, lor_smul_right, lor_comm w v]
  field_simp
  ring

/-- A vector with `L(v, v) = 1` lies on the sheet `t > 0` or on its negative. -/
noncomputable def normVec (v : ℝ × E) (h : lor v v = 1) : Hyp E :=
  have h1 : v.1 ^ 2 - ‖v.2‖ ^ 2 = 1 := by
    rw [← h, lor, real_inner_self_eq_norm_sq]
    ring
  if h0 : 0 < v.1 then ⟨v.1, v.2, h0, h1⟩ else
    ⟨-v.1, -v.2, by
      rcases lt_or_eq_of_le (not_lt.1 h0) with h2 | h2
      · linarith
      · rw [h2] at h1
        nlinarith [sq_nonneg ‖v.2‖], by rw [neg_sq, norm_neg, h1]⟩

theorem normVec_vec (v : ℝ × E) (h : lor v v = 1) :
    (normVec v h).vec = v ∨ (normVec v h).vec = -v := by
  rw [normVec]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hyp_ext_of_vec {p q : Hyp E} (h : p.vec = q.vec ∨ p.vec = -q.vec) : p = q := by
  rcases h with h | h
  · exact Hyp.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · have h1 : p.time = -q.time := congrArg Prod.fst h
    linarith [p.pos, q.pos]

end Lor

/-! ### The groups -/

/-- `O(∞,1)`: the linear automorphisms of `ℝ × ℓ²` that preserve the Lorentz form and are the
identity on the coordinates from some index `n` on. -/
def OInfOne : Subgroup ((ℝ × Ell2) ≃ₗ[ℝ] (ℝ × Ell2)) where
  carrier := {g | (∀ u v, lor (g u) (g v) = lor u v) ∧
    ∃ n, ∀ x : Ell2, (∀ i < n, x i = 0) → g (0, x) = (0, x)}
  mul_mem' := by
    rintro g h ⟨hg, n, hn⟩ ⟨hh, m, hm⟩
    refine ⟨fun u v => (hg _ _).trans (hh u v), max n m, fun x hx => ?_⟩
    change g (h (0, x)) = (0, x)
    rw [hm x fun i hi => hx i (lt_max_of_lt_right hi), hn x fun i hi => hx i (lt_max_of_lt_left hi)]
  one_mem' := ⟨fun _ _ => rfl, 0, fun _ _ => rfl⟩
  inv_mem' := by
    rintro g ⟨hg, n, hn⟩
    refine ⟨fun u v => ?_, n, fun x hx => ?_⟩
    · rw [← hg]
      change lor (g (g.symm u)) (g (g.symm v)) = _
      rw [g.apply_symm_apply, g.apply_symm_apply]
    · change g.symm (0, x) = (0, x)
      rw [LinearEquiv.symm_apply_eq, hn x hx]

/-- `O(∞) = ⋃ O(n)`: the linear isometries of `ℓ²` that are the identity on the coordinates from
some index on. -/
def OInf : Subgroup (Ell2 ≃ₗᵢ[ℝ] Ell2) where
  carrier := {h | ∃ n, ∀ x : Ell2, (∀ i < n, x i = 0) → h x = x}
  mul_mem' := by
    rintro g h ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun x hx => ?_⟩
    change g (h x) = x
    rw [hm x fun i hi => hx i (lt_max_of_lt_right hi), hn x fun i hi => hx i (lt_max_of_lt_left hi)]
  one_mem' := ⟨0, fun _ _ => rfl⟩
  inv_mem' := by
    rintro g ⟨n, hn⟩
    refine ⟨n, fun x hx => ?_⟩
    change g.symm x = x
    rw [LinearIsometryEquiv.symm_apply_eq, hn x hx]

/-! ### The action -/

theorem apply_mem_hypInf (g : OInfOne) {p : Hyp Ell2} (hp : p ∈ HypInf) {q : Hyp Ell2}
    (hq : q.vec = g.1 p.vec ∨ q.vec = -g.1 p.vec) : q ∈ HypInf := by
  obtain ⟨m, hm⟩ := mem_hypInf.1 hp
  obtain ⟨hg, n, hn⟩ := g.2
  refine mem_hypInf.2 ⟨max n m, fun i hi => ?_⟩
  have h1 : g.1 (0, lp.single 2 i (1 : ℝ)) = (0, lp.single 2 i (1 : ℝ)) :=
    hn _ fun j hj => lp.single_apply_ne _ _ _ (by omega)
  have h2 (v : ℝ × Ell2) : lor v (0, lp.single 2 i (1 : ℝ)) = -v.2 i := by
    rw [lor, lp.inner_single_right]
    simp
  have h3 : (g.1 p.vec).2 i = 0 := by
    have h4 := hg p.vec (0, lp.single 2 i (1 : ℝ))
    rw [h1, h2, h2] at h4
    have h5 : p.vec.2 i = 0 := hm i (by omega)
    rw [h5] at h4
    simpa using h4
  rcases hq with h | h
  · have : q.space = (g.1 p.vec).2 := congrArg Prod.snd h
    rw [this, h3]
  · have : q.space = -(g.1 p.vec).2 := congrArg Prod.snd h
    rw [this, lp.coeFn_neg, Pi.neg_apply, h3, neg_zero]

theorem lor_apply_self (g : OInfOne) (p : Hyp Ell2) : lor (g.1 p.vec) (g.1 p.vec) = 1 :=
  (g.2.1 _ _).trans (Hyp.B_self p)

/-- The action of `O(∞,1)` on `ℍ^∞`: `g • p = ± g p`, on the sheet `t > 0`. -/
noncomputable instance : SMul OInfOne HypInf where
  smul g p := ⟨normVec (g.1 p.1.vec) (lor_apply_self g p.1),
    apply_mem_hypInf g p.2 (normVec_vec _ _)⟩

theorem smul_vec (g : OInfOne) (p : HypInf) :
    (g • p).1.vec = g.1 p.1.vec ∨ (g • p).1.vec = -g.1 p.1.vec :=
  normVec_vec _ (lor_apply_self g p.1)

theorem smul_eq_of_vec {g : OInfOne} {p q : HypInf}
    (h : q.1.vec = g.1 p.1.vec ∨ q.1.vec = -g.1 p.1.vec) : g • p = q := by
  refine Subtype.ext (hyp_ext_of_vec ?_)
  rcases smul_vec g p with h1 | h1 <;> rcases h with h2 | h2 <;> rw [h1, h2] <;> simp

noncomputable instance : MulAction OInfOne HypInf where
  one_smul p := smul_eq_of_vec (Or.inl rfl)
  mul_smul g h p := by
    refine smul_eq_of_vec ?_
    have h1 : (g * h).1 p.1.vec = g.1 (h.1 p.1.vec) := rfl
    rw [h1]
    rcases smul_vec g (h • p) with h2 | h2 <;> rcases smul_vec h p with h3 | h3 <;>
      rw [h2, h3] <;> simp

/-- `O(∞,1)` acts on `ℍ^∞` by isometries. -/
theorem smul_isometry (g : OInfOne) : Isometry fun p : HypInf => g • p := by
  refine Isometry.of_dist_eq fun p q => ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, Hyp.dist_eq, Hyp.dist_eq]
  congr 1
  have h1 : lor (g.1 p.1.vec) (g.1 q.1.vec) = Hyp.B p.1 q.1 := g.2.1 _ _
  have h2 : Hyp.B (g • p).1 (g • q).1 = Hyp.B p.1 q.1 ∨
      Hyp.B (g • p).1 (g • q).1 = -Hyp.B p.1 q.1 := by
    have hn (v w : ℝ × Ell2) : lor (-v) w = -lor v w := by
      rw [← neg_one_smul ℝ v, lor_smul_left, neg_one_mul]
    rw [← h1, Hyp.B]
    rcases smul_vec g p with h3 | h3 <;> rcases smul_vec g q with h4 | h4 <;> rw [h3, h4]
    · exact Or.inl rfl
    · exact Or.inr (by rw [lor_comm, hn, lor_comm])
    · exact Or.inr (hn _ _)
    · exact Or.inl (by rw [hn, lor_comm, hn, lor_comm, neg_neg])
  rcases h2 with h2 | h2
  · exact h2
  · linarith [Hyp.one_le_B p.1 q.1, Hyp.one_le_B (g • p).1 (g • q).1]

/-- `O(∞,1)` acts transitively on `ℍ^∞`. -/
instance : MulAction.IsPretransitive OInfOne HypInf where
  exists_smul_eq p q := by
    rcases eq_or_ne p q with rfl | hpq
    · exact ⟨1, one_smul _ _⟩
    set w : ℝ × Ell2 := p.1.vec - q.1.vec with hw
    have h1 : lor w w = 2 * (1 - Hyp.B p.1 q.1) := by
      have e1 : lor p.1.vec p.1.vec = 1 := Hyp.B_self p.1
      have e2 : lor q.1.vec q.1.vec = 1 := Hyp.B_self q.1
      rw [hw, lor_sub_left, lor_sub_right, lor_sub_right, e1, e2, lor_comm q.1.vec, Hyp.B]
      ring
    have h2 : lor w w ≠ 0 := by
      rw [h1]
      intro h
      exact hpq (Subtype.ext ((Hyp.B_eq_one_iff _ _).1 (by linarith)))
    have h3 : lor p.1.vec w = 1 - Hyp.B p.1 q.1 := by
      have e1 : lor p.1.vec p.1.vec = 1 := Hyp.B_self p.1
      rw [hw, lor_sub_right, e1, Hyp.B]
    obtain ⟨n, hn⟩ := mem_hypInf.1 p.2
    obtain ⟨m, hm⟩ := mem_hypInf.1 q.2
    refine ⟨⟨lorReflection w h2, lor_lorReflection w h2, max n m, fun x hx => ?_⟩, ?_⟩
    · have h4 : lor (0, x) w = 0 := by
        have h5 : ⟪x, p.1.space - q.1.space⟫ = 0 := by
          rw [lp.inner_eq_tsum]
          refine (tsum_congr fun i => ?_).trans tsum_zero
          rcases lt_or_ge i (max n m) with hi | hi
          · rw [hx i hi, inner_zero_left]
          · rw [lp.coeFn_sub, Pi.sub_apply, hn i (le_of_max_le_left hi),
              hm i (le_of_max_le_right hi), sub_zero, inner_zero_right]
        change 0 * _ - ⟪x, p.1.space - q.1.space⟫ = 0
        rw [h5, zero_mul, sub_zero]
      rw [lorReflection_apply, h4]
      simp
    · refine smul_eq_of_vec (Or.inl ?_)
      change _ = lorReflection w h2 p.1.vec
      rw [lorReflection_apply, h3, h1, show 2 * (1 - Hyp.B p.1 q.1) / (2 * (1 - Hyp.B p.1 q.1)) = 1
        from div_self (h1 ▸ h2), one_smul, hw, sub_sub_cancel]

/-! ### The stabilizer -/

/-- The base point `(1, 0)`. -/
noncomputable def basePt : HypInf := ⟨Hyp.ofSpace 0, mem_hypInf.2 ⟨0, fun _ _ => rfl⟩⟩

theorem basePt_vec : basePt.1.vec = (1, 0) := by
  refine Prod.ext ?_ rfl
  change √(1 + ‖(0 : Ell2)‖ ^ 2) = 1
  simp

/-- A linear isometry of `ℝ` is multiplication by a number `ε` with `ε² = 1`. -/
theorem isometry_real (ε : ℝ ≃ₗᵢ[ℝ] ℝ) (t : ℝ) : ε t = ε 1 * t ∧ ε 1 * ε 1 = 1 := by
  constructor
  · have := ε.map_smul t 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    rw [this, mul_comm]
  · have h := ε.norm_map 1
    rw [norm_one, Real.norm_eq_abs] at h
    rw [← abs_mul_abs_self, h, one_mul]

/-- The block diagonal map `(t, x) ↦ (ε t, h x)`. -/
noncomputable def blockEquiv (h : Ell2 ≃ₗᵢ[ℝ] Ell2) (ε : ℝ ≃ₗᵢ[ℝ] ℝ) :
    (ℝ × Ell2) ≃ₗ[ℝ] (ℝ × Ell2) :=
  ε.toLinearEquiv.prodCongr h.toLinearEquiv

/-- The embedding `O(∞) × O(1) → O(∞,1)`, `(h, ε) ↦ ((t, x) ↦ (ε t, h x))`. -/
noncomputable def blockHom : OInf × (ℝ ≃ₗᵢ[ℝ] ℝ) →* OInfOne where
  toFun k := ⟨blockEquiv k.1.1 k.2, fun u v => by
      change k.2 u.1 * k.2 v.1 - ⟪k.1.1 u.2, k.1.1 v.2⟫ = u.1 * v.1 - ⟪u.2, v.2⟫
      rw [k.1.1.inner_map_map, (isometry_real k.2 u.1).1, (isometry_real k.2 v.1).1]
      linear_combination (u.1 * v.1) * (isometry_real k.2 1).2, by
      obtain ⟨n, hn⟩ := k.1.2
      exact ⟨n, fun x hx => Prod.ext (map_zero k.2) (hn x hx)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem blockHom_injective : Function.Injective blockHom := by
  intro k l h
  have h1 (u : ℝ × Ell2) : (k.2 u.1, k.1.1 u.2) = (l.2 u.1, l.1.1 u.2) :=
    DFunLike.congr_fun (congrArg Subtype.val h) u
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext x : 1
    exact congrArg Prod.snd (h1 (0, x))
  · ext t : 1
    exact congrArg Prod.fst (h1 (t, 0))

/-- The subgroup `O(∞) O(1)` of `O(∞,1)`. -/
noncomputable def KInf : Subgroup OInfOne := blockHom.range

/-- It is the product of the two groups. -/
noncomputable def KInfEquiv : OInf × (ℝ ≃ₗᵢ[ℝ] ℝ) ≃* KInf :=
  MonoidHom.ofInjective blockHom_injective

/-- If `g` fixes the line of the base point, it maps `ℓ²` to itself. -/
theorem fst_eq_zero {g : OInfOne} (hg : g • basePt = basePt) (x : Ell2) : (g.1 (0, x)).1 = 0 := by
  have h1 := smul_vec g basePt
  rw [hg, basePt_vec] at h1
  have h2 := g.2.1 (0, x) (1, 0)
  have h3 : lor (0, x) ((1 : ℝ), (0 : Ell2)) = 0 := by simp [lor]
  have h4 (v : ℝ × Ell2) : lor v (1, 0) = v.1 := by simp [lor]
  rw [h3] at h2
  rcases h1 with h1 | h1
  · rwa [← h1, h4] at h2
  · rw [← neg_eq_iff_eq_neg.2 h1, show -((1 : ℝ), (0 : Ell2)) = (-1 : ℝ) • (1, 0) by simp,
      lor_smul_right, h4] at h2
    linarith

/-- The isometry of `ℓ²` that such an element induces. -/
noncomputable def restrictIso {g : OInfOne} (hg : g • basePt = basePt) : Ell2 ≃ₗᵢ[ℝ] Ell2 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := LinearMap.snd ℝ ℝ Ell2 ∘ₗ g.1.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ Ell2
      norm_map' := fun x => by
        have h1 := g.2.1 (0, x) (0, x)
        rw [lor, lor, fst_eq_zero hg x, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq] at h1
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        change ‖(g.1 (0, x)).2‖ ^ 2 = ‖x‖ ^ 2
        linarith } (fun y => by
    have hg' : g⁻¹ • basePt = basePt := inv_smul_eq_iff.2 hg.symm
    refine ⟨(g⁻¹.1 (0, y)).2, ?_⟩
    change (g.1 (0, (g⁻¹.1 (0, y)).2)).2 = y
    have h1 : (0, (g⁻¹.1 (0, y)).2) = g⁻¹.1 (0, y) := Prod.ext (fst_eq_zero hg' y).symm rfl
    rw [h1]
    exact congrArg Prod.snd (g.1.apply_symm_apply (0, y)))

theorem apply_eq_restrictIso {g : OInfOne} (hg : g • basePt = basePt) (x : Ell2) :
    g.1 (0, x) = (0, restrictIso hg x) := Prod.ext (fst_eq_zero hg x) rfl

/-- The stabilizer of the base point is `O(∞) O(1)`. -/
theorem stabilizer_basePt : MulAction.stabilizer OInfOne basePt = KInf := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    have hmem : restrictIso hg ∈ OInf := by
      obtain ⟨n, hn⟩ := g.2.2
      exact ⟨n, fun x hx => congrArg Prod.snd (hn x hx)⟩
    have hsum (t : ℝ) (x : Ell2) : g.1 (t, x) = t • g.1 (1, 0) + (0, restrictIso hg x) := by
      rw [← apply_eq_restrictIso, ← map_smul, ← map_add]
      simp
    have h1 := smul_vec g basePt
    rw [hg, basePt_vec] at h1
    rcases h1 with h1 | h1
    · refine ⟨(⟨restrictIso hg, hmem⟩, LinearIsometryEquiv.refl ℝ ℝ), Subtype.ext ?_⟩
      refine LinearEquiv.ext fun u => ?_
      change (u.1, restrictIso hg u.2) = g.1 (u.1, u.2)
      rw [hsum, ← h1]
      simp
    · refine ⟨(⟨restrictIso hg, hmem⟩, LinearIsometryEquiv.neg ℝ), Subtype.ext ?_⟩
      refine LinearEquiv.ext fun u => ?_
      change (-u.1, restrictIso hg u.2) = g.1 (u.1, u.2)
      rw [hsum, ← neg_eq_iff_eq_neg.2 h1]
      simp
  · rintro ⟨k, rfl⟩
    refine smul_eq_of_vec ?_
    rw [basePt_vec]
    change (1, 0) = (k.2 1, k.1.1 0) ∨ (1, 0) = -(k.2 1, k.1.1 0)
    rw [map_zero]
    rcases mul_self_eq_one_iff.1 (isometry_real k.2 1).2 with h | h <;> rw [h]
    · exact Or.inl rfl
    · right
      ext <;> simp

/-- **Proposition 5.1**: `ℍ^∞_ℝ = O(∞,1) / (O(∞) O(1))`, by `g ↦ g • o`. -/
noncomputable def homogeneousEquiv : OInfOne ⧸ KInf ≃ HypInf :=
  (Subgroup.quotientEquivOfEq stabilizer_basePt.symm).trans
    ((MulAction.orbitEquivQuotientStabilizer OInfOne basePt).symm.trans
      (Equiv.subtypeUnivEquiv fun p => MulAction.exists_smul_eq OInfOne basePt p))

theorem homogeneousEquiv_mk (g : OInfOne) :
    homogeneousEquiv (QuotientGroup.mk g) = g • basePt := rfl

/-- The bijection respects the actions of `O(∞,1)`. -/
theorem homogeneousEquiv_smul (g : OInfOne) (x : OInfOne ⧸ KInf) :
    homogeneousEquiv (g • x) = g • homogeneousEquiv x := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  exact mul_smul g k basePt

/-! ### The finite-dimensional groups -/

/-- The first `n` coordinates of a sequence. -/
noncomputable def firstCoords (n : ℕ) : Ell2 →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i => x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem firstCoords_toEll {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    firstCoords n (toEll n a) = a := by
  ext i
  change toEll n a i = a i
  rw [toEll_apply, dite_eq_left i.2]

/-- The part of a sequence from the index `n` on. -/
noncomputable def tailPart (n : ℕ) : Ell2 →ₗ[ℝ] Ell2 :=
  LinearMap.id - (toEll n).toLinearMap ∘ₗ firstCoords n

theorem toEll_add_tailPart (n : ℕ) (x : Ell2) : toEll n (firstCoords n x) + tailPart n x = x :=
  add_sub_cancel _ _

theorem tailPart_apply_of_lt {n i : ℕ} (hi : i < n) (x : Ell2) : tailPart n x i = 0 := by
  change x i - toEll n (firstCoords n x) i = 0
  rw [toEll_apply, dite_eq_left hi]
  exact sub_self _

theorem firstCoords_tailPart (n : ℕ) (x : Ell2) : firstCoords n (tailPart n x) = 0 := by
  ext i
  exact tailPart_apply_of_lt i.2 x

theorem tailPart_toEll {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) : tailPart n (toEll n a) = 0 := by
  change toEll n a - toEll n (firstCoords n (toEll n a)) = 0
  rw [firstCoords_toEll, sub_self]

theorem tailPart_tailPart (n : ℕ) (x : Ell2) : tailPart n (tailPart n x) = tailPart n x := by
  change tailPart n x - toEll n (firstCoords n (tailPart n x)) = _
  rw [firstCoords_tailPart, map_zero, sub_zero]

theorem inner_toEll_tailPart (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (x : Ell2) :
    ⟪toEll n a, tailPart n x⟫ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rcases lt_or_ge i n with hi | hi
  · rw [tailPart_apply_of_lt hi, inner_zero_right]
  · rw [toEll_apply, dite_eq_right (by omega), inner_zero_left]

/-- `O(n,1)`: the linear automorphisms of `ℝ × ℝⁿ` that preserve the Lorentz form. -/
def OnOne (n : ℕ) :
    Subgroup ((ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) where
  carrier := {g | ∀ u v, lor (g u) (g v) = lor u v}
  mul_mem' hg hh u v := (hg _ _).trans (hh u v)
  one_mem' _ _ := rfl
  inv_mem' {g} hg u v := by
    rw [← hg]
    change lor (g (g.symm u)) (g (g.symm v)) = _
    rw [g.apply_symm_apply, g.apply_symm_apply]

/-- The first `n` coordinates and the time, and the remaining ones. -/
noncomputable def splitMap (n : ℕ) (u : ℝ × Ell2) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (u.1, firstCoords n u.2)

/-- The linear map of `ℝ × ℓ²` that is `g` on `ℝ × ℝⁿ` and the identity on the other
coordinates. -/
noncomputable def extendFun {n : ℕ}
    (g : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) :
    (ℝ × Ell2) →ₗ[ℝ] (ℝ × Ell2) where
  toFun u := ((g (splitMap n u)).1, toEll n (g (splitMap n u)).2 + tailPart n u.2)
  map_add' u v := by
    have h : splitMap n (u + v) = splitMap n u + splitMap n v :=
      Prod.ext rfl (map_add (firstCoords n) _ _)
    rw [h, map_add, Prod.snd_add, map_add, Prod.snd_add, map_add]
    refine Prod.ext rfl ?_
    change _ + _ + (_ + _) = _ + _ + (_ + _)
    abel
  map_smul' c u := by
    have h : splitMap n (c • u) = c • splitMap n u :=
      Prod.ext rfl (map_smul (firstCoords n) _ _)
    rw [h, map_smul, Prod.smul_snd, map_smul, Prod.smul_snd, map_smul, ← smul_add]
    rfl

theorem splitMap_extendFun {n : ℕ}
    (g : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) (u : ℝ × Ell2) :
    splitMap n (extendFun g u) = g (splitMap n u) := by
  refine Prod.ext rfl ?_
  change firstCoords n (toEll n _ + tailPart n u.2) = _
  rw [map_add, firstCoords_toEll, firstCoords_tailPart, add_zero]

theorem extendFun_extendFun {n : ℕ}
    (g h : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) (u : ℝ × Ell2) :
    extendFun g (extendFun h u) = extendFun (g ∘ₗ h) u := by
  change ((g (splitMap n (extendFun h u))).1, toEll n (g (splitMap n (extendFun h u))).2 +
    tailPart n (toEll n (h (splitMap n u)).2 + tailPart n u.2)) = _
  rw [splitMap_extendFun, map_add, tailPart_toEll, tailPart_tailPart, zero_add]
  rfl

theorem extendFun_id {n : ℕ} (u : ℝ × Ell2) :
    extendFun (LinearMap.id : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] _) u = u :=
  Prod.ext rfl (toEll_add_tailPart n u.2)

theorem lor_extendFun {n : ℕ} (g : OnOne n) (u v : ℝ × Ell2) :
    lor (extendFun g.1.toLinearMap u) (extendFun g.1.toLinearMap v) = lor u v := by
  have h1 (a b : ℝ × EuclideanSpace ℝ (Fin n)) (x y : Ell2) :
      lor (a.1, toEll n a.2 + tailPart n x) (b.1, toEll n b.2 + tailPart n y) =
        lor a b - ⟪tailPart n x, tailPart n y⟫ := by
    simp only [lor]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_toEll_tailPart,
      real_inner_comm (toEll n b.2) (tailPart n x), inner_toEll_tailPart,
      (toEll n).inner_map_map]
    ring
  have h2 (u : ℝ × Ell2) : u = ((splitMap n u).1, toEll n (splitMap n u).2 + tailPart n u.2) :=
    Prod.ext rfl (toEll_add_tailPart n u.2).symm
  refine (h1 (g.1 (splitMap n u)) (g.1 (splitMap n v)) u.2 v.2).trans ?_
  rw [g.2]
  conv_rhs => rw [h2 u, h2 v]
  rw [h1]

/-- The embedding `O(n,1) → O(∞,1)`. -/
noncomputable def extendHom (n : ℕ) : OnOne n →* OInfOne where
  toFun g := ⟨LinearEquiv.ofLinearMap (extendFun g.1.toLinearMap) (extendFun g.1.symm.toLinearMap)
      (LinearMap.ext fun u => by
        rw [LinearMap.comp_apply, extendFun_extendFun, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self]
        exact extendFun_id u)
      (LinearMap.ext fun u => by
        rw [LinearMap.comp_apply, extendFun_extendFun, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm]
        exact extendFun_id u), lor_extendFun g, n, fun x hx => by
    have h1 : firstCoords n x = 0 := by
      ext i
      exact hx i i.2
    have h2 : splitMap n (0, x) = 0 := Prod.ext rfl h1
    change ((g.1 (splitMap n (0, x))).1, toEll n (g.1 (splitMap n (0, x))).2 + tailPart n x) = _
    rw [h2, map_zero]
    refine Prod.ext rfl ?_
    have h3 := toEll_add_tailPart n x
    rw [h1] at h3
    exact h3⟩
  map_one' := Subtype.ext (LinearEquiv.ext extendFun_id)
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun u => (extendFun_extendFun _ _ u).symm)

theorem extendHom_injective (n : ℕ) : Function.Injective (extendHom n) := by
  intro g h hgh
  refine Subtype.ext (LinearEquiv.ext fun a => ?_)
  have h1 : splitMap n (a.1, toEll n a.2) = a := Prod.ext rfl (firstCoords_toEll a.2)
  have h2 (g : OnOne n) : g.1 a = splitMap n ((extendHom n g).1 (a.1, toEll n a.2)) := by
    refine Eq.trans ?_ (splitMap_extendFun g.1.toLinearMap _).symm
    rw [h1]
    rfl
  rw [h2, h2, hgh]

/-- An element of `O(∞,1)` that is the identity from the index `n` on does not change the
coordinates from `n` on. -/
theorem snd_apply_of_le {g : (ℝ × Ell2) ≃ₗ[ℝ] (ℝ × Ell2)} (hg : ∀ u v, lor (g u) (g v) = lor u v)
    {n : ℕ} (hn : ∀ x : Ell2, (∀ i < n, x i = 0) → g (0, x) = (0, x)) (v : ℝ × Ell2) :
    tailPart n (g v).2 = tailPart n v.2 := by
  ext i
  rcases lt_or_ge i n with hi | hi
  · rw [tailPart_apply_of_lt hi, tailPart_apply_of_lt hi]
  · have h1 : g (0, lp.single 2 i (1 : ℝ)) = (0, lp.single 2 i (1 : ℝ)) :=
      hn _ fun j hj => lp.single_apply_ne _ _ _ (by omega)
    have h2 (v : ℝ × Ell2) : lor v (0, lp.single 2 i (1 : ℝ)) = -v.2 i := by
      rw [lor, lp.inner_single_right]
      simp
    have h3 (x : Ell2) : tailPart n x i = x i := by
      change x i - toEll n (firstCoords n x) i = x i
      rw [toEll_apply, dite_eq_right (by omega), sub_zero]
    have h4 := hg v (0, lp.single 2 i (1 : ℝ))
    rw [h1, h2, h2] at h4
    rw [h3, h3]
    linarith

/-- `O(∞,1) = ⋃ O(n,1)`. -/
theorem exists_extendHom (g : OInfOne) : ∃ n k, extendHom n k = g := by
  obtain ⟨hg, n, hn⟩ := g.2
  obtain ⟨hg', hn'⟩ : (∀ u v, lor (g.1.symm u) (g.1.symm v) = lor u v) ∧
      ∀ x : Ell2, (∀ i < n, x i = 0) → g.1.symm (0, x) = (0, x) := by
    refine ⟨(OInfOne.inv_mem g.2).1, fun x hx => ?_⟩
    rw [LinearEquiv.symm_apply_eq, hn x hx]
  let J : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × Ell2) :=
    LinearMap.prodMap LinearMap.id (toEll n).toLinearMap
  let P : (ℝ × Ell2) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
    LinearMap.prodMap LinearMap.id (firstCoords n)
  have hPJ (a) : P (J a) = a := Prod.ext rfl (firstCoords_toEll a.2)
  have hJP {v : ℝ × Ell2} (h : tailPart n v.2 = 0) : J (P v) = v := by
    refine Prod.ext rfl ?_
    have := toEll_add_tailPart n v.2
    rwa [h, add_zero] at this
  have hJ (a) : tailPart n (J a).2 = 0 := tailPart_toEll a.2
  have hinv {f f' : (ℝ × Ell2) ≃ₗ[ℝ] (ℝ × Ell2)} (h : ∀ u, f' (f u) = u)
      (hf : ∀ v, tailPart n (f v).2 = tailPart n v.2) (a) : P (f' (J (P (f (J a))))) = a := by
    rw [hJP ((hf _).trans (hJ a)), h, hPJ]
  let k : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
    LinearEquiv.ofLinearMap (P ∘ₗ g.1.toLinearMap ∘ₗ J) (P ∘ₗ g.1.symm.toLinearMap ∘ₗ J)
      (LinearMap.ext fun a => hinv g.1.apply_symm_apply (snd_apply_of_le hg' hn') a)
      (LinearMap.ext fun a => hinv g.1.symm_apply_apply (snd_apply_of_le hg hn) a)
  have hlorJ (a b) : lor (J a) (J b) = lor a b := by
    change a.1 * b.1 - ⟪toEll n a.2, toEll n b.2⟫ = _
    rw [(toEll n).inner_map_map]
    rfl
  have hk (a) : J (k a) = g.1 (J a) := hJP ((snd_apply_of_le hg hn _).trans (hJ a))
  refine ⟨n, ⟨k, fun u v => by rw [← hlorJ, hk, hk, hg, hlorJ]⟩, Subtype.ext ?_⟩
  refine LinearEquiv.ext fun u => ?_
  have h1 : u = J (P u) + (0, tailPart n u.2) := by
    refine Prod.ext (add_zero _).symm (toEll_add_tailPart n u.2).symm
  have h2 : (extendHom n ⟨k, fun u v => by rw [← hlorJ, hk, hk, hg, hlorJ]⟩).1 u =
      J (k (P u)) + (0, tailPart n u.2) := Prod.ext (add_zero _).symm rfl
  refine h2.trans ?_
  conv_rhs => rw [h1, map_add, hn _ fun i hi => tailPart_apply_of_lt hi _]
  rw [hk]

/-- The embedding `O(n) → O(∞)`: `k` on the first `n` coordinates and the identity on the others. -/
noncomputable def extendIso (n : ℕ)
    (k : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : Ell2 ≃ₗᵢ[ℝ] Ell2 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (toEll n).toLinearMap ∘ₗ k.toLinearEquiv.toLinearMap ∘ₗ firstCoords n +
        tailPart n
      norm_map' := fun x => by
        have h (a : EuclideanSpace ℝ (Fin n)) :
            ‖toEll n a + tailPart n x‖ ^ 2 = ‖a‖ ^ 2 + ‖tailPart n x‖ ^ 2 := by
          rw [norm_add_sq_real, inner_toEll_tailPart, (toEll n).norm_map]
          ring
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        change ‖toEll n (k (firstCoords n x)) + tailPart n x‖ ^ 2 = ‖x‖ ^ 2
        rw [h, k.norm_map, ← h, toEll_add_tailPart] } (fun y => by
    refine ⟨toEll n (k.symm (firstCoords n y)) + tailPart n y, ?_⟩
    change toEll n (k (firstCoords n (_ + _))) + tailPart n (_ + _) = y
    rw [map_add (firstCoords n), map_add (tailPart n), firstCoords_toEll, firstCoords_tailPart,
      add_zero, k.apply_symm_apply, tailPart_toEll, tailPart_tailPart, zero_add,
      toEll_add_tailPart])

theorem extendIso_apply (n : ℕ) (k : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : Ell2) : extendIso n k x = toEll n (k (firstCoords n x)) + tailPart n x := rfl

/-- `O(∞) = ⋃ O(n)`, where `O(n)` is the group of linear isometries of `ℝⁿ`. -/
theorem mem_OInf_iff (h : Ell2 ≃ₗᵢ[ℝ] Ell2) : h ∈ OInf ↔ ∃ n k, extendIso n k = h := by
  constructor
  · rintro ⟨n, hn⟩
    have htail (x : Ell2) : tailPart n (h x) = tailPart n x := by
      have h1 := (blockHom (⟨h, n, hn⟩, 1)).2.1
      refine snd_apply_of_le (n := n) h1 (fun y hy => ?_) (0, x)
      exact Prod.ext rfl (hn y hy)
    have hJP (a : EuclideanSpace ℝ (Fin n)) :
        toEll n (firstCoords n (h (toEll n a))) = h (toEll n a) := by
      have := toEll_add_tailPart n (h (toEll n a))
      rwa [htail, tailPart_toEll, add_zero] at this
    let k : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toLinearMap := firstCoords n ∘ₗ h.toLinearEquiv.toLinearMap ∘ₗ (toEll n).toLinearMap
        norm_map' := fun a => by
          change ‖firstCoords n (h (toEll n a))‖ = ‖a‖
          rw [← (toEll n).norm_map, hJP, h.norm_map, (toEll n).norm_map] }
    refine ⟨n, k.toLinearIsometryEquiv rfl, LinearIsometryEquiv.ext fun x => ?_⟩
    rw [extendIso_apply]
    change toEll n (firstCoords n (h (toEll n (firstCoords n x)))) + tailPart n x = h x
    rw [hJP]
    conv_rhs => rw [← toEll_add_tailPart n x, map_add, hn _ fun i hi => tailPart_apply_of_lt hi x]
  · rintro ⟨n, k, rfl⟩
    refine ⟨n, fun x hx => ?_⟩
    have h1 : firstCoords n x = 0 := by
      ext i
      exact hx i i.2
    have h2 := toEll_add_tailPart n x
    rw [h1, map_zero, zero_add] at h2
    rw [extendIso_apply, h1, map_zero, map_zero, zero_add, h2]

end AtlasMapping
