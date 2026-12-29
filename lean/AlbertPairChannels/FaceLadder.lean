/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 4.13, first part: the derivations that vanish on a primitive idempotent `p`.

Let `W` be the space of the traceless elements of `J₀(p)`, of dimension `9`, and `S = J_{1/2}(p)`,
of dimension `16`. A derivation `D` with `D p = 0` preserves both and is skew on `W`. The brackets
`[L_u, L_v]`, `u, v ∈ W`, act on `W` as multiples of `u ∧ v`, so that the restriction to `W` is onto
`𝔰𝔬(9)`, and it is injective by `commutant`. On `S` the operators `T_w = 2 L_w` satisfy the
Clifford relation `T_w² = ⟨w, w⟩ / 2`, and `D` acts on `S` by the formula of the spinor
representation (`spin_formula`). The complement of the stabilizer is `{[L_p, L_z] | z ∈ S}`.
The paper cites the classical facts on `F₄ / Spin(9)`. The derivations that vanish on a Jordan frame
are in `FrameLadder.lean`.
-/
import AlbertPairChannels.FaceStab
import AlbertPairChannels.StructureAlgebra
import Mathlib.Algebra.Lie.Classical

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J LieAlgebra.Orthogonal
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {p x y z u v w : J}

/-! ### The stabilizers -/

/-- The derivations that vanish on `p`. -/
def derStab (p : J) : LieSubalgebra ℝ DerJ where
  carrier := {D | D.1 p = 0}
  zero_mem' := rfl
  add_mem' h h' := (congrArg₂ (· + ·) h h').trans (add_zero 0)
  smul_mem' r _ h := (congrArg (r • ·) h).trans (smul_zero r)
  lie_mem' {D D'} h h' := by
    change D.1 (D'.1 p) - D'.1 (D.1 p) = 0
    rw [show D'.1 p = 0 from h', show D.1 p = 0 from h, map_zero, map_zero, sub_zero]

/-- The derivations that vanish on the elements of a frame. -/
def derFr (e : Fin 3 → J) : LieSubalgebra ℝ DerJ where
  carrier := {D | ∀ i, D.1 (e i) = 0}
  zero_mem' _ := rfl
  add_mem' h h' i := (congrArg₂ (· + ·) (h i) (h' i)).trans (add_zero 0)
  smul_mem' r _ h i := (congrArg (r • ·) (h i)).trans (smul_zero r)
  lie_mem' {D D'} h h' i := by
    change D.1 (D'.1 (e i)) - D'.1 (D.1 (e i)) = 0
    rw [show D'.1 (e i) = 0 from h' i, show D.1 (e i) = 0 from h i, map_zero, map_zero, sub_zero]

lemma mem_derStab {D : DerJ} : D ∈ derStab p ↔ D.1 p = 0 := Iff.rfl
lemma mem_derFr {e : Fin 3 → J} {D : DerJ} : D ∈ derFr e ↔ ∀ i, D.1 (e i) = 0 := Iff.rfl

/-- A derivation that vanishes on `p` preserves the Peirce spaces. -/
lemma derStab_mem {D : DerJ} (hD : D ∈ derStab p) :
    (∀ x ∈ J0 p, D.1 x ∈ J0 p) ∧ (∀ x ∈ W0 p, D.1 x ∈ W0 p) ∧ ∀ x ∈ Jh p, D.1 x ∈ Jh p := by
  have h0 : ∀ x ∈ J0 p, D.1 x ∈ J0 p := fun x hx => by
    have h := D.2 p x
    rw [mem_derStab.1 hD, mem_J0.1 hx, map_zero, zero_mul, zero_add] at h
    exact h.symm
  refine ⟨h0, fun x hx => ⟨h0 x hx.1, DerJ.apply_mem_V D.2 x⟩, fun x hx => ?_⟩
  have h := D.2 p x
  rw [mem_derStab.1 hD, mem_Jh.1 hx, map_smul, zero_mul, zero_add] at h
  exact mem_Jh.2 h.symm

/-! ### The restriction to an invariant subspace -/

variable {n : ℕ} {A : Submodule ℝ J} {G : LieSubalgebra ℝ DerJ}

/-- The matrix of the restriction of the elements of `G` to the invariant subspace `A`. -/
noncomputable def toSo (b : OrthonormalBasis (Fin n) ℝ A) (h : ∀ D ∈ G, ∀ x ∈ A, D.1 x ∈ A) :
    G →ₗ⁅ℝ⁆ so (Fin n) ℝ where
  toFun D := ⟨Matrix.of fun i j => ⟪(b i : J), D.1.1 (b j)⟫, by
    rw [mem_so]
    ext i j
    change ⟪(b j : J), D.1.1 (b i)⟫ = -⟪(b i : J), D.1.1 (b j)⟫
    rw [real_inner_comm, DerJ.inner_left D.1.2]⟩
  map_add' D D' := Subtype.ext <| Matrix.ext fun i j => inner_add_right (b i : J) _ _
  map_smul' r D := Subtype.ext <| Matrix.ext fun i j => inner_smul_right (b i : J) _ r
  map_lie' {D D'} := Subtype.ext <| Matrix.ext fun i j => by
    have key : ∀ D D' : G, ⟪(b i : J), D.1.1 (D'.1.1 (b j))⟫ =
        ∑ k, ⟪(b i : J), D.1.1 (b k)⟫ * ⟪(b k : J), D'.1.1 (b j)⟫ := fun D D' => by
      have h1 := b.sum_inner_mul_inner ⟨D.1.1 (b i), h D.1 D.2 _ (b i).2⟩
        ⟨D'.1.1 (b j), h D'.1 D'.2 _ (b j).2⟩
      have h2 : ⟪D.1.1 (b i : J), D'.1.1 (b j)⟫ =
          ∑ k, ⟪D.1.1 (b i : J), (b k : J)⟫ * ⟪(b k : J), D'.1.1 (b j)⟫ := h1.symm
      rw [← neg_neg ⟪(b i : J), _⟫, ← DerJ.inner_left D.1.2, h2, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [DerJ.inner_left D.1.2, neg_mul, neg_neg]
    change ⟪(b i : J), D.1.1 (D'.1.1 (b j)) - D'.1.1 (D.1.1 (b j))⟫ = _
    rw [inner_sub_right, key, key]
    rfl

lemma toSo_apply (b : OrthonormalBasis (Fin n) ℝ A) (h : ∀ D ∈ G, ∀ x ∈ A, D.1 x ∈ A) (D : G)
    (i j : Fin n) : (toSo b h D : Matrix (Fin n) (Fin n) ℝ) i j = ⟪(b i : J), D.1.1 (b j)⟫ := rfl

/-- The bracket `[L_u, L_v]` as an element of the Lie algebra of the derivations. -/
noncomputable def brD (u v : J) : DerJ := ⟨br u v, br_mem_DerJ u v⟩

/-- If `[L_u, L_v] w = (⟨v, w⟩ u - ⟨u, w⟩ v) / 2` on `A` and the elements of `G` are determined by
their restriction to `A`, then the restriction is an isomorphism onto the skew matrices, and
`D = ∑ ⟨b_i, D b_j⟩ [L_{b_i}, L_{b_j}]`. -/
lemma toSo_bijective (b : OrthonormalBasis (Fin n) ℝ A) (h : ∀ D ∈ G, ∀ x ∈ A, D.1 x ∈ A)
    (hinj : ∀ D ∈ G, (∀ x ∈ A, D.1 x = 0) → D = 0) (hbr : ∀ u ∈ A, ∀ v ∈ A, brD u v ∈ G)
    (hact : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
      br u v w = (1 / 2 : ℝ) • (⟪v, w⟫ • u - ⟪u, w⟫ • v)) :
    Function.Bijective (toSo b h) ∧
      ∀ D ∈ G, D = ∑ i, ∑ j, ⟪(b i : J), D.1 (b j)⟫ • brD (b i) (b j) := by
  have hb : ∀ i j, ⟪(b i : J), (b j : J)⟫ = if i = j then 1 else 0 := fun i j =>
    (orthonormal_iff_ite.1 b.orthonormal) i j
  have h1 : Function.Injective (toSo b h) := (injective_iff_map_eq_zero _).2 fun D hD => by
    refine Subtype.ext (hinj D.1 D.2 fun x hx => ?_)
    have h2 : ∀ j, D.1.1 (b j) = 0 := fun j => by
      have h3 := b.sum_repr ⟨D.1.1 (b j), h D.1 D.2 _ (b j).2⟩
      have h4 : ∀ i, b.repr ⟨D.1.1 (b j), h D.1 D.2 _ (b j).2⟩ i = 0 := fun i => by
        rw [b.repr_apply_apply]
        exact congrFun (congrFun (congrArg Subtype.val hD) i) j
      simp only [h4, zero_smul, sum_const_zero] at h3
      exact (congrArg Subtype.val h3).symm
    have h3 := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    have h4 : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : J) := by
      refine h3.symm.trans ?_
      rw [Submodule.coe_sum]; rfl
    rw [h4, map_sum]
    exact sum_eq_zero fun i _ => by rw [map_smul, h2, smul_zero]
  -- the preimage of a skew matrix
  have h2 : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.transpose = -M → ∀ k l,
      ⟪(b k : J), (∑ i, ∑ j, M i j • brD (b i) (b j)).1 (b l)⟫ = M k l := fun M hM k l => by
    have e : (∑ i, ∑ j, M i j • brD (b i) (b j)).1 (b l) =
        ∑ i, ∑ j, M i j • br (b i) (b j) (b l) := by
      have e1 : (∑ i, ∑ j, M i j • brD (b i) (b j)).1 = ∑ i, ∑ j, M i j • br (b i) (b j) := by
        rw [AddSubmonoidClass.coe_finsetSum]
        refine sum_congr rfl fun i _ => ?_
        rw [AddSubmonoidClass.coe_finsetSum]; rfl
      rw [e1, LinearMap.sum_apply]
      exact sum_congr rfl fun i _ => by rw [LinearMap.sum_apply]; rfl
    have h3 : M l k = -M k l := congrFun (congrFun hM k) l
    rw [e, inner_sum]
    simp only [inner_sum, inner_smul_right, hact _ (b _).2 _ (b _).2 _ (b _).2, inner_sub_right, hb]
    simp only [mul_ite, mul_one, mul_zero, mul_sub, sum_sub_distrib, sum_ite_eq,
      sum_ite_eq', mem_univ, ite_true]
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
    rw [h3]; ring
  have hmem : ∀ M : Matrix (Fin n) (Fin n) ℝ, ∑ i, ∑ j, M i j • brD (b i) (b j) ∈ G := fun M =>
    sum_mem fun i _ => sum_mem fun j _ => G.smul_mem _ (hbr _ (b i).2 _ (b j).2)
  refine ⟨⟨h1, fun M => ⟨⟨_, hmem M.1⟩, Subtype.ext <| Matrix.ext fun k l =>
    h2 M.1 ((mem_so _ _ _).1 M.2) k l⟩⟩, fun D hD => ?_⟩
  have h3 := (toSo b h ⟨D, hD⟩).2
  have h4 : (⟨D, hD⟩ : G) = ⟨_, hmem (toSo b h ⟨D, hD⟩).1⟩ :=
    h1 (Subtype.ext <| Matrix.ext fun k l => (h2 _ ((mem_so _ _ _).1 h3) k l).symm)
  exact congrArg Subtype.val h4

/-! ### The stabilizer of a primitive idempotent -/

lemma brD_mem (hu : u ∈ J0 p) (hv : v ∈ J0 p) : brD u v ∈ derStab p := by
  change br u v p = 0
  rw [br_apply, mul_comm v p, mem_J0.1 hv, mul_comm u p, mem_J0.1 hu, mul_zero, mul_zero, sub_zero]

/-- The bracket `[L_u, L_v]` acts on `W` as `u ∧ v / 2`. -/
lemma br_W0 (hp : IsPrimitive p) (hu : u ∈ W0 p) (hv : v ∈ W0 p) (hw : w ∈ W0 p) :
    br u v w = (1 / 2 : ℝ) • (⟪v, w⟫ • u - ⟪u, w⟫ • v) := by
  have h : ∀ x ∈ J0 p, x * (1 - p) = x := fun x hx => by rw [mul_comm, compl_mul hx]
  rw [br_apply, W0_mul hp hv hw, W0_mul hp hu hw, mul_smul_comm, mul_smul_comm, h u hu.1, h v hv.1]
  module

/-- A derivation that vanishes on `p` and on `W` is zero. -/
lemma derStab_eq_zero (hp : IsPrimitive p) {D : DerJ} (hD : D ∈ derStab p)
    (h : ∀ x ∈ W0 p, D.1 x = 0) : D = 0 := by
  obtain ⟨r, hr⟩ := commutant hp (S := D.1) (derStab_mem hD).2.2 fun w hw z _ => by
    rw [mem_DerJ.1 D.2, h w hw, zero_mul, zero_add]
  refine Subtype.ext (peirce_ext hp (mem_derStab.1 hD) ?_ h fun z hz => ?_)
  · rw [map_sub, DerJ.map_one D.2, mem_derStab.1 hD, sub_zero]; rfl
  · have h1 : ⟪D.1 z, z⟫ = 0 := by
      have h2 := DerJ.inner_left D.2 z z
      rw [real_inner_comm (D.1 z) z] at h2
      linarith
    rw [hr z hz, inner_smul_left, RCLike.conj_to_real] at h1
    rw [hr z hz]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2, zero_smul]; rfl
    · rw [inner_self_eq_zero.1 h2, smul_zero]; rfl

lemma face_bijective (hp : IsPrimitive p) (b : OrthonormalBasis (Fin n) ℝ (W0 p)) :
    Function.Bijective (toSo b fun _ hD => (derStab_mem (p := p) hD).2.1) ∧
      ∀ D ∈ derStab p, D = ∑ i, ∑ j, ⟪(b i : J), D.1 (b j)⟫ • brD (b i) (b j) :=
  toSo_bijective b _ (fun _ hD h => derStab_eq_zero hp hD h)
    (fun _ hu _ hv => brD_mem hu.1 hv.1) fun _ hu _ hv _ hw => br_W0 hp hu hv hw

/-- **Theorem 4.13**, the first isomorphism: the derivations of `J` that vanish on a primitive
idempotent `p` form a Lie algebra isomorphic to `𝔰𝔬(9)`, of dimension `36`. The isomorphism is the
restriction to the nine-dimensional space `W` of the traceless elements of `J₀(p)`. -/
theorem face_so9 (hp : IsPrimitive p) : (∃ (b : OrthonormalBasis (Fin 9) ℝ (W0 p))
    (e : derStab p ≃ₗ⁅ℝ⁆ so (Fin 9) ℝ), ∀ (D : derStab p) (i j : Fin 9),
      (e D : Matrix (Fin 9) (Fin 9) ℝ) i j = ⟪(b i : J), D.1.1 (b j)⟫) := by
  let b := (stdOrthonormalBasis ℝ (W0 p)).reindex (finCongr (finrank_peirce hp).2.1)
  exact ⟨b, LieEquiv.ofBijective _ (face_bijective hp b).1, fun D i j => rfl⟩

/-! ### The complement and the spinor module -/

/-- The space `{[L_p, L_z] | z ∈ J_{1/2}(p)}` of derivations. -/
noncomputable def derHalf (p : J) : Submodule ℝ DerJ :=
  (Jh p).map ((br p).codRestrict DerJ.toSubmodule fun z => br_mem_DerJ p z)

lemma mem_derHalf {D : DerJ} : D ∈ derHalf p ↔ ∃ z ∈ Jh p, brD p z = D := Submodule.mem_map

lemma br_apply_self (hp : IsPrimitive p) (hz : z ∈ Jh p) :
    br p z p = (-(1 / 4) : ℝ) • z := by
  rw [br_apply, hp.1, mul_comm z p, mem_Jh.1 hz, mul_smul_comm, mem_Jh.1 hz]
  module

/-- The image of an idempotent under a derivation lies in the half-space. -/
lemma der_apply_mem (hp : IsPrimitive p) (D : DerJ) : D.1 p ∈ Jh p := by
  have h := D.2 p p
  rw [hp.1, mul_comm (D.1 p)] at h
  rw [mem_Jh]
  nth_rw 2 [h]
  module

/-- **Theorem 4.13**, the splitting `52 = 36 + 16`: the Lie algebra of the derivations is the direct
sum of the stabilizer of `p`, of dimension `36`, and the space `{[L_p, L_z] | z ∈ J_{1/2}(p)}`, of
dimension `16`; the map `z ↦ [L_p, L_z]` is injective, and it carries the action of the stabilizer
on `J_{1/2}(p)` to the adjoint action. -/
theorem der_split (hp : IsPrimitive p) :
    IsCompl (derStab p).toSubmodule (derHalf p) ∧ Module.finrank ℝ (derStab p) = 36 ∧
      Module.finrank ℝ (derHalf p) = 16 ∧ Module.finrank ℝ DerJ = 52 ∧
      (∀ z ∈ Jh p, brD p z = 0 → z = 0) ∧
      ∀ D ∈ derStab p, ∀ z ∈ Jh p, D.1 z ∈ Jh p ∧ ⁅D, brD p z⁆ = brD p (D.1 z) := by
  have h0 : ∀ z ∈ Jh p, (brD p z).1 p = 0 → z = 0 := fun z hz h => by
    have h1 : br p z p = 0 := h
    rw [br_apply_self hp hz] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have hinj : ∀ z ∈ Jh p, brD p z = 0 → z = 0 := fun z hz h => h0 z hz (by rw [h]; rfl)
  have hd : Disjoint (derStab p).toSubmodule (derHalf p) := by
    rw [Submodule.disjoint_def]
    intro D h1 h2
    obtain ⟨z, hz, rfl⟩ := mem_derHalf.1 h2
    rw [h0 z hz h1]
    exact Subtype.ext (map_zero (br p))
  have hc : Codisjoint (derStab p).toSubmodule (derHalf p) := by
    rw [codisjoint_iff, eq_top_iff]
    intro D _
    have hz : (-4 : ℝ) • D.1 p ∈ Jh p := (Jh p).smul_mem _ (der_apply_mem hp D)
    rw [Submodule.mem_sup]
    refine ⟨D - brD p ((-4 : ℝ) • D.1 p), ?_, _, mem_derHalf.2 ⟨_, hz, rfl⟩, sub_add_cancel _ _⟩
    change D.1 p - br p _ p = 0
    rw [br_apply_self hp hz]
    module
  have h16 : Module.finrank ℝ (derHalf p) = 16 := by
    rw [← (finrank_peirce hp).2.2]
    refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      ((((br p).codRestrict DerJ.toSubmodule fun z => br_mem_DerJ p z).domRestrict
        (Jh p)).codRestrict (derHalf p) fun z => mem_derHalf.2 ⟨z, z.2, rfl⟩) ⟨?_, ?_⟩)).symm
    · rw [injective_iff_map_eq_zero]
      exact fun z h => Subtype.ext (hinj z z.2 (congrArg Subtype.val h))
    · rintro ⟨D, hD⟩
      obtain ⟨z, hz, rfl⟩ := mem_derHalf.1 hD
      exact ⟨⟨z, hz⟩, rfl⟩
  refine ⟨⟨hd, hc⟩, ?_, h16, finrank_DerJ, hinj, fun D hD z hz => ⟨(derStab_mem hD).2.2 z hz, ?_⟩⟩
  · have h1 := Submodule.finrank_add_eq_of_isCompl ⟨hd, hc⟩
    rw [h16, finrank_DerJ] at h1
    change Module.finrank ℝ (derStab p).toSubmodule = 36
    omega
  · refine Subtype.ext (LinearMap.ext fun x => ?_)
    change D.1 (p * (z * x) - z * (p * x)) - (p * (z * D.1 x) - z * (p * D.1 x)) =
      p * (D.1 z * x) - D.1 z * (p * x)
    rw [map_sub, mem_DerJ.1 D.2, mem_DerJ.1 D.2, mem_DerJ.1 D.2, mem_DerJ.1 D.2,
      mem_derStab.1 hD]
    simp only [zero_mul, zero_add, mul_add]
    abel

/-- The Clifford operator `γ_u = 2√2 L_u`. -/
noncomputable def gam (u : J) : J →ₗ[ℝ] J := (2 * √2) • L u

lemma gam_gam (u v z : J) : gam u (gam v z) = (8 : ℝ) • (u * (v * z)) := by
  change (2 * √2) • (u * ((2 * √2) • (v * z))) = _
  rw [mul_smul_comm, smul_smul]
  congr 1
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Theorem 4.13**, the module `Δ₁₆`: on the sixteen-dimensional space `S = J_{1/2}(p)` the
operators `γ_u = 2√2 L_u`, `u ∈ W`, satisfy the Clifford relation `γ_u² = ⟨u, u⟩`, an element `D` of
the stabilizer acts on `S` by the formula of the spinor representation of `𝔰𝔬(9)`,
`D z = (1/4) ∑ ⟨b_i, D b_j⟩ γ_i γ_j z` for an orthonormal basis `b` of `W`, and `S` has no proper
subspace that is preserved by the stabilizer. -/
theorem spinor_module (hp : IsPrimitive p) :
    (∀ u ∈ W0 p, ∀ z ∈ Jh p, gam u z ∈ Jh p ∧ gam u (gam u z) = ⟪u, u⟫ • z) ∧
    (∀ (b : OrthonormalBasis (Fin 9) ℝ (W0 p)), ∀ D ∈ derStab p, ∀ z ∈ Jh p, D.1 z =
      (1 / 4 : ℝ) • ∑ i, ∑ j, ⟪(b i : J), D.1 (b j)⟫ • gam (b i) (gam (b j) z)) ∧
    ∀ U ≤ Jh p, (∀ D ∈ derStab p, ∀ z ∈ U, D.1 z ∈ U) → U = ⊥ ∨ U = Jh p := by
  refine ⟨fun u hu z hz => ⟨(Jh p).smul_mem _ (J0_mul_Jh hp hu.1 hz), ?_⟩, fun b D hD z hz => ?_,
    fun U hU h => half_irreducible hp hU fun u hu v hv z hz => ?_⟩
  · rw [gam_gam, clifford hp hu hz, smul_smul]; congr 1; ring
  · have h1 := (face_bijective hp b).2 D hD
    have h2 : D.1 z = ∑ i, ∑ j, ⟪(b i : J), D.1 (b j)⟫ • br (b i) (b j) z := by
      have e1 : D.1 = ∑ i, ∑ j, ⟪(b i : J), D.1 (b j)⟫ • br (b i) (b j) := by
        refine (congrArg Subtype.val h1).trans ?_
        rw [AddSubmonoidClass.coe_finsetSum]
        refine sum_congr rfl fun i _ => ?_
        rw [AddSubmonoidClass.coe_finsetSum]; rfl
      refine (congrArg (fun T : Module.End ℝ J => T z) e1).trans ?_
      rw [LinearMap.sum_apply]
      exact sum_congr rfl fun i _ => by rw [LinearMap.sum_apply]; rfl
    have h3 : ∑ i, ∑ j, ⟪(b i : J), D.1 (b j)⟫ • ((b j : J) * ((b i : J) * z)) =
        -∑ i, ∑ j, ⟪(b i : J), D.1 (b j)⟫ • ((b i : J) * ((b j : J) * z)) := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← neg_smul, ← DerJ.inner_left D.2, real_inner_comm]
    rw [h2]
    simp only [br_apply, smul_sub, sum_sub_distrib, h3, gam_gam, smul_comm _ (8 : ℝ)]
    simp only [← smul_sum]
    module
  · have h1 := h _ (brD_mem hu.1 hv.1) z hz
    have h2 := clifford_polar hp hu hv (hU hz)
    have h3 : u * (v * z) = (1 / 2 : ℝ) • br u v z + (⟪u, v⟫ / 8) • z := by
      rw [br_apply, eq_sub_of_add_eq' h2]
      module
    rw [h3]
    exact U.add_mem (U.smul_mem _ h1) (U.smul_mem _ hz)

end AlbertPairChannels
