/-
"Softmax Beyond the Simplex", Corollary 9.22: the Peirce blocks as modules of the stabilizer of an
ordered Jordan frame, and the triality triples of the Albert algebra.

* On every carrier the element `P(e - 2 c_k)` is an automorphism that fixes the frame and acts on
  `J_ij` by `-1` if exactly one of `i`, `j` is `k`, and by `1` otherwise. So a linear map between
  two different blocks that commutes with the stabilizer is zero. The paper takes the inequivalence
  of the three blocks of `H₃(𝕆)` from the representations of `Spin(8)`.
* An automorphism of `H₃(𝕆)` that fixes the diagonal frame acts on the entries `x₁, x₂, x₃` at the
  places `(2, 3)`, `(3, 1)`, `(1, 2)` by isometries `α₁, α₂, α₃` of `𝕆` with
  `(α₁ x)(α₂ y) = conj (α₃ (conj (x y)))`, and every such triple occurs. The paper cites this from
  Yokota, with `α_i` in `SO(8)`. Here the `α_i` are isometries; `TrialityDet.lean` shows that their
  determinants are one, and `TrialityCover.lean` that the group of the triples is a double cover of
  `SO(8)`. That this group is `Spin(8)` is not shown.
-/
import GibbsChart.Albert
import GibbsChart.Quadratic

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module
open EiconalAlgebra (Oct)

/-! ### The blocks as modules of the stabilizer of a frame -/

section Blocks

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] {ι : Type*} [Fintype ι]

/-- For signs `s_i = ±1` the operator `P(∑ s_i c_i)` is an automorphism that fixes the frame and
acts on `J_ij` by `s_i s_j`. -/
lemma Frame.exists_sign_aut (F : Frame J ι) {s : ι → ℝ} (hs : ∀ i, s i * s i = 1) :
    ∃ g : JAut J, (∀ i, g.1 (F.c i) = F.c i) ∧
      ∀ i j, i ≠ j → ∀ v ∈ F.blk i j, g.1 v = (s i * s j) • v := by
  have h1 : P (F.diag s) ∘ₗ P (F.diag s) = LinearMap.id := by
    rw [P_diag_mul, show s * s = 1 from funext hs, F.diag_one, P_e]
  let g : J ≃ₗ[ℝ] J := LinearEquiv.ofLinearMap (P (F.diag s)) (P (F.diag s)) h1 h1
  have h2 : ∀ x, P (F.diag s) (P (F.diag s) x) = x := fun x => LinearMap.congr_fun h1 x
  have h3 : ∀ i, g (F.c i) = F.c i := fun i => by
    change P (F.diag s) (F.c i) = _
    rw [F.P_diag_c, ← sq, sq, hs, one_smul]
  have h4 : g ∈ coneGroup J := fun x => ⟨fun h => by
    have h5 := P_mem_cone (F.diag s) h
    change P (F.diag s) (P (F.diag s) x) ∈ cone J at h5
    rwa [h2] at h5, fun h => P_mem_cone _ h⟩
  have h5 : g e = e := by rw [← F.sum_eq, map_sum]; exact sum_congr rfl fun i _ => h3 i
  exact ⟨⟨g, mem_autGroup_of_coneGroup h4 h5⟩, h3, fun i j hij v hv => F.P_diag_blk hij _ hv⟩

/-- Corollary 9.22, the inequivalence of the blocks, on an arbitrary carrier: a linear map between
two different Peirce blocks of a frame that commutes with all automorphisms fixing the frame
pointwise is zero. In particular two different nonzero blocks are not isomorphic as modules of the
stabilizer of the ordered frame. -/
theorem Frame.blocks_inequivalent (F : Frame J ι) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : ({i, j} : Set ι) ≠ {k, l}) (T : F.blk i j →ₗ[ℝ] F.blk k l)
    (hT : ∀ g : JAut J, (∀ n, g.1 (F.c n) = F.c n) → ∀ v w : F.blk i j, (w : J) = g.1 v →
      (T w : J) = g.1 (T v)) : T = 0 := by
  classical
  -- an index that lies in exactly one of the two pairs
  obtain ⟨n, hn⟩ : ∃ n, ((n = i ∨ n = j) ∧ n ≠ k ∧ n ≠ l) ∨ (n ≠ i ∧ n ≠ j) ∧ (n = k ∨ n = l) := by
    by_contra h
    push Not at h
    refine hne (Set.ext fun n => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have := h n
    tauto
  let s : ι → ℝ := fun m => if m = n then -1 else 1
  obtain ⟨g, hg, hb⟩ := F.exists_sign_aut (s := s) fun m => by
    simp only [s]; split_ifs <;> norm_num
  have key : ∃ t : ℝ, t = -(s k * s l) ∧ s i * s j = t ∧ t ≠ 0 := by
    rcases hn with ⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · refine ⟨-1, ?_, ?_, by norm_num⟩
      · simp [s, h2.symm, h3.symm]
      · rcases h1 with rfl | rfl
        · simp [s, hij.symm]
        · simp [s, hij]
    · refine ⟨1, ?_, ?_, by norm_num⟩
      · rcases h3 with rfl | rfl
        · simp [s, hkl.symm]
        · simp [s, hkl]
      · simp [s, h1.symm, h2.symm]
  obtain ⟨t, h1, h2, h3⟩ := key
  refine LinearMap.ext fun v => Subtype.ext ?_
  have h4 := hT g hg v (t • v) (by rw [hb i j hij v v.2, h2]; rfl)
  rw [map_smul, hb k l hkl _ (T v).2, show s k * s l = -t by rw [h1, neg_neg], neg_smul,
    Submodule.coe_smul, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at h4
  exact h4.resolve_left (by simpa using h3)

end Blocks

/-! ### The stabilizer of the diagonal frame of `H₃(𝕆)` -/

open Albert

/-- The triality triples: isometries `α₁, α₂, α₃` of `𝕆` with
`(α₁ x)(α₂ y) = conj (α₃ (conj (x y)))`. -/
structure Albert.IsTriality (α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) : Prop where
  iso₁ : ∀ x y, Oct.form ℝ (α₁ x) (α₁ y) = Oct.form ℝ x y
  iso₂ : ∀ x y, Oct.form ℝ (α₂ x) (α₂ y) = Oct.form ℝ x y
  iso₃ : ∀ x y, Oct.form ℝ (α₃ x) (α₃ y) = Oct.form ℝ x y
  rel : ∀ x y, α₁ x * α₂ y = star (α₃ (star (x * y)))

lemma Albert.injective_of_iso {α : Oct ℝ →ₗ[ℝ] Oct ℝ}
    (h : ∀ x y, Oct.form ℝ (α x) (α y) = Oct.form ℝ x y) : Function.Injective α :=
  (injective_iff_map_eq_zero α).2 fun x hx => oct_form_eq_zero (by rw [← h, hx, map_zero])

/-- The relation of a triality triple is invariant under cyclic permutations. -/
lemma Albert.IsTriality.cyc {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    IsTriality α₂ α₃ α₁ := by
  refine ⟨h.iso₂, h.iso₃, h.iso₁, fun y z => ?_⟩
  have h1 : star (α₂ y * α₃ z) = α₁ (star (y * z)) := by
    refine sub_eq_zero.1 (oct_form_eq_zero ?_)
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective (injective_of_iso h.iso₁)
      (star (α₂ y * α₃ z) - α₁ (star (y * z)))
    conv_lhs => enter [1, 2]; rw [← hx]
    rw [map_sub, h.iso₁, ← Oct.form_cyc, h.rel, Oct.star_star', h.iso₃, Oct.form_cyc, sub_self]
  rw [← h1, Oct.star_star']

/-- The matrices with only the entry `x₁`, `x₂` or `x₃`. -/
noncomputable def Albert.ent₁ : Oct ℝ →ₗ[ℝ] Albert := coordEquiv.symm.toLinearMap ∘ₗ
  .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inl ℝ _ _

@[inherit_doc Albert.ent₁]
noncomputable def Albert.ent₂ : Oct ℝ →ₗ[ℝ] Albert := coordEquiv.symm.toLinearMap ∘ₗ
  .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inl ℝ _ _

@[inherit_doc Albert.ent₁]
noncomputable def Albert.ent₃ : Oct ℝ →ₗ[ℝ] Albert := coordEquiv.symm.toLinearMap ∘ₗ
  .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _

lemma Albert.ent₁_apply (x : Oct ℝ) : ent₁ x = mk 0 0 0 x 0 0 := rfl
lemma Albert.ent₂_apply (x : Oct ℝ) : ent₂ x = mk 0 0 0 0 x 0 := rfl
lemma Albert.ent₃_apply (x : Oct ℝ) : ent₃ x = mk 0 0 0 0 0 x := rfl

lemma Albert.mk_split (α β γ : ℝ) (x₁ x₂ x₃ : Oct ℝ) :
    mk α β γ x₁ x₂ x₃ = dg ![α, β, γ] + ent₁ x₁ + ent₂ x₂ + ent₃ x₃ := by
  change _ = mk α β γ 0 0 0 + _ + _ + _
  simp only [ent₁_apply, ent₂_apply, ent₃_apply, mk_add, add_zero, zero_add]

/-- The eigenvectors of `diag(1, 2, 4)` for the eigenvalues `3`, `5/2` and `3/2` are the matrices
with one entry. -/
lemma Albert.eq_ent {X : Albert} : (dg ![1, 2, 4] ∘ⱼ X = (3 : ℝ) • X → ∃ x, X = ent₁ x) ∧
    (dg ![1, 2, 4] ∘ⱼ X = (5 / 2 : ℝ) • X → ∃ x, X = ent₂ x) ∧
      (dg ![1, 2, 4] ∘ⱼ X = (3 / 2 : ℝ) • X → ∃ x, X = ent₃ x) := by
  obtain ⟨⟨α, β, γ, x₁, x₂, x₃⟩, rfl⟩ := coordEquiv.symm.surjective X
  change (dg _ ∘ⱼ mk α β γ x₁ x₂ x₃ = _ • mk α β γ x₁ x₂ x₃ → _) ∧
    (dg _ ∘ⱼ mk α β γ x₁ x₂ x₃ = _ • mk α β γ x₁ x₂ x₃ → _) ∧
      (dg _ ∘ⱼ mk α β γ x₁ x₂ x₃ = _ • mk α β γ x₁ x₂ x₃ → _)
  have key : ∀ (s t : ℝ) (x : Oct ℝ), s ≠ t → s • x = t • x → x = 0 := fun s t x hst h => by
    rw [← sub_eq_zero, ← sub_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hst)
  have key' : ∀ s t x : ℝ, s ≠ t → s * x = t * x → x = 0 := fun s t x hst h => by
    rw [← sub_eq_zero, ← sub_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hst)
  rw [dg_mul, smul_mk, smul_mk, smul_mk]
  refine ⟨fun h => ⟨x₁, ?_⟩, fun h => ⟨x₂, ?_⟩, fun h => ⟨x₃, ?_⟩⟩ <;>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mk_injective h <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4 h5 h6 <;>
    change mk α β γ x₁ x₂ x₃ = mk _ _ _ _ _ _ <;>
    rw [key' _ _ _ (by norm_num) h1, key' _ _ _ (by norm_num) h2, key' _ _ _ (by norm_num) h3]
  · rw [key _ _ _ (by norm_num) h5, key _ _ _ (by norm_num) h6]; rfl
  · rw [key _ _ _ (by norm_num) h4, key _ _ _ (by norm_num) h6]; rfl
  · rw [key _ _ _ (by norm_num) h4, key _ _ _ (by norm_num) h5]; rfl

/-- The Peirce blocks `J₂₃`, `J₁₃`, `J₁₂` of the diagonal frame are the three off-diagonal slots.
The indices start at `0` here. -/
theorem Albert.blk_diagFrame : diagFrame.blk 1 2 = LinearMap.range ent₁ ∧
    diagFrame.blk 0 2 = LinearMap.range ent₂ ∧ diagFrame.blk 0 1 = LinearMap.range ent₃ := by
  refine ⟨le_antisymm (fun v hv => ?_) ?_, le_antisymm (fun v hv => ?_) ?_,
    le_antisymm (fun v hv => ?_) ?_⟩
  · obtain ⟨x, rfl⟩ := eq_ent.1 (by
      rw [← diagFrame_diag, diagFrame.diag_mul_blk (by decide) _ hv]; congr 1; simp; norm_num)
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine Frame.mem_blk.2 ⟨?_, ?_⟩ <;> change dg _ ∘ⱼ _ = _ <;>
      rw [ent₁_apply, dg_mul, smul_mk] <;> simp
  · obtain ⟨x, rfl⟩ := eq_ent.2.1 (by
      rw [← diagFrame_diag, diagFrame.diag_mul_blk (by decide) _ hv]; congr 1; simp; norm_num)
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine Frame.mem_blk.2 ⟨?_, ?_⟩ <;> change dg _ ∘ⱼ _ = _ <;>
      rw [ent₂_apply, dg_mul, smul_mk] <;> simp
  · obtain ⟨x, rfl⟩ := eq_ent.2.2 (by
      rw [← diagFrame_diag, diagFrame.diag_mul_blk (by decide) _ hv]; congr 1; simp; norm_num)
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine Frame.mem_blk.2 ⟨?_, ?_⟩ <;> change dg _ ∘ⱼ _ = _ <;>
      rw [ent₃_apply, dg_mul, smul_mk] <;> simp

/-- Corollary 9.22, the pointwise stabilizer of the diagonal frame in `Aut(H₃(𝕆))`: the
automorphisms that fix the diagonal matrix units are the maps that fix the diagonal and act on the
entries at the places `(2, 3)`, `(3, 1)`, `(1, 2)` by the members `α₁, α₂, α₃` of a triality
triple. -/
theorem Albert.stabilizer_iff (g : Albert ≃ₗ[ℝ] Albert) :
    (g ∈ autGroup Albert ∧ ∀ i, g (diagFrame.c i) = diagFrame.c i) ↔
      ∃ α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ, IsTriality α₁ α₂ α₃ ∧ ∀ α β γ x₁ x₂ x₃,
        g (mk α β γ x₁ x₂ x₃) = mk α β γ (α₁ x₁) (α₂ x₂) (α₃ x₃) := by
  constructor
  · rintro ⟨hg, hc⟩
    let g' : JAut Albert := ⟨g, hg⟩
    have hmul : ∀ X Y, g (X ∘ⱼ Y) = g X ∘ⱼ g Y := hg
    have hd : ∀ a, g (dg a) = dg a := fun a => by
      rw [← diagFrame_diag, Frame.diag_def, map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, hc]
    have hent : ∀ x, (∃ y, g (ent₁ x) = ent₁ y) ∧ (∃ y, g (ent₂ x) = ent₂ y) ∧
        ∃ y, g (ent₃ x) = ent₃ y := fun x => by
      refine ⟨eq_ent.1 ?_, eq_ent.2.1 ?_, eq_ent.2.2 ?_⟩ <;>
        rw [← hd, ← hmul, ← map_smul] <;>
        simp only [ent₁_apply, ent₂_apply, ent₃_apply, dg_mul, smul_mk, mul_zero, smul_zero] <;>
        congr 3 <;> simp <;> norm_num
    let pr₁ : Albert →ₗ[ℝ] Oct ℝ := .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ
      coordEquiv.toLinearMap
    let pr₂ : Albert →ₗ[ℝ] Oct ℝ := .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ
      .snd ℝ _ _ ∘ₗ coordEquiv.toLinearMap
    let pr₃ : Albert →ₗ[ℝ] Oct ℝ := .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ
      .snd ℝ _ _ ∘ₗ coordEquiv.toLinearMap
    let α₁ := pr₁ ∘ₗ g.toLinearMap ∘ₗ ent₁
    let α₂ := pr₂ ∘ₗ g.toLinearMap ∘ₗ ent₂
    let α₃ := pr₃ ∘ₗ g.toLinearMap ∘ₗ ent₃
    have h1 : ∀ x, g (ent₁ x) = ent₁ (α₁ x) := fun x => by
      obtain ⟨y, hy⟩ := (hent x).1
      change _ = ent₁ (pr₁ (g (ent₁ x)))
      rw [hy]
      have h : pr₁ (ent₁ y) = y :=
        congrArg (fun p : ℝ × ℝ × ℝ × Oct ℝ × Oct ℝ × Oct ℝ => p.2.2.2.1)
          (coordEquiv.apply_symm_apply (0, 0, 0, y, 0, 0))
      rw [h]
    have h2 : ∀ x, g (ent₂ x) = ent₂ (α₂ x) := fun x => by
      obtain ⟨y, hy⟩ := (hent x).2.1
      change _ = ent₂ (pr₂ (g (ent₂ x)))
      rw [hy]
      have h : pr₂ (ent₂ y) = y :=
        congrArg (fun p : ℝ × ℝ × ℝ × Oct ℝ × Oct ℝ × Oct ℝ => p.2.2.2.2.1)
          (coordEquiv.apply_symm_apply (0, 0, 0, 0, y, 0))
      rw [h]
    have h3 : ∀ x, g (ent₃ x) = ent₃ (α₃ x) := fun x => by
      obtain ⟨y, hy⟩ := (hent x).2.2
      change _ = ent₃ (pr₃ (g (ent₃ x)))
      rw [hy]
      have h : pr₃ (ent₃ y) = y :=
        congrArg (fun p : ℝ × ℝ × ℝ × Oct ℝ × Oct ℝ × Oct ℝ => p.2.2.2.2.2)
          (coordEquiv.apply_symm_apply (0, 0, 0, 0, 0, y))
      rw [h]
    have hin : ∀ X Y, ⟪g X, g Y⟫_ℝ = ⟪X, Y⟫_ℝ := g'.inner_map_map
    refine ⟨α₁, α₂, α₃, ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩,
      fun α β γ x₁ x₂ x₃ => ?_⟩
    · have := hin (ent₁ x) (ent₁ y)
      rw [h1, h1, ent₁_apply, ent₁_apply, ent₁_apply, ent₁_apply, inner_mk, inner_mk] at this
      simpa using this
    · have := hin (ent₂ x) (ent₂ y)
      rw [h2, h2, ent₂_apply, ent₂_apply, ent₂_apply, ent₂_apply, inner_mk, inner_mk] at this
      simpa using this
    · have := hin (ent₃ x) (ent₃ y)
      rw [h3, h3, ent₃_apply, ent₃_apply, ent₃_apply, ent₃_apply, inner_mk, inner_mk] at this
      simpa using this
    · have hp : ∀ x y, ent₁ x ∘ⱼ ent₂ y = ent₃ ((2⁻¹ : ℝ) • star (x * y)) := fun x y => by
        rw [ent₁_apply, ent₂_apply, jmul_mk, ent₃_apply]
        simp
      have h4 := hmul (ent₁ x) (ent₂ y)
      rw [hp, h1, h2, h3, hp] at h4
      obtain ⟨-, -, -, -, -, h5⟩ := mk_injective h4
      rw [map_smul] at h5
      have h6 := smul_right_injective (Oct ℝ) (by norm_num : (2⁻¹ : ℝ) ≠ 0) h5
      rw [h6, Oct.star_star']
    · rw [mk_split, map_add, map_add, map_add, hd, h1, h2, h3, ← mk_split]
  · rintro ⟨α₁, α₂, α₃, h, hg⟩
    refine ⟨fun X Y => ?_, fun i => ?_⟩
    · obtain ⟨⟨α, β, γ, x₁, x₂, x₃⟩, rfl⟩ := coordEquiv.symm.surjective X
      obtain ⟨⟨α', β', γ', y₁, y₂, y₃⟩, rfl⟩ := coordEquiv.symm.surjective Y
      change g (mk α β γ x₁ x₂ x₃ ∘ⱼ mk α' β' γ' y₁ y₂ y₃) =
        g (mk α β γ x₁ x₂ x₃) ∘ⱼ g (mk α' β' γ' y₁ y₂ y₃)
      rw [hg, hg, jmul_mk, hg, jmul_mk]
      simp only [h.iso₁, h.iso₂, h.iso₃, h.rel, h.cyc.rel, h.cyc.cyc.rel, Oct.star_star',
        map_smul, map_add]
    · change g (mk _ _ _ 0 0 0) = mk _ _ _ 0 0 0
      rw [hg, map_zero, map_zero, map_zero]

/-- Every triality triple comes from an automorphism of `H₃(𝕆)` that fixes the diagonal frame, and
from only one. So the stabilizer of the ordered diagonal frame is the group of the triality
triples. -/
theorem Albert.existsUnique_of_triality {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    ∃! g : JAut Albert, ∀ α β γ x₁ x₂ x₃,
      g.1 (mk α β γ x₁ x₂ x₃) = mk α β γ (α₁ x₁) (α₂ x₂) (α₃ x₃) := by
  have hco : ∀ α β γ x₁ x₂ x₃, coordEquiv (mk α β γ x₁ x₂ x₃) = (α, β, γ, x₁, x₂, x₃) :=
    fun α β γ x₁ x₂ x₃ => coordEquiv.apply_symm_apply (α, β, γ, x₁, x₂, x₃)
  let F : ℝ × ℝ × ℝ × Oct ℝ × Oct ℝ × Oct ℝ → Albert := fun p =>
    mk p.1 p.2.1 p.2.2.1 (α₁ p.2.2.2.1) (α₂ p.2.2.2.2.1) (α₃ p.2.2.2.2.2)
  let f : Albert → Albert := fun X => F (coordEquiv X)
  have hf : ∀ α β γ x₁ x₂ x₃, f (mk α β γ x₁ x₂ x₃) = mk α β γ (α₁ x₁) (α₂ x₂) (α₃ x₃) :=
    fun α β γ x₁ x₂ x₃ => congrArg F (hco α β γ x₁ x₂ x₃)
  clear_value f
  obtain ⟨g, hg⟩ : ∃ g : Albert ≃ₗ[ℝ] Albert, ∀ α β γ x₁ x₂ x₃,
      g (mk α β γ x₁ x₂ x₃) = mk α β γ (α₁ x₁) (α₂ x₂) (α₃ x₃) := by
    let T : Albert →ₗ[ℝ] Albert :=
      { toFun := f
        map_add' := fun X Y => by
          rw [eta X, eta Y, mk_add, hf, hf, hf, mk_add, map_add, map_add, map_add]
        map_smul' := fun t X => by
          rw [eta X, smul_mk, hf, hf, map_smul, map_smul, map_smul, RingHom.id_apply, smul_mk] }
    have hT : Function.Injective T := fun X Y h' => by
      change f X = f Y at h'
      rw [eta X, eta Y, hf, hf] at h'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mk_injective h'
      rw [eta X, eta Y, h1, h2, h3, injective_of_iso h.iso₁ h4, injective_of_iso h.iso₂ h5,
        injective_of_iso h.iso₃ h6]
    exact ⟨LinearEquiv.ofInjectiveEndo T hT, hf⟩
  refine ⟨⟨g, ((stabilizer_iff g).2 ⟨α₁, α₂, α₃, h, hg⟩).1⟩, hg, fun g' hg' => ?_⟩
  refine Subtype.ext (LinearEquiv.ext fun X => ?_)
  rw [eta X]
  exact (hg' ..).trans (hg ..).symm

end GibbsChart
