/-
"Softmax Beyond the Simplex": the automorphism group `Aut(J)`. An automorphism maps frames to
frames, so it preserves the trace, the trace form, the cone and the spectral calculus, and
`g P(a) g⁻¹ = P(g a)`.
-/
import GibbsChart.Cone
import GibbsChart.FramePeirce

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
variable {ι : Type*} [Fintype ι]

variable (J) in
/-- The group `Aut(J)` of Jordan automorphisms, as a subgroup of the linear automorphisms. -/
def autGroup : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x y, g (x ∘ⱼ y) = g x ∘ⱼ g y}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g h} hg hh x y => by
    change g (h (x ∘ⱼ y)) = g (h x) ∘ⱼ g (h y)
    rw [hh x y, hg]
  inv_mem' := fun {g} hg x y => by
    apply g.injective
    rw [hg]
    change g (g.symm _) = g (g.symm x) ∘ⱼ g (g.symm y)
    simp

variable (J) in
/-- The type of Jordan automorphisms, `Aut(J)`. The map of `g : JAut J` is `g.1`. -/
abbrev JAut : Type _ := autGroup J

lemma mem_autGroup {g : J ≃ₗ[ℝ] J} : g ∈ autGroup J ↔ ∀ x y, g (x ∘ⱼ y) = g x ∘ⱼ g y := Iff.rfl

section

lemma JAut.map_mul (g : JAut J) (x y : J) : g.1 (x ∘ⱼ y) = g.1 x ∘ⱼ g.1 y := g.2 x y

@[simp] lemma JAut.coe_inv_apply (g : JAut J) (x : J) : (g⁻¹).1 (g.1 x) = x :=
  g.1.symm_apply_apply x

@[simp] lemma JAut.coe_apply_inv (g : JAut J) (x : J) : g.1 ((g⁻¹).1 x) = x :=
  g.1.apply_symm_apply x

@[simp] lemma JAut.coe_mul_apply (g h : JAut J) (x : J) : (g * h).1 x = g.1 (h.1 x) := rfl

@[simp] lemma JAut.coe_one_apply (x : J) : (1 : JAut J).1 x = x := rfl

@[simp] lemma JAut.map_e (g : JAut J) : g.1 e = e := by
  have h := g.map_mul (g⁻¹.1 e) e
  rw [jmul_e, coe_apply_inv, e_jmul] at h
  exact h.symm

lemma JAut.map_idem (g : JAut J) {c : J} (h : IsIdem c) : IsIdem (g.1 c) := by
  have h : c ∘ⱼ c = c := h
  rw [IsIdem, ← map_mul, h]

lemma JAut.map_prim (g : JAut J) {c : J} (h : IsPrim c) : IsPrim (g.1 c) := by
  refine ⟨g.map_idem h.idem, fun h0 => h.ne_zero (by simpa using h0), fun a b ha hb hab hs => ?_⟩
  have h1 := h.indec (g⁻¹.1 a) (g⁻¹.1 b) (g⁻¹.map_idem ha) (g⁻¹.map_idem hb)
    (by rw [← map_mul, hab, map_zero]) (by rw [← map_add, hs, coe_inv_apply])
  simpa using h1

/-- `g P(a) x = P(g a) g x`. -/
lemma JAut.map_P (g : JAut J) (a x : J) : g.1 (P a x) = P (g.1 a) (g.1 x) := by
  simp only [P_apply, map_sub, map_smul, map_mul]

lemma JAut.map_jev (g : JAut J) (x : J) (n : ℕ) : g.1 (jpow x n) = jpow (g.1 x) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [jpow_succ, map_mul, ih, jpow_succ]

lemma JAut.map_mem_cone (g : JAut J) {x : J} (h : x ∈ cone J) : g.1 x ∈ cone J := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨g.1 y, g.map_mul y y⟩

lemma JAut.map_mem_cone_iff (g : JAut J) {x : J} : g.1 x ∈ cone J ↔ x ∈ cone J :=
  ⟨fun h => by simpa using g⁻¹.map_mem_cone h, g.map_mem_cone⟩

end

/-- The image of a frame under an automorphism. -/
def Frame.map (F : Frame J ι) (g : JAut J) : Frame J ι where
  c i := g.1 (F.c i)
  prim i := g.map_prim (F.prim i)
  orth i j h := by rw [← g.map_mul, F.orth i j h, map_zero]
  sum_eq := by rw [← map_sum, F.sum_eq, g.map_e]

@[simp] lemma Frame.map_c (F : Frame J ι) (g : JAut J) (i : ι) : (F.map g).c i = g.1 (F.c i) := rfl

lemma Frame.map_diag (F : Frame J ι) (g : JAut J) (a : ι → ℝ) :
    (F.map g).diag a = g.1 (F.diag a) := by
  simp [Frame.diag]

lemma Frame.map_blk (F : Frame J ι) (g : JAut J) {i j : ι} {v : J} :
    g.1 v ∈ (F.map g).blk i j ↔ v ∈ F.blk i j := by
  simp only [Frame.mem_blk, Frame.map_c, ← JAut.map_mul, ← map_smul, g.1.injective.eq_iff]

section

variable [FiniteDimensional ℝ J]

lemma JAut.map_jfun (g : JAut J) (f : ℝ → ℝ) (x : J) : g.1 (jfun f x) = jfun f (g.1 x) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jfun_diag, ← F.map_diag, ← F.map_diag, jfun_diag]

variable [TraceForm J]

lemma JAut.spec_map (g : JAut J) (x : J) : spec (g.1 x) = spec x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.map_diag, spec_diag, spec_diag]

@[simp] lemma JAut.tr_map (g : JAut J) (x : J) : tr (g.1 x) = tr x := by
  rw [tr_eq_sum, g.spec_map, tr_eq_sum]

/-- Automorphisms are orthogonal for the trace form. -/
lemma JAut.inner_map_map (g : JAut J) (x y : J) : ⟪g.1 x, g.1 y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_eq_tr, ← g.map_mul, tr_map, ← inner_eq_tr]

lemma JAut.inner_map_left (g : JAut J) (x y : J) : ⟪g.1 x, y⟫_ℝ = ⟪x, g⁻¹.1 y⟫_ℝ := by
  rw [← inner_map_map g x, coe_apply_inv]

lemma JAut.norm_map (g : JAut J) (x : J) : ‖g.1 x‖ = ‖x‖ := by
  have := g.inner_map_map x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma JAut.map_mem_ocone (g : JAut J) {x : J} (h : x ∈ ocone J) : g.1 x ∈ ocone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.map_diag, Frame.diag_mem_ocone]
  exact F.diag_mem_ocone.1 h

lemma JAut.map_mem_ocone_iff (g : JAut J) {x : J} : g.1 x ∈ ocone J ↔ x ∈ ocone J :=
  ⟨fun h => by simpa using g⁻¹.map_mem_ocone h, g.map_mem_ocone⟩

end

end GibbsChart
