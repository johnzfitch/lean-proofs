/-
"Softmax Beyond the Simplex", Section 2: the Peirce decomposition for one idempotent `c`. The
operator `L c` has eigenvalues in `{0, 1/2, 1}`, and the products of its eigenspaces obey the Peirce
rules. All rules are instances of the linearized Jordan identity.
-/
import GibbsChart.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace GibbsChart

open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]

/-- The Peirce space `V_k(c) = {v | c ∘ v = k v}`. -/
def V (k : ℝ) (c : J) : Submodule ℝ J := Module.End.eigenspace (L c) k

lemma mem_V {k : ℝ} {c v : J} : v ∈ V k c ↔ c ∘ⱼ v = k • v := Module.End.mem_eigenspace_iff

lemma mem_V_one {c v : J} : v ∈ V 1 c ↔ c ∘ⱼ v = v := by rw [mem_V, one_smul]

lemma mem_V_zero {c v : J} : v ∈ V 0 c ↔ c ∘ⱼ v = 0 := by rw [mem_V, zero_smul]

/-- For an idempotent, `2 L_c³ - 3 L_c² + L_c = 0`. -/
lemma IsIdem.cubic {c : J} (h : IsIdem c) (w : J) :
    (2 : ℝ) • (c ∘ⱼ (c ∘ⱼ (c ∘ⱼ w))) = (3 : ℝ) • (c ∘ⱼ (c ∘ⱼ w)) - c ∘ⱼ w := by
  have h : c ∘ⱼ c = c := h
  have h1 := jlin c c w c
  rw [h, h, jcomm w c, jcomm (c ∘ⱼ w) c] at h1
  linear_combination (norm := module) -h1

section
variable {c : J} (hc : IsIdem c)
include hc

/-- The three Peirce components add up to the vector. -/
lemma IsIdem.decomp (v : J) :
    ∃ v₁ ∈ V 1 c, ∃ v₂ ∈ V (1 / 2) c, ∃ v₀ ∈ V 0 c, v = v₁ + v₂ + v₀ := by
  have h := hc.cubic v
  refine ⟨(2 : ℝ) • (c ∘ⱼ (c ∘ⱼ v)) - c ∘ⱼ v, mem_V.2 ?_, (4 : ℝ) • (c ∘ⱼ v) -
    (4 : ℝ) • (c ∘ⱼ (c ∘ⱼ v)), mem_V.2 ?_, v - (3 : ℝ) • (c ∘ⱼ v) +
    (2 : ℝ) • (c ∘ⱼ (c ∘ⱼ v)), mem_V.2 ?_, by module⟩
  · simp only [map_sub, map_smul]
    linear_combination (norm := module) h
  · simp only [map_sub, map_smul]
    linear_combination (norm := module) (-2 : ℝ) • h
  · simp only [map_sub, map_add, map_smul]
    linear_combination (norm := module) h

lemma IsIdem.commute_of_mem {a : J} (ha : a ∈ V 1 c ∨ a ∈ V 0 c) : Commute (L c) (L a) := by
  refine commute_of_idem hc ?_
  rcases ha with ha | ha
  · rw [mem_V_one] at ha; rw [ha, ha]
  · rw [mem_V_zero] at ha; rw [ha, map_zero]

lemma IsIdem.mul_mem {a v : J} {k : ℝ} (ha : a ∈ V 1 c ∨ a ∈ V 0 c) (hv : v ∈ V k c) :
    a ∘ⱼ v ∈ V k c := by
  have h := LinearMap.congr_fun (hc.commute_of_mem ha).eq v
  simp only [Module.End.mul_apply] at h
  rw [mem_V, h, mem_V.1 hv, map_smul]

/-- `V₁(c) ∘ V₀(c) = 0`. -/
lemma IsIdem.one_mul_zero {a b : J} (ha : a ∈ V 1 c) (hb : b ∈ V 0 c) : a ∘ⱼ b = 0 := by
  have h1 := mem_V_zero.1 (hc.mul_mem (.inl ha) hb)
  have h2 := mem_V_one.1 (hc.mul_mem (.inr hb) ha)
  rw [jcomm b a, h1] at h2
  exact h2.symm

/-- `V_{1/2}(c) ∘ V_{1/2}(c) ⊆ V₁(c) + V₀(c)`. -/
lemma IsIdem.half_mul_half {a b : J} (ha : a ∈ V (1 / 2) c) (hb : b ∈ V (1 / 2) c) :
    c ∘ⱼ (c ∘ⱼ (a ∘ⱼ b)) = c ∘ⱼ (a ∘ⱼ b) := by
  have hc : c ∘ⱼ c = c := hc
  rw [mem_V] at ha hb
  have h := jlin c a b c
  rw [hc, jcomm b c, jcomm a c, ha, hb] at h
  simp only [map_smul, LinearMap.smul_apply] at h
  rw [jcomm a c, jcomm b c, ha, hb, map_smul, map_smul, jcomm b a, jcomm (a ∘ⱼ b) c] at h
  linear_combination (norm := module) -h

/-- `⟨c ∘ v, v⟩ ≥ 0` for an idempotent `c`. -/
lemma IsIdem.inner_mul_self_nonneg (v : J) : 0 ≤ ⟪c ∘ⱼ v, v⟫_ℝ := by
  have h := hc.cubic v
  have h2 := congrArg (fun w => ⟪w, v⟫_ℝ) h
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h2
  have e1 : ⟪c ∘ⱼ (c ∘ⱼ v), v⟫_ℝ = ⟪c ∘ⱼ v, c ∘ⱼ v⟫_ℝ := inner_L _ _ _
  have e2 : ⟪c ∘ⱼ (c ∘ⱼ (c ∘ⱼ v)), v⟫_ℝ = ⟪c ∘ⱼ (c ∘ⱼ v), c ∘ⱼ v⟫_ℝ := inner_L _ _ _
  have h3 := real_inner_self_nonneg (x := c ∘ⱼ v - c ∘ⱼ (c ∘ⱼ v))
  have h5 := congrArg (fun w => ⟪w, c ∘ⱼ v⟫_ℝ) h
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h5
  have e3 : ⟪c ∘ⱼ (c ∘ⱼ (c ∘ⱼ v)), c ∘ⱼ v⟫_ℝ = ⟪c ∘ⱼ (c ∘ⱼ v), c ∘ⱼ (c ∘ⱼ v)⟫_ℝ := inner_L _ _ _
  simp only [inner_sub_left, inner_sub_right] at h3
  rw [real_inner_comm (c ∘ⱼ (c ∘ⱼ v)) (c ∘ⱼ v)] at h3
  rw [e1, e2] at h2
  rw [e3] at h5
  linarith [real_inner_self_nonneg (x := c ∘ⱼ v)]

lemma IsIdem.inner_mul_self_eq_zero {v : J} (h : ⟪c ∘ⱼ v, v⟫_ℝ = 0) : c ∘ⱼ v = 0 := by
  obtain ⟨v₁, h₁, v₂, h₂, v₀, h₀, rfl⟩ := hc.decomp v
  have o1 : ⟪v₁, v₂⟫_ℝ = 0 := by
    have := inner_L c v₁ v₂
    rw [mem_V.1 h₁, mem_V.1 h₂, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this
    linarith
  have o2 : ⟪v₁, v₀⟫_ℝ = 0 := by
    have := inner_L c v₁ v₀
    rw [mem_V.1 h₁, mem_V.1 h₀, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this
    linarith
  have o3 : ⟪v₂, v₀⟫_ℝ = 0 := by
    have := inner_L c v₂ v₀
    rw [mem_V.1 h₂, mem_V.1 h₀, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this
    linarith
  have e : c ∘ⱼ (v₁ + v₂ + v₀) = v₁ + (1 / 2 : ℝ) • v₂ := by
    rw [map_add, map_add, mem_V.1 h₁, mem_V.1 h₂, mem_V.1 h₀]; module
  rw [e] at h ⊢
  simp only [inner_add_left, inner_add_right, inner_smul_left, RCLike.conj_to_real, o1, o2, o3,
    real_inner_comm v₁ v₂, real_inner_self_eq_norm_sq] at h
  have n1 : ‖v₁‖ = 0 := by nlinarith [sq_nonneg ‖v₁‖, sq_nonneg ‖v₂‖]
  have n2 : ‖v₂‖ = 0 := by nlinarith [sq_nonneg ‖v₁‖, sq_nonneg ‖v₂‖]
  rw [norm_eq_zero.1 n1, norm_eq_zero.1 n2]; simp

omit hc in
/-- Peirce spaces for different eigenvalues are orthogonal. -/
lemma V_orth {k l : ℝ} (hkl : k ≠ l) {a b : J} (ha : a ∈ V k c) (hb : b ∈ V l c) :
    ⟪a, b⟫_ℝ = 0 := by
  have := inner_L c a b
  rw [mem_V.1 ha, mem_V.1 hb, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this
  have h : (k - l) * ⟪a, b⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hkl)

end

/-! ### Orthogonal idempotents -/

lemma IsIdem.mul_of_orth {a b : J} (hb : IsIdem b) (h : a ∘ⱼ b = 0) {v : J}
    (hv : b ∘ⱼ v = v) : a ∘ⱼ v = 0 := by
  rw [jcomm]
  exact hb.one_mul_zero (mem_V_one.2 hv) (mem_V_zero.2 (by rw [jcomm, h]))

/-- If `a`, `b` are orthogonal idempotents then `V₁(a) ∘ V₁(b) = 0`. -/
lemma IsIdem.mul_eq_zero {a b x y : J} (ha : IsIdem a) (hb : IsIdem b) (h : a ∘ⱼ b = 0)
    (hx : a ∘ⱼ x = x) (hy : b ∘ⱼ y = y) : x ∘ⱼ y = 0 :=
  ha.one_mul_zero (mem_V_one.2 hx) (mem_V_zero.2 (hb.mul_of_orth h hy))

lemma IsIdem.commute_of_orth {a b : J} (ha : IsIdem a) (h : a ∘ⱼ b = 0) :
    Commute (L a) (L b) := ha.commute_of_mem (.inr (mem_V_zero.2 h))

lemma IsIdem.inner_eq_zero {a b : J} (h : a ∘ⱼ b = 0) : ⟪a, b⟫_ℝ = 0 := by
  rw [inner_eq_tr, h, tr_zero]

end GibbsChart
