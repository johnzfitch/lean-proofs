/-
"Every Context Casts a Shadow", Proposition 8.3: the null baseline of the closure test.

For matrices `R_S`, `R_T` with independent centred Gaussian entries the closure residual
`η = ‖(I - Π)[R_S, R_T]‖ / ‖[R_S, R_T]‖` tends to `1/√2` in probability as the size `d` grows. The
proof is that of the paper with the error terms: after normalization the four matrices `R_S`,
`R_T`, `R_S R_T`, `R_T R_S` are orthonormal in the Frobenius inner product up to `δ`, outside an
event of probability `O(1/(δ² d))`, and for four such vectors `η² = 1/2 + O(δ)`. Only the mean, the
variance and the fourth moment of the entries are used.
-/
import ContextShadow.NullEvents
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw

namespace ContextShadow

open MeasureTheory Finset Matrix

/-! ### Four nearly orthonormal vectors -/

section vectors

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bound for the coefficients in `residual_close`, as a statement about numbers. -/
lemma small_projection {x y z aa bb pp ab ap bp ar br pr U δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10)
    (ha : |aa - 1| ≤ δ) (hb : |bb - 1| ≤ δ) (hp : |pp - 1| ≤ δ) (hab : |ab| ≤ δ) (hap : |ap| ≤ δ)
    (hbp : |bp| ≤ δ) (har : |ar| ≤ δ) (hbr : |br| ≤ δ) (hpr : |pr| ≤ δ)
    (h4 : U = x * ar + y * br + z * pr)
    (h5 : U = x ^ 2 * aa + y ^ 2 * bb + z ^ 2 * pp + 2 * (x * y * ab + x * z * ap + y * z * bp)) :
    U ≤ δ := by
  have k1 : ∀ s t : ℝ, |t| ≤ δ → s * t ≤ δ * (2 * s ^ 2 + 1 / 8) := fun s t ht => by
    calc s * t ≤ |s| * |t| := (le_abs_self _).trans (abs_mul s t).le
      _ ≤ |s| * δ := by gcongr
      _ ≤ δ * (2 * s ^ 2 + 1 / 8) := by
          rw [mul_comm, ← sq_abs s]
          gcongr
          nlinarith [sq_nonneg (|s| - 1 / 4)]
  have k2 : ∀ s s' t : ℝ, |t| ≤ δ → -(δ * (s ^ 2 + s' ^ 2)) ≤ 2 * (s * s' * t) :=
    fun s s' t ht => by
      have k3 : |s * s' * t| ≤ |s| * |s'| * δ := by
        rw [abs_mul, abs_mul]; gcongr
      have k4 : 2 * (|s| * |s'|) ≤ s ^ 2 + s' ^ 2 := by
        nlinarith [sq_nonneg (|s| - |s'|), sq_abs s, sq_abs s']
      nlinarith [(abs_le.1 k3).1]
  have k3 : ∀ s t : ℝ, |t - 1| ≤ δ → (1 - δ) * s ^ 2 ≤ s ^ 2 * t := fun s t ht => by
    nlinarith [(abs_le.1 ht).1, sq_nonneg s]
  have e1 := k1 x _ har
  have e2 := k1 y _ hbr
  have e3 := k1 z _ hpr
  have e4 := k2 x y _ hab
  have e5 := k2 x z _ hap
  have e6 := k2 y z _ hbp
  have e7 := k3 x _ ha
  have e8 := k3 y _ hb
  have e9 := k3 z _ hp
  set S := x ^ 2 + y ^ 2 + z ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have f1 : U ≤ δ * (2 * S + 3 / 8) := by rw [h4, hS]; linarith
  have f2 : (1 - 3 * δ) * S ≤ U := by rw [h5, hS]; linarith
  nlinarith [mul_nonneg hδ0 hS0]

/-- If `2A² - D²` is small, `A / D` is close to `1/√2`. -/
lemma ratio_close {A D δ : ℝ} (hD0 : 0 < D) (hD2 : 1 ≤ D ^ 2) (h13 : |2 * A ^ 2 - D ^ 2| ≤ 8 * δ)
    (hA : 0 ≤ A) : |A / D - 1 / √2| ≤ 6 * δ := by
  set s : ℝ := 1 / √2 with hs
  have hs2 : s ^ 2 = 1 / 2 := by rw [hs, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < s := by positivity
  have hs1 : 2 / 3 ≤ s := by nlinarith
  have ht0 : 0 ≤ A / D := by positivity
  have h11 : |(A / D) ^ 2 - s ^ 2| ≤ 4 * δ := by
    have h12 : (A / D) ^ 2 - s ^ 2 = (2 * A ^ 2 - D ^ 2) / (2 * D ^ 2) := by
      rw [hs2]; field_simp
    rw [h12, abs_div, abs_of_pos (by positivity : 0 < 2 * D ^ 2), div_le_iff₀ (by positivity)]
    have hδ : 0 ≤ δ := by linarith [(abs_nonneg _).trans h13]
    have h14 : δ * 1 ≤ δ * D ^ 2 := by gcongr
    linarith
  have h14 : |A / D - s| * s ≤ 4 * δ := by
    refine le_trans ?_ h11
    rw [sq_sub_sq, abs_mul, mul_comm]
    gcongr
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h15 : |A / D - s| * (2 / 3) ≤ |A / D - s| * s := by gcongr
  linarith

/-- If `a`, `b`, `p`, `r` are orthonormal up to `δ`, the relative distance of `p - r` from
`span {a, b, p}` is `1/√2` up to `6δ`. -/
theorem residual_close {a b p r : E} {δ : ℝ} (hδ : δ ≤ 1 / 10) (ha : |⟪a, a⟫ - 1| ≤ δ)
    (hb : |⟪b, b⟫ - 1| ≤ δ) (hp : |⟪p, p⟫ - 1| ≤ δ) (hr : |⟪r, r⟫ - 1| ≤ δ) (hab : |⟪a, b⟫| ≤ δ)
    (hap : |⟪a, p⟫| ≤ δ) (hbp : |⟪b, p⟫| ≤ δ) (har : |⟪a, r⟫| ≤ δ) (hbr : |⟪b, r⟫| ≤ δ)
    (hpr : |⟪p, r⟫| ≤ δ) :
    |‖(p - r) - (Submodule.span ℝ {a, b, p}).starProjection (p - r)‖ / ‖p - r‖ - 1 / √2| ≤
      6 * δ := by
  set V := Submodule.span ℝ {a, b, p} with hV
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans ha
  have hpV : p ∈ V := Submodule.subset_span (by simp)
  set u := V.starProjection r with hu
  have h1 : (p - r) - V.starProjection (p - r) = -(r - u) := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.2 hpV]; abel
  have huV : u ∈ V := V.starProjection_apply_mem r
  have h2 : ⟪r - u, u⟫ = 0 := V.starProjection_inner_eq_zero r u huV
  have h3 : ⟪r, u⟫ = ⟪u, u⟫ := by rw [inner_sub_left] at h2; linarith
  -- the projection of `r` is small
  obtain ⟨x, y, z, hxyz⟩ := Submodule.mem_span_triple.1 huV
  have h4 : ⟪r, u⟫ = x * ⟪a, r⟫ + y * ⟪b, r⟫ + z * ⟪p, r⟫ := by
    rw [← hxyz]
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm r a, real_inner_comm r b, real_inner_comm r p]
  have h5 : ⟪u, u⟫ = x ^ 2 * ⟪a, a⟫ + y ^ 2 * ⟪b, b⟫ + z ^ 2 * ⟪p, p⟫ +
      2 * (x * y * ⟪a, b⟫ + x * z * ⟪a, p⟫ + y * z * ⟪b, p⟫) := by
    rw [← hxyz]
    simp only [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left]
    rw [real_inner_comm a b, real_inner_comm a p, real_inner_comm b p]
    ring
  set U := ⟪u, u⟫ with hU
  have hU0 : 0 ≤ U := real_inner_self_nonneg
  have h6 : U ≤ δ := by
    exact small_projection hδ0 hδ ha hb hp hab hap hbp har hbr hpr (h3.symm.trans h4) h5
  have h7 : ⟪r - u, r - u⟫ = ⟪r, r⟫ - U := by
    rw [inner_sub_right, h2, sub_zero, inner_sub_left, real_inner_comm r u, h3]
  have h8 : ⟪p - r, p - r⟫ = ⟪p, p⟫ + ⟪r, r⟫ - 2 * ⟪p, r⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm p r]; ring
  rw [h1, norm_neg]
  set A := ‖r - u‖ with hA
  set D := ‖p - r‖ with hD
  have h9 : A ^ 2 = ⟪r, r⟫ - U := by rw [hA, ← real_inner_self_eq_norm_sq, h7]
  have h10 : D ^ 2 = ⟪p, p⟫ + ⟪r, r⟫ - 2 * ⟪p, r⟫ := by
    rw [hD, ← real_inner_self_eq_norm_sq, h8]
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨q1, q2⟩ := abs_le.1 hpr
  have hD2 : 1 ≤ D ^ 2 := by rw [h10]; linarith
  have hD0 : 0 < D := by
    rcases (norm_nonneg (p - r)).eq_or_lt with h | h
    · rw [hD, ← h] at hD2; norm_num at hD2
    · exact h
  refine ratio_close hD0 ?_ ?_ (norm_nonneg _)
  · rw [h10]; linarith
  · rw [h9, h10, abs_le]; constructor <;> linarith

end vectors

/-! ### The closure residual -/

section residual

open scoped RealInnerProductSpace

lemma span_scaled {E : Type*} [AddCommGroup E] [Module ℝ E] (a b p : E) {s t m α κ : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hm : m ≠ 0) (hα : α ≠ 0) (hκ : κ ≠ 0) :
    Submodule.span ℝ {s • a, t • b, s • a + t • b + m • p} =
      Submodule.span ℝ {α • a, α • b, κ • p} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Submodule.mem_span_triple]
    · exact ⟨s / α, 0, 0, by match_scalars <;> field_simp <;> ring⟩
    · exact ⟨0, t / α, 0, by match_scalars <;> field_simp <;> ring⟩
    · exact ⟨s / α, t / α, m / κ, by match_scalars <;> field_simp⟩
  · rw [Submodule.span_le]
    rintro v (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Submodule.mem_span_triple]
    · exact ⟨α / s, 0, 0, by match_scalars <;> field_simp <;> ring⟩
    · exact ⟨0, α / t, 0, by match_scalars <;> field_simp <;> ring⟩
    · exact ⟨-(κ / m), -(κ / m), κ / m, by match_scalars <;> field_simp <;> ring⟩

lemma rel_dist_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V W : Submodule ℝ E} [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : V = W)
    {c c' : E} {m : ℝ} (hm : m ≠ 0) (hc : c' = m • c) :
    ‖c - V.starProjection c‖ / ‖c‖ = ‖c' - W.starProjection c'‖ / ‖c'‖ := by
  subst h
  rw [hc, map_smul, ← smul_sub, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 hm)]

variable {d : ℕ}

/-- A matrix as a vector of the Euclidean space of its entries. The norm is the Frobenius norm. -/
noncomputable def fro : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inner_fro (A B : Matrix (Fin d) (Fin d) ℝ) : ⟪fro A, fro B⟫ = fip A B := by
  rw [PiLp.inner_apply, fip, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

lemma fro_injective : Function.Injective (fro (d := d)) := fun A B h => by
  ext i j
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d × Fin d) => v (i, j)) h

/-- **The closure residual, equation (34).**
`η = ‖(I - Π)[R_S, R_T]‖ / ‖[R_S, R_T]‖` in the Frobenius norm, where `Π` is the orthogonal
projection onto `span {R_S, R_T, R_ST}`. -/
noncomputable def closureResidual (RS RT RST : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let c := fro (RS * RT - RT * RS)
  ‖c - (Submodule.span ℝ {fro RS, fro RT, fro RST}).starProjection c‖ / ‖c‖

/-- **Proposition 8.3, exact structure.** If `[R_S, R_T] ∈ span {R_S, R_T, R_ST}`, then `η = 0`. -/
theorem closureResidual_eq_zero {RS RT RST : Matrix (Fin d) (Fin d) ℝ}
    (h : RS * RT - RT * RS ∈ Submodule.span ℝ {RS, RT, RST}) : closureResidual RS RT RST = 0 := by
  have h1 : fro (RS * RT - RT * RS) ∈ Submodule.span ℝ {fro RS, fro RT, fro RST} := by
    have h2 := Submodule.mem_map_of_mem (f := fro) h
    rwa [Submodule.map_span, Set.image_insert_eq, Set.image_pair] at h2
  rw [closureResidual, Submodule.starProjection_eq_self_iff.2 h1, sub_self, norm_zero, zero_div]

/-- Conversely, if `[R_S, R_T] ≠ 0` and `η = 0`, then `[R_S, R_T] ∈ span {R_S, R_T, R_ST}`. -/
theorem mem_span_of_closureResidual_eq_zero {RS RT RST : Matrix (Fin d) (Fin d) ℝ}
    (h0 : RS * RT - RT * RS ≠ 0) (h : closureResidual RS RT RST = 0) :
    RS * RT - RT * RS ∈ Submodule.span ℝ {RS, RT, RST} := by
  have h1 : fro (RS * RT - RT * RS) ≠ 0 := fun h2 => h0 (fro_injective (by rw [h2, map_zero]))
  rw [closureResidual, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 h1), norm_eq_zero,
    sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff] at h
  have h2 : fro (RS * RT - RT * RS) ∈ (Submodule.span ℝ {RS, RT, RST}).map fro := by
    rwa [Submodule.map_span, Set.image_insert_eq, Set.image_pair]
  obtain ⟨B, hB, hB'⟩ := h2
  exact fro_injective hB' ▸ hB

/-- The residual with `R_ST = P_S P_T - I` in terms of normalized vectors. -/
lemma closureResidual_eq (A B : Matrix (Fin d) (Fin d) ℝ) {s t α κ : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hα : α ≠ 0) (hκ : κ ≠ 0) :
    closureResidual (s • A) (t • B) ((1 + s • A) * (1 + t • B) - 1) =
      ‖(κ • fro (A * B) - κ • fro (B * A)) - (Submodule.span ℝ {α • fro A, α • fro B,
        κ • fro (A * B)}).starProjection (κ • fro (A * B) - κ • fro (B * A))‖ /
          ‖κ • fro (A * B) - κ • fro (B * A)‖ := by
  have h1 : Submodule.span ℝ {fro (s • A), fro (t • B), fro ((1 + s • A) * (1 + t • B) - 1)} =
      Submodule.span ℝ {α • fro A, α • fro B, κ • fro (A * B)} := by
    have h2 : (1 + s • A) * (1 + t • B) - 1 = s • A + t • B + (s * t) • (A * B) := by
      rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm]
      abel
    rw [h2, map_add, map_add, map_smul, map_smul, map_smul]
    exact span_scaled _ _ _ hs ht (mul_ne_zero hs ht) hα hκ
  refine rel_dist_scaled h1 (m := κ * (s * t)⁻¹)
    (mul_ne_zero hκ (inv_ne_zero (mul_ne_zero hs ht))) ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm t s, ← smul_sub (s * t),
    map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hs ht), mul_one, map_sub, smul_sub]

end residual

/-! ### The null baseline -/

section baseline

open ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

variable {ν : Measure ℝ} {d : ℕ}

/-- Outside the bad events the residual is close to `1/√2`. -/
lemma residual_good (hd : 0 < d) {δ : ℝ} (hδ : δ ≤ 1 / 20) {A B : Matrix (Fin d) (Fin d) ℝ}
    (h1 : |fip A A - (d : ℝ) ^ 2| < δ * (d : ℝ) ^ 2)
    (h2 : |fip B B - (d : ℝ) ^ 2| < δ * (d : ℝ) ^ 2)
    (h3 : |fip (A * B) (A * B) - d * fip A A| < δ * (d : ℝ) ^ 3)
    (h4 : |fip (B * A) (B * A) - d * fip B B| < δ * (d : ℝ) ^ 3)
    (h5 : |fip (A * B) (B * A) - trace A ^ 2| < δ * (d : ℝ) ^ 3) (h6 : |trace A| < δ * d)
    (h7 : |fip A B| < δ * (d : ℝ) ^ 2) (h8 : |fip A (A * B)| < δ * ((d : ℝ) ^ 2 * √d))
    (h9 : |fip A (B * A)| < δ * ((d : ℝ) ^ 2 * √d))
    (h10 : |fip B (B * A)| < δ * ((d : ℝ) ^ 2 * √d))
    (h11 : |fip B (A * B)| < δ * ((d : ℝ) ^ 2 * √d)) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    |closureResidual (s • A) (t • B) ((1 + s • A) * (1 + t • B) - 1) - 1 / √2| ≤ 12 * δ := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set r := √(d : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hd0
  have hr2 : r ^ 2 = d := Real.sq_sqrt hd0.le
  have hδ0 : 0 < δ := by
    have := (abs_nonneg _).trans_lt h6
    exact pos_of_mul_pos_left this hd0.le
  set α : ℝ := (d : ℝ)⁻¹ with hα
  set κ : ℝ := (d * r)⁻¹ with hκ
  have hα0 : 0 < α := by positivity
  have hκ0 : 0 < κ := by positivity
  rw [closureResidual_eq A B hs ht hα0.ne' hκ0.ne', show 12 * δ = 6 * (2 * δ) by ring]
  have e1 : ∀ x : ℝ, α * (α * x) = x / (d : ℝ) ^ 2 := fun x => by rw [hα]; field_simp
  have e2 : ∀ x : ℝ, κ * (κ * x) = x / (d : ℝ) ^ 3 := fun x => by
    rw [hκ]; field_simp; rw [hr2]
  have e3 : ∀ x : ℝ, κ * (α * x) = x / ((d : ℝ) ^ 2 * r) := fun x => by rw [hα, hκ]; field_simp
  have k1 : ∀ x D : ℝ, 0 < D → |x| < δ * D → |x / D| ≤ 2 * δ := fun x D hD hx => by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]; nlinarith
  have k2 : ∀ x D : ℝ, 0 < D → |x - D| < 2 * δ * D → |x / D - 1| ≤ 2 * δ := fun x D hD hx => by
    rw [div_sub_one hD.ne', abs_div, abs_of_pos hD, div_le_iff₀ hD]; exact hx.le
  have k3 : ∀ x N : ℝ, |N - (d : ℝ) ^ 2| < δ * (d : ℝ) ^ 2 → |x - d * N| < δ * (d : ℝ) ^ 3 →
      |x - (d : ℝ) ^ 3| < 2 * δ * (d : ℝ) ^ 3 := fun x N hN hx => by
    have : x - (d : ℝ) ^ 3 = (x - d * N) + d * (N - (d : ℝ) ^ 2) := by ring
    rw [this]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos hd0]
    have := mul_lt_mul_of_pos_left hN hd0
    linarith
  have hD2 : 0 < δ * (d : ℝ) ^ 2 := by positivity
  apply residual_close (by linarith) <;>
    simp only [real_inner_smul_left, real_inner_smul_right, inner_fro, e1, e2, e3]
  · exact k2 _ _ (by positivity) (by linarith)
  · exact k2 _ _ (by positivity) (by linarith)
  · exact k2 _ _ (by positivity) (k3 _ _ h1 h3)
  · exact k2 _ _ (by positivity) (k3 _ _ h2 h4)
  · exact k1 _ _ (by positivity) h7
  · exact k1 _ _ (by positivity) h8
  · exact k1 _ _ (by positivity) h11
  · exact k1 _ _ (by positivity) h9
  · exact k1 _ _ (by positivity) h10
  · have h12 : trace A ^ 2 < δ * (d : ℝ) ^ 3 := by
      have h13 : trace A ^ 2 < (δ * d) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h6 (abs_nonneg _) (by norm_num)
      have h14 : (δ * d) ^ 2 ≤ δ * (d : ℝ) ^ 3 := by
        have h15 : δ * (d : ℝ) ^ 2 ≤ 1 * (d : ℝ) ^ 3 := by
          have : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := pow_le_pow_right₀ hd1 (by norm_num)
          gcongr
          linarith
        calc (δ * d) ^ 2 = δ * (δ * (d : ℝ) ^ 2) := by ring
          _ ≤ δ * (1 * (d : ℝ) ^ 3) := by gcongr
          _ = _ := by ring
      linarith
    have h13 : |fip (A * B) (B * A)| < 2 * δ * (d : ℝ) ^ 3 := by
      have h14 := abs_lt.1 h5
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg (trace A)]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 3), div_le_iff₀ (by positivity)]
    exact h13.le

/-- **A quantitative form of the null baseline.** For standardized entries with fourth moment `c`
and `0 < δ ≤ 1/20`, `|η - 1/√2| > 12δ` has probability at most `11 C / (δ² d)`, with
`C = (2(c+1)+1)(4(c+1)+2)`. -/
theorem null_baseline_bound (hν : Standardized ν) (hd : 0 < d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 20) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    pairLaw ν d {z | 12 * δ < |closureResidual (s • mat z.1) (t • mat z.2)
      ((1 + s • mat z.1) * (1 + t • mat z.2) - 1) - 1 / √2|} ≤ 11 * nullBound ν d δ := by
  have := hν.prob
  have b1 := event_norm hν hd hδ0
  have b2 := (prob_swap (ν := ν) (P := Fin d × Fin d) fun x y => δ * (d : ℝ) ^ 2 ≤
    |fip (mat y) (mat y) - (d : ℝ) ^ 2|).trans_le b1
  have b3 := event_AB hν hd hδ0
  have b4 := (prob_swap (ν := ν) (P := Fin d × Fin d) fun x y => δ * (d : ℝ) ^ 3 ≤
    |fip (mat x * mat y) (mat x * mat y) - d * fip (mat x) (mat x)|).trans_le b3
  have b5 := event_AB_BA hν hd hδ0
  have b6 := (prob_swap (ν := ν) (P := Fin d × Fin d) fun _ y => δ * (d : ℝ) ≤
    |trace (mat y)|).trans_le (event_trace hν hd hδ0)
  have b7 := event_A_B hν hd hδ0
  have b8 := event_linear hν hd hδ0 (T := fun x => (mat x)ᵀ * mat x) (fun x => fip_AtA_le _)
    (by simp only [fip, mat, mul_apply, transpose_apply]; fun_prop)
  have b9 := event_linear hν hd hδ0 (T := fun x => mat x * (mat x)ᵀ) (fun x => fip_AAt_le _)
    (by simp only [fip, mat, mul_apply, transpose_apply]; fun_prop)
  simp only [← fip_A_AB] at b8
  simp only [← fip_A_BA] at b9
  have b10 := (prob_swap (ν := ν) (P := Fin d × Fin d) fun x y => δ * ((d : ℝ) ^ 2 * √d) ≤
    |fip (mat x) (mat x * mat y)|).trans_le b8
  have b11 := (prob_swap (ν := ν) (P := Fin d × Fin d) fun x y => δ * ((d : ℝ) ^ 2 * √d) ≤
    |fip (mat x) (mat y * mat x)|).trans_le b9
  have hU := (measure_union_le _ _).trans (add_le_add b1 <| (measure_union_le _ _).trans <|
    add_le_add b2 <| (measure_union_le _ _).trans <| add_le_add b3 <|
    (measure_union_le _ _).trans <| add_le_add b4 <| (measure_union_le _ _).trans <|
    add_le_add b5 <| (measure_union_le _ _).trans <| add_le_add b6 <|
    (measure_union_le _ _).trans <| add_le_add b7 <| (measure_union_le _ _).trans <|
    add_le_add b8 <| (measure_union_le _ _).trans <| add_le_add b9 <|
    (measure_union_le _ _).trans <| add_le_add b10 b11)
  refine (measure_mono fun z hz => ?_).trans (hU.trans (le_of_eq (by ring)))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hcon
  exact absurd (residual_good hd hδ c2 c1 c3 c4 c5 c6 c7 c8 c9 c10 c11 hs ht) (not_le.2 hz)

lemma standardized_gaussian : Standardized (gaussianReal 0 1) where
  prob := inferInstance
  mean := integral_id_gaussianReal
  var := by
    have h1 : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
    have h2 := variance_of_integral_eq_zero (X := fun t : ℝ => t) (μ := gaussianReal 0 1)
      aemeasurable_id h1
    have h3 : Var[fun t : ℝ => t; gaussianReal 0 1] = 1 := variance_id_gaussianReal
    exact h2.symm.trans h3
  fourth := by
    have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine h1.congr (.of_forall fun t => ?_)
    simp only [id, Real.norm_eq_abs]
    exact (even_two_mul 2).pow_abs t

/-- The joint distribution of the standardized entries of two independent matrices with
independent centred Gaussian entries. -/
lemma map_entries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {RS RT : Ω → Matrix (Fin d) (Fin d) ℝ} {v w : NNReal} (hv : v ≠ 0) (hw : w ≠ 0)
    (hS : ∀ i j, HasLaw (fun ω => RS ω i j) (gaussianReal 0 v) P)
    (hT : ∀ i j, HasLaw (fun ω => RT ω i j) (gaussianReal 0 w) P)
    (hind : iIndepFun (fun (u : (Fin d × Fin d) ⊕ (Fin d × Fin d)) ω =>
      Sum.elim (fun p => RS ω p.1 p.2) (fun p => RT ω p.1 p.2) u) P) :
    HasLaw (fun ω => ((fun p : Fin d × Fin d => (√v)⁻¹ * RS ω p.1 p.2),
      fun p : Fin d × Fin d => (√w)⁻¹ * RT ω p.1 p.2)) (pairLaw (gaussianReal 0 1) d) P := by
  let c : (Fin d × Fin d) ⊕ (Fin d × Fin d) → ℝ := Sum.elim (fun _ => (√v)⁻¹) fun _ => (√w)⁻¹
  let Z : (Fin d × Fin d) ⊕ (Fin d × Fin d) → Ω → ℝ := fun u ω =>
    c u * Sum.elim (fun p => RS ω p.1 p.2) (fun p => RT ω p.1 p.2) u
  have h1 : ∀ {v : NNReal}, v ≠ 0 → NNReal.mk ((√(v : ℝ))⁻¹ ^ 2) (sq_nonneg _) * v = 1 := by
    intro v hv
    have : (0 : ℝ) < v := by positivity
    ext
    push_cast
    rw [inv_pow, Real.sq_sqrt this.le, inv_mul_cancel₀ this.ne']
  have hZ : ∀ u, HasLaw (Z u) (gaussianReal 0 1) P := by
    rintro (p | p)
    · have h2 := gaussianReal_const_mul (hS p.1 p.2) (√v)⁻¹
      rwa [mul_zero, h1 hv] at h2
    · have h2 := gaussianReal_const_mul (hT p.1 p.2) (√w)⁻¹
      rwa [mul_zero, h1 hw] at h2
  have hZi : iIndepFun Z P := hind.comp (fun u x => c u * x) fun u => measurable_const_mul (c u)
  have h2 : P.map (fun ω u => Z u ω) = Measure.pi fun _ => gaussianReal 0 1 := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun u => (hZ u).aemeasurable).1 hZi]
    simp only [(hZ _).map_eq]
  have h3 : HasLaw (fun ω u => Z u ω) (Measure.pi fun _ => gaussianReal 0 1) P :=
    ⟨AEMeasurable.of_eval fun u => (hZ u).aemeasurable, h2⟩
  have h4 := measurePreserving_sumPiEquivProdPi
    (X := fun _ : (Fin d × Fin d) ⊕ (Fin d × Fin d) => ℝ) fun _ => gaussianReal 0 1
  exact HasLaw.comp ⟨h4.measurable.aemeasurable, h4.map_eq⟩ h3

/-- **Proposition 8.3, the null baseline.** For each `d` let `R_S`, `R_T` be independent `d × d`
matrices with independent centred Gaussian entries, of variances `v_d > 0` and `w_d > 0`, and let
`R_ST = P_S P_T - I` with `P_S = I + R_S`, `P_T = I + R_T`. Then `η → 1/√2` in probability as
`d → ∞`. -/
theorem null_baseline {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)] {P : ∀ d, Measure (Ω d)}
    [∀ d, IsProbabilityMeasure (P d)] {RS RT : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ}
    {v w : ℕ → NNReal} (hv : ∀ d, v d ≠ 0) (hw : ∀ d, w d ≠ 0)
    (hS : ∀ d i j, HasLaw (fun ω => RS d ω i j) (gaussianReal 0 (v d)) (P d))
    (hT : ∀ d i j, HasLaw (fun ω => RT d ω i j) (gaussianReal 0 (w d)) (P d))
    (hind : ∀ d, iIndepFun (fun (u : (Fin d × Fin d) ⊕ (Fin d × Fin d)) ω =>
      Sum.elim (fun p => RS d ω p.1 p.2) (fun p => RT d ω p.1 p.2) u) (P d))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d => P d {ω | ε ≤ |closureResidual (RS d ω) (RT d ω)
      ((1 + RS d ω) * (1 + RT d ω) - 1) - 1 / √2|}) atTop (𝓝 0) := by
  set δ := min (ε / 13) (1 / 20) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : 12 * δ < ε := by
    have : δ ≤ ε / 13 := min_le_left _ _
    linarith
  have h1 : Tendsto (fun d => 11 * nullBound (gaussianReal 0 1) d δ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun d : ℕ => nullConst (gaussianReal 0 1) / (δ ^ 2 * d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    simpa [nullBound] using
      ENNReal.Tendsto.const_mul h3 (Or.inr (by norm_num : (11 : ENNReal) ≠ ⊤))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun d => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have h2 := map_entries (hv d) (hw d) (hS d) (hT d) (hind d)
  have hv0 : √(v d : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by have := hv d; positivity)).ne'
  have hw0 : √(w d : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by have := hw d; positivity)).ne'
  have h3 := null_baseline_bound standardized_gaussian hd hδ0 (min_le_right _ _) hv0 hw0
  rw [← h2.map_eq] at h3
  refine (measure_mono fun ω hω => ?_).trans ((Measure.le_map_apply h2.aemeasurable _).trans h3)
  have h4 : √(v d : ℝ) • mat (fun p : Fin d × Fin d => (√(v d : ℝ))⁻¹ * RS d ω p.1 p.2) =
      RS d ω := by
    ext i j; simp [mat, mul_inv_cancel_left₀ hv0]
  have h5 : √(w d : ℝ) • mat (fun p : Fin d × Fin d => (√(w d : ℝ))⁻¹ * RT d ω p.1 p.2) =
      RT d ω := by
    ext i j; simp [mat, mul_inv_cancel_left₀ hw0]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, h4, h5]
  exact hδε.trans_le hω

end baseline

end ContextShadow
