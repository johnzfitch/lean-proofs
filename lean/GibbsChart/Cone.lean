/-
"Softmax Beyond the Simplex", Section 2 and Lemma 6.1: the closed cone of squares `cone J`, the
symmetric cone `ocone J` (its interior), their description by eigenvalues, self-duality, and the
orthogonality lemma.
-/
import GibbsChart.Calculus
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Continuous

namespace GibbsChart

open scoped InnerProductSpace Polynomial
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
variable {ι : Type*} [Fintype ι]

variable (J) in
/-- The closed cone `Ω̄ = {x ∘ x}` of squares. -/
def cone : Set J := {x | ∃ y : J, x = y ∘ⱼ y}

variable (J) in
/-- The symmetric cone `Ω`, the interior of the set of squares. -/
def ocone : Set J := interior (cone J)

lemma sq_mem_cone (x : J) : x ∘ⱼ x ∈ cone J := ⟨x, rfl⟩

lemma IsIdem.mem_cone {c : J} (h : IsIdem c) : c ∈ cone J := ⟨c, h.symm⟩

lemma IsPrim.mem_cone {c : J} (h : IsPrim c) : c ∈ cone J := h.idem.mem_cone

lemma e_mem_cone : (e : J) ∈ cone J := IsIdem.e.mem_cone

lemma zero_mem_cone : (0 : J) ∈ cone J := IsIdem.zero.mem_cone

lemma ocone_subset : ocone J ⊆ cone J := interior_subset

lemma isOpen_ocone : IsOpen (ocone J) := isOpen_interior

lemma IsIdem.inner_nonneg {c : J} (h : IsIdem c) {x : J} (hx : x ∈ cone J) : 0 ≤ ⟪x, c⟫_ℝ := by
  obtain ⟨y, rfl⟩ := hx
  rw [inner_L, jcomm, real_inner_comm]
  exact h.inner_mul_self_nonneg y

/-- The step of Lemma 6.1 for one idempotent. -/
lemma IsIdem.mul_eq_zero_of_inner {c : J} (h : IsIdem c) {x : J} (hx : x ∈ cone J)
    (h0 : ⟪x, c⟫_ℝ = 0) : c ∘ⱼ x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [inner_L, jcomm, real_inner_comm] at h0
  have h1 := h.inner_mul_self_eq_zero h0
  exact mem_V_zero.1 (h.mul_mem (.inr (mem_V_zero.2 h1)) (mem_V_zero.2 h1))

lemma Frame.inner_diag_right (F : Frame J ι) (a : ι → ℝ) (x : J) :
    ⟪F.diag a, x⟫_ℝ = ∑ i, a i * ⟪F.c i, x⟫_ℝ := by
  simp [Frame.diag, sum_inner, inner_smul_left]

lemma Frame.sum_inner (F : Frame J ι) (x : J) : ∑ i, ⟪F.c i, x⟫_ℝ = tr x := by
  rw [← _root_.sum_inner, F.sum_eq, tr, real_inner_comm]

variable [FiniteDimensional ℝ J] [TraceForm J]

omit [FiniteDimensional ℝ J] in
/-- Membership in the closed cone means nonnegative eigenvalues. -/
theorem Frame.diag_mem_cone (F : Frame J ι) {a : ι → ℝ} : F.diag a ∈ cone J ↔ ∀ i, 0 ≤ a i := by
  constructor
  · intro h i
    rw [← F.inner_diag_c a i]
    exact (F.idem i).inner_nonneg h
  · intro h
    refine ⟨F.diag fun i => √(a i), ?_⟩
    rw [F.diag_mul]
    congr 1; funext i
    exact (Real.mul_self_sqrt (h i)).symm

/-- The closed cone is self-dual. -/
theorem inner_nonneg_of_cone {x y : J} (hx : x ∈ cone J) (hy : y ∈ cone J) : 0 ≤ ⟪x, y⟫_ℝ := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [F.inner_diag_right]
  refine sum_nonneg fun i _ => mul_nonneg (F.diag_mem_cone.1 hx i) ?_
  rw [real_inner_comm]
  exact (F.idem i).inner_nonneg hy

theorem mem_cone_iff_prim {x : J} : x ∈ cone J ↔ ∀ c : J, IsPrim c → 0 ≤ ⟪x, c⟫_ℝ := by
  refine ⟨fun h c hc => hc.idem.inner_nonneg h, fun h => ?_⟩
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  exact F.diag_mem_cone.2 fun i => by rw [← F.inner_diag_c a i]; exact h _ (F.prim i)

/-- The closed cone is its own dual: `x ∈ Ω̄` exactly if `⟨x, y⟩ ≥ 0` for all `y ∈ Ω̄`. -/
theorem mem_cone_iff_dual {x : J} : x ∈ cone J ↔ ∀ y ∈ cone J, 0 ≤ ⟪x, y⟫_ℝ :=
  ⟨fun h _ hy => inner_nonneg_of_cone h hy, fun h => mem_cone_iff_prim.2 fun c hc =>
    h c hc.mem_cone⟩

lemma add_mem_cone {x y : J} (hx : x ∈ cone J) (hy : y ∈ cone J) : x + y ∈ cone J :=
  mem_cone_iff_dual.2 fun z hz => by
    rw [inner_add_left]
    exact add_nonneg (inner_nonneg_of_cone hx hz) (inner_nonneg_of_cone hy hz)

lemma smul_mem_cone {t : ℝ} (ht : 0 ≤ t) {x : J} (hx : x ∈ cone J) : t • x ∈ cone J :=
  mem_cone_iff_dual.2 fun z hz => by
    rw [inner_smul_left]
    exact mul_nonneg ht (inner_nonneg_of_cone hx hz)

lemma sum_mem_cone {κ : Type*} {s : Finset κ} {x : κ → J} (h : ∀ i ∈ s, x i ∈ cone J) :
    ∑ i ∈ s, x i ∈ cone J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_cone
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact add_mem_cone (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma convex_cone : Convex ℝ (cone J) := fun _ hx _ hy _ _ ha hb _ =>
  add_mem_cone (smul_mem_cone ha hx) (smul_mem_cone hb hy)

lemma isClosed_cone : IsClosed (cone J) := by
  have h : cone J = ⋂ y ∈ cone J, {x | 0 ≤ ⟪x, y⟫_ℝ} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact mem_cone_iff_dual
  rw [h]
  exact isClosed_biInter fun y _ => isClosed_le continuous_const (by fun_prop)

lemma eq_zero_of_mem_cone_neg {x : J} (hx : x ∈ cone J) (h : -x ∈ cone J) : x = 0 := by
  have h1 := inner_nonneg_of_cone hx h
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.1 (by nlinarith [sq_nonneg ‖x‖])

/-- Lemma 6.1. If `a, b` lie in the closed cone and `⟨a, b⟩ = 0`, then `a ∘ b = 0`. -/
theorem cone_orthogonality {a b : J} (ha : a ∈ cone J) (hb : b ∈ cone J) (h : ⟪a, b⟫_ℝ = 0) :
    a ∘ⱼ b = 0 := by
  obtain ⟨n, F, s, rfl⟩ := exists_frame a
  have hs := F.diag_mem_cone.1 ha
  have hn : ∀ i, 0 ≤ ⟪F.c i, b⟫_ℝ := fun i => by
    rw [real_inner_comm]; exact (F.idem i).inner_nonneg hb
  rw [F.inner_diag_right, sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hs i) (hn i)] at h
  simp only [Frame.diag, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine sum_eq_zero fun i hi => ?_
  rcases mul_eq_zero.1 (h i hi) with h1 | h1
  · rw [h1, zero_smul]
  · rw [(F.idem i).mul_eq_zero_of_inner hb (by rw [real_inner_comm]; exact h1), smul_zero]

/-! ### The open cone -/

/-- Membership in the open cone means positive eigenvalues. -/
theorem Frame.diag_mem_ocone (F : Frame J ι) {a : ι → ℝ} : F.diag a ∈ ocone J ↔ ∀ i, 0 < a i := by
  classical
  constructor
  · intro h i
    have h1 : ∀ᶠ t : ℝ in nhds 0, F.diag a - t • F.c i ∈ cone J := by
      have hc : Continuous fun t : ℝ => F.diag a - t • F.c i := by fun_prop
      refine hc.continuousAt.eventually (?_ : cone J ∈ nhds _)
      simp only [zero_smul, sub_zero]
      exact mem_interior_iff_mem_nhds.1 h
    obtain ⟨t, ht, ht0⟩ := (h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioi 0) |>.exists
    have h2 := (F.idem i).inner_nonneg ht
    rw [inner_sub_left, F.inner_diag_c, inner_smul_left, (F.prim i).inner_self] at h2
    simp only [RCLike.conj_to_real, mul_one] at h2
    exact lt_of_lt_of_le ht0 (by linarith)
  · intro h
    rcases isEmpty_or_nonempty ι with hι | hι
    · have he : (e : J) = 0 := by rw [← F.sum_eq]; simp
      have h0 : ∀ x : J, x = 0 := fun x => by
        rw [← e_jmul x, he, map_zero, LinearMap.zero_apply]
      have : cone J = Set.univ := Set.eq_univ_of_forall fun x => by
        rw [h0 x]; exact zero_mem_cone
      rw [ocone, this, interior_univ]; trivial
    obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ a ⟨Classical.arbitrary ι, mem_univ _⟩
    refine mem_interior.2 ⟨Metric.ball (F.diag a) (a i₀), fun y hy => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (h i₀)⟩
    refine mem_cone_iff_prim.2 fun c hc => ?_
    have h1 : a i₀ ≤ ⟪F.diag a, c⟫_ℝ := by
      rw [F.inner_diag_right]
      calc a i₀ = ∑ i, a i₀ * ⟪F.c i, c⟫_ℝ := by rw [← mul_sum, F.sum_inner, hc.tr, mul_one]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₀ i (mem_univ i))
          (hc.idem.inner_nonneg (F.prim i).mem_cone)
    have h2 : |⟪y - F.diag a, c⟫_ℝ| ≤ ‖y - F.diag a‖ := by
      have := abs_real_inner_le_norm (y - F.diag a) c
      rwa [hc.norm, mul_one] at this
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h3 : ⟪y, c⟫_ℝ = ⟪F.diag a, c⟫_ℝ + ⟪y - F.diag a, c⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    rw [h3]
    linarith [(abs_le.1 h2).1]

lemma e_mem_ocone : (e : J) ∈ ocone J := by
  obtain ⟨n, F, -⟩ := exists_frame (0 : J)
  rw [← F.diag_one, F.diag_mem_ocone]
  exact fun _ => one_pos

lemma smul_mem_ocone {t : ℝ} (ht : 0 < t) {x : J} (hx : x ∈ ocone J) : t • x ∈ ocone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.diag_smul, F.diag_mem_ocone]
  exact fun i => mul_pos ht (F.diag_mem_ocone.1 hx i)

/-- An element of the open cone has a positive lower bound for its eigenvalues. -/
lemma exists_lower_bound {x : J} (hx : x ∈ ocone J) :
    ∃ t : ℝ, 0 < t ∧ x - t • e ∈ cone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  have ha := F.diag_mem_ocone.1 hx
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ a i := by
    rcases isEmpty_or_nonempty (Fin n) with hι | hι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ a ⟨Classical.arbitrary _, mem_univ _⟩
      exact ⟨a i₀, ha i₀, fun i => hi₀ i (mem_univ i)⟩
  refine ⟨t, ht, ?_⟩
  rw [← F.diag_const, ← F.diag_sub, F.diag_mem_cone]
  exact fun i => sub_nonneg.2 (h i)

lemma mem_ocone_of_sub {x : J} {t : ℝ} (ht : 0 < t) (h : x - t • e ∈ cone J) : x ∈ ocone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.diag_const, ← F.diag_sub, F.diag_mem_cone] at h
  exact F.diag_mem_ocone.2 fun i => lt_of_lt_of_le ht (sub_nonneg.1 (h i))

lemma add_mem_ocone {x y : J} (hx : x ∈ ocone J) (hy : y ∈ cone J) : x + y ∈ ocone J := by
  obtain ⟨t, ht, h⟩ := exists_lower_bound hx
  refine mem_ocone_of_sub ht ?_
  rw [add_sub_right_comm]
  exact add_mem_cone h hy

lemma convex_ocone : Convex ℝ (ocone J) := convex_cone.interior

/-- The pairing of a point of the open cone with a nonzero point of the closed cone is positive. -/
lemma inner_pos {x y : J} (hx : x ∈ ocone J) (hy : y ∈ cone J) (hy0 : y ≠ 0) : 0 < ⟪x, y⟫_ℝ := by
  obtain ⟨t, ht, h⟩ := exists_lower_bound hx
  have h1 := inner_nonneg_of_cone h hy
  have h2 : 0 < tr y := by
    refine lt_of_le_of_ne (by rw [tr]; exact inner_nonneg_of_cone hy e_mem_cone) fun h0 => hy0 ?_
    have := cone_orthogonality hy e_mem_cone h0.symm
    rwa [jmul_e] at this
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm y e] at h1
  rw [tr] at h2
  nlinarith [mul_pos ht h2]

theorem mem_ocone_iff_prim {x : J} : x ∈ ocone J ↔ ∀ c : J, IsPrim c → 0 < ⟪x, c⟫_ℝ := by
  refine ⟨fun h c hc => inner_pos h hc.mem_cone hc.ne_zero, fun h => ?_⟩
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  exact F.diag_mem_ocone.2 fun i => by rw [← F.inner_diag_c a i]; exact h _ (F.prim i)

lemma tr_nonneg {x : J} (hx : x ∈ cone J) : 0 ≤ tr x := inner_nonneg_of_cone hx e_mem_cone

lemma tr_pos_of_ne_zero {x : J} (hx : x ∈ cone J) (h : x ≠ 0) : 0 < tr x := by
  rw [tr, real_inner_comm]; exact inner_pos e_mem_ocone hx h

lemma ne_zero_of_mem_ocone [Nontrivial J] {x : J} (hx : x ∈ ocone J) : x ≠ 0 := by
  rintro rfl
  obtain ⟨F, a, h⟩ := exists_frame_rank (0 : J)
  rw [h, F.diag_mem_ocone] at hx
  have h2 := F.tr_diag a
  rw [← h, tr_zero] at h2
  have : 0 < ∑ i, a i := sum_pos (fun i _ => hx i) ⟨⟨0, rank_pos⟩, mem_univ _⟩
  linarith

lemma tr_pos [Nontrivial J] {x : J} (hx : x ∈ ocone J) : 0 < tr x :=
  tr_pos_of_ne_zero (ocone_subset hx) (ne_zero_of_mem_ocone hx)

/-! ### The multiplication operators of cone elements -/

/-- `L_x` is positive semidefinite for `x` in the closed cone. -/
lemma inner_L_nonneg {x : J} (hx : x ∈ cone J) (v : J) : 0 ≤ ⟪x ∘ⱼ v, v⟫_ℝ := by
  rw [jcomm x v, inner_L]
  exact inner_nonneg_of_cone hx (sq_mem_cone v)

/-- `L_x` is positive definite for `x` in the open cone. -/
lemma inner_L_pos {x : J} (hx : x ∈ ocone J) {v : J} (hv : v ≠ 0) : 0 < ⟪x ∘ⱼ v, v⟫_ℝ := by
  obtain ⟨t, ht, h⟩ := exists_lower_bound hx
  have h1 := inner_L_nonneg h v
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, e_jmul, inner_sub_left,
    inner_smul_left, real_inner_self_eq_norm_sq] at h1
  simp only [RCLike.conj_to_real] at h1
  have := norm_pos_iff.2 hv
  nlinarith [mul_pos ht (pow_pos this 2)]

end GibbsChart
