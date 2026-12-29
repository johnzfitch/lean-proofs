/-
"Softmax Beyond the Simplex", Section 2 and the facts that Section 9 takes from the literature: the
quadratic representation `P(a)` preserves the cone, the square root and the inverse square root on
the cone, the linear automorphism group `G` of the cone, and `Stab_G(e) = Aut(J)`.

The stabilizer theorem `mem_autGroup_of_coneGroup` is proved through the order: an element of the
interval `[0, e]` is idempotent if and only if it is an extreme point, and two idempotents `a`, `b`
are orthogonal if and only if `a + b ≤ e`. A linear map that preserves the cone and `e` preserves
both conditions, so it maps spectral decompositions to spectral decompositions.
-/
import GibbsChart.Exponential
import GibbsChart.Identities
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ J] in
/-- The fundamental formula `P(P(a) b) = P(a) P(b) P(a)`. -/
theorem fundamental_formula (a b : J) : P (P a b) = P a ∘ₗ P b ∘ₗ P a :=
  LinearMap.ext fun z => P_P_apply a b z

/-- On the diagonal of a frame `P` is multiplicative. -/
lemma P_diag_mul (F : Frame J ι) (a b : ι → ℝ) :
    P (F.diag a) ∘ₗ P (F.diag b) = P (F.diag (a * b)) := by
  refine F.linearMap_ext (fun i => ?_) fun i j hij v hv => ?_
  · simp only [LinearMap.comp_apply, F.P_diag_c, map_smul, smul_smul, Pi.mul_apply]
    congr 1; ring
  · simp only [LinearMap.comp_apply, F.P_diag_blk hij _ hv, map_smul, smul_smul, Pi.mul_apply]
    congr 1; ring

/-! ### Square roots -/

/-- The square root `x^{1/2}`. -/
noncomputable def jsqrt (x : J) : J := jfun Real.sqrt x

/-- The inverse square root `x^{-1/2}`. -/
noncomputable def jisqrt (x : J) : J := jfun (fun t => (√t)⁻¹) x

lemma jsqrt_diag (F : Frame J ι) (a : ι → ℝ) :
    jsqrt (F.diag a) = F.diag fun i => √(a i) := jfun_diag F a _

lemma jisqrt_diag (F : Frame J ι) (a : ι → ℝ) :
    jisqrt (F.diag a) = F.diag fun i => (√(a i))⁻¹ := jfun_diag F a _

lemma JAut.map_jsqrt (g : JAut J) (x : J) : g.1 (jsqrt x) = jsqrt (g.1 x) := g.map_jfun _ x

lemma JAut.map_jisqrt (g : JAut J) (x : J) : g.1 (jisqrt x) = jisqrt (g.1 x) := g.map_jfun _ x

@[simp] lemma jsqrt_e : jsqrt (e : J) = e := by
  obtain ⟨n, F, -⟩ := exists_frame (0 : J)
  rw [← F.diag_one, jsqrt_diag]; congr 1; funext i; simp

@[simp] lemma jisqrt_e : jisqrt (e : J) = e := by
  obtain ⟨n, F, -⟩ := exists_frame (0 : J)
  rw [← F.diag_one, jisqrt_diag]; congr 1; funext i; simp

variable [TraceForm J]

lemma jsqrt_mul_self {x : J} (hx : x ∈ cone J) : jsqrt x ∘ⱼ jsqrt x = x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jsqrt_diag, F.diag_mul]
  congr 1; funext i; exact Real.mul_self_sqrt (F.diag_mem_cone.1 hx i)

lemma jsqrt_mem_cone (x : J) : jsqrt x ∈ cone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jsqrt_diag, F.diag_mem_cone]
  exact fun i => Real.sqrt_nonneg _

lemma jsqrt_mem_ocone {x : J} (hx : x ∈ ocone J) : jsqrt x ∈ ocone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jsqrt_diag, F.diag_mem_ocone]
  exact fun i => Real.sqrt_pos.2 (F.diag_mem_ocone.1 hx i)

lemma jisqrt_mem_ocone {x : J} (hx : x ∈ ocone J) : jisqrt x ∈ ocone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jisqrt_diag, F.diag_mem_ocone]
  exact fun i => inv_pos.2 (Real.sqrt_pos.2 (F.diag_mem_ocone.1 hx i))

/-- `P(x^{1/2}) e = x`. -/
lemma P_jsqrt_e {x : J} (hx : x ∈ cone J) : P (jsqrt x) e = x := by
  rw [P_apply_e, jsqrt_mul_self hx]

lemma P_jisqrt_jsqrt {x : J} (hx : x ∈ ocone J) :
    P (jisqrt x) ∘ₗ P (jsqrt x) = LinearMap.id := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jsqrt_diag, jisqrt_diag, P_diag_mul, ← P_e, ← F.diag_one]
  congr 2; funext i
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (F.diag_mem_ocone.1 hx i)).ne'

lemma P_jsqrt_jisqrt {x : J} (hx : x ∈ ocone J) :
    P (jsqrt x) ∘ₗ P (jisqrt x) = LinearMap.id := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jsqrt_diag, jisqrt_diag, P_diag_mul, ← P_e, ← F.diag_one]
  congr 2; funext i
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 (F.diag_mem_ocone.1 hx i)).ne'

lemma P_jisqrt_jsqrt_apply {x : J} (hx : x ∈ ocone J) (y : J) :
    P (jisqrt x) (P (jsqrt x) y) = y := LinearMap.congr_fun (P_jisqrt_jsqrt hx) y

lemma P_jsqrt_jisqrt_apply {x : J} (hx : x ∈ ocone J) (y : J) :
    P (jsqrt x) (P (jisqrt x) y) = y := LinearMap.congr_fun (P_jsqrt_jisqrt hx) y

/-- `P(x^{-1/2}) x = e`. -/
lemma P_jisqrt_self {x : J} (hx : x ∈ ocone J) : P (jisqrt x) x = e := by
  have h := P_jisqrt_jsqrt_apply hx e
  rwa [P_jsqrt_e (ocone_subset hx)] at h

omit [TraceForm J] in
lemma jsqrt_smul {t : ℝ} (ht : 0 ≤ t) (x : J) : jsqrt (t • x) = √t • jsqrt x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.diag_smul, jsqrt_diag, jsqrt_diag, ← F.diag_smul]
  congr 1; funext i; simp [Real.sqrt_mul ht]

omit [TraceForm J] in
lemma jisqrt_smul {t : ℝ} (ht : 0 ≤ t) (x : J) : jisqrt (t • x) = (√t)⁻¹ • jisqrt x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.diag_smul, jisqrt_diag, jisqrt_diag, ← F.diag_smul]
  congr 1; funext i; simp [Real.sqrt_mul ht, mul_comm]

/-- `x^{1/2} = exp(½ log x)` on the open cone. -/
lemma jsqrt_eq_jexp {x : J} (hx : x ∈ ocone J) : jsqrt x = jexp ((1 / 2 : ℝ) • jlog x) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jsqrt_diag, jlog_diag, ← F.diag_smul, jexp_diag]
  congr 1; funext i
  have := F.diag_mem_ocone.1 hx i
  rw [Pi.smul_apply, smul_eq_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos this, mul_comm]

/-- `x^{-1/2} = exp(-½ log x)` on the open cone. -/
lemma jisqrt_eq_jexp {x : J} (hx : x ∈ ocone J) : jisqrt x = jexp ((-(1 / 2) : ℝ) • jlog x) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jisqrt_diag, jlog_diag, ← F.diag_smul, jexp_diag]
  congr 1; funext i
  have := F.diag_mem_ocone.1 hx i
  rw [Pi.smul_apply, smul_eq_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos this, ← Real.exp_neg]
  congr 1; ring

/-- `P(x^{1/2}) = exp(L_{log x})` on the open cone. -/
lemma P_jsqrt_eq_opExp {x : J} (hx : x ∈ ocone J) : P (jsqrt x) = opExp (L (jlog x)) := by
  rw [jsqrt_eq_jexp hx, P_jexp_half]

/-- `P(x^{-1/2}) = exp(-L_{log x})` on the open cone. -/
lemma P_jisqrt_eq_opExp {x : J} (hx : x ∈ ocone J) : P (jisqrt x) = opExp (-L (jlog x)) := by
  rw [jisqrt_eq_jexp hx, show (-(1 / 2) : ℝ) • jlog x = (1 / 2 : ℝ) • (-jlog x) by module,
    P_jexp_half, map_neg]

/-- `P(x)` is positive definite for `x` in the open cone. -/
lemma inner_P_pos {x : J} (hx : x ∈ ocone J) {v : J} (hv : v ≠ 0) : 0 < ⟪P x v, v⟫_ℝ := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  have ha := F.diag_mem_ocone.1 hx
  have h1 : P (F.diag a) = P (F.diag fun i => √(a i)) ∘ₗ P (F.diag fun i => √(a i)) := by
    rw [P_diag_mul]; congr 2; funext i; exact (Real.mul_self_sqrt (ha i).le).symm
  have h2 : P (F.diag fun i => √(a i)) v ≠ 0 := fun h => hv <| by
    have hs := P_jisqrt_jsqrt_apply hx v
    rwa [jsqrt_diag, h, map_zero, eq_comm] at hs
  rw [h1, LinearMap.comp_apply, P_symmetric, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 h2) 2

/-! ### `P(a)` and the cone -/

/-- `P(a)` maps the closed cone into itself, for every `a`. -/
theorem P_mem_cone (a : J) {x : J} (hx : x ∈ cone J) : P a x ∈ cone J := by
  have key : ∀ c : J, IsPrim c → P a c ∈ cone J := fun c hc => by
    have h1 : P a c ∘ⱼ P a c = ⟪a ∘ⱼ a, c⟫_ℝ • P a c := by
      rw [P_apply_sq, hc.P_apply_eq, map_smul]
    have h2 : 0 ≤ ⟪a ∘ⱼ a, c⟫_ℝ := hc.idem.inner_nonneg (sq_mem_cone a)
    rcases h2.eq_or_lt with h | h
    · rw [← h, zero_smul] at h1
      have h3 : P a c = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), inner_eq_tr, h1, tr_zero]
      rw [h3]; exact zero_mem_cone
    · refine ⟨(√(⟪a ∘ⱼ a, c⟫_ℝ))⁻¹ • P a c, ?_⟩
      rw [map_smul, map_smul, LinearMap.smul_apply, h1, smul_smul, smul_smul]
      have h3 := Real.mul_self_sqrt h2
      have h4 := (Real.sqrt_pos.2 h).ne'
      have h5 : (√(⟪a ∘ⱼ a, c⟫_ℝ))⁻¹ * ((√(⟪a ∘ⱼ a, c⟫_ℝ))⁻¹ * ⟪a ∘ⱼ a, c⟫_ℝ) = 1 := by
        rw [← mul_assoc, ← mul_inv, h3, inv_mul_cancel₀ h.ne']
      rw [mul_assoc, h5, one_smul]
  obtain ⟨n, F, s, rfl⟩ := exists_frame x
  rw [F.diag_def, map_sum]
  refine sum_mem_cone fun i _ => ?_
  rw [map_smul]
  exact smul_mem_cone (F.diag_mem_cone.1 hx i) (key _ (F.prim i))

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma inner_P (a x y : J) : ⟪P a x, y⟫_ℝ = ⟪x, P a y⟫_ℝ := P_symmetric a x y

variable (J) in
/-- The group `G` of linear automorphisms of the cone, here the linear bijections that map the
closed cone onto itself. `mem_coneGroup_iff_ocone` gives the description by the open cone `Ω`. -/
def coneGroup : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x, g x ∈ cone J ↔ x ∈ cone J}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {g h} hg hh x => (hg (h x)).trans (hh x)
  inv_mem' := fun {g} hg x => by
    rw [← hg]
    change g (g.symm x) ∈ cone J ↔ _
    rw [g.apply_symm_apply]

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma mem_coneGroup {g : J ≃ₗ[ℝ] J} : g ∈ coneGroup J ↔ ∀ x, g x ∈ cone J ↔ x ∈ cone J := Iff.rfl

lemma closure_ocone : closure (ocone J) = cone J := by
  rw [ocone, convex_cone.closure_interior_eq_closure_of_nonempty_interior ⟨e, e_mem_ocone⟩,
    isClosed_cone.closure_eq]

/-- `G` is the group of linear bijections that map `Ω` onto itself. -/
theorem mem_coneGroup_iff_ocone {g : J ≃ₗ[ℝ] J} :
    g ∈ coneGroup J ↔ ∀ x, g x ∈ ocone J ↔ x ∈ ocone J := by
  let h := g.toContinuousLinearEquiv.toHomeomorph
  constructor
  · intro hg x
    have h1 : h ⁻¹' cone J = cone J := Set.ext hg
    have h2 := h.preimage_interior (cone J)
    rw [h1] at h2
    exact Set.ext_iff.1 h2 x
  · intro hg x
    have h1 : h ⁻¹' ocone J = ocone J := Set.ext hg
    have h2 := h.preimage_closure (ocone J)
    rw [h1, closure_ocone] at h2
    exact Set.ext_iff.1 h2 x

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma autGroup_le_coneGroup : autGroup J ≤ coneGroup J := fun g hg _ =>
  JAut.map_mem_cone_iff ⟨g, hg⟩

/-- `s_x = P(x^{1/2})` as a linear bijection, for `x ∈ Ω`. -/
noncomputable def sec (x : J) (hx : x ∈ ocone J) : J ≃ₗ[ℝ] J :=
  LinearEquiv.ofLinearMap (P (jsqrt x)) (P (jisqrt x)) (P_jsqrt_jisqrt hx) (P_jisqrt_jsqrt hx)

@[simp] lemma sec_apply (x : J) (hx : x ∈ ocone J) (y : J) : sec x hx y = P (jsqrt x) y := rfl

@[simp] lemma sec_symm_apply (x : J) (hx : x ∈ ocone J) (y : J) :
    (sec x hx).symm y = P (jisqrt x) y := rfl

@[simp] lemma sec_inv_apply (x : J) (hx : x ∈ ocone J) (y : J) :
    (sec x hx)⁻¹ y = P (jisqrt x) y := rfl

lemma sec_mem_coneGroup (x : J) (hx : x ∈ ocone J) : sec x hx ∈ coneGroup J := fun y => by
  refine ⟨fun h => ?_, fun h => P_mem_cone _ h⟩
  have := P_mem_cone (jisqrt x) h
  rwa [sec_apply, P_jisqrt_jsqrt_apply hx] at this

/-- `P(x)` maps the open cone onto itself for `x ∈ Ω`. -/
lemma P_jsqrt_mem_ocone {x y : J} (hx : x ∈ ocone J) (hy : y ∈ ocone J) :
    P (jsqrt x) y ∈ ocone J :=
  (mem_coneGroup_iff_ocone.1 (sec_mem_coneGroup x hx) y).2 hy

lemma P_jisqrt_mem_ocone {x y : J} (hx : x ∈ ocone J) (hy : y ∈ ocone J) :
    P (jisqrt x) y ∈ ocone J :=
  (mem_coneGroup_iff_ocone.1 (inv_mem (sec_mem_coneGroup x hx)) y).2 hy

lemma P_mem_ocone {x y : J} (hx : x ∈ ocone J) (hy : y ∈ ocone J) : P x y ∈ ocone J := by
  have h : x = jsqrt (x ∘ⱼ x) := by
    obtain ⟨n, F, a, rfl⟩ := exists_frame x
    rw [F.diag_mul, jsqrt_diag]; congr 1; funext i
    exact (Real.sqrt_mul_self (F.diag_mem_ocone.1 hx i).le).symm
  have h2 : x ∘ⱼ x ∈ ocone J := by
    obtain ⟨n, F, a, rfl⟩ := exists_frame x
    rw [F.diag_mul, F.diag_mem_ocone]
    exact fun i => mul_pos (F.diag_mem_ocone.1 hx i) (F.diag_mem_ocone.1 hx i)
  rw [h]
  exact P_jsqrt_mem_ocone h2 hy

/-! ### The stabilizer of the unit -/

/-- The interval `[0, e]`. -/
def IsEffect (x : J) : Prop := x ∈ cone J ∧ e - x ∈ cone J

/-- Idempotents are the extreme points of `[0, e]`. -/
lemma isIdem_iff_extreme {x : J} (hx : IsEffect x) :
    IsIdem x ↔ ∀ y : J, IsEffect (x + y) → IsEffect (x - y) → y = 0 := by
  constructor
  · intro hc y h1 h2
    have hs : ⟪x, e - x⟫_ℝ = 0 := IsIdem.inner_eq_zero hc.mul_compl
    have a1 := inner_nonneg_of_cone h1.1 hx.2
    have a2 := inner_nonneg_of_cone h2.1 hx.2
    have a3 := inner_nonneg_of_cone h1.2 hx.1
    have a4 := inner_nonneg_of_cone h2.2 hx.1
    have hs' : ⟪e - x, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hs
    rw [inner_add_left, hs, zero_add] at a1
    rw [inner_sub_left, hs, zero_sub] at a2
    rw [show e - (x + y) = (e - x) - y by abel, inner_sub_left, hs', zero_sub] at a3
    rw [show e - (x - y) = (e - x) + y by abel, inner_add_left, hs', zero_add] at a4
    have b1 := cone_orthogonality h1.1 hx.2 (by
      rw [inner_add_left, hs, zero_add]; linarith)
    have b2 := cone_orthogonality h1.2 hx.1 (by
      rw [show e - (x + y) = (e - x) - y by abel, inner_sub_left, hs', zero_sub]; linarith)
    have hx2 : x ∘ⱼ x = x := hc
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, jmul_e, e_jmul, hx2,
      add_sub_add_left_eq_sub] at b1 b2
    rw [show x - (x + y ∘ⱼ x) = -(y ∘ⱼ x) by abel, neg_eq_zero] at b2
    rw [b2] at b1
    simpa using b1
  · intro h
    obtain ⟨n, F, a, rfl⟩ := exists_frame x
    have h0 := F.diag_mem_cone.1 hx.1
    have h1 : ∀ i, 0 ≤ 1 - a i := by
      have := hx.2
      rw [← F.diag_one, ← F.diag_sub, F.diag_mem_cone] at this
      exact this
    have key : ∀ i, a i = 0 ∨ a i = 1 := fun i => by
      let m := min (a i) (1 - a i)
      have hy := h (F.diag (Pi.single i m)) ?_ ?_
      · have h2 := F.diag_injective (hy.trans (show (0 : J) = F.diag 0 by simp [Frame.diag]))
        have h3 := congrFun h2 i
        simp only [Pi.single_eq_same, Pi.zero_apply] at h3
        rcases min_choice (a i) (1 - a i) with h4 | h4
        · left; rw [← h4]; exact h3
        · right; have : 1 - a i = 0 := by rw [← h4]; exact h3
          linarith
      · refine ⟨?_, ?_⟩
        · rw [← F.diag_add, F.diag_mem_cone]
          intro j
          refine add_nonneg (h0 j) ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa [m] using ⟨h0 j, by linarith [h1 j]⟩
          · simp [hj]
        · rw [← F.diag_one, ← F.diag_add, ← F.diag_sub, F.diag_mem_cone]
          intro j
          rcases eq_or_ne j i with rfl | hj
          · have := min_le_right (a j) (1 - a j)
            simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.single_eq_same, m]; linarith
          · simpa [hj] using h1 j
      · refine ⟨?_, ?_⟩
        · rw [← F.diag_sub, F.diag_mem_cone]
          intro j
          rcases eq_or_ne j i with rfl | hj
          · have := min_le_left (a j) (1 - a j)
            simp only [Pi.sub_apply, Pi.single_eq_same, m]; linarith
          · simpa [hj] using h0 j
        · rw [← F.diag_one, ← F.diag_sub, ← F.diag_sub, F.diag_mem_cone]
          intro j
          rcases eq_or_ne j i with rfl | hj
          · have := le_min (h0 j) (h1 j)
            simp only [Pi.sub_apply, Pi.one_apply, Pi.single_eq_same, m]; linarith [h1 j]
          · simpa [hj] using h1 j
    rw [IsIdem, F.diag_mul]
    congr 1; funext i
    rcases key i with h | h <;> simp [h]

/-- Idempotents `a`, `b` are orthogonal if and only if `a + b ≤ e`. -/
lemma orth_iff_add_le {a b : J} (ha : IsIdem a) (hb : IsIdem b) :
    a ∘ⱼ b = 0 ↔ e - (a + b) ∈ cone J := by
  refine ⟨fun h => (ha.add hb h).compl.mem_cone, fun h => ?_⟩
  refine cone_orthogonality ha.mem_cone hb.mem_cone
    (le_antisymm ?_ (inner_nonneg_of_cone ha.mem_cone hb.mem_cone))
  have h1 := inner_nonneg_of_cone h ha.mem_cone
  have h2 : ⟪e, a⟫_ℝ = ⟪a, a⟫_ℝ := by rw [ha.norm_sq, tr, real_inner_comm]
  rw [inner_sub_left, inner_add_left, h2, real_inner_comm a b] at h1
  linarith

/-- `Stab_G(e) = Aut(J)`, the direction that needs a proof: a linear bijection that preserves the
cone and fixes `e` is a Jordan automorphism. -/
theorem mem_autGroup_of_coneGroup {g : J ≃ₗ[ℝ] J} (hg : g ∈ coneGroup J) (he : g e = e) :
    g ∈ autGroup J := by
  have hE : ∀ x, IsEffect (g x) ↔ IsEffect x := fun x => by
    rw [IsEffect, IsEffect, hg x]
    conv_lhs => rw [← he, ← map_sub, hg]
  have hI : ∀ c, IsIdem c → IsIdem (g c) := fun c hc => by
    have h0 : IsEffect c := ⟨hc.mem_cone, hc.compl.mem_cone⟩
    rw [isIdem_iff_extreme ((hE c).2 h0)]
    intro y h1 h2
    have h3 := (isIdem_iff_extreme h0).1 hc (g.symm y)
      ((hE _).1 (by simpa using h1)) ((hE _).1 (by simpa using h2))
    simpa using h3
  have hO : ∀ a b, IsIdem a → IsIdem b → a ∘ⱼ b = 0 → g a ∘ⱼ g b = 0 := fun a b ha hb h => by
    rw [orth_iff_add_le (hI a ha) (hI b hb), ← map_add]
    nth_rw 1 [← he]
    rw [← map_sub, hg]
    exact (orth_iff_add_le ha hb).1 h
  have hS : ∀ x, g x ∘ⱼ g x = g (x ∘ⱼ x) := fun x => by
    classical
    obtain ⟨n, F, a, rfl⟩ := exists_frame x
    have h : ∀ i j, g (F.c i) ∘ⱼ g (F.c j) = if i = j then g (F.c i) else 0 := fun i j => by
      split_ifs with hij
      · subst hij; exact hI _ (F.idem i)
      · exact hO _ _ (F.idem i) (F.idem j) (F.orth i j hij)
    rw [F.diag_mul]
    simp only [Frame.diag, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]
    simp [smul_smul]
  intro x y
  have h1 := hS (x + y)
  simp only [map_add, LinearMap.add_apply, hS x, hS y, jcomm (g y) (g x), jcomm y x] at h1
  have h2 : (2 : ℝ) • (g x ∘ⱼ g y) = (2 : ℝ) • g (x ∘ⱼ y) := by
    linear_combination (norm := module) h1
  exact (smul_right_injective J (two_ne_zero' ℝ) h2).symm

/-- `Aut(J) = Stab_G(e)`. -/
theorem mem_autGroup_iff {g : J ≃ₗ[ℝ] J} : g ∈ autGroup J ↔ g ∈ coneGroup J ∧ g e = e :=
  ⟨fun h => ⟨autGroup_le_coneGroup h, JAut.map_e ⟨g, h⟩⟩, fun h =>
    mem_autGroup_of_coneGroup h.1 h.2⟩

omit [EuclideanJordan J] [TraceForm J] in
/-- Positive definite operators with the same square are equal, if one of them is symmetric. -/
lemma eq_of_sq_eq {A B : J →ₗ[ℝ] J} (hA : A.IsSymmetric)
    (pA : ∀ v, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (pB : ∀ v, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ)
    (h : A ∘ₗ A = B ∘ₗ B) : A = B := by
  refine (hA.eigenvectorBasis rfl).toBasis.ext fun i => ?_
  rw [OrthonormalBasis.coe_toBasis]
  set v := hA.eigenvectorBasis rfl i with hv
  set t := hA.eigenvalues rfl i
  have h1 : A v = t • v := hA.apply_eigenvectorBasis rfl i
  have hv0 : v ≠ 0 := (hA.eigenvectorBasis rfl).orthonormal.ne_zero i
  have ht : 0 < t := by
    have h2 := pA v hv0
    rw [h1, inner_smul_left, RCLike.conj_to_real] at h2
    exact pos_of_mul_pos_left h2 real_inner_self_nonneg
  have h2 : B (B v) = (t * t) • v := by
    have := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply, h1, map_smul] at this
    rw [← this, smul_smul]
  by_contra h3
  have h4 : B v - t • v ≠ 0 := fun h5 => h3 (by rw [h1, ← sub_eq_zero.1 h5])
  have h5 := pB _ h4
  have h6 : B (B v - t • v) = -(t • (B v - t • v)) := by
    rw [map_sub, map_smul, h2]; module
  rw [h6, inner_neg_left, inner_smul_left, RCLike.conj_to_real] at h5
  have h7 : (0 : ℝ) ≤ ⟪B v - t • v, B v - t • v⟫_ℝ := real_inner_self_nonneg
  nlinarith

end GibbsChart
