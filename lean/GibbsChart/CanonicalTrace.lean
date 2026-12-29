/-
"Softmax Beyond the Simplex", Section 2, the canonical trace inner product.

Definition 2.1 asks for some inner product for which every `L x` is self-adjoint; the paper then
passes to the canonical one, `⟨x, y⟩ = tr (x ∘ y)`, with `tr` the sum of the eigenvalues, and cites
its existence. It is proved here, so that the class `TraceForm`, which later files assume, excludes
no algebra: every finite-dimensional Euclidean Jordan algebra `J` has a copy `Canon J`, with the
same vector space and product, whose inner product is the canonical one.

Idea of the proof. Two primitive idempotents of a frame with a nonzero Peirce block between them
have the same norm, and so have two primitive idempotents with nonzero inner product. So the
elements `E_t`, the sum of the members of a fixed frame with norm squared `t`, are central, and
`⟨w ∘ x, y⟩` with `w = ∑ t⁻¹ E_t` is the canonical inner product.
-/
import GibbsChart.FramePeirce
import Mathlib.Analysis.InnerProductSpace.Basic

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J]

/-- Two members of a frame with a nonzero Peirce block between them have the same norm. -/
lemma Frame.norm_eq_of_blk {ι : Type*} [Fintype ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J}
    (hz : z ∈ F.blk i j) (h0 : z ≠ 0) : ⟪F.c i, F.c i⟫_ℝ = ⟪F.c j, F.c j⟫_ℝ := by
  classical
  have hzi : ∀ {i j : ι}, i ≠ j → z ∈ F.blk i j →
      ∃ a : ℝ, F.c i ∘ⱼ (z ∘ⱼ z) = a • F.c i ∧ a * ⟪F.c i, F.c i⟫_ℝ = ⟪z, z⟫_ℝ / 2 := by
    intro i j hij hz
    have hz' : z ∈ V (1 / 2) (F.c i) := mem_V.2 (mem_blk.1 hz).1
    obtain ⟨a, ha⟩ := (F.prim i).eq_smul ((F.idem i).half_mul_half hz' hz')
    refine ⟨a, ha, ?_⟩
    calc a * ⟪F.c i, F.c i⟫_ℝ = ⟪F.c i ∘ⱼ (z ∘ⱼ z), F.c i⟫_ℝ := by rw [ha, inner_smul_left]; rfl
      _ = ⟪z, z ∘ⱼ F.c i⟫_ℝ := by rw [inner_L, F.sq, inner_L]
      _ = ⟪z, z⟫_ℝ / 2 := by
        rw [jcomm, (mem_blk.1 hz).1, inner_smul_right]; ring
  obtain ⟨a, ha, ha'⟩ := hzi hij hz
  obtain ⟨b, hb, hb'⟩ := hzi hij.symm (F.blk_comm i j ▸ hz)
  have hzz : 0 < ⟪z, z⟫_ℝ := real_inner_self_pos.2 h0
  have h1 : z ∘ⱼ z = a • F.c i + b • F.c j := by
    have e1 : ∀ k, k ≠ i ∧ k ≠ j → F.c k ∘ⱼ (z ∘ⱼ z) = 0 := fun k hk => by
      have e2 : z ∈ V 0 (F.c k) := mem_V_zero.2 (F.c_mul_blk_eq_zero hij hk.1 hk.2 hz)
      exact mem_V_zero.1 ((F.idem k).mul_mem (Or.inr e2) e2)
    calc z ∘ⱼ z = (∑ k, F.c k) ∘ⱼ (z ∘ⱼ z) := by rw [F.sum_eq, e_jmul]
      _ = ∑ k, F.c k ∘ⱼ (z ∘ⱼ z) := by rw [map_sum, LinearMap.sum_apply]
      _ = a • F.c i + b • F.c j := by
        rw [← sum_subset (subset_univ {i, j}) fun k _ hk => e1 k (by simpa using hk),
          sum_pair hij, ha, hb]
  have h2 : z ∘ⱼ (z ∘ⱼ z) = ((a + b) / 2) • z := by
    rw [h1, map_add, map_smul, map_smul, jcomm z, jcomm z, (mem_blk.1 hz).1, (mem_blk.1 hz).2]
    module
  have h3 : (z ∘ⱼ z) ∘ⱼ (z ∘ⱼ z) = z ∘ⱼ (z ∘ⱼ (z ∘ⱼ z)) := by
    have := jpow_add z 2 2
    rw [jpow_two] at this
    rw [← this]; simp [jpow_succ]
  have h4 : F.c i ∘ⱼ ((z ∘ⱼ z) ∘ⱼ (z ∘ⱼ z)) = (a * a) • F.c i := by
    have e1 : F.c j ∘ⱼ F.c i = 0 := F.orth j i hij.symm
    have e2 : F.c i ∘ⱼ F.c j = 0 := F.orth i j hij
    rw [h1]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, F.sq, e1, e2,
      smul_zero, add_zero, zero_add]
    module
  rw [h3, h2, map_smul, map_smul, ha, smul_smul] at h4
  have h5 : (a + b) / 2 * a = a * a := smul_left_injective ℝ (F.prim i).ne_zero h4
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at ha'; linarith
  have h6 : a = b := by
    have := mul_right_cancel₀ ha0 h5
    linarith
  rw [← hb', ← h6] at ha'
  exact mul_left_cancel₀ ha0 ha'

/-- Two primitive idempotents with nonzero inner product have the same norm. -/
lemma IsPrim.norm_eq_of_inner {c d : J} (hc : IsPrim c) (hd : IsPrim d) (h : ⟪c, d⟫_ℝ ≠ 0) :
    ⟪c, c⟫_ℝ = ⟪d, d⟫_ℝ := by
  have key : ∀ {c d : J}, IsPrim c → IsPrim d → ∃ a : ℝ,
      a * ⟪c, c⟫_ℝ = ⟪c, d⟫_ℝ ∧ 2 * ⟪c ∘ⱼ d, c ∘ⱼ d⟫_ℝ = ⟪c, d⟫_ℝ + a * ⟪c, d⟫_ℝ := by
    intro c d hc hd
    have h1 : c ∘ⱼ P c d = P c d := by
      rw [P_apply, hc.sq]
      have := hc.idem.cubic d
      simp only [map_sub, map_smul]
      linear_combination (norm := module) this
    obtain ⟨a, ha⟩ := hc.eq_smul h1
    refine ⟨a, ?_, ?_⟩
    · have h2 := P_symmetric c d c
      rw [ha, inner_smul_left, P_apply, hc.sq, hc.sq, (by module : (2 : ℝ) • c - c = c)] at h2
      exact h2.trans (real_inner_comm _ _)
    · rw [P_apply, hc.sq] at ha
      have h2 : ⟪d, (2 : ℝ) • (c ∘ⱼ (c ∘ⱼ d))⟫_ℝ = ⟪d, a • c + c ∘ⱼ d⟫_ℝ := by
        rw [← ha]; congr 1; module
      have h3 : ⟪d, c ∘ⱼ d⟫_ℝ = ⟪c, d⟫_ℝ := by rw [← inner_L, jcomm, inner_L, hd.sq]
      rw [inner_smul_right, ← inner_L, inner_add_right, inner_smul_right, h3,
        real_inner_comm c d] at h2
      linarith
  obtain ⟨a, ha, ha'⟩ := key hc hd
  obtain ⟨b, hb, hb'⟩ := key hd hc
  rw [jcomm d c, real_inner_comm c d] at hb'
  rw [real_inner_comm c d] at hb
  have h1 : a = b := mul_right_cancel₀ h (by linarith)
  have ha0 : a ≠ 0 := fun h' => h (by rw [← ha, h', zero_mul])
  rw [← hb, ← h1] at ha
  exact mul_left_cancel₀ ha0 ha

omit [FiniteDimensional ℝ J] in
/-- An idempotent without Peirce space for the eigenvalue `1/2` is central, and a primitive
idempotent lies below it or is orthogonal to it. -/
lemma IsPrim.central_mul {E d : J} (hE : ∀ v, E ∘ⱼ (E ∘ⱼ v) = E ∘ⱼ v) (hE' : IsIdem E)
    (hd : IsPrim d) : E ∘ⱼ d = 0 ∨ E ∘ⱼ d = d := by
  have hc : ∀ a v, E ∘ⱼ (a ∘ⱼ v) = a ∘ⱼ (E ∘ⱼ v) := fun a v =>
    LinearMap.congr_fun (commute_of_idem hE' (hE a)) v
  have h1 : d ∘ⱼ (E ∘ⱼ d) = E ∘ⱼ d := by rw [← hc, hd.sq]
  have h2 : (E ∘ⱼ d) ∘ⱼ (E ∘ⱼ d) = E ∘ⱼ d := by rw [← hc, jcomm (E ∘ⱼ d) d, h1, hE]
  have h3 : IsIdem (d - E ∘ⱼ d) := by
    change (d - E ∘ⱼ d) ∘ⱼ (d - E ∘ⱼ d) = _
    rw [map_sub, LinearMap.map_sub₂, LinearMap.map_sub₂, hd.sq, h2, jcomm (E ∘ⱼ d) d, h1]
    module
  rcases hd.indec (E ∘ⱼ d) (d - E ∘ⱼ d) h2 h3 (by rw [map_sub, h2, jcomm, h1, sub_self])
    (by module) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h).symm

omit [FiniteDimensional ℝ J] in
/-- An idempotent `c ≠ 0` whose Peirce space for the eigenvalue one is the line of `c` is
primitive. -/
lemma isPrim_of_line {c : J} (h : IsIdem c) (h0 : c ≠ 0)
    (h1 : ∀ x, c ∘ⱼ x = x → ∃ t : ℝ, x = t • c) : IsPrim c := by
  refine ⟨h, h0, fun a b ha hb hab hc => ?_⟩
  have h2 : a ∘ⱼ a = a := ha
  have h2' : c ∘ⱼ c = c := h
  obtain ⟨t, rfl⟩ := h1 a (by rw [← hc, LinearMap.map_add₂, h2, jcomm b a, hab, add_zero])
  rw [map_smul, LinearMap.map_smul₂, h2', smul_smul] at h2
  have h3 : t * t = t := smul_left_injective ℝ h0 h2
  have h3' : t = 0 ∨ t = 1 := by
    rcases mul_eq_zero.1 (by linarith : t * (t - 1) = 0) with h | h
    exacts [.inl h, .inr (sub_eq_zero.1 h)]
  rcases h3' with h4 | h4
  · left; rw [h4, zero_smul]
  · right
    rw [h4, one_smul] at hc
    simpa using hc

/-- The inner product is the canonical trace form as soon as the members of one Jordan frame have
norm one. -/
theorem traceForm_of_frame {ι : Type*} [Fintype ι] (F : Frame J ι)
    (h : ∀ i, ⟪F.c i, F.c i⟫_ℝ = 1) : TraceForm J := {
  prim_norm d hd := by
    have h1 : 0 < ∑ i, ⟪F.c i, d⟫_ℝ := by
      rw [← _root_.sum_inner, F.sum_eq]
      have h2 : ⟪(e : J), d⟫_ℝ = ⟪d, d⟫_ℝ := by
        conv_lhs => rw [← hd.sq]
        rw [← inner_L, jcomm, e_jmul]
      rw [h2]; exact real_inner_self_pos.2 hd.ne_zero
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    rw [← (F.prim i).norm_eq_of_inner hd hi, h i] }

/-- Every finite-dimensional Euclidean Jordan algebra has a canonical inner product: a symmetric,
positive definite, associative form with `B(c, c) = 1` for every primitive idempotent `c`. -/
theorem exists_canonical_form : ∃ B : J →ₗ[ℝ] J →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
    (∀ x, x ≠ 0 → 0 < B x x) ∧ (∀ x y z, B (x ∘ⱼ y) z = B y (x ∘ⱼ z)) ∧
    ∀ c, IsPrim c → B c c = 1 := by
  classical
  obtain ⟨n, F, -, -⟩ := exists_frame (0 : J)
  set ν : Fin n → ℝ := fun i => ⟪F.c i, F.c i⟫_ℝ with hν
  have hν0 : ∀ i, 0 < ν i := fun i => real_inner_self_pos.2 (F.prim i).ne_zero
  set S := univ.image ν with hS
  let χ : ℝ → Fin n → ℝ := fun t i => if ν i = t then 1 else 0
  let E : ℝ → J := fun t => F.diag (χ t)
  have hχ : ∀ t i, χ t i * χ t i = χ t i := fun t i => by
    simp only [χ]; split_ifs <;> simp
  have hEi : ∀ t, IsIdem (E t) := fun t => by
    change F.diag _ ∘ⱼ F.diag _ = F.diag _
    rw [F.diag_mul]; congr 1; funext i; exact hχ t i
  have hEc : ∀ t v, E t ∘ⱼ (E t ∘ⱼ v) = E t ∘ⱼ v := fun t => by
    have h1 : L (E t) ∘ₗ L (E t) = L (E t) := by
      refine Frame.linearMap_ext (F := F) (fun i => ?_) fun i j hij v hv => ?_
      · change F.diag _ ∘ⱼ (F.diag _ ∘ⱼ F.c i) = F.diag _ ∘ⱼ F.c i
        rw [F.diag_mul_c, map_smul, F.diag_mul_c, smul_smul, hχ]
      · change F.diag _ ∘ⱼ (F.diag _ ∘ⱼ v) = F.diag _ ∘ⱼ v
        rcases eq_or_ne v 0 with rfl | h0
        · simp
        have h2 : χ t j = χ t i := by simp only [χ]; rw [hν]; simp only [F.norm_eq_of_blk hij hv h0]
        rw [F.diag_mul_blk hij _ hv, map_smul, F.diag_mul_blk hij _ hv, smul_smul, h2,
          add_self_div_two, hχ]
    exact fun v => LinearMap.congr_fun h1 v
  have hcomm : ∀ t a v, E t ∘ⱼ (a ∘ⱼ v) = a ∘ⱼ (E t ∘ⱼ v) := fun t a v =>
    LinearMap.congr_fun (commute_of_idem (hEi t) (hEc t a)) v
  have hsum : ∑ t ∈ S, E t = e := by
    simp only [E, F.diag_def]
    rw [sum_comm, ← F.sum_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_smul, sum_eq_single (ν i)]
    · simp [χ]
    · intro t _ ht; simp only [χ]; rw [ite_eq_right ht.symm]
    · intro h; exact absurd (mem_image_of_mem ν (mem_univ i)) h
  have hSpos : ∀ t ∈ S, 0 < t := fun t ht => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 ht; exact hν0 i
  -- the form
  let B : J →ₗ[ℝ] J →ₗ[ℝ] ℝ :=
    ∑ t ∈ S, t⁻¹ • ((innerₗ J : J →ₗ[ℝ] J →ₗ[ℝ] ℝ) ∘ₗ L (E t))
  have hB : ∀ x y, B x y = ∑ t ∈ S, t⁻¹ * ⟪E t ∘ⱼ x, y⟫_ℝ := fun x y => by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      innerₗ_apply_apply, smul_eq_mul]
  refine ⟨B, fun x y => ?_, fun x hx => ?_, fun x y z => ?_, fun c hc => ?_⟩
  · rw [hB, hB]
    exact sum_congr rfl fun t _ => by rw [inner_L, real_inner_comm]
  · rw [hB]
    have h1 : ∀ t ∈ S, 0 ≤ t⁻¹ * ⟪E t ∘ⱼ x, x⟫_ℝ := fun t ht =>
      mul_nonneg (inv_pos.2 (hSpos t ht)).le ((hEi t).inner_mul_self_nonneg x)
    refine lt_of_le_of_ne (sum_nonneg h1) fun h0 => hx ?_
    have h2 := (sum_eq_zero_iff_of_nonneg h1).1 h0.symm
    rw [← e_jmul x, ← hsum, map_sum, LinearMap.sum_apply]
    refine sum_eq_zero fun t ht => (hEi t).inner_mul_self_eq_zero ?_
    exact (mul_eq_zero.1 (h2 t ht)).resolve_left (inv_pos.2 (hSpos t ht)).ne'
  · rw [hB, hB]
    exact sum_congr rfl fun t _ => by rw [hcomm, inner_L]
  · obtain ⟨i, hi⟩ : ∃ i, ⟪F.c i, c⟫_ℝ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : ⟪c, c⟫_ℝ = 0 := by
        rw [hc.idem.norm_sq, tr, real_inner_comm, ← F.sum_eq, _root_.sum_inner]
        exact sum_eq_zero fun i _ => hcon i
      exact hc.ne_zero (inner_self_eq_zero.1 h1)
    have h1 : ν i = ⟪c, c⟫_ℝ := (F.prim i).norm_eq_of_inner hc hi
    have h2 : E (ν i) ∘ⱼ c = c := by
      refine (hc.central_mul (hEc _) (hEi _)).resolve_left fun h => hi ?_
      have h3 : F.c i = E (ν i) ∘ⱼ F.c i := by
        change _ = F.diag _ ∘ⱼ _
        rw [F.diag_mul_c]; simp [χ]
      rw [h3, inner_L, h, inner_zero_right]
    have h4 : ∀ t ∈ S, t ≠ ν i → t⁻¹ * ⟪E t ∘ⱼ c, c⟫_ℝ = 0 := fun t _ ht => by
      have h5 : E t ∘ⱼ E (ν i) = 0 := by
        change F.diag _ ∘ⱼ F.diag _ = 0
        rw [F.diag_mul, F.diag_def]
        refine sum_eq_zero fun k _ => ?_
        have : (χ t * χ (ν i)) k = 0 := by
          change χ t k * χ (ν i) k = 0
          simp only [χ]
          by_cases h6 : ν k = t
          · rw [ite_eq_right (show ¬ ν k = ν i from fun h7 => ht (h6.symm.trans h7)), mul_zero]
          · rw [ite_eq_right h6, zero_mul]
        rw [this, zero_smul]
      rw [(hEi _).mul_of_orth h5 h2, inner_zero_left, mul_zero]
    rw [hB, sum_eq_single_of_mem (ν i) (mem_image_of_mem ν (mem_univ i)) h4, h2, ← h1,
      inv_mul_cancel₀ (hν0 i).ne']

/-! ### The algebra with its canonical inner product -/

variable (J) in
/-- The Euclidean Jordan algebra `J` with its canonical inner product. -/
def Canon : Type _ := J

namespace Canon

noncomputable instance : AddCommGroup (Canon J) := inferInstanceAs (AddCommGroup J)
noncomputable instance : Module ℝ (Canon J) := inferInstanceAs (Module ℝ J)
instance : FiniteDimensional ℝ (Canon J) := inferInstanceAs (FiniteDimensional ℝ J)

/-- The canonical form of `exists_canonical_form`. -/
noncomputable def form : J →ₗ[ℝ] J →ₗ[ℝ] ℝ := exists_canonical_form.choose

lemma form_spec : (∀ x y : J, form x y = form y x) ∧ (∀ x : J, x ≠ 0 → 0 < form x x) ∧
    (∀ x y z : J, form (x ∘ⱼ y) z = form y (x ∘ⱼ z)) ∧ ∀ c : J, IsPrim c → form c c = 1 :=
  exists_canonical_form.choose_spec

/-- The inner product core of the canonical form. -/
@[instance_reducible] noncomputable def core : InnerProductSpace.Core ℝ (Canon J) where
  inner x y := form (J := J) x y
  conj_inner_symm x y := (form_spec (J := J)).1 y x
  re_inner_nonneg x := by
    by_cases h : x = 0
    · subst h; exact (LinearMap.map_zero₂ (form (J := J)) (0 : J)).ge
    · exact ((form_spec (J := J)).2.1 x h).le
  add_left x y z := LinearMap.map_add₂ (form (J := J)) x y z
  smul_left x y r := LinearMap.map_smul₂ (form (J := J)) r x y
  definite x h := by
    by_contra h0
    exact ((form_spec (J := J)).2.1 x h0).ne' h

noncomputable instance : NormedAddCommGroup (Canon J) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ (Canon J) := .ofCore core.toCore

/-- The identity map `J → Canon J`. -/
def equiv : J ≃ₗ[ℝ] Canon J := LinearEquiv.refl ℝ J

lemma inner_eq (x y : J) : ⟪equiv x, equiv y⟫_ℝ = form x y := rfl

noncomputable instance : EuclideanJordan (Canon J) where
  L := (L : J →ₗ[ℝ] J →ₗ[ℝ] J)
  e := (e : J)
  comm' := EuclideanJordan.comm' (J := J)
  one' := EuclideanJordan.one' (J := J)
  jordan' := EuclideanJordan.jordan' (J := J)
  symm' := (form_spec (J := J)).2.2.1

/-- The product of `Canon J` is the product of `J`. -/
lemma equiv_mul (x y : J) : equiv (x ∘ⱼ y) = equiv x ∘ⱼ equiv y := rfl

lemma equiv_e : equiv (e : J) = e := rfl

instance : TraceForm (Canon J) where
  prim_norm := fun c hc => (form_spec (J := J)).2.2.2 c ⟨hc.idem, hc.ne_zero, hc.indec⟩

end Canon

/-- The canonical trace: on `Canon J`, `tr x` is the sum of the eigenvalues of `x`, in every frame.
In particular that sum does not depend on the frame, and `⟨x, y⟩ = tr (x ∘ y)`. -/
theorem canonical_trace {ι : Type*} [Fintype ι] (F : Frame J ι) (a : ι → ℝ) (x y : J) :
    tr (Canon.equiv (F.diag a)) = ∑ i, a i ∧
      ⟪Canon.equiv x, Canon.equiv y⟫_ℝ = tr (Canon.equiv (x ∘ⱼ y)) := by
  refine ⟨?_, by rw [Canon.equiv_mul, inner_eq_tr]⟩
  rw [F.diag_def, map_sum, tr_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : IsPrim (Canon.equiv (F.c i)) :=
    ⟨(F.prim i).idem, (F.prim i).ne_zero, (F.prim i).indec⟩
  rw [map_smul, tr_smul, h.tr, mul_one]

end GibbsChart
