/-
"Identity-Protected Recency Transport", Proposition 4.1 and Corollary 4.2 for the Albert algebra.

The fibre is the complexification `Cx Albert` of the Albert algebra. The projector `𝒬_g` of the
grading is `I ⊗ Q_g` on `L²(0, L; Cx Albert)`. The general facts are in `Grading.lean`, and the
algebra is in `AlbertGrading.lean`.

* An extension `H_B` commutes with all `𝒬_g` if and only if `B` commutes with all `I ⊗ Q_g`, and
  almost every self-adjoint `B` does not.
* `H^id` and the shadow `Sh_r` commute with all `𝒬_g`.
* So `Sh_r` preserves the degree of a field, and the values of the transported fields still satisfy
  the rule for the product and the selection rule for the cubic form.
-/
import RecencyTransport.AlbertGrading
import RecencyTransport.Complexify
import RecencyTransport.Grading

namespace RecencyTransport

open Set MeasureTheory
open WeightFourDatum (Albert)

variable {a b L : ℝ}

/-- `Q_g` on the complexified Albert algebra. -/
noncomputable def cQ (g : Bit3) : Cx Albert →L[ℂ] Cx Albert := Cx.lift (grQ g)

/-- `J_g ⊗ ℂ`. -/
noncomputable def cJ (g : Bit3) : Submodule ℂ (Cx Albert) := LinearMap.range (Cx.map (grQ g))

lemma mem_cJ {g : Bit3} {p : Cx Albert} : p ∈ cJ g ↔ p.re ∈ J g ∧ p.im ∈ J g := by
  rw [cJ, Cx.mem_range_map, grading.2.2.1]

/-- `Q_0` is not a multiple of the identity. -/
lemma cQ_ne_smul (c : ℂ) : cQ 0 ≠ c • 1 := by
  have h1 : ((1, 0, 0) : Bit3) ≠ 0 := by decide
  have h2 : ∀ g : Bit3, ∃ x ∈ J g, x ≠ 0 := fun g => by
    refine (Submodule.ne_bot_iff _).1 fun h => ?_
    have h3 := finrank_J g
    rw [h, finrank_bot] at h3
    split_ifs at h3
  obtain ⟨x, hx, hx0⟩ := h2 0
  obtain ⟨y, hy, hy0⟩ := h2 (1, 0, 0)
  refine Cx.lift_ne_smul (mem_J_iff.1 hx) hx0 ?_ hy0 c
  rw [grQ_of_mem hy, ite_eq_right h1.symm]

/-- **Proposition 4.1** for the grading of the Albert algebra: the extension `H_B` commutes with
every `𝒬_g` if and only if the boundary matrix `B` commutes with every `I ⊗ Q_g`. -/
theorem albert_grading_iff (hab : a < b) (α : ℝ) (B : Bd (Cx Albert) →ₗ[ℂ] Bd (Cx Albert)) :
    (∀ g, Commutes (HB α B a b) (liftQ (cQ g))) ↔ ∀ g, B ∘ₗ tId (cQ g) = tId (cQ g) ∘ₗ B :=
  grading_iff hab α B cQ

/-- **Proposition 4.1**: `H^id` and the shadow `Sh_r` commute with every `𝒬_g`. -/
theorem albert_protected (hL : 0 < L) (α : ℝ) (g : Bit3) :
    Commutes (Hid (Cx Albert) α L) (liftQ (cQ g)) ∧
    ∀ r, Sh (Cx Albert) α hL r ∘L liftQ (cQ g) = liftQ (cQ g) ∘L Sh (Cx Albert) α hL r :=
  ⟨(protected_commutes hL α _).1, (protected_commutes hL α _).2.2.2⟩

/-- **Proposition 4.1**: for almost every self-adjoint `B` the extension `H_B` does not commute with
all `𝒬_g`. -/
theorem albert_almost_all_leak (hab : a < b) (α : ℝ) [MeasurableSpace (SelfAdj (Cx Albert))]
    [BorelSpace (SelfAdj (Cx Albert))] (μ : Measure (SelfAdj (Cx Albert))) [μ.IsAddHaarMeasure] :
    ∀ᵐ B ∂μ, ∃ g, ¬ Commutes (HB α B.1.toLinearMap a b) (liftQ (cQ g)) :=
  (almost_all_leak hab α ⟨0, cQ_ne_smul⟩ μ).2.2

/-! ### The selection rule -/

/-- The complex bilinear extension of the Jordan product. -/
noncomputable def cmul (p q : Cx Albert) : Cx Albert :=
  Cx.mk (p.re * q.re - p.im * q.im) (p.re * q.im + p.im * q.re)

/-- The complex trilinear extension of the cubic form `d`. -/
noncomputable def ccub (p q s : Cx Albert) : ℂ :=
  ⟨cub p.re q.re s.re - cub p.re q.im s.im - cub p.im q.re s.im - cub p.im q.im s.re,
    cub p.im q.re s.re + cub p.re q.im s.re + cub p.re q.re s.im - cub p.im q.im s.im⟩

/-- `cmul` extends the Jordan product of the real algebra, and it is `ℂ`-bilinear and
commutative. -/
theorem cmul_spec (c : ℂ) (p p' q : Cx Albert) (x y : Albert) :
    cmul (Cx.incl x) (Cx.incl y) = Cx.incl (x * y) ∧
    cmul (c • p + p') q = c • cmul p q + cmul p' q ∧ cmul p q = cmul q p := by
  refine ⟨?_, ?_, ?_⟩
  · exact Cx.ext (by simp [cmul]) (by simp [cmul])
  · refine Cx.ext ?_ ?_
    · simp only [cmul, Cx.mk_re, Cx.mk_im, Cx.add_re, Cx.add_im, Cx.smul_re, Cx.smul_im, add_mul,
        sub_mul, smul_mul_assoc]
      module
    · simp only [cmul, Cx.mk_re, Cx.mk_im, Cx.add_re, Cx.add_im, Cx.smul_re, Cx.smul_im, add_mul,
        sub_mul, smul_mul_assoc]
      module
  · rw [cmul, cmul, mul_comm p.re, mul_comm p.im, mul_comm p.re, mul_comm p.im, add_comm (q.im * _)]

/-- `ccub` extends the polarization `d` of the cubic norm of the real algebra, and it is
`ℂ`-trilinear and symmetric. -/
theorem ccub_spec (c : ℂ) (p p' q s : Cx Albert) (x y z : Albert) :
    ccub (Cx.incl x) (Cx.incl y) (Cx.incl z) = cub x y z ∧
    ccub (c • p + p') q s = c * ccub p q s + ccub p' q s ∧
    ccub p q s = ccub q p s ∧ ccub p q s = ccub p s q := by
  have h0 : ∀ y z, cub 0 y z = 0 := fun y z => by simpa using cub_smul_left 0 0 y z
  have h1 : ∀ x y z, cub x y z = cub y x z := fun x y z => (cub_linear 0 x x y z).2.1
  have h2 : ∀ x y z, cub x y z = cub x z y := fun x y z => (cub_linear 0 x x y z).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 : ∀ x z, cub x 0 z = 0 := fun x z => by rw [h1, h0]
    have h4 : ∀ x y, cub x y 0 = 0 := fun x y => by rw [h2, h3]
    apply Complex.ext <;> simp [ccub, h0, h3, h4]
  · apply Complex.ext
    · simp only [ccub, Cx.add_re, Cx.add_im, Cx.smul_re, Cx.smul_im, cub_add_left, cub_sub_left,
        cub_smul_left, Complex.add_re, Complex.mul_re]
      ring
    · simp only [ccub, Cx.add_re, Cx.add_im, Cx.smul_re, Cx.smul_im, cub_add_left, cub_sub_left,
        cub_smul_left, Complex.add_im, Complex.mul_im]
      ring
  · apply Complex.ext
    · simp only [ccub]
      rw [h1 p.re q.re, h1 p.re q.im, h1 p.im q.re, h1 p.im q.im]; ring
    · simp only [ccub]
      rw [h1 p.im q.re, h1 p.re q.im, h1 p.re q.re, h1 p.im q.im]; ring
  · apply Complex.ext
    · simp only [ccub]
      rw [h2 _ q.re s.re, h2 _ q.im s.im, h2 _ q.re s.im, h2 _ q.im s.re]; ring
    · simp only [ccub]
      rw [h2 _ q.re s.re, h2 _ q.im s.re, h2 _ q.re s.im, h2 _ q.im s.im]; ring

lemma cmul_mem {g h : Bit3} {p q : Cx Albert} (hp : p ∈ cJ g) (hq : q ∈ cJ h) :
    cmul p q ∈ cJ (g + h) := by
  rw [mem_cJ] at hp hq ⊢
  exact ⟨sub_mem (J_mul hp.1 hq.1) (J_mul hp.2 hq.2), add_mem (J_mul hp.1 hq.2) (J_mul hp.2 hq.1)⟩

lemma ccub_eq_zero {g h l : Bit3} (hs : g + h + l ≠ 0) {p q s : Cx Albert} (hp : p ∈ cJ g)
    (hq : q ∈ cJ h) (hr : s ∈ cJ l) : ccub p q s = 0 := by
  rw [mem_cJ] at hp hq hr
  have h1 := fun {x y z : Albert} hx hy hz => selection_rule (x := x) (y := y) (z := z) hs hx hy hz
  apply Complex.ext
  · simp only [ccub, h1 hp.1 hq.1 hr.1, h1 hp.1 hq.2 hr.2, h1 hp.2 hq.1 hr.2, h1 hp.2 hq.2 hr.1,
      Complex.zero_re, sub_zero]
  · simp only [ccub, h1 hp.2 hq.1 hr.1, h1 hp.1 hq.2 hr.1, h1 hp.1 hq.1 hr.2, h1 hp.2 hq.2 hr.2,
      Complex.zero_im, sub_zero, add_zero]

/-- **Corollary 4.2.** Let `u`, `v`, `w` be fields of the degrees `g`, `h`, `l`. The shadow `Sh_r`
preserves the degree. The product of the transported fields `Sh_r u` and `Sh_r v` has degree
`g + h`, and `d(Sh_r u, Sh_r v, Sh_r w) = 0` unless `g + h + l = 0`. All this holds at almost every
`t`. The algebraic part is `J_mul` and `selection_rule`. -/
theorem selection_transport (hL : 0 < L) (α : ℝ) (r : ℕ) {g h l : Bit3}
    {u v w : L2 0 L (Cx Albert)} (hu : ∀ᵐ t ∂iv 0 L, u t ∈ cJ g) (hv : ∀ᵐ t ∂iv 0 L, v t ∈ cJ h)
    (hw : ∀ᵐ t ∂iv 0 L, w t ∈ cJ l) :
    (∀ᵐ t ∂iv 0 L, Sh (Cx Albert) α hL r u t ∈ cJ g) ∧
    (∀ᵐ t ∂iv 0 L,
      cmul (Sh (Cx Albert) α hL r u t) (Sh (Cx Albert) α hL r v t) ∈ cJ (g + h)) ∧
    (g + h + l ≠ 0 → ∀ᵐ t ∂iv 0 L, ccub (Sh (Cx Albert) α hL r u t)
      (Sh (Cx Albert) α hL r v t) (Sh (Cx Albert) α hL r w t) = 0) := by
  have h1 := (protected_invariant hL α (cJ g) hu).2.2 r
  have h2 := (protected_invariant hL α (cJ h) hv).2.2 r
  have h3 := (protected_invariant hL α (cJ l) hw).2.2 r
  refine ⟨h1, ?_, fun hs => ?_⟩
  · filter_upwards [h1, h2] with t ht1 ht2 using cmul_mem ht1 ht2
  · filter_upwards [h1, h2, h3] with t ht1 ht2 ht3 using ccub_eq_zero hs ht1 ht2 ht3

end RecencyTransport
