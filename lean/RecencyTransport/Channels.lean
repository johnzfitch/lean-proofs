/-
"Identity-Protected Recency Transport", Corollary 4.3: the channels `26 ⊕ 273 ⊕ 1053` of `𝔣₄ ⊗ V`
under the transport.

The space `T = 𝔣₄ ⊗ V`, the group `F₄`, the channel projectors `Π_R` and the map `𝒪` are taken
from the library `WeightFourDatum`. The fibre is the complexification `Cx T`.

The last statement of the corollary, on the self-adjoint boundary matrices that commute with `F₄`,
is obtained from the theorem that the real endomorphisms of `T` commuting with `F₄` are the
combinations of the `Π_R`. It is extended to complex endomorphisms and then applied to the four
blocks of the boundary matrix.
-/
import RecencyTransport.Complexify
import RecencyTransport.Grading
import WeightFourDatum.Commutant

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate
open WeightFourDatum (T F4 Pi26 Pi273 Pi1053 Ch26 Ch273 Ch1053 ObL)

variable {a b L : ℝ}

/-- The projectors `Π₂₆`, `Π₂₇₃`, `Π₁₀₅₃`, with the index `0`, `1`, `2`. -/
noncomputable def chP : Fin 3 → T →ₗ[ℝ] T := ![Pi26, Pi273, Pi1053]

/-- `Π_R` on the complexification. -/
noncomputable def cP (R : Fin 3) : Cx T →L[ℂ] Cx T := Cx.lift (chP R)

/-- The action of `F₄` on the complexification. -/
noncomputable def cF4 (g : F4) : Cx T →L[ℂ] Cx T := Cx.lift (F4.onT g)

lemma chP_symm (R : Fin 3) : (chP R).IsSymmetric := by
  obtain ⟨h0, h1, h2⟩ := WeightFourDatum.projectors_symm
  fin_cases R
  exacts [h0, h1, h2]

/-! ### The channels under the transport -/

/-- **Corollary 4.3**, the criterion: `H_B` preserves the channels if and only if `B` commutes with
`I ⊗ Π_R` for each `R`. -/
theorem channels_iff (hab : a < b) (α : ℝ) (B : Bd (Cx T) →ₗ[ℂ] Bd (Cx T)) :
    (∀ R, Commutes (HB α B a b) (liftQ (cP R))) ↔ ∀ R, B ∘ₗ tId (cP R) = tId (cP R) ∘ₗ B :=
  grading_iff hab α B cP

/-- **Corollary 4.3**: `H^id` and the shadow `Sh_r` commute with every `Π_R`. -/
theorem channels_protected (hL : 0 < L) (α : ℝ) (R : Fin 3) :
    Commutes (Hid (Cx T) α L) (liftQ (cP R)) ∧
    ∀ r, Sh (Cx T) α hL r ∘L liftQ (cP R) = liftQ (cP R) ∘L Sh (Cx T) α hL r :=
  ⟨(protected_commutes hL α _).1, (protected_commutes hL α _).2.2.2⟩

/-- The complexified image of `𝒪`. -/
noncomputable def cIm : Submodule ℂ (Cx T) := LinearMap.range (Cx.map ObL)

/-- `im 𝒪 = 273 ⊕ 1053`. -/
lemma mem_cIm {p : Cx T} : p ∈ cIm ↔ p.re ∈ Ch273 ⊔ Ch1053 ∧ p.im ∈ Ch273 ⊔ Ch1053 := by
  rw [cIm, Cx.mem_range_map, WeightFourDatum.range_ObL, WeightFourDatum.ker_q]

/-- **Corollary 4.3**: `im 𝒪 = 273 ⊕ 1053` is invariant under the transport. If the values of `u`
lie in it almost everywhere, then so do the values of `Sh_r u` and of `F(H^id) u`. -/
theorem image_invariant (hL : 0 < L) (α : ℝ) {u : L2 0 L (Cx T)}
    (hu : ∀ᵐ t ∂iv 0 L, u t ∈ cIm) :
    (∀ F, BddSpec α α 0 L F → ∀ᵐ t ∂iv 0 L, fc (Cx T) α α hL F u t ∈ cIm) ∧
    ∀ r, ∀ᵐ t ∂iv 0 L, Sh (Cx T) α hL r u t ∈ cIm :=
  ⟨(protected_invariant hL α cIm hu).1, (protected_invariant hL α cIm hu).2.2⟩

/-! ### The invariant boundary matrices -/

/-- **Corollary 4.3**: the complex endomorphisms of `T ⊗ ℂ` that commute with `F₄` are the complex
linear combinations of the three projectors. -/
theorem commutant_complex (Φ : Cx T →ₗ[ℂ] Cx T) : (∀ g p, Φ (cF4 g p) = cF4 g (Φ p)) ↔
    ∃ c : Fin 3 → ℂ, ∀ p, Φ p = ∑ R, c R • cP R p := by
  have key : ∀ g (S : T →ₗ[ℝ] T), S ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053} →
      ∀ t, S (F4.onT g t) = F4.onT g (S t) := fun g S hS t =>
    (WeightFourDatum.commutant S).2 hS g t
  constructor
  · intro h
    have h1 : ∀ g x, Φ (Cx.incl (F4.onT g x)) = cF4 g (Φ (Cx.incl x)) := fun g x => by
      rw [← h]
      refine congrArg Φ (Cx.ext rfl ?_)
      rw [Cx.incl_im, cF4, Cx.lift_im, Cx.incl_im, map_zero]
    have h2 := (WeightFourDatum.commutant (Cx.reP Φ)).1 fun g t => by
      rw [Cx.reP_apply, h1]; rfl
    have h3 := (WeightFourDatum.commutant (Cx.imP Φ)).1 fun g t => by
      rw [Cx.imP_apply, h1]; rfl
    obtain ⟨x0, x1, x2, hx⟩ := Submodule.mem_span_triple.1 h2
    obtain ⟨y0, y1, y2, hy⟩ := Submodule.mem_span_triple.1 h3
    refine ⟨![⟨x0, y0⟩, ⟨x1, y1⟩, ⟨x2, y2⟩], fun p => ?_⟩
    rw [Cx.eq_reP_add_imP Φ p, Fin.sum_univ_three, ← hx, ← hy]
    refine Cx.ext ?_ ?_
    · simp only [Cx.add_re, Cx.map_re, Cx.smul_re, Cx.map_im, Complex.I_re, Complex.I_im, cP,
        Cx.lift_re, Cx.lift_im, chP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        LinearMap.add_apply, LinearMap.smul_apply]
      module
    · simp only [Cx.add_im, Cx.map_re, Cx.smul_im, Cx.map_im, Complex.I_re, Complex.I_im, cP,
        Cx.lift_re, Cx.lift_im, chP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        LinearMap.add_apply, LinearMap.smul_apply]
      module
  · rintro ⟨c, hc⟩ g p
    have h1 : ∀ R p, cP R (cF4 g p) = cF4 g (cP R p) := fun R p => by
      have h2 : chP R ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053} := Submodule.subset_span <| by
        fin_cases R <;> simp [chP]
      exact Cx.ext (key g _ h2 _) (key g _ h2 _)
    simp only [hc, h1, map_sum, map_smul]

/-- The three projectors are independent over `ℂ`. -/
lemma cP_independent {c : Fin 3 → ℂ} (h : ∀ p, ∑ R, c R • cP R p = 0) : c = 0 := by
  have h1 := Fintype.linearIndependent_iff.1 WeightFourDatum.projectors_independent
  have h2 : ∀ x : T, (∑ R, (c R).re • chP R x) = 0 ∧ (∑ R, (c R).im • chP R x) = 0 := fun x => by
    have h3 := h (Cx.incl x)
    rw [Fin.sum_univ_three] at h3
    constructor
    · rw [Fin.sum_univ_three]
      simpa [cP] using congrArg Cx.re h3
    · rw [Fin.sum_univ_three]
      simpa [cP] using congrArg Cx.im h3
  have h3 := h1 (fun R => (c R).re) (LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]; exact (h2 x).1)
  have h4 := h1 (fun R => (c R).im) (LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]; exact (h2 x).2)
  exact funext fun R => Complex.ext (h3 R) (h4 R)

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The operator `M ⊗ Q` on `ℂ² ⊗ E`. -/
def matT (M : Matrix (Fin 2) (Fin 2) ℂ) (Q : E →L[ℂ] E) : Bd E →ₗ[ℂ] Bd E where
  toFun p := pair (M 0 0 • Q (p 0) + M 0 1 • Q (p 1)) (M 1 0 • Q (p 0) + M 1 1 • Q (p 1))
  map_add' p q := by
    refine pair_ext ?_ ?_ <;>
    · simp only [pair_zero, pair_one, PiLp.add_apply, map_add]; module
  map_smul' c p := by
    refine pair_ext ?_ ?_ <;>
    · simp only [pair_zero, pair_one, PiLp.smul_apply, map_smul, RingHom.id_apply]; module

/-- The element `e_j ⊗ x` of `ℂ² ⊗ E`. -/
def sgl (j : Fin 2) : E →ₗ[ℂ] Bd E where
  toFun x := pair (if j = 0 then x else 0) (if j = 1 then x else 0)
  map_add' x y := pair_ext (by simp only [pair_zero, PiLp.add_apply]; split_ifs <;> simp)
    (by simp only [pair_one, PiLp.add_apply]; split_ifs <;> simp)
  map_smul' c x := pair_ext (by simp only [pair_zero, PiLp.smul_apply]; split_ifs <;> simp)
    (by simp only [pair_one, PiLp.smul_apply]; split_ifs <;> simp)

lemma eq_sgl (p : Bd E) : p = sgl 0 (p 0) + sgl 1 (p 1) :=
  pair_ext (by simp [sgl]) (by simp [sgl])

/-- The block `(i, j)` of an operator on `ℂ² ⊗ E`. -/
def blk (B : Bd E →ₗ[ℂ] Bd E) (i j : Fin 2) : E →ₗ[ℂ] E where
  toFun x := B (sgl j x) i
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' c x := by rw [map_smul, map_smul]; rfl

lemma blk_apply (B : Bd E →ₗ[ℂ] Bd E) (i j : Fin 2) (x : E) : blk B i j x = B (sgl j x) i := rfl

lemma apply_eq_blk (B : Bd E →ₗ[ℂ] Bd E) (p : Bd E) (i : Fin 2) :
    B p i = blk B i 0 (p 0) + blk B i 1 (p 1) := by
  conv_lhs => rw [eq_sgl p, map_add]
  rfl

lemma inner_sgl (i : Fin 2) (p : Bd E) (y : E) : inner ℂ p (sgl i y) = inner ℂ (p i) y := by
  rw [inner_bd]
  fin_cases i <;> simp [sgl]

lemma blk_symm {B : Bd E →ₗ[ℂ] Bd E} (hB : B.IsSymmetric) (i j : Fin 2) (x y : E) :
    inner ℂ (blk B i j x) y = inner ℂ x (blk B j i y) := by
  have h1 := inner_sgl i (B (sgl j x)) y
  have h2 := inner_sgl j (B (sgl i y)) x
  have h3 : inner ℂ (B (sgl j x)) (sgl i y) = inner ℂ (sgl j x) (B (sgl i y)) := hB _ _
  rw [blk_apply, blk_apply, ← h1, h3, ← inner_conj_symm, h2, inner_conj_symm]

end Blocks

lemma matT_comm (M : Matrix (Fin 2) (Fin 2) ℂ) {P Q : Cx T →L[ℂ] Cx T}
    (h : ∀ p, P (Q p) = Q (P p)) : matT M P ∘ₗ tId Q = tId Q ∘ₗ matT M P := by
  refine LinearMap.ext fun p => pair_ext ?_ ?_
  · change M 0 0 • P (Q (p 0)) + M 0 1 • P (Q (p 1)) = Q (M 0 0 • P (p 0) + M 0 1 • P (p 1))
    rw [h, h, map_add, map_smul, map_smul]
  · change M 1 0 • P (Q (p 0)) + M 1 1 • P (Q (p 1)) = Q (M 1 0 • P (p 0) + M 1 1 • P (p 1))
    rw [h, h, map_add, map_smul, map_smul]

lemma sum_comp_comm {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Fintype ι] {S : ι → E →ₗ[ℂ] E}
    {Q : E →ₗ[ℂ] E} (h : ∀ i, S i ∘ₗ Q = Q ∘ₗ S i) : (∑ i, S i) ∘ₗ Q = Q ∘ₗ ∑ i, S i :=
  LinearMap.ext fun p => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (h i) p

lemma cP_comm (R S : Fin 3) (p : Cx T) : cP R (cP S p) = cP S (cP R p) := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, h5, h6⟩ := WeightFourDatum.projectors
  have h : ∀ t, chP R (chP S t) = chP S (chP R t) := fun t => by
    have e1 := LinearMap.congr_fun h1 t
    have e2 := LinearMap.congr_fun h2 t
    have e3 := LinearMap.congr_fun h3 t
    have e4 := LinearMap.congr_fun h4 t
    have e5 := LinearMap.congr_fun h5 t
    have e6 := LinearMap.congr_fun h6 t
    fin_cases R <;> fin_cases S
    exacts [rfl, e1.trans e2.symm, e3.trans e4.symm, e2.trans e1.symm, rfl, e5.trans e6.symm,
      e4.trans e3.symm, e6.trans e5.symm, rfl]
  exact Cx.ext (h _) (h _)

/-- **Corollary 4.3**, the invariant boundary matrices. A self-adjoint `B` commutes with `F₄` if and
only if `B = ∑_R B_R ⊗ Π_R` with self-adjoint `2 × 2` matrices `B_R`. -/
theorem invariant_boundary {B : Bd (Cx T) →ₗ[ℂ] Bd (Cx T)} (hB : B.IsSymmetric) :
    (∀ g, B ∘ₗ tId (cF4 g) = tId (cF4 g) ∘ₗ B) ↔
      ∃ M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, (∀ R, (M R).IsHermitian) ∧
        B = ∑ R, matT (M R) (cP R) := by
  constructor
  · intro h
    have h1 : ∀ i j, ∃ c : Fin 3 → ℂ, ∀ p, blk B i j p = ∑ R, c R • cP R p := fun i j => by
      refine (commutant_complex _).1 fun g p => ?_
      have h2 := congrArg (fun q : Bd (Cx T) => q i) (LinearMap.congr_fun (h g) (sgl j p))
      have h3 : tId (cF4 g) (sgl j p) = sgl j (cF4 g p) := by
        refine pair_ext ?_ ?_ <;> fin_cases j <;> simp [sgl]
      have h4 : ∀ q : Bd (Cx T), tId (cF4 g) q i = cF4 g (q i) := fun q => by
        fin_cases i <;> rfl
      simp only [LinearMap.comp_apply] at h2
      rw [h3, h4] at h2
      exact h2
    choose c hc using h1
    refine ⟨fun R => Matrix.of fun i j => c i j R, fun R => ?_, ?_⟩
    · refine Matrix.IsHermitian.ext fun i j => ?_
      have h2 : (fun R => conj (c j i R) - c i j R) = 0 := cP_independent fun p => by
        refine ext_inner_right ℂ fun y => ?_
        have h3 := blk_symm hB i j p y
        rw [hc, hc, inner_sum, sum_inner] at h3
        rw [inner_zero_left, sum_inner]
        calc ∑ R, inner ℂ ((conj (c j i R) - c i j R) • cP R p) y
            = ∑ R, inner ℂ p (c j i R • cP R y) - ∑ R, inner ℂ (c i j R • cP R p) y := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun R _ => ?_
              have h4 : inner ℂ (cP R p) y = inner ℂ p (cP R y) := Cx.map_symm (chP_symm R) p y
              rw [inner_smul_left, inner_smul_right, inner_smul_left, h4, map_sub,
                Complex.conj_conj]
              ring
          _ = 0 := by rw [← h3, sub_self]
      exact sub_eq_zero.1 (congrFun h2 R)
    · refine LinearMap.ext fun p => pair_ext ?_ ?_
      · rw [apply_eq_blk, hc, hc, LinearMap.sum_apply, Fin.sum_univ_three, Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp only [PiLp.add_apply, matT, LinearMap.coe_mk, AddHom.coe_mk, pair_zero,
          Matrix.of_apply]
        module
      · rw [apply_eq_blk, hc, hc, LinearMap.sum_apply, Fin.sum_univ_three, Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp only [PiLp.add_apply, matT, LinearMap.coe_mk, AddHom.coe_mk, pair_one,
          Matrix.of_apply]
        module
  · rintro ⟨M, -, rfl⟩ g
    have h1 : ∀ R p, cP R (cF4 g p) = cF4 g (cP R p) := fun R p => by
      refine (commutant_complex (cP R : Cx T →ₗ[ℂ] Cx T)).2 ⟨Pi.single R 1, fun p => ?_⟩ g p
      simp [Pi.single_apply]
    exact sum_comp_comm fun R => matT_comm (M R) (h1 R)

/-- **Corollary 4.3**, the last statement: a self-adjoint boundary matrix that commutes with `F₄`
preserves all three channels. So a `B` that mixes the channels is not `F₄`-invariant. -/
theorem invariant_preserves (hab : a < b) (α : ℝ) {B : Bd (Cx T) →ₗ[ℂ] Bd (Cx T)}
    (hB : B.IsSymmetric) (h : ∀ g, B ∘ₗ tId (cF4 g) = tId (cF4 g) ∘ₗ B) :
    (∀ R, B ∘ₗ tId (cP R) = tId (cP R) ∘ₗ B) ∧ ∀ R, Commutes (HB α B a b) (liftQ (cP R)) := by
  have h1 : ∀ R, B ∘ₗ tId (cP R) = tId (cP R) ∘ₗ B := by
    obtain ⟨M, -, rfl⟩ := (invariant_boundary hB).1 h
    exact fun R => sum_comp_comm fun S => matT_comm (M S) (cP_comm S R)
  exact ⟨h1, (channels_iff hab α B).2 h1⟩

end RecencyTransport
