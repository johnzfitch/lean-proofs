/-
"Rotation Maps and Copying", Proposition 3.5: how the determinant, `φ` and the Hadamard form
contain each other.

The identities are the paper's. The paper cites the tensor rank of `det₃`; here both halves are
proved. `det3_rank_five` gives Derksen's five terms. `det3_not_rank_four` is a short argument for
the lower bound: in a sum of four terms, two terms of the first slot vanish at a common vector `x`,
and then all four functionals of the third slot vanish at `x`.
-/
import RotationsNotOrientation.Forms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.CrossProduct

namespace RotationsNotOrientation

open Matrix

/-- The cyclic shift inside every chunk, `(S_s x)_h = x_{h+s}`, with indices modulo `n`. -/
def shiftC {m n : ℕ} [NeZero n] (s : Fin n) (x : Chunked m n) : Fin m × Fin n → ℝ :=
  fun p => x p.1 (p.2 + s)

/-- The vector `[x, y]`. -/
abbrev cat {ι κ : Type*} (x : ι → ℝ) (y : κ → ℝ) : ι ⊕ κ → ℝ := Sum.elim x y

lemma had_cat {ι κ : Type*} [Fintype ι] [Fintype κ] (x y z : ι → ℝ) (x' y' z' : κ → ℝ) :
    had (cat x x') (cat y y') (cat z z') = had x y z + had x' y' z' := by
  simp [had, Fintype.sum_sum_type]

/-- **Proposition 3.5**, the identity
`∑_c det_c(q, k, k') = Had([q, q], [S₁k, -S₂k], [S₂k', S₁k'])`. The right side has width `6 m`,
twice the width `3 m` of the determinant head. -/
theorem det_eq_had {m : ℕ} (q k k' : Chunked m 3) :
    detForm m q k k' = had (cat (shiftC 0 q) (shiftC 0 q)) (cat (shiftC 1 k) (-shiftC 2 k))
      (cat (shiftC 2 k') (shiftC 1 k')) := by
  rw [had_cat]
  simp only [chunkSum_apply, det3T_apply, had, Pi.neg_apply, shiftC, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [det3_eq, Fin.sum_univ_three]
  ring

/-- **Proposition 3.5** for `φ`: the same construction writes a head of width `7 m` as a Hadamard
head of width `6 · 7 m`. The six blocks are the six terms of `e^{r, r+1, r+3}`. -/
theorem phi_eq_had {m : ℕ} (q k k' : Chunked m 7) :
    phiForm m q k k' =
      had (cat (cat (cat (shiftC 0 q) (shiftC 0 q)) (cat (shiftC 0 q) (shiftC 0 q)))
          (cat (shiftC 0 q) (shiftC 0 q)))
        (cat (cat (cat (shiftC 1 k) (-shiftC 3 k)) (cat (shiftC 2 k) (-shiftC 6 k)))
          (cat (shiftC 4 k) (-shiftC 5 k)))
        (cat (cat (cat (shiftC 3 k') (shiftC 1 k')) (cat (shiftC 6 k') (shiftC 2 k')))
          (cat (shiftC 5 k') (shiftC 4 k'))) := by
  simp only [had_cat]
  simp only [chunkSum_apply, phiT_apply, had, Pi.neg_apply, shiftC, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [phi_eq, Fin.sum_univ_seven]
  ring

/-- The coordinate `h` of `x` on axis `a` of chunk `h`. -/
def onAxis {d : ℕ} (a : Fin 3) (x : Fin d → ℝ) : Chunked d 3 := fun h => Pi.single a (x h)

/-- **Proposition 3.5**, the converse: a Hadamard head of width `d` is a determinant head of width
`3 d`, with coordinate `h` of `q`, `k`, `k'` on the three axes of chunk `h`. -/
theorem had_eq_det {d : ℕ} (q k k' : Fin d → ℝ) :
    had q k k' = detForm d (onAxis 0 q) (onAxis 1 k) (onAxis 2 k') := by
  simp only [chunkSum_apply, det3T_apply, had]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [det3_eq, onAxis]

/-! ### The tensor rank of the `3 × 3` determinant -/

/-- `T` is a sum of `r` terms `a_i(x) b_i(y) c_i(z)`: its tensor rank is at most `r`. -/
def RankLE {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Tri V) (r : ℕ) : Prop :=
  ∃ a b c : Fin r → V →ₗ[ℝ] ℝ, ∀ x y z, T x y z = ∑ i, a i x * b i y * c i z

/-- The functional `x ↦ v₀ x₀ + v₁ x₁ + v₂ x₂`. -/
def lin3 (v : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := v 0 * x 0 + v 1 * x 1 + v 2 * x 2
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

@[simp] lemma lin3_apply (v x : Fin 3 → ℝ) : lin3 v x = v 0 * x 0 + v 1 * x 1 + v 2 * x 2 := rfl

/-- Derksen's five terms: the determinant of a `3 × 3` matrix has tensor rank at most `5`. -/
theorem det3_rank_five : RankLE det3T 5 := by
  refine ⟨![lin3 ![0, 1, 1], lin3 ![1, 1, 0], lin3 ![0, 1, 0], lin3 ![0, -1, 1], lin3 ![1, -1, 0]],
    ![lin3 ![1 / 2, -1 / 2, 0], lin3 ![0, 1 / 2, -1 / 2], lin3 ![-1, 0, 1],
      lin3 ![1 / 2, 1 / 2, 0], lin3 ![0, 1 / 2, 1 / 2]],
    ![lin3 ![1, 1, 0], lin3 ![0, 1, 1], lin3 ![1, 0, 1], lin3 ![-1, 1, 0], lin3 ![0, -1, 1]], ?_⟩
  intro x y z
  simp [det3_eq, Fin.sum_univ_five]
  ring

/-- Two functionals on `ℝ³` vanish at a common nonzero vector. -/
lemma exists_common_zero (a b : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) : ∃ x, x ≠ 0 ∧ a x = 0 ∧ b x = 0 := by
  have h : LinearMap.ker (a.prod b) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hx
  exact ⟨x, h0, hx⟩

/-- A plane through the origin contains a vector `y` with `det(x, y, ·) ≠ 0`. -/
lemma not_forall_ker {x : Fin 3 → ℝ} (hx : x ≠ 0) (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ y, f y = 0 → ∀ z, det3 x y z = 0) : False := by
  have h1 : LinearMap.ker f ≤ Submodule.span ℝ {x} := by
    intro y hy
    obtain ⟨r, hr⟩ := parallel_of_det3 (y := y) hx fun z => by
      have := h y hy z
      rw [det3_eq] at this ⊢
      linarith
    exact Submodule.mem_span_singleton.2 ⟨r, hr.symm⟩
  have h2 := Submodule.finrank_mono h1
  have h3 := finrank_span_singleton (K := ℝ) hx
  have h4 := LinearMap.finrank_range_add_finrank_ker f
  have h5 : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have h6 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  omega

/-- If two terms are enough for the bilinear form `det(x, ·, ·)`, their functionals vanish at
`x`. -/
lemma vanish_of_two_terms {x : Fin 3 → ℝ} (hx : x ≠ 0) {s t : ℝ}
    {b b' c c' : (Fin 3 → ℝ) →ₗ[ℝ] ℝ}
    (h : ∀ y z, det3 x y z = s * b y * c z + t * b' y * c' z) :
    (b x = 0 ∧ b' x = 0) ∧ c x = 0 ∧ c' x = 0 := by
  have key : ∀ {s t : ℝ} {b b' c c' : (Fin 3 → ℝ) →ₗ[ℝ] ℝ},
      (∀ y z, det3 x y z = s * b y * c z + t * b' y * c' z) → c x = 0 ∧ c' x = 0 := by
    intro s t b b' c c' h
    have hs : s ≠ 0 := by
      rintro rfl
      exact not_forall_ker hx b' fun y hy z => by rw [h, hy]; ring
    have ht : t ≠ 0 := by
      rintro rfl
      exact not_forall_ker hx b fun y hy z => by rw [h, hy]; ring
    have h0 : ∀ y, s * b y * c x + t * b' y * c' x = 0 := fun y => by
      rw [← h, (det3_alternating x y).2.2]
    constructor
    · by_contra hc
      refine not_forall_ker hx b' fun y hy z => ?_
      have h1 := h0 y
      rw [hy] at h1
      have h2 : b y = 0 := by simpa [hs, hc] using h1
      rw [h, hy, h2]; ring
    · by_contra hc
      refine not_forall_ker hx b fun y hy z => ?_
      have h1 := h0 y
      rw [hy] at h1
      have h2 : b' y = 0 := by simpa [ht, hc] using h1
      rw [h, hy, h2]; ring
  refine ⟨key (s := -s) (t := -t) (b := c) (b' := c') fun y z => ?_, key h⟩
  have := h z y
  rw [det3_eq] at this ⊢
  linarith

/-- The determinant of a `3 × 3` matrix is not a sum of four products of functionals. -/
theorem det3_not_rank_four : ¬ RankLE det3T 4 := by
  rintro ⟨a, b, c, h⟩
  simp only [det3T_apply, Fin.sum_univ_four] at h
  obtain ⟨x, hx, h0, h1⟩ := exists_common_zero (a 0) (a 1)
  obtain ⟨⟨b2, b3⟩, c2, c3⟩ := vanish_of_two_terms (s := a 2 x) (t := a 3 x) hx
    (b := b 2) (b' := b 3) (c := c 2) (c' := c 3) fun y z => by rw [h, h0, h1]; ring
  obtain ⟨-, c0, c1⟩ := vanish_of_two_terms (s := -b 0 x) (t := -b 1 x) hx
    (b := a 0) (b' := a 1) (c := c 0) (c' := c 1) fun y z => by
      have := h y x z
      rw [b2, b3] at this
      rw [det3_eq] at this ⊢
      linarith
  have h2 : ∀ y z, det3 y z x = 0 := fun y z => by rw [h, c0, c1, c2, c3]; ring
  refine not_forall_ker hx 0 fun y _ z => ?_
  have := h2 y z
  rw [det3_eq] at this ⊢
  linarith

/-- **Proposition 3.5**, last sentence: the tensor rank of `det₃` is `5`. The paper cites this. -/
theorem det3_rank : RankLE det3T 5 ∧ ∀ r < 5, ¬ RankLE det3T r := by
  refine ⟨det3_rank_five, fun r hr => ?_⟩
  rintro ⟨a, b, c, h⟩
  obtain ⟨s, hs⟩ : ∃ s, r + s = 4 := ⟨4 - r, by omega⟩
  refine det3_not_rank_four ?_
  rw [← hs]
  refine ⟨Fin.append a 0, Fin.append b 0, Fin.append c 0, fun x y z => ?_⟩
  simp [h, Fin.sum_univ_add]

/-- If a form on one chunk has tensor rank at most `r`, then its head form on `m` chunks is a
Hadamard head of width `m r`. -/
theorem chunkSum_eq_had {n r : ℕ} {T₀ : Tri (Fin n → ℝ)} (h : RankLE T₀ r) (m : ℕ) :
    ∃ A B C : Chunked m n →ₗ[ℝ] (Fin (m * r) → ℝ), ∀ q k k',
      chunkSum T₀ m q k k' = had (A q) (B k) (C k') := by
  obtain ⟨a, b, c, h⟩ := h
  let L (f : Fin r → (Fin n → ℝ) →ₗ[ℝ] ℝ) : Chunked m n →ₗ[ℝ] (Fin (m * r) → ℝ) :=
    LinearMap.pi fun p => f (finProdFinEquiv.symm p).2 ∘ₗ LinearMap.proj (finProdFinEquiv.symm p).1
  refine ⟨L a, L b, L c, fun q k k' => ?_⟩
  simp only [chunkSum_apply, h, had, L, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp [Fintype.sum_prod_type]

/-- **Proposition 3.5**, last sentence: a Hadamard head of width `105` contains a determinant head
of width `63` (that is, `21` chunks) exactly. -/
theorem had105_contains_det63 : ∃ A B C : Chunked 21 3 →ₗ[ℝ] (Fin 105 → ℝ), ∀ q k k',
    detForm 21 q k k' = had (A q) (B k) (C k') :=
  chunkSum_eq_had det3_rank_five 21

end RotationsNotOrientation
