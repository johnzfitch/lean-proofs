/-
"How many points can a rotation separate?", the torus and its weights for the three algebras
`H₃(ℂ)`, `H₃(ℍ)`, `H₃(𝕆)` (Sections 2.2 and 8.1), the reference defect `Δ_φ` (Lemma 1.2), and the
three lemmas on the defect: the eigen-angle bound (Lemmas 3.1 and 8.1), isotropy (Lemmas 6.4 and
8.2) and the short torus parameter (Lemmas 6.5 and 8.3).

The torus of `H₃(𝕆)` has the coordinates `t = (t₀, t₁, t₂, t₃)`, the torus of `H₃(ℍ)` is the
hyperplane `t₀ = 0`, and the torus of `H₃(ℂ)` is the plane `t₀ = 0`, `t₁ + t₂ + t₃ = 0`; the norm is
`|t|² = 2 ∑ t_a²`. A turning plane of `V` is labelled by `(k, s)`: `k` names the off-diagonal entry
`(i, j)` with `{i, j, k} = {1, 2, 3}`, and `s` one of the four complex coordinates of an octonion.
It is turned by the angle `t_i - t_j`, `t_i + t_j`, `t₀ - t_k` or `t₀ + t_k`. The algebra `ℂ` uses
`s = 0`, `ℍ` uses `s ≤ 1` and `𝕆` uses all four. `Octonion.lean` and `Jordan.lean` contain the
algebras themselves, and `Rotation.lean` derives this list from the action.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Prod

namespace RotationSeparation

open Finset

/-! ### The three algebras and the turning planes -/

/-- The three algebras `ℂ`, `ℍ`, `𝕆`. -/
inductive Alg
  | C
  | H
  | O
deriving DecidableEq

/-- Half the real dimension: the number of turning planes in one off-diagonal entry. -/
def Alg.h : Alg → ℕ
  | .C => 1
  | .H => 2
  | .O => 4

/-- `d = dim K`. -/
def Alg.d (K : Alg) : ℕ := 2 * K.h

/-- `n = dim V = 3 d + 2`. -/
def Alg.n (K : Alg) : ℕ := 3 * K.d + 2

/-- The labels `(k, s)` of the turning planes of `H₃(𝕆)`. -/
abbrev Pl := Fin 3 × Fin 4

/-- The turning planes of `H₃(K)`. -/
def planes (K : Alg) : Finset Pl := univ.filter fun w => w.2.val < K.h

/-- The weight of a turning plane as an integer functional on `(t₀, t₁, t₂, t₃)`: `t_i - t_j`,
`t_i + t_j`, `t₀ - t_k`, `t₀ + t_k`, with `i = k + 1` and `j = k + 2` in cyclic order. -/
def wt (w : Pl) : Fin 4 → ℤ :=
  match w.2 with
  | 0 => Pi.single (w.1 + 1).succ 1 - Pi.single (w.1 + 2).succ 1
  | 1 => Pi.single (w.1 + 1).succ 1 + Pi.single (w.1 + 2).succ 1
  | 2 => Pi.single 0 1 - Pi.single w.1.succ 1
  | 3 => Pi.single 0 1 + Pi.single w.1.succ 1

/-- The value of an integer functional at `t`. -/
def dotR (v : Fin 4 → ℤ) (t : Fin 4 → ℝ) : ℝ := ∑ a, (v a : ℝ) * t a

/-- The angle by which `exp(t)` turns the plane `w`. -/
def ang (w : Pl) (t : Fin 4 → ℝ) : ℝ := dotR (wt w) t

lemma ang_zero_right (w : Pl) : ang w 0 = 0 := by simp [ang, dotR]

lemma dotR_eq (v : Fin 4 → ℤ) (t : Fin 4 → ℝ) :
    dotR v t = v 0 * t 0 + v 1 * t 1 + v 2 * t 2 + v 3 * t 3 := by
  simp [dotR, Fin.sum_univ_four]

lemma ang_values (t : Fin 4 → ℝ) :
    ang (0, 0) t = t 2 - t 3 ∧ ang (1, 0) t = t 3 - t 1 ∧ ang (2, 0) t = t 1 - t 2 ∧
    ang (0, 1) t = t 2 + t 3 ∧ ang (1, 1) t = t 3 + t 1 ∧ ang (2, 1) t = t 1 + t 2 ∧
    ang (0, 2) t = t 0 - t 1 ∧ ang (1, 2) t = t 0 - t 2 ∧ ang (2, 2) t = t 0 - t 3 ∧
    ang (0, 3) t = t 0 + t 1 ∧ ang (1, 3) t = t 0 + t 2 ∧ ang (2, 3) t = t 0 + t 3 := by
  have h : ∀ (w : Pl) (x y z v : ℤ), wt w = ![x, y, z, v] →
      ang w t = x * t 0 + y * t 1 + z * t 2 + v * t 3 := fun w x y z v h => by
    rw [ang, h, dotR_eq]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h (0, 0) 0 0 1 (-1) (by decide)]; push_cast; ring
  · rw [h (1, 0) 0 (-1) 0 1 (by decide)]; push_cast; ring
  · rw [h (2, 0) 0 1 (-1) 0 (by decide)]; push_cast; ring
  · rw [h (0, 1) 0 0 1 1 (by decide)]; push_cast; ring
  · rw [h (1, 1) 0 1 0 1 (by decide)]; push_cast; ring
  · rw [h (2, 1) 0 1 1 0 (by decide)]; push_cast; ring
  · rw [h (0, 2) 1 (-1) 0 0 (by decide)]; push_cast; ring
  · rw [h (1, 2) 1 0 (-1) 0 (by decide)]; push_cast; ring
  · rw [h (2, 2) 1 0 0 (-1) (by decide)]; push_cast; ring
  · rw [h (0, 3) 1 1 0 0 (by decide)]; push_cast; ring
  · rw [h (1, 3) 1 0 1 0 (by decide)]; push_cast; ring
  · rw [h (2, 3) 1 0 0 1 (by decide)]; push_cast; ring

lemma ang_smul (w : Pl) (s : ℝ) (t : Fin 4 → ℝ) : ang w (s • t) = s * ang w t := by
  simp only [ang, dotR, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- The torus of `H₃(K)` as a subset of `ℝ⁴`. -/
def torus : Alg → Set (Fin 4 → ℝ)
  | .C => {t | t 0 = 0 ∧ t 1 + t 2 + t 3 = 0}
  | .H => {t | t 0 = 0}
  | .O => Set.univ

/-- The squared norm `|t|² = 2 ∑ t_a²` of the torus. -/
def nsq (t : Fin 4 → ℝ) : ℝ := 2 * ∑ a, t a ^ 2

lemma nsq_eq (t : Fin 4 → ℝ) : nsq t = 2 * (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2) := by
  simp [nsq, Fin.sum_univ_four]

lemma nsq_nonneg (t : Fin 4 → ℝ) : 0 ≤ nsq t := by unfold nsq; positivity

lemma nsq_smul (s : ℝ) (t : Fin 4 → ℝ) : nsq (s • t) = s ^ 2 * nsq t := by
  simp only [nsq_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma smul_mem_torus {K : Alg} {t : Fin 4 → ℝ} (ht : t ∈ torus K) (s : ℝ) :
    s • t ∈ torus K := by
  cases K with
  | C => obtain ⟨h1, h2⟩ := ht
         refine ⟨by simp [h1], ?_⟩
         simp only [Pi.smul_apply, smul_eq_mul]; linear_combination s * h2
  | H => have h : t 0 = 0 := ht
         change s * t 0 = 0
         rw [h, mul_zero]
  | O => trivial

lemma planes_C : planes .C = {(0, 0), (1, 0), (2, 0)} := by decide
lemma planes_H : planes .H = {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)} := by decide
lemma planes_O : planes .O = univ := by decide
lemma planes_O' : planes .O = {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2),
    (2, 2), (0, 3), (1, 3), (2, 3)} := by decide

lemma card_planes (K : Alg) : 2 * #(planes K) = 3 * K.d := by cases K <;> decide

/-! ### The defect -/

/-- The defect `Δ(exp t) = 1 - tr(exp(t)|_V) / n`: `V` is the sum of a plane that is fixed and of
the planes that are turned by the angles `ang w t`. That this is the operator trace is
`defectJ_torAut` in `Rotation.lean`. -/
noncomputable def defT (K : Alg) (t : Fin 4 → ℝ) : ℝ :=
  1 - (2 + ∑ w ∈ planes K, 2 * Real.cos (ang w t)) / K.n

lemma n_pos (K : Alg) : (0 : ℝ) < K.n := by unfold Alg.n; positivity

lemma defT_eq (K : Alg) (t : Fin 4 → ℝ) :
    defT K t = 2 / K.n * ∑ w ∈ planes K, (1 - Real.cos (ang w t)) := by
  have h : (K.n : ℝ) = 2 + 2 * #(planes K) := by
    have h1 : K.n = 2 + 2 * #(planes K) := by rw [card_planes, Alg.n]; omega
    exact_mod_cast h1
  have hn := (n_pos K).ne'
  rw [defT, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  field_simp
  rw [h]; ring

lemma defT_nonneg (K : Alg) (t : Fin 4 → ℝ) : 0 ≤ defT K t := by
  rw [defT_eq]
  have := n_pos K
  refine mul_nonneg (by positivity) (sum_nonneg fun w _ => ?_)
  linarith [Real.cos_le_one (ang w t)]

lemma defT_zero (K : Alg) : defT K 0 = 0 := by
  rw [defT_eq]; simp [ang_zero_right]

lemma continuous_ang (w : Pl) : Continuous (ang w) := by unfold ang dotR; fun_prop

lemma continuous_defT (K : Alg) : Continuous (defT K) := by
  have := continuous_ang
  unfold defT; fun_prop

/-- The reference defect `Δ_φ = (2d (1 - cos φ) + 2 (1 - cos 2φ)) / n` of Lemma 1.2. -/
noncomputable def Dref (d : ℕ) (φ : ℝ) : ℝ :=
  (2 * d * (1 - Real.cos φ) + 2 * (1 - Real.cos (2 * φ))) / (3 * d + 2)

lemma Dref_eq (d : ℕ) (φ : ℝ) :
    Dref d φ = 1 - (d - 2 + 2 * d * Real.cos φ + 4 * Real.cos φ ^ 2) / (3 * d + 2) := by
  have : (3 * d + 2 : ℝ) ≠ 0 := by positivity
  rw [Dref, Real.cos_two_mul]; field_simp; ring

/-- **Lemma 1.2, last statement**: `Δ_φ` increases on `[0, π/2]`. -/
theorem strictMonoOn_Dref (d : ℕ) : StrictMonoOn (Dref d) (Set.Icc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hpi := Real.pi_pos
  have h1 : Real.cos y < Real.cos x :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2]) hxy
  have h2 : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], hy.2⟩
  rw [Dref_eq, Dref_eq]
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : (0 : ℝ) < 3 * d + 2 := by positivity
  refine sub_lt_sub_left ((div_lt_div_iff_of_pos_right h4).2 ?_) 1
  nlinarith [mul_nonneg h3 (sub_nonneg.2 h1.le)]

lemma Dref_zero (d : ℕ) : Dref d 0 = 0 := by simp [Dref]

lemma continuous_Dref (d : ℕ) : Continuous (Dref d) := by unfold Dref; fun_prop

/-- Every defect `L ≤ Δ_{π/2}` is `Δ_φ` for exactly one `φ ∈ [0, π/2]`, the angle `φ_L`. -/
theorem existsUnique_phi (d : ℕ) {L : ℝ} (hL : L ∈ Set.Icc 0 (Dref d (Real.pi / 2))) :
    ∃! φ, φ ∈ Set.Icc 0 (Real.pi / 2) ∧ Dref d φ = L := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have h := intermediate_value_Icc hpi (continuous_Dref d).continuousOn
  rw [Dref_zero] at h
  obtain ⟨φ, hφ, he⟩ := h hL
  exact ⟨φ, ⟨hφ, he⟩, fun ψ hψ => (strictMonoOn_Dref d).injOn hψ.1 hφ (hψ.2.trans he.symm)⟩

/-! ### Roots -/

/-- The nonzero weights of `V`, as integer vectors: `± wt w` for the planes `w`. -/
def roots (K : Alg) : Finset (Fin 4 → ℤ) :=
  (planes K).image wt ∪ (planes K).image fun w => -wt w

/-- The inner product of integer vectors; two weights have the inner product `ipZ / 2`. -/
def ipZ (v w : Fin 4 → ℤ) : ℤ := ∑ a, v a * w a

lemma wt_mem_roots {K : Alg} {w : Pl} (hw : w ∈ planes K) : wt w ∈ roots K :=
  mem_union_left _ (mem_image_of_mem _ hw)

lemma sum_roots (K : Alg) (f : (Fin 4 → ℤ) → ℝ) :
    ∑ v ∈ roots K, f v = ∑ w ∈ planes K, (f (wt w) + f (-wt w)) := by
  have h1 : Disjoint ((planes K).image wt) ((planes K).image fun w => -wt w) := by
    cases K <;> decide +kernel
  have h2 : ∀ x ∈ planes K, ∀ y ∈ planes K, wt x = wt y → x = y := by cases K <;> decide +kernel
  rw [roots, sum_union h1, sum_image h2,
    sum_image fun x hx y hy h => h2 x hx y hy (neg_injective h), sum_add_distrib]

/-- The root system facts of Section 8.1, (F2): the number of weights at each angle from a weight
`v₀`, and that `v₀ - v` is a weight when `⟨v₀, v⟩ = 1/2`. -/
lemma roots_facts (K : Alg) : ∀ v₀ ∈ roots K,
    (roots K).filter (fun v => ipZ v₀ v = 2) = {v₀} ∧
    (roots K).filter (fun v => ipZ v₀ v = -2) = {-v₀} ∧
    #((roots K).filter fun v => ipZ v₀ v = 1) = K.d ∧
    #((roots K).filter fun v => ipZ v₀ v = 0) = K.d - 2 ∧
    ∀ v ∈ roots K, (ipZ v₀ v = 2 ∨ ipZ v₀ v = 1 ∨ ipZ v₀ v = 0 ∨ ipZ v₀ v = -1 ∨ ipZ v₀ v = -2) ∧
      (ipZ v₀ v = 1 → v₀ - v ∈ roots K ∧ ipZ v₀ (v₀ - v) = 1) ∧
      -v ∈ roots K ∧ ipZ v₀ (-v) = -ipZ v₀ v := by
  cases K <;> decide +kernel

lemma dotR_neg (v : Fin 4 → ℤ) (t : Fin 4 → ℝ) : dotR (-v) t = -dotR v t := by
  simp only [dotR_eq, Pi.neg_apply]; push_cast; ring

lemma dotR_sub (v w : Fin 4 → ℤ) (t : Fin 4 → ℝ) : dotR (v - w) t = dotR v t - dotR w t := by
  simp only [dotR_eq, Pi.sub_apply]; push_cast; ring

lemma two_le_d (K : Alg) : 2 ≤ K.d := by cases K <;> decide

/-! ### The eigen-angle bound -/

variable {K : Alg} {t : Fin 4 → ℝ}

/-- The trace sorted by the inner product with a weight `v₀`; the weights `v` with
`⟨v₀, v⟩ = 1/2` are paired by `v ↦ v₀ - v`. -/
lemma trace_sorted {v₀ : Fin 4 → ℤ} (hv : v₀ ∈ roots K) :
    ∑ v ∈ roots K, Real.cos (dotR v t) = 2 * Real.cos (dotR v₀ t) +
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 1),
        2 * (Real.cos (dotR v₀ t / 2) * Real.cos (dotR v t - dotR v₀ t / 2)) +
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 0), Real.cos (dotR v t) := by
  obtain ⟨h2, h2', h1, h0, hall⟩ := roots_facts K v₀ hv
  set g : (Fin 4 → ℤ) → ℝ := fun v => Real.cos (dotR v t) with hg
  have hsplit : ∑ v ∈ roots K, g v =
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 2), g v +
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 1), g v +
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 0), g v +
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = -1), g v +
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = -2), g v := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    rcases (hall v hv).1 with h | h | h | h | h <;> simp [h]
  have hneg : ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = -1), g v =
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 1), g v := by
    refine sum_nbij' (fun v => -v) (fun v => -v) ?_ ?_ (fun v _ => neg_neg v)
      (fun v _ => neg_neg v) ?_
    · intro v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨(hall v hv1).2.2.1, by rw [(hall v hv1).2.2.2, hv2]; norm_num⟩
    · intro v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨(hall v hv1).2.2.1, by rw [(hall v hv1).2.2.2, hv2]⟩
    · intro v _
      simp only [hg, dotR_neg, Real.cos_neg]
  have hinv : ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 1), g v =
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 1), g (v₀ - v) := by
    refine sum_nbij' (fun v => v₀ - v) (fun v => v₀ - v) ?_ ?_ (fun v _ => sub_sub_cancel _ _)
      (fun v _ => sub_sub_cancel _ _) ?_
    · intro v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      exact mem_filter.2 ((hall v hv1).2.1 hv2)
    · intro v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      exact mem_filter.2 ((hall v hv1).2.1 hv2)
    · intro v _
      rw [sub_sub_cancel]
  have hpair : ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 1),
      2 * (Real.cos (dotR v₀ t / 2) * Real.cos (dotR v t - dotR v₀ t / 2)) =
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 1), g v +
      ∑ v ∈ (roots K).filter (fun v => ipZ v₀ v = 1), g (v₀ - v) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [hg, dotR_sub]
    set x := dotR v₀ t
    set y := dotR v t
    rw [Real.cos_add_cos, show (y + (x - y)) / 2 = x / 2 by ring,
      show (y - (x - y)) / 2 = y - x / 2 by ring]
    ring
  rw [hsplit, h2, h2', hneg, hpair, ← hinv, sum_singleton, sum_singleton]
  simp only [hg, dotR_neg, Real.cos_neg]
  ring

lemma sum_roots_cos (K : Alg) (t : Fin 4 → ℝ) :
    ∑ v ∈ roots K, Real.cos (dotR v t) = ∑ w ∈ planes K, 2 * Real.cos (ang w t) := by
  rw [sum_roots]
  refine sum_congr rfl fun w _ => ?_
  rw [dotR_neg, Real.cos_neg, ang]; ring

lemma mul_cos_le_abs (x y : ℝ) : x * Real.cos y ≤ |x| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one y)

/-- The trace of `exp(t)` on `V` is at most `d - 2 + 2 d c + 4 c²` with `c = |cos (θ / 2)|`, for
every angle `θ` of `exp(t)`. -/
lemma trace_le_aux {w₀ : Pl} (hw : w₀ ∈ planes K) :
    2 + ∑ w ∈ planes K, 2 * Real.cos (ang w t) ≤
      K.d - 2 + 2 * K.d * |Real.cos (ang w₀ t / 2)| + 4 * |Real.cos (ang w₀ t / 2)| ^ 2 := by
  have hv := wt_mem_roots hw
  obtain ⟨-, -, h1, h0, -⟩ := roots_facts K _ hv
  rw [← sum_roots_cos, trace_sorted hv]
  have e1 : ∑ v ∈ (roots K).filter (fun v => ipZ (wt w₀) v = 1),
      2 * (Real.cos (dotR (wt w₀) t / 2) * Real.cos (dotR v t - dotR (wt w₀) t / 2)) ≤
      K.d * (2 * |Real.cos (ang w₀ t / 2)|) := by
    rw [← h1, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v _ =>
      mul_le_mul_of_nonneg_left (mul_cos_le_abs _ _) zero_le_two
  have e0 : ∑ v ∈ (roots K).filter (fun v => ipZ (wt w₀) v = 0), Real.cos (dotR v t) ≤
      (K.d - 2 : ℝ) := by
    have := sum_le_card_nsmul ((roots K).filter fun v => ipZ (wt w₀) v = 0)
      (fun v => Real.cos (dotR v t)) 1 fun v _ => Real.cos_le_one _
    rw [h0, nsmul_eq_mul, mul_one, Nat.cast_sub (two_le_d K)] at this
    exact_mod_cast this
  have e2 : Real.cos (dotR (wt w₀) t) = 2 * |Real.cos (ang w₀ t / 2)| ^ 2 - 1 := by
    rw [sq_abs, ← Real.cos_two_mul, ang]; ring_nf
  rw [e2]; linarith

/-- The case of equality in `trace_le_aux`: every angle of `exp(t)` is `0`, `± θ / 2` or `± θ`. -/
lemma trace_eq_aux {w₀ : Pl} (hw : w₀ ∈ planes K) (hc : Real.cos (ang w₀ t / 2) ≠ 0)
    (he : 2 + ∑ w ∈ planes K, 2 * Real.cos (ang w t) =
      K.d - 2 + 2 * K.d * |Real.cos (ang w₀ t / 2)| + 4 * |Real.cos (ang w₀ t / 2)| ^ 2) :
    ∀ w ∈ planes K, Real.cos (ang w t) = 1 ∨ Real.cos (ang w t) = |Real.cos (ang w₀ t / 2)| ∨
      Real.cos (ang w t) = Real.cos (ang w₀ t) := by
  have hv := wt_mem_roots hw
  obtain ⟨h2, h2', h1, h0, hall⟩ := roots_facts K _ hv
  rw [← sum_roots_cos, trace_sorted hv] at he
  set c := Real.cos (dotR (wt w₀) t / 2) with hcdef
  have hc' : c = Real.cos (ang w₀ t / 2) := rfl
  rw [← hc'] at he hc ⊢
  have t1 : ∀ v ∈ (roots K).filter (fun v => ipZ (wt w₀) v = 1),
      2 * (c * Real.cos (dotR v t - dotR (wt w₀) t / 2)) ≤ 2 * |c| := fun v _ =>
    mul_le_mul_of_nonneg_left (mul_cos_le_abs _ _) zero_le_two
  have t0 : ∀ v ∈ (roots K).filter (fun v => ipZ (wt w₀) v = 0), Real.cos (dotR v t) ≤ 1 :=
    fun v _ => Real.cos_le_one _
  have e1 := sum_le_sum t1
  have e0 := sum_le_sum t0
  have s1 : ∑ _v ∈ (roots K).filter (fun v => ipZ (wt w₀) v = 1), 2 * |c| = K.d * (2 * |c|) := by
    rw [sum_const, h1, nsmul_eq_mul]
  have s0 : ∑ _v ∈ (roots K).filter (fun v => ipZ (wt w₀) v = 0), (1 : ℝ) = K.d - 2 := by
    rw [sum_const, h0, nsmul_eq_mul, mul_one, Nat.cast_sub (two_le_d K)]; norm_num
  have e2 : Real.cos (dotR (wt w₀) t) = 2 * |c| ^ 2 - 1 := by
    rw [sq_abs, ← Real.cos_two_mul]; ring_nf
  rw [e2] at he
  have q1 := (sum_eq_sum_iff_of_le t1).1 (by linarith)
  have q0 := (sum_eq_sum_iff_of_le t0).1 (by linarith)
  -- the statement for all weights
  have main : ∀ v ∈ roots K, Real.cos (dotR v t) = 1 ∨ Real.cos (dotR v t) = |c| ∨
      Real.cos (dotR v t) = Real.cos (dotR (wt w₀) t) := by
    have one : ∀ v ∈ roots K, ipZ (wt w₀) v = 1 → Real.cos (dotR v t) = |c| := by
      intro v hv hip
      have h := q1 v (mem_filter.2 ⟨hv, hip⟩)
      set y := dotR v t - dotR (wt w₀) t / 2 with hy
      have h3 : c * Real.cos y = |c| := by linarith
      have h4 : Real.cos y ^ 2 = 1 := by
        have h5 : c ^ 2 * Real.cos y ^ 2 = c ^ 2 := by rw [← mul_pow, h3, sq_abs]
        exact mul_left_cancel₀ (pow_ne_zero 2 hc) (by rw [h5, mul_one])
      have h6 : Real.sin y = 0 := by
        have := Real.sin_sq_add_cos_sq y
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have h7 : dotR v t = dotR (wt w₀) t / 2 + y := by rw [hy]; ring
      rw [h7, Real.cos_add, h6, mul_zero, sub_zero, ← hcdef, h3]
    intro v hv
    rcases (hall v hv).1 with h | h | h | h | h
    · have : v = wt w₀ := by
        have : v ∈ (roots K).filter fun v => ipZ (wt w₀) v = 2 := mem_filter.2 ⟨hv, h⟩
        rwa [h2, mem_singleton] at this
      rw [this]; right; right; rfl
    · exact Or.inr (Or.inl (one v hv h))
    · exact Or.inl (q0 v (mem_filter.2 ⟨hv, h⟩))
    · have := one (-v) (hall v hv).2.2.1 (by rw [(hall v hv).2.2.2, h]; norm_num)
      rw [dotR_neg, Real.cos_neg] at this
      exact Or.inr (Or.inl this)
    · have : v = -wt w₀ := by
        have : v ∈ (roots K).filter fun v => ipZ (wt w₀) v = -2 := mem_filter.2 ⟨hv, h⟩
        rwa [h2', mem_singleton] at this
      rw [this, dotR_neg, Real.cos_neg]; right; right; rfl
  exact fun w hw => main _ (wt_mem_roots hw)

lemma abs_cos_half {Θ x : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi) {N : ℤ}
    (h : x = Θ + 2 * Real.pi * N) : |Real.cos (x / 2)| = Real.cos (Θ / 2) := by
  have h1 : x / 2 = Θ / 2 + N * Real.pi := by rw [h]; ring
  have h2 : 0 ≤ Real.cos (Θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hΘ.1, Real.pi_pos], by linarith [hΘ.2]⟩
  rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_of_nonneg h2, abs_zpow, abs_neg, abs_one, one_zpow,
    one_mul]

lemma cos_of_eq_add {Θ x : ℝ} {N : ℤ} (h : x = Θ + 2 * Real.pi * N) :
    Real.cos x = Real.cos Θ := by
  rw [h, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]

/-- **Lemmas 3.1 and 8.1 (Eigen-angle bound)**, for an element `exp(t)` of the torus: if
`Θ ∈ [0, π]` is one of its angles, then
`tr(exp(t)|_V) ≤ d + 2 d cos (Θ / 2) + 2 cos Θ`. -/
theorem trace_le {w₀ : Pl} (hw : w₀ ∈ planes K) {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi) (N : ℤ)
    (h : ang w₀ t = Θ + 2 * Real.pi * N) :
    2 + ∑ w ∈ planes K, 2 * Real.cos (ang w t) ≤
      K.d + 2 * K.d * Real.cos (Θ / 2) + 2 * Real.cos Θ := by
  have h1 := trace_le_aux (t := t) hw
  rw [abs_cos_half hΘ h] at h1
  have h2 : Real.cos Θ = 2 * Real.cos (Θ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  linarith

/-- **Lemmas 3.1 and 8.1, the case of equality**: if moreover `Θ < π` and equality holds, every
angle of `exp(t)` is `0`, `± Θ / 2` or `± Θ` modulo `2π`. -/
theorem angles_of_trace_eq {w₀ : Pl} (hw : w₀ ∈ planes K) {Θ : ℝ} (hΘ : Θ ∈ Set.Ico 0 Real.pi)
    (N : ℤ) (h : ang w₀ t = Θ + 2 * Real.pi * N)
    (he : 2 + ∑ w ∈ planes K, 2 * Real.cos (ang w t) =
      K.d + 2 * K.d * Real.cos (Θ / 2) + 2 * Real.cos Θ) :
    ∀ w ∈ planes K, ∃ M : ℤ, ∃ ψ ∈ ({0, Θ / 2, -(Θ / 2), Θ, -Θ} : Set ℝ),
      ang w t = ψ + 2 * Real.pi * M := by
  have hΘ' : Θ ∈ Set.Icc 0 Real.pi := ⟨hΘ.1, hΘ.2.le⟩
  have hpos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], by linarith [hΘ.2]⟩
  have h2 : Real.cos Θ = 2 * Real.cos (Θ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  have habs := abs_cos_half hΘ' h
  have h3 := trace_eq_aux hw (fun h0 => by rw [h0, abs_zero] at habs; linarith)
    (by rw [habs, he, h2]; ring)
  have key : ∀ x ψ : ℝ, Real.cos x = Real.cos ψ →
      ∃ M : ℤ, x = ψ + 2 * Real.pi * M ∨ x = -ψ + 2 * Real.pi * M := by
    intro x ψ hx
    obtain ⟨M, hM⟩ := (Real.cos_eq_cos_iff).1 hx.symm
    refine ⟨M, hM.imp (fun h => by rw [h]; ring) fun h => by rw [h]; ring⟩
  intro w hw'
  rcases h3 w hw' with h4 | h4 | h4
  · obtain ⟨M, hM⟩ := key _ 0 (by rw [h4, Real.cos_zero])
    exact ⟨M, 0, by simp, by rcases hM with h | h <;> simpa using h⟩
  · rw [habs] at h4
    obtain ⟨M, hM | hM⟩ := key _ _ h4
    · exact ⟨M, _, by simp, hM⟩
    · exact ⟨M, _, by simp, hM⟩
  · rw [cos_of_eq_add h] at h4
    obtain ⟨M, hM | hM⟩ := key _ _ h4
    · exact ⟨M, _, by simp, hM⟩
    · exact ⟨M, _, by simp, hM⟩

/-- **Lemmas 3.1 and 8.1, the consequence for the defect**: if `Δ(exp t) ≤ Δ_φ` with
`φ ∈ [0, π/2]`, every angle `θ` of `exp(t)` satisfies `|sin (θ / 2)| ≤ sin φ`, which says
`|θ| ≤ 2 φ` for the representative of `θ` in `(-π, π]`. -/
theorem abs_sin_half_le {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (h : defT K t ≤ Dref K.d φ)
    {w : Pl} (hw : w ∈ planes K) : |Real.sin (ang w t / 2)| ≤ Real.sin φ := by
  have h1 := trace_le_aux (t := t) hw
  rw [defT, Dref_eq, sub_le_sub_iff_left] at h
  have hn : (K.n : ℝ) = 3 * K.d + 2 := by rw [Alg.n]; push_cast; ring
  rw [hn, div_le_div_iff_of_pos_right (by positivity)] at h
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2,
    Real.pi_pos])
  set c := |Real.cos (ang w t / 2)| with hcdef
  have hc0 : 0 ≤ c := abs_nonneg _
  have hd : (0 : ℝ) ≤ K.d := Nat.cast_nonneg _
  have h2 : Real.cos φ ≤ c := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hd (sub_nonneg.2 hcon.le)]
  refine abs_le_of_sq_le_sq ?_ hs
  have h3 : c ^ 2 = Real.cos (ang w t / 2) ^ 2 := sq_abs _
  nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq (ang w t / 2)]

/-- If `Δ(exp t) = Δ_φ` and `2φ` is one of the angles, every angle is `0`, `± φ` or `± 2φ`; stated
with cosines. -/
lemma cos_angles_of_defT_eq {φ : ℝ} (hφ : φ ∈ Set.Ico 0 (Real.pi / 2)) (h : defT K t ≤ Dref K.d φ)
    {w₀ : Pl} (hw : w₀ ∈ planes K) (hs : |Real.sin (ang w₀ t / 2)| = Real.sin φ) :
    ∀ w ∈ planes K, Real.cos (ang w t) = 1 ∨ Real.cos (ang w t) = Real.cos φ ∨
      Real.cos (ang w t) = Real.cos (2 * φ) := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have h2 : |Real.cos (ang w₀ t / 2)| = Real.cos φ := by
    rw [← abs_of_pos hc, ← sq_eq_sq_iff_abs_eq_abs]
    have : Real.sin (ang w₀ t / 2) ^ 2 = Real.sin φ ^ 2 := by rw [← hs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq (ang w₀ t / 2)]
  have h1 := trace_le_aux (t := t) hw
  rw [h2] at h1
  rw [defT, Dref_eq, sub_le_sub_iff_left] at h
  have hn : (K.n : ℝ) = 3 * K.d + 2 := by rw [Alg.n]; push_cast; ring
  rw [hn, div_le_div_iff_of_pos_right (by positivity)] at h
  have h3 := trace_eq_aux hw (fun h0 => by rw [h0, abs_zero] at h2; linarith)
    (by rw [h2]; exact le_antisymm h1 h)
  have h4 : Real.cos (ang w₀ t) = Real.cos (2 * φ) := by
    rw [Real.cos_two_mul, ← h2, sq_abs, ← Real.cos_two_mul]; ring_nf
  rwa [h2, h4] at h3

/-! ### Isotropy -/

/-- **Lemmas 6.4 and 8.2 (Isotropy)**: `∑_ω ⟨ω, u⟩² = (d + 4) / 2 · |u|²` for every `u` of the
torus, the sum over the `3d` nonzero weights `± wt w`. For `K = ℂ` and a unit `u` the value is
`3`. -/
theorem isotropy {u : Fin 4 → ℝ} (hu : u ∈ torus K) :
    ∑ v ∈ roots K, dotR v u ^ 2 = (K.d + 4) / 2 * nsq u := by
  rw [sum_roots]
  simp only [dotR_neg, neg_sq]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ang_values u
  simp only [ang] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [nsq_eq]
  cases K with
  | C =>
    obtain ⟨h0, hs⟩ := hu
    have : u 3 = -u 1 - u 2 := by linarith
    rw [planes_C, sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h2, h3, h0,
      this]
    norm_num [Alg.d, Alg.h]; ring
  | H =>
    have h0 : u 0 = 0 := hu
    rw [planes_H, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h2, h3, h4, h5, h6, h0]
    norm_num [Alg.d, Alg.h]; ring
  | O =>
    rw [planes_O, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    norm_num [Alg.d, Alg.h]; ring

lemma isotropy_planes {u : Fin 4 → ℝ} (hu : u ∈ torus K) :
    ∑ w ∈ planes K, ang w u ^ 2 = (K.d + 4) / 4 * nsq u := by
  have h := isotropy hu
  rw [sum_roots] at h
  simp only [dotR_neg, neg_sq, ← two_mul, ← mul_sum] at h
  simp only [ang]; linarith

/-- The weights are unit vectors: `|⟨ω, u⟩| ≤ |u|`. -/
lemma sq_ang_le_nsq (w : Pl) (u : Fin 4 → ℝ) : ang w u ^ 2 ≤ nsq u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ang_values u
  rw [nsq_eq]
  obtain ⟨k, s⟩ := w
  have e : ∀ x y : ℝ, (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by
    nlinarith [sq_nonneg (x + y)]
  have e' : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by
    nlinarith [sq_nonneg (x - y)]
  have p0 := sq_nonneg (u 0)
  have p1 := sq_nonneg (u 1)
  have p2 := sq_nonneg (u 2)
  have p3 := sq_nonneg (u 3)
  fin_cases k <;> fin_cases s <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, h11, h12] <;>
    first
    | exact (e _ _).trans (by linarith)
    | exact (e' _ _).trans (by linarith)

lemma abs_ang_le_one {u : Fin 4 → ℝ} (hu : nsq u = 1) (w : Pl) : |ang w u| ≤ 1 := by
  have := sq_ang_le_nsq w u
  rw [hu] at this
  exact abs_le_one_iff_mul_self_le_one.2 (by rwa [← sq])

lemma cos_le_quartic (y : ℝ) : Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
  rcases le_or_gt 12 (y ^ 2) with h | h
  · nlinarith [Real.cos_le_one y]
  · have h1 : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
      have := Real.cos_two_mul' (y / 2)
      rw [mul_div_cancel₀ y two_ne_zero] at this
      nlinarith [Real.sin_sq_add_cos_sq (y / 2)]
    have h2 : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 6 → (x - x ^ 3 / 6) ^ 2 ≤ Real.sin x ^ 2 := by
      intro x hx hx6
      rcases hx.eq_or_lt with rfl | hx'
      · simp
      · refine pow_le_pow_left₀ ?_ (Real.sin_gt_sub_cube hx').le 2
        nlinarith
    have h3 : (|y / 2| - |y / 2| ^ 3 / 6) ^ 2 ≤ Real.sin (y / 2) ^ 2 := by
      have := h2 (|y / 2|) (abs_nonneg _) (by rw [sq_abs]; nlinarith)
      rcases abs_choice (y / 2) with h' | h' <;> rw [h'] at this ⊢
      · exact this
      · rwa [Real.sin_neg, neg_sq] at this
    have h4 : (|y / 2| - |y / 2| ^ 3 / 6) ^ 2 = (y / 2) ^ 2 * (1 - (y / 2) ^ 2 / 6) ^ 2 := by
      rw [← sq_abs (y / 2)]; ring
    rw [h4] at h3
    rw [h1]
    nlinarith [pow_nonneg (sq_nonneg y) 3]

lemma abs_one_sub_cos_sub (y : ℝ) : |1 - Real.cos y - y ^ 2 / 2| ≤ y ^ 4 / 24 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
  have h2 := cos_le_quartic y
  have h3 : 0 ≤ y ^ 4 / 24 := by positivity
  rw [abs_le]; constructor <;> linarith

/-- **Lemmas 6.4 and 8.2, the defect**: for a unit `u` of the torus,
`Δ(exp(su)) = (d + 4) / (4n) · s² + R` with `|R| ≤ (d + 4) / (48 n) · s⁴`. For `K = ℂ` this is
`3 s² / 16 + R` with `|R| ≤ s⁴ / 64`. -/
theorem defT_smul {u : Fin 4 → ℝ} (hu : u ∈ torus K) (h1 : nsq u = 1) (s : ℝ) :
    |defT K (s • u) - (K.d + 4) / (4 * K.n) * s ^ 2| ≤ (K.d + 4) / (48 * K.n) * s ^ 4 := by
  have hn := n_pos K
  have hiso := isotropy_planes hu
  rw [h1, mul_one] at hiso
  have e : defT K (s • u) - (K.d + 4) / (4 * K.n) * s ^ 2 =
      2 / K.n * ∑ w ∈ planes K, (1 - Real.cos (s * ang w u) - (s * ang w u) ^ 2 / 2) := by
    have h2 : ∑ w ∈ planes K, (s * ang w u) ^ 2 / 2 = s ^ 2 / 2 * ((K.d + 4) / 4) := by
      rw [← hiso, mul_sum]; exact sum_congr rfl fun w _ => by ring
    have h3 : ∑ w ∈ planes K, (1 - Real.cos (s * ang w u) - (s * ang w u) ^ 2 / 2) =
        ∑ w ∈ planes K, (1 - Real.cos (ang w (s • u))) - s ^ 2 / 2 * ((K.d + 4) / 4) := by
      rw [← h2, ← sum_sub_distrib]
      simp only [ang_smul]
    rw [defT_eq, h3]
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have h3 : |∑ w ∈ planes K, (1 - Real.cos (s * ang w u) - (s * ang w u) ^ 2 / 2)| ≤
      s ^ 4 / 24 * ((K.d + 4) / 4) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hiso, mul_sum]
    refine sum_le_sum fun w _ => (abs_one_sub_cos_sub _).trans ?_
    have h4 := sq_ang_le_nsq w u
    rw [h1] at h4
    have h5 : ang w u ^ 4 ≤ ang w u ^ 2 := by nlinarith [sq_nonneg (ang w u)]
    have h6 : 0 ≤ s ^ 4 := by positivity
    calc (s * ang w u) ^ 4 / 24 = s ^ 4 / 24 * ang w u ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  calc 2 / (K.n : ℝ) * |∑ w ∈ planes K, (1 - Real.cos (s * ang w u) - (s * ang w u) ^ 2 / 2)|
      ≤ 2 / K.n * (s ^ 4 / 24 * ((K.d + 4) / 4)) := by gcongr
    _ = _ := by field_simp; ring

/-! ### The short torus parameter -/

/-- `θ` represents the angle `x` modulo `2π`, and `|θ| < 2π/3`. -/
def IsRep (θ x : ℝ) : Prop := (∃ N : ℤ, x = θ + 2 * Real.pi * N) ∧ |θ| < 2 * Real.pi / 3

lemma IsRep.neg {θ x : ℝ} (h : IsRep θ x) : IsRep (-θ) (-x) := by
  obtain ⟨⟨N, hN⟩, h2⟩ := h
  exact ⟨⟨-N, by rw [hN]; push_cast; ring⟩, by rwa [abs_neg]⟩

/-- Three angles below `2π/3` that add up to `0` modulo `2π` add up to `0`. -/
lemma IsRep.add3 {θ₁ θ₂ θ₃ x₁ x₂ x₃ : ℝ} (h₁ : IsRep θ₁ x₁) (h₂ : IsRep θ₂ x₂)
    (h₃ : IsRep θ₃ x₃) (h : x₁ + x₂ + x₃ = 0) : θ₁ + θ₂ + θ₃ = 0 := by
  obtain ⟨⟨N₁, e₁⟩, b₁⟩ := h₁
  obtain ⟨⟨N₂, e₂⟩, b₂⟩ := h₂
  obtain ⟨⟨N₃, e₃⟩, b₃⟩ := h₃
  rw [abs_lt] at b₁ b₂ b₃
  have hpi := Real.pi_pos
  have e : θ₁ + θ₂ + θ₃ = 2 * Real.pi * (-(N₁ + N₂ + N₃) : ℤ) := by
    push_cast; linear_combination h - e₁ - e₂ - e₃
  have hN : -(N₁ + N₂ + N₃) = 0 := by
    have h1 : ((-(N₁ + N₂ + N₃) : ℤ) : ℝ) < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have h2 : (-1 : ℝ) < ((-(N₁ + N₂ + N₃) : ℤ) : ℝ) := by
      by_contra hc
      push Not at hc
      nlinarith
    have h1' : -(N₁ + N₂ + N₃) < 1 := by exact_mod_cast h1
    have h2' : -1 < -(N₁ + N₂ + N₃) := by exact_mod_cast h2
    omega
  rw [e, hN]; simp

/-- The representative of an angle in `(-π, π]`. -/
noncomputable def rep (x : ℝ) : ℝ := toIocMod Real.two_pi_pos (-Real.pi) x

lemma rep_spec (x : ℝ) : (∃ N : ℤ, x = rep x + 2 * Real.pi * N) ∧ |rep x| ≤ Real.pi := by
  constructor
  · refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) x
    rw [zsmul_eq_mul] at this
    rw [rep]; linear_combination -this
  · have := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) x
    rw [rep, abs_le]
    exact ⟨this.1.le, by linarith [this.2]⟩

lemma cos_rep (x : ℝ) : Real.cos (rep x) = Real.cos x := by
  obtain ⟨⟨N, hN⟩, -⟩ := rep_spec x
  exact (cos_of_eq_add hN).symm

lemma sq_rep_le (x : ℝ) : rep x ^ 2 ≤ Real.pi ^ 2 / 2 * (1 - Real.cos x) := by
  have h := Real.cos_le_one_sub_mul_cos_sq (rep_spec x).2
  rw [cos_rep] at h
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have h1 : 2 / Real.pi ^ 2 * rep x ^ 2 ≤ 1 - Real.cos x := by linarith
  calc rep x ^ 2 = Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * rep x ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma isRep_rep (h : K.n * defT K t < 16 / 9) {w : Pl} (hw : w ∈ planes K) :
    IsRep (rep (ang w t)) (ang w t) := by
  refine ⟨(rep_spec _).1, ?_⟩
  have hn := n_pos K
  have hpi := Real.pi_pos
  have h1 : 1 - Real.cos (ang w t) ≤ ∑ w ∈ planes K, (1 - Real.cos (ang w t)) :=
    single_le_sum (f := fun w => 1 - Real.cos (ang w t))
      (fun w _ => by linarith [Real.cos_le_one (ang w t)]) hw
  have h2 : K.n * defT K t = 2 * ∑ w ∈ planes K, (1 - Real.cos (ang w t)) := by
    rw [defT_eq]; field_simp
  have h3 := sq_rep_le (ang w t)
  have h4 : rep (ang w t) ^ 2 < (2 * Real.pi / 3) ^ 2 := by
    refine h3.trans_lt ?_
    have : 1 - Real.cos (ang w t) < 8 / 9 := by linarith
    calc Real.pi ^ 2 / 2 * (1 - Real.cos (ang w t)) < Real.pi ^ 2 / 2 * (8 / 9) := by gcongr
      _ = _ := by ring
  exact abs_lt_of_sq_lt_sq h4 (by positivity)

/-- The representatives of the angles of `exp(t)` are the angles of an element of the torus. -/
lemma exists_torus_rep (h : K.n * defT K t < 16 / 9) :
    ∃ t' ∈ torus K, ∀ w ∈ planes K, ang w t' = rep (ang w t) := by
  have R : ∀ w ∈ planes K, IsRep (rep (ang w t)) (ang w t) := fun w hw => isRep_rep h hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ang_values t
  set r : Pl → ℝ := fun w => rep (ang w t) with hr
  have R' : ∀ w ∈ planes K, IsRep (r w) (ang w t) := R
  cases K with
  | C =>
    have r00 := R' (0, 0) (by decide)
    have r10 := R' (1, 0) (by decide)
    have r20 := R' (2, 0) (by decide)
    have q1 := r00.add3 r10 r20 (by rw [h1, h2, h3]; ring)
    set t' : Fin 4 → ℝ := ![0, (r (2, 0) - r (1, 0)) / 3, (r (0, 0) - r (2, 0)) / 3,
      (r (1, 0) - r (0, 0)) / 3] with ht'
    refine ⟨t', ⟨rfl, ?_⟩, ?_⟩
    · simp [ht']; ring
    · obtain ⟨g1, g2, g3, -⟩ := ang_values t'
      rw [planes_C]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      rw [g1, g2, g3]
      simp only [ht', Matrix.cons_val]
      exact ⟨by linarith, by linarith, by linarith⟩
  | H =>
    have r00 := R' (0, 0) (by decide)
    have r10 := R' (1, 0) (by decide)
    have r20 := R' (2, 0) (by decide)
    have r01 := R' (0, 1) (by decide)
    have r11 := R' (1, 1) (by decide)
    have r21 := R' (2, 1) (by decide)
    have q1 := r21.add3 r11.neg r00.neg (by rw [h6, h5, h1]; ring)
    have q2 := r20.add3 r11.neg r01 (by rw [h3, h5, h4]; ring)
    have q3 := r10.add3 r01.neg r21 (by rw [h2, h4, h6]; ring)
    have q4 := r10.add3 r00 r20 (by rw [h2, h1, h3]; ring)
    set t' : Fin 4 → ℝ := ![0, (r (2, 1) + r (2, 0)) / 2, (r (2, 1) - r (2, 0)) / 2,
      (r (0, 1) - r (0, 0)) / 2] with ht'
    refine ⟨t', rfl, ?_⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := ang_values t'
    rw [planes_H]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    rw [g1, g2, g3, g4, g5, g6]
    simp only [ht', Matrix.cons_val]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | O =>
    have r00 := R' (0, 0) (by decide)
    have r10 := R' (1, 0) (by decide)
    have r20 := R' (2, 0) (by decide)
    have r01 := R' (0, 1) (by decide)
    have r11 := R' (1, 1) (by decide)
    have r21 := R' (2, 1) (by decide)
    have r02 := R' (0, 2) (by decide)
    have r12 := R' (1, 2) (by decide)
    have r22 := R' (2, 2) (by decide)
    have r03 := R' (0, 3) (by decide)
    have r13 := R' (1, 3) (by decide)
    have r23 := R' (2, 3) (by decide)
    -- `t_i - t_j = (t₀ - t_j) - (t₀ - t_i) = (t₀ + t_i) - (t₀ + t_j)`
    have a1 := r00.add3 r22.neg r12 (by rw [h1, h9, h8]; ring)
    have a2 := r00.add3 r13.neg r23 (by rw [h1, h11, h12]; ring)
    have a3 := r10.add3 r02.neg r22 (by rw [h2, h7, h9]; ring)
    have a4 := r10.add3 r23.neg r03 (by rw [h2, h12, h10]; ring)
    have a5 := r20.add3 r12.neg r02 (by rw [h3, h8, h7]; ring)
    have a6 := r20.add3 r03.neg r13 (by rw [h3, h10, h11]; ring)
    -- `t_i + t_j = (t₀ + t_i) - (t₀ - t_j) = (t₀ + t_j) - (t₀ - t_i)`
    have b1 := r01.add3 r13.neg r22 (by rw [h4, h11, h9]; ring)
    have b2 := r01.add3 r23.neg r12 (by rw [h4, h12, h8]; ring)
    have b3 := r11.add3 r23.neg r02 (by rw [h5, h12, h7]; ring)
    have b4 := r11.add3 r03.neg r22 (by rw [h5, h10, h9]; ring)
    have b5 := r21.add3 r03.neg r12 (by rw [h6, h10, h8]; ring)
    have b6 := r21.add3 r13.neg r02 (by rw [h6, h11, h7]; ring)
    set t' : Fin 4 → ℝ := ![(r (0, 2) + r (0, 3)) / 2, (r (0, 3) - r (0, 2)) / 2,
      (r (1, 3) - r (1, 2)) / 2, (r (2, 3) - r (2, 2)) / 2] with ht'
    refine ⟨t', trivial, ?_⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := ang_values t'
    rw [planes_O']
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    rw [g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]
    simp only [ht', Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Lemmas 6.5 and 8.3 (Short torus parameter)**: if `n Δ(exp t) < 16/9`, there is `t'` in the
torus with the same angles modulo `2π`, so that `exp(t') = exp(t)`, and
`|t'|² ≤ π² n / (d + 4) · Δ(exp t)`. For `K = ℂ` the condition is `Δ < 2/9` and the bound is
`4 π² Δ / 3`. -/
theorem short_torus (h : K.n * defT K t < 16 / 9) :
    ∃ t' ∈ torus K, (∀ w ∈ planes K, ∃ N : ℤ, ang w t = ang w t' + 2 * Real.pi * N) ∧
      nsq t' ≤ Real.pi ^ 2 * K.n / (K.d + 4) * defT K t := by
  obtain ⟨t', ht', hang⟩ := exists_torus_rep h
  refine ⟨t', ht', fun w hw => by rw [hang w hw]; exact (rep_spec _).1, ?_⟩
  have hiso := isotropy_planes ht'
  have h1 : ∑ w ∈ planes K, ang w t' ^ 2 ≤
      Real.pi ^ 2 / 2 * ∑ w ∈ planes K, (1 - Real.cos (ang w t)) := by
    rw [mul_sum]
    exact sum_le_sum fun w hw => by rw [hang w hw]; exact sq_rep_le _
  have h2 : ∑ w ∈ planes K, (1 - Real.cos (ang w t)) = K.n / 2 * defT K t := by
    have := (n_pos K).ne'
    rw [defT_eq]; field_simp
  rw [hiso, h2] at h1
  have hd : (0 : ℝ) < K.d + 4 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

end RotationSeparation
