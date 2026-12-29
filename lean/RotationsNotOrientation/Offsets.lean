/-
"Rotation Maps and Copying", Section 3: sums of single-offset functions, the tool for
Theorem 3.4 (single-offset limit).

With `x = j - i` and `y = l - i`, a single-offset function depends on `x` alone, on `y` alone or on
`x - y` alone. The product of the three difference operators that shift `y`, `x`, and both by a step
`h` annihilates every sum of such functions (`SingleOffset.tripleDiff`), and it multiplies the phase
`e^{i(λ₂x + λ₃y)}` by `(e^{iλ₂h} - 1)(e^{iλ₃h} - 1)(e^{i(λ₂+λ₃)h} - 1)`. No regularity of the
single-offset functions is assumed. "For generic inputs" means off the zero set of a nonzero
trilinear form of the inputs, which is an open dense set (`ForGenericInputs.exists_open_dense`).
At integer positions the step `h = 1` gives the criterion `λ_k ≡ 0 (mod 2π)`
(`phase_singleOffset_int_iff`).
-/
import RotationsNotOrientation.Relative
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Polynomial

namespace RotationsNotOrientation

/-! ### Sums of single-offset functions -/

section Offsets

variable {G R : Type*} [AddCommGroup G]

/-- `F(x, y) = f₁(x) + f₂(y) + f₃(x - y)`: a sum of single-offset functions. -/
def SingleOffset [Add R] (F : G → G → R) : Prop :=
  ∃ f₁ f₂ f₃ : G → R, ∀ x y, F x y = f₁ x + f₂ y + f₃ (x - y)

/-- The product of the three difference operators with step `h`, which shift `y`, `x` and both. -/
def tripleDiff [AddCommGroup R] (h : G) (F : G → G → R) (x y : G) : R :=
  F (x + h + h) (y + h + h) - F (x + h + h) (y + h) - F (x + h) (y + h + h) + F (x + h) y +
    F x (y + h) - F x y

/-- `tripleDiff` is the product of the three operators of the paper's proof. -/
lemma tripleDiff_eq [AddCommGroup R] (h : G) (F : G → G → R) :
    let D₁ : (G → G → R) → G → G → R := fun F x y => F x (y + h) - F x y
    let D₂ : (G → G → R) → G → G → R := fun F x y => F (x + h) y - F x y
    let D₃ : (G → G → R) → G → G → R := fun F x y => F (x + h) (y + h) - F x y
    tripleDiff h F = D₁ (D₂ (D₃ F)) := by
  funext x y
  simp only [tripleDiff]
  abel

/-- The triple difference annihilates every sum of single-offset functions. -/
theorem SingleOffset.tripleDiff [AddCommGroup R] {F : G → G → R} (hF : SingleOffset F) (h : G) :
    tripleDiff h F = 0 := by
  obtain ⟨f₁, f₂, f₃, hf⟩ := hF
  funext x y
  have e1 : x + h + h - (y + h + h) = x - y := by abel
  have e2 : x + h + h - (y + h) = x - y + h := by abel
  have e3 : x + h - (y + h + h) = x - (y + h) := by abel
  have e4 : x + h - y = x - y + h := by abel
  simp only [RotationsNotOrientation.tripleDiff, hf, e1, e2, e3, e4, Pi.zero_apply]
  abel

section Ring

variable [CommRing R]

lemma SingleOffset.add {F F' : G → G → R} (h : SingleOffset F) (h' : SingleOffset F') :
    SingleOffset fun x y => F x y + F' x y := by
  obtain ⟨f₁, f₂, f₃, hf⟩ := h
  obtain ⟨g₁, g₂, g₃, hg⟩ := h'
  exact ⟨f₁ + g₁, f₂ + g₂, f₃ + g₃, fun x y => by simp only [hf, hg, Pi.add_apply]; ring⟩

lemma SingleOffset.const_mul {F : G → G → R} (h : SingleOffset F) (r : R) :
    SingleOffset fun x y => r * F x y := by
  obtain ⟨f₁, f₂, f₃, hf⟩ := h
  exact ⟨fun x => r * f₁ x, fun x => r * f₂ x, fun x => r * f₃ x, fun x y => by
    simp only [hf]; ring⟩

lemma SingleOffset.zero : SingleOffset fun _ _ : G => (0 : R) := ⟨0, 0, 0, fun x y => by simp⟩

lemma SingleOffset.sub {F F' : G → G → R} (h : SingleOffset F) (h' : SingleOffset F') :
    SingleOffset fun x y => F x y - F' x y := by
  have := h.add (h'.const_mul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

lemma SingleOffset.sum {ι : Type*} (s : Finset ι) {F : ι → G → G → R}
    (h : ∀ i ∈ s, SingleOffset (F i)) : SingleOffset fun x y => ∑ i ∈ s, F i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SingleOffset.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma SingleOffset.left (f : G → R) : SingleOffset fun x _ => f x :=
  ⟨f, 0, 0, fun x y => by simp⟩

lemma SingleOffset.right (f : G → R) : SingleOffset fun _ y => f y :=
  ⟨0, f, 0, fun x y => by simp⟩

lemma SingleOffset.diff (f : G → R) : SingleOffset fun x y => f (x - y) :=
  ⟨0, 0, f, fun x y => by simp⟩

end Ring

/-- A real function is a sum of real single-offset functions if it is one over `ℂ`. -/
lemma singleOffset_ofReal {F : G → G → ℝ} :
    SingleOffset (fun x y => (F x y : ℂ)) ↔ SingleOffset F := by
  constructor
  · rintro ⟨f₁, f₂, f₃, h⟩
    refine ⟨fun x => (f₁ x).re, fun x => (f₂ x).re, fun x => (f₃ x).re, fun x y => ?_⟩
    have := congrArg Complex.re (h x y)
    simpa using this
  · rintro ⟨f₁, f₂, f₃, h⟩
    exact ⟨fun x => f₁ x, fun x => f₂ x, fun x => f₃ x, fun x y => by simp only [h]; push_cast; rfl⟩

end Offsets

/-! ### Phases -/

section Phases

/-- The phase `e^{i(λ₂ x + λ₃ y)}` of a term with weights `(λ₁, λ₂, λ₃)`. -/
noncomputable def phase (l₂ l₃ x y : ℝ) : ℂ := Complex.exp (Complex.I * (l₂ * x + l₃ * y))

lemma phase_zero (l₂ l₃ : ℝ) : phase l₂ l₃ 0 0 = 1 := by simp [phase]

lemma phase_eq_mul (l₂ l₃ x y : ℝ) :
    phase l₂ l₃ x y = phase l₂ 0 x 0 * phase 0 l₃ 0 y := by
  rw [phase, phase, phase, ← Complex.exp_add]; congr 1; push_cast; ring

/-- The triple difference multiplies a phase by a constant. -/
lemma tripleDiff_phase (l₂ l₃ h x y : ℝ) : tripleDiff h (phase l₂ l₃) x y =
    (Complex.exp (Complex.I * (l₂ * h)) - 1) * (Complex.exp (Complex.I * (l₃ * h)) - 1) *
      (Complex.exp (Complex.I * ((l₂ + l₃) * h)) - 1) * phase l₂ l₃ x y := by
  have e : ∀ a b : ℝ, phase l₂ l₃ (x + a) (y + b) = Complex.exp (Complex.I * (l₂ * a)) *
      Complex.exp (Complex.I * (l₃ * b)) * phase l₂ l₃ x y := fun a b => by
    rw [phase, phase, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : ∀ l : ℝ, Complex.exp (Complex.I * (l * (h + h : ℝ))) =
      Complex.exp (Complex.I * (l * h)) * Complex.exp (Complex.I * (l * h)) := fun l => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : Complex.exp (Complex.I * ((l₂ + l₃) * h)) =
      Complex.exp (Complex.I * (l₂ * h)) * Complex.exp (Complex.I * (l₃ * h)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e0 : ∀ l : ℝ, Complex.exp (Complex.I * (l * (0 : ℝ))) = 1 := fun l => by simp
  have h1 := e (h + h) (h + h); have h2 := e (h + h) h; have h3 := e h (h + h)
  have h4 := e h 0; have h5 := e 0 h
  rw [add_zero, e0] at h4 h5
  simp only [tripleDiff, add_assoc]
  rw [h1, h2, h3, h4, h5, e2, e2, e3]
  ring

/-- `e^{iλh} ≠ 1` for a nonzero `λ` and a small step `h`. -/
lemma exp_ne_one {l h : ℝ} (hl : l ≠ 0) (hh : 0 < h) (h1 : |l| * h ≤ 1) :
    Complex.exp (Complex.I * (l * h)) - 1 ≠ 0 := by
  rw [sub_ne_zero, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h2 : l * h = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h3 : n ≠ 0 := by
    rintro rfl
    simp [hl, hh.ne'] at h2
  have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h3
  have h5 : |l| * h = |(n : ℝ)| * (2 * Real.pi) := by
    rw [← abs_of_pos hh, ← abs_mul, h2, abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_gt_three]

/-- For nonzero weights there is a step for which the constant of `tripleDiff_phase` is not zero. -/
lemma exists_step {l₂ l₃ : ℝ} (h2 : l₂ ≠ 0) (h3 : l₃ ≠ 0) (h23 : l₂ + l₃ ≠ 0) :
    ∃ h : ℝ, ∀ x y, tripleDiff h (phase l₂ l₃) x y ≠ 0 := by
  set h : ℝ := 1 / (1 + |l₂| + |l₃|) with hh
  have p2 := abs_nonneg l₂
  have p3 := abs_nonneg l₃
  have hh0 : 0 < h := by positivity
  have hle : ∀ l : ℝ, |l| ≤ |l₂| + |l₃| → |l| * h ≤ 1 := fun l hl => by
    rw [hh, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨h, fun x y => ?_⟩
  rw [tripleDiff_phase]
  have e : (l₂ + l₃ : ℂ) = ((l₂ + l₃ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (exp_ne_one h2 hh0 (hle _ (by linarith)))
    (exp_ne_one h3 hh0 (hle _ (by linarith)))) (exp_ne_one h23 hh0 (hle _ (abs_add_le _ _))))
    (Complex.exp_ne_zero _)

/-- **Theorem 3.4**, the criterion for one term: if `λ₁ + λ₂ + λ₃ = 0`, the phase
`e^{i(λ₂ x + λ₃ y)}` is a sum of single-offset functions if and only if some `λ_k` is zero. -/
theorem phase_singleOffset_iff {l₁ l₂ l₃ : ℝ} (h : l₁ + l₂ + l₃ = 0) :
    SingleOffset (phase l₂ l₃) ↔ l₁ = 0 ∨ l₂ = 0 ∨ l₃ = 0 := by
  constructor
  · intro hs
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3⟩ := hne
    obtain ⟨s, hs'⟩ := exists_step h2 h3 fun h23 => h1 (by linarith)
    exact hs' 0 0 (by rw [hs.tripleDiff]; rfl)
  · rintro (h1 | h2 | h3)
    · refine ⟨0, 0, fun z => Complex.exp (Complex.I * (l₂ * z)), fun x y => ?_⟩
      have : l₃ = -l₂ := by linarith
      simp only [phase, this, Pi.zero_apply, zero_add]
      congr 1; push_cast; ring
    · exact ⟨0, fun y => Complex.exp (Complex.I * (l₃ * y)), 0, fun x y => by simp [phase, h2]⟩
    · exact ⟨fun x => Complex.exp (Complex.I * (l₂ * x)), 0, 0, fun x y => by simp [phase, h3]⟩

/-- `λ ≡ 0 (mod 2π)`. -/
def IsZeroMod (l : ℝ) : Prop := ∃ n : ℤ, l = n * (2 * Real.pi)

lemma isZeroMod_zero : IsZeroMod 0 := ⟨0, by simp⟩

/-- `e^{iλ} = 1` exactly for the multiples `λ` of `2π`. -/
lemma exp_sub_one_eq_zero_iff (l : ℝ) :
    Complex.exp (Complex.I * (l * (1 : ℝ))) - 1 = 0 ↔ IsZeroMod l := by
  rw [sub_eq_zero, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ⟨fun hn => ?_, fun hn => ?_⟩
  · have := congrArg Complex.im hn
    simpa using this
  · rw [hn]; push_cast; ring

/-- A nonzero weight of size less than `2π` is not a multiple of `2π`. -/
lemma not_isZeroMod {l : ℝ} (h0 : l ≠ 0) (h : |l| < 2 * Real.pi) : ¬ IsZeroMod l := by
  rintro ⟨n, rfl⟩
  have h1 : n ≠ 0 := by rintro rfl; simp at h0
  have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h1
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h
  nlinarith [Real.two_pi_pos]

/-- For the step `h = 1` the constant of `tripleDiff_phase` is not zero when no weight is a multiple
of `2π`. -/
lemma tripleDiff_phase_one {l₂ l₃ : ℝ} (h2 : ¬ IsZeroMod l₂) (h3 : ¬ IsZeroMod l₃)
    (h23 : ¬ IsZeroMod (l₂ + l₃)) (x y : ℝ) : tripleDiff 1 (phase l₂ l₃) x y ≠ 0 := by
  rw [tripleDiff_phase, ← Complex.ofReal_add]
  rw [← exp_sub_one_eq_zero_iff] at h2 h3 h23
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h23) (Complex.exp_ne_zero _)

/-- The triple difference at integer positions with step `1`. -/
lemma tripleDiff_int {R : Type*} [AddCommGroup R] (F : ℝ → ℝ → R) (x y : ℤ) :
    tripleDiff (1 : ℤ) (fun x y : ℤ => F x y) x y = tripleDiff (1 : ℝ) F x y := by
  simp [tripleDiff]

/-- A sum of single-offset functions of real offsets is one of integer offsets. -/
lemma SingleOffset.int {R : Type*} [Add R] {F : ℝ → ℝ → R} (h : SingleOffset F) :
    SingleOffset fun x y : ℤ => F x y := by
  obtain ⟨f₁, f₂, f₃, h⟩ := h
  exact ⟨fun x => f₁ x, fun y => f₂ y, fun z => f₃ z, fun x y => by simp only [h, Int.cast_sub]⟩

/-- "Integer positions", the criterion for one term: at integer positions the phase
`e^{i(λ₂ x + λ₃ y)}` is a sum of single-offset functions if and only if some `λ_k ≡ 0 (mod 2π)`. The
sum of the weights only has to vanish modulo `2π`, which is what invariance at integer positions
gives. -/
theorem phase_singleOffset_int_iff {l₁ l₂ l₃ : ℝ} (h : IsZeroMod (l₁ + l₂ + l₃)) :
    SingleOffset (fun x y : ℤ => phase l₂ l₃ x y) ↔
      IsZeroMod l₁ ∨ IsZeroMod l₂ ∨ IsZeroMod l₃ := by
  obtain ⟨N, hN⟩ := h
  have hper : ∀ (n z : ℤ), Complex.exp (Complex.I * ((n * (2 * Real.pi) : ℝ) * z)) = 1 :=
    fun n z => Complex.exp_eq_one_iff.2 ⟨n * z, by push_cast; ring⟩
  constructor
  · intro hs
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3⟩ := hne
    refine tripleDiff_phase_one h2 h3 (fun ⟨n, hn⟩ => h1 ⟨N - n, ?_⟩) (0 : ℤ) (0 : ℤ) ?_
    · push_cast; linarith
    · rw [← tripleDiff_int, hs.tripleDiff]; rfl
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩ | ⟨n, hn⟩)
    · refine ⟨0, 0, fun z => Complex.exp (Complex.I * (l₂ * z)), fun x y => ?_⟩
      have : l₃ = -l₂ + (N - n) * (2 * Real.pi) := by linarith
      have e : phase l₂ l₃ x y = Complex.exp (Complex.I * (l₂ * ((x - y : ℤ) : ℂ))) *
          Complex.exp (Complex.I * ((((N - n : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * y)) := by
        rw [phase, ← Complex.exp_add, this]; congr 1; push_cast; ring
      rw [hper] at e
      simp [e]
    · refine ⟨0, fun y => Complex.exp (Complex.I * (l₃ * y)), 0, fun x y => ?_⟩
      have e : phase l₂ l₃ x y = Complex.exp (Complex.I * ((n * (2 * Real.pi) : ℝ) * x)) *
          Complex.exp (Complex.I * (l₃ * y)) := by
        rw [phase, ← Complex.exp_add, hn]; congr 1; push_cast; ring
      rw [hper] at e
      simp [e]
    · refine ⟨fun x => Complex.exp (Complex.I * (l₂ * x)), 0, 0, fun x y => ?_⟩
      have e : phase l₂ l₃ x y = Complex.exp (Complex.I * (l₂ * x)) *
          Complex.exp (Complex.I * ((n * (2 * Real.pi) : ℝ) * y)) := by
        rw [phase, ← Complex.exp_add, hn]; congr 1; push_cast; ring
      rw [hper] at e
      simp [e]

end Phases

/-! ### Scores -/

section Scores

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup G]

/-- The score at the positions `(i, j, l)` is a sum of single-offset functions, that is, of
functions of one of the offsets `j - i`, `l - i` and `j - l`. Positions are real or integer. -/
def ScoreSingleOffset (T : Tri V) (A B C : G → V →L[ℝ] V) (q k k' : V) : Prop :=
  ∃ f₁ f₂ f₃ : G → ℝ, ∀ i j l, T (A i q) (B j k) (C l k') = f₁ (j - i) + f₂ (l - i) + f₃ (j - l)

/-- For a relative score it is enough to look at the query position `0`. -/
lemma scoreSingleOffset_iff {T : Tri V} {A B C : G → V →L[ℝ] V} (h0 : A 0 = 1)
    (hr : ∀ q k k' (i j l i' j' l' : G), j - i = j' - i' → l - i = l' - i' →
      T (A i q) (B j k) (C l k') = T (A i' q) (B j' k) (C l' k')) (q k k' : V) :
    ScoreSingleOffset T A B C q k k' ↔ SingleOffset fun x y => T q (B x k) (C y k') := by
  constructor
  · rintro ⟨f₁, f₂, f₃, h⟩
    refine ⟨f₁, f₂, f₃, fun x y => ?_⟩
    have := h 0 x y
    simpa only [h0, one_apply_eq_self, sub_zero] using this
  · rintro ⟨f₁, f₂, f₃, h⟩
    refine ⟨f₁, f₂, f₃, fun i j l => ?_⟩
    have := h (j - i) (l - i)
    rw [show j - l = j - i - (l - i) by abel, ← this,
      hr q k k' i j l 0 (j - i) (l - i) (by simp) (by simp), h0, one_apply_eq_self]

/-- A score that is a sum of single-offset functions at real positions is one at the integers. -/
lemma ScoreSingleOffset.int {T : Tri V} {A B C : ℝ → V →L[ℝ] V} {q k k' : V}
    (h : ScoreSingleOffset T A B C q k k') :
    ScoreSingleOffset T (fun n : ℤ => A n) (fun n => B n) (fun n => C n) q k k' := by
  obtain ⟨f₁, f₂, f₃, h⟩ := h
  exact ⟨fun x => f₁ x, fun y => f₂ y, fun z => f₃ z, fun i j l => by
    simp only [h, Int.cast_sub]⟩

/-- `P` holds for generic inputs: off the zero set of a nonzero trilinear form of the inputs. -/
def ForGenericInputs (P : V → V → V → Prop) : Prop :=
  ∃ Q : Tri V, Q ≠ 0 ∧ ∀ u v w, Q u v w ≠ 0 → P u v w

/-- What fails for generic inputs does not hold for all inputs. -/
lemma ForGenericInputs.not_forall {P : V → V → V → Prop}
    (h : ForGenericInputs fun u v w => ¬ P u v w) : ¬ ∀ u v w, P u v w := by
  obtain ⟨Q, hQ, h1⟩ := h
  refine fun h => hQ (LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => ?_)
  by_contra h2
  exact h1 u v w h2 (h u v w)

/-- If the triple difference of the score is not zero for one choice of inputs, the score is not a
sum of single-offset functions for generic inputs. -/
theorem generic_of_ne {T : Tri V} {B C : G → V →L[ℝ] V} (h x y : G) {u v w : V}
    (hne : tripleDiff h (fun x y => T u (B x v) (C y w)) x y ≠ 0) :
    ForGenericInputs fun u v w => ¬ SingleOffset fun x y => T u (B x v) (C y w) := by
  let Q : Tri V := Tri.of (fun u v w => tripleDiff h (fun x y => T u (B x v) (C y w)) x y)
    (fun _ _ _ _ => by simp only [tripleDiff, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ _ => by simp only [tripleDiff, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ => by simp only [tripleDiff, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ _ => by simp only [tripleDiff, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ => by simp only [tripleDiff, map_add]; ring)
    (fun _ _ _ _ => by simp only [tripleDiff, map_smul, smul_eq_mul]; ring)
  have hQ : ∀ u v w, Q u v w = tripleDiff h (fun x y => T u (B x v) (C y w)) x y :=
    fun _ _ _ => rfl
  refine ⟨Q, fun h0 => hne ?_, fun u v w hq hs => hq ?_⟩
  · rw [← hQ, h0]; rfl
  · rw [hQ, hs.tripleDiff]; rfl

variable [FiniteDimensional ℝ V]

/-- Generic inputs contain an open dense set of triples of vectors. -/
theorem ForGenericInputs.exists_open_dense {P : V → V → V → Prop} (h : ForGenericInputs P) :
    ∃ U : Set (V × V × V), IsOpen U ∧ Dense U ∧ ∀ p ∈ U, P p.1 p.2.1 p.2.2 := by
  obtain ⟨Q, hQ, hP⟩ := h
  have hc : Continuous fun p : V × V × V => Q p.1 p.2.1 p.2.2 :=
    ((Q.toCont.continuous.comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
  refine ⟨{p | Q p.1 p.2.1 p.2.2 ≠ 0}, isOpen_ne_fun hc continuous_const, ?_,
    fun p hp => hP _ _ _ hp⟩
  obtain ⟨u, v, w, hne⟩ : ∃ u v w, Q u v w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ (LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => hcon u v w)
  rintro ⟨a, b, c⟩
  -- on the line `(a, b, c) + t (u, v, w)` the form is a cubic polynomial in `t`
  let f : ℝ → V × V × V := fun t => (a + t • u, b + t • v, c + t • w)
  have hf : Continuous f := by fun_prop
  set p : Polynomial ℝ := Polynomial.C (Q a b c) +
    Polynomial.C (Q u b c + Q a v c + Q a b w) * Polynomial.X +
    Polynomial.C (Q u v c + Q u b w + Q a v w) * Polynomial.X ^ 2 +
    Polynomial.C (Q u v w) * Polynomial.X ^ 3 with hp
  have hpe : ∀ t, p.eval t = Q (f t).1 (f t).2.1 (f t).2.2 := fun t => by
    simp only [hp, f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  have hp0 : p ≠ 0 := fun h0 => hne (by
    have e : p.coeff 3 = Q u v w := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [← e, h0, Polynomial.coeff_zero])
  have hd : Dense {t : ℝ | p.eval t ≠ 0} := by
    have : {t : ℝ | p.eval t ≠ 0} = (↑p.roots.toFinset : Set ℝ)ᶜ := by
      ext t; simp [hp0]
    rw [this]
    exact (Finset.finite_toSet _).countable.dense_compl ℝ
  have h1 : f 0 ∈ closure (f '' {t : ℝ | p.eval t ≠ 0}) :=
    image_closure_subset_closure_image hf ⟨0, hd 0, rfl⟩
  have h2 : f 0 = (a, b, c) := by simp [f]
  rw [h2] at h1
  refine closure_mono ?_ h1
  rintro _ ⟨t, ht, rfl⟩
  exact fun h0 => ht (by rw [hpe]; exact h0)

end Scores

end RotationsNotOrientation
