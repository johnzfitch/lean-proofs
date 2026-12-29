/-
"Rotation Maps and Copying", the trace form `tr(XYZ)` on `2 × 2` matrix chunks with
slot-dependent rotations. The paper defines the form in Section 2 for the synthetic tasks, and
reports after Theorem 3.4 a numerical check that it is not separable under these maps. This file
proves the statement behind the check.

The maps multiply a matrix by rotations from the left and from the right, with the rates `(g, h)`
on the queries, `(h, k)` on the first keys and `(k, g)` on the second keys, as in the function
`trace2_maps` of the paper's code. For the inputs `X = Y = 1` the score is the real part of a phase
with the weights `g - h`, `h - k`, `k - g`.
-/
import RotationsNotOrientation.Bounded
import RotationsNotOrientation.Offsets

namespace RotationsNotOrientation

open Matrix

/-- The `2 × 2` matrix with the entries `x`, row by row. -/
def mat2 (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x 0, x 1; x 2, x 3]

/-- The trace form `tr(XYZ)` on one chunk. -/
def traceT : Tri (Fin 4 → ℝ) :=
  Tri.of (fun x y z => (mat2 x * mat2 y * mat2 z).trace)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)

lemma traceT_apply (x y z : Fin 4 → ℝ) :
    traceT x y z = (mat2 x * mat2 y * mat2 z).trace := rfl

/-- The trace head form, of width `4 m`. -/
abbrev traceForm (m : ℕ) : Tri (Chunked m 4) := chunkSum traceT m

/-- The rotation of the plane by the angle `a`. -/
noncomputable def rot2 (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos a, -Real.sin a; Real.sin a, Real.cos a]

lemma rot2_add (a b : ℝ) : rot2 (a + b) = rot2 a * rot2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2, mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rot2_transpose (a : ℝ) : (rot2 a)ᵀ = rot2 (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2]

/-- The map `X ↦ R(a) X R(b)ᵀ` on the entries of a `2 × 2` matrix. -/
noncomputable def slot4 (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos a * Real.cos b, -(Real.cos a * Real.sin b),
        -(Real.sin a * Real.cos b), Real.sin a * Real.sin b;
     Real.cos a * Real.sin b, Real.cos a * Real.cos b,
        -(Real.sin a * Real.sin b), -(Real.sin a * Real.cos b);
     Real.sin a * Real.cos b, -(Real.sin a * Real.sin b),
        Real.cos a * Real.cos b, -(Real.cos a * Real.sin b);
     Real.sin a * Real.sin b, Real.sin a * Real.cos b,
        Real.cos a * Real.sin b, Real.cos a * Real.cos b]

lemma mat2_slot4 (a b : ℝ) (x : Fin 4 → ℝ) :
    mat2 (slot4 a b *ᵥ x) = rot2 a * mat2 x * (rot2 b)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2, slot4, rot2, mulVec, dotProduct, Fin.sum_univ_four, mul_apply,
      Fin.sum_univ_two] <;> ring

lemma mat2_injective : Function.Injective mat2 := by
  intro x y h
  have := fun i j => congrFun (congrFun h i) j
  ext i
  fin_cases i
  exacts [this 0 0, this 0 1, this 1 0, this 1 1]

lemma slot4_zero : slot4 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slot4]

lemma slot4_add (a a' b b' : ℝ) : slot4 (a + a') (b + b') = slot4 a b * slot4 a' b' := by
  refine ext_of_mulVec_single fun i => mat2_injective ?_
  rw [← mulVec_mulVec, mat2_slot4, mat2_slot4, mat2_slot4, rot2_add a a',
    rot2_add b b', transpose_mul]
  simp only [Matrix.mul_assoc]

lemma continuous_slot4 (g h : ℝ) : Continuous fun t : ℝ => slot4 (g * t) (h * t) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [slot4] <;> fun_prop

lemma abs_slot4_le (a b : ℝ) (i j : Fin 4) : |slot4 a b i j| ≤ 1 := by
  have h : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x| * |y| ≤ 1 := fun x y hx hy =>
    (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have ca := Real.abs_cos_le_one a
  have sa := Real.abs_sin_le_one a
  have cb := Real.abs_cos_le_one b
  have sb := Real.abs_sin_le_one b
  fin_cases i <;> fin_cases j <;> simp [slot4, abs_mul, h, ca, sa, cb, sb]

variable {m : ℕ}

/-- The slot-dependent rotations: on the chunk `c` the map at position `t` is
`X ↦ R(g_c t) X R(h_c t)ᵀ`. -/
noncomputable def slotGroup (g h : Fin m → ℝ) : OnePar (Chunked m 4) :=
  conjGroup (fun _ => 1) (fun c t => slot4 (g c * t) (h c * t))
    (fun c => by simp only [mul_zero, slot4_zero])
    (fun c s t => by simp only [mul_add, slot4_add]) fun c => continuous_slot4 (g c) (h c)

lemma slotGroup_apply (g h : Fin m → ℝ) (t : ℝ) (x : Chunked m 4) (c : Fin m) :
    mat2 (slotGroup g h t x c) = rot2 (g c * t) * mat2 (x c) * (rot2 (h c * t))ᵀ := by
  rw [slotGroup, conjGroup_apply, ← mat2_slot4]
  simp

lemma slotGroup_bounded (g h : Fin m → ℝ) : BoundedMap (slotGroup g h) :=
  conjGroup_bounded _ _ _ _ _ fun _ _ => abs_slot4_le _ _

/-- The trace form with the slot-dependent rotations `(g, h)`, `(h, k)`, `(k, g)` has a relative
score. -/
theorem trace_relative (g h k : Fin m → ℝ) :
    IsRelative (traceForm m) (slotGroup g h) (slotGroup h k) (slotGroup k g) := by
  rw [relative_iff_stab]
  intro t x y z
  simp only [chunkSum_apply, traceT_apply, slotGroup_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∀ a, (rot2 a)ᵀ * rot2 a = 1 := fun a => by
    rw [rot2_transpose, ← rot2_add]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot2]
  calc _ = (rot2 (g c * t) * (mat2 (x c) * ((rot2 (h c * t))ᵀ * rot2 (h c * t)) * mat2 (y c) *
        ((rot2 (k c * t))ᵀ * rot2 (k c * t)) * mat2 (z c) * (rot2 (g c * t))ᵀ)).trace := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [trace_mul_comm]
          simp only [e, Matrix.mul_one, Matrix.mul_assoc]

/-- After Theorem 3.4 the paper reports a numerical check that the trace form with slot-dependent
rotations is not separable. This is the statement behind it: if on some chunk the three rates are
pairwise different, the score is not a sum of single-offset functions, for generic inputs. -/
theorem trace_generic {g h k : Fin m → ℝ} {c : Fin m} (h1 : g c ≠ h c) (h2 : h c ≠ k c)
    (h3 : k c ≠ g c) :
    ForGenericInputs fun x y z => ¬ ScoreSingleOffset (traceForm m) (slotGroup g h)
      (slotGroup h k) (slotGroup k g) x y z := by
  simp only [scoreSingleOffset_iff (slotGroup g h).map_zero (trace_relative g h k)]
  -- for `X = Y = 1` the score is the real part of a phase
  have key : ∀ (w : Fin 4 → ℝ) (x y : ℝ), traceForm m (single c ![1, 0, 0, 1])
      (slotGroup h k x (single c ![1, 0, 0, 1])) (slotGroup k g y (single c w)) =
      (((w 0 + w 3 : ℝ) + (w 2 - w 1 : ℝ) * Complex.I) * phase (h c - k c) (k c - g c) x y).re := by
    intro w x y
    have e1 : mat2 ![1, 0, 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
    rw [chunkSum_apply, Finset.sum_eq_single c]
    · rw [traceT_apply, slotGroup_apply, slotGroup_apply, single_same, single_same, e1,
        Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc, trace_mul_comm]
      simp only [← Matrix.mul_assoc, rot2_transpose, ← rot2_add]
      have e2 : phase (h c - k c) (k c - g c) x y = Complex.exp
          ((-(g c * y) + (h c * x + -(k c * x) + k c * y) : ℝ) * Complex.I) := by
        rw [phase]; congr 1; push_cast; ring
      rw [e2, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp [trace_fin_two, rot2, mat2]
      ring
    · intro b _ hb
      rw [traceT_apply, single_ne hb]
      simp [mat2, trace_fin_two]
    · simp
  obtain ⟨s, hs⟩ := exists_step (sub_ne_zero.2 h2) (sub_ne_zero.2 h3) (by
    rw [sub_add_sub_cancel]; exact sub_ne_zero.2 h1.symm)
  have hs := hs 0 0
  have key' : ∀ w : Fin 4 → ℝ, tripleDiff s (fun x y => traceForm m (single c ![1, 0, 0, 1])
      (slotGroup h k x (single c ![1, 0, 0, 1])) (slotGroup k g y (single c w))) 0 0 =
      (((w 0 + w 3 : ℝ) + (w 2 - w 1 : ℝ) * Complex.I) *
        tripleDiff s (phase (h c - k c) (k c - g c)) 0 0).re := fun w => by
    simp only [tripleDiff, key, mul_add, mul_sub, Complex.add_re, Complex.sub_re]
  by_cases h4 : (tripleDiff s (phase (h c - k c) (k c - g c)) 0 0).re = 0
  · refine generic_of_ne s 0 0 (u := single c ![1, 0, 0, 1]) (v := single c ![1, 0, 0, 1])
      (w := single c ![0, 0, 1, 0]) ?_
    rw [key']
    intro h5
    exact hs (Complex.ext h4 (by simpa using h5))
  · refine generic_of_ne s 0 0 (u := single c ![1, 0, 0, 1]) (v := single c ![1, 0, 0, 1])
      (w := single c ![1, 0, 0, 0]) ?_
    rw [key']
    intro h5
    exact h4 (by simpa using h5)

end RotationsNotOrientation
