/-
"How many points can a rotation separate?", identities of the octonions that are used in the proof
of Lemma 10.3 (Trace at a fixed overlap) for `K = 𝕆`: `ū (u x) = |u|² x`, `(u x) u = u (x u)` and
the three Moufang identities. The octonions are not associative, so brackets matter.
-/
import RotationSeparation.Automorphism

namespace RotationSeparation

open Quaternion Oct

/-- Two octonions are equal if their eight coordinates are. -/
macro "oct_ring" : tactic => `(tactic| (
  ext1 <;> ext <;>
  simp only [Oct.normSq, fst_mul, snd_mul, fst_star, snd_star, fst_smul, snd_smul,
    Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul] <;> ring))

lemma star_mul_cancel (u x : Oct) : star u * (u * x) = Oct.normSq u • x := by oct_ring

lemma mul_star_cancel (u x : Oct) : (x * u) * star u = Oct.normSq u • x := by
  have h := congrArg star (star_mul_cancel (star u) (star x))
  rwa [star_mul, star_mul, star_star, star_star, normSq_star, oct_star_smul, star_star] at h

lemma mul_mul_star_cancel (u x : Oct) : (x * star u) * u = Oct.normSq u • x := by
  have h := mul_star_cancel (star u) x
  rwa [star_star, normSq_star] at h

lemma mul_star_mul_cancel (u x : Oct) : u * (star u * x) = Oct.normSq u • x := by
  have h := star_mul_cancel (star u) x
  rwa [star_star, normSq_star] at h

/-- The octonions are flexible. -/
lemma flexible (u x : Oct) : (u * x) * u = u * (x * u) := by oct_ring

/-- The right Moufang identity. -/
lemma moufang_right (u x y : Oct) : ((x * u) * y) * u = x * ((u * y) * u) := by oct_ring

/-- The left Moufang identity. -/
lemma moufang_left (u x y : Oct) : u * (x * (u * y)) = ((u * x) * u) * y := by
  have h := congrArg star (moufang_right (star u) (star y) (star x))
  simp only [star_mul, star_star] at h
  rw [h, flexible]

lemma re_mul_comm' (x y : Oct) : (x * y).re = (y * x).re := by
  simp only [Oct.re_def, fst_mul, Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

lemma re_mul_assoc (x y z : Oct) : ((x * y) * z).re = (x * (y * z)).re := by
  simp only [Oct.re_def, fst_mul, snd_mul, Quaternion.re_sub, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

lemma ext_re {x y : Oct} (h : ∀ z, (x * z).re = (y * z).re) : x = y := by
  have h1 : inn (x - y) (x - y) = 0 := by
    rw [← re_mul_star, sub_mul]
    have := h (star (x - y))
    simp only [Oct.re_def, fst_sub, Quaternion.re_sub] at this ⊢
    linarith
  rw [inn_self, Oct.normSq] at h1
  have h2 := Quaternion.normSq_nonneg (a := (x - y).fst)
  have h3 := Quaternion.normSq_nonneg (a := (x - y).snd)
  refine sub_eq_zero.1 (Oct.ext ?_ ?_)
  · exact Quaternion.normSq_eq_zero.1 (by linarith)
  · exact Quaternion.normSq_eq_zero.1 (by linarith)

/-- The middle Moufang identity. -/
lemma moufang (u x y : Oct) : (u * x) * (y * u) = (u * (x * y)) * u := by
  refine ext_re fun z => ?_
  rw [re_mul_assoc, re_mul_assoc, re_mul_comm', re_mul_assoc, moufang_right, ← re_mul_assoc,
    ← re_mul_assoc, re_mul_comm', ← re_mul_assoc, ← re_mul_assoc]

end RotationSeparation
