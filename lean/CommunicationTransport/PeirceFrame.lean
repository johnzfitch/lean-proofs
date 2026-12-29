/-
"Beyond the Communication Map", Proposition 4.4 for a general Jordan algebra: the algebra behind
the Beta law.

`J` is a real Jordan algebra with an associative trace form and a Jordan frame `c_1, …, c_r` of
primitive idempotents. The file proves what the moment recursion in `BetaGeneral.lean` uses about
the Peirce spaces `J_ij = {x | c_i x = x/2, c_j x = x/2}`:

* `u² = (‖u‖²/2)(c_i + c_j)` for `u ∈ J_ij`;
* the orthogonal projection of `x` onto `J_ij` is `4 c_i (c_j x)`;
* for an idempotent `x` of trace one, `∑_(j ≠ i) ‖x_ij‖² = 2 t (1 - t)` with `t = ⟨c_i, x⟩`.

Everything follows from the linearized Jordan identity.
-/
import CommunicationTransport.JordanLift

namespace CommunicationTransport

open Finset

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J]

/-- A Jordan frame: orthogonal idempotents with sum `e`, each primitive in the sense that its Peirce
space `J_1(c_i)` is the line `ℝ c_i`, with `tr c_i = 1`. The number of elements is the rank. -/
structure Jordan.JordanFrame {ι : Type*} [Fintype ι] (tr : J →ₗ[ℝ] ℝ) (c : ι → J) : Prop where
  idem : ∀ i, c i * c i = c i
  orth : ∀ i j, i ≠ j → c i * c j = 0
  sum : ∑ i, c i = 1
  prim : ∀ i x, c i * x = x → ∃ t : ℝ, x = t • c i
  trace : ∀ i, tr (c i) = 1

/-- `tr e = r`, the number of elements of a Jordan frame. -/
lemma Jordan.JordanFrame.tr_one {ι : Type*} [Fintype ι] {tr : J →ₗ[ℝ] ℝ} {c : ι → J}
    (hF : JordanFrame tr c) : tr 1 = Fintype.card ι := by
  rw [← hF.sum, map_sum, sum_congr rfl fun i _ => hF.trace i]; simp

variable [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]

/-- The Peirce space `J_ij`, `i ≠ j`. -/
def Jordan.peirceSpace (c d : J) : Submodule ℝ J where
  carrier := {x | c * x = (1 / 2 : ℝ) • x ∧ d * x = (1 / 2 : ℝ) • x}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [mul_add, h1, h3, smul_add], by rw [mul_add, h2, h4, smul_add]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro t x ⟨h1, h2⟩
    exact ⟨by rw [mul_smul_comm, h1, smul_comm], by rw [mul_smul_comm, h2, smul_comm]⟩

variable [IsCommJordan J] {c d u x : J}

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] in
/-- `2 L_c³ - 3 L_c² + L_c = 0` for an idempotent `c`. -/
lemma Jordan.idem_cubic (hc : c * c = c) (x : J) :
    (2 : ℝ) • (c * (c * (c * x))) = (3 : ℝ) • (c * (c * x)) - c * x := by
  have h := linearized c c x c
  simp only [mul_comm x c, mul_comm (c * x) c, hc] at h
  linear_combination (norm := module) h

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] in
/-- Multiplications by orthogonal idempotents commute. -/
lemma Jordan.orth_comm (hc : c * c = c) (hcd : c * d = 0) (x : J) : d * (c * x) = c * (d * x) := by
  have h := linearized c c d x
  simp only [mul_comm d c, hcd, hc, zero_mul, mul_zero, zero_add] at h
  exact h

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] in
/-- `L_c (L_c L_d) = ½ L_c L_d` for orthogonal idempotents. -/
lemma Jordan.orth_half (hc : c * c = c) (hd : d * d = d) (hcd : c * d = 0) (x : J) :
    c * (c * (d * x)) = (1 / 2 : ℝ) • (c * (d * x)) := by
  have hcomm := orth_comm hc hcd
  have hp : (c + d) * (c + d) = c + d := by
    rw [add_mul, mul_add, mul_add, hc, hd, mul_comm d c, hcd, zero_add, add_zero]
  have e1 : ∀ x, c * (c * (d * x)) + c * (d * (d * x)) = c * (d * x) := by
    intro x
    have h := idem_cubic hp x
    have h1 := idem_cubic hc x
    have h2 := idem_cubic hd x
    simp only [add_mul, mul_add, hcomm] at h
    linear_combination (norm := module) (1 / 6 : ℝ) • h - (1 / 6 : ℝ) • h1 - (1 / 6 : ℝ) • h2
  have e2 := e1 (c * x)
  have e3 := e1 (d * x)
  have e4 := idem_cubic hc (d * x)
  have e5 := idem_cubic hd (c * x)
  simp only [hcomm] at e2 e3 e4 e5
  have e6 := e1 x
  linear_combination (norm := module) (1 / 2 : ℝ) • e6 + e2 - e3 - (1 / 2 : ℝ) • e4 +
    (1 / 2 : ℝ) • e5

omit [IsScalarTower ℝ J J] in
/-- `4 c (d x)` lies in the Peirce space `J_cd`. -/
lemma Jordan.projection_mem (hc : c * c = c) (hd : d * d = d) (hcd : c * d = 0) (x : J) :
    (4 : ℝ) • (c * (d * x)) ∈ peirceSpace c d := by
  refine ⟨by rw [mul_smul_comm, orth_half hc hd hcd, smul_comm], ?_⟩
  have h := orth_half hd hc (by rw [mul_comm, hcd]) x
  rw [orth_comm hc hcd, orth_comm hc hcd] at h
  rw [mul_smul_comm, orth_comm hc hcd, h, smul_comm]

section Trace

variable {tr : J →ₗ[ℝ] ℝ}

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J] in
lemma Jordan.tr_left_comm (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z))) (x y z : J) :
    tr (x * (y * z)) = tr (y * (x * z)) := by
  rw [← htr, mul_comm x y, htr]

omit [IsCommJordan J] in
/-- `4 c (d x)` is the orthogonal projection of `x` onto `J_cd`. -/
lemma Jordan.tr_projection (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hu : u ∈ peirceSpace c d) (x : J) : tr (u * (4 : ℝ) • (c * (d * x))) = tr (u * x) := by
  rw [mul_smul_comm, map_smul, tr_left_comm htr, ← htr, hu.1, smul_mul_assoc, map_smul,
    tr_left_comm htr, ← htr, hu.2, smul_mul_assoc, map_smul]
  simp only [smul_eq_mul]; ring

/-- `u² = (‖u‖²/2)(c + d)` for `u ∈ J_cd`, when `J_1(c)` and `J_1(d)` are lines. -/
theorem Jordan.sq_peirceSpace (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z))) (hc : c * c = c)
    (hd : d * d = d) (hcd : c * d = 0) (hpc : ∀ x, c * x = x → ∃ t : ℝ, x = t • c)
    (hpd : ∀ x, d * x = x → ∃ t : ℝ, x = t • d) (htc : tr c = 1) (htd : tr d = 1)
    (hu : u ∈ peirceSpace c d) : u * u = (tr (u * u) / 2) • (c + d) := by
  have half : ∀ {c : J}, c * c = c → c * u = (1 / 2 : ℝ) • u → c * (c * (u * u)) = c * (u * u) := by
    intro c hc h1
    have h := linearized c u u c
    simp only [mul_comm u c, mul_comm (u * u) c, h1, hc, smul_mul_assoc, mul_smul_comm,
      smul_smul] at h
    linear_combination (norm := module) h
  have line : ∀ {c : J}, c * c = c → c * u = (1 / 2 : ℝ) • u → tr c = 1 →
      (∀ x, c * x = x → ∃ t : ℝ, x = t • c) → c * (u * u) = (tr (u * u) / 2) • c := by
    intro c hc h1 ht hp
    obtain ⟨t, h2⟩ := hp _ (half hc h1)
    have h3 := congrArg tr h2
    rw [← htr, h1, smul_mul_assoc, map_smul, map_smul, ht, smul_eq_mul, smul_eq_mul] at h3
    rw [h2]; congr 1; linarith
  have hp : (c + d) * (c + d) = c + d := by
    rw [add_mul, mul_add, mul_add, hc, hd, mul_comm d c, hcd, zero_add, add_zero]
  have h1 : (c + d) * u = u := by rw [add_mul, hu.1, hu.2]; module
  have h2 : (c + d) * (u * u) = u * u := by
    have h := linearized (c + d) (c + d) u u
    simp only [mul_comm u (c + d), h1, hp] at h
    linear_combination (norm := module) h
  have h3 : u * u = c * (u * u) + d * (u * u) := by rw [← add_mul, h2]
  exact h3.trans (by rw [line hc hu.1 htc hpc, line hd hu.2 htd hpd, smul_add])

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → J}

omit [IsScalarTower ℝ J J] in
/-- For an idempotent `x` and `t = ⟨c_i, x⟩`: `∑_(j ≠ i) ⟨x, x_ij⟩ = 2 t (1 - t)`. -/
theorem Jordan.sum_projection (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hF : JordanFrame tr c) (hx : x * x = x) (i : ι) :
    ∑ j ∈ univ.erase i, tr (x * (4 : ℝ) • (c i * (c j * x))) =
      2 * tr (c i * x) * (1 - tr (c i * x)) := by
  set t := tr (c i * x) with ht
  have h1 : tr (x * (c i * x)) = t := by rw [tr_left_comm htr, hx]
  have h2 : (2 : ℝ) • (c i * (c i * x)) - c i * x = t • c i := by
    obtain ⟨s, hs⟩ := hF.prim i ((2 : ℝ) • (c i * (c i * x)) - c i * x) (by
      rw [mul_sub, mul_smul_comm, idem_cubic (hF.idem i)]; module)
    have h3 := congrArg tr hs
    rw [map_sub, map_smul, ← htr, hF.idem, map_smul, hF.trace, ← ht, smul_eq_mul, smul_eq_mul] at h3
    rw [hs, show s = t by linarith]
  have h3 : tr (x * (c i * (c i * x))) = (t ^ 2 + t) / 2 := by
    have h4 := congrArg (fun y => tr (x * y)) h2
    simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, h1, mul_comm x (c i),
      ← ht] at h4
    linarith
  have h4 : ∑ j ∈ univ.erase i, c i * (c j * x) = c i * x - c i * (c i * x) := by
    rw [← mul_sum, ← sum_mul]
    have h5 : ∑ j ∈ univ.erase i, c j = 1 - c i := by
      rw [← hF.sum, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
    rw [h5, sub_mul, one_mul, mul_sub]
  rw [← map_sum, ← mul_sum, ← smul_sum, h4, mul_smul_comm, mul_sub, map_smul, map_sub, h1, h3,
    smul_eq_mul]
  ring

end Trace

end CommunicationTransport
