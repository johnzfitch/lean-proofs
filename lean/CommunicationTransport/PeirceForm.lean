/-
"Beyond the Communication Map", Theorem 4.1(b) on the carrier `Sym(d)`: the trace `tr S = tr(qK)`
reads only the diagonal blocks `E_a K E_a` of `K` for the spectral idempotents `E_a` of `q`.
The statement for a general Jordan algebra is `Jordan.trace_peirce` in `JordanLift.lean`.
-/
import CommunicationTransport.Grams
import CommunicationTransport.Spectral

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {q K K' : Matrix n n ℝ}

/-- `tr(E_a (E_b K E_c)) = 0` unless `a = b = c`. -/
theorem trace_specProj_block (hq : qᵀ = q) (K : Matrix n n ℝ) {a b c : ℝ} (h : ¬(a = b ∧ b = c)) :
    trace (specProj q a * (specProj q b * K * specProj q c)) = 0 := by
  by_cases hab : a = b
  · subst hab
    have hac : c ≠ a := fun hc => h ⟨rfl, hc.symm⟩
    rw [trace_mul_comm, Matrix.mul_assoc (specProj q a * K), specProj_mul_of_ne hq hac,
      Matrix.mul_zero, trace_zero]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, specProj_mul_of_ne hq hab, Matrix.zero_mul,
      Matrix.zero_mul, trace_zero]

/-- Every off-diagonal block of `K` pairs to zero with `q`. -/
theorem trace_mul_offdiag (hq : qᵀ = q) (K : Matrix n n ℝ) {b c : ℝ} (hbc : b ≠ c) :
    trace (q * (specProj q b * K * specProj q c)) = 0 := by
  have h1 : ∀ X, trace (q * X) = ∑ a ∈ spec q, a * trace (specProj q a * X) := by
    intro X
    conv_lhs => rw [← sum_smul_specProj hq]
    rw [Matrix.sum_mul, trace_sum]
    exact sum_congr rfl fun a _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [h1]
  refine sum_eq_zero fun a _ => ?_
  rw [trace_specProj_block hq K fun h => hbc h.2, mul_zero]

/-- Theorem 4.1(b) on `Sym(d)`: with the spectral idempotents `E_a` of `q` for its distinct
eigenvalues `a`, the value `0` included, `tr S = ∑_a a tr(E_a K) = ∑_a a tr(E_a K_aa)`,
`K_aa = E_a K E_a`. -/
theorem trace_interaction_peirce (hq : q.PosSemidef) (K : Matrix n n ℝ) :
    trace (interaction q K) = ∑ a ∈ spec q, a * trace (specProj q a * K) ∧
    trace (interaction q K) =
      ∑ a ∈ spec q, a * trace (specProj q a * (specProj q a * K * specProj q a)) := by
  have hq' := transpose_of_posSemidef hq
  have h1 : trace (interaction q K) = ∑ a ∈ spec q, a * trace (specProj q a * K) := by
    rw [trace_interaction hq]
    conv_lhs => rw [← sum_smul_specProj hq']
    rw [Matrix.sum_mul, trace_sum]
    exact sum_congr rfl fun a _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  refine ⟨h1, h1.trans (sum_congr rfl fun a _ => ?_)⟩
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, specProj_mul_self hq', trace_mul_comm (_ * K),
    ← Matrix.mul_assoc, specProj_mul_self hq']

/-- "Reads only the diagonal coarse Peirce components": two states with the same diagonal blocks for
`q` have the same trace pairing with `q`. -/
theorem trace_interaction_congr (hq : q.PosSemidef)
    (h : ∀ a ∈ spec q, specProj q a * K * specProj q a = specProj q a * K' * specProj q a) :
    trace (interaction q K) = trace (interaction q K') := by
  rw [(trace_interaction_peirce hq K).2, (trace_interaction_peirce hq K').2]
  exact sum_congr rfl fun a ha => by rw [h a ha]

end CommunicationTransport
