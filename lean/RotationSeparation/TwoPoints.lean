/-
"How many points can a rotation separate?", Lemma 10.3 (Trace at a fixed overlap), for `K = ℂ`
and `ℍ`. The case `K = 𝕆` is in `OctonionTrace.lean`; the lemma for all three algebras and
Proposition 10.2, which uses it, are in `EveryDefect.lean`.

The paper proves Lemma 10.3 for `ℍ` and `𝕆` through the stabiliser of a point. Here `ℂ` and `ℍ` are
treated with matrices. Let `p = v v*` and let `g` be the conjugation by `U`. There is a unitary `W`
with the first column `v` and the third column orthogonal to `v` and to `U* v`; so `M = W* U W` has
`M₁₃ = 0` and `|M₁₁| = c`. The rows and columns of `M` have length `1`, which gives
`|M₂₂| ≤ c`, `|M₃₃| ≤ 1`, and the trace of `g` on `H₃(K)` is `|tr M|²` for `ℂ` and
`2 (Re tr M)² - Re tr M²` for `ℍ`.
-/
import RotationSeparation.Unitary

namespace RotationSeparation

open Quaternion Oct Finset Matrix

variable {K : Alg}

/-! ### Traces of quaternion matrices -/

/-- The real part of the trace. -/
def rt (A : M3H) : ℝ := ∑ i, (A i i).re

lemma re_sum (f : Fin 3 → ℍ[ℝ]) : (∑ i, f i).re = ∑ i, (f i).re := by simp [Fin.sum_univ_three]

lemma re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

lemma rt_mul_comm (A B : M3H) : rt (A * B) = rt (B * A) := by
  simp only [rt, mul_apply, re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => re_mul_comm _ _

lemma rt_conj {W : M3H} (hW : Wᴴ * W = 1) (A : M3H) : rt (W * A * Wᴴ) = rt A := by
  rw [rt_mul_comm, ← mul_assoc, hW, one_mul]

lemma tr_QO (A : M3H) : tr (QO A) = rt A := by
  simp only [tr, rt, Matrix.trace, Matrix.diag_apply, QO_apply]
  simp [Fin.sum_univ_three]

lemma ip_QO (A B : M3H) : ip (QO A) (QO B) = rt (A * B) := by
  rw [ip, jmul_QO, tr_QO]
  have h1 : ∀ r (A : M3H), rt (r • A) = r * rt A := fun r A => by
    simp [rt, mul_sum]
  have h2 : ∀ A B : M3H, rt (A + B) = rt A + rt B := fun A B => by
    simp [rt, sum_add_distrib]
  rw [h1, h2, rt_mul_comm B A]; ring

/-- The trace of `x ↦ U x U*` on `H₃(K)` for the diagonal matrix with the angles `θ`. -/
lemma trace_adU_angles (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) :
    ∃ (W : M3H) (θ : Fin 3 → ℝ), IsUn K W ∧ U = W * diagonal (fun j => uq (θ j)) * Wᴴ ∧
      LinearMap.trace ℝ (VJ K) (onV (adU hK hU)) =
        2 + ∑ w ∈ planes K, 2 * Real.cos (ang w ![0, θ 0, θ 1, θ 2]) := by
  obtain ⟨W, hW, θ, h1, h2⟩ := adU_conj_diag hK hU
  exact ⟨W, θ, hW, h1, by rw [h2, trace_onV_torAut]⟩

/-- For `ℍ` the trace of `x ↦ U x U*` on `V` is `2 (Re tr U)² - Re tr U² - 1`. -/
lemma trace_adU_H (hK : Alg.H ≠ .O) {U : M3H} (hU : IsUn .H U) :
    LinearMap.trace ℝ (VJ .H) (onV (adU hK hU)) = 2 * rt U ^ 2 - rt (U * U) - 1 := by
  obtain ⟨W, θ, hW, h1, h2⟩ := trace_adU_angles hK hU
  set D := diagonal fun j => uq (θ j) with hD
  have h3 : rt U = ∑ j, Real.cos (θ j) := by
    rw [h1, rt_conj hW.1, rt]
    exact sum_congr rfl fun j _ => by rw [hD, diagonal_apply_eq]; rfl
  have h4 : rt (U * U) = ∑ j, (2 * Real.cos (θ j) ^ 2 - 1) := by
    have : U * U = W * (D * D) * Wᴴ := by
      calc U * U = W * D * (Wᴴ * W) * D * Wᴴ := by rw [h1]; simp only [mul_assoc]
        _ = _ := by rw [hW.1, mul_one]; simp only [mul_assoc]
    rw [this, rt_conj hW.1, rt]
    refine sum_congr rfl fun j _ => ?_
    rw [hD, diagonal_mul_diagonal, diagonal_apply_eq]
    simp only [Quaternion.re_mul, uq]
    nlinarith [Real.sin_sq_add_cos_sq (θ j)]
  obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := ang_values ![0, θ 0, θ 1, θ 2]
  simp only [Matrix.cons_val] at k1 k2 k3 k4 k5 k6
  rw [h2, h3, h4, planes_H, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    k1, k2, k3, k4, k5, k6]
  simp only [Fin.sum_univ_three, Real.cos_add, Real.cos_sub]
  ring

lemma scal_C_comm {a b : ℍ[ℝ]} (ha : a ∈ scal .C) (hb : b ∈ scal .C) : a * b = b * a := by
  obtain ⟨h1, h2⟩ := mem_scal_C.1 ha
  obtain ⟨h3, h4⟩ := mem_scal_C.1 hb
  ext <;> simp [h1, h2, h3, h4] <;> ring

lemma trace_comm_C {A B : M3H} (hA : ∀ i j, A i j ∈ scal .C) (hB : ∀ i j, B i j ∈ scal .C) :
    (A * B).trace = (B * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => scal_C_comm (hA _ _) (hB _ _)

/-- For `ℂ` the trace of `x ↦ U x U*` on `V` is `|tr U|² - 1`. -/
lemma trace_adU_C (hK : Alg.C ≠ .O) {U : M3H} (hU : IsUn .C U) :
    LinearMap.trace ℝ (VJ .C) (onV (adU hK hU)) = normSq U.trace - 1 := by
  obtain ⟨W, θ, hW, h1, h2⟩ := trace_adU_angles hK hU
  set D := diagonal fun j => uq (θ j) with hD
  have hDC : ∀ i j, D i j ∈ scal .C := fun i j => by
    rw [hD]
    by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq]; exact (isScalars .C).uq_mem _
    · rw [diagonal_apply_ne _ hij]; exact (scal .C).zero_mem
  have h3 : U.trace = ∑ j, uq (θ j) := by
    rw [h1, trace_comm_C (scal_mul hW.2 hDC) hW.star.2, ← mul_assoc, hW.1, one_mul, hD,
      trace_diagonal]
  obtain ⟨k1, k2, k3, -⟩ := ang_values ![0, θ 0, θ 1, θ 2]
  simp only [Matrix.cons_val] at k1 k2 k3
  rw [h2, h3, planes_C, sum_insert (by decide), sum_insert (by decide), sum_singleton, k1, k2, k3]
  simp only [Fin.sum_univ_three, Real.cos_sub, Quaternion.normSq_def', uq, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
  nlinarith [Real.sin_sq_add_cos_sq (θ 0), Real.sin_sq_add_cos_sq (θ 1),
    Real.sin_sq_add_cos_sq (θ 2)]

/-! ### The point as a vector -/

/-- A primitive idempotent of `H₃(K)`, `K = ℂ, ℍ`, is `v v*` with a unit vector `v`. -/
lemma exists_vec (hK : K ≠ .O) {p : H3 K} (hp : IsPrimIdem p) :
    ∃ v : Fin 3 → ℍ[ℝ], (∀ i, v i ∈ scal K) ∧ hh v v = 1 ∧
      FO p.1 = of fun i j => v i * star (v j) := by
  set P := FO p.1 with hP
  have hPp : QO P = p.1 := QO_FO hK p.2
  have hPA := FO_mem hK p.2
  have hPs : Pᴴ = P := FO_herm p.2.1
  have hPP : P * P = P := by
    have h1 : jmul p.1 p.1 = p.1 := congrArg Subtype.val hp.1
    rw [jmul_self, ← hPp, ← QO_mul] at h1
    exact congrArg FO h1
  have htr : rt P = 1 := by rw [← tr_QO, hPp]; exact trace_eq_one_iff.1 hp.2
  -- a column that is not zero
  have hcol : ∀ i, hh (fun j => P j i) (fun j => P j i) = P i i := fun i => by
    conv_rhs => rw [← hPP, mul_apply]
    refine sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hPs i) j
    rw [conjTranspose_apply] at this
    rw [this]
  obtain ⟨i, hi⟩ : ∃ i, (P i i).re ≠ 0 := by
    by_contra h
    push Not at h
    rw [rt, sum_eq_zero fun i _ => h i] at htr
    exact zero_ne_one htr
  have hw0 : (fun j => P j i) ≠ 0 := fun h => hi (by rw [← hcol i, h]; simp [hh])
  obtain ⟨r, hr⟩ := exists_unit hw0
  set v : Fin 3 → ℍ[ℝ] := r • fun j => P j i with hv
  refine ⟨v, fun j => (scal K).smul_mem r (hPA j i), hr, ?_⟩
  set Q : M3H := of fun i j => v i * star (v j) with hQ
  have hPv : P *ᵥ v = v := by
    rw [hv, mulVec_smul]
    congr 1
    funext j
    conv_rhs => rw [← hPP]
    rfl
  have h1 : P * Q = Q := by
    refine Matrix.ext fun a b => ?_
    have := congrFun hPv a
    rw [mul_apply]
    simp only [hQ, of_apply, ← mul_assoc]
    rw [← sum_mul]
    exact congrArg (· * star (v b)) this
  have hQs : Qᴴ = Q := by
    refine Matrix.ext fun a b => ?_
    simp [hQ, conjTranspose_apply]
  have h2 : Q * P = Q := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hPs, hQs] at this
  have h3 : Q * Q = Q := by
    refine Matrix.ext fun a b => ?_
    rw [mul_apply]
    simp only [hQ, of_apply]
    have : ∀ j, v a * star (v j) * (v j * star (v b)) = v a * (star (v j) * v j) * star (v b) :=
      fun j => by simp only [mul_assoc]
    rw [sum_congr rfl fun j _ => this j, ← sum_mul, ← mul_sum]
    change v a * hh v v * star (v b) = _
    rw [hr, mul_one]
  -- `P - Q` is a projection of trace `0`
  have h4 : (P - Q) * (P - Q)ᴴ = P - Q := by
    rw [conjTranspose_sub, hPs, hQs, sub_mul, mul_sub, mul_sub, hPP, h1, h2, h3]; abel
  have h5 : rt (P - Q) = 0 := by
    have h6 : rt Q = 1 := by
      have : (hh v v).re = 1 := by rw [hr]; rfl
      rw [← this, hh, re_sum]
      exact sum_congr rfl fun j _ => re_mul_comm _ _
    have h7 : rt (P - Q) = rt P - rt Q := by simp [rt, sum_sub_distrib]
    rw [h7, htr, h6, sub_self]
  have h8 : ∑ a, ∑ b, normSq ((P - Q) a b) = 0 := by
    have h11 := h5
    rw [← h4] at h11
    refine Eq.trans ?_ h11
    refine sum_congr rfl fun a _ => ?_
    rw [mul_apply, re_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [conjTranspose_apply, Quaternion.self_mul_star, Quaternion.re_coe]
  have h9 : P - Q = 0 := by
    refine Matrix.ext fun a b => ?_
    have h10 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => normSq_nonneg).1 h8 a
      (mem_univ a)
    exact normSq_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun b _ => normSq_nonneg).1 h10 b
      (mem_univ b))
  exact sub_eq_zero.1 h9

/-- `⟨p, g p⟩ = |v* U v|²`. -/
lemma overlap_eq (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) {p : H3 K} {v : Fin 3 → ℍ[ℝ]}
    (hv : FO p.1 = of fun i j => v i * star (v j)) :
    ip p.1 (adU hK hU p).1 = normSq (hh v (U *ᵥ v)) := by
  rw [adU_apply]
  conv_lhs => rw [← QO_FO hK p.2]
  rw [FO_QO, ip_QO, hv]
  have h0 : U * (of fun i j => v i * star (v j)) * Uᴴ =
      of fun i j => (U *ᵥ v) i * star ((U *ᵥ v) j) := by
    refine Matrix.ext fun a b => ?_
    simp only [mul_apply, of_apply, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul,
      mul_sum, sum_mul, mul_assoc]
  have h1 : (of fun i j => v i * star (v j)) * (U * (of fun i j => v i * star (v j)) * Uᴴ) =
      of fun i j => v i * hh v (U *ᵥ v) * star ((U *ᵥ v) j) := by
    rw [h0]
    refine Matrix.ext fun a b => ?_
    simp only [mul_apply, of_apply, hh, mul_sum, sum_mul, mul_assoc]
  rw [h1, rt]
  simp only [of_apply]
  have h2 : ∀ i, (v i * hh v (U *ᵥ v) * star ((U *ᵥ v) i)).re =
      (hh v (U *ᵥ v) * (star ((U *ᵥ v) i) * v i)).re := fun i => by
    rw [mul_assoc, re_mul_comm, mul_assoc]
  rw [sum_congr rfl fun i _ => h2 i, ← re_sum, ← mul_sum]
  change (hh v (U *ᵥ v) * hh (U *ᵥ v) v).re = _
  rw [← hh_star v (U *ᵥ v), Quaternion.self_mul_star, Quaternion.re_coe]

/-- A unitary matrix with the first column `v` whose third column is orthogonal to `U* v`. -/
lemma exists_frame {U : M3H} (hU : IsUn K U) {v : Fin 3 → ℍ[ℝ]} (hvA : ∀ i, v i ∈ scal K)
    (hv : hh v v = 1) : ∃ W : M3H, IsUn K W ∧ (Wᴴ * U * W) 0 0 = hh v (U *ᵥ v) ∧
      (Wᴴ * U * W) 0 2 = 0 := by
  have hA := isScalars K
  have hy : ∀ i, (Uᴴ *ᵥ v) i ∈ scal K := fun i => by
    change ∑ j, Uᴴ i j * v j ∈ scal K
    exact (scal K).sum_mem fun j _ => hA.mul_mem (hU.star.2 i j) (hvA j)
  obtain ⟨w, hw0, hwA, hw⟩ := exists_orth hA (m := 2) (by norm_num) (v := ![v, Uᴴ *ᵥ v])
    (fun j i => by fin_cases j; exacts [hvA i, hy i])
  obtain ⟨r, hr⟩ := exists_unit hw0
  have hw2 : hh v (r • w) = 0 := by
    rw [hh_smul]; exact (congrArg (r • ·) (hw 0)).trans (smul_zero r)
  have hw3 : hh (Uᴴ *ᵥ v) (r • w) = 0 := by
    rw [hh_smul]; exact (congrArg (r • ·) (hw 1)).trans (smul_zero r)
  have hw2A : ∀ i, (r • w) i ∈ scal K := fun i => (scal K).smul_mem r (hwA i)
  generalize r • w = w₂ at hr hw2 hw3 hw2A
  obtain ⟨u, hu0, huA, hu⟩ := exists_orth hA (m := 2) (by norm_num) (v := ![v, w₂])
    (fun j i => by fin_cases j; exacts [hvA i, hw2A i])
  obtain ⟨s, hs⟩ := exists_unit hu0
  have hu2 : hh v (s • u) = 0 := by
    rw [hh_smul]; exact (congrArg (s • ·) (hu 0)).trans (smul_zero s)
  have hu3 : hh w₂ (s • u) = 0 := by
    rw [hh_smul]; exact (congrArg (s • ·) (hu 1)).trans (smul_zero s)
  have hu1A : ∀ i, (s • u) i ∈ scal K := fun i => (scal K).smul_mem s (huA i)
  generalize s • u = w₁ at hs hu2 hu3 hu1A
  set c : Fin 3 → Fin 3 → ℍ[ℝ] := ![v, w₁, w₂] with hc
  set W : M3H := of fun i j => c j i with hW
  have e1 : ∀ i j, (Wᴴ * W) i j = hh (c i) (c j) := fun i j => rfl
  have e2 : ∀ i j, (Wᴴ * U * W) i j = hh (c i) (U *ᵥ c j) := fun i j => by
    rw [mul_assoc]; rfl
  have hz : ∀ {a b : Fin 3 → ℍ[ℝ]}, hh a b = 0 → hh b a = 0 := fun h => by
    rw [← hh_star, h, star_zero]
  refine ⟨W, ⟨Matrix.ext fun i j => ?_, fun i j => ?_⟩, e2 0 0, ?_⟩
  · rw [e1]
    fin_cases i <;> fin_cases j
    · exact hv
    · exact hu2
    · exact hw2
    · exact hz hu2
    · exact hs
    · exact hz hu3
    · exact hz hw2
    · exact hu3
    · exact hr
  · change c j i ∈ scal K
    fin_cases j
    · exact hvA i
    · exact hu1A i
    · exact hw2A i
  · rw [e2]
    change hh v (U *ᵥ w₂) = 0
    rw [hh_mulVec, hw3]

/-! ### The estimate -/

/-- The lengths of the rows and columns of a unitary matrix. -/
lemma row_col {M : M3H} (hM : IsUn K M) : (∀ i, ∑ j, normSq (M i j) = 1) ∧
    ∀ j, ∑ i, normSq (M i j) = 1 := by
  constructor
  · intro i
    have h := congrArg (fun A : M3H => (A i i).re) hM.mul_star
    simp only [mul_apply, conjTranspose_apply, Quaternion.self_mul_star, re_sum, Quaternion.re_coe,
      one_apply_eq] at h
    exact h
  · intro j
    have h := congrArg (fun A : M3H => (A j j).re) hM.1
    simp only [mul_apply, conjTranspose_apply, Quaternion.star_mul_self, re_sum, Quaternion.re_coe,
      one_apply_eq] at h
    exact h

lemma re_sq_le (a : ℍ[ℝ]) : a.re ^ 2 ≤ normSq a := by
  rw [Quaternion.normSq_def']; nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]

lemma re_mul_ge (a b : ℍ[ℝ]) : -(normSq a + normSq b) ≤ 2 * (a * b).re := by
  rw [Quaternion.normSq_def', Quaternion.normSq_def', Quaternion.re_mul]
  nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.imI - b.imI), sq_nonneg (a.imJ - b.imJ),
    sq_nonneg (a.imK - b.imK)]

lemma re_mul_self (a : ℍ[ℝ]) : (a * a).re = 2 * a.re ^ 2 - normSq a := by
  rw [Quaternion.normSq_def', Quaternion.re_mul]; ring

/-- The numerical part for `ℍ`. -/
lemma final_H {c b z x y w : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hz0 : 0 ≤ z) (hz : z ≤ 1)
    (hx : |x| ≤ c) (hy : |y| ≤ b) (hw : |w| ≤ z) :
    2 + c ^ 2 + z ^ 2 - b ^ 2 + 4 * (x * y + x * w + y * w) ≤ 3 + 8 * c + 4 * c ^ 2 := by
  have hc : 0 ≤ c := hb.trans hbc
  have h : ∀ {p q P Q : ℝ}, |p| ≤ P → |q| ≤ Q → p * q ≤ P * Q := fun {p q P Q} h1 h2 =>
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
  have h1 := h hx hy
  have h2 := h hx hw
  have h3 := h hy hw
  nlinarith [mul_nonneg hc (sub_nonneg.2 hz), mul_nonneg hz0 (sub_nonneg.2 hbc),
    mul_nonneg (sub_nonneg.2 hbc) (by linarith : 0 ≤ 3 * c - b)]

/-- **Lemma 10.3** for a matrix `M` with `M₁₃ = 0` over `ℍ`. -/
lemma trace_bound_H {M : M3H} (hM : IsUn .H M) (h02 : M 0 2 = 0) {c : ℝ} (hc : 0 ≤ c)
    (h00 : normSq (M 0 0) = c ^ 2) :
    2 * rt M ^ 2 - rt (M * M) ≤ 3 + 8 * c + 4 * c ^ 2 := by
  obtain ⟨hr, hcol⟩ := row_col hM
  have r0 := hr 0
  have r1 := hr 1
  have c1 := hcol 1
  have c2 := hcol 2
  have c0 := hcol 0
  simp only [Fin.sum_univ_three, h02, map_zero, add_zero, zero_add, h00] at r0 r1 c0 c1 c2
  have e : rt (M * M) = (M 0 0 * M 0 0).re + (M 1 1 * M 1 1).re + (M 2 2 * M 2 2).re +
      2 * (M 0 1 * M 1 0).re + 2 * (M 1 2 * M 2 1).re := by
    simp only [rt, mul_apply, Fin.sum_univ_three, Quaternion.re_add, h02, zero_mul, mul_zero,
      Quaternion.re_zero]
    rw [re_mul_comm (M 1 0), re_mul_comm (M 2 1)]
    ring
  have hrt : rt M = (M 0 0).re + (M 1 1).re + (M 2 2).re := by rw [rt, Fin.sum_univ_three]
  have g1 := re_mul_ge (M 0 1) (M 1 0)
  have g2 := re_mul_ge (M 1 2) (M 2 1)
  rw [e, hrt, re_mul_self, re_mul_self, re_mul_self, h00]
  set b := √(normSq (M 1 1)) with hb
  set z := √(normSq (M 2 2)) with hz
  have hb2 : b ^ 2 = normSq (M 1 1) := Real.sq_sqrt normSq_nonneg
  have hz2 : z ^ 2 = normSq (M 2 2) := Real.sq_sqrt normSq_nonneg
  have n1 : 0 ≤ normSq (M 2 1) := normSq_nonneg
  have n2 : 0 ≤ normSq (M 1 2) := normSq_nonneg
  rw [← hb2] at c1 r1 ⊢
  rw [← hz2] at c2 ⊢
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hbc : b ≤ c := by
    refine abs_le_of_sq_le_sq' (by nlinarith) hc |>.2
  have hz1 : z ≤ 1 := by nlinarith
  have := final_H (x := (M 0 0).re) (y := (M 1 1).re) (w := (M 2 2).re) hb0 hbc hz0 hz1
    (abs_le_of_sq_le_sq (by rw [← h00]; exact re_sq_le _) hc)
    (abs_le_of_sq_le_sq (by rw [hb2]; exact re_sq_le _) hb0)
    (abs_le_of_sq_le_sq (by rw [hz2]; exact re_sq_le _) hz0)
  nlinarith

/-- **Lemma 10.3** for a matrix `M` with `M₁₃ = 0` over `ℂ`. -/
lemma trace_bound_C {M : M3H} (hM : IsUn .C M) (h02 : M 0 2 = 0) {c : ℝ} (hc : 0 ≤ c)
    (h00 : normSq (M 0 0) = c ^ 2) : normSq M.trace ≤ (1 + 2 * c) ^ 2 := by
  obtain ⟨hr, hcol⟩ := row_col hM
  have r0 := hr 0
  have c1 := hcol 1
  have c2 := hcol 2
  simp only [Fin.sum_univ_three, h02, map_zero, add_zero, zero_add, h00] at r0 c1 c2
  have n1 : 0 ≤ normSq (M 2 1) := normSq_nonneg
  have n2 : 0 ≤ normSq (M 1 2) := normSq_nonneg
  simp only [Quaternion.normSq_eq_norm_mul_self] at *
  have h1 : ‖M 0 0‖ ≤ c := by nlinarith [norm_nonneg (M 0 0)]
  have h2 : ‖M 1 1‖ ≤ c := by nlinarith [norm_nonneg (M 1 1)]
  have h3 : ‖M 2 2‖ ≤ 1 := by nlinarith [norm_nonneg (M 2 2)]
  have h4 : ‖M.trace‖ ≤ 1 + 2 * c := by
    rw [Matrix.trace, Fin.sum_univ_three]
    calc _ ≤ ‖M 0 0 + M 1 1‖ + ‖M 2 2‖ := norm_add_le _ _
      _ ≤ ‖M 0 0‖ + ‖M 1 1‖ + ‖M 2 2‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  nlinarith [norm_nonneg M.trace]

/-- Lemma 10.3 (Trace at a fixed overlap) for `K = ℂ` and `ℍ`, the trace bound. The case `K = 𝕆` is
`trace_at_overlap_O`, and `trace_at_overlap` is the lemma for all three algebras. -/
lemma trace_at_overlap_CH (hK : K ≠ .O) {g : AutJ K} (hg : IsRot g) {p : H3 K}
    (hp : IsPrimIdem p) : 0 ≤ ip p.1 (g p).1 ∧ √(ip p.1 (g p).1) ≤ 1 ∧
      LinearMap.trace ℝ (VJ K) (onV g) ≤
        K.d - 2 + 2 * K.d * √(ip p.1 (g p).1) + 4 * √(ip p.1 (g p).1) ^ 2 := by
  obtain ⟨h, t, ht, rfl⟩ := hg
  obtain ⟨U, hU, h1⟩ := exists_adU_torAut hK t
  have h2 : ip p.1 ((h * torAut K t * h⁻¹) p).1 = ip (h⁻¹ p).1 (adU hK hU (h⁻¹ p)).1 := by
    rw [h1, ← AutJ.ip_map h (h⁻¹ p), AutJ.apply_inv]; rfl
  have h3 : LinearMap.trace ℝ (VJ K) (onV (h * torAut K t * h⁻¹)) =
      LinearMap.trace ℝ (VJ K) (onV (adU hK hU)) := by
    rw [trace_onV, trace_onV, defectJ_conj, h1]
  rw [h2, h3]
  obtain ⟨v, hvA, hv1, hv⟩ := exists_vec hK (hp.map h⁻¹)
  rw [overlap_eq hK hU hv]
  obtain ⟨W, hW, hM0, hM2⟩ := exists_frame hU hvA hv1
  set c := √(normSq (hh v (U *ᵥ v))) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : normSq (hh v (U *ᵥ v)) = c ^ 2 := (Real.sq_sqrt normSq_nonneg).symm
  have hM : IsUn K (Wᴴ * U * W) := by
    refine ⟨?_, scal_mul (scal_mul hW.star.2 hU.2) hW.2⟩
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Wᴴ * (Uᴴ * W) * (Wᴴ * U * W) = Wᴴ * (Uᴴ * (W * Wᴴ) * U) * W := by simp only [mul_assoc]
      _ = 1 := by rw [hW.mul_star, mul_one, hU.1, mul_one, hW.1]
  rw [← hM0] at hc2
  have hc1 : c ≤ 1 := by
    have h4 := (row_col hM).1 0
    rw [Fin.sum_univ_three, hc2] at h4
    have h5 : 0 ≤ normSq ((Wᴴ * U * W) 0 1) := normSq_nonneg
    have h6 : 0 ≤ normSq ((Wᴴ * U * W) 0 2) := normSq_nonneg
    nlinarith
  refine ⟨normSq_nonneg, hc1, ?_⟩
  cases K with
  | C =>
    have h4 := trace_bound_C hM hM2 hc0 hc2
    have h5 : (Wᴴ * U * W).trace = U.trace := by
      rw [trace_comm_C (scal_mul hW.star.2 hU.2) hW.2, ← mul_assoc, hW.mul_star, one_mul]
    rw [h5] at h4
    rw [trace_adU_C hK hU]
    have h6 : ((Alg.C.d : ℕ) : ℝ) = 2 := by norm_num [Alg.d, Alg.h]
    rw [h6]; nlinarith
  | H =>
    have h4 := trace_bound_H hM hM2 hc0 hc2
    have h5 : rt (Wᴴ * U * W) = rt U := by
      rw [rt_mul_comm, ← mul_assoc, hW.mul_star, one_mul]
    have h7 : rt (Wᴴ * U * W * (Wᴴ * U * W)) = rt (U * U) := by
      rw [show Wᴴ * U * W * (Wᴴ * U * W) = Wᴴ * (U * (W * Wᴴ) * U) * W by simp only [mul_assoc],
        hW.mul_star, mul_one, rt_mul_comm, ← mul_assoc, hW.mul_star, one_mul]
    rw [h5, h7] at h4
    rw [trace_adU_H hK hU]
    have h6 : ((Alg.H.d : ℕ) : ℝ) = 4 := by norm_num [Alg.d, Alg.h]
    rw [h6]; nlinarith
  | O => exact absurd rfl hK

end RotationSeparation
