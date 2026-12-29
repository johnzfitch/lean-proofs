/-
"How many points can a rotation separate?", Proposition 11.3 (The real case), for the points of
`H₃(ℝ)`: the Gram matrices of the points `g^i p` of a real idempotent `p = v vᵀ` are the Toeplitz
matrices of the measure `ν` of `RealMeasure.lean`, so that the constants `Λ_k(L)` of `H₃(ℝ)` are
those of the measures. This gives the Chebyshev bound for `L < 4/5`, the strict inequality for three
points, and the limits `3/4` and `1` of the shares of three and four points.
-/
import RotationSeparation.RealCase

namespace RotationSeparation

open Finset Matrix Filter Topology

variable {L : ℝ} {k n : ℕ}

/-- The primitive idempotents of `H₃(ℝ)`. -/
def IsPrimIdemR (p : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  p.transpose = p ∧ p * p = p ∧ p.trace = 1

/-- The matrix `√(3/2) (p - I/3)`, the unit vector `x̂` of the point `p`. -/
noncomputable def xhatR (p : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  √(3 / 2) • (p - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- The Gram matrix of `x, g x, …, g^{k-1} x` for `g x = A x Aᵀ` and the inner product
`tr (x y)`. -/
noncomputable def gramR (k : ℕ) (A : SO3) (x : SymV) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (((actR A ^ (i : ℕ)) x).1 * ((actR A ^ (j : ℕ)) x).1).trace

/-- `Λ_k(L)` for `H₃(ℝ)`: the supremum of the least eigenvalue of the Gram matrix of `k` points over
the rotations of defect at most `L` and the primitive idempotents. -/
noncomputable def LamR (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ A : SO3, ∃ x : SymV, ∃ p, IsPrimIdemR p ∧ x.1 = xhatR p ∧ defR A ≤ L ∧
    l = lamMin (gramR k A x)}

lemma isPrimIdemR_vec {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) : IsPrimIdemR (vecMulVec v v) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; simp only [transpose_apply, vecMulVec_apply]; ring
  · rw [vecMulVec_mul_vecMulVec, hv, one_smul]
  · rw [trace_vecMulVec, hv]

/-- The primitive idempotents of `H₃(ℝ)` are the matrices `v vᵀ` of the unit vectors. -/
theorem isPrimIdemR_iff (p : Matrix (Fin 3) (Fin 3) ℝ) :
    IsPrimIdemR p ↔ ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ p = vecMulVec v v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨w, hw⟩ : ∃ w, p *ᵥ w ≠ 0 := by
      by_contra hc
      push Not at hc
      have : p = 0 := Matrix.ext fun i j => by
        have := congrFun (hc (Pi.single j 1)) i
        rwa [mulVec_single_one] at this
      rw [this, trace_zero] at h3; exact zero_ne_one h3
    set u := p *ᵥ w with hu
    have hpu : p *ᵥ u = u := by rw [hu, mulVec_mulVec, h2]
    have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg u)
      fun h => hw (dotProduct_self_eq_zero.1 h.symm)
    set v := (√(u ⬝ᵥ u))⁻¹ • u with hv
    have hv1 : v ⬝ᵥ v = 1 := by
      rw [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    have hpv : p *ᵥ v = v := by rw [hv, mulVec_smul, hpu]
    have hvp : v ᵥ* p = v := by rw [← mulVec_transpose, h1, hpv]
    obtain ⟨q1, q2, q3⟩ := isPrimIdemR_vec hv1
    refine ⟨v, hv1, ?_⟩
    have e : (p - vecMulVec v v).transpose * (p - vecMulVec v v) = p - vecMulVec v v := by
      rw [transpose_sub, h1, q1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, q2,
        mul_vecMulVec, hpv, vecMulVec_mul, hvp]
      simp
    have ht : ((p - vecMulVec v v).conjTranspose * (p - vecMulVec v v)).trace = 0 := by
      rw [conjTranspose_eq_transpose_of_trivial, e, trace_sub, h3, q3, sub_self]
    exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 ht)
  · rintro ⟨v, hv, rfl⟩
    exact isPrimIdemR_vec hv

/-- The product of two of the unit vectors `x̂`. -/
lemma trace_xhatR {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (xhatR (vecMulVec u u) * xhatR (vecMulVec v v)).trace = 3 / 2 * ((u ⬝ᵥ v) ^ 2 - 1 / 3) := by
  have h : (vecMulVec u u * vecMulVec v v).trace = (u ⬝ᵥ v) ^ 2 := by
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, sq]
  have hs : √(3 / 2 : ℝ) * √(3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
  rw [xhatR, xhatR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, hs, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_smul,
    trace_vecMulVec, hu, hv, trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num

/-- The points are unit vectors of `V`. -/
theorem xhatR_mem {p : Matrix (Fin 3) (Fin 3) ℝ} (hp : IsPrimIdemR p) :
    xhatR p ∈ SymV ∧ (xhatR p * xhatR p).trace = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [xhatR, transpose_smul, transpose_sub, transpose_smul, transpose_one, hp.1]
  · rw [xhatR, trace_smul, trace_sub, trace_smul, trace_one, hp.2.2, Fintype.card_fin]; norm_num
  · obtain ⟨v, hv, rfl⟩ := (isPrimIdemR_iff p).1 hp
    rw [trace_xhatR hv hv, hv]; norm_num

lemma xhatR_conj (A : SO3) (v : Fin 3 → ℝ) :
    A.1 * xhatR (vecMulVec v v) * A.1.transpose = xhatR (vecMulVec (A.1 *ᵥ v) (A.1 *ᵥ v)) := by
  rw [xhatR, xhatR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, SO3.mul_tr, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose]

lemma dot_SO3 (A : SO3) (u v : Fin 3 → ℝ) : (A.1 *ᵥ u) ⬝ᵥ (A.1 *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_mulVec, SO3.tr_mul, vecMul_one]

lemma actR_pow (A : SO3) (i : ℕ) : actR A ^ i = actR (A ^ i) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, actR_one]
  | succ i ih => rw [pow_succ, pow_succ, ih, actR_mul]

/-- The entries of the Gram matrix are `(3/2)(⟨A^i v, A^j v⟩² - 1/3)`. -/
lemma gramR_apply (A : SO3) {x : SymV} {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hx : x.1 = xhatR (vecMulVec v v)) (i j : Fin k) :
    gramR k A x i j =
      3 / 2 * ((((A ^ (i : ℕ)).1 *ᵥ v) ⬝ᵥ ((A ^ (j : ℕ)).1 *ᵥ v)) ^ 2 - 1 / 3) := by
  have h : ∀ i : ℕ, ((actR A ^ i) x).1 =
      xhatR (vecMulVec ((A ^ i).1 *ᵥ v) ((A ^ i).1 *ᵥ v)) := fun i => by
    rw [actR_pow, ← xhatR_conj, ← hx]; rfl
  rw [gramR, of_apply, h, h, trace_xhatR (by rw [dot_SO3, hv]) (by rw [dot_SO3, hv])]

lemma RSO_pow (φ : ℝ) (i : ℕ) : (RSO φ ^ i).1 = Rmat (i * φ) := by
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, Rmat_zero]; rfl
  | succ i ih =>
    rw [pow_succ]; change (RSO φ ^ i).1 * Rmat φ = _
    rw [ih, Rmat_mul]; congr 1; push_cast; ring

lemma conj_pow_SO3 (B C : SO3) (i : ℕ) : (B * C * SO3.tr B) ^ i = B * C ^ i * SO3.tr B := by
  induction i with
  | zero => rw [pow_zero, pow_zero, mul_one, SO3.mul_tr']
  | succ i ih =>
    rw [pow_succ, ih, pow_succ]
    calc _ = B * C ^ i * (SO3.tr B * B) * C * SO3.tr B := by simp only [mul_assoc]
      _ = _ := by rw [SO3.tr_mul', mul_one]; simp only [mul_assoc]

/-- **Proposition 11.3**: the Gram matrices of a real idempotent `p = v vᵀ` under a rotation
`B r_φ Bᵀ` are the Toeplitz matrices of the measure `ν` with `a = w₃²`, `w = Bᵀ v`. -/
theorem gramR_eq (B : SO3) (φ : ℝ) {x : SymV} {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hx : x.1 = xhatR (vecMulVec v v)) :
    ((SO3.tr B).1 *ᵥ v) 2 ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧ gramR k (B * RSO φ * SO3.tr B) x =
      toep k (nu (massR (((SO3.tr B).1 *ᵥ v) 2 ^ 2)) (tref φ)) := by
  set w := (SO3.tr B).1 *ᵥ v with hw
  have hw1 : w ⬝ᵥ w = 1 := by rw [hw, dot_SO3, hv]
  have hw2 : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 1 := by
    rw [← hw1, dotProduct, Fin.sum_univ_three]
  have ha : w 2 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]⟩
  refine ⟨ha, ?_⟩
  ext i j
  have e : ∀ i : ℕ, ((B * RSO φ * SO3.tr B) ^ i).1 *ᵥ v = B.1 *ᵥ (Rmat (i * φ) *ᵥ w) := fun i => by
    rw [conj_pow_SO3, hw, mulVec_mulVec, mulVec_mulVec, ← RSO_pow]; rfl
  have hd : (Rmat (i * φ) *ᵥ w) ⬝ᵥ (Rmat (j * φ) *ᵥ w) =
      Real.cos (((i : ℝ) - j) * φ) * (1 - w 2 ^ 2) + w 2 ^ 2 := by
    have h1 : w 0 * w 0 + w 1 * w 1 = 1 - w 2 ^ 2 := by linarith
    rw [sub_mul, Real.cos_sub, ← h1]
    simp only [dotProduct, mulVec, Fin.sum_univ_three, Rmat, of_apply, cons_val', cons_val_zero,
      cons_val_one, Matrix.cons_val, cons_val_fin_one]
    ring
  rw [gramR_apply _ hv hx, e, e, dot_SO3, hd, toep_massR ha]
  have h2 : ((i : ℝ) - j) * (2 * φ) = 2 * (((i : ℝ) - j) * φ) := by ring
  rw [h2, Real.cos_two_mul]
  ring

/-- The constants of `H₃(ℝ)` are those of the measures of `RealMeasure.lean`. -/
theorem LamR_eq (k : ℕ) (L : ℝ) : LamR k L = LamRS k L := by
  rw [LamR, LamRS]
  congr 1
  ext l
  constructor
  · rintro ⟨A, x, p, hp, hx, hd, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (isPrimIdemR_iff p).1 hp
    obtain ⟨B, φ, hφ, rfl⟩ := exists_conj_RSO A
    obtain ⟨ha, hg⟩ := gramR_eq (k := k) B φ hv hx
    rw [defR_conj, (trace_RSO φ).2] at hd
    exact ⟨φ, hφ, _, ha, hd, by rw [hg]⟩
  · rintro ⟨φ, -, a, ha, hd, rfl⟩
    have hv : ![√(1 - a), 0, √a] ⬝ᵥ ![√(1 - a), 0, √a] = 1 := by
      have h1 := Real.mul_self_sqrt ha.1
      have h2 := Real.mul_self_sqrt (sub_nonneg.2 ha.2)
      simp [dotProduct, Fin.sum_univ_three, h1, h2]
    have hp := isPrimIdemR_vec hv
    obtain ⟨-, hg⟩ := gramR_eq (k := k) 1 φ (x := ⟨_, (xhatR_mem hp).1⟩) hv rfl
    refine ⟨1 * RSO φ * SO3.tr 1, ⟨_, (xhatR_mem hp).1⟩, _, hp, rfl, ?_, ?_⟩
    · rw [defR_conj, (trace_RSO φ).2]; exact hd
    · have e : (SO3.tr 1).1 *ᵥ ![√(1 - a), 0, √a] = ![√(1 - a), 0, √a] := by
        change (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose *ᵥ _ = _
        rw [transpose_one, one_mulVec]
      have e2 : (![√(1 - a), 0, √a] : Fin 3 → ℝ) 2 ^ 2 = a := Real.sq_sqrt ha.1
      rw [hg, e, e2]

/-- **Proposition 11.3**, Theorem 1.3 for `H₃(ℝ)`: `Λ_{n+1}(L) ≤ B_{n+1}(L)` for `0 ≤ L < 4/5`,
where `Δ_{π/3} = 4/5` for `d = 1`. -/
theorem real_chebyshev_bound (hL : L ∈ Set.Ico (0 : ℝ) (4 / 5)) (hn : 1 ≤ n) :
    LamR (n + 1) L ≤ B n (phiL 1 L) ∧ Dref 1 (Real.pi / 3) = 4 / 5 :=
  ⟨by rw [LamR_eq]; exact LamRS_le_B hL hn, (Dref_one_lt_iff ⟨le_rfl, Real.pi_pos.le⟩).2⟩

/-- **Proposition 11.3**: three points of `H₃(ℝ)` never reach the Chebyshev bound:
`Λ_3(L) < B_3(L)` for `0 < L < 4/5`. -/
theorem real_three_lt (hL : L ∈ Set.Ioo (0 : ℝ) (4 / 5)) : LamR 3 L < B 2 (phiL 1 L) := by
  rw [LamR_eq]; exact LamRS_three_lt hL

/-- **Proposition 11.3**: `Λ_3(L) / B_3(L) → 3/4` and `Λ_4(L) / B_4(L) → 1` as `L → 0` on
`H₃(ℝ)`. -/
theorem real_limits :
    Tendsto (fun L => LamR 3 L / B 2 (phiL 1 L)) (𝓝[>] 0) (𝓝 (3 / 4)) ∧
    Tendsto (fun L => LamR 4 L / B 3 (phiL 1 L)) (𝓝[>] 0) (𝓝 1) := by
  simp only [LamR_eq]; exact ⟨LamRS_three_limit, LamRS_four_limit⟩

end RotationSeparation
