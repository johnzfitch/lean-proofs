/-
"How many points can a rotation separate?", Lemma 4.1 (Half-angle form) in full: the two spaces of
vectors that reversal maps to `± c`, the two spaces of polynomials in `sin (θ / 2)`, the linear
bijections between them, and `λ_min Toep_{m+1}(ν) = min {λ_A(ν), λ_B(ν)}`.

The other files need part (b) only as an inequality (`lamMin_mul_avg_le` in `HalfAngle.lean`).

The paper goes from a vector `c` to the polynomial `Q` through the Chebyshev polynomials. Here the
map goes from `Q` to `c`, with `2 i sin (θ / 2) e^{iθ/2} = e^{iθ} - 1` and
`2 cos (θ / 2) e^{iθ/2} = e^{iθ} + 1`. Both maps are injective, by Parseval, and the dimensions
`dim {c : c_{m-l} = ± c_l}` and those of the two polynomial spaces have the same sum `m + 1`; so
both maps are bijective.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import RotationSeparation.HalfAngle

namespace RotationSeparation

open Finset MeasureTheory Polynomial Matrix

variable {m n : ℕ}

/-! ### The least eigenvalue on an invariant subspace -/

/-- The least eigenvalue of `M` with an eigenvector in the subspace `W`. -/
noncomputable def lamOn (M : Matrix (Fin n) (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ)) : ℝ :=
  sInf {μ | ∃ c ∈ W, c ≠ 0 ∧ M *ᵥ c = μ • c}

lemma dot_self_pos {c : Fin n → ℝ} (h : c ≠ 0) : 0 < c ⬝ᵥ c :=
  lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg c)
    fun h1 => h (dotProduct_self_eq_zero.1 h1.symm)

/-- On an invariant subspace the least value of the Rayleigh quotient is the least eigenvalue. -/
theorem lamOn_spec {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    {W : Submodule ℝ (Fin n → ℝ)} (hW : ∀ c ∈ W, M *ᵥ c ∈ W) (hne : ∃ c ∈ W, c ≠ 0) :
    (∃ c ∈ W, c ≠ 0 ∧ M *ᵥ c = lamOn M W • c) ∧
      ∀ d ∈ W, lamOn M W * (d ⬝ᵥ d) ≤ d ⬝ᵥ (M *ᵥ d) := by
  have hsym : ∀ c d : Fin n → ℝ, c ⬝ᵥ (M *ᵥ d) = d ⬝ᵥ (M *ᵥ c) := fun c d => by
    have hT : M.transpose = M := (conjTranspose_eq_transpose_of_trivial M).symm.trans hM
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  -- the minimum on the unit sphere of `W`
  have hcont1 : Continuous fun c : Fin n → ℝ => c ⬝ᵥ c := by fun_prop
  have hcont2 : Continuous fun c : Fin n → ℝ => c ⬝ᵥ (M *ᵥ c) := by fun_prop
  have hK : IsCompact {c : Fin n → ℝ | c ∈ W ∧ c ⬝ᵥ c = 1} := by
    refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
      (W.closed_of_finiteDimensional.inter (isClosed_eq hcont1 continuous_const)) ?_
    intro c hc
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : c i * c i ≤ c ⬝ᵥ c :=
      single_le_sum (f := fun j => c j * c j) (fun j _ => mul_self_nonneg _) (mem_univ i)
    rw [hc.2] at h1
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 h1
  obtain ⟨c₀, hc₀, hc₀0⟩ := hne
  have hpos := dot_self_pos hc₀0
  obtain ⟨c, ⟨hcW, hc1⟩, hmin⟩ := hK.exists_isMinOn ⟨(√(c₀ ⬝ᵥ c₀))⁻¹ • c₀, W.smul_mem _ hc₀, by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']⟩ hcont2.continuousOn
  set r := c ⬝ᵥ (M *ᵥ c) with hr
  have hle : ∀ d ∈ W, r * (d ⬝ᵥ d) ≤ d ⬝ᵥ (M *ᵥ d) := by
    intro d hd
    by_cases h0 : d = 0
    · rw [h0]; simp
    have hp := dot_self_pos h0
    have h2 := hmin ⟨W.smul_mem (√(d ⬝ᵥ d))⁻¹ hd, by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']⟩
    change r ≤ ((√(d ⬝ᵥ d))⁻¹ • d) ⬝ᵥ (M *ᵥ ((√(d ⬝ᵥ d))⁻¹ • d)) at h2
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_eq_div, le_div_iff₀ hp] at h2
    exact h2
  -- the minimiser is an eigenvector
  have heig : M *ᵥ c = r • c := by
    set e := M *ᵥ c - r • c with he
    have heW : e ∈ W := W.sub_mem (hW c hcW) (W.smul_mem _ hcW)
    have hce : e ⬝ᵥ (M *ᵥ c) - r * (c ⬝ᵥ e) = e ⬝ᵥ e := by
      rw [dotProduct_comm c e]
      refine Eq.trans ?_ (congrArg (fun v => e ⬝ᵥ v) he).symm
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have key : ∀ t : ℝ, 0 ≤ 2 * t * (e ⬝ᵥ e) + t ^ 2 * (e ⬝ᵥ (M *ᵥ e) - r * (e ⬝ᵥ e)) := by
      intro t
      have h1 := hle (c + t • e) (W.add_mem hcW (W.smul_mem _ heW))
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul] at h1
      rw [hsym c e, hc1, ← hr, dotProduct_comm e c] at h1
      linear_combination h1 + (2 * t) * hce
    have h0 : e ⬝ᵥ e = 0 := by
      by_contra hne0
      have hp : 0 < e ⬝ᵥ e := lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg e)
        (Ne.symm hne0)
      set q := |e ⬝ᵥ (M *ᵥ e) - r * (e ⬝ᵥ e)| + 1 with hq
      have hq0 : 0 < q := by positivity
      have h1 := key (-(e ⬝ᵥ e) / q)
      have h2 : (-(e ⬝ᵥ e) / q) ^ 2 * (e ⬝ᵥ (M *ᵥ e) - r * (e ⬝ᵥ e)) ≤ (e ⬝ᵥ e) ^ 2 / q := by
        have h3 : e ⬝ᵥ (M *ᵥ e) - r * (e ⬝ᵥ e) ≤ q := by
          rw [hq]; linarith [le_abs_self (e ⬝ᵥ (M *ᵥ e) - r * (e ⬝ᵥ e))]
        refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (le_of_eq ?_)
        field_simp
      have h4 : 2 * (-(e ⬝ᵥ e) / q) * (e ⬝ᵥ e) = -2 * ((e ⬝ᵥ e) ^ 2 / q) := by ring
      have h5 : 0 < (e ⬝ᵥ e) ^ 2 / q := by positivity
      linarith
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)
  have hc0 : c ≠ 0 := fun h => by rw [h] at hc1; simp at hc1
  have hlam : lamOn M W = r := by
    refine IsLeast.csInf_eq ⟨⟨c, hcW, hc0, heig⟩, ?_⟩
    rintro μ ⟨d, hd, hd0, h⟩
    have h1 := hle d hd
    rw [h, dotProduct_smul, smul_eq_mul] at h1
    exact le_of_mul_le_mul_right h1 (dot_self_pos hd0)
  rw [hlam]
  exact ⟨⟨c, hcW, hc0, heig⟩, hle⟩

/-! ### Lemma 4.1 (a): the reversal -/

/-- The vectors with `c_{m-l} = ε c_l`. -/
def revSpace (m : ℕ) (ε : ℝ) : Submodule ℝ (Fin (m + 1) → ℝ) where
  carrier := {c | ∀ l, c l.rev = ε * c l}
  add_mem' {c d} hc hd l := by
    change c l.rev + d l.rev = ε * (c l + d l); rw [hc l, hd l]; ring
  zero_mem' l := by simp
  smul_mem' r c hc l := by
    change r * c l.rev = ε * (r * c l); rw [hc l]; ring

lemma mem_revSpace {ε : ℝ} {c : Fin (m + 1) → ℝ} :
    c ∈ revSpace m ε ↔ ∀ l, c l.rev = ε * c l := Iff.rfl

/-- **Lemma 4.1 (a)**: the Toeplitz matrix commutes with the reversal of a vector. -/
theorem toep_reversal (ν : Measure ℝ) (c : Fin (m + 1) → ℝ) :
    toep (m + 1) ν *ᵥ (fun l => c l.rev) = fun l => (toep (m + 1) ν *ᵥ c) l.rev := by
  funext l
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  congr 1
  simp only [toep, of_apply]
  congr 1; funext x
  rw [← Real.cos_neg]
  congr 1
  have h1 : ((l.rev : ℕ) : ℝ) = m - l := by
    rw [Fin.val_rev]; have := l.2; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ((j.rev : ℕ) : ℝ) = m - j := by
    rw [Fin.val_rev]; have := j.2; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, h2]; ring

/-- Lemma 4.1 (a): the two eigenspaces of the reversal are mapped into themselves. -/
theorem toep_mem_revSpace (ν : Measure ℝ) {ε : ℝ} {c : Fin (m + 1) → ℝ}
    (hc : c ∈ revSpace m ε) : toep (m + 1) ν *ᵥ c ∈ revSpace m ε := by
  intro l
  have h := congrFun (toep_reversal ν c) l
  have h1 : (fun l => c l.rev) = ε • c := funext hc
  rw [h1, mulVec_smul] at h
  exact h.symm

/-- Lemma 4.1 (a): the least eigenvalue is the smaller of the least eigenvalues on the two
eigenspaces of the reversal. -/
theorem lamMin_eq_min (ν : Measure ℝ) (hm : 1 ≤ m) : lamMin (toep (m + 1) ν) =
    min (lamOn (toep (m + 1) ν) (revSpace m 1)) (lamOn (toep (m + 1) ν) (revSpace m (-1))) := by
  have hH := isHermitian_toep (m + 1) ν
  set M := toep (m + 1) ν with hM
  have hne1 : ∃ c ∈ revSpace m 1, c ≠ 0 :=
    ⟨fun _ => 1, fun _ => by simp, fun h => by simpa using congrFun h 0⟩
  have hne2 : ∃ c ∈ revSpace m (-1), c ≠ 0 := by
    refine ⟨fun l => (m : ℝ) - 2 * l, fun l => ?_, fun h => ?_⟩
    · have h1 : ((l.rev : ℕ) : ℝ) = m - l := by
        rw [Fin.val_rev]; have := l.2; rw [Nat.cast_sub (by omega)]; push_cast; ring
      change (m : ℝ) - 2 * (l.rev : ℕ) = -1 * (m - 2 * l)
      rw [h1]; ring
    · have h1 : (m : ℝ) - 2 * ((0 : Fin (m + 1)) : ℕ) = 0 := congrFun h 0
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [Fin.val_zero, Nat.cast_zero] at h1; linarith
  obtain ⟨⟨c1, -, h10, h1⟩, k1⟩ := lamOn_spec hH (fun c => toep_mem_revSpace ν) hne1
  obtain ⟨⟨c2, -, h20, h2⟩, k2⟩ := lamOn_spec hH (fun c => toep_mem_revSpace ν) hne2
  have hle : ∀ {c : Fin (m + 1) → ℝ} {μ : ℝ}, c ≠ 0 → M *ᵥ c = μ • c → lamMin M ≤ μ := by
    intro c μ h0 h
    have h3 := lamMin_mul_le hH m.succ_pos c
    rw [h, dotProduct_smul, smul_eq_mul] at h3
    exact le_of_mul_le_mul_right h3 (dot_self_pos h0)
  refine le_antisymm (le_min (hle h10 h1) (hle h20 h2)) ?_
  rw [le_lamMin_iff hH m.succ_pos]
  intro c
  -- split `c` into its two parts
  set a : Fin (m + 1) → ℝ := fun l => (c l + c l.rev) / 2 with ha
  set b : Fin (m + 1) → ℝ := fun l => (c l - c l.rev) / 2 with hb
  have haW : a ∈ revSpace m 1 := fun l => by simp only [ha, Fin.rev_rev]; ring
  have hbW : b ∈ revSpace m (-1) := fun l => by simp only [hb, Fin.rev_rev]; ring
  have hcab : c = a + b := funext fun l => by simp only [ha, hb, Pi.add_apply]; ring
  have horth : ∀ {u v : Fin (m + 1) → ℝ}, u ∈ revSpace m 1 → v ∈ revSpace m (-1) →
      u ⬝ᵥ v = 0 := by
    intro u v hu hv
    have h3 : u ⬝ᵥ v = -(u ⬝ᵥ v) := by
      conv_lhs => rw [dotProduct, ← Equiv.sum_comp Fin.revPerm]
      rw [dotProduct, ← sum_neg_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [Fin.revPerm_apply, hu l, hv l]; ring
    linarith
  have e1 : c ⬝ᵥ c = a ⬝ᵥ a + b ⬝ᵥ b := by
    rw [hcab, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm b a, horth haW hbW]
    ring
  have e2 : c ⬝ᵥ (M *ᵥ c) = a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) := by
    rw [hcab, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      horth haW (toep_mem_revSpace ν hbW), dotProduct_comm b (M *ᵥ a),
      horth (toep_mem_revSpace ν haW) hbW]
    ring
  rw [e1, e2, mul_add]
  have pa : 0 ≤ a ⬝ᵥ a := by simpa using dotProduct_star_self_nonneg a
  have pb : 0 ≤ b ⬝ᵥ b := by simpa using dotProduct_star_self_nonneg b
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) pa).trans (k1 a haW))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) pb).trans (k2 b hbW))

/-! ### Polynomials and vectors -/

/-- The first `m + 1` coefficients of a polynomial. -/
def coefVec (m : ℕ) : ℝ[X] →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun P l := P.coeff l
  map_add' P Q := funext fun l => coeff_add P Q l
  map_smul' r P := funext fun l => coeff_smul r P l

lemma trig_coefVec {P : ℝ[X]} (hP : P.natDegree ≤ m) (x : ℝ) :
    trig (coefVec m P) x = (P.map Complex.ofRealHom).eval (circ x) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hP)),
    ← Fin.sum_univ_eq_sum_range (fun l => (P.map Complex.ofRealHom).coeff l * circ x ^ l), trig]
  refine sum_congr rfl fun l _ => ?_
  rw [coeff_map]; rfl

lemma sum_trig_eq_avg (c : Fin (m + 1) → ℝ) :
    c ⬝ᵥ c = avg fun a => ‖trig c (2 * a)‖ ^ 2 := by
  have h := sum_coeff_sq_eq_avg (polyOf c) (polyOf_natDegree c)
  simp only [polyOf_eval] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun l => ‖(polyOf c).coeff l‖ ^ 2), dotProduct]
  refine sum_congr rfl fun l _ => ?_
  rw [polyOf_coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

lemma eq_zero_of_trig {c : Fin (m + 1) → ℝ} (h : ∀ a, trig c (2 * a) = 0) : c = 0 := by
  have h1 := sum_trig_eq_avg c
  simp only [h, norm_zero] at h1
  refine dotProduct_self_eq_zero.1 (h1.trans ?_)
  simp [avg]

/-- A vector whose trigonometric polynomial is `i^e e^{imθ/2}` times a real function is mapped to
`(-1)^e` times itself by the reversal. -/
lemma mem_revSpace_of_trig {c : Fin (m + 1) → ℝ} {e : ℕ} {f : ℝ → ℝ}
    (h : ∀ a, trig c (2 * a) = Complex.I ^ e * circ a ^ m * (f a : ℂ)) :
    c ∈ revSpace m ((-1) ^ e) := by
  set d : Fin (m + 1) → ℝ := fun l => c l.rev - (-1) ^ e * c l with hd
  have h1 : d = 0 := by
    refine eq_zero_of_trig fun a => ?_
    have h2 : trig (fun l : Fin (m + 1) => c l.rev) (2 * a) =
        circ (2 * a) ^ m * (starRingEnd ℂ) (trig c (2 * a)) := by
      rw [trig, trig, map_sum, mul_sum, ← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun l _ => ?_
      rw [Fin.revPerm_apply, Fin.rev_rev, map_mul, Complex.conj_ofReal, map_pow, conj_circ,
        circ_pow, circ_pow, circ_pow]
      refine Eq.trans ?_ (mul_left_comm _ _ _)
      rw [← circ_add]
      congr 2
      have h3 : ((l.rev : ℕ) : ℝ) = m - l := by
        rw [Fin.val_rev]; have := l.2; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h3]; ring
    have h4 : trig d (2 * a) = trig (fun l : Fin (m + 1) => c l.rev) (2 * a) -
        (-1) ^ e * trig c (2 * a) := by
      simp only [trig, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [hd]; push_cast; ring
    have h5 : circ (2 * a) ^ m * (circ (-a)) ^ m = circ a ^ m := by
      rw [← mul_pow, ← circ_add]; congr 2; ring
    rw [h4, h2, h, map_mul, map_mul, map_pow, map_pow, Complex.conj_I, Complex.conj_ofReal,
      conj_circ, neg_pow]
    linear_combination ((-1) ^ e * Complex.I ^ e * (f a : ℂ)) * h5
  intro l
  exact sub_eq_zero.1 (congrFun h1 l)

/-- `halfPoly m` as a linear map. -/
noncomputable def halfL (m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := halfPoly m
  map_add' P Q := by
    simp only [halfPoly, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_add, ← add_mul, ← C_add]; congr 2; ring
  map_smul' r P := by
    simp only [halfPoly, smul_sum, RingHom.id_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_smul, smul_eq_C_mul, smul_eq_mul, ← mul_assoc (C r), ← C_mul]; congr 2; ring

/-- The vector of Lemma 4.1 (b) for the polynomial `Q`. -/
noncomputable def vecA (m : ℕ) : ℝ[X] →ₗ[ℝ] (Fin (m + 1) → ℝ) := coefVec m ∘ₗ halfL m

/-- The vector of Lemma 4.1 (c) for the polynomial `Q`, for `m = n + 1`. -/
noncomputable def vecB (n : ℕ) : ℝ[X] →ₗ[ℝ] (Fin (n + 1 + 1) → ℝ) :=
  coefVec (n + 1) ∘ₗ LinearMap.mulLeft ℝ (C (1 / 2) * (X + 1)) ∘ₗ halfL n

lemma trig_vecA {Q : ℝ[X]} (hQ : Q ∈ parityPoly m) (a : ℝ) :
    trig (vecA m Q) (2 * a) = Complex.I ^ m * circ a ^ m * ((Q.eval (Real.sin a) : ℝ) : ℂ) := by
  change trig (coefVec m (halfPoly m Q)) (2 * a) = _
  rw [trig_coefVec (halfPoly_natDegree m Q), halfPoly_eval hQ, mul_pow]

lemma trig_vecB {Q : ℝ[X]} (hQ : Q ∈ parityPoly n) (a : ℝ) :
    trig (vecB n Q) (2 * a) = Complex.I ^ n * circ a ^ (n + 1) *
      ((Real.cos a * Q.eval (Real.sin a) : ℝ) : ℂ) := by
  change trig (coefVec (n + 1) (C (1 / 2) * (X + 1) * halfPoly n Q)) (2 * a) = _
  have hd : (C (1 / 2) * (X + 1) * halfPoly n Q : ℝ[X]).natDegree ≤ n + 1 := by
    refine natDegree_mul_le.trans ?_
    have h1 : (C (1 / 2 : ℝ) * (X + 1)).natDegree ≤ 1 := by
      refine (natDegree_C_mul_le _ _).trans ?_
      compute_degree
    have h2 := halfPoly_natDegree n Q
    omega
  have h3 : circ (2 * a) + 1 = 2 * ((Real.cos a : ℝ) : ℂ) * circ a := by
    have h4 : ((2 * Real.cos a : ℝ) : ℂ) = circ a + circ (-a) := by
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re, Complex.add_re, circ_re, circ_re, Real.cos_neg]; ring
      · rw [Complex.ofReal_im, Complex.add_im, circ_im, circ_im, Real.sin_neg]; ring
    have h5 : circ (-a) * circ a = 1 := by rw [← circ_add, neg_add_cancel, circ_zero]
    have h6 : circ (2 * a) = circ a * circ a := by rw [← circ_add]; congr 1; ring
    push_cast at h4 ⊢
    rw [h4, h6]; linear_combination -h5
  rw [trig_coefVec hd, Polynomial.map_mul, eval_mul, halfPoly_eval hQ]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_add, map_X, Polynomial.map_one, eval_mul,
    eval_C, eval_add, eval_X, eval_one]
  rw [h3, mul_pow, pow_succ]
  have h7 : (Complex.ofRealHom (1 / 2) : ℂ) = 1 / 2 := by simp
  rw [h7]; push_cast; ring

/-! ### The dimensions -/

lemma vecA_injective {Q : ℝ[X]} (hQ : Q ∈ parityPoly m) (h : vecA m Q = 0) : Q = 0 := by
  refine eq_zero_of_eval_sin fun a => ?_
  have h1 := trig_vecA hQ a
  rw [h] at h1
  have h2 : trig (0 : Fin (m + 1) → ℝ) (2 * a) = 0 := by simp [trig]
  rw [h2, eq_comm, mul_eq_zero] at h1
  have h3 : circ a ≠ 0 := fun h => by have := norm_circ a; rw [h, norm_zero] at this; simp at this
  rcases h1 with h1 | h1
  · exact absurd h1 (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ h3))
  · exact_mod_cast h1

lemma vecB_injective {Q : ℝ[X]} (hQ : Q ∈ parityPoly n) (h : vecB n Q = 0) : Q = 0 := by
  have h0 : ∀ a, Real.cos a * Q.eval (Real.sin a) = 0 := by
    intro a
    have h1 := trig_vecB hQ a
    rw [h] at h1
    have h2 : trig (0 : Fin (n + 1 + 1) → ℝ) (2 * a) = 0 := by simp [trig]
    rw [h2, eq_comm, mul_eq_zero] at h1
    have h3 : circ a ≠ 0 := fun h => by
      have := norm_circ a; rw [h, norm_zero] at this; simp at this
    rcases h1 with h1 | h1
    · exact absurd h1 (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ h3))
    · exact_mod_cast h1
  refine eq_zero_of_infinite_isRoot Q ((Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).mono ?_)
  intro y hy
  have h1 := h0 (Real.arcsin y)
  rw [Real.sin_arcsin hy.1.le hy.2.le, Real.cos_arcsin, mul_eq_zero] at h1
  refine h1.resolve_left (Real.sqrt_pos.2 ?_).ne'
  nlinarith [hy.1, hy.2]

/-- Lemma 4.1 (b), the linear map from polynomials to vectors. -/
noncomputable def mapA (m : ℕ) : parityPoly m →ₗ[ℝ] revSpace m ((-1) ^ m) :=
  ((vecA m).domRestrict (parityPoly m)).codRestrict _ fun Q => mem_revSpace_of_trig (trig_vecA Q.2)

/-- Lemma 4.1 (c), the linear map from polynomials to vectors, for `m = n + 1`. -/
noncomputable def mapB (n : ℕ) : parityPoly n →ₗ[ℝ] revSpace (n + 1) ((-1) ^ n) :=
  ((vecB n).domRestrict (parityPoly n)).codRestrict _ fun Q =>
    mem_revSpace_of_trig (f := fun a => Real.cos a * (Q : ℝ[X]).eval (Real.sin a)) (trig_vecB Q.2)

lemma mapA_injective (m : ℕ) : Function.Injective (mapA m) :=
  (injective_iff_map_eq_zero _).2 fun Q h =>
    Subtype.ext (vecA_injective Q.2 (congrArg Subtype.val h))

lemma mapB_injective (n : ℕ) : Function.Injective (mapB n) :=
  (injective_iff_map_eq_zero _).2 fun Q h =>
    Subtype.ext (vecB_injective Q.2 (congrArg Subtype.val h))

instance (m : ℕ) : FiniteDimensional ℝ (parityPoly m) :=
  FiniteDimensional.of_injective (mapA m) (mapA_injective m)

lemma monomial_mem_parityPoly {l : ℕ} (r : ℝ) (h : l ≤ m ∧ l % 2 = m % 2) :
    C r * X ^ l ∈ parityPoly m := by
  intro j hj
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (fun h1 => hj (by rw [h1]; exact h)), mul_zero]

lemma finrank_parity (n : ℕ) : n + 1 + 1 ≤
    Module.finrank ℝ (parityPoly (n + 1)) + Module.finrank ℝ (parityPoly n) := by
  let F : (parityPoly (n + 1) × parityPoly n) →ₗ[ℝ] (Fin (n + 1 + 1) → ℝ) :=
    coefVec (n + 1) ∘ₗ (LinearMap.coprod (parityPoly (n + 1)).subtype (parityPoly n).subtype)
  have hF : Function.Surjective F := by
    intro c
    have hA : ∑ l : Fin (n + 1 + 1), (if (l : ℕ) % 2 = (n + 1) % 2 then C (c l) * X ^ (l : ℕ)
        else 0) ∈ parityPoly (n + 1) := by
      refine Submodule.sum_mem _ fun l _ => ?_
      split
      · rename_i h; exact monomial_mem_parityPoly _ ⟨Nat.lt_succ_iff.1 l.2, h⟩
      · exact Submodule.zero_mem _
    have hB : ∑ l : Fin (n + 1 + 1), (if (l : ℕ) % 2 = (n + 1) % 2 then 0
        else C (c l) * X ^ (l : ℕ)) ∈ parityPoly n := by
      refine Submodule.sum_mem _ fun l _ => ?_
      split
      · exact Submodule.zero_mem _
      · rename_i h
        have := l.2
        exact monomial_mem_parityPoly _ ⟨by omega, by omega⟩
    refine ⟨(⟨_, hA⟩, ⟨_, hB⟩), ?_⟩
    have e : F (⟨_, hA⟩, ⟨_, hB⟩) = coefVec (n + 1) (∑ l : Fin (n + 1 + 1),
        ((if (l : ℕ) % 2 = (n + 1) % 2 then C (c l) * X ^ (l : ℕ) else 0) +
          if (l : ℕ) % 2 = (n + 1) % 2 then 0 else C (c l) * X ^ (l : ℕ))) := by
      rw [sum_add_distrib]; rfl
    rw [e]
    funext l
    change (∑ j : Fin (n + 1 + 1), _ : ℝ[X]).coeff l = c l
    rw [finsetSum_coeff, sum_eq_single l]
    · split <;> simp
    · intro j _ hj
      have : (l : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      split <;> simp [coeff_X_pow, this]
    · simp
  have h1 := LinearMap.finrank_le_finrank_of_surjective hF
  rwa [Module.finrank_fin_fun, Module.finrank_prod] at h1

lemma finrank_revSpace (n : ℕ) : Module.finrank ℝ (revSpace (n + 1) ((-1) ^ (n + 1))) +
    Module.finrank ℝ (revSpace (n + 1) ((-1) ^ n)) ≤ n + 1 + 1 := by
  have h0 : ((-1 : ℝ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h : revSpace (n + 1) ((-1) ^ (n + 1)) ⊓ revSpace (n + 1) ((-1) ^ n) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro c ⟨h1, h2⟩
    funext l
    have h3 := (h1 l).symm.trans (h2 l)
    rw [pow_succ] at h3
    have h4 : (-1 : ℝ) ^ n * c l = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left h0
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.2 h)
  rwa [Module.finrank_fin_fun] at h1

/-- The dimensions of the two pairs of spaces agree. -/
lemma finrank_eq (n : ℕ) : Module.finrank ℝ (parityPoly (n + 1)) =
      Module.finrank ℝ (revSpace (n + 1) ((-1) ^ (n + 1))) ∧
    Module.finrank ℝ (parityPoly n) = Module.finrank ℝ (revSpace (n + 1) ((-1) ^ n)) := by
  have h1 := LinearMap.finrank_le_finrank_of_injective (mapA_injective (n + 1))
  have h2 := LinearMap.finrank_le_finrank_of_injective (mapB_injective n)
  have h3 := finrank_parity n
  have h4 := finrank_revSpace n
  constructor <;> omega

/-! ### Lemma 4.1 (b), (c) -/

/-- **Lemma 4.1 (b)**, the correspondence, for `m = n + 1`: the real polynomials `Q` of degree at
most `m` all of whose terms have a degree of the parity of `m` correspond linearly and bijectively
to the vectors with `c_{m-l} = (-1)^m c_l`, so that `|P_c(e^{iθ})| = |Q(sin (θ/2))|` and
`|c|² = ⟨Q(sin α)²⟩`. -/
theorem half_angle_b (n : ℕ) :
    ∃ e : parityPoly (n + 1) ≃ₗ[ℝ] revSpace (n + 1) ((-1) ^ (n + 1)), ∀ Q : parityPoly (n + 1),
      (∀ θ, ‖trig (e Q : Fin (n + 1 + 1) → ℝ) θ‖ = |(Q : ℝ[X]).eval (Real.sin (θ / 2))|) ∧
      (e Q : Fin (n + 1 + 1) → ℝ) ⬝ᵥ (e Q : Fin (n + 1 + 1) → ℝ) =
        avg fun a => (Q : ℝ[X]).eval (Real.sin a) ^ 2 := by
  have key : ∀ Q : parityPoly (n + 1), ∀ θ, ‖trig (vecA (n + 1) Q) θ‖ =
      |(Q : ℝ[X]).eval (Real.sin (θ / 2))| := fun Q θ => by
    have h := trig_vecA Q.2 (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h
    rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, norm_circ, one_pow,
      mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨(mapA (n + 1)).linearEquivOfInjective (mapA_injective _) (finrank_eq n).1, fun Q => ?_⟩
  have h1 : (((mapA (n + 1)).linearEquivOfInjective (mapA_injective _) (finrank_eq n).1 Q :
      revSpace (n + 1) ((-1) ^ (n + 1))) : Fin (n + 1 + 1) → ℝ) = vecA (n + 1) Q := rfl
  rw [h1]
  refine ⟨key Q, (sum_trig_eq_avg _).trans ?_⟩
  congr 1; funext a
  rw [key, sq_abs, mul_div_cancel_left₀ a two_ne_zero]

/-- **Lemma 4.1 (c)**, the correspondence, for `m = n + 1`: the real polynomials `Q` of degree at
most `m - 1` all of whose terms have a degree of the parity of `m - 1` correspond linearly and
bijectively to the vectors with `c_{m-l} = (-1)^{m+1} c_l`, so that
`|P_c(e^{iθ})| = |cos (θ/2) Q(sin (θ/2))|` and `|c|² = ⟨cos² α Q(sin α)²⟩`. -/
theorem half_angle_c (n : ℕ) :
    ∃ e : parityPoly n ≃ₗ[ℝ] revSpace (n + 1) ((-1) ^ n), ∀ Q : parityPoly n,
      (∀ θ, ‖trig (e Q : Fin (n + 1 + 1) → ℝ) θ‖ =
        |Real.cos (θ / 2) * (Q : ℝ[X]).eval (Real.sin (θ / 2))|) ∧
      (e Q : Fin (n + 1 + 1) → ℝ) ⬝ᵥ (e Q : Fin (n + 1 + 1) → ℝ) =
        avg fun a => Real.cos a ^ 2 * (Q : ℝ[X]).eval (Real.sin a) ^ 2 := by
  have key : ∀ Q : parityPoly n, ∀ θ, ‖trig (vecB n Q) θ‖ =
      |Real.cos (θ / 2) * (Q : ℝ[X]).eval (Real.sin (θ / 2))| := fun Q θ => by
    have h := trig_vecB Q.2 (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h
    rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, norm_circ, one_pow, one_pow,
      mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨(mapB n).linearEquivOfInjective (mapB_injective _) (finrank_eq n).2, fun Q => ?_⟩
  have h1 : (((mapB n).linearEquivOfInjective (mapB_injective _) (finrank_eq n).2 Q :
      revSpace (n + 1) ((-1) ^ n)) : Fin (n + 1 + 1) → ℝ) = vecB n Q := rfl
  rw [h1]
  refine ⟨key Q, (sum_trig_eq_avg _).trans ?_⟩
  congr 1; funext a
  rw [key, sq_abs, mul_div_cancel_left₀ a two_ne_zero, mul_pow]

/-- `λ_A(ν)`, the least value of `∫ Q(sin (θ/2))² dν / ⟨Q(sin α)²⟩` over the polynomials of
Lemma 4.1 (b). -/
noncomputable def lamA (m : ℕ) (ν : Measure ℝ) : ℝ :=
  sInf {r | ∃ Q ∈ parityPoly m, Q ≠ 0 ∧ r = (∫ θ, Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν) /
    avg fun a => Q.eval (Real.sin a) ^ 2}

/-- `λ_B(ν)`, the least value of `∫ cos² (θ/2) Q(sin (θ/2))² dν / ⟨cos² α Q(sin α)²⟩` over the
polynomials of Lemma 4.1 (c); the argument `n` is `m - 1`. -/
noncomputable def lamB (n : ℕ) (ν : Measure ℝ) : ℝ :=
  sInf {r | ∃ Q ∈ parityPoly n, Q ≠ 0 ∧
    r = (∫ θ, Real.cos (θ / 2) ^ 2 * Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν) /
      avg fun a => Real.cos a ^ 2 * Q.eval (Real.sin a) ^ 2}

/-- The least eigenvalue on a space that is parametrised by polynomials. -/
lemma isLeast_quotient (ν : Measure ℝ) [IsFiniteMeasure ν] {ε : ℝ} {W : Submodule ℝ ℝ[X]}
    (e : W ≃ₗ[ℝ] revSpace m ε) (hne : ∃ Q ∈ W, Q ≠ 0) {f g : ℝ[X] → ℝ}
    (hf : ∀ Q : W, (e Q : Fin (m + 1) → ℝ) ⬝ᵥ (toep (m + 1) ν *ᵥ (e Q : Fin (m + 1) → ℝ)) = f Q)
    (hg : ∀ Q : W, (e Q : Fin (m + 1) → ℝ) ⬝ᵥ (e Q : Fin (m + 1) → ℝ) = g Q) :
    IsLeast {r | ∃ Q ∈ W, Q ≠ 0 ∧ r = f Q / g Q} (lamOn (toep (m + 1) ν) (revSpace m ε)) := by
  have h0 : ∀ Q : W, (Q : ℝ[X]) ≠ 0 → (e Q : Fin (m + 1) → ℝ) ≠ 0 := fun Q hQ h => hQ (by
    have h1 : e Q = 0 := Subtype.ext h
    rw [e.map_eq_zero_iff.1 h1]; rfl)
  obtain ⟨Q₀, hQ₀, h₀⟩ := hne
  obtain ⟨⟨c, hc, hc0, h1⟩, h2⟩ := lamOn_spec (isHermitian_toep (m + 1) ν)
    (fun c => toep_mem_revSpace ν) ⟨_, (e ⟨Q₀, hQ₀⟩).2, h0 ⟨Q₀, hQ₀⟩ h₀⟩
  constructor
  · obtain ⟨Q, hQ⟩ := e.surjective ⟨c, hc⟩
    have hQc : (e Q : Fin (m + 1) → ℝ) = c := congrArg Subtype.val hQ
    refine ⟨Q, Q.2, fun h => hc0 ?_, ?_⟩
    · have h3 : Q = 0 := Subtype.ext h
      rw [← hQc, h3, map_zero]; rfl
    · rw [← hf, ← hg, hQc, h1, dotProduct_smul, smul_eq_mul,
        mul_div_cancel_right₀ _ (dot_self_pos hc0).ne']
  · rintro _ ⟨Q, hQ, hQ0, rfl⟩
    have h3 := h0 ⟨Q, hQ⟩ hQ0
    have h4 := hf ⟨Q, hQ⟩
    have h5 := hg ⟨Q, hQ⟩
    rw [← h4, ← h5, le_div_iff₀ (dot_self_pos h3)]
    exact h2 _ (e ⟨Q, hQ⟩).2

lemma exists_ne_zero_parity (m : ℕ) : ∃ Q ∈ parityPoly m, Q ≠ 0 :=
  ⟨C 1 * X ^ m, monomial_mem_parityPoly 1 ⟨le_rfl, rfl⟩, by simp⟩

/-- **Lemma 4.1 (b)**, the least eigenvalue on `{c : c_{m-l} = (-1)^m c_l}` is `λ_A(ν)`, and the
minimum is attained; `m = n + 1`. -/
theorem lamOn_A (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    lamOn (toep (n + 1 + 1) ν) (revSpace (n + 1) ((-1) ^ (n + 1))) = lamA (n + 1) ν ∧
    ∃ Q ∈ parityPoly (n + 1), Q ≠ 0 ∧ lamA (n + 1) ν =
      (∫ θ, Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν) / avg fun a => Q.eval (Real.sin a) ^ 2 := by
  obtain ⟨e, he⟩ := half_angle_b n
  have h := isLeast_quotient ν e (exists_ne_zero_parity _)
    (f := fun Q => ∫ θ, Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν)
    (g := fun Q => avg fun a => Q.eval (Real.sin a) ^ 2)
    (fun Q => by rw [quad_toep]; simp only [(he Q).1, sq_abs]) fun Q => (he Q).2
  have h1 : lamA (n + 1) ν = _ := h.csInf_eq
  exact ⟨h1.symm, by rw [h1]; exact h.1⟩

/-- **Lemma 4.1 (c)**, the least eigenvalue on `{c : c_{m-l} = (-1)^{m+1} c_l}` is `λ_B(ν)`, and the
minimum is attained; `m = n + 1`. -/
theorem lamOn_B (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    lamOn (toep (n + 1 + 1) ν) (revSpace (n + 1) ((-1) ^ n)) = lamB n ν ∧
    ∃ Q ∈ parityPoly n, Q ≠ 0 ∧ lamB n ν =
      (∫ θ, Real.cos (θ / 2) ^ 2 * Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν) /
        avg fun a => Real.cos a ^ 2 * Q.eval (Real.sin a) ^ 2 := by
  obtain ⟨e, he⟩ := half_angle_c n
  have h := isLeast_quotient ν e (exists_ne_zero_parity _)
    (f := fun Q => ∫ θ, Real.cos (θ / 2) ^ 2 * Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν)
    (g := fun Q => avg fun a => Real.cos a ^ 2 * Q.eval (Real.sin a) ^ 2)
    (fun Q => by rw [quad_toep]; simp only [(he Q).1, sq_abs, mul_pow]) fun Q => (he Q).2
  have h1 : lamB n ν = _ := h.csInf_eq
  exact ⟨h1.symm, by rw [h1]; exact h.1⟩

/-- **Lemma 4.1 (Half-angle form)**, the last statement:
`λ_min Toep_{m+1}(ν) = min {λ_A(ν), λ_B(ν)}`, for `m = n + 1`. -/
theorem half_angle_min (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    lamMin (toep (n + 1 + 1) ν) = min (lamA (n + 1) ν) (lamB n ν) := by
  rw [lamMin_eq_min ν (Nat.succ_le_succ n.zero_le), ← (lamOn_A ν n).1, ← (lamOn_B ν n).1]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [pow_succ, h]
  · rw [one_mul, min_comm]
  · rw [neg_one_mul, neg_neg]

end RotationSeparation
