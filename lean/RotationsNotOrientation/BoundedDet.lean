/-
"Rotation Maps and Copying", Proposition 3.3(a): the bounded relative position maps of the
determinant.

By `bounded_relative` it is enough to look at one chunk, where the generator `X` is a real `3 × 3`
matrix with trace zero and `exp(t X)` is bounded. A real eigenvalue of `X` must be zero, so
`X³ = -e X`. If `e < 0` there would be a nonzero real eigenvalue, if `e = 0` then `X = 0`, and if
`e = ϑ² > 0` the vectors `X²v`, `X³v / ϑ` and a kernel vector form a basis in which `X` is `ϑ` times
the generator of a rotation of the first two axes.
-/
import RotationsNotOrientation.Bounded
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace RotationsNotOrientation

open NormedSpace Matrix

/-- `diag(R_θ, 1)`: the rotation by `θ` of the first two axes of `ℝ³`. -/
noncomputable def rot3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

lemma rot3_zero : rot3 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot3]

lemma rot3_add (s t : ℝ) : rot3 (s + t) = rot3 s * rot3 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot3, mul_apply, Fin.sum_univ_three, Real.sin_add, Real.cos_add] <;> ring

lemma continuous_rot3 : Continuous rot3 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    first
    | exact continuous_const
    | exact Real.continuous_cos
    | exact Real.continuous_sin
    | exact Real.continuous_sin.neg

lemma abs_rot3_le (θ : ℝ) (i j : Fin 3) : |rot3 θ i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [rot3, Real.abs_cos_le_one, Real.abs_sin_le_one]

lemma det_rot3 (θ : ℝ) : (rot3 θ).det = 1 := by
  simp [rot3, det_fin_three]
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma rot3_mulVec (θ : ℝ) (w : Fin 3 → ℝ) : rot3 θ *ᵥ w =
    ![Real.cos θ * w 0 - Real.sin θ * w 1, Real.sin θ * w 0 + Real.cos θ * w 1, w 2] := by
  ext i; fin_cases i <;> simp [rot3, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The one-parameter group that acts on the chunk `c` by `P_c diag(R_{ϑ_c t}, 1) P_c⁻¹`. -/
noncomputable def rotGroup {m : ℕ} (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) :
    OnePar (Chunked m 3) :=
  conjGroup P (fun c t => rot3 (ϑ c * t)) (fun c => by rw [mul_zero, rot3_zero])
    (fun c s t => by rw [mul_add, rot3_add])
    fun c => continuous_rot3.comp (continuous_const.mul continuous_id)

lemma rotGroup_apply {m : ℕ} (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) (t : ℝ)
    (x : Chunked m 3) (c : Fin m) :
    rotGroup P ϑ t x c = (P c).1 *ᵥ (rot3 (ϑ c * t) *ᵥ ((P c)⁻¹.1 *ᵥ x c)) :=
  conjGroup_apply ..

/-- The matrix with columns `a`, `b`, `n`. -/
def cols3 (a b n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![a, b, n])ᵀ

lemma cols3_mulVec (a b n w : Fin 3 → ℝ) :
    cols3 a b n *ᵥ w = w 0 • a + w 1 • b + w 2 • n := by
  ext i
  simp [cols3, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- If `X a = ϑ b`, `X b = -ϑ a`, `X n = 0` with `ϑ ≠ 0`, `a ≠ 0`, `n ≠ 0`, then `(a, b, n)` is a
basis and `exp(t X)` is the conjugate of `diag(R_{ϑt}, 1)` by it. -/
lemma exists_conj {X : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {a b n : Fin 3 → ℝ} {ϑ : ℝ} (hϑ : ϑ ≠ 0)
    (ha : a ≠ 0) (hn : n ≠ 0) (h1 : X a = ϑ • b) (h2 : X b = -ϑ • a) (h3 : X n = 0) :
    ∃ P : GL (Fin 3) ℝ, ∀ t u,
      exp (t • X) u = P.1 *ᵥ (rot3 (ϑ * t) *ᵥ (P⁻¹.1 *ᵥ u)) := by
  have hinj : Function.Injective (cols3 a b n).mulVec := by
    rw [← coe_mulVecLin, injective_iff_map_eq_zero]
    intro w hw
    rw [mulVecLin_apply, cols3_mulVec] at hw
    have e1 := congrArg X hw
    simp only [map_add, map_smul, h1, h2, h3, map_zero, smul_zero, add_zero] at e1
    have e1' : ϑ • (w 0 • b - w 1 • a) = 0 := by rw [← e1]; module
    have e2 : w 0 • b - w 1 • a = 0 := (smul_eq_zero.1 e1').resolve_left hϑ
    have e3 := congrArg X e2
    simp only [map_sub, map_smul, h1, h2, map_zero] at e3
    have e3' : (-ϑ) • (w 0 • a + w 1 • b) = 0 := by rw [← e3]; module
    have e4 : w 0 • a + w 1 • b = 0 := (smul_eq_zero.1 e3').resolve_left (neg_ne_zero.2 hϑ)
    have e5 : (w 0 ^ 2 + w 1 ^ 2) • a = 0 := by
      calc _ = w 0 • (w 0 • a + w 1 • b) - w 1 • (w 0 • b - w 1 • a) := by module
        _ = 0 := by rw [e4, e2]; simp
    have e6 : w 0 ^ 2 + w 1 ^ 2 = 0 := (smul_eq_zero.1 e5).resolve_right ha
    have w0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have w1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    rw [w0, w1] at hw
    have w2 : w 2 = 0 := by simpa [hn] using hw
    ext i; fin_cases i <;> simpa
  obtain ⟨P, hP⟩ := mulVec_injective_iff_isUnit.1 hinj
  refine ⟨P, fun t u => ?_⟩
  set w := P⁻¹.1 *ᵥ u with hw
  have hf : ∀ t, P.1 *ᵥ (rot3 (ϑ * t) *ᵥ w) =
      (Real.cos (ϑ * t) * w 0 - Real.sin (ϑ * t) * w 1) • a +
        (Real.sin (ϑ * t) * w 0 + Real.cos (ϑ * t) * w 1) • b + w 2 • n := fun t => by
    rw [hP, cols3_mulVec, rot3_mulVec]; rfl
  have hd : ∀ t, HasDerivAt (fun t => P.1 *ᵥ (rot3 (ϑ * t) *ᵥ w))
      (X (P.1 *ᵥ (rot3 (ϑ * t) *ᵥ w))) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => ϑ * s) (ϑ * 1) t := (hasDerivAt_id t).const_mul ϑ
    have hc : HasDerivAt (fun s => Real.cos (ϑ * s)) (-Real.sin (ϑ * t) * (ϑ * 1)) t := hlin.cos
    have hs : HasDerivAt (fun s => Real.sin (ϑ * s)) (Real.cos (ϑ * t) * (ϑ * 1)) t := hlin.sin
    simp only [hf]
    have := ((((hc.mul_const (w 0)).sub (hs.mul_const (w 1))).smul_const a).add
      (((hs.mul_const (w 0)).add (hc.mul_const (w 1))).smul_const b)).add_const (w 2 • n)
    convert this using 1
    simp only [map_add, map_smul, h1, h2, h3, smul_zero, add_zero]
    module
  have h4 := eq_exp_apply hd t
  rw [h4, mul_zero, rot3_zero, one_mulVec, hw, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mulVec]

/-- A real eigenvalue of the generator of a bounded group is zero. -/
lemma eigenvalue_eq_zero {n : ℕ} {X : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hb : BoundedMap fun t => exp (t • X)) {v : Fin n → ℝ} (hv : v ≠ 0) {r : ℝ}
    (h : X v = r • v) : r = 0 := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨M, hM⟩ := hb
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (s * r) • v)
      (X (Real.exp (t * r) • v)) t := fun t => by
    have := (((hasDerivAt_id t).mul_const r).exp).smul_const v
    have e1 : X (Real.exp (t * r) • v) = (Real.exp (t * r) * (1 * r)) • v := by
      rw [map_smul, h, smul_smul, one_mul]
    rw [e1]; exact this
  refine eq_zero_of_bounded_exp (C := M) fun t => ?_
  have h2 := eq_exp_apply h1 t
  rw [zero_mul, Real.exp_zero, one_smul] at h2
  have h3 := (exp (t • X)).le_of_opNorm_le (hM t) v
  rw [← h2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h3
  exact le_of_mul_le_mul_right h3 hv'

/-- If `X (X v) = 0` and `exp(t X)` is bounded, then `X v = 0`. -/
lemma apply_eq_zero_of_sq {n : ℕ} {X : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hb : BoundedMap fun t => exp (t • X)) {v : Fin n → ℝ} (h : X (X v) = 0) : X v = 0 := by
  obtain ⟨M, hM⟩ := hb
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v + s • X v) (X (v + t • X v)) t := fun t => by
    have := ((hasDerivAt_id t).smul_const (X v)).const_add v
    have e1 : X (v + t • X v) = (1 : ℝ) • X v := by
      rw [map_add, map_smul, h, smul_zero, add_zero, one_smul]
    rw [e1]; exact this
  refine eq_zero_of_bounded_line (a := v) (C := M * ‖v‖) fun t => ?_
  rw [eq_exp_apply h1 t, zero_smul, add_zero]
  exact (exp (t • X)).le_of_opNorm_le (hM t) v

/-- A real `3 × 3` matrix of trace zero has a real eigenvector. -/
lemma exists_real_eigenvector {M : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : M 0 0 + M 1 1 + M 2 2 = 0) : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∃ r : ℝ, M *ᵥ v = r • v := by
  set e : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1) with he
  set d := M.det with hd
  set R : ℝ := 1 + |e| + |d| with hR
  have hf : ContinuousOn (fun r : ℝ => r ^ 3 + e * r - d) (Set.Icc (-R) R) := by fun_prop
  have he1 := abs_nonneg e
  have hd1 := abs_nonneg d
  have hR1 : 1 ≤ R := by linarith
  have hR3 : |e| * R + |d| ≤ R ^ 3 := by
    have h1 : R * R * 1 ≤ R * R * R := mul_le_mul_of_nonneg_left hR1 (by positivity)
    have h2 : |d| * 1 ≤ |d| * R := mul_le_mul_of_nonneg_left hR1 hd1
    have h3 : R * R = R + |e| * R + |d| * R := by rw [hR]; ring
    nlinarith
  have h1 : -(|e| * R) ≤ e * R := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le e) (by linarith)
  have h2 : e * R ≤ |e| * R := mul_le_mul_of_nonneg_right (le_abs_self e) (by linarith)
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith) hf
    (show (0 : ℝ) ∈ Set.Icc _ _ from
      ⟨by nlinarith [le_abs_self d, neg_abs_le d], by nlinarith [le_abs_self d, neg_abs_le d]⟩)
  have h3 : (M - r • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
    simp only at hr
    rw [hd, det_fin_three] at hr
    rw [det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul, Fin.isValue,
      ite_true, mul_one, Fin.reduceEq, ite_false, mul_zero, sub_zero]
    linear_combination -hr + r ^ 2 * htr
  obtain ⟨v, hv, h4⟩ := exists_mulVec_eq_zero_iff.2 h3
  refine ⟨v, hv, r, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h4
  exact h4

/-- One chunk: a bounded group whose generator has trace zero, in the form
`det(Xu, v, w) + det(u, Xv, w) + det(u, v, Xw) = 0`, is a fixed conjugate of a rotation about the
third axis. -/
lemma exists_conj_rot3 {X : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hb : BoundedMap fun t => exp (t • X))
    (h : ∀ u v w, det3 (X u) v w + det3 u (X v) w + det3 u v (X w) = 0) :
    ∃ (P : GL (Fin 3) ℝ) (ϑ : ℝ), ∀ t u,
      exp (t • X) u = P.1 *ᵥ (rot3 (ϑ * t) *ᵥ (P⁻¹.1 *ᵥ u)) := by
  by_cases h0 : X = 0
  · refine ⟨1, 0, fun t u => ?_⟩
    simp [h0, rot3_zero]
  set M := LinearMap.toMatrix' (X : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) with hM
  have hXM : ∀ u, X u = M *ᵥ u := fun u => by
    rw [hM, ← toLin'_apply, toLin'_toMatrix']; rfl
  have htr : M 0 0 + M 1 1 + M 2 2 = 0 := by
    have := h (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
    simp only [hXM, mulVec_single_one, det3_eq] at this
    simpa using this
  obtain ⟨n, hn, r, hr⟩ := exists_real_eigenvector htr
  rw [← hXM] at hr
  rw [eigenvalue_eq_zero hb hn hr, zero_smul] at hr
  have hdet : M.det = 0 := by
    refine exists_mulVec_eq_zero_iff.1 ⟨n, hn, ?_⟩
    rw [← hXM, hr]
  -- the Cayley-Hamilton equation
  set e : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1) with he
  have hCH : ∀ u, X (X (X u)) = -e • X u := by
    intro u
    rw [det_fin_three] at hdet
    simp only [hXM]
    ext i
    fin_cases i <;>
      simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, he,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · linear_combination (M 0 0 * M 0 0 * u 0 + M 0 0 * M 0 1 * u 1 + M 0 0 * M 0 2 * u 2 +
        M 0 1 * M 1 0 * u 0 + M 0 1 * M 1 1 * u 1 + M 0 1 * M 1 2 * u 2 +
        M 0 2 * M 2 0 * u 0 + M 0 2 * M 2 1 * u 1 + M 0 2 * M 2 2 * u 2) * htr +
        u 0 * hdet
    · linear_combination (M 1 0 * M 0 0 * u 0 + M 1 0 * M 0 1 * u 1 + M 1 0 * M 0 2 * u 2 +
        M 1 1 * M 1 0 * u 0 + M 1 1 * M 1 1 * u 1 + M 1 1 * M 1 2 * u 2 +
        M 1 2 * M 2 0 * u 0 + M 1 2 * M 2 1 * u 1 + M 1 2 * M 2 2 * u 2) * htr +
        u 1 * hdet
    · linear_combination (M 2 0 * M 0 0 * u 0 + M 2 0 * M 0 1 * u 1 + M 2 0 * M 0 2 * u 2 +
        M 2 1 * M 1 0 * u 0 + M 2 1 * M 1 1 * u 1 + M 2 1 * M 1 2 * u 2 +
        M 2 2 * M 2 0 * u 0 + M 2 2 * M 2 1 * u 1 + M 2 2 * M 2 2 * u 2) * htr +
        u 2 * hdet
  obtain ⟨v, hv⟩ : ∃ v, X v ≠ 0 := by
    by_contra hv
    push Not at hv
    exact h0 (ContinuousLinearMap.ext hv)
  rcases lt_trichotomy e 0 with he0 | he0 | he0
  · -- a nonzero real eigenvalue
    exfalso
    have hs : 0 < √(-e) := Real.sqrt_pos.2 (by linarith)
    have hs2 : √(-e) * √(-e) = -e := Real.mul_self_sqrt (by linarith)
    set s := √(-e)
    have h1 : X (X (X v) + s • X v) = s • (X (X v) + s • X v) := by
      rw [map_add, map_smul, hCH, ← hs2]; module
    by_cases h2 : X (X v) + s • X v = 0
    · have h3 : X (X v) = (-s) • X v := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
      have := eigenvalue_eq_zero hb hv h3
      linarith
    · have := eigenvalue_eq_zero hb h2 h1
      linarith
  · exfalso
    have h1 : X (X (X v)) = 0 := by rw [hCH, he0, neg_zero, zero_smul]
    exact hv (apply_eq_zero_of_sq hb (apply_eq_zero_of_sq hb h1))
  · have hs : 0 < √e := Real.sqrt_pos.2 he0
    have hs2 : √e * √e = e := Real.mul_self_sqrt he0.le
    set s := √e
    have ha : X (X v) ≠ 0 := fun ha => hv (apply_eq_zero_of_sq hb ha)
    obtain ⟨P, hP⟩ := exists_conj (X := X) (a := X (X v)) (b := s⁻¹ • X (X (X v))) (n := n)
      hs.ne' ha hn (by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul])
      (by rw [map_smul, hCH (X v), smul_smul, ← hs2]; congr 1; field_simp) hr
    exact ⟨P, s, hP⟩

/-! ### Proposition 3.3(a) -/

variable {m : ℕ}

lemma rotGroup_bounded (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) : BoundedMap (rotGroup P ϑ) :=
  conjGroup_bounded _ _ _ _ _ fun _ _ => abs_rot3_le _

lemma rotGroup_stab (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) (t : ℝ) :
    (rotGroup P ϑ t, rotGroup P ϑ t, rotGroup P ϑ t) ∈ Stab (detForm m) := by
  intro x y z
  simp only [chunkSum_apply, det3T_apply, rotGroup_apply, det3_mulVec, det_rot3, one_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, one_mul]

/-- **Proposition 3.3(a)**. Continuous position maps `A`, `B`, `C` for the determinant are relative
and bounded if and only if all three are the same map, and this map preserves every chunk and is on
the chunk `c` a fixed conjugate `P_c diag(R_{ϑ_c t}, 1) P_c⁻¹` of a rotation. -/
theorem det_bounded_iff (A B C : OnePar (Chunked m 3)) :
    (IsRelative (detForm m) A B C ∧ BoundedMap A ∧ BoundedMap B ∧ BoundedMap C) ↔
      ∃ (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ),
        A = rotGroup P ϑ ∧ B = rotGroup P ϑ ∧ C = rotGroup P ϑ := by
  constructor
  · rintro ⟨hr, hA, hB, hC⟩
    obtain ⟨hABC, X, hX, hX', hAX⟩ := bounded_relative isCrossForm_det3 A B C hr hA hB hC
    choose P ϑ hP using fun c => exists_conj_rot3 (hX c) (hX' c)
    have hA' : A = rotGroup P ϑ := by
      ext1 t; ext1 x; funext c
      rw [hAX, hP, rotGroup_apply]
    refine ⟨P, ϑ, hA', ?_, ?_⟩
    · ext1 t; rw [(hABC t).1, hA']
    · ext1 t; rw [(hABC t).2, hA']
  · rintro ⟨P, ϑ, rfl, rfl, rfl⟩
    exact ⟨(relative_iff_stab _ _ _ _).2 (rotGroup_stab P ϑ), rotGroup_bounded P ϑ,
      rotGroup_bounded P ϑ, rotGroup_bounded P ϑ⟩

/-- **Proposition 3.3(a)**, the blind axis: a bounded relative map leaves an axis `n_c ≠ 0` of
every chunk fixed at all positions. -/
theorem det_blind_axis (A B C : OnePar (Chunked m 3)) (hr : IsRelative (detForm m) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) (c : Fin m) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ t, A t (single c n) = single c n := by
  obtain ⟨P, ϑ, rfl, -, -⟩ := (det_bounded_iff A B C).1 ⟨hr, hA, hB, hC⟩
  refine ⟨(P c).1 *ᵥ Pi.single 2 1, fun h => ?_, fun t => ?_⟩
  · have h1 := congrArg ((P c)⁻¹.1 *ᵥ ·) h
    simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      mulVec_zero] at h1
    simpa using congrFun h1 2
  · funext d
    rw [rotGroup_apply]
    by_cases hd : d = c
    · subst hd
      rw [single_same, mulVec_mulVec (Pi.single 2 1), ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mulVec, rot3_mulVec]
      congr 1
      ext i; fin_cases i <;> simp
    · rw [single_ne hd]; simp

/-- The matrix `P = diag(2, 1, 1)` of the paper's example. -/
noncomputable def stretch : GL (Fin 3) ℝ where
  val := diagonal ![2, 1, 1]
  inv := diagonal ![1 / 2, 1, 1]
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp

/-- **Proposition 3.3(a)**, "need not be orthogonal in the original Euclidean coordinates". With
`P = diag(2, 1, 1)` and `ϑ = 1` the bounded relative map `A_t = P diag(R_t, 1) P⁻¹` satisfies
`A_{π/2}ᵀ A_{π/2} = diag(1/4, 4, 1)`, so it is not orthogonal. -/
theorem bounded_not_orthogonal :
    IsRelative (detForm 1) (rotGroup (fun _ => stretch) fun _ => 1)
        (rotGroup (fun _ => stretch) fun _ => 1) (rotGroup (fun _ => stretch) fun _ => 1) ∧
      BoundedMap (rotGroup (fun _ : Fin 1 => stretch) fun _ => 1) ∧
      ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ x, rotGroup (fun _ : Fin 1 => stretch) (fun _ => 1) (Real.pi / 2) x 0 = M *ᵥ x 0) ∧
        Mᵀ * M = diagonal ![1 / 4, 4, 1] ∧ M ∉ orthogonalGroup (Fin 3) ℝ := by
  have hM : stretch.1 * (rot3 (Real.pi / 2) * stretch⁻¹.1) =
      !![0, -2, 0; 1 / 2, 0, 0; 0, 0, 1] := by
    have e1 : stretch.1 = !![2, 0, 0; 0, 1, 0; 0, 0, 1] := by
      change diagonal ![2, 1, 1] = _
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have e2 : stretch⁻¹.1 = !![1 / 2, 0, 0; 0, 1, 0; 0, 0, 1] := by
      change diagonal ![1 / 2, 1, 1] = _
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [e1, e2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot3, mul_apply, Fin.sum_univ_three]
  have h : (!![0, -2, 0; 1 / 2, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      !![0, -2, 0; 1 / 2, 0, 0; 0, 0, 1] = diagonal ![1 / 4, 4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_three]
  refine ⟨(relative_iff_stab _ _ _ _).2 (rotGroup_stab _ _), rotGroup_bounded _ _,
    !![0, -2, 0; 1 / 2, 0, 0; 0, 0, 1], fun x => ?_, h, fun h' => ?_⟩
  · rw [rotGroup_apply, mulVec_mulVec, mulVec_mulVec, one_mul, mul_assoc, hM]
  · have h1 : (!![0, -2, 0; 1 / 2, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        !![0, -2, 0; 1 / 2, 0, 0; 0, 0, 1] = 1 :=
      (mem_orthogonalGroup_iff' _ _).1 h'
    rw [h] at h1
    have := congrFun (congrFun h1 1) 1
    norm_num at this

end RotationsNotOrientation
