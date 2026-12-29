/-
"How many points can a rotation separate?", Lemma 8.5 (Constructions) with the matrices `p_w` and
`p_⋆` of the paper under the reference rotation `r_φ : x ↦ R x Rᵀ`, for `K = ℂ, ℍ, 𝕆`, and
Example 2.3.

The spectral measure `ν` of a point is determined by the inner products of the points of its orbit,
`⟨x̂, gʳ x̂⟩ = ν̂(r)`; they are computed from the entries of `R p Rᵀ`.
-/
import RotationSeparation.EveryDefect
import RotationSeparation.Reference
import RotationSeparation.SixPoints

namespace RotationSeparation

open Finset Oct MeasureTheory

variable {K : Alg}

/-! ### The inner product of two literal matrices -/

lemma ip_lit (d d' : Fin 3 → ℝ) (o o' : Fin 3 → Oct) :
    ip (lit d o) (lit d' o') = ∑ i, d i * d' i + 2 * ∑ k, inn (o k) (o' k) := by
  rw [ip, jmul, tr_smul, tr_add, tr_mul_lit, tr_mul_lit]
  have h1 : ∑ i, d' i * d i = ∑ i, d i * d' i := sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ k, inn (o' k) (o k) = ∑ k, inn (o k) (o' k) := sum_congr rfl fun k _ => inn_comm _ _
  rw [h1, h2]; ring

lemma inn_add_right (a b c : Oct) : inn a (b + c) = inn a b + inn a c := by
  rw [inn, inn, inn, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [cpt_add, map_add, mul_add, Complex.add_re]

lemma inn_smul_right (r : ℝ) (a b : Oct) : inn a (r • b) = r * inn a b := by
  rw [inn, inn, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [cpt_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

lemma inn_smul_left (r : ℝ) (a b : Oct) : inn (r • a) b = r * inn a b := by
  rw [inn_comm, inn_smul_right, inn_comm]

lemma inn_sub_right (a b c : Oct) : inn a (b - c) = inn a b - inn a c := by
  rw [show b - c = b + (-1 : ℝ) • c by rw [neg_one_smul]; abel, inn_add_right, inn_smul_right]; ring

lemma inn_ofR (a : Oct) (r : ℝ) : inn a (ofR r) = r * a.re := by
  rw [← re_mul_star, star_ofR, mul_ofR, re_smul_oct]

lemma re_ofR (r : ℝ) : (ofR r).re = r := rfl

lemma normSq_ofR_third : normSq (ofR (1 / 3)) = 1 / 9 := by
  rw [← inn_self, inn_ofR, re_ofR]; norm_num

lemma inn_star (a : Oct) : inn a (star a) = 2 * a.re ^ 2 - normSq a := by
  rw [← re_mul_star, star_star, Oct.normSq]
  simp only [Oct.re_def, fst_mul, Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.normSq_def']
  ring

/-- `r_φ` on a matrix whose only entry outside the diagonal is `z` at `(1,2)`. -/
lemma ip_refRot (φ : ℝ) (x : H3 K) (d : Fin 3 → ℝ) (o : Fin 3 → Oct) (hx : x.1 = lit d o) :
    ip x.1 (refRot K φ x).1 = Real.cos φ ^ 2 * (d 0 ^ 2 + d 1 ^ 2) +
      2 * Real.sin φ ^ 2 * (d 0 * d 1) + d 2 ^ 2 +
      2 * (Real.cos φ * (normSq (o 0) + normSq (o 1)) +
        Real.sin φ * (inn (o 0) (star (o 1)) - inn (o 1) (star (o 0)))) +
      2 * (Real.cos φ ^ 2 * normSq (o 2) - Real.sin φ ^ 2 * (2 * (o 2).re ^ 2 - normSq (o 2))) := by
  have hy := lit_eq (refRot K φ x).2.1
  obtain ⟨g0, g1, g2⟩ := dg_refRot φ x
  obtain ⟨-, -, -, k4, -, k6, -, -, k9⟩ := rotR_Rmat φ x.1
  have hco : (co (2, 0) x.1).re = (o 2).re := by rw [hx]; rfl
  have hd : dg x.1 = d := by rw [hx, dg_lit]
  have e12 : x.1 1 2 = o 0 := by rw [hx]; rfl
  have e20 : x.1 2 0 = o 1 := by rw [hx]; rfl
  have e01 : x.1 0 1 = o 2 := by rw [hx]; rfl
  rw [hco, hd] at g0 g1
  rw [hd] at g2
  rw [herm_entry x 0 2, e12, e20] at k6
  rw [herm_entry x 2 1, e12, e20] at k9
  rw [herm_entry x 1 0, herm_diag x 0, herm_diag x 1, hd, e01] at k4
  have f0 : (refRot K φ x).1 (0 + 1) (0 + 2) = _ := k6
  have f1 : (refRot K φ x).1 (1 + 1) (1 + 2) = _ := k9
  have f2 : (refRot K φ x).1 (2 + 1) (2 + 2) = _ := k4
  refine (congrArg₂ ip hx hy.symm).trans ((ip_lit _ _ _ _).trans ?_)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, f0, f1, f2, g0, g1, g2]
  simp only [inn_add_right, inn_sub_right, inn_smul_right, inn_ofR, inn_self, inn_star]
  ring

/-! ### Lemma 8.5 -/

/-- The entry `z = √(w/3) + i √(1/4 - w/3)` for an imaginary unit `i` of `K`. -/
noncomputable def zW (w : ℝ) (i : Oct) : Oct := √(w / 3) • 1 + √(1 / 4 - w / 3) • i

/-- The matrix `p_w` of Lemma 8.5, with the rows `(1/2, z, 0)`, `(z̄, 1/2, 0)`, `(0, 0, 0)`. -/
noncomputable def matW (w : ℝ) (i : Oct) : M3O :=
  !![ofR (1 / 2), zW w i, 0; star (zW w i), ofR (1 / 2), 0; 0, 0, 0]

lemma matW_lit (w : ℝ) (i : Oct) : matW w i = lit ![1 / 2, 1 / 2, 0] ![0, 0, zW w i] := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [matW, lit, ofR_zero]

lemma lit_mem {d : Fin 3 → ℝ} {o : Fin 3 → Oct} (h : ∀ k, o k ∈ K.sub) : lit d o ∈ H3 K := by
  refine ⟨lit_herm d o, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact ofR_mem K _
  · exact h 2
  · exact K.star_mem (h 1)
  · exact K.star_mem (h 2)
  · exact ofR_mem K _
  · exact h 0
  · exact h 1
  · exact K.star_mem (h 0)
  · exact ofR_mem K _

/-- `p_w` as an element of `H₃(K)`. -/
noncomputable def pW (K : Alg) (w : ℝ) (i : Oct) (hi : i ∈ K.sub) : H3 K :=
  ⟨matW w i, by
    rw [matW_lit]
    refine lit_mem fun k => ?_
    fin_cases k
    · exact K.sub.zero_mem
    · exact K.sub.zero_mem
    · exact K.sub.add_mem (K.sub.smul_mem _ K.one_mem) (K.sub.smul_mem _ hi)⟩

/-- `p_⋆ = (1/3) (all ones)` as an element of `H₃(K)`. -/
noncomputable def pStar (K : Alg) : H3 K :=
  ⟨realM !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3], by
    have h : realM !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3] =
        lit (fun _ => 1 / 3) fun _ => ofR (1 / 3) := by
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp [realM, lit, star_ofR]
    rw [h]; exact lit_mem fun _ => ofR_mem K _⟩

lemma pStar_lit (K : Alg) :
    (pStar K).1 = lit (fun _ => 1 / 3) fun _ => ofR (1 / 3) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [pStar, realM, lit, star_ofR]

lemma re_zW {w : ℝ} {i : Oct} (h0 : i.re = 0) : (zW w i).re = √(w / 3) := by
  rw [zW, re_add, re_smul_oct, re_smul_oct, h0]
  have : (1 : Oct).re = 1 := rfl
  rw [this]; ring

lemma normSq_zW {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (3 / 4)) {i : Oct} (h0 : i.re = 0)
    (h1 : normSq i = 1) : normSq (zW w i) = 1 / 4 := by
  have a1 : √(w / 3) * √(w / 3) = w / 3 := Real.mul_self_sqrt (by linarith [hw.1])
  have a2 : √(1 / 4 - w / 3) * √(1 / 4 - w / 3) = 1 / 4 - w / 3 :=
    Real.mul_self_sqrt (by linarith [hw.2])
  have e1 : (1 : Oct) = ofR 1 := by ext1 <;> simp
  have e2 : inn (ofR 1) i = 0 := by rw [inn_comm, inn_ofR, h0, mul_zero]
  have e3 : inn (ofR 1) (ofR 1) = 1 := by rw [inn_ofR]; simp
  have e4 : ∀ a b c : Oct, inn (a + b) c = inn a c + inn b c := fun a b c => by
    rw [inn_comm, inn_add_right, inn_comm c a, inn_comm c b]
  rw [← inn_self, zW, e1, inn_add_right, e4, e4]
  have e5 : inn i i = 1 := by rw [inn_self, h1]
  have e6 : inn i (ofR 1) = 0 := by rw [inn_comm, e2]
  simp only [inn_smul_left, inn_smul_right, e2, e3, e5, e6]
  linear_combination a1 + a2

/-- **Lemma 8.5 (Constructions)**, first part: `p_w`, `0 ≤ w ≤ 3/4`, and `p_⋆` are primitive
idempotents of `H₃(K)`, for every imaginary unit `i` of `K`. -/
theorem constructions_idem (K : Alg) : (∀ {w : ℝ}, w ∈ Set.Icc (0 : ℝ) (3 / 4) → ∀ {i : Oct}
    (hi : i ∈ K.sub), i.re = 0 → normSq i = 1 → IsPrimIdem (pW K w i hi)) ∧
    IsPrimIdem (pStar K) := by
  have key : ∀ (p : H3 K) (d : Fin 3 → ℝ) (o : Fin 3 → Oct), p.1 = lit d o →
      lit d o * lit d o = lit d o → ∑ i, d i = 1 → IsPrimIdem p := by
    intro p d o hp h1 h2
    refine ⟨Subtype.ext ?_, ?_⟩
    · change jmul p.1 p.1 = p.1
      rw [jmul_self, hp, h1]
    · rw [trace_eq_one_iff, tr_eq, hp, dg_lit, h2]
  refine ⟨fun {w} hw {i} hi h0 h1 => key _ _ _ (matW_lit w i) ?_ ?_, key _ _ _ (pStar_lit K) ?_ ?_⟩
  · have hn := normSq_zW hw h0 h1
    have hz : normSq (0 : Oct) = 0 := by simp [Oct.normSq]
    rw [sq_lit]
    refine lit_congr (fun k => ?_) fun k => ?_
    · fin_cases k <;> simp [hn, hz] <;> norm_num
    · have e : ((1 / 2 : ℝ) + 1 / 2) = 1 := by norm_num
      fin_cases k
      · simp
      · simp
      · change ((1 / 2 : ℝ) + 1 / 2) • zW w i + star ((0 : Oct) * 0) = zW w i
        rw [e, one_smul, mul_zero, star_zero, add_zero]
  · simp [Fin.sum_univ_three]; norm_num
  · have hn := normSq_ofR_third
    rw [sq_lit]
    refine lit_congr (fun k => by rw [hn]; norm_num) fun k => ?_
    rw [mul_ofR, ofR_smul, ofR_smul, star_ofR, ofR_add]; norm_num
  · simp

/-- The inner products of the points of an orbit of `r_φ`. -/
lemma gramJ_refRot (k : ℕ) (φ : ℝ) (p : H3 K) (hp : IsPrimIdem p) (i j : Fin k) :
    gramJ k (refRot K φ) (xhat p) i j =
      3 / 2 * (ip p.1 (refRot K (((i : ℝ) - j) * φ) p).1 - 1 / 3) := by
  have h : refRot K φ ^ (i : ℕ) = refRot K φ ^ (j : ℕ) * refRot K (((i : ℝ) - j) * φ) := by
    rw [refRot_pow, refRot_pow, ← refRot_add]; congr 1; ring
  rw [gramJ, Matrix.of_apply, ip_comm, h]
  change ip _ ((refRot K φ ^ (j : ℕ)) (refRot K (((i : ℝ) - j) * φ) (xhat p))).1 = _
  rw [AutJ.ip_map, xhat_map, ip_xhat hp (hp.map _)]

/-- The measure of the masses `massPair w` under `exp(φ, -φ, 0)`. -/
lemma nu_massPair (w φ : ℝ) : nu (massPair w) (tref φ) =
    ENNReal.ofReal (1 - w) • Measure.dirac 0 +
    ENNReal.ofReal (w / 2) • (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ))) := by
  rw [nu, sum_massPair_one]
  congr 1
  rw [sum_eq_single (2, 0)]
  · rw [(ang_tref φ).2.2]; simp [massPair]
  · intro v _ hv; simp [massPair, hv]
  · intro h; exact absurd (mem_univ _) h

/-- The measure of the masses `massStar` under `exp(φ, -φ, 0)`:
`(1/3) (δ_φ + δ_{-φ}) + (1/6) (δ_{2φ} + δ_{-2φ})`, the measure of `p_⋆` in Lemma 8.5. -/
lemma nu_massStar (φ : ℝ) : nu massStar (tref φ) =
    ENNReal.ofReal (1 / 3) • (Measure.dirac φ + Measure.dirac (-φ)) +
    ENNReal.ofReal (1 / 6) • (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ))) := by
  have h : massStar = massC fun _ => 1 / 3 := by
    funext w; unfold massStar massC; split <;> norm_num
  have e1 : tref φ 1 = φ := rfl
  have e2 : tref φ 2 = -φ := rfl
  have e3 : tref φ 3 = 0 := rfl
  have h3 : ENNReal.ofReal (1 / 3) = ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h, nu_massC (by norm_num), e1, e2, e3, h3, add_smul]
  have e4 : (3 / 2 * ((1 / 3 : ℝ) ^ 2 + (1 / 3) ^ 2 + (1 / 3) ^ 2) - 1 / 2) = 0 := by norm_num
  have e5 : (3 * (1 / 3 : ℝ) * (1 / 3) / 2) = 1 / 6 := by norm_num
  have e6 : φ - -φ = 2 * φ := by ring
  have e7 : -φ - φ = -(2 * φ) := by ring
  rw [e4, e5, e6, e7, ENNReal.ofReal_zero, zero_smul, zero_add, sub_zero, sub_zero, zero_sub,
    zero_sub, neg_neg, add_comm (Measure.dirac (-φ)) (Measure.dirac φ)]
  abel

/-- **Lemma 8.5 (Constructions)**: under `r_φ` the point `p_w` has the spectral measure
`ν = (1 - w) δ₀ + (w/2) (δ_{2φ} + δ_{-2φ})`: for every `k` the Gram matrix of the first `k` points
is the Toeplitz matrix of `ν`, with the entries `ν̂(i - j)`, `ν̂(r) = 1 - w + w cos (2rφ)`. -/
theorem constructions_pair {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (3 / 4)) {i : Oct} (hi : i ∈ K.sub)
    (h0 : i.re = 0) (h1 : normSq i = 1) (φ : ℝ) (k : ℕ) :
    gramJ k (refRot K φ) (xhat (pW K w i hi)) =
      toep k (ENNReal.ofReal (1 - w) • Measure.dirac 0 + ENNReal.ofReal (w / 2) •
        (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ)))) ∧
    ∀ a b : Fin k, gramJ k (refRot K φ) (xhat (pW K w i hi)) a b =
      1 - w + w * Real.cos (((a : ℝ) - b) * (2 * φ)) := by
  have h : ∀ a b : Fin k, gramJ k (refRot K φ) (xhat (pW K w i hi)) a b =
      1 - w + w * Real.cos (((a : ℝ) - b) * (2 * φ)) := by
    intro a b
    have hz : normSq (0 : Oct) = 0 := by simp [Oct.normSq]
    have hz' : ∀ x : Oct, inn 0 x = 0 := fun x => by simpa using inn_smul_left 0 0 x
    have hs : √(w / 3) ^ 2 = w / 3 := Real.sq_sqrt (by linarith [hw.1])
    rw [gramJ_refRot k φ _ ((constructions_idem K).1 hw hi h0 h1) a b,
      ip_refRot _ _ _ _ (matW_lit w i)]
    simp only [Matrix.cons_val, normSq_zW hw h0 h1, re_zW h0, hz, hz', hs]
    have e : ((a : ℝ) - b) * (2 * φ) = 2 * (((a : ℝ) - b) * φ) := by ring
    rw [e, Real.cos_two_mul']
    linear_combination (3 / 2 - w) * Real.cos_sq_add_sin_sq (((a : ℝ) - b) * φ)
  refine ⟨?_, h⟩
  rw [← nu_massPair]
  ext a b
  rw [h, toep_pair ⟨hw.1, by linarith [hw.2]⟩]

/-- **Lemma 8.5 (Constructions)**: under `r_φ` the point `p_⋆` has the spectral measure
`ν = (1/3) (δ_φ + δ_{-φ}) + (1/6) (δ_{2φ} + δ_{-2φ})`: for every `k` the Gram matrix of the first
`k` points is the Toeplitz matrix of `ν`, with the entries `ν̂(i - j)`,
`ν̂(r) = (2/3) cos (rφ) + (1/3) cos (2rφ)`. -/
theorem constructions_star (K : Alg) (φ : ℝ) (k : ℕ) :
    gramJ k (refRot K φ) (xhat (pStar K)) =
      toep k (ENNReal.ofReal (1 / 3) • (Measure.dirac φ + Measure.dirac (-φ)) +
        ENNReal.ofReal (1 / 6) • (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ)))) ∧
    ∀ a b : Fin k, gramJ k (refRot K φ) (xhat (pStar K)) a b =
      2 / 3 * Real.cos (((a : ℝ) - b) * φ) + 1 / 3 * Real.cos (((a : ℝ) - b) * (2 * φ)) := by
  have h : ∀ a b : Fin k, gramJ k (refRot K φ) (xhat (pStar K)) a b =
      2 / 3 * Real.cos (((a : ℝ) - b) * φ) + 1 / 3 * Real.cos (((a : ℝ) - b) * (2 * φ)) := by
    intro a b
    have hn := normSq_ofR_third
    have hr := re_ofR (1 / 3)
    rw [gramJ_refRot k φ _ (constructions_idem K).2 a b, ip_refRot _ _ _ _ (pStar_lit K)]
    simp only [hn, hr]
    have e : ((a : ℝ) - b) * (2 * φ) = 2 * (((a : ℝ) - b) * φ) := by ring
    rw [e, Real.cos_two_mul']
    linear_combination (1 / 3) * Real.cos_sq_add_sin_sq (((a : ℝ) - b) * φ)
  refine ⟨?_, h⟩
  rw [← nu_massStar]
  ext a b
  rw [h, toep_star]

/-! ### Example 2.3 -/

/-- **Example 2.3**: under `r_φ = exp(φ, -φ, 0)` a primitive idempotent of `H₃(ℂ)` with the
diagonal `(1/2, 1/2, 0)` has `ν = (1/4) δ₀ + (3/8) (δ_{2φ} + δ_{-2φ})`, and its first two points
have the Gram matrix with the entry `ν̂(1) = 1/4 + (3/4) cos 2φ`. -/
theorem example_two_points {p : H3 .C} (hp : IsPrimIdem p) (h0 : dg p.1 0 = 1 / 2)
    (h1 : dg p.1 1 = 1 / 2) (h2 : dg p.1 2 = 0) (φ : ℝ) :
    nu (massV (xhat p)) (tref φ) = ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
      ENNReal.ofReal (3 / 8) • (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ))) ∧
    gramJ 2 (torAut .C (tref φ)) (xhat p) = !![1, 1 / 4 + 3 / 4 * Real.cos (2 * φ);
      1 / 4 + 3 / 4 * Real.cos (2 * φ), 1] := by
  have hm : massV (xhat p) = massPair (3 / 4) := by
    funext v
    obtain ⟨k, s⟩ := v
    rw [massV_xhat]
    have hn := hp.normSq_entry.2.2 k
    rw [normSq_eq_sum, Fin.sum_univ_four] at hn
    have hs : ∀ s : Fin 4, s ≠ 0 → co (k, s) p.1 = 0 := fun s hs =>
      co_eq_zero p.2 fun hm => hs (by
        have h6 : s.val < 1 := mem_planes.1 hm
        exact Fin.ext (by omega))
    have e : ∀ s, cpt s (p.1 (k + 1) (k + 2)) = co (k, s) p.1 := fun _ => rfl
    rw [e, e, e, e, hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)] at hn
    simp only [map_zero, add_zero] at hn
    by_cases h : s = 0
    · subst h
      rw [hn]
      fin_cases k
      · change 3 * (dg p.1 1 * dg p.1 2) = _; rw [h2]; simp [massPair]
      · change 3 * (dg p.1 2 * dg p.1 0) = _; rw [h2]; simp [massPair]
      · change 3 * (dg p.1 0 * dg p.1 1) = _; rw [h0, h1]; simp [massPair]; norm_num
    · rw [hs s h, massPair, ite_eq_right (by simp [h])]; simp
  constructor
  · rw [hm, nu_massPair]; norm_num
  · rw [gramJ_torAut 2 _ (isUnitV_xhat hp), hm]
    ext i j
    rw [toep_pair ⟨by norm_num, by norm_num⟩]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

end RotationSeparation
