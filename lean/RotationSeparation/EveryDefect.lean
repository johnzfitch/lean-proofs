/-
"How many points can a rotation separate?", Lemma 10.3 (Trace at a fixed overlap) and
Proposition 10.2 (Two points at every defect) for `K = ℂ, ℍ, 𝕆`. The trace bound comes from
`TwoPoints.lean` for `ℂ` and `ℍ` and from `OctonionTrace.lean` for `𝕆`.
-/
import RotationSeparation.OctonionTrace
import RotationSeparation.TwoPoints

namespace RotationSeparation

open Finset

variable {K : Alg}

lemma ip_comm (x y : M3O) : ip x y = ip y x := by rw [ip, ip, jmul_comm]

/-- `⟨x̂, ŷ⟩ = (3/2) (⟨p, q⟩ - 1/3)` for the trace-free parts of two points `p`, `q`. -/
lemma ip_xhat {p q : H3 K} (hp : IsPrimIdem p) (hq : IsPrimIdem q) :
    ip (xhat p).1 (xhat q).1 = 3 / 2 * (ip p.1 q.1 - 1 / 3) := by
  have hs : √(3 / 2 : ℝ) * √(3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
  have h1 := hp.normSq_entry.2.1
  have h2 := hq.normSq_entry.2.1
  have h3 : ∀ w, (co w (xhat p).1 * (starRingEnd ℂ) (co w (xhat q).1)).re =
      3 / 2 * (co w p.1 * (starRingEnd ℂ) (co w q.1)).re := fun w => by
    rw [co_xhat, co_xhat]
    generalize √(3 / 2 : ℝ) = s at hs
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    linear_combination ((co w p.1).re * (co w q.1).re + (co w p.1).im * (co w q.1).im) * hs
  rw [ip_eq (xhat p).2.1 (xhat q).2.1, ip_eq p.2.1 q.2.1, sum_congr rfl fun w _ => h3 w, ← mul_sum,
    sum_congr rfl fun i _ => by rw [dg_xhat, dg_xhat]]
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  have h4 : dg p.1 2 = 1 - dg p.1 0 - dg p.1 1 := by linarith
  have h5 : dg q.1 2 = 1 - dg q.1 0 - dg q.1 1 := by linarith
  rw [h4, h5]
  linear_combination ((dg p.1 0 - 1 / 3) * (dg q.1 0 - 1 / 3) +
    (dg p.1 1 - 1 / 3) * (dg q.1 1 - 1 / 3) +
    (1 - dg p.1 0 - dg p.1 1 - 1 / 3) * (1 - dg q.1 0 - dg q.1 1 - 1 / 3)) * hs

lemma gramJ_two (g : AutJ K) {x : H3 K} (hx : IsUnitV x) :
    gramJ 2 g x = !![1, ip x.1 (g x).1; ip x.1 (g x).1, 1] := by
  have h0 : ∀ y : H3 K, (g ^ 0) y = y := fun _ => rfl
  have h1 : (g ^ 1) x = g x := by rw [pow_one]
  ext i j
  rw [gramJ, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · exact hx.2
  · change ip ((g ^ 0) x).1 ((g ^ 1) x).1 = _
    rw [h1]; rfl
  · change ip ((g ^ 1) x).1 ((g ^ 0) x).1 = _
    rw [h1, ip_comm]; rfl
  · change ip ((g ^ 1) x).1 ((g ^ 1) x).1 = _
    rw [h1]; exact (hx.map g).2

/-- **Lemma 10.3 (Trace at a fixed overlap)**, first half: if `g` is a rotation, `p` a primitive
idempotent and `c = ⟨p, g p⟩^{1/2}`, then `0 ≤ c ≤ 1` and `tr(g|_V) ≤ d - 2 + 2 d c + 4 c²`. (The
first inequality holds because `c` is a square root; that `⟨p, g p⟩ ≥ 0`, so that the root is the
right one, is the first conclusion.) -/
theorem trace_at_overlap {g : AutJ K} (hg : IsRot g) {p : H3 K} (hp : IsPrimIdem p) :
    0 ≤ ip p.1 (g p).1 ∧ √(ip p.1 (g p).1) ≤ 1 ∧
      LinearMap.trace ℝ (VJ K) (onV g) ≤
        K.d - 2 + 2 * K.d * √(ip p.1 (g p).1) + 4 * √(ip p.1 (g p).1) ^ 2 := by
  by_cases hK : K = .O
  · subst hK; exact trace_at_overlap_O g hp
  · exact trace_at_overlap_CH hK hg hp

/-- **Lemma 10.3 (Trace at a fixed overlap)**, second half: with `c = ⟨p, g p⟩^{1/2}` and
`φ = arccos c`, `tr(g|_V) ≤ d - 2 + 2 d c + 4 c² = tr(r_φ|_V)`, so that `Δ(g) ≥ Δ_φ`. -/
theorem defect_at_overlap {g : AutJ K} (hg : IsRot g) {p : H3 K} (hp : IsPrimIdem p)
    {c φ : ℝ} (hc : c = √(ip p.1 (g p).1)) (hφ : φ = Real.arccos c) :
    LinearMap.trace ℝ (VJ K) (onV g) ≤ K.d - 2 + 2 * K.d * c + 4 * c ^ 2 ∧
      K.d - 2 + 2 * K.d * c + 4 * c ^ 2 = LinearMap.trace ℝ (VJ K) (onV (refRot K φ)) ∧
      Dref K.d φ ≤ defectJ g := by
  obtain ⟨-, h1, h2⟩ := trace_at_overlap hg hp
  rw [← hc] at h1 h2
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.sqrt_nonneg _
  have hcφ : Real.cos φ = c := by rw [hφ, Real.cos_arccos (by linarith) h1]
  have h3 : K.d - 2 + 2 * K.d * c + 4 * c ^ 2 =
      LinearMap.trace ℝ (VJ K) (onV (refRot K φ)) := by
    rw [trace_refRot, Real.cos_two_mul, hcφ]; ring
  refine ⟨h2, h3, ?_⟩
  rw [← defectJ_refRot, defectJ, defectJ, ← h3]
  have hn := n_pos K
  gcongr

/-- Proposition 10.2, the upper bound for one rotation and one point. -/
lemma lamJ_two_le {g : AutJ K} (hg : IsRot g) {p : H3 K} (hp : IsPrimIdem p) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (hd : defectJ g ≤ Dref K.d φ) :
    lamJ 2 g (xhat p) ≤ min 1 (3 / 2 * Real.sin φ ^ 2) := by
  have hpi := Real.pi_pos
  obtain ⟨h0, h1, -⟩ := trace_at_overlap hg hp
  set c := √(ip p.1 (g p).1) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : ip p.1 (g p).1 = c ^ 2 := (Real.sq_sqrt h0).symm
  have hcφ : Real.cos φ ≤ c := by
    set ψ := Real.arccos c with hψ
    have hcψ : Real.cos ψ = c := Real.cos_arccos (by linarith) h1
    have hψI : ψ ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 hc0⟩
    have h3 : Dref K.d ψ ≤ defectJ g := (defect_at_overlap hg hp hc hψ).2.2
    have h4 := ((strictMonoOn_Dref K.d).le_iff_le hψI hφ).1 (h3.trans hd)
    rw [← hcψ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hψI.1 (by linarith [hφ.2]) h4
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
  rw [lamJ, lamMin_two (gramJ_two g (isUnitV_xhat hp)), xhat_map, ip_xhat hp (hp.map g), hc2]
  refine le_min (by linarith [abs_nonneg (3 / 2 * (c ^ 2 - 1 / 3))]) ?_
  have h5 := le_abs_self (3 / 2 * (c ^ 2 - 1 / 3))
  have h6 : Real.cos φ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hcos hcφ 2
  rw [Real.sin_sq]; linarith

/-- The angle with `cos φ = 1/√3`. -/
noncomputable def phiTwo : ℝ := Real.arccos (1 / √3)

lemma phiTwo_spec : phiTwo ∈ Set.Icc 0 (Real.pi / 2) ∧ Real.cos phiTwo = 1 / √3 ∧
    Real.cos phiTwo ^ 2 = 1 / 3 := by
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h0 : (0 : ℝ) ≤ 1 / √3 := by positivity
  have h1 : 1 / √3 ≤ 1 := (div_le_one (by positivity)).2 h3
  have hc : Real.cos phiTwo = 1 / √3 := Real.cos_arccos (by linarith) h1
  refine ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 h0⟩, hc, ?_⟩
  rw [hc, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The Gram matrix of the two points of the extremal pair at the defect `Δ_φ`. -/
lemma toep_pair_two (φ : ℝ) : toep 2 (nu (massPair (3 / 4)) (tref φ)) =
    !![1, 3 / 2 * Real.cos φ ^ 2 - 1 / 2; 3 / 2 * Real.cos φ ^ 2 - 1 / 2, 1] := by
  have hw : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h : 1 - 3 / 4 + 3 / 4 * Real.cos (2 * φ) = 3 / 2 * Real.cos φ ^ 2 - 1 / 2 := by
    rw [Real.cos_two_mul]; ring
  ext i j
  rw [toep_pair hw]
  rw [← h]
  fin_cases i <;> fin_cases j <;> simp

/-- Proposition 10.2, the lower bound; it holds for all three algebras. -/
theorem le_two_points (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    min 1 (3 / 2 * Real.sin φ ^ 2) ≤ LamJ K 2 (Dref K.d φ) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, -, h2⟩ := phiTwo_spec
  have hS := idemMass_isIdemMass K
  have key : ∀ ψ ∈ Set.Icc 0 (Real.pi / 2), ψ ≤ φ → 1 / 3 ≤ Real.cos ψ ^ 2 →
      3 / 2 * Real.sin ψ ^ 2 ≤ LamJ K 2 (Dref K.d φ) := by
    intro ψ hψ hle hc
    rw [LamJ_eq]
    refine le_trans (le_of_eq ?_) (hS.toMassSet.le_LamS (by norm_num) (tref_mem K ψ)
      (hS.pair (3 / 4) ⟨by norm_num, le_rfl⟩) ?_)
    · rw [lamMin_two (toep_pair_two ψ), abs_of_nonneg (by linarith), Real.sin_sq]; ring
    · rw [defT_tref]; exact (strictMonoOn_Dref K.d).monotoneOn hψ hφ hle
  rcases le_total φ phiTwo with h | h
  · refine (min_le_right _ _).trans (key φ hφ le_rfl ?_)
    rw [← h2]
    exact pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h1.1], h1.2⟩)
      (Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 (by linarith [h1.2]) h) 2
  · refine (min_le_left _ _).trans (le_trans (le_of_eq ?_) (key phiTwo h1 h h2.ge))
    rw [Real.sin_sq, h2]; norm_num

/-- **Proposition 10.2 (Two points at every defect)**: `Λ_2(L) = min {1, (3/2) sin² φ_L}` for
`L = Δ_φ`, `0 ≤ φ ≤ π/2`. -/
theorem two_points (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamJ K 2 (Dref K.d φ) = min 1 (3 / 2 * Real.sin φ ^ 2) := by
  refine le_antisymm (csSup_le ?_ ?_) (le_two_points K hφ)
  · obtain ⟨p, hp, -⟩ := massStar_mem K
    exact ⟨_, torAut K 0, p, isRot_torAut (zero_mem_torus K), hp,
      by rw [defectJ_torAut, defT_zero]; exact Dref_nonneg _ _, rfl⟩
  · rintro _ ⟨g, p, hg, hp, hd, rfl⟩
    exact lamJ_two_le hg hp hφ hd

/-- Proposition 10.2: `min {1, (3/2) sin² φ} = min {1, (3/4) B_2}`. -/
theorem two_points_B (φ : ℝ) :
    min 1 (3 / 2 * Real.sin φ ^ 2) = min 1 (3 / 4 * B 1 φ) := by
  rw [B_one]; congr 1; ring

/-- `L_2 = (2 d (1 - 1/√3) + 8/3) / (3 d + 2)`. -/
noncomputable def Ltwo (d : ℕ) : ℝ := (2 * d * (1 - 1 / √3) + 8 / 3) / (3 * d + 2)

lemma Dref_phiTwo (d : ℕ) : Dref d phiTwo = Ltwo d := by
  obtain ⟨-, h1, h2⟩ := phiTwo_spec
  rw [Dref, Ltwo, Real.cos_two_mul, h2, h1]; congr 1; ring

/-- Proposition 10.2: the minimum is `(3/2) sin² φ_L` exactly when `L ≤ L_2`. -/
theorem two_points_min_iff (d : ℕ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    min 1 (3 / 2 * Real.sin φ ^ 2) = 3 / 2 * Real.sin φ ^ 2 ↔ Dref d φ ≤ Ltwo d := by
  have hpi := Real.pi_pos
  obtain ⟨h1, -, h2⟩ := phiTwo_spec
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
  have hc2 : 0 ≤ Real.cos phiTwo := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h1.1], h1.2⟩
  rw [min_eq_right_iff, ← Dref_phiTwo, (strictMonoOn_Dref d).le_iff_le hφ h1,
    ← Real.strictAntiOn_cos.le_iff_ge ⟨h1.1, by linarith [h1.2]⟩ ⟨hφ.1, by linarith [hφ.2]⟩,
    ← pow_le_pow_iff_left₀ hc2 hc two_ne_zero, h2, Real.sin_sq]
  constructor <;> intro h <;> linarith

/-- If `x̂` and `g x̂` are orthonormal, `Δ(g) ≥ L_2`. -/
lemma Ltwo_le {g : AutJ K} (hg : IsRot g) {p : H3 K} (hp : IsPrimIdem p)
    (hG : gramJ 2 g (xhat p) = 1) : Ltwo K.d ≤ defectJ g := by
  have h1 := congrFun (congrFun (gramJ_two g (isUnitV_xhat hp)) 0) 1
  rw [hG, xhat_map, ip_xhat hp (hp.map g)] at h1
  have h2 : ip p.1 (g p).1 = 1 / 3 := by
    have h3 : (0 : ℝ) = 3 / 2 * (ip p.1 (g p).1 - 1 / 3) := by simpa using h1
    linarith
  have h4 : √(ip p.1 (g p).1) = 1 / √3 := by
    rw [h2, Real.sqrt_div' _ (by norm_num), Real.sqrt_one]
  rw [← Dref_phiTwo]
  exact (defect_at_overlap hg hp h4.symm rfl).2.2

/-- Proposition 10.2: `L_2` is the least defect at which two points of `H₃(K)` can be
orthonormal. -/
theorem least_defect_two (K : Alg) : IsLeast {L | ∃ g : AutJ K, ∃ p : H3 K, IsRot g ∧
    IsPrimIdem p ∧ defectJ g = L ∧ gramJ 2 g (xhat p) = 1} (Ltwo K.d) := by
  obtain ⟨h1, -, h2⟩ := phiTwo_spec
  constructor
  · obtain ⟨p, hp, hm⟩ := massPair_mem K (w := 3 / 4) ⟨by norm_num, le_rfl⟩
    refine ⟨torAut K (tref phiTwo), p, isRot_torAut (tref_mem K _), hp, ?_, ?_⟩
    · rw [defectJ_torAut, defT_tref, Dref_phiTwo]
    · rw [gramJ_torAut 2 _ (isUnitV_xhat hp), ← hm, toep_pair_two, h2]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rintro _ ⟨g, p, hg, hp, rfl, hG⟩
    exact Ltwo_le hg hp hG

/-- Proposition 10.2: the values `L_2 = (5 - √3)/6`, `(16 - 4√3)/21`, `(28 - 8√3)/39` for `ℂ`, `ℍ`,
`𝕆`, and their decimals `0.5447`, `0.4320`, `0.3627`. -/
theorem Ltwo_values : Ltwo 2 = (5 - √3) / 6 ∧ Ltwo 4 = (16 - 4 * √3) / 21 ∧
    Ltwo 8 = (28 - 8 * √3) / 39 ∧ |Ltwo 2 - 0.5447| < 0.00005 ∧ |Ltwo 4 - 0.4320| < 0.00005 ∧
    |Ltwo 8 - 0.3627| < 0.00005 := by
  have h3 : 1 / √3 = √3 / 3 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, Real.mul_self_sqrt (by norm_num)]
  have e2 : Ltwo 2 = (5 - √3) / 6 := by rw [Ltwo, h3]; push_cast; ring
  have e4 : Ltwo 4 = (16 - 4 * √3) / 21 := by rw [Ltwo, h3]; push_cast; ring
  have e8 : Ltwo 8 = (28 - 8 * √3) / 39 := by rw [Ltwo, h3]; push_cast; ring
  have l1 : (1.73205 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have l2 : √3 < (1.73206 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨e2, e4, e8, ?_, ?_, ?_⟩
  · rw [e2, abs_lt]; constructor <;> linarith
  · rw [e4, abs_lt]; constructor <;> linarith
  · rw [e8, abs_lt]; constructor <;> linarith

end RotationSeparation
