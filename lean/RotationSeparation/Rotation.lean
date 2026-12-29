/-
"How many points can a rotation separate?", the torus of `H₃(K)`, `K = ℂ, ℍ, 𝕆`, and the spectral
measure of a point (Definitions 1.1 and 2.1, Lemma 2.2, facts (F1)–(F3) of Section 8.1).

The torus element `exp(t)`, `t = (t₀, t₁, t₂, t₃)`, acts on the entry `(i, j)` of a matrix, a
pair `(a, b)` of quaternions, by `a ↦ e^{i t_i} a e^{-i t_j}` and `b ↦ e^{i t₀} b e^{-i t_k}`,
with `k` the third index. It is shown that this is an automorphism of the Jordan algebra, that it
turns the plane `w` of `Weights.lean` by the angle `ang w t`, that its defect is `defT K t`, and
that the Gram matrix of the orbit of a unit vector of `V` is the Toeplitz matrix of the spectral
measure. So (F2) and (F3) are proved here for this torus.
-/
import RotationSeparation.Automorphism
import RotationSeparation.Consequences

namespace RotationSeparation

open Quaternion Oct Finset MeasureTheory

variable {K : Alg}

/-! ### The torus -/

/-- The unit quaternion `e^{iα}`. -/
noncomputable def uq (α : ℝ) : ℍ[ℝ] := ⟨Real.cos α, Real.sin α, 0, 0⟩

lemma star_uq_mul (α : ℝ) : star (uq α) * uq α = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_def']
  simp only [uq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.cos_sq_add_sin_sq]; rfl

lemma uq_mul_star (α : ℝ) : uq α * star (uq α) = 1 := by
  rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, star_uq_mul]

lemma normSq_uq (α : ℝ) : Quaternion.normSq (uq α) = 1 := by
  rw [Quaternion.normSq_def']; simp only [uq]; nlinarith [Real.cos_sq_add_sin_sq α]

/-- The third index. -/
def third (i j : Fin 3) : Fin 3 := -(i + j)

/-- The action of `exp(t)` on matrices. For entries in `ℍ` and `t₀ = 0` this is `x ↦ U x U*` with
`U = diag(e^{it₁}, e^{it₂}, e^{it₃})`. -/
noncomputable def torM (t : Fin 4 → ℝ) (x : M3O) : M3O := Matrix.of fun i j =>
  Oct.mk (uq (t i.succ) * (x i j).fst * star (uq (t j.succ)))
    (uq (t 0) * (x i j).snd * star (uq (t (third i j).succ)))

/-- The action of `exp(t)` on the entry opposite to `k`. -/
noncomputable def tau (t : Fin 4 → ℝ) (k : Fin 3) (x : Oct) : Oct :=
  Oct.mk (uq (t (k + 1).succ) * x.fst * star (uq (t (k + 2).succ)))
    (uq (t 0) * x.snd * star (uq (t k.succ)))

lemma torM_lit (t : Fin 4 → ℝ) (d : Fin 3 → ℝ) (o : Fin 3 → Oct) :
    torM t (lit d o) = lit d fun k => tau t k (o k) := by
  have hr : ∀ (α r : ℝ), uq α * ((r : ℍ[ℝ]) * star (uq α)) = (r : ℍ[ℝ]) := fun α r => by
    rw [← mul_assoc, ← Quaternion.coe_commutes, mul_assoc, uq_mul_star, mul_one]
  have h01 : third 0 1 = 2 := by decide
  have h10 : third 1 0 = 2 := by decide
  have h02 : third 0 2 = 1 := by decide
  have h20 : third 2 0 = 1 := by decide
  have h12 : third 1 2 = 0 := by decide
  have h21 : third 2 1 = 0 := by decide
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext1 <;>
    simp [torM, lit, tau, hr, h01, h10, h02, h20, h12, h21, mul_assoc]

lemma tau_oct (t : Fin 4 → ℝ) (k : Fin 3) (z : Fin 4 → ℂ) :
    tau t k (oct z) = oct fun s => circ (ang (k, s) t) * z s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ang_values t
  have key : ∀ (α β : ℝ) (x y : ℂ), uq α * (⟨x.re, x.im, y.re, y.im⟩ : ℍ[ℝ]) * star (uq β) =
      ⟨(circ (α - β) * x).re, (circ (α - β) * x).im, (circ (α + β) * y).re,
        (circ (α + β) * y).im⟩ := by
    intro α β x y
    simp only [Complex.mul_re, Complex.mul_im, circ_re, circ_im, Real.cos_sub, Real.sin_sub,
      Real.cos_add, Real.sin_add]
    ext <;> simp [uq] <;> ring
  fin_cases k
  · refine Oct.ext ?_ ?_
    · simp only [Fin.zero_eta, Fin.isValue, h1, h4, oct, fst_mk]
      exact key (t 2) (t 3) (z 0) (z 1)
    · simp only [Fin.zero_eta, Fin.isValue, h7, h10, oct, snd_mk]
      exact key (t 0) (t 1) (z 2) (z 3)
  · refine Oct.ext ?_ ?_
    · simp only [Fin.mk_one, Fin.isValue, h2, h5, oct, fst_mk]
      exact key (t 3) (t 1) (z 0) (z 1)
    · simp only [Fin.mk_one, Fin.isValue, h8, h11, oct, snd_mk]
      exact key (t 0) (t 2) (z 2) (z 3)
  · refine Oct.ext ?_ ?_
    · simp only [Fin.reduceFinMk, Fin.isValue, h3, h6, oct, fst_mk]
      exact key (t 1) (t 2) (z 0) (z 1)
    · simp only [Fin.reduceFinMk, Fin.isValue, h9, h12, oct, snd_mk]
      exact key (t 0) (t 3) (z 2) (z 3)

/-- (F2): `exp(t)` multiplies the coordinate of the plane `w` by `e^{i⟨ω, t⟩}`. -/
lemma torM_bld (t : Fin 4 → ℝ) (d : Fin 3 → ℝ) (z : Pl → ℂ) :
    torM t (bld d z) = bld d fun w => circ (ang w t) * z w := by
  rw [bld, torM_lit]
  exact lit_congr (fun _ => rfl) fun k => tau_oct t k _

lemma torM_eq (t : Fin 4 → ℝ) {x : M3O} (hx : x.conjTranspose = x) :
    torM t x = bld (dg x) fun w => circ (ang w t) * co w x := by
  conv_lhs => rw [← bld_eq hx]
  exact torM_bld _ _ _

lemma torM_mem (t : Fin 4 → ℝ) {x : M3O} (hx : x ∈ H3 K) : torM t x ∈ H3 K := by
  rw [torM_eq t hx.1]
  exact bld_mem fun w hw => by rw [co_eq_zero hx hw, mul_zero]

lemma normSq_tau (t : Fin 4 → ℝ) (k : Fin 3) (x : Oct) : normSq (tau t k x) = normSq x := by
  simp [Oct.normSq, tau, normSq_uq]

lemma tau_mul (t : Fin 4 → ℝ) (k : Fin 3) (x y : Oct) :
    star (tau t (k + 1) x * tau t (k + 2) y) = tau t k (star (x * y)) := by
  have c : ∀ (α : ℝ) (q : ℍ[ℝ]), star (uq α) * (uq α * q) = q := fun α q => by
    rw [← mul_assoc, star_uq_mul, one_mul]
  have e1 : k + 1 + 1 = k + 2 := (by decide : ∀ k : Fin 3, k + 1 + 1 = k + 2) k
  have e2 : k + 1 + 2 = k := (by decide : ∀ k : Fin 3, k + 1 + 2 = k) k
  have e3 : k + 2 + 1 = k := (by decide : ∀ k : Fin 3, k + 2 + 1 = k) k
  have e4 : k + 2 + 2 = k + 1 := (by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1) k
  ext1
  · simp only [tau, e1, e2, e3, e4, fst_star, fst_mul, snd_star, snd_mk, fst_mk, star_mul,
      star_star, mul_assoc, c, mul_sub, sub_mul, star_neg, mul_neg, neg_mul]
  · simp only [tau, e1, e2, e3, e4, snd_star, snd_mul, fst_star, snd_mk, fst_mk, star_mul,
      star_star, mul_assoc, c, mul_add, add_mul, mul_neg, neg_mul]

lemma torM_sq (t : Fin 4 → ℝ) {x : M3O} (hx : x.conjTranspose = x) :
    torM t (x * x) = torM t x * torM t x := by
  rw [← lit_eq hx, sq_lit, torM_lit, torM_lit, sq_lit]
  refine lit_congr (fun k => by simp only [normSq_tau]) fun k => ?_
  rw [tau_mul]
  ext1 <;> simp [tau, mul_add, add_mul, mul_sub, sub_mul]

lemma torM_add (t : Fin 4 → ℝ) (x y : M3O) : torM t (x + y) = torM t x + torM t y := by
  refine Matrix.ext fun i j => ?_
  ext1 <;> simp [torM, mul_add, add_mul]

lemma torM_smul (t : Fin 4 → ℝ) (r : ℝ) (x : M3O) : torM t (r • x) = r • torM t x := by
  refine Matrix.ext fun i j => ?_
  ext1 <;> simp [torM]

lemma jmul_polar (x y : M3O) :
    jmul x y = (1 / 2 : ℝ) • ((x + y) * (x + y) + (-1 : ℝ) • (x * x) + (-1 : ℝ) • (y * y)) := by
  rw [jmul, mul_add, add_mul, add_mul]
  congr 1
  simp only [neg_smul, one_smul]; abel

/-- `exp(t)` preserves the Jordan product of Hermitian matrices. -/
lemma torM_jmul (t : Fin 4 → ℝ) {x y : M3O} (hx : x.conjTranspose = x)
    (hy : y.conjTranspose = y) : torM t (jmul x y) = jmul (torM t x) (torM t y) := by
  have hxy : (x + y).conjTranspose = x + y := by rw [Matrix.conjTranspose_add, hx, hy]
  rw [jmul_polar, torM_smul, torM_add, torM_add, torM_smul, torM_smul, torM_sq t hxy, torM_sq t hx,
    torM_sq t hy, torM_add, ← jmul_polar]

lemma H3.ext_coord {x y : H3 K} (h1 : dg x.1 = dg y.1) (h2 : ∀ w, co w x.1 = co w y.1) :
    x = y := by
  refine Subtype.ext ?_
  rw [← bld_eq x.2.1, ← bld_eq y.2.1, h1, funext h2]

lemma dg_torM (t : Fin 4 → ℝ) (x : H3 K) : dg (torM t x.1) = dg x.1 := by
  rw [torM_eq t x.2.1, dg_bld]

lemma co_torM (t : Fin 4 → ℝ) (x : H3 K) (w : Pl) :
    co w (torM t x.1) = circ (ang w t) * co w x.1 := by rw [torM_eq t x.2.1, co_bld]

/-- The torus element `exp(t)` as a linear map of `H₃(K)`. -/
noncomputable def torL (K : Alg) (t : Fin 4 → ℝ) : H3 K →ₗ[ℝ] H3 K where
  toFun x := ⟨torM t x.1, torM_mem t x.2⟩
  map_add' _ _ := Subtype.ext (torM_add _ _ _)
  map_smul' _ _ := Subtype.ext (torM_smul _ _ _)

lemma ang_add (w : Pl) (s t : Fin 4 → ℝ) : ang w (s + t) = ang w s + ang w t := by
  simp only [ang, dotR, Pi.add_apply, mul_add, sum_add_distrib]

lemma torL_add (s t : Fin 4 → ℝ) (x : H3 K) : torL K (s + t) x = torL K s (torL K t x) := by
  refine H3.ext_coord ?_ fun w => ?_
  · change dg (torM _ _) = dg (torM s (torL K t x).1)
    rw [dg_torM, dg_torM]; exact (dg_torM t x).symm
  · change co w (torM _ _) = co w (torM s (torL K t x).1)
    rw [co_torM, co_torM]
    change _ = circ _ * co w (torM t x.1)
    rw [co_torM, ang_add, circ_add, mul_assoc]

lemma torL_zero (x : H3 K) : torL K 0 x = x := by
  refine H3.ext_coord (dg_torM 0 x) fun w => ?_
  change co w (torM 0 x.1) = _
  rw [co_torM, ang_zero_right, circ_zero, one_mul]

/-- The torus element `exp(t)`, an automorphism of the Jordan algebra `H₃(K)`. -/
noncomputable def torAut (K : Alg) (t : Fin 4 → ℝ) : AutJ K :=
  ⟨LinearEquiv.ofLinearMap (torL K t) (torL K (-t))
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← torL_add, add_neg_cancel, torL_zero]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← torL_add, neg_add_cancel, torL_zero]; rfl),
    fun x y => Subtype.ext (torM_jmul t x.2.1 y.2.1)⟩

lemma torAut_apply (t : Fin 4 → ℝ) (x : H3 K) : (torAut K t x).1 = torM t x.1 := rfl

lemma torAut_add (s t : Fin 4 → ℝ) : torAut K (s + t) = torAut K s * torAut K t :=
  Subtype.ext (LinearEquiv.ext fun x => torL_add s t x)

lemma torAut_zero : torAut K 0 = 1 := Subtype.ext (LinearEquiv.ext fun x => torL_zero x)

lemma torAut_pow (t : Fin 4 → ℝ) (n : ℕ) : torAut K t ^ n = torAut K ((n : ℝ) • t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul, torAut_zero]
  | succ n ih => rw [pow_succ, ih, ← torAut_add]; congr 1; push_cast; rw [add_smul, one_smul]

/-- The defect of `exp(t)` is `defT K t`: the trace of `exp(t)` on `V` is
`2 + 2 ∑_w cos ⟨ω_w, t⟩` (equation (3) for `K = ℂ`). -/
theorem defectJ_torAut (K : Alg) (t : Fin 4 → ℝ) : defectJ (torAut K t) = defT K t := by
  have h := trace_J (torAut K t)
  rw [trace_eq_coords] at h
  have h1 : ∀ i, dg (torAut K t (unitD K i)).1 i = 1 := fun i => by
    rw [torAut_apply, dg_torM]
    change dg (bld _ _) i = 1
    rw [dg_bld]; simp
  have h2 : ∀ w : planes K, (co w.1 (torAut K t (unitP w 1)).1).re +
      (co w.1 (torAut K t (unitP w Complex.I)).1).im = 2 * Real.cos (ang w.1 t) := fun w => by
    rw [torAut_apply, torAut_apply, co_torM, co_torM]
    change (circ _ * co w.1 (bld _ _)).re + (circ _ * co w.1 (bld _ _)).im = _
    rw [co_bld, co_bld, Pi.single_eq_same, Pi.single_eq_same]
    simp only [mul_one, Complex.mul_im, Complex.I_im, Complex.I_re, circ_re, mul_zero, add_zero]
    ring
  have h3 : ∑ i, dg ((torAut K t).1 (unitD K i)).1 i = 3 := by
    rw [sum_congr rfl fun i _ => h1 i]; simp
  have h4 : ∑ w : planes K, ((co w.1 ((torAut K t).1 (unitP w 1)).1).re +
      (co w.1 ((torAut K t).1 (unitP w Complex.I)).1).im) =
      ∑ w ∈ planes K, 2 * Real.cos (ang w t) := by
    rw [sum_congr rfl fun w _ => h2 w, sum_coe_sort (planes K) fun w => 2 * Real.cos (ang w t)]
  simp only [LinearEquiv.coe_coe] at h
  rw [h3, h4] at h
  rw [defectJ, defT]
  congr 2; linarith

/-! ### Points, Gram matrices, spectral measures -/

/-- A primitive idempotent of `H₃(K)`: `p ∘ p = p` and `tr p = 1`. -/
def IsPrimIdem (p : H3 K) : Prop := Jm p p = p ∧ p.1.trace = 1

/-- The trace-free part `√(3/2) (p - I/3)` of an idempotent. -/
noncomputable def xhat (p : H3 K) : H3 K := √(3 / 2) • (p - (1 / 3 : ℝ) • oneJ K)

/-- The unit vectors of `V`. -/
def IsUnitV (x : H3 K) : Prop := x ∈ VJ K ∧ ip x.1 x.1 = 1

/-- The Gram matrix `Γ_k(g, x)` of `x, g x, …, g^{k-1} x`. -/
noncomputable def gramJ (k : ℕ) (g : AutJ K) (x : H3 K) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ip ((g ^ (i : ℕ)) x).1 ((g ^ (j : ℕ)) x).1

/-- Equation (1): the Gram matrix does not change when `g` and the point are moved together. -/
theorem gramJ_conj (k : ℕ) (g h : AutJ K) (x : H3 K) :
    gramJ k (h * g * h⁻¹) (h x) = gramJ k g x := by
  ext i j
  have e : ∀ l : ℕ, ((h * g * h⁻¹) ^ l) (h x) = h ((g ^ l) x) := fun l => by
    rw [conj_pow]
    change h ((g ^ l) (h⁻¹ (h x))) = _
    rw [AutJ.inv_apply]
  rw [gramJ, gramJ, Matrix.of_apply, Matrix.of_apply, e, e, AutJ.ip_map]

lemma xhat_map (g : AutJ K) (p : H3 K) : g (xhat p) = xhat (g p) := by
  rw [xhat, xhat, AutJ.map_smul, AutJ.map_sub, AutJ.map_smul, AutJ.map_one']

lemma trace_eq_one_iff {p : H3 K} : p.1.trace = 1 ↔ tr p.1 = 1 := by
  have h1 : (1 : Oct) = ofR 1 := by ext1 <;> simp
  rw [trace_eq_ofR p.2.1, h1]
  exact ⟨ofR_inj, fun h => by rw [h]⟩

lemma IsPrimIdem.map {p : H3 K} (hp : IsPrimIdem p) (g : AutJ K) : IsPrimIdem (g p) := by
  refine ⟨by rw [← AutJ.map_Jm, hp.1], ?_⟩
  rw [trace_eq_one_iff, AutJ.tr_map]; exact trace_eq_one_iff.1 hp.2

lemma ip_self (x : H3 K) :
    ip x.1 x.1 = ∑ i, dg x.1 i ^ 2 + ∑ w, 2 * Complex.normSq (co w x.1) := by
  rw [ip_eq x.2.1 x.2.1, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => (sq _).symm
  · exact sum_congr rfl fun w _ => by rw [Complex.mul_conj, Complex.ofReal_re]

/-- The squared length of `x` in the plane `w`. -/
noncomputable def massV (x : H3 K) : Pl → ℝ := fun w => 2 * Complex.normSq (co w x.1)

lemma isMass_massV {x : H3 K} (hx : IsUnitV x) : IsMass K (massV x) where
  nonneg w := mul_nonneg two_pos.le (Complex.normSq_nonneg _)
  supp w hw := by rw [massV, co_eq_zero x.2 hw]; simp
  sum_le := by
    have := hx.2
    rw [ip_self] at this
    have h2 : 0 ≤ ∑ i, dg x.1 i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    change ∑ w, 2 * Complex.normSq (co w x.1) ≤ 1
    linarith

/-- **Lemma 2.2 (Toeplitz form)**, for all three algebras and for an arbitrary unit vector `x` of
`V`: the Gram matrix of `x, g x, …, g^{k-1} x`, `g = exp(t)`, is the Toeplitz matrix of the spectral
measure of `x`. The second formula of the lemma is `quad_toep`. -/
theorem gramJ_torAut (k : ℕ) (t : Fin 4 → ℝ) {x : H3 K} (hx : IsUnitV x) :
    gramJ k (torAut K t) x = toep k (nu (massV x) t) := by
  ext i j
  rw [toep_nu_apply (isMass_massV hx), gramJ, Matrix.of_apply, torAut_pow, torAut_pow,
    ip_eq ((torAut K _ x).2.1) ((torAut K _ x).2.1)]
  simp only [torAut_apply, dg_torM, co_torM, ang_smul]
  have h1 := hx.2
  rw [ip_self] at h1
  have h2 : ∑ w, massV x w = 1 - ∑ i, dg x.1 i ^ 2 := by
    change ∑ w, 2 * Complex.normSq (co w x.1) = _; linarith
  rw [h2, sub_sub_cancel, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => (sq _).symm
  · refine sum_congr rfl fun w _ => ?_
    rw [massV, Complex.normSq_apply, sub_mul, Real.cos_sub]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, circ_re, circ_im]
    ring

lemma ip_smul_smul (r : ℝ) (x : H3 K) : ip (r • x).1 (r • x).1 = r ^ 2 * ip x.1 x.1 := by
  rw [ip_self, ip_self, mul_add, mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by
      change dg (r • x.1) i ^ 2 = _
      rw [dg_smul]; ring
  · refine sum_congr rfl fun w _ => ?_
    change 2 * Complex.normSq (co w (r • x.1)) = _
    rw [co_smul, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal]; ring

lemma dg_xhat (p : H3 K) (i : Fin 3) : dg (xhat p).1 i = √(3 / 2) * (dg p.1 i - 1 / 3) := by
  change dg (√(3 / 2) • (p.1 - (1 / 3 : ℝ) • (oneJ K).1)) i = _
  have h : dg (oneJ K).1 i = 1 := by change dg (bld _ _) i = 1; rw [dg_bld]
  rw [dg_smul, sub_eq_add_neg, ← neg_smul, dg_add, dg_smul, h]; ring

lemma co_xhat (p : H3 K) (w : Pl) : co w (xhat p).1 = √(3 / 2) • co w p.1 := by
  change co w (√(3 / 2) • (p.1 - (1 / 3 : ℝ) • (oneJ K).1)) = _
  have h : co w (oneJ K).1 = 0 := co_bld (fun _ => 1) 0 w
  rw [co_smul, sub_eq_add_neg, ← neg_smul, co_add, co_smul, h, smul_zero, add_zero]

lemma massV_xhat (p : H3 K) (w : Pl) : massV (xhat p) w = 3 * Complex.normSq (co w p.1) := by
  rw [massV, co_xhat, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num)]; ring

lemma normSq_eq_sum (x : Oct) : normSq x = ∑ s, Complex.normSq (cpt s x) := by
  simp only [Oct.normSq, Quaternion.normSq_def', Fin.sum_univ_four, cpt, Complex.normSq_mk]; ring

/-- The equations of an idempotent on the diagonal. -/
lemma IsPrimIdem.eqs {p : H3 K} (hp : IsPrimIdem p) : ∀ k, dg p.1 k ^ 2 +
    normSq (p.1 (k + 1 + 1) (k + 1 + 2)) + normSq (p.1 (k + 2 + 1) (k + 2 + 2)) = dg p.1 k := by
  have h : p.1 * p.1 = p.1 := by rw [← jmul_self]; exact congrArg Subtype.val hp.1
  rw [← lit_eq p.2.1, sq_lit] at h
  exact fun k => congrFun (lit_inj h).1 k

/-- **(F3)**: a primitive idempotent with the diagonal `a` has `|p_ij|² = a_i a_j`, and `a` is in
the standard simplex. -/
theorem IsPrimIdem.normSq_entry {p : H3 K} (hp : IsPrimIdem p) :
    (∀ i, 0 ≤ dg p.1 i) ∧ ∑ i, dg p.1 i = 1 ∧
      ∀ k, normSq (p.1 (k + 1) (k + 2)) = dg p.1 (k + 1) * dg p.1 (k + 2) := by
  have h := hp.eqs
  have hn : ∀ x : Oct, 0 ≤ normSq x := fun x => by
    rw [normSq_eq_sum]; exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have ht : ∑ i, dg p.1 i = 1 := by rw [← tr_eq]; exact trace_eq_one_iff.1 hp.2
  refine ⟨fun k => ?_, ht, ?_⟩
  · rw [← h k]
    have := hn (p.1 (k + 1 + 1) (k + 1 + 2))
    have := hn (p.1 (k + 2 + 1) (k + 2 + 2))
    positivity
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [Fin.sum_univ_three] at ht
    simp only [Fin.isValue, Fin.reduceAdd, zero_add] at h0 h1 h2
    set n0 := normSq (p.1 1 2)
    set n1 := normSq (p.1 2 0)
    set n2 := normSq (p.1 0 1)
    set a := dg p.1 0
    set b := dg p.1 1
    set c := dg p.1 2
    have hc : c = 1 - a - b := by linarith
    intro k
    fin_cases k
    · change n0 = b * c; rw [hc] at h2 ⊢; nlinarith
    · change n1 = c * a; rw [hc] at h2 ⊢; nlinarith
    · change n2 = a * b; rw [hc] at h2; nlinarith

lemma isUnitV_xhat {p : H3 K} (hp : IsPrimIdem p) : IsUnitV (xhat p) := by
  obtain ⟨-, h1, h2⟩ := hp.normSq_entry
  constructor
  · rw [mem_VJ, tr_eq, sum_congr rfl fun i _ => dg_xhat p i, ← mul_sum, sum_sub_distrib, h1]
    simp
  · rw [ip_self]
    change _ + ∑ w, massV (xhat p) w = 1
    rw [sum_congr rfl fun w _ => massV_xhat p w, Fintype.sum_prod_type,
      sum_congr rfl fun i _ => by rw [dg_xhat, mul_pow, Real.sq_sqrt (by norm_num)]]
    have h3 : ∀ k : Fin 3, ∑ s, 3 * Complex.normSq (co (k, s) p.1) =
        3 * (dg p.1 (k + 1) * dg p.1 (k + 2)) := fun k => by
      rw [← mul_sum, ← h2 k, normSq_eq_sum]; rfl
    rw [sum_congr rfl fun k _ => h3 k]
    rw [Fin.sum_univ_three] at h1
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
    have hc : dg p.1 2 = 1 - dg p.1 0 - dg p.1 1 := by linarith
    rw [hc]; ring

/-! ### The mass distributions of the idempotents -/

/-- The mass distributions of the primitive idempotents of `H₃(K)`. -/
def idemMass (K : Alg) : Set (Pl → ℝ) :=
  {m | ∃ p : H3 K, IsPrimIdem p ∧ m = massV (xhat p)}

/-- The real rank-one projection `v vᵀ`. -/
noncomputable def vvT (K : Alg) (v : Fin 3 → ℝ) : H3 K :=
  elt (fun i => v i ^ 2) (fun w => if w.2 = 0 then ((v (w.1 + 1) * v (w.1 + 2) : ℝ) : ℂ) else 0)
    fun w hw => ite_eq_right fun h => hw (by
      obtain ⟨k, s⟩ := w
      simp only at h; rw [h]; exact mem_planes_zero K k)

lemma vvT_bld (K : Alg) (v : Fin 3 → ℝ) : (vvT K v).1 = bld (fun i => v i ^ 2)
    (fun w => if w.2 = 0 then ((v (w.1 + 1) * v (w.1 + 2) : ℝ) : ℂ) else 0) := rfl

lemma vvT_val (K : Alg) (v : Fin 3 → ℝ) :
    (vvT K v).1 = lit (fun i => v i ^ 2) fun k => ofR (v (k + 1) * v (k + 2)) := by
  rw [vvT_bld, bld]
  refine lit_congr (fun _ => rfl) fun k => ?_
  refine Oct.ext ?_ ?_
  · ext <;> simp [oct]
  · simp [oct]; rfl

lemma isPrimIdem_vvT (K : Alg) {v : Fin 3 → ℝ} (hv : ∑ i, v i ^ 2 = 1) :
    IsPrimIdem (vvT K v) := by
  constructor
  · refine Subtype.ext ?_
    change jmul (vvT K v).1 (vvT K v).1 = (vvT K v).1
    rw [jmul_self, vvT_val, sq_lit]
    have hn : ∀ r : ℝ, normSq (ofR r) = r ^ 2 := fun r => by
      simp [Oct.normSq, Quaternion.normSq_coe]
    rw [Fin.sum_univ_three] at hv
    have h2 : v 2 ^ 2 = 1 - v 0 ^ 2 - v 1 ^ 2 := by linarith
    refine lit_congr (fun k => ?_) fun k => ?_
    · rw [hn, hn]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd, zero_add, mul_pow]
      · linear_combination v 0 ^ 2 * hv
      · linear_combination v 1 ^ 2 * hv
      · linear_combination v 2 ^ 2 * hv
    · rw [ofR_mul, ofR_smul, ofR_smul, star_ofR, ofR_add]
      refine congrArg ofR ?_
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd, zero_add]
      · linear_combination v 1 * v 2 * hv
      · linear_combination v 2 * v 0 * hv
      · linear_combination v 0 * v 1 * hv
  · rw [trace_eq_one_iff, tr_eq]
    rw [vvT_bld, dg_bld]; exact hv

lemma massV_vvT (K : Alg) (v : Fin 3 → ℝ) (w : Pl) : massV (xhat (vvT K v)) w =
    if w.2 = 0 then 3 * v (w.1 + 1) ^ 2 * v (w.1 + 2) ^ 2 else 0 := by
  rw [massV_xhat, vvT_bld, co_bld]
  split
  · rw [Complex.normSq_ofReal]; ring
  · simp

/-- **Lemma 8.5, in the torus**: a real vector `(v₁, v₂, 0)` with `3 v₁² v₂² = w` has the
distribution `massPair w`. -/
lemma massPair_mem (K : Alg) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (3 / 4)) :
    massPair w ∈ idemMass K := by
  obtain ⟨h0, h1⟩ := hw
  set r := √(1 - 4 * w / 3) with hr
  have hr2 : r ^ 2 = 1 - 4 * w / 3 := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by nlinarith
  have hp : √((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hq : √((1 - r) / 2) ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨vvT K ![√((1 + r) / 2), √((1 - r) / 2), 0], isPrimIdem_vvT K ?_, funext fun v => ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val, hp, hq]; ring
  · rw [massV_vvT]
    obtain ⟨k, s⟩ := v
    by_cases hs : s = 0
    · subst hs
      fin_cases k
      · simp [massPair]
      · simp [massPair]
      · simp only [massPair, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceAdd,
          Matrix.cons_val, hp, hq]
        linear_combination (3 / 4 : ℝ) * hr2
    · simp [massPair, hs]

lemma massStar_mem (K : Alg) : massStar ∈ idemMass K := by
  have h3 : (√3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨vvT K fun _ => (√3)⁻¹, isPrimIdem_vvT K ?_, funext fun v => ?_⟩
  · simp [h3]
  · rw [massV_vvT, massStar]
    split
    · rw [h3]; norm_num
    · rfl

/-! ### Compactness -/

instance : IsTopologicalAddGroup Oct :=
  inferInstanceAs (IsTopologicalAddGroup (ℍ[ℝ] × ℍ[ℝ]))
instance : ContinuousSMul ℝ Oct := inferInstanceAs (ContinuousSMul ℝ (ℍ[ℝ] × ℍ[ℝ]))

lemma continuous_fst : Continuous Oct.fst := _root_.continuous_fst
lemma continuous_snd : Continuous Oct.snd := _root_.continuous_snd

lemma continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → ℍ[ℝ]} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => Oct.mk (f x) (g x) := hf.prodMk hg

instance : ContinuousMul Oct where
  continuous_mul := by
    have h1 := RotationSeparation.continuous_fst
    have h2 := RotationSeparation.continuous_snd
    have a : Continuous fun p : Oct × Oct => p.1.fst := h1.comp _root_.continuous_fst
    have b : Continuous fun p : Oct × Oct => p.1.snd := h2.comp _root_.continuous_fst
    have c : Continuous fun p : Oct × Oct => p.2.fst := h1.comp _root_.continuous_snd
    have d : Continuous fun p : Oct × Oct => p.2.snd := h2.comp _root_.continuous_snd
    exact continuous_mk ((a.mul c).sub (d.star.mul b)) ((d.mul a).add (b.mul c.star))

lemma isClosed_primIdem (K : Alg) : IsClosed {p : H3 K | IsPrimIdem p} := by
  have h1 : Continuous fun p : H3 K => p.1 := continuous_subtype_val
  have h2 : Continuous fun p : H3 K => p.1 * p.1 := h1.matrix_mul h1
  have e : {p : H3 K | IsPrimIdem p} = {p | p.1 * p.1 = p.1} ∩ {p | p.1.trace = 1} := by
    ext p
    simp only [IsPrimIdem, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [← jmul_self]
    exact and_congr_left fun _ => Subtype.ext_iff
  rw [e]
  exact (isClosed_eq h2 h1).inter (isClosed_eq h1.matrix_trace continuous_const)

lemma isCompact_primIdem (K : Alg) : IsCompact {p : H3 K | IsPrimIdem p} := by
  have hb : IsCompact (Metric.closedBall (0 : (Fin 3 → ℝ) × (planes K → ℂ)) 1) :=
    isCompact_closedBall _ _
  have hc : Continuous (coordEquiv K).symm := by
    let f : (Fin 3 → ℝ) × (planes K → ℂ) →ₗ[ℝ] H3 K := (coordEquiv K).symm.toLinearMap
    exact f.continuous_of_finiteDimensional
  refine (hb.image hc).of_isClosed_subset (isClosed_primIdem K) fun p hp => ?_
  refine ⟨coordEquiv K p, ?_, (coordEquiv K).symm_apply_apply p⟩
  obtain ⟨h0, h1, h2⟩ := IsPrimIdem.normSq_entry hp
  have hle : ∀ i, dg p.1 i ≤ 1 := fun i => by
    rw [← h1]; exact single_le_sum (fun i _ => h0 i) (mem_univ i)
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    change |dg p.1 i| ≤ 1
    rw [abs_of_nonneg (h0 i)]; exact hle i
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => ?_
    change ‖co w.1 p.1‖ ≤ 1
    have h3 : Complex.normSq (co w.1 p.1) ≤ 1 := by
      have h4 := h2 w.1.1
      rw [normSq_eq_sum] at h4
      have h5 := single_le_sum (f := fun s => Complex.normSq (cpt s (p.1 (w.1.1 + 1) (w.1.1 + 2))))
        (fun s _ => Complex.normSq_nonneg _) (mem_univ w.1.2)
      rw [h4] at h5
      exact h5.trans ((mul_le_mul (hle _) (hle _) (h0 _) zero_le_one).trans_eq (one_mul 1))
    rw [Complex.normSq_eq_norm_sq] at h3
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3

lemma continuous_co (w : Pl) : Continuous fun p : H3 K => co w p.1 := by
  let f : H3 K →ₗ[ℝ] ℂ :=
    { toFun := fun p => co w p.1
      map_add' := fun _ _ => co_add _ _ _
      map_smul' := fun _ _ => co_smul _ _ _ }
  exact f.continuous_of_finiteDimensional

/-- The mass distributions of the primitive idempotents of `H₃(K)` have the properties on which
Sections 5 to 9 rest. -/
theorem idemMass_isIdemMass (K : Alg) : IdemMass K (idemMass K) where
  mass := by
    rintro _ ⟨p, hp, rfl⟩
    exact isMass_massV (isUnitV_xhat hp)
  compact := by
    have h : idemMass K = (fun p : H3 K => massV (xhat p)) '' {p | IsPrimIdem p} := by
      ext m
      exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩⟩
    rw [h]
    refine (isCompact_primIdem K).image (continuous_pi fun w => ?_)
    simp only [massV_xhat]
    exact continuous_const.mul (Complex.continuous_normSq.comp (continuous_co w))
  nonempty := ⟨_, massStar_mem K⟩
  block := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h0, h1, h2⟩ := hp.normSq_entry
    refine ⟨dg p.1, h0, h1, fun k => ?_⟩
    rw [sum_congr rfl fun s _ => massV_xhat p (k, s), ← mul_sum, mul_assoc, ← h2 k, normSq_eq_sum]
    rfl
  pair _ := massPair_mem K
  star := massStar_mem K

end RotationSeparation
