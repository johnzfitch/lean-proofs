/-
Section 6.10 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Construction 6.24,
the canonical 2-jet edge operator, and its comparison with the pair transport `Γ_c` of Construction
6.14 to total degree three.

The interaction residue is `½ (P(q^{1/2}) - I)(k - e) + ½ (P(k^{1/2}) - I)(q - e)`, so its terms of
degree three follow from the second order expansions of the four factors. The compact factor has no
term of degree three, by the parity statement of "Pair Channels, Polar Transport, and the Generic
Compact Stratum on the Albert Algebra". The variant with three separate exponentials, in any order,
is at the end of the file.
-/
import AlbertEdgeTransport.Composite
import AlbertEdgeTransport.StrExp

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Expansions to total degree three -/

section jet3

variable {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `f(s, t) = c + s t w + s² t a + s t² b + O(‖(s, t)‖⁴)`. -/
def Jet3 (f : ℝ × ℝ → W) (c w a b : W) : Prop :=
  (fun p => f p - (c + (p.1 * p.2) • w + (p.1 ^ 2 * p.2) • a + (p.1 * p.2 ^ 2) • b)) =O[𝓝 0]
    fun p => ‖p‖ ^ 4

lemma mono_isBigO (m n : ℕ) (w : W) :
    (fun p : ℝ × ℝ => (p.1 ^ m * p.2 ^ n) • w) =O[𝓝 0] fun p => ‖p‖ ^ (m + n) := by
  refine IsBigO.of_bound ‖w‖ (Eventually.of_forall fun p => ?_)
  rw [norm_smul, mul_comm, norm_mul, norm_pow, norm_pow, norm_pow, norm_norm, pow_add]
  gcongr
  · exact norm_fst_le p
  · exact norm_snd_le p

lemma Jet3.jet11 {f : ℝ × ℝ → W} {c w a b : W} (h : Jet3 f c w a b) : Jet11 f c w := by
  have h1 := (h.trans (pow_mono_isBigO (by norm_num : 3 ≤ 4))).add
    ((mono_isBigO 2 1 a).add (mono_isBigO 1 2 b))
  refine h1.congr_left fun p => ?_
  simp only [pow_one]; abel

lemma Jet3.congr {f g : ℝ × ℝ → W} {c w a b : W} (hf : Jet3 f c w a b)
    (h : ∀ᶠ p in 𝓝 0, f p = g p) : Jet3 g c w a b :=
  IsBigO.congr' hf (h.mono fun p hp => by simp only [hp]) EventuallyEq.rfl

lemma Jet3.clm {f : ℝ × ℝ → W} {c w a b : W} (hf : Jet3 f c w a b) (T : W →L[ℝ] F) :
    Jet3 (fun p => T (f p)) (T c) (T w) (T a) (T b) :=
  ((T.isBigO_comp _ _).trans hf).congr_left fun p => by simp only [map_sub, map_add, map_smul]

lemma Jet3.add {f g : ℝ × ℝ → W} {c w a b c' w' a' b' : W} (hf : Jet3 f c w a b)
    (hg : Jet3 g c' w' a' b') : Jet3 (fun p => f p + g p) (c + c') (w + w') (a + a') (b + b') :=
  (IsBigO.add hf hg).congr_left fun p => by module

lemma Jet3.swap {f : ℝ × ℝ → W} {c w a b : W} (hf : Jet3 f c w a b) :
    Jet3 (fun p => f (p.2, p.1)) c w b a := by
  have t : Tendsto (fun p : ℝ × ℝ => (p.2, p.1)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun p : ℝ × ℝ => (p.2, p.1) := by fun_prop
    exact this.tendsto 0
  refine ((IsBigO.comp_tendsto hf t).congr_left fun p => ?_).congr_right fun p => ?_
  · simp only [Function.comp_apply]
    rw [mul_comm p.2 p.1, mul_comm (p.2 ^ 2), mul_comm p.2 (p.1 ^ 2)]; abel
  · simp only [Function.comp_apply, Prod.norm_def, max_comm]

/-- The coefficients of the expansion are determined by the function. -/
lemma Jet3.unique {f : ℝ × ℝ → W} {c w a b c' w' a' b' : W} (hf : Jet3 f c w a b)
    (hg : Jet3 f c' w' a' b') : c = c' ∧ w = w' ∧ a = a' ∧ b = b' := by
  obtain ⟨rfl, rfl⟩ := hf.jet11.unique hg.jet11
  have h1 : (fun p : ℝ × ℝ => (p.1 ^ 2 * p.2) • (a' - a) + (p.1 * p.2 ^ 2) • (b' - b)) =O[𝓝 0]
      fun p => ‖p‖ ^ 4 := (IsBigO.sub hf hg).congr_left fun p => by module
  have h2 : ∀ x y : ℝ, (x ^ 2 * y) • (a' - a) + (x * y ^ 2) • (b' - b) = 0 := fun x y => by
    refine eq_zero_of_pow_smul (n := 3) ((IsBigO.on_line h1 x y).congr_left fun s => ?_)
    module
  have h3 := h2 1 1
  have h4 := h2 2 1
  have h5 : a' - a = 0 := by
    have : (2 : ℝ) • (a' - a) = 0 := by
      calc (2 : ℝ) • (a' - a) = (((2 : ℝ) ^ 2 * 1) • (a' - a) + ((2 : ℝ) * 1 ^ 2) • (b' - b)) -
          (2 : ℝ) • (((1 : ℝ) ^ 2 * 1) • (a' - a) + ((1 : ℝ) * 1 ^ 2) • (b' - b)) := by module
        _ = 0 := by rw [h3, h4, smul_zero, sub_zero]
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h6 : b' - b = 0 := by
    rw [h5, smul_zero, zero_add] at h3
    simpa using h3
  exact ⟨rfl, rfl, (sub_eq_zero.1 h5).symm, (sub_eq_zero.1 h6).symm⟩

/-- `A(s) b(t)` for `A(s) = s A₁ + s² A₂ + O(3)` and `b(t) = t b₁ + t² b₂ + O(3)`. -/
lemma jet3_apply {A : ℝ × ℝ → W →L[ℝ] F} {b : ℝ × ℝ → W} {A1 A2 : W →L[ℝ] F} {b1 b2 : W}
    (hA : (fun p => A p - (p.1 • A1 + p.1 ^ 2 • A2)) =O[𝓝 0] fun p => ‖p‖ ^ 3)
    (hb : (fun p => b p - (p.2 • b1 + p.2 ^ 2 • b2)) =O[𝓝 0] fun p => ‖p‖ ^ 3) :
    Jet3 (fun p => A p (b p)) 0 (A1 b1) (A2 b1) (A1 b2) := by
  have m1 : ∀ w : W, (fun p : ℝ × ℝ => p.2 • w) =O[𝓝 0] fun p => ‖p‖ ^ 1 := fun w => by
    simpa using mono_isBigO 0 1 w
  have m2 : ∀ w : W, (fun p : ℝ × ℝ => p.2 ^ 2 • w) =O[𝓝 0] fun p => ‖p‖ ^ 2 := fun w => by
    simpa using mono_isBigO 0 2 w
  have m3 : ∀ w : W →L[ℝ] F, (fun p : ℝ × ℝ => p.1 • w) =O[𝓝 0] fun p => ‖p‖ ^ 1 := fun w => by
    simpa using mono_isBigO 1 0 w
  have m4 : ∀ w : W →L[ℝ] F, (fun p : ℝ × ℝ => p.1 ^ 2 • w) =O[𝓝 0] fun p => ‖p‖ ^ 2 :=
    fun w => by simpa using mono_isBigO 2 0 w
  have hb1 : b =O[𝓝 0] fun p : ℝ × ℝ => ‖p‖ ^ 1 :=
    ((hb.trans (pow_mono_isBigO (by norm_num))).add
      ((m1 b1).add ((m2 b2).trans (pow_mono_isBigO (by norm_num))))).congr_left fun p => by abel
  have hA1 : (fun p : ℝ × ℝ => p.1 • A1 + p.1 ^ 2 • A2) =O[𝓝 0] fun p : ℝ × ℝ => ‖p‖ ^ 1 :=
    (m3 A1).add ((m4 A2).trans (pow_mono_isBigO (by norm_num)))
  have ap : ∀ {B : ℝ × ℝ → W →L[ℝ] F} {x : ℝ × ℝ → W} {m n : ℕ}, m + n = 4 →
      B =O[𝓝 0] (fun p => ‖p‖ ^ m) → x =O[𝓝 0] (fun p => ‖p‖ ^ n) →
      (fun p => B p (x p)) =O[𝓝 0] fun p => ‖p‖ ^ 4 := fun {B x m n} hmn h1 h2 => by
    refine (IsBigO.of_norm_le (g := fun p => ‖B p‖ * ‖x p‖) fun p => (B p).le_opNorm _).trans ?_
    refine (h1.norm_left.mul h2.norm_left).congr_right fun p => ?_
    rw [← pow_add, hmn]
  have e1 := ap (by norm_num) hA hb1
  have e2 := ap (by norm_num) hA1 hb
  refine ((e1.add e2).add (mono_isBigO 2 2 (A2 b2))).congr_left fun p => ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, map_sub, map_add, map_smul]
  module

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

lemma Jet3.mul {f g : ℝ × ℝ → 𝔸} {w a b w' a' b' : 𝔸} (hf : Jet3 f 1 w a b)
    (hg : Jet3 g 1 w' a' b') : Jet3 (fun p => f p * g p) 1 (w + w') (a + a') (b + b') := by
  have h1 := pow_mul_isBigO (by norm_num : 4 ≤ 2 + 2) hf.jet11.sub_isBigO hg.jet11.sub_isBigO
  refine ((IsBigO.add hf hg).add h1).congr_left fun p => ?_
  simp only [smul_add]
  noncomm_ring

lemma Jet3.exp [CompleteSpace 𝔸] {f : ℝ × ℝ → 𝔸} {w a b : 𝔸} (hf : Jet3 f 0 w a b) :
    Jet3 (fun p => NormedSpace.exp (f p)) 1 w a b := by
  have h1 := hf.jet11.sub_isBigO
  simp only [sub_zero] at h1
  have h2 := hf.jet11.tendsto
  have h3 : (fun p => NormedSpace.exp (f p) - 1 - f p) =O[𝓝 0] fun p => ‖p‖ ^ 4 := by
    have h4 := (exp_expansion (𝔸 := 𝔸)).comp_tendsto h2
    have h5 : (fun p => ‖f p‖ ^ 3) =O[𝓝 0] fun p : ℝ × ℝ => ‖p‖ ^ 4 := by
      refine (h1.norm_left.pow 3).trans ?_
      refine (pow_mono_isBigO (by norm_num : 4 ≤ 6)).congr_left fun p => ?_
      rw [← pow_mul]
    have h6 := (pow_mul_isBigO (by norm_num : 4 ≤ 2 + 2) h1 h1).const_smul_left (1 / 2 : ℝ)
    refine ((h4.trans h5).add h6).congr_left fun p => ?_
    simp only [Function.comp_apply, Pi.smul_apply]; abel
  refine (IsBigO.add h3 hf).congr_left fun p => ?_
  rw [zero_add]; abel

/-- The second order expansion of `exp(φ Z)` for a coordinate `φ`. -/
lemma exp_coord [CompleteSpace 𝔸] (Z : 𝔸) {φ : ℝ × ℝ → ℝ} (hφ : ∀ p, |φ p| ≤ ‖p‖) :
    (fun p => NormedSpace.exp (φ p • Z) - 1 - (φ p • Z + φ p ^ 2 • (1 / 2 : ℝ) • (Z * Z))) =O[𝓝 0]
      fun p => ‖p‖ ^ 3 := by
  have h1 : (fun p : ℝ × ℝ => φ p • Z) =O[𝓝 0] fun p => ‖p‖ ^ 1 := by
    refine IsBigO.of_bound ‖Z‖ (Eventually.of_forall fun p => ?_)
    rw [norm_smul, mul_comm, pow_one, norm_norm]
    exact mul_le_mul_of_nonneg_left (hφ p) (norm_nonneg _)
  have h2 := (exp_expansion (𝔸 := 𝔸)).comp_tendsto (tendsto_of_order one_ne_zero h1)
  refine (h2.trans ((h1.norm_left.pow 3).congr_right fun p => ?_)).congr_left fun p => ?_
  · rw [← pow_mul]
  · simp only [Function.comp_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show φ p ^ 2 * (1 / 2) = 1 / 2 * (φ p * φ p) by ring]
    abel

end jet3

/-! ### The jet edge operator -/

/-- **Construction 6.24**: `Γ^jet_c(θ) = exp(c₁ B₁ Π₁ θ + c₂₆ B₂₆ Π₂₆ θ + c₅₂ B₅₂ Π₅₂ θ)`. -/
noncomputable def GamJet (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) : J →L[ℝ] J :=
  exp (c1 • toC (Biso1 (projR 0 θ)) + c26 • toC (Biso26 (projR 1 θ)) +
    c52 • toC (Biso52 (projR 2 θ)))

/-- The exponent of the jet edge operator. -/
noncomputable def expo (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) : J →L[ℝ] J :=
  toC (jetHom (c1, c26, c52) θ).1

lemma expo_eq (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) : expo c1 c26 c52 θ =
    c1 • toC (Biso1 (projR 0 θ)) + c26 • toC (Biso26 (projR 1 θ)) +
      c52 • toC (Biso52 (projR 2 θ)) := by
  rw [expo, jetHom_apply, map_add, map_add, map_smul, map_smul, map_smul]

lemma GamJet_eq (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) :
    GamJet c1 c26 c52 θ = exp (expo c1 c26 c52 θ) := by rw [expo_eq]; rfl

lemma expo_tmul (c1 c26 c52 s t : ℝ) (u v : V) :
    expo c1 c26 c52 ((s • u) ⊗ₜ (t • v)) = (s * t) • expo c1 c26 c52 (u ⊗ₜ v) := by
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, expo,
    map_smul (jetHom (c1, c26, c52))]
  exact map_smul toC _ _

/-- The values of the jet edge operator lie in `Str₊(J)`. -/
theorem GamJet_mem (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) : InStrP (GamJet c1 c26 c52 θ) := by
  rw [GamJet_eq]; exact inStrP_exp_str (jetHom (c1, c26, c52) θ).2

/-- **Construction 6.24**, the bidegrees: the exponent of `Γ^jet_c((s u) ⊗ (t v))` is `s t` times
the exponent at `u ⊗ v`. So the jet edge is the convergent series with the terms
`s^m t^m X^m / m!`, where `X` is the exponent at `u ⊗ v`, and has terms only in the bidegrees
`(m, m)`. -/
theorem jet_edge_bidegrees (c1 c26 c52 s t : ℝ) (u v : V) :
    GamJet c1 c26 c52 ((s • u) ⊗ₜ (t • v)) = exp ((s * t) • expo c1 c26 c52 (u ⊗ₜ v)) ∧
    HasSum (fun m : ℕ => (s ^ m * t ^ m) • ((m.factorial : ℝ)⁻¹ • expo c1 c26 c52 (u ⊗ₜ v) ^ m))
      (GamJet c1 c26 c52 ((s • u) ⊗ₜ (t • v))) := by
  have h : GamJet c1 c26 c52 ((s • u) ⊗ₜ (t • v)) = exp ((s * t) • expo c1 c26 c52 (u ⊗ₜ v)) := by
    rw [GamJet_eq, expo_tmul]
  refine ⟨h, ?_⟩
  rw [h]
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _).congr_fun fun m => ?_
  rw [smul_pow, mul_pow, smul_comm]

lemma jet3_GamJet (c1 c26 c52 : ℝ) (u v : V) :
    Jet3 (fun p => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) 1 (expo c1 c26 c52 (u ⊗ₜ v))
      0 0 := by
  simp only [GamJet_eq, expo_tmul]
  refine Jet3.exp ?_
  simpa [Jet3] using isBigO_zero _ _

/-! ### The interaction residue to degree three -/

section residue3

lemma expJ_eq_exp (x : J) : expJ x = exp (Lam x) 1 := by
  have h := expJ_smul 1 x
  rw [one_smul, one_smul] at h
  exact h

lemma resid_eq (q k : J) (hq : q ∈ Om) (hk : k ∈ Om) : resid q k =
    (1 / 2 : ℝ) • ((toC (P (sqrtJ q)) - 1) (k - 1) + (toC (P (sqrtJ k)) - 1) (q - 1)) := by
  have h1 := P_sqrtJ_one hq
  have h2 := P_sqrtJ_one hk
  simp only [_root_.sub_apply, map_sub, toC_apply, _root_.one_apply_eq_self, h1, h2, resid]
  module

/-- `Δ(exp_J(s u), exp_J(t v)) = s t u∘v + ¼ s² t (u∘(u∘v) + (u∘u)∘v) + …` to degree three. -/
theorem jet3_resid (u v : J) : Jet3 (fun p => resid (qk u v p).1 (qk u v p).2) 0 (u * v)
    ((1 / 4 : ℝ) • (u * (u * v) + (u * u) * v)) ((1 / 4 : ℝ) • (v * (v * u) + (v * v) * u)) := by
  have eA : ∀ x : J, (fun p : ℝ × ℝ => (toC (P (sqrtJ (expJ (p.1 • x)))) - 1) -
      (p.1 • Lam x + p.1 ^ 2 • (1 / 2 : ℝ) • (Lam x * Lam x))) =O[𝓝 0] fun p => ‖p‖ ^ 3 :=
    fun x => (exp_coord (Lam x) (φ := fun p => p.1) norm_fst_le).congr_left fun p => by
      rw [P_sqrtJ_expJ, map_smul, map_smul]; rfl
  have eb : ∀ x : J, (fun p : ℝ × ℝ => (expJ (p.2 • x) - 1) -
      (p.2 • x + p.2 ^ 2 • (1 / 2 : ℝ) • (x * x))) =O[𝓝 0] fun p => ‖p‖ ^ 3 := fun x => by
    have h := ((ContinuousLinearMap.apply ℝ J (1 : J)).isBigO_comp _ _).trans
      (exp_coord (Lam x) (φ := fun p => p.2) norm_snd_le)
    refine h.congr_left fun p => ?_
    rw [expJ_eq_exp, map_smul]
    change (exp (p.2 • Lam x) - 1 - (p.2 • Lam x + p.2 ^ 2 • (1 / 2 : ℝ) • (Lam x * Lam x))) 1 = _
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.one_apply_eq_self,
      mul_apply_eq_comp, Lam_apply, mul_one]
  have h1 := jet3_apply (eA u) (eb v)
  have h2 := (jet3_apply (eA v) (eb u)).swap
  have h3 := (h1.add h2).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ J)
  have e : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ J) (0 + 0) = 0 := by rw [add_zero, map_zero]
  have e1 : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ J) (Lam u v + Lam v u) = u * v := by
    change (1 / 2 : ℝ) • (u * v + v * u) = _
    rw [mul_comm v u]; module
  have e2 : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ J) (((1 / 2 : ℝ) • (Lam u * Lam u)) v +
      Lam v ((1 / 2 : ℝ) • (u * u))) = (1 / 4 : ℝ) • (u * (u * v) + (u * u) * v) := by
    change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (u * (u * v)) + v * ((1 / 2 : ℝ) • (u * u))) = _
    rw [mul_smul_comm, mul_comm v]; module
  have e3 : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ J) (Lam u ((1 / 2 : ℝ) • (v * v)) +
      ((1 / 2 : ℝ) • (Lam v * Lam v)) u) = (1 / 4 : ℝ) • (v * (v * u) + (v * v) * u) := by
    change (1 / 2 : ℝ) • (u * ((1 / 2 : ℝ) • (v * v)) + (1 / 2 : ℝ) • (v * (v * u))) = _
    rw [mul_smul_comm, mul_comm u]; module
  rw [e, e1, e2, e3] at h3
  refine h3.congr (Eventually.of_forall fun p => ?_)
  rw [resid_eq _ _ (qk_mem u v p).1 (qk_mem u v p).2]
  rfl

/-- The terms of degree three of `a = ⅓ tr Δ`: the coefficient of `s² t` is
`⅙ ⟨u ∘ u, v⟩ = ½ d_N(u, u, v)`. -/
theorem jet3_residA (u v : V) :
    Jet3 (fun p => residA (qk (u : J) v p).1 (qk (u : J) v p).2) 0 (1 / 3 * ⟪(u : J), v⟫)
      (1 / 6 * ⟪(u : J) * u, v⟫) (1 / 6 * ⟪(v : J) * v, u⟫) ∧
    1 / 6 * ⟪(u : J) * u, (v : J)⟫ = 1 / 2 * dN (u : J) u v := by
  have h := (jet3_resid (u : J) v).clm (LinearMap.toContinuousLinearMap ((1 / 3 : ℝ) • tr))
  have t : ∀ x y : J, (LinearMap.toContinuousLinearMap ((1 / 3 : ℝ) • tr))
      ((1 / 4 : ℝ) • (x * (x * y) + (x * x) * y)) = 1 / 6 * ⟪x * x, y⟫ := fun x y => by
    change 1 / 3 * tr ((1 / 4 : ℝ) • (x * (x * y) + (x * x) * y)) = _
    rw [map_smul, map_add, ← inner_eq, ← inner_eq, inner_mul_left x x y, smul_eq_mul]
    ring
  have t1 : (LinearMap.toContinuousLinearMap ((1 / 3 : ℝ) • tr)) ((u : J) * v) =
      1 / 3 * ⟪(u : J), v⟫ := by rw [inner_eq]; rfl
  rw [t, t, t1, map_zero] at h
  refine ⟨h, ?_⟩
  have h1 := d_eq u u v
  rw [dV, Submodule.coe_inner, coe_vm, inner_sub_left, real_inner_smul_left, inner_one_left,
    tr_coe, mul_zero, sub_zero] at h1
  rw [h1]; ring

/-- The terms of degree three of `x = Π_V Δ`. -/
theorem jet3_residX (u v : V) :
    Jet3 (fun p => (residX (qk (u : J) v p).1 (qk (u : J) v p).2 : J)) 0 (vm u v : J)
      ((1 / 4 : ℝ) • (pi0 ((u : J) * (u * v) + (u * u) * v) : J))
      ((1 / 4 : ℝ) • (pi0 ((v : J) * (v * u) + (v * v) * u) : J)) := by
  have h := (jet3_resid (u : J) v).clm (iV.comp pV)
  have e : ∀ y : J, (iV.comp pV) y = (pi0 y : J) := fun y => rfl
  simp only [e, map_smul, Submodule.coe_smul, map_zero, Submodule.coe_zero] at h
  rw [jet_residX u v |>.unique h.jet11 |>.2]
  exact h

end residue3

/-! ### The polar-completed edge to degree three -/

/-- The coefficient of `s² t` of `Γ_c(exp_J(s u), exp_J(t v))`:
`(c₁/(6√78)) ⟨u ∘ u, v⟩ I + (c₂₆/(4√7)) L_x` with `x = Π_V(u ∘ (u ∘ v) + (u ∘ u) ∘ v)`. -/
noncomputable def cubicGam (c1 c26 : ℝ) (u v : V) : J →L[ℝ] J :=
  (c1 / (6 * √78) * ⟪(u : J) * u, v⟫) • 1 +
    (c26 / (4 * √7)) • toC (L (pi0 ((u : J) * (u * v) + (u * u) * v) : J))

section edge

variable (c1 c26 c52 : ℝ) {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J} (hξ : IsLift D ξ)
  (hD : D ∈ 𝓝 ((1 : J), (1 : J))) (hc : ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1))

include hξ hD hc

/-- The compact factor of `Γ_c` has no term of degree three, since `ξ` is even. -/
lemma jet3_rot (u v : V) : ∃ w, Jet3 (fun p => pairRot c52 ξ (qk (u : J) v p).1 (qk (u : J) v p).2)
    1 w 0 0 := by
  obtain ⟨K, -, -, h1, -, -, h2⟩ := compact_factor (u : J) v
  have h3 : Jet3 K 0 ((1 / 2 : ℝ) • toC (br (u : J) v)) 0 0 := h2.congr_left fun p => by
    rw [zero_add, smul_zero, smul_zero, add_zero, add_zero, smul_smul, mul_comm (p.1 * p.2)]
  have h4 := (h3.clm ((2 * c52 / 3) • ContinuousLinearMap.id ℝ (J →L[ℝ] J)))
  rw [map_zero] at h4
  refine ⟨_, h4.exp.congr ?_⟩
  filter_upwards [lift_eventually hξ hD hc (u : J) v, h1,
    h3.jet11.tendsto.eventually logOne_exp] with p e1 e2 e3
  rw [pairRot, e1]
  have e4 : F4.toCLM (Uc (qk (u : J) v p).1 (qk (u : J) v p).2) = exp (K p) := e2
  rw [e4, e3]; rfl

/-- `Γ_c(exp_J(s u), exp_J(t v))` to total degree three. -/
theorem jet3_Gam (u v : V) :
    Jet3 (fun p => Gam c1 c26 c52 ξ (qk (u : J) v p).1 (qk (u : J) v p).2) 1
      (expo c1 c26 c52 (u ⊗ₜ v)) (cubicGam c1 c26 u v) (cubicGam c1 c26 v u) := by
  have hd := ((jet3_residA u v).1.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight
    ((c1 / √78) • (1 : J →L[ℝ] J))))
  rw [map_zero] at hd
  have hs := (jet3_residX u v).clm ((c26 / √7) • Lam)
  rw [map_zero] at hs
  obtain ⟨w, hr⟩ := jet3_rot c52 hξ hD hc u v
  have hd' : Jet3 (fun p => pairDil c1 (qk (u : J) v p).1 (qk (u : J) v p).2) 1 _ _ _ :=
    hd.exp.congr (Eventually.of_forall fun p => by
      simp only [pairDil, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_smul]
      rw [mul_comm])
  have hs' : Jet3 (fun p => pairShape c26 (qk (u : J) v p).1 (qk (u : J) v p).2) 1 _ _ _ :=
    hs.exp.congr (Eventually.of_forall fun p => by
      rw [pairShape, P_expJ, map_smul, map_smul, smul_smul]
      change exp ((c26 / √7) • toC (L _)) = _
      congr 2
      field_simp)
  have h := (hd'.mul hs').mul hr
  have e := h.jet11.unique (jet_Gam c1 c26 c52 hξ hD hc u v)
  rw [← expo_eq] at e
  rw [e.2, add_zero, add_zero] at h
  have k : ∀ x y : V, ((ContinuousLinearMap.id ℝ ℝ).smulRight ((c1 / √78) • (1 : J →L[ℝ] J)))
      (1 / 6 * ⟪(x : J) * x, y⟫) + ((c26 / √7) • Lam)
        ((1 / 4 : ℝ) • (pi0 ((x : J) * (x * y) + (x * x) * y) : J)) = cubicGam c1 c26 x y := by
    intro x y
    rw [cubicGam, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul,
      map_smul]
    have e2 : ∀ z : J, ((c26 / √7) • Lam) z = (c26 / √7) • toC (L z) := fun z => rfl
    rw [e2, smul_smul]
    congr 2 <;> field_simp
  rw [k, k] at h
  exact h

/-- **Construction 6.24.** Let `ξ` be a lift of the compact factor that is defined near `(e, e)` and
continuous there, and `u, v` in `V`.

* The jet edge `Γ^jet_c(θ)` lies in `Str₊(J)` for every pair tensor `θ`.
* The mixed derivative of `Γ^jet_c((s u) ⊗ (t v))` at the origin is its exponent at `u ⊗ v`, which
  is also the mixed derivative of `Γ_c(exp_J(s u), exp_J(t v))`.
* The jet edge has no terms of total degree three, and `Γ_c(exp_J(s u), exp_J(t v))` has the
  coefficient `(c₁/(6√78)) ⟨u ∘ u, v⟩ I + (c₂₆/(4√7)) L_x`, `x = Π_V(u ∘ (u ∘ v) + (u ∘ u) ∘ v)`, at
  `s² t`, and the same with `u` and `v` exchanged at `s t²`.
* So the two edges agree through total degree three for all `u, v` in `V` if and only if
  `c₁ = c₂₆ = 0`. -/
theorem jet_edge :
    (∀ θ, InStrP (GamJet c1 c26 c52 θ)) ∧
    (∀ u v : V, mix (fun p => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) =
        c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))) ∧
      mix (fun p => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) =
        mix (fun p => Gam c1 c26 c52 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))))) ∧
    (∀ u v : V, Jet3 (fun p => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) 1
        (expo c1 c26 c52 (u ⊗ₜ v)) 0 0 ∧
      Jet3 (fun p => Gam c1 c26 c52 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) 1
        (expo c1 c26 c52 (u ⊗ₜ v)) (cubicGam c1 c26 u v) (cubicGam c1 c26 v u)) ∧
    ((∀ u v : V, (fun p : ℝ × ℝ => Gam c1 c26 c52 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))) -
        GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) =O[𝓝 0] fun p => ‖p‖ ^ 4) ↔
      c1 = 0 ∧ c26 = 0) := by
  have hj := jet3_GamJet c1 c26 c52
  have hG := jet3_Gam c1 c26 c52 hξ hD hc
  have an : ∀ u v : V, AnalyticAt ℝ
      (fun p : ℝ × ℝ => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) 0 := fun u v => by
    simp only [GamJet_eq, expo_tmul]
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
      ((analyticAt_fst.mul analyticAt_snd).smul analyticAt_const)
  refine ⟨GamJet_mem c1 c26 c52, fun u v => ⟨?_, ?_⟩, fun u v => ⟨hj u v, hG u v⟩, ?_, ?_⟩
  · rw [← expo_eq]; exact (hj u v).jet11.mix_eq (an u v)
  · rw [(hj u v).jet11.mix_eq (an u v)]
    exact ((hG u v).jet11.mix_eq (an_Gam c1 c26 c52 hξ hD hc u v)).symm
  · intro h
    have h1 : ∀ u v : V, cubicGam c1 c26 u v = 0 := fun u v => by
      have h2 : Jet3 (fun p => Gam c1 c26 c52 ξ (qk (u : J) v p).1 (qk (u : J) v p).2) 1
          (expo c1 c26 c52 (u ⊗ₜ v)) 0 0 :=
        (IsBigO.add (h u v) (hj u v)).congr_left fun p => by simp only [qk]; abel
      exact ((hG u v).unique h2).2.2.1
    have hu : tr (diag ![2, -1, -1]) = 0 := by rw [tr_diag]; norm_num [Fin.sum_univ_three]
    let u : V := ⟨diag ![2, -1, -1], hu⟩
    have h3 : cubicGam c1 c26 u u 1 = 0 := by rw [h1]; rfl
    have h4 : ((u : J) * (u * u) + (u * u) * u) = diag ![16, -2, -2] := by
      change AlbertPairChannels.diag ![2, -1, -1] * (_ * _) + (_ * _) * _ = _
      rw [show (u : J) = AlbertPairChannels.diag ![2, -1, -1] from rfl]
      simp only [diag_mul_diag]
      refine J.ext (fun k => ?_) fun k => ?_
      · simp only [J.dg_add, dg_diag, Pi.mul_apply]; fin_cases k <;> norm_num
      · simp
    have h5 : ⟪(u : J) * u, (u : J)⟫ = 6 := by
      change ⟪AlbertPairChannels.diag ![2, -1, -1] * _, _⟫ = _
      rw [inner_eq, diag_mul_diag, diag_mul_diag, tr_diag, Fin.sum_univ_three]
      simp; norm_num
    rw [cubicGam, h4, h5] at h3
    simp only [_root_.add_apply, _root_.smul_apply, _root_.one_apply_eq_self, toC_apply, L_apply,
      mul_one] at h3
    have h78 : √78 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h7 : √7 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h6 := congrArg tr h3
    simp only [map_add, map_smul, tr_one, tr_coe, smul_eq_mul, mul_zero, add_zero, map_zero] at h6
    have h8 : c1 = 0 := by
      have h9 : c1 / (6 * √78) = 0 := by linarith
      rcases div_eq_zero_iff.1 h9 with h | h
      · exact h
      · exact absurd h (mul_ne_zero (by norm_num) h78)
    refine ⟨h8, ?_⟩
    rw [h8, zero_div, zero_mul, zero_smul, zero_add, coe_pi0, tr_diag] at h3
    have h9 := congrArg (fun x : J => x.dg 0) h3
    simp [Fin.sum_univ_three] at h9
    exact h9.resolve_right (by norm_num)
  · rintro ⟨rfl, rfl⟩ u v
    have z : ∀ x y : V, cubicGam 0 0 x y = 0 := fun x y => by
      rw [cubicGam, zero_div, zero_mul, zero_smul, zero_div, zero_smul, add_zero]
    have h2 := hG u v
    rw [z, z] at h2
    exact (IsBigO.sub h2 (hj u v)).congr_left fun p => by simp only [qk]; abel

end edge

/-! ### Three separate exponentials -/

/-- The three exponents of the separate exponentials, one for each channel. -/
noncomputable def expoR (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) : Fin 3 → (J →L[ℝ] J) :=
  ![c1 • toC (Biso1 (projR 0 θ)), c26 • toC (Biso26 (projR 1 θ)), c52 • toC (Biso52 (projR 2 θ))]

/-- The three exponentials `exp(c_R B_R Π_R θ)`, multiplied in the order `π`. -/
noncomputable def GamSep (c1 c26 c52 : ℝ) (π : Equiv.Perm (Fin 3)) (θ : V ⊗[ℝ] V) : J →L[ℝ] J :=
  exp (expoR c1 c26 c52 θ (π 0)) * exp (expoR c1 c26 c52 θ (π 1)) * exp (expoR c1 c26 c52 θ (π 2))

lemma expoR_eq (c1 c26 c52 : ℝ) (i : Fin 3) : ∃ a b c : ℝ,
    ∀ θ, expoR c1 c26 c52 θ i = expo a b c θ := by
  fin_cases i
  · exact ⟨c1, 0, 0, fun θ => by rw [expo_eq]; simp [expoR]⟩
  · exact ⟨0, c26, 0, fun θ => by rw [expo_eq]; simp [expoR]⟩
  · exact ⟨0, 0, c52, fun θ => by rw [expo_eq]; simp [expoR]⟩

/-- **Construction 6.24**, with the three separate exponentials in any order: the values lie in
`Str₊(J)`, the mixed bilinear jet is the same sum as for the single exponential, and there are no
terms of the bidegrees `(2,1)` and `(1,2)`. -/
theorem jet_edge_ordered (c1 c26 c52 : ℝ) (π : Equiv.Perm (Fin 3)) :
    (∀ θ, InStrP (GamSep c1 c26 c52 π θ)) ∧ ∀ u v : V,
      Jet3 (fun p => GamSep c1 c26 c52 π ((p.1 • u) ⊗ₜ (p.2 • v))) 1
        (expo c1 c26 c52 (u ⊗ₜ v)) 0 0 ∧
      mix (fun p => GamSep c1 c26 c52 π ((p.1 • u) ⊗ₜ (p.2 • v))) =
        c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))) := by
  have h1 : ∀ i θ, InStrP (exp (expoR c1 c26 c52 θ i)) := fun i θ => by
    obtain ⟨a, b, c, h⟩ := expoR_eq c1 c26 c52 i
    rw [h, ← GamJet_eq]; exact GamJet_mem a b c θ
  have h2 : ∀ i (u v : V), Jet3 (fun p => exp (expoR c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v)) i)) 1
      (expoR c1 c26 c52 (u ⊗ₜ v) i) 0 0 := fun i u v => by
    obtain ⟨a, b, c, h⟩ := expoR_eq c1 c26 c52 i
    simp only [h, ← GamJet_eq]; exact jet3_GamJet a b c u v
  have h3 : ∀ i (u v : V), AnalyticAt ℝ
      (fun p : ℝ × ℝ => exp (expoR c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v)) i)) 0 := fun i u v => by
    obtain ⟨a, b, c, h⟩ := expoR_eq c1 c26 c52 i
    simp only [h, expo_tmul]
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
      ((analyticAt_fst.mul analyticAt_snd).smul analyticAt_const)
  have h4 : ∀ u v : V, expoR c1 c26 c52 (u ⊗ₜ v) (π 0) + expoR c1 c26 c52 (u ⊗ₜ v) (π 1) +
      expoR c1 c26 c52 (u ⊗ₜ v) (π 2) = expo c1 c26 c52 (u ⊗ₜ v) := fun u v => by
    have h := Equiv.sum_comp π (expoR c1 c26 c52 (u ⊗ₜ v))
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    rw [h, expo_eq]; rfl
  refine ⟨fun θ => ((h1 _ θ).mul (h1 _ θ)).mul (h1 _ θ), fun u v => ?_⟩
  have h5 : Jet3 (fun p => GamSep c1 c26 c52 π ((p.1 • u) ⊗ₜ (p.2 • v))) 1
      (expo c1 c26 c52 (u ⊗ₜ v)) 0 0 := by
    have h := ((h2 (π 0) u v).mul (h2 (π 1) u v)).mul (h2 (π 2) u v)
    simp only [add_zero] at h
    rw [h4] at h
    exact h
  refine ⟨h5, ?_⟩
  rw [← expo_eq]
  exact h5.jet11.mix_eq (((h3 _ u v).mul (h3 _ u v)).mul (h3 _ u v))

end AlbertEdgeTransport
