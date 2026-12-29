/-
"Softmax Beyond the Simplex", Sections 9.2 and 9.3: effect normalization (Proposition 9.1), the
polar factorization of effect normalization and the cocycle (Theorem 9.2), the diagonal case
(Proposition 9.3(a)), and the transporter as a function on the projectivized cone (Proposition 9.7).

The paper quotes `Stab_G(e) = Aut(J)` and the fact that `P(a)` preserves the cone; both are proved
in `Quadratic.lean`.
-/
import GibbsChart.Frameless
import GibbsChart.Quadratic

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {ι m : Type*} [Fintype ι] [Fintype m]

/-! ### Effect normalization, Proposition 9.1 -/

/-- The normalized effects `E_j = P(S^{-1/2}) A_j` with `S = ∑ A_j`. -/
noncomputable def effect (A : m → J) (j : m) : J := P (jisqrt (∑ i, A i)) (A j)

/-- The effects of a transported family are the transported effects. -/
theorem effect_equivariant (g : JAut J) (A : m → J) (j : m) :
    effect (fun i => g.1 (A i)) j = g.1 (effect A j) := by
  rw [effect, effect, ← map_sum, ← g.map_jisqrt, g.map_P]

variable [TraceForm J]

/-- Proposition 9.1: the effects lie in the closed cone and sum to `e`, and their pairings with a
state are nonnegative and sum to one. -/
theorem effect_normalization {A : m → J} (hA : ∀ j, A j ∈ cone J) (hS : ∑ j, A j ∈ ocone J) :
    (∀ j, effect A j ∈ cone J) ∧ ∑ j, effect A j = e ∧
      ∀ ρ ∈ state J, (∀ j, 0 ≤ ⟪ρ, effect A j⟫_ℝ) ∧ ∑ j, ⟪ρ, effect A j⟫_ℝ = 1 := by
  have h1 : ∀ j, effect A j ∈ cone J := fun j => P_mem_cone _ (hA j)
  have h2 : ∑ j, effect A j = e := by
    simp only [effect]; rw [← map_sum, P_jisqrt_self hS]
  refine ⟨h1, h2, fun ρ hρ => ⟨fun j => inner_nonneg_of_cone hρ.1 (h1 j), ?_⟩⟩
  rw [← inner_sum, h2]; exact hρ.2

/-- Proposition 9.1: `P(S^{-1/2})` is a cone automorphism that maps `S` to `e`, and it is
self-adjoint and positive definite. -/
theorem effect_operator {S : J} (hS : S ∈ ocone J) :
    (sec S hS)⁻¹ ∈ coneGroup J ∧ (sec S hS)⁻¹ S = e ∧ (P (jisqrt S)).IsSymmetric ∧
      ∀ v, v ≠ 0 → 0 < ⟪P (jisqrt S) v, v⟫_ℝ :=
  ⟨inv_mem (sec_mem_coneGroup S hS), P_jisqrt_self hS, P_symmetric _, fun _ hv =>
    inner_P_pos (jisqrt_mem_ocone hS) hv⟩

/-- Proposition 9.1: `P(S^{-1/2})` is the only cone automorphism that maps `S` to `e` and is
self-adjoint and positive definite. -/
theorem effect_unique {S : J} (hS : S ∈ ocone J) {g : J ≃ₗ[ℝ] J} (hg : g ∈ coneGroup J)
    (hgS : g S = e) (hs : g.toLinearMap.IsSymmetric) (hp : ∀ v, v ≠ 0 → 0 < ⟪g v, v⟫_ℝ) :
    g.toLinearMap = P (jisqrt S) := by
  have h1 : g * sec S hS ∈ autGroup J := by
    refine mem_autGroup_of_coneGroup (mul_mem hg (sec_mem_coneGroup S hS)) ?_
    change g (P (jsqrt S) e) = e
    rw [P_jsqrt_e (ocone_subset hS), hgS]
  have h2 : ∀ x y, ⟪g (P (jsqrt S) x), g (P (jsqrt S) y)⟫_ℝ = ⟪x, y⟫_ℝ :=
    JAut.inner_map_map ⟨_, h1⟩
  refine eq_of_sq_eq hs hp (effect_operator hS).2.2.2 (LinearMap.ext fun x => ?_)
  refine ext_inner_right ℝ fun y => ?_
  have h3 := h2 (P (jisqrt S) x) (P (jisqrt S) y)
  rw [P_jsqrt_jisqrt_apply hS, P_jsqrt_jisqrt_apply hS] at h3
  change ⟪g (g x), y⟫_ℝ = ⟪P (jisqrt S) (P (jisqrt S) x), y⟫_ℝ
  rw [inner_P (jisqrt S), ← h3]
  exact hs (g x) y

/-! ### The polar transporter, Theorem 9.2 -/

omit [TraceForm J] in
variable (J) in
/-- The aggregate score `S(q, K) = P(q^{1/2}) K`. -/
noncomputable def score (q K : J) : J := P (jsqrt q) K

/-- The polar transporter `U(q, K) = P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})` with `S = P(q^{1/2}) K`, as
a linear operator. -/
noncomputable def transporter (q K : J) : J →ₗ[ℝ] J :=
  P (jisqrt (score J q K)) ∘ₗ P (jsqrt q) ∘ₗ P (jsqrt K)

lemma score_mem {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) : score J q K ∈ ocone J :=
  P_jsqrt_mem_ocone hq hK

omit [TraceForm J] in
lemma transporter_apply (q K x : J) :
    transporter q K x = P (jisqrt (score J q K)) (P (jsqrt q) (P (jsqrt K) x)) := rfl

/-- The action of `G` on `Ω`. -/
def coneAct (g : coneGroup J) (x : ocone J) : ocone J :=
  ⟨g.1 x, (mem_coneGroup_iff_ocone.1 g.2 x).2 x.2⟩

/-- The positive section `s_x = P(x^{1/2})`, as an element of `G`. -/
noncomputable def secG (x : ocone J) : coneGroup J := ⟨sec x.1 x.2, sec_mem_coneGroup x.1 x.2⟩

/-- `s_x e = x`: the map `x ↦ s_x` is a section of `G → Ω`, `g ↦ g e`. -/
lemma secG_e (x : ocone J) : (secG x).1 e = x := P_jsqrt_e (ocone_subset x.2)

/-- The cocycle `κ(g, x) = s_{gx}⁻¹ g s_x`, an element of `Aut(J)`. -/
noncomputable def kappa (g : coneGroup J) (x : ocone J) : JAut J :=
  ⟨(sec (coneAct g x).1 (coneAct g x).2)⁻¹ * g.1 * sec x.1 x.2, by
    refine mem_autGroup_of_coneGroup (mul_mem (mul_mem (inv_mem (sec_mem_coneGroup _ _)) g.2)
      (sec_mem_coneGroup _ _)) ?_
    change P (jisqrt (g.1 x.1)) (g.1 (P (jsqrt x.1) e)) = e
    rw [P_jsqrt_e (ocone_subset x.2)]
    exact P_jisqrt_self (coneAct g x).2⟩

lemma kappa_apply (g : coneGroup J) (x : ocone J) (y : J) :
    (kappa g x).1 y = P (jisqrt (g.1 x.1)) (g.1 (P (jsqrt x.1) y)) := rfl

/-- The polar transporter of two elements of the open cone as an element of `Aut(J)`,
`U(q, K) = κ(P(q^{1/2}), K)`. -/
noncomputable def Ut (q K : ocone J) : JAut J := kappa (secG q) K

/-- Theorem 9.2: `U(q, K)` is an automorphism of `J`. -/
@[simp] theorem Ut_apply (q K : ocone J) (x : J) : (Ut q K).1 x = transporter q.1 K.1 x := rfl

lemma Ut_toLinearMap (q K : ocone J) : (Ut q K).1.toLinearMap = transporter q.1 K.1 :=
  LinearMap.ext fun x => Ut_apply q K x

/-- Theorem 9.2, `U(q, K) ∈ Aut(J)`, without subtypes. -/
theorem transporter_mul {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) (x y : J) :
    transporter q K (x ∘ⱼ y) = transporter q K x ∘ⱼ transporter q K y :=
  (Ut ⟨q, hq⟩ ⟨K, hK⟩).map_mul x y

/-- Theorem 9.2, the sums and the transport identity: for keys `k_j` in the closed cone with
`K = ∑ k_j ∈ Ω`, the scores `A_j = P(q^{1/2}) k_j` and the effects `E_j`, `Ê_j` of the two families,
`∑ Ê_j = ∑ E_j = e` and `E_j = U(q, K) Ê_j`. -/
theorem transport_effects {q : J} (hq : q ∈ ocone J) {k : m → J} (hK : ∑ j, k j ∈ ocone J) :
    ∑ j, P (jsqrt q) (k j) = score J q (∑ j, k j) ∧ ∑ j, effect k j = e ∧
      ∑ j, effect (fun i => P (jsqrt q) (k i)) j = e ∧
      ∀ j, effect (fun i => P (jsqrt q) (k i)) j = transporter q (∑ j, k j) (effect k j) := by
  have h1 : ∑ j, P (jsqrt q) (k j) = score J q (∑ j, k j) := by rw [score, map_sum]
  refine ⟨h1, ?_, ?_, fun j => ?_⟩
  · simp only [effect]; rw [← map_sum, P_jisqrt_self hK]
  · simp only [effect]; rw [← map_sum, h1, P_jisqrt_self (score_mem hq hK)]
  · rw [effect, effect, transporter_apply, P_jsqrt_jisqrt_apply hK, h1]

/-- Theorem 9.2, the left polar decomposition `P(q^{1/2}) P(K^{1/2}) = P(S^{1/2}) U(q, K)`. The
factor `P(S^{1/2})` is self-adjoint and positive definite and `U(q, K)` is orthogonal. -/
theorem polar_factorization {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) :
    P (jsqrt q) ∘ₗ P (jsqrt K) = P (jsqrt (score J q K)) ∘ₗ transporter q K ∧
      (P (jsqrt (score J q K))).IsSymmetric ∧
      (∀ v, v ≠ 0 → 0 < ⟪P (jsqrt (score J q K)) v, v⟫_ℝ) ∧
      ∀ x y, ⟪transporter q K x, transporter q K y⟫_ℝ = ⟪x, y⟫_ℝ := by
  refine ⟨LinearMap.ext fun x => ?_, P_symmetric _,
    fun v hv => inner_P_pos (jsqrt_mem_ocone (score_mem hq hK)) hv,
    (Ut ⟨q, hq⟩ ⟨K, hK⟩).inner_map_map⟩
  exact (P_jsqrt_jisqrt_apply (score_mem hq hK) _).symm

omit [TraceForm J] in
/-- Theorem 9.2, equivariance: `U(gq, gK) = g U(q, K) g⁻¹`. -/
theorem transporter_equivariant (g : JAut J) (q K x : J) :
    transporter (g.1 q) (g.1 K) x = g.1 (transporter q K (g⁻¹.1 x)) := by
  simp only [transporter_apply, score, g.map_P, g.map_jsqrt, g.map_jisqrt, JAut.coe_apply_inv]

omit [TraceForm J] in
lemma score_equivariant (g : JAut J) (q K : J) : score J (g.1 q) (g.1 K) = g.1 (score J q K) := by
  simp only [score, g.map_P, g.map_jsqrt]

/-- The action of `Aut(J)` on `Ω`. -/
def JAut.act (g : JAut J) (x : ocone J) : ocone J := ⟨g.1 x, g.map_mem_ocone x.2⟩

theorem Ut_equivariant (g : JAut J) (q K : ocone J) :
    Ut (g.act q) (g.act K) = g * Ut q K * g⁻¹ :=
  Subtype.ext (LinearEquiv.ext fun x => transporter_equivariant g q.1 K.1 x)

/-- Theorem 9.2, the cocycle identity `κ(g₁ g₂, x) = κ(g₁, g₂ x) κ(g₂, x)`. -/
theorem kappa_cocycle (g₁ g₂ : coneGroup J) (x : ocone J) :
    kappa (g₁ * g₂) x = kappa g₁ (coneAct g₂ x) * kappa g₂ x := by
  refine Subtype.ext (LinearEquiv.ext fun y => ?_)
  have h := P_jsqrt_jisqrt_apply (coneAct g₂ x).2 (g₂.1 (P (jsqrt x.1) y))
  exact (congrArg (fun z => P (jisqrt (g₁.1 (g₂.1 x.1))) (g₁.1 z)) h).symm

/-- Theorem 9.2, `U(q, K) = κ(P(q^{1/2}), K)`. -/
theorem Ut_eq_kappa (q K : ocone J) : Ut q K = kappa (secG q) K := rfl

/-! ### Diagonal pairs, Proposition 9.3(a) -/

omit [TraceForm J] in
lemma score_diag (F : Frame J ι) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    score J (F.diag a) (F.diag b) = F.diag (a * b) := by
  classical
  rw [score, jsqrt_diag, F.diag_def b, map_sum, F.diag_def (a * b)]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, F.P_diag_c, smul_smul, Real.mul_self_sqrt (ha i), Pi.mul_apply, mul_comm]

omit [TraceForm J] in
/-- Proposition 9.3(a): if `q` and `K` are diagonal in a common frame, then `U(q, K) = id`. -/
theorem transporter_diag (F : Frame J ι) {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    transporter (F.diag a) (F.diag b) = LinearMap.id := by
  rw [transporter, score_diag F fun i => (ha i).le, jsqrt_diag, jsqrt_diag, jisqrt_diag, P_diag_mul,
    P_diag_mul, ← P_e, ← F.diag_one]
  congr 2; funext i
  have h1 := (Real.sqrt_pos.2 (ha i)).ne'
  have h2 := (Real.sqrt_pos.2 (hb i)).ne'
  simp only [Pi.mul_apply, Pi.one_apply, Real.sqrt_mul (ha i).le]
  field_simp

/-- If the blocks of a frame vanish, every element is diagonal in it. -/
lemma Frame.exists_diag_of_frameless [LinearOrder ι] (F : Frame J ι)
    (h : ∀ i j, i ≠ j → F.blk i j = ⊥) (x : J) : ∃ a : ι → ℝ, x = F.diag a := by
  refine ⟨(F.coord.symm x).1, ?_⟩
  have h1 : (F.coord.symm x).2 = 0 := funext fun p =>
    Subtype.ext ((Submodule.eq_bot_iff _).1 (h _ _ p.ne) _ ((F.coord.symm x).2 p).2)
  conv_lhs => rw [← F.coord.apply_symm_apply x, ← Prod.mk.eta (p := F.coord.symm x), h1]
  rw [F.coord_apply]; simp

/-- Proposition 9.3(a): on a carrier `J ≅ ℝ^r` the transporter is the identity. -/
theorem transporter_simplicial (h : IsSimplicial J) {q K : J} (hq : q ∈ ocone J)
    (hK : K ∈ ocone J) : transporter q K = LinearMap.id := by
  have h1 : (∃ F : Frame J (Fin (rank J)), ∀ i j : Fin (rank J), i ≠ j → F.blk i j = ⊥) ↔
    IsSimplicial J := frameless_iff.out 4 6
  obtain ⟨F, hF⟩ := h1.2 h
  obtain ⟨a, rfl⟩ := F.exists_diag_of_frameless hF q
  obtain ⟨b, rfl⟩ := F.exists_diag_of_frameless hF K
  exact transporter_diag F (F.diag_mem_ocone.1 hq) (F.diag_mem_ocone.1 hK)

/-! ### The projectivized cone, Proposition 9.7 -/

omit [TraceForm J] in
/-- Proposition 9.7: `S(μq, λK) = μλ S(q, K)`. -/
theorem score_smul {μ : ℝ} (hμ : 0 < μ) (lam : ℝ) (q K : J) :
    score J (μ • q) (lam • K) = (μ * lam) • score J q K := by
  rw [score, score, jsqrt_smul hμ.le, P_smul, Real.sq_sqrt hμ.le, map_smul, LinearMap.smul_apply,
    smul_smul, mul_comm]

omit [TraceForm J] in
/-- Proposition 9.7: `U(μq, λK) = U(q, K)` for `μ, λ > 0`. -/
theorem transporter_smul {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 < lam) (q K : J) :
    transporter (μ • q) (lam • K) = transporter q K := by
  have h := mul_pos hμ hl
  rw [transporter, transporter, score_smul hμ, jsqrt_smul hμ.le, jsqrt_smul hl.le,
    jisqrt_smul h.le, P_smul, P_smul, P_smul, inv_pow, Real.sq_sqrt h.le, Real.sq_sqrt hμ.le,
    Real.sq_sqrt hl.le]
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
  rw [show lam * μ * (μ * lam)⁻¹ = 1 by field_simp, one_smul]

/-- Proposition 9.7: `U(q, K)` only depends on the states `π(q)` and `π(K)`. -/
theorem transporter_normalize [Nontrivial J] {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) :
    transporter (normalize q) (normalize K) = transporter q K :=
  transporter_smul (inv_pos.2 (tr_pos hq)) (inv_pos.2 (tr_pos hK)) q K

/-- The map `U : Ω/ℝ_{>0} × Ω/ℝ_{>0} = B° × B° → Aut(J)`. -/
noncomputable def UtState (p r : stateO J) : JAut J := Ut ⟨p.1, p.2.1⟩ ⟨r.1, r.2.1⟩

/-- Proposition 9.7: `U` descends along the normalization `π` to pairs of open states. -/
theorem Ut_descends [Nontrivial J] (q K : ocone J) :
    Ut q K = UtState ⟨normalize q.1, normalize_mem q.2⟩ ⟨normalize K.1, normalize_mem K.2⟩ :=
  Subtype.ext (LinearEquiv.ext fun x =>
    (LinearMap.congr_fun (transporter_normalize q.2 K.2) x).symm)

/-- The dilation `λ · id` with `λ > 0`, an element of `G`. -/
noncomputable def dilation (lam : ℝ) (h : 0 < lam) : coneGroup J :=
  ⟨LinearEquiv.smulOfNeZero ℝ J lam h.ne', fun x => by
    refine ⟨fun hx => ?_, fun hx => smul_mem_cone h.le hx⟩
    have h1 := smul_mem_cone (inv_pos.2 h).le hx
    rwa [LinearEquiv.smulOfNeZero_apply, smul_smul, inv_mul_cancel₀ h.ne', one_smul] at h1⟩

@[simp] lemma dilation_apply (lam : ℝ) (h : 0 < lam) (x : J) :
    (dilation lam h).1 x = lam • x := rfl

/-- The positive multiples of an element of `Ω`. -/
def smulO (lam : ℝ) (h : 0 < lam) (x : ocone J) : ocone J := ⟨lam • x.1, smul_mem_ocone h x.2⟩

/-- Proposition 9.7: the dilations are central in `G`, and the section satisfies `s_{λx} = λ s_x`.
-/
theorem dilation_central (lam : ℝ) (h : 0 < lam) (g : coneGroup J) (x : ocone J) :
    dilation lam h * g = g * dilation lam h ∧
      secG (smulO lam h x) = dilation lam h * secG x := by
  constructor
  · refine Subtype.ext (LinearEquiv.ext fun y => ?_)
    change lam • g.1 y = g.1 (lam • y)
    rw [map_smul]
  · refine Subtype.ext (LinearEquiv.ext fun y => ?_)
    change P (jsqrt (lam • x.1)) y = lam • P (jsqrt x.1) y
    rw [jsqrt_smul h.le, P_smul, Real.sq_sqrt h.le, LinearMap.smul_apply]

/-- Proposition 9.7: `κ(λ g, μ x) = κ(g, x)` for `λ, μ > 0`. -/
theorem kappa_projective {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) (g : coneGroup J) (x : ocone J) :
    kappa (dilation lam hl * g) (smulO μ hμ x) = kappa g x := by
  refine Subtype.ext (LinearEquiv.ext fun y => ?_)
  rw [kappa_apply, kappa_apply]
  change P (jisqrt (lam • g.1 (μ • x.1))) (lam • g.1 (P (jsqrt (μ • x.1)) y)) = _
  have h := mul_pos hl hμ
  have h1 : lam • g.1 (μ • x.1) = (lam * μ) • g.1 x.1 := by rw [map_smul, smul_smul]
  rw [h1, jisqrt_smul h.le, jsqrt_smul hμ.le, P_smul, P_smul, inv_pow,
    Real.sq_sqrt h.le, Real.sq_sqrt hμ.le]
  simp only [LinearMap.smul_apply, map_smul, smul_smul]
  rw [mul_inv_cancel₀ h.ne', one_smul]

/-- Proposition 9.7: `κ(λ id, x) = id`. -/
theorem kappa_dilation {lam : ℝ} (hl : 0 < lam) (x : ocone J) : kappa (dilation lam hl) x = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun y => ?_)
  rw [kappa_apply]
  change P (jisqrt (lam • x.1)) (lam • P (jsqrt x.1) y) = y
  rw [jisqrt_smul hl.le, P_smul, inv_pow, Real.sq_sqrt hl.le, map_smul, LinearMap.smul_apply,
    smul_smul, mul_inv_cancel₀ hl.ne', one_smul, P_jisqrt_jsqrt_apply x.2]

end GibbsChart
