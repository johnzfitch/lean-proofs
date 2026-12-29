/-
"Softmax Beyond the Simplex", Proposition 9.8: the Lie algebra of the cone group and the coupling of
the two channels.

The Lie algebra of `G(Ω)` is `𝔤 = {X | exp(tX) ∈ G(Ω) for all t}`. That it is closed under addition
is the Lie product formula, proved here because the group is given by the closed condition `gC = C`
for the closed cone. The splitting `X = L_a + D` with `a = X e` comes from the curve `κ(exp(tX), e)`
in `Aut(J)`, whose derivative at `0` is `X - L_{Xe}`. That every derivation is a sum of commutators
`[L_a, L_b]` is cited in the paper; here it follows from the Hilbert-Schmidt inner product: a
derivation `D` orthogonal to all `[L_a, L_b]` has `tr(L_{Da} L_b) = 0` for all `a, b`, so `D = 0`.
In (c) the mixed derivative is the derivative of a curve of derivations, hence skew, and it is
`-L_b L_a` plus a symmetric operator; this leaves `½ [L_a, L_b]`.
-/
import GibbsChart.Kernels

namespace GibbsChart

open scoped InnerProductSpace Topology ContDiff
open Finset Filter

/-! ### The Lie product formula -/

section Trotter
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
lemma norm_pow_sub_pow_le' {a b : 𝔸} {M : ℝ} (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * M ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have h2 : ‖a ^ n * (a - b)‖ ≤ M ^ (n + 1) * ‖a - b‖ := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine ((norm_pow_le a n).trans (pow_le_pow_left₀ (norm_nonneg _) ha n)).trans ?_
      exact pow_le_pow_right₀ hM n.le_succ
    have h3 : ‖(a ^ n - b ^ n) * b‖ ≤ n * M ^ (n + 1) * ‖a - b‖ := by
      refine (norm_mul_le _ _).trans
        ((mul_le_mul ih hb (norm_nonneg _) (by positivity)).trans_eq ?_)
      rw [pow_succ]; ring
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans_eq ?_)
    push_cast; ring

omit [CompleteSpace 𝔸] in
lemma norm_exp_le_exp (x : 𝔸) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ]
  refine tsum_of_norm_bounded (NormedSpace.expSeries_div_hasSum_exp ‖x‖) fun n => ?_
  rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

/-- The Lie product formula `exp(A + B) = lim (exp(A/n) exp(B/n))^n`. -/
theorem lie_product (A B : 𝔸) :
    Tendsto (fun n : ℕ => (NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  set c := ‖A‖ + ‖B‖ with hc
  set f : ℝ → 𝔸 := fun t => NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
    NormedSpace.exp (t • (A + B)) with hf
  have h1 : HasDerivAt f 0 0 := by
    have e1 : ∀ X : 𝔸, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := fun X => by
      have := hasDerivAt_exp_smul_const X (0 : ℝ)
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using this
    refine (((e1 A).fun_mul (e1 B)).fun_sub (e1 (A + B))).congr_deriv ?_
    simp
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) • f (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have e1 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ),
        (eventually_gt_atTop 0).mono fun n hn => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]; positivity⟩)
    refine e1.congr fun n => ?_
    simp [hf]
  have h3 : ∀ n : ℕ, 0 < n →
      ‖(NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n -
        NormedSpace.exp (A + B)‖ ≤ Real.exp c * ‖(n : ℝ) • f (n : ℝ)⁻¹‖ := fun n hn => by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have e0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
    have e1 : NormedSpace.exp (A + B) = NormedSpace.exp ((n : ℝ)⁻¹ • (A + B)) ^ n := by
      let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn',
        one_smul]
    have e2 : ∀ X : 𝔸, ‖NormedSpace.exp ((n : ℝ)⁻¹ • X)‖ ≤ Real.exp ((n : ℝ)⁻¹ * ‖X‖) := fun X => by
      refine (norm_exp_le_exp _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg e0]
    have e3 : ‖NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)‖ ≤
        Real.exp ((n : ℝ)⁻¹ * c) := by
      refine (norm_mul_le _ _).trans ((mul_le_mul (e2 A) (e2 B) (norm_nonneg _)
        (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add, ← mul_add]
    have e4 : ‖NormedSpace.exp ((n : ℝ)⁻¹ • (A + B))‖ ≤ Real.exp ((n : ℝ)⁻¹ * c) :=
      (e2 _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (norm_add_le _ _) e0))
    have e5 := norm_pow_sub_pow_le' (Real.one_le_exp (by positivity)) e3 e4 n
    rw [← e1, ← Real.exp_nat_mul, ← mul_assoc, mul_inv_cancel₀ hn', one_mul] at e5
    refine e5.trans_eq ?_
    rw [norm_smul, Real.norm_natCast]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    ((eventually_gt_atTop 0).mono h3) ?_
  simpa using h2.norm.const_mul (Real.exp c)

end Trotter

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J]

/-! ### The Lie algebra of the cone group -/

omit [EuclideanJordan J] in
lemma opExp_neg_apply (A : J →ₗ[ℝ] J) (x : J) : opExp (-A) (opExp A x) = x :=
  LinearMap.congr_fun (opExp_neg_mul A) x

/-- `exp(tX) ∈ G(Ω)` for all `t` exactly if all these operators map the closed cone into itself. -/
lemma expE_mem_coneGroup_iff {X : J →ₗ[ℝ] J} : (∀ t : ℝ, expE (t • X) ∈ coneGroup J) ↔
    ∀ t : ℝ, ∀ x ∈ cone J, opExp (t • X) x ∈ cone J := by
  refine ⟨fun h t x hx => (mem_coneGroup.1 (h t) x).2 hx, fun h t => mem_coneGroup.2 fun x =>
    ⟨fun hx => ?_, h t x⟩⟩
  have h1 := h (-t) _ hx
  rwa [neg_smul, expE_apply, opExp_neg_apply] at h1

variable [TraceForm J]

variable (J) in
/-- The Lie algebra `𝔤 = {X | exp(tX) ∈ G(Ω) for all t}` of the group of the cone. -/
noncomputable def coneLie : Submodule ℝ (J →ₗ[ℝ] J) where
  carrier := {X | ∀ t : ℝ, expE (t • X) ∈ coneGroup J}
  zero_mem' := expE_mem_coneGroup_iff.2 fun t x hx => by simpa using hx
  smul_mem' c X h t := by rw [smul_smul]; exact h _
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, expE_mem_coneGroup_iff] at hX hY ⊢
    intro t x hx
    rcases subsingleton_or_nontrivial J with hJ | hJ
    · rwa [Subsingleton.elim (opExp (t • (X + Y)) x) x]
    have : CompleteSpace J := FiniteDimensional.complete ℝ J
    have h1 := lie_product (clm (t • X)) (clm (t • Y))
    have h2 : clm (t • X) + clm (t • Y) = clm (t • (X + Y)) := by ext y; simp
    rw [h2] at h1
    refine isClosed_cone.mem_of_tendsto
      ((ContinuousLinearMap.apply ℝ J x).continuous.continuousAt.tendsto.comp h1)
      (Eventually.of_forall fun n => ?_)
    have h3 : ∀ (Z : J →ₗ[ℝ] J), (∀ s : ℝ, ∀ x ∈ cone J, opExp (s • Z) x ∈ cone J) → ∀ y ∈ cone J,
        NormedSpace.exp ((n : ℝ)⁻¹ • clm (t • Z)) y ∈ cone J := fun Z hZ y hy => by
      have h4 : ((n : ℝ)⁻¹ • clm (t • Z)) = clm (((n : ℝ)⁻¹ * t) • Z) := by
        ext y; simp [mul_smul]
      rw [h4]; exact hZ _ y hy
    have h5 : ∀ k : ℕ, ((NormedSpace.exp ((n : ℝ)⁻¹ • clm (t • X)) *
        NormedSpace.exp ((n : ℝ)⁻¹ • clm (t • Y))) ^ k) x ∈ cone J := fun k => by
      induction k with
      | zero => exact hx
      | succ k ih => rw [pow_succ']; exact h3 X hX _ (h3 Y hY _ ih)
    exact h5 n

lemma mem_coneLie {X : J →ₗ[ℝ] J} : X ∈ coneLie J ↔ ∀ t : ℝ, expE (t • X) ∈ coneGroup J := Iff.rfl

/-- `exp(tX)` as an element of the cone group. -/
noncomputable def coneExp {X : J →ₗ[ℝ] J} (hX : X ∈ coneLie J) (t : ℝ) : coneGroup J :=
  ⟨expE (t • X), hX t⟩

lemma coneExp_apply {X : J →ₗ[ℝ] J} (hX : X ∈ coneLie J) (t : ℝ) (x : J) :
    (coneExp hX t).1 x = opExp (t • X) x := rfl

/-- `Der(J) ⊆ 𝔤`. -/
lemma Der_le_coneLie : Der J ≤ coneLie J := fun _ hD t =>
  autGroup_le_coneGroup (expE_mem_autGroup ((Der J).smul_mem t hD))

/-- Proposition 9.8(a): `s_{exp_J a} = exp(L_a)`. -/
theorem secG_jexp (a : J) (x : J) : (secG ⟨jexp a, jexp_mem_ocone a⟩).1 x = opExp (L a) x := by
  change P (jsqrt (jexp a)) x = _
  rw [P_jsqrt_eq_opExp (jexp_mem_ocone a), jlog_jexp]

lemma L_mem_coneLie (a : J) : L a ∈ coneLie J := fun t => by
  have h : expE (t • L a) = (secG ⟨jexp (t • a), jexp_mem_ocone _⟩).1 := by
    ext x; rw [secG_jexp, map_smul]; rfl
  rw [h]; exact (secG _).2

/-- `q ↦ P(q^{-1/2})` as a map into the operators; its derivative at `e` is `h ↦ -L_h`. -/
lemma analyticAt_PL_jisqrt {q : J} (hq : q ∈ ocone J) :
    AnalyticAt ℝ (fun q : J => PL (jisqrt q)) q :=
  AnalyticAt.comp (g := PL) (analyticAt_PL (jisqrt q)) (analyticAt_jisqrt hq)

lemma PL_jisqrt_jexp (a : J) : PL (jisqrt (jexp a)) = clm (opExp (-L a)) := by
  rw [PL, P_jisqrt_eq_opExp (jexp_mem_ocone a), jlog_jexp]

lemma fderiv_PL_jisqrt (h : J) : fderiv ℝ (fun q : J => PL (jisqrt q)) e h = -clm (L h) := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have h1 : HasFDerivAt (fun q : J => PL (jisqrt q)) (fderiv ℝ (fun q : J => PL (jisqrt q)) e)
      (jexp ((0 : ℝ) • h)) := by
    rw [zero_smul, jexp_zero]
    exact (analyticAt_PL_jisqrt e_mem_ocone).differentiableAt.hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_jexp_smul h)
  have h3 : HasDerivAt (fun t : ℝ => PL (jisqrt (jexp (t • h)))) (-clm (L h)) 0 := by
    have e1 := hasDerivAt_exp_smul_const (-clm (L h)) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at e1
    refine e1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    refine (PL_jisqrt_jexp _).trans ?_
    ext x
    rw [clm_apply, opExp_apply]
    congr 2
    ext y; simp
  exact h2.unique h3

lemma kappa_clm (g : coneGroup J) :
    (kappa g ⟨e, e_mem_ocone⟩).clm = PL (jisqrt (g.1 e)) * clm g.1.toLinearMap := by
  ext x
  rw [JAut.clm_apply, kappa_apply]
  simp only [jsqrt_e, P_e]
  rfl

/-- The derivative at `0` of the compact factor of `exp(tX)` is `X - L_{Xe}`, a derivation. -/
lemma sub_L_mem_Der {X : J →ₗ[ℝ] J} (hX : X ∈ coneLie J) : X - L (X e) ∈ Der J := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have h1 : HasDerivAt (fun t : ℝ => (coneExp hX t).1 e) (X e) 0 := hasDerivAt_opExp_zero X e
  have h2 : HasDerivAt (fun t : ℝ => clm (coneExp hX t).1.toLinearMap) (clm X) 0 := by
    have e1 := hasDerivAt_exp_smul_const (clm X) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at e1
    refine e1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    ext x
    change opExp (t • X) x = _
    rw [opExp_apply]
    congr 2
  have h0 : (coneExp hX 0).1 e = (e : J) := by rw [coneExp_apply]; simp
  have h3 : HasFDerivAt (fun q : J => PL (jisqrt q)) (fderiv ℝ (fun q : J => PL (jisqrt q)) e)
      ((coneExp hX 0).1 e) := by
    rw [h0]; exact (analyticAt_PL_jisqrt e_mem_ocone).differentiableAt.hasFDerivAt
  have h4 := (h3.comp_hasDerivAt (0 : ℝ) h1).fun_mul h2
  have h5 : clm (coneExp hX 0).1.toLinearMap = 1 := by
    ext x; change opExp ((0 : ℝ) • X) x = x; simp
  have h6 : PL (jisqrt ((coneExp hX 0).1 e)) = 1 := by
    rw [h0, jisqrt_e]; ext x; simp
  have h7 : HasDerivAt (fun t : ℝ => (kappa (coneExp hX t) ⟨e, e_mem_ocone⟩).clm)
      (clm X - clm (L (X e))) 0 := by
    simp only [kappa_clm]
    refine h4.congr_deriv ?_
    simp only [Function.comp_apply]
    rw [h5, h6, fderiv_PL_jisqrt, mul_one, one_mul, neg_add_eq_sub]
  have h8 := deriv_mem_Der h7 (by rw [kappa_clm, h6, h5, mul_one])
    fun t x y => (kappa (coneExp hX t) _).map_mul x y
  exact h8

/-- Proposition 9.8, the splitting: `𝔤 = Der(J) ⊕ {L_a}`. An operator `X` lies in the Lie algebra of
the cone group exactly if `X = L_a + D` with a derivation `D`, and then `a = X e`. -/
theorem mem_coneLie_iff {X : J →ₗ[ℝ] J} :
    X ∈ coneLie J ↔ ∃ (a : J) (D : J →ₗ[ℝ] J), D ∈ Der J ∧ X = L a + D := by
  constructor
  · intro hX
    exact ⟨X e, _, sub_L_mem_Der hX, by abel⟩
  · rintro ⟨a, D, hD, rfl⟩
    exact (coneLie J).add_mem (L_mem_coneLie a) (Der_le_coneLie hD)

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma L_add_Der_unique {a b : J} {D D' : J →ₗ[ℝ] J} (hD : D ∈ Der J) (hD' : D' ∈ Der J)
    (h : L a + D = L b + D') : a = b ∧ D = D' := by
  have h1 := LinearMap.congr_fun h e
  simp only [LinearMap.add_apply, Der_e hD, Der_e hD', add_zero, jmul_e] at h1
  exact ⟨h1, by rw [h1] at h; exact add_left_cancel h⟩

omit [TraceForm J] in
lemma adjoint_L (a : J) : LinearMap.adjoint (L a) = L a :=
  LinearMap.IsSymmetric.adjoint_eq fun x y => inner_L a x y

lemma adjoint_der {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) : LinearMap.adjoint D = -D := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  rw [LinearMap.neg_apply, inner_neg_left, inner_der hD, neg_neg]

lemma eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) :
    x = 0 := by
  have h1 : (2 : ℝ) • x = 0 := by
    rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel x
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- Proposition 9.8, the structure of `𝔤`: it is closed under `X ↦ -X*` and under commutators; its
elements with `X* = -X` are the derivations, the Lie algebra of `Aut(J)`, and those with `X* = X`
are the `L_a`; the commutator of two operators `L_a, L_b` is a derivation. -/
theorem coneLie_structure :
    (∀ X ∈ coneLie J, -LinearMap.adjoint X ∈ coneLie J) ∧
      (∀ X ∈ coneLie J, ∀ Y ∈ coneLie J, X ∘ₗ Y - Y ∘ₗ X ∈ coneLie J) ∧
      (∀ X, X ∈ coneLie J ∧ LinearMap.adjoint X = -X ↔ X ∈ Der J) ∧
      (∀ X, X ∈ coneLie J ∧ LinearMap.adjoint X = X ↔ ∃ a, X = L a) ∧
      (∀ X, X ∈ Der J ↔ ∀ t : ℝ, expE (t • X) ∈ autGroup J) ∧
      ∀ a b : J, L a ∘ₗ L b - L b ∘ₗ L a ∈ Der J := by
  refine ⟨fun X hX => ?_, fun X hX Y hY => ?_, fun X => ⟨fun ⟨hX, h⟩ => ?_, fun hD =>
    ⟨Der_le_coneLie hD, adjoint_der hD⟩⟩, fun X => ⟨fun ⟨hX, h⟩ => ?_, ?_⟩, fun X => ⟨fun hD t =>
    expE_mem_autGroup ((Der J).smul_mem t hD), fun h => ?_⟩, brL_mem_Der⟩
  · obtain ⟨a, D, hD, rfl⟩ := mem_coneLie_iff.1 hX
    rw [map_add, adjoint_L, adjoint_der hD]
    exact mem_coneLie_iff.2 ⟨-a, D, hD, by rw [map_neg]; abel⟩
  · obtain ⟨a, D, hD, rfl⟩ := mem_coneLie_iff.1 hX
    obtain ⟨b, D', hD', rfl⟩ := mem_coneLie_iff.1 hY
    refine mem_coneLie_iff.2 ⟨D b - D' a, brL a b + (D ∘ₗ D' - D' ∘ₗ D),
      (Der J).add_mem (brL_mem_Der a b) (Der_lie hD hD'), ?_⟩
    rw [map_sub, ← Der_comm_L hD, ← Der_comm_L hD', brL]
    simp only [LinearMap.add_comp, LinearMap.comp_add]
    abel
  · obtain ⟨a, D, hD, rfl⟩ := mem_coneLie_iff.1 hX
    rw [map_add, adjoint_L, adjoint_der hD, neg_add, add_left_inj] at h
    have h1 : a = 0 := by
      have h2 := LinearMap.congr_fun h e
      rw [LinearMap.neg_apply, jmul_e] at h2
      exact eq_zero_of_eq_neg h2
    rw [h1, map_zero, zero_add]; exact hD
  · obtain ⟨a, D, hD, rfl⟩ := mem_coneLie_iff.1 hX
    rw [map_add, adjoint_L, adjoint_der hD, add_right_inj] at h
    exact ⟨a, by rw [eq_zero_of_eq_neg h.symm, add_zero]⟩
  · rintro ⟨a, rfl⟩; exact ⟨L_mem_coneLie a, adjoint_L a⟩
  · have hX : X ∈ coneLie J := fun t => autGroup_le_coneGroup (h t)
    have h1 : X e = 0 := by
      refine (hasDerivAt_opExp_zero X e).unique ?_
      refine (hasDerivAt_const (0 : ℝ) (e : J)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      exact JAut.map_e ⟨_, h t⟩
    have h2 := sub_L_mem_Der hX
    rwa [h1, map_zero, sub_zero] at h2

/-! ### Every derivation is a sum of commutators -/

/-- Every derivation is a sum of commutators `[L_a, L_b]`. -/
theorem der_eq_sum_brL {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) :
    ∃ (n : ℕ) (a b : Fin n → J), D = ∑ i, (L (a i) ∘ₗ L (b i) - L (b i) ∘ₗ L (a i)) := by
  set S : Submodule ℝ (J →ₗ[ℝ] J) := Submodule.span ℝ (Set.range fun p : J × J => brL p.1 p.2)
    with hS
  have hSD : S ≤ Der J := Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact brL_mem_Der _ _)
  have h1 : D ∈ S := by
    let φ : (J →ₗ[ℝ] J) →ₗ[ℝ] PiLp 2 fun _ : Fin (Module.finrank ℝ J) => J :=
      (hsVec J).toLinearMap ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap
    obtain ⟨y, ⟨D₁, hD₁, rfl⟩, z, hz, hDz⟩ :=
      (S.map φ).exists_add_mem_mem_orthogonal (φ D)
    have h2 : z = φ (D - D₁) := by rw [map_sub, hDz]; abel
    have hD₂ : D - D₁ ∈ Der J := (Der J).sub_mem hD (hSD hD₁)
    set D₂ := D - D₁ with hD₂'
    have h3 : ∀ a b : J, LinearMap.trace ℝ J (L (D₂ a) ∘ₗ L b) = 0 := fun a b => by
      have e1 := (Submodule.mem_orthogonal _ _).1 hz _
        ⟨brL a b, Submodule.subset_span ⟨(a, b), rfl⟩, rfl⟩
      rw [h2, real_inner_comm] at e1
      have e2 := trace_adjoint_comp (clm D₂) (clm (brL a b))
      have e3 : LinearMap.adjoint (clm D₂).toLinearMap = -D₂ := adjoint_der hD₂
      rw [e3] at e2
      have e4 : LinearMap.trace ℝ J (-D₂ ∘ₗ brL a b) = 0 := e2.trans e1
      rw [← Der_comm_L hD₂]
      have t1 : LinearMap.trace ℝ J (D₂ ∘ₗ L b ∘ₗ L a) = LinearMap.trace ℝ J (L a ∘ₗ D₂ ∘ₗ L b) :=
        LinearMap.trace_mul_comm ℝ (D₂ ∘ₗ L b) (L a)
      rw [brL, map_neg, neg_eq_zero, LinearMap.comp_sub, map_sub, t1] at e4
      rw [LinearMap.sub_comp, map_sub]; exact e4
    have h4 : D₂ = 0 := LinearMap.ext fun a => by
      have e1 := h3 a (D₂ a)
      have e2 : hsNormSq (clm (L (D₂ a))) = 0 := by
        have e3 : LinearMap.adjoint (clm (L (D₂ a))).toLinearMap = L (D₂ a) := adjoint_L _
        rw [hsNormSq, e3]; exact e1
      have e4 := congrArg (fun A : J →L[ℝ] J => A e) (hsNormSq_eq_zero.1 e2)
      simpa using e4
    rw [sub_eq_zero.1 h4]; exact hD₁
  have h2 : ∀ X ∈ S, ∃ l : List (J × J), X = (l.map fun p => brL p.1 p.2).sum := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem X hX => obtain ⟨p, rfl⟩ := hX; exact ⟨[p], by simp⟩
    | zero => exact ⟨[], by simp⟩
    | add X Y _ _ hX hY =>
      obtain ⟨l, rfl⟩ := hX; obtain ⟨l', rfl⟩ := hY
      exact ⟨l ++ l', by simp⟩
    | smul c X _ hX =>
      obtain ⟨l, rfl⟩ := hX
      refine ⟨l.map fun p => (c • p.1, p.2), ?_⟩
      rw [List.smul_sum, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      ext x
      simp [brL, smul_sub]
  obtain ⟨l, hl⟩ := h2 D h1
  refine ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2, ?_⟩
  rw [hl, ← List.sum_ofFn]
  congr 1
  refine List.ext_get (by simp) fun n h h' => ?_
  simp [brL]

/-! ### The compact factor -/

/-- Proposition 9.8(a): `κ(k, x) = k` for `k ∈ Aut(J)`, and `κ(exp(L_a), e) = 1`. -/
theorem kappa_aut (k : JAut J) (x : ocone J) (a : J) :
    kappa ⟨k.1, autGroup_le_coneGroup k.2⟩ x = k ∧
      kappa (coneExp (L_mem_coneLie a) 1) ⟨e, e_mem_ocone⟩ = 1 := by
  constructor
  · refine Subtype.ext (LinearEquiv.ext fun y => ?_)
    rw [kappa_apply]
    change P (jisqrt (k.1 x.1)) (k.1 (P (jsqrt x.1) y)) = k.1 y
    rw [k.map_P, k.map_jsqrt, P_jisqrt_jsqrt_apply (k.map_mem_ocone x.2)]
  · have h1 : coneExp (L_mem_coneLie a) 1 = secG ⟨jexp a, jexp_mem_ocone a⟩ :=
      Subtype.ext (LinearEquiv.ext fun y => by rw [secG_jexp, coneExp_apply, one_smul])
    have h2 : transporter (jexp a) e = LinearMap.id := by
      obtain ⟨n, F, b, rfl⟩ := exists_frame a
      rw [jexp_diag, ← F.diag_one]
      exact transporter_diag F (fun i => Real.exp_pos _) (fun _ => one_pos)
    rw [h1, ← Ut_eq_kappa]
    refine Subtype.ext (LinearEquiv.ext fun y => ?_)
    rw [Ut_apply, h2]; rfl

lemma map_e_mem_ocone (g : coneGroup J) : g.1 e ∈ ocone J :=
  (mem_coneGroup_iff_ocone.1 g.2 e).2 e_mem_ocone

lemma kappa_e_apply (g : coneGroup J) (y : J) :
    (kappa g ⟨e, e_mem_ocone⟩).1 y = P (jisqrt (g.1 e)) (g.1 y) := by
  rw [kappa_apply]; simp only [jsqrt_e, P_e]; rfl

/-- `g = P((g e)^{1/2}) κ(g, e)`. -/
lemma kappa_factor (g : coneGroup J) :
    g.1.toLinearMap = P (jsqrt (g.1 e)) ∘ₗ (kappa g ⟨e, e_mem_ocone⟩).1.toLinearMap :=
  LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, kappa_e_apply,
      P_jsqrt_jisqrt_apply (map_e_mem_ocone g)]

omit [EuclideanJordan J] [TraceForm J] in
/-- `g = q w` with `q` symmetric and `w` orthogonal gives `g g* = q²`. -/
lemma comp_adjoint_of_polar {g q w : J →ₗ[ℝ] J} (hq : q.IsSymmetric)
    (hw : ∀ x y, ⟪w x, w y⟫_ℝ = ⟪x, y⟫_ℝ) (h : g = q ∘ₗ w) :
    g ∘ₗ LinearMap.adjoint g = q ∘ₗ q := by
  have e1 : LinearMap.adjoint w ∘ₗ w = LinearMap.id := by
    refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hw]; rfl
  have e2 : w ∘ₗ LinearMap.adjoint w = LinearMap.id := mul_eq_one_comm.1 e1
  rw [h, LinearMap.adjoint_comp, LinearMap.IsSymmetric.adjoint_eq hq, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc q, e2, LinearMap.id_comp]

/-- Proposition 9.8(a): `κ(g, e)` is the orthogonal factor of the polar decomposition of `g`:
`g = P((g e)^{1/2}) κ(g, e)` with a symmetric positive definite first factor and an orthogonal
second factor, and the two factors are unique. -/
theorem kappa_polar (g : coneGroup J) :
    (g.1.toLinearMap = P (jsqrt (g.1 e)) ∘ₗ (kappa g ⟨e, e_mem_ocone⟩).1.toLinearMap ∧
      (P (jsqrt (g.1 e))).IsSymmetric ∧ (∀ v, v ≠ 0 → 0 < ⟪P (jsqrt (g.1 e)) v, v⟫_ℝ) ∧
      ∀ x y, ⟪(kappa g ⟨e, e_mem_ocone⟩).1 x, (kappa g ⟨e, e_mem_ocone⟩).1 y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      ∀ p u : J →ₗ[ℝ] J, p.IsSymmetric → (∀ v, v ≠ 0 → 0 < ⟪p v, v⟫_ℝ) →
        (∀ x y, ⟪u x, u y⟫_ℝ = ⟪x, y⟫_ℝ) → g.1.toLinearMap = p ∘ₗ u →
        p = P (jsqrt (g.1 e)) ∧ u = (kappa g ⟨e, e_mem_ocone⟩).1.toLinearMap := by
  have he := map_e_mem_ocone g
  have h1 := kappa_factor g
  have h2 : ∀ v, v ≠ 0 → 0 < ⟪P (jsqrt (g.1 e)) v, v⟫_ℝ := fun v hv =>
    inner_P_pos (jsqrt_mem_ocone he) hv
  refine ⟨⟨h1, P_symmetric _, h2, JAut.inner_map_map _⟩, fun p u hp hp' hu h => ?_⟩
  have h4 : p = P (jsqrt (g.1 e)) :=
    eq_of_sq_eq hp hp' h2 ((comp_adjoint_of_polar hp hu h).symm.trans
      (comp_adjoint_of_polar (P_symmetric _) (JAut.inner_map_map _) h1))
  refine ⟨h4, LinearMap.ext fun y => ?_⟩
  have h5 := LinearMap.congr_fun h y
  rw [h4, LinearMap.comp_apply, LinearEquiv.coe_coe] at h5
  rw [LinearEquiv.coe_coe, kappa_e_apply, h5, P_jisqrt_jsqrt_apply he]

lemma coneAct_coe (g : coneGroup J) (x : ocone J) : (coneAct g x).1 = g.1 x.1 := rfl

lemma secG_apply (q : ocone J) (x : J) : (secG q).1 x = P (jsqrt q.1) x := sec_apply _ q.2 _

/-- `P(q^{1/2}) K = S(q, K)`. -/
lemma coneAct_secG (q K : ocone J) :
    coneAct (secG q) K = ⟨score J q.1 K.1, score_mem q.2 K.2⟩ :=
  Subtype.ext ((coneAct_coe _ _).trans (secG_apply _ _))

/-- Proposition 9.8(b): with `g_i = P(q_i^{1/2})`, `κ(g₁ g₂, K) = U(q₁, S(q₂, K)) U(q₂, K)`, where
`S(q₂, K) = P(q₂^{1/2}) K`. -/
theorem kappa_two_step (q₁ q₂ K : ocone J) :
    kappa (secG q₁ * secG q₂) K = Ut q₁ ⟨score J q₂.1 K.1, score_mem q₂.2 K.2⟩ * Ut q₂ K := by
  rw [Ut_eq_kappa, Ut_eq_kappa, kappa_cocycle, coneAct_secG]

/-- Proposition 9.8(c), the inner derivative: the `t`-derivative at `0` of
`κ(exp(sL_a) exp(tL_b), e)` for fixed `s`. -/
lemma hasDerivAt_kappa_inner (a b : J) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (kappa (coneExp (L_mem_coneLie a) s * coneExp (L_mem_coneLie b) t)
      ⟨e, e_mem_ocone⟩).clm)
      (fderiv ℝ (fun q : J => PL (jisqrt q)) (jexp (s • a)) (NormedSpace.exp (s • clm (L a)) b) *
        NormedSpace.exp (s • clm (L a)) + clm (L b)) 0 := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  set E := NormedSpace.exp (s • clm (L a)) with hE
  have h0 : ∀ (c : J) (r : ℝ) x, (coneExp (L_mem_coneLie c) r).1 x =
      NormedSpace.exp (r • clm (L c)) x := fun c r x => by
    rw [coneExp_apply, opExp_apply]
    congr 2
  have h1 : HasDerivAt (fun t : ℝ => E * NormedSpace.exp (t • clm (L b))) (E * clm (L b)) 0 := by
    have e1 := hasDerivAt_exp_smul_const (clm (L b)) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at e1
    exact e1.const_mul E
  have h2 : HasDerivAt (fun t : ℝ => (E * NormedSpace.exp (t • clm (L b))) e) (E b) 0 := by
    have e1 := h1.clm_apply (hasDerivAt_const (0 : ℝ) (e : J))
    rw [map_zero, add_zero] at e1
    refine e1.congr_deriv ?_
    change E (L b e) = E b
    rw [jmul_e]
  have h3 : (E * NormedSpace.exp ((0 : ℝ) • clm (L b))) e = jexp (s • a) := by
    rw [zero_smul, NormedSpace.exp_zero, mul_one, jexp_eq_opExp, opExp_apply, hE]
    congr 2
    ext y; simp
  have h4 : HasFDerivAt (fun q : J => PL (jisqrt q))
      (fderiv ℝ (fun q : J => PL (jisqrt q)) (jexp (s • a)))
      ((E * NormedSpace.exp ((0 : ℝ) • clm (L b))) e) := by
    rw [h3]; exact (analyticAt_PL_jisqrt (jexp_mem_ocone _)).differentiableAt.hasFDerivAt
  have h5 := (h4.comp_hasDerivAt (0 : ℝ) h2).fun_mul h1
  have h6 : PL (jisqrt (jexp (s • a))) * (E * clm (L b)) = clm (L b) := by
    have e1 : PL (jisqrt (jexp (s • a))) = NormedSpace.exp (-(s • clm (L a))) := by
      rw [PL_jisqrt_jexp]; ext x
      rw [clm_apply, opExp_apply]
      congr 2
      ext y; simp
    have e2 : NormedSpace.exp (-(s • clm (L a))) * E = 1 := by
      ext x
      have := opExp_neg_apply (s • L a) x
      rw [opExp_apply, opExp_apply] at this
      refine Eq.trans ?_ this
      change NormedSpace.exp (-(s • clm (L a))) (NormedSpace.exp (s • clm (L a)) x) = _
      congr 2
    rw [e1, ← mul_assoc, e2, one_mul]
  simp only [Function.comp_apply] at h5
  rw [h3, h6, zero_smul, NormedSpace.exp_zero, mul_one] at h5
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  refine (kappa_clm _).trans ?_
  have h7 : clm (coneExp (L_mem_coneLie a) s * coneExp (L_mem_coneLie b) t).1.toLinearMap =
      E * NormedSpace.exp (t • clm (L b)) := by
    ext x
    change (coneExp (L_mem_coneLie a) s).1 ((coneExp (L_mem_coneLie b) t).1 x) = _
    rw [h0, h0]; rfl
  have h8 : (coneExp (L_mem_coneLie a) s * coneExp (L_mem_coneLie b) t).1 e =
      (E * NormedSpace.exp (t • clm (L b))) e := congrArg (fun A : J →L[ℝ] J => A e) h7
  rw [h7, h8]

/-- Proposition 9.8(c): the leading coupling of the two channels is a commutator,
`∂²/∂s∂t κ(exp(sL_a) exp(tL_b), e) = ½ [L_a, L_b]` at `s = t = 0`, an element of `Der(J)`. -/
theorem kappa_mixed_derivative (a b : J) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      (kappa (coneExp (L_mem_coneLie a) s * coneExp (L_mem_coneLie b) t) ⟨e, e_mem_ocone⟩).clm) 0)
      ((1 / 2 : ℝ) • clm (L a ∘ₗ L b - L b ∘ₗ L a)) 0 ∧
      (1 / 2 : ℝ) • (L a ∘ₗ L b - L b ∘ₗ L a) ∈ Der J := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  refine ⟨?_, (Der J).smul_mem _ (brL_mem_Der a b)⟩
  set Φ := fderiv ℝ (fun q : J => PL (jisqrt q)) with hΦ
  set M : ℝ → J →L[ℝ] J := fun s => Φ (jexp (s • a)) (NormedSpace.exp (s • clm (L a)) b) with hM
  have hE : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • clm (L a))) (clm (L a)) 0 := by
    have e1 := hasDerivAt_exp_smul_const (clm (L a)) (0 : ℝ)
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using e1
  have h1 : (fun s : ℝ => deriv (fun t : ℝ => (kappa (coneExp (L_mem_coneLie a) s *
      coneExp (L_mem_coneLie b) t) ⟨e, e_mem_ocone⟩).clm) 0) =
      fun s => M s * NormedSpace.exp (s • clm (L a)) + clm (L b) :=
    funext fun s => (hasDerivAt_kappa_inner a b s).deriv
  have hMd : DifferentiableAt ℝ M 0 := by
    have e1 : DifferentiableAt ℝ Φ (jexp ((0 : ℝ) • a)) :=
      (analyticAt_PL_jisqrt (jexp_mem_ocone _)).fderiv.differentiableAt
    have e2 := e1.comp (0 : ℝ) (hasDerivAt_jexp_smul a).differentiableAt
    exact e2.clm_apply (hE.differentiableAt.clm_apply (differentiableAt_const b))
  have hM0 : M 0 = -clm (L b) := by
    simp only [hM, zero_smul, jexp_zero, NormedSpace.exp_zero, hΦ]
    exact fderiv_PL_jisqrt b
  -- the first factor is symmetric
  have hMs : ∀ s x y, ⟪M s x, y⟫_ℝ = ⟪x, M s y⟫_ℝ := fun s x y => by
    set v := NormedSpace.exp (s • clm (L a)) b with hv
    have e1 := (analyticAt_PL_jisqrt (jexp_mem_ocone (s • a))).differentiableAt.hasFDerivAt
    have e2 : HasDerivAt (fun t : ℝ => jexp (s • a) + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (jexp (s • a))
    have e3 : HasDerivAt (fun t : ℝ => PL (jisqrt (jexp (s • a) + t • v))) (M s) 0 := by
      have e4 : HasFDerivAt (fun q : J => PL (jisqrt q)) (Φ (jexp (s • a)))
          (jexp (s • a) + (0 : ℝ) • v) := by simpa using e1
      exact e4.comp_hasDerivAt (0 : ℝ) e2
    have e5 := (e3.clm_apply (hasDerivAt_const (0 : ℝ) x)).inner ℝ (hasDerivAt_const (0 : ℝ) y)
    have e6 := (hasDerivAt_const (0 : ℝ) x).inner ℝ (e3.clm_apply (hasDerivAt_const (0 : ℝ) y))
    have e7 := e5.unique (e6.congr_of_eventuallyEq (Eventually.of_forall fun t => inner_P _ x y))
    simpa using e7
  set B := deriv M 0 + M 0 * clm (L a) with hB
  have h2 : HasDerivAt (fun s => M s * NormedSpace.exp (s • clm (L a)) + clm (L b)) B 0 := by
    refine ((hMd.hasDerivAt.fun_mul hE).add_const (clm (L b))).congr_deriv ?_
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  rw [h1]
  refine h2.congr_deriv ?_
  -- the inner derivatives are derivations, so `B` is skew
  have h3 : ∀ s, (M s * NormedSpace.exp (s • clm (L a)) + clm (L b)).toLinearMap ∈ Der J :=
    fun s => by
      refine deriv_mem_Der (hasDerivAt_kappa_inner a b s) ?_ fun t x y =>
        (kappa (coneExp (L_mem_coneLie a) s * coneExp (L_mem_coneLie b) t) _).map_mul x y
      have e1 : coneExp (L_mem_coneLie a) s * coneExp (L_mem_coneLie b) 0 =
          coneExp (L_mem_coneLie (s • a)) 1 := Subtype.ext (LinearEquiv.ext fun x => by
        change opExp (s • L a) (opExp ((0 : ℝ) • L b) x) = opExp ((1 : ℝ) • L (s • a)) x
        rw [zero_smul, opExp_zero, one_smul, map_smul]; rfl)
      rw [e1, (kappa_aut 1 ⟨e, e_mem_ocone⟩ (s • a)).2]; rfl
  have h4 : ∀ x y, ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ := fun x y => by
    have e1 := (h2.clm_apply (hasDerivAt_const (0 : ℝ) x)).inner ℝ (hasDerivAt_const (0 : ℝ) y)
    have e2 := ((hasDerivAt_const (0 : ℝ) x).inner ℝ
      (h2.clm_apply (hasDerivAt_const (0 : ℝ) y))).fun_neg
    have e3 := e1.unique (e2.congr_of_eventuallyEq
      (Eventually.of_forall fun s => inner_der (h3 s) x y))
    simpa using e3
  have h5 : ∀ x y, ⟪deriv M 0 x, y⟫_ℝ = ⟪x, deriv M 0 y⟫_ℝ := fun x y => by
    have e1 := (hMd.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) x)).inner ℝ
      (hasDerivAt_const (0 : ℝ) y)
    have e2 := (hasDerivAt_const (0 : ℝ) x).inner ℝ
      (hMd.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) y))
    have e3 := e1.unique (e2.congr_of_eventuallyEq (Eventually.of_forall fun s => hMs s x y))
    simpa using e3
  have h6 : ∀ x, B x = deriv M 0 x - b ∘ⱼ (a ∘ⱼ x) := fun x => by
    have e1 : B x = deriv M 0 x + M 0 (a ∘ⱼ x) := rfl
    rw [e1, hM0, sub_eq_add_neg]; rfl
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  have h7 := h4 x y
  have h8 := h5 x y
  rw [h6, h6, inner_sub_left, inner_sub_right, inner_L, inner_L] at h7
  have h9 : ((1 / 2 : ℝ) • clm (L a ∘ₗ L b - L b ∘ₗ L a)) x =
      (1 / 2 : ℝ) • (a ∘ⱼ (b ∘ⱼ x) - b ∘ⱼ (a ∘ⱼ x)) := rfl
  rw [h9, h6, inner_smul_left, inner_sub_left, inner_sub_left, inner_L a, inner_L b, inner_L b,
    inner_L a, RCLike.conj_to_real]
  linarith

end GibbsChart
