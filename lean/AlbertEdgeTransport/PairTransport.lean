/-
Section 6.8 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": the polar-completed
pair transport `Γ_c` (Construction 6.14, Theorem 6.15) and the completeness of the normalized mixed
2-jet (Corollary 6.17).

A compact lift is a function `ξ` with values in the derivations, `exp ξ(q, k) = 𝒰(q, k)`, odd under
the exchange, equivariant, and zero if one argument is `e` (`IsLift`; the conditions (L) and (L₀) of
the paper). The logarithm of a symmetric log chart is one on the chart domain of the pairs
(`isLift_log`), and near `(e, e)` it is the only one that is continuous at `(e, e)`.

For Corollary 6.17 the mixed derivative `M` of a family of elements of `Str₊(J)` has to lie in
`str(J)`. If `f(s, t) = 1 + s t M + O(3)` satisfies `P(f x) = f P(x) f*`, the `s t` terms give
`2 (L_x L_(Mx) + L_(Mx) L_x) - 2 L_(x ∘ Mx) = M P(x) + P(x) M*` for every `x`. The multiplications
`L_m` satisfy the same identity, so `D = M - L_(M e)` does; `D e = 0` gives `D* = -D`, and the
polarization of the identity in the direction `e` is `L_(Dx) = [D, L_x]`: `D` is a derivation.
-/
import AlbertEdgeTransport.Jets
import AlbertEdgeTransport.RoleLeading
import AlbertPairChannels.StructureAlgebra
import AlbertPairChannels.Polar

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Operators that belong to the structure group -/

/-- The operator `A` belongs to the group `Str₊(J)`. -/
def InStrP (A : J →L[ℝ] J) : Prop := ∃ g ∈ StrP, toC g.toLinearMap = A

lemma InStrP.mul {A C : J →L[ℝ] J} (hA : InStrP A) (hC : InStrP C) : InStrP (A * C) := by
  obtain ⟨g, hg, rfl⟩ := hA
  obtain ⟨h, hh, rfl⟩ := hC
  exact ⟨g * h, StrP.mul_mem hg hh, by rw [toLin_mul, map_mul]⟩

lemma inStrP_F4 (g : F4) : InStrP (F4.toCLM g) := ⟨g.1, F4_le_StrP g.2, rfl⟩

lemma inStrP_exp {Z : J →L[ℝ] J} (hZ : Z ∈ derC) : InStrP (exp Z) := by
  obtain ⟨g, hg⟩ := exp_mem_F4 hZ
  rw [← hg]; exact inStrP_F4 g

lemma inStrP_P {x : J} (hx : x ∈ Om) : InStrP (toC (P x)) :=
  ⟨PE x (nrm_pos hx).ne', PE_mem _ _, rfl⟩

lemma P_smul_one (r : ℝ) : P (r • (1 : J)) = (r * r) • LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  rw [P_apply]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, LinearMap.smul_apply,
    LinearMap.id_apply]
  module

lemma exp_smul_one (r : ℝ) : exp (r • (1 : J →L[ℝ] J)) = Real.exp r • (1 : J →L[ℝ] J) :=
  ContinuousLinearMap.ext fun _ => exp_eigen (A := r • (1 : J →L[ℝ] J)) (c := r) rfl

lemma inStrP_dil (r : ℝ) : InStrP (exp (r • (1 : J →L[ℝ] J))) := by
  have h : (Real.exp (r / 2)) • (1 : J) ∈ Om := smul_mem_Om one_mem_Om (Real.exp_pos _)
  have h1 := inStrP_P h
  rw [P_smul_one, ← Real.exp_add, add_halves, map_smul] at h1
  rw [exp_smul_one]; exact h1

/-! ### Mixed derivatives of families in the structure group -/

section jets

/-- `x ↦ L_x` as a bounded linear map. -/
noncomputable def Lam : J →L[ℝ] (J →L[ℝ] J) :=
  LinearMap.toContinuousLinearMap (toC.toLinearMap ∘ₗ L)

@[simp] lemma Lam_apply (x y : J) : Lam x y = x * y := rfl

lemma Lam_one : Lam 1 = 1 := ContinuousLinearMap.ext fun y => one_mul y

lemma toC_P (x : J) : toC (P x) = (2 : ℝ) • (Lam x * Lam x) - Lam (x * x) := rfl

lemma star_toC (A : Module.End ℝ J) : star (toC A) = toC (adjoint A) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [star_inner, toC_apply, toC_apply, LinearMap.adjoint_inner_left]

/-- The identity of the mixed terms: `P(f x) = f P(x) f*` for `f = 1 + s t M + O(3)`. -/
lemma mixed_identity {f : ℝ × ℝ → J →L[ℝ] J} {M : J →L[ℝ] J} (hj : Jet11 f 1 M)
    (hf : ∀ᶠ p in 𝓝 0, InStrP (f p)) (x : J) :
    (2 : ℝ) • (Lam x * Lam (M x) + Lam (M x) * Lam x) - (2 : ℝ) • Lam (x * M x) =
      M * toC (P x) + toC (P x) * star M := by
  have j1 : Jet11 (fun p => f p x) x (M x) := hj.clm (ContinuousLinearMap.apply ℝ J x)
  have j2 := j1.clm Lam
  have j3 := (j2.mul j2).clm ((2 : ℝ) • ContinuousLinearMap.id ℝ (J →L[ℝ] J))
  have j4 := (j1.bilin j1 mulC).clm (-Lam)
  have j5 := j3.add j4
  have j6 : Jet11 (fun p => star (f p)) 1 (star M) := by
    have h := hj.clm (-θJ)
    simpa [θJ_apply] using h
  have j7 := (hj.mul (g := fun _ => toC (P x)) (d := toC (P x)) (z := 0) (by
    simpa [Jet11] using isBigO_zero _ _)).mul j6
  have e : ∀ᶠ p in 𝓝 0, f p * toC (P x) * star (f p) =
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (J →L[ℝ] J)) (Lam (f p x) * Lam (f p x)) +
        (-Lam) (mulC (f p x) (f p x)) := by
    filter_upwards [hf] with p hp
    obtain ⟨g, hg, hgf⟩ := hp
    have h1 : P (f p x) = g.toLinearMap * P x * adjoint g.toLinearMap := by
      rw [← hgf]; exact hg.1 x
    have h2 : toC (P (f p x)) = f p * toC (P x) * star (f p) := by
      rw [h1, map_mul, map_mul, ← star_toC, hgf]
    rw [← h2, toC_P]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, _root_.neg_apply, mulC_apply]
    abel
  have h := ((j7.congr e).unique j5).2
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, _root_.neg_apply, mulC_apply,
    one_mul, mul_one, mul_zero, zero_add] at h
  rw [add_comm (M * _), h, mul_comm (M x) x, ← two_smul ℝ (x * M x), map_smul, sub_eq_add_neg]

lemma jet_exp (Z : J →L[ℝ] J) : Jet11 (fun p => exp ((p.1 * p.2) • Z)) 1 Z := by
  refine Jet11.exp ?_
  simpa [Jet11] using isBigO_zero _ _

/-- The mixed derivative of a family of elements of `Str₊(J)` that starts at the identity lies in
the structure algebra `str(J) = ℝ I ⊕ L_V ⊕ f₄`. -/
theorem jet_mem_strJ {f : ℝ × ℝ → J →L[ℝ] J} {M : J →L[ℝ] J} (hj : Jet11 f 1 M)
    (hf : ∀ᶠ p in 𝓝 0, InStrP (f p)) : M.toLinearMap ∈ strJ := by
  set m := M 1 with hm
  have hL : star (Lam m) = Lam m := star_L m
  -- the multiplications satisfy the identity of the mixed terms
  have i1 := mixed_identity hj hf
  have i2 := mixed_identity (f := fun p => exp ((p.1 * p.2) • Lam m)) (jet_exp _)
    (Eventually.of_forall fun p => by
      have h := inStrP_P (expJ_mem ((p.1 * p.2 / 2) • m))
      rw [P_expJ, map_smul, map_smul, smul_smul, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
      exact h)
  set D := M - Lam m with hD
  have D1 : D 1 = 0 := by
    change M 1 - m * 1 = 0
    rw [mul_one, sub_self]
  have i3 : ∀ x, (2 : ℝ) • (Lam x * Lam (D x) + Lam (D x) * Lam x) - (2 : ℝ) • Lam (x * D x) =
      D * toC (P x) + toC (P x) * star D := fun x => by
    have e1 : D x = M x - Lam m x := rfl
    have e2 : star D = star M - star (Lam m) := star_sub _ _
    have e3 : D * toC (P x) = M * toC (P x) - Lam m * toC (P x) := sub_mul _ _ _
    have h := congrArg₂ (· - ·) (i1 x) (i2 x)
    simp only [e1, e2, e3, map_sub, mul_sub, sub_mul, smul_sub, smul_add] at h ⊢
    rw [← sub_eq_zero] at h ⊢
    rw [← h]; module
  have i4 : star D = -D := by
    have h := i3 1
    rw [D1, map_zero, mul_zero, mul_zero, zero_mul, map_zero, add_zero, smul_zero, sub_zero, P_one]
      at h
    have e : toC (LinearMap.id : Module.End ℝ J) = 1 := rfl
    rw [e, mul_one, one_mul] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have i5 : ∀ x, Lam (D x) = D * Lam x - Lam x * D := fun x => by
    have h1 := i3 (x + 1)
    have h2 := i3 x
    have e1 : D (x + 1) = D x := by rw [map_add, D1, add_zero]
    have e2 : toC (P (x + 1)) = toC (P x) + (2 : ℝ) • Lam x + 1 := by
      rw [toC_P, toC_P, map_add, Lam_one]
      have : (x + 1) * (x + 1) = x * x + (2 : ℝ) • x + 1 := by
        rw [add_mul, mul_add, mul_one, one_mul]; module
      rw [this, map_add, map_add, map_smul, Lam_one]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_add]
      module
    rw [e1, e2, i4, map_add, Lam_one, add_mul x 1, one_mul, map_add] at h1
    rw [i4] at h2
    have h3 : (2 : ℝ) • Lam (D x) = (2 : ℝ) • (D * Lam x - Lam x * D) := by
      have h := congrArg₂ (· - ·) h1 h2
      simp only [add_mul, mul_add, one_mul, mul_one, smul_add, mul_neg, smul_mul_assoc,
        mul_smul_comm, smul_sub] at h ⊢
      rw [← sub_eq_zero] at h ⊢
      rw [← h]; module
    exact smul_right_injective _ (two_ne_zero' ℝ) h3
  refine ⟨m, D.toLinearMap, mem_DerJ.2 fun x y => ?_, ?_⟩
  · have h := DFunLike.congr_fun (i5 x) y
    change D x * y = D (x * y) - x * D y at h
    exact (sub_eq_iff_eq_add.1 h.symm)
  · refine LinearMap.ext fun x => ?_
    change M x = m * x + (M x - m * x)
    abel

end jets

/-! ### Compact lifts -/

/-- A compact lift on the domain `D` of pairs, with the conditions (L) and (L₀) of the paper: `D` is
a set of pairs in `Ω × Ω` that is stable under the exchange and under `F₄`; `ξ` has values in the
derivations of `J`, `exp ξ(q, k) = 𝒰(q, k)`, `ξ(k, q) = -ξ(q, k)`, `ξ(g q, g k) = g ξ(q, k) g⁻¹`
and `ξ(e, k) = ξ(q, e) = 0`. -/
structure IsLift (D : Set (J × J)) (ξ : J → J → J →L[ℝ] J) : Prop where
  cone : ∀ q k, (q, k) ∈ D → q ∈ Om ∧ k ∈ Om
  swap : ∀ q k, (q, k) ∈ D → (k, q) ∈ D
  map : ∀ (g : F4) q k, (q, k) ∈ D → (g q, g k) ∈ D
  der : ∀ q k, (q, k) ∈ D → ξ q k ∈ derC
  exp_eq : ∀ q k, (q, k) ∈ D → exp (ξ q k) = F4.toCLM (Uc q k)
  odd : ∀ q k, (q, k) ∈ D → ξ k q = -ξ q k
  equiv : ∀ (g : F4) q k, (q, k) ∈ D → ξ (g q) (g k) = F4.toCLM g * ξ q k * F4.toCLM g⁻¹
  unit_left : ∀ k, (1, k) ∈ D → ξ 1 k = 0
  unit_right : ∀ q, (q, 1) ∈ D → ξ q 1 = 0

lemma Uc_one_left {k : J} (hk : k ∈ Om) : Uc 1 k = 1 := by
  refine F4.ext fun y => ?_
  rw [Uc_apply one_mem_Om hk, starJ, Ps_one_left]
  exact Pn_Ps hk y

lemma Uc_one_right {q : J} (hq : q ∈ Om) : Uc q 1 = 1 := by
  rw [(symmetries one_mem_Om hq).1, Uc_one_left hq, inv_one]

/-- The logarithm of a log chart that is symmetric about `0` is a compact lift on the chart domain
of the pairs, which is a neighbourhood of `(e, e)`, and it is continuous there. -/
theorem isLift_log {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (hs : ∀ Z ∈ B, -Z ∈ B) :
    IsLift (Dlog B) (fun q k => logF B (Uc q k)) ∧ Dlog B ∈ 𝓝 ((1 : J), (1 : J)) ∧
    ContinuousAt (fun p : J × J => logF B (Uc p.1 p.2)) (1, 1) := by
  have h1 : ((1 : J), (1 : J)) ∈ Dlog B :=
    flat_mem_Dlog hB one_mem_Om one_mem_Om (Commute.refl _)
  have key : ∀ q k, (q, k) ∈ Dlog B → logF B (Uc k q) = -logF B (Uc q k) := fun q k h => by
    obtain ⟨h2, h3, -⟩ := logF_Uc hB h
    refine logF_eq hB (hs _ h2) ?_
    have h4 : exp (logF B (Uc q k)) * exp (-logF B (Uc q k)) = 1 := (expU (logF B (Uc q k))).3
    have h5 : exp (-logF B (Uc q k)) * exp (logF B (Uc q k)) = 1 := (expU (logF B (Uc q k))).4
    rw [(symmetries h.1 h.2.1).1]
    calc F4.toCLM (Uc q k)⁻¹ = F4.toCLM (Uc q k)⁻¹ * (exp (logF B (Uc q k)) *
          exp (-logF B (Uc q k))) := by rw [h4, mul_one]
      _ = (F4.toCLM (Uc q k)⁻¹ * F4.toCLM (Uc q k)) * exp (-logF B (Uc q k)) := by
          rw [h3, mul_assoc]
      _ = _ := by rw [← toCLM_mul, inv_mul_cancel, toCLM_one, one_mul]
  have h0 : ∀ g : F4, g = 1 → logF B g = 0 := fun g hg =>
    logF_eq hB hB.zero_mem (by rw [hg, toCLM_one, NormedSpace.exp_zero])
  refine ⟨⟨fun q k h => ⟨h.1, h.2.1⟩, fun q k h => ?_, fun g q k h => (Dlog_map hB g q k).1.2 h,
    fun q k h => logF_mem hB _, fun q k h => (logF_Uc hB h).2.1, key, fun g q k h =>
      (Dlog_map hB g q k).2, fun k h => h0 _ (Uc_one_left h.2.1),
      fun q h => h0 _ (Uc_one_right h.1)⟩, (isOpen_Dlog hB).mem_nhds h1,
    (logF_Uc hB h1).2.2.continuousAt⟩
  obtain ⟨h2, h3, -⟩ := logF_Uc hB h
  refine ⟨h.2.1, h.1, _, hs _ h2, ?_⟩
  have h4 : exp (logF B (Uc q k)) * exp (-logF B (Uc q k)) = 1 := (expU (logF B (Uc q k))).3
  rw [(symmetries h.1 h.2.1).1]
  calc exp (-logF B (Uc q k)) = F4.toCLM (Uc q k)⁻¹ * F4.toCLM (Uc q k) *
        exp (-logF B (Uc q k)) := by rw [← toCLM_mul, inv_mul_cancel, toCLM_one, one_mul]
    _ = F4.toCLM (Uc q k)⁻¹ := by rw [← h3, mul_assoc, h4, mul_one]

/-- There is a compact lift near `(e, e)`. -/
theorem exists_lift : ∃ D ξ, IsLift D ξ ∧ D ∈ 𝓝 ((1 : J), (1 : J)) ∧
    ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1) := by
  obtain ⟨r, hr, hB⟩ := exists_logChart
  obtain ⟨h1, h2, h3⟩ := isLift_log (hB r hr le_rfl) fun Z hZ =>
    ⟨by simpa using hZ.1, neg_mem hZ.2⟩
  exact ⟨_, _, h1, h2, h3⟩

lemma tendsto_qk (u v : J) : Tendsto (qk u v) (𝓝 0) (𝓝 (1, 1)) := by
  obtain ⟨h1, h2⟩ := an_curves u v 0
  have h := h1.continuousAt.tendsto.prodMk_nhds h2.continuousAt.tendsto
  simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, expJ_zero] at h
  exact h

lemma an_Uc_qk (u v : J) : AnalyticAt ℝ (fun p => F4.toCLM (Uc (qk u v p).1 (qk u v p).2)) 0 := by
  obtain ⟨h1, h2⟩ := an_curves u v 0
  exact an_Uc h1 h2 (expJ_mem _) (expJ_mem _)

lemma tendsto_Uc_qk (u v : J) :
    Tendsto (fun p => F4.toCLM (Uc (qk u v p).1 (qk u v p).2)) (𝓝 0) (𝓝 1) := by
  have h := (an_Uc_qk u v).continuousAt.tendsto
  simpa only [qk, Prod.fst_zero, Prod.snd_zero, zero_smul, expJ_zero, Uc_one_one, toCLM_one] using h

/-- A lift that is continuous at `(e, e)` is the local logarithm there. -/
lemma lift_eventually {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J} (hξ : IsLift D ξ)
    (hD : D ∈ 𝓝 ((1 : J), (1 : J))) (hc : ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1))
    (u v : J) : ∀ᶠ p in 𝓝 0, ξ (qk u v p).1 (qk u v p).2 =
      logOne (F4.toCLM (Uc (qk u v p).1 (qk u v p).2)) := by
  have h0 : ξ 1 1 = 0 := hξ.unit_left 1 (mem_of_mem_nhds hD)
  have h1 : Tendsto (fun p => ξ (qk u v p).1 (qk u v p).2) (𝓝 0) (𝓝 0) := by
    have h := hc.tendsto.comp (tendsto_qk u v)
    rwa [h0] at h
  filter_upwards [h1.eventually logOne_exp, (tendsto_qk u v).eventually hD] with p h2 h3
  have h4 : (((qk u v p).1, (qk u v p).2) : J × J) ∈ D := h3
  rw [← hξ.exp_eq _ _ h4, h2]

/-- `𝒰(exp_J(s u), exp_J(t v)) = 1 + ½ s t [L_u, L_v] + O(3)`. -/
lemma jet_Uc (u v : J) : Jet11 (fun p => F4.toCLM (Uc (qk u v p).1 (qk u v p).2)) 1
    ((1 / 2 : ℝ) • toC (br u v)) := by
  obtain ⟨K, -, -, h1, -, -, h2⟩ := compact_factor u v
  have h3 : Jet11 K 0 ((1 / 2 : ℝ) • toC (br u v)) := by
    refine (h2.trans (pow_mono_isBigO (by norm_num))).congr_left fun p => ?_
    rw [sub_zero, smul_smul, mul_comm (p.1 * p.2)]
  exact h3.exp.congr (h1.mono fun p hp => hp.symm)

lemma jet_lift {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J} (hξ : IsLift D ξ)
    (hD : D ∈ 𝓝 ((1 : J), (1 : J))) (hc : ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1))
    (u v : J) : Jet11 (fun p => ξ (qk u v p).1 (qk u v p).2) 0 ((1 / 2 : ℝ) • toC (br u v)) ∧
      AnalyticAt ℝ (fun p => ξ (qk u v p).1 (qk u v p).2) 0 := by
  have h1 := (lift_eventually hξ hD hc u v).mono fun p hp => hp.symm
  refine ⟨(jet_Uc u v).logOne.congr h1, AnalyticAt.congr ?_ h1⟩
  have h2 : F4.toCLM (Uc (qk u v 0).1 (qk u v 0).2) = 1 :=
    tendsto_nhds_unique (an_Uc_qk u v).continuousAt.tendsto (jet_Uc u v).tendsto
  exact logOne_analytic.comp_of_eq (an_Uc_qk u v) h2

/-! ### Construction 6.14 and Theorem 6.15 -/

section gamma

variable (c1 c26 c52 : ℝ) (ξ : J → J → J →L[ℝ] J) (q k : J)

/-- The pair dilation `exp((c₁/√78) a(q, k) I)`. -/
noncomputable def pairDil : J →L[ℝ] J := exp ((c1 / √78 * residA q k) • (1 : J →L[ℝ] J))

/-- The pair shape `P(exp_J((c₂₆/(2√7)) x(q, k)))`. -/
noncomputable def pairShape : J →L[ℝ] J :=
  toC (P (expJ ((c26 / (2 * √7)) • (residX q k : J))))

/-- The pair rotation `exp((2 c₅₂/3) ξ(q, k))`. -/
noncomputable def pairRot : J →L[ℝ] J := exp ((2 * c52 / 3) • ξ q k)

/-- **Construction 6.14**: the polar-completed pair transport
`Γ_c(q, k) = exp((c₁/√78) a I) P(exp_J((c₂₆/(2√7)) x)) exp((2 c₅₂/3) ξ)`. -/
noncomputable def Gam : J →L[ℝ] J := pairDil c1 q k * pairShape c26 q k * pairRot c52 ξ q k

end gamma

lemma toCLM_conj_mul (g : F4) (A C : J →L[ℝ] J) : F4.toCLM g * (A * C) * F4.toCLM g⁻¹ =
    (F4.toCLM g * A * F4.toCLM g⁻¹) * (F4.toCLM g * C * F4.toCLM g⁻¹) := by
  have h : F4.toCLM g⁻¹ * F4.toCLM g = 1 := by rw [← toCLM_mul, inv_mul_cancel, toCLM_one]
  calc _ = F4.toCLM g * A * 1 * C * F4.toCLM g⁻¹ := by rw [mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

lemma jet_dil (c1 : ℝ) (u v : V) :
    Jet11 (fun p => pairDil c1 (qk (u : J) v p).1 (qk (u : J) v p).2) 1
      (c1 • toC (Biso1 (projR 0 (u ⊗ₜ v)))) := by
  have h := ((jet_residA u v).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight
    ((c1 / √78) • (1 : J →L[ℝ] J))))
  rw [map_zero] at h
  have h1 := h.exp
  have e : ((ContinuousLinearMap.id ℝ ℝ).smulRight ((c1 / √78) • (1 : J →L[ℝ] J)))
      (1 / 3 * ⟪(u : J), v⟫) = c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) := by
    have h2 : toC (LinearMap.id : Module.End ℝ J) = 1 := rfl
    have h3 : √702 = 3 * √78 := by
      rw [show (702 : ℝ) = 3 ^ 2 * 78 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [Biso1_tmul, map_smul, h2, h3, ContinuousLinearMap.smulRight_apply, smul_smul, smul_smul]
    change (1 / 3 * ⟪(u : J), (v : J)⟫ * (c1 / √78)) • _ = _
    congr 1
    rw [Submodule.coe_inner]
    field_simp
  rw [e] at h1
  refine h1.congr (Eventually.of_forall fun p => ?_)
  simp only [pairDil, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul]
  rw [mul_comm]

lemma jet_shape (c26 : ℝ) (u v : V) :
    Jet11 (fun p => pairShape c26 (qk (u : J) v p).1 (qk (u : J) v p).2) 1
      (c26 • toC (Biso26 (projR 1 (u ⊗ₜ v)))) := by
  have h := (jet_residX u v).clm ((c26 / √7) • Lam)
  rw [map_zero] at h
  have h1 := h.exp
  have e : ((c26 / √7) • Lam) (vm u v : J) = c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) := by
    have h3 : √28 = 2 * √7 := by
      rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    change (c26 / √7) • toC (L (vm u v : J)) = _
    rw [Biso26_tmul, (coe_vm' u v).2, h3, map_smul, map_smul, map_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [e] at h1
  refine h1.congr (Eventually.of_forall fun p => ?_)
  rw [pairShape, P_expJ, map_smul, map_smul, smul_smul]
  change exp ((c26 / √7) • toC (L _)) = _
  congr 2
  field_simp

lemma jet_rot (c52 : ℝ) {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J} (hξ : IsLift D ξ)
    (hD : D ∈ 𝓝 ((1 : J), (1 : J))) (hc : ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1))
    (u v : V) : Jet11 (fun p => pairRot c52 ξ (qk (u : J) v p).1 (qk (u : J) v p).2) 1
      (c52 • toC (Biso52 (projR 2 (u ⊗ₜ v)))) := by
  have h := (jet_lift hξ hD hc (u : J) v).1.clm
    ((2 * c52 / 3) • ContinuousLinearMap.id ℝ (J →L[ℝ] J))
  rw [map_zero] at h
  have e : ((2 * c52 / 3) • ContinuousLinearMap.id ℝ (J →L[ℝ] J))
      ((1 / 2 : ℝ) • toC (br (u : J) v)) = c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))) := by
    change (2 * c52 / 3) • ((1 / 2 : ℝ) • toC (br (u : J) v)) = _
    rw [Biso52_tmul, map_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [e] at h
  exact h.exp

/-- `Γ_c(exp_J(s u), exp_J(t v)) = 1 + s t (c₁ B₁ Π₁ + c₂₆ B₂₆ Π₂₆ + c₅₂ B₅₂ Π₅₂)(u ⊗ v) + O(3)`. -/
lemma jet_Gam (c1 c26 c52 : ℝ) {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J} (hξ : IsLift D ξ)
    (hD : D ∈ 𝓝 ((1 : J), (1 : J))) (hc : ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1))
    (u v : V) : Jet11 (fun p => Gam c1 c26 c52 ξ (qk (u : J) v p).1 (qk (u : J) v p).2) 1
      (c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c52 • toC (Biso52 (projR 2 (u ⊗ₜ v)))) := by
  have h := ((jet_dil c1 u v).mul (jet_shape c26 u v)).mul (jet_rot c52 hξ hD hc u v)
  simp only [one_mul, mul_one] at h
  rwa [add_comm (c52 • _), add_comm (c26 • _)] at h

lemma an_Gam (c1 c26 c52 : ℝ) {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J} (hξ : IsLift D ξ)
    (hD : D ∈ 𝓝 ((1 : J), (1 : J))) (hc : ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1))
    (u v : V) :
    AnalyticAt ℝ (fun p => Gam c1 c26 c52 ξ (qk (u : J) v p).1 (qk (u : J) v p).2) 0 := by
  have a := an_resid (u : J) v 0
  have h1 : AnalyticAt ℝ (fun p => pairDil c1 (qk (u : J) v p).1 (qk (u : J) v p).2) 0 := by
    refine (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp ?_
    have h : AnalyticAt ℝ (fun p => residA (qk (u : J) v p).1 (qk (u : J) v p).2) 0 :=
      an_lin ((1 / 3 : ℝ) • tr) a
    exact (analyticAt_const.mul h).smul analyticAt_const
  have h2 : AnalyticAt ℝ (fun p => pairShape c26 (qk (u : J) v p).1 (qk (u : J) v p).2) 0 := by
    have h : AnalyticAt ℝ (fun p => (residX (qk (u : J) v p).1 (qk (u : J) v p).2 : J)) 0 :=
      an_lin (V.subtype ∘ₗ pi0) a
    exact an_P (an_expJ (h.const_smul (c := c26 / (2 * √7))))
  have h3 : AnalyticAt ℝ (fun p => pairRot c52 ξ (qk (u : J) v p).1 (qk (u : J) v p).2) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
      ((jet_lift hξ hD hc (u : J) v).2.const_smul (c := 2 * c52 / 3))
  exact (h1.mul h2).mul h3

/-- **Theorem 6.15.** The finite pair transport integrates the three structure channels. Let `ξ` be
a compact lift on `D`.

* For `(q, k)` in `D`, `Γ_c(q, k)` lies in `Str₊(J)` and `Γ_c(g q, g k) = g Γ_c(q, k) g⁻¹`;
  `Γ_c(e, k) = I` and `Γ_c(q, e) = I`.
* Under the exchange of `q` and `k` the dilation and the shape do not change and the compact factor
  is inverted.
* If `D` is a neighbourhood of `(e, e)` and `ξ` is continuous at `(e, e)`, the mixed derivative of
  `Γ_c(exp_J(s u), exp_J(t v))` at the origin is
  `(c₁ B₁ Π₁ + c₂₆ B₂₆ Π₂₆ + c₅₂ B₅₂ Π₅₂)(u ⊗ v)` for `u, v` in `V`. -/
theorem pair_transport (c1 c26 c52 : ℝ) {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J}
    (hξ : IsLift D ξ) :
    (∀ q k, (q, k) ∈ D → InStrP (Gam c1 c26 c52 ξ q k)) ∧
    (∀ k, (1, k) ∈ D → Gam c1 c26 c52 ξ 1 k = 1) ∧ (∀ q, (q, 1) ∈ D → Gam c1 c26 c52 ξ q 1 = 1) ∧
    (∀ (g : F4) q k, (q, k) ∈ D →
      Gam c1 c26 c52 ξ (g q) (g k) = F4.toCLM g * Gam c1 c26 c52 ξ q k * F4.toCLM g⁻¹) ∧
    (∀ q k, (q, k) ∈ D → pairDil c1 k q = pairDil c1 q k ∧ pairShape c26 k q = pairShape c26 q k ∧
      pairRot c52 ξ q k * pairRot c52 ξ k q = 1 ∧ pairRot c52 ξ k q * pairRot c52 ξ q k = 1) ∧
    (D ∈ 𝓝 ((1 : J), (1 : J)) → ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1) → ∀ u v : V,
      mix (fun p => Gam c1 c26 c52 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) =
        c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          c52 • toC (Biso52 (projR 2 (u ⊗ₜ v)))) := by
  obtain ⟨r1, r2, r3⟩ := resid_properties
  have unit : ∀ q k, residA q k = 0 → residX q k = 0 → ξ q k = 0 → Gam c1 c26 c52 ξ q k = 1 := by
    intro q k h1 h2 h3
    have e : toC (P 1) = 1 := by rw [P_one]; rfl
    rw [Gam, pairDil, pairShape, pairRot, h1, h2, h3, mul_zero, zero_smul, smul_zero,
      Submodule.coe_zero, smul_zero, expJ_zero, NormedSpace.exp_zero, e, mul_one, mul_one]
  refine ⟨fun q k h => ?_, fun k h => ?_, fun q h => ?_, fun g q k h => ?_, fun q k h => ?_,
    fun hD hc u v => (jet_Gam c1 c26 c52 hξ hD hc u v).mix_eq (an_Gam c1 c26 c52 hξ hD hc u v)⟩
  · exact ((inStrP_dil _).mul (inStrP_P (expJ_mem _))).mul
      (inStrP_exp (derC.smul_mem _ (hξ.der q k h)))
  · obtain ⟨-, -, h1, -, h2, -⟩ := r2 k (hξ.cone _ _ h).2
    exact unit _ _ h1 h2 (hξ.unit_left k h)
  · obtain ⟨-, -, -, h1, -, h2⟩ := r2 q (hξ.cone _ _ h).1
    exact unit _ _ h1 h2 (hξ.unit_right q h)
  · obtain ⟨-, h1, h2⟩ := r3 g q k
    have e1 : pairDil c1 (g q) (g k) = F4.toCLM g * pairDil c1 q k * F4.toCLM g⁻¹ := by
      rw [pairDil, h1, pairDil, exp_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
        ← toCLM_mul, mul_inv_cancel, toCLM_one]
    have e2 : pairShape c26 (g q) (g k) = F4.toCLM g * pairShape c26 q k * F4.toCLM g⁻¹ := by
      rw [pairShape, h2, F4.coe_onV, ← F4.map_smul, expJ_map, P_map_eq, map_mul, map_mul,
        pairShape]
      rfl
    have e3 : pairRot c52 ξ (g q) (g k) = F4.toCLM g * pairRot c52 ξ q k * F4.toCLM g⁻¹ := by
      rw [pairRot, hξ.equiv g q k h, pairRot, ← exp_conj, mul_smul_comm, smul_mul_assoc]
    rw [Gam, e1, e2, e3, Gam, toCLM_conj_mul, toCLM_conj_mul]
  · obtain ⟨-, h1, h2⟩ := r1 q k
    have h3 := (expU ((2 * c52 / 3) • ξ q k)).3
    have h4 := (expU ((2 * c52 / 3) • ξ q k)).4
    refine ⟨by rw [pairDil, pairDil, h1], by rw [pairShape, pairShape, h2], ?_, ?_⟩
    · rw [pairRot, pairRot, hξ.odd q k h, smul_neg]; exact h3
    · rw [pairRot, pairRot, hξ.odd q k h, smul_neg]; exact h4

end AlbertEdgeTransport
