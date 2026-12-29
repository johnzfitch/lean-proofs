/-
Section 6.8 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Corollary 6.17, the
completeness of the normalized mixed 2-jet on the Albert carrier.

`Hom_{F₄}(V ⊗ V, str J)` has the basis `B₁ Π₁, B₂₆ Π₂₆, B₅₂ Π₅₂`, by the type ledger of
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra". The mixed
derivative of an equivariant unit-normalized `Φ` with values in `Str₊(J)` is an element of that
space: its values lie in `str(J)` by `jet_mem_strJ`, it is bilinear by Lemma 6.16, and the
equivariance passes to the `s t` term.
-/
import AlbertEdgeTransport.PairTransport

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open Representation (IntertwiningMap)
open scoped RealInnerProductSpace

/-- `d₁ B₁ Π₁ + d₂₆ B₂₆ Π₂₆ + d₅₂ B₅₂ Π₅₂` as an equivariant map from `V ⊗ V` to `str(J)`. -/
noncomputable def jetHom (d : ℝ × ℝ × ℝ) : IntertwiningMap rhoVV rhoS :=
  d.1 • B1I.comp (projR 0) + d.2.1 • B26I.comp (projR 1) + d.2.2 • B52I.comp (projR 2)

lemma jetHom_apply (d : ℝ × ℝ × ℝ) (θ : V ⊗[ℝ] V) : (jetHom d θ).1 =
    d.1 • Biso1 (projR 0 θ) + d.2.1 • Biso26 (projR 1 θ) + d.2.2 • Biso52 (projR 2 θ) := rfl

/-- **Corollary 6.17**, the first display: every equivariant linear map from `V ⊗ V` to `str(J)` is
`d₁ B₁ Π₁ + d₂₆ B₂₆ Π₂₆ + d₅₂ B₅₂ Π₅₂` for exactly one triple `d`. -/
theorem hom_basis (f : IntertwiningMap rhoVV rhoS) : ∃! d : ℝ × ℝ × ℝ, f = jetHom d := by
  obtain ⟨⟨n1, h1⟩, ⟨n2, h2⟩, ⟨n3, h3⟩, -⟩ := transport_maps
  obtain ⟨h4, h5⟩ := no_equivariant_transport
  let G : ℝ × ℝ × ℝ → ∀ i, IntertwiningMap (rhoR i) rhoS := fun d i => match i with
    | 0 => d.1 • B1I
    | 1 => d.2.1 • B26I
    | 2 => d.2.2 • B52I
    | 3 => 0
    | 4 => 0
  have e : ∀ d, jetHom d = (homVV rhoS).symm (G d) := fun d => by
    refine IntertwiningMap.ext (LinearMap.ext fun θ => ?_)
    change _ = (∑ i, (G d i).comp (projR i)) θ
    rw [Fin.sum_univ_five]
    change jetHom d θ = (d.1 • B1I) (projR 0 θ) + (d.2.1 • B26I) (projR 1 θ) +
      (d.2.2 • B52I) (projR 2 θ) + 0 + 0
    rw [add_zero, add_zero]; rfl
  have inj : ∀ {i : Fin 5} {B : IntertwiningMap (rhoR i) rhoS}, B ≠ 0 → ∀ {a b : ℝ},
      a • B = b • B → a = b := by
    intro i B hB a b h
    have h6 : (a - b) • B = 0 := (sub_smul a b B).trans (sub_eq_zero.2 h)
    exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_right hB)
  obtain ⟨d1, e1⟩ := h1 (homVV rhoS f 0)
  obtain ⟨d2, e2⟩ := h2 (homVV rhoS f 1)
  obtain ⟨d3, e3⟩ := h3 (homVV rhoS f 2)
  refine ⟨(d1, d2, d3), ?_, fun d hd => ?_⟩
  · change f = jetHom _
    rw [e, LinearEquiv.eq_symm_apply]
    funext i
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
    · exact h4 _
    · exact h5 _
  · have hd' : homVV rhoS f = G d := by rw [← LinearEquiv.eq_symm_apply, ← e]; exact hd
    refine Prod.ext (inj n1 ?_) (Prod.ext (inj n2 ?_) (inj n3 ?_))
    · rw [← e1]; exact (congrFun hd' 0).symm
    · rw [← e2]; exact (congrFun hd' 1).symm
    · rw [← e3]; exact (congrFun hd' 2).symm

lemma hasDerivAt_expJ (u : J) : HasDerivAt (fun s : ℝ => expJ (s • u)) u 0 := by
  have h3 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toC (L u)) 0).clm_apply
    (hasDerivAt_const (0 : ℝ) (1 : J))
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t => expJ_smul t u)
  rw [zero_smul, NormedSpace.exp_zero, mul_one, map_zero, add_zero]
  exact mul_one u

/-- **Corollary 6.17.** Let `Φ` be a function of a pair with values in `Str₊(J)`, defined on a
neighbourhood `D` of `(e, e)` and analytic at `(e, e)`, with `Φ(e, k) = Φ(q, e) = I` and
`Φ(g q, g k) = g Φ(q, k) g⁻¹`. Then its mixed derivative
`(u, v) ↦ ∂_s ∂_t Φ(exp_J(s u), exp_J(t v))` at the origin, for `u, v` in `V`, is an element of
`Hom_{F₄}(V ⊗ V, str J)`, and it is `d₁ B₁ Π₁ + d₂₆ B₂₆ Π₂₆ + d₅₂ B₅₂ Π₅₂` for exactly one triple
`d`. -/
theorem jet_complete {Φ : J × J → J →L[ℝ] J} {D : Set (J × J)} (hD : D ∈ 𝓝 ((1 : J), (1 : J)))
    (hΦ : AnalyticAt ℝ Φ (1, 1)) (hs : ∀ p ∈ D, InStrP (Φ p))
    (hl : ∀ k, ((1 : J), k) ∈ D → Φ (1, k) = 1) (hr : ∀ q, (q, (1 : J)) ∈ D → Φ (q, 1) = 1)
    (he : ∀ (g : F4) q k, (q, k) ∈ D → (g q, g k) ∈ D →
      Φ (g q, g k) = F4.toCLM g * Φ (q, k) * F4.toCLM g⁻¹) :
    (∃ f : IntertwiningMap rhoVV rhoS, ∀ u v : V,
      mix (fun p => Φ (expJ (p.1 • (u : J)), expJ (p.2 • (v : J)))) = toC (f (u ⊗ₜ v)).1) ∧
    ∃! d : ℝ × ℝ × ℝ, ∀ u v : V,
      mix (fun p => Φ (expJ (p.1 • (u : J)), expJ (p.2 • (v : J)))) =
        d.1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + d.2.1 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          d.2.2 • toC (Biso52 (projR 2 (u ⊗ₜ v))) := by
  have jc : ∀ u v : J, Jet11 (fun p => Φ (qk u v p)) 1 (mix fun p => Φ (qk u v p)) := by
    intro u v
    obtain ⟨h1, h2⟩ := an_curves u v 0
    have h0 : qk u v 0 = (1, 1) := by
      rw [qk, Prod.fst_zero, Prod.snd_zero, zero_smul, zero_smul, expJ_zero]
    refine jet_of_axes (hΦ.comp_of_eq (h1.prod h2) h0) ?_ ?_
    · have t : Tendsto (fun s : ℝ => qk u v (s, 0)) (𝓝 0) (𝓝 (1, 1)) :=
        (tendsto_qk u v).comp (by
          have : Continuous fun s : ℝ => (s, (0 : ℝ)) := by fun_prop
          exact this.tendsto 0)
      filter_upwards [t.eventually hD] with s h3
      have h4 : qk u v (s, 0) ∈ D := h3
      rw [qk_left] at h4
      exact (congrArg Φ (qk_left u v s)).trans (hr _ h4)
    · have t : Tendsto (fun s : ℝ => qk u v (0, s)) (𝓝 0) (𝓝 (1, 1)) :=
        (tendsto_qk u v).comp (by
          have : Continuous fun s : ℝ => ((0 : ℝ), s) := by fun_prop
          exact this.tendsto 0)
      filter_upwards [t.eventually hD] with s h3
      have h4 : qk u v (0, s) ∈ D := h3
      rw [qk_right] at h4
      exact (congrArg Φ (qk_right u v s)).trans (hl _ h4)
  have hm : ∀ u v : J, mix (fun p => Φ (qk u v p)) = jet11 Φ 1 u v := fun u v => by
    have t : Tendsto (fun x : J => (x, (1 : J))) (𝓝 1) (𝓝 (1, 1)) := by
      have : Continuous fun x : J => (x, (1 : J)) := by fun_prop
      exact this.tendsto 1
    exact jet11_curves (γ₁ := fun s : ℝ => expJ (s • u)) (γ₂ := fun s : ℝ => expJ (s • v))
      hΦ.contDiffAt ((t.eventually hD).mono fun x hx => hr x hx)
      (by simp only [zero_smul, expJ_zero]) (by simp only [zero_smul, expJ_zero])
      (hasDerivAt_expJ u) (hasDerivAt_expJ v) (hasFDerivAt_id 1)
  have mem : ∀ u v : J, (jet11 Φ 1 u v).toLinearMap ∈ strJ := fun u v => by
    rw [← hm]
    exact jet_mem_strJ (jc u v) (((tendsto_qk u v).eventually hD).mono fun p hp => hs _ hp)
  have eqv : ∀ (g : F4) (u v : J),
      jet11 Φ 1 (g u) (g v) = F4.toCLM g * jet11 Φ 1 u v * F4.toCLM g⁻¹ := fun g u v => by
    have h1 := jc (g u) (g v)
    have h2 := (jc u v).clm (((ContinuousLinearMap.mul ℝ (J →L[ℝ] J)).flip (F4.toCLM g⁻¹)).comp
      (ContinuousLinearMap.mul ℝ (J →L[ℝ] J) (F4.toCLM g)))
    rw [hm] at h1 h2
    refine (h1.unique ((h2.congr ?_))).2
    filter_upwards [(tendsto_qk u v).eventually hD, (tendsto_qk (g u) (g v)).eventually hD]
      with p h3 h4
    have e : qk (g u) (g v) p = (g (qk u v p).1, g (qk u v p).2) := by
      simp only [qk, ← F4.map_smul, expJ_map]
    have h4' : qk (g u) (g v) p ∈ D := h4
    have h3' : ((qk u v p).1, (qk u v p).2) ∈ D := h3
    rw [e] at h4' ⊢
    exact (he g _ _ h3' h4').symm
  let f : IntertwiningMap rhoVV rhoS :=
    ⟨TensorProduct.lift (LinearMap.mk₂ ℝ
      (fun u v : V => (⟨(jet11 Φ 1 (u : J) v).toLinearMap, mem _ _⟩ : strJ))
      (fun u u' v => Subtype.ext (congrArg ContinuousLinearMap.toLinearMap
        (show jet11 Φ 1 ((u + u' : V) : J) v = jet11 Φ 1 (u : J) v + jet11 Φ 1 (u' : J) v by
          rw [Submodule.coe_add, map_add]; rfl)))
      (fun r u v => Subtype.ext (congrArg ContinuousLinearMap.toLinearMap
        (show jet11 Φ 1 ((r • u : V) : J) v = r • jet11 Φ 1 (u : J) v by
          rw [Submodule.coe_smul, map_smul]; rfl)))
      (fun u v v' => Subtype.ext (congrArg ContinuousLinearMap.toLinearMap
        (show jet11 Φ 1 (u : J) ((v + v' : V) : J) = jet11 Φ 1 (u : J) v + jet11 Φ 1 (u : J) v' by
          rw [Submodule.coe_add, map_add])))
      (fun r u v => Subtype.ext (congrArg ContinuousLinearMap.toLinearMap
        (show jet11 Φ 1 (u : J) ((r • v : V) : J) = r • jet11 Φ 1 (u : J) v by
          rw [Submodule.coe_smul, map_smul])))), fun g => by
      refine TensorProduct.ext' fun u v => Subtype.ext ?_
      exact congrArg ContinuousLinearMap.toLinearMap (eqv g u v)⟩
  have hf : ∀ u v : V, mix (fun p => Φ (expJ (p.1 • (u : J)), expJ (p.2 • (v : J)))) =
      toC (f (u ⊗ₜ v)).1 := fun u v => hm u v
  have cv : ∀ (d : ℝ × ℝ × ℝ) (u v : V), toC (jetHom d (u ⊗ₜ v)).1 =
      d.1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + d.2.1 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          d.2.2 • toC (Biso52 (projR 2 (u ⊗ₜ v))) := fun d u v => by
    rw [jetHom_apply, map_add, map_add, map_smul, map_smul, map_smul]
  refine ⟨⟨f, hf⟩, ?_⟩
  obtain ⟨d, h1, h2⟩ := hom_basis f
  refine ⟨d, fun u v => ?_, fun d' hd' => h2 d' ?_⟩
  · have h1' : f = jetHom d := h1
    rw [hf, h1', cv]
  · refine IntertwiningMap.ext (TensorProduct.ext' fun u v => Subtype.ext ?_)
    refine toC_injective ?_
    exact (hf u v).symm.trans ((hd' u v).trans (cv d' u v).symm)

/-- **Corollary 6.17**, the last part: every triple is realized. For every `c` there is a compact
lift for which `Γ_c` satisfies the hypotheses of `jet_complete`, and the triple of its mixed
derivative is `c`. -/
theorem jet_realized (c : ℝ × ℝ × ℝ) : ∃ (D : Set (J × J)) (ξ : J → J → J →L[ℝ] J),
    IsLift D ξ ∧ D ∈ 𝓝 ((1 : J), (1 : J)) ∧
    AnalyticAt ℝ (fun p : J × J => Gam c.1 c.2.1 c.2.2 ξ p.1 p.2) (1, 1) ∧
    (∀ p ∈ D, InStrP (Gam c.1 c.2.1 c.2.2 ξ p.1 p.2)) ∧
    (∀ k, ((1 : J), k) ∈ D → Gam c.1 c.2.1 c.2.2 ξ 1 k = 1) ∧
    (∀ q, (q, (1 : J)) ∈ D → Gam c.1 c.2.1 c.2.2 ξ q 1 = 1) ∧
    (∀ (g : F4) q k, (q, k) ∈ D → Gam c.1 c.2.1 c.2.2 ξ (g q) (g k) =
      F4.toCLM g * Gam c.1 c.2.1 c.2.2 ξ q k * F4.toCLM g⁻¹) ∧
    ∀ u v : V, mix (fun p =>
        Gam c.1 c.2.1 c.2.2 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) =
      c.1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c.2.1 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c.2.2 • toC (Biso52 (projR 2 (u ⊗ₜ v))) := by
  obtain ⟨r, hr, hB⟩ := exists_logChart
  have hB := hB r hr le_rfl
  obtain ⟨h1, h2, h3⟩ := isLift_log hB fun Z hZ => ⟨by simpa using hZ.1, neg_mem hZ.2⟩
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := pair_transport c.1 c.2.1 c.2.2 h1
  refine ⟨_, _, h1, h2, ?_, fun p hp => t1 p.1 p.2 hp, t2, t3, t4, t6 h2 h3⟩
  have a1 : AnalyticAt ℝ (fun p : J × J => p.1) (1, 1) := analyticAt_fst
  have a2 : AnalyticAt ℝ (fun p : J × J => p.2) (1, 1) := analyticAt_snd
  have a : AnalyticAt ℝ (fun p : J × J => resid p.1 p.2) (1, 1) := by
    have h4 := an_apply (an_Ps a1 one_mem_Om) a2
    have h5 := an_apply (an_Ps a2 one_mem_Om) a1
    exact ((((h4.add h5).const_smul (c := (1 / 2 : ℝ))).sub a1).sub a2).add analyticAt_const
  have b1 : AnalyticAt ℝ (fun p : J × J => pairDil c.1 p.1 p.2) (1, 1) := by
    refine (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp ?_
    have h : AnalyticAt ℝ (fun p : J × J => residA p.1 p.2) (1, 1) :=
      an_lin ((1 / 3 : ℝ) • tr) a
    exact (analyticAt_const.mul h).smul analyticAt_const
  have b2 : AnalyticAt ℝ (fun p : J × J => pairShape c.2.1 p.1 p.2) (1, 1) := by
    have h : AnalyticAt ℝ (fun p : J × J => (residX p.1 p.2 : J)) (1, 1) :=
      an_lin (V.subtype ∘ₗ pi0) a
    exact an_P (an_expJ (h.const_smul (c := c.2.1 / (2 * √7))))
  have b3 := (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
    ((logF_Uc hB (mem_of_mem_nhds h2)).2.2.const_smul (c := 2 * c.2.2 / 3))
  exact (b1.mul b2).mul b3

end AlbertEdgeTransport
