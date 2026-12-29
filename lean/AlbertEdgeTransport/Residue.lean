/-
Sections 6.5 and 6.7 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Proposition
6.8 (the relative spectrum of a pair) and Definition 6.12 with Proposition 6.13 (the symmetric
interaction residue).

The spectrum of `x` in `J` is the multiset of the roots of `z ↦ N(z e - x)`; for `x = g⁻¹ diag d` it
is `{d₀, d₁, d₂}`. The relative eigenvalues of `(q, κ)` are the roots of `z ↦ N(κ - z q)`, and the
scaling and the exchange are read off from this function.

The residue is `½ (R(q, k) + R(k, q))`, where `R(q, k) = P(q^{1/2}) k - q - k + e` is the remainder
whose mixed derivative "Pair Channels, Polar Transport, and the Generic Compact Stratum on the
Albert Algebra" computes. All functions of the pair are zero if one argument is `e`, so near the
origin they are `s t` times the mixed derivative up to `O(3)`.
-/
import AlbertEdgeTransport.Calculus
import AlbertPairChannels.FaceSpectrum
import AlbertPairChannels.AnalyticPolar

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open scoped RealInnerProductSpace

/-! ### Proposition 6.8 -/

section spectrum

/-- The spectrum of `x`, with multiplicities: the roots of `z ↦ N(z e - x)`. -/
noncomputable def specJ (x : J) : Multiset ℝ :=
  (Polynomial.X ^ 3 - Polynomial.C (tr x) * Polynomial.X ^ 2 + Polynomial.C (sig x) * Polynomial.X -
    Polynomial.C (nrm x)).roots

lemma specJ_of {x : J} {g : F4} {d : Fin 3 → ℝ} (h : g x = diag d) :
    specJ x = univ.val.map d := by
  have h1 : tr x = d 0 + d 1 + d 2 := by
    rw [← F4.tr_map g, h, tr_diag, Fin.sum_univ_three]
  have h2 : sig x = d 0 * d 1 + d 1 * d 2 + d 2 * d 0 := by
    have h3 : diag d * diag d = diag (d * d) := by
      have := (isScale_L d).mul (isScale_L d)
      have h4 := this.apply_one
      change diag d * (diag d * 1) = _ at h4
      rwa [mul_one] at h4
    rw [← F4.sig_map g, h, sig, h3, tr_diag, tr_diag, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Pi.mul_apply]; ring
  have h3 : nrm x = d 0 * d 1 * d 2 := by
    rw [← F4.nrm_map g, h, nrm_diag, Fin.prod_univ_three]
  have h4 : (Polynomial.X ^ 3 - Polynomial.C (tr x) * Polynomial.X ^ 2 +
      Polynomial.C (sig x) * Polynomial.X - Polynomial.C (nrm x)) =
      ((univ.val.map d).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]
    change _ = ∏ i, (Polynomial.X - Polynomial.C (d i))
    rw [Fin.prod_univ_three, h1, h2, h3]
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  rw [specJ, h4, Polynomial.roots_multiset_prod_X_sub_C]

/-- The value of the characteristic polynomial: `N(z e - x)`. -/
lemma specJ_poly (x : J) (z : ℝ) : nrm (z • 1 - x) =
    (Polynomial.X ^ 3 - Polynomial.C (tr x) * Polynomial.X ^ 2 +
      Polynomial.C (sig x) * Polynomial.X - Polynomial.C (nrm x)).eval z := by
  obtain ⟨g, d, h⟩ := exists_diag x
  have h1 : g (z • 1 - x) = diag fun i => z - d i := by
    rw [F4.map_sub, F4.map_smul, F4.map_one, h]
    refine J.ext (fun k => ?_) (fun k => ?_) <;> simp
  have h2 : g x = diag d := h
  have h3 : diag d * diag d = diag (d * d) := by
    have h4 := ((isScale_L d).mul (isScale_L d)).apply_one
    change diag d * (diag d * 1) = _ at h4
    rwa [mul_one] at h4
  rw [← F4.nrm_map g, h1, nrm_diag, Fin.prod_univ_three]
  have e1 : tr x = d 0 + d 1 + d 2 := by rw [← F4.tr_map g, h2, tr_diag, Fin.sum_univ_three]
  have e2 : sig x = d 0 * d 1 + d 1 * d 2 + d 2 * d 0 := by
    rw [← F4.sig_map g, h2, sig, h3, tr_diag, tr_diag, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Pi.mul_apply]; ring
  have e3 : nrm x = d 0 * d 1 * d 2 := by rw [← F4.nrm_map g, h2, nrm_diag, Fin.prod_univ_three]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, e1, e2, e3]
  ring

/-- The relative spectrum `spec P(q^{-1/2}) κ`. -/
noncomputable def relSpec (q κ : J) : Multiset ℝ := specJ (P (invJ (sqrtJ q)) κ)

variable {q κ : J}

/-- The relative spectrum is given by the function `z ↦ N(κ - z q)`. -/
lemma relSpec_eq (hq : q ∈ Om) (hκ : κ ∈ Om) {l : Fin 3 → ℝ}
    (h : ∀ z : ℝ, nrm (κ - z • q) = nrm q * ∏ i, (l i - z)) : relSpec q κ = univ.val.map l := by
  obtain ⟨g, l', -, h1, h2⟩ := relspec hκ (Pn_self hq)
  have h1' : relSpec q κ = univ.val.map l' := specJ_of h1
  have h3 : ∀ z, ∏ i, (l' i - z) = ∏ i, (l i - z) := fun z =>
    mul_left_cancel₀ (nrm_pos hq).ne' ((h2 z).symm.trans (h z))
  have h4 : ((univ.val.map l').map fun a => Polynomial.X - Polynomial.C a).prod =
      ((univ.val.map l).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map, Multiset.map_map]
    change ∏ i, (Polynomial.X - Polynomial.C (l' i)) = ∏ i, (Polynomial.X - Polynomial.C (l i))
    refine Polynomial.funext fun z => ?_
    have h5 := h3 z
    simp only [Fin.prod_univ_three] at h5
    simp only [Fin.prod_univ_three, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    linear_combination -h5
  have h5 := congrArg Polynomial.roots h4
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at h5
  rw [h1', h5]

/-- **Proposition 6.8.** Let `λ(q, κ) = spec P(q^{-1/2}) κ` for `q, κ` in `Ω`, a multiset of three
positive numbers.

* The numbers in `λ(q, κ)` are the roots of `z ↦ N(κ - z q)`.
* `λ(s q, t κ) = (t/s) λ(q, κ)` for `s, t > 0`, and `λ(κ, q) = λ(q, κ)⁻¹`, as multisets.
* For fixed `q`, every triple of positive numbers is the relative spectrum of some `κ`. So the
  logarithms of the relative spectrum modulo the common shift fill the quotient of `ℝ³` by the
  line of `(1, 1, 1)`, which has dimension `2`: there are two scale-free logits. -/
theorem relative_spectrum (hq : q ∈ Om) (hκ : κ ∈ Om) :
    (∃ l : Fin 3 → ℝ, (∀ i, 0 < l i) ∧ relSpec q κ = univ.val.map l ∧
      ∀ z : ℝ, nrm (κ - z • q) = nrm q * ∏ i, (l i - z)) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → relSpec (s • q) (t • κ) = (relSpec q κ).map fun x => t / s * x) ∧
    relSpec κ q = (relSpec q κ).map (·⁻¹) ∧
    (∀ l : Fin 3 → ℝ, (∀ i, 0 < l i) → ∃ κ' ∈ Om, relSpec q κ' = univ.val.map l) ∧
    Module.finrank ℝ ((Fin 3 → ℝ) ⧸ Submodule.span ℝ {(1 : Fin 3 → ℝ)}) = 2 := by
  obtain ⟨g, l, hl, h1, h2⟩ := relspec hκ (Pn_self hq)
  have h3 := relSpec_eq hq hκ h2
  refine ⟨⟨l, hl, h3, h2⟩, fun s t hs ht => ?_, ?_, fun l' hl' => ?_, scale_free_count 3 (by simp)⟩
  · rw [h3, Multiset.map_map]
    refine relSpec_eq (smul_mem_Om hq hs) (smul_mem_Om hκ ht) (l := fun i => t / s * l i)
      fun z => ?_
    have e : t • κ - z • s • q = t • (κ - (z * s / t) • q) := by
      rw [smul_sub, smul_smul, smul_smul]; congr 2; field_simp
    rw [e, nrm_smul, nrm_smul, h2]
    simp only [Fin.prod_univ_three]
    field_simp
  · rw [h3, Multiset.map_map]
    refine relSpec_eq hκ hq (l := fun i => (l i)⁻¹) fun z => ?_
    have h4 : nrm κ = nrm q * ∏ i, l i := by simpa using h2 0
    have h5 : ∀ i, l i ≠ 0 := fun i => (hl i).ne'
    by_cases hz : z = 0
    · subst hz
      rw [zero_smul, sub_zero, h4]
      simp only [sub_zero, Fin.prod_univ_three]
      field_simp [h5]
    · have e : q - z • κ = (-z) • (κ - z⁻¹ • q) := by
        rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz]; module
      rw [e, nrm_smul, h2, h4]
      simp only [Fin.prod_univ_three]
      have := h5 0; have := h5 1; have := h5 2
      field_simp
      ring
  · obtain ⟨κ', hκ', h4⟩ := relspec_all hq hl'
    exact ⟨κ', hκ', relSpec_eq hq hκ' h4⟩

/-- **Proposition 6.8** on a face of rank two, the Peirce space `J₁(c)` of an idempotent `c` of
rank two with the norm `σ`: the relative spectrum of a positive pair is a pair of positive numbers
`l₀, l₁`, the eigenvalues of `P(r) κ` for a positive `r` with `P(r) q = c`, that is
`r = q^{-1/2}` in the face, and the zeros of `z ↦ σ(κ - z q)`; it scales by `t/s`; it is inverted by
the exchange; every pair of positive numbers occurs; and one scale-free logit is left. -/
theorem relative_spectrum_face {c q κ : J} (hc : IsRankTwo c) (hq : PosIn (J1 c) q)
    (hκ : PosIn (J1 c) κ) :
    (∃ l : Fin 2 → ℝ, (∀ i, 0 < l i) ∧
      (∃ r, PosIn (J1 c) r ∧ P r q = c ∧ ∃ f : Fin 2 → J, IsPair (1 - c) f ∧
        P r κ = l 0 • f 0 + l 1 • f 1) ∧
      (∀ z : ℝ, sig (κ - z • q) = sig q * ((l 0 - z) * (l 1 - z))) ∧
      (∀ s t : ℝ, 0 < s → 0 < t → ∀ z : ℝ,
        sig (t • κ - z • s • q) = sig (s • q) * ((t / s * l 0 - z) * (t / s * l 1 - z))) ∧
      ∀ z : ℝ, sig (q - z • κ) = sig κ * (((l 0)⁻¹ - z) * ((l 1)⁻¹ - z))) ∧
    (∀ l : Fin 2 → ℝ, (∀ i, 0 < l i) → ∃ κ', PosIn (J1 c) κ' ∧
      ∀ z : ℝ, sig (κ' - z • q) = sig q * ((l 0 - z) * (l 1 - z))) ∧
    Module.finrank ℝ ((Fin 2 → ℝ) ⧸ Submodule.span ℝ {(1 : Fin 2 → ℝ)}) = 1 := by
  obtain ⟨r, hr, hrq⟩ := exists_invSqrt hc hq
  obtain ⟨f, l, hf, hl, h1, h2⟩ := face_relspec hc hq hκ hr hrq
  refine ⟨⟨l, hl, ⟨r, hr, hrq, f, hf, h1⟩, h2, fun s t hs ht =>
    face_relspec_scale hs.ne' ht.ne' h2, fun z => ?_⟩, fun l' hl' => face_relspec_all hc hq hl',
    scale_free_count 2 (by simp)⟩
  have h4 : sig κ = sig q * (l 0 * l 1) := by simpa using h2 0
  have h5 : ∀ i, l i ≠ 0 := fun i => (hl i).ne'
  have := h5 0; have := h5 1
  by_cases hz : z = 0
  · subst hz
    rw [zero_smul, sub_zero, h4]
    field_simp
    ring
  · have e : q - z • κ = (-z) • (κ - z⁻¹ • q) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz]; module
    rw [e, sig_smul, h2, h4]
    field_simp
    ring

end spectrum

/-! ### Curves in the cone -/

section curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma an_expJ {f : E → J} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => expJ (f y)) x := by
  simp only [expJ_eq]
  have h : AnalyticAt ℝ (fun y => exp (toC (L (f y)))) x :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (an_L hf)
  exact ((ContinuousLinearMap.apply ℝ J (1 : J)).analyticAt _).comp h

lemma an_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {A : E → F →L[ℝ] G} {b : E → F} {x : E} (hA : AnalyticAt ℝ A x)
    (hb : AnalyticAt ℝ b x) : AnalyticAt ℝ (fun y => A y (b y)) x :=
  ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).analyticAt_bilinear _).comp₂ hA hb

lemma expJ_zero : expJ 0 = 1 := by
  rw [expJ_eq, map_zero, map_zero, NormedSpace.exp_zero]; rfl

/-- `(s, t) ↦ (exp_J(s u), exp_J(t v))` is analytic. -/
lemma an_curves (u v : J) (p : ℝ × ℝ) : AnalyticAt ℝ (fun p : ℝ × ℝ => expJ (p.1 • u)) p ∧
    AnalyticAt ℝ (fun p : ℝ × ℝ => expJ (p.2 • v)) p :=
  ⟨an_expJ (analyticAt_fst.smul analyticAt_const), an_expJ (analyticAt_snd.smul analyticAt_const)⟩

lemma sqrtJ_one : sqrtJ 1 = 1 := sqrtJ_unique one_mem_Om (one_mul 1)

lemma Ps_one_left : Ps 1 = 1 := by
  change P (sqrtJ 1) = 1
  rw [sqrtJ_one, P_one]; rfl

end curves

/-! ### Definition 6.12 and Proposition 6.13 -/

/-- **Definition 6.12**: the symmetric interaction residue
`Δ(q, k) = ½ (P(q^{1/2}) k + P(k^{1/2}) q) - q - k + e`. -/
noncomputable def resid (q k : J) : J :=
  (1 / 2 : ℝ) • (P (sqrtJ q) k + P (sqrtJ k) q) - q - k + 1

/-- Its scalar component `a(q, k) = ⅓ tr Δ(q, k)`. -/
noncomputable def residA (q k : J) : ℝ := 1 / 3 * tr (resid q k)

/-- Its traceless component `x(q, k) = Π_V Δ(q, k)`. -/
noncomputable def residX (q k : J) : V := pi0 (resid q k)

lemma resid_split (q k : J) : resid q k = residA q k • 1 + (residX q k : J) := by
  rw [residA, residX, coe_pi0]; module

/-- **Proposition 6.13**, the algebraic part: `Δ(q, k) = Δ(k, q)`, `Δ(e, k) = Δ(q, e) = 0` and
`Δ(g q, g k) = g Δ(q, k)`; the same for the two components. -/
theorem resid_properties :
    (∀ q k, resid q k = resid k q ∧ residA q k = residA k q ∧ residX q k = residX k q) ∧
    (∀ k ∈ Om, resid 1 k = 0 ∧ resid k 1 = 0 ∧ residA 1 k = 0 ∧ residA k 1 = 0 ∧
      residX 1 k = 0 ∧ residX k 1 = 0) ∧
    ∀ (g : F4) (q k : J), resid (g q) (g k) = g (resid q k) ∧ residA (g q) (g k) = residA q k ∧
      residX (g q) (g k) = F4.onV g (residX q k) := by
  have h1 : ∀ q k, resid q k = resid k q := fun q k => by simp only [resid]; module
  have h2 : ∀ k ∈ Om, resid 1 k = 0 := fun k hk => by
    rw [resid, sqrtJ_one, P_one, P_sqrtJ_one hk, LinearMap.id_apply]; module
  have h3 : ∀ (g : F4) (q k : J), resid (g q) (g k) = g (resid q k) := fun g q k => by
    simp only [resid, sqrtJ_map, F4.P_map, F4.map_add, F4.map_sub, F4.map_smul, F4.map_one]
  refine ⟨fun q k => ⟨h1 q k, ?_, ?_⟩, fun k hk => ?_, fun g q k => ⟨h3 g q k, ?_, ?_⟩⟩
  · rw [residA, h1, residA]
  · rw [residX, h1, residX]
  · have h4 : resid k 1 = 0 := by rw [h1, h2 k hk]
    refine ⟨h2 k hk, h4, ?_, ?_, ?_, ?_⟩ <;>
      simp only [residA, residX, h2 k hk, h4, map_zero, mul_zero]
  · rw [residA, h3, F4.tr_map, residA]
  · rw [residX, h3, F4.pi0_map, residX]

/-- The pair `(exp_J(s u), exp_J(t v))`. -/
noncomputable def qk (u v : J) (p : ℝ × ℝ) : J × J := (expJ (p.1 • u), expJ (p.2 • v))

lemma qk_mem (u v : J) (p : ℝ × ℝ) : (qk u v p).1 ∈ Om ∧ (qk u v p).2 ∈ Om :=
  ⟨expJ_mem _, expJ_mem _⟩

lemma qk_left (u v : J) (s : ℝ) : qk u v (s, 0) = (expJ (s • u), 1) := by
  rw [qk, zero_smul, expJ_zero]

lemma qk_right (u v : J) (t : ℝ) : qk u v (0, t) = (1, expJ (t • v)) := by
  rw [qk, zero_smul, expJ_zero]

lemma an_resid (u v : J) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun p => resid (qk u v p).1 (qk u v p).2) p := by
  obtain ⟨h1, h2⟩ := an_curves u v p
  have h3 := an_apply (an_Ps h1 (expJ_mem _)) h2
  have h4 := an_apply (an_Ps h2 (expJ_mem _)) h1
  exact ((((h3.add h4).const_smul (c := (1 / 2 : ℝ))).sub h1).sub h2).add analyticAt_const

/-- Near the origin `Δ(exp_J(s u), exp_J(t v)) = s t (u ∘ v) + O(3)`. -/
lemma jet_resid (u v : J) : Jet11 (fun p => resid (qk u v p).1 (qk u v p).2) 0 (u * v) := by
  have key : ∀ u v : J, Jet11 (remR u v) 0 (u * v) := fun u v => by
    have an : AnalyticAt ℝ (remR u v) 0 := by
      obtain ⟨h1, h2⟩ := an_curves u v 0
      exact (((an_apply (an_Ps h1 (expJ_mem _)) h2).sub h1).sub h2).add analyticAt_const
    have h := jet_of_axes an (c := 0) (Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun t => ?_)
    · have e : mix (remR u v) = u * v := mix_remR (ContinuousLinearMap.id ℝ J) u v
      rwa [e] at h
    · simp only [remR, zero_smul, expJ_zero, P_sqrtJ_one (expJ_mem _)]; abel
    · simp only [remR, zero_smul, expJ_zero, sqrtJ_one, P_one, LinearMap.id_apply]; abel
  have h1 := ((key u v).add (key v u).swap).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ J)
  have e : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ J) (u * v + v * u) = u * v := by
    change (1 / 2 : ℝ) • (u * v + v * u) = _
    rw [mul_comm v u]; module
  rw [add_zero, map_zero, e] at h1
  refine h1.congr (Eventually.of_forall fun p => ?_)
  change (1 / 2 : ℝ) • (remR u v p + remR v u (p.2, p.1)) = resid _ _
  simp only [remR, resid, qk]
  module

lemma jet_residA (u v : V) : Jet11 (fun p => residA (qk (u : J) v p).1 (qk (u : J) v p).2) 0
    (1 / 3 * ⟪(u : J), v⟫) := by
  have h := (jet_resid (u : J) v).clm (LinearMap.toContinuousLinearMap ((1 / 3 : ℝ) • tr))
  have e : (1 / 3 : ℝ) * ⟪(u : J), v⟫ =
      LinearMap.toContinuousLinearMap ((1 / 3 : ℝ) • tr) ((u : J) * v) := by
    rw [inner_eq]; rfl
  rw [map_zero, ← e] at h
  exact h

/-- `u ∘ v - ⅓ ⟨u, v⟩ e = ½ Π_V(u × v)`, the traceless part of the Jordan product. -/
lemma coe_vm' (u v : V) : (vm u v : J) = (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) ∧
    (vm u v : J) = (1 / 2 : ℝ) • (pi0 (cross (u : J) v) : J) := by
  constructor
  · rw [coe_vm]; congr 2; rw [Submodule.coe_inner]; ring
  · rw [coe_vm, coe_pi0_cross]; module

lemma jet_residX (u v : V) : Jet11 (fun p => (residX (qk (u : J) v p).1 (qk (u : J) v p).2 : J)) 0
    (vm u v : J) := by
  have h := (jet_resid (u : J) v).clm (LinearMap.toContinuousLinearMap (V.subtype ∘ₗ pi0))
  rw [map_zero] at h
  exact h

/-- **Proposition 6.13**, the mixed derivatives. For `u, v` in `V`, `q_s = exp_J(s u)` and
`k_t = exp_J(t v)`: `∂_s ∂_t Δ = u ∘ v`, `∂_s ∂_t a = ⅓ ⟨u, v⟩` and
`∂_s ∂_t x = u ∘ v - ⅓ ⟨u, v⟩ e = ½ Π_V(u × v)` at the origin. -/
theorem resid_mixed (u v : V) :
    mix (fun p => resid (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) = (u : J) * v ∧
    mix (fun p => residA (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) = 1 / 3 * ⟪(u : J), v⟫ ∧
    mix (fun p => (residX (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))) : J)) =
      (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) ∧
    (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) =
      (1 / 2 : ℝ) • (pi0 (cross (u : J) v) : J) := by
  have an := an_resid (u : J) v 0
  refine ⟨(jet_resid (u : J) v).mix_eq an, (jet_residA u v).mix_eq ?_, ?_, ?_⟩
  · exact an_lin ((1 / 3 : ℝ) • tr) an
  · rw [← (coe_vm' u v).1]
    exact (jet_residX u v).mix_eq (an_lin (V.subtype ∘ₗ pi0) an)
  · rw [← (coe_vm' u v).1, (coe_vm' u v).2]


end AlbertEdgeTransport
