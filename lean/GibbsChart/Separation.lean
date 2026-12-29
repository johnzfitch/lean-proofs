/-
"Softmax Beyond the Simplex", Section 9.6 and 9.7: spectrum-only mechanisms (Definition 9.18), the
separation beyond individual spectra (Proposition 9.19) and the second variation of the overlap of
two frames (Proposition 9.21).

In Proposition 9.19 the two exchanged positions are arbitrary distinct indices `i, j` of the frame,
with `μ_i ≠ μ_j`; the paper takes the first two and `μ_1 > μ_2`. The space `W` of values is any real
vector space with a linear action of `Aut(J)`, that is, a homomorphism `Aut(J) → End(W)`.
Proposition 9.21 is `orbit_quartic` of `Orbit.lean` for the one-parameter group `exp(t D_z)`.
-/
import GibbsChart.Contrast
import GibbsChart.Exchange
import GibbsChart.Invariants
import GibbsChart.Representation

namespace GibbsChart

open scoped InnerProductSpace Topology
open Finset Module

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J]

/-- Definition 9.18: a map on tuples of elements of `J` is spectrum-only if it factors through the
individual spectra, each taken as a multiset of eigenvalues with multiplicity. -/
def SpectrumOnly {m X : Type*} (F : (m → J) → X) : Prop :=
  ∃ G : (m → Multiset ℝ) → X, ∀ x, F x = G fun j => spec (x j)

omit [TraceForm J] in
/-- A map is spectrum-only exactly if it does not distinguish tuples with the same spectra. -/
lemma spectrumOnly_iff {m X : Type*} [Nonempty X] (F : (m → J) → X) :
    SpectrumOnly F ↔ ∀ x y : m → J, (∀ j, spec (x j) = spec (y j)) → F x = F y := by
  classical
  constructor
  · rintro ⟨G, hG⟩ x y h
    rw [hG, hG, funext h]
  · intro h
    refine ⟨fun s => if h : ∃ x : m → J, (fun j => spec (x j)) = s then F h.choose else
      Classical.arbitrary X, fun x => ?_⟩
    have h1 : ∃ y : m → J, (fun j => spec (y j)) = fun j => spec (x j) := ⟨x, rfl⟩
    refine Eq.trans ?_ (dite_eq_left h1).symm
    exact h _ _ fun j => (congrFun h1.choose_spec j).symm

/-! ### Proposition 9.19 -/

section Routing
variable {m : Type*} [Fintype m] {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The output `O = ∑_j ⟨ρ, E_j⟩ V_j` of a layer with query state `ρ`, effects `E_j` and values
`V_j`. -/
noncomputable def layerOutput (ρ : J) (E : m → J) (V : m → W) : W := ∑ j, ⟪ρ, E j⟫_ℝ • V j

/-- The two-key effect family `(q, e - q)`. -/
noncomputable def pairEffect (q : J) : Fin 2 → J := ![q, e - q]

omit [FiniteDimensional ℝ J] [TraceForm J] in
@[simp] lemma pairEffect_zero (q : J) : pairEffect q 0 = q := rfl

omit [FiniteDimensional ℝ J] [TraceForm J] in
@[simp] lemma pairEffect_one (q : J) : pairEffect q 1 = e - q := rfl

/-- The outputs of a layer transform by `g` if the state, the effects and the values do; for the
trivial action the output is invariant. -/
theorem layerOutput_equivariant (ρW : JAut J →* Module.End ℝ W) (g : JAut J) (ρ : J) (E : m → J)
    (V : m → W) :
    (∀ j, ⟪g.1 ρ, g.1 (E j)⟫_ℝ = ⟪ρ, E j⟫_ℝ) ∧
      layerOutput (g.1 ρ) (fun j => g.1 (E j)) (fun j => ρW g (V j)) = ρW g (layerOutput ρ E V) ∧
      layerOutput (g.1 ρ) (fun j => g.1 (E j)) V = layerOutput ρ E V := by
  have h : ∀ j, ⟪g.1 ρ, g.1 (E j)⟫_ℝ = ⟪ρ, E j⟫_ℝ := fun j => g.inner_map_map _ _
  refine ⟨h, ?_, ?_⟩
  · simp only [layerOutput, h, map_sum, map_smul]
  · simp only [layerOutput, h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [TraceForm J] [FiniteDimensional ℝ J] [DecidableEq ι] in
lemma Frame.e_sub_diag (F : Frame J ι) (μ : ι → ℝ) : e - F.diag μ = F.diag fun i => 1 - μ i := by
  rw [← F.diag_one, ← F.diag_sub]; rfl

omit [DecidableEq ι] in
/-- Permuting the coefficients does not change the spectrum. -/
lemma Frame.spec_diag_comp (F : Frame J ι) (s : Equiv.Perm ι) (a : ι → ℝ) :
    spec (F.diag (a ∘ s)) = spec (F.diag a) := by
  rw [spec_diag, spec_diag, ← Multiset.map_map]
  congr 1
  exact Multiset.map_univ_val_equiv s

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma pairEffect_sum {q : J} : ∑ j, pairEffect q j = e := by
  rw [Fin.sum_univ_two]; simp

omit [TraceForm J] in
/-- With `S = ∑ A_j = e` the effect layer returns the pair unchanged. -/
lemma effect_pairEffect (q : J) (j : Fin 2) : effect (pairEffect q) j = pairEffect q j := by
  rw [effect, pairEffect_sum, jisqrt_e, P_e]; rfl

/-- Proposition 9.19 (separation beyond individual spectra): let `p = ∑ μ_k c_k` be a state with
`μ_k > 0`, `∑ μ_k = 1`, and let `q'` be `p` with the coefficients at `i` and `j` exchanged, where
`μ_i ≠ μ_j`. The effect families `(p, e - p)` and `(q', e - q')` consist of effects and sum to `e`,
so the effect layer leaves them unchanged. With query state `p` and values `V_1 ≠ V_2` the outputs
satisfy `O - O' = (μ_i - μ_j)² (V_1 - V_2) ≠ 0`, the probabilities are nonnegative with sum one, the
individual spectra of the two configurations agree, and every spectrum-only mechanism returns the
same value on both. -/
theorem separation (F : Frame J ι) {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) (h1 : ∑ k, μ k = 1) {i j : ι}
    (hij : i ≠ j) (hne : μ i ≠ μ j) (V : Fin 2 → W) (hV : V 0 ≠ V 1) :
    let p := F.diag μ
    let q' := F.diag (μ ∘ Equiv.swap i j)
    (p ∈ stateO J ∧ q' ∈ stateO J) ∧
      (∀ k, pairEffect p k ∈ cone J ∧ pairEffect q' k ∈ cone J) ∧
      (∑ k, pairEffect p k = e ∧ ∑ k, pairEffect q' k = e) ∧
      (effect (pairEffect p) = pairEffect p ∧ effect (pairEffect q') = pairEffect q') ∧
      (layerOutput p (pairEffect p) V - layerOutput p (pairEffect q') V =
          (μ i - μ j) ^ 2 • (V 0 - V 1) ∧
        layerOutput p (pairEffect p) V ≠ layerOutput p (pairEffect q') V) ∧
      ((∀ k, 0 ≤ ⟪p, pairEffect p k⟫_ℝ ∧ 0 ≤ ⟪p, pairEffect q' k⟫_ℝ) ∧
        ∑ k, ⟪p, pairEffect p k⟫_ℝ = 1 ∧ ∑ k, ⟪p, pairEffect q' k⟫_ℝ = 1) ∧
      (spec p = spec q' ∧ ∀ k, spec (pairEffect p k) = spec (pairEffect q' k)) ∧
      ∀ {X : Type*} (G : (Option (Fin 2) → J) → X), SpectrumOnly G →
        G (fun o => o.elim p (pairEffect p)) = G (fun o => o.elim p (pairEffect q')) := by
  intro p q'
  have hle : ∀ k, μ k ≤ 1 := fun k =>
    h1 ▸ single_le_sum (f := μ) (fun l _ => (hμ l).le) (mem_univ k)
  have h1' : ∑ k, (μ ∘ Equiv.swap i j) k = 1 := (Equiv.sum_comp (Equiv.swap i j) μ).trans h1
  have hp : p ∈ stateO J := ⟨F.diag_mem_ocone.2 hμ, by rw [F.tr_diag]; exact h1⟩
  have hq : q' ∈ stateO J := ⟨F.diag_mem_ocone.2 fun k => hμ _, by rw [F.tr_diag]; exact h1'⟩
  have c1 : ∀ k, pairEffect p k ∈ cone J ∧ pairEffect q' k ∈ cone J := by
    intro k
    fin_cases k
    · exact ⟨ocone_subset hp.1, ocone_subset hq.1⟩
    · change e - F.diag μ ∈ cone J ∧ e - F.diag (μ ∘ Equiv.swap i j) ∈ cone J
      rw [F.e_sub_diag, F.e_sub_diag, F.diag_mem_cone, F.diag_mem_cone]
      exact ⟨fun k => sub_nonneg.2 (hle k), fun k => sub_nonneg.2 (hle _)⟩
  have hpe : ⟪p, (e : J)⟫_ℝ = 1 := by
    exact hp.2
  have h3 : ⟪p, p⟫_ℝ - ⟪p, q'⟫_ℝ = (μ i - μ j) ^ 2 := by
    rw [F.inner_diag, F.inner_diag, ← sum_sub_distrib]
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
      sum_eq_zero fun k hk => ?_]
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    · rw [mem_erase, mem_erase] at hk
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.1, sub_self]
  have h4 : layerOutput p (pairEffect p) V - layerOutput p (pairEffect q') V =
      (μ i - μ j) ^ 2 • (V 0 - V 1) := by
    simp only [layerOutput, Fin.sum_univ_two, pairEffect_zero, pairEffect_one, inner_sub_right]
    rw [← h3]; module
  have h5 : spec p = spec q' := by
    exact (F.spec_diag_comp (Equiv.swap i j) μ).symm
  have h6 : ∀ k, spec (pairEffect p k) = spec (pairEffect q' k) := by
    intro k
    fin_cases k
    · exact h5
    · change spec (e - F.diag μ) = spec (e - F.diag (μ ∘ Equiv.swap i j))
      rw [F.e_sub_diag, F.e_sub_diag]
      exact (F.spec_diag_comp (Equiv.swap i j) fun k => 1 - μ k).symm
  refine ⟨⟨hp, hq⟩, c1, ⟨pairEffect_sum, pairEffect_sum⟩,
    ⟨funext fun k => effect_pairEffect _ k, funext fun k => effect_pairEffect _ k⟩,
    ⟨h4, fun h => ?_⟩,
    ⟨fun k => ⟨?_, ?_⟩, ?_, ?_⟩, ⟨h5, h6⟩, ?_⟩
  · rw [h, sub_self] at h4
    rcases smul_eq_zero.1 h4.symm with h7 | h7
    · exact hne (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7))
    · exact hV (sub_eq_zero.1 h7)
  · exact inner_nonneg_of_cone (ocone_subset hp.1) (c1 k).1
  · exact inner_nonneg_of_cone (ocone_subset hp.1) (c1 k).2
  · rw [← inner_sum, pairEffect_sum, hpe]
  · rw [← inner_sum, pairEffect_sum, hpe]
  · rintro X G ⟨G', hG⟩
    rw [hG, hG]
    congr 1
    funext o
    cases o with
    | none => rfl
    | some k => exact h6 k

/-- Proposition 9.19(a): if `J` is frame-transitive, the states `p` and `q'` lie in one orbit of
`Aut(J)`. -/
theorem separation_orbit (hJ : FrameTransitive J) (F : Frame J ι) (μ : ι → ℝ) (i j : ι) :
    ∃ g : JAut J, g.1 (F.diag μ) = F.diag (μ ∘ Equiv.swap i j) := by
  exact (hJ.spec_eq_iff_orbit _ _).1 (F.spec_diag_comp (Equiv.swap i j) μ).symm

/-- Proposition 9.19(d): if `J_ij ≠ 0`, there are a derivation `D` and the path `q(t) = exp(tD) p`
of constant spectrum with `q(0) = p` and `q(π/2) = q'`. If `μ_i ≠ μ_j`, the readout probability
`⟨p, E_1(t)⟩ = ⟨p, q(t)⟩` is not constant on the path, and neither is the output, which is
`⟨p, q(t)⟩ (V_1 - V_2) + V_2`. -/
theorem separation_path (F : Frame J ι) {i j : ι} (hij : i ≠ j) (hJ : F.blk i j ≠ ⊥) (μ : ι → ℝ) :
    ∃ (D : J →ₗ[ℝ] J) (hD : D ∈ Der J), (expGroup hD 0).1 (F.diag μ) = F.diag μ ∧
      (expGroup hD (Real.pi / 2)).1 (F.diag μ) = F.diag (μ ∘ Equiv.swap i j) ∧
      (∀ t, spec ((expGroup hD t).1 (F.diag μ)) = spec (F.diag μ)) ∧
      (μ i ≠ μ j → ∃ t, ⟪F.diag μ, (expGroup hD t).1 (F.diag μ)⟫_ℝ ≠
        ⟪F.diag μ, (expGroup hD 0).1 (F.diag μ)⟫_ℝ) ∧
      (μ i ≠ μ j → ∀ V : Fin 2 → W, V 0 ≠ V 1 →
        ∃ t, layerOutput (F.diag μ) (pairEffect ((expGroup hD t).1 (F.diag μ))) V ≠
          layerOutput (F.diag μ) (pairEffect ((expGroup hD 0).1 (F.diag μ))) V) := by
  obtain ⟨z, hz, hn⟩ := F.exists_blk_norm hJ
  obtain ⟨h0, h1, h2⟩ := exchange_path F hij hz hn μ
  have h3 := F.inner_diag_swap hij μ
  refine ⟨_, frameDer_mem z (F.c i), h0, h1, h2, fun hne => ⟨Real.pi / 2, fun h => ?_⟩,
    fun hne V hV => ⟨Real.pi / 2, fun h => ?_⟩⟩
  · rw [h0, h1] at h
    rw [h, sub_self] at h3
    exact hne (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3.symm))
  · rw [h0, h1, ← sub_eq_zero] at h
    have h4 : layerOutput (F.diag μ) (pairEffect (F.diag (μ ∘ Equiv.swap i j))) V -
        layerOutput (F.diag μ) (pairEffect (F.diag μ)) V = -((μ i - μ j) ^ 2 • (V 0 - V 1)) := by
      simp only [layerOutput, Fin.sum_univ_two, pairEffect_zero, pairEffect_one, inner_sub_right]
      rw [← h3]; module
    rw [h4, neg_eq_zero, smul_eq_zero, sub_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at h
    exact h.elim hne hV

end Routing

/-! ### Proposition 9.21 -/

section Overlap
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [TraceForm J] [FiniteDimensional ℝ J] in
/-- Different blocks of a frame are orthogonal. -/
lemma Frame.inner_blk_pair (F : Frame J ι) {p q : Pair ι} (h : p ≠ q) {v w : J}
    (hv : v ∈ F.blk p.1.1 p.1.2) (hw : w ∈ F.blk q.1.1 q.1.2) : ⟪v, w⟫_ℝ = 0 := by
  classical
  refine F.inner_blk_blk p.ne q.ne ?_ ?_ hv hw
  · exact fun h' => h (Subtype.ext (Prod.ext h'.1 h'.2))
  · rintro ⟨h1, h2⟩
    have h3 := p.2; have h4 := q.2
    rw [h1, h2] at h3
    exact absurd h3 (not_lt.2 h4.le)

omit [TraceForm J] [FiniteDimensional ℝ J] in
/-- `D_z p = ∑_{i<j} (μ_i - μ_j) z_ij`, and its norm. -/
lemma Frame.tanDer_diag_norm (F : Frame J ι) (z : F.Blocks) (μ : ι → ℝ) :
    F.tanDer z (F.diag μ) = ∑ p : Pair ι, (μ p.1.1 - μ p.1.2) • (z p : J) ∧
      ‖F.tanDer z (F.diag μ)‖ ^ 2 = ∑ p : Pair ι, (μ p.1.1 - μ p.1.2) ^ 2 * ‖z p‖ ^ 2 := by
  have h1 := F.tanDer_diag z μ
  refine ⟨h1, ?_⟩
  rw [h1, ← real_inner_self_eq_norm_sq, _root_.sum_inner]
  refine sum_congr rfl fun p _ => ?_
  rw [inner_sum, sum_eq_single p]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [Submodule.norm_coe]; ring
  · intro q _ hq
    rw [inner_smul_left, inner_smul_right, F.inner_blk_pair hq.symm (z p).2 (z q).2, mul_zero,
      mul_zero]
  · simp

/-- Proposition 9.21 (relative-frame overlap has negative-definite second variation): let
`p = ∑ μ_k c_k` be a state with pairwise distinct positive `μ_k`, `z` a nonzero element of the frame
tangent, `D_z = ∑_{i<j} 4 [L_{z_ij}, L_{c_i}]` and `q(t) = exp(t D_z) p`. Then `q(t)` has the
spectrum of `p` for all `t`; `q(t)` and `e - q(t)` lie in the closed cone; `D_z p = ∑ (μ_i - μ_j)
z_ij`; the function `f(t) = ⟨p, q(t)⟩` is even with `f'(0) = 0` and
`f''(0) = -‖D_z p‖² = -∑ (μ_i - μ_j)² ‖z_ij‖² < 0`; `f(t) = f(0) + f''(0) t²/2 + O(t⁴)`, with the
bound `‖p‖ ‖D_z⁴ p‖ t⁴` for all `t`; and `f`, the first-outcome probability of the layer built from
`q(t), e - q(t)`, is not constant. -/
theorem overlap_variation (F : Frame J ι) {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) (h1 : ∑ k, μ k = 1)
    (hi : Function.Injective μ) {z : F.Blocks} (hz : z ≠ 0) :
    let p := F.diag μ
    let D := F.tanDer z
    let q := fun t : ℝ => (expGroup (F.tanDer_mem z) t).1 p
    let f := fun t : ℝ => ⟪p, q t⟫_ℝ
    let s := ∑ p : Pair ι, (μ p.1.1 - μ p.1.2) ^ 2 * ‖z p‖ ^ 2
    (∀ t, spec (q t) = spec p) ∧ (∀ t, q t ∈ cone J ∧ e - q t ∈ cone J) ∧
      D p = ∑ p : Pair ι, (μ p.1.1 - μ p.1.2) • (z p : J) ∧
      (deriv f 0 = 0 ∧ deriv (deriv f) 0 = -‖D p‖ ^ 2 ∧ ‖D p‖ ^ 2 = s ∧ 0 < s) ∧
      (∀ t, f (-t) = f t) ∧
      (∀ t, |f t - (⟪p, p⟫_ℝ - 1 / 2 * s * t ^ 2)| ≤ ‖p‖ * ‖D (D (D (D p)))‖ * t ^ 4) ∧
      ∃ t, f t ≠ f 0 := by
  intro p D q f s
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have hD : D ∈ Der J := F.tanDer_mem z
  obtain ⟨h2, h3⟩ := F.tanDer_diag_norm z μ
  have hq : ∀ t, q t = NormedSpace.exp (t • clm D) p := fun t => by
    rw [← expGroup_clm hD]; rfl
  have hskew : ∀ x y, ⟪clm D x, y⟫_ℝ = -⟪x, clm D y⟫_ℝ := fun x y => inner_der hD x y
  have hs : 0 < s := by
    obtain ⟨r, hr⟩ : ∃ r, z r ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    refine sum_pos' (fun r _ => by positivity) ⟨r, mem_univ _, ?_⟩
    have h4 : μ r.1.1 - μ r.1.2 ≠ 0 := sub_ne_zero.2 (hi.ne r.ne)
    positivity
  have ho : ∀ (t : ℝ) x, ‖NormedSpace.exp (t • clm D) x‖ = ‖x‖ := fun t x => by
    rw [← expGroup_clm hD]; exact (expGroup hD t).norm_map x
  have hf : f = fun t => ⟪p, NormedSpace.exp (t • clm D) p⟫_ℝ := funext fun t => by
    simp only [f, hq]
  have hU := hasDerivAt_exp_smul_const (clm D) (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hU
  have hC : ContDiffAt ℝ 2 (fun t : ℝ => NormedSpace.exp (t • clm D)) 0 := by
    have e1 : ContDiff ℝ 2 (fun t : ℝ => t • clm D) := contDiff_id.smul contDiff_const
    exact ((NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt).comp (0 : ℝ) e1.contDiffAt
  have h5 := orbit_curvature hC (by simp) (fun t => ho t) p
  rw [hU.deriv, ← hf] at h5
  have h6 : ∀ t, |f t - (⟪p, p⟫_ℝ - 1 / 2 * s * t ^ 2)| ≤ ‖p‖ * ‖D (D (D (D p)))‖ * t ^ 4 :=
    fun t => by
      have h7 := orbit_quartic hskew ho p t
      have h8 : f t - (⟪p, p⟫_ℝ - 1 / 2 * s * t ^ 2) =
          ⟪p, NormedSpace.exp (t • clm D) p⟫_ℝ - (‖p‖ ^ 2 - t ^ 2 / 2 * ‖clm D p‖ ^ 2) := by
        have h9 : ‖clm D p‖ ^ 2 = s := h3
        rw [hf, h9, real_inner_self_eq_norm_sq]; ring
      rw [h8]; exact h7
  have hsp : ∀ t, spec (q t) = spec p := fun t => (expGroup hD t).spec_map p
  refine ⟨hsp, fun t => ⟨?_, ?_⟩, h2, ⟨h5.1, h5.2.1, h3, hs⟩, fun t => ?_, h6, ?_⟩
  · exact (expGroup hD t).map_mem_cone_iff.2 (F.diag_mem_cone.2 fun k => (hμ k).le)
  · have h7 : e - q t = (expGroup hD t).1 (e - p) := by rw [map_sub, (expGroup hD t).map_e]
    rw [h7]
    refine (expGroup hD t).map_mem_cone_iff.2 ?_
    rw [F.e_sub_diag, F.diag_mem_cone]
    exact fun k => sub_nonneg.2 (h1 ▸ single_le_sum (f := μ) (fun l _ => (hμ l).le) (mem_univ k))
  · change ⟪p, (expGroup hD (-t)).1 p⟫_ℝ = ⟪p, (expGroup hD t).1 p⟫_ℝ
    rw [expGroup_apply, expGroup_apply, neg_smul, real_inner_comm]
    exact inner_opExp (fun x y => by
      rw [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.smul_apply, inner_neg_left,
        inner_smul_left, inner_smul_right, inner_der hD, RCLike.conj_to_real]; ring) p p
  · by_contra hc
    push Not at hc
    have h7 : f = fun _ => f 0 := funext hc
    have h8 := h5.2.1
    rw [h7] at h8
    simp only [deriv_const'] at h8
    have h9 : ‖clm D p‖ ^ 2 = s := h3
    rw [h9] at h8
    linarith

end Overlap

end GibbsChart
