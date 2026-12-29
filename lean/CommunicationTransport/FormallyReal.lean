/-
"Beyond the Communication Map", Section 3.1: the paper's definition of a Euclidean Jordan algebra. A
finite-dimensional Jordan algebra that is formally real, that is, `x² + y² = 0` implies
`x = y = 0`, has an associative positive definite trace form.

The form is `(x, y) ↦ Tr L_{xy}`. It is associative in every Jordan algebra. For `x ≠ 0` the
polynomials `p` with `p(x) = 0` are the multiples of one polynomial, and if `J` is formally real,
this polynomial is a product of different real linear factors: a square factor or a factor
`(X - a)² + b²` gives a sum of two squares that vanishes. Interpolation at the roots gives
`x = ∑ γ E_γ` and `x² = ∑ γ² E_γ` with idempotents `E_γ`, and `Tr L_E > 0` for an idempotent
`E ≠ 0`, since the eigenvalues of `L_E` are `0`, `1/2` and `1`.
-/
import CommunicationTransport.SimplePeirce
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace CommunicationTransport

open Finset Polynomial

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [FiniteDimensional ℝ J]

/-- The trace of `L_E` is positive for an idempotent `E ≠ 0`. -/
lemma Jordan.trace_L_idem {c : J} (hc : c * c = c) :
    0 ≤ LinearMap.trace ℝ J (L c) ∧ (c ≠ 0 → 0 < LinearMap.trace ℝ J (L c)) := by
  set A : Module.End ℝ J := P c with hA
  set B : Module.End ℝ J := (4 : ℝ) • (L c - L c * L c) with hB
  have hAx : ∀ x, A x = (2 : ℝ) • (c * (c * x)) - c * x := fun x => by rw [hA, P_apply, hc]
  have hBx : ∀ x, B x = (4 : ℝ) • (c * x - c * (c * x)) := fun x => rfl
  have h3 := idem_cubic hc
  have hA2 : IsIdempotentElem A := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, hAx, hAx]
    simp only [mul_sub, mul_smul_comm]
    have e1 := h3 x
    have e2 := h3 (c * x)
    linear_combination (norm := module) (2 : ℝ) • e2 + (1 : ℝ) • e1
  have hB2 : IsIdempotentElem B := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, hBx, hBx]
    simp only [mul_sub, mul_smul_comm]
    have e1 := h3 x
    have e2 := h3 (c * x)
    linear_combination (norm := module) (8 : ℝ) • e2 - (4 : ℝ) • e1
  have hL : L c = A + (1 / 2 : ℝ) • B := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.add_apply, LinearMap.smul_apply, hAx, hBx, L_apply]; module
  have hT : LinearMap.trace ℝ J (L c) = (Module.finrank ℝ (LinearMap.range A) : ℝ) +
      1 / 2 * Module.finrank ℝ (LinearMap.range B) := by
    rw [hL, map_add, map_smul, (LinearMap.IsIdempotentElem.isProj_range A hA2).trace,
      (LinearMap.IsIdempotentElem.isProj_range B hB2).trace, smul_eq_mul]
  refine ⟨by rw [hT]; positivity, fun hc0 => ?_⟩
  have h1 : 0 < Module.finrank ℝ (LinearMap.range A) := by
    have h2 : A c = c := by rw [hAx, hc, hc]; module
    exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨c, ⟨c, h2⟩⟩, fun h => hc0 (congrArg Subtype.val h)⟩
  rw [hT]
  positivity

/-- A finite-dimensional formally real Jordan algebra has a linear form `tr` whose form `tr(xy)` is
associative and positive definite. So the hypotheses `htr` and `hpos` of this library hold for every
Euclidean Jordan algebra in the sense of the paper. -/
theorem Jordan.exists_trace_form (hreal : ∀ x y : J, x * x + y * y = 0 → x = 0) :
    ∃ tr : J →ₗ[ℝ] ℝ, (∀ x y z, tr (x * y * z) = tr (x * (y * z))) ∧
      ∀ x, x ≠ 0 → 0 < tr (x * x) := by
  classical
  refine ⟨(LinearMap.trace ℝ J).comp L, fun x y z => trace_L_assoc x y z, fun x hx => ?_⟩
  change 0 < LinearMap.trace ℝ J (L (x * x))
  -- the polynomials that vanish at `x`
  let I : Ideal ℝ[X] :=
    { carrier := {p | ev x p = 0}
      add_mem' := fun {p q} (hp : ev x p = 0) (hq : ev x q = 0) => by
        change ev x (p + q) = 0
        rw [map_add, hp, hq, add_zero]
      zero_mem' := map_zero _
      smul_mem' := fun q p (hp : ev x p = 0) => by
        change ev x (q * p) = 0
        rw [ev_mul, hp, mul_zero] }
  obtain ⟨p, hp⟩ : ∃ p, I = Ideal.span {p} := (IsPrincipalIdealRing.principal I).principal
  have hdvd : ∀ q, ev x q = 0 ↔ p ∣ q := fun q => by
    rw [← Ideal.mem_span_singleton, ← hp]; rfl
  have hp0 : p ≠ 0 := by
    intro h
    have h1 : ev x (minpoly ℝ (L x)) = 0 := by
      rw [ev_apply, minpoly.aeval, LinearMap.zero_apply]
    rw [hdvd, h, zero_dvd_iff] at h1
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (L x)) h1
  -- no factor of `p` is a sum of two squares
  have hsum : ∀ a b g : ℝ[X], g * (a ^ 2 + b ^ 2) = p → p ∣ g * a := by
    intro a b g h
    rw [← hdvd]
    refine hreal _ (ev x (g * b)) ?_
    rw [← ev_mul, ← ev_mul, ← map_add, hdvd]
    exact ⟨g, by rw [← h]; ring⟩
  have hdeg : ∀ g h : ℝ[X], g * h = p → 0 < h.natDegree → ¬p ∣ g := by
    rintro g h rfl hh hd
    obtain ⟨hg0, hh0⟩ := mul_ne_zero_iff.1 hp0
    have := natDegree_le_of_dvd hd hg0
    rw [natDegree_mul hg0 hh0] at this
    omega
  have hcomplex : ∀ z : ℂ, aeval z p = 0 → z.im = 0 := by
    intro z hz
    by_contra him
    obtain ⟨g, hg⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
    have hq : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) = C z.im ^ 2 + (X - C z.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [map_add, map_mul, map_ofNat]
      ring
    have h1 := hsum (C z.im) (X - C z.re) g (by rw [hg, hq, mul_comm])
    refine hdeg g (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)) (by rw [hg, mul_comm]) ?_ ?_
    · rw [show (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) =
        C 1 * X ^ 2 + C (-(2 * z.re)) * X + C (‖z‖ ^ 2) by simp; ring,
        natDegree_quadratic one_ne_zero]
      exact two_pos
    · have h2 : g = g * C z.im * C z.im⁻¹ := by
        rw [mul_assoc, ← C_mul, mul_inv_cancel₀ him, C_1, mul_one]
      rw [h2]
      exact h1.mul_right _
  have hsplit : p.Splits := by
    obtain ⟨q, h1, h2, h3⟩ := exists_prod_multiset_X_sub_C_mul p
    rw [splits_iff_card_roots]
    by_contra hne
    have hq : q.degree ≠ 0 := by
      intro h
      rw [natDegree_eq_of_degree_eq_some h] at h2
      exact hne h2
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q hq
    have hz' : aeval z p = 0 := by rw [← h1, map_mul, hz, mul_zero]
    have hre : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simpa using hcomplex z hz')
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hp0 (by rw [← h1, mul_zero])
    have h4 : z.re ∈ q.roots := by
      rw [mem_roots hq0, IsRoot.def]
      rw [hre, aeval_algebraMap_apply] at hz
      exact (algebraMap ℝ ℂ).injective (by rw [map_zero]; exact hz)
    rw [h3] at h4
    exact Multiset.notMem_zero _ h4
  have hnodup : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    by_contra! h
    rw [count_roots] at h
    obtain ⟨g, hg⟩ := (le_rootMultiplicity_iff hp0).1 h
    have h1 := hsum (X - C r) 0 g (by rw [hg]; ring)
    refine hdeg (g * (X - C r)) (X - C r) (by rw [hg]; ring) ?_ h1
    rw [natDegree_X_sub_C]; exact one_pos
  -- `q(x)` depends only on the values of `q` at the roots of `p`
  set s := p.roots.toFinset with hs
  have hval : ∀ f g : ℝ[X], (∀ r ∈ s, f.eval r = g.eval r) → ev x f = ev x g := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub, hdvd]
    by_cases h0 : f - g = 0
    · rw [h0]; exact dvd_zero p
    refine hsplit.dvd_of_roots_le_roots hp0 ((Multiset.le_iff_subset hnodup).2 fun r hr => ?_)
    rw [mem_roots h0, IsRoot.def, eval_sub, h r (Multiset.mem_toFinset.2 hr), sub_self]
  let E : ℝ → J := fun r => ev x (Lagrange.basis s id r)
  have hbasis : ∀ r ∈ s, ∀ t ∈ s, (Lagrange.basis s id r).eval t = if r = t then 1 else 0 := by
    intro r hr t ht
    split_ifs with h
    · subst h
      exact Lagrange.eval_basis_self (v := (id : ℝ → ℝ)) Function.injective_id.injOn hr
    · exact Lagrange.eval_basis_of_ne (v := (id : ℝ → ℝ)) h ht
  have hE : ∀ r ∈ s, E r * E r = E r := by
    intro r hr
    change ev x _ * ev x _ = ev x _
    rw [← ev_mul]
    refine hval _ _ fun t ht => ?_
    rw [eval_mul, hbasis r hr t ht]; split_ifs <;> simp
  have hpow : ∀ k : ℕ, ev x (X ^ k) = ∑ r ∈ s, r ^ k • E r := by
    intro k
    simp only [E, ← map_smul, ← map_sum]
    refine hval _ _ fun t ht => ?_
    rw [eval_pow, eval_X, eval_finsetSum]
    simp only [eval_smul, smul_eq_mul]
    rw [sum_congr rfl fun r hr => by rw [hbasis r hr t ht]]
    simp [ht]
  have hx1 : x = ∑ r ∈ s, r • E r := by
    have := hpow 1
    simpa only [pow_one, ev_X] using this
  have hx2 : x * x = ∑ r ∈ s, r ^ 2 • E r := by
    rw [← hpow 2, sq, ev_mul, ev_X]
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ s, r • E r ≠ 0 := by
    by_contra! h
    exact hx (hx1.trans (sum_eq_zero h))
  rw [hx2]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine sum_pos' (fun t ht => mul_nonneg (sq_nonneg t) (trace_L_idem (hE t ht)).1) ⟨r, hr, ?_⟩
  have h1 : r ≠ 0 := fun h => hr0 (by rw [h, zero_smul])
  have h2 : E r ≠ 0 := fun h => hr0 (by rw [h, smul_zero])
  exact mul_pos (by positivity) ((trace_L_idem (hE r hr)).2 h2)

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J] [FiniteDimensional ℝ J] in
/-- Conversely, an algebra with a positive definite trace form is formally real. -/
theorem Jordan.formallyReal_of_trace_form {tr : J →ₗ[ℝ] ℝ}
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x y : J) (h : x * x + y * y = 0) : x = 0 := by
  by_contra hx
  have h1 := hpos x hx
  have h2 : 0 ≤ tr (y * y) := by
    by_cases hy : y = 0
    · rw [hy, mul_zero, map_zero]
    · exact (hpos y hy).le
  have h3 := congrArg tr h
  rw [map_add, map_zero] at h3
  linarith

/-- The trace of the paper. A finite-dimensional simple formally real Jordan algebra has exactly one
linear form with an associative positive definite trace form and the value one at every primitive
idempotent. -/
theorem Jordan.exists_trace_of_simple [Nontrivial J] (hreal : ∀ x y : J, x * x + y * y = 0 → x = 0)
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) :
    ∃! tr : J →ₗ[ℝ] ℝ, (∀ x y z, tr (x * y * z) = tr (x * (y * z))) ∧
      (∀ x, x ≠ 0 → 0 < tr (x * x)) ∧ ∀ c, IsPrimIdem c → tr c = 1 := by
  obtain ⟨tr, h1, h2⟩ := exists_trace_form hreal
  exact exists_normalized_trace h1 h2 hsimple

/-- With this normalization `tr x` is the sum of the eigenvalues of `x`: there is a Jordan frame `s`
with `x = ∑ λ_c c` and `tr x = ∑ λ_c`. -/
theorem Jordan.tr_eq_sum_eigenvalues {tr : J →ₗ[ℝ] ℝ}
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hone : ∀ c, IsPrimIdem c → tr c = 1) (x : J) :
    ∃ (s : Finset J) (l : J → ℝ), IsPrimSystem s ∧ ∑ c ∈ s, c = 1 ∧ ∑ c ∈ s, l c • c = x ∧
      tr x = ∑ c ∈ s, l c := by
  obtain ⟨s, l, hs, h1, h2⟩ := exists_frame_diag htr hpos x
  refine ⟨s, l, hs, h1, h2, ?_⟩
  rw [← h2, map_sum]
  exact sum_congr rfl fun c hc => by rw [map_smul, hone c (hs.prim c hc), smul_eq_mul, mul_one]

end CommunicationTransport
