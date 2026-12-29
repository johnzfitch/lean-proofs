/-
"Beyond the Communication Map", Proposition 4.4 as in the paper: `J` is a simple Euclidean Jordan
algebra, and `k` has the law of Haar measure on `Aut(J)°`.

The general statements `haar_null_aut` and `beta_law_aut` have hypotheses on the action, on `dim J₀`
and on a Jordan frame. For a simple `J` these are theorems (`SimplePeirce.lean`,
`Irreducible.lean`): `Aut(J)°` is irreducible on `J₀`, `dim J₀ ≠ 1`, every primitive idempotent
belongs to a Jordan frame, and the spaces `J_ij` have a common dimension `a > 0`.
-/
import CommunicationTransport.Irreducible

namespace CommunicationTransport

open Finset MeasureTheory ProbabilityTheory Jordan

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [FiniteDimensional ℝ J] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {tr : J →ₗ[ℝ] ℝ} {b : Module.Basis κ ℝ J}
  [MeasurableSpace (AutComponent tr b)] [BorelSpace (AutComponent tr b)]
  {μ : Measure (AutComponent tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Proposition 4.4, the mean and the variance, for a simple Euclidean Jordan algebra `J` and `k`
with the law of Haar measure on `Aut(J)°`. The rank is `r = tr e` for the trace of the paper, which
is one at the primitive idempotents (`exists_trace_of_simple`); the statement also holds for the
multiples of this trace. The irreducibility of the action on `J₀ = ker tr`, a hypothesis in the
paper, is `irreducible_aut`. The elements `q` and `K` need not be in the cone. For `r = 1` the space
`J₀` is zero and the variance is zero; the factor `1/dim J₀` is then `1/0`, which is `0` in Lean. -/
theorem haar_null_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hb : IsOrthonormalBasis tr b) {q K : J} (hq : tr q ≠ 0) (hK : tr K ≠ 0) :
    ∫ k, tr (q * act k K) / (tr q * tr K) ∂μ = 1 / tr 1 ∧
    Var[fun k => tr (q * act k K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (centered tr q * centered tr q) / tr q ^ 2) *
        (tr (centered tr K * centered tr K) / tr K ^ 2) ∧
    Var[fun k => tr (q * act k K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (q * q) / tr q ^ 2 - 1 / tr 1) * (tr (K * K) / tr K ^ 2 - 1 / tr 1) := by
  refine haar_null_aut hpos hb (fun W h0 h => irreducible_aut htr hpos hsimple hb h0 h)
    (fun h => finrank_ne_two_of_simple htr hpos hsimple ?_) hq hK
  have h1 := LinearMap.finrank_range_add_finrank_ker tr
  have h2 : LinearMap.range tr = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 => hq ?_)
    rw [h0, LinearMap.zero_apply]
  rw [h2, finrank_top, Module.finrank_self, h] at h1
  exact h1.symm

/-- Proposition 4.4, the Beta law, for a simple Euclidean Jordan algebra `J`, two primitive
idempotents `c`, `c'` and `k` with the law of Haar measure on `Aut(J)°`:
`⟨c, k c'⟩ ∼ Beta(a/2, a(r-1)/2)` with the Peirce constant `a` and the rank `r = tr e`. The trace
has the normalization `tr c = 1` for primitive `c` (`exists_normalized_trace`), and `c ≠ e` says
that `r ≥ 2`. The constant `a` exists by `exists_peirce_constant`. -/
theorem beta_law_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hone : ∀ c : J, IsPrimIdem c → tr c = 1)
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hb : IsOrthonormalBasis tr b) {c c' : J} (hc : IsPrimIdem c) (hc' : IsPrimIdem c')
    (hr : c ≠ 1) {a : ℕ} (ha : ∀ c d : J, IsPrimIdem c → IsPrimIdem d → c * d = 0 →
      Module.finrank ℝ (peirceSpace c d) = a) :
    μ.map (fun k => tr (c * act k c')) =
      betaMeasure ((a : ℝ) / 2) (a * (tr 1 - 1) / 2) := by
  classical
  obtain ⟨s, hcs, hs, h1⟩ := hc.exists_frame
  obtain ⟨d, hd, hdc⟩ : ∃ d ∈ s, d ≠ c := by
    by_contra! h
    refine hr ?_
    rw [← h1, sum_eq_single_of_mem c hcs fun d hd hdc => (hdc (h d hd)).elim]
  obtain ⟨a', ha', ha2, -⟩ := exists_peirce_constant htr hpos hone hsimple
  have h2 : a = a' := by
    rw [← ha c d hc (hs.prim d hd) (hs.orth c hcs d hd hdc.symm),
      ha2 c d hc (hs.prim d hd) (hs.orth c hcs d hd hdc.symm)]
  have hF := hs.jordanFrame htr hpos hone h1
  have h3 := beta_law_aut (μ := μ) htr hpos hb hF (h2 ▸ ha')
    (by rw [Fintype.card_coe]; exact one_lt_card.2 ⟨c, hcs, d, hd, hdc.symm⟩) (i := ⟨c, hcs⟩)
    (fun j hj => ha c j hc (hs.prim j j.2)
      (hs.orth c hcs j j.2 fun h => hj (Subtype.ext h.symm))) hc'.1 (hone c' hc')
  rw [h3, hs.tr_one hone h1, Fintype.card_coe]

end CommunicationTransport
