/-
Appendix A.1 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport", preparation for
Proposition A.1 (1) to (3).

The library `GibbsChart` proves the Jacobian of the Gibbs chart, the derivative of the polar factor
at the unit and the exchange rotation for every Euclidean Jordan algebra with its canonical trace
form. This file makes the Albert algebra of `AlbertPairChannels` an instance of that theory and
identifies the frames, the exponential, the square root, the cone and the polar factor of the two
libraries.
-/
import AlbertPairChannels.FaceTypes
import AlbertPairChannels.Polar
import AlbertPairChannels.Traceless
import GibbsChart.CanonicalTrace
import GibbsChart.Contrast
import GibbsChart.Exchange
import GibbsChart.Jacobian

namespace AlbertEdgeTransport

open AlbertPairChannels AlbertPairChannels.J
open Finset
open scoped RealInnerProductSpace

/-- The Albert algebra is a Euclidean Jordan algebra in the sense of `GibbsChart`. -/
noncomputable instance instEJ : GibbsChart.EuclideanJordan J where
  L := L
  e := 1
  comm' := mul_comm
  one' := one_mul
  jordan' x y := by
    change x * ((x * x) * y) = (x * x) * (x * y)
    rw [mul_comm (x * x) y, ← jordan_identity, mul_comm (x * y)]
  symm' := inner_mul_left

lemma jL (x y : J) : GibbsChart.EuclideanJordan.L x y = x * y := rfl

lemma jP (x : J) : GibbsChart.P x = P x := LinearMap.ext fun y => by
  rw [GibbsChart.P_apply, P_apply]; rfl

/-- A Jordan frame as a frame in the sense of `GibbsChart`. -/
def frameOf {c : Fin 3 → J} (hc : IsFrame c) : GibbsChart.Frame J (Fin 3) where
  c := c
  prim i := ⟨(hc.prim i).1, (hc.prim i).2.1, (hc.prim i).2.2⟩
  orth := hc.orth
  sum_eq := hc.sum

lemma frameOf_diag {c : Fin 3 → J} (hc : IsFrame c) (a : Fin 3 → ℝ) :
    (frameOf hc).diag a = ∑ i, a i • c i := (frameOf hc).diag_def a

instance : GibbsChart.TraceForm J := GibbsChart.traceForm_of_frame (frameOf isFrame_E) fun i => by
  change ⟪E i, E i⟫ = 1
  rw [inner_eq, (isFrame_E.prim i).1, (isPrimitive_iff.1 (isFrame_E.prim i)).2]

instance : Nontrivial J := ⟨⟨E 0, 0, (isFrame_E.prim 0).2.1⟩⟩

lemma jrank : GibbsChart.rank J = 3 := (GibbsChart.card_eq_rank (frameOf isFrame_E)).symm

lemma jtr (x : J) : GibbsChart.tr x = tr x := inner_one_right x

/-- A frame is carried to the standard frame by an automorphism. -/
lemma frame_diag {c : Fin 3 → J} (hc : IsFrame c) : ∃ g : F4, (∀ i, g (c i) = E i) ∧
    ∀ b : Fin 3 → ℝ, g (∑ i, b i • c i) = AlbertPairChannels.diag b := by
  obtain ⟨g, hg⟩ := frame_conj hc
  refine ⟨g, hg, fun b => ?_⟩
  simp only [F4.map_sum, F4.map_smul, hg]
  exact J.ext (fun k => by simp [dg_sum, dg_E]) fun k => by simp [en_sum]

/-- The spectral calculus in a frame. -/
lemma fc_frame {c : Fin 3 → J} (hc : IsFrame c) (f : ℝ → ℝ) (a : Fin 3 → ℝ) :
    fc f (∑ i, a i • c i) = ∑ i, f (a i) • c i := by
  obtain ⟨g, -, h⟩ := frame_diag hc
  refine F4.injective g ?_
  rw [← fc_map, h, h, fc_diag]; rfl

lemma jfun_eq (f : ℝ → ℝ) (x : J) : GibbsChart.jfun f x = fc f x := by
  obtain ⟨c, a, hc, rfl⟩ := exists_frame x
  rw [fc_frame hc, ← frameOf_diag hc, GibbsChart.jfun_diag, frameOf_diag]

lemma jexp_eq (x : J) : GibbsChart.jexp x = expJ x := by
  obtain ⟨c, a, hc, rfl⟩ := exists_frame x
  rw [expJ, fc_frame hc, ← frameOf_diag hc, GibbsChart.jexp_diag, frameOf_diag]

lemma jsqrt_eq (x : J) : GibbsChart.jsqrt x = sqrtJ x := jfun_eq _ x

lemma mem_Om_frame {c : Fin 3 → J} (hc : IsFrame c) (a : Fin 3 → ℝ) :
    ∑ i, a i • c i ∈ Om ↔ ∀ i, 0 < a i := by
  obtain ⟨g, -, h⟩ := frame_diag hc
  exact mem_Om_of (h a)

lemma jocone : GibbsChart.ocone J = Om := by
  refine Set.ext fun x => ?_
  obtain ⟨c, a, hc, rfl⟩ := exists_frame x
  rw [mem_Om_frame hc, ← frameOf_diag hc, GibbsChart.Frame.diag_mem_ocone]

lemma jisqrt_eq {x : J} (hx : x ∈ Om) : GibbsChart.jisqrt x = invJ (sqrtJ x) := by
  obtain ⟨c, a, hc, rfl⟩ := exists_frame x
  obtain ⟨g, -, h⟩ := frame_diag hc
  refine F4.injective g ?_
  have h1 : g (sqrtJ (∑ i, a i • c i)) = AlbertPairChannels.diag fun i => √(a i) :=
    fc_of _ (h a)
  rw [invJ_of h1 (nrm_pos (sqrtJ_mem hx)).ne', ← frameOf_diag hc, GibbsChart.jisqrt_diag,
    frameOf_diag, h]

/-- The polar factor of the two libraries is the same. -/
lemma transporter_eq {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) (x : J) :
    GibbsChart.transporter q K x = Uc q K x := by
  rw [GibbsChart.transporter_apply, Uc_apply hq hK, jisqrt_eq, jP, jP, jP, jsqrt_eq, jsqrt_eq]
  · rw [GibbsChart.score, jP, jsqrt_eq]; rfl
  · rw [GibbsChart.score, jP, jsqrt_eq]; exact starJ_mem hq hK

end AlbertEdgeTransport
