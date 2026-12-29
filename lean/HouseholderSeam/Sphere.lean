/-
"The Householder Seam is the Self-Cup of the Tautological Class", Non-example 10.2 and the topology
behind Theorem 8.1: cocycles of degree one on the sphere `S^{m-1}`.

`isCob1_sphere`: for `m ≥ 3` every locally constant cocycle on every open cover of `S^{m-1}` is a
coboundary on the same cover. This is `H¹(S^{m-1}; A) = 0` for a discrete group `A`. The proof
covers the sphere by the complements of two opposite points. Each is a Euclidean space by
stereographic projection, so the cocycle is a coboundary there, and the two solutions differ by a
constant because the intersection is connected.

`isCob1_circle`: the pull-back to the circle `S^1` of a cocycle on `Refl 2` with values in `ℤ/2` is
a coboundary, because `S^1 → Refl 2` has degree two. The proof solves the cocycle on the line, along
`θ ↦ (cos θ, sin θ)`.
-/
import HouseholderSeam.ReflectorSpace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace HouseholderSeam

open Set Topology Module

variable {m : ℕ} {I A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]

/-- The sphere `S^{m-1}` is connected for `m ≥ 2`. -/
lemma isPreconnected_univ_sph (hm : 2 ≤ m) : IsPreconnected (univ : Set (Sph m)) := by
  have h : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    refine isPreconnected_sphere ?_ 0 1
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hm
  exact (Subtype.preconnectedSpace h).isPreconnected_univ

instance (n : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- On the complement of a point of the sphere every cocycle is a coboundary. -/
lemma cob_punctured {n : ℕ} {U : I → Set (Sph (n + 1))} (hU : IsCover U)
    {c : I → I → Sph (n + 1) → A} (hc : IsCocycle1 U c) (v : Sph (n + 1)) :
    ∃ b : I → Sph (n + 1) → A, (∀ i, ContinuousOn (b i) (U i ∩ {v}ᶜ)) ∧
      ∀ i j x, x ≠ v → x ∈ U i → x ∈ U j → b j x - b i x = c i j x := by
  let e := stereographic' n v
  have ht : e.target = univ := stereographic'_target v
  have hs : e.source = {v}ᶜ := stereographic'_source v
  have hf : Continuous e.symm := by
    have := e.symm.continuousOn
    rwa [e.symm_source, ht, continuousOn_univ] at this
  obtain ⟨b, hb, h⟩ := (hc.comp hf (V := fun i => e.symm ⁻¹' U i) (r := id)
    fun _ => subset_rfl).isCob1_of_simplyConnected (hU.preimage hf)
  have inv : ∀ x, x ≠ v → e.symm (e x) = x := fun x hx =>
    e.left_inv (by rw [hs]; exact hx)
  refine ⟨fun i x => b i (e x), fun i => ?_, fun i j x hx hi hj => ?_⟩
  · refine (hb i).comp (e.continuousOn.mono fun x hx => ?_) fun x hx => ?_
    · rw [hs]; exact hx.2
    · rw [mem_preimage, inv x hx.2]; exact hx.1
  · have := h i j (e x) (by rwa [mem_preimage, inv x hx]) (by rwa [mem_preimage, inv x hx])
    simpa only [id, inv x hx] using this

/-- **`H¹(S^{m-1}; A) = 0` for `m ≥ 3`** (used in Theorem 8.1(3) and in Non-example 10.2): every
locally constant cocycle of degree one on an open cover of the sphere is a coboundary, on the same
cover. -/
theorem isCob1_sphere (hm : 3 ≤ m) {U : I → Set (Sph m)} (hU : IsCover U) {c : I → I → Sph m → A}
    (hc : IsCocycle1 U c) : IsCob1 U c := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let v : Sph (n + 1) := Sph.mk (Pi.single 0 1) (by simp)
  have hv : -v ≠ v := by
    intro h
    have := congrArg (fun x : Sph (n + 1) => x.1 0) h
    simp [v, Sph.mk] at this
    norm_num at this
  obtain ⟨b, hb, h⟩ := cob_punctured hU hc v
  obtain ⟨b', hb', h'⟩ := cob_punctured hU hc (-v)
  -- the difference of the two solutions does not depend on the index
  choose idx hidx using hU.exists_mem
  have hd : ∀ i x, x ≠ v → x ≠ -v → x ∈ U i →
      b i x - b' i x = b (idx x) x - b' (idx x) x := by
    intro i x h1 h2 hi
    have e1 := h (idx x) i x h1 (hidx x) hi
    have e2 := h' (idx x) i x h2 (hidx x) hi
    rw [← e2] at e1
    have : b i x - b' i x - (b (idx x) x - b' (idx x) x) =
        (b i x - b (idx x) x) - (b' i x - b' (idx x) x) := by abel
    rw [← sub_eq_zero, this, e1, sub_self]
  have hcont : ContinuousOn (fun x => b (idx x) x - b' (idx x) x) ({v}ᶜ ∩ {-v}ᶜ) := by
    intro x hx
    have ho : IsOpen (U (idx x) ∩ {v}ᶜ ∩ {-v}ᶜ) :=
      ((hU.isOpen _).inter isOpen_compl_singleton).inter isOpen_compl_singleton
    have hmem : x ∈ U (idx x) ∩ {v}ᶜ ∩ {-v}ᶜ := ⟨⟨hidx x, hx.1⟩, hx.2⟩
    have hc1 : ContinuousOn (fun y => b (idx x) y - b' (idx x) y) (U (idx x) ∩ {v}ᶜ ∩ {-v}ᶜ) :=
      ((hb _).mono inter_subset_left).sub ((hb' _).mono fun y hy => ⟨hy.1.1, hy.2⟩)
    refine ((hc1.continuousAt (ho.mem_nhds hmem)).congr ?_).continuousWithinAt
    filter_upwards [ho.mem_nhds hmem] with y hy
    exact hd _ y hy.1.2 hy.2 hy.1.1
  have hconn : IsPreconnected ({v}ᶜ ∩ {-v}ᶜ : Set (Sph (n + 1))) := by
    let e := stereographic' n v
    have ht : e.target = univ := stereographic'_target v
    have hs : e.source = {v}ᶜ := stereographic'_source v
    have hf : Continuous e.symm := by
      have := e.symm.continuousOn
      rwa [e.symm_source, ht, continuousOn_univ] at this
    have : ({v}ᶜ ∩ {-v}ᶜ : Set (Sph (n + 1))) = e.symm '' {e (-v)}ᶜ := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨e x, fun h3 => h2 ?_, e.left_inv (by rw [hs]; exact h1)⟩
        exact e.injOn (by rw [hs]; exact h1) (by rw [hs]; exact hv) h3
      · rintro ⟨y, hy, rfl⟩
        have hy1 : y ∈ e.target := by rw [ht]; trivial
        refine ⟨?_, fun h3 => hy ?_⟩
        · have := e.map_target hy1
          rwa [hs] at this
        · rw [mem_singleton_iff] at h3 ⊢
          rw [← h3, e.right_inv hy1]
    rw [this]
    refine (IsConnected.isPreconnected ?_).image _ hf.continuousOn
    refine isConnected_compl_singleton_of_one_lt_rank ?_ _
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  obtain ⟨d, -, hd'⟩ := hconn.eqOn_const_of_mapsTo (isDiscrete_univ_iff.2 inferInstance) hcont
    (fun _ _ => mem_univ _) ⟨(0 : A), mem_univ _⟩
  -- glue
  have hglue : ∀ i x, x ≠ v → x ≠ -v → x ∈ U i → b i x = b' i x + d := by
    intro i x h1 h2 hi
    have e : b (idx x) x - b' (idx x) x = d := hd' ⟨h1, h2⟩
    rw [← e, ← hd i x h1 h2 hi]; abel
  refine ⟨fun i x => if x = v then b' i x + d else b i x, fun i x hx => ?_, fun i j x hi hj => ?_⟩
  · by_cases hxv : x = v
    · have ho : IsOpen (U i ∩ {-v}ᶜ) := (hU.isOpen i).inter isOpen_compl_singleton
      have hmem : x ∈ U i ∩ {-v}ᶜ := ⟨hx, by rw [hxv]; exact hv.symm⟩
      have hc1 : ContinuousOn (fun y => b' i y + d) (U i ∩ {-v}ᶜ) :=
        (hb' i).add continuousOn_const
      refine ((hc1.continuousAt (ho.mem_nhds hmem)).congr ?_).continuousWithinAt
      filter_upwards [ho.mem_nhds hmem] with y hy
      by_cases hyv : y = v
      · rw [ite_eq_left hyv]
      · rw [ite_eq_right hyv]; exact (hglue i y hyv hy.2 hy.1).symm
    · have ho : IsOpen (U i ∩ {v}ᶜ) := (hU.isOpen i).inter isOpen_compl_singleton
      have hmem : x ∈ U i ∩ {v}ᶜ := ⟨hx, hxv⟩
      refine (((hb i).continuousAt (ho.mem_nhds hmem)).congr ?_).continuousWithinAt
      filter_upwards [ho.mem_nhds hmem] with y hy
      exact (ite_eq_right hy.2).symm
  · by_cases hxv : x = v
    · simp only [ite_eq_left hxv]
      rw [← h' i j x (by rw [hxv]; exact hv.symm) hi hj]; abel
    · simp only [ite_eq_right hxv]
      exact h i j x hxv hi hj

/-! ### The circle -/

/-- The parametrization of the circle by the angle. -/
noncomputable def ang (θ : ℝ) : Sph 2 :=
  Sph.mk ![Real.cos θ, Real.sin θ] (by simp [← sq])

lemma continuous_ang : Continuous ang := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

lemma ang_add_pi (θ : ℝ) : ang (θ + Real.pi) = -ang θ := by
  ext i; fin_cases i <;> simp [ang, Sph.mk]

lemma ang_eq {θ ψ : ℝ} (h : ang θ = ang ψ) : ∃ k : ℤ, θ = ψ + k * (2 * Real.pi) := by
  have h0 : Real.cos θ = Real.cos ψ := congrArg (fun x : Sph 2 => x.1 0) h
  have h1 : Real.sin θ = Real.sin ψ := congrArg (fun x : Sph 2 => x.1 1) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
  exact ⟨k, by linarith⟩

lemma exists_ang (x : Sph 2) : ∃ θ ∈ Icc (-Real.pi) Real.pi, ang θ = x := by
  have hx := x.dot
  rw [Matrix.vec2_dotProduct] at hx
  let z : ℂ := ⟨x.1 0, x.1 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]; exact hx
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  ext i; fin_cases i
  · change Real.cos z.arg = x.1 0
    rw [Complex.cos_arg hz0, hz, div_one]
  · change Real.sin z.arg = x.1 1
    rw [Complex.sin_arg, hz, div_one]

lemma isQuotientMap_ang : IsQuotientMap ang := by
  refine IsQuotientMap.of_comp (f := (Subtype.val : Icc (-Real.pi) Real.pi → ℝ))
    continuous_subtype_val continuous_ang ?_
  have hc : Continuous (ang ∘ (Subtype.val : Icc (-Real.pi) Real.pi → ℝ)) :=
    continuous_ang.comp continuous_subtype_val
  refine hc.isClosedMap.isQuotientMap hc fun x => ?_
  obtain ⟨θ, hθ, h⟩ := exists_ang x
  exact ⟨⟨θ, hθ⟩, h⟩

/-- The pull-back to `S^1` of a cocycle on `Refl 2` with values in `ℤ/2` is a coboundary. -/
theorem isCob1_circle {U : I → Set (Refl 2)} (hU : IsCover U) {c : I → I → Refl 2 → ZMod 2}
    (hc : IsCocycle1 U c) : IsCob1 (fun i => ax ⁻¹' U i) fun i j x => c i j (ax x) := by
  classical
  have hf : Continuous fun θ => ax (ang θ) := continuous_ax.comp continuous_ang
  obtain ⟨b, hb, h⟩ := (hc.comp hf (V := fun i => (fun θ => ax (ang θ)) ⁻¹' U i) (r := id)
    fun _ => subset_rfl).isCob1_of_simplyConnected (hU.preimage hf)
  have hper : ∀ θ, ax (ang (θ + Real.pi)) = ax (ang θ) := fun θ => by rw [ang_add_pi, ax_neg]
  -- the change of the solution over half a turn is a constant
  choose idx hidx using fun θ => hU.exists_mem (ax (ang θ))
  have hd : ∀ i θ, ax (ang θ) ∈ U i → b i (θ + Real.pi) - b i θ =
      b (idx θ) (θ + Real.pi) - b (idx θ) θ := by
    intro i θ hi
    have e1 := h (idx θ) i θ (hidx θ) hi
    have e2 := h (idx θ) i (θ + Real.pi) (by rw [mem_preimage, hper]; exact hidx θ)
      (by rw [mem_preimage, hper]; exact hi)
    simp only [id, hper] at e1 e2
    rw [← e1] at e2
    linear_combination e2
  have hcont : Continuous fun θ => b (idx θ) (θ + Real.pi) - b (idx θ) θ := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    have ho := (hU.isOpen (idx θ)).preimage hf
    have hc1 : ContinuousOn (fun ψ => b (idx θ) (ψ + Real.pi) - b (idx θ) ψ)
        ((fun ψ => ax (ang ψ)) ⁻¹' U (idx θ)) := by
      refine ((hb _).comp (continuous_add_const _).continuousOn fun ψ hψ => ?_).sub (hb _)
      rw [mem_preimage, hper]; exact hψ
    refine (hc1.continuousAt (ho.mem_nhds (hidx θ))).congr ?_
    filter_upwards [ho.mem_nhds (hidx θ)] with ψ hψ
    exact hd _ ψ hψ
  have hk : ∀ θ, b (idx θ) (θ + Real.pi) - b (idx θ) θ =
      b (idx 0) (0 + Real.pi) - b (idx 0) 0 := fun θ =>
    PreconnectedSpace.constant inferInstance hcont
  -- so there is no change over a full turn
  have hfull : ∀ i, Function.Periodic
      (fun θ => if ax (ang θ) ∈ U i then b i θ else 0) (2 * Real.pi) := by
    intro i θ
    have e : θ + 2 * Real.pi = θ + Real.pi + Real.pi := by ring
    simp only [e, hper]
    by_cases hi : ax (ang θ) ∈ U i
    · rw [ite_eq_left hi, ite_eq_left hi]
      have e1 := (hd i θ hi).trans (hk θ)
      have e2 := (hd i (θ + Real.pi) (by rw [hper]; exact hi)).trans (hk _)
      rw [← sub_eq_zero, show b i (θ + Real.pi + Real.pi) - b i θ =
        (b i (θ + Real.pi + Real.pi) - b i (θ + Real.pi)) + (b i (θ + Real.pi) - b i θ) by ring,
        e1, e2]
      exact z2_add_self _
    · rw [ite_eq_right hi, ite_eq_right hi]
  choose s _ hs' using exists_ang
  have hval : ∀ i θ, ax (ang θ) ∈ U i → b i (s (ang θ)) = b i θ := by
    intro i θ hi
    obtain ⟨k, hk⟩ := ang_eq (hs' (ang θ))
    have e := (hfull i).int_mul k θ
    rw [← hk, hs', ite_eq_left hi, ite_eq_left hi] at e
    exact e
  refine ⟨fun i x => b i (s x), fun i => ?_, fun i j x hi hj => ?_⟩
  · rw [isQuotientMap_ang.continuousOn_isOpen_iff ((hU.isOpen i).preimage continuous_ax)]
    exact (hb i).congr fun θ hθ => hval i θ hθ
  · have e := h i j (s x) (by rw [mem_preimage, hs']; exact hi)
      (by rw [mem_preimage, hs']; exact hj)
    simpa only [id, hs'] using e

end HouseholderSeam
