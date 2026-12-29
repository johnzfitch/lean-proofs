/-
"The Shadow Line", Lemma 9.1, the sentence on the smaller planes: `𝕂P²` for `𝕂 = ℝ, ℂ, ℍ` is
totally geodesic in `𝕆P²`.

The points of `𝕆P²` are the primitive idempotents of `J = J₃(𝕆)`, and `𝕂P²` is the set of those with
entries in `𝕂 ⊂ 𝕆`. The tangent space of `𝕆P²` at `p` is `J_{1/2}(p)`. The geodesic from `p` in the
direction `z` is `exp(tD)p` with `D = -4[L_p, L_z]`, an element of the complement `𝔪` of the Lie
algebra of the stabilizer; this is the description of the geodesics of a symmetric space. If the
entries of `p` and `z` are in `𝕂`, then `D` maps the matrices with entries in `𝕂` to such matrices,
and so does `exp(tD)`. So the geodesic stays in `𝕂P²` (`totally_geodesic`).
-/
import AlbertPairChannels.Diagonal
import ShadowLine.CayleyPlane
import TripleCoincidence.Homomorphisms

namespace ShadowLine

open AlbertPairChannels hiding Str polar
open AlbertPairChannels.J TripleCoincidence RotationSeparation
open Module (finrank)

variable {p z : J}

/-- The subalgebras `ℝ, ℂ, ℍ, 𝕆` of `𝕆`. -/
noncomputable def subalg : Fin 4 → Submodule ℝ Oct :=
  ![Submodule.span ℝ {1}, Alg.sub .C, Alg.sub .H, ⊤]

/-- The four subspaces are closed under the product and the conjugation, and they increase. -/
theorem subalg_closed (i : Fin 4) : 1 ∈ subalg i ∧
    (∀ x ∈ subalg i, ∀ y ∈ subalg i, x * y ∈ subalg i) ∧ ∀ x ∈ subalg i, star x ∈ subalg i := by
  fin_cases i
  · refine ⟨Submodule.mem_span_singleton_self 1, fun x hx y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine Submodule.mem_span_singleton.2 ⟨a * b, ?_⟩
      ext1 <;> simp [mul_smul, smul_comm a b]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
      ext1 <;> simp
  · exact ⟨Alg.one_mem .C, fun x hx y hy => Alg.mul_mem .C hx hy, fun x hx => Alg.star_mem .C hx⟩
  · exact ⟨Alg.one_mem .H, fun x hx y hy => Alg.mul_mem .H hx hy, fun x hx => Alg.star_mem .H hx⟩
  · exact ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

theorem subalg_mono : subalg 0 ≤ subalg 1 ∧ subalg 1 ≤ subalg 2 ∧ subalg 2 ≤ subalg 3 :=
  ⟨(Submodule.span_singleton_le_iff_mem _ _).2 (Alg.one_mem .C), fun _ hx => hx.1, le_top⟩

/-- The dimensions of the four subalgebras are `1, 2, 4, 8`. -/
theorem finrank_subalg (i : Fin 4) : finrank ℝ (subalg i) = ![1, 2, 4, 8] i := by
  fin_cases i
  · exact finrank_span_singleton fun h => one_ne_zero (α := Quaternion ℝ) (congrArg Oct.fst h)
  · let e : Alg.sub .C ≃ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun x => (x.1.fst.re, x.1.fst.imI)
        map_add' := fun x y => rfl
        map_smul' := fun r x => by simp
        invFun := fun y => ⟨Oct.mk ⟨y.1, y.2, 0, 0⟩ 0, rfl, rfl, rfl⟩
        left_inv := fun ⟨x, h1, h2, h3⟩ => Subtype.ext (by
          refine Oct.ext (Quaternion.ext _ _ rfl rfl ?_ ?_) ?_
          · exact h2.symm
          · exact h3.symm
          · exact h1.symm)
        right_inv := fun y => rfl }
    exact e.finrank_eq.trans (by simp)
  · let e : Alg.sub .H ≃ₗ[ℝ] Quaternion ℝ :=
      { toFun := fun x => x.1.fst
        map_add' := fun x y => rfl
        map_smul' := fun r x => rfl
        invFun := fun y => ⟨Oct.mk y 0, rfl⟩
        left_inv := fun ⟨x, h1⟩ => Subtype.ext (by
          ext1
          · rfl
          · exact h1.symm)
        right_inv := fun y => rfl }
    exact e.finrank_eq.trans Quaternion.finrank_eq_four
  · exact (finrank_top ℝ Oct).trans finrank_Oct

/-- The elements of `J₃(𝕆)` with entries in a subspace `S` of `𝕆`. -/
noncomputable def hermIn (S : Submodule ℝ Oct) : Submodule ℝ J where
  carrier := {x | ∀ k, x.en k ∈ S}
  zero_mem' k := by rw [en_zero]; exact S.zero_mem
  add_mem' hx hy k := by rw [J.en_add]; exact S.add_mem (hx k) (hy k)
  smul_mem' r x hx k := by rw [J.en_smul]; exact S.smul_mem r (hx k)

/-- `J₃(𝕂)` is closed under the Jordan product. -/
lemma hermIn_mul (i : Fin 4) {x y : J} (hx : x ∈ hermIn (subalg i)) (hy : y ∈ hermIn (subalg i)) :
    x * y ∈ hermIn (subalg i) := fun k => by
  obtain ⟨-, h1, h2⟩ := subalg_closed i
  rw [en_mul]
  exact (subalg i).smul_mem _ ((subalg i).add_mem ((subalg i).add_mem ((subalg i).add_mem
    ((subalg i).smul_mem _ (hy k)) ((subalg i).smul_mem _ (hx k)))
    (h2 _ (h1 _ (hx _) _ (hy _)))) (h2 _ (h1 _ (hy _) _ (hx _))))

/-- The points of the plane `𝕂P²`: the primitive idempotents with entries in `𝕂`. -/
def planeK (i : Fin 4) : Set J := {p | IsPrimitive p ∧ p ∈ hermIn (subalg i)}

/-- The geodesic of `𝕆P²` from `p` in the direction `z ∈ J_{1/2}(p)`. -/
noncomputable def geo (p z : J) (t : ℝ) : J := expF (t • (-4 : ℝ) • brD p z) p

/-- A tangent vector at `p` of a curve in `𝕂P²` is in `J_{1/2}(p)` and has entries in `𝕂`. -/
theorem tangent_planeK (i : Fin 4) {c : ℝ → J} (hc : ∀ s, c s ∈ planeK i)
    (h : HasDerivAt c z 0) : z ∈ Jh (c 0) ∧ z ∈ hermIn (subalg i) := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 h
  simp only [zero_add] at h1
  constructor
  · rw [mem_Jh]
    have hm : ∀ {f g : ℝ → J} {a b : J}, Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds a) →
        Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds b) →
        Filter.Tendsto (fun s => f s * g s) (nhdsWithin 0 {0}ᶜ) (nhds (a * b)) :=
      fun hf hg => hf.mul hg
    have h2 : Filter.Tendsto c (nhdsWithin 0 {0}ᶜ) (nhds (c 0)) :=
      h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 := (hm h1 h2).add (hm (tendsto_const_nhds (x := c 0)) h1)
    have h4 := tendsto_nhds_unique h1 (h3.congr fun s => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, (hc s).1.1, (hc 0).1.1]
      congr 1; abel)
    rw [mul_comm z, ← two_smul ℝ] at h4
    nth_rw 2 [h4]
    rw [smul_smul]; norm_num
  · have h2 : IsClosed (hermIn (subalg i) : Set J) := Submodule.closed_of_finiteDimensional _
    exact h2.mem_of_tendsto h1 (Filter.Eventually.of_forall fun s =>
      (hermIn (subalg i)).smul_mem _ ((hermIn (subalg i)).sub_mem (hc s).2 (hc 0).2))

/-- **Lemma 9.1**: `𝕂P²` is totally geodesic in `𝕆P²` for `𝕂 = ℝ, ℂ, ℍ`. The geodesic of `𝕆P²` that
starts at a point `p` of `𝕂P²` in a direction `z` tangent to `𝕂P²` stays in `𝕂P²`. -/
theorem totally_geodesic (i : Fin 4) (hp : p ∈ planeK i) (hz : z ∈ Jh p)
    (hz' : z ∈ hermIn (subalg i)) :
    geo p z 0 = p ∧ HasDerivAt (geo p z) z 0 ∧ ∀ t, geo p z t ∈ planeK i := by
  have h0 : geo p z 0 = p := by rw [geo, zero_smul, expF_zero]; rfl
  have he : ∀ t, geo p z t = NormedSpace.exp (t • toC ((-4 : ℝ) • brD p z).1) p := fun t => by
    rw [← toCLM_expF_smul]; rfl
  refine ⟨h0, ?_, fun t => ⟨?_, ?_⟩⟩
  · have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (toC ((-4 : ℝ) • brD p z).1) 0).clm_apply
      (hasDerivAt_const 0 p)
    rw [zero_smul, NormedSpace.exp_zero, one_mul, map_zero, add_zero] at h1
    rw [funext he]
    refine h1.congr_deriv ?_
    change (-4 : ℝ) • br p z p = z
    rw [br_apply_self hp.1 hz]; module
  · rw [geo, isPrimitive_iff, ← F4.map_mul, hp.1.1, F4.tr_map]
    exact ⟨rfl, prim_trace hp.1⟩
  · rw [he]
    refine exp_apply_mem (Submodule.closed_of_finiteDimensional _) (fun x hx => ?_) hp.2
    have hb : br p z x ∈ hermIn (subalg i) := by
      rw [br_apply]
      exact (hermIn _).sub_mem (hermIn_mul i hp.2 (hermIn_mul i hz' hx))
        (hermIn_mul i hz' (hermIn_mul i hp.2 hx))
    exact (hermIn _).smul_mem t ((hermIn _).smul_mem (-4) hb)

end ShadowLine
