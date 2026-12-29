/-
"The Householder Seam is the Self-Cup of the Tautological Class", Lemma 4.1: the space of reflectors
is the real projective space.

`RP m` is Mathlib's projectivization of `ℝ^m`, with the quotient topology of `ℝ^m ∖ 0`; it is the
projective space `ℝP^{m-1}` of the paper. The file proves

* `q_bijective`, `qHomeo`: `q([u]) = H(u)` is well defined and is a homeomorphism
  `ℝP^{m-1} → Refl m`;
* `factor_reflector`: a map on `ℝ^m ∖ 0` that depends on `u` only through `H(u)` factors through
  `ℝP^{m-1}`, continuously if the map is continuous;
* `isQuotientMap_polar`, `polar_eq_iff`: `u ↦ (‖u‖, [u])` identifies `(ℝ^m ∖ 0)/{±1}` with
  `(0, ∞) × ℝP^{m-1}`;
* `factor_normal`: a transport that depends on `(y, u)` only through `(y, ‖u‖, H(u))` is defined on
  `Y × (0, ε) × ℝP^{m-1}`.

The smooth structure is in `ProjectiveSmooth.lean`.
-/
import HouseholderSeam.ReflectorSpace
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace HouseholderSeam

noncomputable section

open Matrix Set Topology

variable {m : ℕ}

/-- The real projective space `ℝP^{m-1}` of lines in `ℝ^m`. -/
abbrev RP (m : ℕ) : Type := Projectivization ℝ (Fin m → ℝ)

/-- The quotient topology of `ℝ^m ∖ 0 → ℝP^{m-1}`. -/
instance : TopologicalSpace (RP m) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℝ (Fin m → ℝ))))

lemma isQuotientMap_mk : IsQuotientMap (Projectivization.mk' ℝ : {u : Fin m → ℝ // u ≠ 0} → RP m) :=
  isQuotientMap_quotient_mk'

/-- **Definition 4.1**: the map `q([u]) = H(u)`. -/
def q : RP m → Refl m := Projectivization.lift (fun u => Refl.mk u.1 u.2)
  fun a b t h => by
    have ht : t ≠ 0 := by
      rintro rfl; rw [zero_smul] at h; exact a.2 h
    exact ((Refl.mk_eq_iff b.2 a.2).2 ⟨t, ht, h⟩).symm

lemma q_mk (u : Fin m → ℝ) (hu : u ≠ 0) : q (Projectivization.mk ℝ u hu) = Refl.mk u hu := rfl

/-- **Lemma 4.1**: `H(u) = H(v)` iff `[u] = [v]`. -/
lemma mk_eq_mk_iff {u v : Fin m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Refl.mk u hu = Refl.mk v hv ↔ Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv := by
  rw [Refl.mk_eq_iff, eq_comm (a := Projectivization.mk ℝ u hu),
    Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨c, _, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, ?_, h.symm⟩⟩
  rintro rfl
  exact hv (by rw [← h, zero_smul])

/-- **Lemma 4.1**: `q` is injective and onto the reflector locus. -/
theorem q_bijective : Function.Bijective (q : RP m → Refl m) := by
  constructor
  · intro a b
    induction a using Projectivization.ind with | _ u hu
    induction b using Projectivization.ind with | _ v hv
    exact (mk_eq_mk_iff hu hv).1
  · intro H
    obtain ⟨u, hu, rfl⟩ := H.exists_mk
    exact ⟨Projectivization.mk ℝ u hu, rfl⟩

lemma continuous_q : Continuous (q : RP m → Refl m) :=
  isQuotientMap_mk.continuous_iff.2
    (Refl.continuous_mk continuous_subtype_val fun u : {u : Fin m → ℝ // u ≠ 0} => u.2)

/-- `ℝP^{m-1}` is compact: it is the image of the sphere. -/
instance : CompactSpace (RP m) := by
  let f : Sph m → RP m := fun x => Projectivization.mk' ℝ ⟨x.1.ofLp, x.ne_zero⟩
  have hf : Continuous f := isQuotientMap_mk.continuous.comp
    (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _)
  refine Function.Surjective.compactSpace (f := f) hf fun p => ?_
  obtain ⟨x, hx⟩ := surjective_ax (q p)
  exact ⟨x, q_bijective.1 hx⟩

/-- **Lemma 4.1**: `q : ℝP^{m-1} → Refl m` is a homeomorphism: a continuous bijection from a compact
space to a Hausdorff space. -/
def qHomeo (m : ℕ) : RP m ≃ₜ Refl m :=
  continuous_q.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q q_bijective)

lemma qHomeo_apply (p : RP m) : qHomeo m p = q p := rfl

/-- **Lemma 4.1**: a transport whose output depends on `u` only through the reflector `H(u)` factors
in a unique way through `ℝP^{m-1}`, and the factor is continuous if the transport is. -/
theorem factor_reflector {Z : Type*} (f : {u : Fin m → ℝ // u ≠ 0} → Z)
    (hf : ∀ u v, Refl.mk u.1 u.2 = Refl.mk v.1 v.2 → f u = f v) :
    ∃! F : RP m → Z, ∀ u, F (Projectivization.mk ℝ u.1 u.2) = f u := by
  refine ⟨Projectivization.lift f fun a b t h => hf a b ?_, fun u => rfl, fun F hF => ?_⟩
  · have ht : t ≠ 0 := by
      rintro rfl; rw [zero_smul] at h; exact a.2 h
    exact ((Refl.mk_eq_iff b.2 a.2).2 ⟨t, ht, h⟩).symm
  · funext p
    induction p using Projectivization.ind with | _ u hu
    exact hF ⟨u, hu⟩

theorem factor_reflector_continuous {Z : Type*} [TopologicalSpace Z]
    {f : {u : Fin m → ℝ // u ≠ 0} → Z} (hf : Continuous f) {F : RP m → Z}
    (hF : ∀ u, F (Projectivization.mk ℝ u.1 u.2) = f u) : Continuous F :=
  isQuotientMap_mk.continuous_iff.2 (hf.congr fun u => (hF u).symm)

/-! ### The normal model of a degeneration -/

/-- The Euclidean norm on `ℝ^m`. -/
def nrm (u : Fin m → ℝ) : ℝ := √(u ⬝ᵥ u)

lemma nrm_pos {u : Fin m → ℝ} (hu : u ≠ 0) : 0 < nrm u := Real.sqrt_pos.2 (dot_self_pos hu)

lemma nrm_smul (c : ℝ) (u : Fin m → ℝ) : nrm (c • u) = |c| * nrm u := by
  rw [nrm, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs, nrm]

lemma continuous_nrm : Continuous (nrm : (Fin m → ℝ) → ℝ) :=
  (Continuous.dotProduct continuous_id continuous_id).sqrt

/-- Two vectors have the same norm and the same reflector iff they are equal up to the sign. -/
lemma nrm_eq_and_mk_eq_iff {u v : Fin m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    nrm u = nrm v ∧ Refl.mk u hu = Refl.mk v hv ↔ v = u ∨ v = -u := by
  rw [Refl.mk_eq_iff]
  constructor
  · rintro ⟨h, c, -, rfl⟩
    rw [nrm_smul] at h
    have h1 : |c| = 1 := by
      have := (nrm_pos hu).ne'
      field_simp at h
      exact h.symm
    rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (by rw [neg_smul, one_smul])
  · rintro (rfl | rfl)
    · exact ⟨rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
    · refine ⟨?_, -1, by norm_num, by rw [neg_smul, one_smul]⟩
      rw [← neg_one_smul ℝ u, nrm_smul]; simp

/-- The local section `(t, H) ↦ t û^{(i)}(H)` of `u ↦ (‖u‖, H(u))`. -/
lemma nrm_smul_sec {i : Fin m} {H : Refl m} (hH : H ∈ chart i) {t : ℝ} (ht : 0 < t) :
    ∃ h : t • sec i H ≠ 0, nrm (t • sec i H) = t ∧ Refl.mk (t • sec i H) h = H := by
  have hs := sec_spec hH
  have h0 : sec i H ≠ 0 := fun h => by
    have := hs.1; rw [h, zero_dotProduct] at this; exact zero_ne_one this
  refine ⟨smul_ne_zero ht.ne' h0, ?_, Subtype.ext ((hou_smul ht.ne' _).trans hs.2.2.symm)⟩
  rw [nrm_smul, nrm, hs.1, Real.sqrt_one, mul_one, abs_of_pos ht]

/-- **Lemma 4.1**, last clause: let the transport `f` be defined for `y ∈ Y` and `0 < ‖u‖ < ε`, and
let it depend on `(y, u)` only through `(y, ‖u‖, H(u))`. Then there is a unique map `F` on
`Y × (0, ε) × ℝP^{m-1}` with `f(y, u) = F(y, ‖u‖, [u])`, and `F` is continuous if `f` is. -/
theorem factor_normal {Y Z : Type*} {ε : ℝ} (f : Y × {u : Fin m → ℝ // u ≠ 0 ∧ nrm u < ε} → Z)
    (hf : ∀ y u v, nrm u.1 = nrm v.1 → Refl.mk u.1 u.2.1 = Refl.mk v.1 v.2.1 →
      f (y, u) = f (y, v)) :
    ∃ F : Y × Ioo 0 ε × RP m → Z,
      (∀ y u, F (y, ⟨nrm u.1, nrm_pos u.2.1, u.2.2⟩, Projectivization.mk ℝ u.1 u.2.1) = f (y, u)) ∧
      (∀ F' : Y × Ioo 0 ε × RP m → Z, (∀ y u,
        F' (y, ⟨nrm u.1, nrm_pos u.2.1, u.2.2⟩, Projectivization.mk ℝ u.1 u.2.1) = f (y, u)) →
          F' = F) ∧
      ∀ [TopologicalSpace Y] [TopologicalSpace Z], Continuous f → Continuous F := by
  -- the section over the `i`-th chart
  have key : ∀ (i : Fin m) (p : Y × Ioo 0 ε × RP m), q p.2.2 ∈ chart i →
      ∃ h : p.2.1.1 • sec i (q p.2.2) ≠ 0 ∧ nrm (p.2.1.1 • sec i (q p.2.2)) < ε,
        nrm (p.2.1.1 • sec i (q p.2.2)) = p.2.1.1 ∧
        Refl.mk (p.2.1.1 • sec i (q p.2.2)) h.1 = q p.2.2 := fun i p hp => by
    obtain ⟨h1, h2, h3⟩ := nrm_smul_sec hp p.2.1.2.1
    exact ⟨⟨h1, by rw [h2]; exact p.2.1.2.2⟩, h2, h3⟩
  have hc : ∀ p : Y × Ioo 0 ε × RP m, ∃ i, q p.2.2 ∈ chart i := fun p =>
    (isCover_chart m).exists_mem _
  choose r hr using hc
  let F : Y × Ioo 0 ε × RP m → Z := fun p =>
    f (p.1, ⟨p.2.1.1 • sec (r p) (q p.2.2), (key _ p (hr p)).choose⟩)
  have hF : ∀ (i : Fin m) (p : Y × Ioo 0 ε × RP m) (hp : q p.2.2 ∈ chart i),
      F p = f (p.1, ⟨p.2.1.1 • sec i (q p.2.2), (key i p hp).choose⟩) := fun i p hp =>
    hf _ _ _ (((key _ p (hr p)).choose_spec.1).trans (key i p hp).choose_spec.1.symm)
      (((key _ p (hr p)).choose_spec.2).trans (key i p hp).choose_spec.2.symm)
  refine ⟨F, fun y u => ?_, fun F' hF' => funext fun p => ?_, fun hfc => ?_⟩
  · exact hf _ _ _ (key _ _ (hr _)).choose_spec.1 (key _ _ (hr _)).choose_spec.2
  · obtain ⟨h1, h2, h3⟩ := key _ p (hr p)
    rw [show F p = f (p.1, ⟨p.2.1.1 • sec (r p) (q p.2.2), h1⟩) from rfl, ← hF' p.1]
    refine congrArg F' (Prod.ext rfl (Prod.ext (Subtype.ext h2.symm) ?_))
    exact q_bijective.1 h3.symm
  · refine continuous_iff_continuousAt.2 fun p => ?_
    have hq : Continuous fun p : Y × Ioo 0 ε × RP m => q p.2.2 :=
      continuous_q.comp (continuous_snd.comp continuous_snd)
    have ho : IsOpen {p' : Y × Ioo 0 ε × RP m | q p'.2.2 ∈ chart (r p)} :=
      ((isCover_chart m).isOpen (r p)).preimage hq
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds (hr p))
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h1 : Continuous fun p' : {p' : Y × Ioo 0 ε × RP m | q p'.2.2 ∈ chart (r p)} =>
        p'.1.2.1.1 • sec (r p) (q p'.1.2.2) := by
      refine Continuous.fun_smul (by fun_prop) ?_
      exact (continuousOn_sec (r p)).comp_continuous (hq.comp continuous_subtype_val) fun p' => p'.2
    refine (hfc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (h1.subtype_mk fun p' => (key (r p) p'.1 p'.2).choose))).congr fun p' => ?_
    exact (hF (r p) p'.1 p'.2).symm

/-- `u ↦ (‖u‖, [u])` on `ℝ^m ∖ 0`. -/
def polar (u : {u : Fin m → ℝ // u ≠ 0}) : Ioi (0 : ℝ) × RP m :=
  (⟨nrm u.1, nrm_pos u.2⟩, Projectivization.mk ℝ u.1 u.2)

/-- The fibres of `u ↦ (‖u‖, [u])` are the pairs `{u, -u}`. -/
theorem polar_eq_iff (u v : {u : Fin m → ℝ // u ≠ 0}) :
    polar u = polar v ↔ v.1 = u.1 ∨ v.1 = -u.1 := by
  rw [← nrm_eq_and_mk_eq_iff u.2 v.2, mk_eq_mk_iff, polar, polar, Prod.mk.injEq]
  exact and_congr_left fun _ => Subtype.ext_iff

/-- **Lemma 4.1**: `u ↦ (‖u‖, [u])` is a quotient map with fibres `{u, -u}`, so it identifies
`(ℝ^m ∖ 0)/{±1}` with `(0, ∞) × ℝP^{m-1}`. -/
theorem isQuotientMap_polar : IsQuotientMap (polar : {u : Fin m → ℝ // u ≠ 0} → _) := by
  have hcont : Continuous (polar : {u : Fin m → ℝ // u ≠ 0} → _) :=
    ((continuous_nrm.comp continuous_subtype_val).subtype_mk _).prodMk isQuotientMap_mk.continuous
  have key : ∀ (i : Fin m) (p : Ioi (0 : ℝ) × RP m), q p.2 ∈ chart i →
      ∃ h : p.1.1 • sec i (q p.2) ≠ 0, polar ⟨p.1.1 • sec i (q p.2), h⟩ = p := fun i p hp => by
    obtain ⟨h1, h2, h3⟩ := nrm_smul_sec hp p.1.2
    exact ⟨h1, Prod.ext (Subtype.ext h2) (q_bijective.1 h3)⟩
  have hc : ∀ p : Ioi (0 : ℝ) × RP m, ∃ i, q p.2 ∈ chart i := fun p =>
    (isCover_chart m).exists_mem _
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun s => ⟨fun h => ?_,
    fun h => h.preimage hcont⟩, fun p => ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨i, hi⟩ := hc p
    have hq : Continuous fun p : Ioi (0 : ℝ) × RP m => q p.2 := continuous_q.comp continuous_snd
    have ho : IsOpen {p' : Ioi (0 : ℝ) × RP m | q p'.2 ∈ chart i} :=
      ((isCover_chart m).isOpen i).preimage hq
    -- the local section is continuous on the chart
    have h1 : ContinuousOn (fun p' : Ioi (0 : ℝ) × RP m => p'.1.1 • sec i (q p'.2))
        {p' | q p'.2 ∈ chart i} :=
      (continuous_subtype_val.comp continuous_fst).continuousOn.smul
        ((continuousOn_sec i).comp hq.continuousOn fun _ h => h)
    obtain ⟨V, hV, hV'⟩ := isOpen_induced_iff.1 h
    have h2 := h1.isOpen_inter_preimage ho hV
    refine Filter.mem_of_superset (h2.mem_nhds ⟨hi, ?_⟩) ?_
    · obtain ⟨h3, h4⟩ := key i p hi
      change _ ∈ V
      have : (⟨_, h3⟩ : {u : Fin m → ℝ // u ≠ 0}) ∈ Subtype.val ⁻¹' V := by
        rw [hV']; change polar _ ∈ s; rw [h4]; exact hp
      exact this
    · rintro p' ⟨hi', hp'⟩
      obtain ⟨h3, h4⟩ := key i p' hi'
      have : (⟨_, h3⟩ : {u : Fin m → ℝ // u ≠ 0}) ∈ Subtype.val ⁻¹' V := hp'
      rw [hV'] at this
      change polar _ ∈ s at this
      rwa [h4] at this
  · obtain ⟨i, hi⟩ := hc p
    obtain ⟨h1, h2⟩ := key i p hi
    exact ⟨_, h2⟩

end

end HouseholderSeam
