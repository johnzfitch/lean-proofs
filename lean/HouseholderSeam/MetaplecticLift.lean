/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2), (3) and
Corollary 8.2: the lifting problem of FIG. 1.

For a bundle `E` with transition functions `g_{ij} ∈ O(r)` an `MpCochain` is a system of continuous
local lifts of `ρ(g_{ij}) = diag(g_{ij}, g_{ij})` to the metaplectic group. The file proves

* `MpCochain.defect_class`: the defect of any such system is a cocycle with values in `{1, ε}`, and
  its class is `w₁(E) ⌣ w₁(E)`;
* `mpLifts_iff`: after a refinement of the cover, `ρ(g_{ij})` lifts to a cocycle with values in
  `Mp(2r, ℝ)` iff `w₁(E) ⌣ w₁(E) = 0`;
* `axis_mpLifts_iff`: for the axis line over the space of reflectors the lift exists iff `m ≤ 2`
  (Corollary 8.2 and FIG. 1);
* `kappa_eq_section_iff`, `kappa_ne_section`, `exists_edgeLift_ne_section`: the comparison of the
  representatives `κ_{ijl}` and `c_Mp(g_{ij}, g_{jl})` in part (3).

The obstruction class is defined here by local lifts. The paper writes it as `(Bρ ∘ f)^* 𝔪` with the
universal class `𝔪`; the classifying spaces and `𝔪` are not formalized.
-/
import HouseholderSeam.Metaplectic
import HouseholderSeam.Main

namespace HouseholderSeam

noncomputable section

open Matrix Complex Set Topology

universe u

variable {X : Type u} [TopologicalSpace X] {n : Type} [Fintype n] [DecidableEq n]

/-- A system of continuous local lifts of `ρ(g_{ij})` to `Mp(2r, ℝ)`. -/
structure MpCochain (T : OBundle X n) where
  /-- the local lifts -/
  m : T.ι → T.ι → X → Mp n
  cont : ∀ i j, ContinuousOn (m i j) (T.U i ∩ T.U j)
  lift : ∀ i j x, x ∈ T.U i → x ∈ T.U j → (m i j x).M.1 = rhoMat (T.g i j x)

/-- The exponent of an element of the kernel `{1, ε}`: `x = ε^k`. -/
def epsBit (x : Mp n) : ZMod 2 := sgnBit x.val

lemma epsBit_spec {x : Mp n} (h : x.M = 1) : x = Mp.eps ^ (epsBit x).val := by
  rcases (Mp.proj_eq_one_iff x).1 h with rfl | rfl
  · have h1 : epsBit (1 : Mp n) = 0 := by
      have := sgnBit_pm 0
      rwa [pm_zero, ofReal_one] at this
    rw [h1]; exact (pow_zero _).symm
  · have h1 : epsBit (Mp.eps : Mp n) = 1 := by
      have := sgnBit_pm 1
      rwa [pm_one, ofReal_neg, ofReal_one] at this
    rw [h1]; exact (pow_one _).symm

section

variable {T : OBundle X n} (m : MpCochain T)

lemma MpCochain.val_sq {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    (m.m i j x).val ^ 2 = ((T.g i j x).det : ℂ) := (Mp.eq_const (m.lift i j x hi hj)).1

lemma MpCochain.val_pow_four {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    (m.m i j x).val ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, m.val_sq hi hj, ← T.pm_bit hi hj, ← ofReal_pow, pow_two,
    pm_mul_self, ofReal_one]

lemma MpCochain.eq_hat {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    m.m i j x = Mp.hat (T.g i j x) (m.m i j x).val :=
  Mp.eq_hat (T.orth i j x hi hj) (m.lift i j x hi hj)

/-- The exponent of the value of the local lift. -/
def MpCochain.expo (i j : T.ι) (x : X) : ZMod 4 := log4 (m.m i j x).val

lemma MpCochain.i4_expo {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    i4 (m.expo i j x) = (m.m i j x).val := i4_log4 (m.val_pow_four hi hj)

lemma MpCochain.continuousOn_expo (i j : T.ι) : ContinuousOn (m.expo i j) (T.U i ∩ T.U j) :=
  continuousOn_log4.comp ((Mp.continuous_eval _).comp_continuousOn (m.cont i j))
    fun _ hx => m.val_pow_four hx.1 hx.2

lemma MpCochain.red_expo {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    red (m.expo i j x) = T.bit i j x := by
  apply pm_injective
  rw [T.pm_bit hi hj]
  have h := m.val_sq hi hj
  rw [← m.i4_expo hi hj, i4_sq] at h
  exact_mod_cast h

/-- The defect `m_{ij} m_{jl} m_{il}⁻¹` of the local lifts. -/
def MpCochain.defect (i j l : T.ι) (x : X) : Mp n := m.m i j x * m.m j l x * (m.m i l x)⁻¹

lemma MpCochain.defect_M {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l) :
    (m.defect i j l x).M = 1 := by
  have h : (m.m i j x).M * (m.m j l x).M = (m.m i l x).M := Subtype.ext (by
    rw [Submonoid.coe_mul, m.lift i j x hi hj, m.lift j l x hj hl, m.lift i l x hi hl,
      ← T.mul i j l x hi hj hl, rhoMat, rhoMat, rhoMat, fromBlocks_multiply]
    simp)
  rw [defect, Mp.mul_M, Mp.mul_M, Mp.inv_M, h, mul_inv_cancel]

lemma MpCochain.defect_val {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) :
    (m.defect i j l x).val = i4 (dl m.expo i j l x) := by
  have h1 := (Mp.eq_const (m.lift i j x hi hj)).2
  have h2 := (Mp.eq_const (m.lift j l x hj hl)).2
  have h3 := (Mp.eq_const (m.lift i l x hi hl)).2
  rw [Mp.val, defect, Mp.mul_φ, Mp.mul_φ, Mp.inv_φ, h1, h2, h3, ← m.i4_expo hi hj,
    ← m.i4_expo hj hl, ← m.i4_expo hi hl, ← i4_neg, ← i4_add, ← i4_add, dl]
  congr 1; ring

/-- The exponent `k_{ijl}` of the defect: `m_{ij} m_{jl} m_{il}⁻¹ = ε^{k_{ijl}}`. -/
def MpCochain.bit (i j l : T.ι) (x : X) : ZMod 2 := epsBit (m.defect i j l x)

/-- **Proposition 3.1(2)**: the defect has values in the kernel `{1, ε}`. -/
theorem MpCochain.defect_eq {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) :
    m.defect i j l x = Mp.eps ^ (m.bit i j l x).val := epsBit_spec (m.defect_M hi hj hl)

/-- The exponent of the defect is obtained from `[det g_{ij}]` by "lift to `ℤ/4`, apply `δ`". -/
theorem MpCochain.isBockstein_bit : IsBockstein T.U T.bit m.bit := by
  refine ⟨m.expo, m.continuousOn_expo, fun i j x hi hj => m.red_expo hi hj,
    fun i j l x hi hj hl => ?_⟩
  rw [bit, epsBit, sgnBit, m.defect_val hi hj hl, log4_i4]
  exact exists_isBockstein T.isCocycle1_bit (fun i j x hi hj => m.red_expo hi hj) i j l x hi hj hl

/-- The class of the defect in `H²(X; ℤ/2)`: the obstruction class of the system of local lifts. -/
def MpCochain.defectClass : H2 X (ZMod 2) :=
  H2.mk ⟨T.ι, T.U, T.cover, m.bit, (m.isBockstein_bit.cohomologous T.isCocycle1_bit).1⟩

/-- **Proposition 3.1(2)**: for every system of local lifts of `ρ(g_{ij})` to the metaplectic group
the class of the defect is `β(w₁(E)) = w₁(E) ⌣ w₁(E)`. -/
theorem MpCochain.defect_class : m.defectClass = T.w1.bock ∧ m.defectClass = T.w1.sq := by
  have h : m.defectClass = T.w1.bock :=
    (H1.bock_mk ⟨T.ι, T.U, T.cover, T.bit, T.isCocycle1_bit⟩ m.isBockstein_bit).symm
  exact ⟨h, h.trans (H1.bock_eq_sq _)⟩

/-- **Proposition 3.1(2)**, `[κ] = ` metaplectic obstruction: the class of the triple defect of any
choice of edge lifts is the class of the defect of any system of local lifts. -/
theorem MpCochain.defectClass_eq_kappaClass (e : EdgeLift T) : m.defectClass = e.kappaClass := by
  rw [m.defect_class.2, e.kappaClass_eq_sq]

end

/-- The local lifts that belong to a choice of edge lifts, `m_{ij} = (ρ(g_{ij}), ζ_{ij})`. -/
def EdgeLift.toMpCochain {T : OBundle X n} (e : EdgeLift T) : MpCochain T where
  m i j x := Mp.hat (T.g i j x) (e.ζ i j x)
  cont i j := Mp.continuousOn_hat (T.cont i j) (e.cont i j) fun x hx =>
    ⟨T.orth i j x hx.1 hx.2, e.sq i j x hx.1 hx.2⟩
  lift i j x hi hj := Mp.hat_M (T.orth i j x hi hj) (e.sq i j x hi hj)

/-- For these local lifts the defect is `ε^{k}` with `κ_{ijl} = (-1)^k`. -/
theorem EdgeLift.toMpCochain_bit {T : OBundle X n} (e : EdgeLift T) {i j l : T.ι} {x : X}
    (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l) :
    e.toMpCochain.bit i j l x = e.kbit i j l x := by
  have h : ∀ i j, x ∈ T.U i → x ∈ T.U j → e.toMpCochain.expo i j x = e.expo i j x :=
    fun i j hi hj => congrArg log4 (Mp.hat_val (T.orth i j x hi hj) (e.sq i j x hi hj))
  rw [MpCochain.bit, epsBit, MpCochain.defect_val _ hi hj hl, EdgeLift.kbit,
    e.kappa_eq_i4 hi hj hl,
    dl, dl, h i j hi hj, h j l hj hl, h i l hi hl]

/-- The lifting problem of FIG. 1 for a bundle `E`: on some refinement of the cover the cocycle
`ρ(g_{ij})` with values in `Sp(2r, ℝ)` lifts to a continuous cocycle with values in `Mp(2r, ℝ)`. -/
def MpLifts (T : OBundle X n) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → T.ι) (m : κ → κ → X → Mp n), IsCover W ∧
    (∀ k, W k ⊆ T.U (r k)) ∧ (∀ i j, ContinuousOn (m i j) (W i ∩ W j)) ∧
    (∀ i j x, x ∈ W i → x ∈ W j → (m i j x).M.1 = rhoMat (T.g (r i) (r j) x)) ∧
    ∀ i j l x, x ∈ W i → x ∈ W j → x ∈ W l → m i j x * m j l x = m i l x

/-- **Proposition 3.1(2)**: `w₁(E) ⌣ w₁(E)` is the obstruction to a lift of the transport `E ⊕ E`
through `Mp(2r, ℝ) → Sp(2r, ℝ)`. -/
theorem mpLifts_iff (T : OBundle X n) : MpLifts T ↔ T.w1.sq = 0 := by
  constructor
  · rintro ⟨κ, W, r, m, hW, hr, hm, hl, hc⟩
    let T' : OBundle X n := ⟨κ, W, hW, fun i j => T.g (r i) (r j),
      fun i j => (T.cont _ _).mono fun x hx => ⟨hr i hx.1, hr j hx.2⟩,
      fun i j x hi hj => T.orth _ _ x (hr i hi) (hr j hj),
      fun i j l x hi hj hl => T.mul _ _ _ x (hr i hi) (hr j hj) (hr l hl)⟩
    let M : MpCochain T' := ⟨m, hm, hl⟩
    have h1 : T'.w1 = T.w1 := H1.mk_eq_iff.2 (Cocycle1.Rel.of_eq id r hW (fun _ => subset_rfl) hr
      fun _ _ _ _ _ => rfl)
    rw [← h1, H1.sq_eq_zero_iff]
    refine ⟨H1.mk ⟨κ, W, hW, M.expo, M.continuousOn_expo, fun i j l x hi hj hl => ?_⟩,
      H1.mk_eq_iff.2 (Cocycle1.Rel.of_eq id id hW (fun _ => subset_rfl) (fun _ => subset_rfl)
        fun i j x hi hj => M.red_expo (i := i) (j := j) hi hj)⟩
    have h2 := M.defect_val (i := i) (j := j) (l := l) hi hj hl
    have h3 : M.defect i j l x = 1 := by
      change m i j x * m j l x * (m i l x)⁻¹ = 1
      rw [hc i j l x hi hj hl, mul_inv_cancel]
    rw [h3] at h2
    have h4 : dl M.expo i j l x = 0 := i4_injective (by rw [← h2, i4_zero]; rfl)
    rw [dl] at h4
    linear_combination h4
  · intro h
    obtain ⟨κ, W, r, hW, hr, h⟩ := H2.mk_eq_zero_iff.1 h
    obtain ⟨c, hc, hc'⟩ := (cupSq_cob_iff
      (T.isCocycle1_bit.comp continuous_id (V := W) (r := r) hr)).1 h
    have h1 : ∀ i j x, x ∈ W i → x ∈ W j → T.g (r i) (r j) x ∈ orthogonalGroup n ℝ ∧
        i4 (c i j x) ^ 2 = ((T.g (r i) (r j) x).det : ℂ) := fun i j x hi hj =>
      ⟨T.orth _ _ x (hr i hi) (hr j hj), by
        rw [i4_sq, hc' i j x hi hj]
        exact congrArg _ (T.pm_bit (hr i hi) (hr j hj))⟩
    refine ⟨κ, W, r, fun i j x => Mp.hat (T.g (r i) (r j) x) (i4 (c i j x)), hW, hr,
      fun i j => ?_,
      fun i j x hi hj => Mp.hat_M (h1 i j x hi hj).1 (h1 i j x hi hj).2,
      fun i j l x hi hj hl => ?_⟩
    · exact Mp.continuousOn_hat ((T.cont _ _).mono fun x hx => ⟨hr i hx.1, hr j hx.2⟩)
        (cont1 i4 (hc.cont i j)) fun x hx => h1 i j x hx.1 hx.2
    · rw [Mp.hat_mul (h1 i j x hi hj).1 (h1 i j x hi hj).2 (h1 j l x hj hl).1 (h1 j l x hj hl).2,
        T.mul _ _ _ x (hr i hi) (hr j hj) (hr l hl), ← i4_add, hc.add i j l x hi hj hl]

/-- **Corollary 8.2** and FIG. 1: the signed-axis transport `ρ(ε_{ij}) = ε_{ij} I₂` over the space
of reflectors lifts through `Mp(2, ℝ) → Sp(2, ℝ) = SL₂(ℝ)` iff `m ≤ 2`. Here the axis line may be
given by any system of unit frames. -/
theorem axis_mpLifts_iff {m : ℕ} (F : Framing (axis m) Unit) : MpLifts F.toOBundle ↔ m ≤ 2 := by
  have h : F.toOBundle.w1 = aClass m := w1_axis F
  rw [mpLifts_iff, h]
  have h1 := sq_aClass_ne_zero_iff (m := m)
  constructor
  · intro h2; by_contra h3; exact h1.2 (by omega) h2
  · exact sq_aClass_eq_zero

/-- **Corollary 8.2**: for `m ≥ 3` the defect of every system of local lifts of the signed-axis
transport to `Mp(2, ℝ)` has the class `a² ≠ 0`. -/
theorem axis_defect_class {m : ℕ} (hm : 3 ≤ m) (F : Framing (axis m) Unit)
    (M : MpCochain F.toOBundle) :
    M.defectClass = (aClass m).sq ∧ M.defectClass ≠ 0 := by
  have h : M.defectClass = (aClass m).sq := M.defect_class.2.trans (congrArg H1.sq (w1_axis F))
  exact ⟨h, h ▸ sq_aClass_ne_zero hm⟩

/-! ### Representatives, Proposition 3.1(3)

A section of the cover over `ρ(O(r))` is a function `s` with `s(g)² = det g`; its element over
`ρ(g)` is `(ρ(g), s(g))`, by `Mp.eq_hat`. -/

/-- The cocycle of the section `s`: `c(g, h) = s(g) s(h) / s(gh)`. -/
def secCocycle (s : Matrix n n ℝ → ℂ) (A B : Matrix n n ℝ) : ℂ := s A * s B / s (A * B)

/-- `c(g, h)` is the cocycle of the section in the metaplectic group:
`(ρ(g), s(g)) (ρ(h), s(h)) = c(g, h) (ρ(gh), s(gh))`. -/
theorem secCocycle_spec {s : Matrix n n ℝ → ℂ}
    (hs : ∀ A ∈ orthogonalGroup n ℝ, s A ^ 2 = (A.det : ℂ)) {A B : Matrix n n ℝ}
    (hA : A ∈ orthogonalGroup n ℝ) (hB : B ∈ orthogonalGroup n ℝ) :
    Mp.hat A (s A) * Mp.hat B (s B) =
      Mp.hat 1 (secCocycle s A B) * Mp.hat (A * B) (s (A * B)) := by
  have hAB := mul_mem hA hB
  have h0 : s (A * B) ≠ 0 := fun h => by
    have h1 := hs _ hAB
    rw [h, zero_pow two_ne_zero] at h1
    rcases det_orth hAB with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  have h1 : secCocycle s A B ^ 2 = ((1 : Matrix n n ℝ).det : ℂ) := by
    rw [secCocycle, div_pow, mul_pow, hs A hA, hs B hB, hs _ hAB, det_mul, det_one, ofReal_mul,
      ofReal_one, div_self]
    rw [← ofReal_mul, ← det_mul, ← hs _ hAB]
    exact pow_ne_zero _ h0
  rw [Mp.hat_mul hA (hs A hA) hB (hs B hB), Mp.hat_mul (one_mem _) h1 hAB (hs _ hAB), one_mul,
    secCocycle, div_mul_cancel₀ _ h0]

section Representatives

variable {T : OBundle X n} (e : EdgeLift T) {s : Matrix n n ℝ → ℂ}

/-- **Proposition 3.1(3)**: on a triple the equality `κ_{ijl} = c(g_{ij}, g_{jl})` holds iff the
signs `u_{ij} = ζ_{ij} / s(g_{ij})` satisfy `u_{ij} u_{jl} = u_{il}`, that is, iff the edge lifts
agree with the section up to a multiplicative choice of signs. In particular it holds if `ζ = s(g)`
on the three pairs `ij`, `jl`, `il`. -/
theorem kappa_eq_section_iff (hs : ∀ A ∈ orthogonalGroup n ℝ, s A ^ 2 = (A.det : ℂ))
    {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l) :
    e.kappa i j l x = secCocycle s (T.g i j x) (T.g j l x) ↔
      e.ζ i j x / s (T.g i j x) * (e.ζ j l x / s (T.g j l x)) = e.ζ i l x / s (T.g i l x) := by
  have hne : ∀ i j, x ∈ T.U i → x ∈ T.U j → s (T.g i j x) ≠ 0 ∧ e.ζ i j x ≠ 0 := by
    intro i j hi hj
    have h1 : ((T.g i j x).det : ℂ) ≠ 0 := by
      rw [← T.pm_bit hi hj]; exact_mod_cast pm_ne_zero _
    constructor <;> intro h
    · rw [← hs _ (T.orth i j x hi hj), h, zero_pow two_ne_zero] at h1; exact h1 rfl
    · rw [← e.sq i j x hi hj, h, zero_pow two_ne_zero] at h1; exact h1 rfl
  have h1 := hne i j hi hj
  have h2 := hne j l hj hl
  have h3 := hne i l hi hl
  rw [EdgeLift.kappa, e.inv i l x hi hl, secCocycle, T.mul i j l x hi hj hl]
  obtain ⟨a1, b1⟩ := h1; obtain ⟨a2, b2⟩ := h2; obtain ⟨a3, b3⟩ := h3
  field_simp

/-- **Proposition 3.1(3)**: if `ζ = s(g)` on the pairs of an ordered triple, then
`κ_{ijl} = c(g_{ij}, g_{jl})`. -/
theorem kappa_eq_section {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l)
    (h1 : e.ζ i j x = s (T.g i j x)) (h2 : e.ζ j l x = s (T.g j l x))
    (h3 : e.ζ i l x = s (T.g i l x)) :
    e.kappa i j l x = secCocycle s (T.g i j x) (T.g j l x) := by
  rw [EdgeLift.kappa, e.inv i l x hi hl, h1, h2, h3, secCocycle, T.mul i j l x hi hj hl,
    div_eq_mul_inv]

/-- **Proposition 3.1(3)**: the two representatives never agree on all triples if some transition
function is an involution of determinant `-1`, for instance if `E` is a line bundle and some
`g_{ij} = -1`. The triples `(i, i, i)` and `(i, j, i)` give a contradiction, because
`ζ_{ji} = ζ_{ij}⁻¹` and `s(g_{ij})² = -1`. The equality can therefore hold only on ordered
triples. -/
theorem kappa_ne_section (hs : ∀ A ∈ orthogonalGroup n ℝ, s A ^ 2 = (A.det : ℂ))
    {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (h2 : T.g i j x * T.g i j x = 1)
    (hd : (T.g i j x).det = -1) :
    ¬ ∀ p q r, x ∈ T.U p → x ∈ T.U q → x ∈ T.U r →
      e.kappa p q r x = secCocycle s (T.g p q x) (T.g q r x) := by
  intro h
  have h1 : T.g i i x = 1 := by
    have h3 := T.mul i i i x hi hi hi
    have h4 := (mem_orthogonalGroup_iff n ℝ).1 (T.orth i i x hi hi)
    calc T.g i i x = T.g i i x * (T.g i i x * (T.g i i x)ᵀ) := by rw [h4, mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, h3, h4]
  have h3 : T.g j i x = T.g i j x := by
    have h4 := T.mul i j i x hi hj hi
    calc T.g j i x = T.g i j x * T.g i j x * T.g j i x := by rw [h2, Matrix.one_mul]
      _ = T.g i j x := by rw [Matrix.mul_assoc, h4, h1, Matrix.mul_one]
  have hζ : e.ζ i i x ^ 2 = 1 := by rw [e.sq i i x hi hi, h1, det_one, ofReal_one]
  have hs1 : s 1 ^ 2 = 1 := by rw [hs 1 (one_mem _), det_one, ofReal_one]
  have hs0 : s 1 ≠ 0 := fun h => by rw [h] at hs1; norm_num at hs1
  have hij : e.ζ i j x ≠ 0 := fun h => by
    have := e.sq i j x hi hj; rw [h, hd] at this; norm_num at this
  have e1 := h i i i hi hi hi
  have e2 := h i j i hi hj hi
  rw [secCocycle, h1, mul_one, mul_div_assoc, div_self hs0, mul_one, EdgeLift.kappa, ← pow_two,
    hζ, one_mul] at e1
  rw [secCocycle, h3, h2, ← pow_two, hs _ (T.orth i j x hi hj), hd, EdgeLift.kappa,
    e.inv i j x hi hj, mul_inv_cancel₀ hij, one_mul, e1, eq_div_iff hs0, ← pow_two, hs1] at e2
  norm_num at e2

end Representatives

/-- **Proposition 3.1(3)**, "but not for an arbitrary prior choice of square roots": the line
bundle on a point with three charts and `g₀₁ = g₁₂ = -1`, `g₀₂ = 1` has edge lifts `ζ₀₁ = i`,
`ζ₁₂ = -i`, `ζ₀₂ = 1`, so that `κ₀₁₂ = 1`, while `c(-1, -1) = -1` for every section `s` with
`s(1) = 1`. -/
theorem exists_edgeLift_ne_section : ∃ (T : OBundle Unit Unit) (e : EdgeLift T) (i j l : T.ι),
    ∀ s : Matrix Unit Unit ℝ → ℂ, (∀ A ∈ orthogonalGroup Unit ℝ, s A ^ 2 = (A.det : ℂ)) →
      s 1 = 1 → e.kappa i j l () = 1 ∧ secCocycle s (T.g i j ()) (T.g j l ()) = -1 := by
  -- `g_{ij} = b_i b_j` with `b = (1, -1, 1)`
  let b : Fin 3 → ZMod 2 := ![0, 1, 0]
  let c : Fin 3 → Fin 3 → ZMod 4 := ![![0, 1, 0], ![3, 0, 3], ![0, 1, 0]]
  have hc1 : ∀ i j, red (c i j) = b i + b j := by decide
  have hc2 : ∀ i j, c j i = -c i j := by decide
  let T : OBundle Unit Unit :=
    { ι := Fin 3
      U := fun _ => univ
      cover := ⟨fun _ => isOpen_univ, fun _ => ⟨0, trivial⟩⟩
      g := fun i j _ => pm (b i + b j) • 1
      cont := fun _ _ => continuousOn_const
      orth := fun i j _ _ _ => by
        rw [mem_orthogonalGroup_iff, transpose_smul, transpose_one, smul_mul_smul_comm, pm_mul_self,
          one_smul, Matrix.mul_one]
      mul := fun i j l _ _ _ _ => by
        rw [smul_mul_smul_comm, Matrix.mul_one, ← pm_add]
        congr 2
        revert i j l; decide }
  have hd : ∀ i j x, (T.g i j x).det = pm (b i + b j) := fun i j x => by
    change (pm (b i + b j) • (1 : Matrix Unit Unit ℝ)).det = _
    rw [det_smul, det_one, Fintype.card_unit, pow_one, mul_one]
  let e : EdgeLift T :=
    { ζ := fun i j _ => i4 (c i j)
      cont := fun _ _ => continuousOn_const
      sq := fun i j x _ _ => by rw [i4_sq, hd, hc1]
      inv := fun i j _ _ _ => by rw [← i4_neg, hc2] }
  refine ⟨T, e, (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), fun s hs h1 => ⟨?_, ?_⟩⟩
  · change i4 (c 0 1) * i4 (c 1 2) * i4 (c 2 0) = 1
    rw [← i4_add, ← i4_add, ← i4_zero]
    congr 1
  · have h2 : T.g (0 : Fin 3) (1 : Fin 3) () = pm 1 • 1 := rfl
    have h3 : T.g (1 : Fin 3) (2 : Fin 3) () = pm 1 • 1 := rfl
    have h4 : (pm 1 • (1 : Matrix Unit Unit ℝ)) * (pm 1 • 1) = 1 := by
      rw [smul_mul_smul_comm, pm_mul_self, one_smul, Matrix.mul_one]
    have h5 := hs _ (T.orth (0 : Fin 3) (1 : Fin 3) () trivial trivial)
    rw [hd, h2] at h5
    rw [secCocycle, h2, h3, h4, h1, div_one, ← pow_two, h5]
    change ((pm (0 + 1) : ℝ) : ℂ) = -1
    rw [zero_add, pm_one, ofReal_neg, ofReal_one]

end

end HouseholderSeam
