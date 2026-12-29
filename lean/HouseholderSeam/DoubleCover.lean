/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2) and FIG. 1: the
characteristic class of a double cover of topological groups.

Let `p : G' → G` be a double cover of topological groups with the kernel `{1, ε}` (`DoubleCover`),
for instance `Mp(2r, ℝ) → Sp(2r, ℝ)` or `Pin(n) → O(n)`. For a principal `G`-bundle `P` over `X`,
given by transition functions `g_{ij}` on an open cover (`GBundle`), choose continuous local lifts
`m_{ij}` of `g_{ij}` to `G'`. The defect `m_{ij} m_{jl} m_{il}⁻¹` has values in `{1, ε}`; its
exponent is a cocycle of degree two, and its class in `H²(X; ℤ/2)` is `Lift.cls`. The file proves

* `Lift.cls_eq_of_iso`: the class does not depend on the lifts and on the cover, and isomorphic
  bundles have the same class;
* `DoubleCover.exists_lift`: on a paracompact Hausdorff space local lifts exist after a refinement
  of the cover, so every bundle has a class `C.cls P`;
* `DoubleCover.cls_map`: `cls (f^*P) = f^* cls(P)`;
* `DoubleCover.cls_eq_zero_iff`: the class is zero iff `P` is isomorphic to the image of a principal
  `G'`-bundle, which is the lifting problem of FIG. 1.

Mathlib has no classifying spaces. In the language of the paper a class `𝔪 ∈ H²(BG; ℤ/2)` gives the
class `f^*𝔪` of the bundle with the classifying map `f : X → BG`. Here the class of a bundle is
defined directly, and the statements above are what the paper uses of `f^*𝔪`: it is natural, it
depends only on the isomorphism class of the bundle, and it is the obstruction to a lift through
`BG' → BG`.
-/
import HouseholderSeam.CechGroups
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma

namespace HouseholderSeam

open Set Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

/-! ### Principal bundles -/

/-- A principal `G`-bundle over `X`, given by continuous transition functions `g_{ij}` on an open
cover with `g_{ij} g_{jl} = g_{il}`. -/
structure GBundle (X : Type u) [TopologicalSpace X] (G : Type) [Group G] [TopologicalSpace G] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the transition functions -/
  g : ι → ι → X → G
  cont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)
  mul : ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → g i j x * g j l x = g i l x

section GBundle

/-- Pull-back of a bundle. -/
def GBundle.map (f : C(X, Y)) (P : GBundle Y G) : GBundle X G where
  ι := P.ι
  U i := f ⁻¹' P.U i
  cover := P.cover.preimage f.continuous
  g i j x := P.g i j (f x)
  cont i j := (P.cont i j).comp f.continuous.continuousOn fun _ hx => hx
  mul i j l _ hi hj hl := P.mul i j l _ hi hj hl

/-- Restriction of the transition functions to a finer cover. -/
def GBundle.refine (P : GBundle X G) {κ : Type u} {W : κ → Set X} (hW : IsCover W) (r : κ → P.ι)
    (hr : ∀ k, W k ⊆ P.U (r k)) : GBundle X G where
  ι := κ
  U := W
  cover := hW
  g i j := P.g (r i) (r j)
  cont i j := (P.cont _ _).mono fun _ hx => ⟨hr i hx.1, hr j hx.2⟩
  mul i j l x hi hj hl := P.mul _ _ _ x (hr i hi) (hr j hj) (hr l hl)

/-- The image of a `G'`-bundle under a homomorphism `G' → G`. -/
def GBundle.push (φ : G' →* G) (hφ : Continuous φ) (P : GBundle X G') : GBundle X G where
  ι := P.ι
  U := P.U
  cover := P.cover
  g i j x := φ (P.g i j x)
  cont i j := hφ.comp_continuousOn (P.cont i j)
  mul i j l x hi hj hl := by rw [← map_mul, P.mul i j l x hi hj hl]

/-- An isomorphism of two bundles: on a common refinement of the covers it is given by continuous
functions `h_i : W_i → G` with `h_i g_{ij} = g'_{ij} h_j`. -/
def GBundle.Iso (P P' : GBundle X G) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → P.ι) (s : κ → P'.ι) (h : κ → X → G), IsCover W ∧
    (∀ k, W k ⊆ P.U (r k)) ∧ (∀ k, W k ⊆ P'.U (s k)) ∧ (∀ k, ContinuousOn (h k) (W k)) ∧
    ∀ i j x, x ∈ W i → x ∈ W j → h i x * P.g (r i) (r j) x = P'.g (s i) (s j) x * h j x

/-- Two bundles are isomorphic if their transition functions agree on a common refinement. -/
lemma GBundle.Iso.of_eq {P P' : GBundle X G} {κ : Type u} {W : κ → Set X} (r : κ → P.ι)
    (s : κ → P'.ι) (hW : IsCover W) (hr : ∀ k, W k ⊆ P.U (r k)) (hs : ∀ k, W k ⊆ P'.U (s k))
    (h : ∀ i j x, x ∈ W i → x ∈ W j → P.g (r i) (r j) x = P'.g (s i) (s j) x) : Iso P P' :=
  ⟨κ, W, r, s, fun _ _ => 1, hW, hr, hs, fun _ => continuousOn_const, fun i j x hi hj => by
    rw [one_mul, mul_one, h i j x hi hj]⟩

lemma GBundle.Iso.refl (P : GBundle X G) : Iso P P :=
  .of_eq id id P.cover (fun _ => subset_rfl) (fun _ => subset_rfl) fun _ _ _ _ _ => rfl

lemma GBundle.iso_refine (P : GBundle X G) {κ : Type u} {W : κ → Set X} (hW : IsCover W)
    (r : κ → P.ι) (hr : ∀ k, W k ⊆ P.U (r k)) : Iso P (P.refine hW r hr) :=
  .of_eq r id hW hr (fun _ => subset_rfl) fun _ _ _ _ _ => rfl

variable [IsTopologicalGroup G]

lemma GBundle.Iso.symm {P P' : GBundle X G} (h : Iso P P') : Iso P' P := by
  obtain ⟨κ, W, r, s, h, hW, hr, hs, hc, e⟩ := h
  refine ⟨κ, W, s, r, fun i x => (h i x)⁻¹, hW, hs, hr, fun k => (hc k).inv, fun i j x hi hj => ?_⟩
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e i j x hi hj, mul_inv_cancel_right]

lemma GBundle.Iso.trans {P P' P'' : GBundle X G} (h : Iso P P') (h' : Iso P' P'') : Iso P P'' := by
  obtain ⟨κ, W, r, s, h, hW, hr, hs, hc, e⟩ := h
  obtain ⟨κ', W', r', s', h', hW', hr', hs', hc', e'⟩ := h'
  refine ⟨κ × κ', fun p => W p.1 ∩ W' p.2, fun p => r p.1, fun p => s' p.2,
    fun p x => h' p.2 x * P'.g (r' p.2) (s p.1) x * h p.1 x, hW.inter hW',
    fun p x hx => hr _ hx.1, fun p x hx => hs' _ hx.2, fun p => ?_, fun p q x hp hq => ?_⟩
  · exact (((hc' p.2).mono inter_subset_right).mul ((P'.cont _ _).mono fun x hx =>
      ⟨hr' _ hx.2, hs _ hx.1⟩)).mul ((hc p.1).mono inter_subset_left)
  · have e1 := e _ _ x hp.1 hq.1
    have e2 := e' _ _ x hp.2 hq.2
    have e3 := P'.mul _ _ _ x (hr' _ hp.2) (hs _ hp.1) (hs _ hq.1)
    have e4 := P'.mul _ _ _ x (hr' _ hp.2) (hr' _ hq.2) (hs _ hq.1)
    calc h' p.2 x * P'.g (r' p.2) (s p.1) x * h p.1 x * P.g (r p.1) (r q.1) x
        = h' p.2 x * P'.g (r' p.2) (s p.1) x * (h p.1 x * P.g (r p.1) (r q.1) x) := mul_assoc _ _ _
      _ = h' p.2 x * (P'.g (r' p.2) (s p.1) x * P'.g (s p.1) (s q.1) x) * h q.1 x := by
          rw [e1]; simp only [mul_assoc]
      _ = h' p.2 x * P'.g (r' p.2) (r' q.2) x * P'.g (r' q.2) (s q.1) x * h q.1 x := by
          rw [e3, ← e4]; simp only [mul_assoc]
      _ = P''.g (s' p.2) (s' q.2) x * (h' q.2 x * P'.g (r' q.2) (s q.1) x * h q.1 x) := by
          rw [e2]; simp only [mul_assoc]

omit [IsTopologicalGroup G] in
/-- The pull-backs of isomorphic bundles are isomorphic. -/
lemma GBundle.Iso.map (f : C(X, Y)) {P P' : GBundle Y G} (h : Iso P P') :
    Iso (P.map f) (P'.map f) := by
  obtain ⟨κ, W, r, s, h, hW, hr, hs, hc, e⟩ := h
  exact ⟨κ, fun k => f ⁻¹' W k, r, s, fun k x => h k (f x), hW.preimage f.continuous,
    fun k => preimage_mono (hr k), fun k => preimage_mono (hs k),
    fun k => (hc k).comp f.continuous.continuousOn fun _ hx => hx, fun i j x hi hj => e i j _ hi hj⟩

end GBundle

/-! ### Double covers of groups -/

/-- A double cover `p : G' → G` of topological groups: a continuous homomorphism with the kernel
`{1, ε}`, `ε ≠ 1`, which has continuous local sections. -/
structure DoubleCover (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G]
    [TopologicalSpace G] where
  /-- the projection -/
  p : G' →* G
  continuous_p : Continuous p
  /-- the nontrivial element of the kernel -/
  ε : G'
  ε_ne_one : ε ≠ 1
  p_eq_one_iff : ∀ x, p x = 1 ↔ x = 1 ∨ x = ε
  exists_local_section : ∀ g, ∃ N, IsOpen N ∧ g ∈ N ∧
    ∃ s : G → G', ContinuousOn s N ∧ ∀ h ∈ N, p (s h) = h

section DoubleCover

variable (C : DoubleCover G' G)

lemma DoubleCover.p_ε : C.p C.ε = 1 := (C.p_eq_one_iff _).2 (Or.inr rfl)

lemma DoubleCover.ε_mul_self : C.ε * C.ε = 1 := by
  refine ((C.p_eq_one_iff _).1 (by rw [map_mul, p_ε, one_mul])).resolve_right fun h => ?_
  exact C.ε_ne_one (mul_eq_left.1 h)

/-- The element `ε` is central, because the kernel is a normal subgroup. -/
lemma DoubleCover.ε_comm (x : G') : Commute C.ε x := by
  have h : x * C.ε * x⁻¹ = C.ε := by
    refine ((C.p_eq_one_iff _).1 ?_).resolve_left fun h => ?_
    · rw [map_mul, map_mul, p_ε, mul_one, ← map_mul, mul_inv_cancel, map_one]
    · rw [mul_inv_eq_one, mul_eq_left] at h; exact C.ε_ne_one h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

/-- `ε^k` for `k ∈ ℤ/2`. -/
def DoubleCover.e (k : ZMod 2) : G' := C.ε ^ k.val

lemma DoubleCover.e_zero : C.e 0 = 1 := pow_zero _
lemma DoubleCover.e_one : C.e 1 = C.ε := pow_one _

lemma DoubleCover.p_e (k : ZMod 2) : C.p (C.e k) = 1 := by rw [e, map_pow, p_ε, one_pow]

lemma DoubleCover.e_comm (k : ZMod 2) (x : G') : C.e k * x = x * C.e k := (C.ε_comm x).pow_left _

lemma DoubleCover.e_add (k l : ZMod 2) : C.e (k + l) = C.e k * C.e l := by
  rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) k with rfl | rfl
  · rw [zero_add, e_zero, one_mul]
  · rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) l with rfl | rfl
    · rw [add_zero, e_zero, mul_one]
    · rw [e_one, ε_mul_self, show (1 : ZMod 2) + 1 = 0 by decide, e_zero]

lemma DoubleCover.e_injective : Function.Injective C.e := by
  intro k l h
  rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) k with rfl | rfl <;>
    rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) l with rfl | rfl
  · rfl
  · rw [e_zero, e_one] at h; exact absurd h.symm C.ε_ne_one
  · rw [e_zero, e_one] at h; exact absurd h C.ε_ne_one
  · rfl

open Classical in
/-- The exponent of an element of the kernel: `x = ε^{bit x}`. -/
noncomputable def DoubleCover.bit (_C : DoubleCover G' G) (x : G') : ZMod 2 :=
  if x = 1 then 0 else 1

lemma DoubleCover.e_bit {x : G'} (h : C.p x = 1) : C.e (C.bit x) = x := by
  rcases (C.p_eq_one_iff x).1 h with rfl | rfl
  · rw [bit, ite_eq_left rfl, e_zero]
  · rw [bit, ite_eq_right C.ε_ne_one, e_one]

lemma DoubleCover.bit_e (k : ZMod 2) : C.bit (C.e k) = k := C.e_injective (C.e_bit (C.p_e k))

/-- The kernel is finite, so its exponent is locally constant. -/
lemma DoubleCover.continuousOn_bit [T1Space G'] : ContinuousOn C.bit {x | C.p x = 1} := by
  have hf : {x | C.p x = 1}.Finite :=
    ({1, C.ε} : Set G').toFinite.subset fun x hx => (C.p_eq_one_iff x).1 hx
  have := isDiscrete_iff_discreteTopology.1 hf.isDiscrete
  exact continuousOn_iff_continuous_domRestrict.2 continuous_of_discreteTopology

/-- A continuous map to `G` on an open set lifts to `G'` near every point. -/
lemma DoubleCover.exists_local_lift {U : Set X} (hU : IsOpen U) {h : X → G}
    (hh : ContinuousOn h U) {x : X} (hx : x ∈ U) : ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ l : X → G', ContinuousOn l V ∧ ∀ y ∈ V, C.p (l y) = h y := by
  obtain ⟨N, hN, hxN, s, hs, hs'⟩ := C.exists_local_section (h x)
  exact ⟨U ∩ h ⁻¹' N, hh.isOpen_inter_preimage hU hN, ⟨hx, hxN⟩, inter_subset_left,
    fun y => s (h y), hs.comp (hh.mono inter_subset_left) fun y hy => hy.2, fun y hy => hs' _ hy.2⟩

/-! ### The class of a system of local lifts -/

/-- A system of continuous local lifts `m_{ij} : U_i ∩ U_j → G'` of the transition functions. -/
structure DoubleCover.Lift (P : GBundle X G) where
  /-- the local lifts -/
  m : P.ι → P.ι → X → G'
  cont : ∀ i j, ContinuousOn (m i j) (P.U i ∩ P.U j)
  lift : ∀ i j x, x ∈ P.U i → x ∈ P.U j → C.p (m i j x) = P.g i j x

variable {C} {P P' : GBundle X G}

/-- The exponent `k_{ijl}` of the defect: `m_{ij} m_{jl} m_{il}⁻¹ = ε^{k_{ijl}}`. -/
noncomputable def DoubleCover.Lift.k (m : C.Lift P) (i j l : P.ι) (x : X) : ZMod 2 :=
  C.bit (m.m i j x * m.m j l x * (m.m i l x)⁻¹)

lemma DoubleCover.Lift.p_defect (m : C.Lift P) {i j l : P.ι} {x : X} (hi : x ∈ P.U i)
    (hj : x ∈ P.U j) (hl : x ∈ P.U l) : C.p (m.m i j x * m.m j l x * (m.m i l x)⁻¹) = 1 := by
  rw [map_mul, map_mul, map_inv, m.lift i j x hi hj, m.lift j l x hj hl, m.lift i l x hi hl,
    P.mul i j l x hi hj hl, mul_inv_cancel]

/-- `m_{ij} m_{jl} = ε^{k_{ijl}} m_{il}`. -/
lemma DoubleCover.Lift.mul_eq (m : C.Lift P) {i j l : P.ι} {x : X} (hi : x ∈ P.U i) (hj : x ∈ P.U j)
    (hl : x ∈ P.U l) : m.m i j x * m.m j l x = C.e (m.k i j l x) * m.m i l x := by
  rw [k, C.e_bit (m.p_defect hi hj hl), inv_mul_cancel_right]

variable [IsTopologicalGroup G'] [T1Space G']

/-- The exponent of the defect is a cocycle: `m_{ij} m_{jl} m_{lp}` is computed in two ways. -/
lemma DoubleCover.Lift.isCocycle2_k (m : C.Lift P) : IsCocycle2 P.U m.k where
  cont i j l := by
    refine C.continuousOn_bit.comp ?_ fun x hx => m.p_defect hx.1.1 hx.1.2 hx.2
    exact (((m.cont i j).mono fun x hx => hx.1).mul ((m.cont j l).mono fun x hx =>
      ⟨hx.1.2, hx.2⟩)).mul ((m.cont i l).mono fun x hx => ⟨hx.1.1, hx.2⟩).inv
  add i j l p x hi hj hl hp := by
    have h1 : m.m i j x * m.m j l x * m.m l p x =
        C.e (m.k i j l x + m.k i l p x) * m.m i p x := by
      rw [m.mul_eq hi hj hl, mul_assoc, m.mul_eq hi hl hp, ← mul_assoc, C.e_add]
    have h2 : m.m i j x * m.m j l x * m.m l p x =
        C.e (m.k j l p x + m.k i j p x) * m.m i p x := by
      rw [mul_assoc, m.mul_eq hj hl hp, ← mul_assoc, ← C.e_comm, mul_assoc, m.mul_eq hi hj hp,
        ← mul_assoc, C.e_add]
    have h3 := C.e_injective (mul_right_cancel (h1.symm.trans h2))
    linear_combination -h3

/-- The class of the defect in `H²(X; ℤ/2)`. -/
noncomputable def DoubleCover.Lift.cls (m : C.Lift P) : H2 X (ZMod 2) :=
  H2.mk ⟨P.ι, P.U, P.cover, m.k, m.isCocycle2_k⟩

/-- Two systems of lifts, of bundles that are identified by continuous functions `h_i` with values
in `G'`, have the same class: with `h_i m_{ij} = ε^{b_{ij}} m'_{ij} h_j` the difference of the
cocycles is the coboundary of `b`. -/
lemma DoubleCover.Lift.cls_eq_of_compare (m : C.Lift P) (m' : C.Lift P') {κ : Type u}
    {W : κ → Set X} (hW : IsCover W) {r : κ → P.ι} {s : κ → P'.ι} (hr : ∀ k, W k ⊆ P.U (r k))
    (hs : ∀ k, W k ⊆ P'.U (s k)) {h : κ → X → G'} (hh : ∀ k, ContinuousOn (h k) (W k))
    (e : ∀ i j x, x ∈ W i → x ∈ W j →
      C.p (h i x) * P.g (r i) (r j) x = P'.g (s i) (s j) x * C.p (h j x)) : m.cls = m'.cls := by
  let d : κ → κ → X → G' := fun i j x =>
    h i x * m.m (r i) (r j) x * (h j x)⁻¹ * (m'.m (s i) (s j) x)⁻¹
  have hd : ∀ i j x, x ∈ W i → x ∈ W j → C.p (d i j x) = 1 := fun i j x hi hj => by
    simp only [d, map_mul, map_inv, m.lift _ _ x (hr i hi) (hr j hj),
      m'.lift _ _ x (hs i hi) (hs j hj), e i j x hi hj]
    rw [mul_inv_cancel_right, mul_inv_cancel]
  have hb : ∀ i j x, x ∈ W i → x ∈ W j →
      h i x * m.m (r i) (r j) x = C.e (C.bit (d i j x)) * m'.m (s i) (s j) x * h j x :=
    fun i j x hi hj => by
      rw [C.e_bit (hd i j x hi hj)]; simp only [d, inv_mul_cancel_right]
  refine H2.mk_eq_iff.2 ⟨κ, W, r, s, hW, hr, hs, fun i j x => C.bit (d i j x), fun i j => ?_,
    fun i j l x hi hj hl => ?_⟩
  · refine C.continuousOn_bit.comp ?_ fun x hx => hd i j x hx.1 hx.2
    exact ((((hh i).mono inter_subset_left).mul ((m.cont _ _).mono fun x hx =>
      ⟨hr i hx.1, hr j hx.2⟩)).mul ((hh j).mono inter_subset_right).inv).mul
      ((m'.cont _ _).mono fun x hx => ⟨hs i hx.1, hs j hx.2⟩).inv
  · have h1 : h i x * (m.m (r i) (r j) x * m.m (r j) (r l) x) =
        C.e (C.bit (d i j x) + C.bit (d j l x) + m'.k (s i) (s j) (s l) x) *
          m'.m (s i) (s l) x * h l x := by
      rw [← mul_assoc, hb i j x hi hj, mul_assoc _ (h j x), hb j l x hj hl, C.e_add, C.e_add,
        mul_assoc (C.e _ * C.e _), ← m'.mul_eq (hs i hi) (hs j hj) (hs l hl)]
      calc C.e (C.bit (d i j x)) * m'.m (s i) (s j) x *
            (C.e (C.bit (d j l x)) * m'.m (s j) (s l) x * h l x)
          = C.e (C.bit (d i j x)) * (m'.m (s i) (s j) x * C.e (C.bit (d j l x))) *
            m'.m (s j) (s l) x * h l x := by simp only [mul_assoc]
        _ = _ := by rw [← C.e_comm]; simp only [mul_assoc]
    have h2 : h i x * (m.m (r i) (r j) x * m.m (r j) (r l) x) =
        C.e (m.k (r i) (r j) (r l) x + C.bit (d i l x)) * m'.m (s i) (s l) x * h l x := by
      rw [m.mul_eq (hr i hi) (hr j hj) (hr l hl), ← mul_assoc, ← C.e_comm, mul_assoc,
        hb i l x hi hl, C.e_add]
      simp only [mul_assoc]
    have h3 := C.e_injective (mul_right_cancel (mul_right_cancel (h1.symm.trans h2)))
    simp only [dl]
    linear_combination h3

/-- The class does not depend on the local lifts and on the cover, and isomorphic bundles have the
same class. -/
theorem DoubleCover.Lift.cls_eq_of_iso (m : C.Lift P) (m' : C.Lift P') (hP : GBundle.Iso P P') :
    m.cls = m'.cls := by
  obtain ⟨κ, W, r, s, h, hW, hr, hs, hh, e⟩ := hP
  have key : ∀ x, ∃ (k : κ) (V : Set X), IsOpen V ∧ x ∈ V ∧ V ⊆ W k ∧
      ∃ l : X → G', ContinuousOn l V ∧ ∀ y ∈ V, C.p (l y) = h k y := fun x => by
    obtain ⟨k, hk⟩ := hW.exists_mem x
    obtain ⟨V, h1, h2, h3, h4⟩ := C.exists_local_lift (hW.isOpen k) (hh k) hk
    exact ⟨k, V, h1, h2, h3, h4⟩
  choose k V hVo hxV hVW l hl hl' using key
  refine m.cls_eq_of_compare m' (W := V) ⟨hVo, fun x => ⟨x, hxV x⟩⟩ (r := fun x => r (k x))
    (s := fun x => s (k x)) (fun a => (hVW a).trans (hr _)) (fun a => (hVW a).trans (hs _)) hl
    fun a b x ha hb => ?_
  rw [hl' a x ha, hl' b x hb]
  exact e _ _ x (hVW a ha) (hVW b hb)

/-! ### Local lifts exist on a paracompact space -/

omit [IsTopologicalGroup G'] [T1Space G'] in
variable (C) in
/-- On a paracompact Hausdorff space the transition functions of a bundle have continuous local
lifts after a refinement of the cover. Take a locally finite refinement and shrink it to `D_i`. A
point `x` is in only finitely many of the closures of the `D_i`, so there is a neighbourhood `O_x`
in some `D_{r(x)}` on which `g_{r(x) i}` lifts for each of these `i`, and which does not meet the
other `D_i`. If `O_x` and `O_y` meet, then `O_x` meets `D_{r(y)}`, and `g_{r(x) r(y)}` lifts on
`O_x`. -/
theorem DoubleCover.exists_lift [ParacompactSpace X] [T2Space X] (P : GBundle X G) :
    ∃ P' : GBundle X G, GBundle.Iso P P' ∧ Nonempty (C.Lift P') := by
  obtain ⟨V, hVo, hVc, hVf, hVU⟩ := precise_refinement P.U P.cover.isOpen
    (iUnion_eq_univ_iff.2 P.cover.exists_mem)
  obtain ⟨D, hDc, hDo, hDV⟩ := exists_iUnion_eq_closure_subset hVo
    (fun x => hVf.point_finite x) hVc
  have hDf : LocallyFinite fun i => closure (D i) := hVf.subset hDV
  choose r hr using iUnion_eq_univ_iff.1 hDc
  have hDU : ∀ i, closure (D i) ⊆ P.U i := fun i => (hDV i).trans (hVU i)
  have key : ∀ x, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ D (r x) ∧ ∀ i, (O ∩ D i).Nonempty →
      ∃ l : X → G', ContinuousOn l O ∧ ∀ y ∈ O, C.p (l y) = P.g (r x) i y := by
    intro x
    have loc : ∀ i, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ (x ∈ closure (D i) →
        ∃ l : X → G', ContinuousOn l N ∧ ∀ y ∈ N, C.p (l y) = P.g (r x) i y) := fun i => by
      by_cases hi : x ∈ closure (D i)
      · obtain ⟨N, h1, h2, -, h3⟩ := C.exists_local_lift
          ((P.cover.isOpen (r x)).inter (P.cover.isOpen i)) (P.cont (r x) i)
          ⟨hDU _ (subset_closure (hr x)), hDU _ hi⟩
        exact ⟨N, h1, h2, fun _ => h3⟩
      · exact ⟨univ, isOpen_univ, trivial, fun h => absurd h hi⟩
    choose N hN hxN hl using loc
    have hfin : {i | x ∈ closure (D i)}.Finite := hDf.point_finite x
    obtain ⟨T, hT, hTo, hxT⟩ := mem_nhds_iff.1
      (hDf.iInter_compl_mem_nhds (fun i => isClosed_closure) x)
    refine ⟨D (r x) ∩ T ∩ ⋂ i ∈ {i | x ∈ closure (D i)}, N i,
      ((hDo _).inter hTo).inter (hfin.isOpen_biInter fun i _ => hN i),
      ⟨⟨hr x, hxT⟩, mem_iInter₂.2 fun i _ => hxN i⟩, fun y hy => hy.1.1, fun i hi => ?_⟩
    obtain ⟨y, hy, hyi⟩ := hi
    have hxi : x ∈ closure (D i) := by
      by_contra h
      exact mem_iInter₂.1 (hT hy.1.2) i h (subset_closure hyi)
    obtain ⟨l, h1, h2⟩ := hl i hxi
    have h3 : (D (r x) ∩ T ∩ ⋂ i ∈ {i | x ∈ closure (D i)}, N i) ⊆ N i := fun z hz =>
      mem_iInter₂.1 hz.2 i hxi
    exact ⟨l, h1.mono h3, fun z hz => h2 z (h3 hz)⟩
  choose O hO hxO hOD hl using key
  have hOU : ∀ x, O x ⊆ P.U (r x) := fun x => (hOD x).trans (subset_closure.trans (hDU _))
  have hOc : IsCover O := ⟨hO, fun x => ⟨x, hxO x⟩⟩
  have h : ∀ x y, ∃ l : X → G', ContinuousOn l (O x ∩ O y) ∧
      ∀ z ∈ O x ∩ O y, C.p (l z) = P.g (r x) (r y) z := fun x y => by
    rcases (O x ∩ O y).eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => 1, continuousOn_const, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨l, h1, h2⟩ := hl x (r y) (h.mono (inter_subset_inter_right _ (hOD y)))
      exact ⟨l, h1.mono inter_subset_left, fun z hz => h2 z hz.1⟩
  choose m hm hm' using h
  exact ⟨P.refine hOc r hOU, P.iso_refine hOc r hOU,
    ⟨⟨m, hm, fun x y z hx hy => hm' x y z ⟨hx, hy⟩⟩⟩⟩

/-! ### The characteristic class -/

section Class

variable [ParacompactSpace X] [T2Space X] [ParacompactSpace Y] [T2Space Y] [IsTopologicalGroup G]

variable (C) in
/-- The characteristic class of a principal `G`-bundle on a paracompact Hausdorff space that belongs
to the double cover `C : G' → G`: the class in `H²(X; ℤ/2)` of the defect of any system of local
lifts, on any refinement of the cover (`cls_eq`). -/
noncomputable def DoubleCover.cls (P : GBundle X G) : H2 X (ZMod 2) :=
  (C.exists_lift P).choose_spec.2.some.cls

/-- The class can be computed with any local lifts of any isomorphic bundle. -/
theorem DoubleCover.cls_eq (h : GBundle.Iso P P') (m : C.Lift P') : C.cls P = m.cls :=
  (C.exists_lift P).choose_spec.2.some.cls_eq_of_iso m
    ((C.exists_lift P).choose_spec.1.symm.trans h)

/-- Isomorphic bundles have the same class. -/
theorem DoubleCover.cls_congr (h : GBundle.Iso P P') : C.cls P = C.cls P' := by
  obtain ⟨P'', h', ⟨m⟩⟩ := C.exists_lift P'
  rw [cls_eq (h.trans h') m, cls_eq h' m]

/-- Pull-back of a system of local lifts. -/
def DoubleCover.Lift.map (f : C(X, Y)) {Q : GBundle Y G} (m : C.Lift Q) : C.Lift (Q.map f) where
  m i j x := m.m i j (f x)
  cont i j := (m.cont i j).comp f.continuous.continuousOn fun _ hx => hx
  lift i j _ hi hj := m.lift i j _ hi hj

/-- Naturality: `cls (f^*P) = f^* cls(P)`. -/
theorem DoubleCover.cls_map (f : C(X, Y)) (Q : GBundle Y G) :
    C.cls (Q.map f) = H2.map f (C.cls Q) := by
  obtain ⟨Q', h', ⟨m⟩⟩ := C.exists_lift Q
  rw [cls_eq h' m, cls_eq (h'.map f) (m.map f)]; rfl

variable (C) in
/-- The lifting problem of FIG. 1 for the double cover `C : G' → G`: the bundle is isomorphic to the
image of a principal `G'`-bundle. -/
def DoubleCover.Lifts (P : GBundle X G) : Prop :=
  ∃ P' : GBundle X G', GBundle.Iso (P'.push C.p C.continuous_p) P

/-- The class is the obstruction to a lift: it is zero iff the bundle is isomorphic to the image of
a principal `G'`-bundle. -/
theorem DoubleCover.cls_eq_zero_iff (P : GBundle X G) : C.cls P = 0 ↔ C.Lifts P := by
  constructor
  · intro h
    obtain ⟨P₁, h₁, ⟨m⟩⟩ := C.exists_lift P
    rw [cls_eq h₁ m] at h
    obtain ⟨κ, W, r, hW, hr, b, hb, h⟩ := H2.mk_eq_zero_iff.1 h
    let P' : GBundle X G' :=
      { ι := κ
        U := W
        cover := hW
        g := fun i j x => C.e (b i j x) * m.m (r i) (r j) x
        cont := fun i j => (cont1 C.e (hb i j)).mul
          ((m.cont _ _).mono fun x hx => ⟨hr i hx.1, hr j hx.2⟩)
        mul := fun i j l x hi hj hl => by
          have h1 : dl b i j l x = m.k (r i) (r j) (r l) x := h i j l x hi hj hl
          have h2 : b i j x + b j l x + m.k (r i) (r j) (r l) x = b i l x := by
            rw [← h1, dl]
            generalize b i j x = s; generalize b j l x = t; generalize b i l x = v
            revert s t v; decide
          calc C.e (b i j x) * m.m (r i) (r j) x * (C.e (b j l x) * m.m (r j) (r l) x)
              = C.e (b i j x) * (m.m (r i) (r j) x * C.e (b j l x)) * m.m (r j) (r l) x := by
                simp only [mul_assoc]
            _ = C.e (b i j x) * C.e (b j l x) * (m.m (r i) (r j) x * m.m (r j) (r l) x) := by
                rw [← C.e_comm]; simp only [mul_assoc]
            _ = C.e (b i l x) * m.m (r i) (r l) x := by
                rw [m.mul_eq (hr i hi) (hr j hj) (hr l hl), ← mul_assoc, ← C.e_add, ← C.e_add,
                  h2] }
    refine ⟨P', GBundle.Iso.trans (GBundle.Iso.of_eq id r hW (fun _ => subset_rfl) hr
      fun i j x hi hj => ?_) h₁.symm⟩
    change C.p (C.e _ * m.m (r i) (r j) x) = _
    rw [map_mul, p_e, one_mul, m.lift _ _ x (hr i hi) (hr j hj)]
  · rintro ⟨P', h⟩
    let m : C.Lift (P'.push C.p C.continuous_p) := ⟨P'.g, P'.cont, fun _ _ _ _ _ => rfl⟩
    rw [cls_eq h.symm m]
    refine H2.mk_eq_zero_iff.2 ⟨P'.ι, P'.U, id, P'.cover, fun _ => subset_rfl,
      (isCob2_zero _).congr fun i j l x hi hj hl => ?_⟩
    change 0 = C.bit (P'.g i j x * P'.g j l x * (P'.g i l x)⁻¹)
    rw [P'.mul i j l x hi hj hl, mul_inv_cancel, ← C.e_zero, C.bit_e]

end Class

end DoubleCover

end HouseholderSeam
