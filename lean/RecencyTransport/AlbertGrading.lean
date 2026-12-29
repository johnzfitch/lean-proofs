/-
"Identity-Protected Recency Transport", Proposition 4.1 and Corollary 4.2, the algebra: the grading
of the Albert algebra by `(ℤ/2)³`, `J = ⨁ J_g`, `27 = 6 + 7 · 3`, with
`J_g ∘ J_h ⊆ J_{g + h}`, and the selection rule for the cubic form.

An octonion is a pair of quaternions. Its eight coordinates are indexed by `(ℤ/2)³`: the first two
bits give the unit `1`, `i`, `j`, `k`, and the last bit gives the component of the pair. The
diagonal of a hermitian matrix has degree `0`. The Albert algebra is taken from the library
`WeightFourDatum`.
-/
import Mathlib.Analysis.InnerProductSpace.Symmetric
import WeightFourDatum.Albert

namespace RecencyTransport

noncomputable section

open Quaternion Module
open WeightFourDatum (Oct Albert)
open WeightFourDatum.Albert (tr norm3)

/-- The grading group `(ℤ/2)³`; `Fin 2` is `ℤ/2`. -/
abbrev Bit3 : Type := Fin 2 × Fin 2 × Fin 2

lemma forall_bit {p : Bit3 → Prop} : (∀ g, p g) ↔ p (0, 0, 0) ∧ p (0, 0, 1) ∧ p (0, 1, 0) ∧
    p (0, 1, 1) ∧ p (1, 0, 0) ∧ p (1, 0, 1) ∧ p (1, 1, 0) ∧ p (1, 1, 1) := by
  simp only [Prod.forall, Fin.forall_fin_two, and_assoc]

lemma sum_bit {M : Type*} [AddCommMonoid M] (f : Bit3 → M) : ∑ g, f g =
    f (0, 0, 0) + f (0, 0, 1) + (f (0, 1, 0) + f (0, 1, 1)) + (f (1, 0, 0) + f (1, 0, 1) +
      (f (1, 1, 0) + f (1, 1, 1))) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

lemma eq_add_of_add_eq : ∀ l g h : Bit3, l + g = h → l = g + h := by decide

lemma add_ne_of_ne : ∀ g h l : Bit3, g + h + l ≠ 0 → g + h ≠ l := by decide

/-! ### The octonions -/

/-- The entry of a `2 × 2 × 2` table. -/
def tab (m : Fin 2 → Fin 2 → Fin 2 → ℝ) (g : Bit3) : ℝ := m g.1 g.2.1 g.2.2

/-- The coordinate of an octonion in the place `g`. -/
def oc (x : Oct) : Bit3 → ℝ :=
  tab ![![![x.1.re, x.2.re], ![x.1.imJ, x.2.imJ]], ![![x.1.imI, x.2.imI], ![x.1.imK, x.2.imK]]]

/-- The octonion with given coordinates. -/
def ofBits (c : Bit3 → ℝ) : Oct :=
  ((⟨c (0, 0, 0), c (1, 0, 0), c (0, 1, 0), c (1, 1, 0)⟩ : ℍ[ℝ]),
    (⟨c (0, 0, 1), c (1, 0, 1), c (0, 1, 1), c (1, 1, 1)⟩ : ℍ[ℝ]))

lemma oc_ofBits (c : Bit3 → ℝ) (g : Bit3) : oc (ofBits c) g = c g := by
  revert g; rw [forall_bit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma oc_ext {x y : Oct} (h : ∀ g, oc x g = oc y g) : x = y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := forall_bit.1 h
  exact Oct.ext (Quaternion.ext _ _ h0 h4 h2 h6) (Quaternion.ext _ _ h1 h5 h3 h7)

lemma oc_add (x y : Oct) (g : Bit3) : oc (x + y) g = oc x g + oc y g := by
  revert g; rw [forall_bit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma oc_smul (r : ℝ) (x : Oct) (g : Bit3) : oc (r • x) g = r * oc x g := by
  revert g; rw [forall_bit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma oc_zero (g : Bit3) : oc 0 g = 0 := by
  revert g; rw [forall_bit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma oc_star (g : Bit3) : ∃ s : ℝ, ∀ x : Oct, oc (star x) g = s * oc x g := by
  revert g; rw [forall_bit]
  refine ⟨⟨1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩,
    ⟨-1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩⟩ <;>
  simp [oc, tab, Oct.star_fst, Oct.star_snd]

lemma inner_oc (x y : Oct) : (inner ℝ x y : ℝ) = ∑ g, oc x g * oc y g := by
  rw [Oct.inner_def, Oct.ip, WeightFourDatum.qip, WeightFourDatum.qip, sum_bit]
  simp only [oc, tab, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The product of octonions in coordinates: `(x y)_l = ∑_g ± x_g y_{l + g}`. -/
lemma oc_mul (l : Bit3) :
    ∃ s : Bit3 → ℝ, ∀ x y : Oct, oc (x * y) l = ∑ g, s g * (oc x g * oc y (l + g)) := by
  have e : (1 : Fin 2) + 1 = 0 := rfl
  revert l; rw [forall_bit]
  refine ⟨⟨tab ![![![1, -1], ![-1, -1]], ![![-1, -1], ![-1, -1]]], fun x y => ?_⟩,
    ⟨tab ![![![1, 1], ![-1, 1]], ![![-1, 1], ![-1, 1]]], fun x y => ?_⟩,
    ⟨tab ![![![1, 1], ![1, -1]], ![![-1, 1], ![1, -1]]], fun x y => ?_⟩,
    ⟨tab ![![![1, -1], ![1, 1]], ![![1, 1], ![-1, -1]]], fun x y => ?_⟩,
    ⟨tab ![![![1, 1], ![1, -1]], ![![1, -1], ![-1, 1]]], fun x y => ?_⟩,
    ⟨tab ![![![1, -1], ![-1, -1]], ![![1, 1], ![1, 1]]], fun x y => ?_⟩,
    ⟨tab ![![![1, 1], ![-1, 1]], ![![1, -1], ![1, -1]]], fun x y => ?_⟩,
    ⟨tab ![![![1, -1], ![1, 1]], ![![-1, -1], ![1, 1]]], fun x y => ?_⟩⟩ <;>
  · rw [sum_bit]
    simp only [oc, tab, Prod.mk_add_mk, add_zero, zero_add, e, Matrix.cons_val_zero,
      Matrix.cons_val_one, Oct.mul_fst, Oct.mul_snd, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
    ring

/-- The octonions of degree `g`: only the coordinate in the place `g` may be different from `0`. -/
def OctDeg (g : Bit3) (x : Oct) : Prop := ∀ h, h ≠ g → oc x h = 0

lemma OctDeg.mul {g h : Bit3} {x y : Oct} (hx : OctDeg g x) (hy : OctDeg h y) :
    OctDeg (g + h) (x * y) := fun l hl => by
  obtain ⟨s, hs⟩ := oc_mul l
  rw [hs]
  refine Finset.sum_eq_zero fun g' _ => ?_
  by_cases h1 : g' = g
  · subst h1
    rw [hy _ fun h2 => hl (eq_add_of_add_eq l _ h h2), mul_zero, mul_zero]
  · rw [hx _ h1, zero_mul, mul_zero]

lemma OctDeg.star {g : Bit3} {x : Oct} (hx : OctDeg g x) : OctDeg g (star x) := fun l hl => by
  obtain ⟨s, hs⟩ := oc_star l
  rw [hs, hx l hl, mul_zero]

lemma OctDeg.add {g : Bit3} {x y : Oct} (hx : OctDeg g x) (hy : OctDeg g y) : OctDeg g (x + y) :=
  fun l hl => by rw [oc_add, hx l hl, hy l hl, add_zero]

lemma OctDeg.smul {g : Bit3} {x : Oct} (hx : OctDeg g x) (r : ℝ) : OctDeg g (r • x) :=
  fun l hl => by rw [oc_smul, hx l hl, mul_zero]

lemma octDeg_zero (g : Bit3) : OctDeg g 0 := fun l _ => oc_zero l

lemma OctDeg.inner {g h : Bit3} {x y : Oct} (hx : OctDeg g x) (hy : OctDeg h y) (hgh : g ≠ h) :
    (inner ℝ x y : ℝ) = 0 := by
  rw [inner_oc]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : l = g
  · rw [hy l (h1 ▸ hgh), mul_zero]
  · rw [hx l h1, zero_mul]

/-! ### The Albert algebra -/

/-- The part `J_g` of the Albert algebra: the off-diagonal entries have degree `g`, and the diagonal
vanishes unless `g = 0`. -/
def J (g : Bit3) : Submodule ℝ Albert where
  carrier := {x | (g ≠ 0 → ∀ i, x.d i = 0) ∧ ∀ i, OctDeg g (x.o i)}
  add_mem' {x y} hx hy := ⟨fun h i => by rw [Albert.add_d, hx.1 h, hy.1 h, add_zero], fun i => by
    rw [Albert.add_o]; exact (hx.2 i).add (hy.2 i)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => octDeg_zero g⟩
  smul_mem' r x hx := ⟨fun h i => by rw [Albert.smul_d, hx.1 h, mul_zero], fun i => by
    rw [Albert.smul_o]; exact (hx.2 i).smul r⟩

lemma mem_J {g : Bit3} {x : Albert} :
    x ∈ J g ↔ (g ≠ 0 → ∀ i, x.d i = 0) ∧ ∀ i, OctDeg g (x.o i) := Iff.rfl

/-- The projector `Q_g` onto `J_g`. -/
def grQ (g : Bit3) : Albert →ₗ[ℝ] Albert where
  toFun x := Albert.mk (fun i => if g = 0 then x.d i else 0)
    fun i => ofBits fun h => if h = g then oc (x.o i) h else 0
  map_add' x y := by
    refine Albert.ext (fun i => ?_) fun i => oc_ext fun h => ?_
    · simp only [Albert.mk_d, Albert.add_d]; split_ifs <;> simp
    · simp only [Albert.mk_o, Albert.add_o, oc_add, oc_ofBits]; split_ifs <;> simp
  map_smul' r x := by
    refine Albert.ext (fun i => ?_) fun i => oc_ext fun h => ?_
    · simp only [Albert.mk_d, Albert.smul_d, RingHom.id_apply]; split_ifs <;> simp
    · simp only [Albert.mk_o, Albert.smul_o, oc_smul, oc_ofBits, RingHom.id_apply]
      split_ifs <;> simp

lemma grQ_d (g : Bit3) (x : Albert) (i : Fin 3) :
    (grQ g x).d i = if g = 0 then x.d i else 0 := rfl

lemma grQ_o (g : Bit3) (x : Albert) (i : Fin 3) (h : Bit3) :
    oc ((grQ g x).o i) h = if h = g then oc (x.o i) h else 0 :=
  oc_ofBits (fun h => if h = g then oc (x.o i) h else 0) h

lemma grQ_mem (g : Bit3) (x : Albert) : grQ g x ∈ J g :=
  ⟨fun h i => by rw [grQ_d, ite_eq_right h], fun i l hl => by rw [grQ_o, ite_eq_right hl]⟩

lemma grQ_of_mem {g h : Bit3} {x : Albert} (hx : x ∈ J h) : grQ g x = if g = h then x else 0 := by
  refine Albert.ext (fun i => ?_) fun i => oc_ext fun l => ?_
  · rw [grQ_d]
    split_ifs with h1 h2 h2
    · rfl
    · exact hx.1 (fun h3 => h2 (h1.trans h3.symm)) i
    · exact (hx.1 (fun h3 => h1 (h2.trans h3)) i).symm
    · rfl
  · rw [grQ_o]
    split_ifs with h1 h2 h2
    · rfl
    · rw [hx.2 i l (h1 ▸ h2), Albert.zero_o, oc_zero]
    · exact (hx.2 i l (h2 ▸ h1)).symm
    · rw [Albert.zero_o, oc_zero]

lemma mem_J_iff {g : Bit3} {x : Albert} : x ∈ J g ↔ grQ g x = x :=
  ⟨fun h => by rw [grQ_of_mem h, ite_eq_left rfl], fun h => h ▸ grQ_mem g x⟩

lemma sum_grQ (x : Albert) : ∑ g, grQ g x = x := by
  have h0 : ∀ (s : Finset Bit3) i, (∑ g ∈ s, grQ g x).d i = ∑ g ∈ s, (grQ g x).d i := fun s i => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert g s hg ih => rw [Finset.sum_insert hg, Finset.sum_insert hg, Albert.add_d, ih]
  have h2 : ∀ i l, oc ((∑ g, grQ g x).o i) l = ∑ g, oc ((grQ g x).o i) l := fun i l =>
    map_sum (AddMonoidHom.mk' (fun y : Albert => oc (y.o i) l) fun y z => by
      rw [Albert.add_o, oc_add]) (fun g => grQ g x) Finset.univ
  refine Albert.ext (fun i => ?_) fun i => oc_ext fun l => ?_
  · rw [h0]; simp only [grQ_d, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [h2]; simp only [grQ_o, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Proposition 4.1**, the grading `J = ⨁ J_g`: the `Q_g` are idempotents with product zero and
sum the identity, `J_g` is the range of `Q_g`, and `J` is the direct sum of the `J_g`. -/
theorem grading :
    (∀ g h, grQ g ∘ₗ grQ h = if g = h then grQ g else 0) ∧ ∑ g, grQ g = LinearMap.id ∧
      (∀ g, LinearMap.range (grQ g) = J g) ∧ DirectSum.IsInternal J := by
  refine ⟨fun g h => LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, fun g => ?_, ?_⟩
  · rw [LinearMap.comp_apply, grQ_of_mem (grQ_mem h x)]
    split_ifs with h1
    · rw [h1]
    · rfl
  · rw [LinearMap.sum_apply, sum_grQ]; rfl
  · exact le_antisymm (by rintro _ ⟨x, rfl⟩; exact grQ_mem g x)
      fun x hx => ⟨x, mem_J_iff.1 hx⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.2 fun g => ?_, eq_top_iff.2 fun x _ => ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      have h1 : ⨆ h, ⨆ _ : h ≠ g, J h ≤ LinearMap.ker (grQ g) :=
        iSup₂_le fun h hh y hy => by
          rw [LinearMap.mem_ker, grQ_of_mem hy, ite_eq_right hh.symm]
      rw [← mem_J_iff.1 hx]; exact h1 hx'
    · rw [← sum_grQ x]
      exact sum_mem fun g _ => Submodule.mem_iSup_of_mem g (grQ_mem g x)

/-- `Q_g` is symmetric for the trace form. -/
theorem grQ_symm (g : Bit3) : (grQ g).IsSymmetric := fun x y => by
  rw [Albert.inner_def, Albert.inner_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_oc, inner_oc, grQ_d, grQ_d]
  simp only [grQ_o]
  congr 1
  · split_ifs <;> simp
  · refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
    split_ifs <;> simp

/-- **Proposition 4.1**, `27 = 6 + 7 · 3`: `J_0` has dimension 6 and the other seven parts have
dimension 3. -/
theorem finrank_J (g : Bit3) : finrank ℝ (J g) = if g = 0 then 6 else 3 := by
  split_ifs with hg
  · subst hg
    let φ : J 0 →ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      { toFun := fun x => (x.1.d, fun i => oc (x.1.o i) 0)
        map_add' := fun x y => Prod.ext rfl (funext fun i => oc_add _ _ 0)
        map_smul' := fun r x => Prod.ext rfl (funext fun i => oc_smul r _ 0) }
    have h1 : Function.Bijective φ := by
      constructor
      · intro x y h
        refine Subtype.ext (Albert.ext (fun i => congrFun (congrArg Prod.fst h) i) fun i =>
          oc_ext fun l => ?_)
        by_cases hl : l = 0
        · rw [hl]; exact congrFun (congrArg Prod.snd h) i
        · rw [x.2.2 i l hl, y.2.2 i l hl]
      · rintro ⟨d, c⟩
        refine ⟨⟨Albert.mk d fun i => ofBits fun l => if l = 0 then c i else 0,
          fun h => absurd rfl h, fun i l hl => ?_⟩, Prod.ext rfl (funext fun i => ?_)⟩
        · rw [Albert.mk_o, oc_ofBits, ite_eq_right hl]
        · exact (oc_ofBits (fun l => if l = 0 then c i else 0) 0).trans (ite_eq_left rfl)
    rw [(LinearEquiv.ofBijective φ h1).finrank_eq]; simp
  · let φ : J g →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun x i => oc (x.1.o i) g
        map_add' := fun x y => funext fun i => oc_add _ _ g
        map_smul' := fun r x => funext fun i => oc_smul r _ g }
    have h1 : Function.Bijective φ := by
      constructor
      · intro x y h
        refine Subtype.ext (Albert.ext (fun i => ?_) fun i => oc_ext fun l => ?_)
        · rw [x.2.1 hg i, y.2.1 hg i]
        · by_cases hl : l = g
          · rw [hl]; exact congrFun h i
          · rw [x.2.2 i l hl, y.2.2 i l hl]
      · intro c
        refine ⟨⟨Albert.mk (fun _ => 0) fun i => ofBits fun l => if l = g then c i else 0,
          fun _ _ => rfl, fun i l hl => ?_⟩, funext fun i => ?_⟩
        · rw [Albert.mk_o, oc_ofBits, ite_eq_right hl]
        · exact (oc_ofBits (fun l => if l = g then c i else 0) g).trans (ite_eq_left rfl)
    rw [(LinearEquiv.ofBijective φ h1).finrank_eq]; simp

/-- **Corollary 4.2**, the degree of a product: `J_g ∘ J_h ⊆ J_{g + h}`. -/
theorem J_mul {g h : Bit3} {x y : Albert} (hx : x ∈ J g) (hy : y ∈ J h) : x * y ∈ J (g + h) := by
  refine ⟨fun hgh i => ?_, fun i => ?_⟩
  · have hne : g ≠ h := fun h1 => hgh (by
      subst h1; revert g; exact fun {g} _ _ _ => (by decide : ∀ g : Bit3, g + g = 0) g)
    rw [Albert.mul_d, (hx.2 _).inner (hy.2 _) hne, (hx.2 _).inner (hy.2 _) hne]
    by_cases h1 : g = 0
    · rw [hy.1 fun h2 => hne (h1.trans h2.symm)]; ring
    · rw [hx.1 h1]; ring
  · have h1 : ∀ c : ℝ, (g ≠ 0 → c = 0) → OctDeg (g + h) (c • y.o i) := fun c hc => by
      by_cases h2 : g = 0
      · rw [h2, zero_add]; exact (hy.2 i).smul c
      · rw [hc h2, zero_smul]; exact octDeg_zero _
    have h2 : ∀ c : ℝ, (h ≠ 0 → c = 0) → OctDeg (g + h) (c • x.o i) := fun c hc => by
      by_cases h2 : h = 0
      · rw [h2, add_zero]; exact (hx.2 i).smul c
      · rw [hc h2, zero_smul]; exact octDeg_zero _
    rw [Albert.mul_o]
    refine (((h1 _ fun h3 => ?_).add (h2 _ fun h3 => ?_)).add
      (((hx.2 _).mul (hy.2 _)).add ?_).star).smul _
    · rw [hx.1 h3, hx.1 h3, add_zero]
    · rw [hy.1 h3, hy.1 h3, add_zero]
    · rw [add_comm g h]; exact (hy.2 _).mul (hx.2 _)

lemma tr_J {g : Bit3} (hg : g ≠ 0) {x : Albert} (hx : x ∈ J g) : tr x = 0 := by
  rw [Albert.tr_apply]; exact Finset.sum_eq_zero fun i _ => hx.1 hg i

lemma inner_J {g h : Bit3} (hgh : g ≠ h) {x y : Albert} (hx : x ∈ J g) (hy : y ∈ J h) :
    (inner ℝ x y : ℝ) = 0 := by
  rw [← mem_J_iff.1 hx, grQ_symm g x y, grQ_of_mem hy, ite_eq_right hgh, inner_zero_right]

/-! ### The cubic form -/

/-- The polarization `d` of the cubic norm, with `d(x, x, x) = N(x)`. -/
def cub (x y z : Albert) : ℝ := 6⁻¹ * (norm3 (x + y + z) - norm3 (x + y) - norm3 (y + z) -
  norm3 (x + z) + norm3 x + norm3 y + norm3 z)

/-- `6 d(x, y, z) = 2 T(x ∘ y, z) - tr(x) T(y, z) - tr(y) T(x, z) - tr(z) T(x, y)
+ tr(x) tr(y) tr(z)`. In particular `d` is linear in each argument. -/
theorem cub_eq (x y z : Albert) : cub x y z = 6⁻¹ * (2 * inner ℝ (x * y) z - tr x * inner ℝ y z -
    tr y * inner ℝ x z - tr z * inner ℝ x y + tr x * tr y * tr z) := by
  have e1 : (inner ℝ x (y * z) : ℝ) = inner ℝ (x * y) z := by
    rw [mul_comm x y, Albert.inner_mul]
  have e2 : (inner ℝ y (x * z) : ℝ) = inner ℝ (x * y) z := (Albert.inner_mul x y z).symm
  have e3 : (inner ℝ z (x * y) : ℝ) = inner ℝ (x * y) z := real_inner_comm _ _
  rw [cub]
  simp only [norm3, map_add, mul_add, add_mul, inner_add_left, inner_add_right, mul_comm z y,
    mul_comm z x, mul_comm y x, real_inner_comm x y, real_inner_comm x z, real_inner_comm y z, e1,
    e2, e3]
  ring

/-- `d` is linear in the first argument and symmetric, so it is linear in each argument. -/
theorem cub_linear (r : ℝ) (x x' y z : Albert) :
    cub (r • x + x') y z = r * cub x y z + cub x' y z ∧ cub x y z = cub y x z ∧
      cub x y z = cub x z y := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cub_eq, add_mul, smul_mul_assoc, inner_add_left, real_inner_smul_left, map_add,
      map_smul, smul_eq_mul]
    ring
  · rw [cub_eq, cub_eq, mul_comm x y, real_inner_comm x y]; ring
  · have h : (inner ℝ (x * z) y : ℝ) = inner ℝ (x * y) z := by
      rw [WeightFourDatum.Albert.inner_mul x y z, real_inner_comm]
    rw [cub_eq, cub_eq, h, real_inner_comm y z]; ring

lemma cub_add_left (x x' y z : Albert) : cub (x + x') y z = cub x y z + cub x' y z := by
  simpa using (cub_linear 1 x x' y z).1

lemma cub_smul_left (r : ℝ) (x y z : Albert) : cub (r • x) y z = r * cub x y z := by
  have h := (cub_linear r x 0 y z).1
  have h0 := (cub_linear 1 0 0 y z).1
  rw [smul_zero, add_zero, one_mul, left_eq_add] at h0
  rwa [add_zero, h0, add_zero] at h

lemma cub_sub_left (x x' y z : Albert) : cub (x - x') y z = cub x y z - cub x' y z := by
  rw [sub_eq_add_neg, cub_add_left, ← neg_one_smul ℝ x', cub_smul_left]; ring

/-- `d(x, x, x) = N(x)`. -/
theorem cub_self (x : Albert) : cub x x x = norm3 x := by
  rw [cub_eq, norm3, real_inner_comm]; ring

/-- **Corollary 4.2**, the selection rule: `d(J_g, J_h, J_l) = 0` unless `g + h + l = 0`. -/
theorem selection_rule {g h l : Bit3} (hs : g + h + l ≠ 0) {x y z : Albert} (hx : x ∈ J g)
    (hy : y ∈ J h) (hz : z ∈ J l) : cub x y z = 0 := by
  have h1 : (inner ℝ (x * y) z : ℝ) = 0 := inner_J (add_ne_of_ne g h l hs) (J_mul hx hy) hz
  have h2 : ∀ {g h l : Bit3}, g + h + l ≠ 0 → ∀ {x y z : Albert}, x ∈ J g → y ∈ J h → z ∈ J l →
      tr x * inner ℝ y z = 0 := fun {g h l} hs {x y z} hx hy hz => by
    by_cases hg : g = 0
    · rw [inner_J (fun h3 => ?_) hy hz, mul_zero]
      subst hg; subst h3
      exact hs ((by decide : ∀ g : Bit3, 0 + g + g = 0) h)
    · rw [tr_J hg hx, zero_mul]
  have h3 := h2 hs hx hy hz
  have h4 := h2 (g := h) (h := g) (l := l) (by rwa [add_comm h g]) hy hx hz
  have h5 := h2 (g := l) (h := g) (l := h) (by rwa [add_assoc, add_comm]) hz hx hy
  have h6 : tr x * tr y * tr z = 0 := by
    by_cases hg : g = 0
    · by_cases hh : h = 0
      · have hl : l ≠ 0 := fun hl => hs (by rw [hg, hh, hl]; rfl)
        rw [tr_J hl hz, mul_zero]
      · rw [tr_J hh hy, mul_zero, zero_mul]
    · rw [tr_J hg hx, zero_mul, zero_mul]
  rw [cub_eq, h1, h3, h4, h5, h6]; ring

end

end RecencyTransport
