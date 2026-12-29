/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 10.1, the general step
of the proof: torsion in `H²(X; ℤ)` and classes with values in `ℤ/n` that come from classes with
values in `ℤ`.

* `H1.coeff φ : H¹(X; A) → H¹(X; B)` is the map of a homomorphism `φ : A → B` of discrete groups,
  and `H1.mod n : H¹(X; ℤ) → H¹(X; ℤ/n)` is the reduction modulo `n`.
* `H1.sq_mod_two`: the square of a class that comes from `H¹(X; ℤ)` is zero. The class lifts to
  `ℤ/4`, and `x ⌣ x = β(x)`.
* `H1.mod_surjective_iff`: the reduction `H¹(X; ℤ) → H¹(X; ℤ/n)` is onto iff `H²(X; ℤ)` has no
  element `z ≠ 0` with `n z = 0`. This is a part of the exact sequence of `ℤ → ℤ → ℤ/n`.
* `map_sq_aRP_of_torsionFree`: if `H²(X; ℤ)` has no torsion, then `f^*(a²) = 0` for every
  continuous map `f : X → ℝP^{m-1}`.

The space `X` is arbitrary here. The surfaces are in `OrientableSurface.lean`.
-/
import HouseholderSeam.ProjectiveSeam

namespace HouseholderSeam

open Set Topology

universe u v w

/-! ### Homomorphisms of the coefficients -/

section Coeff

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  {B : Type w} [AddCommGroup B] [TopologicalSpace B]

/-- The image of a cocycle under a homomorphism of the coefficients. -/
def Cocycle1.coeff (φ : A →+ B) (a : Cocycle1 X A) : Cocycle1 X B where
  ι := a.ι
  U := a.U
  cover := a.cover
  c i j x := φ (a.c i j x)
  isCocycle :=
    { cont := fun i j => cont1 _ (a.isCocycle.cont i j)
      add := fun i j l x hi hj hl => by rw [← map_add, a.isCocycle.add i j l x hi hj hl] }

variable [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]

/-- The map `H¹(X; A) → H¹(X; B)` of a homomorphism `A → B` of discrete groups. -/
def H1.coeff (φ : A →+ B) : H1 X A →+ H1 X B where
  toFun := Quotient.map (Cocycle1.coeff φ) fun a b h => by
    obtain ⟨κ, W, r, s, hW, hr, hs, b, hb, h⟩ := h
    refine ⟨κ, W, r, s, hW, hr, hs, fun i x => φ (b i x), fun i => cont1 _ (hb i),
      fun i j x hi hj => ?_⟩
    have e := congrArg φ (h i j x hi hj)
    rw [map_sub, map_sub] at e
    exact e
  map_zero' := Quotient.sound (Cocycle1.Rel.of_eq id id
    (Cocycle1.zero X A).cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun _ _ _ _ _ => map_zero _)
  map_add' x y := by
    induction x using H1.ind with | _ a; induction y using H1.ind with | _ b
    exact Quotient.sound (Cocycle1.Rel.of_eq id id (a.add b).cover (fun _ => subset_rfl)
      (fun _ => subset_rfl) fun _ _ _ _ _ => map_add _ _ _)

end Coeff

variable {X : Type u} [TopologicalSpace X]

/-- The reduction `H¹(X; ℤ) → H¹(X; ℤ/n)`. -/
def H1.mod (n : ℕ) : H1 X ℤ →+ H1 X (ZMod n) := H1.coeff (Int.castAddHom (ZMod n))

/-- The reduction modulo two factors through `H¹(X; ℤ/4)`. -/
lemma H1.red_mod_four (y : H1 X ℤ) : (H1.mod 4 y).red = H1.mod 2 y := by
  induction y using H1.ind with | _ a
  exact Quotient.sound (Cocycle1.Rel.of_eq id id a.cover (fun _ => subset_rfl)
    (fun _ => subset_rfl) fun i j x _ _ => map_intCast HouseholderSeam.red (a.c i j x))

/-- If `x ∈ H¹(X; ℤ/2)` comes from a class with values in `ℤ`, then `x ⌣ x = 0`. -/
theorem H1.sq_mod_two (y : H1 X ℤ) : (H1.mod 2 y).sq = 0 :=
  (H1.sq_eq_zero_iff _).2 ⟨_, H1.red_mod_four y⟩

/-! ### Torsion in `H²(X; ℤ)` -/

/-- `n [k] = 0` iff the cocycle `n k` is a coboundary on some refinement of its cover. -/
lemma H2.nsmul_mk_eq_zero_iff (n : ℕ) {k : Cocycle2 X ℤ} : n • H2.mk k = 0 ↔
    ∃ (κ : Type u) (W : κ → Set X) (r : κ → k.ι), IsCover W ∧ (∀ i, W i ⊆ k.U (r i)) ∧
      IsCob2 W fun i j l x => n * k.k (r i) (r j) (r l) x := by
  have hk : ∀ n : ℕ, IsCocycle2 k.U fun i j l x => n * k.k i j l x := fun n =>
    ⟨fun i j l => cont1 (fun t : ℤ => n * t) (k.isCocycle.cont i j l),
      fun i j l p x hi hj hl hp => by
        linear_combination (n : ℤ) * k.isCocycle.add i j l p x hi hj hl hp⟩
  have key : ∀ n : ℕ, n • H2.mk k = H2.mk ⟨k.ι, k.U, k.cover, _, hk n⟩ := fun n => by
    induction n with
    | zero =>
      rw [zero_nsmul]
      refine (H2.mk_eq_zero_iff (a := ⟨k.ι, k.U, k.cover, _, hk 0⟩).2
        ⟨k.ι, k.U, id, k.cover, fun _ => subset_rfl, ?_⟩).symm
      exact (isCob2_zero k.U).congr fun i j l x _ _ _ => by simp
    | succ n ih =>
      rw [succ_nsmul, ih]
      exact Quotient.sound (Cocycle2.Rel.of_eq (fun i => (i, i)) id k.cover
        (fun _ _ hx => ⟨hx, hx⟩) (fun _ => subset_rfl) fun i j l x _ _ _ => by
          change n * k.k i j l x + k.k i j l x = (n + 1 : ℕ) * k.k i j l x
          push_cast; ring)
  rw [key, H2.mk_eq_zero_iff]

lemma mul_ediv_of_cast {n : ℕ} {t : ℤ} (h : (t : ZMod n) = 0) : (n : ℤ) * (t / n) = t :=
  Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h)

variable {n : ℕ} [NeZero n]

lemma cast_val_int (t : ZMod n) : (((t.val : ℕ) : ℤ) : ZMod n) = t := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Corollary 10.1**, the step of the proof "`H²` has no torsion, so `x` comes from a class with
values in `ℤ`", for an arbitrary space `X` and an arbitrary `n ≥ 1`: every class of `H¹(X; ℤ/n)`
comes from `H¹(X; ℤ)` iff `H²(X; ℤ)` has no element `z ≠ 0` with `n z = 0`. -/
theorem H1.mod_surjective_iff : Function.Surjective (H1.mod n : H1 X ℤ → H1 X (ZMod n)) ↔
    ∀ z : H2 X ℤ, n • z = 0 → z = 0 := by
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne n)
  constructor
  · intro h z hz
    induction z using H2.ind with | _ k
    obtain ⟨κ, W, r, hW, hr, e, he, he'⟩ := (H2.nsmul_mk_eq_zero_iff n).1 hz
    -- `n k = δe`, so `e` is a cocycle modulo `n`
    let a : Cocycle1 X (ZMod n) := ⟨κ, W, hW, fun i j x => e i j x,
      fun i j => cont1 (fun t : ℤ => (t : ZMod n)) (he i j), fun i j l x hi hj hl => by
        have h1 := congrArg (Int.cast : ℤ → ZMod n) (he' i j l x hi hj hl)
        simp only [dl, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, zero_mul] at h1
        linear_combination h1⟩
    obtain ⟨y, hy⟩ := h (H1.mk a)
    induction y using H1.ind with | _ c
    obtain ⟨κ', T, p, q, hT, hp, hq, b, hb, hb'⟩ := H1.mk_eq_iff.1 hy
    -- the integral lift `c` corrects `e` to a multiple of `n`
    let g : κ' → κ' → X → ℤ := fun i j x =>
      (e (q i) (q j) x + ((b j x).val - (b i x).val) - c.c (p i) (p j) x) / n
    have hg : ∀ i j x, x ∈ T i → x ∈ T j → n * g i j x =
        e (q i) (q j) x + ((b j x).val - (b i x).val) - c.c (p i) (p j) x := by
      intro i j x hi hj
      refine mul_ediv_of_cast ?_
      have h1 : b j x - b i x = (c.c (p i) (p j) x : ZMod n) - (e (q i) (q j) x : ZMod n) :=
        hb' i j x hi hj
      rw [Int.cast_sub, Int.cast_add, Int.cast_sub, cast_val_int, cast_val_int, h1]; ring
    refine H2.mk_eq_zero_iff.2 ⟨κ', T, fun i => r (q i), hT, fun i x hx => hr _ (hq i hx), g,
      fun i j => ?_, fun i j l x hi hj hl => ?_⟩
    · refine cont2 (fun s t : ℤ => (s - t) / n) (ContinuousOn.add ?_ (ContinuousOn.sub ?_ ?_)) ?_
      · exact (he _ _).mono fun x hx => ⟨hq i hx.1, hq j hx.2⟩
      · exact cont1 (fun t : ZMod n => (t.val : ℤ)) ((hb j).mono inter_subset_right)
      · exact cont1 (fun t : ZMod n => (t.val : ℤ)) ((hb i).mono inter_subset_left)
      · exact (c.isCocycle.cont _ _).mono fun x hx => ⟨hp i hx.1, hp j hx.2⟩
    · refine mul_left_cancel₀ hn ?_
      have h1 := c.isCocycle.add _ _ _ x (hp i hi) (hp j hj) (hp l hl)
      have h2 := he' _ _ _ x (hq i hi) (hq j hj) (hq l hl)
      simp only [dl] at h2 ⊢
      linear_combination hg i j x hi hj + hg j l x hj hl - hg i l x hi hl - h1 + h2
  · intro h x
    induction x using H1.ind with | _ a
    -- the lift by `0, …, n - 1`, and its coboundary divided by `n`
    let e : a.ι → a.ι → X → ℤ := fun i j x => (a.c i j x).val
    have he : ∀ i j, ContinuousOn (e i j) (a.U i ∩ a.U j) := fun i j =>
      cont1 (fun t : ZMod n => (t.val : ℤ)) (a.isCocycle.cont i j)
    have hd : ∀ i j l x, x ∈ a.U i → x ∈ a.U j → x ∈ a.U l →
        n * (dl e i j l x / n) = dl e i j l x := fun i j l x hi hj hl => by
      refine mul_ediv_of_cast ?_
      simp only [dl, e, Int.cast_add, Int.cast_sub, cast_val_int,
        ← a.isCocycle.add i j l x hi hj hl]
      ring
    have hk : IsCocycle2 a.U fun i j l x => dl e i j l x / n := by
      refine ⟨fun i j l => cont1 (fun t : ℤ => t / n) (continuousOn_dl he i j l),
        fun i j l p x hi hj hl hp => mul_left_cancel₀ hn ?_⟩
      have h1 : dl e j l p x - dl e i l p x + dl e i j p x - dl e i j l x = 0 := by
        simp only [dl]; ring
      linear_combination hd j l p x hj hl hp - hd i l p x hi hl hp + hd i j p x hi hj hp -
        hd i j l x hi hj hl + h1
    let k : Cocycle2 X ℤ := ⟨a.ι, a.U, a.cover, _, hk⟩
    have hz : n • H2.mk k = 0 := (H2.nsmul_mk_eq_zero_iff n).2 ⟨a.ι, a.U, id, a.cover,
      fun _ => subset_rfl, e, he, fun i j l x hi hj hl => (hd i j l x hi hj hl).symm⟩
    obtain ⟨κ, W, r, hW, hr, g, hg, hg'⟩ := H2.mk_eq_zero_iff.1 (h _ hz)
    -- the corrected lift
    refine ⟨H1.mk ⟨κ, W, hW, fun i j x => e (r i) (r j) x - n * g i j x, fun i j => ?_,
      fun i j l x hi hj hl => ?_⟩, ?_⟩
    · exact cont2 (fun p q : ℤ => p - n * q)
        ((he _ _).mono fun x hx => ⟨hr i hx.1, hr j hx.2⟩) (hg i j)
    · have h1 : dl g i j l x = dl e (r i) (r j) (r l) x / n := hg' i j l x hi hj hl
      have h2 := hd _ _ _ x (hr i hi) (hr j hj) (hr l hl)
      rw [← h1] at h2
      simp only [dl] at h2
      linear_combination -h2
    · refine H1.mk_eq_iff.2 (Cocycle1.Rel.of_eq id r hW (fun _ => subset_rfl) hr
        fun i j x _ _ => ?_)
      change ((e (r i) (r j) x - n * g i j x : ℤ) : ZMod n) = a.c (r i) (r j) x
      rw [Int.cast_sub, cast_val_int, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        sub_zero]

/-- `H²(X; ℤ)` has no torsion iff for all `n ≥ 1` every class of `H¹(X; ℤ/n)` comes from
`H¹(X; ℤ)`. -/
theorem H2.isAddTorsionFree_iff : IsAddTorsionFree (H2 X ℤ) ↔
    ∀ n : ℕ, n ≠ 0 → Function.Surjective (H1.mod n : H1 X ℤ → H1 X (ZMod n)) := by
  constructor
  · intro h n hn
    have : NeZero n := ⟨hn⟩
    exact H1.mod_surjective_iff.2 fun z hz =>
      IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.zero_right z)
        (hz.trans (nsmul_zero n).symm)
  · refine fun h => ⟨fun n hn x y _ hxy => ?_⟩
    have : NeZero n := ⟨hn⟩
    refine sub_eq_zero.1 (H1.mod_surjective_iff.1 (h n hn) _ ?_)
    rw [nsmul_sub]; exact sub_eq_zero.2 hxy

/-- If `H²(X; ℤ)` has no torsion, then `x ⌣ x = 0` for all `x ∈ H¹(X; ℤ/2)`. -/
theorem H1.sq_eq_zero_of_torsionFree [IsAddTorsionFree (H2 X ℤ)] (x : H1 X (ZMod 2)) :
    x.sq = 0 := by
  obtain ⟨y, rfl⟩ := H2.isAddTorsionFree_iff.1 inferInstance 2 two_ne_zero x
  exact H1.sq_mod_two y

/-- **Corollary 10.1**, the proof in the paper, for an arbitrary space `X`: if `H²(X; ℤ)` has no
torsion, then `f^*(a²) = 0` for every continuous map `f : X → ℝP^{m-1}`. -/
theorem map_sq_aRP_of_torsionFree {X : Type} [TopologicalSpace X] [IsAddTorsionFree (H2 X ℤ)]
    {m : ℕ} (f : C(X, RP m)) : H2.map f (aRP m).sq = 0 := by
  rw [← H1.sq_map]; exact H1.sq_eq_zero_of_torsionFree _

end HouseholderSeam
