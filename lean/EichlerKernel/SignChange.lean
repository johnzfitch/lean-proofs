/-
Sign changes of a continuous function on an interval, and the sign of a bordered determinant of a
strictly totally positive kernel.

`Alt f c b m s` says that `f` takes nonzero values with alternating signs at `m` increasing points
of `[c, b]`, starting with the sign `s`. If there is no alternation of length `m + 1`, then `f` has
the sign pattern of a product `∏ (z_i - t)` with at most `m` factors whose zeros are zeros of `f`
(`exists_sign_pattern`). These two facts replace the usual count of sign changes, and nothing is
assumed about the zeros of `f`, which may be infinitely many.
-/
import EichlerKernel.STP
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Topology.Order.IntermediateValue

namespace EichlerKernel

open Finset Filter Topology

/-- `(-1)` to the number of points of `S` below `t`. -/
noncomputable def sgn (S : Finset ℝ) (t : ℝ) : ℝ := (-1) ^ #{z ∈ S | z < t}

lemma sgn_mul_self (S : Finset ℝ) (t : ℝ) : sgn S t * sgn S t = 1 := by
  rw [sgn, ← mul_pow]; simp

lemma sgn_eq_or (S : Finset ℝ) (t : ℝ) : sgn S t = 1 ∨ sgn S t = -1 := neg_one_pow_eq_or _ _

lemma sgn_empty (t : ℝ) : sgn ∅ t = 1 := by simp [sgn]

/-- `f` alternates in sign at `m` increasing points of `[c, b]`, the first sign being that
of `s`. -/
def Alt (f : ℝ → ℝ) (c b : ℝ) (m : ℕ) (s : ℝ) : Prop :=
  ∃ t : Fin m → ℝ, StrictMono t ∧ (∀ i, t i ∈ Set.Icc c b) ∧
    ∀ i : Fin m, 0 < s * (-1) ^ (i : ℕ) * f (t i)

/-- An alternation of length `m + 1` gives `m` zeros. -/
lemma Alt.zeros {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) {m : ℕ} {s : ℝ}
    (h : Alt f a b (m + 1) s) :
    ∃ x : Fin m → ℝ, StrictMono x ∧ (∀ i, x i ∈ Set.Icc a b) ∧ ∀ i, f (x i) = 0 := by
  obtain ⟨t, ht, htm, h⟩ := h
  have key : ∀ i : Fin m, ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), f x = 0 := by
    intro i
    have hlt := ht i.castSucc_lt_succ
    have hsub : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (htm _).1 (htm _).2
    have h1 := h i.castSucc
    have h2 := h i.succ
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_mul] at h1 h2
    have hcont : ContinuousOn (fun x => s * (-1) ^ (i : ℕ) * f x)
        (Set.Icc (t i.castSucc) (t i.succ)) := (hf.mono hsub).const_mul _
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hlt.le hcont ⟨by linarith, h1⟩
    refine ⟨x, hx, ?_⟩
    have hne : s * (-1) ^ (i : ℕ) ≠ 0 := left_ne_zero_of_mul h1.ne'
    exact (mul_eq_zero.1 hx0).resolve_left hne
  choose x hx hx0 using key
  refine ⟨x, fun i j hij => ?_, fun i => ⟨(htm _).1.trans (hx i).1.le, (hx i).2.le.trans (htm _).2⟩,
    hx0⟩
  have h1 : i.succ ≤ j.castSucc := by rw [Fin.le_def]; simpa using hij
  exact ((hx i).2.trans_le (ht.monotone h1)).trans (hx j).1

/-- An alternation of a pointwise limit is an alternation of the approximants. -/
lemma Alt.eventually {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ t ∈ Set.Icc a b, Tendsto (fun m => F m t) atTop (𝓝 (f t))) {m : ℕ} {s : ℝ}
    (h : Alt f a b m s) : ∀ᶠ N in atTop, Alt (F N) a b m s := by
  obtain ⟨t, ht, htm, h⟩ := h
  have : ∀ᶠ N in atTop, ∀ i : Fin m, 0 < s * (-1) ^ (i : ℕ) * F N (t i) := by
    rw [eventually_all]
    exact fun i => ((hF _ (htm i)).const_mul _).eventually (lt_mem_nhds (h i))
  exact this.mono fun N hN => ⟨t, ht, htm, hN⟩

/-- **The sign pattern.** If `f` does not alternate at `m + 1` points of `[c, b]`, starting with the
sign `s`, there are at most `m` zeros `z_1 < ⋯ < z_r` of `f` in `(c, b)` such that `f` has the
constant sign, in the weak sense, on each of the pieces into which they cut `[c, b]`, and these
signs alternate. -/
theorem exists_sign_pattern {f : ℝ → ℝ} {b : ℝ} : ∀ (m : ℕ) (c s : ℝ), c ≤ b →
    ContinuousOn f (Set.Icc c b) → (s = 1 ∨ s = -1) → ¬ Alt f c b (m + 1) s →
    ∃ (S : Finset ℝ) (s' : ℝ), #S ≤ m ∧ (∀ z ∈ S, z ∈ Set.Ioo c b ∧ f z = 0) ∧
      (s' = 1 ∨ s' = -1) ∧ ∀ t ∈ Set.Icc c b, 0 ≤ s' * sgn S t * f t := by
  intro m
  induction m with
  | zero =>
    intro c s _ _ hs h
    refine ⟨∅, -s, by simp, by simp, by rcases hs with rfl | rfl <;> simp, fun t ht => ?_⟩
    by_contra! hneg
    refine h ⟨fun _ => t, Fin.strictMono_iff_lt_succ.2 fun i => i.elim0, fun _ => ht, fun i => ?_⟩
    rw [sgn_empty] at hneg
    simp only [Fin.val_eq_zero, pow_zero, mul_one]
    linarith
  | succ m ih =>
    intro c s hcb hf hs h
    set A := {t | t ∈ Set.Icc c b ∧ 0 < s * f t} with hA
    rcases A.eq_empty_or_nonempty with hA0 | hA0
    · refine ⟨∅, -s, by simp, by simp, by rcases hs with rfl | rfl <;> simp, fun t ht => ?_⟩
      by_contra! hneg
      rw [sgn_empty] at hneg
      have : t ∈ A := ⟨ht, by linarith⟩
      rw [hA0] at this
      exact this
    have hbdd : BddBelow A := ⟨c, fun t ht => ht.1.1⟩
    set d := sInf A with hd
    have hcd : c ≤ d := le_csInf hA0 fun t ht => ht.1.1
    have hdb : d ≤ b := by obtain ⟨t, ht⟩ := hA0; exact (csInf_le hbdd ht).trans ht.1.2
    have hsf : ContinuousOn (fun t => s * f t) (Set.Icc c b) := hf.const_mul s
    have h1 : 0 ≤ s * f d := by
      have hcl : IsClosed (Set.Icc c b ∩ (fun t => s * f t) ⁻¹' Set.Ici 0) :=
        hsf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      exact (hcl.closure_subset_iff.2 (fun t ht => ⟨ht.1, ht.2.le⟩) (csInf_mem_closure hA0 hbdd)).2
    have h2 : ∀ t ∈ Set.Ico c d, s * f t ≤ 0 := by
      intro t ht
      by_contra! hpos
      exact absurd (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans hdb⟩, hpos⟩) (not_le.2 ht.2)
    have h3 : c < d → s * f d ≤ 0 := by
      intro hlt
      have hcl : IsClosed (Set.Icc c b ∩ (fun t => s * f t) ⁻¹' Set.Iic 0) :=
        hsf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub : Set.Ico c d ⊆ Set.Icc c b ∩ (fun t => s * f t) ⁻¹' Set.Iic 0 := fun t ht =>
        ⟨⟨ht.1, ht.2.le.trans hdb⟩, h2 t ht⟩
      have := hcl.closure_subset_iff.2 hsub
      rw [closure_Ico hlt.ne] at this
      exact (this ⟨hlt.le, le_rfl⟩).2
    have hnot : ¬ Alt f d b (m + 1) (-s) := by
      rintro ⟨t, ht, htm, halt⟩
      apply h
      have h4 := halt 0
      simp only [Fin.val_zero, pow_zero, mul_one] at h4
      have hne : d ≠ t 0 := by intro e; rw [← e] at h4; linarith
      obtain ⟨t', ht', hlt⟩ := exists_lt_of_csInf_lt hA0 (lt_of_le_of_ne (htm 0).1 hne)
      refine ⟨Fin.cons t' t, ?_, ?_, ?_⟩
      · rw [Fin.strictMono_cons]
        exact ⟨fun j => hlt.trans_le (ht.monotone (Fin.zero_le j)), ht⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact ht'.1
        · rw [Fin.cons_succ]; exact ⟨hcd.trans (htm i).1, (htm i).2⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using ht'.2
        · have := halt i
          rw [Fin.cons_succ, Fin.val_succ, pow_succ]
          linarith
    obtain ⟨S, s', hScard, hS, hs', hSs⟩ := ih d (-s) hdb (hf.mono (Set.Icc_subset_Icc_left hcd))
      (by rcases hs with rfl | rfl <;> simp) hnot
    have hS1 : ∀ t ≤ d, sgn S t = 1 := by
      intro t ht
      rw [sgn, filter_eq_empty_iff.2 fun z hz => not_lt.2 (ht.trans (hS z hz).1.1.le)]
      simp
    have hS2 : ∀ z ∈ S, z ∈ Set.Ioo c b ∧ f z = 0 := fun z hz =>
      ⟨⟨hcd.trans_lt (hS z hz).1.1, (hS z hz).1.2⟩, (hS z hz).2⟩
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    rcases hcd.eq_or_lt with hcd' | hcd'
    · refine ⟨S, s', hScard.trans (Nat.le_succ m), hS2, hs', fun t ht => hSs t ?_⟩
      rwa [← hcd']
    have hfd : f d = 0 := by
      have : s * f d = 0 := le_antisymm (h3 hcd') h1
      exact (mul_eq_zero.1 this).resolve_left hs0
    have hcase : s' = -s ∨ s' = s := by
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num
    rcases hcase with rfl | rfl
    · refine ⟨S, -s, hScard.trans (Nat.le_succ m), hS2, hs', fun t ht => ?_⟩
      rcases lt_or_ge t d with htd | htd
      · rw [hS1 t htd.le]; have := h2 t ⟨ht.1, htd⟩; linarith
      · exact hSs t ⟨htd, ht.2⟩
    · have hdS : d ∉ S := fun hz => lt_irrefl d (hS d hz).1.1
      have hdb' : d < b := by
        refine lt_of_le_of_ne hdb fun e => ?_
        obtain ⟨t, ht⟩ := hA0
        have h5 : d ≤ t := csInf_le hbdd ht
        have h6 : t = d := le_antisymm (e ▸ ht.1.2) h5
        have := ht.2
        rw [h6, hfd, mul_zero] at this
        exact lt_irrefl _ this
      refine ⟨insert d S, -s', ?_, ?_, by rcases hs with rfl | rfl <;> simp, fun t ht => ?_⟩
      · rw [card_insert_of_notMem hdS]; omega
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact ⟨⟨hcd', hdb'⟩, hfd⟩
        · exact hS2 z hz
      · rcases le_or_gt t d with htd | htd
        · have : sgn (insert d S) t = 1 := by
            rw [sgn, filter_eq_empty_iff.2]
            · simp
            · intro z hz
              rcases mem_insert.1 hz with rfl | hz
              · exact not_lt.2 htd
              · exact not_lt.2 (htd.trans (hS z hz).1.1.le)
          rw [this]
          rcases htd.eq_or_lt with rfl | htd
          · rw [hfd, mul_zero]
          · have := h2 t ⟨ht.1, htd⟩; linarith
        · have : sgn (insert d S) t = -sgn S t := by
            rw [sgn, sgn, filter_insert, ite_eq_left htd,
              card_insert_of_notMem (by simp [hdS]), pow_succ]
            ring
          rw [this]
          have := hSs t ⟨htd.le, ht.2⟩
          linarith

/-! ### Bordered determinants -/

lemma lt_card_iff {q : ℕ} {z : Fin q → ℝ} (hz : StrictMono z) {t : ℝ} (i : Fin q) :
    (i : ℕ) < #{j | z j < t} ↔ z i < t := by
  constructor
  · intro h
    by_contra! hge
    have : ({j | z j < t} : Finset (Fin q)) ⊆ Finset.Iio i := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_Iio]
      exact hz.lt_iff_lt.1 (hj.2.trans_le hge)
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have : Finset.Iic i ⊆ ({j | z j < t} : Finset (Fin q)) := by
      intro j hj
      rw [mem_Iic] at hj
      rw [mem_filter]
      exact ⟨mem_univ _, (hz.monotone hj).trans_lt h⟩
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega

/-- The sign of a determinant whose first row and column are out of order: putting `t` and `s` in
their places among the `z_i` costs one factor `-1` for each `z_i` below them. -/
lemma STP.bordered_pos {A : Set ℝ} {K : ℝ → ℝ → ℝ} (h : STP A K) {q : ℕ} {z : Fin q → ℝ}
    (hz : StrictMono z) (hzA : ∀ i, z i ∈ A) {t s : ℝ} (ht : t ∈ A) (hs : s ∈ A)
    (htz : ∀ i, z i ≠ t) (hsz : ∀ i, z i ≠ s) :
    0 < (-1) ^ #{i | z i < t} * (-1) ^ #{i | z i < s} *
      (kmat K (Fin.cons t z : Fin (q + 1) → ℝ) (Fin.cons s z)).det := by
  have key : ∀ t : ℝ, (∀ i, z i ≠ t) → ∃ p : Fin (q + 1), (p : ℕ) = #{i | z i < t} ∧
      StrictMono (p.insertNth t z : Fin (q + 1) → ℝ) := by
    intro t ht
    have hp : #{i | z i < t} < q + 1 := Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
    refine ⟨⟨_, hp⟩, rfl, ?_⟩
    rw [Fin.strictMono_insertNth_iff]
    refine ⟨hz, fun i hi => (lt_card_iff hz i).1 (by simpa [Fin.lt_def] using hi), fun i hi => ?_⟩
    have : ¬ z i < t := fun h => by
      have h1 := (lt_card_iff hz i).2 h
      rw [Fin.le_def] at hi
      simp only [Fin.val_castSucc] at hi
      omega
    exact lt_of_le_of_ne (not_lt.1 this) (ht i).symm
  obtain ⟨p, hp, hpm⟩ := key t htz
  obtain ⟨p', hp', hpm'⟩ := key s hsz
  have hmem : ∀ (p : Fin (q + 1)) (t : ℝ), t ∈ A →
      ∀ i, (p.insertNth t z : Fin (q + 1) → ℝ) i ∈ A := by
    intro p t ht i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · simpa using ht
    · simpa using hzA j
  have h1 := h _ _ _ (hmem p t ht) (hmem p' s hs) hpm hpm'
  have e : kmat K (p.insertNth t z : Fin (q + 1) → ℝ) (p'.insertNth s z) =
      ((kmat K (Fin.cons t z : Fin (q + 1) → ℝ) (Fin.cons s z)).submatrix p.cycleRange id).submatrix
        id p'.cycleRange := by
    ext i j
    simp only [kmat, Matrix.of_apply, Matrix.submatrix_apply, id]
    rw [Fin.cons_apply_cycleRange, Fin.cons_apply_cycleRange]
  rw [e, Matrix.det_permute', Matrix.det_permute, Fin.sign_cycleRange, Fin.sign_cycleRange, hp,
    hp'] at h1
  push_cast at h1
  linarith

end EichlerKernel
