/-
The root count behind Lemma 11.1 of "Eiconal Algebras in Dimension Twenty-Six", the equality case: a
`RootSet` of rank 4 with 48 roots has the coordinates of the root system `F₄`, which are, up to a
factor 2, the vectors `±e_i`, `±e_i ± e_j` and `½(±e₁ ± e₂ ± e₃ ± e₄)`.

By the count there are 24 roots of each length. Let `e` be a root of squared length 1. The second
moments show that 6 roots of squared length 1 are orthogonal to `e`, and that 6 roots `α` of squared
length 2 have `⟪α,e⟫ = 1`. The map `α ↦ α - e` sends the second set into the first one, so it is
onto. If `b` and `b'` are orthogonal to `e` and of squared length 1, then `e + b` and `e + b'` are
therefore roots of squared length 2, so that `1 + ⟪b,b'⟫` is an integer, and `b` and `b'` are equal,
opposite or orthogonal. This gives four orthogonal roots of squared length 1, and the coordinates of
all roots in this frame are `0`, `±½` or `±1`.
-/
import F4Rigidity.RootCount

namespace F4Rigidity

open Finset
open scoped RealInnerProductSpace

/-- The 48 roots of `F₄`, multiplied by 2: the vectors `±e_i` and `±e_i ± e_j` (`i ≠ j`), and
`½(±e₁ ± e₂ ± e₃ ± e₄)`. -/
def IsF4Root (v : Fin 4 → ℤ) : Prop :=
  ((∀ i, 2 ∣ v i) ∧ (∑ i, v i ^ 2 = 4 ∨ ∑ i, v i ^ 2 = 8)) ∨ ∀ i, v i = 1 ∨ v i = -1

instance : DecidablePred IsF4Root := fun v => by unfold IsF4Root; infer_instance

/-- The set of the 48 vectors. -/
def f4Roots : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ => Icc (-2) 2).filter IsF4Root

lemma card_f4Roots : f4Roots.card = 48 := by decide +kernel

private lemma sq_le_sum (v : Fin 4 → ℤ) (i : Fin 4) : v i ^ 2 ≤ ∑ i, v i ^ 2 :=
  single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma mem_f4Roots {v : Fin 4 → ℤ} : v ∈ f4Roots ↔ IsF4Root v := by
  rw [f4Roots, mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  intro h i
  rw [mem_Icc]
  rcases h with ⟨h, h'⟩ | h
  · have h1 := sq_le_sum v i
    have h2 : v i ^ 2 ≤ 8 := by omega
    obtain ⟨m, hm⟩ := h i
    rw [hm] at h2 ⊢
    constructor <;> nlinarith
  · rcases h i with h | h <;> rw [h] <;> decide

private lemma sum_four : ∀ v ∈ Fintype.piFinset fun _ : Fin 4 => Icc (-2 : ℤ) 2,
    ∑ i, v i ^ 2 = 4 → IsF4Root v := by decide +kernel

lemma isF4Root_of_sum {v : Fin 4 → ℤ} (h : ∑ i, v i ^ 2 = 4) : IsF4Root v := by
  refine sum_four v (Fintype.mem_piFinset.2 fun i => ?_) h
  have h1 := sq_le_sum v i
  rw [h] at h1
  rw [mem_Icc]
  constructor <;> nlinarith

namespace RootSet

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : RootSet ι E)

lemma n_neg_right (i j : ι) : R.n i (R.neg j) = -R.n i j := by
  have h := R.n_mul i (R.neg j)
  rw [x_neg, inner_neg_right, inner_neg_left, inner_neg_right, _root_.neg_neg, mul_neg,
    ← R.n_mul i j, ← neg_mul] at h
  exact_mod_cast mul_right_cancel₀ (R.norm_pos j).ne' h

variable [Fintype ι] [FiniteDimensional ℝ E]

/-- Six roots of squared length 1 are orthogonal to a given root of squared length 1, and any two of
them are equal, opposite or orthogonal. -/
lemma orthogonal_short (h4 : Module.finrank ℝ E = 4) (hL : (R.ofNorm 2).card = 24)
    (hS : (R.ofNorm 1).card = 24) {j : ι} (hj : ⟪R.x j, R.x j⟫ = 1) :
    ((R.ofNorm 1).filter fun i => R.n i j = 0).card = 6 ∧
      ∀ b ∈ (R.ofNorm 1).filter fun i => R.n i j = 0,
        ∀ b' ∈ (R.ofNorm 1).filter fun i => R.n i j = 0,
          b' = b ∨ b' = R.neg b ∨ ⟪R.x b, R.x b'⟫ = 0 := by
  classical
  obtain ⟨cL, hcL⟩ := R.exists_moment 2
  obtain ⟨cS, hcS⟩ := R.exists_moment 1
  have hL' := R.moment_const hcL
  have hS' := R.moment_const hcS
  rw [h4, hL] at hL'
  rw [h4, hS] at hS'
  have eL : cL = 12 := by push_cast at hL'; linarith
  have eS : cS = 6 := by push_cast at hS'; linarith
  subst eL eS
  set O := (R.ofNorm 1).filter fun i => R.n i j = 0 with hO
  -- the six orthogonal roots
  have cO : O.card = 6 := by
    have h := hcS (R.x j) (R.x j)
    have h1 := R.sum_even (c := 1) hj.ge (fun z => ((z : ℝ) / 2) ^ 2) (by simp)
      (fun z => by push_cast; ring)
    have h2 := R.sum_even (c := 1) hj.ge (fun z => if z = 0 then 0 else 1) (by simp) (by simp)
    have h3 : R.cnt 1 j 2 = 1 := by rw [← hj]; exact R.cnt_two_self
    rw [moment, hj, sum_congr rfl fun i _ => by rw [R.inner_eq' hj, ← sq], h1, h3] at h
    push_cast at h
    have h4 : (R.cnt 1 j 1 : ℝ) = 8 := by linarith
    rw [h3, h4] at h2
    have h5 : (R.ofNorm 1).card = O.card + ((R.ofNorm 1).filter fun i => ¬ R.n i j = 0).card :=
      (card_filter_add_card_filter_not _).symm
    have h6 : (((R.ofNorm 1).filter fun i => ¬ R.n i j = 0).card : ℝ) = 18 := by
      rw [card_filter]
      push_cast
      simp only [ite_not]
      rw [h2]
      norm_num
    have h7 : ((R.ofNorm 1).filter fun i => ¬ R.n i j = 0).card = 18 := by exact_mod_cast h6
    omega
  refine ⟨cO, ?_⟩
  -- the six long roots with product 1
  set A := (R.ofNorm 2).filter fun a => R.n j a = 1 with hA
  have hin : ∀ a ∈ R.ofNorm 2, ⟪R.x a, R.x j⟫ = R.n j a := fun a ha => by
    rw [real_inner_comm]; exact R.inner_eq (R.mem_ofNorm.1 ha)
  have hle : ∀ a ∈ R.ofNorm 2, R.n j a = 0 ∨ R.n j a = 1 ∨ R.n j a = -1 := fun a ha => by
    rw [mem_ofNorm] at ha
    have h1 := R.n_sq_le (i := j) (j := a) (by rw [hj, ha]; norm_num)
    have h2 : R.n j a ≠ 2 := fun h => by
      have := R.eq_of_n (i := j) (j := a) (by rw [hj, ha]; norm_num) h
      rw [← this, hj] at ha
      norm_num at ha
    have h3 : R.n j a ≠ -2 := fun h => by
      have := R.eq_of_n (i := j) (j := R.neg a) (by rw [hj, neg, norm_s, ha]; norm_num)
        (by rw [n_neg_right, h]; rfl)
      rw [this, neg, norm_s, ha] at hj
      norm_num at hj
    have h4 : -2 ≤ R.n j a := by nlinarith
    have h5 : R.n j a ≤ 2 := by nlinarith
    omega
  have cA : A.card = 6 := by
    have h := hcL (R.x j) (R.x j)
    have h1 : ((R.ofNorm 2).filter fun a => R.n j a = -1).card = A.card := by
      refine card_bij' (fun i _ => R.neg i) (fun i _ => R.neg i) ?_ ?_ (fun i _ => R.neg_neg i)
        fun i _ => R.neg_neg i <;>
      · intro i hi
        rw [mem_filter] at hi ⊢
        exact ⟨R.neg_mem hi.1, by rw [n_neg_right]; omega⟩
    have h2 : ∀ a ∈ R.ofNorm 2, ⟪R.x a, R.x j⟫ * ⟪R.x a, R.x j⟫ =
        (if R.n j a = 1 then 1 else 0) + if R.n j a = -1 then 1 else 0 := fun a ha => by
      rw [hin a ha]
      rcases hle a ha with h | h | h <;> rw [h] <;> norm_num
    rw [moment, hj, sum_congr rfl h2, sum_add_distrib, sum_boole, sum_boole, h1] at h
    have h3 : (A.card : ℝ) = 6 := by linarith
    exact_mod_cast h3
  have hg : ∀ a ∈ A, R.x (R.neg (R.s a j)) = R.x a - R.x j := fun a ha => by
    rw [x_neg, x_s, (mem_filter.1 ha).2]; push_cast; module
  have himg : A.image (fun a => R.neg (R.s a j)) = O := by
    refine eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      have ha' := mem_filter.1 ha
      refine mem_filter.2 ⟨R.neg_mem (R.s_mem a (R.mem_ofNorm.2 hj)), ?_⟩
      have h1 := R.n_mul (R.neg (R.s a j)) j
      rw [hg a ha, inner_sub_left, hj, hin a ha'.1, ha'.2] at h1
      push_cast at h1
      have h2 : (R.n (R.neg (R.s a j)) j : ℝ) = 0 := by linarith
      exact_mod_cast h2
    · rw [card_image_of_injOn, cO, cA]
      intro a ha a' ha' h
      have h1 := congrArg R.x h
      simp only [hg a ha, hg a' ha'] at h1
      exact R.inj (sub_left_injective h1)
  intro b hb b' hb'
  have hb1 := mem_filter.1 hb
  have hb2 := mem_filter.1 hb'
  rw [← himg] at hb hb'
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
  obtain ⟨a', ha', rfl⟩ := mem_image.1 hb'
  set b := R.neg (R.s a j) with hbdef
  set b' := R.neg (R.s a' j) with hbdef'
  have nb := R.mem_ofNorm.1 hb1.1
  have nb' := R.mem_ofNorm.1 hb2.1
  have ob : ⟪R.x b, R.x j⟫ = 0 := by rw [R.inner_eq' hj, hb1.2]; simp
  have ob' : ⟪R.x j, R.x b'⟫ = 0 := by rw [real_inner_comm, R.inner_eq' hj, hb2.2]; simp
  have xa : R.x a = R.x b + R.x j := by rw [hbdef, hg a ha]; module
  have xa' : R.x a' = R.x b' + R.x j := by rw [hbdef', hg a' ha']; module
  have h1 : ⟪R.x a, R.x a'⟫ = R.n a a' := R.inner_eq (R.mem_ofNorm.1 (mem_filter.1 ha').1)
  rw [xa, xa', inner_add_left, inner_add_right, inner_add_right, ob, ob', hj,
    R.inner_eq' nb'] at h1
  have h2 : R.n b b' = 2 * (R.n a a' - 1) := by
    have : (R.n b b' : ℝ) = 2 * (R.n a a' - 1) := by linarith
    exact_mod_cast this
  have h3 := R.n_sq_le (i := b) (j := b') (nb.trans nb'.symm).le
  have h4 : -2 ≤ R.n b b' := by nlinarith
  have h5 : R.n b b' ≤ 2 := by nlinarith
  obtain h6 | h6 | h6 : R.n b b' = 2 ∨ R.n b b' = -2 ∨ R.n b b' = 0 := by omega
  · exact Or.inl (R.eq_of_n (nb.trans nb'.symm).le h6).symm
  · refine Or.inr (Or.inl (R.eq_of_n (i := b') (j := R.neg b) ?_ ?_))
    · rw [neg, norm_s, nb, nb']
    · have h7 := R.n_mul b' (R.neg b)
      rw [x_neg, inner_neg_right, inner_neg_left, inner_neg_right, _root_.neg_neg, nb,
        real_inner_comm, R.inner_eq' nb', h6] at h7
      push_cast at h7
      have : (R.n b' (R.neg b) : ℝ) = 2 := by linarith
      exact_mod_cast this
  · exact Or.inr (Or.inr (by rw [R.inner_eq' nb', h6]; simp))

/-- Four orthogonal roots of squared length 1. -/
lemma exists_frame (h4 : Module.finrank ℝ E = 4) (hL : (R.ofNorm 2).card = 24)
    (hS : (R.ofNorm 1).card = 24) : ∃ f : Fin 4 → ι, (∀ i, ⟪R.x (f i), R.x (f i)⟫ = 1) ∧
      ∀ i j, i ≠ j → ⟪R.x (f i), R.x (f j)⟫ = 0 := by
  classical
  obtain ⟨j, hj⟩ : (R.ofNorm 1).Nonempty := card_pos.1 (by omega)
  rw [mem_ofNorm] at hj
  obtain ⟨cO, hO⟩ := R.orthogonal_short h4 hL hS hj
  set O := (R.ofNorm 1).filter fun i => R.n i j = 0
  have hO1 : ∀ b ∈ O, ⟪R.x b, R.x b⟫ = 1 ∧ ⟪R.x j, R.x b⟫ = 0 := fun b hb => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hb
    exact ⟨R.mem_ofNorm.1 h1, by rw [real_inner_comm, R.inner_eq' hj, h2]; simp⟩
  obtain ⟨b, hb, -⟩ := exists_mem_notMem_of_card_lt_card (s := (∅ : Finset ι)) (t := O)
    (by rw [cO]; simp)
  obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card (s := {b, R.neg b}) (t := O)
    (by rw [cO]; exact card_le_two.trans_lt (by norm_num))
  obtain ⟨d, hd, hd'⟩ := exists_mem_notMem_of_card_lt_card (s := {b, R.neg b, c, R.neg c}) (t := O)
    (by rw [cO]; exact card_le_four.trans_lt (by norm_num))
  simp only [mem_insert, mem_singleton, not_or] at hc' hd'
  have h1 : ⟪R.x b, R.x c⟫ = 0 := ((hO b hb c hc).resolve_left hc'.1).resolve_left hc'.2
  have h2 : ⟪R.x b, R.x d⟫ = 0 := ((hO b hb d hd).resolve_left hd'.1).resolve_left hd'.2.1
  have h3 : ⟪R.x c, R.x d⟫ = 0 := ((hO c hc d hd).resolve_left hd'.2.2.1).resolve_left hd'.2.2.2
  refine ⟨![j, b, c, d], fun i => ?_, fun i i' hi => ?_⟩
  · fin_cases i
    exacts [hj, (hO1 b hb).1, (hO1 c hc).1, (hO1 d hd).1]
  · have key : ∀ i i' : Fin 4, i < i' →
        ⟪R.x (![j, b, c, d] i), R.x (![j, b, c, d] i')⟫ = 0 := by
      intro i i' h
      fin_cases i <;> fin_cases i' <;> try exact absurd h (by decide)
      exacts [(hO1 b hb).2, (hO1 c hc).2, (hO1 d hd).2, h1, h2, h3]
    rcases lt_or_gt_of_ne hi with h | h
    · exact key i i' h
    · rw [real_inner_comm]; exact key i' i h

end RootSet

/-- The equality case of the root count: an irreducible root system, not of type `G₂`, for which the
rank and the number of roots add up to 52 has the coordinates of `F₄`. The integer vectors `X i` are
twice the coordinate vectors of the roots, and `n i j = 2 X_i · X_j / X_j · X_j`. -/
theorem RootSet.exists_coordinates {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : RootSet ι E) [Fintype ι] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E + Fintype.card ι = 52) :
    ∃ X : ι → Fin 4 → ℤ, Function.Injective X ∧ Set.range X = {v | IsF4Root v} ∧
      ∀ i j, R.n i j * ∑ k, X j k ^ 2 = 2 * ∑ k, X i k * X j k := by
  classical
  obtain ⟨h4, hL, hS, -⟩ := R.count (by omega) (by omega)
  obtain ⟨f, hf1, hf2⟩ := R.exists_frame h4 hL hS
  have hon : Orthonormal ℝ fun i => R.x (f i) := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with hij
    · rw [hij, hf1]
    · exact hf2 i j hij
  let b : OrthonormalBasis (Fin 4) ℝ E := OrthonormalBasis.mk hon (by
    have h1 := hon.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [h4]; simp)
    rw [h1])
  have hb : ∀ i, b i = R.x (f i) := fun i => by simp [b]
  have hin : ∀ i j, ⟪R.x i, R.x j⟫ = (∑ k, (R.n i (f k) : ℝ) * R.n j (f k)) / 4 := fun i j => by
    rw [← b.sum_inner_mul_inner, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [hb, real_inner_comm (R.x j), R.inner_eq' (hf1 k), R.inner_eq' (hf1 k)]
    ring
  have hmem : ∀ i, IsF4Root fun k => R.n i (f k) := fun i => by
    have h1 := hin i i
    rcases R.norm_eq i with h2 | h2
    · refine isF4Root_of_sum ?_
      rw [h2] at h1
      have h3 : ∑ k, (R.n i (f k) : ℝ) ^ 2 = 4 := by
        simp only [sq]; linarith
      exact_mod_cast h3
    · refine Or.inl ⟨fun k => ⟨R.n (f k) i, ?_⟩, Or.inr ?_⟩
      · have h3 := R.inner_eq' (i := i) (hf1 k)
        rw [real_inner_comm, R.inner_eq h2] at h3
        have h4 : (R.n i (f k) : ℝ) = 2 * R.n (f k) i := by linarith
        exact_mod_cast h4
      · rw [h2] at h1
        have h3 : ∑ k, (R.n i (f k) : ℝ) ^ 2 = 8 := by
          simp only [sq]; linarith
        exact_mod_cast h3
  have hinj : Function.Injective fun i k => R.n i (f k) := fun i j hij => by
    have h1 : ∀ k, R.n i (f k) = R.n j (f k) := fun k => congrFun hij k
    refine R.inj (b.repr.injective ?_)
    ext k
    rw [b.repr_apply_apply, b.repr_apply_apply, hb, real_inner_comm, R.inner_eq' (hf1 k),
      real_inner_comm (R.x j), R.inner_eq' (hf1 k), h1]
  refine ⟨fun i k => R.n i (f k), hinj, ?_, fun i j => ?_⟩
  · have h1 : univ.image (fun i k => R.n i (f k)) = f4Roots := by
      refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        exact mem_f4Roots.2 (hmem i)
      · rw [card_image_of_injective _ hinj, card_f4Roots, card_univ]
        omega
    ext v
    rw [Set.mem_range, Set.mem_ofPred_eq, ← mem_f4Roots, ← h1, mem_image]
    simp
  · have h1 := R.n_mul i j
    rw [hin, hin] at h1
    have h2 : (R.n i j : ℝ) * ∑ k, (R.n j (f k) : ℝ) ^ 2 =
        2 * ∑ k, (R.n i (f k) : ℝ) * R.n j (f k) := by
      simp only [sq]; linarith
    exact_mod_cast h2

end F4Rigidity
