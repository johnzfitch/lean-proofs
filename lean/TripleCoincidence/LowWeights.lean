/-
"The Triple Coincidence at c = 26", Theorem 8.4 and Remark 8.3: the states of low weight in
`H_V^{F₄}`.

The weight of a type `λ` is `∑ (p + 1) λ_p`. For a weight `n ≤ 5` every type is of the form
`(p, q, …, q)`, so `states_of_type` lists the invariant states of every type. The weight spaces of
`H_V^{F₄}` have the dimensions 1, 0, 1, 2, 4, 6 for `n = 0, …, 5` (`graded_dims`).
-/
import TripleCoincidence.Covariants
import TripleCoincidence.Chiral

namespace TripleCoincidence

open MvPolynomial Matrix AlbertPairChannels

/-! ### Types of a given weight -/

/-- The weight of a type. -/
noncomputable def lw : (ℕ →₀ ℕ) →+ ℕ := Finsupp.weight fun m => m + 1

lemma lw_lev {ι : Type*} (s : ι × ℕ →₀ ℕ) : lw (Finsupp.weight lev s) = Finsupp.weight wt s := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => rw [_root_.map_add, _root_.map_add, _root_.map_add, hs, ht]
  | single a n =>
    rw [Finsupp.weight_single, Finsupp.weight_single, lev, lw, Finsupp.smul_single,
      Finsupp.weight_single, wt]
    simp

lemma type_eq {l : ℕ →₀ ℕ} {n : ℕ} (hl : lw l = n) (hn : n ≤ 5) :
    n = l 0 + 2 * l 1 + 3 * l 2 + 4 * l 3 + 5 * l 4 ∧ l = Finsupp.single 0 (l 0) +
      Finsupp.single 1 (l 1) + Finsupp.single 2 (l 2) + Finsupp.single 3 (l 3) +
        Finsupp.single 4 (l 4) := by
  have h1 : ∀ m, 5 ≤ m → l m = 0 := fun m hm => by
    by_contra h
    have h2 : (m + 1) • l m ≤ lw l := by
      rw [lw, Finsupp.weight_apply, Finsupp.sum]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => l i • (i + 1))
        (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h))
      rw [smul_eq_mul, smul_eq_mul, mul_comm]
    have h3 : 1 ≤ l m := Nat.one_le_iff_ne_zero.2 h
    rw [smul_eq_mul] at h2
    nlinarith
  have h2 : l = Finsupp.single 0 (l 0) + Finsupp.single 1 (l 1) + Finsupp.single 2 (l 2) +
      Finsupp.single 3 (l 3) + Finsupp.single 4 (l 4) := by
    refine Finsupp.ext fun m => ?_
    by_cases h5 : 5 ≤ m
    · rw [h1 m h5]
      have h6 : ∀ i, i < 5 → m ≠ i := fun i hi => by omega
      simp [h6]
    · have h6 : m < 5 := by omega
      interval_cases m <;> simp
  refine ⟨?_, h2⟩
  have h3 := congrArg lw h2
  simp only [_root_.map_add] at h3
  rw [hl] at h3
  simp only [lw, Finsupp.weight_single, smul_eq_mul] at h3
  omega

/-- The types of weight at most 5. -/
lemma types_of_weight {l : ℕ →₀ ℕ} {n : ℕ} (hl : lw l = n) :
    (n = 0 → l = 0) ∧ (n = 1 → l = Finsupp.single 0 1) ∧
    (n = 2 → l = Finsupp.single 1 1 ∨ l = Finsupp.single 0 2) ∧
    (n = 3 → l = Finsupp.single 2 1 ∨ l = Finsupp.single 1 1 + Finsupp.single 0 1 ∨
      l = Finsupp.single 0 3) ∧
    (n = 4 → l = Finsupp.single 3 1 ∨ l = Finsupp.single 2 1 + Finsupp.single 0 1 ∨
      l = Finsupp.single 1 2 ∨ l = Finsupp.single 1 1 + Finsupp.single 0 2 ∨
      l = Finsupp.single 0 4) ∧
    (n = 5 → l = Finsupp.single 4 1 ∨ l = Finsupp.single 3 1 + Finsupp.single 0 1 ∨
      l = Finsupp.single 2 1 + Finsupp.single 1 1 ∨ l = Finsupp.single 2 1 + Finsupp.single 0 2 ∨
      l = Finsupp.single 0 1 + Finsupp.single 1 2 ∨ l = Finsupp.single 1 1 + Finsupp.single 0 3 ∨
      l = Finsupp.single 0 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
    obtain ⟨h1, h2⟩ := type_eq hl (by norm_num) <;> clear hl <;> revert h1 h2 <;>
    generalize l 0 = a0 <;> generalize l 1 = a1 <;> generalize l 2 = a2 <;>
    generalize l 3 = a3 <;> generalize l 4 = a4 <;> intro h1 h2 <;>
    have b4 : a4 ≤ 1 := by omega
  all_goals
    have b3 : a3 ≤ 1 := by omega
    have b2 : a2 ≤ 1 := by omega
    have b1 : a1 ≤ 2 := by omega
    have b0 : a0 ≤ 5 := by omega
    interval_cases a4 <;> interval_cases a3 <;> try omega
  all_goals
    interval_cases a2 <;> interval_cases a1 <;> try omega
  all_goals
    interval_cases a0 <;> try omega
  all_goals
    rw [h2]; simp [add_comm]

/-! ### Components -/

variable {ι : Type*} [Fintype ι]

/-- The part of a state of a given type. -/
noncomputable def part {k : Type*} [Field k] (l : ℕ →₀ ℕ) : Fock ι k →ₗ[k] Fock ι k :=
  weightedHomogeneousComponent lev l

omit [Fintype ι] in
lemma part_type {k : Type*} [Field k] (l : ℕ →₀ ℕ) (v : Fock ι k) :
    IsWeightedHomogeneous lev (part l v) l :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

lemma rot_type (g : Matrix ι ι ℝ) {f : Fock ι ℝ} {l : ℕ →₀ ℕ}
    (hf : IsWeightedHomogeneous lev f l) : IsWeightedHomogeneous lev (rot g f) l := by
  classical
  rw [f.as_sum, _root_.map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [← hf (mem_support_iff.1 hs), Finsupp.weight_apply, rot, aeval_monomial, algebraMap_eq]
  refine IsWeightedHomogeneous.C_mul ?_ _
  refine IsWeightedHomogeneous.prod s.support _ (fun a => s a • lev a) fun a _ => ?_
  refine IsWeightedHomogeneous.pow ?_ _
  exact IsWeightedHomogeneous.sum _ _ _ fun j _ =>
    (weightedHomogeneousSubmodule ℝ lev _).smul_mem _ (isWeightedHomogeneous_X _ _ _)

omit [Fintype ι] in
lemma part_of_type {k : Type*} [Field k] {f : Fock ι k} {l l' : ℕ →₀ ℕ}
    (hf : IsWeightedHomogeneous lev f l) : part l' f = if l = l' then f else 0 := by
  split_ifs with h
  · subst h; exact hf.weightedHomogeneousComponent_same
  · exact hf.weightedHomogeneousComponent_ne _ (Ne.symm h)

omit [Fintype ι] in
/-- A state is the sum of its parts. -/
lemma sum_parts {v : Fock ι ℝ} (S : Finset (ℕ →₀ ℕ))
    (h : ∀ s, v.coeff s ≠ 0 → Finsupp.weight lev s ∈ S) : v = ∑ l ∈ S, part l v := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [MvPolynomial.coeff_sum]
  simp only [part, coeff_weightedHomogeneousComponent, Finset.sum_ite_eq]
  split_ifs with h1
  · rfl
  · by_contra h2; exact h1 (h s h2)

lemma part_fixed {S : Set (Matrix ι ι ℝ)} {v : Fock ι ℝ} (hv : v ∈ fixedBy S) (l : ℕ →₀ ℕ) :
    part l v ∈ fixedBy S := fun g hg => by
  classical
  set A := v.support.image (Finsupp.weight lev) with hA
  have h1 := sum_parts A fun s hs => Finset.mem_image_of_mem _ (mem_support_iff.2 hs)
  have h2 : ∀ l', part l (rot g (part l' v)) = if l' = l then rot g (part l v) else 0 :=
    fun l' => by
      rw [part_of_type (rot_type g (part_type l' v))]
      split_ifs with h
      · rw [h]
      · rfl
  have h3 : part l (rot g v) = rot g (part l v) := by
    conv_lhs => rw [h1, _root_.map_sum, _root_.map_sum]
    simp only [h2, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h4 : part l v = 0 := by
        conv_lhs => rw [h1, _root_.map_sum]
        refine Finset.sum_eq_zero fun l' hl' => ?_
        rw [part_of_type (part_type l' v), ite_eq_right]
        rintro rfl; exact h hl'
      rw [h4, _root_.map_zero]
  rw [← h3, hv g hg]

omit [Fintype ι] in
lemma mem_of_parts {v : Fock ι ℝ} {n : ℕ} (hw : IsWeightedHomogeneous wt v n)
    (U : Submodule ℝ (Fock ι ℝ)) (h : ∀ l, lw l = n → part l v ∈ U) : v ∈ U := by
  classical
  rw [sum_parts (v.support.image (Finsupp.weight lev)) fun s hs =>
    Finset.mem_image_of_mem _ (mem_support_iff.2 hs)]
  refine U.sum_mem fun l hl => h l ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hl
  rw [lw_lev]; exact hw (mem_support_iff.1 hs)

/-! ### The invariant states over the real numbers -/

section family

variable {k : Type*} [Field k] (d : ι → ι → ι → k)

/-- `x₁ · x₁`, a basis of the invariants of weight 2. -/
noncomputable def low2 : Fin 1 → Fock ι k := ![dot ι k 0 0]

/-- `x₂ · x₁`, `d(x₁, x₁, x₁)`, a basis of the invariants of weight 3. -/
noncomputable def low3 : Fin 2 → Fock ι k := ![dot ι k 1 0, cub d 0 0 0]

/-- `x₃ · x₁`, `x₂ · x₂`, `d(x₂, x₁, x₁)`, `(x₁ · x₁)²`, a basis of the invariants of weight 4. -/
noncomputable def low4 : Fin 4 → Fock ι k :=
  ![dot ι k 2 0, dot ι k 1 1, cub d 1 0 0, dot ι k 0 0 * dot ι k 0 0]

/-- `x₄ · x₁`, `x₃ · x₂`, `d(x₃, x₁, x₁)`, `d(x₁, x₂, x₂)`, `(x₁ · x₁) (x₂ · x₁)`,
`(x₁ · x₁) d(x₁, x₁, x₁)`, a basis of the invariants of weight 5. -/
noncomputable def low5 : Fin 6 → Fock ι k :=
  ![dot ι k 3 0, dot ι k 2 1, cub d 2 0 0, cub d 0 1 1, dot ι k 0 0 * dot ι k 1 0,
    dot ι k 0 0 * cub d 0 0 0]

end family

section real

variable [DecidableEq ι] (e : OrthonormalBasis ι ℝ V) {v : Fock ι ℝ} (hv : v ∈ fixedBy (grpF e))
include hv

omit hv in
lemma split_same (p m : ℕ) : (Finsupp.single p (m + 1) : ℕ →₀ ℕ) =
    Finsupp.single p 1 + Finsupp.single p m := by rw [← Finsupp.single_add, add_comm]

omit hv in
lemma split_zero (p : ℕ) : (Finsupp.single p 1 : ℕ →₀ ℕ) =
    Finsupp.single p 1 + Finsupp.single p 0 := by simp

/-- The parts of an invariant state by their types. -/
lemma parts_of_type (p q m : ℕ) :
    let u := part (Finsupp.single p 1 + Finsupp.single q m) v
    (m = 0 → u = 0) ∧ (m = 1 → ∃ c : ℝ, u = c • dot ι ℝ p q) ∧
    (m = 2 → ∃ c : ℝ, u = c • cub (dJ e) p q q) ∧
    (m = 3 → ∃ c : ℝ, u = c • (dot ι ℝ q q * dot ι ℝ p q)) ∧
    (m = 4 → ∃ c c' : ℝ, u = c • (cub (dJ e) q q q * dot ι ℝ p q) +
      c' • (dot ι ℝ q q * cub (dJ e) p q q)) :=
  states_of_type e (part_fixed hv _) (part_type _ v) rfl

omit hv [DecidableEq ι] [Fintype ι] in
lemma real_zero [Finite ι] (hw : IsWeightedHomogeneous wt v 0) : v = C (v.coeff 0) := by
  classical
  have := Fintype.ofFinite ι
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_C]
  split_ifs with h
  · rw [← h]
  by_contra h1
  have h2 := (types_of_weight ((lw_lev s).trans (hw h1))).1 rfl
  refine h (Finsupp.ext fun a => ?_).symm
  have h3 := DFunLike.congr_fun h2 a.2
  rw [weight_lev, Finsupp.zero_apply, Finset.sum_eq_zero_iff] at h3
  exact h3 a.1 (Finset.mem_univ _)

lemma real_one (hw : IsWeightedHomogeneous wt v 1) : v = 0 := by
  refine (Submodule.mem_bot ℝ).1 (mem_of_parts hw _ fun l hl => ?_)
  rw [(types_of_weight hl).2.1 rfl, split_zero, (parts_of_type e hv 0 0 0).1 rfl]
  exact Submodule.zero_mem _

lemma real_two (hw : IsWeightedHomogeneous wt v 2) : v ∈ Submodule.span ℝ (Set.range low2) := by
  have hm := fun i => Submodule.subset_span (R := ℝ)
    (Set.mem_range_self (f := low2 (ι := ι) (k := ℝ)) i)
  refine mem_of_parts hw _ fun l hl => ?_
  rcases (types_of_weight hl).2.2.1 rfl with rfl | rfl
  · rw [split_zero, (parts_of_type e hv 1 1 0).1 rfl]
    exact Submodule.zero_mem _
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 0 0 1).2.1 rfl
    rw [split_same, hc]; exact Submodule.smul_mem _ _ (hm 0)

lemma real_three (hw : IsWeightedHomogeneous wt v 3) :
    v ∈ Submodule.span ℝ (Set.range (low3 (dJ e))) := by
  have hm := fun i => Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := low3 (dJ e)) i)
  refine mem_of_parts hw _ fun l hl => ?_
  rcases (types_of_weight hl).2.2.2.1 rfl with rfl | rfl | rfl
  · rw [split_zero, (parts_of_type e hv 2 2 0).1 rfl]; exact Submodule.zero_mem _
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 1 0 1).2.1 rfl
    rw [hc]; exact Submodule.smul_mem _ _ (hm 0)
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 0 0 2).2.2.1 rfl
    rw [split_same, hc]; exact Submodule.smul_mem _ _ (hm 1)

lemma real_four (hw : IsWeightedHomogeneous wt v 4) :
    v ∈ Submodule.span ℝ (Set.range (low4 (dJ e))) := by
  have hm := fun i => Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := low4 (dJ e)) i)
  refine mem_of_parts hw _ fun l hl => ?_
  rcases (types_of_weight hl).2.2.2.2.1 rfl with rfl | rfl | rfl | rfl | rfl
  · rw [split_zero, (parts_of_type e hv 3 3 0).1 rfl]; exact Submodule.zero_mem _
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 2 0 1).2.1 rfl
    rw [hc]; exact Submodule.smul_mem _ _ (hm 0)
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 1 1 1).2.1 rfl
    rw [split_same, hc]; exact Submodule.smul_mem _ _ (hm 1)
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 1 0 2).2.2.1 rfl
    rw [hc]; exact Submodule.smul_mem _ _ (hm 2)
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 0 0 3).2.2.2.1 rfl
    rw [split_same, hc]; exact Submodule.smul_mem _ _ (hm 3)

lemma real_five (hw : IsWeightedHomogeneous wt v 5) :
    v ∈ Submodule.span ℝ (Set.range (low5 (dJ e))) := by
  have hm := fun i => Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := low5 (dJ e)) i)
  refine mem_of_parts hw _ fun l hl => ?_
  rcases (types_of_weight hl).2.2.2.2.2 rfl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [split_zero, (parts_of_type e hv 4 4 0).1 rfl]; exact Submodule.zero_mem _
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 3 0 1).2.1 rfl
    rw [hc]; exact Submodule.smul_mem _ _ (hm 0)
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 2 1 1).2.1 rfl
    rw [hc]; exact Submodule.smul_mem _ _ (hm 1)
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 2 0 2).2.2.1 rfl
    rw [hc]; exact Submodule.smul_mem _ _ (hm 2)
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 0 1 2).2.2.1 rfl
    rw [hc]; exact Submodule.smul_mem _ _ (hm 3)
  · obtain ⟨c, hc⟩ := (parts_of_type e hv 1 0 3).2.2.2.1 rfl
    rw [hc]; exact Submodule.smul_mem _ _ (hm 4)
  · obtain ⟨c, c', hc⟩ := (parts_of_type e hv 0 0 4).2.2.2.2 rfl
    rw [split_same, hc, mul_comm (cub _ _ _ _)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 5)) (Submodule.smul_mem _ _ (hm 5))

end real

/-! ### The invariant states over the complex numbers -/

variable [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

/-- The subspace of the states of weight `n` in `H_V^{F₄}`. -/
noncomputable def fixW (n : ℕ) : Submodule ℂ (Fock ι ℂ) :=
  fixF e ⊓ weightedHomogeneousSubmodule ℂ wt n

lemma exists_real {n : ℕ} {v : Fock ι ℂ} (hv : v ∈ fixW e n) : ∃ a b : Fock ι ℝ,
    v = cx a + Complex.I • cx b ∧ (a ∈ fixedBy (grpF e) ∧ IsWeightedHomogeneous wt a n) ∧
      b ∈ fixedBy (grpF e) ∧ IsWeightedHomogeneous wt b n := by
  obtain ⟨a, b, rfl⟩ := exists_re_im v
  obtain ⟨ha, hb⟩ := fixed_re_im.1 hv.1
  have h : ∀ s, (a.coeff s : ℂ) + Complex.I * b.coeff s ≠ 0 → Finsupp.weight wt s = n :=
    fun s hs => hv.2 (by simpa [cx, AddMonoidAlgebra.coeff_add, coeff_map] using hs)
  refine ⟨a, b, rfl, ⟨ha, fun s hs => h s fun h0 => hs ?_⟩, hb, fun s hs => h s fun h0 => hs ?_⟩
  · simpa using congrArg Complex.re h0
  · simpa using congrArg Complex.im h0

/-- From real to complex invariants. -/
lemma complex_span {m n : ℕ} {s : Fin m → Fock ι ℝ} (h : ∀ v ∈ fixedBy (grpF e),
    IsWeightedHomogeneous wt v n → v ∈ Submodule.span ℝ (Set.range s)) :
    fixW e n ≤ Submodule.span ℂ (Set.range fun i => cx (s i)) := by
  intro v hv
  obtain ⟨a, b, rfl, ⟨ha, ha'⟩, hb, hb'⟩ := exists_real e hv
  have key : ∀ a ∈ Submodule.span ℝ (Set.range s),
      cx a ∈ Submodule.span ℂ (Set.range fun i => cx (s i)) := fun a ha => by
    have h1 : Submodule.span ℝ (Set.range s) ≤
        realPart (Submodule.span ℂ (Set.range fun i => cx (s i))) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
    exact h1 ha
  exact Submodule.add_mem _ (key a (h a ha ha')) (Submodule.smul_mem _ _ (key b (h b hb hb')))

lemma cx_fixed {a : Fock ι ℝ} (ha : a ∈ fixedBy (grpF e)) : cx a ∈ fixF e := by
  have := fixed_re_im.2 ⟨ha, (fixedBy (grpF e)).zero_mem⟩
  rwa [_root_.map_zero, smul_zero, add_zero] at this

/-- A state whose values are invariant is fixed. -/
lemma fixed_of_eval {f : Fock ι ℝ} (h : ∀ (g : F4) (y : ℕ → V),
    eval (crd e fun p => F4.onV g (y p)) f = eval (crd e y) f) : f ∈ fixedBy (grpF e) := by
  rintro _ ⟨g, rfl⟩
  refine ext_crd e fun y => ?_
  obtain ⟨z, rfl⟩ : ∃ z : ℕ → V, y = fun p => F4.onV g (z p) :=
    ⟨fun p => F4.onV g⁻¹ (y p), funext fun p => (F4.onV_apply_inv g _).symm⟩
  rw [eval_rot_crd, h]

lemma dot_fixed (p q : ℕ) : dot ι ℝ p q ∈ fixedBy (grpF e) := fixed_of_eval e fun g y => by
  rw [eval_dot, eval_dot, LinearIsometryEquiv.inner_map_map]

lemma cub_fixed (p q r : ℕ) : cub (dJ e) p q r ∈ fixedBy (grpF e) := fixed_of_eval e fun g y => by
  rw [eval_cub, eval_cub, d_map]

lemma mul_fixed {a b : Fock ι ℝ} (ha : a ∈ fixedBy (grpF e)) (hb : b ∈ fixedBy (grpF e)) :
    a * b ∈ fixedBy (grpF e) := fun g hg => by rw [_root_.map_mul, ha g hg, hb g hg]

omit [Fintype ι] [DecidableEq ι] in
lemma cx_injective : Function.Injective (cx (ι := ι)) :=
  map_injective _ (algebraMap ℝ ℂ).injective

omit [DecidableEq ι] [Fintype ι] in
/-- States of different types are linearly independent. -/
lemma li_of_types {m : ℕ} {t : Fin m → Fock ι ℝ} (l : Fin m → ℕ →₀ ℕ)
    (hl : Function.Injective l) (ht : ∀ i, IsWeightedHomogeneous lev (t i) (l i))
    (h0 : ∀ i, t i ≠ 0) : LinearIndependent ℂ fun i => cx (t i) := by
  classical
  have ht' : ∀ i, IsWeightedHomogeneous lev (cx (t i)) (l i) := fun i s hs => ht i fun h => hs (by
    rw [cx, coeff_map, h, _root_.map_zero])
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have h1 := congrArg (part (l i)) hc
  rw [_root_.map_sum, _root_.map_zero] at h1
  simp only [_root_.map_smul, part_of_type (ht' _), hl.eq_iff, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  exact (smul_eq_zero.1 h1).resolve_right fun h => h0 i (cx_injective (h.trans (map_zero _).symm))

omit [Fintype ι] [DecidableEq ι] in
lemma cx_weight {f : Fock ι ℝ} {n : ℕ} (h : IsWeightedHomogeneous wt f n) :
    IsWeightedHomogeneous wt (cx f) n := fun s hs => h fun h1 => hs (by
  rw [cx, coeff_map, h1, _root_.map_zero])

lemma fixW_eq {m n : ℕ} {s : Fin m → Fock ι ℝ} (h : ∀ v ∈ fixedBy (grpF e),
    IsWeightedHomogeneous wt v n → v ∈ Submodule.span ℝ (Set.range s))
    (hf : ∀ i, s i ∈ fixedBy (grpF e)) (hw : ∀ i, IsWeightedHomogeneous wt (s i) n) :
    fixW e n = Submodule.span ℂ (Set.range fun i => cx (s i)) := by
  refine le_antisymm (complex_span e h) (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨cx_fixed e (hf i), cx_weight (hw i)⟩

section general

variable {k : Type*} [Field k] (d : ι → ι → ι → k)

omit [DecidableEq ι] in
lemma type_dot (p q : ℕ) : IsWeightedHomogeneous lev (dot ι k p q)
    (Finsupp.single p 1 + Finsupp.single q 1) :=
  IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
    (isWeightedHomogeneous_X k lev _).mul (isWeightedHomogeneous_X k lev _)

omit [DecidableEq ι] in
lemma type_cub (p q r : ℕ) : IsWeightedHomogeneous lev (cub d p q r)
    (Finsupp.single p 1 + (Finsupp.single q 1 + Finsupp.single r 1)) :=
  IsWeightedHomogeneous.sum _ _ _ fun _ _ => IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
    IsWeightedHomogeneous.sum _ _ _ fun _ _ => (weightedHomogeneousSubmodule k lev _).smul_mem _
      ((isWeightedHomogeneous_X k lev _).mul
        ((isWeightedHomogeneous_X k lev _).mul (isWeightedHomogeneous_X k lev _)))

omit [DecidableEq ι] [Fintype ι] in
lemma weight_of_type {f : Fock ι k} {l : ℕ →₀ ℕ} {n : ℕ} (hf : IsWeightedHomogeneous lev f l)
    (h : lw l = n) : IsWeightedHomogeneous wt f n := fun s hs => by
  rw [← lw_lev, hf hs, h]

end general

/-- A traceless element of norm different from zero. -/
lemma exists_nrm_ne : ∃ y : V, inner ℝ y y ≠ 0 ∧ dForm y y y ≠ 0 := by
  have h : ∑ i, (![1, 1, -2] : Fin 3 → ℝ) i = 0 := by simp [Fin.sum_univ_three]; norm_num
  have h1 : dForm (diagV ![1, 1, -2]) (diagV ![1, 1, -2]) (diagV ![1, 1, -2]) ≠ 0 := by
    rw [TripleCoincidence.d_self, nrm_diagV h]; simp
  refine ⟨_, fun h2 => h1 ?_, h1⟩
  rw [inner_self_eq_zero.1 h2, _root_.map_zero]

/-- The types of the states in `low4`. -/
noncomputable def ty4 : Fin 4 → ℕ →₀ ℕ :=
  ![Finsupp.single 2 1 + Finsupp.single 0 1, Finsupp.single 1 1 + Finsupp.single 1 1,
    Finsupp.single 1 1 + (Finsupp.single 0 1 + Finsupp.single 0 1),
    Finsupp.single 0 1 + Finsupp.single 0 1 + (Finsupp.single 0 1 + Finsupp.single 0 1)]

/-- The types of the states in `low5`. -/
noncomputable def ty5 : Fin 6 → ℕ →₀ ℕ :=
  ![Finsupp.single 3 1 + Finsupp.single 0 1, Finsupp.single 2 1 + Finsupp.single 1 1,
    Finsupp.single 2 1 + (Finsupp.single 0 1 + Finsupp.single 0 1),
    Finsupp.single 0 1 + (Finsupp.single 1 1 + Finsupp.single 1 1),
    Finsupp.single 0 1 + Finsupp.single 0 1 + (Finsupp.single 1 1 + Finsupp.single 0 1),
    Finsupp.single 0 1 + Finsupp.single 0 1 +
      (Finsupp.single 0 1 + (Finsupp.single 0 1 + Finsupp.single 0 1))]

/-- A family of invariant states with different types of weight `n` that spans the invariants of
weight `n` is a basis of them. -/
lemma finrank_fixW {m n : ℕ} {s : Fin m → Fock ι ℝ} (h : ∀ v ∈ fixedBy (grpF e),
    IsWeightedHomogeneous wt v n → v ∈ Submodule.span ℝ (Set.range s))
    (hf : ∀ i, s i ∈ fixedBy (grpF e)) (l : Fin m → ℕ →₀ ℕ) (hl : Function.Injective l)
    (ht : ∀ i, IsWeightedHomogeneous lev (s i) (l i)) (hn : ∀ i, lw (l i) = n)
    (h0 : ∀ i, s i ≠ 0) : Module.finrank ℂ (fixW e n) = m := by
  rw [fixW_eq e h hf fun i => weight_of_type (ht i) (hn i),
    finrank_span_eq_card (li_of_types l hl ht h0), Fintype.card_fin]

/-- **Remark 8.3**: the dimensions of the spaces of `H_V^{F₄}` of weight 0 to 5 are
1, 0, 1, 2, 4, 6. -/
theorem graded_dims : Module.finrank ℂ (fixW e 0) = 1 ∧ Module.finrank ℂ (fixW e 1) = 0 ∧
    Module.finrank ℂ (fixW e 2) = 1 ∧ Module.finrank ℂ (fixW e 3) = 2 ∧
    Module.finrank ℂ (fixW e 4) = 4 ∧ Module.finrank ℂ (fixW e 5) = 6 := by
  obtain ⟨y, hy, hy'⟩ := exists_nrm_ne
  have n0 : ∀ f : Fock ι ℝ, eval (crd e fun _ => y) f ≠ 0 → f ≠ 0 := fun f h h' =>
    h (by rw [h', _root_.map_zero])
  have nd : ∀ p q, eval (crd e fun _ => y) (dot ι ℝ p q) ≠ 0 := fun p q => by rwa [eval_dot]
  have nc : ∀ p q r, eval (crd e fun _ => y) (cub (dJ e) p q r) ≠ 0 := fun p q r => by
    rwa [eval_cub]
  have fd := dot_fixed e
  have fc := cub_fixed e
  have w1 : ∀ p, lw (Finsupp.single p 1) = p + 1 := fun p => by
    rw [lw, Finsupp.weight_single, one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine finrank_fixW e (s := ![1]) (fun v hv hw => ?_) (fun i => ?_) ![0] ?_ (fun i => ?_)
      (fun i => ?_) fun i => ?_
    · rw [real_zero hw, show (C (v.coeff 0) : Fock ι ℝ) = v.coeff 0 • 1 by
        rw [smul_eq_C_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · fin_cases i; exact fixed_of_eval e fun g y => by simp
    · exact Function.injective_of_subsingleton _
    · fin_cases i; exact isWeightedHomogeneous_one ℝ lev
    · fin_cases i; exact _root_.map_zero lw
    · fin_cases i; exact one_ne_zero
  · refine finrank_fixW e (s := ![]) (fun v hv hw => ?_) (fun i => i.elim0) ![] ?_
      (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
    · rw [real_one e hv hw]; exact Submodule.zero_mem _
    · exact Function.injective_of_subsingleton _
  · refine finrank_fixW e (fun v hv hw => real_two e hv hw) (fun i => ?_)
      ![Finsupp.single 0 1 + Finsupp.single 0 1] ?_ (fun i => ?_) (fun i => ?_) fun i => ?_
    · fin_cases i; exact fd 0 0
    · exact Function.injective_of_subsingleton _
    · fin_cases i; exact type_dot 0 0
    · fin_cases i; simp [w1]
    · fin_cases i; exact n0 _ (nd 0 0)
  · refine finrank_fixW e (fun v hv hw => real_three e hv hw) (fun i => ?_)
      ![Finsupp.single 1 1 + Finsupp.single 0 1,
        Finsupp.single 0 1 + (Finsupp.single 0 1 + Finsupp.single 0 1)] ?_ (fun i => ?_)
      (fun i => ?_) fun i => ?_
    · fin_cases i; exacts [fd 1 0, fc 0 0 0]
    · intro i j h
      have h0 := DFunLike.congr_fun h 0
      revert h0
      fin_cases i <;> fin_cases j <;> simp
    · fin_cases i; exacts [type_dot 1 0, type_cub _ 0 0 0]
    · fin_cases i <;> simp [w1]
    · fin_cases i; exacts [n0 _ (nd 1 0), n0 _ (nc 0 0 0)]
  · refine finrank_fixW e (fun v hv hw => real_four e hv hw) (fun i => ?_) ty4 ?_ (fun i => ?_)
      (fun i => ?_) fun i => ?_
    · fin_cases i; exacts [fd 2 0, fd 1 1, fc 1 0 0, mul_fixed e (fd 0 0) (fd 0 0)]
    · intro i j h
      have h0 := DFunLike.congr_fun h 0
      revert h0
      fin_cases i <;> fin_cases j <;> simp [ty4]
    · fin_cases i
      exacts [type_dot 2 0, type_dot 1 1, type_cub _ 1 0 0, (type_dot 0 0).mul (type_dot 0 0)]
    · fin_cases i <;> simp [w1, ty4]
    · fin_cases i
      exacts [n0 _ (nd 2 0), n0 _ (nd 1 1), n0 _ (nc 1 0 0),
        mul_ne_zero (n0 _ (nd 0 0)) (n0 _ (nd 0 0))]
  · refine finrank_fixW e (fun v hv hw => real_five e hv hw) (fun i => ?_) ty5 ?_ (fun i => ?_)
      (fun i => ?_) fun i => ?_
    · fin_cases i
      exacts [fd 3 0, fd 2 1, fc 2 0 0, fc 0 1 1, mul_fixed e (fd 0 0) (fd 1 0),
        mul_fixed e (fd 0 0) (fc 0 0 0)]
    · intro i j h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      revert h0 h1
      fin_cases i <;> fin_cases j <;> simp [ty5]
    · fin_cases i
      exacts [type_dot 3 0, type_dot 2 1, type_cub _ 2 0 0, type_cub _ 0 1 1,
        (type_dot 0 0).mul (type_dot 1 0), (type_dot 0 0).mul (type_cub _ 0 0 0)]
    · fin_cases i <;> simp [w1, ty5]
    · fin_cases i
      exacts [n0 _ (nd 3 0), n0 _ (nd 2 1), n0 _ (nc 2 0 0), n0 _ (nc 0 1 1),
        mul_ne_zero (n0 _ (nd 0 0)) (n0 _ (nd 1 0)), mul_ne_zero (n0 _ (nd 0 0)) (n0 _ (nc 0 0 0))]

end TripleCoincidence
