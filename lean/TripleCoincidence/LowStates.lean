/-
"The Triple Coincidence at c = 26", Theorem 8.4 and Remark 8.3: the states of weight at most 4 in
`H_V^{F₄}`.

`low_weights` gives the spaces of weight 0 to 3: they are spanned by `1`, by nothing, by `T`, and by
`∂T`, `W_d`. A set of states generates a vertex algebra strongly if the products
`u_(-1) (u'_(-1) (… 1))` of the derivatives `u, u', …` of these states span it (`strongSpan`). In
weight 4 the strong span of `T` and `W_d` is contained in the span of `T_(-1) T`, `∂²T` and `∂W_d`
(`strong_weight_four`), and this span does not contain `x₁ · x₃` (`not_strongly_generated`).
-/
import TripleCoincidence.LowWeights

namespace TripleCoincidence

open MvPolynomial Matrix AlbertPairChannels

/-! ### The translation operator on the quadratic and cubic states -/

section trans

variable {ι k : Type*} [Field k] [Fintype ι]

omit [Fintype ι] in
lemma trans_X (i : ι) (p : ℕ) : trans ι k (X (i, p)) = ((p : k) + 1) • X (i, p + 1) := by
  rw [trans, mkDerivation_X]

lemma dot_comm' (p q : ℕ) : dot ι k p q = dot ι k q p :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma trans_dot (p q : ℕ) : trans ι k (dot ι k p q) =
    ((p : k) + 1) • dot ι k (p + 1) q + ((q : k) + 1) • dot ι k p (q + 1) := by
  rw [dot, _root_.map_sum, dot, dot, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, trans_X, trans_X, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm,
    mul_comm (X (i, q)), add_comm]

lemma trans_T [CharZero k] : trans ι k (stateT ι k) = dot ι k 1 0 := by
  rw [stateT, Derivation.map_smul, trans_dot, dot_comm' 0 (0 + 1)]
  simp only [Nat.cast_zero, zero_add, one_smul, ← two_smul k, smul_smul]
  rw [inv_mul_cancel₀ two_ne_zero, one_smul]

lemma trans_trans_T [CharZero k] : trans ι k (trans ι k (stateT ι k)) =
    (2 : k) • dot ι k 2 0 + dot ι k 1 1 := by
  rw [trans_T, trans_dot]
  norm_num

lemma trans_cubic [CharZero k] {d : ι → ι → ι → k} (h1 : ∀ i j l, d i j l = d j i l)
    (h2 : ∀ i j l, d i j l = d i l j) : trans ι k (cubicState d) = (2⁻¹ : k) • cub d 1 0 0 := by
  have s1 := sum_sym h1 h2 fun i j l => (X (i, 1) * (X (j, 0) * X (l, 0)) : Fock ι k)
  have e : trans ι k (cub d 0 0 0) = (3 : k) • cub d 1 0 0 := by
    have h3 : ∀ i j l, trans ι k (d i j l • (X (i, 0) * (X (j, 0) * X (l, 0)))) =
        d i j l • (X (i, 1) * (X (j, 0) * X (l, 0))) +
          (d i j l • (X (j, 1) * (X (i, 0) * X (l, 0))) +
            d i j l • (X (l, 1) * (X (i, 0) * X (j, 0)))) := fun i j l => by
      rw [Derivation.map_smul, Derivation.leibniz, Derivation.leibniz, trans_X, trans_X, trans_X]
      simp only [Nat.cast_zero, zero_add, one_smul, smul_eq_mul, ← smul_add]
      congr 1; ring
    simp only [cub, _root_.map_sum, h3, Finset.sum_add_distrib]
    rw [s1.1, s1.2]
    module
  rw [cubicState_eq, Derivation.map_smul, e, smul_smul]
  norm_num

/-- `T_(2) ∂T = 4 T`, so `∂T` is not primary. -/
lemma T_two_trans_T [CharZero k] :
    nprod 2 (stateT ι k) (trans ι k (stateT ι k)) = (4 : k) • stateT ι k := by
  classical
  have hM : ∀ i m, 2 ≤ m → pderiv (i, m) (dot ι k 1 0) = 0 := fun i m hm => by
    rw [dot, _root_.map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Derivation.leibniz, pderiv_X_ite, pderiv_X_ite, ite_eq_right (by omega),
      ite_eq_right (by omega), smul_zero, smul_zero, add_zero]
  have h : nprod 2 (dot ι k 0 0) (dot ι k 1 0) = (4 : k) • dot ι k 0 0 := by
    rw [nprod_dot 0 2 hM (K := 1) (by norm_num), Finset.sum_disjSum, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : term (((0 : ℕ) : ℤ) - 2 - 1) (dot ι k 1 0) (.inr 0) = 0 := by
      change (((0 : ℕ) : k) + 1) • ∑ i, mode i _ _ = 0
      rw [Finset.sum_eq_zero fun i _ => ?_, smul_zero]
      rw [mode_of_nonneg i (by norm_num)]; simp
    rw [h0, term_inl _ _ 0 1 (by norm_num), term_inr _ _ 1 0 (by norm_num), pol_dot]
    simp only [binPoly]
    norm_num
    module
  rw [trans_T, stateT, _root_.map_smul, LinearMap.smul_apply, h, smul_comm]

end trans

/-! ### The weight of a product -/

section weight

variable {ι k : Type*} [Field k]

/-- The weight of the variables as an integer. -/
def wtZ (a : ι × ℕ) : ℤ := a.2 + 1

lemma wtZ_iff {f : Fock ι k} {n : ℕ} :
    IsWeightedHomogeneous wtZ f (n : ℤ) ↔ IsWeightedHomogeneous wt f n := by
  have h : ∀ s : ι × ℕ →₀ ℕ, Finsupp.weight wtZ s = (Finsupp.weight wt s : ℤ) := fun s => by
    simp [Finsupp.weight_apply, Finsupp.sum, wtZ, wt]
  constructor
  · exact fun hf s hs => by exact_mod_cast (h s).symm.trans (hf hs)
  · exact fun hf s hs => by rw [h, hf hs]

lemma weight_monomial (l : ℕ) : ∀ s : ι × ℕ →₀ ℕ, s.degree = l → ∀ (v : Fock ι k) (n N : ℤ),
    IsWeightedHomogeneous wtZ v n → IsWeightedHomogeneous wtZ
      ((Y (monomial s 1 : Fock ι k) v).coeff N) (Finsupp.weight wtZ s + n + N) := by
  classical
  induction l with
  | zero =>
    intro s hs v n N hv
    rw [(Finsupp.degree_eq_zero_iff s).1 hs, show (monomial 0 1 : Fock ι k) = 1 from rfl, Y_one,
      _root_.map_zero, zero_add]
    by_cases h : N = 0
    · rw [h, coeff_C_zero', add_zero]; exact hv
    · rw [coeff_C' _ _ h]; exact isWeightedHomogeneous_zero _ _ _
  | succ l ih =>
    intro s hs v n N hv
    obtain ⟨a, ha⟩ : ∃ a, s a ≠ 0 := by
      by_contra h
      push Not at h
      rw [show s = 0 from Finsupp.ext h, _root_.map_zero] at hs
      omega
    obtain ⟨t, rfl⟩ : ∃ t, s = Finsupp.single a 1 + t := ⟨s - Finsupp.single a 1, by
      rw [add_tsub_cancel_of_le]
      exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha)⟩
    have ht : t.degree = l := by
      rw [_root_.map_add, Finsupp.degree_single] at hs; omega
    have e : (monomial (Finsupp.single a 1 + t) 1 : Fock ι k) = X a * monomial t 1 := by
      rw [X, monomial_mul_monomial, one_mul]
    obtain ⟨M, hM⟩ := exists_bound v
    obtain ⟨K, hK⟩ := exists_coeff_bound (Y (monomial t 1 : Fock ι k) v) N
    rw [e, coeff_Y_X_mul a _ (hM a.1) N hK, _root_.map_add, Finsupp.weight_single, one_smul]
    refine IsWeightedHomogeneous.add ?_ ?_
    · refine IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
      rw [← _root_.map_natCast (C : k →+* Fock ι k), mul_assoc]
      refine IsWeightedHomogeneous.C_mul ?_ _
      have h1 := (isWeightedHomogeneous_X k wtZ (a.1, j + a.2)).mul (ih t ht v n (N - j) hv)
      refine (congrArg (IsWeightedHomogeneous wtZ _) ?_).mp h1
      simp only [wtZ]; push_cast; ring
    · refine IsWeightedHomogeneous.sum _ _ _ fun m _ => ?_
      refine (weightedHomogeneousSubmodule k wtZ _).smul_mem _ ?_
      have h1 : IsWeightedHomogeneous wtZ (pderiv (a.1, m) v) (n - (m + 1)) :=
        weight_pderiv hv (by simp only [wtZ]; ring)
      have h2 := ih t ht _ _ (N + a.2 + m + 2) h1
      refine (congrArg (IsWeightedHomogeneous wtZ _) ?_).mp h2
      simp only [wtZ]; ring

/-- The product `u_(n) v` has the weight `wt u + wt v - n - 1`. -/
theorem weight_nprod {f v : Fock ι k} {m n : ℤ} (hf : IsWeightedHomogeneous wtZ f m)
    (hv : IsWeightedHomogeneous wtZ v n) (r : ℤ) :
    IsWeightedHomogeneous wtZ (nprod r f v) (m + n - r - 1) := by
  have e : nprod r f v = ∑ s ∈ f.support, f.coeff s • nprod r (monomial s 1) v := by
    conv_lhs => rw [f.as_sum, _root_.map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show monomial s (f.coeff s) = f.coeff s • (monomial s 1 : Fock ι k) by
      rw [smul_monomial, smul_eq_mul, mul_one], _root_.map_smul, LinearMap.smul_apply]
  rw [e]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  refine (weightedHomogeneousSubmodule k wtZ _).smul_mem _ ?_
  have h := weight_monomial s.degree s rfl v n (-r - 1) hv
  rw [hf (mem_support_iff.1 hs)] at h
  refine (congrArg (IsWeightedHomogeneous wtZ _) ?_).mp h
  ring

/-- The product `u_(-1) v` has the weight `wt u + wt v`. -/
lemma weight_normal {f v : Fock ι k} {m n : ℕ} (hf : IsWeightedHomogeneous wt f m)
    (hv : IsWeightedHomogeneous wt v n) : IsWeightedHomogeneous wt (nprod (-1) f v) (m + n) := by
  rw [← wtZ_iff] at hf hv ⊢
  refine (congrArg (IsWeightedHomogeneous wtZ _) ?_).mp (weight_nprod hf hv (-1))
  push_cast; ring

/-- The part of weight `n` of a state. -/
noncomputable def wpart (n : ℕ) : Fock ι k →ₗ[k] Fock ι k := weightedHomogeneousComponent wt n

lemma wpart_weight (n : ℕ) (v : Fock ι k) : IsWeightedHomogeneous wt (wpart n v) n :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

lemma wpart_of {f : Fock ι k} {m : ℕ} (hf : IsWeightedHomogeneous wt f m) (n : ℕ) :
    wpart n f = if m = n then f else 0 := by
  split_ifs with h
  · subst h; exact hf.weightedHomogeneousComponent_same
  · exact hf.weightedHomogeneousComponent_ne _ (Ne.symm h)

/-- The parts of `u_(-1) v` for a state `u` of weight `m`. -/
lemma wpart_normal {u : Fock ι k} {m : ℕ} (hu : IsWeightedHomogeneous wt u m) (v : Fock ι k)
    (n : ℕ) : wpart n (nprod (-1) u v) = if m ≤ n then nprod (-1) u (wpart (n - m) v) else 0 := by
  classical
  set A := v.support.image (Finsupp.weight wt) with hA
  have h1 : v = ∑ l ∈ A, wpart l v := by
    refine MvPolynomial.ext _ _ fun s => ?_
    rw [MvPolynomial.coeff_sum]
    simp only [wpart, coeff_weightedHomogeneousComponent, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra h2
      exact h (Finset.mem_image_of_mem _ (mem_support_iff.2 h2))
  have h2 : ∀ l, wpart n (nprod (-1) u (wpart l v)) =
      if m + l = n then nprod (-1) u (wpart l v) else 0 := fun l =>
    wpart_of (weight_normal hu (wpart_weight l v)) n
  conv_lhs => rw [h1, _root_.map_sum, _root_.map_sum]
  simp only [h2]
  split_ifs with h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_left_cancel_iff, add_tsub_cancel_left, Finset.sum_ite_eq']
    split_ifs with h3
    · rfl
    · have h4 : wpart r v = 0 := by
        conv_lhs => rw [h1, _root_.map_sum]
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [wpart_of (wpart_weight l v), ite_eq_right]
        rintro rfl; exact h3 hl
      rw [h4, _root_.map_zero]
  · exact Finset.sum_eq_zero fun l _ => ite_eq_right (by omega)

/-- The strong span of a set of states: the smallest subspace that contains the vacuum and is
closed under `v ↦ u_(-1) v` for all derivatives `u` of the states of the set. A vertex algebra is
strongly generated by the set if it is equal to this subspace. -/
noncomputable def strongSpan (S : Set (Fock ι k)) : Submodule k (Fock ι k) :=
  sInf {P | 1 ∈ P ∧ ∀ u ∈ S, ∀ n : ℕ, ∀ v ∈ P, nprod (-1) ((trans ι k)^[n] u) v ∈ P}

variable [Fintype ι]

omit [Fintype ι] in
lemma weight_trans [Finite ι] [CharZero k] {v : Fock ι k} {n : ℕ}
    (hv : IsWeightedHomogeneous wt v n) :
    IsWeightedHomogeneous wt (trans ι k v) (n + 1) := by
  have := Fintype.ofFinite ι
  rw [← nprod_zero_T, ← wtZ_iff]
  refine (congrArg (IsWeightedHomogeneous wtZ _) ?_).mp
    (weight_nprod (wtZ_iff.2 (wt_T (ι := ι) (k := k))) (wtZ_iff.2 hv) 0)
  push_cast; ring

omit [Fintype ι] in
lemma weight_trans_iterate [Finite ι] [CharZero k] {v : Fock ι k} {m : ℕ}
    (hv : IsWeightedHomogeneous wt v m) (n : ℕ) :
    IsWeightedHomogeneous wt ((trans ι k)^[n] v) (m + n) := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact weight_trans ih

/-- The strong span of `T` and of a state `W` of weight 3, in weight 4. -/
theorem strong_weight_four [CharZero k] {W : Fock ι k} (hW : IsWeightedHomogeneous wt W 3)
    {v : Fock ι k} (hv : v ∈ strongSpan {stateT ι k, W}) (hv4 : IsWeightedHomogeneous wt v 4) :
    v ∈ Submodule.span k {nprod (-1) (stateT ι k) (stateT ι k),
      trans ι k (trans ι k (stateT ι k)), trans ι k W} := by
  set T := stateT ι k with hT
  set S4 := Submodule.span k {nprod (-1) T T, trans ι k (trans ι k T), trans ι k W} with hS4
  let P : Submodule k (Fock ι k) :=
    (Submodule.span k {1}).comap (wpart 0) ⊓ (⊥ : Submodule k (Fock ι k)).comap (wpart 1) ⊓
      (Submodule.span k {T}).comap (wpart 2) ⊓ S4.comap (wpart 4)
  have hP : ∀ {x}, x ∈ P ↔ ((wpart 0 x ∈ Submodule.span k {1} ∧ wpart 1 x = 0) ∧
      wpart 2 x ∈ Submodule.span k {T}) ∧ wpart 4 x ∈ S4 := fun {x} => by
    simp only [P, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot]
  have h1 : (1 : Fock ι k) ∈ P := by
    have h := wpart_of (isWeightedHomogeneous_one k (wt (ι := ι)))
    rw [hP, h, h, h, h]
    simp only [ite_true, zero_ne_one, ite_false, OfNat.zero_ne_ofNat]
    exact ⟨⟨⟨Submodule.mem_span_singleton_self _, trivial⟩, Submodule.zero_mem _⟩,
      Submodule.zero_mem _⟩
  have hvac : ∀ (u x : Fock ι k), x ∈ Submodule.span k {(1 : Fock ι k)} →
      ∃ c : k, nprod (-1) u x = c • u := fun u x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨c, by rw [_root_.map_smul, nprod_vacuum]⟩
  have m1 : nprod (-1) T T ∈ S4 := Submodule.subset_span (by simp)
  have m2 : trans ι k (trans ι k T) ∈ S4 := Submodule.subset_span (by simp)
  have m3 : trans ι k W ∈ S4 := Submodule.subset_span (by simp)
  have h2 : ∀ u ∈ ({T, W} : Set (Fock ι k)), ∀ n : ℕ, ∀ x ∈ P,
      nprod (-1) ((trans ι k)^[n] u) x ∈ P := by
    intro u hu n x hx
    obtain ⟨⟨⟨p0, p1⟩, p2⟩, p4⟩ := hP.1 hx
    rcases hu with rfl | hu
    · have hw := fun r => wpart_normal (weight_trans_iterate (wt_T (ι := ι) (k := k)) n) x r
      rw [hP, hw, hw, hw, hw]
      rcases n with _ | _ | _ | n
      · simp only [add_zero, Nat.reduceLeDiff, ite_false, Nat.reduceSub, ite_true, le_refl,
          Function.iterate_zero, id_eq]
        refine ⟨⟨⟨Submodule.zero_mem _, trivial⟩, ?_⟩, ?_⟩
        · obtain ⟨c, hc⟩ := hvac T _ p0
          rw [hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 p2
          rw [← hc, _root_.map_smul]; exact Submodule.smul_mem _ _ m1
      · simp only [zero_add, Nat.reduceAdd, Nat.reduceLeDiff, ite_false, Nat.reduceSub, ite_true,
          p1, _root_.map_zero]
        exact ⟨⟨⟨Submodule.zero_mem _, trivial⟩, Submodule.zero_mem _⟩, Submodule.zero_mem _⟩
      · simp only [zero_add, Nat.reduceAdd, Nat.reduceLeDiff, ite_false, Nat.reduceSub, ite_true,
          le_refl]
        refine ⟨⟨⟨Submodule.zero_mem _, trivial⟩, Submodule.zero_mem _⟩, ?_⟩
        obtain ⟨c, hc⟩ := hvac ((trans ι k)^[2] T) _ p0
        rw [hc]; exact Submodule.smul_mem _ _ m2
      · have e : ∀ r, r ≤ 4 → ¬2 + (n + 1 + 1 + 1) ≤ r := fun r hr => by omega
        rw [ite_eq_right (e 0 (by norm_num)), ite_eq_right (e 1 (by norm_num)),
          ite_eq_right (e 2 (by norm_num)), ite_eq_right (e 4 le_rfl)]
        exact ⟨⟨⟨Submodule.zero_mem _, rfl⟩, Submodule.zero_mem _⟩, Submodule.zero_mem _⟩
    · rw [Set.mem_singleton_iff.1 hu]
      have hw := fun r => wpart_normal (weight_trans_iterate hW n) x r
      rw [hP, hw, hw, hw, hw]
      rcases n with _ | _ | n
      · simp only [add_zero, Nat.reduceLeDiff, ite_false, Nat.reduceSub, ite_true, p1,
          _root_.map_zero]
        exact ⟨⟨⟨Submodule.zero_mem _, trivial⟩, Submodule.zero_mem _⟩, Submodule.zero_mem _⟩
      · simp only [zero_add, Nat.reduceAdd, Nat.reduceLeDiff, ite_false, Nat.reduceSub, ite_true,
          le_refl]
        refine ⟨⟨⟨Submodule.zero_mem _, trivial⟩, Submodule.zero_mem _⟩, ?_⟩
        obtain ⟨c, hc⟩ := hvac ((trans ι k)^[1] W) _ p0
        rw [hc]; exact Submodule.smul_mem _ _ m3
      · have e : ∀ r, r ≤ 4 → ¬3 + (n + 1 + 1) ≤ r := fun r hr => by omega
        rw [ite_eq_right (e 0 (by norm_num)), ite_eq_right (e 1 (by norm_num)),
          ite_eq_right (e 2 (by norm_num)), ite_eq_right (e 4 le_rfl)]
        exact ⟨⟨⟨Submodule.zero_mem _, rfl⟩, Submodule.zero_mem _⟩, Submodule.zero_mem _⟩
  have h3 : v ∈ P := (Submodule.mem_sInf.1 hv) P ⟨h1, h2⟩
  have h4 := (hP.1 h3).2
  rwa [wpart_of hv4, ite_eq_left rfl] at h4

end weight

/-! ### Theorem 8.4 and Remark 8.3 -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)

omit [DecidableEq ι] in
lemma cx_cub (p q r : ℕ) : cx (cub (dJ e) p q r) =
    cub (fun i j l => (dJ e i j l : ℂ)) p q r := by
  simp only [cub, cx, _root_.map_sum, map_smul_poly, _root_.map_mul, map_X]; rfl

/-- **Theorem 8.4**: in `H_V^{F₄}` the space of weight 0 is spanned by the vacuum, the space of
weight one is zero, the space of weight two is spanned by `T`, and the space of weight three by
`∂T` and `W_d`. -/
theorem low_weights : fixW e 0 = Submodule.span ℂ {1} ∧ fixW e 1 = ⊥ ∧
    fixW e 2 = Submodule.span ℂ {stateT ι ℂ} ∧
    fixW e 3 = Submodule.span ℂ {trans ι ℂ (stateT ι ℂ), Wd e} := by
  have hW : Wd e ∈ fixF e := (mem_fixF e).2 (heisenberg_cubic e).2.1
  have hc : cub (fun i j l => (dJ e i j l : ℂ)) 0 0 0 = (6 : ℂ) • Wd e := by
    rw [Wd, cubicState_eq, smul_smul]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · intro v hv
      obtain ⟨a, b, rfl, ⟨-, ha⟩, -, hb⟩ := exists_real e hv
      refine Submodule.mem_span_singleton.2 ⟨a.coeff 0 + Complex.I * b.coeff 0, ?_⟩
      conv_rhs => rw [real_zero ha, real_zero hb]
      rw [cx, map_C, map_C, smul_eq_C_mul, smul_eq_C_mul, mul_one, ← C_mul, ← C_add]; rfl
    · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
      exact ⟨(fixF_isVertexSubalgebra e).vacuum, isWeightedHomogeneous_one ℂ wt⟩
  · refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨a, b, rfl, ⟨ha', ha⟩, hb', hb⟩ := exists_real e hv
    rw [real_one e ha' ha, real_one e hb' hb, _root_.map_zero, smul_zero, add_zero]
  · apply le_antisymm
    · refine (complex_span e fun v hv hw => real_two e hv hw).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      fin_cases i
      refine Submodule.mem_span_singleton.2 ⟨2, ?_⟩
      change (2 : ℂ) • stateT ι ℂ = cx (dot ι ℝ 0 0)
      rw [cx, map_dot, stateT, smul_smul]; norm_num
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨T_mem_fixF e, wt_T⟩)
  · apply le_antisymm
    · refine (complex_span e fun v hv hw => real_three e hv hw).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change cx (dot ι ℝ 1 0) ∈ _
        rw [cx, map_dot, ← trans_T]; exact Submodule.subset_span (by simp)
      · change cx (cub (dJ e) 0 0 0) ∈ _
        rw [cx_cub, hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · refine Submodule.span_le.2 ?_
      rintro _ (rfl | rfl)
      · exact ⟨by rw [trans_T]; exact dot_mem_fixF e 1 0, weight_trans wt_T⟩
      · exact ⟨hW, wt_cubic _⟩

/-- The sentence after Theorem 8.3: up to a factor `W_d` is the only `F₄`-invariant primary state of
weight 3. -/
theorem unique_primary {v : Fock ι ℂ} :
    (v ∈ fixW e 3 ∧ ∀ m, 2 ≤ m → nprod m (stateT ι ℂ) v = 0) ↔ ∃ c : ℂ, v = c • Wd e := by
  have hW := (heisenberg_cubic e).2.2.2.2
  have hy : stateT ι ℂ ≠ 0 := fun h => by
    have h1 := (low_weights e).2.2.1
    have h2 := (graded_dims e).2.2.1
    rw [h1, h, Submodule.span_zero_singleton, finrank_bot] at h2
    exact zero_ne_one h2
  constructor
  · rintro ⟨h, hv⟩
    rw [(low_weights e).2.2.2, Submodule.mem_span_pair] at h
    obtain ⟨a, b, rfl⟩ := h
    have h1 := hv 2 le_rfl
    rw [_root_.map_add, _root_.map_smul, _root_.map_smul, T_two_trans_T, hW 2 le_rfl, smul_zero,
      add_zero, smul_smul] at h1
    have h2 := (mul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hy)).resolve_right (by norm_num)
    exact ⟨b, by rw [h2, zero_smul, zero_add]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨?_, fun m hm => by rw [_root_.map_smul, hW m hm, smul_zero]⟩
    rw [(low_weights e).2.2.2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **Remark 8.3**: `⟨W_d⟩` is not strongly generated by `T` and `W_d`. The state `x₁ · x₃` of
weight 4 is in `⟨W_d⟩ = H_V^{F₄}`, but not in the strong span of `T` and `W_d`. -/
theorem not_strongly_generated : dot ι ℂ 2 0 ∈ fixW e 4 ∧
    dot ι ℂ 2 0 ∉ strongSpan {stateT ι ℂ, Wd e} ∧ strongSpan {stateT ι ℂ, Wd e} ≠ fixF e := by
  have h1 : dot ι ℂ 2 0 ∈ fixF e := dot_mem_fixF e 2 0
  have h2 : IsWeightedHomogeneous wt (dot ι ℂ 2 0) 4 := wt_dot 2 0
  have h3 : dot ι ℂ 2 0 ∉ strongSpan {stateT ι ℂ, Wd e} := fun h => by
    have h4 := strong_weight_four (wt_cubic _) h h2
    have h5 := trans_cubic (dC_swap e) (dC_swap' e)
    rw [nprod_T_T, trans_trans_T, h5, Submodule.mem_span_triple] at h4
    obtain ⟨a, b, c, habc⟩ := h4
    -- compare the parts of the types `(1, 1, 1, 1)`, `(2, 2)` and `(3, 1)`
    obtain ⟨y, hy, -⟩ := exists_nrm_ne
    have nd : ∀ p q, dot ι ℝ p q ≠ 0 := fun p q h => hy (by
      rw [← eval_dot e (fun _ => y) p q, h, _root_.map_zero])
    have nd' : ∀ p q, dot ι ℂ p q ≠ 0 := fun p q h => nd p q (cx_injective (by
      rw [cx, map_dot, h, _root_.map_zero]))
    have t1 := type_dot (ι := ι) (k := ℂ) 2 0
    have t2 := type_dot (ι := ι) (k := ℂ) 1 1
    have t3 := type_cub (fun i j l => (dJ e i j l : ℂ)) 1 0 0
    have t4 : IsWeightedHomogeneous lev (dot ι ℂ 0 0 ^ 2) _ := (type_dot 0 0).pow 2
    have hp := fun l => congrArg (part l) habc
    simp only [_root_.map_add, _root_.map_smul, part_of_type t1, part_of_type t2, part_of_type t3,
      part_of_type t4] at hp
    have hne : ∀ {l l' : ℕ →₀ ℕ} (m : ℕ), l m ≠ l' m → l ≠ l' := fun m h h' => h (by rw [h'])
    have b0 := hp (Finsupp.single 1 1 + Finsupp.single 1 1)
    rw [ite_eq_right (hne 0 (by simp)), ite_eq_right (hne 0 (by simp)), ite_eq_left rfl,
      ite_eq_right (hne 0 (by simp))] at b0
    simp only [smul_zero, add_zero, zero_add] at b0
    have b1 := (smul_eq_zero.1 b0).resolve_right (nd' 1 1)
    have a0 := hp (2 • (Finsupp.single 0 1 + Finsupp.single 0 1))
    rw [ite_eq_left rfl, ite_eq_right (hne 0 (by simp)), ite_eq_right (hne 0 (by simp)),
      ite_eq_right (hne 0 (by simp))] at a0
    simp only [smul_zero, add_zero] at a0
    have a1 : a = 0 := (smul_eq_zero.1 a0).resolve_right (smul_ne_zero (by norm_num)
      (pow_ne_zero 2 (nd' 0 0)))
    have c0 := hp (Finsupp.single 2 1 + Finsupp.single 0 1)
    rw [ite_eq_right (hne 0 (by simp)), ite_eq_left rfl, ite_eq_right (hne 0 (by simp)),
      ite_eq_right (hne 0 (by simp)), a1, b1, zero_smul, zero_smul] at c0
    simp only [smul_zero, add_zero] at c0
    exact nd' 2 0 c0.symm
  exact ⟨⟨h1, h2⟩, h3, fun h => h3 (h ▸ h1)⟩

end TripleCoincidence
