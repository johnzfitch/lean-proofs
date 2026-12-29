/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 7.6, the words on `J^n` and the upper bound for the rank.

For `n` elements `x₁, …, x_n` of `J` the words are the three invariants `tr x_i`, `σ₂(x_i)`,
`N(x_i)` of each element and the four invariants `⟨x_i, x_j⟩`, `d_N(x_i, x_i, x_j)`,
`d_N(x_i, x_j, x_j)`, `⟨x_i#, x_j#⟩` of each pair `i < j`. Their number is `P_n = 2 n² + n`. The
file gives the differentials of the words by gradients for the trace form.

The rank of the differential of the word map is at most `P_n`, and at most `27 n - 52` for `n ≥ 3`:
the differentials vanish on the tangent space of the orbit, which has dimension `52` on a dense set,
and the points with a rank above a given number form an open set.
-/
import AlbertPairChannels.Probes
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### The words -/

/-- The index set of the words on `J^n`: three words for each element and four for each pair
`i < j`. -/
abbrev WordIdx (n : ℕ) : Type := (Fin n × Fin 3) ⊕ ({p : Fin n × Fin n // p.1 < p.2} × Fin 4)

/-- The four words `⟨x, y⟩`, `d_N(x, x, y)`, `d_N(x, y, y)`, `⟨x#, y#⟩` of a pair. -/
noncomputable def w4 (x y : J) : Fin 4 → ℝ :=
  ![⟪x, y⟫, dN x x y, dN x y y, ⟪sharp x, sharp y⟫]

/-- The word map `J^n → ℝ^{P_n}`: the value at `(i, t)` is the invariant number `t` of `x_i`, one of
`tr`, `σ₂`, `N`, and the value at `(i < j, t)` is the word number `t` of the pair `(x_i, x_j)`. -/
noncomputable def wordsN {n : ℕ} (x : Fin n → J) : WordIdx n → ℝ :=
  Sum.elim (fun k => w3 (x k.1) k.2) fun k => w4 (x k.1.1.1) (x k.1.1.2) k.2

/-- The number of the words is `P_n = 2 n² + n`. -/
theorem card_wordIdx (n : ℕ) : Fintype.card (WordIdx n) = 2 * n ^ 2 + n := by
  have h1 : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = ∑ i ∈ range n, i := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type_right, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter, ← Fin.card_Iio j]
    congr 1
    ext i; simp
  have h2 := sum_range_id_mul_two n
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, h1, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  rcases n with - | n
  · rfl
  · rw [Nat.add_sub_cancel] at h2
    nlinarith

/-- The number of the words is the number `P_n` of Proposition 7.4. -/
theorem card_wordIdx_eq_Pw (n : ℕ) : (Fintype.card (WordIdx n) : ℤ) = Pw n := by
  rw [card_wordIdx, arity_counts.1]; push_cast; ring

/-- The words of two elements are the ten pair words of Theorem 6.3, in another order. -/
theorem wordsN_two : ∃ e : Fin 3 ⊕ Fin 7 ≃ WordIdx 2, ∀ (p q : J) (i : Fin 3 ⊕ Fin 7),
    wordsN ![p, q] (e i) = pairWords (p, q) i := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 ⊕ Fin 7 → WordIdx 2, f = Sum.elim (fun t => .inl (1, t))
      ![.inl (0, 0), .inl (0, 1), .inl (0, 2), .inr (⟨(0, 1), by decide⟩, 0),
        .inr (⟨(0, 1), by decide⟩, 1), .inr (⟨(0, 1), by decide⟩, 2),
        .inr (⟨(0, 1), by decide⟩, 3)] := ⟨_, rfl⟩
  have hb : Function.Bijective f := by subst hf; decide +kernel
  refine ⟨Equiv.ofBijective f hb, fun p q i => ?_⟩
  change wordsN ![p, q] (f i) = _
  subst hf
  rcases i with i | i <;> fin_cases i <;> rfl

/-- The words of three elements are the twenty-one words of Theorem 6.3, in another order. -/
theorem wordsN_three : ∃ e : Fin 3 ⊕ Fin 7 ⊕ Fin 11 ≃ WordIdx 3,
    ∀ (p q r : J) (i : Fin 3 ⊕ Fin 7 ⊕ Fin 11),
      wordsN ![p, q, r] (e i) = tripleWords (p, q, r) i := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 ⊕ Fin 7 ⊕ Fin 11 → WordIdx 3, f =
      Sum.elim (fun t => .inl (2, t)) (Sum.elim
        ![.inl (1, 0), .inl (1, 1), .inl (1, 2), .inr (⟨(1, 2), by decide⟩, 0),
          .inr (⟨(1, 2), by decide⟩, 1), .inr (⟨(1, 2), by decide⟩, 2),
          .inr (⟨(1, 2), by decide⟩, 3)]
        ![.inl (0, 0), .inl (0, 1), .inl (0, 2), .inr (⟨(0, 1), by decide⟩, 0),
          .inr (⟨(0, 1), by decide⟩, 1), .inr (⟨(0, 1), by decide⟩, 2),
          .inr (⟨(0, 1), by decide⟩, 3), .inr (⟨(0, 2), by decide⟩, 0),
          .inr (⟨(0, 2), by decide⟩, 1), .inr (⟨(0, 2), by decide⟩, 2),
          .inr (⟨(0, 2), by decide⟩, 3)]) := ⟨_, rfl⟩
  have hb : Function.Bijective f := by subst hf; decide +kernel
  refine ⟨Equiv.ofBijective f hb, fun p q r i => ?_⟩
  change wordsN ![p, q, r] (f i) = _
  subst hf
  rcases i with i | i | i <;> fin_cases i <;> rfl

lemma w4_map (g : F4) (x y : J) : w4 (g x) (g y) = w4 x y := by
  simp only [w4, F4.inner_map, F4.dN_map, F4.sharp_map]

/-- The words are constant on the orbits of `F₄`. -/
theorem wordsN_map {n : ℕ} (g : F4) (x : Fin n → J) : wordsN (fun i => g (x i)) = wordsN x := by
  funext k
  rcases k with k | k
  exacts [congrFun (w3_map g _) _, congrFun (w4_map g _ _) _]

/-! ### The differentials of the words -/

/-- The gradients of `w4` with respect to `x`. -/
noncomputable def g4 (x y : J) : Fin 4 → J :=
  ![y, (1 / 3 : ℝ) • cross x y, (1 / 3 : ℝ) • sharp y, cross x (sharp y)]

/-- The gradients of `w4` with respect to `y`. -/
noncomputable def h4 (x y : J) : Fin 4 → J :=
  ![x, (1 / 3 : ℝ) • sharp x, (1 / 3 : ℝ) • cross x y, cross y (sharp x)]

lemma hd_w4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → J}
    {f' g' : E →L[ℝ] J} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (i : Fin 4) :
    HasFDerivAt (fun y => w4 (f y) (g y) i)
      ((innerSL ℝ (g4 (f x) (g x) i)).comp f' + (innerSL ℝ (h4 (f x) (g x) i)).comp g') x := by
  fin_cases i
  exacts [hd_inner hf hg, hd_dN_left hf hg, hd_dN_right hf hg, hd_sharps hf hg]

lemma an_w4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → J} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (i : Fin 4) :
    AnalyticAt ℝ (fun y => w4 (f y) (g y) i) x := by
  fin_cases i
  exacts [an_inner hf hg, an_dN hf hf hg, an_dN hf hg hg, an_inner (an_sharp hf) (an_sharp hg)]

variable {n : ℕ}

/-- The word map is analytic. -/
theorem wordsN_analytic : AnalyticOnNhd ℝ (wordsN (n := n)) Set.univ := fun x _ => by
  have h : ∀ i : Fin n, AnalyticAt ℝ (fun y : Fin n → J => y i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => J) i).analyticAt x
  refine analyticAt_pi_iff.2 fun k => ?_
  rcases k with k | k
  exacts [an_w3 (h k.1) k.2, an_w4 (h k.1.1.1) (h k.1.1.2) k.2]

lemma wordsN_differentiable : Differentiable ℝ (wordsN (n := n)) := fun x =>
  (wordsN_analytic x (Set.mem_univ x)).differentiableAt

/-- The differential of one word at the point `x`. -/
noncomputable def dWords (x : Fin n → J) (k : WordIdx n) : (Fin n → J) →L[ℝ] ℝ :=
  fderiv ℝ (fun y => wordsN y k) x

/-- The differentials of the words are the components of the differential of the word map. -/
lemma fderiv_wordsN_apply (x v : Fin n → J) (k : WordIdx n) :
    fderiv ℝ wordsN x v k = dWords x k v := by
  have h := hasFDerivAt_pi'.1 (wordsN_differentiable x).hasFDerivAt k
  exact (congrArg (fun A : (Fin n → J) →L[ℝ] ℝ => A v) h.fderiv).symm

lemma hd_coord (x : Fin n → J) (i : Fin n) : HasFDerivAt (fun y : Fin n → J => y i)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => J) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => J) i).hasFDerivAt

/-- The differential of a word of one element. -/
theorem dWords_inl (x v : Fin n → J) (k : Fin n × Fin 3) :
    dWords x (.inl k) v = ⟪g3 (x k.1) k.2, v k.1⟫ :=
  congrArg (fun A : (Fin n → J) →L[ℝ] ℝ => A v) (hd_w3 (hd_coord x k.1) k.2).fderiv

/-- The differential of a word of a pair. -/
theorem dWords_inr (x v : Fin n → J) (k : {p : Fin n × Fin n // p.1 < p.2} × Fin 4) :
    dWords x (.inr k) v = ⟪g4 (x k.1.1.1) (x k.1.1.2) k.2, v k.1.1.1⟫ +
      ⟪h4 (x k.1.1.1) (x k.1.1.2) k.2, v k.1.1.2⟫ :=
  congrArg (fun A : (Fin n → J) →L[ℝ] ℝ => A v)
    (hd_w4 (hd_coord x k.1.1.1) (hd_coord x k.1.1.2) k.2).fderiv

/-! ### The rank of the word map -/

/-- The rank of the differential of the word map at the point `x`. -/
noncomputable def wordRank (x : Fin n → J) : ℕ :=
  Module.finrank ℝ (LinearMap.range (fderiv ℝ wordsN x).toLinearMap)

lemma finrank_tuples : Module.finrank ℝ (Fin n → J) = 27 * n := by
  rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, finrank_J, smul_eq_mul,
    mul_comm]

/-- The common kernel of the differentials of the words. -/
noncomputable def wordKer (x : Fin n → J) : Submodule ℝ (Fin n → J) :=
  LinearMap.ker (fderiv ℝ wordsN x).toLinearMap

lemma mem_wordKer {x v : Fin n → J} : v ∈ wordKer x ↔ ∀ k, dWords x k v = 0 := by
  rw [wordKer, LinearMap.mem_ker]
  refine funext_iff.trans (forall_congr' fun k => ?_)
  rw [← fderiv_wordsN_apply]; rfl

lemma rank_add_ker (x : Fin n → J) : wordRank x + Module.finrank ℝ (wordKer x) = 27 * n := by
  rw [← finrank_tuples]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- The rank is at most the number of the words. -/
theorem wordRank_le_card (x : Fin n → J) : wordRank x ≤ 2 * n ^ 2 + n := by
  have h := Submodule.finrank_le (LinearMap.range (fderiv ℝ wordsN x).toLinearMap)
  rwa [Module.finrank_fintype_fun_eq_card, card_wordIdx] at h

/-- The words have independent differentials if and only if the rank is their number. -/
theorem dWords_independent_iff (x : Fin n → J) :
    LinearIndependent ℝ (dWords x) ↔ wordRank x = 2 * n ^ 2 + n := by
  constructor
  · intro h
    have h1 := finrank_common_ker h
    have h2 : (⨅ k, LinearMap.ker (dWords x k).toLinearMap) = wordKer x := by
      ext v
      rw [Submodule.mem_iInf, mem_wordKer]; rfl
    rw [h2, card_wordIdx, finrank_tuples] at h1
    have h3 := rank_add_ker x
    omega
  · intro h
    have h1 : LinearMap.range (fderiv ℝ wordsN x).toLinearMap = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [Module.finrank_fintype_fun_eq_card, card_wordIdx]; exact h
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    classical
    obtain ⟨v, hv⟩ : Pi.single k 1 ∈ LinearMap.range (fderiv ℝ (wordsN (n := n)) x).toLinearMap :=
      h1 ▸ Submodule.mem_top
    have h2 := congrArg (fun A : (Fin n → J) →L[ℝ] ℝ => A v) hc
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      at h2
    have h3 : ∀ l, dWords x l v = (Pi.single k 1 : WordIdx n → ℝ) l := fun l => by
      rw [← fderiv_wordsN_apply]; exact congrFun hv l
    simp only [h3, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true] at h2
    exact h2

/-- The differentials of the words vanish on the tangent space of the orbit. -/
theorem range_orbN_le (x : Fin n → J) : LinearMap.range (orbN x) ≤ wordKer x := by
  rintro _ ⟨D, rfl⟩
  refine mem_wordKer.2 fun k => ?_
  refine fderiv_orbit ((differentiable_pi.1 wordsN_differentiable k) x)
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ J (x i)) rfl (fun g => ?_) D
  exact congrFun (wordsN_map g x) k

/-- At a tuple in general position the rank is at most `27 n - 52`. -/
lemma wordRank_le_of_genPos (hn : 3 ≤ n) {x : Fin n → J} (h : GenPos x) :
    wordRank x ≤ 27 * n - 52 := by
  have h1 := Submodule.finrank_mono (range_orbN_le x)
  rw [(arity_stabilizer hn h).2.1] at h1
  have h2 := rank_add_ker x
  omega

lemma isOpen_wordRank (r : ℕ) : IsOpen {x : Fin n → J | r ≤ wordRank x} := by
  have h1 : Continuous fun x : Fin n → J => fderiv ℝ wordsN x :=
    continuous_iff_continuousAt.2 fun x =>
      (wordsN_analytic.fderiv x (Set.mem_univ x)).continuousAt
  have h2 := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Fin n → J)
    (F := WordIdx n → ℝ) r).preimage h1
  convert h2 using 1
  ext x
  change r ≤ wordRank x ↔ (r : Cardinal) ≤ LinearMap.rank (fderiv ℝ wordsN x).toLinearMap
  rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]; rfl

/-- **Proposition 7.6**, the upper bound: for `n ≥ 3` the rank of the differential of the word map
is at most `Q_n = 27 n - 52`, at every point of `J^n`. -/
theorem wordRank_le (hn : 3 ≤ n) (x : Fin n → J) : wordRank x ≤ 27 * n - 52 := by
  by_contra h
  obtain ⟨y, hy, hy'⟩ := (genPos_open_dense n).2.1.inter_open_nonempty _
    (isOpen_wordRank (27 * n - 52 + 1)) ⟨x, by simpa using h⟩
  have h1 := wordRank_le_of_genPos hn hy'
  have h2 : 27 * n - 52 + 1 ≤ wordRank y := hy
  omega

end AlbertPairChannels
