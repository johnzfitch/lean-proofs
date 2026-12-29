/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 7.6: the generic rank of the pair words.

For `n ≥ 3` the rank of the differential of the word map on `J^n` is `min(P_n, Q_n)` on an open
dense set of full measure, with `P_n = 2 n² + n` and `Q_n = 27 n - 52`, and it is never larger. For
`3 ≤ n ≤ 10` the words are independent, and for `n ≥ 11` they separate nearby orbits.

The lower bound uses one point `z₁, …, z₁₁` with integer coordinates (`ArityWitness.lean`). For
`n ≤ 10` the words of the first `n` points are a part of independent words of the eleven points. For
`n ≥ 11` the point `(z₁, …, z₁₁, z₁₁, …, z₁₁)` is taken. The restriction to the first eleven entries
is injective on the common kernel of the differentials, because the gradients in each later entry
span `J`. So the dimension of the kernel is at most that for `n = 11`, which is `297 - 245 = 52`.
-/
import AlbertPairChannels.ArityWitness
import AlbertPairChannels.ArityGeneric

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Topology
open scoped RealInnerProductSpace

/-! ### Words of a part of the entries -/

section
variable {n m : ℕ}

/-- The words of the first `n` of `m` elements among the words of all `m` elements. -/
def wordCast (h : n ≤ m) : WordIdx n → WordIdx m :=
  Sum.map (fun k => (k.1.castLE h, k.2))
    fun k => (⟨(k.1.1.1.castLE h, k.1.1.2.castLE h), k.1.2⟩, k.2)

lemma wordCast_injective (h : n ≤ m) : Function.Injective (wordCast h) := by
  refine Function.Injective.sumMap ?_ ?_
  · rintro ⟨i, t⟩ ⟨i', t'⟩ e
    simp only [Prod.mk.injEq, Fin.castLE_inj] at e
    exact Prod.ext e.1 e.2
  · rintro ⟨⟨⟨i, j⟩, hij⟩, t⟩ ⟨⟨⟨i', j'⟩, hij'⟩, t'⟩ e
    simp only [Prod.mk.injEq, Subtype.mk.injEq, Fin.castLE_inj] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    rfl

/-- The differentials of the words of the first `n` elements depend on these elements only. -/
lemma dWords_wordCast (h : n ≤ m) (x v : Fin m → J) (k : WordIdx n) :
    dWords x (wordCast h k) v = dWords (fun i => x (i.castLE h)) k fun i => v (i.castLE h) := by
  rcases k with k | k <;> rw [wordCast]
  · rw [Sum.map_inl, dWords_inl, dWords_inl]
  · rw [Sum.map_inr, dWords_inr, dWords_inr]

end

/-! ### The rank at the witness -/

/-- The witness in `J^n`: the first `n` of the eleven points, and for `n > 11` all eleven points
followed by copies of the last one. -/
noncomputable def arityTuple (n : ℕ) (i : Fin n) : J := arityPt ⟨min i 10, by omega⟩

lemma arityTuple_eleven : arityTuple 11 = arityPt := funext fun i => by
  rw [arityTuple]
  congr 1
  ext
  change min (i : ℕ) 10 = i
  omega

/-- For `n ≤ 10` the words have independent differentials at the witness. -/
lemma independent_arityTuple {n : ℕ} (hn : n ≤ 10) :
    LinearIndependent ℝ (dWords (arityTuple n)) := by
  have h : n ≤ 11 := by omega
  have h1 : ∀ k : WordIdx n, wordNum (wordCast h k) < 245 := by
    rintro (⟨i, t⟩ | ⟨⟨⟨i, j⟩, hij⟩, t⟩)
    · change 3 * (i : ℕ) + t < 245
      omega
    · change i < j at hij
      change 33 + 4 * (j * (j - 1) / 2 + i : ℕ) + t < 245
      have h2 : (j * (j - 1) : ℕ) ≤ 9 * 8 := Nat.mul_le_mul (by omega) (by omega)
      omega
  have h2 := independent_245.comp (fun k : WordIdx n => ⟨wordCast h k, h1 k⟩) fun k l e =>
    wordCast_injective h (congrArg Subtype.val e)
  let R : (Fin 11 → J) →L[ℝ] Fin n → J := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 => J) (i.castLE h)
  refine LinearIndependent.of_comp (((ContinuousLinearMap.compL ℝ (Fin 11 → J) (Fin n → J) ℝ).flip
    R).toLinearMap) ?_
  convert h2 using 1
  funext k
  refine ContinuousLinearMap.ext fun v => ?_
  change dWords (arityTuple n) k (R v) = dWords arityPt (wordCast h k) v
  rw [dWords_wordCast, ← arityTuple_eleven]
  rfl

/-- The common kernel at the eleven points has dimension at most `297 - 245 = 52`. -/
lemma finrank_wordKer_eleven : Module.finrank ℝ (wordKer arityPt) ≤ 52 := by
  have h1 := finrank_common_ker independent_245
  have h2 : Fintype.card {k : WordIdx 11 // wordNum k < 245} = 245 := by decide +kernel
  rw [h2, finrank_tuples] at h1
  have h3 : wordKer arityPt ≤ ⨅ k : {k : WordIdx 11 // wordNum k < 245},
      LinearMap.ker (dWords arityPt k.1).toLinearMap := fun v hv =>
    (Submodule.mem_iInf _).2 fun k => mem_wordKer.1 hv k.1
  have h4 := Submodule.finrank_mono h3
  omega

/-- For `n ≥ 11` the common kernel at the witness has dimension at most `52`. -/
lemma finrank_wordKer_arityTuple {n : ℕ} (hn : 11 ≤ n) :
    Module.finrank ℝ (wordKer (arityTuple n)) ≤ 52 := by
  have hr : ∀ v ∈ wordKer (arityTuple n), (fun i : Fin 11 => v (i.castLE hn)) ∈ wordKer arityPt :=
    fun v hv => mem_wordKer.2 fun k => by
      have h := mem_wordKer.1 hv (wordCast hn k)
      rw [dWords_wordCast] at h
      rw [← arityTuple_eleven]
      exact h
  let f : wordKer (arityTuple n) →ₗ[ℝ] wordKer arityPt :=
    { toFun := fun v => ⟨fun i => v.1 (i.castLE hn), hr v.1 v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ h0
    have h1 : ∀ i : Fin 11, v (i.castLE hn) = 0 := fun i =>
      congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 h0)) i
    refine Subtype.ext (funext fun j => ?_)
    change v j = 0
    by_cases hj : (j : ℕ) < 11
    · exact h1 ⟨j, hj⟩
    have e : arityTuple n j = arityPt 10 := by
      rw [arityTuple]
      congr 1
      ext
      change min (j : ℕ) 10 = 10
      omega
    refine last_span (fun t => ?_) fun i t => ?_
    · have h2 := mem_wordKer.1 hv (.inl (j, t))
      rw [dWords_inl] at h2
      rw [← e]; exact h2
    · have hij : (⟨i, by omega⟩ : Fin n) < j := Fin.lt_def.2 (by change (i : ℕ) < j; omega)
      have h2 := mem_wordKer.1 hv (.inr (⟨(⟨i, by omega⟩, j), hij⟩, t))
      rw [dWords_inr] at h2
      have h3 : v ⟨i, by omega⟩ = 0 := h1 ⟨i, by omega⟩
      have e' : arityTuple n ⟨i, by omega⟩ = arityPt (i.castLE (by decide)) := by
        rw [arityTuple]
        congr 1
        ext
        change min (i : ℕ) 10 = i
        omega
      change ⟪g4 (arityTuple n ⟨i, _⟩) (arityTuple n j) t, v ⟨i, _⟩⟫ +
        ⟪h4 (arityTuple n ⟨i, _⟩) (arityTuple n j) t, v j⟫ = 0 at h2
      rw [h3, inner_zero_right, zero_add, e, e'] at h2
      exact h2
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans finrank_wordKer_eleven

/-- The rank at the witness is at least `min(P_n, Q_n)`. -/
theorem le_wordRank_arityTuple (n : ℕ) :
    min (2 * n ^ 2 + n) (27 * n - 52) ≤ wordRank (arityTuple n) := by
  rcases le_total n 10 with hn | hn
  · rw [(dWords_independent_iff _).1 (independent_arityTuple hn)]
    exact min_le_left _ _
  · rcases hn.eq_or_lt with rfl | hn
    · rw [(dWords_independent_iff _).1 (independent_arityTuple le_rfl)]
      exact min_le_left _ _
    · have h1 := finrank_wordKer_arityTuple hn
      have h2 := rank_add_ker (arityTuple n)
      refine (min_le_right _ _).trans ?_
      omega

/-! ### Proposition 7.6 -/

/-- The generic rank is the minimum of the numbers `P_n` and `Q_n` of Proposition 7.4. -/
theorem arityMin_eq {n : ℕ} (hn : 3 ≤ n) :
    ((min (2 * n ^ 2 + n) (27 * n - 52) : ℕ) : ℤ) = min (Pw n) (Qw n) := by
  rw [arity_counts.1, Qw]
  push_cast [Nat.cast_sub (by omega : 52 ≤ 27 * n)]
  rfl

/-- For `3 ≤ n ≤ 10` the minimum is `P_n`. -/
lemma arityMin_left {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 10) :
    min (2 * n ^ 2 + n) (27 * n - 52) = 2 * n ^ 2 + n := by
  interval_cases n <;> rfl

/-- For `n ≥ 11` the minimum is `Q_n`. -/
lemma arityMin_right {n : ℕ} (hn : 11 ≤ n) :
    min (2 * n ^ 2 + n) (27 * n - 52) = 27 * n - 52 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  refine Nat.min_eq_right ?_
  have : 2 * (m + 11) ^ 2 + (m + 11) = 2 * m ^ 2 + 45 * m + 253 := by ring
  omega

/-- **Proposition 7.6** (the generic rank of the pair words). Let `n ≥ 3`. The rank of the
differential of the word map `J^n → ℝ^{P_n}` is at most `min(P_n, Q_n)` at every point, with
`P_n = 2 n² + n` and `Q_n = 27 n - 52`. The points where it is equal to this number form an open
dense set, and the complement has measure zero. -/
theorem arity_rank {n : ℕ} (hn : 3 ≤ n) :
    (∀ x : Fin n → J, wordRank x ≤ min (2 * n ^ 2 + n) (27 * n - 52)) ∧
    IsOpen {x : Fin n → J | wordRank x = min (2 * n ^ 2 + n) (27 * n - 52)} ∧
    Dense {x : Fin n → J | wordRank x = min (2 * n ^ 2 + n) (27 * n - 52)} ∧
    ∀ [MeasurableSpace (Fin n → J)] [BorelSpace (Fin n → J)]
      (μ : MeasureTheory.Measure (Fin n → J)) [μ.IsAddHaarMeasure],
      μ {x | wordRank x ≠ min (2 * n ^ 2 + n) (27 * n - 52)} = 0 := by
  have h1 : ∀ x : Fin n → J, wordRank x ≤ min (2 * n ^ 2 + n) (27 * n - 52) := fun x =>
    le_min (wordRank_le_card x) (wordRank_le hn x)
  have h2 : ∀ x : Fin n → J, wordRank x = min (2 * n ^ 2 + n) (27 * n - 52) ↔
      min (2 * n ^ 2 + n) (27 * n - 52) ≤ wordRank x := fun x =>
    ⟨fun h => h.ge, fun h => le_antisymm (h1 x) h⟩
  simp only [ne_eq, h2]
  exact ⟨h1, generic_wordRank (le_wordRank_arityTuple n)⟩

/-- **Proposition 7.6** for `3 ≤ n ≤ 10`: the words are independent. Their differentials are
linearly independent exactly at the points where the rank is the generic one, so on an open dense
set of full measure, and the words are algebraically independent functions on `J^n`. -/
theorem arity_independent {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 10) :
    (∀ x : Fin n → J, LinearIndependent ℝ (dWords x) ↔
      wordRank x = min (2 * n ^ 2 + n) (27 * n - 52)) ∧
    IsOpen {x : Fin n → J | LinearIndependent ℝ (dWords x)} ∧
    Dense {x : Fin n → J | LinearIndependent ℝ (dWords x)} ∧
    (∀ [MeasurableSpace (Fin n → J)] [BorelSpace (Fin n → J)]
      (μ : MeasureTheory.Measure (Fin n → J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ LinearIndependent ℝ (dWords x)} = 0) ∧
    AlgebraicIndependent ℝ fun (k : WordIdx n) (x : Fin n → J) => wordsN x k := by
  have h : ∀ x : Fin n → J, LinearIndependent ℝ (dWords x) ↔
      wordRank x = min (2 * n ^ 2 + n) (27 * n - 52) := fun x => by
    rw [dWords_independent_iff, arityMin_left hn hn']
  obtain ⟨-, h1, h2, h3⟩ := arity_rank hn
  refine ⟨h, ?_⟩
  simp only [h]
  exact ⟨h1, h2, h3, wordsN_algebraicIndependent (independent_arityTuple hn')⟩

/-- **Proposition 7.6** for `n ≥ 11`: the words separate nearby generic orbits. Let `x` be a point
where the rank is the generic one; these points form an open dense set of full measure
(`arity_rank`). The common kernel of the differentials is the tangent space of the orbit of `x`,
which has dimension `52`, and `x` has a neighbourhood in which two points have the same words if
and only if they are in one orbit of `F₄`. -/
theorem arity_separation {n : ℕ} (hn : 11 ≤ n) {x : Fin n → J}
    (hx : wordRank x = min (2 * n ^ 2 + n) (27 * n - 52)) :
    LinearMap.range (orbN x) = LinearMap.ker (fderiv ℝ wordsN x).toLinearMap ∧
    Module.finrank ℝ (LinearMap.range (orbN x)) = 52 ∧
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      (wordsN y = wordsN z ↔ ∃ g : F4, ∀ i, g (y i) = z i) := by
  rw [arityMin_right hn] at hx
  have h := range_orbN_eq hn hx
  exact ⟨h.1, h.2, separation_of_rank hn hx⟩

end AlbertPairChannels
