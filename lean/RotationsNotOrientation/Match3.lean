/-
"Rotation Maps and Copying", Proposition 3.6 (Match3 with two determinants), and the remark that
one chunk of the 3-form `φ` also realizes the table.

The task: `y_i = 1` when `x_i + x_{j₁} + x_{j₂} ≡ 0 (mod M)` for some positions `j₁, j₂`. The head
attends to pairs of keys, where each key is a token or a blank. The paper takes the vectors of the
regular tokens from Roy et al. and does not print them. Here they are those of the script of the
paper that checks the construction. The paper cites Sanford et al. for the step from the table to
the task, and the version here is written out: value `1` on regular tokens, value `0` on the blank,
and a large inverse temperature.

The file also has the paper's correction to the proof of Theorem 5.1 of Roy et al.: with the vectors
of that proof, scored by the two determinants alone, the blank pair scores `0`, and the head does
not compute Match3 for `M ≥ 5`.
-/
import RotationsNotOrientation.Splitting
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace RotationsNotOrientation

open Real

/-! ### Angles -/

section Angles

variable {M : ℕ} [NeZero M]

/-- The angle `θ_a = 2πa/M` of the residue `a`. -/
noncomputable def ang (M : ℕ) (a : ZMod M) : ℝ := 2 * π * a.val / M

omit [NeZero M] in
/-- The sum of three angles is the angle of a natural number that represents `a + b + b'`. -/
lemma ang_add (a b b' : ZMod M) : ang M a + ang M b + ang M b' =
    2 * π * (a.val + b.val + b'.val : ℕ) / M := by
  simp only [ang]; push_cast; ring

lemma cast_val_sum (a b b' : ZMod M) :
    ((a.val + b.val + b'.val : ℕ) : ZMod M) = a + b + b' := by
  push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id]

/-- A match has cosine `1`. -/
lemma cos_of_match {a b b' : ZMod M} (h : a + b + b' = 0) :
    cos (ang M a + ang M b + ang M b') = 1 := by
  rw [ang_add]
  have h1 := cast_val_sum a b b'
  rw [h, ZMod.natCast_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [hn, show 2 * π * ((M * n : ℕ) : ℝ) / M = n * (2 * π) by push_cast; field_simp]
  exact cos_nat_mul_two_pi n

/-- A non-match has cosine at most `cos(2π/M)`. -/
lemma cos_of_not_match (hM : 2 ≤ M) {a b b' : ZMod M} (h : a + b + b' ≠ 0) :
    cos (ang M a + ang M b + ang M b') ≤ cos (2 * π / M) := by
  rw [ang_add]
  have h1 : ¬ M ∣ a.val + b.val + b'.val := fun h2 => h (by
    rw [← cast_val_sum, (ZMod.natCast_eq_zero_iff _ _).2 h2])
  set k := a.val + b.val + b'.val
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  -- reduce to a residue `r` with `1 ≤ r ≤ M - 1`
  set r := k % M with hr
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h2 => h1 (Nat.dvd_of_mod_eq_zero h2)
  have hr2 : r + 1 ≤ M := Nat.mod_lt _ (by omega)
  have hk : 2 * π * (k : ℝ) / M = 2 * π * r / M + (k / M : ℕ) * (2 * π) := by
    have : (k : ℝ) = M * (k / M : ℕ) + r := by exact_mod_cast (Nat.div_add_mod k M).symm
    rw [this]; field_simp; ring
  rw [hk, cos_add_nat_mul_two_pi]
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr2' : (r : ℝ) + 1 ≤ M := by exact_mod_cast hr2
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hle : 2 * π / M ≤ π := by
    rw [div_le_iff₀ hM0]; nlinarith [pi_pos]
  have h0 : 0 ≤ 2 * π / M := by positivity
  have e : 2 * π * r / M = r * (2 * π / M) := by ring
  rw [e]
  rcases le_total (r * (2 * π / M)) π with h2 | h2
  · exact cos_le_cos_of_nonneg_of_le_pi h0 h2 (by nlinarith)
  · -- the other half of the circle
    have h3 : cos (r * (2 * π / M)) = cos (2 * π - r * (2 * π / M)) := (cos_two_pi_sub _).symm
    have h4 : (M : ℝ) * (2 * π / M) = 2 * π := by field_simp
    rw [h3]
    refine cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) ?_
    nlinarith

omit [NeZero M] in
lemma cos_nonneg_of_four_le (hM : 4 ≤ M) : 0 ≤ cos (2 * π / M) := by
  have hM' : (4 : ℝ) ≤ M := by exact_mod_cast hM
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
  · have : 0 ≤ 2 * π / M := by positivity
    linarith [pi_pos]
  · rw [div_le_iff₀ (by linarith)]; nlinarith [pi_pos]

omit [NeZero M] in
lemma cos_pos_of_five_le (hM : 5 ≤ M) : 0 < cos (2 * π / M) := by
  have hM' : (5 : ℝ) ≤ M := by exact_mod_cast hM
  refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : 0 ≤ 2 * π / M := by positivity
    linarith [pi_pos]
  · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]

omit [NeZero M] in
lemma cos_lt_one_of_two_le (hM : 2 ≤ M) : cos (2 * π / M) < 1 := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : 0 < 2 * π / M := by positivity
  have hle : 2 * π / M ≤ π := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pi_pos]
  rw [← cos_zero]
  exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hle h0

end Angles

/-! ### Tables, margins and the task -/

section Table

variable {M : ℕ}

/-- A table of scores: the score of a query token and two keys, each a token or the blank
`none`. -/
abbrev Table (M : ℕ) := ZMod M → Option (ZMod M) → Option (ZMod M) → ℝ

/-- The table of a head with the trilinear form `T` and the vectors `q`, `k`, `k'`. -/
def headTable {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Tri V) (q : ZMod M → V)
    (k k' : Option (ZMod M) → V) : Table M := fun a p p' => T (q a) (k p) (k' p')

/-- Two keys match the query `a`: both are tokens and `a + b + b' = 0` modulo `M`. -/
def IsMatch (a : ZMod M) (p p' : Option (ZMod M)) : Prop :=
  ∃ b b', p = some b ∧ p' = some b' ∧ a + b + b' = 0

/-- The gaps of a table: how far every match is above the blank pair of the same query, and how far
every other entry is below it. The table separates matches from non-matches if all gaps are
positive. Its margin is the least gap. -/
def gaps (S : Table M) : Set ℝ :=
  {r | ∃ a p p', IsMatch a p p' ∧ r = S a p p' - S a none none} ∪
    {r | ∃ a p p', ¬ IsMatch a p p' ∧ ¬ (p = none ∧ p' = none) ∧ r = S a none none - S a p p'}

/-- The margin of a table is `δ`. -/
def HasMargin (S : Table M) (δ : ℝ) : Prop := IsLeast (gaps S) δ

/-- The output of the head at position `i` for the tokens `x`: the softmax of `β` times the scores
over all pairs of keys, applied to the products `v_j v'_l` of the values. The value of a token is
`1` and the value of the blank is `0`. -/
noncomputable def headOut (S : Table M) (β : ℝ) {N : ℕ} (x : Fin N → ZMod M) (i : Fin N) : ℝ :=
  (∑ p : Option (Fin N) × Option (Fin N), exp (β * S (x i) (p.1.map x) (p.2.map x)) *
      ((if p.1.isSome then 1 else 0) * (if p.2.isSome then 1 else 0))) /
    ∑ p : Option (Fin N) × Option (Fin N), exp (β * S (x i) (p.1.map x) (p.2.map x))

/-- The head computes Match3 on sequences of every length `N`: for a large inverse temperature the
output is within `ε` of `1` if `x_i + x_{j₁} + x_{j₂} = 0` for some `j₁, j₂`, and within `ε` of `0`
if not. -/
def ComputesMatch3 (S : Table M) : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (x : Fin N → ZMod M) (i : Fin N),
    ((∃ j₁ j₂, x i + x j₁ + x j₂ = 0) → |headOut S β x i - 1| < ε) ∧
      ((¬ ∃ j₁ j₂, x i + x j₁ + x j₂ = 0) → |headOut S β x i| < ε)

/-- The softmax mass outside a set `A`, if the scores outside are at least `δ` below the score of
one element of `A`. -/
lemma softmax_outside {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) {A : Finset ι}
    {p₀ : ι} {δ β : ℝ} (hβ : 0 ≤ β) (h : ∀ p ∉ A, s p + δ ≤ s p₀) :
    (∑ p with p ∉ A, exp (β * s p)) / ∑ p, exp (β * s p) ≤ Fintype.card ι * exp (-(β * δ)) := by
  have hZ : 0 < ∑ p, exp (β * s p) :=
    Finset.sum_pos (fun p _ => exp_pos _) ⟨p₀, Finset.mem_univ _⟩
  rw [div_le_iff₀ hZ]
  have h1 : ∀ p ∈ Finset.univ.filter (· ∉ A), exp (β * s p) ≤
      exp (-(β * δ)) * ∑ p, exp (β * s p) := fun p hp => by
    calc exp (β * s p) ≤ exp (-(β * δ)) * exp (β * s p₀) := by
          rw [← exp_add, exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left (h p (Finset.mem_filter.1 hp).2) hβ]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun p => exp (β * s p)) (fun p _ => (exp_pos _).le)
            (Finset.mem_univ p₀)) (exp_pos _).le
  calc _ ≤ (Finset.univ.filter (· ∉ A)).card • (exp (-(β * δ)) * ∑ p, exp (β * s p)) :=
        Finset.sum_le_card_nsmul _ _ _ h1
    _ ≤ Fintype.card ι * exp (-(β * δ)) * ∑ p, exp (β * s p) := by
        rw [nsmul_eq_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_filter_le _ _

/-- For a large inverse temperature `K e^{-βδ}` is small. -/
lemma mul_exp_neg_lt {K ε δ β : ℝ} (hK : 0 < K) (hε : 0 < ε) (hδ : 0 < δ)
    (hβ : K / (ε * δ) ≤ β) : 0 < β ∧ K * exp (-(β * δ)) < ε := by
  refine ⟨lt_of_lt_of_le (by positivity) hβ, ?_⟩
  have h1 : K / ε ≤ β * δ := by
    rw [div_le_iff₀ (by positivity)] at hβ
    rw [div_le_iff₀ hε]; linarith
  have h2 : β * δ < exp (β * δ) := by linarith [add_one_le_exp (β * δ)]
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  rw [div_le_iff₀ hε] at h1
  nlinarith

/-- The value and temperature step: a table whose gaps are at least `δ > 0` computes Match3. -/
theorem computes_of_gaps {S : Table M} {δ : ℝ} (hδ : 0 < δ) (h : ∀ r ∈ gaps S, δ ≤ r) :
    ComputesMatch3 S := by
  intro N ε hε
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (Fintype.card (Option (Fin N) × Option (Fin N)) : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    have : 0 < Fintype.card (Option (Fin N) × Option (Fin N)) := Fintype.card_pos
    rw [hK]; exact_mod_cast this
  refine ⟨K / (ε * δ), fun β hβ x i => ?_⟩
  obtain ⟨hβ0, hsmall⟩ := mul_exp_neg_lt hK0 hε hδ hβ
  set s : Option (Fin N) × Option (Fin N) → ℝ := fun p => S (x i) (p.1.map x) (p.2.map x) with hs
  set val : Option (Fin N) × Option (Fin N) → ℝ := fun p =>
    (if p.1.isSome then 1 else 0) * (if p.2.isSome then 1 else 0) with hval
  have hval1 : ∀ p, 0 ≤ val p ∧ val p ≤ 1 := fun p => by
    simp only [hval]; split_ifs <;> norm_num
  have hZ : 0 < ∑ p, exp (β * s p) :=
    Finset.sum_pos (fun p _ => exp_pos _) ⟨(none, none), Finset.mem_univ _⟩
  have hout : headOut S β x i = (∑ p, exp (β * s p) * val p) / ∑ p, exp (β * s p) := rfl
  have hle : ∀ p, exp (β * s p) * val p ≤ exp (β * s p) := fun p =>
    mul_le_of_le_one_right (exp_pos _).le (hval1 p).2
  have h0 : 0 ≤ headOut S β x i := by
    rw [hout]
    exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (exp_pos _).le (hval1 p).1) hZ.le
  constructor
  · rintro ⟨j₁, j₂, hj⟩
    -- the match has the largest score, and all matches have value `1`
    set A : Finset (Option (Fin N) × Option (Fin N)) :=
      Finset.univ.filter fun p => IsMatch (x i) (p.1.map x) (p.2.map x)
    have hm : IsMatch (x i) (some (x j₁)) (some (x j₂)) := ⟨_, _, rfl, rfl, hj⟩
    have g1 : δ ≤ S (x i) (some (x j₁)) (some (x j₂)) - S (x i) none none :=
      h _ (Or.inl ⟨_, _, _, hm, rfl⟩)
    have h1 := softmax_outside s (A := A) (p₀ := (some j₁, some j₂)) (δ := δ) hβ0.le fun p hp => by
      have hp' : ¬ IsMatch (x i) (p.1.map x) (p.2.map x) := by simpa [A] using hp
      change S (x i) (p.1.map x) (p.2.map x) + δ ≤ S (x i) (some (x j₁)) (some (x j₂))
      by_cases h2 : p.1.map x = none ∧ p.2.map x = none
      · rw [h2.1, h2.2]; linarith
      · have := h _ (Or.inr ⟨_, _, _, hp', h2, rfl⟩)
        linarith
    have h2 : 1 - headOut S β x i ≤
        (∑ p with p ∉ A, exp (β * s p)) / ∑ p, exp (β * s p) := by
      rw [hout, one_sub_div hZ.ne', div_le_div_iff_of_pos_right hZ, ← Finset.sum_sub_distrib,
        Finset.sum_filter]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hp
      · have hp' : IsMatch (x i) (p.1.map x) (p.2.map x) := by simpa [A] using hp
        obtain ⟨b, b', e1, e2, -⟩ := hp'
        have : val p = 1 := by
          simp only [hval]
          rw [← Option.isSome_map (f := x) (x := p.1), ← Option.isSome_map (f := x) (x := p.2),
            e1, e2]
          simp
        rw [this]; linarith
      · linarith [mul_nonneg (exp_pos (β * s p)).le (hval1 p).1]
    rw [← hK] at h1
    have h3 : headOut S β x i ≤ 1 := by
      rw [hout, div_le_one hZ]; exact Finset.sum_le_sum fun p _ => hle p
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · intro hj
    -- the blank pair has the largest score, and value `0`
    have hno : ∀ p : Option (Fin N) × Option (Fin N),
        ¬ IsMatch (x i) (p.1.map x) (p.2.map x) := by
      rintro ⟨p, p'⟩ ⟨b, b', e1, e2, e3⟩
      obtain ⟨j₁, -, rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨j₂, -, rfl⟩ := Option.map_eq_some_iff.1 e2
      exact hj ⟨j₁, j₂, e3⟩
    have h1 := softmax_outside s (A := {(none, none)}) (p₀ := (none, none)) (δ := δ) hβ0.le
      fun p hp => by
        have h2 : ¬ (p.1.map x = none ∧ p.2.map x = none) := fun h2 => hp (by
          rw [Finset.mem_singleton]
          exact Prod.ext (Option.map_eq_none_iff.1 h2.1) (Option.map_eq_none_iff.1 h2.2))
        have := h _ (Or.inr ⟨_, _, _, hno p, h2, rfl⟩)
        change S (x i) (p.1.map x) (p.2.map x) + δ ≤ S (x i) none none
        linarith
    have h2 : headOut S β x i ≤ (∑ p with p ∉ ({(none, none)} : Finset _), exp (β * s p)) /
        ∑ p, exp (β * s p) := by
      rw [hout, div_le_div_iff_of_pos_right hZ, Finset.sum_filter]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hp
      · rw [Finset.mem_singleton] at hp
        rw [hp]; simp [hval]
      · exact hle p
    rw [← hK] at h1
    rw [abs_of_nonneg h0]
    linarith

end Table

/-! ### The table of two determinants -/

section Det

variable {M : ℕ}

/-- The query vectors `q_a = (c cos θ, c sin θ, a₁ | -c sin θ, c cos θ, a₂)`, `θ = θ_a`. -/
noncomputable def qDet (M : ℕ) (c a₁ a₂ : ℝ) (a : ZMod M) : Chunked 2 3 :=
  ![![c * cos (ang M a), c * sin (ang M a), a₁], ![-c * sin (ang M a), c * cos (ang M a), a₂]]

/-- The first keys: `(sin θ, cos θ, 0 | -sin θ, -cos θ, 0)` for a token, `(κ, 0 | 0, 0, 0)` for the
blank. -/
noncomputable def kDet (M : ℕ) (κ : Fin 2 → ℝ) : Option (ZMod M) → Chunked 2 3
  | some b => ![![sin (ang M b), cos (ang M b), 0], ![-sin (ang M b), -cos (ang M b), 0]]
  | none => ![![κ 0, κ 1, 0], 0]

/-- The second keys: `(0, 0, cos θ | 0, 0, -sin θ)` for a token, `(u, 0 | (a₁/a₂) u, 0)` for the
blank. -/
noncomputable def kDet' (M : ℕ) (a₁ a₂ : ℝ) (u : Fin 2 → ℝ) : Option (ZMod M) → Chunked 2 3
  | some b => ![![0, 0, cos (ang M b)], ![0, 0, -sin (ang M b)]]
  | none => ![![u 0, u 1, 0], ![a₁ / a₂ * u 0, a₁ / a₂ * u 1, 0]]

/-- The table of the head: the logits are the sum of the determinants of two chunks. -/
noncomputable def detTable (M : ℕ) (c a₁ a₂ : ℝ) (κ u : Fin 2 → ℝ) : Table M :=
  headTable (detForm 2) (qDet M c a₁ a₂) (kDet M κ) (kDet' M a₁ a₂ u)

variable (c a₁ a₂ : ℝ) (κ u : Fin 2 → ℝ)

/-- Two tokens score `c cos(θ_a + θ_b + θ_{b'})`. The axis components of the query do not enter. -/
lemma detTable_tokens (a b b' : ZMod M) : detTable M c a₁ a₂ κ u a (some b) (some b') =
    c * cos (ang M a + ang M b + ang M b') := by
  simp only [detTable, headTable, chunkSum_apply, det3T_apply, det3_eq, Fin.sum_univ_two, qDet,
    kDet, kDet', Matrix.cons_val, cos_add, sin_add]
  ring

/-- The blank pair scores `a₁ (κ ∧ u)` for every query, through the axis component `a₁`. -/
lemma detTable_blank (a : ZMod M) : detTable M c a₁ a₂ κ u a none none =
    a₁ * (κ 0 * u 1 - κ 1 * u 0) := by
  simp only [detTable, headTable, chunkSum_apply, det3T_apply, det3_eq, Fin.sum_univ_two, qDet,
    kDet, kDet', Matrix.cons_val, Pi.zero_apply]
  ring

/-- A token as first key and the blank as second key score `0`. -/
lemma detTable_token_blank (a b : ZMod M) (h : a₂ ≠ 0) :
    detTable M c a₁ a₂ κ u a (some b) none = 0 := by
  simp only [detTable, headTable, chunkSum_apply, det3T_apply, det3_eq, Fin.sum_univ_two, qDet,
    kDet, kDet', Matrix.cons_val]
  field_simp
  ring

/-- The signs of the second chunk of the keys matter. With `k = (sin θ, cos θ, 0 | sin θ, cos θ, 0)`
and `k' = (0, 0, cos θ | 0, 0, sin θ)` two tokens have the same score as in the table, but a token
as first key and the blank as second key score `2 a₁ (k ∧ u)`, not `0`. -/
theorem other_signs (θ θ' : ℝ) (a : ZMod M) (h : a₂ ≠ 0) :
    detForm 2 (qDet M c a₁ a₂ a) ![![sin θ, cos θ, 0], ![sin θ, cos θ, 0]]
        ![![0, 0, cos θ'], ![0, 0, sin θ']] = c * cos (ang M a + θ + θ') ∧
      detForm 2 (qDet M c a₁ a₂ a) ![![sin θ, cos θ, 0], ![sin θ, cos θ, 0]]
        (kDet' M a₁ a₂ u none) = 2 * a₁ * (sin θ * u 1 - cos θ * u 0) := by
  constructor
  · simp only [chunkSum_apply, det3T_apply, det3_eq, Fin.sum_univ_two, qDet, Matrix.cons_val,
      cos_add, sin_add]
    ring
  · simp only [chunkSum_apply, det3T_apply, det3_eq, Fin.sum_univ_two, qDet, kDet',
      Matrix.cons_val]
    field_simp
    ring

/-- The blank as first key and a token as second key score `c cos θ_{b'} (q × κ)`. -/
lemma detTable_blank_token (a b : ZMod M) : detTable M c a₁ a₂ κ u a none (some b) =
    c * (cos (ang M b) * (cos (ang M a) * κ 1 - sin (ang M a) * κ 0)) := by
  simp only [detTable, headTable, chunkSum_apply, det3T_apply, det3_eq, Fin.sum_univ_two, qDet,
    kDet, kDet', Matrix.cons_val, Pi.zero_apply]
  ring

/-- That score is at most `c |κ|`. -/
lemma detTable_blank_token_le (hc : 0 ≤ c) (a b : ZMod M) :
    detTable M c a₁ a₂ κ u a none (some b) ≤ c * √(κ 0 ^ 2 + κ 1 ^ 2) := by
  rw [detTable_blank_token]
  refine mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_le_sqrt ?_)) hc
  have h1 := sin_sq_add_cos_sq (ang M a)
  have h2 : cos (ang M b) ^ 2 ≤ 1 := cos_sq_le_one _
  set C := cos (ang M a)
  set S := sin (ang M a)
  have h3 : (C * κ 1 - S * κ 0) ^ 2 ≤ κ 0 ^ 2 + κ 1 ^ 2 := by
    nlinarith [sq_nonneg (C * κ 0 + S * κ 1)]
  rw [mul_pow]
  nlinarith [sq_nonneg (C * κ 1 - S * κ 0)]

variable {c a₁ a₂ κ u} [NeZero M]

/-- Lower bound for all gaps of the table, for the blank score `B = c (1 + cos(2π/M))/2` and a
bound `K` for the scores with the blank as first key only. -/
lemma detTable_gaps (hM : 4 ≤ M) (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c * (1 + cos (2 * π / M)) / 2) {δ K : ℝ}
    (hK : ∀ a b, detTable M c a₁ a₂ κ u a none (some b) ≤ K)
    (hδ1 : δ ≤ c * (1 - cos (2 * π / M)) / 2) (hδ2 : δ ≤ c * (1 + cos (2 * π / M)) / 2 - K) :
    ∀ r ∈ gaps (detTable M c a₁ a₂ κ u), δ ≤ r := by
  have h0 := cos_nonneg_of_four_le hM
  rintro r (⟨a, p, p', ⟨b, b', rfl, rfl, h⟩, rfl⟩ | ⟨a, p, p', h, h', rfl⟩)
  · rw [detTable_tokens, detTable_blank, cos_of_match h, hB]
    linarith
  · rw [detTable_blank, hB]
    rcases p with _ | b <;> rcases p' with _ | b'
    · exact absurd ⟨rfl, rfl⟩ h'
    · linarith [hK a b']
    · rw [detTable_token_blank _ _ _ _ _ _ _ h2]
      nlinarith
    · rw [detTable_tokens]
      have h3 : a + b + b' ≠ 0 := fun h3 => h ⟨b, b', rfl, rfl, h3⟩
      nlinarith [cos_of_not_match (by omega : 2 ≤ M) h3]

/-- The gap between a match and the blank pair, `c (1 - cos(2π/M))/2`, is one of the gaps. It is
half the gap between a match and the nearest non-match. -/
lemma detTable_half_gap
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c * (1 + cos (2 * π / M)) / 2) :
    c * (1 - cos (2 * π / M)) / 2 ∈ gaps (detTable M c a₁ a₂ κ u) := by
  refine Or.inl ⟨0, some 0, some 0, ⟨0, 0, rfl, rfl, by simp⟩, ?_⟩
  rw [detTable_tokens, detTable_blank, cos_of_match (by simp), hB]
  ring

/-- **Proposition 3.6**, separation: for `M ≥ 4` and any `κ` with `|κ| < B/c`, where
`B = c (1 + cos(2π/M))/2` is the score of the blank pair, all gaps are positive. So for every query
the matches are above the blank pair, and the blank pair is above every other entry. -/
theorem match3_separates (hM : 4 ≤ M) (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c * (1 + cos (2 * π / M)) / 2)
    (hκ : √(κ 0 ^ 2 + κ 1 ^ 2) < (1 + cos (2 * π / M)) / 2) :
    (∃ δ > 0, ∀ r ∈ gaps (detTable M c a₁ a₂ κ u), δ ≤ r) ∧
      ComputesMatch3 (detTable M c a₁ a₂ κ u) := by
  have h1 := cos_lt_one_of_two_le (by omega : 2 ≤ M)
  have hδ : 0 < min (c * (1 - cos (2 * π / M)) / 2)
      (c * (1 + cos (2 * π / M)) / 2 - c * √(κ 0 ^ 2 + κ 1 ^ 2)) :=
    lt_min (by nlinarith) (by nlinarith)
  have h3 := detTable_gaps hM hc h2 hB (detTable_blank_token_le c a₁ a₂ κ u hc.le)
    (min_le_left _ _) (min_le_right _ _)
  exact ⟨⟨_, hδ, h3⟩, computes_of_gaps hδ h3⟩

/-- **Proposition 3.6**, margin for `M ≥ 5`: if `|κ| ≤ cos(2π/M)`, the margin of the table is half
the gap `c (1 - cos(2π/M))` between a match and the nearest non-match. -/
theorem match3_margin (hM : 5 ≤ M) (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c * (1 + cos (2 * π / M)) / 2)
    (hκ : √(κ 0 ^ 2 + κ 1 ^ 2) ≤ cos (2 * π / M)) :
    HasMargin (detTable M c a₁ a₂ κ u) (c * (1 - cos (2 * π / M)) / 2) :=
  ⟨detTable_half_gap hB, detTable_gaps (by omega) hc h2 hB
    (detTable_blank_token_le c a₁ a₂ κ u hc.le) le_rfl (by nlinarith)⟩

/-- The gap between a match and the nearest non-match among pairs of tokens is
`c (1 - cos(2π/M))`: this value is attained, and no pair of tokens that is not a match comes
closer. -/
theorem match3_nearest (hM : 2 ≤ M) (hc : 0 < c) (a : ZMod M) :
    IsLeast {r | ∃ b b' d d' : ZMod M, a + b + b' = 0 ∧ a + d + d' ≠ 0 ∧
      r = detTable M c a₁ a₂ κ u a (some b) (some b') -
        detTable M c a₁ a₂ κ u a (some d) (some d')} (c * (1 - cos (2 * π / M))) := by
  constructor
  · have : Fact (1 < M) := ⟨by omega⟩
    refine ⟨-a, 0, -a, 1, by simp, by simp, ?_⟩
    rw [detTable_tokens, detTable_tokens, cos_of_match (by simp)]
    have h1 : cos (ang M a + ang M (-a) + ang M 1) = cos (2 * π / M) := by
      have h2 : cos (ang M a + ang M (-a) + ang M (0 : ZMod M)) = 1 := cos_of_match (by simp)
      have h3 : ang M (0 : ZMod M) = 0 := by simp [ang]
      have h4 : ang M (1 : ZMod M) = 2 * π / M := by simp [ang, ZMod.val_one]
      rw [h3, add_zero] at h2
      have h5 : sin (ang M a + ang M (-a)) = 0 := by
        have := sin_sq_add_cos_sq (ang M a + ang M (-a))
        rw [h2] at this
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
      rw [cos_add, h2, h4, h5]; ring
    rw [h1]; ring
  · rintro r ⟨b, b', d, d', h1, h2, rfl⟩
    rw [detTable_tokens, detTable_tokens, cos_of_match h1]
    nlinarith [cos_of_not_match hM h2]

/-- The four angles for `M = 4`. -/
lemma ang_four (a : ZMod 4) : (cos (ang 4 a) = 1 ∧ sin (ang 4 a) = 0) ∨
    (cos (ang 4 a) = 0 ∧ sin (ang 4 a) = 1) ∨ (cos (ang 4 a) = -1 ∧ sin (ang 4 a) = 0) ∨
      (cos (ang 4 a) = 0 ∧ sin (ang 4 a) = -1) := by
  have h : ang 4 a = a.val * (π / 2) := by rw [ang]; push_cast; ring
  rw [h]
  have h4 : a.val < 4 := ZMod.val_lt a
  generalize a.val = k at h4
  interval_cases k
  · left; simp
  · right; left; simp
  · right; right; left
    rw [show ((2 : ℕ) : ℝ) * (π / 2) = π by push_cast; ring]; simp
  · right; right; right
    rw [show ((3 : ℕ) : ℝ) * (π / 2) = π / 2 + π by push_cast; ring, sin_add_pi, cos_add_pi]; simp

/-- **Proposition 3.6**, `M = 4`: the margin is `c/2 - c max(|κ₁|, |κ₂|)`. It is `B - c|κ|`, the
lower bound in the paper, if `κ` lies on a coordinate axis, and larger for the other directions
of `κ`. -/
theorem match3_margin_four (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c / 2) :
    HasMargin (detTable 4 c a₁ a₂ κ u) (c / 2 - c * max |κ 0| |κ 1|) := by
  have h4 : cos (2 * π / (4 : ℕ)) = 0 := by
    rw [show 2 * π / ((4 : ℕ) : ℝ) = π / 2 by push_cast; ring, cos_pi_div_two]
  have hK : ∀ a b, detTable 4 c a₁ a₂ κ u a none (some b) ≤ c * max |κ 0| |κ 1| := by
    intro a b
    rw [detTable_blank_token]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have m1 := le_max_left |κ 0| |κ 1|
    have m2 := le_max_right |κ 0| |κ 1|
    have n1 := abs_le.1 (le_refl |κ 0|)
    have n2 := abs_le.1 (le_refl |κ 1|)
    have n0 := (abs_nonneg _).trans m1
    rcases ang_four a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases ang_four b with ⟨hb, -⟩ | ⟨hb, -⟩ | ⟨hb, -⟩ | ⟨hb, -⟩ <;>
        rw [ha, ha', hb] <;> linarith [n1.1, n1.2, n2.1, n2.2]
  have a0 : ang 4 (0 : ZMod 4) = 0 := by simp [ang]
  have a1 : ang 4 (1 : ZMod 4) = π / 2 := by
    have : (1 : ZMod 4).val = 1 := rfl
    rw [ang, this]; push_cast; ring
  have a2 : ang 4 (2 : ZMod 4) = π := by
    have : (2 : ZMod 4).val = 2 := rfl
    rw [ang, this]; push_cast; ring
  constructor
  · -- the query `0` or `1` and the second key `0` or `2` attain the bound
    have key : ∀ a b, detTable 4 c a₁ a₂ κ u a none (some b) = c * max |κ 0| |κ 1| →
        c / 2 - c * max |κ 0| |κ 1| ∈ gaps (detTable 4 c a₁ a₂ κ u) := fun a b hab => by
      refine Or.inr ⟨a, none, some b, ?_, by simp, ?_⟩
      · rintro ⟨b, b', h, -⟩; exact absurd h (by simp)
      · rw [detTable_blank, hB, hab]
    rcases max_choice |κ 0| |κ 1| with h | h <;> rw [h] at key ⊢
    · rcases abs_choice (κ 0) with h' | h' <;> rw [h'] at key ⊢
      · exact key 1 2 (by rw [detTable_blank_token, a1, a2]; simp)
      · exact key 1 0 (by rw [detTable_blank_token, a1, a0]; simp)
    · rcases abs_choice (κ 1) with h' | h' <;> rw [h'] at key ⊢
      · exact key 0 0 (by rw [detTable_blank_token, a0]; simp)
      · exact key 0 2 (by rw [detTable_blank_token, a0, a2]; simp)
  · refine detTable_gaps le_rfl hc h2 (by rw [hB, h4]; ring) hK ?_ (by rw [h4]; linarith)
    rw [h4]
    have : 0 ≤ c * max |κ 0| |κ 1| :=
      mul_nonneg hc.le ((abs_nonneg _).trans (le_max_left _ _))
    linarith

/-- For `M = 4` the value `c/2 - c|κ|` is a lower bound for the margin. -/
theorem match3_margin_four_ge (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c / 2) :
    ∀ r ∈ gaps (detTable 4 c a₁ a₂ κ u), c / 2 - c * √(κ 0 ^ 2 + κ 1 ^ 2) ≤ r := by
  intro r hr
  refine le_trans ?_ ((match3_margin_four hc h2 hB).2 hr)
  have h1 : max |κ 0| |κ 1| ≤ √(κ 0 ^ 2 + κ 1 ^ 2) :=
    max_le (abs_le_sqrt (by nlinarith [sq_nonneg (κ 1)]))
      (abs_le_sqrt (by nlinarith [sq_nonneg (κ 0)]))
  linarith [mul_le_mul_of_nonneg_left h1 hc.le]

/-- **Proposition 3.6** (Match3 with two determinants), existence. For every `M ≥ 4` there are
vectors `q`, `k`, `k'` in `ℝ⁶` for which the head with the sum of two chunk determinants as logits
separates matches from non-matches and computes Match3. For `M ≥ 5` its margin is half the gap
`c (1 - cos(2π/M))` between a match and the nearest non-match. For `M = 4` the margin is positive
and can be made arbitrarily close to half the gap, which is `c/2`. -/
theorem match3_two_determinants (hM : 4 ≤ M) (hc : 0 < c) :
    (5 ≤ M → ∃ (q : ZMod M → Chunked 2 3) (k k' : Option (ZMod M) → Chunked 2 3),
      HasMargin (headTable (detForm 2) q k k') (c * (1 - cos (2 * π / M)) / 2) ∧
      0 < c * (1 - cos (2 * π / M)) / 2 ∧ ComputesMatch3 (headTable (detForm 2) q k k')) ∧
    (M = 4 → ∀ ε > 0, ∃ (q : ZMod M → Chunked 2 3) (k k' : Option (ZMod M) → Chunked 2 3),
      ∃ δ, 0 < δ ∧ c * (1 - cos (2 * π / M)) / 2 - ε < δ ∧
        HasMargin (headTable (detForm 2) q k k') δ ∧
        ComputesMatch3 (headTable (detForm 2) q k k')) := by
  constructor
  · intro hM5
    have h0 := cos_pos_of_five_le hM5
    have h1 := cos_lt_one_of_two_le (by omega : 2 ≤ M)
    set C := cos (2 * π / M) with hC
    have hB : (1 : ℝ) * ((![C, 0] : Fin 2 → ℝ) 0 * (![0, c * (1 + C) / 2 / C] : Fin 2 → ℝ) 1 -
        (![C, 0] : Fin 2 → ℝ) 1 * (![0, c * (1 + C) / 2 / C] : Fin 2 → ℝ) 0) =
        c * (1 + C) / 2 := by
      simp only [Matrix.cons_val]; field_simp; ring
    have hκ : √((![C, 0] : Fin 2 → ℝ) 0 ^ 2 + (![C, 0] : Fin 2 → ℝ) 1 ^ 2) = C := by
      simp [sqrt_sq h0.le]
    refine ⟨_, _, _, match3_margin (a₁ := 1) (a₂ := 1) hM5 hc one_ne_zero hB hκ.le,
      by nlinarith, (match3_separates hM hc one_ne_zero hB ?_).2⟩
    rw [hκ]; linarith
  · rintro rfl ε hε
    have h4 : cos (2 * π / (4 : ℕ)) = 0 := by
      rw [show 2 * π / ((4 : ℕ) : ℝ) = π / 2 by push_cast; ring, cos_pi_div_two]
    set r : ℝ := min (1 / 4) (ε / (2 * c)) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 / 4 := min_le_left _ _
    have hr2 : c * r ≤ ε / 2 := by
      calc c * r ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
        _ = ε / 2 := by field_simp
    have hB : (1 : ℝ) * ((![r, 0] : Fin 2 → ℝ) 0 * (![0, c / 2 / r] : Fin 2 → ℝ) 1 -
        (![r, 0] : Fin 2 → ℝ) 1 * (![0, c / 2 / r] : Fin 2 → ℝ) 0) = c / 2 := by
      simp only [Matrix.cons_val]; field_simp; ring
    have hm := match3_margin_four (a₁ := 1) (a₂ := 1) hc one_ne_zero hB
    have hmax : max |(![r, 0] : Fin 2 → ℝ) 0| |(![r, 0] : Fin 2 → ℝ) 1| = r := by
      simp [abs_of_pos hr0, hr0.le]
    rw [hmax] at hm
    have hδ : 0 < c / 2 - c * r := by nlinarith
    refine ⟨_, _, _, c / 2 - c * r, hδ, ?_, hm, computes_of_gaps hδ hm.2⟩
    rw [h4]; linarith

/-! ### Width seven -/

/-- `ℝ⁶` as the first six coordinates of `ℝ⁷`. -/
def pad (x : Chunked 2 3) : Fin 7 → ℝ := ![x 0 0, x 0 1, x 0 2, x 1 0, x 1 1, x 1 2, 0]

/-- The sum of two chunk determinants on `ℝ⁷`. The seventh coordinate lies in no chunk. -/
def detForm7 : Tri (Fin 7 → ℝ) :=
  Tri.of (fun x y z => det3 ![x 0, x 1, x 2] ![y 0, y 1, y 2] ![z 0, z 1, z 2] +
      det3 ![x 3, x 4, x 5] ![y 3, y 4, y 5] ![z 3, z 4, z 5])
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.add_apply]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.add_apply]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.add_apply]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring)

omit [NeZero M] in
/-- **Proposition 3.6**, width `d = 7`: the head in `ℝ⁷` with the padded vectors has the same table,
so everything above holds for it too. -/
theorem match3_width_seven (q : ZMod M → Chunked 2 3) (k k' : Option (ZMod M) → Chunked 2 3) :
    headTable detForm7 (fun a => pad (q a)) (fun p => pad (k p)) (fun p => pad (k' p)) =
      headTable (detForm 2) q k k' := by
  funext a p p'
  have h : ∀ x y z : Chunked 2 3, detForm7 (pad x) (pad y) (pad z) = detForm 2 x y z :=
    fun x y z => by
      change det3 _ _ _ + det3 _ _ _ = _
      simp only [chunkSum_apply, det3T_apply, Fin.sum_univ_two, det3_eq, pad, Matrix.cons_val]
  exact h _ _ _

/-- **Proposition 3.6**, existence at width `d = 7`: the statement of `match3_two_determinants` for
the sum of two chunk determinants on `ℝ⁷`. -/
theorem match3_two_determinants_seven (hM : 4 ≤ M) (hc : 0 < c) :
    (5 ≤ M → ∃ (q : ZMod M → Fin 7 → ℝ) (k k' : Option (ZMod M) → Fin 7 → ℝ),
      HasMargin (headTable detForm7 q k k') (c * (1 - cos (2 * π / M)) / 2) ∧
      0 < c * (1 - cos (2 * π / M)) / 2 ∧ ComputesMatch3 (headTable detForm7 q k k')) ∧
    (M = 4 → ∀ ε > 0, ∃ (q : ZMod M → Fin 7 → ℝ) (k k' : Option (ZMod M) → Fin 7 → ℝ),
      ∃ δ, 0 < δ ∧ c * (1 - cos (2 * π / M)) / 2 - ε < δ ∧
        HasMargin (headTable detForm7 q k k') δ ∧
        ComputesMatch3 (headTable detForm7 q k k')) := by
  obtain ⟨h5, h4⟩ := match3_two_determinants hM hc
  constructor
  · intro h
    obtain ⟨q, k, k', h⟩ := h5 h
    exact ⟨_, _, _, (match3_width_seven q k k').symm ▸ h⟩
  · intro h ε hε
    obtain ⟨q, k, k', h⟩ := h4 h ε hε
    exact ⟨_, _, _, (match3_width_seven q k k').symm ▸ h⟩

/-! ### The vectors in the proof of Roy et al. -/

/-- The table of the vectors in the proof of Theorem 5.1 of Roy et al., as the paper's script
`match3_constructions.py` has them, scored by the sum of two chunk determinants on `ℝ⁷` alone. The
query is `(c cos θ, c sin θ, 0 | -c sin θ, c cos θ, 0 | c)`, the token keys are as in `kDet` and
`kDet'`, and both blank keys are the seventh basis vector. -/
noncomputable def royTable (M : ℕ) (c : ℝ) : Table M :=
  headTable detForm7
    (fun a => ![c * cos (ang M a), c * sin (ang M a), 0, -c * sin (ang M a), c * cos (ang M a), 0,
      c])
    (fun p => p.elim (Pi.single 6 1)
      fun b => ![sin (ang M b), cos (ang M b), 0, -sin (ang M b), -cos (ang M b), 0, 0])
    (fun p => p.elim (Pi.single 6 1) fun b => ![0, 0, cos (ang M b), 0, 0, -sin (ang M b), 0])

omit [NeZero M] in
/-- "A correction to Theorem 5.1 of Roy et al.": two tokens have the score `c cos(θ + θ' + θ'')`,
and every pair with a blank scores `0`, because the seventh coordinate lies in no chunk. The proof
gives the blank pair the score `⟨q, k_blank⟩ = c` instead. -/
theorem royTable_scores (c : ℝ) (a : ZMod M) :
    (∀ b b', royTable M c a (some b) (some b') = c * cos (ang M a + ang M b + ang M b')) ∧
      ∀ p p', p = none ∨ p' = none → royTable M c a p p' = 0 := by
  have h : ∀ x y z, detForm7 x y z = det3 ![x 0, x 1, x 2] ![y 0, y 1, y 2] ![z 0, z 1, z 2] +
      det3 ![x 3, x 4, x 5] ![y 3, y 4, y 5] ![z 3, z 4, z 5] := fun _ _ _ => rfl
  constructor
  · intro b b'
    simp only [royTable, headTable, h, det3_eq, Option.elim, Matrix.cons_val, cos_add, sin_add]
    ring
  · rintro (_ | b) (_ | b') hp
    · simp [royTable, headTable, h, det3_eq]
    · simp [royTable, headTable, h, det3_eq]
    · simp [royTable, headTable, h, det3_eq]
    · simp at hp

omit [NeZero M] in
/-- With these vectors the head answers "match" as soon as one pair of tokens has a positive score,
whether it is a match or not: the output is within `ε` of `1` for a large inverse temperature. -/
theorem royTable_answers_match (hc : 0 < c) {N : ℕ} (x : Fin N → ZMod M) (i : Fin N)
    (h : ∃ j₁ j₂, 0 < cos (ang M (x i) + ang M (x j₁) + ang M (x j₂))) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, |headOut (royTable M c) β x i - 1| < ε := by
  classical
  obtain ⟨j₁, j₂, hj⟩ := h
  have hδ := mul_pos hc hj
  set δ := c * cos (ang M (x i) + ang M (x j₁) + ang M (x j₂)) with hδ'
  have hK0 : (0 : ℝ) < Fintype.card (Option (Fin N) × Option (Fin N)) :=
    Nat.cast_pos.2 Fintype.card_pos
  refine ⟨Fintype.card (Option (Fin N) × Option (Fin N)) / (ε * δ), fun β hβ => ?_⟩
  obtain ⟨hβ0, hsmall⟩ := mul_exp_neg_lt hK0 hε hδ hβ
  -- the pairs of tokens have value `1`, and the other pairs score `0`
  have h1 := softmax_outside
    (fun p : Option (Fin N) × Option (Fin N) => royTable M c (x i) (p.1.map x) (p.2.map x))
    (A := Finset.univ.filter fun p => p.1.isSome ∧ p.2.isSome) (p₀ := (some j₁, some j₂)) (δ := δ)
    hβ0.le fun p hp => by
      have h0 : p.1.map x = none ∨ p.2.map x = none := by
        rcases p with ⟨_ | _, _ | _⟩ <;> simp at hp ⊢
      rw [(royTable_scores c _).2 _ _ h0, zero_add]
      exact ((royTable_scores c _).1 _ _).ge
  have hZ : 0 < ∑ p : Option (Fin N) × Option (Fin N),
      exp (β * royTable M c (x i) (p.1.map x) (p.2.map x)) :=
    Finset.sum_pos (fun p _ => exp_pos _) ⟨(none, none), Finset.mem_univ _⟩
  have h2 : 1 - headOut (royTable M c) β x i =
      (∑ p : Option (Fin N) × Option (Fin N) with
        p ∉ Finset.univ.filter fun p : Option (Fin N) × Option (Fin N) => p.1.isSome ∧ p.2.isSome,
        exp (β * royTable M c (x i) (p.1.map x) (p.2.map x))) /
      ∑ p : Option (Fin N) × Option (Fin N),
        exp (β * royTable M c (x i) (p.1.map x) (p.2.map x)) := by
    rw [headOut, one_sub_div hZ.ne', ← Finset.sum_sub_distrib, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨_ | _, _ | _⟩ <;> simp
  rw [abs_sub_comm, h2, abs_of_nonneg (by positivity)]
  exact h1.trans_lt hsmall

omit [NeZero M] in
/-- "A correction to Theorem 5.1 of Roy et al.": for `M ≥ 5` the head with these vectors and the two
determinants alone does not compute Match3. On the tokens `0, 1` it answers "match" at the second
position, where the sums `x_i + x_{j₁} + x_{j₂}` are `1`, `2` and `3`. -/
theorem royTable_not_computes (hM : 5 ≤ M) (hc : 0 < c) : ¬ ComputesMatch3 (royTable M c) := by
  intro h
  have : Fact (1 < M) := ⟨by omega⟩
  obtain ⟨β₁, h1⟩ := h 2 (1 / 2) (by norm_num)
  obtain ⟨β₂, h2⟩ := royTable_answers_match (M := M) hc ![0, 1] 1 ⟨0, 0, by
    simpa [ang, ZMod.val_one] using cos_pos_of_five_le hM⟩ (ε := 1 / 2) (by norm_num)
  have h3 := (h1 _ (le_max_left β₁ β₂) ![0, 1] 1).2 (by
    have hne : ∀ n : ℕ, 0 < n → n < 5 → (n : ZMod M) ≠ 0 := fun n h0 h5 h => by
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd h0 h) (by omega)
    have e1 := hne 1 (by norm_num) (by norm_num)
    have e2 := hne 2 (by norm_num) (by norm_num)
    have e3 := hne 3 (by norm_num) (by norm_num)
    push_cast at e1 e2 e3
    simp only [not_exists, Fin.forall_fin_two, Matrix.cons_val]
    exact ⟨⟨fun hj => e1 (by linear_combination hj), fun hj => e2 (by linear_combination hj)⟩,
      fun hj => e2 (by linear_combination hj), fun hj => e3 (by linear_combination hj)⟩)
  have h4 := h2 _ (le_max_right β₁ β₂)
  rw [abs_lt] at h3 h4
  linarith [h3.2, h4.1]

end Det

/-! ### One chunk of `φ` -/

section Phi

variable {M : ℕ}

/-- A vector of `ℝ⁷` with axis coordinate `s` and the complex coordinates `z₁`, `z₂`, `z₃`. -/
noncomputable def vec7 (s : ℝ) (z₁ z₂ z₃ : ℂ) : Fin 7 → ℝ :=
  ![s, z₁.re, z₂.re, z₁.im, z₃.re, z₃.im, z₂.im]

lemma vec7_zero (s : ℝ) (z₁ z₂ z₃ : ℂ) : vec7 s z₁ z₂ z₃ 0 = s := rfl

lemma zc_vec7 (s : ℝ) (z₁ z₂ z₃ : ℂ) : zc (vec7 s z₁ z₂ z₃) = ![z₁, z₂, z₃] := by
  funext k
  fin_cases k <;> apply Complex.ext <;> simp [zc, vec7]

/-- The table of a head of width `7` with the 3-form `φ`: tokens of the query, first key and second
key lie in the three planes, the axis component of the query is `1`, and the two blank keys are `1`
and `iB` in the first plane. -/
noncomputable def phiTable (M : ℕ) (c B : ℝ) : Table M :=
  headTable phiT (fun a => vec7 1 (c * Complex.exp (ang M a * Complex.I)) 0 0)
    (fun p => p.elim (vec7 0 1 0 0) fun b => vec7 0 0 (Complex.exp (ang M b * Complex.I)) 0)
    (fun p => p.elim (vec7 0 (B * Complex.I) 0 0)
      fun b => vec7 0 0 0 (Complex.exp (ang M b * Complex.I)))

/-- After Proposition 3.6: one chunk of `φ` realizes the table. The tokens are scored by `Re Ω`, the
blank pair by `e⁰ ∧ ω`, and every mixed pair scores `0`. -/
theorem phiTable_scores (c B : ℝ) (a : ZMod M) :
    (∀ b b', phiTable M c B a (some b) (some b') = c * cos (ang M a + ang M b + ang M b')) ∧
      phiTable M c B a none none = B ∧ (∀ b, phiTable M c B a (some b) none = 0) ∧
      ∀ b, phiTable M c B a none (some b) = 0 := by
  refine ⟨fun b b' => ?_, ?_, fun b => ?_, fun b => ?_⟩ <;>
    simp only [phiTable, headTable, phiT_apply, phi_split, e0omega, reOmega, Omega_eq, omega,
      omegaC, zc_vec7, vec7_zero, Option.elim, Fin.sum_univ_three, Matrix.cons_val]
  · simp only [zero_mul, mul_zero, map_zero, sub_zero, add_zero, Complex.zero_re, zero_add]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    have e : ang M a * Complex.I + (ang M b * Complex.I + ang M b' * Complex.I) =
        ((ang M a + ang M b + ang M b' : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · simp
    ring
  · simp
  · simp

/-- For every `M ≥ 4` a head of width `7` with one chunk of `φ` has a table whose margin is half
the gap `c (1 - cos(2π/M))`, and it computes Match3. -/
theorem match3_phi [NeZero M] (hM : 4 ≤ M) {c : ℝ} (hc : 0 < c) :
    HasMargin (phiTable M c (c * (1 + cos (2 * π / M)) / 2)) (c * (1 - cos (2 * π / M)) / 2) ∧
      ComputesMatch3 (phiTable M c (c * (1 + cos (2 * π / M)) / 2)) := by
  have h0 := cos_nonneg_of_four_le hM
  have h1 := cos_lt_one_of_two_le (by omega : 2 ≤ M)
  have hS := phiTable_scores (M := M) c (c * (1 + cos (2 * π / M)) / 2)
  have hm : HasMargin (phiTable M c (c * (1 + cos (2 * π / M)) / 2))
      (c * (1 - cos (2 * π / M)) / 2) := by
    constructor
    · refine Or.inl ⟨0, some 0, some 0, ⟨0, 0, rfl, rfl, by simp⟩, ?_⟩
      rw [(hS 0).1, (hS 0).2.1, cos_of_match (by simp)]
      ring
    · rintro r (⟨a, p, p', ⟨b, b', rfl, rfl, h⟩, rfl⟩ | ⟨a, p, p', h, h', rfl⟩)
      · rw [(hS a).1, (hS a).2.1, cos_of_match h]
        linarith
      · rw [(hS a).2.1]
        rcases p with _ | b <;> rcases p' with _ | b'
        · exact absurd ⟨rfl, rfl⟩ h'
        · rw [(hS a).2.2.2]; nlinarith
        · rw [(hS a).2.2.1]; nlinarith
        · rw [(hS a).1]
          have h3 : a + b + b' ≠ 0 := fun h3 => h ⟨b, b', rfl, rfl, h3⟩
          nlinarith [cos_of_not_match (by omega : 2 ≤ M) h3]
  exact ⟨hm, computes_of_gaps (by nlinarith) hm.2⟩

end Phi

end RotationsNotOrientation
