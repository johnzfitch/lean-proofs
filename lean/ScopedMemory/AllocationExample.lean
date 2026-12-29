/-
"Scoped Spectral Memory", Section 5.5, the example. The levels are those of Section 5.3 at the
spans of Appendix B: `k = 1.9`, `λ = 0.5` for the user level and `k = 1.75`, `λ = 0.3` for the
role level, both at `L = log 1000`, `k = 1.5`, `λ = 0.1` for the project level and `k = 1.5`, `λ =
0.01` for the session level, both at `L = log 100`. The model level has `λ = ∞`.

The rule first keeps `0, 2, 2, 3, 4` modes, and the next tokens go to the role level, to the
session level and to the user level. The bounds for the eigenvalues come from the library
`KernelCertificates`. The one fidelity that is not there is `F_5` of the session level. It is
small, because the sum of all eigenvalues is `2^{-k} L`.
-/
import KernelCertificates.ScopedTables
import ScopedMemory.Allocation

namespace ScopedMemory

open EichlerKernel KernelCertificates

/-- The user level: `k = 1.9`, `λ = 0.5`, `L = log 1000`. -/
noncomputable def userScope : Scope where
  k := 19 / 10
  lam := 0.5
  L := Real.log 1000
  k_pos := by norm_num
  lam_pos := by norm_num
  L_pos := Real.log_pos (by norm_num)

/-- The role level: `k = 1.75`, `λ = 0.3`, `L = log 1000`. -/
noncomputable def roleScope : Scope where
  k := 7 / 4
  lam := 0.3
  L := Real.log 1000
  k_pos := by norm_num
  lam_pos := by norm_num
  L_pos := Real.log_pos (by norm_num)

/-- The project level: `k = 1.5`, `λ = 0.1`, `L = log 100`. -/
noncomputable def projectScope : Scope where
  k := 3 / 2
  lam := 0.1
  L := Real.log 100
  k_pos := by norm_num
  lam_pos := by norm_num
  L_pos := Real.log_pos (by norm_num)

/-- The session level: `k = 1.5`, `λ = 0.01`, `L = log 100`. -/
noncomputable def sessionScope : Scope where
  k := 3 / 2
  lam := 0.01
  L := Real.log 100
  k_pos := by norm_num
  lam_pos := by norm_num
  L_pos := Real.log_pos (by norm_num)

/-- The five levels of Section 5.3: model, user, role, project, session. -/
noncomputable def exampleLevels : Fin 5 → Option Scope :=
  ![none, some userScope, some roleScope, some projectScope, some sessionScope]

/-- The fidelities of a scope, with the interval `[0, L]` in the place of `[-L, 0]`. -/
lemma Scope.F_eq (s : Scope) (n : ℕ) : s.F n = fid (sigma s.k 0 0 s.L n) s.lam := by
  have h := sigma_translate s.k_pos s.neg_L_lt 0 s.L n
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, neg_add_cancel, zero_add] at h
  rw [F, σ, h]

lemma resolved_eq {l : Option Scope} {N : ℕ} (h : ∀ n, 1 / 2 ≤ levelF l n ↔ n < N) :
    resolved l = N :=
  Nat.eq_of_lt_succ_of_not_lt
    (Nat.lt_succ_of_le (not_lt.1 fun h1 => absurd ((h N).1 ((half_le_levelF_iff l N).2 h1))
      (lt_irrefl N)))
    fun h1 => absurd ((half_le_levelF_iff l _).1 ((h _).2 h1)) (lt_irrefl _)

/-- **The resolved modes of the example**: none at the model level, two each at the user level and
the role level, three at the project level, four at the session level. -/
theorem example_resolved : (fun i => resolved (exampleLevels i)) = ![0, 2, 2, 3, 4] := by
  funext i
  fin_cases i
  · exact resolved_eq fun n => by
      simp [exampleLevels, levelF]
  · exact resolved_eq fun n => by
      change 1 / 2 ≤ userScope.F n ↔ _
      rw [Scope.F_eq]; exact user_level.2.2.2 n
  · exact resolved_eq fun n => by
      change 1 / 2 ≤ roleScope.F n ↔ _
      rw [Scope.F_eq]; exact role_level.2.2 n
  · exact resolved_eq fun n => by
      change 1 / 2 ≤ projectScope.F n ↔ _
      rw [Scope.F_eq]; exact project_level.2.2.2 n
  · exact resolved_eq fun n => by
      change 1 / 2 ≤ sessionScope.F n ↔ _
      rw [Scope.F_eq]; exact session_level.2.2.2 n

/-! ### The next three tokens -/

lemma project_next : projectScope.F 3 < 0.2 := by
  rw [Scope.F_eq]
  have h := (abs_le.1 next_tokens.2.2.2.1).2
  change ptFid (Real.log 100) 0.1 3 < 0.2
  norm_num at h ⊢
  linarith

lemma user_next : 0.32 < userScope.F 2 := by
  rw [Scope.F_eq]
  have h := (abs_le.1 next_tokens.2.2.1).1
  change 0.32 < fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5
  norm_num at h ⊢
  linarith

lemma user_lt_session : userScope.F 2 < sessionScope.F 4 := by
  rw [Scope.F_eq, Scope.F_eq]
  exact next_tokens.2.2.2.2.2.1

lemma session_lt_role : sessionScope.F 4 < roleScope.F 2 := by
  rw [Scope.F_eq, Scope.F_eq]
  exact next_tokens.2.2.2.2.2.2

lemma role_next : roleScope.F 3 < 0.26 := by
  rw [Scope.F_eq]
  have h := sigma_roleLevel.2.2.2
  refine (fid_bounds (lam := 0.3) (by norm_num) (by norm_num) h).2.trans_lt ?_
  norm_num

/-- `F_5 < 0.2` at the session level, from the sum of all eigenvalues. -/
lemma session_next : sessionScope.F 5 < 0.2 := by
  rw [Scope.F_eq]
  obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_ptLogHundred
  have hL : 0 < Real.log 100 := Real.log_pos (by norm_num)
  have hk : (0 : ℝ) < 3 / 2 := by norm_num
  have h1 := sum_le_hasSum (Finset.range 6) (fun n _ => (sigma_pos hk hL 0 n).le)
    (hasSum_sigma_zero hk hL)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  have h2 : (2 : ℝ) ^ (-(3 / 2) : ℝ) * Real.log 100 ≤ 1.6283 := by
    have b := two_rpow_three_halves_bounds
    have b0 : (0 : ℝ) < 2 ^ (3 / 2 : ℝ) := by positivity
    have b1 : Real.log 100 ≤ 4.6051701870 := ptLogHundred_length
    rw [Real.rpow_neg two_pos.le, inv_mul_eq_div, div_le_iff₀ b0]
    nlinarith [b.1]
  have h3 : sigma (3 / 2) 0 0 (Real.log 100) 5 ≤ 0.002 := by
    linarith [a0.1, a1.1, a2.1, a3.1, a4.1]
  have h4 := fid_bounds (lam := 0.01) (by norm_num) le_rfl ⟨(sigma_pos hk hL 0 5).le, h3⟩
  refine h4.2.trans_lt ?_
  norm_num

/-- One step of the rule when the next mode of level `i` has a higher fidelity than the next modes
of all other levels: if `m` is the only allocation of `B` tokens, then `m` with one more token at
`i` is the only allocation of `B + 1` tokens. -/
lemma rule_succ {F : Fin 5 → ℕ → ℝ} {r m m' : Fin 5 → ℕ} (h : IsHierarchy F r) {B : ℕ}
    (hB : ∑ i, r i ≤ B) (hm : ∀ m', Rule F r m' ∧ ∑ i, m' i = B ↔ m' = m) (i : Fin 5)
    (hi : ∀ j ≠ i, F j (m j) < F i (m i)) (hm' : Function.update m i (m i + 1) = m') :
    ∀ n, Rule F r n ∧ ∑ i, n i = B + 1 ↔ n = m' := by
  have h1 := (hm m).2 rfl
  have hr := IsHierarchy.le_of_rule h1.1
  refine fun n => ⟨fun hn => ?_, ?_⟩
  · obtain ⟨hn, hs⟩ := hn
    cases hn with
    | start => omega
    | @next n j hn hj =>
      rw [sum_update] at hs
      obtain rfl := (hm n).1 ⟨hn, by omega⟩
      have e : j = i := by
        by_contra e
        exact absurd (hi j e) (not_lt.2
          ((closest_iff (h.lt_half (hr j)) (h.lt_half (hr i))).1 (hj i)))
      rw [e, hm']
  · rintro rfl
    rw [← hm', sum_update, h1.2]
    refine ⟨.next i h1.1 fun j => (closest_iff (h.lt_half (hr i)) (h.lt_half (hr j))).2 ?_, rfl⟩
    rcases eq_or_ne j i with rfl | hj
    exacts [le_rfl, (hi j hj).le]

/-- **Section 5.5, the example.** The resolved modes cost `11` tokens. The allocations of `11`,
`12`, `13` and `14` tokens by the rule are unique: `0, 2, 2, 3, 4` tokens for the model, the user,
the role, the project and the session, then one more for the role, one more for the session, and
one more for the user. -/
theorem example_rule (m : Fin 5 → ℕ) :
    (AllocationRule exampleLevels m ∧ ∑ i, m i = 11 ↔ m = ![0, 2, 2, 3, 4]) ∧
    (AllocationRule exampleLevels m ∧ ∑ i, m i = 12 ↔ m = ![0, 2, 3, 3, 4]) ∧
    (AllocationRule exampleLevels m ∧ ∑ i, m i = 13 ↔ m = ![0, 2, 3, 3, 5]) ∧
    (AllocationRule exampleLevels m ∧ ∑ i, m i = 14 ↔ m = ![0, 3, 3, 3, 5]) := by
  have h := isHierarchy_levelF exampleLevels
  have e := example_resolved
  have hs : ∑ i, resolved (exampleLevels i) = 11 := by
    simp only [congrFun e, Fin.sum_univ_five]; rfl
  have h0 : ∀ m, AllocationRule exampleLevels m ∧ ∑ i, m i = 11 ↔ m = ![0, 2, 2, 3, 4] := by
    refine fun m => ⟨fun ⟨hm, hs'⟩ => ?_, ?_⟩
    · rw [← e]
      have h1 := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) =>
        IsHierarchy.le_of_rule hm i).1 (by rw [hs, hs'])
      exact funext fun i => (h1 i (Finset.mem_univ i)).symm
    · rintro rfl
      refine ⟨?_, rfl⟩
      rw [← e]
      exact .start
  have a1 := user_lt_session
  have a2 := session_lt_role
  have a3 := project_next
  have a4 := user_next
  have a5 := role_next
  have a6 := session_next
  have h1 := rule_succ (m' := ![0, 2, 3, 3, 4]) h hs.le h0 2 (fun j hj => by
    fin_cases j
    · change 0 < roleScope.F 2; exact roleScope.F_pos 2
    · change userScope.F 2 < roleScope.F 2; linarith
    · exact absurd rfl hj
    · change projectScope.F 3 < roleScope.F 2; linarith
    · change sessionScope.F 4 < roleScope.F 2; linarith) (by decide)
  have h2 := rule_succ (m' := ![0, 2, 3, 3, 5]) h (hs.le.trans (by norm_num)) h1 4 (fun j hj => by
    fin_cases j
    · change 0 < sessionScope.F 4; exact sessionScope.F_pos 4
    · change userScope.F 2 < sessionScope.F 4; linarith
    · change roleScope.F 3 < sessionScope.F 4; linarith
    · change projectScope.F 3 < sessionScope.F 4; linarith
    · exact absurd rfl hj) (by decide)
  have h3 := rule_succ (m' := ![0, 3, 3, 3, 5]) h (hs.le.trans (by norm_num)) h2 1 (fun j hj => by
    fin_cases j
    · change 0 < userScope.F 2; exact userScope.F_pos 2
    · exact absurd rfl hj
    · change roleScope.F 3 < userScope.F 2; linarith
    · change projectScope.F 3 < userScope.F 2; linarith
    · change sessionScope.F 5 < userScope.F 2; linarith) (by decide)
  exact ⟨h0 m, h1 m, h2 m, h3 m⟩

/-- **The optimal choices of the example** for `11`, `12`, `13` and `14` tokens. Each of them is the
only one. -/
theorem example_optimal (S : Finset (Σ _ : Fin 5, ℕ)) :
    (IsOptimal (fun i => levelF (exampleLevels i)) 11 S ↔ S = modes ![0, 2, 2, 3, 4]) ∧
    (IsOptimal (fun i => levelF (exampleLevels i)) 12 S ↔ S = modes ![0, 2, 3, 3, 4]) ∧
    (IsOptimal (fun i => levelF (exampleLevels i)) 13 S ↔ S = modes ![0, 2, 3, 3, 5]) ∧
    (IsOptimal (fun i => levelF (exampleLevels i)) 14 S ↔ S = modes ![0, 3, 3, 3, 5]) := by
  have hl : ∃ i, exampleLevels i ≠ none := ⟨1, Option.some_ne_none _⟩
  have hs : ∑ i, resolved (exampleLevels i) = 11 := by
    simp only [congrFun example_resolved, Fin.sum_univ_five]; rfl
  have key : ∀ (B : ℕ) (m₀ : Fin 5 → ℕ), 11 ≤ B →
      (∀ m, AllocationRule exampleLevels m ∧ ∑ i, m i = B ↔ m = m₀) →
      (IsOptimal (fun i => levelF (exampleLevels i)) B S ↔ S = modes m₀) := by
    intro B m₀ hB h
    rw [optimal_iff_rule exampleLevels hl (hs.le.trans hB)]
    constructor
    · rintro ⟨m, h1, h2, rfl⟩
      rw [(h m).1 ⟨h1, h2⟩]
    · rintro rfl
      exact ⟨m₀, ((h m₀).2 rfl).1, ((h m₀).2 rfl).2, rfl⟩
  exact ⟨key 11 _ le_rfl fun m => (example_rule m).1,
    key 12 _ (by norm_num) fun m => (example_rule m).2.1,
    key 13 _ (by norm_num) fun m => (example_rule m).2.2.1,
    key 14 _ (by norm_num) fun m => (example_rule m).2.2.2⟩

end ScopedMemory
