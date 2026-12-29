/-
"The Mock Ending Completed", Section 6 and Section 18: the filtration of the coefficient module by
the wall degree, the completion depth and the chain depth (Definition 6.1, Theorem E), their
comparison (Remark 6.2) and the projection depth.

The analytic realization `Φ_𝔇` is any family of linear maps `Φ^j : Sh_dec^j(𝔇) → 𝓕`, and the
lowering operator is any family of linear maps `⋀^{j+1} E_m → ⋀^j E_m`; the paper fixes neither in
this section. The ground field is `ℝ`, as for the towers in `Tower.lean`. A maximum over a set that
can be empty has values in `WithBot ℕ`, and `⊥` is the `⊥_anom` of the paper.
-/
import MockEnding.Completion
import MockEnding.Tower

namespace MockEnding

open CompletionMachine MulOpposite Module exteriorPower

section Filtration

variable {G V Δ M : Type*} [Group G] [AddCommGroup V] [Module ℝ V] {m : ℕ}
  {D : WallData (Fin m) V} {δ : Fin m → Δ} [AddCommGroup M] [Module ℝ M] [DistribMulAction Gᵐᵒᵖ M]
  (Φ : ∀ j, ShDec D δ j →ₗ[ℝ] M)

/-- **Section 5**: the analytic anomaly module `𝔐_𝔇 = Φ_𝔇(Sh_dec^•(𝔇))`. -/
noncomputable def anomalyModule : Submodule ℝ M := ⨆ j, LinearMap.range (Φ j)

variable (G) in
/-- **Section 6**: the filtration `W_r 𝔐^G = span_G(∑_{j ≤ r} Φ^j Sh_dec^j(𝔇))` by the wall
degree. -/
noncomputable def wallFilt (r : ℕ) : Submodule ℝ M := gSpan G (⨆ j ≤ r, LinearMap.range (Φ j))

variable (G) in
/-- **Section 6**: `deg(A) = min {r : A ∈ W_r 𝔐^G}`, for `A ∈ 𝔐^G`. -/
noncomputable def wallDeg (A : M) : ℕ := sInf {r | A ∈ wallFilt G Φ r}

variable (G) in
/-- **Definition 6.1**: the completion depth, the minimum of `deg(A)` over all `A ∈ 𝔐^G` with
`D(A) = -D(F)`. It is meant for a completable datum; without one the value here is `0`. -/
noncomputable def depthComp (F : M) : ℕ :=
  sInf (wallDeg G Φ '' Comp G (gSpan G (anomalyModule Φ)) F)

variable [SMulCommClass Gᵐᵒᵖ ℝ M] {Φ}

/-- `W_0 ⊆ W_1 ⊆ W_2 ⊆ ⋯`. -/
theorem wallFilt_mono : Monotone (wallFilt G Φ) := fun _ _ h =>
  gSpan_mono (iSup_mono fun _ => iSup_mono' fun hj => ⟨hj.trans h, le_rfl⟩)

lemma wallFilt_le (r : ℕ) : wallFilt G Φ r ≤ gSpan G (anomalyModule Φ) :=
  gSpan_mono (iSup_mono fun _ => iSup_le fun _ => le_rfl)

/-- The filtration exhausts `𝔐^G`: every `A ∈ 𝔐^G` lies in some `W_r`. So `deg(A)` is defined. -/
theorem exists_mem_wallFilt {A : M} (hA : A ∈ gSpan G (anomalyModule Φ)) :
    ∃ r, A ∈ wallFilt G Φ r := by
  have h1 : gSpan G (anomalyModule Φ) ≤ ⨆ r, wallFilt G Φ r := by
    refine gSpan_le (iSup_le fun j => ?_) fun g a ha => ?_
    · refine le_trans ?_ (le_iSup _ j)
      exact (le_iSup₂_of_le (f := fun i (_ : i ≤ j) => LinearMap.range (Φ i)) j le_rfl
        le_rfl).trans (le_gSpan (G := G) (⨆ i ≤ j, LinearMap.range (Φ i)))
    · rw [Submodule.mem_iSup_of_directed _ wallFilt_mono.directed_le] at ha ⊢
      obtain ⟨r, hr⟩ := ha
      exact ⟨r, smul_mem_gSpan _ g hr⟩
  exact (Submodule.mem_iSup_of_directed _ wallFilt_mono.directed_le).1 (h1 hA)

/-- `A ∈ W_r` exactly when `deg(A) ≤ r`, for `A ∈ 𝔐^G`. -/
theorem wallDeg_le_iff {A : M} (hA : A ∈ gSpan G (anomalyModule Φ)) {r : ℕ} :
    wallDeg G Φ A ≤ r ↔ A ∈ wallFilt G Φ r :=
  ⟨fun h => wallFilt_mono h (Nat.sInf_mem (exists_mem_wallFilt hA)), fun h => Nat.sInf_le h⟩

/-- **Definition 6.1** and **Remark 6.2**: for a completable datum the minimum is attained, and
`depth_comp ≤ r` exactly when `F` has a completion `F + A` with `A ∈ W_r`. So `depth_comp` depends
on no choice of a trivialization. -/
theorem depthComp_spec {F : M} (h : (Comp G (gSpan G (anomalyModule Φ)) F).Nonempty) :
    (∃ A ∈ Comp G (gSpan G (anomalyModule Φ)) F, wallDeg G Φ A = depthComp G Φ F) ∧
      ∀ r, depthComp G Φ F ≤ r ↔ ∃ A ∈ wallFilt G Φ r, ∀ g : G, op g • (F + A) = F + A := by
  have h1 : ∃ A ∈ Comp G (gSpan G (anomalyModule Φ)) F, wallDeg G Φ A = depthComp G Φ F :=
    Nat.sInf_mem (h.image _)
  refine ⟨h1, fun r => ⟨fun hr => ?_, ?_⟩⟩
  · obtain ⟨A, hA, h2⟩ := h1
    exact ⟨A, (wallDeg_le_iff hA.1).1 (h2.trans_le hr), (mem_Comp_iff.1 hA).2⟩
  · rintro ⟨A, hA, h2⟩
    have h3 := wallFilt_le r hA
    have h4 : depthComp G Φ F ≤ wallDeg G Φ A :=
      Nat.sInf_le ⟨A, mem_Comp_iff.2 ⟨h3, h2⟩, rfl⟩
    exact h4.trans ((wallDeg_le_iff h3).2 hA)

/-! ### The chain depth -/

/-- `𝓛^{k-j} c_k ∈ ⋀^j E_m` for `j ≤ k`, for a chain `c_k ∈ ⋀^k E_m` and lowering maps
`𝓛 : ⋀^{j+1} E_m → ⋀^j E_m`. For `j > k` the value is `0`. -/
def lowerTo (L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ)) :
    ∀ k, ⋀[ℝ]^k (Fin m → ℝ) → ∀ j, ⋀[ℝ]^j (Fin m → ℝ)
  | 0, c, j => if h : 0 = j then h ▸ c else 0
  | k + 1, c, j => if h : k + 1 = j then h ▸ c else lowerTo L k (L k c) j

/-- The largest `j ≤ k` with `t_j ≠ 0`, or `⊥` if there is none. -/
noncomputable def topIndex {Y : Type*} [Zero Y] (k : ℕ) (t : ℕ → Y) : WithBot ℕ := by
  classical exact ((Finset.range (k + 1)).filter fun j => t j ≠ 0).max

lemma le_topIndex {Y : Type*} [Zero Y] {k : ℕ} {t : ℕ → Y} {j : ℕ} (hj : j ≤ k) (h : t j ≠ 0) :
    (j : WithBot ℕ) ≤ topIndex k t := by
  classical
  exact Finset.le_max (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj), h⟩)

lemma topIndex_eq_coe {Y : Type*} [Zero Y] {k : ℕ} {t : ℕ → Y} {d : ℕ} (h : topIndex k t = d) :
    d ≤ k ∧ t d ≠ 0 := by
  classical
  have h1 := Finset.mem_of_max h
  rw [Finset.mem_filter, Finset.mem_range] at h1
  exact ⟨Nat.le_of_lt_succ h1.1, h1.2⟩

variable (Φ)

/-- The term `Φ^j(Pl_j^dec(𝓛^{k-j} c_k))`. -/
noncomputable def chainTerm (L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ)) (k : ℕ)
    (c : ⋀[ℝ]^k (Fin m → ℝ)) (j : ℕ) : M :=
  Φ j ⟨decoPl D δ j (lowerTo L k c j), LinearMap.mem_range_self _ _⟩

/-- **Definition 6.1**: the chain depth
`depth_an(c_k) = max {j : Φ^j(Pl_j^dec(𝓛^{k-j} c_k)) ≠ 0}`, with the value `⊥` if there is no such
`j`. -/
noncomputable def depthAn (L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ)) (k : ℕ)
    (c : ⋀[ℝ]^k (Fin m → ℝ)) : WithBot ℕ := topIndex k (chainTerm Φ L k c)

/-- The cochain that a chain produces, the sum of the terms `Φ^j(Pl_j^dec(𝓛^{k-j} c_k))`. -/
noncomputable def chainCochain (L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ))
    (k : ℕ) (c : ⋀[ℝ]^k (Fin m → ℝ)) : M := ∑ j ∈ Finset.range (k + 1), chainTerm Φ L k c j

variable {Φ} {L : ∀ j, ⋀[ℝ]^(j + 1) (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Fin m → ℝ)} {k : ℕ}
  {c : ⋀[ℝ]^k (Fin m → ℝ)}

omit [SMulCommClass Gᵐᵒᵖ ℝ M] in
/-- **Remark 6.2**: the cochain that a chain `c` produces lies in `W_d` for `d = depth_an(c)`. -/
theorem chainCochain_mem {d : ℕ} (h : depthAn Φ L k c = d) :
    chainCochain Φ L k c ∈ wallFilt G Φ d := by
  refine sum_mem fun j hj => ?_
  by_cases h0 : chainTerm Φ L k c j = 0
  · rw [h0]; exact zero_mem _
  · have h1 : j ≤ d := by
      have := le_topIndex (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) h0
      rw [show topIndex k (chainTerm Φ L k c) = d from h] at this
      exact WithBot.coe_le_coe.1 this
    exact le_gSpan _ ((le_iSup₂_of_le (f := fun j (_ : j ≤ d) => LinearMap.range (Φ j)) j h1
      le_rfl) (LinearMap.mem_range_self _ _))

/-- **Remark 6.2**: `depth_comp(𝔇) ≤ depth_an(c)` for a completing chain `c` with
`depth_an(c) ≠ ⊥`. A chain is completing if its cochain `A` satisfies `D(A) = -D(F)`. For the other
case see `depthComp_eq_zero_of_bot`. -/
theorem depthComp_le_depthAn {F : M}
    (hc : ∀ g : G, defect (chainCochain Φ L k c) g = -defect F g)
    (h : depthAn Φ L k c ≠ ⊥) : (depthComp G Φ F : WithBot ℕ) ≤ depthAn Φ L k c := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 h
  have h1 := chainCochain_mem (G := G) hd.symm
  have h2 : ∀ g : G, op g • (F + chainCochain Φ L k c) = F + chainCochain Φ L k c := fun g => by
    rw [← defect_eq_zero_iff, defect_add, hc, add_neg_cancel]
  have h3 : depthComp G Φ F ≤ d :=
    ((depthComp_spec ⟨_, mem_Comp_iff.2 ⟨wallFilt_le d h1, h2⟩⟩).2 d).2 ⟨_, h1, h2⟩
  rw [← hd]
  exact WithBot.coe_le_coe.2 h3

omit [SMulCommClass Gᵐᵒᵖ ℝ M] in
/-- **Remark 6.2**, the remaining case. If no term of a completing chain is nonzero, then its
cochain is `0`, so `F` itself is invariant and `depth_comp = 0`, while `depth_an = ⊥`. So the
inequality of the remark fails here if `⊥` counts as a value below `0`. -/
theorem depthComp_eq_zero_of_bot {F : M}
    (hc : ∀ g : G, defect (chainCochain Φ L k c) g = -defect F g)
    (h : depthAn Φ L k c = ⊥) :
    chainCochain Φ L k c = 0 ∧ (∀ g : G, op g • F = F) ∧ depthComp G Φ F = 0 := by
  have h1 : chainCochain Φ L k c = 0 := Finset.sum_eq_zero fun j hj => by
    by_contra h0
    have h2 := le_topIndex (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) h0
    rw [show topIndex k (chainTerm Φ L k c) = ⊥ from h, le_bot_iff] at h2
    exact WithBot.coe_ne_bot h2
  have h2 : ∀ g : G, op g • F = F := fun g => by
    have h3 := hc g
    rw [h1, defect_zero, eq_comm, neg_eq_zero] at h3
    exact defect_eq_zero_iff.1 h3
  have h3 : (0 : M) ∈ wallFilt G Φ 0 := zero_mem _
  have h4 : wallDeg G Φ (0 : M) = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le h3)
  refine ⟨h1, h2, Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, mem_Comp_iff.2 ⟨zero_mem _, fun g => ?_⟩,
    h4⟩)⟩
  rw [add_zero, h2]

/-- **Section 18**: the projection depth `depth_Σ(c) = max {j : Σ Π_Γ Φ^j(Pl_j^dec(𝓛^{k-j} c)) ≠ 0}`
is at most `depth_an(c)`, for linear maps `Π_Γ` and `Σ`. -/
theorem depthSigma_le {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (P : M →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z) :
    topIndex k (fun j => S (P (chainTerm Φ L k c j))) ≤ depthAn Φ L k c := by
  rcases eq_or_ne (topIndex k fun j => S (P (chainTerm Φ L k c j))) ⊥ with h | h
  · rw [h]
    exact bot_le
  · obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 h
    obtain ⟨h1, h2⟩ := topIndex_eq_coe hd.symm
    rw [← hd]
    exact le_topIndex h1 fun h0 => h2 (by rw [h0, map_zero, map_zero])

end Filtration

end MockEnding
