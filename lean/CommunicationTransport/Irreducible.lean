/-
"Beyond the Communication Map", Section 3.1 and Proposition 4.4: for a simple Euclidean Jordan
algebra `J` the group `Aut(J)°` acts irreducibly on the trace-zero elements `J₀ = ker tr`.

The paper takes the irreducibility as a hypothesis of Proposition 4.4. Here it is proved from the
one-parameter groups of the inner derivations. An invariant subspace `W` is invariant under all
`[L_x, L_y]`. If `w = ∑ λ_c c ∈ W` in a Jordan frame and `λ_c ≠ λ_d`, then `[L_c, L_u] w` is a
multiple of `u` for `u ∈ J_cd`, so `J_cd ⊆ W`, and `[L_c, L_u] u` is a multiple of `c - d`, so
`c - d ∈ W`. Applied to the elements `c - d` this gives all of `J₀`.
-/
import CommunicationTransport.AutGroup
import CommunicationTransport.SimplePeirce

namespace CommunicationTransport

open Finset Jordan

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [FiniteDimensional ℝ J] {tr : J →ₗ[ℝ] ℝ} {W : Submodule ℝ J}

omit [IsCommJordan J] in
/-- A subspace that is invariant under a group with the one-parameter groups of the inner
derivations is invariant under the inner derivations. -/
lemma δ_mem_of_invariant (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {G : Type*} [Group G]
    {ρ : G →* Module.End ℝ J} (hin : ContainsInner tr ρ) (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) (x y : J)
    {w : J} (hw : w ∈ W) : δ x y w ∈ W := by
  by_contra hv
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨z, hz⟩ := exists_dual hpos f
  obtain ⟨γ, hγ⟩ := hin x y
  have h1 := hγ z (ρ (γ 0)⁻¹ w) 0
  have h2 : ρ (γ 0) (ρ (γ 0)⁻¹ w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have h3 : (fun s => tr (z * ρ (γ s) (ρ (γ 0)⁻¹ w))) = fun _ => 0 := by
    ext s
    rw [← hz]
    exact hf (hW _ _ (hW _ _ hw))
  rw [h2, h3, ← hz] at h1
  exact hf0 (h1.unique (hasDerivAt_const _ _))

/-- One step of the proof of irreducibility: a diagonal element of `W` with `λ_c ≠ λ_d`. -/
lemma mem_of_diag (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hδ : ∀ x y, ∀ w ∈ W, δ x y w ∈ W) {s : Finset J} (hs : IsPrimSystem s) (h1 : ∑ x ∈ s, x = 1)
    {l : J → ℝ} (hl : ∑ x ∈ s, l x • x ∈ W) {c d : J} (hc : c ∈ s) (hd : d ∈ s) (hcd : c ≠ d)
    (hne : l c ≠ l d) : peirceSpace c d ≤ W ∧ c - d ∈ W := by
  classical
  have hcd0 := hs.orth c hc d hd hcd
  have hp : (c + d) * (c + d) = c + d := by
    rw [add_mul, mul_add, mul_add, (hs.prim c hc).1, (hs.prim d hd).1, mul_comm d c, hcd0, zero_add,
      add_zero]
  set w := ∑ x ∈ s, l x • x with hw
  have hwc : c * w = l c • c := by
    rw [hw, mul_sum, sum_eq_single_of_mem c hc, mul_smul_comm, (hs.prim c hc).1]
    intro x hx hxc
    rw [mul_smul_comm, hs.orth c hc x hx hxc.symm, smul_zero]
  have hle : peirceSpace c d ≤ W := by
    intro u hu
    have hwu : u * w = ((l c + l d) / 2) • u := by
      have h2 : ∀ x ∈ s, x ≠ c ∧ x ≠ d → u * l x • x = 0 := by
        rintro x hx ⟨hxc, hxd⟩
        rw [mul_smul_comm, mul_comm u x, mul_eq_zero_of_orth hp (hs.prim x hx).1
          (by rw [add_mul, hs.orth c hc x hx hxc.symm, hs.orth d hd x hx hxd.symm, add_zero])
          (by rw [add_mul, hu.1, hu.2]; module), smul_zero]
      rw [hw, mul_sum, sum_eq_add_of_mem c d hc hd hcd h2, mul_smul_comm, mul_smul_comm,
        mul_comm u c, mul_comm u d, hu.1, hu.2]
      module
    have h2 := hδ c u w hl
    rw [δ_apply, hwu, hwc, mul_smul_comm, mul_smul_comm, mul_comm u c, hu.1] at h2
    have h3 : u = (4 / (l d - l c)) • (((l c + l d) / 2) • (1 / 2 : ℝ) • u -
        l c • (1 / 2 : ℝ) • u) := by
      have h4 : l d - l c ≠ 0 := sub_ne_zero.2 hne.symm
      have h5 : 4 / (l d - l c) * ((l c + l d) / 2 * (1 / 2) - l c * (1 / 2)) = 1 := by
        field_simp; ring
      rw [smul_smul, smul_smul, ← sub_smul, smul_smul, h5, one_smul]
    rw [h3]
    exact W.smul_mem _ h2
  refine ⟨hle, ?_⟩
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hs.peirceSpace_ne_bot htr hpos hsimple h1 hc hd hcd)
  obtain ⟨α, hα⟩ := exists_sq_peirceSpace htr hpos (hs.prim c hc) (hs.prim d hd) hcd0 hu
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact (hpos u hu0).ne' (by rw [hα, zero_smul, map_zero])
  have h2 := hδ c u u (hle hu)
  rw [δ_apply, hu.1, mul_smul_comm, hα, mul_smul_comm, mul_add, (hs.prim c hc).1, hcd0] at h2
  have h3 : c - d = (2 / α) • (α • (c + 0) - (1 / 2 : ℝ) • α • (c + d)) := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hα0,
      show 2 / α * (1 / 2) * α = 1 by field_simp]
    module
  rw [h3]
  exact W.smul_mem _ h2

/-- For a simple Euclidean Jordan algebra `J` a group of trace-preserving maps that contains the
one-parameter groups of the inner derivations acts irreducibly on `J₀ = ker tr`. -/
theorem irreducible_of_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) {G : Type*}
    [Group G] {ρ : G →* Module.End ℝ J} (hin : ContainsInner tr ρ) (hW0 : W ≤ LinearMap.ker tr)
    (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) : W = ⊥ ∨ W = LinearMap.ker tr := by
  classical
  refine or_iff_not_imp_left.2 fun hbot => le_antisymm hW0 ?_
  have hδ := fun x y w (hw : w ∈ W) => δ_mem_of_invariant hpos hin hW x y hw
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨s, l, hs, h1, hl⟩ := exists_frame_diag htr hpos w
  have hτ : ∀ c ∈ s, 0 < tr c := fun c hc => by
    rw [← (hs.prim c hc).1]; exact hpos c (hs.prim c hc).2.1
  -- the eigenvalues of `w` are not all equal, because its trace is zero
  obtain ⟨c, hc, d, hd, hne⟩ : ∃ c ∈ s, ∃ d ∈ s, l c ≠ l d := by
    by_contra! h
    rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact hw0 (by rw [← hl, sum_empty])
    have h2 : w = l c • 1 := by
      rw [← hl, ← h1, smul_sum]
      exact sum_congr rfl fun d hd => by rw [h c hc d hd]
    have h3 : 0 < tr (1 : J) := by
      rw [← h1, map_sum]; exact sum_pos hτ ⟨c, hc⟩
    have h4 : l c * tr 1 = 0 := by
      have := LinearMap.mem_ker.1 (hW0 hw)
      rwa [h2, map_smul, smul_eq_mul] at this
    exact hw0 (by rw [h2, (mul_eq_zero.1 h4).resolve_right h3.ne', zero_smul])
  have hcd : c ≠ d := fun h => hne (by rw [h])
  -- the elements `a - b` as diagonal elements
  have hdiag : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a - b ∈ W → ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      ((if x = a then (1 : ℝ) else 0) - if x = b then 1 else 0) ≠
        ((if y = a then (1 : ℝ) else 0) - if y = b then 1 else 0) →
      peirceSpace x y ≤ W ∧ x - y ∈ W := by
    intro a ha b hb _ hab x hx y hy hxy hne
    refine mem_of_diag htr hpos hsimple hδ hs h1
      (l := fun x => (if x = a then (1 : ℝ) else 0) - if x = b then 1 else 0) ?_ hx hy hxy hne
    simpa [sub_smul, sum_sub_distrib, ha, hb] using hab
  have h2 := (mem_of_diag htr hpos hsimple hδ hs h1 (hl ▸ hw) hc hd hcd hne).2
  have h3 : ∀ x ∈ s, x ≠ c → c - x ∈ W := by
    intro x hx hxc
    refine (hdiag c hc d hd hcd h2 c hc x hx hxc.symm ?_).2
    by_cases hxd : x = d
    · subst hxd; simp [hcd, hxc]; norm_num
    · simp [hcd, hxc, hxd]
  have h4 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → peirceSpace x y ≤ W := by
    intro x hx y hy hxy
    by_cases hxc : x = c
    · subst hxc
      refine (hdiag x hx d hd hcd h2 x hx y hy hxy ?_).1
      by_cases hyd : y = d
      · subst hyd; simp [hcd, hxy.symm]; norm_num
      · simp [hcd, hxy.symm, hyd]
    · refine (hdiag c hc x hx (Ne.symm hxc) (h3 x hx hxc) x hx y hy hxy ?_).1
      by_cases hyc : y = c
      · subst hyc; simp [hxc, hxy.symm]; norm_num
      · simp [hxc, hxy.symm, hyc]
  -- `x = ∑ t_c c` modulo `W`
  intro x hx
  have h5 : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a * (b * x) ∈ W := by
    intro a ha b hb hab
    have h6 := h4 a ha b hb hab (projection_mem (hs.prim a ha).1 (hs.prim b hb).1
      (hs.orth a ha b hb hab) x)
    have h7 := W.smul_mem (1 / 4 : ℝ) h6
    rwa [smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul] at h7
  have h6 : ∀ a ∈ s, ∃ t : ℝ, a * x - t • a ∈ W := by
    intro a ha
    have ha' := hs.prim a ha
    obtain ⟨t, ht⟩ := ha'.line htr hpos (x := (2 : ℝ) • (a * (a * x)) - a * x) (by
      rw [mul_sub, mul_smul_comm, idem_cubic ha'.1]; module)
    have h7 : a * x = a * (a * x) + ∑ b ∈ s.erase a, a * (b * x) := by
      rw [← mul_sum, ← sum_mul, ← mul_add, ← add_mul, add_sum_erase s (fun b => b) ha, h1, one_mul]
    refine ⟨t, ?_⟩
    have h8 : a * x - t • a = (2 : ℝ) • ∑ b ∈ s.erase a, a * (b * x) := by
      rw [← ht, ← sub_eq_iff_eq_add'.2 h7]; module
    rw [h8]
    exact W.smul_mem _ (W.sum_mem fun b hb => h5 a ha b (mem_erase.1 hb).2 (mem_erase.1 hb).1.symm)
  choose! t ht using h6
  have h7 : x - ∑ a ∈ s, t a • a ∈ W := by
    have h8 : x = ∑ a ∈ s, a * x := by rw [← sum_mul, h1, one_mul]
    have h9 : x - ∑ a ∈ s, t a • a = ∑ a ∈ s, (a * x - t a • a) := by
      rw [sum_sub_distrib, ← h8]
    rw [h9]
    exact W.sum_mem ht
  have h8 : ∑ a ∈ s, t a = 0 := by
    have h9 := LinearMap.mem_ker.1 (hW0 h7)
    rw [map_sub, LinearMap.mem_ker.1 hx, map_sum, sum_congr rfl fun a ha => by
      rw [map_smul, smul_eq_mul, tr_eq_of_primitive htr hpos hsimple (hs.prim a ha) (hs.prim c hc)],
      ← sum_mul, zero_sub, neg_eq_zero] at h9
    exact (mul_eq_zero.1 h9).resolve_right (hτ c hc).ne'
  have h9 : ∑ a ∈ s, t a • a = -∑ a ∈ s, t a • (c - a) := by
    simp_rw [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, h8, zero_smul, zero_sub, neg_neg]
  rw [← sub_add_cancel x (∑ a ∈ s, t a • a), h9]
  refine W.add_mem (h9 ▸ h7) (W.neg_mem (W.sum_mem fun a ha => W.smul_mem _ ?_))
  by_cases hac : a = c
  · rw [hac, sub_self]; exact W.zero_mem
  · exact h3 a ha hac

/-- `Aut(J)°` acts irreducibly on `J₀ = ker tr` for a simple Euclidean Jordan algebra `J`. This is
the hypothesis of Proposition 4.4. -/
theorem irreducible_aut {κ : Type*} [Fintype κ] [DecidableEq κ] {b : Module.Basis κ ℝ J}
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z))) (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hb : IsOrthonormalBasis tr b) (hW0 : W ≤ LinearMap.ker tr)
    (hW : ∀ k : AutComponent tr b, ∀ w ∈ W, act k w ∈ W) : W = ⊥ ∨ W = LinearMap.ker tr :=
  irreducible_of_simple htr hpos hsimple (containsInner_autComponent htr hpos hb) hW0 hW

end CommunicationTransport
