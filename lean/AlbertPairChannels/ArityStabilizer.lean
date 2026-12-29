/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 7.6, the stabilizers of the points of maximal rank for `n ≥ 11`.

The rank of a derivation of `J` that is not zero is at least five. If the rank were at most four,
the elements `a` with `D a = 0` whose multiplication `L_a` vanishes on the range of `D` would form
a space of dimension at least `27 - 4 - 10 = 13`. But an element `u ≠ 0` of trace zero has at most
nine dimensions of elements `a` with `u ∘ a = 0`.

A derivation `D` with `D x_i = 0` for all `i` annihilates the gradients of the words, so the common
kernel of the differentials contains `(range D)^n`. For `n ≥ 11` this has dimension at least `55`.
So at a point where the rank is `27 n - 52` no such `D` exists, and the kernel is the tangent space
of the orbit.
-/
import AlbertPairChannels.ArityWords

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The rank of a derivation -/

/-- An element `u ≠ 0` of trace zero annihilates a space of dimension at most nine. -/
lemma finrank_ker_L_le {u : J} (h0 : u ≠ 0) (ht : tr u = 0) :
    Module.finrank ℝ (LinearMap.ker (L u)) ≤ 9 := by
  obtain ⟨g, d, hd⟩ := exists_diag u
  have hs : d 0 + d 1 + d 2 = 0 := by
    rw [← ht, ← F4.tr_map g, hd, tr_diag, Fin.sum_univ_three]
  have hj : ∃ j : Fin 3, d (j + 1) ≠ 0 ∧ d (j + 2) ≠ 0 := by
    by_contra h
    push Not at h
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    change d 1 ≠ 0 → d 2 = 0 at e0
    change d 2 ≠ 0 → d 0 = 0 at e1
    change d 0 ≠ 0 → d 1 = 0 at e2
    have k0 : d 0 = 0 := by
      by_contra k
      have k1 := e2 k
      by_cases k2 : d 2 = 0
      · exact k (by linarith)
      · exact k (e1 k2)
    have k1 : d 1 = 0 := by
      by_contra k
      exact k (by linarith [e0 k])
    refine h0 (F4.injective g ?_)
    rw [hd, F4.map_zero]
    refine J.ext (fun k => ?_) fun k => by simp
    rw [dg_diag, J.dg_zero]
    fin_cases k
    exacts [k0, k1, by change d 2 = 0; linarith]
  obtain ⟨j, h1, h2⟩ := hj
  have hj3 : d j = -(d (j + 1) + d (j + 2)) := by
    fin_cases j
    · change d 0 = -(d 1 + d 2); linarith
    · change d 1 = -(d 2 + d 0); linarith
    · change d 2 = -(d 0 + d 1); linarith
  let f : LinearMap.ker (L u) →ₗ[ℝ] ℝ × Oct :=
    (((dgL j).prod (enL j)) ∘ₗ g.1.toLinearMap) ∘ₗ (LinearMap.ker (L u)).subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, ha⟩ hfa
    have k1 : (g a).dg j = 0 := congrArg Prod.fst hfa
    have k2 : (g a).en j = 0 := congrArg Prod.snd hfa
    have k3 : diag d * g a = 0 := by
      have : u * a = 0 := ha
      rw [← hd, ← F4.map_mul, this, F4.map_zero]
    have k4 : ∀ k, d k ≠ 0 → (g a).dg k = 0 := fun k hk => by
      have := dg_diag_mul d (g a) k
      rw [k3, J.dg_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hk
    have k5 : ∀ k, d (k + 1) + d (k + 2) ≠ 0 → (g a).en k = 0 := fun k hk => by
      have := en_diag_mul d (g a) k
      rw [k3, J.en_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (by
        intro h; apply hk; linarith)
    have k6 : g a = 0 := by
      have c : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2 := by decide
      have e : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 1 = j ∧
        j + 2 + 2 = j + 1 := by decide
      refine J.ext (fun k => ?_) fun k => ?_
      · rcases c j k with rfl | rfl | rfl
        exacts [k1, k4 _ h1, k4 _ h2]
      · rcases c j k with rfl | rfl | rfl
        · exact k2
        · refine k5 _ fun h => h1 ?_
          rw [(e j).1, (e j).2.1] at h; linarith
        · refine k5 _ fun h => h2 ?_
          rw [(e j).2.2.1, (e j).2.2.2] at h; linarith
    exact Subtype.ext (F4.injective g (k6.trans (F4.map_zero g).symm))
  have h3 := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_prod, Module.finrank_self, finrank_Oct] at h3

/-- The rank of a derivation of `J` that is not zero is at least five. -/
theorem five_le_finrank_range {D : DerJ} (hD : D ≠ 0) :
    5 ≤ Module.finrank ℝ (LinearMap.range D.1) := by
  by_contra hlt
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank ℝ (LinearMap.range D.1) := ⟨_, rfl⟩
  have hd4 : d ≤ 4 := by omega
  let b : Module.Basis (Fin d) ℝ (LinearMap.range D.1) := Module.finBasisOfFinrankEq _ _ hd.symm
  let F : J →ₗ[ℝ] LinearMap.range D.1 × ({p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) :=
    D.1.rangeRestrict.prod (LinearMap.pi fun p =>
      (innerSL ℝ (b p.1.2 : J)).toLinearMap ∘ₗ L (b p.1.1 : J))
  have h1 := LinearMap.finrank_range_add_finrank_ker F
  have h2 := Submodule.finrank_le (LinearMap.range F)
  have h3 : ∀ d ≤ 4, Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} ≤ 10 := by decide
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← hd] at h2
  rw [finrank_J] at h1
  have h4 := h3 d hd4
  obtain ⟨c, hc⟩ : ∃ c, D.1 c ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (Subtype.ext (LinearMap.ext h))
  have hb : ∀ y : LinearMap.range D.1, (y : J) = ∑ j, b.repr y j • (b j : J) := fun y => by
    have := congrArg (LinearMap.range D.1).subtype (b.sum_repr y)
    rw [map_sum] at this
    simpa only [map_smul, Submodule.subtype_apply] using this.symm
  have h5 : LinearMap.ker F ≤ LinearMap.ker (L (D.1 c)) := by
    intro a ha
    have k1 : D.1 a = 0 := congrArg (fun y => (y.1 : J)) (LinearMap.mem_ker.1 ha)
    have k2 : ∀ i j, i ≤ j → ⟪(b j : J), (b i : J) * a⟫ = 0 := fun i j hij =>
      congrFun (congrArg Prod.snd (LinearMap.mem_ker.1 ha)) ⟨(i, j), hij⟩
    have k3 : ∀ i j, ⟪(b j : J), (b i : J) * a⟫ = 0 := fun i j => by
      rcases le_total i j with h | h
      · exact k2 i j h
      · rw [mul_comm, ← inner_mul_left, mul_comm, real_inner_comm]; exact k2 j i h
    have k4 : ∀ (y : LinearMap.range D.1) (i), ⟪(y : J), (b i : J) * a⟫ = 0 := fun y i => by
      rw [hb y, sum_inner]
      exact sum_eq_zero fun j _ => by rw [real_inner_smul_left, k3, mul_zero]
    have k5 : ∀ i, (b i : J) * a = 0 := fun i => by
      obtain ⟨z, hz⟩ := (b i).2
      refine inner_self_eq_zero.1 (k4 ⟨_, z * a, ?_⟩ i)
      rw [D.2, k1, mul_zero, add_zero, hz]
    change ((⟨D.1 c, ⟨c, rfl⟩⟩ : LinearMap.range D.1) : J) * a = 0
    rw [hb ⟨D.1 c, ⟨c, rfl⟩⟩, sum_mul]
    exact sum_eq_zero fun j _ => by rw [smul_mul_assoc, k5, smul_zero]
  have h6 := (Submodule.finrank_mono h5).trans (finrank_ker_L_le hc (DerJ.tr_apply D.2 c))
  omega

/-! ### The kernel at a point of maximal rank -/

variable {n : ℕ}

/-- If a derivation annihilates the entries of `x`, the common kernel of the differentials of the
words contains the tuples with entries in its range. -/
lemma range_pow_le {D : DerJ} {x : Fin n → J} (hx : ∀ i, D.1 (x i) = 0) {v : Fin n → J}
    (hv : ∀ i, v i ∈ LinearMap.range D.1) : v ∈ wordKer x := by
  have hm : ∀ {a b : J}, D.1 a = 0 → D.1 b = 0 → D.1 (a * b) = 0 := fun ha hb => by
    rw [D.2, ha, hb, zero_mul, mul_zero, add_zero]
  have h1 := DerJ.map_one D.2
  have hs : ∀ {a : J}, D.1 a = 0 → D.1 (sharp a) = 0 := fun {a} ha => by
    rw [sharp_eq, map_add, map_sub, map_smul, map_smul, hm ha ha, ha, h1]; simp
  have hc : ∀ {a b : J}, D.1 a = 0 → D.1 b = 0 → D.1 (cross a b) = 0 := fun {a b} ha hb => by
    rw [cross, map_sub, map_sub, hs ha, hs hb, hs (by rw [map_add, ha, hb, add_zero])]; simp
  have h0 : ∀ {a : J}, D.1 a = 0 → ∀ i, ⟪a, v i⟫ = 0 := fun {a} ha i => by
    obtain ⟨z, hz⟩ := hv i
    have h := DerJ.inner_left D.2 a z
    rw [ha, inner_zero_left, hz] at h
    linarith
  have ht : ∀ {a : J}, D.1 a = 0 → D.1 ((1 / 3 : ℝ) • a) = 0 := fun ha => by
    rw [map_smul, ha, smul_zero]
  refine mem_wordKer.2 fun k => ?_
  rcases k with ⟨i, t⟩ | ⟨⟨⟨i, j⟩, hij⟩, t⟩
  · refine (dWords_inl _ _ _).trans (h0 ?_ i)
    fin_cases t
    · exact h1
    · change D.1 (tr (x i) • (1 : J) - x i) = 0
      rw [map_sub, map_smul, h1, hx, smul_zero, sub_zero]
    · exact hs (hx i)
  · refine (dWords_inr _ _ _).trans ?_
    have e1 : D.1 (g4 (x i) (x j) t) = 0 := by
      fin_cases t
      exacts [hx j, ht (hc (hx i) (hx j)), ht (hs (hx j)), hc (hx i) (hs (hx j))]
    have e2 : D.1 (h4 (x i) (x j) t) = 0 := by
      fin_cases t
      exacts [hx i, ht (hs (hx i)), ht (hc (hx i) (hx j)), hc (hx j) (hs (hx i))]
    change ⟪g4 (x i) (x j) t, v i⟫ + ⟪h4 (x i) (x j) t, v j⟫ = 0
    rw [h0 e1, h0 e2, add_zero]

/-- For `n ≥ 11`, at a point where the rank is `27 n - 52` no derivation except zero annihilates all
entries. -/
theorem orbN_injective (hn : 11 ≤ n) {x : Fin n → J} (hx : wordRank x = 27 * n - 52) :
    Function.Injective (orbN x) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro D hD
  by_contra h0
  have h1 : ∀ i, D.1 (x i) = 0 := fun i => congrFun (LinearMap.mem_ker.1 hD) i
  let f : (Fin n → LinearMap.range D.1) →ₗ[ℝ] wordKer x :=
    { toFun := fun v => ⟨fun i => v i, range_pow_le h1 fun i => (v i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun v w h => funext fun i =>
    Subtype.ext (congrFun (congrArg Subtype.val h) i)
  have h2 := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul hn (five_le_finrank_range h0)
  have h4 := rank_add_ker x
  omega

/-- **Proposition 7.6**, for `n ≥ 11`: at a point where the rank is `27 n - 52` the orbit has a
tangent space of dimension `52`, and this space is the common kernel of the differentials of the
words. -/
theorem range_orbN_eq (hn : 11 ≤ n) {x : Fin n → J} (hx : wordRank x = 27 * n - 52) :
    LinearMap.range (orbN x) = wordKer x ∧
      Module.finrank ℝ (LinearMap.range (orbN x)) = 52 := by
  have h1 := LinearMap.finrank_range_of_inj (orbN_injective hn hx)
  rw [finrank_DerJ] at h1
  have h2 := rank_add_ker x
  exact ⟨Submodule.eq_of_le_of_finrank_eq (range_orbN_le x) (by omega), h1⟩

end AlbertPairChannels
