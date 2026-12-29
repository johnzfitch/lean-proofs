/-
"Ramanujan's Completion Machine", Section 18.5, preparations for Theorem 18.5: linear projections
with the Rota-Baxter identity, connected graded Hopf algebras, and the coproduct of a homogeneous
element.

The identity `R(a)R(b) + R(ab) = R(aR(b)) + R(R(a)b)` makes the range and the kernel of `R`
closed under multiplication, and since `R` is idempotent they meet only in `0`.

In a connected graded Hopf algebra the coproduct of an element `x` of degree `n` is
`x ⊗ 1 + ∑ a_i ⊗ b_i` with `deg a_i < n`. This follows from the grading and the counit axiom, and it
is all that the inductions on the degree in `Birkhoff.lean` need.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

namespace CompletionMachine

open TensorProduct Coalgebra

/-! ### Rota-Baxter projections -/

/-- The hypotheses of **Theorem 18.5** on `R : A → A`: it is linear, idempotent, and satisfies the
Rota-Baxter identity `R(a)R(b) + R(ab) = R(aR(b)) + R(R(a)b)`. -/
structure IsRotaBaxterProj {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (R : A →ₗ[K] A) : Prop where
  idem : ∀ a, R (R a) = R a
  rb : ∀ a b, R a * R b + R (a * b) = R (a * R b) + R (R a * b)

namespace IsRotaBaxterProj

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {R : A →ₗ[K] A}
  (hR : IsRotaBaxterProj R)

include hR

lemma apply_of_mem {a : A} (h : a ∈ LinearMap.range R) : R a = a := by
  obtain ⟨b, rfl⟩ := h; exact hR.idem b

/-- `R(A) ∩ ker R = 0`. -/
theorem eq_zero {a : A} (h : a ∈ LinearMap.range R) (h' : a ∈ LinearMap.ker R) : a = 0 := by
  rw [← hR.apply_of_mem h, LinearMap.mem_ker.1 h']

/-- `R(A)` is closed under multiplication. -/
theorem mul_mem_range {a b : A} (ha : a ∈ LinearMap.range R) (hb : b ∈ LinearMap.range R) :
    a * b ∈ LinearMap.range R := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  refine ⟨a * R b + R a * b - a * b, ?_⟩
  rw [map_sub, map_add, ← hR.rb]; abel

/-- `ker R` is closed under multiplication. -/
theorem mul_mem_ker {a b : A} (ha : a ∈ LinearMap.ker R) (hb : b ∈ LinearMap.ker R) :
    a * b ∈ LinearMap.ker R := by
  rw [LinearMap.mem_ker] at *
  have := hR.rb a b
  rwa [ha, hb, mul_zero, zero_mul, mul_zero, map_zero, zero_add, zero_add] at this

/-- `ker R = (1 - R)(A)`. -/
theorem ker_eq_range : LinearMap.ker R = LinearMap.range (LinearMap.id - R) := by
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    exact ⟨a, by rw [LinearMap.sub_apply, LinearMap.id_apply, h, sub_zero]⟩
  · rintro ⟨b, rfl⟩
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hR.idem, sub_self]

end IsRotaBaxterProj

/-! ### Connected graded Hopf algebras -/

section Graded

variable {K H : Type*} [CommRing K] [CommRing H] [HopfAlgebra K H]

/-- A grading `H = ⨁ H^n` of a Hopf algebra (as an algebra) is a connected Hopf algebra grading if
`H^0 = K·1` and `Δ(H^n) ⊆ ∑_{i+j=n} H^i ⊗ H^j`. The conditions on the counit and the antipode
follow; for the counit see `counit_eq_zero`. -/
structure IsConnectedGraded (𝒜 : ℕ → Submodule K H) : Prop where
  zero_eq : 𝒜 0 = K ∙ (1 : H)
  comul_mem : ∀ n, ∀ x ∈ 𝒜 n, comul (R := K) x ∈
    ⨆ p ∈ Finset.antidiagonal n, Submodule.map₂ (TensorProduct.mk K H H) (𝒜 p.1) (𝒜 p.2)

/-- An element of `∑_{p ∈ s} H^{p_1} ⊗ H^{p_2}` is a finite sum of tensors of homogeneous
elements. -/
lemma exists_sum_of_mem_iSup {𝒜 : ℕ → Submodule K H} {s : Finset (ℕ × ℕ)} {t : H ⊗[K] H}
    (ht : t ∈ ⨆ p ∈ s, Submodule.map₂ (TensorProduct.mk K H H) (𝒜 p.1) (𝒜 p.2)) :
    ∃ (r : ℕ) (d : Fin r → ℕ × ℕ) (a b : Fin r → H), (∀ i, d i ∈ s) ∧ (∀ i, a i ∈ 𝒜 (d i).1) ∧
      (∀ i, b i ∈ 𝒜 (d i).2) ∧ t = ∑ i, a i ⊗ₜ[K] b i := by
  have h1 : (⨆ p ∈ s, Submodule.map₂ (TensorProduct.mk K H H) (𝒜 p.1) (𝒜 p.2)) ≤
      Submodule.span K {t | ∃ p ∈ s, ∃ a ∈ 𝒜 p.1, ∃ b ∈ 𝒜 p.2, t = a ⊗ₜ[K] b} := by
    refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha b hb => ?_
    exact Submodule.subset_span ⟨p, hp, a, ha, b, hb, rfl⟩
  obtain ⟨r, f, g, hg⟩ := (Submodule.mem_span_set' (R := K)).1 (h1 ht)
  choose d hd a ha b hb h using fun i => (g i).2
  refine ⟨r, d, fun i => f i • a i, b, hd, fun i => Submodule.smul_mem _ _ (ha i), hb, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, TensorProduct.smul_tmul']

variable {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜]

lemma proj_of_ne {n m : ℕ} {x : H} (hx : x ∈ 𝒜 m) (h : m ≠ n) :
    GradedAlgebra.proj 𝒜 n x = 0 := by
  rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hx h]

lemma proj_same {n : ℕ} {x : H} (hx : x ∈ 𝒜 n) : GradedAlgebra.proj 𝒜 n x = x := by
  rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx]

/-- For `x` of degree `n` the coproduct is `x ⊗ 1 + ∑ a_i ⊗ b_i` with homogeneous `a_i`, `b_i` of
degrees `p_i < n` and `q_i > 0`, `p_i + q_i = n`. -/
theorem IsConnectedGraded.exists_comul (h𝒜 : IsConnectedGraded 𝒜) {n : ℕ} {x : H} (hx : x ∈ 𝒜 n) :
    ∃ (r : ℕ) (d : Fin r → ℕ × ℕ) (a b : Fin r → H),
      (∀ i, (d i).1 < n ∧ 0 < (d i).2 ∧ (d i).1 + (d i).2 = n) ∧ (∀ i, a i ∈ 𝒜 (d i).1) ∧
      (∀ i, b i ∈ 𝒜 (d i).2) ∧ comul (R := K) x = x ⊗ₜ[K] 1 + ∑ i, a i ⊗ₜ[K] b i := by
  classical
  have h1 := h𝒜.comul_mem n x hx
  have h2 : Finset.antidiagonal n =
      insert (n, 0) ((Finset.antidiagonal n).filter fun p => p.1 < n) := by
    ext p
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_filter, Prod.ext_iff]
    omega
  rw [h2, Finset.iSup_insert, Submodule.mem_sup] at h1
  obtain ⟨t, ht, s, hs, hts⟩ := h1
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ 𝒜 n, y ⊗ₜ[K] (1 : H) = t := by
    have h3 : Submodule.map₂ (TensorProduct.mk K H H) (𝒜 n) (𝒜 0) ≤
        (𝒜 n).map ((TensorProduct.mk K H H).flip 1) := by
      refine Submodule.map₂_le.2 fun a ha b hb => ?_
      rw [h𝒜.zero_eq] at hb
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      exact ⟨c • a, Submodule.smul_mem _ _ ha, by
        change (c • a) ⊗ₜ[K] (1 : H) = a ⊗ₜ[K] (c • (1 : H))
        rw [TensorProduct.smul_tmul]⟩
    obtain ⟨y, hy, h⟩ := h3 ht
    exact ⟨y, hy, h⟩
  obtain ⟨r, d, a, b, hd, ha, hb, rfl⟩ := exists_sum_of_mem_iSup hs
  have hd' : ∀ i, (d i).1 < n ∧ 0 < (d i).2 ∧ (d i).1 + (d i).2 = n := by
    intro i
    have := hd i
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at this
    omega
  refine ⟨r, d, a, b, hd', ha, hb, ?_⟩
  have h4 := lTensor_counit_comul (R := K) x
  rw [← hts, map_add, map_sum] at h4
  simp only [LinearMap.lTensor_tmul] at h4
  have h5 := congrArg (TensorProduct.rid K H) h4
  rw [map_add, map_sum] at h5
  simp only [TensorProduct.rid_tmul, Bialgebra.counit_one, one_smul] at h5
  have h6 := congrArg (GradedAlgebra.proj 𝒜 n) h5
  rw [map_add, map_sum, proj_same hy, proj_same hx, Finset.sum_eq_zero, add_zero] at h6
  · rw [← hts, h6]
  · intro i _
    rw [map_smul, proj_of_ne (ha i) (hd' i).1.ne, smul_zero]

/-- The counit vanishes in positive degrees. -/
theorem IsConnectedGraded.counit_eq_zero (h𝒜 : IsConnectedGraded 𝒜) {n : ℕ} (hn : 0 < n) {x : H}
    (hx : x ∈ 𝒜 n) : counit (R := K) x = 0 := by
  obtain ⟨r, d, a, b, hd, ha, hb, h⟩ := h𝒜.exists_comul hx
  have h4 := rTensor_counit_comul (R := K) x
  rw [h, map_add, map_sum] at h4
  simp only [LinearMap.rTensor_tmul] at h4
  have h5 := congrArg (TensorProduct.lid K H) h4
  rw [map_add, map_sum] at h5
  simp only [TensorProduct.lid_tmul, one_smul] at h5
  have h6 := congrArg (GradedAlgebra.proj 𝒜 0) h5
  have h1 : (1 : H) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  rw [map_add, map_sum, proj_of_ne hx hn.ne', Finset.sum_eq_zero, add_zero, map_smul,
    proj_same h1] at h6
  · have h7 := congrArg (counit (R := K)) h6
    rwa [map_smul, Bialgebra.counit_one, map_zero, smul_eq_mul, mul_one] at h7
  · intro i _
    rw [map_smul, proj_of_ne (hb i) (hd i).2.1.ne', smul_zero]

/-- The form of the coproduct used in **Theorem 18.5**: for `X` of degree `n > 0`,
`Δ(X) = X ⊗ 1 + 1 ⊗ X + ∑ X' ⊗ X''`, where `X'` and `X''` are homogeneous of positive degrees with
the sum `n`, so that both degrees are smaller than `n`. -/
theorem IsConnectedGraded.exists_reduced (h𝒜 : IsConnectedGraded 𝒜) {n : ℕ} (hn : 0 < n) {x : H}
    (hx : x ∈ 𝒜 n) :
    ∃ (r : ℕ) (d : Fin r → ℕ × ℕ) (a b : Fin r → H),
      (∀ i, 0 < (d i).1 ∧ 0 < (d i).2 ∧ (d i).1 + (d i).2 = n) ∧ (∀ i, a i ∈ 𝒜 (d i).1) ∧
      (∀ i, b i ∈ 𝒜 (d i).2) ∧
      comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x + ∑ i, a i ⊗ₜ[K] b i := by
  classical
  set s := (Finset.antidiagonal n).filter fun p => 0 < p.1 ∧ 0 < p.2 with hs
  set S := ⨆ p ∈ s, Submodule.map₂ (TensorProduct.mk K H H) (𝒜 p.1) (𝒜 p.2) with hS
  -- the terms with `deg X' = 0` have the sum `1 ⊗ z`
  obtain ⟨z, hz, t, ht, h⟩ : ∃ z ∈ 𝒜 n, ∃ t ∈ S,
      comul (R := K) x = x ⊗ₜ[K] 1 + (1 ⊗ₜ[K] z + t) := by
    obtain ⟨r, d, a, b, hd, ha, hb, h⟩ := h𝒜.exists_comul hx
    have key : ∑ i, a i ⊗ₜ[K] b i ∈ (𝒜 n).map (TensorProduct.mk K H H 1) ⊔ S := by
      refine sum_mem fun i _ => ?_
      rcases Nat.eq_zero_or_pos (d i).1 with h0 | h0
      · have h1 := ha i
        rw [h0, h𝒜.zero_eq] at h1
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
        have h2 : (d i).2 = n := by have := hd i; omega
        refine Submodule.mem_sup_left ⟨c • b i, Submodule.smul_mem _ _ (h2 ▸ hb i), ?_⟩
        rw [← hc]
        exact (TensorProduct.smul_tmul c 1 (b i)).symm
      · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (d i)
          (Submodule.mem_iSup_of_mem ?_ (Submodule.apply_mem_map₂ _ (ha i) (hb i))))
        rw [hs, Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨(hd i).2.2, h0, (hd i).2.1⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, t, ht, h3⟩ := Submodule.mem_sup.1 key
    exact ⟨z, hz, t, ht, by rw [h, ← h3]; rfl⟩
  have h0 : LinearMap.rTensor H (counit (R := K) (A := H)) t = 0 := by
    have : S ≤ LinearMap.ker (LinearMap.rTensor H (counit (R := K) (A := H))) := by
      refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha b _ => ?_
      rw [hs, Finset.mem_filter] at hp
      rw [LinearMap.mem_ker, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
        h𝒜.counit_eq_zero hp.2.1 ha, TensorProduct.zero_tmul]
    exact this ht
  have hzx : z = x := by
    have h4 := rTensor_counit_comul (R := K) x
    rw [h, map_add, map_add, h0, add_zero, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      h𝒜.counit_eq_zero hn hx, TensorProduct.zero_tmul, zero_add, Bialgebra.counit_one] at h4
    have h5 := congrArg (TensorProduct.lid K H) h4
    rwa [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul] at h5
  obtain ⟨r, d, a, b, hd, ha, hb, rfl⟩ := exists_sum_of_mem_iSup ht
  refine ⟨r, d, a, b, fun i => ?_, ha, hb, by rw [h, hzx, add_assoc]⟩
  have := hd i
  rw [hs, Finset.mem_filter, Finset.mem_antidiagonal] at this
  exact ⟨this.2.1, this.2.2, this.1⟩

end Graded

end CompletionMachine
