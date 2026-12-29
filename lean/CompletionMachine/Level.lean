/-
"Ramanujan's Completion Machine", Section 2: the level clause (v) of Definition 2.1.

The clause asks for a level `N ≥ 1` with `N Q(Λ^∨) ⊆ ℤ` and `N L_i(Λ^∨) ⊆ ℤ`, so that only integral
powers of `q^{1/N}` occur in the broken objects. The dual lattice `Λ^∨` is the union of the cosets
`Λ + μ`, and here the condition is stated for one coset: `N` clears the denominators of `Q(ℓ)` and
`L_i(ℓ)` for `ℓ ∈ Λ + μ`. For every `μ` in the dual lattice there is such an `N`, because a multiple
of `μ` lies in `Λ`, by Cramer's rule for the Gram matrix. The least common multiple of the levels of
two data is a level of the direct sum, as in Proposition 9.2.

The weaker condition `N L_i(Λ) ⊆ ℤ`, which an earlier version of the paper used, is not enough: it
says nothing about `Q(ℓ)` and `L_i(ℓ)` for `ℓ ∈ Λ + μ`. The fourth datum of Example 2.7, with
`Λ = ℤ`, `Q = p x²`, `L = e₁*` and `μ = b/2p`, satisfies it with `N = 1`, but for `p = 2`, `b = 1`
the exponents are `1/8, 9/8, 25/8, …`.
-/
import CompletionMachine.DirectSum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace CompletionMachine

open Module Complex

/-! ### The fourth datum of Example 2.7 -/

/-- The fourth datum of **Example 2.7** with `p = 2`: the lattice `ℤ`, the form `B(x,y) = 4xy`, so
that `Q(x) = 2x²`, one wall `L(x) = x` with the decoration `sgn`, `V₋ = ℝ`, and the level `1`. -/
noncomputable def coneDatum : Datum (Fin 1) ℝ where
  lat := Submodule.span ℤ {(1 : ℝ)}
  isLattice := ⟨1, Basis.singleton (Fin 1) ℝ, by
    congr 1; ext x; simp⟩
  form := (4 : ℝ) • LinearMap.mul ℝ ℝ
  form_symm x y := by simp [mul_comm]
  form_nondeg x h := by simpa using h 1
  form_integral x hx y hy := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨4 * (m * n), by simp⟩
  neg := ⊤
  wall _ := LinearMap.id
  wall_rational _ x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨m, by simp⟩
  deco _ := .sign
  par _ := 0
  level := 1
  level_pos := one_pos
  level_wall _ x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨m, by simp⟩

lemma coneDatum_quad (x : ℝ) : coneDatum.quad x = 2 * x ^ 2 := by
  simp only [Datum.quad, coneDatum, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
  ring

/-- **The condition `N L_i(Λ) ⊆ ℤ` alone does not bound the denominators.** The datum `coneDatum`
satisfies it with `N = 1`, and `μ = 1/4` is in the dual lattice. For every `ℓ = n + 1/4` in `Λ + μ`
the term of the broken object at `z = 0` is `sgn(ℓ) q^{(4n+1)²/8}`, and the exponent
`(4n+1)²/8 = Q(ℓ)` is not an integer. So no power of `q` that occurs is an integral power of
`q^{1/N}` with `N = 1`. -/
theorem level_clause_insufficient :
    coneDatum.level = 1 ∧ (1 / 4 : ℝ) ∈ coneDatum.dualLat ∧
      ∀ n : ℤ, ((n : ℝ) ∈ coneDatum.lat) ∧
        (∀ τ, coneDatum.term τ 0 (n + 1 / 4) = ((SignType.sign ((n : ℝ) + 1 / 4) : ℝ) : ℂ) *
          cexp (2 * Real.pi * I * τ * ((4 * n + 1) ^ 2 / 8))) ∧
        ((SignType.sign ((n : ℝ) + 1 / 4) : ℝ) : ℂ) ≠ 0 ∧
        coneDatum.quad (n + 1 / 4) = (4 * n + 1) ^ 2 / 8 ∧
        ∀ m : ℤ, ((4 * n + 1) ^ 2 / 8 : ℝ) ≠ m := by
  have hq : ∀ n : ℤ, coneDatum.quad (n + 1 / 4) = (4 * n + 1) ^ 2 / 8 := fun n => by
    rw [coneDatum_quad]; ring
  refine ⟨rfl, fun y hy => ?_, fun n => ⟨?_, fun τ => ?_, ?_, hq n, fun m hm => ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨m, by simp [coneDatum]⟩
  · exact Submodule.mem_span_singleton.2 ⟨n, by simp⟩
  · rw [Datum.term, hq]
    simp [Datum.kernel, coneDatum, wallFactor]
  · have h : ((n : ℝ) + 1 / 4) ≠ 0 := by
      intro h
      have h1 : ((4 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      have h2 : 4 * n + 1 = 0 := by exact_mod_cast h1
      omega
    rcases lt_or_gt_of_ne h with h | h
    · rw [sign_neg h]; norm_num
    · rw [sign_pos h]; norm_num
  · have h1 : ((4 * n + 1) ^ 2 : ℤ) = 8 * m := by
      have : ((4 * n + 1) ^ 2 : ℝ) = 8 * m := by linarith
      exact_mod_cast this
    have h2 : ((4 * n + 1) ^ 2 : ℤ) = 2 * (8 * n ^ 2 + 4 * n) + 1 := by ring
    omega

/-! ### Clause (v) -/

section

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (D : Datum ι V)

/-- `N` is a level for the coset `Λ + μ`: it clears the denominators of `Q(ℓ)` and of `L_i(ℓ)` for
every `ℓ ∈ Λ + μ`. **Definition 2.1(v)** asks for this for every `μ` in the dual lattice `Λ^∨`. -/
def Datum.IsLevel (μ : V) (N : ℕ) : Prop :=
  0 < N ∧ ∀ x ∈ D.lat, (∃ m : ℤ, (N : ℝ) * D.quad (x + μ) = m) ∧
    ∀ i, ∃ m : ℤ, (N : ℝ) * D.wall i (x + μ) = m

lemma cexp_eq_zpow {N : ℕ} (hN : 0 < N) {x : ℝ} {m : ℤ} (h : (N : ℝ) * x = m) (τ : ℂ) :
    cexp (2 * Real.pi * I * τ * x) = cexp (2 * Real.pi * I * τ / N) ^ m := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : (N : ℂ) * x = m := by exact_mod_cast h
  rw [← Complex.exp_int_mul, ← h1]
  congr 1
  field_simp

/-- **Definition 2.1(v)**: if `N` clears the denominators of `Q(ℓ)` and `L_i(ℓ)` for
`ℓ ∈ Λ + μ`, then `q^{Q(ℓ)}` and all `q^{L_i(ℓ)}` are integral powers of `q^{1/N}`, where
`q^{1/N} = e^{2πiτ/N}`. -/
theorem Datum.IsLevel.powers {μ : V} {N : ℕ} (h : D.IsLevel μ N) {x : V} (hx : x ∈ D.lat) :
    (∃ m : ℤ, ∀ τ : ℂ, cexp (2 * Real.pi * I * τ * D.quad (x + μ)) =
      cexp (2 * Real.pi * I * τ / N) ^ m) ∧
    ∀ i, ∃ m : ℤ, ∀ τ : ℂ, cexp (2 * Real.pi * I * τ * D.wall i (x + μ)) =
      cexp (2 * Real.pi * I * τ / N) ^ m := by
  obtain ⟨⟨m, hm⟩, h2⟩ := h.2 x hx
  refine ⟨⟨m, cexp_eq_zpow h.1 hm⟩, fun i => ?_⟩
  obtain ⟨n, hn⟩ := h2 i
  exact ⟨n, cexp_eq_zpow h.1 hn⟩

/-- A positive multiple of every vector of the dual lattice lies in the lattice. -/
theorem Datum.exists_mul_mem {μ : V} (hμ : μ ∈ D.dualLat) :
    ∃ d : ℕ, 0 < d ∧ (d : ℤ) • μ ∈ D.lat := by
  obtain ⟨n, b, hb⟩ := D.isLattice
  have hbm : ∀ i, b i ∈ D.lat := fun i => hb ▸ Submodule.subset_span ⟨i, rfl⟩
  choose M hM using fun i j => D.form_integral (b i) (hbm i) (b j) (hbm j)
  choose e he using fun i => hμ (b i) (hbm i)
  set G : Matrix (Fin n) (Fin n) ℤ := Matrix.of M with hG
  set G' : Matrix (Fin n) (Fin n) ℝ := G.map (Int.castRingHom ℝ) with hG'
  have hform : ∀ (c : Fin n → ℝ) i, G'.mulVec c i = D.form (b i) (∑ j, c j • b j) := fun c i => by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_smul, smul_eq_mul, hM]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- the Gram determinant is not zero
  have hdet : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv ?_
    have h1 : ∑ j, v j • b j = 0 := by
      refine D.form_nondeg _ fun y => ?_
      have h2 : D.form (∑ j, v j • b j) = 0 := b.ext fun i => by
        rw [D.form_symm, ← hform, hv0]; rfl
      rw [h2]; rfl
    exact funext fun j => (Fintype.linearIndependent_iff.1 b.linearIndependent) v h1 j
  have hdet' : G.det ≠ 0 := fun h => hdet (by
    rw [hG', ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero])
  -- Cramer's rule
  set c : Fin n → ℝ := fun j => b.repr μ j
  have hc : ∑ j, c j • b j = μ := b.sum_repr μ
  have h1 : G'.mulVec c = fun i => (e i : ℝ) := funext fun i => by
    rw [hform, hc, D.form_symm, he]
  have h2 : ∀ i, G'.det * c i = ((G.adjugate.mulVec e i : ℤ) : ℝ) := fun i => by
    have h3 : G'.adjugate.mulVec (G'.mulVec c) = G'.det • c := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h4 : G'.adjugate = G.adjugate.map (Int.castRingHom ℝ) := by
      rw [hG', ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    have h5 := congrFun h3 i
    rw [h1, h4, Pi.smul_apply, smul_eq_mul] at h5
    rw [← h5]
    simp [Matrix.mulVec, dotProduct]
  have h3 : G.det • μ ∈ D.lat := by
    have h4 : G.det • μ = ∑ j, G.adjugate.mulVec e j • b j := by
      rw [← hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ (G.adjugate.mulVec e j), ← h2, mul_smul,
        ← Int.cast_smul_eq_zsmul ℝ G.det]
      congr 1
      rw [hG', ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [h4]
    exact sum_mem fun j _ => D.lat.smul_mem _ (hbm j)
  refine ⟨G.det.natAbs, Int.natAbs_pos.2 hdet', ?_⟩
  rcases Int.natAbs_eq G.det with h | h
  · rw [← h]; exact h3
  · rw [show ((G.det.natAbs : ℕ) : ℤ) = -G.det by omega, neg_smul]; exact neg_mem h3

/-- For every `μ` in the dual lattice there is a level for the coset `Λ + μ`, and it can be chosen
with `N L_i(Λ) ⊆ ℤ` as well. -/
theorem Datum.exists_isLevel {μ : V} (hμ : μ ∈ D.dualLat) :
    ∃ N, D.IsLevel μ N ∧ ∀ i, ∀ x ∈ D.lat, ∃ m : ℤ, (N : ℝ) * D.wall i x = m := by
  obtain ⟨d, hd, hdμ⟩ := D.exists_mul_mem hμ
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  refine ⟨2 * d ^ 2 * D.level, ⟨by have := D.level_pos; positivity, fun x hx => ?_⟩,
    fun i x hx => ?_⟩
  · have hy : (d : ℤ) • (x + μ) ∈ D.lat := by
      rw [smul_add]; exact add_mem (D.lat.smul_mem _ hx) hdμ
    have hy2 : (d : ℤ) • (x + μ) = (d : ℝ) • (x + μ) := by
      rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl
    rw [hy2] at hy
    constructor
    · obtain ⟨m, hm⟩ := D.form_integral _ hy _ hy
      refine ⟨D.level * m, ?_⟩
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hm
      push_cast
      rw [← hm, Datum.quad]
      ring
    · intro i
      obtain ⟨m, hm⟩ := D.level_wall i _ hy
      refine ⟨2 * d * m, ?_⟩
      rw [map_smul, smul_eq_mul] at hm
      push_cast
      rw [← hm]
      ring
  · obtain ⟨m, hm⟩ := D.level_wall i x hx
    refine ⟨2 * d ^ 2 * m, ?_⟩
    push_cast
    rw [← hm]
    ring

/-- **Proposition 9.2**, first statement: if `N_A` is a level for `Λ_A + μ` and `N_B` is one for
`Λ_B + ν`, then `lcm(N_A, N_B)` is a level for the coset of `(μ, ν)` in the direct sum. -/
theorem Datum.IsLevel.sum {κ W : Type*} [AddCommGroup W] [Module ℝ W] {A : Datum ι V}
    {B : Datum κ W} {μ : V} {ν : W} {M N : ℕ} (hA : A.IsLevel μ M) (hB : B.IsLevel ν N) :
    (A.sum B).IsLevel (μ, ν) (Nat.lcm M N) := by
  refine ⟨Nat.lcm_pos hA.1 hB.1, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := level_lcm (b := N) (hA.2 _ hx.1).1
    obtain ⟨n, hn⟩ := level_lcm (b := M) (hB.2 _ hx.2).1
    rw [Nat.lcm_comm] at hn
    have h1 : (A.sum B).quad (x + (μ, ν)) = A.quad (x.1 + μ) + B.quad (x.2 + ν) := by
      rw [Datum.quad, Datum.quad, Datum.quad, ← add_div]; rfl
    exact ⟨m + n, by rw [h1, mul_add, hm, hn]; push_cast; rfl⟩
  · rintro (i | j)
    · exact level_lcm ((hA.2 _ hx.1).2 i)
    · rw [Nat.lcm_comm]; exact level_lcm ((hB.2 _ hx.2).2 j)

end

end CompletionMachine
