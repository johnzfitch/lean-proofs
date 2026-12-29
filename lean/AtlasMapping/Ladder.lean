/-
"A Mapping Calculus for the Hyperbolic Atlas", the reflections along the ladder (Section 5.2 and
the last item of Definition 5.2), with the numbers of Sections 2, 3 and Appendix A that go with
them.

`R n` is the reflection `s ↦ 2ρ_n - s` with `ρ_n = (n - 1) / 2`. Two neighbors satisfy
`R (n + 1) ∘ R n = (s ↦ s + 1)`. They generate an infinite dihedral group, and all the `R n`
together generate the same group.
-/
import AtlasMapping.Lorentz
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp

namespace AtlasMapping

open Matrix Module

/-! ### The numbers `ρ` -/

/-- `ρ_n = (n - 1) / 2` for `ℍⁿ_ℝ`. -/
noncomputable def rho (n : ℕ) : ℝ := ((n : ℝ) - 1) / 2

/-- `ρ = ½ ∑ m_α α`: the number `ρ_n` is half the multiplicity of the restricted root of
`𝔰𝔬(n,1)`. -/
theorem rho_eq_multiplicity {n : ℕ} {e : Fin n → ℝ} (he : e ⬝ᵥ e = 1) :
    rho n = (finrank ℝ (rootSpace e) : ℝ) / 2 := by
  have h := finrank_rootSpace he
  rw [Fintype.card_fin] at h
  have h1 : (finrank ℝ (rootSpace e) : ℝ) + 1 = n := by exact_mod_cast h
  rw [rho, ← h1, add_sub_cancel_right]

/-- "Each vertical step adds half the field dimension", in the real case. -/
theorem rho_succ (n : ℕ) : rho (n + 1) - rho n = 1 / 2 := by
  simp only [rho]
  push_cast
  ring

/-- `ρ = ½ (m_α + 2 m_{2α})` for the hyperbolic space of dimension `n` over a field of dimension
`d`, with the multiplicities `m_α = d (n - 1)` and `m_{2α} = d - 1`. For `ℝ, ℂ, ℍ` they are computed
in `Roots.lean`; for the octonions, `d = 8`, they are taken as given. -/
noncomputable def rhoField (d n : ℕ) : ℝ := ((d : ℝ) * (n - 1) + 2 * (d - 1)) / 2

/-- The column `ρ` of Table 1 and Appendix A, and the steps `½, 1, 2` of the three ladders. -/
theorem rhoField_values (n : ℕ) :
    rhoField 1 n = rho n ∧ rhoField 2 n = n ∧ rhoField 4 n = 2 * n + 1 ∧ rhoField 8 2 = 11 ∧
      ∀ d, rhoField d (n + 1) - rhoField d n = d / 2 := by
  refine ⟨?_, ?_, ?_, ?_, fun d => ?_⟩ <;> simp only [rhoField, rho] <;> push_cast <;> ring

/-- Section 3.4: `ρ_n` lies in `½ + ℤ` exactly for even `n`. -/
theorem rho_half_integer_iff (n : ℕ) : (∃ k : ℤ, rho n = 1 / 2 + k) ↔ Even n := by
  constructor
  · rintro ⟨k, hk⟩
    have h : (n : ℝ) = ((2 * k + 2 : ℤ) : ℝ) := by
      rw [rho] at hk
      push_cast
      linarith
    have h1 : (n : ℤ) = 2 * k + 2 := by exact_mod_cast h
    rw [← Int.even_coe_nat, h1]
    exact ⟨k + 1, by ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - 1, by rw [rho]; push_cast; ring⟩

/-- Appendix A: the values `3/2, 7/2, 11/2, …` occur exactly for `n ≡ 0 (mod 4)`, `n ≥ 4`. -/
theorem rho_odd_sector_iff (n : ℕ) : (∃ k : ℕ, rho n = 3 / 2 + 2 * k) ↔ 4 ∣ n ∧ 0 < n := by
  constructor
  · rintro ⟨k, hk⟩
    have h : (n : ℝ) = ((4 * k + 4 : ℕ) : ℝ) := by
      rw [rho] at hk
      push_cast
      linarith
    have h1 : n = 4 * k + 4 := by exact_mod_cast h
    omega
  · rintro ⟨⟨k, rfl⟩, h⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨j, by rw [rho]; push_cast; ring⟩

/-! ### The reflections -/

/-- **Definition 5.2**, shadow completion: the reflection `R_n : s ↦ 2ρ_n - s`. -/
noncomputable def R (n : ℕ) : Equiv.Perm ℂ := Equiv.subLeft (2 * (rho n : ℂ))

theorem R_apply (n : ℕ) (s : ℂ) : R n s = (n : ℂ) - 1 - s := by
  rw [R, Equiv.subLeft_apply, rho]
  push_cast
  ring

/-- `R_n` is an involution with the single fixed point `ρ_n`. -/
theorem R_involutive_fixed (n : ℕ) (s : ℂ) : R n (R n s) = s ∧ (R n s = s ↔ s = rho n) := by
  constructor
  · rw [R_apply, R_apply]
    ring
  · rw [R, Equiv.subLeft_apply]
    constructor
    · intro h
      linear_combination (-1 / 2 : ℂ) * h
    · rintro rfl
      ring

/-- The Shadow Series weight `3/2` is the fixed point at `n = 4`, and at no other `n`. -/
theorem R_fixes_three_halves_iff (n : ℕ) : R n (3 / 2) = 3 / 2 ↔ n = 4 := by
  rw [R_apply]
  constructor
  · intro h
    have h1 : (n : ℂ) = (4 : ℕ) := by push_cast; linear_combination h
    exact_mod_cast h1
  · rintro rfl
    norm_num

/-- **Section 5.2**, `R_{n+1} ∘ R_n : s ↦ s + 1`. -/
theorem R_succ_R (n : ℕ) (s : ℂ) : R (n + 1) (R n s) = s + 1 := by
  rw [R_apply, R_apply]
  push_cast
  ring

/-- `k ↦ 2 - k` is `R_3`, it fixes only `k = 1`, and it exchanges `ρ_4 = 3/2` and `ρ_2 = 1/2`. -/
theorem weight_reflection :
    (∀ k : ℂ, R 3 k = 2 - k) ∧ (∀ k : ℂ, R 3 k = k ↔ k = 1) ∧
      rho 4 = 3 / 2 ∧ rho 2 = 1 / 2 ∧ R 3 (rho 4) = rho 2 ∧ R 3 (rho 2) = rho 4 := by
  have h1 (k : ℂ) : R 3 k = 2 - k := by
    rw [R_apply]
    norm_num
  refine ⟨h1, fun k => ?_, by norm_num [rho], by norm_num [rho], ?_, ?_⟩
  · rw [(R_involutive_fixed 3 k).2, rho]
    norm_num
  · rw [h1, rho, rho]
    norm_num
  · rw [h1, rho, rho]
    norm_num

/-! ### The group that they generate -/

/-- The inclusion `ℤ → ℂ`, for the integers written as `ZMod 0`. -/
noncomputable def zc : ZMod 0 →+* ℂ := Int.castRingHom ℂ

theorem zc_injective : Function.Injective zc := fun _ _ h => Int.cast_injective (α := ℂ) h

/-- The infinite dihedral group as a group of affine maps of `ℂ`: `r k` is `s ↦ s + k` and `sr k` is
`s ↦ (n - 1) - k - s`. -/
noncomputable def dihedralHom (n : ℕ) : DihedralGroup 0 →* Equiv.Perm ℂ where
  toFun
    | .r k => Equiv.addRight (zc k)
    | .sr k => Equiv.subLeft ((n : ℂ) - 1 - zc k)
  map_one' := by
    ext s
    change s + zc 0 = s
    rw [map_zero, add_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;> ext s
    · change s + zc (i + j) = s + zc j + zc i
      rw [map_add]; ring
    · change (n : ℂ) - 1 - zc (j - i) - s = (n : ℂ) - 1 - zc j - s + zc i
      rw [map_sub]; ring
    · change (n : ℂ) - 1 - zc (i + j) - s = (n : ℂ) - 1 - zc i - (s + zc j)
      rw [map_add]; ring
    · change s + zc (j - i) = (n : ℂ) - 1 - zc i - ((n : ℂ) - 1 - zc j - s)
      rw [map_sub]; ring

theorem dihedralHom_r (n : ℕ) (k : ZMod 0) (s : ℂ) : dihedralHom n (.r k) s = s + zc k := rfl

theorem dihedralHom_sr (n : ℕ) (k : ZMod 0) (s : ℂ) :
    dihedralHom n (.sr k) s = (n : ℂ) - 1 - zc k - s := rfl

theorem dihedralHom_injective (n : ℕ) : Function.Injective (dihedralHom n) := by
  rintro (i | i) (j | j) h
  · have h1 := DFunLike.congr_fun h 0
    rw [dihedralHom_r, dihedralHom_r, zero_add, zero_add] at h1
    rw [zc_injective h1]
  · have h1 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 1
    rw [dihedralHom_r, dihedralHom_sr] at h1 h2
    have h3 : (2 : ℂ) = 0 := by linear_combination h2 - h1
    exact absurd h3 two_ne_zero
  · have h1 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 1
    rw [dihedralHom_r, dihedralHom_sr] at h1 h2
    have h3 : (2 : ℂ) = 0 := by linear_combination h1 - h2
    exact absurd h3 two_ne_zero
  · have h1 := DFunLike.congr_fun h 0
    rw [dihedralHom_sr, dihedralHom_sr] at h1
    rw [zc_injective (a₁ := i) (a₂ := j) (by linear_combination -h1)]

/-- Every rung lies in the group of rung `n`. -/
theorem R_eq (n m : ℕ) : R m = dihedralHom n (.sr ((n : ZMod 0) - (m : ZMod 0))) := by
  ext s
  rw [dihedralHom_sr, R_apply, map_sub, map_natCast, map_natCast]
  ring

theorem range_dihedralHom (n : ℕ) :
    (dihedralHom n).range = Subgroup.closure {R n, R (n + 1)} := by
  apply le_antisymm
  · have h0 : R n ∈ Subgroup.closure {R n, R (n + 1)} := Subgroup.subset_closure (Or.inl rfl)
    have h1 : R (n + 1) ∈ Subgroup.closure {R n, R (n + 1)} := Subgroup.subset_closure (Or.inr rfl)
    have hr (k : ZMod 0) : dihedralHom n (.r k) ∈ Subgroup.closure {R n, R (n + 1)} := by
      have h2 : dihedralHom n (.r 1) = R (n + 1) * R n := by
        ext s
        rw [dihedralHom_r, Equiv.Perm.mul_apply, R_succ_R, map_one]
      have h3 : (DihedralGroup.r k : DihedralGroup 0) = .r 1 ^ (show ℤ from k) := by
        rw [DihedralGroup.r_zpow, one_mul]
        rfl
      rw [h3, map_zpow, h2]
      exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ h1 h0) _
    rintro _ ⟨k | k, rfl⟩
    · exact hr k
    · have h2 : (DihedralGroup.sr k : DihedralGroup 0) = .sr 0 * .r k := by
        rw [DihedralGroup.sr_mul_r, zero_add]
      have h3 : dihedralHom n (.sr 0) = R n := by
        ext s
        rw [dihedralHom_sr, R_apply, map_zero, sub_zero]
      rw [h2, map_mul, h3]
      exact Subgroup.mul_mem _ h0 (hr k)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨_, (R_eq n n).symm⟩
    · exact ⟨_, (R_eq n (n + 1)).symm⟩

/-- **Section 5.2**, "all the rungs together generate the same group". The rungs of the paper are
`ℍ², ℍ³, …`. -/
theorem closure_two_rungs {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure {R n, R (n + 1)} = Subgroup.closure (R '' {m | 2 ≤ m}) := by
  apply le_antisymm
  · refine Subgroup.closure_mono ?_
    rintro _ (rfl | rfl)
    · exact ⟨n, hn, rfl⟩
    · exact ⟨n + 1, Nat.le_succ_of_le hn, rfl⟩
  · rw [← range_dihedralHom, Subgroup.closure_le]
    rintro _ ⟨m, -, rfl⟩
    exact ⟨_, (R_eq n m).symm⟩

/-- **Section 5.2**, "Two neighboring rungs already generate an infinite dihedral group".
`DihedralGroup 0` is Mathlib's infinite dihedral group. -/
noncomputable def dihedral (n : ℕ) :
    DihedralGroup 0 ≃* Subgroup.closure {R n, R (n + 1)} :=
  (MonoidHom.ofInjective (dihedralHom_injective n)).trans
    (MulEquiv.subgroupCongr (range_dihedralHom n))

/-! ### M8: a dimension at `t = -2` -/

/-- **Section 3.8**: at `t = -2` the exterior power `Λ^m V` has dimension
`binom(-2, m) = (-1)^m (m + 1)`, up to sign the number `m + 1` of monomials of degree `m` in two
variables, which is the dimension of `S^m ℂ²`. -/
theorem choose_neg_two (m : ℕ) :
    Ring.choose (-2 : ℤ) m = (-1) ^ m * (m + 1) ∧ Fintype.card (Sym (Fin 2) m) = m + 1 := by
  constructor
  · rw [Ring.choose_neg', Ring.multichoose_two, Int.negOnePow_def,
      Units.smul_def, smul_eq_mul]
    norm_num
  · rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_two]

end AtlasMapping
