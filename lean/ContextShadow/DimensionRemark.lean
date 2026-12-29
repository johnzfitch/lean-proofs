/-
"Every Context Casts a Shadow", Remark 4.14: the formula `dim M_k(Γ₀(N)) ~ (k-1)ψ(N)/12`, which the
paper states for even `k ≥ 2`, fails without a multiplier unless `k` is an even integer. The formula
for even `k ≥ 2` is not proved here.

The matrix `-1` lies in `Γ₀(N)` and acts on the upper half-plane as the identity. So a form of
weight `k` without multiplier satisfies `g = (-1)^k g`, and it is zero unless `(-1)^k = 1`. For
`k = 3/2` the paper means forms with the theta multiplier, which need `4 ∣ N`.
-/
import ContextShadow.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace ContextShadow

open Complex MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet)

lemma neg_one_mem_Gamma0 (N : ℕ) : -1 ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]; simp

/-- **Remark 4.14, odd weights.** For odd `k` every modular form of weight `k` for `Γ₀(N)` is zero,
for every `N`. The forms are those of Mathlib. -/
theorem modularForm_odd_eq_zero {N : ℕ} {k : ℤ} (hk : Odd k)
    (f : ModularForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    f = 0 := by
  refine ModularForm.eq_zero_of_neg_one_mem
    (Subgroup.mem_map.2 ⟨-1, neg_one_mem_Gamma0 N, ?_⟩) hk f
  ext i j
  simp

/-- **Remark 4.14, the formula fails for odd `k`.** The quotient of `dim M_k(Γ₀(N))` and
`(k-1)ψ(N)/12` is zero for every `N`, so it does not tend to one. The function `ψ` is arbitrary
here. -/
theorem dim_asymptotic_fails_odd {k : ℤ} (hk : Odd k) (ψ : ℕ → ℝ) :
    ¬ Filter.Tendsto (fun N : ℕ => (Module.finrank ℂ (ModularForm
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) : ℝ) /
        ((k - 1) / 12 * ψ N)) Filter.atTop (nhds 1) := by
  have h1 : ∀ N : ℕ, Module.finrank ℂ (ModularForm
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) = 0 := fun N => by
    have : Subsingleton (ModularForm
        ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :=
      ⟨fun f g => by rw [modularForm_odd_eq_zero hk f, modularForm_odd_eq_zero hk g]⟩
    exact Module.finrank_zero_of_subsingleton
  simp only [h1, Nat.cast_zero, zero_div]
  exact fun h => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-- **Remark 4.14, weights that are not even integers.** Let `g` be a modular form of real weight
`k` without multiplier, for a group that contains `-1`, such as `Γ₀(N)`. If `k` is not an even
integer, then `g = 0`. So for `k = 3/2` the space `M_k(Γ₀(N))` needs a multiplier. -/
theorem trivial_multiplier_eq_zero {k : ℝ} (hk : ∀ m : ℤ, k ≠ 2 * m) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : -1 ∈ Γ) {g : ℂ → ℂ} (h : IsModular k (fun _ => 1) Γ g) {τ : ℂ} (hτ : 0 < τ.im) :
    g τ = 0 := by
  have h1 := h.law (-1) hΓ τ hτ
  have h2 : den (-1) τ = -1 := by simp [den]
  have h3 : act (-1) τ = τ := by rw [act, h2]; simp
  rw [h2, h3, one_mul] at h1
  have h4 : (-1 : ℂ) ^ (k : ℂ) ≠ 1 := fun h5 => by
    rw [cpow_def_of_ne_zero (by norm_num), log_neg_one, exp_eq_one_iff] at h5
    obtain ⟨n, hn⟩ := h5
    have h6 : (k : ℂ) = ((2 * n : ℝ) : ℂ) := by
      have h7 : (Real.pi : ℂ) * I ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
      refine mul_left_cancel₀ h7 ?_
      rw [hn]; push_cast; ring
    exact hk n (by exact_mod_cast h6)
  have h5 : ((-1 : ℂ) ^ (k : ℂ) - 1) * g τ = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 h4)

end ContextShadow
