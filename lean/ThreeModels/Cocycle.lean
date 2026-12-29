/-
"Three Models, One Forcing", Section 8, "Triangular coherence versus group 2-cocycle", and the proof
of Corollary 7.5: the square-root automorphy cocycle takes the values `±1`, it is a 2-cocycle on
`SL₂(ℝ)`, and it is not a coboundary; a representation of `Mp₂(ℝ)` descends to `SL₂(ℝ)` exactly when
the non-trivial element of the kernel acts trivially; and in a representation of `SL₂(ℝ)` every
`K`-type is an integer.

The cocycle compares products of the lifts `(γ, j(γ,·)^{1/2})` with the principal square root. Two
elements of `Mp₂(ℝ)` over the same matrix differ by a sign, and a coboundary would split the cover.
-/
import ThreeModels.Metaplectic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace ThreeModels

open Complex Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups Manifold

/-- The point `i` of the upper half-plane. -/
local notation "𝐢" => UpperHalfPlane.I

/-- The lift of `γ` with the principal square root of `cτ+d`. -/
noncomputable def Mp.std (γ : SL(2, ℝ)) : Mp :=
  ⟨γ, fun τ => jac γ τ ^ (1 / 2 : ℂ), by
    rcases eq_or_ne (γ 1 0) 0 with hc | hc
    · have h : (fun τ => jac γ τ ^ (1 / 2 : ℂ)) = fun _ => ((γ 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
        funext τ; rw [jac, hc, ofReal_zero, zero_mul, zero_add]
      rw [h]; exact mdifferentiable_const
    · have hs : ∀ τ : ℍ, jac γ τ ∈ slitPlane := fun τ => Or.inr (by
        simp only [jac, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact mul_ne_zero hc τ.im_pos.ne')
      rw [UpperHalfPlane.mdifferentiable_iff]
      have h := UpperHalfPlane.mdifferentiable_iff.1 (mdiff_jac γ)
      exact h.cpow (differentiableOn_const _) fun z _ => hs _, fun τ => by
    rw [← cpow_nat_mul]; norm_num⟩

/-- **The square-root automorphy cocycle** of Section 8,
`ω(γ₁,γ₂) = j(γ₁,γ₂τ)^{1/2} j(γ₂,τ)^{1/2} / j(γ₁γ₂,τ)^{1/2}`, with principal square roots. By
`omega_eq` it does not depend on `τ`; it is defined at `τ = i`. -/
noncomputable def omega (γ₁ γ₂ : SL(2, ℝ)) : ℂ :=
  jac γ₁ (γ₂ • 𝐢) ^ (1 / 2 : ℂ) * jac γ₂ 𝐢 ^ (1 / 2 : ℂ) / jac (γ₁ * γ₂) 𝐢 ^ (1 / 2 : ℂ)

/-- **The cocycle takes values in `{±1}`, and it does not depend on `τ`.** -/
theorem omega_eq (γ₁ γ₂ : SL(2, ℝ)) : (omega γ₁ γ₂ = 1 ∨ omega γ₁ γ₂ = -1) ∧ ∀ τ : ℍ,
    jac γ₁ (γ₂ • τ) ^ (1 / 2 : ℂ) * jac γ₂ τ ^ (1 / 2 : ℂ) / jac (γ₁ * γ₂) τ ^ (1 / 2 : ℂ) =
      omega γ₁ γ₂ := by
  have h0 : ∀ τ : ℍ, jac (γ₁ * γ₂) τ ^ (1 / 2 : ℂ) ≠ 0 := fun τ =>
    (Mp.std (γ₁ * γ₂)).root_ne_zero τ
  rcases Mp.eq_or_eq_mul_eps (g := Mp.std γ₁ * Mp.std γ₂) (h := Mp.std (γ₁ * γ₂)) rfl with h | h
  · have h1 : ∀ τ : ℍ, jac γ₁ (γ₂ • τ) ^ (1 / 2 : ℂ) * jac γ₂ τ ^ (1 / 2 : ℂ) =
        jac (γ₁ * γ₂) τ ^ (1 / 2 : ℂ) := fun τ => congrFun (congrArg Mp.root h) τ
    have h2 : omega γ₁ γ₂ = 1 := by rw [omega, h1, div_self (h0 _)]
    exact ⟨Or.inl h2, fun τ => by rw [h2, h1, div_self (h0 _)]⟩
  · have h1 : ∀ τ : ℍ, jac γ₁ (γ₂ • τ) ^ (1 / 2 : ℂ) * jac γ₂ τ ^ (1 / 2 : ℂ) =
        -jac (γ₁ * γ₂) τ ^ (1 / 2 : ℂ) := fun τ => by
      have h2 := congrFun (congrArg Mp.root h) τ
      rw [Mp.root_mul, Mp.root_mul, Mp.root_eps, Mp.mat_eps, one_smul, mul_neg_one] at h2
      exact h2
    have h2 : omega γ₁ γ₂ = -1 := by rw [omega, h1, neg_div, div_self (h0 _)]
    exact ⟨Or.inr h2, fun τ => by rw [h2, h1, neg_div, div_self (h0 _)]⟩

/-- `j(γ₁,γ₂τ)^{1/2} j(γ₂,τ)^{1/2} = ω(γ₁,γ₂) j(γ₁γ₂,τ)^{1/2}`. -/
lemma omega_mul (γ₁ γ₂ : SL(2, ℝ)) (τ : ℍ) :
    jac γ₁ (γ₂ • τ) ^ (1 / 2 : ℂ) * jac γ₂ τ ^ (1 / 2 : ℂ) =
      omega γ₁ γ₂ * jac (γ₁ * γ₂) τ ^ (1 / 2 : ℂ) := by
  rw [← (omega_eq γ₁ γ₂).2 τ]
  exact (div_mul_cancel₀ _ ((Mp.std (γ₁ * γ₂)).root_ne_zero τ)).symm

/-- **The cocycle identity** `ω(g,h) ω(gh,l) = ω(h,l) ω(g,hl)`. -/
theorem omega_cocycle (g h l : SL(2, ℝ)) :
    omega g h * omega (g * h) l = omega h l * omega g (h * l) := by
  have h0 : jac (g * h * l) 𝐢 ^ (1 / 2 : ℂ) ≠ 0 := (Mp.std (g * h * l)).root_ne_zero _
  refine mul_right_cancel₀ h0 ?_
  have h1 := omega_mul g h (l • 𝐢)
  have h2 := omega_mul (g * h) l 𝐢
  have h3 := omega_mul h l 𝐢
  have h4 := omega_mul g (h * l) 𝐢
  rw [mul_smul, ← mul_assoc] at h4
  linear_combination omega h l * h4 - omega g h * h2 - jac l 𝐢 ^ (1 / 2 : ℂ) * h1 +
    jac g (h • l • 𝐢) ^ (1 / 2 : ℂ) * h3

/-- **The class of the cocycle is not trivial**: `ω` is not the coboundary of a function on
`SL₂(ℝ)` with values `±1`. -/
theorem omega_not_coboundary : ¬ ∃ b : SL(2, ℝ) → ℂ, (∀ g, b g = 1 ∨ b g = -1) ∧
    ∀ g h, omega g h = b g * b h * (b (g * h))⁻¹ := by
  classical
  rintro ⟨b, hb, h⟩
  have hb2 : ∀ g, b g * b g = 1 := fun g => by rcases hb g with h | h <;> rw [h] <;> norm_num
  let s : SL(2, ℝ) → Mp := fun g => if b g = 1 then Mp.std g else Mp.std g * Mp.eps
  have hm : ∀ g, (s g).mat = g := fun g => by
    simp only [s]; split_ifs
    · rfl
    · simp [Mp.std]
  have hr : ∀ g τ, (s g).root τ = b g * jac g τ ^ (1 / 2 : ℂ) := fun g τ => by
    simp only [s]; split_ifs with h1
    · rw [h1, one_mul]; rfl
    · rw [(hb g).resolve_left h1, Mp.root_mul, Mp.root_eps, Mp.mat_eps, one_smul, mul_comm]; rfl
  have hmul : ∀ g h, s (g * h) = s g * s h := fun g g' => by
    refine Mp.ext (by rw [Mp.mat_mul, hm, hm, hm]) (funext fun τ => ?_)
    have h1 := omega_mul g g' τ
    rw [h] at h1
    have h3 := hb2 g
    have h4 := hb2 g'
    have h5 : (b (g * g'))⁻¹ = b (g * g') := inv_eq_of_mul_eq_one_left (hb2 _)
    rw [h5] at h1
    rw [Mp.root_mul, hm, hr, hr, hr]
    linear_combination -(b g * b g') * h1 - (b g' * b g') * b (g * g') *
      jac (g * g') τ ^ (1 / 2 : ℂ) * h3 - b (g * g') * jac (g * g') τ ^ (1 / 2 : ℂ) * h4
  refine Mp.not_split ⟨⟨⟨s, ?_⟩, hmul⟩, hm⟩
  have h1 := hmul 1 1
  rw [mul_one] at h1
  exact (mul_eq_left (a := s 1)).1 h1.symm

/-! ### Descent -/

/-- **The criterion in the proof of Corollary 7.5**: a homomorphism `ρ` of `Mp₂(ℝ)`, in particular a
representation, factors through `SL₂(ℝ)` exactly when the non-trivial element of the kernel, which
is `k̃(2π)`, acts trivially. -/
theorem descends_iff {M : Type*} [Monoid M] (ρ : Mp →* M) :
    (∃ ρ' : SL(2, ℝ) →* M, ρ = ρ'.comp Mp.proj) ↔ ρ (Mp.kUp (2 * Real.pi)) = 1 := by
  rw [Mp.kUp_two_pi]
  constructor
  · rintro ⟨ρ', rfl⟩
    rw [MonoidHom.comp_apply, Mp.proj_apply, Mp.mat_eps, map_one]
  · intro h
    have key : ∀ g h : Mp, g.mat = h.mat → ρ g = ρ h := fun g h' hm => by
      rcases Mp.eq_or_eq_mul_eps hm with rfl | rfl
      · rfl
      · rw [map_mul, h, mul_one]
    refine ⟨⟨⟨fun γ => ρ (Mp.std γ), ?_⟩, fun γ δ => ?_⟩, ?_⟩
    · rw [key (Mp.std 1) 1 rfl, map_one]
    · simp only
      rw [← map_mul]; exact key _ _ rfl
    · ext g
      exact key _ _ rfl

lemma Mp.kMat_two_pi : Mp.kMat (2 * Real.pi) = 1 := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mp.kMat]

/-- **Corollary 7.5, no half-integral `K`-type in representations of `SL₂(ℝ)`**: if `v ≠ 0` in a
representation of `SL₂(ℝ)` satisfies `ρ(k(θ)) v = e^{iκθ} v` for all `θ`, then `κ` is an integer. In
particular `κ ≠ 3/2`. -/
theorem type_integral {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : SL(2, ℝ) →* (V →ₗ[ℂ] V))
    {v : V} (hv : v ≠ 0) {κ : ℝ} (h : ∀ θ : ℝ, ρ (Mp.kMat θ) v = exp (κ * θ * I) • v) :
    (∃ n : ℤ, κ = n) ∧ κ ≠ 3 / 2 := by
  have h1 := h (2 * Real.pi)
  rw [Mp.kMat_two_pi, map_one, Module.End.one_apply] at h1
  have h2 : exp (κ * (2 * Real.pi : ℝ) * I) = 1 := by
    by_contra h3
    have h4 : (exp (κ * (2 * Real.pi : ℝ) * I) - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    exact (smul_eq_zero.1 h4).elim (fun h5 => h3 (sub_eq_zero.1 h5)) hv
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h2
  have h5 : (κ : ℂ) = ((n : ℝ) : ℂ) := by
    have h6 := two_pi_I_ne_zero
    refine mul_right_cancel₀ h6 ?_
    push_cast at hn ⊢
    linear_combination hn
  have h6 : κ = n := by exact_mod_cast h5
  refine ⟨⟨n, h6⟩, fun h7 => ?_⟩
  rw [h6] at h7
  have h8 : (2 * n : ℤ) = 3 := by
    have : (2 * n : ℝ) = 3 := by linarith
    exact_mod_cast this
  omega

end ThreeModels
