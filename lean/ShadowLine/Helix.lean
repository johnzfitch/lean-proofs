/-
"The Shadow Line", Lemma 2.1, first half of the proof: holomorphic helices of proper order 3 in
`ℂH²(-4)` and their linear system.

A curve in `ℂH²` is given by its horizontal lift `γ` to the anti-de Sitter space
`{z ∈ ℂ^{1,2} : form z z = -1}`, and a vector field along it by its horizontal lift `X`. The
covariant derivative of `ℂH²` is then the horizontal part of the derivative `X'`, which is
`X' + form γ X' • γ` (`covD`). With this the Frenet equations are stated as in the paper
(`IsHolomorphicHelix`).

The file proves the statements of the paper on the numbers `τ_{ij} = ⟨V_i, J V_j⟩` (`helix_torsion`)
and that the lift, the tangent vector and the unit vector `ε₂` satisfy a linear system with constant
coefficients (`helix_frame`). The sign `σ` is the sign that the paper removes by replacing `J` by
`-J`. The matrix of the system is skew for the form (`helix_skew`), and its characteristic
polynomial is the cubic of the paper (`charpoly_helix`).
-/
import ShadowLine.HyperbolicModel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace ShadowLine

open Complex ComplexConjugate Matrix

/-! ### Holomorphic helices -/

/-- The covariant derivative of `ℂH²` along a curve with horizontal lift `γ`, for a vector field
with horizontal lift `X`: the part of `X'` that is orthogonal to `γ`. -/
noncomputable def covD (γ X : ℝ → Fin 3 → ℂ) (s : ℝ) : Fin 3 → ℂ :=
  deriv X s + form (γ s) (deriv X s) • γ s

/-- `γ` is the horizontal lift of a holomorphic helix in `ℂH²(-4)` with the curvatures `κ₁, κ₂` and
the Frenet frame `V 0, V 1, V 2` (`V₁, V₂, V₃` in the paper). The Riemannian metric is the real
part of the form, `J` is the multiplication by `i`, and "holomorphic" means that the numbers
`⟨V_i, J V_j⟩` are constant. The helix has proper order 3 if `κ₁` and `κ₂` are positive. -/
structure IsHolomorphicHelix (κ₁ κ₂ : ℝ) (γ : ℝ → Fin 3 → ℂ) (V : Fin 3 → ℝ → Fin 3 → ℂ) :
    Prop where
  point : ∀ s, form (γ s) (γ s) = -1
  tangent : ∀ s, HasDerivAt γ (V 0 s) s
  differentiable : ∀ i, Differentiable ℝ (V i)
  horizontal : ∀ i s, form (γ s) (V i s) = 0
  orthonormal : ∀ i j s, (form (V i s) (V j s)).re = if i = j then 1 else 0
  frenet₁ : ∀ s, covD γ (V 0) s = (κ₁ : ℂ) • V 1 s
  frenet₂ : ∀ s, covD γ (V 1) s = -(κ₁ : ℂ) • V 0 s + (κ₂ : ℂ) • V 2 s
  frenet₃ : ∀ s, covD γ (V 2) s = -(κ₂ : ℂ) • V 1 s
  holomorphic : ∀ i j, ∃ c : ℝ, ∀ s, (form (V i s) (I • V j s)).re = c

/-- `K = √(κ₁² + κ₂²)`. -/
noncomputable def bigK (κ₁ κ₂ : ℝ) : ℝ := √(κ₁ ^ 2 + κ₂ ^ 2)

lemma bigK_sq (κ₁ κ₂ : ℝ) : bigK κ₁ κ₂ ^ 2 = κ₁ ^ 2 + κ₂ ^ 2 := Real.sq_sqrt (by positivity)

lemma bigK_pos {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) : 0 < bigK κ₁ κ₂ := Real.sqrt_pos.2 (by positivity)

/-- Three vectors `z, u, v` of `ℂ³` with Gram matrix `diag(-1, 1, 1)` span the space: a vector that
is orthogonal to them is zero. -/
lemma eq_zero_of_orthogonal {z u v x : Fin 3 → ℂ} (hz : form z z = -1) (hu : form u u = 1)
    (hv : form v v = 1) (hzu : form z u = 0) (hzv : form z v = 0) (huv : form u v = 0)
    (h1 : form z x = 0) (h2 : form u x = 0) (h3 : form v x = 0) : x = 0 := by
  set P : Matrix (Fin 3) (Fin 3) ℂ := of fun i j =>
    (if j = 0 then -1 else 1) * conj (![z, u, v] i j) with hP
  have hmul : ∀ y : Fin 3 → ℂ, P *ᵥ y = ![form z y, form u y, form v y] := fun y => by
    funext i
    rw [mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [hP, form, Fin.sum_univ_two] <;> ring
  have huz : form u z = 0 := by rw [← form_conj, hzu, map_zero]
  have hvz : form v z = 0 := by rw [← form_conj, hzv, map_zero]
  have hvu : form v u = 0 := by rw [← form_conj, huv, map_zero]
  have hPQ : P * (of ![z, u, v])ᵀ = diagonal ![-1, 1, 1] := by
    ext i j
    have h4 : (P * (of ![z, u, v])ᵀ) i j = (P *ᵥ (![z, u, v] j)) i := by
      rw [mul_apply, mulVec, dotProduct]
      rfl
    rw [h4, hmul]
    fin_cases i <;> fin_cases j <;> simp [hz, hu, hv, hzu, hzv, huv, huz, hvz, hvu]
  have hdet : P.det ≠ 0 := by
    intro h0
    have h4 := congrArg det hPQ
    rw [det_mul, h0, zero_mul, det_diagonal, Fin.prod_univ_three] at h4
    simp at h4
  refine eq_zero_of_mulVec_eq_zero hdet ?_
  rw [hmul, h1, h2, h3]
  funext i
  fin_cases i <;> rfl

section Reduction

variable {κ₁ κ₂ : ℝ} {γ : ℝ → Fin 3 → ℂ} {V : Fin 3 → ℝ → Fin 3 → ℂ}

namespace IsHolomorphicHelix

variable (H : IsHolomorphicHelix κ₁ κ₂ γ V)

include H

lemma form_self_eq (i : Fin 3) (s : ℝ) : form (V i s) (V i s) = 1 :=
  Complex.ext (by rw [H.orthonormal, ite_eq_left rfl, one_re]) (by rw [form_self_im, one_im])

lemma hasDerivAt (i : Fin 3) (s : ℝ) : HasDerivAt (V i) (deriv (V i) s) s :=
  (H.differentiable i s).hasDerivAt

lemma form_vec_point (i : Fin 3) (s : ℝ) : form (V i s) (γ s) = 0 := by
  rw [← form_conj, H.horizontal, map_zero]

/-- The vertical part of `V_i'`. -/
lemma form_deriv (i : Fin 3) (s : ℝ) : form (γ s) (deriv (V i) s) = -form (V 0 s) (V i s) := by
  have h1 := hasDerivAt_form (H.tangent s) (H.hasDerivAt i s)
  have h2 : (fun s => form (γ s) (V i s)) = fun _ => 0 := funext (H.horizontal i)
  rw [h2] at h1
  linear_combination h1.unique (hasDerivAt_const s 0)

/-- `V_i' = ∇V_i + form V₁ V_i • γ`. -/
lemma deriv_eq (i : Fin 3) (s : ℝ) :
    deriv (V i) s = covD γ (V i) s + form (V 0 s) (V i s) • γ s := by
  rw [covD, H.form_deriv]; module

lemma deriv_zero (s : ℝ) : deriv (V 0) s = (κ₁ : ℂ) • V 1 s + γ s := by
  rw [H.deriv_eq, H.frenet₁, H.form_self_eq, one_smul]

/-- `form V_i V_j = -i τ_{ij}` is constant and imaginary for `i ≠ j`. -/
lemma form_ne (i j : Fin 3) (hij : i ≠ j) : ∃ c : ℝ, ∀ s, form (V i s) (V j s) = -(c * I) := by
  obtain ⟨c, hc⟩ := H.holomorphic i j
  refine ⟨c, fun s => Complex.ext ?_ ?_⟩
  · rw [H.orthonormal, ite_eq_right hij]; simp
  · have h1 := hc s
    rw [form_smul_right] at h1
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at h1
    simp only [neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linarith

/-- `κ₂ τ₁₃ = 0`, from the derivative of `τ₁₂`. -/
lemma form_zero_two (h2 : 0 < κ₂) (s : ℝ) : form (V 0 s) (V 2 s) = 0 := by
  obtain ⟨c, hc⟩ := H.form_ne 0 1 (by decide)
  have h1 := hasDerivAt_form (H.hasDerivAt 0 s) (H.hasDerivAt 1 s)
  rw [show (fun s => form (V 0 s) (V 1 s)) = fun _ => -(c * I) from funext hc] at h1
  have h3 := h1.unique (hasDerivAt_const s _)
  rw [H.deriv_zero, H.deriv_eq 1, H.frenet₂] at h3
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, H.horizontal,
    H.form_vec_point, H.form_self_eq, conj_ofReal] at h3
  have h4 : (κ₂ : ℂ) * form (V 0 s) (V 2 s) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 h4).resolve_left (by exact_mod_cast h2.ne')

/-- `κ₁ τ₂₃ = κ₂ τ₁₂`, from the derivative of `τ₁₃`. -/
lemma form_one_two (h2 : 0 < κ₂) (s : ℝ) :
    (κ₁ : ℂ) * form (V 1 s) (V 2 s) = κ₂ * form (V 0 s) (V 1 s) := by
  have h1 := hasDerivAt_form (H.hasDerivAt 0 s) (H.hasDerivAt 2 s)
  rw [show (fun s => form (V 0 s) (V 2 s)) = fun _ => 0 from funext (H.form_zero_two h2)] at h1
  have h3 := h1.unique (hasDerivAt_const s _)
  rw [H.deriv_zero, H.deriv_eq 2, H.frenet₃] at h3
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, H.horizontal,
    H.form_vec_point, H.form_zero_two h2, conj_ofReal] at h3
  linear_combination h3

/-- The expansion of `V₂` in the unitary basis `V₁, V₃` of the tangent space. -/
lemma expand (h2 : 0 < κ₂) (s : ℝ) :
    V 1 s = form (V 0 s) (V 1 s) • V 0 s + form (V 2 s) (V 1 s) • V 2 s := by
  have h3 := H.form_zero_two h2 s
  have h4 : form (V 2 s) (V 0 s) = 0 := by rw [← form_conj, h3, map_zero]
  rw [← sub_eq_zero]
  refine eq_zero_of_orthogonal (H.point s) (H.form_self_eq 0 s) (H.form_self_eq 2 s)
    (H.horizontal 0 s) (H.horizontal 2 s) h3 ?_ ?_ ?_ <;>
  simp only [form_sub_right, form_add_right, form_smul_right, H.horizontal, H.form_self_eq, h3, h4]
    <;> ring

/-- There is a sign `σ` with `form V₁ V₂ = iσ κ₁/K` and `form V₂ V₃ = iσ κ₂/K`. -/
lemma exists_sign (h1 : 0 < κ₁) (h2 : 0 < κ₂) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s,
    form (V 0 s) (V 1 s) = I * σ * (κ₁ / bigK κ₁ κ₂) ∧
      form (V 1 s) (V 2 s) = I * σ * (κ₂ / bigK κ₁ κ₂) := by
  obtain ⟨c, hc⟩ := H.form_ne 0 1 (by decide)
  obtain ⟨d, hd⟩ := H.form_ne 1 2 (by decide)
  have hK := bigK_pos (κ₂ := κ₂) h1
  have hKC : (bigK κ₁ κ₂ : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h3 : κ₁ * d = κ₂ * c := by
    have h4 := H.form_one_two h2 0
    rw [hc, hd] at h4
    have h5 : ((κ₁ * d : ℝ) : ℂ) * I = ((κ₂ * c : ℝ) : ℂ) * I := by
      push_cast; linear_combination -h4
    exact_mod_cast mul_right_cancel₀ I_ne_zero h5
  have h4 : c ^ 2 + d ^ 2 = 1 := by
    have h5 := congrArg (form (V 1 0)) (H.expand h2 0)
    have h6 : form (V 2 0) (V 1 0) = d * I := by
      rw [← form_conj, hd]; simp
    have h7 : form (V 1 0) (V 0 0) = c * I := by
      rw [← form_conj, hc]; simp
    rw [H.form_self_eq, form_add_right, form_smul_right, form_smul_right, h6, h7, hc, hd] at h5
    have h8 : ((c ^ 2 + d ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast; linear_combination -h5 + (c ^ 2 + d ^ 2 : ℂ) * I_sq
    exact_mod_cast h8
  have h5 : (c * bigK κ₁ κ₂) ^ 2 = κ₁ ^ 2 := by
    rw [mul_pow, bigK_sq]
    have h6 : κ₁ ^ 2 * (c ^ 2 + d ^ 2) = κ₁ ^ 2 := by rw [h4, mul_one]
    have h7 : (κ₁ * d) ^ 2 = (κ₂ * c) ^ 2 := by rw [h3]
    nlinarith
  have key : ∀ σ : ℝ, c * bigK κ₁ κ₂ = -σ * κ₁ → ∀ s,
      form (V 0 s) (V 1 s) = I * σ * (κ₁ / bigK κ₁ κ₂) ∧
        form (V 1 s) (V 2 s) = I * σ * (κ₂ / bigK κ₁ κ₂) := by
    intro σ hσ s
    have h6 : d * bigK κ₁ κ₂ = -σ * κ₂ := by
      have : κ₁ * (d * bigK κ₁ κ₂) = κ₁ * (-σ * κ₂) := by
        linear_combination bigK κ₁ κ₂ * h3 + κ₂ * hσ
      exact mul_left_cancel₀ h1.ne' this
    have h7 : (c : ℂ) * bigK κ₁ κ₂ = -σ * κ₁ := by exact_mod_cast hσ
    have h8 : (d : ℂ) * bigK κ₁ κ₂ = -σ * κ₂ := by exact_mod_cast h6
    rw [hc, hd]
    constructor
    · field_simp
      linear_combination -h7
    · field_simp
      linear_combination -h8
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h | h
  · exact ⟨-1, Or.inr rfl, key _ (by rw [h]; ring)⟩
  · exact ⟨1, Or.inl rfl, key _ (by rw [h]; ring)⟩

end IsHolomorphicHelix

/-- Proof of **Lemma 2.1**: `τ₁₃ = 0`, `|τ₁₂| = κ₁/K` and `|τ₂₃| = κ₂/K`, where
`τ_{ij} = ⟨V_i, J V_j⟩`. -/
theorem helix_torsion (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) (s : ℝ) :
    (form (V 0 s) (I • V 2 s)).re = 0 ∧
      |(form (V 0 s) (I • V 1 s)).re| = κ₁ / bigK κ₁ κ₂ ∧
      |(form (V 1 s) (I • V 2 s)).re| = κ₂ / bigK κ₁ κ₂ := by
  obtain ⟨σ, hσ, h⟩ := H.exists_sign h1 h2
  have hK := bigK_pos (κ₂ := κ₂) h1
  have key : ∀ x : ℝ, 0 < x → |(I * (I * σ * (x / bigK κ₁ κ₂))).re| = x / bigK κ₁ κ₂ := by
    intro x hx
    have h3 : I * (I * σ * (x / bigK κ₁ κ₂)) = ((-(σ * (x / bigK κ₁ κ₂)) : ℝ) : ℂ) := by
      push_cast; linear_combination (σ * (x / bigK κ₁ κ₂) : ℂ) * I_sq
    have h4 : 0 < x / bigK κ₁ κ₂ := by positivity
    rw [h3, ofReal_re, abs_neg, abs_mul, abs_of_pos h4]
    rcases hσ with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [form_smul_right, H.form_zero_two h2, mul_zero, zero_re]
  · rw [form_smul_right, (h s).1, key _ h1]
  · rw [form_smul_right, (h s).2, key _ h2]

/-- Proof of **Lemma 2.1**: the Frenet equations are a linear system with constant coefficients.
There are a sign `σ` and a unit vector field `ε` (`ε₂` in the paper) such that `γ, V₁, ε` is a
unitary frame with `V₂ = iσ(κ₁/K) V₁ + (κ₂/K) ε` and `V₃ = iσ ε`, and
`γ' = V₁`, `V₁' = γ + iσ(κ₁²/K) V₁ + (κ₁κ₂/K) ε`, `ε' = -(κ₁κ₂/K) V₁ + iσ(κ₂²/K) ε`. -/
theorem helix_frame (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    ∃ (σ : ℝ) (ε : ℝ → Fin 3 → ℂ), (σ = 1 ∨ σ = -1) ∧ ∀ s,
      (form (ε s) (ε s) = 1 ∧ form (γ s) (ε s) = 0 ∧ form (V 0 s) (ε s) = 0) ∧
      V 1 s = (I * σ * (κ₁ / bigK κ₁ κ₂)) • V 0 s + (κ₂ / bigK κ₁ κ₂ : ℂ) • ε s ∧
      V 2 s = (I * σ) • ε s ∧ HasDerivAt γ (V 0 s) s ∧
      HasDerivAt (V 0) (γ s + (I * σ * (κ₁ ^ 2 / bigK κ₁ κ₂)) • V 0 s +
        (κ₁ * κ₂ / bigK κ₁ κ₂ : ℂ) • ε s) s ∧
      HasDerivAt ε (-(κ₁ * κ₂ / bigK κ₁ κ₂ : ℂ) • V 0 s +
        (I * σ * (κ₂ ^ 2 / bigK κ₁ κ₂)) • ε s) s := by
  obtain ⟨σ, hσ, h⟩ := H.exists_sign h1 h2
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp
  have hI := I_sq
  refine ⟨σ, fun s => (-(I * σ)) • V 2 s, hσ, fun s => ?_⟩
  have h02 := H.form_zero_two h2 s
  have hs : (I * σ : ℂ) * (-(I * σ)) = 1 := by linear_combination -(σ : ℂ) ^ 2 * hI + hσ2
  have hconj : conj (-(I * σ : ℂ)) = I * σ := by simp
  have hV2 : V 2 s = (I * σ : ℂ) • (-(I * σ : ℂ)) • V 2 s := by rw [smul_smul, hs, one_smul]
  have h21 : form (V 2 s) (V 1 s) = -(I * σ * (κ₂ / bigK κ₁ κ₂)) := by
    rw [← form_conj, (h s).2]; simp
  have hV1 : V 1 s = (I * σ * (κ₁ / bigK κ₁ κ₂)) • V 0 s +
      (κ₂ / bigK κ₁ κ₂ : ℂ) • (-(I * σ : ℂ)) • V 2 s := by
    conv_lhs => rw [H.expand h2 s, (h s).1, h21]
    module
  refine ⟨⟨?_, ?_, ?_⟩, hV1, hV2, H.tangent s, ?_, ?_⟩
  · rw [form_smul_left, form_smul_right, H.form_self_eq, hconj]
    linear_combination hs
  · rw [form_smul_right, H.horizontal, mul_zero]
  · rw [form_smul_right, h02, mul_zero]
  · refine (H.hasDerivAt 0 s).congr_deriv ?_
    rw [H.deriv_zero, hV1]
    module
  · refine ((H.hasDerivAt 2 s).const_smul (-(I * σ : ℂ))).congr_deriv ?_
    rw [H.deriv_eq 2, H.frenet₃, h02, zero_smul, add_zero, hV1]
    simp only [smul_add, smul_smul]
    congr 2
    · linear_combination (κ₂ * (κ₁ / bigK κ₁ κ₂) : ℂ) * (σ ^ 2 * hI - hσ2)
    · ring

end Reduction

/-! ### The matrix of the system -/

/-- The matrix `A` in the proof of Lemma 2.1. -/
noncomputable def helixMatrix (κ₁ κ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0;
    1, I * (κ₁ ^ 2 / bigK κ₁ κ₂), -(κ₁ * κ₂ / bigK κ₁ κ₂);
    0, κ₁ * κ₂ / bigK κ₁ κ₂, I * (κ₂ ^ 2 / bigK κ₁ κ₂)]

/-- The characteristic cubic `λ³ - Kλ² + λ - κ₂²/K` of Lemma 2.1. -/
noncomputable def helixCubic (κ₁ κ₂ : ℝ) (x : ℂ) : ℂ :=
  x ^ 3 - bigK κ₁ κ₂ * x ^ 2 + x - κ₂ ^ 2 / bigK κ₁ κ₂

/-- The matrix `A` is skew for the form of signature `(1,2)`. -/
theorem helix_skew (κ₁ κ₂ : ℝ) (v w : Fin 3 → ℂ) :
    form (helixMatrix κ₁ κ₂ *ᵥ v) w + form v (helixMatrix κ₁ κ₂ *ᵥ w) = 0 := by
  simp only [form, helixMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [map_div₀]
  ring

/-- The characteristic polynomial of `A` at `iλ` is `-i` times the characteristic cubic. -/
theorem charpoly_helix {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) (x : ℂ) :
    ((I * x) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - helixMatrix κ₁ κ₂).det =
      -I * helixCubic κ₁ κ₂ x := by
  have hK : (bigK κ₁ κ₂ : ℂ) ≠ 0 := by exact_mod_cast (bigK_pos (κ₂ := κ₂) h1).ne'
  have h2 : (bigK κ₁ κ₂ : ℂ) ^ 2 = κ₁ ^ 2 + κ₂ ^ 2 := by exact_mod_cast bigK_sq κ₁ κ₂
  rw [det_fin_three]
  simp [helixMatrix, helixCubic]
  field_simp
  linear_combination (-(x ^ 2 * bigK κ₁ κ₂)) * h2 +
    x * (x * bigK κ₁ κ₂ - κ₁ ^ 2) * (x * bigK κ₁ κ₂ - κ₂ ^ 2) * I_sq

end ShadowLine
