/-
"The Shadow Line", Lemma 3.1: ruled hypersurfaces, normal geodesics, focal points, and the
deformation of the hypersurfaces `M_r` in the smooth topology.

`HR = M_0` is ruled: through each point passes a totally geodesic complex hyperplane contained in
`HR` (`ruled_zero`). For `r ≠ 0` no segment of a geodesic lies in `M_r` (`Mr_no_geodesic`), so `M_r`
contains no part of such a hyperplane and is not ruled (`Mr_ruled_iff`). Idea of the proof: along a
geodesic the equation of `M_r` is an identity of polynomials in `e^{2s}`, and its coefficients
vanish only if `r = 0`.

The normal geodesic of `M_r` at a point leads after the time `s` to a point of `M_{r+s}`
(`normal_geodesic`). In coordinates this map is explicit and has an explicit inverse, so it is an
immersion for all `s`: `M_r` has no focal points (`no_focal_points`).

The parametrization of `M_r` is a smooth function of `r` and of the coordinates
(`contDiff_deformation`). For `r → ∞` the hypersurface through a fixed point is a graph over the
horosphere that depends smoothly on `1/sinh r`, also at the value 0 (`smooth_limit`).
-/
import Mathlib.Algebra.Polynomial.Roots
import ShadowLine.LieHypersurface
import ShadowLine.SlabSpectrum
import ShadowLine.SolvableGroup

namespace ShadowLine

open Complex ComplexConjugate Matrix Set

variable {n m : ℕ}

/-! ### Ruled hypersurfaces -/

/-- A hypersurface of `ℂHⁿ`, given as a set of lifts, is ruled: through each of its points there is
a totally geodesic complex hyperplane `q^⊥`, with `form q q = 1`, that is contained in it. -/
def IsRuled (M : Set (Fin (n + 1) → ℂ)) : Prop :=
  ∀ z ∈ M, ∃ q, form q q = 1 ∧ form q z = 0 ∧ ∀ w, form w w = -1 → form q w = 0 → w ∈ M

/-- **Lemma 3.1 (1)**: `HR = M_0` is ruled. -/
theorem ruled_zero : IsRuled (Mr m 0) := by
  rintro z ⟨c, t, ζ, v, hc, rfl, h0⟩
  have key : ∀ (c' : ℂ) (t' : ℝ) (ζ' : Fin (m + 1) → ℂ) (v' : ℝ),
      form (eVec + conj (ζ 0) • pInf) (c' • lift t' ζ' v') =
        c' * Real.exp (-t') * (ζ' 0 - ζ 0) := fun c' t' ζ' v' => by
    rw [form_smul_right, form_add_left, form_smul_left, form_eVec, form_pInf, conj_conj]; ring
  refine ⟨eVec + conj (ζ 0) • pInf, ?_, by rw [key, sub_self, mul_zero], fun w hw h => ?_⟩
  · rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, form_eVec_self, form_eVec_pInf, form_pInf_eVec,
      pInf_null.2]; ring
  · obtain ⟨c', t', ζ', v', hc', rfl⟩ := exists_coords hw
    refine ⟨c', t', ζ', v', hc', rfl, ?_⟩
    rw [key] at h
    have h1 : c' * (Real.exp (-t') : ℂ) ≠ 0 := mul_ne_zero
      (norm_ne_zero_iff.1 (by rw [hc']; exact one_ne_zero)) (by exact_mod_cast (Real.exp_pos _).ne')
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h1), h0, Real.sinh_zero, mul_zero, mul_zero]

/-- The equation of `M_r` without coordinates. -/
lemma Mr_equation {r : ℝ} {w : Fin (m + 2 + 1) → ℂ} (hw : w ∈ Mr m r) :
    -(form eVec w * conj (form pInf w)).re = Real.sinh r * ‖form pInf w‖ := by
  obtain ⟨c, t, ζ, v, hc, rfl, h0⟩ := hw
  have hcc : c * conj c = 1 := by rw [mul_conj', hc]; simp
  have h1 : form eVec (c • lift t ζ v) * conj (form pInf (c • lift t ζ v)) =
      ((-Real.exp (-t) ^ 2 : ℝ) : ℂ) * ζ 0 := by
    rw [form_smul_right, form_smul_right, form_eVec, form_pInf, map_mul, map_neg, conj_ofReal]
    push_cast
    linear_combination (-exp (-t) ^ 2 * ζ 0) * hcc
  rw [h1, re_ofReal_mul, h0, form_smul_right, form_pInf, norm_mul, hc, one_mul, norm_neg, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  linear_combination (Real.exp (-t) * Real.sinh r) * exp_neg_mul t

/-- **Lemma 3.1 (2)**: for `r ≠ 0` no segment of a geodesic lies in `M_r`. -/
theorem Mr_no_geodesic {r : ℝ} (hr : r ≠ 0) {z₀ u : Fin (m + 2 + 1) → ℂ} (h0 : form z₀ z₀ = -1)
    {a b : ℝ} (hab : a < b) :
    ¬ ∀ s ∈ Ioo a b, (Real.cosh s : ℂ) • z₀ + (Real.sinh s : ℂ) • u ∈ Mr m r := by
  intro h
  set k := Real.sinh r with hk
  have hk0 : k ≠ 0 := fun h1 => hr (Real.sinh_eq_zero.1 h1)
  set a₁ := form eVec z₀ + form eVec u with ha₁
  set a₂ := form eVec z₀ - form eVec u with ha₂
  set b₁ := form pInf z₀ + form pInf u with hb₁
  set b₂ := form pInf z₀ - form pInf u with hb₂
  -- the equation of `M_r` along the geodesic, in `Y = e^{2s}`
  have key : ∀ s ∈ Ioo a b, ((a₁ * conj b₁).re * Real.exp (2 * s) ^ 2 +
      (a₁ * conj b₂ + a₂ * conj b₁).re * Real.exp (2 * s) + (a₂ * conj b₂).re) ^ 2 =
      4 * k ^ 2 * Real.exp (2 * s) * (normSq b₁ * Real.exp (2 * s) ^ 2 +
        2 * (b₁ * conj b₂).re * Real.exp (2 * s) + normSq b₂) := fun s hs => by
    have h1 := Mr_equation (h s hs)
    have hw : ∀ q, form q ((Real.cosh s : ℂ) • z₀ + (Real.sinh s : ℂ) • u) =
        ((Real.exp (-s) / 2 : ℝ) : ℂ) * ((Real.exp (2 * s) : ℝ) * (form q z₀ + form q u) +
          (form q z₀ - form q u)) := fun q => by
      have h2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
      have h3 : (Real.exp (-s) : ℂ) * Real.exp s = 1 := by exact_mod_cast exp_neg_mul s
      rw [form_add_right, form_smul_right, form_smul_right, Real.cosh_eq, Real.sinh_eq, h2]
      push_cast at h3 ⊢
      linear_combination (-(exp s) * (form q z₀ + form q u) / 2) * h3
    rw [hw, hw, ← ha₁, ← ha₂, ← hb₁, ← hb₂] at h1
    have hEY : 4 * (Real.exp (-s) / 2) ^ 2 * Real.exp (2 * s) = 1 := by
      have h2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
      have h3 := exp_neg_mul s
      rw [h2]; linear_combination (Real.exp (-s) * Real.exp s + 1) * h3
    generalize Real.exp (2 * s) = Y at h1 hEY ⊢
    generalize Real.exp (-s) / 2 = E at h1 hEY
    have h4 : (((E : ℝ) : ℂ) * ((Y : ℝ) * a₁ + a₂) * conj ((E : ℂ) * ((Y : ℝ) * b₁ + b₂))).re =
        E ^ 2 * ((a₁ * conj b₁).re * Y ^ 2 + (a₁ * conj b₂ + a₂ * conj b₁).re * Y +
          (a₂ * conj b₂).re) := by
      simp only [map_mul, map_add, conj_ofReal, mul_re, add_re, mul_im, add_im, ofReal_re,
        ofReal_im, conj_re, conj_im]; ring
    have h5 : ‖(E : ℂ) * ((Y : ℝ) * b₁ + b₂)‖ ^ 2 = E ^ 2 * (normSq b₁ * Y ^ 2 +
        2 * (b₁ * conj b₂).re * Y + normSq b₂) := by
      rw [← normSq_eq_norm_sq]
      simp only [normSq_apply, mul_re, add_re, mul_im, add_im, ofReal_re, ofReal_im,
        conj_re, conj_im]; ring
    rw [h4] at h1
    generalize (a₁ * conj b₁).re * Y ^ 2 + (a₁ * conj b₂ + a₂ * conj b₁).re * Y +
      (a₂ * conj b₂).re = S at h1 ⊢
    generalize normSq b₁ * Y ^ 2 + 2 * (b₁ * conj b₂).re * Y + normSq b₂ = T at h5 ⊢
    have h6 : (E ^ 2 * S) ^ 2 = k ^ 2 * (E ^ 2 * T) := by
      rw [← h5, ← mul_pow, ← h1, neg_sq]
    linear_combination 16 * Y ^ 2 * h6 -
      (S ^ 2 * (1 + 4 * E ^ 2 * Y) - 4 * Y * k ^ 2 * T) * hEY
  -- so it is an identity of polynomials
  open Polynomial in
  have hpoly : (C (a₁ * conj b₁).re * X ^ 2 + C (a₁ * conj b₂ + a₂ * conj b₁).re * X +
      C (a₂ * conj b₂).re) ^ 2 = C (4 * k ^ 2) * X * (C (normSq b₁) * X ^ 2 +
        C (2 * (b₁ * conj b₂).re) * X + C (normSq b₂)) := by
    refine eq_of_infinite_eval_eq _ _ (((Ioo_infinite hab).image
      (f := fun s : ℝ => Real.exp (2 * s)) fun s _ t _ hst => ?_).mono ?_)
    · have := Real.exp_injective hst; linarith
    · rintro _ ⟨s, hs, rfl⟩
      simpa using key s hs
  have hev : ∀ Y : ℝ, ((a₁ * conj b₁).re * Y ^ 2 + (a₁ * conj b₂ + a₂ * conj b₁).re * Y +
      (a₂ * conj b₂).re) ^ 2 = 4 * k ^ 2 * Y * (normSq b₁ * Y ^ 2 +
        2 * (b₁ * conj b₂).re * Y + normSq b₂) := fun Y => by
    simpa using congrArg (Polynomial.eval Y) hpoly
  generalize (a₁ * conj b₁).re = A at hev
  generalize (a₁ * conj b₂ + a₂ * conj b₁).re = B at hev
  generalize (a₂ * conj b₂).re = D at hev
  generalize (b₁ * conj b₂).re = Q at hev
  have hD : D = 0 := by have := hev 0; simpa using this
  subst hD
  have e1 := hev 1
  have e2 := hev (-1)
  have e3 := hev 2
  have e4 := hev (-2)
  have hA : A = 0 := by
    have : A ^ 2 = 0 := by nlinarith
    simpa using this
  subst hA
  have hb : 4 * k ^ 2 * (normSq b₁ + normSq b₂) = 0 := by nlinarith
  have hb' := (mul_eq_zero.1 hb).resolve_left (by positivity)
  have n1 := normSq_nonneg b₁
  have n2 := normSq_nonneg b₂
  have b1 : b₁ = 0 := normSq_eq_zero.1 (by linarith)
  have b2 : b₂ = 0 := normSq_eq_zero.1 (by linarith)
  have h1 : form pInf z₀ = 0 := by
    rw [hb₁] at b1; rw [hb₂] at b2
    linear_combination (1 / 2 : ℂ) * b1 + (1 / 2 : ℂ) * b2
  exact pInf_null.1 (eq_zero_of_null h0 (by rw [← form_conj, h1, map_zero]) pInf_null.2)

/-- On the horizontal vectors the form is positive. -/
lemma form_pos {z w : Fin (n + 1) → ℂ} (hz : form z z = -1) (hw : form z w = 0) (h0 : w ≠ 0) :
    0 < (form w w).re := by
  have hww : form w w = ((form w w).re : ℂ) :=
    Complex.ext rfl (by rw [form_self_im, ofReal_im])
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h1 | h1
  · set c := √(-(form w w).re) with hc
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (neg_pos.2 h1)).ne'
    have hc2 : (c : ℂ) ^ 2 = -form w w := by
      rw [hww, hc]; exact_mod_cast Real.sq_sqrt (neg_pos.2 h1).le
    have h2 := one_le_norm_form hz (w := (c : ℂ)⁻¹ • w) (by
      rw [form_smul_left, form_smul_right, map_inv₀, conj_ofReal]
      field_simp
      rw [hc2, neg_neg])
    rw [form_smul_right, hw, mul_zero, norm_zero] at h2
    exact absurd h2 (by norm_num)
  · exact h0 (eq_zero_of_null hz hw (by rw [hww, h1, ofReal_zero]))

/-- **Lemma 3.1 (2)**: for `r ≠ 0` the hypersurface `M_r` contains no totally geodesic complex
hyperplane. So it is not ruled. -/
theorem Mr_no_hyperplane {r : ℝ} (hr : r ≠ 0) (q : Fin (m + 2 + 1) → ℂ) {z : Fin (m + 2 + 1) → ℂ}
    (hz : form z z = -1) (hq : form q z = 0) :
    ¬ ∀ w, form w w = -1 → form q w = 0 → w ∈ Mr m r := by
  intro h
  -- a unit vector `u` that is orthogonal to `z` and `q`
  let f : (Fin (m + 2 + 1) → ℂ) →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun w => (form z w, form q w)
      map_add' := fun a b => by simp only [form_add_right, Prod.mk_add_mk]
      map_smul' := fun c a => by simp only [form_smul_right, Prod.smul_mk, smul_eq_mul,
        RingHom.id_apply] }
  have hk : 0 < Module.finrank ℂ (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_le (LinearMap.range f)
    rw [Module.finrank_prod, Module.finrank_self] at h2
    rw [Module.finrank_fin_fun] at h1
    omega
  obtain ⟨⟨u, hu⟩, hu0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  have hu0' : u ≠ 0 := fun h1 => hu0 (Subtype.ext h1)
  have hu1 : form z u = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 hu)
  have hu2 : form q u = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hu)
  have hpos := form_pos hz hu1 hu0'
  have huu : form u u = ((form u u).re : ℂ) := Complex.ext rfl (by rw [form_self_im, ofReal_im])
  set N := √(form u u).re with hN
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  have hN2 : (N : ℂ) ^ 2 = form u u := by
    rw [huu, hN]; exact_mod_cast Real.sq_sqrt hpos.le
  have huz : form u z = 0 := by rw [← form_conj, hu1, map_zero]
  refine Mr_no_geodesic hr (u := (N : ℂ)⁻¹ • u) hz zero_lt_one fun s _ => h _ ?_ ?_
  · have hcs : (Real.cosh s : ℂ) ^ 2 = Real.sinh s ^ 2 + 1 := by exact_mod_cast Real.cosh_sq s
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, hz, hu1, huz,
      map_inv₀, conj_ofReal, ← hN2]
    field_simp
    linear_combination (-(N : ℂ)) * hcs
  · rw [form_add_right, form_smul_right, form_smul_right, form_smul_right, hq, hu2]; ring

/-- **Lemma 3.1 (2)**: `M_r` is not ruled for `r ≠ 0`. -/
theorem Mr_ruled_iff (r : ℝ) : IsRuled (Mr m r) ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    have hz : lift 0 (Pi.single 0 ((Real.sinh r : ℝ) : ℂ)) 0 ∈ Mr m r :=
      ⟨1, _, _, _, norm_one, (one_smul _ _).symm, by
        rw [Pi.single_eq_same, ofReal_re, Real.exp_zero, one_mul]⟩
    obtain ⟨q, -, h1, h2⟩ := h _ hz
    exact Mr_no_hyperplane hr q (lift_point _ _ _) h1 h2
  · rintro rfl
    exact ruled_zero

/-! ### The normal exponential map of `M_r` -/

/-- The number `e^t sinh s/cosh(r + s)`. -/
noncomputable def shift (r s : ℝ) (x : Idx m → ℝ) : ℝ :=
  Real.exp (x none) * (Real.sinh s / Real.cosh (r + s))

/-- The map of the coordinates of `M_r` to those of `M_{r+s}` along the normal geodesics:
`t ↦ t + log(cosh r/cosh(r + s))`, `v ↦ v - η e^t sinh s/cosh(r + s)`, and the other coordinates are
fixed. -/
noncomputable def flow (r s : ℝ) (x : Idx m → ℝ) : Idx m → ℝ
  | none => x none + Real.log (Real.cosh r / Real.cosh (r + s))
  | some none => x (some none) - x (some (some none)) * shift r s x
  | some (some j) => x (some (some j))

lemma exp_flow (r s : ℝ) (x : Idx m → ℝ) : Real.exp (flow r s x none) =
    Real.exp (x none) * (Real.cosh r / Real.cosh (r + s)) := by
  rw [flow, Real.exp_add, Real.exp_log (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]

lemma zeta_flow (r s : ℝ) (x : Idx m → ℝ) : zeta (r + s) (flow r s x) =
    zeta r x + (shift r s x : ℂ) • Pi.single 0 1 := by
  have hc := (Real.cosh_pos (r + s)).ne'
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Pi.add_apply, zeta_zero, zeta_zero, exp_flow, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, flow]
    have h : Real.exp (x none) * (Real.cosh r / Real.cosh (r + s)) * Real.sinh (r + s) =
        Real.exp (x none) * Real.sinh r + shift r s x := by
      have h1 := Real.cosh_add r s
      have h2 := Real.cosh_sq r
      rw [shift, Real.sinh_add]
      field_simp
      rw [h1]; linear_combination Real.sinh s * h2
    rw [h]; push_cast; ring
  · rw [Pi.add_apply, zeta, zeta, Fin.cons_succ, Fin.cons_succ, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j), smul_zero, add_zero]
    simp only [flow]

/-- **Lemma 3.1**: the point at the distance `s` from the point `x` of `M_r` on the normal geodesic
is the point `flow r s x` of `M_{r+s}`. So the hypersurfaces `M_r` are parallel, and `M_r` is the
set of the endpoints of the normal vectors of length `r` of `HR = M_0`. -/
theorem normal_geodesic (r s : ℝ) (x : Idx m → ℝ) :
    (Real.cosh s : ℂ) • param r x + (Real.sinh s : ℂ) • nMr r x =
      param (r + s) (flow r s x) := by
  have hc := (Real.cosh_pos r).ne'
  have hc' := (Real.cosh_pos (r + s)).ne'
  have hsum : ∀ (a b c d : ℂ) (Z Z' : Fin (m + 1) → ℂ),
      siegel a Z b + siegel c Z' d = siegel (a + c) (Z + Z') (b + d) := fun a b c d Z Z' => by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · simp only [siegel, Pi.add_apply, Fin.cons_zero]; ring
    · simp only [siegel, Pi.add_apply, Fin.cons_zero, Fin.cons_succ]; ring
    · simp only [siegel, Pi.add_apply, Fin.cons_succ]
  set κ := Real.cosh (r + s) / Real.cosh r with hκ
  set y := x (some (some none)) with hy
  have hκ1 : Real.cosh s + Real.sinh s * (Real.sinh r / Real.cosh r) = κ := by
    rw [hκ, Real.cosh_add]; field_simp
  have hE := exp_neg_mul (x none)
  have hE' : Real.exp (-flow r s x none) = Real.exp (-x none) * κ := by
    rw [Real.exp_neg, exp_flow, Real.exp_neg, hκ, mul_inv, inv_div]
  have hsh : Real.exp (-x none) * κ * shift r s x = Real.sinh s / Real.cosh r := by
    rw [shift, hκ]; field_simp; linear_combination Real.sinh s * hE
  -- the left side in the coordinates `U`, `Z`, `W`
  have h1 : (Real.cosh s : ℂ) • param r x + (Real.sinh s : ℂ) • nMr r x =
      siegel ((κ * Real.exp (-x none) : ℝ) * ucoord (x none) (zeta r x) (x (some none)) -
          (Real.sinh s / Real.cosh r : ℝ) * (y * I))
        (((κ * Real.exp (-x none) : ℝ) : ℂ) • zeta r x +
          ((Real.sinh s / Real.cosh r : ℝ) : ℂ) • Pi.single 0 1) (κ * Real.exp (-x none) : ℝ) := by
    have h2 : (Real.cosh s : ℂ) • param r x + (Real.sinh s : ℂ) • nMr r x =
        (κ : ℂ) • param r x + ((Real.sinh s / Real.cosh r : ℝ) : ℂ) • (eVec - (y * I) • pInf) := by
      rw [← hκ1, nMr]; push_cast
      module
    rw [h2, param, lift, sub_eq_add_neg, ← neg_smul, eVec, pInf]
    simp only [siegel_smul, hsum]
    congr 1
    · push_cast; ring
    · rw [smul_zero, add_zero, smul_smul]; push_cast; rfl
    · push_cast; ring
  have hns : nsq (zeta r x + (shift r s x : ℂ) • Pi.single 0 1) =
      nsq (zeta r x) + shift r s x ^ 2 + 2 * shift r s x * (zeta r x 0).re := by
    have h2 : nsq (Pi.single 0 1 : Fin (m + 1) → ℂ) = 1 := by
      have := hip_self (Pi.single 0 1 : Fin (m + 1) → ℂ)
      rw [hip_single_left, Pi.single_eq_same] at this
      exact_mod_cast this.symm
    rw [nsq_add, nsq_ofReal_smul, h2, hip_smul_left, conj_ofReal, hip_single_left, re_ofReal_mul]
    ring
  have hre : (zeta r x 0).re = Real.exp (x none) * Real.sinh r := by
    rw [zeta_zero, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  -- the coordinate `u`
  have hu : ucoord (flow r s x none) (zeta r x + (shift r s x : ℂ) • Pi.single 0 1)
      (x (some none) - y * shift r s x) =
        ucoord (x none) (zeta r x) (x (some none)) - (shift r s x * y : ℝ) * I := by
    have h2 : nsq (zeta r x) + shift r s x ^ 2 + 2 * shift r s x * (zeta r x 0).re +
        Real.exp (flow r s x none) ^ 2 = nsq (zeta r x) + Real.exp (x none) ^ 2 := by
      have h3 : 2 * Real.sinh r * Real.sinh s * Real.cosh (r + s) + Real.sinh s ^ 2 +
          Real.cosh r ^ 2 = Real.cosh (r + s) ^ 2 := by
        rw [Real.cosh_add]
        linear_combination (-Real.cosh r ^ 2) * Real.cosh_sq s -
          Real.sinh s ^ 2 * Real.cosh_sq r
      rw [exp_flow, shift, hre]
      field_simp
      linear_combination Real.exp (x none) ^ 2 * h3
    rw [ucoord, ucoord, hns, h2]; push_cast; ring
  rw [h1, param, lift, zeta_flow, hE', show flow r s x (some none) = x (some none) - y * shift r s x
    from rfl, hu, siegel_smul, mul_one, ← hsh]
  congr 1
  · push_cast; ring
  · rw [smul_add, smul_smul]; push_cast; congr 2; ring
  · push_cast; ring

/-- The map of the coordinates is a bijection, with the inverse `flow (r + s) (-s)`. -/
theorem flow_flow (r s : ℝ) (x : Idx m → ℝ) : flow (r + s) (-s) (flow r s x) = x := by
  have hc := (Real.cosh_pos r).ne'
  have hc' := (Real.cosh_pos (r + s)).ne'
  have hr : r + s + -s = r := by ring
  have h1 : shift (r + s) (-s) (flow r s x) = -shift r s x := by
    rw [shift, exp_flow, shift, hr, Real.sinh_neg]; field_simp
  funext i
  match i with
  | none =>
    simp only [flow]
    rw [hr, add_assoc, ← Real.log_mul (div_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
      (div_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne', div_mul_div_cancel₀ hc',
      div_self hc, Real.log_one, add_zero]
  | some none =>
    change x (some none) - x (some (some none)) * shift r s x -
      x (some (some none)) * shift (r + s) (-s) (flow r s x) = x (some none)
    rw [h1]; ring
  | some (some j) => rfl

lemma differentiable_flow (r s : ℝ) : Differentiable ℝ (flow (m := m) r s) := by
  refine differentiable_pi.2 fun i => ?_
  match i with
  | none => simp only [flow]; fun_prop
  | some none => simp only [flow, shift]; fun_prop
  | some (some j) => simp only [flow]; fun_prop

/-- The induced metric of `M_r` is positive definite: `param r` is an immersion. -/
theorem metric_pos (r : ℝ) (x : Idx m → ℝ) {ξ : Idx m → ℝ} (hξ : ξ ≠ 0) :
    0 < ξ ⬝ᵥ metric r x *ᵥ ξ := by
  rw [metric_quad]
  have h1 : 0 < Real.cosh r := Real.cosh_pos r
  have h2 : 0 < Real.exp (-x none) := Real.exp_pos _
  have hs : 0 ≤ ∑ j : Fin m,
      (ξ (some (some (some (j, 0)))) ^ 2 + ξ (some (some (some (j, 1)))) ^ 2) :=
    Finset.sum_nonneg fun j _ => by positivity
  refine lt_of_le_of_ne (by positivity) fun h => hξ ?_
  have a1 : 0 ≤ Real.cosh r ^ 2 * ξ none ^ 2 := by positivity
  have a2 : 0 ≤ Real.exp (-x none) ^ 4 * (ξ (some none) - omg r x ⬝ᵥ ξ) ^ 2 := by positivity
  have a3 : 0 ≤ Real.exp (-x none) ^ 2 * (ξ (some (some none)) ^ 2 + ∑ j : Fin m,
      (ξ (some (some (some (j, 0)))) ^ 2 + ξ (some (some (some (j, 1)))) ^ 2)) := by positivity
  have b1 : ξ none = 0 := by
    have := (mul_eq_zero.1 (le_antisymm (by linarith) a1)).resolve_left (by positivity)
    simpa using this
  have b2 : ξ (some none) - omg r x ⬝ᵥ ξ = 0 := by
    have := (mul_eq_zero.1 (le_antisymm (by linarith) a2)).resolve_left (by positivity)
    simpa using this
  have b3 := (mul_eq_zero.1 (le_antisymm (by linarith) a3)).resolve_left (by positivity)
  have b4 : ξ (some (some none)) = 0 := by
    have := le_antisymm (by linarith) (sq_nonneg (ξ (some (some none))))
    simpa using this
  have b5 : ∀ j k, ξ (some (some (some (j, k)))) = 0 := fun j k => by
    have b6 : ∑ j : Fin m,
        (ξ (some (some (some (j, 0)))) ^ 2 + ξ (some (some (some (j, 1)))) ^ 2) = 0 := by
      rw [b4] at b3; linarith
    have b7 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 b6 j
      (Finset.mem_univ j)
    have c0 : ξ (some (some (some (j, 0)))) = 0 := by
      have := le_antisymm (by nlinarith [sq_nonneg (ξ (some (some (some (j, 1)))))])
        (sq_nonneg (ξ (some (some (some (j, 0))))))
      simpa using this
    have c1 : ξ (some (some (some (j, 1)))) = 0 := by
      have := le_antisymm (by nlinarith [sq_nonneg (ξ (some (some (some (j, 0)))))])
        (sq_nonneg (ξ (some (some (some (j, 1))))))
      simpa using this
    fin_cases k
    · exact c0
    · exact c1
  have b8 : omg r x ⬝ᵥ ξ = 0 := by
    simp only [dotProduct, Fintype.sum_option, Fintype.sum_prod_type, omg, b1, b4, b5]; simp
  funext i
  match i with
  | none => exact b1
  | some none => rw [b8, sub_zero] at b2; exact b2
  | some (some none) => exact b4
  | some (some (some (j, k))) => exact b5 j k

/-- **Lemma 3.1**: `M_r` has no focal points, for all `r` and in both normal directions. The map
that sends a point of `M_r` to the endpoint of the normal vector of the length `s` is an immersion:
no tangent vector `ξ ≠ 0` is mapped to zero. With `normal_geodesic` and `flow_flow` it is a
bijection of `M_r` and `M_{r+s}`. -/
theorem no_focal_points (r s : ℝ) (x : Idx m → ℝ) {ξ : Idx m → ℝ} (hξ : ξ ≠ 0) :
    let G := fun x : Idx m → ℝ =>
      (Real.cosh s : ℂ) • param r x + (Real.sinh s : ℂ) • nMr r x
    0 < cmet (G x) (fderiv ℝ G x ξ) (fderiv ℝ G x ξ) := by
  intro G
  have hG : G = param (r + s) ∘ flow r s := funext fun x => normal_geodesic r s x
  have hd := differentiable_flow (m := m) r s
  have h1 : fderiv ℝ G x ξ = fderiv ℝ (param (r + s)) (flow r s x) (fderiv ℝ (flow r s) x ξ) := by
    rw [hG, fderiv_comp x (differentiable_param _ _) (hd x)]; rfl
  have h2 : fderiv ℝ (flow r s) x ξ ≠ 0 := fun h => hξ (by
    have h3 : fderiv ℝ (flow (r + s) (-s) ∘ flow r s) x ξ = ξ := by
      rw [show flow (r + s) (-s) ∘ flow r s = (id : (Idx m → ℝ) → Idx m → ℝ) from
        funext fun x => flow_flow r s x, fderiv_id]; rfl
    rw [fderiv_comp x (differentiable_flow _ _ _) (hd x), ContinuousLinearMap.comp_apply, h,
      map_zero] at h3
    exact h3.symm)
  rw [h1, show G x = param (r + s) (flow r s x) from normal_geodesic r s x, ← pullMetric_quad,
    pullMetric_param]
  exact metric_pos _ _ h2

/-! ### The deformation in the smooth topology -/

/-- **Lemma 3.1**: the deformation is smooth. The point of `M_r` with the coordinates `x` is a
smooth function of `(r, x)`. So all derivatives of the parametrizations depend continuously on `r`,
uniformly on compact sets. -/
theorem contDiff_deformation :
    ContDiff ℝ ⊤ fun q : ℝ × (Idx m → ℝ) => param q.1 q.2 := by
  have hc : ∀ i, ContDiff ℝ ⊤ fun q : ℝ × (Idx m → ℝ) => q.2 i := fun i =>
    contDiff_pi.1 contDiff_snd i
  have hre : ∀ {f : ℝ × (Idx m → ℝ) → ℝ}, ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ fun x => (f x : ℂ) :=
    fun hf => ofRealCLM.contDiff.comp hf
  have hz : ContDiff ℝ ⊤ fun q : ℝ × (Idx m → ℝ) => zeta q.1 q.2 := contDiff_pi.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [zeta, Fin.cons_zero]
      exact (hre ((Real.contDiff_exp.comp (hc _)).mul (Real.contDiff_sinh.comp contDiff_fst))).add
        ((hre (hc _)).mul contDiff_const)
    · simp only [zeta, Fin.cons_succ]
      exact (hre (hc _)).add ((hre (hc _)).mul contDiff_const)
  exact contDiff_lift.comp ((hc none).prodMk (hz.prodMk (hc (some none))))

/-- The moved hypersurface `MrBase m r` as a graph over the horosphere `t = 0`, with the parameter
`ε = 1/sinh r`. -/
noncomputable def graphMr (q : ℝ × (Fin (m + 1) → ℂ) × ℝ) : Fin (m + 2 + 1) → ℂ :=
  lift (Real.log (1 + q.1 * (q.2.1 0).re)) q.2.1 q.2.2

/-- **Lemma 3.1 (3)**, the limit `r → ∞` in the smooth topology. The set `MrBase m r` is `M_r`,
moved by an isometry so that it passes through a fixed point. With `ε = 1/sinh r` it is the graph
`t = log(1 + ε Re ζ₀)` over the part `1 + ε Re ζ₀ > 0` of the horosphere. The graph is a smooth
function of `(ε, ζ, v)`, also at `ε = 0`, where it is the horosphere `t = 0`. So all derivatives
converge, uniformly on compact sets. -/
theorem smooth_limit :
    IsOpen {q : ℝ × (Fin (m + 1) → ℂ) × ℝ | 0 < 1 + q.1 * (q.2.1 0).re} ∧
      ContDiffOn ℝ ⊤ (graphMr (m := m)) {q | 0 < 1 + q.1 * (q.2.1 0).re} ∧
      (∀ x : (Fin (m + 1) → ℂ) × ℝ, graphMr (0, x) = lift 0 x.1 x.2) ∧
      ∀ r : ℝ, 0 < r → MrBase m r = {z | ∃ (c : ℂ) (x : (Fin (m + 1) → ℂ) × ℝ), ‖c‖ = 1 ∧
        0 < 1 + (Real.sinh r)⁻¹ * (x.1 0).re ∧ z = c • graphMr ((Real.sinh r)⁻¹, x)} := by
  have h0 : ContDiff ℝ ⊤ fun q : ℝ × (Fin (m + 1) → ℂ) × ℝ => 1 + q.1 * (q.2.1 0).re := by
    have h1 : ContDiff ℝ ⊤ fun q : ℝ × (Fin (m + 1) → ℂ) × ℝ => q.2.1 := by fun_prop
    exact contDiff_const.add (contDiff_fst.mul (reCLM.contDiff.comp (contDiff_pi.1 h1 0)))
  refine ⟨isOpen_lt continuous_const h0.continuous, ?_, fun x => ?_, fun r hr => ?_⟩
  · refine contDiff_lift.comp_contDiffOn (ContDiffOn.prodMk ?_ contDiff_snd.contDiffOn)
    exact h0.contDiffOn.log fun q hq => (ne_of_gt hq)
  · rw [graphMr, zero_mul, add_zero, Real.log_one]
  · have hs := Real.sinh_pos_iff.2 hr
    ext z
    constructor
    · intro hz
      have hz1 : form z z = -1 := by
        obtain ⟨c, t, ζ, v, hc, h, -⟩ := hz
        rw [← an_form 0 (Pi.single 0 ((Real.sinh r : ℝ) : ℂ)) 0, h, form_smul_left,
          form_smul_right, ← mul_assoc, conj_mul', hc, lift_point]; simp
      obtain ⟨c, t, ζ, v, hc, rfl⟩ := exists_coords hz1
      have h1 : lift t ζ v ∈ MrBase m r := by
        have hcc : conj c * c = 1 := by rw [conj_mul', hc]; simp
        obtain ⟨c', t', ζ', v', hc', h, h2⟩ := hz
        refine ⟨conj c * c', t', ζ', v', by rw [norm_mul, norm_conj, hc, hc', one_mul], ?_, h2⟩
        rw [mul_smul, ← h, ← an_smul, smul_smul, hcc, one_smul]
      have h2 := (lift_mem_MrBase r t ζ v).1 h1
      have h3 : 1 + (Real.sinh r)⁻¹ * (ζ 0).re = Real.exp t := by rw [h2]; field_simp; ring
      refine ⟨c, (ζ, v), hc, ?_, ?_⟩
      · change 0 < 1 + (Real.sinh r)⁻¹ * (ζ 0).re
        rw [h3]; exact Real.exp_pos t
      · rw [graphMr]
        change c • lift t ζ v = c • lift (Real.log (1 + (Real.sinh r)⁻¹ * (ζ 0).re)) ζ v
        rw [h3, Real.log_exp]
    · rintro ⟨c, ⟨ζ, v⟩, hc, h1, rfl⟩
      have h2 : graphMr ((Real.sinh r)⁻¹, ζ, v) ∈ MrBase m r := by
        refine (lift_mem_MrBase r _ ζ v).2 ?_
        rw [Real.exp_log h1]; field_simp; ring
      obtain ⟨c', t', ζ', v', hc', h, h3⟩ := h2
      refine ⟨c * c', t', ζ', v', by rw [norm_mul, hc, hc', one_mul], ?_, h3⟩
      rw [an_smul, h, smul_smul]

end ShadowLine
