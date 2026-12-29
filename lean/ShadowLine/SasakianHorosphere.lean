/-
"The Shadow Line", Definition 7.1: the Sasakian structure on a horosphere of `ℂHⁿ(-4)`, `n = m + 2`.

Let `A` be the unit normal field of the horosphere `t = a` that points to `p_∞`, and `N = -A`. The
structure inherited from `ℂHⁿ` consists of the metric `g`, the Reeb field `ξ = -JN = JA`, the
one-form `η = g(ξ, ·)`, and the tensor `φ`, the tangential part of `J`. The paper defines a Sasakian
manifold by a metric cone that is Kähler. Here the equivalent condition on the tensors is proved,
`φ² = -1 + η ⊗ ξ` and `(∇_X φ)Y = g(X, Y)ξ - η(Y)X`, for the Levi-Civita connection `∇` of the
horosphere, the tangential part of the covariant derivative of `ℂHⁿ` (`horo_sasakian`). That the
condition is equivalent to the definition by the cone is a theorem of the literature and is not
proved. The Reeb field generates the centre of the Heisenberg group (`reeb_centre`).
-/
import ShadowLine.LieHypersurface
import ShadowLine.ReebFlow
import ShadowLine.SolvableGroup

namespace ShadowLine

open Complex ComplexConjugate

variable {n m : ℕ}

/-- The part of a horizontal vector `w` that is orthogonal to the unit vector `A`: the tangential
part of `w` on a hypersurface with the unit normal vector `A`. -/
noncomputable def tang (A w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  w - ((form A w).re : ℂ) • A

/-- The tensor `φ` of a real hypersurface with the unit normal vector `A`: the tangential part of
`J`. -/
noncomputable def phi (A w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := tang A (I • w)

lemma tang_add (A v w : Fin (n + 1) → ℂ) : tang A (v + w) = tang A v + tang A w := by
  rw [tang, tang, tang, form_add_right, add_re, ofReal_add]; module

lemma tang_smul (A w : Fin (n + 1) → ℂ) (r : ℝ) : tang A ((r : ℂ) • w) = (r : ℂ) • tang A w := by
  rw [tang, tang, form_smul_right, re_ofReal_mul, ofReal_mul]; module

lemma tang_of {A w : Fin (n + 1) → ℂ} (h : (form A w).re = 0) : tang A w = w := by
  rw [tang, h, ofReal_zero, zero_smul, sub_zero]

lemma tang_self {A : Fin (n + 1) → ℂ} (h : form A A = 1) : tang A A = 0 := by
  rw [tang, h, one_re, ofReal_one, one_smul, sub_self]

/-- **Definition 7.1**, the algebraic part: at a unit normal vector `A`, for a tangent vector `v`,
a vector `w`, and `ξ = JA`, `η = g(ξ, ·)`: `φ² = -1 + η ⊗ ξ`,
`g(φv, φw) = g(v, w) - η(v)η(w)`, `g(ξ, ξ) = 1`, and `φξ = 0`. -/
theorem almost_contact {A v w : Fin (n + 1) → ℂ} (hA : form A A = 1) (hv : (form A v).re = 0) :
    phi A (phi A v) = -v + ((form (I • A) v).re : ℂ) • I • A ∧
      (form (phi A v) (phi A w)).re =
        (form v w).re - (form (I • A) v).re * (form (I • A) w).re ∧
      (form (I • A) (I • A)).re = 1 ∧ phi A (I • A) = 0 := by
  have e : ∀ x, (form (I • A) x).re = (form A x).im := fun x => by
    rw [form_smul_left, conj_I]; simp
  have e' : ∀ x, (form A (I • x)).re = -(form A x).im := fun x => by
    rw [form_smul_right]; simp
  have hp : ∀ x, phi A x = I • x + ((form A x).im : ℂ) • A := fun x => by
    rw [phi, tang, e', ofReal_neg]; module
  have hA' : form A (I • A) = I := by rw [form_smul_right, hA, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp v, hp, form_add_right, form_smul_right, form_smul_right, hA, e]
    have h1 : (I * form A v + (form A v).im * 1).im = 0 := by
      rw [add_im, mul_one, ofReal_im, I_mul_im, hv, add_zero]
    rw [h1, ofReal_zero, zero_smul, add_zero, smul_add, smul_smul, I_mul_I, neg_one_smul,
      smul_comm I]
  · have h1 : form v A = conj (form A v) := (form_conj _ _).symm
    rw [hp, hp, e, e]
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, hA, h1, conj_I,
      conj_ofReal]
    simp only [add_re, add_im, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re, conj_im,
      ofReal_re, ofReal_im, one_re, one_im]
    ring
  · rw [e, hA', I_im]
  · rw [phi, smul_smul, I_mul_I, tang, form_smul_right, hA, mul_one, neg_re, one_re, ofReal_neg,
      ofReal_one, sub_self]

/-- **Definition 7.1**: the horosphere `t = a` is a Sasakian manifold. Let `x` be a curve in the
horosphere, with the tangent vector `W` at the parameter `s`, let `Y` be a tangent field along it,
and `ξ = JA`, `η = g(ξ, ·)`. Then `∇_W ξ = -φW` and `(∇_W φ)Y = g(W, Y)ξ - η(Y)W`. -/
theorem horo_sasakian (a : ℝ) {ζ : ℝ → Fin (m + 1) → ℂ} {v : ℝ → ℝ} {ζ' : Fin (m + 1) → ℂ}
    {v' s : ℝ} (hζ : HasDerivAt ζ ζ' s) (hv : HasDerivAt v v' s) :
    let γ := fun s => horo a (ζ s, v s)
    let A := fun s => vA a (γ s)
    ∃ L X', HasDerivAt γ L s ∧ HasDerivAt (fun s => I • A s) X' s ∧
      tang (A s) (covLift (γ s) L (I • A s) X') = -phi (A s) (hor (γ s) L) ∧
      ∀ (Y : ℝ → Fin (m + 2 + 1) → ℂ) (Y' : Fin (m + 2 + 1) → ℂ), HasDerivAt Y Y' s →
        (∀ s, form (γ s) (Y s) = 0) → (∀ s, (form (A s) (Y s)).re = 0) →
        ∃ P', HasDerivAt (fun s => phi (A s) (Y s)) P' s ∧
          tang (A s) (covLift (γ s) L (phi (A s) (Y s)) P') -
              phi (A s) (tang (A s) (covLift (γ s) L (Y s) Y')) =
            ((form (hor (γ s) L) (Y s)).re : ℂ) • I • A s -
              ((form (I • A s) (Y s)).re : ℂ) • hor (γ s) L := by
  intro γ A
  obtain ⟨L, hL, h1, h2, -⟩ := hasDerivAt_lift (hasDerivAt_const s a) hζ hv
  set ω : ℝ := Real.exp (-a) ^ 2 * ((hip (ζ s) ζ').im - v') with hω
  have hγL : HasDerivAt γ L s := hL
  have hzz : ∀ s, form (γ s) (γ s) = -1 := fun s => lift_point _ _ _
  have hzp : ∀ s, form (γ s) pInf = -(Real.exp (-a) : ℂ) := fun s => form_lift_pInf _ _ _
  have hzL : form (γ s) L = (ω : ℂ) * I := h1
  have hpL : form pInf L = 0 := by rw [h2]; simp
  have hE : (Real.exp (-a) : ℂ) * Real.exp a = 1 := by exact_mod_cast exp_neg_mul a
  have hA : ∀ s, A s = (Real.exp a : ℂ) • pInf - γ s := fun s => by
    change vA a (γ s) = _
    rw [vA, hor, hzp, smul_add, smul_smul, sub_eq_add_neg, ← neg_one_smul ℂ (γ s)]
    congr 2; linear_combination -hE
  have hzA : ∀ s, form (γ s) (A s) = 0 := fun s => by
    rw [hA, form_sub_right, form_smul_right, hzz, hzp]; linear_combination -hE
  have hAz : ∀ s, form (A s) (γ s) = 0 := fun s => by rw [← form_conj, hzA, map_zero]
  have hAw : ∀ s w, form (A s) w = Real.exp a * form pInf w - form (γ s) w := fun s w => by
    rw [hA, sub_eq_add_neg, ← neg_one_smul ℂ (γ s), form_add_left, form_smul_left,
      form_smul_left, conj_ofReal, map_neg, map_one]; ring
  have hAA : form (A s) (A s) = 1 := by
    rw [hAw, hzA, hA, form_sub_right, form_smul_right, pInf_null.2, ← form_conj, hzp, map_neg,
      conj_ofReal]
    linear_combination hE
  have hAL : form (A s) L = -(ω : ℂ) * I := by rw [hAw, hpL, hzL]; ring
  have hAW : form (A s) (hor (γ s) L) = -(ω : ℂ) * I := by rw [form_hor_right (hAz s), hAL]
  have hAd : HasDerivAt A (-L) s := by
    rw [funext hA]; exact hγL.const_sub _
  have hW : hor (γ s) L = L + ((ω : ℂ) * I) • γ s := by rw [hor, hzL]
  have hWA : tang (A s) (hor (γ s) L) = hor (γ s) L := tang_of (by
    rw [hAW, neg_mul, neg_re, re_ofReal_mul, I_re, mul_zero, neg_zero])
  -- the covariant derivative of `A`
  have hDA : covLift (γ s) L (A s) (-L) = -hor (γ s) L + (ω : ℂ) • I • A s := by
    rw [covLift, hzL, hor_add, hor_smul, hor_of_form (hzA s), ← neg_one_smul ℂ L, hor_smul,
      smul_smul, neg_one_smul]
  have hIA : tang (A s) (I • A s) = I • A s := tang_of (by
    rw [form_smul_right, hAA, mul_one, I_re])
  have hcI : ∀ X X' : Fin (m + 2 + 1) → ℂ,
      covLift (γ s) L (I • X) (I • X') = I • covLift (γ s) L X X' := fun X X' => by
    rw [covLift, covLift, ← hor_smul]; congr 1; module
  refine ⟨L, I • -L, hγL, hAd.const_smul I, ?_, fun Y Y' hY hY1 hY2 => ?_⟩
  · have h3 : I • (-hor (γ s) L + (ω : ℂ) • I • A s) =
        ((-1 : ℝ) : ℂ) • I • hor (γ s) L + ((-ω : ℝ) : ℂ) • A s := by
      rw [smul_add, smul_comm I (ω : ℂ), smul_smul I I, I_mul_I]; push_cast; module
    rw [hcI, hDA, h3, tang_add, tang_smul, tang_smul, tang_self hAA, phi]
    push_cast; module
  · set h : ℝ → ℝ := fun s => (form (A s) (Y s)).im with hh
    have hφ : ∀ s, phi (A s) (Y s) = I • Y s + (h s : ℂ) • A s := fun s => by
      have : (form (A s) (I • Y s)).re = -h s := by rw [form_smul_right, I_mul_re]
      rw [phi, tang, this, ofReal_neg]; module
    have hf := hasDerivAt_form hAd hY
    have hh' : HasDerivAt h (form (-L) (Y s) + form (A s) Y').im s := by
      have := imCLM.hasFDerivAt.comp_hasDerivAt s hf
      exact this
    -- the derivative of the condition `Re ⟨A, Y⟩ = 0`
    have hre : (form (A s) Y').re = (form L (Y s)).re := by
      have h3 := (reCLM.hasFDerivAt (x := form (A s) (Y s))).comp_hasDerivAt s hf
      have h4 : HasDerivAt (fun s => (form (A s) (Y s)).re) 0 s := by
        rw [funext hY2]; exact hasDerivAt_const s 0
      have h5 : (form (-L) (Y s) + form (A s) Y').re = 0 := h3.unique h4
      rw [← neg_one_smul ℂ L, form_smul_left, map_neg, map_one, add_re, neg_one_mul, neg_re] at h5
      linarith
    set h' := (form (-L) (Y s) + form (A s) Y').im
    refine ⟨I • Y' + ((h s : ℂ) • -L + (h' : ℂ) • A s), ?_, ?_⟩
    · rw [funext hφ]
      exact (hY.const_smul I).add (hh'.ofReal_comp.smul hAd)
    · set D := covLift (γ s) L (Y s) Y' with hD
      have h3 : covLift (γ s) L (phi (A s) (Y s)) (I • Y' + ((h s : ℂ) • -L + (h' : ℂ) • A s)) =
          I • D + ((h' : ℂ) • A s + (h s : ℂ) • (-hor (γ s) L + (ω : ℂ) • I • A s)) := by
        have r1 : I • D + ((h' : ℂ) • A s + (h s : ℂ) • (-hor (γ s) L + (ω : ℂ) • I • A s)) =
            hor (γ s) (I • (Y' + form (γ s) L • Y s) +
              ((h' : ℂ) • A s + (h s : ℂ) • (-L + form (γ s) L • A s))) := by
          rw [hor_add, hor_add, hor_smul, hor_smul, hor_smul, hor_of_form (hzA s), ← hDA]; rfl
        rw [r1, hφ, covLift]
        congr 1; module
      have hk : (form (A s) D).re = (form (hor (γ s) L) (Y s)).re - ω * h s := by
        have h4 : form (hor (γ s) L) (Y s) = form L (Y s) := by
          rw [hW, form_add_left, form_smul_left, hY1, mul_zero, add_zero]
        have h5 : ((ω : ℂ) * I * form (A s) (Y s)).re = -(ω * h s) := by
          rw [mul_assoc, re_ofReal_mul, I_mul_re]; ring
        rw [hD, covLift, form_hor_right (hAz s), form_add_right, form_smul_right, hzL, add_re, h5,
          hre, h4]; ring
      have hη : (form (I • A s) (Y s)).re = h s := by
        rw [form_smul_left, conj_I]; simp [hh]
      have h6 : phi (A s) (tang (A s) D) = tang (A s) (I • D) +
          ((-(form (A s) D).re : ℝ) : ℂ) • I • A s := by
        rw [phi, show tang (A s) D = D - ((form (A s) D).re : ℂ) • A s from rfl, smul_sub,
          smul_comm I, sub_eq_add_neg, ← neg_smul, ← ofReal_neg, tang_add,
          tang_smul, hIA]
      rw [h3, h6, hk, hη, tang_add, tang_add, tang_smul, tang_self hAA, tang_smul, tang_add,
        tang_smul, hIA, ← neg_one_smul ℂ (hor (γ s) L), show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp,
        tang_smul, hWA]
      push_cast; module

/-- **Definition 7.1**: the Reeb field `ξ = -JN` generates the centre of the Heisenberg group. The
orbit of a point of the horosphere under the centre has the tangent vector `e^{-2a} ξ`. -/
theorem reeb_centre (a : ℝ) (ζ : Fin (m + 1) → ℂ) (v s : ℝ) :
    ((⟨0, 0, s⟩ : AN m).act (horo a (ζ, v)) = horo a (ζ, v + s)) ∧
      ∃ L, HasDerivAt (fun s : ℝ => (⟨0, 0, s⟩ : AN m).act (horo a (ζ, v))) L s ∧
        hor (horo a (ζ, v + s)) L =
          ((Real.exp (-a) ^ 2 : ℝ) : ℂ) • I • vA a (horo a (ζ, v + s)) := by
  have h0 : ∀ s : ℝ, (⟨0, 0, s⟩ : AN m).act (horo a (ζ, v)) = horo a (ζ, v + s) := fun s => by
    change an 0 0 s (lift a ζ v) = lift a ζ (v + s)
    rw [an_lift, Real.exp_zero, ofReal_one, one_smul, add_zero, add_zero, AN.hip_zero_left, zero_im,
      add_zero, one_pow, one_mul]
  have h1 : ∀ s : ℝ, horo a (ζ, v + s) = horo a (ζ, v) + ((s : ℂ) * (Real.exp (-a) * I)) • pInf :=
    fun s => by
      change lift a ζ (v + s) = lift a ζ v + _
      rw [lift, lift, pInf, siegel_smul, siegel_smul, siegel_smul, siegel_add]
      congr 1
      · rw [ucoord, ucoord]; push_cast; ring
      · rw [smul_zero, add_zero]
      · ring
  refine ⟨h0 s, (Real.exp (-a) * I : ℂ) • pInf, ?_, ?_⟩
  · rw [funext h0, funext h1]
    have hd : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id (s : ℂ)).comp_ofReal
    exact (((hd.mul_const _).smul_const _).const_add _).congr_deriv (by rw [one_mul])
  · have hE : (Real.exp (-a) : ℂ) * Real.exp a = 1 := by exact_mod_cast exp_neg_mul a
    rw [hor_smul, vA, smul_smul, smul_smul]
    congr 1
    push_cast at hE ⊢
    linear_combination (-(exp (-a) * I : ℂ)) * hE

end ShadowLine
