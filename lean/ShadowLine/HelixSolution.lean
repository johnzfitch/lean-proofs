/-
"The Shadow Line", Lemma 2.1: the solution of the linear system of a holomorphic helix.

The first component of a solution of the system satisfies the scalar equation
`φ''' = iK φ'' + φ' - i(κ₂²/K) φ`, whose characteristic roots are `iλ` for the roots `λ` of the
cubic of the paper, and the other two components are combinations of `φ, φ', φ''`. So the helix is
`Φ ∘ sol φ`, where `φ` has the initial values `φ(0) = 1, φ'(0) = 0, φ''(0) = 1` and `Φ` is an
isometry of the form, or an isometry composed with the complex conjugation (`helix_eq`).
Boundedness and ideal endpoints are not changed by `Φ` (`FormMap`). So the behaviour of the helix is
read off an explicit function `φ`, a sum of exponentials.
-/
import ShadowLine.Helix

namespace ShadowLine

open Complex ComplexConjugate Filter Topology

/-! ### Maps that preserve the form -/

/-- A continuous injective map `Φ` of `ℂ^{n+1}` that is linear or conjugate linear and preserves the
form, up to the conjugation. `τ` is the identity or the complex conjugation. -/
structure FormMap {n : ℕ} (τ : ℂ ≃+* ℂ) (Φ : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ) : Prop where
  norm_eq : ∀ c, ‖τ c‖ = ‖c‖
  cont : Continuous Φ
  map_smul : ∀ c x, Φ (c • x) = τ c • Φ x
  map_form : ∀ x y, form (Φ x) (Φ y) = τ (form x y)
  injective : Function.Injective Φ

namespace FormMap

variable {n : ℕ} {τ : ℂ ≃+* ℂ} {Φ : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ} (h : FormMap τ Φ)
  {y : ℝ → Fin (n + 1) → ℂ}

include h

lemma tendsToIdeal {l : Filter ℝ} {p : Fin (n + 1) → ℂ} (hp : TendsToIdeal y l p) :
    TendsToIdeal (fun s => Φ (y s)) l (Φ p) := by
  obtain ⟨h0, h1, c, hc⟩ := hp
  have hΦ : Φ 0 = 0 := by simpa using h.map_smul 0 0
  refine ⟨fun h2 => h0 (h.injective (h2.trans hΦ.symm)), by rw [h.map_form, h1, map_zero],
    fun s => τ (c s), ?_⟩
  refine ((h.cont.tendsto p).comp hc).congr fun s => ?_
  rw [Function.comp_apply, h.map_smul]

lemma isBounded (hy : IsBoundedCurve y) : IsBoundedCurve fun s => Φ (y s) := by
  obtain ⟨C, hC⟩ := hy
  refine ⟨C, fun s t => ?_⟩
  rw [hdist, h.map_form, h.norm_eq]
  exact hC s t

lemma hasTwoIdealEnds (hy : HasTwoIdealEnds y) : HasTwoIdealEnds fun s => Φ (y s) := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hy
  refine ⟨_, _, h.tendsToIdeal hp, h.tendsToIdeal hq, fun c hc => hpq (τ.symm c) ?_⟩
  refine h.injective ?_
  rw [h.map_smul, RingEquiv.apply_symm_apply, hc]

lemma hasOneIdealEnd (hy : HasOneIdealEnd y) : HasOneIdealEnd fun s => Φ (y s) := by
  obtain ⟨p, hp, hq⟩ := hy
  exact ⟨_, h.tendsToIdeal hp, h.tendsToIdeal hq⟩

end FormMap

/-- The linear map with the columns `z, u, v`. -/
def frameMap (z u v : Fin 3 → ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ := x 0 • z + x 1 • u + x 2 • v

/-- For a unitary frame the map with these columns preserves the form. -/
lemma formMap_frame {z u v : Fin 3 → ℂ} (hz : form z z = -1) (hu : form u u = 1)
    (hv : form v v = 1) (hzu : form z u = 0) (hzv : form z v = 0) (huv : form u v = 0) :
    FormMap (RingEquiv.refl ℂ) (frameMap z u v) := by
  have huz : form u z = 0 := by rw [← form_conj, hzu, map_zero]
  have hvz : form v z = 0 := by rw [← form_conj, hzv, map_zero]
  have hvu : form v u = 0 := by rw [← form_conj, huv, map_zero]
  have hform : ∀ x y, form (frameMap z u v x) (frameMap z u v y) = form x y := fun x y => by
    simp only [frameMap, form_add_left, form_add_right, form_smul_left, form_smul_right, hz, hu, hv,
      hzu, hzv, huv, huz, hvz, hvu]
    rw [form, Fin.sum_univ_two]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  refine ⟨fun _ => rfl, by unfold frameMap; fun_prop, fun c x => ?_, hform, fun x y hxy => ?_⟩
  · simp only [frameMap, Pi.smul_apply, smul_eq_mul, RingEquiv.refl_apply]; module
  · have h0 : ∀ w, form w x = form w y := fun w => by rw [← hform w x, hxy, hform w y]
    funext i
    have h1 := h0 (Pi.single i 1)
    fin_cases i <;> simpa [form, Fin.sum_univ_two, Pi.single_apply] using h1

/-- The complex conjugation of the coordinates. -/
lemma formMap_conj : FormMap (n := 2) (starRingAut (R := ℂ)) fun x => star x := by
  refine ⟨fun c => norm_star c, continuous_star, fun c x => star_smul c x, fun x y => ?_,
    star_injective⟩
  change _ = conj (form x y)
  simp only [form, Pi.star_apply, map_add, map_neg, map_sum, map_mul]
  rfl

lemma FormMap.comp_conj {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ} (h : FormMap (RingEquiv.refl ℂ) Φ) :
    FormMap (starRingAut (R := ℂ)) fun x => Φ (star x) := by
  have h1 := formMap_conj
  exact ⟨h1.norm_eq, h.cont.comp h1.cont, fun c x => by rw [h1.map_smul, h.map_smul]; rfl,
    fun x y => by rw [h.map_form, h1.map_form]; rfl, h.injective.comp h1.injective⟩

/-! ### The scalar equation -/

/-- The vector with the components `f`, `f₁` and `(f + iσ(κ₁²/K) f₁ - f₂)/(κ₁κ₂/K)`. For a solution
`φ` of the scalar equation and `f = φ, f₁ = φ', f₂ = φ''` it solves the linear system. -/
noncomputable def coord (κ₁ κ₂ σ : ℝ) (f f₁ f₂ : ℂ) : Fin 3 → ℂ :=
  ![f, f₁, (f + I * σ * (κ₁ ^ 2 / bigK κ₁ κ₂) * f₁ - f₂) / (κ₁ * κ₂ / bigK κ₁ κ₂)]

/-- `φ` with its derivatives `φ₁, φ₂` is the solution of `φ''' = iK φ'' + φ' - i(κ₂²/K) φ` with
`φ(0) = 1, φ'(0) = 0, φ''(0) = 1`. -/
structure IsPhi (κ₁ κ₂ : ℝ) (φ φ₁ φ₂ : ℝ → ℂ) : Prop where
  d0 : ∀ s, HasDerivAt φ (φ₁ s) s
  d1 : ∀ s, HasDerivAt φ₁ (φ₂ s) s
  d2 : ∀ s, HasDerivAt φ₂
    (I * bigK κ₁ κ₂ * φ₂ s + φ₁ s - I * (κ₂ ^ 2 / bigK κ₁ κ₂) * φ s) s
  i0 : φ 0 = 1
  i1 : φ₁ 0 = 0
  i2 : φ₂ 0 = 1

/-- The solution of the linear system with the initial value `(1, 0, 0)`. -/
noncomputable def sol (κ₁ κ₂ : ℝ) (φ φ₁ φ₂ : ℝ → ℂ) (s : ℝ) : Fin 3 → ℂ :=
  coord κ₁ κ₂ 1 (φ s) (φ₁ s) (φ₂ s)

/-- If the frame `γ, u, v` satisfies the linear system, then `γ(t)` is the combination of the
initial vectors with the components of the solution. -/
lemma frame_eq {κ₁ κ₂ σ : ℝ} (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hσ : (σ : ℂ) ^ 2 = 1)
    {γ u v : ℝ → Fin 3 → ℂ}
    (hγ : ∀ s, HasDerivAt γ (u s) s)
    (hu : ∀ s, HasDerivAt u (γ s + (I * σ * (κ₁ ^ 2 / bigK κ₁ κ₂)) • u s +
      (κ₁ * κ₂ / bigK κ₁ κ₂ : ℂ) • v s) s)
    (hv : ∀ s, HasDerivAt v (-(κ₁ * κ₂ / bigK κ₁ κ₂ : ℂ) • u s +
      (I * σ * (κ₂ ^ 2 / bigK κ₁ κ₂)) • v s) s)
    {φ φ₁ φ₂ : ℝ → ℂ} (d0 : ∀ s, HasDerivAt φ (φ₁ s) s) (d1 : ∀ s, HasDerivAt φ₁ (φ₂ s) s)
    (d2 : ∀ s, HasDerivAt φ₂
      (I * σ * bigK κ₁ κ₂ * φ₂ s + φ₁ s - I * σ * (κ₂ ^ 2 / bigK κ₁ κ₂) * φ s) s)
    (i0 : φ 0 = 1) (i1 : φ₁ 0 = 0) (i2 : φ₂ 0 = 1) (t : ℝ) :
    γ t = frameMap (γ 0) (u 0) (v 0) (coord κ₁ κ₂ σ (φ t) (φ₁ t) (φ₂ t)) := by
  have hK : (bigK κ₁ κ₂ : ℂ) ≠ 0 := by exact_mod_cast (bigK_pos (κ₂ := κ₂) h1).ne'
  have hK2 : (bigK κ₁ κ₂ : ℂ) ^ 2 = κ₁ ^ 2 + κ₂ ^ 2 := by exact_mod_cast bigK_sq κ₁ κ₂
  have hk1 : (κ₁ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hk2 : (κ₂ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  set K : ℂ := ((bigK κ₁ κ₂ : ℝ) : ℂ) with hKdef
  -- the third component and its derivative
  set ψ : ℝ → ℂ := fun s => (φ s + I * σ * (κ₁ ^ 2 / K) * φ₁ s - φ₂ s) / (κ₁ * κ₂ / K) with hψ
  have d3 : ∀ s, HasDerivAt ψ (κ₁ * κ₂ / K * φ₁ s + I * σ * (κ₂ ^ 2 / K) * ψ s) s := fun s => by
    refine ((((d0 s).add ((d1 s).const_mul (I * σ * (κ₁ ^ 2 / K)))).sub (d2 s)).div_const
      (κ₁ * κ₂ / K)).congr_deriv ?_
    simp only [hψ]
    field_simp
    linear_combination (-I * σ * φ₂ s * K) * hK2 + (κ₁ ^ 2 * κ₂ ^ 2 * φ₁ s : ℂ) * hσ +
      (-(κ₁ ^ 2 * κ₂ ^ 2 * φ₁ s * σ ^ 2) : ℂ) * I_sq
  -- the combination of `γ, u, v` at `s` with the components at `t - s` is constant
  set W : ℝ → Fin 3 → ℂ := fun s => φ (t - s) • γ s + φ₁ (t - s) • u s + ψ (t - s) • v s with hW
  have hsub : ∀ s, HasDerivAt (fun s : ℝ => t - s) (-1) s := fun s => by
    simpa using (hasDerivAt_id s).const_sub t
  have hcomp : ∀ {f : ℝ → ℂ} {f' : ℝ → ℂ}, (∀ s, HasDerivAt f (f' s) s) → ∀ s,
      HasDerivAt (fun s => f (t - s)) (-f' (t - s)) s := fun {f f'} hf s => by
    simpa [Function.comp_def] using (hf (t - s)).scomp s (hsub s)
  have hW' : ∀ s, HasDerivAt W 0 s := fun s => by
    refine ((((hcomp d0 s).smul (hγ s)).add ((hcomp d1 s).smul (hu s))).add
      ((hcomp d3 s).smul (hv s))).congr_deriv ?_
    have h3 : φ₂ (t - s) = φ (t - s) + I * σ * (κ₁ ^ 2 / K) * φ₁ (t - s) -
        κ₁ * κ₂ / K * ψ (t - s) := by
      simp only [hψ]
      field_simp
      ring
    rw [h3]
    module
  have h4 := is_const_of_deriv_eq_zero (fun s => (hW' s).differentiableAt)
    (fun s => (hW' s).deriv) t 0
  simp only [hW, sub_self, sub_zero, hψ, i0, i1, i2] at h4
  rw [frameMap, coord]
  simpa using h4

/-- **Lemma 2.1**, the solution of the Frenet equations: the lift of a holomorphic helix is the
image of the explicit curve `sol φ` under a map that preserves the form. -/
theorem helix_eq {κ₁ κ₂ : ℝ} {γ : ℝ → Fin 3 → ℂ} {V : Fin 3 → ℝ → Fin 3 → ℂ}
    (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) {φ φ₁ φ₂ : ℝ → ℂ}
    (hφ : IsPhi κ₁ κ₂ φ φ₁ φ₂) :
    ∃ τ Φ, FormMap τ Φ ∧ ∀ s, γ s = Φ (sol κ₁ κ₂ φ φ₁ φ₂ s) := by
  obtain ⟨σ, ε, hσ, h⟩ := helix_frame H h1 h2
  have hF := formMap_frame (H.point 0) (H.form_self_eq 0 0) (h 0).1.1 (H.horizontal 0 0)
    (h 0).1.2.1 (h 0).1.2.2
  have h3 := fun s => (h s).2.2.2
  rcases hσ with rfl | rfl
  · refine ⟨_, _, hF, fun s => ?_⟩
    exact frame_eq h1 h2 (by simp) (fun s => (h3 s).1) (fun s => (h3 s).2.1)
      (fun s => (h3 s).2.2) hφ.d0 hφ.d1 (fun s => (hφ.d2 s).congr_deriv (by push_cast; ring))
      hφ.i0 hφ.i1 hφ.i2 s
  · refine ⟨_, _, hF.comp_conj, fun s => ?_⟩
    have h4 := frame_eq h1 h2 (by simp) (fun s => (h3 s).1) (fun s => (h3 s).2.1)
      (fun s => (h3 s).2.2) (φ := fun s => conj (φ s)) (φ₁ := fun s => conj (φ₁ s))
      (φ₂ := fun s => conj (φ₂ s)) (fun s => (hφ.d0 s).star) (fun s => (hφ.d1 s).star)
      (fun s => (hφ.d2 s).star.congr_deriv (by simp))
      (by simp [hφ.i0]) (by simp [hφ.i1]) (by simp [hφ.i2]) s
    rw [h4]
    congr 1
    funext i
    fin_cases i <;> simp [coord, sol]

end ShadowLine
