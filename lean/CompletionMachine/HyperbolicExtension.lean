/- "Ramanujan's Completion Machine", Definition 2.5 and Remark 2.6: two extensions by lattices
with an indefinite form. In both the wall kernel is a product of factors of type `1/2`, that is,
the series is restricted to a cone on which the form is positive, and it converges absolutely.

In the first example a hyperbolic plane is added to a hyperbolic plane. `V₋` and `Ṽ₋` are maximal
negative subspaces of the dimensions `1` and `2`, and `d_eff` goes from `1` to `2`
(`hyperbolic_extension`).

In the second example the datum is definite, `V₋ = V`, and one negative direction is added. Then
`d_eff = 1` before and after, so the condition on the rank holds, although `Ṽ₋` does not contain
`V₋` and the lifted walls satisfy other linear relations than the walls (`lorentz_extension`). -/
import CompletionMachine.ExtensionExamples

namespace CompletionMachine

open Module Complex

/-- The sums `∑ e^{-c|n + μ|}` over the integers converge. -/
lemma summable_exp_abs {c : ℝ} (hc : 0 < c) (μ : ℝ) :
    Summable fun n : ℤ => Real.exp (-(c * |(n : ℝ) + μ|)) := by
  have h1 : Summable fun n : ℕ => Real.exp (-(c * |((n : ℤ) : ℝ)|)) := by
    refine (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)).congr fun n => ?_
    rw [Int.cast_natCast, abs_of_nonneg n.cast_nonneg]
    congr 1; ring
  have h2 : Summable fun n : ℤ => Real.exp (-(c * |(n : ℝ)|)) :=
    Summable.of_nat_of_neg h1 (h1.congr fun n => by rw [Int.cast_neg, abs_neg])
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    (h2.mul_left (Real.exp (c * |μ|)))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : |(n : ℝ)| ≤ |(n : ℝ) + μ| + |μ| := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) (-μ)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  nlinarith

/-- A factor of the kernel is `1` or `0`. If one factor of type `1/2` is `0`, the kernel is `0`. -/
lemma kernel_half {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] {D : Datum ι V}
    (hD : ∀ i, D.deco i = .half) (τ : ℂ) (x : V) :
    ‖D.kernel τ x‖ ≤ 1 ∧ (D.kernel τ x ≠ 0 → ∀ i, 0 < D.wall i x) := by
  refine ⟨norm_kernel_le D (fun i => by simp [hD i]) τ x, fun h i => ?_⟩
  have h1 := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  by_contra h2
  exact h1 (by rw [hD i, wallFactor, ite_eq_right h2])

lemma mul_cexp_add {P a b c d : ℂ} (h : a = b + c + d) :
    P * cexp a = P * cexp b * cexp c * cexp d := by
  rw [h, Complex.exp_add, Complex.exp_add]; ring

/-! ### A hyperbolic plane added to an indefinite datum -/

section Hyperbolic

/-- The form `B(x, y) = x₁y₂ + x₂y₁` of the hyperbolic plane. -/
noncomputable def hypForm : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) +
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)

lemma hypForm_apply (x y : ℝ × ℝ) : hypForm x y = x.1 * y.2 + x.2 * y.1 := rfl

/-- The hyperbolic plane `Λ = ℤ²` with `Q(x, y) = xy`, the walls `x`, `x`, `y`, `y` of type `1/2`,
and `V₋ = ℝ(1, -1)`. The broken object is a sum over `x, y ≥ 1`. -/
noncomputable def hypPlane : Datum (Fin 4) (ℝ × ℝ) where
  lat := (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).lat
  isLattice := (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).isLattice
  form := hypForm
  form_symm x y := by rw [hypForm_apply, hypForm_apply]; ring
  form_nondeg x h := by
    have h1 := h (0, 1)
    have h2 := h (1, 0)
    rw [hypForm_apply] at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  form_integral x hx y hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy.1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hy.2
    exact ⟨a * d + b * c, by rw [hypForm_apply, ← ha, ← hb, ← hc, ← hd]; simp⟩
  neg := Submodule.span ℝ {(1, -1)}
  wall := (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).wall
  wall_rational := (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).wall_rational
  deco _ := .half
  par _ := 0
  level := 1
  level_pos := one_pos
  level_wall i x hx := by
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx.2
    refine ⟨(![1, 1, 0, 0] : Fin 4 → ℤ) i * m + (![0, 0, 1, 1] : Fin 4 → ℤ) i * n, ?_⟩
    rw [planeDatum_wall, ← hm, ← hn]
    push_cast
    simp

lemma hypPlane_wall (i : Fin 4) (x : ℝ × ℝ) :
    hypPlane.wall i x = (![1, 1, 0, 0] : Fin 4 → ℤ) i * x.1 + (![0, 0, 1, 1] : Fin 4 → ℤ) i * x.2 :=
  rfl

lemma hypPlane_quad (x : ℝ × ℝ) : hypPlane.quad x = x.1 * x.2 := by
  change (x.1 * x.2 + x.2 * x.1) / 2 = _; ring

/-- The orthogonal sum of `hypPlane` and a second hyperbolic plane, `Λ̃ = ℤ² ⊕ ℤ²` with `Q̃((x,
y), (u, v)) = xy + uv`. The walls `x`, `x`, `y`, `y` are lifted to `x + u`, `x - u`, `y + v`, `y -
v`, and `Ṽ₋ = ℝ(1, -1) ⊕ ℝ(1, -1)`. -/
noncomputable def hypLift : Datum (Fin 4) ((ℝ × ℝ) × (ℝ × ℝ)) where
  lat := (hypPlane.sum hypPlane).lat
  isLattice := (hypPlane.sum hypPlane).isLattice
  form := (hypPlane.sum hypPlane).form
  form_symm := (hypPlane.sum hypPlane).form_symm
  form_nondeg := (hypPlane.sum hypPlane).form_nondeg
  form_integral := (hypPlane.sum hypPlane).form_integral
  neg := (hypPlane.sum hypPlane).neg
  wall i := hypPlane.wall i ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ) +
    (((![1, -1, 1, -1] : Fin 4 → ℤ) i : ℤ) : ℝ) •
      (hypPlane.wall i ∘ₗ LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  wall_rational i x hx := by
    obtain ⟨r, hr⟩ := hypPlane.wall_rational i _ hx.1
    obtain ⟨s, hs⟩ := hypPlane.wall_rational i _ hx.2
    exact ⟨r + (![1, -1, 1, -1] : Fin 4 → ℤ) i * s, by simp [hr, hs]⟩
  deco _ := .half
  par _ := 0
  level := 1
  level_pos := one_pos
  level_wall i x hx := by
    obtain ⟨r, hr⟩ := hypPlane.level_wall i _ hx.1
    obtain ⟨s, hs⟩ := hypPlane.level_wall i _ hx.2
    have h1 : (hypPlane.level : ℝ) = 1 := Nat.cast_one
    rw [h1, one_mul] at hr hs
    exact ⟨r + (![1, -1, 1, -1] : Fin 4 → ℤ) i * s, by simp [hr, hs]⟩

lemma hypLift_wall (i : Fin 4) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    hypLift.wall i x = hypPlane.wall i x.1 +
      (((![1, -1, 1, -1] : Fin 4 → ℤ) i : ℤ) : ℝ) * hypPlane.wall i x.2 := rfl

lemma hypLift_form (x y : (ℝ × ℝ) × (ℝ × ℝ)) :
    hypLift.form x y = hypForm x.1 y.1 + hypForm x.2 y.2 := rfl

lemma hypLift_quad (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    hypLift.quad x = x.1.1 * x.1.2 + x.2.1 * x.2.2 := by
  rw [Datum.quad, hypLift_form, hypForm_apply, hypForm_apply]; ring

/-- The projection to the first summand makes `hypLift` an extension of `hypPlane`. -/
noncomputable def hypExtension : hypPlane.Extension hypLift where
  incl := LinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
  proj := LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  incl_lat x hx := ⟨hx, zero_mem _⟩
  proj_lat x hx := hx.1
  proj_incl _ := rfl
  quad_eq x _ := by rw [hypLift_quad, hypPlane_quad]; simp
  wall_incl i x := by rw [hypLift_wall]; simp
  deco_eq := rfl
  par_eq := rfl

/-- The points of the lattice `ℤ² ⊕ ℤ²`. -/
noncomputable def hypEquiv : (ℤ × ℤ) × (ℤ × ℤ) ≃ hypLift.lat where
  toFun x := ⟨(planeEquiv ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0 x.1,
    planeEquiv ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0 x.2), Subtype.prop _, Subtype.prop _⟩
  invFun x := ((planeEquiv ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).symm ⟨x.1.1, x.2.1⟩,
    (planeEquiv ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).symm ⟨x.1.2, x.2.2⟩)
  left_inv x := Prod.ext (Equiv.symm_apply_apply _ x.1) (Equiv.symm_apply_apply _ x.2)
  right_inv x := Subtype.ext (Prod.ext
    (congrArg Subtype.val (Equiv.apply_symm_apply _ (⟨x.1.1, x.2.1⟩ :
      (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).lat)))
    (congrArg Subtype.val (Equiv.apply_symm_apply _ (⟨x.1.2, x.2.2⟩ :
      (planeDatum ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0).lat))))

lemma hypEquiv_coe (x : (ℤ × ℤ) × (ℤ × ℤ)) : (hypEquiv x : (ℝ × ℝ) × (ℝ × ℝ)) =
    (((x.1.1 : ℝ), (x.1.2 : ℝ)), ((x.2.1 : ℝ), (x.2.2 : ℝ))) := rfl

/-- The broken object of `hypLift` converges absolutely for all `τ` in the upper half-plane and all
real `z`. On the cone `x > |u|`, `y > |v|` the form `xy + uv` is at least `(|x|+|y|+|u|+|v|)/4` at
integral points. -/
lemma hypLift_converges {τ : ℂ} (hτ : 0 < τ.im) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    hypLift.Converges 0 τ (z, 0) := by
  have hc : 0 < Real.pi * τ.im / 2 := by positivity
  have h := summable_exp_abs hc 0
  have h2 := h.mul_of_nonneg h (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  have h4 := h2.mul_of_nonneg h2 (fun _ => by positivity) fun _ => by positivity
  refine hypEquiv.summable_iff.1
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h4)
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  rw [Function.comp_apply, add_zero, hypEquiv_coe, Datum.norm_term]
  by_cases hk : hypLift.kernel τ (((a : ℝ), (b : ℝ)), ((c : ℝ), (d : ℝ))) = 0
  · rw [hk, norm_zero, zero_mul]; positivity
  have hw := (kernel_half (D := hypLift) (fun _ => rfl) τ _).2 hk
  have w0 : 0 < (a : ℝ) + c := by simpa [hypLift_wall, hypPlane_wall] using hw 0
  have w1 : 0 < (a : ℝ) - c := by simpa [hypLift_wall, hypPlane_wall, ← sub_eq_add_neg] using hw 1
  have w2 : 0 < (b : ℝ) + d := by simpa [hypLift_wall, hypPlane_wall] using hw 2
  have w3 : 0 < (b : ℝ) - d := by simpa [hypLift_wall, hypPlane_wall, ← sub_eq_add_neg] using hw 3
  have hone : ∀ n : ℤ, 0 < (n : ℝ) → 1 ≤ (n : ℝ) := fun n hn => by
    exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast hn : 0 < n)
  replace w0 : 1 ≤ (a : ℝ) + c := by simpa using hone (a + c) (by simpa using w0)
  replace w1 : 1 ≤ (a : ℝ) - c := by simpa using hone (a - c) (by simpa using w1)
  replace w2 : 1 ≤ (b : ℝ) + d := by simpa using hone (b + d) (by simpa using w2)
  replace w3 : 1 ≤ (b : ℝ) - d := by simpa using hone (b - d) (by simpa using w3)
  have hc' : |(c : ℝ)| ≤ a := abs_le.2 ⟨by linarith, by linarith⟩
  have hd' : |(d : ℝ)| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
  have ha : |(a : ℝ)| = a := abs_of_pos (by linarith)
  have hb : |(b : ℝ)| = b := abs_of_pos (by linarith)
  have hq : (|(a : ℝ)| + |(b : ℝ)| + (|(c : ℝ)| + |(d : ℝ)|)) / 4 ≤ a * b + c * d := by
    rw [ha, hb]
    nlinarith [mul_nonneg (sub_nonneg.2 w0) (sub_nonneg.2 w2),
      mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 w3)]
  refine (mul_le_mul_of_nonneg_right (kernel_half (D := hypLift) (fun _ => rfl) τ _).1
    (Real.exp_pos _).le).trans ?_
  rw [one_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hypLift_quad]
  refine Real.exp_le_exp.2 ?_
  simp only [map_zero, add_zero]
  have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * Real.pi * τ.im)
  linarith

/-- The broken object of `hypPlane` is the constant term of that of `hypLift` in the two new
elliptic variables. -/
lemma hypLift_recovery {τ : ℂ} (hτ : 0 < τ.im) (z : ℝ × ℝ) :
    ∫ w₂ in (0 : ℝ)..1, ∫ w₁ in (0 : ℝ)..1, hypLift.broken 0 τ ((z, (w₁, w₂)), 0) =
      hypPlane.broken 0 τ (z, 0) := by
  let g : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun x => hypLift.term τ ((z, 0), 0) (hypEquiv x)
  have hg : Summable fun x => ‖g x‖ := by
    refine (hypEquiv.summable_iff.2 (hypLift_converges hτ (z, 0))).congr fun x => ?_
    rw [Function.comp_apply, add_zero]
  have hterm : ∀ (w₁ w₂ : ℝ) x, hypLift.term τ ((z, (w₁, w₂)), 0)
      ((hypEquiv x : (ℝ × ℝ) × (ℝ × ℝ)) + 0) = g x * cexp (2 * Real.pi * I * (x.2.1 * w₂)) *
        cexp (2 * Real.pi * I * (x.2.2 * w₁)) := by
    intro w₁ w₂ x
    simp only [g]
    rw [add_zero, hypEquiv_coe, Datum.term, Datum.term]
    refine mul_cexp_add ?_
    simp only [hypLift_form, hypForm_apply, Prod.snd_zero, Prod.fst_zero, mul_zero, add_zero]
    push_cast; ring
  have hin : ∀ w₂ : ℝ, ∫ w₁ in (0 : ℝ)..1, hypLift.broken 0 τ ((z, (w₁, w₂)), 0) =
      ∑' x, (if x.2.2 = 0 then g x else 0) * cexp (2 * Real.pi * I * (x.2.1 * w₂)) := by
    intro w₂
    have h1 : ∀ w₁ : ℝ, hypLift.broken 0 τ ((z, (w₁, w₂)), 0) = ∑' x,
        g x * cexp (2 * Real.pi * I * (x.2.1 * w₂)) * cexp (2 * Real.pi * I * (x.2.2 * w₁)) :=
      fun w₁ => by
        rw [Datum.broken, ← hypEquiv.tsum_eq]
        exact tsum_congr fun x => hterm w₁ w₂ x
    simp only [h1]
    rw [integral_tsum_exp (hg.congr fun x => ?_) fun x => x.2.2]
    · exact tsum_congr fun x => by split_ifs <;> simp
    · rw [norm_mul, show 2 * (Real.pi : ℂ) * I * (x.2.1 * w₂) =
        ((2 * Real.pi * (x.2.1 * w₂) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
        mul_one]
  simp only [hin]
  rw [integral_tsum_exp (hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_) fun x => x.2.1]
  swap
  · split_ifs <;> simp
  have hinj : Function.Injective fun x : ℤ × ℤ => (x, ((0 : ℤ), (0 : ℤ))) :=
    fun x y h => congrArg Prod.fst h
  let e : ℤ × ℤ ≃ hypPlane.lat := planeEquiv ![1, 1, 0, 0] ![0, 0, 1, 1] (fun _ => .half) 0
  rw [← hinj.tsum_eq fun x hx => ?_, Datum.broken, ← e.tsum_eq]
  · refine tsum_congr fun x => ?_
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have h1 := hypExtension.term_incl τ (z, 0) (e x : ℝ × ℝ)
    refine Eq.trans ?_ ((h1.trans (congrArg _ (add_zero _).symm)))
    change hypLift.term τ ((z, 0), 0) _ = hypLift.term τ ((z, 0), (0, 0)) _
    congr 1
    rw [hypEquiv_coe]
    simp only [Int.cast_zero]
    rfl
  · by_cases h : x.2 = (0, 0)
    · exact ⟨x.1, Prod.ext rfl h.symm⟩
    · refine absurd ?_ (Function.mem_support.1 hx)
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) h
      · rfl
      · rfl

lemma hypPlane_isNegOn : hypPlane.IsNegOn hypPlane.neg := by
  intro x hx hx0
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have ht : t ≠ 0 := by rintro rfl; simp at hx0
  change t * 1 * (t * -1) + t * -1 * (t * 1) < 0
  nlinarith [mul_self_pos.2 ht]

/-- A vector is the sum of a vector of `V₋` and a multiple of `(1, 1)`. -/
lemma sub_mem_hypPlane_neg (x : ℝ × ℝ) :
    x - ((x.1 + x.2) / 2, (x.1 + x.2) / 2) ∈ hypPlane.neg :=
  Submodule.mem_span_singleton.2 ⟨(x.1 - x.2) / 2, by ext <;> simp <;> ring⟩

/-- **Remark 2.6**, a hyperbolic plane added to an indefinite datum. The subspaces `V₋` and `Ṽ₋`
are maximal negative subspaces, as **Definition 2.1**(i) prescribes. The lattices are unimodular,
so that `0` is the only coset and `1` is a level. The broken object of the extension converges
absolutely for all `τ` in the upper half-plane and all real elliptic variables, and that of the
datum is its constant term in the new elliptic variables. But `d_eff` is `1` for the datum and `2`
for the extension, and the condition on the rank does not hold. -/
theorem hyperbolic_extension :
    hypPlane.IsMaxNeg hypPlane.neg ∧ hypLift.IsMaxNeg hypLift.neg ∧
      (∀ μ ∈ hypPlane.dualLat, μ ∈ hypPlane.lat ∧ hypPlane.IsLevel μ hypPlane.level) ∧
      (∀ μ ∈ hypLift.dualLat, μ ∈ hypLift.lat ∧ hypLift.IsLevel μ hypLift.level) ∧
      (∀ τ z, 0 < τ.im → hypLift.Converges 0 τ (z, 0)) ∧
      (∀ (τ : ℂ) (z : ℝ × ℝ), 0 < τ.im →
        ∫ w₂ in (0 : ℝ)..1, ∫ w₁ in (0 : ℝ)..1, hypLift.broken 0 τ ((z, (w₁, w₂)), 0) =
          hypPlane.broken 0 τ (z, 0)) ∧
      hypPlane.wallData.deff = 1 ∧ hypLift.wallData.deff = 2 ∧ ¬ hypExtension.SameRank := by
  have hint : ∀ x : ℝ × ℝ, (∃ m : ℤ, x.1 = m) → (∃ n : ℤ, x.2 = n) → x ∈ hypPlane.lat := by
    rintro x ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨Submodule.mem_span_singleton.2 ⟨m, by simp [hm]⟩,
      Submodule.mem_span_singleton.2 ⟨n, by simp [hn]⟩⟩
  have hint' : ∀ x ∈ hypPlane.lat, (∃ m : ℤ, x.1 = m) ∧ ∃ n : ℤ, x.2 = n := by
    intro x hx
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx.2
    exact ⟨⟨m, by simp [← hm]⟩, ⟨n, by simp [← hn]⟩⟩
  have e1 : ((1, 0) : ℝ × ℝ) ∈ hypPlane.lat := hint _ ⟨1, by simp⟩ ⟨0, by simp⟩
  have e2 : ((0, 1) : ℝ × ℝ) ∈ hypPlane.lat := hint _ ⟨0, by simp⟩ ⟨1, by simp⟩
  have hlev : ∀ {ι V : Type} [AddCommGroup V] [Module ℝ V] (D : Datum ι V), D.level = 1 →
      (∀ x ∈ D.lat, ∃ m : ℤ, D.quad x = m) → ∀ μ ∈ D.lat, D.IsLevel μ D.level := by
    intro ι V _ _ D h1 h2 μ hμ
    have h3 : (D.level : ℝ) = 1 := by rw [h1, Nat.cast_one]
    refine ⟨D.level_pos, fun x hx => ⟨?_, fun i => D.level_wall i _ (add_mem hx hμ)⟩⟩
    rw [h3, one_mul]
    exact h2 _ (add_mem hx hμ)
  have hd1 : hypPlane.wallData.deff = 1 := by
    refine (hypPlane.deff_eq_finrank_neg fun u _ hu => ?_).trans (finrank_span_singleton (by simp))
    exact Prod.ext (by simpa [hypPlane_wall] using hu 0) (by simpa [hypPlane_wall] using hu 2)
  have hd2 : hypLift.wallData.deff = 2 := by
    refine (hypLift.deff_eq_finrank_neg fun u _ hu => ?_).trans ?_
    · have h0 : u.1.1 + u.2.1 = 0 := by simpa [hypLift_wall, hypPlane_wall] using hu 0
      have h1 : u.1.1 + -u.2.1 = 0 := by simpa [hypLift_wall, hypPlane_wall] using hu 1
      have h2 : u.1.2 + u.2.2 = 0 := by simpa [hypLift_wall, hypPlane_wall] using hu 2
      have h3 : u.1.2 + -u.2.2 = 0 := by simpa [hypLift_wall, hypPlane_wall] using hu 3
      exact Prod.ext (Prod.ext (by simp; linarith) (by simp; linarith))
        (Prod.ext (by simp; linarith) (by simp; linarith))
    · have h1 : finrank ℝ hypPlane.neg = 1 := finrank_span_singleton (by simp)
      have h2 := (Submodule.prodEquiv hypPlane.neg hypPlane.neg).finrank_eq
      rw [Module.finrank_prod, h1] at h2
      exact h2
  refine ⟨⟨hypPlane_isNegOn, fun U hU hUn => le_antisymm (fun x hx => ?_) hU⟩,
    ⟨fun x hx hx0 => ?_, fun U hU hUn => le_antisymm (fun x hx => ?_) hU⟩, fun μ hμ => ?_,
    fun μ hμ => ?_, fun τ z hτ => hypLift_converges hτ z, fun τ z hτ => hypLift_recovery hτ z, hd1,
    hd2, fun h => ?_⟩
  · -- `V₋` is maximal
    have h1 := U.sub_mem hx (hU (sub_mem_hypPlane_neg x))
    rw [sub_sub_cancel] at h1
    have h2 : (((x.1 + x.2) / 2, (x.1 + x.2) / 2) : ℝ × ℝ) = 0 := by
      by_contra hne
      have h3 : (x.1 + x.2) / 2 * ((x.1 + x.2) / 2) + (x.1 + x.2) / 2 * ((x.1 + x.2) / 2) < 0 :=
        hUn _ h1 hne
      nlinarith [mul_self_nonneg ((x.1 + x.2) / 2)]
    have h3 := sub_mem_hypPlane_neg x
    rwa [h2, sub_zero] at h3
  · -- `Ṽ₋` is negative
    have h1 : ∀ y ∈ hypPlane.neg, hypForm y y ≤ 0 := fun y hy => by
      by_cases h : y = 0
      · rw [h, map_zero]
      · exact (hypPlane_isNegOn y hy h).le
    rw [hypLift_form]
    by_cases h : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx0 (Prod.ext h h2)
      have h3 : hypForm x.2 x.2 < 0 := hypPlane_isNegOn _ hx.2 h2
      linarith [h1 _ hx.1]
    · have h3 : hypForm x.1 x.1 < 0 := hypPlane_isNegOn _ hx.1 h
      linarith [h1 _ hx.2]
  · -- `Ṽ₋` is maximal
    have hy : x - (((x.1.1 + x.1.2) / 2, (x.1.1 + x.1.2) / 2),
        ((x.2.1 + x.2.2) / 2, (x.2.1 + x.2.2) / 2)) ∈ hypLift.neg :=
      ⟨sub_mem_hypPlane_neg x.1, sub_mem_hypPlane_neg x.2⟩
    have h1 := U.sub_mem hx (hU hy)
    rw [sub_sub_cancel] at h1
    have h2 : ((((x.1.1 + x.1.2) / 2, (x.1.1 + x.1.2) / 2),
        ((x.2.1 + x.2.2) / 2, (x.2.1 + x.2.2) / 2)) : (ℝ × ℝ) × (ℝ × ℝ)) = 0 := by
      by_contra hne
      have h3 := hUn _ h1 hne
      rw [hypLift_form, hypForm_apply, hypForm_apply] at h3
      simp only at h3
      nlinarith [mul_self_nonneg ((x.1.1 + x.1.2) / 2), mul_self_nonneg ((x.2.1 + x.2.2) / 2)]
    rwa [h2, sub_zero] at hy
  · have h1 : hypForm μ (0, 1) = μ.1 := by rw [hypForm_apply]; ring
    have h2 : hypForm μ (1, 0) = μ.2 := by rw [hypForm_apply]; ring
    have h3 := hint μ (h1 ▸ hμ _ e2) (h2 ▸ hμ _ e1)
    refine ⟨h3, hlev hypPlane rfl (fun x hx => ?_) μ h3⟩
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hint' x hx
    exact ⟨m * n, by rw [hypPlane_quad, hm, hn]; push_cast; rfl⟩
  · have h1 : hypLift.form μ ((0, 1), 0) = μ.1.1 := by
      rw [hypLift_form, map_zero, hypForm_apply]; ring
    have h2 : hypLift.form μ ((1, 0), 0) = μ.1.2 := by
      rw [hypLift_form, map_zero, hypForm_apply]; ring
    have h3 : hypLift.form μ (0, (0, 1)) = μ.2.1 := by
      rw [hypLift_form, map_zero, hypForm_apply]; ring
    have h4 : hypLift.form μ (0, (1, 0)) = μ.2.2 := by
      rw [hypLift_form, map_zero, hypForm_apply]; ring
    have h5 : μ ∈ hypLift.lat :=
      ⟨hint μ.1 (h1 ▸ hμ _ ⟨e2, zero_mem _⟩) (h2 ▸ hμ _ ⟨e1, zero_mem _⟩),
        hint μ.2 (h3 ▸ hμ _ ⟨zero_mem _, e2⟩) (h4 ▸ hμ _ ⟨zero_mem _, e1⟩)⟩
    refine ⟨h5, hlev hypLift rfl (fun x hx => ?_) μ h5⟩
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hint' x.1 hx.1
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := hint' x.2 hx.2
    exact ⟨m * n + k * l, by rw [hypLift_quad, hm, hn, hk, hl]; push_cast; rfl⟩
  · have h1 := hypExtension.sameRank_iff.1 h
    omega

end Hyperbolic

/-! ### A negative direction added to a definite datum -/

section Lorentz

/-- The datum on `Λ = ℤ` with `Q(x) = x²`, two equal walls `x`, `x` of type `1/2`, and `V₋ = V`. The
broken object is a sum over `x > 0`. -/
noncomputable def halfLine : Datum (Fin 2) ℝ := lineDatum ![1, 1] (fun _ => .half) 0

/-- The lattice `ℤ²` with the form `Q̃(x, y) = x² - y²`, the walls `x + y`, `x - y` of type `1/2`,
and `Ṽ₋ = ℝ(0, 1)`. -/
noncomputable def lorentzLift : Datum (Fin 2) (ℝ × ℝ) where
  lat := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).lat
  isLattice := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).isLattice
  form := (LinearMap.mul ℝ ℝ).compl₁₂ ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) -
    (LinearMap.mul ℝ ℝ).compl₁₂ ((2 : ℝ) • LinearMap.snd ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)
  form_symm x y := by
    change 2 * x.1 * y.1 - 2 * x.2 * y.2 = 2 * y.1 * x.1 - 2 * y.2 * x.2; ring
  form_nondeg x h := by
    have h1 : 2 * x.1 * 1 - 2 * x.2 * 0 = 0 := h (1, 0)
    have h2 : 2 * x.1 * 0 - 2 * x.2 * 1 = 0 := h (0, 1)
    exact Prod.ext (by change x.1 = 0; linarith) (by change x.2 = 0; linarith)
  form_integral x hx y hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy.1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hy.2
    refine ⟨2 * a * c - 2 * b * d, ?_⟩
    change 2 * x.1 * y.1 - 2 * x.2 * y.2 = _
    rw [← ha, ← hb, ← hc, ← hd]; simp
  neg := Submodule.span ℝ {(0, 1)}
  wall := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).wall
  wall_rational := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).wall_rational
  deco _ := .half
  par _ := 0
  level := 4
  level_pos := four_pos
  level_wall := (planeDatum ![1, 1] ![1, -1] (fun _ => .half) 0).level_wall

lemma lorentzLift_form (x y : ℝ × ℝ) :
    lorentzLift.form x y = 2 * x.1 * y.1 - 2 * x.2 * y.2 := rfl

lemma lorentzLift_quad (x : ℝ × ℝ) : lorentzLift.quad x = x.1 ^ 2 - x.2 ^ 2 := by
  rw [Datum.quad, lorentzLift_form]; ring

lemma lorentzLift_wall (i : Fin 2) (x : ℝ × ℝ) :
    lorentzLift.wall i x = (![1, 1] : Fin 2 → ℤ) i * x.1 + (![1, -1] : Fin 2 → ℤ) i * x.2 := rfl

/-- The projection to the first coordinate makes `lorentzLift` an extension of `halfLine`. -/
noncomputable def lorentzExtension : halfLine.Extension lorentzLift where
  incl := LinearMap.inl ℝ ℝ ℝ
  proj := LinearMap.fst ℝ ℝ ℝ
  incl_lat x hx := ⟨hx, zero_mem _⟩
  proj_lat x hx := hx.1
  proj_incl _ := rfl
  quad_eq x _ := by rw [lorentzLift_quad, halfLine, lineDatum_quad]; simp
  wall_incl i x := by rw [lorentzLift_wall, halfLine, lineDatum_wall]; simp
  deco_eq := rfl
  par_eq := rfl

/-- The points of the lattice `ℤ²`. -/
noncomputable def lorentzEquiv : ℤ × ℤ ≃ lorentzLift.lat :=
  planeEquiv ![1, 1] ![1, -1] (fun _ => .half) 0

lemma lorentzEquiv_coe (x : ℤ × ℤ) : (lorentzEquiv x : ℝ × ℝ) = ((x.1 : ℝ), (x.2 : ℝ)) := rfl

/-- The positive elements of `ℤ + μ` have a positive lower bound. -/
lemma exists_pos_le_add (μ : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℤ, 0 < (n : ℝ) + μ → ε ≤ n + μ := by
  refine ⟨1 + μ - ⌈μ⌉, by linarith [Int.ceil_lt_add_one μ], fun n hn => ?_⟩
  have h1 : -n < ⌈μ⌉ := Int.lt_ceil.2 (by push_cast; linarith)
  have h2 : ((-n + 1 : ℤ) : ℝ) ≤ ⌈μ⌉ := by exact_mod_cast Int.add_one_le_iff.2 h1
  push_cast at h2
  linarith

/-- The broken object of `lorentzLift` converges absolutely for all `τ` in the upper half-plane, all
real `z` and all cosets. -/
lemma lorentzLift_converges {τ : ℂ} (hτ : 0 < τ.im) (μ z : ℝ × ℝ) :
    lorentzLift.Converges μ τ (z, 0) := by
  obtain ⟨ε₁, h₁, H₁⟩ := exists_pos_le_add (μ.1 + μ.2)
  obtain ⟨ε₂, h₂, H₂⟩ := exists_pos_le_add (μ.1 - μ.2)
  set ε := min ε₁ ε₂ with hε
  have h₀ : 0 < ε := lt_min h₁ h₂
  have hc : 0 < Real.pi * τ.im * ε := by positivity
  refine lorentzEquiv.summable_iff.1 (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun x => ?_) ((summable_exp_abs hc μ.1).mul_of_nonneg (summable_exp_abs hc μ.2)
      (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le))
  obtain ⟨m, n⟩ := x
  rw [Function.comp_apply, lorentzEquiv_coe, Datum.norm_term]
  set p := (m : ℝ) + μ.1 with hp
  set q := (n : ℝ) + μ.2 with hq
  have hpq : (((m : ℝ), (n : ℝ)) : ℝ × ℝ) + μ = (p, q) := rfl
  rw [hpq]
  by_cases hk : lorentzLift.kernel τ (p, q) = 0
  · rw [hk, norm_zero, zero_mul]; positivity
  have hw := (kernel_half (D := lorentzLift) (fun _ => rfl) τ _).2 hk
  have w0 : 0 < p + q := by simpa [lorentzLift_wall] using hw 0
  have w1 : 0 < p - q := by simpa [lorentzLift_wall, ← sub_eq_add_neg] using hw 1
  have v0 : ε ≤ p + q := by
    have h3 := H₁ (m + n) (by push_cast; linarith)
    push_cast at h3
    linarith [min_le_left ε₁ ε₂]
  have v1 : ε ≤ p - q := by
    have h3 := H₂ (m - n) (by push_cast; linarith)
    push_cast at h3
    linarith [min_le_right ε₁ ε₂]
  have hq' : |q| ≤ p := abs_le.2 ⟨by linarith, by linarith⟩
  have hp' : |p| = p := abs_of_pos (by linarith)
  have hQ : ε * (|p| + |q|) / 2 ≤ p ^ 2 - q ^ 2 := by
    rw [hp']
    nlinarith [mul_nonneg (sub_nonneg.2 v0) w1.le, mul_nonneg (sub_nonneg.2 v1) w0.le,
      mul_le_mul_of_nonneg_left hq' h₀.le]
  refine (mul_le_mul_of_nonneg_right (kernel_half (D := lorentzLift) (fun _ => rfl) τ _).1
    (Real.exp_pos _).le).trans ?_
  rw [one_mul, ← Real.exp_add, lorentzLift_quad]
  refine Real.exp_le_exp.2 ?_
  simp only [map_zero, add_zero]
  have := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 2 * Real.pi * τ.im)
  linarith

/-- The broken object of `halfLine` on the coset `μ` is the constant term of that of `lorentzLift`
on the coset `(μ, 0)`, in the new elliptic variable. -/
lemma lorentzLift_recovery {τ : ℂ} (hτ : 0 < τ.im) (μ z : ℝ) :
    ∫ w in (0 : ℝ)..1, lorentzLift.broken (μ, 0) τ ((z, w), 0) = halfLine.broken μ τ (z, 0) := by
  let g : ℤ × ℤ → ℂ := fun x =>
    lorentzLift.term τ ((z, 0), 0) ((lorentzEquiv x : ℝ × ℝ) + (μ, 0))
  have hg : Summable fun x => ‖g x‖ :=
    lorentzEquiv.summable_iff.2 (lorentzLift_converges hτ (μ, 0) (z, 0))
  have hbr : ∀ w : ℝ, lorentzLift.broken (μ, 0) τ ((z, w), 0) =
      ∑' x : ℤ × ℤ, g x * cexp (2 * Real.pi * I * (((-(2 * x.2) : ℤ) : ℂ) * w)) := fun w => by
    rw [Datum.broken, ← lorentzEquiv.tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [g]
    rw [lorentzEquiv_coe, Datum.term, Datum.term]
    have key : ∀ {P a b c : ℂ}, a = b + c → P * cexp a = P * cexp b * cexp c := fun h => by
      rw [h, Complex.exp_add, mul_assoc]
    refine key ?_
    simp only [lorentzLift_form, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, mul_zero,
      add_zero, sub_zero]
    push_cast; ring
  simp only [hbr]
  rw [integral_tsum_exp hg fun x => -(2 * x.2)]
  have hinj : Function.Injective fun m : ℤ => (m, (0 : ℤ)) := fun m n h => congrArg Prod.fst h
  let e : ℤ ≃ halfLine.lat := lineEquiv ![1, 1] (fun _ => .half) 0
  rw [← hinj.tsum_eq fun x hx => ?_, Datum.broken, ← e.tsum_eq]
  · refine tsum_congr fun m => ?_
    have h1 := lorentzExtension.term_incl τ (z, 0) ((m : ℝ) + μ)
    rw [ite_eq_left (by simp)]
    refine Eq.trans ?_ h1
    simp only [g]
    rw [lorentzEquiv_coe]
    change lorentzLift.term τ ((z, 0), 0) (((m : ℝ), ((0 : ℤ) : ℝ)) + (μ, 0)) =
      lorentzLift.term τ ((z, 0), 0) ((m : ℝ) + μ, 0)
    congr 1
    simp
  · by_cases h : x.2 = 0
    · exact ⟨x.1, Prod.ext rfl h.symm⟩
    · exact absurd (by simp [h]) (Function.mem_support.1 hx)

/-- **Definition 2.5** and an addition to **Remark 2.6**, a negative direction added to a definite
datum. The form of `halfLine` is positive definite and `V₋ = V`, and `Ṽ₋` is a maximal negative
subspace. The level `4` satisfies the clause of Definition 2.1(v) for both. The broken object of the
extension converges absolutely for all `τ` in the upper half-plane, all real elliptic variables and
all cosets, and that of the datum is its constant term in the new elliptic variable. The condition
on the rank holds and `d_eff` is `1` for both. But `Ṽ₋` does not contain `V₋`, and the relation `L₁
= L₂` of the walls does not hold for the lifts on `Ṽ₋`. -/
theorem lorentz_extension :
    (∀ x, x ≠ 0 → 0 < halfLine.form x x) ∧ halfLine.neg = ⊤ ∧ lorentzLift.IsMaxNeg lorentzLift.neg ∧
      (∀ μ ∈ halfLine.dualLat, halfLine.IsLevel μ halfLine.level) ∧
      (∀ μ ∈ lorentzLift.dualLat, lorentzLift.IsLevel μ lorentzLift.level) ∧
      (∀ μ τ z, 0 < τ.im → lorentzLift.Converges μ τ (z, 0)) ∧
      (∀ (μ z : ℝ) (τ : ℂ), 0 < τ.im →
        ∫ w in (0 : ℝ)..1, lorentzLift.broken (μ, 0) τ ((z, w), 0) =
          halfLine.broken μ τ (z, 0)) ∧
      lorentzExtension.SameRank ∧ halfLine.wallData.deff = 1 ∧ lorentzLift.wallData.deff = 1 ∧
      ¬ (∀ v ∈ halfLine.neg, lorentzExtension.incl v ∈ lorentzLift.neg) ∧
      ¬ lorentzExtension.SameRelations := by
  have hneg : ∀ x : ℝ × ℝ, x ∈ lorentzLift.neg ↔ x.1 = 0 := by
    intro x
    refine Submodule.mem_span_singleton.trans ⟨?_, fun h => ⟨x.2, ?_⟩⟩
    · rintro ⟨t, rfl⟩; simp
    · ext <;> simp [h]
  have hd1 : halfLine.wallData.deff = 1 := deff_lineDatum _ _ _ ⟨0, by simp⟩
  have hd2 : lorentzLift.wallData.deff = 1 := by
    refine (lorentzLift.deff_eq_finrank_neg fun u hu hw => ?_).trans
      (finrank_span_singleton (by simp))
    have h1 := (hneg u).1 hu
    have h2 : u.1 + u.2 = 0 := by simpa [lorentzLift_wall] using hw 0
    exact Prod.ext h1 (by rw [h1, zero_add] at h2; exact h2)
  refine ⟨fun x hx => ?_, rfl,
    ⟨fun x hx hx0 => ?_, fun U hU hUn => le_antisymm (fun x hx => ?_) hU⟩,
    fun μ hμ => lineDatum_isLevel _ _ _ hμ, fun μ hμ => ?_,
    fun μ τ z hτ => lorentzLift_converges hτ μ z, fun μ z τ hτ => lorentzLift_recovery hτ μ z,
    lorentzExtension.sameRank_iff.2 (hd2.trans hd1.symm), hd1, hd2, fun h => ?_, fun h => ?_⟩
  · rw [halfLine, lineDatum_form]
    exact mul_pos two_pos (mul_self_pos.2 hx)
  · have h1 := (hneg x).1 hx
    have h2 : x.2 ≠ 0 := fun h2 => hx0 (Prod.ext h1 h2)
    rw [lorentzLift_form, h1]
    nlinarith [mul_self_pos.2 h2]
  · -- `Ṽ₋` is maximal
    refine (hneg x).2 ?_
    by_contra hne
    have h1 : ((x.1, 0) : ℝ × ℝ) ∈ U := by
      have h2 := U.sub_mem hx (hU ((hneg (0, x.2)).2 rfl))
      rwa [show x - (0, x.2) = (x.1, 0) by ext <;> simp] at h2
    have h2 := hUn _ h1 fun h => hne (congrArg Prod.fst h)
    rw [lorentzLift_form] at h2
    simp only at h2
    nlinarith [mul_self_nonneg x.1]
  · obtain ⟨k, hk⟩ := hμ (1, 0) ⟨Submodule.mem_span_singleton_self 1, zero_mem _⟩
    obtain ⟨l, hl⟩ := hμ (0, 1) ⟨zero_mem _, Submodule.mem_span_singleton_self 1⟩
    rw [lorentzLift_form] at hk hl
    simp only [mul_one, mul_zero, sub_zero, zero_sub] at hk hl
    have h4 : (lorentzLift.level : ℝ) = 4 := Nat.cast_ofNat
    refine ⟨four_pos, fun x hx => ?_⟩
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx.2
    rw [zsmul_one] at hm hn
    refine ⟨⟨(2 * m + k) ^ 2 - (2 * n - l) ^ 2, ?_⟩, fun i =>
      ⟨2 * (![1, 1] : Fin 2 → ℤ) i * (2 * m + k) + 2 * (![1, -1] : Fin 2 → ℤ) i * (2 * n - l), ?_⟩⟩
    · rw [h4, lorentzLift_quad, Prod.fst_add, Prod.snd_add]
      push_cast
      rw [← hk, ← hl, hm, hn]
      ring
    · rw [h4, lorentzLift_wall, Prod.fst_add, Prod.snd_add]
      push_cast
      rw [← hk, ← hl, hm, hn]
      ring
  · have h1 := (hneg _).1 (h 1 trivial)
    exact one_ne_zero h1
  · have h1 := (h ![1, -1]).2 fun v _ => by
      simp [halfLine, lineDatum_wall, Fin.sum_univ_two]
    have h2 := h1 (0, 1) ((hneg _).2 rfl)
    simp [lorentzLift_wall, Fin.sum_univ_two] at h2

end Lorentz

end CompletionMachine
