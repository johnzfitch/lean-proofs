/-
"Ramanujan's Completion Machine", Definition 2.5 and Remark 2.6: extensions of definite data for
which `d_eff` changes.

`lineDatum` is the lattice `ℤ` with `Q(x) = x²`, and `planeDatum` its extension `ℤ²` with `Q̃(x,
y) = x² + y²`. The walls `a_i x` are lifted to `a_i x + b_i y`, with any integers `b_i`. For walls
without poles the broken object of `planeDatum` converges absolutely everywhere, and that of
`lineDatum` is its constant term in the new elliptic variable (`planeDatum_recovery`). Two equal
walls `x`, `x` have rank `1`, and their lifts `x`, `x + ty` have rank `2` for `t ≠ 0`
(`deff_depends_on_extension`). -/
import CompletionMachine.ChamberKernel
import CompletionMachine.Level
import CompletionMachine.ThetaConstants

namespace CompletionMachine

open Module Complex

section Examples

variable {ι : Type*}

/-- The datum on `Λ = ℤ` with `Q(x) = x²`, the walls `a_i x`, `V₋ = V` and the level `4`. -/
noncomputable def lineDatum (a : ι → ℤ) (δ : ι → Decoration) (p : ι → ℂ) : Datum ι ℝ where
  lat := Submodule.span ℤ {(1 : ℝ)}
  isLattice := ⟨1, Basis.singleton (Fin 1) ℝ, by congr 1; ext x; simp⟩
  form := (2 : ℝ) • LinearMap.mul ℝ ℝ
  form_symm x y := by simp [mul_comm]
  form_nondeg x h := by simpa using h 1
  form_integral x hx y hy := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨2 * (m * n), by simp⟩
  neg := ⊤
  wall i := (a i : ℝ) • LinearMap.id
  wall_rational i x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨a i * m, by simp⟩
  deco := δ
  par := p
  level := 4
  level_pos := four_pos
  level_wall i x hx := by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨4 * (a i * m), by push_cast; simp⟩

/-- The datum on `Λ̃ = ℤ²` with `Q̃(x, y) = x² + y²`, the walls `a_i x + b_i y`, `Ṽ₋ = Ṽ` and the
level `4`. -/
noncomputable def planeDatum (a b : ι → ℤ) (δ : ι → Decoration) (p : ι → ℂ) :
    Datum ι (ℝ × ℝ) where
  lat := ((lineDatum a δ p).sum (lineDatum b δ p)).lat
  isLattice := ((lineDatum a δ p).sum (lineDatum b δ p)).isLattice
  form := ((lineDatum a δ p).sum (lineDatum b δ p)).form
  form_symm := ((lineDatum a δ p).sum (lineDatum b δ p)).form_symm
  form_nondeg := ((lineDatum a δ p).sum (lineDatum b δ p)).form_nondeg
  form_integral := ((lineDatum a δ p).sum (lineDatum b δ p)).form_integral
  neg := ⊤
  wall i := (lineDatum a δ p).wall i ∘ₗ LinearMap.fst ℝ ℝ ℝ +
    (lineDatum b δ p).wall i ∘ₗ LinearMap.snd ℝ ℝ ℝ
  wall_rational i x hx := by
    obtain ⟨r, hr⟩ := (lineDatum a δ p).wall_rational i _ hx.1
    obtain ⟨s, hs⟩ := (lineDatum b δ p).wall_rational i _ hx.2
    exact ⟨r + s, by simp [hr, hs]⟩
  deco := δ
  par := p
  level := 4
  level_pos := four_pos
  level_wall i x hx := by
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx.1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx.2
    refine ⟨4 * (a i * m + b i * n), ?_⟩
    change ((4 : ℕ) : ℝ) * ((a i : ℝ) * x.1 + (b i : ℝ) * x.2) = _
    rw [← hm, ← hn]
    push_cast
    simp

variable (a b : ι → ℤ) (δ : ι → Decoration) (p : ι → ℂ)

lemma lineDatum_wall (i : ι) (x : ℝ) : (lineDatum a δ p).wall i x = a i * x := rfl

lemma planeDatum_wall (i : ι) (x : ℝ × ℝ) :
    (planeDatum a b δ p).wall i x = a i * x.1 + b i * x.2 := rfl

lemma lineDatum_form (x y : ℝ) : (lineDatum a δ p).form x y = 2 * (x * y) := rfl

lemma planeDatum_form (x y : ℝ × ℝ) :
    (planeDatum a b δ p).form x y = 2 * (x.1 * y.1) + 2 * (x.2 * y.2) := rfl

lemma lineDatum_quad (x : ℝ) : (lineDatum a δ p).quad x = x ^ 2 := by
  rw [Datum.quad, lineDatum_form]; ring

lemma planeDatum_quad (x : ℝ × ℝ) : (planeDatum a b δ p).quad x = x.1 ^ 2 + x.2 ^ 2 := by
  rw [Datum.quad, planeDatum_form]; ring

/-- The dual lattice is `½ℤ`, and `4` is a level of `lineDatum` in the sense of **Definition
2.1**(v), on every coset. -/
lemma lineDatum_isLevel {μ : ℝ} (hμ : μ ∈ (lineDatum a δ p).dualLat) :
    (lineDatum a δ p).IsLevel μ (lineDatum a δ p).level := by
  obtain ⟨k, hk⟩ := hμ 1 (Submodule.mem_span_singleton_self 1)
  rw [lineDatum_form, mul_one] at hk
  have h4 : ((lineDatum a δ p).level : ℝ) = 4 := Nat.cast_ofNat
  refine ⟨four_pos, fun x hx => ?_⟩
  obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨⟨(2 * m + k) ^ 2, ?_⟩, fun i => ⟨2 * a i * (2 * m + k), ?_⟩⟩
  · rw [h4, lineDatum_quad]
    push_cast
    rw [← hk, zsmul_one]
    ring
  · rw [h4, lineDatum_wall]
    push_cast
    rw [← hk, zsmul_one]
    ring

/-- `4` is a level of `planeDatum` in the sense of **Definition 2.1**(v), on every coset. -/
lemma planeDatum_isLevel {μ : ℝ × ℝ} (hμ : μ ∈ (planeDatum a b δ p).dualLat) :
    (planeDatum a b δ p).IsLevel μ (planeDatum a b δ p).level := by
  obtain ⟨k, hk⟩ := hμ (1, 0) ⟨Submodule.mem_span_singleton_self 1, zero_mem _⟩
  obtain ⟨l, hl⟩ := hμ (0, 1) ⟨zero_mem _, Submodule.mem_span_singleton_self 1⟩
  rw [planeDatum_form] at hk hl
  simp only [mul_one, mul_zero, add_zero, zero_add] at hk hl
  have h4 : ((planeDatum a b δ p).level : ℝ) = 4 := Nat.cast_ofNat
  refine ⟨four_pos, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx.1
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx.2
  rw [zsmul_one] at hm hn
  refine ⟨⟨(2 * m + k) ^ 2 + (2 * n + l) ^ 2, ?_⟩,
    fun i => ⟨2 * a i * (2 * m + k) + 2 * b i * (2 * n + l), ?_⟩⟩
  · rw [h4, planeDatum_quad, Prod.fst_add, Prod.snd_add]
    push_cast
    rw [← hk, ← hl, hm, hn]
    ring
  · rw [h4, planeDatum_wall, Prod.fst_add, Prod.snd_add]
    push_cast
    rw [← hk, ← hl, hm, hn]
    ring

/-- `planeDatum a b` is an extension of `lineDatum a`, with the inclusion `x ↦ (x, 0)` and the
projection `(x, y) ↦ x`. -/
noncomputable def planeExtension : (lineDatum a δ p).Extension (planeDatum a b δ p) where
  incl := LinearMap.inl ℝ ℝ ℝ
  proj := LinearMap.fst ℝ ℝ ℝ
  incl_lat x hx := ⟨hx, zero_mem _⟩
  proj_lat x hx := hx.1
  proj_incl _ := rfl
  quad_eq x _ := by rw [planeDatum_quad, lineDatum_quad]; simp
  wall_incl i x := by rw [planeDatum_wall, lineDatum_wall]; simp
  deco_eq := rfl
  par_eq := rfl

/-- The points of the lattice `ℤ ⊂ ℝ`. -/
noncomputable def lineEquiv : ℤ ≃ (lineDatum a δ p).lat :=
  Equiv.ofBijective (fun n => ⟨n, Submodule.mem_span_singleton.2 ⟨n, by simp⟩⟩) <| by
    refine ⟨fun m n h => by simpa using congrArg Subtype.val h, fun x => ?_⟩
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 x.2
    exact ⟨n, Subtype.ext (by simpa using hn)⟩

lemma lineEquiv_coe (n : ℤ) : (lineEquiv a δ p n : ℝ) = n := rfl

/-- The points of the lattice `ℤ² ⊂ ℝ²`. -/
noncomputable def planeEquiv : ℤ × ℤ ≃ (planeDatum a b δ p).lat where
  toFun x := ⟨(x.1, x.2), (lineEquiv a δ p x.1).2, (lineEquiv b δ p x.2).2⟩
  invFun x := ((lineEquiv a δ p).symm ⟨x.1.1, x.2.1⟩, (lineEquiv b δ p).symm ⟨x.1.2, x.2.2⟩)
  left_inv x := Prod.ext ((lineEquiv a δ p).symm_apply_apply x.1)
    ((lineEquiv b δ p).symm_apply_apply x.2)
  right_inv x := Subtype.ext (Prod.ext
    (congrArg Subtype.val ((lineEquiv a δ p).apply_symm_apply ⟨x.1.1, x.2.1⟩))
    (congrArg Subtype.val ((lineEquiv b δ p).apply_symm_apply ⟨x.1.2, x.2.2⟩)))

lemma planeEquiv_coe (x : ℤ × ℤ) : (planeEquiv a b δ p x : ℝ × ℝ) = ((x.1 : ℝ), (x.2 : ℝ)) := rfl

variable [Fintype ι]

lemma deff_lineDatum (h : ∃ i, a i ≠ 0) : (lineDatum a δ p).wallData.deff = 1 := by
  obtain ⟨i, hi⟩ := h
  refine ((lineDatum a δ p).deff_eq_finrank_neg fun u _ hu => ?_).trans ?_
  · have h1 := hu i
    rw [lineDatum_wall] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hi)
  · exact (finrank_top ℝ ℝ).trans (finrank_self ℝ)

lemma deff_planeDatum (h : ∃ i j, a i * b j - a j * b i ≠ 0) :
    (planeDatum a b δ p).wallData.deff = 2 := by
  obtain ⟨i, j, hij⟩ := h
  have hij' : (a i * b j - a j * b i : ℝ) ≠ 0 := by exact_mod_cast hij
  refine ((planeDatum a b δ p).deff_eq_finrank_neg fun u _ hu => ?_).trans ?_
  · have h1 := hu i
    have h2 := hu j
    rw [planeDatum_wall] at h1 h2
    refine Prod.ext ((mul_eq_zero.1 (?_ : _ * u.1 = 0)).resolve_left hij')
      ((mul_eq_zero.1 (?_ : _ * u.2 = 0)).resolve_left hij')
    · linear_combination (b j : ℝ) * h1 - (b i : ℝ) * h2
    · linear_combination (a i : ℝ) * h2 - (a j : ℝ) * h1
  · exact (finrank_top ℝ (ℝ × ℝ)).trans (by rw [finrank_prod, finrank_self])

/-- The Gauss sums `∑ e^{-2π(t (n+μ)² + 2 (n+μ) y)}` converge. -/
lemma summable_gauss {t : ℝ} (ht : 0 < t) (μ y : ℝ) :
    Summable fun n : ℤ => Real.exp (-(2 * Real.pi) * (t * (n + μ) ^ 2 + 2 * ((n + μ) * y))) := by
  have h := (summable_jacobiTheta₂_term_iff ((2 * (t * μ + y) : ℝ) * I) ((2 * t : ℝ) * I)).2
    (by rw [im_ofReal_mul, I_im]; linarith)
  refine (h.norm.mul_left (Real.exp (-(2 * Real.pi) * (t * μ ^ 2 + 2 * (μ * y))))).congr
    fun n => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  congr 1
  simp only [im_ofReal_mul, I_im]
  ring

/-- If the wall kernel is bounded on `ℤ² + μ`, then the broken object of `planeDatum` converges
absolutely for all `τ` in the upper half-plane and all `z`. -/
lemma planeDatum_converges {τ : ℂ} (hτ : 0 < τ.im) (z : (ℝ × ℝ) × (ℝ × ℝ)) (μ : ℝ × ℝ) {C : ℝ}
    (hC : ∀ x : ℤ × ℤ, ‖(planeDatum a b δ p).kernel τ (((x.1 : ℝ), (x.2 : ℝ)) + μ)‖ ≤ C) :
    (planeDatum a b δ p).Converges μ τ z := by
  have h := ((summable_gauss hτ μ.1 z.2.1).mul_of_nonneg (summable_gauss hτ μ.2 z.2.2)
    (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).mul_left C
  refine (planeEquiv a b δ p).summable_iff.1 (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun x => ?_) h)
  rw [Function.comp_apply, planeEquiv_coe, Datum.norm_term, planeDatum_quad, planeDatum_form,
    ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le).trans_eq ?_
  congr 2
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma norm_kernel_le {V : Type*} [AddCommGroup V] [Module ℝ V] (D : Datum ι V) (h : D.NoPoles)
    (τ : ℂ) (x : V) : ‖D.kernel τ x‖ ≤ 1 := by
  rw [Datum.kernel, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
    norm_wallFactor_le (h i) (D.par i) τ (D.wall i x)

/-- `∫_0^1 e^{2πinw} dw` is `1` for `n = 0` and `0` for every other integer. -/
lemma integral_exp_int (n : ℤ) :
    ∫ w in (0 : ℝ)..1, cexp (2 * Real.pi * I * (n * w)) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (2 * Real.pi * I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, h]
    have h1 : ∀ w : ℝ, cexp (2 * Real.pi * I * (n * w)) = cexp (2 * Real.pi * I * n * w) :=
      fun w => by congr 1; ring
    simp only [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : cexp (2 * Real.pi * I * n * (1 : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    rw [h2]; simp

/-- The constant term in `w` of an absolutely convergent series `∑_x g(x) e^{2πi n(x) w}` is the sum
of the `g(x)` with `n(x) = 0`. -/
lemma integral_tsum_exp {β : Type*} [Countable β] {g : β → ℂ} (hg : Summable fun x => ‖g x‖)
    (n : β → ℤ) : ∫ w in (0 : ℝ)..1, ∑' x, g x * cexp (2 * Real.pi * I * (n x * w)) =
      ∑' x, if n x = 0 then g x else 0 := by
  have hnorm : ∀ (w : ℝ) x, ‖g x * cexp (2 * Real.pi * I * (n x * w))‖ = ‖g x‖ := by
    intro w x
    rw [norm_mul, show 2 * (Real.pi : ℂ) * I * (n x * w) =
      ((2 * Real.pi * (n x * w) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
  have hcont : ∀ x, Continuous fun w : ℝ => g x * cexp (2 * Real.pi * I * (n x * w)) :=
    fun x => by fun_prop
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun x => ((hcont x).integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self)
      (by simpa only [hnorm, MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply
            MeasurableSet.univ, Set.univ_inter, Real.volume_real_Ioc_of_le zero_le_one, sub_zero,
            one_smul] using hg)]
  refine tsum_congr fun x => ?_
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_exp_int]
  split_ifs <;> simp

/-- **Definition 2.5**(ii) for `planeDatum`, with walls of the types `1/2`, `sgn` and `indef`: on
every coset `μ` the broken object of `lineDatum` is the constant term of that of `planeDatum`, on
the coset `(μ, 0)`, in the new elliptic variable `w`. -/
theorem planeDatum_recovery (hδ : ∀ i, δ i ≠ .lambert ∧ δ i ≠ .appell) {τ : ℂ} (hτ : 0 < τ.im)
    (μ : ℝ) (z : ℝ × ℝ) :
    ∫ w in (0 : ℝ)..1, (planeDatum a b δ p).broken (μ, 0) τ ((z.1, w), (z.2, 0)) =
      (lineDatum a δ p).broken μ τ z := by
  let g : ℤ × ℤ → ℂ := fun x => (planeDatum a b δ p).term τ ((z.1, 0), (z.2, 0))
    ((planeEquiv a b δ p x : ℝ × ℝ) + (μ, 0))
  have hterm : ∀ (w : ℝ) (x : ℤ × ℤ), (planeDatum a b δ p).term τ ((z.1, w), (z.2, 0))
      ((planeEquiv a b δ p x : ℝ × ℝ) + (μ, 0)) =
        g x * cexp (2 * Real.pi * I * (((2 * x.2 : ℤ) : ℂ) * w)) := by
    intro w x
    simp only [g]
    rw [planeEquiv_coe, Datum.term, Datum.term, mul_assoc _ _ (cexp (_ * (_ * (w : ℂ)))),
      ← Complex.exp_add]
    congr 2
    simp only [planeDatum_form, Prod.fst_add, Prod.snd_add]
    push_cast; ring
  have hsum : Summable fun x => ‖g x‖ :=
    (planeEquiv a b δ p).summable_iff.2 (planeDatum_converges a b δ p hτ ((z.1, 0), (z.2, 0)) (μ, 0)
      fun x => norm_kernel_le (planeDatum a b δ p) hδ τ _)
  have hbr : ∀ w : ℝ, (planeDatum a b δ p).broken (μ, 0) τ ((z.1, w), (z.2, 0)) =
      ∑' x : ℤ × ℤ, g x * cexp (2 * Real.pi * I * (((2 * x.2 : ℤ) : ℂ) * w)) := fun w => by
    rw [Datum.broken, ← (planeEquiv a b δ p).tsum_eq]
    exact tsum_congr fun x => hterm w x
  simp only [hbr]
  rw [integral_tsum_exp hsum fun x => 2 * x.2]
  have hinj : Function.Injective fun m : ℤ => (m, (0 : ℤ)) := fun m n h => congrArg Prod.fst h
  rw [← hinj.tsum_eq fun x hx => ?_, Datum.broken, ← (lineEquiv a δ p).tsum_eq]
  · refine tsum_congr fun m => ?_
    have h1 := (planeExtension a b δ p).term_incl τ z ((m : ℝ) + μ)
    rw [ite_eq_left (mul_zero 2), lineEquiv_coe, ← h1]
    simp only [g]
    rw [planeEquiv_coe]
    change (planeDatum a b δ p).term τ ((z.1, 0), (z.2, 0)) (((m : ℝ), ((0 : ℤ) : ℝ)) + (μ, 0)) =
      (planeDatum a b δ p).term τ ((z.1, 0), (z.2, 0)) ((m : ℝ) + μ, 0)
    congr 1
    simp
  · by_cases h : x.2 = 0
    · exact ⟨x.1, Prod.ext rfl h.symm⟩
    · exact absurd (by simp [h]) (Function.mem_support.1 hx)

/-- The datum on `ℤ` with `Q(x) = x²` and two equal walls `x`, `x` of type `sgn`. -/
noncomputable def twoWalls : Datum (Fin 2) ℝ := lineDatum ![1, 1] (fun _ => .sign) 0

/-- The lift of `twoWalls` to `ℤ²` with `Q̃(x, y) = x² + y²` and the walls `x` and `x + t y`. -/
noncomputable def twoWallsLift (t : ℤ) : Datum (Fin 2) (ℝ × ℝ) :=
  planeDatum ![1, 1] ![0, t] (fun _ => .sign) 0

/-- The projection `(x, y) ↦ x` makes `twoWallsLift t` an extension of `twoWalls`. -/
noncomputable def twoWallsExtension (t : ℤ) : twoWalls.Extension (twoWallsLift t) :=
  planeExtension _ _ _ _

/-- **Remark 2.6**: without the condition on the rank, `d_eff` depends on the extension. The forms
of `twoWalls` and `twoWallsLift t` are positive definite, and the subspaces `V₋` and `Ṽ₋` are the
whole spaces, as Definition 2.1(i) prescribes for definite forms. The level `4` satisfies the
clause of Definition 2.1(v) for both. The broken object of the extension converges absolutely for
all `τ` in the upper half-plane, all `z` and all cosets, and its constant term in the new elliptic
variable is the broken object of `twoWalls`, on every coset. But `d_eff` is `1` for `twoWalls` and
for `t = 0`, and `2` for every `t ≠ 0`. -/
theorem deff_depends_on_extension :
    (∀ x, x ≠ 0 → 0 < twoWalls.form x x) ∧ twoWalls.neg = ⊤ ∧
      (∀ μ ∈ twoWalls.dualLat, twoWalls.IsLevel μ twoWalls.level) ∧ twoWalls.wallData.deff = 1 ∧
      ∀ t : ℤ, (∀ x, x ≠ 0 → 0 < (twoWallsLift t).form x x) ∧ (twoWallsLift t).neg = ⊤ ∧
        (∀ μ ∈ (twoWallsLift t).dualLat, (twoWallsLift t).IsLevel μ (twoWallsLift t).level) ∧
        (∀ μ τ z, 0 < τ.im → (twoWallsLift t).Converges μ τ z) ∧
        (∀ (μ : ℝ) (τ : ℂ) (z : ℝ × ℝ), 0 < τ.im →
          ∫ w in (0 : ℝ)..1, (twoWallsLift t).broken (μ, 0) τ ((z.1, w), (z.2, 0)) =
            twoWalls.broken μ τ z) ∧
        (t = 0 → (twoWallsLift t).wallData.deff = 1) ∧
        (t ≠ 0 → (twoWallsLift t).wallData.deff = 2 ∧ ¬ (twoWallsExtension t).SameRank) := by
  have hδ : ∀ i : Fin 2, (fun _ : Fin 2 => Decoration.sign) i ≠ .lambert ∧
      (fun _ : Fin 2 => Decoration.sign) i ≠ .appell := fun i => ⟨by simp, by simp⟩
  have h1 : twoWalls.wallData.deff = 1 := deff_lineDatum _ _ _ ⟨0, by simp⟩
  refine ⟨fun x hx => ?_, rfl, fun μ hμ => lineDatum_isLevel _ _ _ hμ, h1, fun t =>
    ⟨fun x hx => ?_, rfl, fun μ hμ => planeDatum_isLevel _ _ _ _ hμ, fun μ τ z hτ => ?_,
      fun μ τ z hτ => planeDatum_recovery _ _ _ _ hδ hτ μ z, ?_, fun ht => ?_⟩⟩
  · rw [twoWalls, lineDatum_form]
    exact mul_pos two_pos (mul_self_pos.2 hx)
  · rw [twoWallsLift, planeDatum_form]
    have h2 : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (Prod.ext hc.1 hc.2)
    rcases h2 with h2 | h2
    · linarith [mul_self_pos.2 h2, mul_self_nonneg x.2]
    · linarith [mul_self_pos.2 h2, mul_self_nonneg x.1]
  · exact planeDatum_converges _ _ _ _ hτ z μ fun x => norm_kernel_le (twoWallsLift t) hδ τ _
  · rintro rfl
    refine ((twoWallsExtension 0).sameRank_iff.1 (Datum.Extension.SameRelations.sameRank
      ((twoWallsExtension 0).sameRelations_of_pullback (fun i => ?_) ?_))).trans h1
    · refine LinearMap.ext fun x => ?_
      change ((![1, 1] : Fin 2 → ℤ) i : ℝ) * x.1 + ((![0, 0] : Fin 2 → ℤ) i : ℝ) * x.2 =
        ((![1, 1] : Fin 2 → ℤ) i : ℝ) * x.1
      fin_cases i <;> simp
    · exact (Submodule.map_top _).trans (LinearMap.range_eq_top.2 fun x => ⟨(x, 0), rfl⟩)
  · have h2 : (twoWallsLift t).wallData.deff = 2 :=
      deff_planeDatum _ _ _ _ ⟨0, 1, by simpa using ht⟩
    refine ⟨h2, fun h => ?_⟩
    have h3 := (twoWallsExtension t).sameRank_iff.1 h
    omega

end Examples

end CompletionMachine
