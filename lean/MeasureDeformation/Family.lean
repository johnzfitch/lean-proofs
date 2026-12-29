/-
"The Measure Deformation Bridge", Sections 2 and 4: the three operators and the family `T_α`.

* `opTheory` (Op. 1) is `T_K` on `L²([ε,Y], y^{k-2} dy)` with the kernel `(y+y')^{-k}`.
* `opImpl` (Op. 2) is `T_PT` on `L²([a,b], dt)` with the kernel `(2cosh((t-s)/2))^{-k}`.
* `opConj` (Op. 3) is the operator on `L²([a,b], dt)` with the kernel
  `e^{-(t+s)/2} (2cosh((t-s)/2))^{-k}`.
* `family` is `T_α` on `L²([a,b], e^{-αt} dt)` (Definition 4.1).

The operators are those of the library `EichlerKernel`, which also has the unitary maps between
them. The file states Definitions 2.1 and 4.1 and what the paper says about them, the factorization
of Proposition 4.4, and the reflection of Proposition 4.6 as an identity between operators.
-/
import EichlerKernel.Spaces

namespace MeasureDeformation

open MeasureTheory Filter Topology Function
open EichlerKernel (lebI measK measA ptKer aKer kerK opK opA Top mulD IsSubst)
open scoped InnerProductSpace

variable {k α a b ε Y : ℝ}

/-! ### The three operators -/

/-- **Op. 1**, the theory's operator `T_K` on `L²([ε,Y], y^{k-2} dy)`, with the kernel
`(y+y')^{-k}`. -/
noncomputable abbrev opTheory (k ε Y : ℝ) : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y) :=
  opK k ε Y

/-- **Op. 2**, the implementation's operator `T_PT` on `L²([a,b], dt)`, with the kernel
`(2cosh((t-s)/2))^{-k}`. -/
noncomputable abbrev opImpl (k a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) :=
  Top k 0 a b

/-- **Op. 3** on `L²([a,b], dt)`, with the kernel `e^{-(t+s)/2} (2cosh((t-s)/2))^{-k}`. -/
noncomputable abbrev opConj (k a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) :=
  Top k 1 a b

/-- The formula for Op. 1: `(T_K f)(y) = ∫_ε^Y (y+y')^{-k} f(y') y'^{k-2} dy'`. -/
theorem opTheory_ae (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) (f : Lp ℝ 2 (measK k ε Y)) :
    opTheory k ε Y f =ᵐ[measK k ε Y] fun y => ∫ y' in Set.Ioc ε Y,
      (y + y') ^ (-k) * f y' * y' ^ (k - 2) := by
  refine (EichlerKernel.opK_ae hk hε hY f).trans (.of_forall fun y => ?_)
  simp only [measK]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (.of_forall fun t => by simp)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y' hy'
  rw [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (hε.trans hy'.1) _).le, smul_eq_mul, mul_comm]

/-- The formula for Op. 2: `(T_PT f)(t) = ∫_a^b (2cosh((t-s)/2))^{-k} f(s) ds`. -/
theorem opImpl_ae (f : Lp ℝ 2 (lebI a b)) : opImpl k a b f =ᵐ[lebI a b] fun t =>
    ∫ s in Set.Ioc a b, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s := by
  refine (EichlerKernel.Top_ae f).trans (.of_forall fun t => ?_)
  simp only [EichlerKernel.aKer_zero, ptKer]

/-- The formula for Op. 3: `(T f)(t) = ∫_a^b e^{-(t+s)/2} (2cosh((t-s)/2))^{-k} f(s) ds`. -/
theorem opConj_ae (f : Lp ℝ 2 (lebI a b)) : opConj k a b f =ᵐ[lebI a b] fun t =>
    ∫ s in Set.Ioc a b,
      Real.exp (-(t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s := by
  refine (EichlerKernel.Top_ae f).trans (.of_forall fun t => ?_)
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [aKer, ptKer]
  rw [show -(t + s) / 2 = -1 * t / 2 + -1 * s / 2 by ring, Real.exp_add]
  ring

/-- **Definition 2.1, "Op. 3 is unitarily equivalent to Op. 1".** The map
`(U f)(t) = e^{(k-1)t/2} f(e^t)` is unitary from `L²([ε,Y], y^{k-2}dy)` onto
`L²([log ε, log Y], dt)`, and `U T_K U⁻¹` is Op. 3. The paper writes the interval as
`[log ε, 0]`, which is the case `Y = 1` (`three_operators`). -/
theorem opConj_eq_conj (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      ∀ g, opConj k (Real.log ε) (Real.log Y) g = U (opTheory k ε Y (U.symm g)) := by
  obtain ⟨U, h1, h2⟩ := EichlerKernel.opK_unitary hk hε hY
  exact ⟨U, h1, fun g => by rw [h2, U.apply_symm_apply]⟩

/-- **Definition 2.1** with the interval of the paper, `[a,b] = [log ε, 0]`, that is `Y = 1`. -/
theorem three_operators (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ U : Lp ℝ 2 (measK k ε 1) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) 0),
      (∀ f, U f =ᵐ[lebI (Real.log ε) 0]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      ∀ g, opConj k (Real.log ε) 0 g = U (opTheory k ε 1 (U.symm g)) := by
  have h := opConj_eq_conj hk hε hε1
  rwa [Real.log_one] at h

/-- **Why Definition 2.1 takes `Y = 1`.** The length `L = log(Y/ε)` is the length of the interval
`[log ε, 0]` only for `Y = 1`. -/
theorem length_eq_iff (hε : 0 < ε) (hY : 0 < Y) :
    Real.log (Y / ε) = 0 - Real.log ε ↔ Y = 1 := by
  rw [Real.log_div hY.ne' hε.ne', zero_sub, sub_eq_neg_self]
  exact ⟨fun h => Real.eq_one_of_pos_of_log_eq_zero hY h, fun h => by rw [h, Real.log_one]⟩

/-- **Section 3, Path B**: `U T_K U⁻¹ = D T_PT D` with `D = e^{-t/2}` on `L²([a,b], dt)`. -/
theorem opConj_eq_factor (k a b : ℝ) :
    opConj k a b = mulD 1 a b ∘L opImpl k a b ∘L mulD 1 a b := by
  have := EichlerKernel.Top_factor k 0 1 a b
  rwa [zero_add] at this

/-! ### The deformation family -/

/-- **Definition 4.1**: the operator `T_α` on `L²([a,b], e^{-αt} dt)`, for every real `α`. -/
noncomputable abbrev family (k α a b : ℝ) : Lp ℝ 2 (measA α a b) →L[ℝ] Lp ℝ 2 (measA α a b) :=
  opA k α a b

/-- The formula of Definition 4.1:
`(T_α f)(t) = ∫_a^b (2cosh((t-s)/2))^{-k} f(s) e^{-αs} ds`. -/
theorem family_ae (hab : a < b) (f : Lp ℝ 2 (measA α a b)) :
    family k α a b f =ᵐ[measA α a b] fun t => ∫ s in Set.Ioc a b,
      (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s * Real.exp (-α * s) :=
  EichlerKernel.opA_ae hab f

/-- **"Each `T_α` is self-adjoint, compact and positive"** (after Definition 4.1), for every real
`α` and every `k > 0`. The form is positive on every `u ≠ 0`. -/
theorem family_compact (hk : 0 < k) (α : ℝ) (hab : a < b) :
    IsCompactOperator (family k α a b) ∧ IsSelfAdjoint (family k α a b) ∧
      ∀ u, u ≠ 0 → 0 < ⟪family k α a b u, u⟫_ℝ := by
  obtain ⟨h1, h2, h3⟩ := EichlerKernel.opA_compact hk α hab
  exact ⟨h1, h2.isSelfAdjoint, h3⟩

/-- **`T_α ≅ D_α T_PT D_α`** on `L²([a,b], dt)`, where `D_α` is multiplication by `e^{-αt/2}`: the
first line of the proof of Theorem 4.2. The unitary map is multiplication by `e^{-αt/2}`. -/
theorem family_factor (k α : ℝ) (hab : a < b) :
    ∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (family k α a b f) = (mulD α a b ∘L opImpl k a b ∘L mulD α a b) (U f) := by
  obtain ⟨U, h1, h2⟩ := EichlerKernel.opA_unitary k α hab
  have h3 := EichlerKernel.Top_factor k 0 α a b
  rw [zero_add] at h3
  exact ⟨U, h1, fun f => by rw [h2, h3]⟩

/-- For `α = 0` the measure is `dt`. -/
theorem measA_zero (a b : ℝ) : measA 0 a b = lebI a b := by
  simp [measA]

/-- **`T_0 = T_PT`**: the spaces `L²(e^{-0·t}dt)` and `L²(dt)` are the same, and the identity map
carries `T_0` to `T_PT`. -/
theorem family_zero (k : ℝ) (hab : a < b) :
    ∃ U : Lp ℝ 2 (measA 0 a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] f) ∧ ∀ f, U (family k 0 a b f) = opImpl k a b (U f) := by
  obtain ⟨U, h1, h2⟩ := EichlerKernel.opA_unitary k 0 hab
  exact ⟨U, fun f => (h1 f).trans (.of_forall fun t => by simp), h2⟩

/-- **`T_1 ≅ T_K`**: the map `(U f)(t) = e^{kt/2} f(e^t)` is unitary from `L²([ε,Y], y^{k-2}dy)`
onto `L²([log ε, log Y], e^{-t}dt)` and carries `T_K` to `T_1`. -/
theorem family_one (hk : 0 ≤ k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (measA 1 (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[measA 1 (Real.log ε) (Real.log Y)]
        fun t => Real.exp (k * t / 2) * f (Real.exp t)) ∧
      ∀ f, U (opTheory k ε Y f) = family k 1 (Real.log ε) (Real.log Y) (U f) :=
  EichlerKernel.opK_unitary_opA hk hε hY

/-- **The measures in `y`-coordinates** (after Definition 4.1): the substitution `y = e^t` carries
`e^{-αt} dt` on `[log ε, log Y]` to `y^{-(α+1)} dy` on `[ε, Y]`. For `α = 0` this is `dy/y`. -/
theorem map_exp_measA (α : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    Measure.map Real.exp (measA α (Real.log ε) (Real.log Y)) =
      (volume.restrict (Set.Ioc ε Y)).withDensity
        fun y => ENNReal.ofReal (y ^ (-(α + 1))) := by
  have h := (EichlerKernel.isSubst_measK (1 - α) hε hY).map_eq
  have e1 : measK (1 - α) ε Y = (volume.restrict (Set.Ioc ε Y)).withDensity
      fun y => ENNReal.ofReal (y ^ (-(α + 1))) := by
    rw [measK]; congr 1; funext y; congr 2; ring
  rw [← e1, h, measA]
  congr 2
  funext t
  rw [sq, ← Real.exp_add]
  congr 2; ring

/-! ### The midpoint factorization -/

/-- **Proposition 4.4, second statement**: `T_α ≅ D_{α/2} T_{α/2} D_{α/2}`, where on `L²([a,b], dt)`
the operator `T_{α/2}` is `D_{α/2} T_0 D_{α/2}`. The unitary map is multiplication by
`e^{-αt/2}`. -/
theorem midpoint_factorization (k α : ℝ) (hab : a < b) :
    (∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (family k α a b f) =
        (mulD (α / 2) a b ∘L (mulD (α / 2) a b ∘L opImpl k a b ∘L mulD (α / 2) a b) ∘L
          mulD (α / 2) a b) (U f)) ∧
    ∃ V : Lp ℝ 2 (measA (α / 2) a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      ∀ f, V (family k (α / 2) a b f) =
        (mulD (α / 2) a b ∘L opImpl k a b ∘L mulD (α / 2) a b) (V f) := by
  obtain ⟨U, h1, h2⟩ := EichlerKernel.opA_unitary k α hab
  obtain ⟨h3, h4⟩ := EichlerKernel.Top_midpoint k α a b
  refine ⟨⟨U, h1, fun f => ?_⟩, ?_⟩
  · rw [h2, h3, h4]
  · obtain ⟨V, -, h5⟩ := family_factor k (α / 2) hab
    exact ⟨V, h5⟩

/-- **Proposition 4.4, equation (2)**: `T_1 ≅ D_{1/2} (D_{1/2} T_0 D_{1/2}) D_{1/2}`, where
`D_{1/2}` is multiplication by `e^{-t/4}`. -/
theorem midpoint_factorization_one (k : ℝ) (hab : a < b) :
    (∀ f, mulD (1 / 2) a b f =ᵐ[lebI a b] fun t => Real.exp (-t / 4) * f t) ∧
    ∃ U : Lp ℝ 2 (measA 1 a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b), ∀ f, U (family k 1 a b f) =
      (mulD (1 / 2) a b ∘L (mulD (1 / 2) a b ∘L opImpl k a b ∘L mulD (1 / 2) a b) ∘L
        mulD (1 / 2) a b) (U f) := by
  refine ⟨fun f => (EichlerKernel.mulD_ae (1 / 2) a b f).trans (.of_forall fun t => ?_), ?_⟩
  · simp only
    rw [show -(1 / 2) * t / 2 = -t / 4 by ring]
  · obtain ⟨⟨U, -, h⟩, -⟩ := midpoint_factorization k 1 hab
    exact ⟨U, h⟩

/-! ### The reflection -/

lemma measurePreserving_reflect (L : ℝ) :
    MeasurePreserving (fun t : ℝ => -(t + L)) (lebI (-L) 0) (lebI (-L) 0) := by
  have h1 : MeasurePreserving (fun t : ℝ => -(t + L)) volume volume := by
    have := (measurePreserving_add_right (volume : Measure ℝ) L)
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).comp this
  have h2 := h1.restrict_preimage (s := Set.Ioc (-L) 0) measurableSet_Ioc
  have h3 : (fun t : ℝ => -(t + L)) ⁻¹' Set.Ioc (-L) 0 = Set.Ico (-L) 0 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [h3] at h2
  have h4 : volume.restrict (Set.Ico (-L) 0) = lebI (-L) 0 :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  rwa [h4] at h2

lemma isSubst_reflect (L : ℝ) :
    IsSubst (lebI (-L) 0) (lebI (-L) 0) (fun t => -(t + L)) fun _ => 1 where
  emb := by
    have : Continuous fun t : ℝ => -(t + L) := by fun_prop
    exact this.measurableEmbedding fun x y h => by simpa using h
  meas := measurable_const
  pos _ := one_pos
  map_eq := by
    simp only [one_pow, ENNReal.ofReal_one]
    rw [show (fun _ : ℝ => (1 : ENNReal)) = 1 from rfl, withDensity_one]
    exact (measurePreserving_reflect L).map_eq.symm

/-- The reflection `(R f)(t) = f(-(t+L))` as a unitary map of `L²([-L,0], dt)`. -/
noncomputable def reflect (L : ℝ) : Lp ℝ 2 (lebI (-L) 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (-L) 0) :=
  (isSubst_reflect L).equiv

/-- The values of the reflection. The map `t ↦ -(t+L)` carries `[-L,0]` onto itself. -/
theorem reflect_ae (L : ℝ) (f : Lp ℝ 2 (lebI (-L) 0)) :
    reflect L f =ᵐ[lebI (-L) 0] fun t => f (-(t + L)) :=
  ((isSubst_reflect L).equiv_ae f).trans (.of_forall fun t => by simp [EichlerKernel.substFun])

theorem reflect_image (L : ℝ) : (fun t : ℝ => -(t + L)) '' Set.Icc (-L) 0 = Set.Icc (-L) 0 := by
  ext t
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; exact ⟨-(t + L), ⟨by linarith, by linarith⟩, by ring⟩

/-- The reflection preserves the convolution kernel. -/
theorem ptKer_reflect (k L t s : ℝ) : ptKer k (-(t + L)) (-(s + L)) = ptKer k t s := by
  rw [ptKer, ptKer, ← Real.cosh_neg]; congr 3; ring

/-- `R² = 1`. -/
theorem reflect_reflect (L : ℝ) (f : Lp ℝ 2 (lebI (-L) 0)) : reflect L (reflect L f) = f := by
  refine Lp.ext ?_
  filter_upwards [reflect_ae L (reflect L f), (isSubst_reflect L).ae_iff.1 (reflect_ae L f)]
    with t h1 h2
  rw [h1, h2]; congr 1; ring

/-- **The proof of Proposition 4.6 as an identity between operators**: on `L²([-L,0], dt)`,
`R (D_α T_0 D_α) R = e^{αL} D_{-α} T_0 D_{-α}`. -/
theorem reflect_conj (k α L : ℝ) (f : Lp ℝ 2 (lebI (-L) 0)) :
    reflect L (Top k α (-L) 0 (reflect L f)) = Real.exp (α * L) • Top k (-α) (-L) 0 f := by
  have hK : ∀ t s, Real.exp (α * L) * aKer k (-α) t s =
      1 * aKer k α (-(t + L)) (-(s + L)) * 1 := fun t s => by
    simp only [aKer, ptKer_reflect, one_mul, mul_one]
    rw [show Real.exp (α * L) * (Real.exp (- -α * t / 2) * ptKer k t s * Real.exp (- -α * s / 2)) =
      (Real.exp (α * L / 2) * Real.exp (- -α * t / 2)) * ptKer k t s *
        (Real.exp (α * L / 2) * Real.exp (- -α * s / 2)) by
        rw [show α * L = α * L / 2 + α * L / 2 by ring, Real.exp_add]; ring_nf,
      ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring_nf
  have hS : EichlerKernel.SqKer (lebI (-L) 0) fun t s => Real.exp (α * L) * aKer k (-α) t s :=
    (EichlerKernel.sqKer_aKer k (-α) (-L) 0).const_mul (Real.exp (α * L))
  have h := (isSubst_reflect L).equiv_intOp (EichlerKernel.sqKer_aKer k α (-L) 0) hS hK
    (reflect L f)
  change reflect L (Top k α (-L) 0 (reflect L f)) =
    EichlerKernel.intOp (lebI (-L) 0) _ (reflect L (reflect L f)) at h
  rw [h, reflect_reflect]
  refine Lp.ext ?_
  filter_upwards [EichlerKernel.intOp_ae hS f, EichlerKernel.Top_ae (k := k) (α := -α) f,
    Lp.coeFn_smul (Real.exp (α * L)) (Top k (-α) (-L) 0 f)] with t h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [mul_assoc]

end MeasureDeformation
