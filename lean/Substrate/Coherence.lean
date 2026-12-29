/-
"The Substrate" (paper 06 of the shadow series), Section 6 and the rest of Section 5.

* Corollary 6.1: the restriction maps between the spaces of ground states are isomorphisms that
  compose, and the ground states on all intervals are the restrictions of one function, the constant
  `1`, up to a scalar. Remark 6.2 reads this as a functor that is isomorphic to a constant one.
* (L2): the inequality `‖u - P_0 u‖² ≤ V_0⁻¹ ∫ y^k |u'|² dy` with the same constant on every
  interval. It needs `u` in `H¹`, and there is a step function for which it fails without that.
* Section 5.1: in the variable `t = log y` the Neumann conditions in `y` become the Robin conditions
  `v' = ((k-1)/2) v`. With Neumann conditions on `v` the lowest eigenvalue would be `V_0`.
* After Theorem 5.1: for `k = 1` the gap is `π² / T²`, so it closes. For every `k` the number `V_0`
  is the largest lower bound of the gaps on all intervals.
-/
import Substrate.Matryoshka
import Substrate.Scopes
import RecencyOperator.Isolation
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.NatIso

namespace Substrate

open RecencyOperator Real Set MeasureTheory

variable {k : ℝ} {X Y : Interval}

lemma norm_sub_P0 {u : ℝ → ℝ} {v : L2 k X} (hv : v =ᵐ[mu k X] u) : ‖v - P0 k X v‖ ^ 2 =
    ∫ y in X.a..X.b, (u y - RecencyOperator.mean k X.a X.b u) ^ 2 * y ^ (k - 2) := by
  rw [← integral_muP X.pos X.lt, ← real_inner_self_eq_norm_sq, L2.inner_def, P0_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v (const k X (avg k X v)), const_ae k X (avg k X v), hv]
    with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, avg_congr hv, avg, ← mean_eq, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs]

/-! ### Corollary 6.1 -/

/-- **Corollary 6.1, first sentence.** For `X_A ⊆ X_B ⊆ X_C` the restriction maps between the
spaces of ground states, which are linear isomorphisms by definition, satisfy
`R_{BA} R_{CB} = R_{CA}`. -/
theorem groundRestr_trans (k : ℝ) {A B C : Interval} (h : A ≤ B) (h' : B ≤ C) :
    (groundRestr k h').trans (groundRestr k h) = groundRestr k (h.trans h') :=
  LinearEquiv.ext fun v => Subtype.ext (restr_trans h h' (v : L2 k C))

/-- The interval `[1/(n+2), n+2]`. -/
noncomputable def big (n : ℕ) : Interval where
  a := (n + 2 : ℝ)⁻¹
  b := n + 2
  pos := by positivity
  lt := by
    have h : (1 : ℝ) < n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (inv_lt_one_of_one_lt₀ h).trans h

lemma big_mono {m n : ℕ} (h : m ≤ n) : big m ≤ big n := by
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast h
  refine Interval.le_iff.2 ⟨?_, by simpa [big] using h1⟩
  simp only [big]
  gcongr

lemma exists_mem_big {y : ℝ} (hy : 0 < y) : ∃ n, y ∈ Ioc (big n).a (big n).b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max y y⁻¹)
  have h1 := (le_max_left y y⁻¹).trans_lt hn
  have h2 := (le_max_right y y⁻¹).trans_lt hn
  refine ⟨n, ?_, by simp only [big]; linarith⟩
  simp only [big]
  rw [inv_lt_comm₀ (by positivity) hy]
  linarith

/-- **Corollary 6.1, second sentence.** Let `u` be a function on the recency axis `{y > 0}`. The
restriction of `u` to every bounded interval is a ground state there exactly when `u` is a multiple
of the constant function `1`, up to a set of measure zero. -/
theorem one_function (k : ℝ) (u : ℝ → ℝ) :
    (∀ X : Interval, ∃ v ∈ ground k X, v =ᵐ[mu k X] u) ↔
      ∃ c, ∀ᵐ y ∂volume.restrict (Ioi 0), u y = c := by
  constructor
  · intro h
    have h1 : ∀ n, ∃ c, ∀ᵐ y ∂mu k (big n), u y = c := fun n => by
      obtain ⟨v, hv, h2⟩ := h (big n)
      obtain ⟨c, rfl⟩ := mem_ground_iff.1 hv
      refine ⟨c, ?_⟩
      filter_upwards [h2, const_ae k (big n) c] with y h3 h4
      rw [← h3, h4]
    choose c hc using h1
    -- all the constants agree, since all the intervals contain the first one
    have h2 : ∀ n, c n = c 0 := fun n => by
      refine const_injective k (big 0) (Lp.ext ?_)
      filter_upwards [const_ae k (big 0) (c n), const_ae k (big 0) (c 0), hc 0,
        ae_of_le (big_mono (Nat.zero_le n)) (hc n)] with y h3 h4 h5 h6
      rw [h3, h4, ← h5, ← h6]
    refine ⟨c 0, ?_⟩
    have h3 : Ioi (0 : ℝ) ⊆ ⋃ n, Ioc (big n).a (big n).b := fun y hy =>
      mem_iUnion.2 (exists_mem_big hy)
    refine ae_restrict_of_ae_restrict_of_subset h3 ((ae_restrict_iUnion_iff _ _).2 fun n => ?_)
    rw [← h2 n]
    exact ae_mu.1 (hc n)
  · rintro ⟨c, hc⟩ X
    refine ⟨const k X c, const_mem c, (const_ae k X c).trans ?_⟩
    have h1 : ∀ᵐ y ∂mu k X, u y = c := ae_mu.2 <|
      ae_restrict_of_ae_restrict_of_subset (fun y hy => X.pos.trans hy.1) hc
    exact h1.mono fun y hy => hy.symm

/-- The same for functions instead of classes: if `u` lies in the domain of `L_k` on every bounded
interval and `L_k u = 0` there, then `u` is constant on `{y > 0}`, and conversely. -/
theorem one_function' (k : ℝ) (u : ℝ → ℝ) :
    (∀ X : Interval, IsGround k X.a X.b u) ↔ ∃ c, ∀ y, 0 < y → u y = c :=
  Iff.trans ⟨fun h a b ha hab => h ⟨a, b, ha, hab⟩, fun h X => h _ _ X.pos X.lt⟩
    isGround_forall_iff.1

/-- **Corollary 6.1, last sentence.** Every ground state on every interval is the restriction of
exactly one multiple of the function `1`. -/
theorem existsUnique_multiple {v : L2 k X} (hv : v ∈ ground k X) :
    ∃! c : ℝ, v =ᵐ[mu k X] fun _ => c * 1 := by
  obtain ⟨c, rfl⟩ := mem_ground_iff.1 hv
  refine ⟨c, by simpa using const_ae k X c, fun e he => const_injective k X (Lp.ext ?_)⟩
  filter_upwards [he, const_ae k X e] with y h1 h2
  rw [h1, h2, mul_one]

/-- The space of ground states is the line of the constants. -/
noncomputable def groundEquiv (k : ℝ) (X : Interval) : ℝ ≃ₗ[ℝ] ground k X :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨const k X c, const_mem c⟩
      map_add' := fun c e => Subtype.ext (map_add (Lp.const 2 (mu k X)) c e)
      map_smul' := fun c e => Subtype.ext <| by
        change const k X (c * e) = c • const k X e
        rw [const_eq_smul, const_eq_smul e, smul_smul] }
    ⟨fun c e h => const_injective k X (congrArg Subtype.val h), fun v => by
      obtain ⟨c, hc⟩ := mem_ground_iff.1 v.2
      exact ⟨c, Subtype.ext hc.symm⟩⟩

open CategoryTheory in
/-- **Remark 6.2.** The functor `X ↦ 𝒢(X)` on the inclusions of bounded intervals. An inclusion
`X ⊆ Y` goes to the restriction map `𝒢(Y) → 𝒢(X)`. -/
noncomputable def groundFunctor (k : ℝ) : Intervalᵒᵖ ⥤ ModuleCat ℝ where
  obj X := ModuleCat.of ℝ (ground k X.unop)
  map f := ModuleCat.ofHom (groundRestr k (leOfHom f.unop)).toLinearMap
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (Lp.ext ?_))
    exact restr_ae le_rfl (v : L2 k X.unop)
  map_comp {X Y Z} f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    exact (restr_trans (leOfHom g.unop) (leOfHom f.unop) (v : L2 k X.unop)).symm

open CategoryTheory in
/-- **Remark 6.2.** The functor `X ↦ 𝒢(X)` is isomorphic to the constant functor with value
`ℝ`. -/
noncomputable def groundFunctorIso (k : ℝ) :
    (Functor.const Intervalᵒᵖ).obj (ModuleCat.of ℝ ℝ) ≅ groundFunctor k :=
  NatIso.ofComponents (fun X => (groundEquiv k X.unop).toModuleIso) fun f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext ?_)
    exact (restr_const (leOfHom f.unop) c).symm

/-! ### (L2): the inequality with the gap -/

/-- **(L2).** Let `k ≠ 1` and let `u` be in `H¹`: absolutely continuous on `X`, with
`∫ y^k |u'|² dy < ∞`. Then `‖u - P_0 u‖² ≤ V_0⁻¹ ∫_X y^k |u'|² dy`, with the same constant
`V_0 = (k-1)²/4` on every interval. No boundary condition is needed. The hypothesis `u ∈ H¹` is
needed; see `gap_step`. -/
theorem gap_every_scope (hk : k ≠ 1) {u : ℝ → ℝ} (hu : FormDom k X.a X.b u) {v : L2 k X}
    (hv : v =ᵐ[mu k X] u) :
    ‖v - P0 k X v‖ ^ 2 ≤ (V0 k)⁻¹ * ∫ y in X.a..X.b, y ^ k * deriv u y ^ 2 := by
  have h1 := RecencyOperator.gap_every_scope X.pos X.lt hk hu
  have h2 : energy k X.a X.b u = ∫ y in X.a..X.b, y ^ k * deriv u y ^ 2 := by
    simp only [energy, Real.norm_eq_abs, sq_abs]
  rw [h2] at h1
  rw [norm_sub_P0 hv]
  exact h1

/-- A function that is constant on an interval and zero elsewhere has derivative zero almost
everywhere. -/
lemma ae_hasDerivAt_indicator (p q : ℝ) :
    ∀ᵐ y, HasDerivAt ((Ioc p q).indicator fun _ => (1 : ℝ)) 0 y := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton p),
    compl_mem_ae_iff.2 (measure_singleton q)] with y h1 h2
  have h0 : ∀ {s : Set ℝ}, s ∈ nhds y → (∀ z ∈ s, z ∉ Ioc p q) →
      HasDerivAt ((Ioc p q).indicator fun _ => (1 : ℝ)) 0 y := fun hs h =>
    (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun z hz => indicator_of_notMem (h z hz) _)
  rcases lt_or_gt_of_ne h1 with h | h
  · exact h0 (Iio_mem_nhds h) fun z hz hz2 => lt_asymm hz hz2.1
  rcases lt_or_gt_of_ne h2 with h' | h'
  · exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds h h') fun z hz =>
        indicator_of_mem (show z ∈ Ioc p q from ⟨hz.1, hz.2.le⟩) _)
  · exact h0 (Ioi_mem_nhds h') fun z hz hz2 => hz2.2.not_gt hz

/-- The hypothesis of (L2) that `u` lies in `H¹` is needed, if `∫ y^k |u'|² dy` is read as the
integral over the points where `u` is differentiable. On every interval there is a step function `u`
with `u' = 0` almost everywhere, so that the right side is `0`, and `‖u - P_0 u‖² > 0`. -/
theorem gap_step (k : ℝ) (X : Interval) : ∃ (u : ℝ → ℝ) (v : L2 k X), v =ᵐ[mu k X] u ∧
    (∀ᵐ y, HasDerivAt u 0 y) ∧ ∫ y in X.a..X.b, y ^ k * deriv u y ^ 2 = 0 ∧
      0 < ‖v - P0 k X v‖ ^ 2 := by
  obtain ⟨m, hm1, hm2⟩ := exists_between X.lt
  let A : Interval := ⟨m, X.b, X.pos.trans hm1, hm2⟩
  have hle : A ≤ X := Interval.le_iff.2 ⟨hm1.le, le_rfl⟩
  have hlt : A < X := lt_of_le_of_ne hle fun h => hm1.ne' (congrArg Interval.a h)
  have hd := ae_hasDerivAt_indicator m X.b
  refine ⟨(Ioc m X.b).indicator fun _ => 1, ext k hle (const k A 1),
    (ext_ae hle _).trans (indicator_congr hle (const_ae k A 1)), hd, ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le X.lt.le]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hd] with y hy
    rw [hy.deriv]; simp
  · obtain ⟨h1, -, -, h2⟩ := no_commutation k hlt
    rw [h1] at h2
    have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h2))
    positivity

/-! ### The gap at all lengths -/

/-- For `k = 1`, where `V_0 = 0`, the gap on an interval of length `T` is `π² / T²`, so it closes
as the interval grows. -/
theorem gap_weight_one : V0 1 = 0 ∧
    (∀ X : Interval, eigval 1 X 1 - eigval 1 X 0 = π ^ 2 / X.len ^ 2) ∧
      ∀ ε > 0, ∃ T₀, ∀ X : Interval, T₀ < X.len → eigval 1 X 1 - eigval 1 X 0 < ε := by
  have h0 : V0 1 = 0 := by simp [V0]
  have h1 : ∀ X : Interval, eigval 1 X 1 - eigval 1 X 0 = π ^ 2 / X.len ^ 2 := fun X => by
    rw [(gap_uniform 1 X).2.1, h0, zero_add]
  refine ⟨h0, h1, fun ε hε => ⟨π / √ε, fun X hX => ?_⟩⟩
  have h2 : 0 < √ε := sqrt_pos.2 hε
  have h3 := X.len_pos
  rw [h1, ← div_pow, ← sq_sqrt hε.le]
  refine pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero
  rw [div_lt_iff₀ h2] at hX
  rw [div_lt_iff₀ h3]
  linarith

/-- For every `k` the number `V_0` is the greatest lower bound of the gaps on all bounded intervals,
and no interval attains it. So the constant `V_0` cannot be improved if it is to hold at every
length. -/
theorem isGLB_gap (k : ℝ) :
    IsGLB (range fun X : Interval => eigval k X 1 - eigval k X 0) (V0 k) ∧
      ∀ X : Interval, eigval k X 1 - eigval k X 0 ≠ V0 k := by
  refine ⟨⟨?_, fun b hb => ?_⟩, fun X => (gap_uniform k X).2.2.ne'⟩
  · rintro _ ⟨X, rfl⟩
    exact (gap_uniform k X).2.2.le
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h2 : 0 < √ε := sqrt_pos.2 hε
    have hT : 0 < π / √ε := by positivity
    have h3 := hb ⟨scope _ hT, rfl⟩
    simp only at h3
    rw [(gap_uniform k _).2.1, len_scope, div_pow, div_div_cancel₀ (by positivity),
      sq_sqrt hε.le] at h3
    exact h3

/-! ### Section 5.1: the variable `t = log y` -/

/-- **Equation (8), the Liouville form.** With `(U u)(t) = y^{(k-1)/2} u(y)`, `y = e^t`, one has
`U L_k U⁻¹ g = -g'' + V_0 g` for every `g` with two continuous derivatives. The spectrum of the
right side on the whole axis is in `WholeAxis.lean`. -/
theorem liouville_form (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) :
    liou k 1 (recencyOp k (deriv (linv k 1 g))) t = -deriv (deriv g) t + V0 k * g t :=
  liouville_conjugation k hg t

/-- The Roelcke identity of Section 3.3, `V_0 + λ_0^Roelcke = 1/4`, with the number
`λ_0^Roelcke = (k/2)(1 - k/2)` of the cited paper. -/
theorem roelcke (k : ℝ) : V0 k + k / 2 * (1 - k / 2) = 1 / 4 := by
  rw [V0]; ring

/-- The operator in the variable `t`. The map `(U u)(t) = y^{(k-1)/2} u(y)`, `y = a e^t`, carries
the domain of `L_k` on `X`, with the Neumann conditions in `y`, exactly onto the domain of
`-∂² + V_0` on `[0, T]` with the Robin conditions `v' = ((k-1)/2) v` at both ends, and
`U (L_k u) = -(U u)'' + V_0 U u` almost everywhere. Here `dliou` is the derivative of `U u`. -/
theorem robin_conditions (k : ℝ) (X : Interval) (u u' : ℝ → ℝ) :
    (RecencyDom k X.a X.b u u' ↔
      RobinDom ((k - 1) / 2) X.len (liou k X.a u) (dliou k X.a u u')) ∧
      (RecencyDom k X.a X.b u u' → ∀ᵐ t ∂volume.restrict (Ioc 0 X.len),
        liou k X.a (recencyOp k u') t =
          -deriv (dliou k X.a u u') t + V0 k * liou k X.a u t) := by
  refine ⟨recencyDom_iff X.pos X.lt, fun h => (h.liou_op X.pos X.lt).mono fun t ht => ?_⟩
  rw [ht, schrod, shift, V0]; ring

/-- "The choice matters: with Neumann conditions on `v` in the variable `t` the lowest eigenvalue
would be `V_0`, not `0`." The eigenvalues of `-∂² + V_0` on `[0, T]` with `v'(0) = v'(T) = 0` are
the numbers `V_0 + n² π² / T²`, `n ≥ 0`. -/
theorem neumann_in_t (k : ℝ) {T : ℝ} (hT : 0 < T) :
    (∀ l : ℝ, (∃ v v', RobinDom 0 T v v' ∧ (∃ t ∈ Icc 0 T, v t ≠ 0) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), -deriv v' t + V0 k * v t = l * v t) ↔
        ∃ n : ℕ, l = V0 k + n ^ 2 * π ^ 2 / T ^ 2) ∧
      IsLeast (range fun n : ℕ => V0 k + n ^ 2 * π ^ 2 / T ^ 2) (V0 k) := by
  have e : ∀ n, eig (shift k) 0 T n = V0 k + n ^ 2 * π ^ 2 / T ^ 2 := fun n => by
    cases n with
    | zero => simp [eig, shift, V0]; ring
    | succ n => simp only [eig, freq, shift, V0]; ring
  refine ⟨fun l => ?_, ⟨⟨0, by simp⟩, ?_⟩⟩
  · simp only [← e]
    rw [← eigen_iff hT (shift k) 0 l]
    refine exists₂_congr fun v v' => and_congr_right fun _ => and_congr_right fun _ => ?_
    have h1 : ∀ t, schrod (shift k) v v' t = -deriv v' t + V0 k * v t := fun t => by
      rw [schrod, shift, V0]; ring
    simp only [h1]
  · rintro _ ⟨n, rfl⟩
    have : 0 ≤ (n : ℝ) ^ 2 * π ^ 2 / T ^ 2 := by positivity
    simp only
    linarith

end Substrate
