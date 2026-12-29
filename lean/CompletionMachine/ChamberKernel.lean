/-
"Ramanujan's Completion Machine", Definition 2.5 and Remark 2.6: absolute convergence and the rank
of the walls.

Let `K` be a kernel that depends only on the signs of the wall covectors, such as a product of
factors `1_{L_i > 0}` and `sgn L_i`, or the products of differences of signs in the indefinite theta
series of Section 11.5. If `∑ K(ℓ) q^{Q(ℓ)} e^{2πiB(ℓ,z)}` converges absolutely at one point, then
`K` vanishes on every chamber that has a vector with `Q < 0`, because `K` is constant on a cone
around such a vector. If moreover `K` is not zero on all chambers, then `0` is the only vector of a
negative definite subspace `U` on all walls, so the walls have rank `dim U` on `U`.

So for a convergent extension of an indefinite datum the condition on the rank says that the
dimension of `Ṽ₋` is that of `V₋` (`Datum.Extension.sameRank_iff_of_converges`). And a product of
signs alone does not give a convergent series on an indefinite lattice, nor does any extension of
it (`Datum.Extension.not_converges_of_signs`).
-/
import CompletionMachine.Extension
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace CompletionMachine

open Module Complex

variable {ι V W : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-! ### Kernels that are constant on the chambers -/

/-- The term `K(ℓ) q^{Q(ℓ)} e^{2πiB(ℓ,z)}` of the theta series with the kernel `K`. If `K` is the
wall kernel, then it is the term of the broken object. -/
noncomputable def Datum.termWith (D : Datum ι V) (K : V → ℂ) (τ : ℂ) (z : V × V) (x : V) : ℂ :=
  K x * cexp (2 * Real.pi * I * τ * D.quad x) *
    cexp (2 * Real.pi * I * (D.form x z.1 + D.form x z.2 * I))

/-- `K(x)` depends only on the signs of the `L_i(x)`. -/
def Datum.IsChamberKernel (D : Datum ι V) (K : V → ℂ) : Prop :=
  ∀ x y, (∀ i, SignType.sign (D.wall i x) = SignType.sign (D.wall i y)) → K x = K y

/-- For walls of the types `1/2`, `sgn` and `indef` the wall kernel at `x` does not vanish exactly
when `x` is off all walls, and on the positive side of the walls of type `1/2`. -/
def Datum.IsOff (D : Datum ι V) (x : V) : Prop :=
  ∀ i, D.wall i x ≠ 0 ∧ (D.deco i = .half → 0 < D.wall i x)

/-- The walls have no poles: their types are `1/2`, `sgn` and `indef`. -/
def Datum.NoPoles (D : Datum ι V) : Prop := ∀ i, D.deco i ≠ .lambert ∧ D.deco i ≠ .appell

lemma norm_wallFactor_le {δ : Decoration} (h : δ ≠ .lambert ∧ δ ≠ .appell) (z τ : ℂ) (x : ℝ) :
    ‖wallFactor z τ δ x‖ ≤ 1 := by
  have hs : ‖((SignType.sign x : ℝ) : ℂ)‖ ≤ 1 := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · simp [sign_neg hx]
    · simp [hx]
    · simp [sign_pos hx]
  cases δ with
  | lambert => exact absurd rfl h.1
  | appell => exact absurd rfl h.2
  | half => rw [wallFactor]; split_ifs <;> simp
  | sign => exact hs
  | indef => exact hs

lemma norm_wallFactor_eq {δ : Decoration} (h : δ ≠ .lambert ∧ δ ≠ .appell) (z τ : ℂ) {x : ℝ}
    (hx : x ≠ 0) (hx' : δ = .half → 0 < x) : ‖wallFactor z τ δ x‖ = 1 := by
  have hs : ‖((SignType.sign x : ℝ) : ℂ)‖ = 1 := by
    rcases lt_or_gt_of_ne hx with hx | hx
    · simp [sign_neg hx]
    · simp [sign_pos hx]
  cases δ with
  | lambert => exact absurd rfl h.1
  | appell => exact absurd rfl h.2
  | half => simp [wallFactor, hx' rfl]
  | sign => exact hs
  | indef => exact hs

lemma wallFactor_congr {δ : Decoration} (h : δ ≠ .lambert ∧ δ ≠ .appell) (z τ : ℂ) {x y : ℝ}
    (hxy : SignType.sign x = SignType.sign y) : wallFactor z τ δ x = wallFactor z τ δ y := by
  cases δ with
  | lambert => exact absurd rfl h.1
  | appell => exact absurd rfl h.2
  | half =>
    have h1 : 0 < x ↔ 0 < y := by rw [← sign_eq_one_iff, hxy, sign_eq_one_iff]
    simp only [wallFactor, h1]
  | sign => simp only [wallFactor, hxy]
  | indef => simp only [wallFactor, hxy]

/-- A wall kernel without poles is constant on the chambers. -/
lemma Datum.NoPoles.isChamberKernel {D : Datum ι V} (h : D.NoPoles) (τ : ℂ) :
    D.IsChamberKernel (D.kernel τ) := fun _ _ hxy =>
  Finset.prod_congr rfl fun i _ => wallFactor_congr (h i) _ _ (hxy i)

lemma Datum.IsOff.kernel_ne_zero {D : Datum ι V} (h : D.NoPoles) {x : V} (hx : D.IsOff x)
    (τ : ℂ) : D.kernel τ x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => norm_ne_zero_iff.1 (by
    rw [norm_wallFactor_eq (h i) _ _ (hx i).1 (hx i).2]; exact one_ne_zero)

omit [Fintype ι] in
/-- The kernel `∏_j (sgn L_{j,1} - sgn L_{j,2})` of **Definition 2.1**(iv) and of the indefinite
theta series in **Section 11.5**, with `r` pairs of walls, is constant on the chambers. -/
lemma Datum.isChamberKernel_pairs {r : Type*} [Fintype r] (D : Datum (r × Fin 2) V) :
    D.IsChamberKernel fun x => ∏ j, (((SignType.sign (D.wall (j, 0) x) : ℝ) : ℂ) -
      ((SignType.sign (D.wall (j, 1) x) : ℝ) : ℂ)) := fun x y hxy =>
  Finset.prod_congr rfl fun j _ => by rw [hxy (j, 0), hxy (j, 1)]

omit [Fintype ι] in
lemma Datum.norm_termWith (D : Datum ι V) (K : V → ℂ) (τ : ℂ) (z : V × V) (x : V) :
    ‖D.termWith K τ z x‖ = ‖K x‖ *
      Real.exp (-(2 * Real.pi) * (τ.im * D.quad x + D.form x z.2)) := by
  rw [Datum.termWith, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, mul_assoc,
    ← Real.exp_add]
  congr 2
  have h1 : (2 * (Real.pi : ℂ) * I * τ * (D.quad x : ℂ)).re =
      -(2 * Real.pi) * (τ.im * D.quad x) := by
    rw [show 2 * (Real.pi : ℂ) * I * τ * (D.quad x : ℂ) =
      ((2 * Real.pi * D.quad x : ℝ) : ℂ) * (τ * I) by push_cast; ring, re_ofReal_mul, mul_I_re]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I * ((D.form x z.1 : ℂ) + (D.form x z.2 : ℂ) * I)).re =
      -(2 * Real.pi) * D.form x z.2 := by
    rw [show 2 * (Real.pi : ℂ) * I * ((D.form x z.1 : ℂ) + (D.form x z.2 : ℂ) * I) =
      ((2 * Real.pi : ℝ) : ℂ) * (((D.form x z.1 : ℂ) + (D.form x z.2 : ℂ) * I) * I) by
        push_cast; ring, re_ofReal_mul, mul_I_re]
    simp
  rw [h1, h2]; ring

lemma Datum.norm_term (D : Datum ι V) (τ : ℂ) (z : V × V) (x : V) :
    ‖D.term τ z x‖ = ‖D.kernel τ x‖ *
      Real.exp (-(2 * Real.pi) * (τ.im * D.quad x + D.form x z.2)) :=
  D.norm_termWith (D.kernel τ) τ z x

omit [Fintype ι] in
/-- An open cone `{x : ε_i L_i(x) > 0, Q(x) < 0}` that is not empty contains a vector of `Λ`. -/
lemma Datum.exists_lat_mem_cone [Finite ι] (D : Datum ι V) {x : V} (hx : ∀ i, D.wall i x ≠ 0)
    (hq : D.form x x < 0) :
    ∃ y ∈ D.lat, (∀ i, 0 < D.wall i x * D.wall i y) ∧ D.form y y < 0 := by
  obtain ⟨n, b, hb⟩ := D.isLattice
  let φ : (Fin n → ℝ) →ₗ[ℝ] V := b.equivFun.symm.toLinearMap
  have hφ : ∀ c, φ c = ∑ j, c j • b j := fun c => b.equivFun_symm_apply c
  have hcont : ∀ f : V →ₗ[ℝ] ℝ, Continuous fun c => f (φ c) := fun f =>
    (f ∘ₗ φ).continuous_of_finiteDimensional
  have hform : Continuous fun c => D.form (φ c) (φ c) := by
    have h1 : ∀ c y, D.form (φ c) y = ∑ j, c j * D.form (b j) y := fun c y => by
      rw [hφ c]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have h : (fun c => D.form (φ c) (φ c)) = fun c => ∑ j, c j * D.form (b j) (φ c) :=
      funext fun c => h1 c (φ c)
    rw [h]
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul (hcont _)
  let U : Set (Fin n → ℝ) := (⋂ i, {c | 0 < D.wall i x * D.wall i (φ c)}) ∩
    {c | D.form (φ c) (φ c) < 0}
  have hopen : IsOpen U :=
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((hcont _).const_mul _)).inter
      (isOpen_lt hform continuous_const)
  have hne : U.Nonempty := by
    refine ⟨b.equivFun x, Set.mem_iInter.2 fun i => ?_, ?_⟩
    · change 0 < D.wall i x * D.wall i (b.equivFun.symm (b.equivFun x))
      rw [LinearEquiv.symm_apply_apply]
      exact mul_self_pos.2 (hx i)
    · change D.form (b.equivFun.symm (b.equivFun x)) (b.equivFun.symm (b.equivFun x)) < 0
      rw [LinearEquiv.symm_apply_apply]
      exact hq
  obtain ⟨r, hr⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    hopen hne
  let N : ℕ := ∏ j, (r j).den
  have hN : 0 < N := Finset.prod_pos fun j _ => (r j).den_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨(N : ℝ) • φ (Pi.map (fun _ => Rat.cast) r), ?_, fun i => ?_, ?_⟩
  · rw [hφ, Finset.smul_sum, hb]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h1 : ∃ m : ℤ, (N : ℝ) * (r j : ℝ) = m := by
      obtain ⟨k, hk⟩ : (r j).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      refine ⟨k * (r j).num, ?_⟩
      have h2 : ((r j).den : ℝ) * (r j : ℝ) = (r j).num := by
        exact_mod_cast Rat.den_mul_eq_num (r j)
      rw [hk]; push_cast
      rw [← h2]; ring
    obtain ⟨m, hm⟩ := h1
    rw [smul_smul, Pi.map_apply, hm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [map_smul, smul_eq_mul, mul_left_comm]
    exact mul_pos hN' (Set.mem_iInter.1 hr.1 i)
  · rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hN' (mul_neg_of_pos_of_neg hN' hr.2)

omit [Fintype ι] in
/-- Let the kernel `K` be constant on the chambers and not zero at a vector `x` off all walls with
`Q(x) < 0`. Then the theta series with the kernel `K` does not converge absolutely at any point, on
any coset: near the ray of `x` the terms grow. -/
theorem Datum.not_summable_of_neg [Finite ι] (D : Datum ι V) {K : V → ℂ}
    (hK : D.IsChamberKernel K) {x : V} (hx : ∀ i, D.wall i x ≠ 0) (hKx : K x ≠ 0)
    (hq : D.form x x < 0) (μ : V) {τ : ℂ} (hτ : 0 < τ.im) (z : V × V) :
    ¬ Summable fun y : D.lat => ‖D.termWith K τ z (y + μ)‖ := by
  intro hc
  obtain ⟨y, hy, hysgn, hyq⟩ := D.exists_lat_mem_cone hx hq
  have hy0 : y ≠ 0 := by rintro rfl; simp at hyq
  let f : ℕ → D.lat := fun n => ⟨(n : ℤ) • y, D.lat.smul_mem _ hy⟩
  have hf : Function.Injective f := by
    intro m n hmn
    have h1 : ((m : ℤ) : ℝ) • y = ((n : ℤ) : ℝ) • y := by
      have := congrArg Subtype.val hmn
      simpa only [f, ← Int.cast_smul_eq_zsmul ℝ] using this
    have h2 := smul_left_injective ℝ hy0 h1
    exact_mod_cast h2
  have hlim := (hc.comp_injective hf).tendsto_atTop_zero
  -- the kernel is constant for large `n`
  have hker : ∀ᶠ n : ℕ in Filter.atTop, K ((f n : V) + μ) = K x := by
    have h1 : ∀ i, ∀ᶠ n : ℕ in Filter.atTop,
        0 < D.wall i x * D.wall i ((f n : V) + μ) := fun i => by
      have h2 : ∀ n : ℕ, D.wall i x * D.wall i ((f n : V) + μ) =
          (n : ℝ) * (D.wall i x * D.wall i y) + D.wall i x * D.wall i μ := fun n => by
        simp only [f, map_add, map_zsmul, zsmul_eq_mul]; push_cast; ring
      simp only [h2]
      exact (Filter.tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const (hysgn i))).eventually_gt_atTop 0
    filter_upwards [Filter.eventually_all.2 h1] with n hn
    refine hK _ _ fun i => ?_
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hn i) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [sign_pos h2, sign_pos h3]
    · rw [sign_neg h2, sign_neg h3]
  -- the exponent tends to infinity
  have hexp : Filter.Tendsto (fun n : ℕ => -(2 * Real.pi) *
      (τ.im * D.quad ((f n : V) + μ) + D.form ((f n : V) + μ) z.2)) Filter.atTop Filter.atTop := by
    let A : ℝ := -(2 * Real.pi) * (τ.im * (D.form y y / 2))
    let B : ℝ := -(2 * Real.pi) * (τ.im * D.form y μ + D.form y z.2)
    let C : ℝ := -(2 * Real.pi) * (τ.im * D.quad μ + D.form μ z.2)
    have hA : 0 < A := by
      have h1 : τ.im * (D.form y y / 2) < 0 := mul_neg_of_pos_of_neg hτ (by linarith)
      exact mul_pos_of_neg_of_neg (by linarith [Real.pi_pos]) h1
    have h1 : ∀ n : ℕ, -(2 * Real.pi) *
        (τ.im * D.quad ((f n : V) + μ) + D.form ((f n : V) + μ) z.2) =
        (n : ℝ) * ((n : ℝ) * A + B) + C := fun n => by
      simp only [A, B, C, f, Datum.quad, map_add, map_zsmul, LinearMap.add_apply,
        LinearMap.smul_apply, zsmul_eq_mul, D.form_symm μ y]
      push_cast; ring
    simp only [h1]
    exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (Filter.tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const hA)))
  have hinf := (Real.tendsto_exp_atTop.comp hexp).const_mul_atTop (norm_pos_iff.2 hKx)
  have h1 : (fun n : ℕ => ‖D.termWith K τ z ((f n : V) + μ)‖) =ᶠ[Filter.atTop] fun n =>
      ‖K x‖ * Real.exp (-(2 * Real.pi) *
        (τ.im * D.quad ((f n : V) + μ) + D.form ((f n : V) + μ) z.2)) := by
    filter_upwards [hker] with n hn
    rw [Datum.norm_termWith, hn]
  exact not_tendsto_nhds_of_tendsto_atTop (hinf.congr' h1.symm) 0 hlim

omit [Fintype ι] in
lemma Datum.eventually_neg (D : Datum ι V) {u : V} (hu : D.form u u < 0) (x : V) :
    ∀ᶠ ε in nhds (0 : ℝ), D.form (u + ε • x) (u + ε • x) < 0 := by
  have hcont : Continuous fun ε : ℝ => D.form (u + ε • x) (u + ε • x) := by
    have h : (fun ε : ℝ => D.form (u + ε • x) (u + ε • x)) = fun ε =>
        D.form u u + 2 * ε * D.form u x + ε ^ 2 * D.form x x := by
      funext ε
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        D.form_symm x u]
      ring
    rw [h]; fun_prop
  exact (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hu)

omit [Fintype ι] in
/-- An addition to **Remark 2.6**, convergence fixes the rank of the walls on negative subspaces.
Let the kernel `K` be constant on the chambers and not zero at some vector off all walls. If the
theta series with the kernel `K` converges absolutely at one point `(τ, z)`, then the only vector on
all walls in a negative definite subspace `U` is `0`. So the walls have rank `dim U` on `U`. -/
theorem Datum.eq_zero_of_summable [Finite ι] (D : Datum ι V) {K : V → ℂ}
    (hK : D.IsChamberKernel K) {x₀ : V} (h₀ : ∀ i, D.wall i x₀ ≠ 0) (hK₀ : K x₀ ≠ 0) {μ : V}
    {τ : ℂ} (hτ : 0 < τ.im) {z : V × V}
    (hc : Summable fun x : D.lat => ‖D.termWith K τ z (x + μ)‖) {U : Submodule ℝ V}
    (hU : D.IsNegOn U) {u : V} (hu : u ∈ U) (hw : ∀ i, D.wall i u = 0) : u = 0 := by
  by_contra hne
  obtain ⟨ε, hεq, hε⟩ := ((D.eventually_neg (hU u hu hne) x₀).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hε' : 0 < ε := hε
  have hwx : ∀ i, D.wall i (u + ε • x₀) = ε * D.wall i x₀ := fun i => by
    rw [map_add, hw i, zero_add, map_smul, smul_eq_mul]
  refine D.not_summable_of_neg hK (x := u + ε • x₀)
    (fun i => by rw [hwx]; exact mul_ne_zero hε'.ne' (h₀ i)) ?_ hεq μ hτ z hc
  rwa [hK _ x₀ fun i => by rw [hwx, sign_mul, sign_pos hε', one_mul]]

/-- An addition to **Remark 2.6**, the same for walls of the types `1/2`, `sgn` and `indef` with a
wall kernel that is not zero at some vector. If the broken object converges absolutely at one point
`(τ, z)`, then the only vector on all walls in a negative definite subspace `U` is `0`. -/
theorem Datum.eq_zero_of_converges (D : Datum ι V) (hD : D.NoPoles) {x₀ : V} (h₀ : D.IsOff x₀)
    {μ : V} {τ : ℂ} (hτ : 0 < τ.im) {z : V × V} (hc : D.Converges μ τ z) {U : Submodule ℝ V}
    (hU : D.IsNegOn U) {u : V} (hu : u ∈ U) (hw : ∀ i, D.wall i u = 0) : u = 0 :=
  D.eq_zero_of_summable (hD.isChamberKernel τ) (fun i => (h₀ i).1) (h₀.kernel_ne_zero hD τ) hτ hc hU
    hu hw

/-- An addition to **Remark 2.6**: if the theta series with a kernel `K` as above converges
absolutely at one point and `V₋` is negative definite, then `d_eff = dim V₋`. For the kernels `∏_j
(sgn L_{j,1} - sgn L_{j,2})` with `r` pairs of walls and `dim V₋ = r` this is the value `d_eff = r`
in the table of **Remark 12.2**. -/
theorem Datum.deff_eq_of_summable (D : Datum ι V) {K : V → ℂ} (hK : D.IsChamberKernel K) {x₀ : V}
    (h₀ : ∀ i, D.wall i x₀ ≠ 0) (hK₀ : K x₀ ≠ 0) {μ : V} {τ : ℂ} (hτ : 0 < τ.im) {z : V × V}
    (hc : Summable fun x : D.lat => ‖D.termWith K τ z (x + μ)‖) (hneg : D.IsNegOn D.neg) :
    D.wallData.deff = finrank ℝ D.neg :=
  D.deff_eq_finrank_neg fun _ hu hw => D.eq_zero_of_summable hK h₀ hK₀ hτ hc hneg hu hw

/-- An addition to **Remark 2.6**: let the walls be of the types `1/2`, `sgn` and `indef`, let the
wall kernel be nonzero at some vector, and let `V₋` be negative definite. If the broken object
converges absolutely at one point, then `d_eff = dim V₋`. -/
theorem Datum.deff_eq_of_converges (D : Datum ι V) (hD : D.NoPoles) {x₀ : V} (h₀ : D.IsOff x₀)
    {μ : V} {τ : ℂ} (hτ : 0 < τ.im) {z : V × V} (hc : D.Converges μ τ z)
    (hneg : D.IsNegOn D.neg) : D.wallData.deff = finrank ℝ D.neg :=
  D.deff_eq_finrank_neg fun _ hu hw => D.eq_zero_of_converges hD h₀ hτ hc hneg hu hw

/-- An addition to **Remark 2.6**, new negative directions: under the same assumptions on the
extension, the condition fails if `Ṽ₋` is negative definite and has a larger dimension than `V₋`.
For an indefinite datum with maximal negative subspaces this excludes every extension by new
negative directions, for example by a hyperbolic plane. -/
theorem Datum.Extension.not_sameRank_of_converges {D : Datum ι V} {E : Datum ι W}
    (X : D.Extension E) (hE : E.NoPoles) {x₀ : W} (h₀ : E.IsOff x₀) {μ : W} {τ : ℂ}
    (hτ : 0 < τ.im) {z : W × W} (hc : E.Converges μ τ z) (hneg : E.IsNegOn E.neg)
    (hdim : finrank ℝ D.neg < finrank ℝ E.neg) : ¬ X.SameRank := fun h => by
  have h1 := E.deff_eq_of_converges hE h₀ hτ hc hneg
  have h2 := X.sameRank_iff.1 h
  have h3 := D.deff_le_finrank_neg
  omega

/-- An addition to **Remark 2.6** for indefinite data. Let the walls of the extension be of the
types `1/2`, `sgn` and `indef`, let the wall kernel of the datum be nonzero at some vector, let `V₋`
and `Ṽ₋` be negative definite, and let the broken object of the extension converge absolutely at one
point. Then the condition on the rank says that `dim Ṽ₋ = dim V₋`. For maximal negative subspaces
this means that the auxiliary directions are positive. -/
theorem Datum.Extension.sameRank_iff_of_converges {D : Datum ι V} {E : Datum ι W}
    (X : D.Extension E) (hE : E.NoPoles) {x₀ : V} (h₀ : D.IsOff x₀) {μ : V} {τ : ℂ}
    (hτ : 0 < τ.im) {w : W × W} (hc : E.Converges (X.incl μ) τ w) (hD : D.IsNegOn D.neg)
    (hneg : E.IsNegOn E.neg) : X.SameRank ↔ finrank ℝ E.neg = finrank ℝ D.neg := by
  have h₀' : E.IsOff (X.incl x₀) := fun i => by rw [X.wall_incl, X.deco_eq]; exact h₀ i
  have hD' : D.NoPoles := fun i => by rw [← X.deco_eq]; exact hE i
  obtain ⟨z, -, hz⟩ := X.converges_of_converges hc
  rw [X.sameRank_iff, E.deff_eq_of_converges hE h₀' hτ hc hneg,
    D.deff_eq_of_converges hD' h₀ hτ hz hD]

/-! ### Products of signs -/

/-- A datum whose walls all have the type `sgn` or `indef`, with the wall kernel `∏_i sgn L_i`,
whose walls are not zero, and whose form takes a negative value: the broken object does not converge
absolutely at any point, on any coset. So the kernels of convergent indefinite theta series are not
products of signs; they are products of differences of signs, as in **Definition 2.1**(iv). -/
theorem Datum.not_converges_of_signs (D : Datum ι V)
    (hD : ∀ i, D.deco i = .sign ∨ D.deco i = .indef) (hw : ∀ i, D.wall i ≠ 0) {u : V}
    (hu : D.form u u < 0) (μ : V) {τ : ℂ} (hτ : 0 < τ.im) (z : V × V) :
    ¬ D.Converges μ τ z := by
  have hD' : D.NoPoles := fun i => by rcases hD i with h | h <;> simp [h]
  obtain ⟨x₀, hx₀⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists D.wall fun i => by
    by_contra hcon
    push Not at hcon
    exact hw i (LinearMap.ext hcon)
  -- a vector near `u` that is off all walls
  have h1 : ∀ i, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), D.wall i (u + ε • x₀) ≠ 0 := fun i => by
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases h0 : D.wall i u = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [h0, zero_add]
      exact mul_ne_zero (ne_of_gt hε) (hx₀ i)
    · have hcont : Continuous fun ε : ℝ => D.wall i u + ε * D.wall i x₀ := by fun_prop
      exact nhdsWithin_le_nhds ((isOpen_ne_fun hcont continuous_const).mem_nhds (by simpa using h0))
  obtain ⟨ε, hεq, hε⟩ := ((D.eventually_neg hu x₀).filter_mono nhdsWithin_le_nhds |>.and
    (Filter.eventually_all.2 h1)).exists
  have hoff : D.IsOff (u + ε • x₀) := fun i =>
    ⟨hε i, fun h => by rcases hD i with h' | h' <;> rw [h'] at h <;> cases h⟩
  exact D.not_summable_of_neg (hD'.isChamberKernel τ) hε (hoff.kernel_ne_zero hD' τ) hεq μ hτ z

/-- **Definition 2.5** does not help in this case: for a datum as in `Datum.not_converges_of_signs`
the broken object of every extension diverges at every point, on every coset. -/
theorem Datum.Extension.not_converges_of_signs {D : Datum ι V} {E : Datum ι W} (X : D.Extension E)
    (hD : ∀ i, D.deco i = .sign ∨ D.deco i = .indef) (hw : ∀ i, D.wall i ≠ 0) {u : V}
    (hu : D.form u u < 0) (μ : W) {τ : ℂ} (hτ : 0 < τ.im) (w : W × W) : ¬ E.Converges μ τ w :=
  E.not_converges_of_signs (by rw [X.deco_eq]; exact hD)
    (fun i h => hw i (LinearMap.ext fun v => by rw [← X.wall_incl i v, h]; rfl))
    (u := X.incl u) (by rw [X.form_incl]; exact hu) μ hτ w

end CompletionMachine
