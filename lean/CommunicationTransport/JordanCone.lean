/-
"Beyond the Communication Map", Theorem 4.1 for a general Euclidean Jordan algebra `J`: the closed
cone of the squares, its interior, the square root, and parts (a), (b), (c) and the ridge of (d).

By the spectral theorem of `JordanSpectral.lean`, `x` is a square exactly when its eigenvalues are
nonnegative, and exactly when `L_x` is positive semidefinite for the trace form. That `P(a)` maps
the open cone into itself for `a` in the open cone is proved along the segment from `a² = P(a)e` to
`P(a)K`: `P(x)` is invertible at every point `x` of it, so `x` cannot reach the boundary of the
cone.
-/
import CommunicationTransport.JordanSpectral
import CommunicationTransport.PeirceFrame
import Mathlib.Topology.Order.IntermediateValue

namespace CommunicationTransport

open Finset

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J]

/-! ### The cones -/

/-- The closed cone `Ω̄`: the set of squares. -/
def Jordan.closedCone (J : Type*) [NonAssocCommRing J] : Set J := {x | ∃ y, x = y * y}

/-- The open cone `Ω`: the elements `x` with `x - εe` in the closed cone for some `ε > 0`. It is the
interior of the closed cone, see `openCone_eq_interior`. -/
def Jordan.openCone (J : Type*) [NonAssocCommRing J] [Module ℝ J] : Set J :=
  {x | ∃ ε : ℝ, 0 < ε ∧ x - ε • 1 ∈ closedCone J}

variable [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J] {tr : J →ₗ[ℝ] ℝ}

omit [IsScalarTower ℝ J J] in
/-- `L_E` is positive semidefinite for an idempotent `E`, whose Peirce eigenvalues are
`0`, `1/2`, `1`. -/
lemma Jordan.idem_form_nonneg (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {E : J} (hE : E * E = E) (z : J) :
    0 ≤ tr (E * z * z) := by
  have hn : ∀ x : J, 0 ≤ tr (x * x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have hs : ∀ x y : J, tr (E * x * y) = tr (x * (E * y)) := fun x y => by rw [mul_comm E x, htr]
  have h1 := congrArg (fun y => tr (z * y)) (idem_cubic hE z)
  have h2 := congrArg (fun y => tr (z * y)) (idem_cubic hE (E * z))
  simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul] at h1 h2
  have h3 := hn (E * z)
  have h4 := hn (E * z - E * (E * z))
  simp only [mul_sub, sub_mul, map_sub, hs] at h3 h4 ⊢
  linarith

variable [FiniteDimensional ℝ J]

omit [IsCommJordan J] in
/-- The form of `L_{f(x)}` in the spectral decomposition of `x`. -/
lemma Jordan.tr_fc (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) (f : ℝ → ℝ) (z : J) :
    tr (fc x f * z * z) = ∑ γ ∈ specSet x, f γ * tr (specIdem x γ * z * z) := by
  rw [fc_eq_sum htr hpos]
  simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

omit [IsCommJordan J] in
lemma Jordan.fc_congr' (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) {f g : ℝ → ℝ}
    (h : ∀ γ ∈ specSet x, f γ = g γ) : fc x f = fc x g := by
  rw [fc_eq_sum htr hpos, fc_eq_sum htr hpos]
  exact sum_congr rfl fun γ hγ => by rw [h γ hγ]

lemma Jordan.fc_mem_closedCone (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) {f : ℝ → ℝ} (h : ∀ γ ∈ specSet x, 0 ≤ f γ) :
    fc x f ∈ closedCone J := by
  refine ⟨fc x fun γ => √(f γ), ?_⟩
  rw [fc_mul htr hpos]
  exact fc_congr' htr hpos x fun γ hγ => (Real.mul_self_sqrt (h γ hγ)).symm

/-- A square has a positive semidefinite multiplication operator, and conversely. -/
theorem Jordan.mem_closedCone_iff (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} :
    x ∈ closedCone J ↔ ∀ z, 0 ≤ tr (x * z * z) := by
  constructor
  · rintro ⟨y, rfl⟩ z
    have h : y * y = fc y fun γ => γ * γ := by
      rw [← fc_mul htr hpos y (fun γ => γ) (fun γ => γ), fc_id htr hpos]
    rw [h, tr_fc htr hpos]
    exact sum_nonneg fun γ _ => mul_nonneg (mul_self_nonneg γ)
      (idem_form_nonneg htr hpos ((spectral_theorem htr hpos y).2.2.1 γ) z)
  · intro h
    rw [← fc_id htr hpos x]
    refine fc_mem_closedCone htr hpos x fun γ hγ => ?_
    have h1 := h (specIdem x γ)
    rw [mul_specIdem htr hpos, smul_mul_assoc, map_smul, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_left h1 (hpos _ (specIdem_ne_zero hγ))

/-- The closed cone in terms of the eigenvalues. -/
theorem Jordan.mem_closedCone_iff_spec (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} :
    x ∈ closedCone J ↔ ∀ γ ∈ specSet x, 0 ≤ γ := by
  constructor
  · intro h γ hγ
    have h1 := (mem_closedCone_iff htr hpos).1 h (specIdem x γ)
    rw [mul_specIdem htr hpos, smul_mul_assoc, map_smul, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_left h1 (hpos _ (specIdem_ne_zero hγ))
  · intro h
    rw [← fc_id htr hpos x]
    exact fc_mem_closedCone htr hpos x h

lemma Jordan.fc_mem_openCone (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) {f : ℝ → ℝ} (h : ∀ γ ∈ specSet x, 0 < f γ) :
    fc x f ∈ openCone J := by
  obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ γ ∈ specSet x, ε ≤ f γ := by
    by_cases hne : (specSet x).Nonempty
    · obtain ⟨γ₀, h0, hmin⟩ := exists_min_image _ f hne
      exact ⟨f γ₀, h γ₀ h0, hmin⟩
    · exact ⟨1, one_pos, fun γ hγ => (hne ⟨γ, hγ⟩).elim⟩
  refine ⟨ε, hε, ?_⟩
  have h1 : fc x f - ε • 1 = fc x fun γ => f γ - ε := by
    rw [fc_eq_sum htr hpos x f, fc_eq_sum htr hpos x, ← (spectral_theorem htr hpos x).2.1, smul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun γ _ => (sub_smul _ _ _).symm
  rw [h1]
  exact fc_mem_closedCone htr hpos x fun γ hγ => sub_nonneg.2 (hle γ hγ)

/-- `x` is in the open cone exactly when `L_x` is positive definite. -/
theorem Jordan.mem_openCone_iff (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} :
    x ∈ openCone J ↔ ∀ z, z ≠ 0 → 0 < tr (x * z * z) := by
  constructor
  · rintro ⟨ε, hε, h⟩ z hz
    have h1 := (mem_closedCone_iff htr hpos).1 h z
    rw [sub_mul, sub_mul, map_sub, smul_mul_assoc, one_mul, smul_mul_assoc, map_smul,
      smul_eq_mul] at h1
    linarith [mul_pos hε (hpos z hz)]
  · intro h
    rw [← fc_id htr hpos x]
    refine fc_mem_openCone htr hpos x fun γ hγ => ?_
    have h1 := h (specIdem x γ) (specIdem_ne_zero hγ)
    rw [mul_specIdem htr hpos, smul_mul_assoc, map_smul, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 (hpos _ (specIdem_ne_zero hγ)).le

/-- The open cone in terms of the eigenvalues. -/
theorem Jordan.mem_openCone_iff_spec (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} :
    x ∈ openCone J ↔ ∀ γ ∈ specSet x, 0 < γ := by
  constructor
  · intro h γ hγ
    have h1 := (mem_openCone_iff htr hpos).1 h (specIdem x γ) (specIdem_ne_zero hγ)
    rw [mul_specIdem htr hpos, smul_mul_assoc, map_smul, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 (hpos _ (specIdem_ne_zero hγ)).le
  · intro h
    rw [← fc_id htr hpos x]
    exact fc_mem_openCone htr hpos x h

lemma Jordan.openCone_subset (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} (h : x ∈ openCone J) : x ∈ closedCone J :=
  (mem_closedCone_iff_spec htr hpos).2 fun γ hγ => ((mem_openCone_iff_spec htr hpos).1 h γ hγ).le

lemma Jordan.closedCone_add (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x y : J} (hx : x ∈ closedCone J)
    (hy : y ∈ closedCone J) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s • x + t • y ∈ closedCone J := by
  refine (mem_closedCone_iff htr hpos).2 fun z => ?_
  simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  exact add_nonneg (mul_nonneg hs ((mem_closedCone_iff htr hpos).1 hx z))
    (mul_nonneg ht ((mem_closedCone_iff htr hpos).1 hy z))

omit [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
  [FiniteDimensional ℝ J] in
lemma Jordan.one_mem_closedCone : (1 : J) ∈ closedCone J := ⟨1, (one_mul 1).symm⟩

/-- `x + Me` is in the closed cone for some `M > 0`. -/
lemma Jordan.exists_add_mem (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) : ∃ M : ℝ, 0 < M ∧ x + M • 1 ∈ closedCone J := by
  set M := 1 + ∑ γ ∈ specSet x, |γ| with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M, hM0, ?_⟩
  have h1 : x + M • 1 = fc x fun γ => γ + M := by
    obtain ⟨e1, e2, -⟩ := spectral_theorem htr hpos x
    rw [fc_eq_sum htr hpos, sum_congr rfl fun γ _ => add_smul γ M (specIdem x γ), sum_add_distrib,
      ← smul_sum, e1, e2]
  rw [h1]
  refine fc_mem_closedCone htr hpos x fun γ hγ => ?_
  have h2 := single_le_sum (f := fun γ : ℝ => |γ|) (fun γ _ => abs_nonneg γ) hγ
  have h3 := neg_abs_le γ
  linarith

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J] [FiniteDimensional ℝ J] in
/-- Adding a ridge to an element of the closed cone gives an element of the open cone. -/
lemma Jordan.ridge_mem_openCone {x : J} (hx : x ∈ closedCone J) {ρ : ℝ} (hρ : 0 < ρ) :
    x + ρ • 1 ∈ openCone J := ⟨ρ, hρ, by rwa [add_sub_cancel_right]⟩

/-- The open cone is the interior of the set of squares, as in the paper, for the topology of `J` as
a finite-dimensional real vector space. -/
theorem Jordan.openCone_eq_interior [TopologicalSpace J] [IsTopologicalAddGroup J]
    [ContinuousSMul ℝ J] [T2Space J] (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) : openCone J = interior (closedCone J) := by
  ext x
  rw [mem_interior_iff_mem_nhds]
  constructor
  · rintro ⟨ε, hε, h⟩
    -- near `x` the difference `y - x` is small in a basis `b`, and `±b_i + M_i e` is in the cone
    let b := Module.finBasis ℝ J
    choose M hM0 hM using fun i => exists_add_mem htr hpos (b i)
    choose N hN0 hN using fun i => exists_add_mem htr hpos (-b i)
    have hcont : Continuous fun y : J => ∑ i, |b.repr (y - x) i| * (M i + N i) := by
      refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
      have h1 : Continuous ((LinearMap.proj i).comp b.equivFun.toLinearMap : J →ₗ[ℝ] ℝ) :=
        LinearMap.continuous_of_finiteDimensional _
      exact (h1.comp (continuous_id.sub continuous_const)).abs
    have h0 : ∑ i, |b.repr (x - x) i| * (M i + N i) < ε := by simpa using hε
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h0] with y hy
    refine (mem_closedCone_iff htr hpos).2 fun z => ?_
    have hz : 0 ≤ tr (z * z) := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · exact (hpos z hz0).le
    have e1 := (mem_closedCone_iff htr hpos).1 h z
    have e2 : ∀ i, -(|b.repr (y - x) i| * (M i + N i) * tr (z * z)) ≤
        b.repr (y - x) i * tr (b i * z * z) := by
      intro i
      have h1 := (mem_closedCone_iff htr hpos).1 (hM i) z
      have h2 := (mem_closedCone_iff htr hpos).1 (hN i) z
      simp only [add_mul, neg_mul, smul_mul_assoc, one_mul, map_add, map_neg, map_smul,
        smul_eq_mul] at h1 h2
      set c := b.repr (y - x) i
      have h3 : |tr (b i * z * z)| ≤ (M i + N i) * tr (z * z) := by
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg (hM0 i).le hz, mul_nonneg (hN0 i).le hz]
      have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
      rw [← abs_mul] at h4
      linarith [neg_abs_le (c * tr (b i * z * z))]
    have e3 : tr ((y - x) * z * z) = ∑ i, b.repr (y - x) i * tr (b i * z * z) := by
      conv_lhs => rw [← b.sum_repr (y - x)]
      simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    have e4 := sum_le_sum fun i (_ : i ∈ univ) => e2 i
    rw [← e3, sum_neg_distrib, ← sum_mul] at e4
    have e5 := mul_le_mul_of_nonneg_right hy.le hz
    have e6 : tr ((y - x) * z * z) = tr (y * z * z) - tr (x * z * z) := by
      rw [sub_mul, sub_mul, map_sub]
    simp only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul] at e1
    linarith
  · intro h
    have h1 : Continuous fun ε : ℝ => x - ε • (1 : J) := by fun_prop
    have h2 : ∀ᶠ ε : ℝ in nhds 0, x - ε • (1 : J) ∈ closedCone J :=
      h1.continuousAt.eventually_mem (by simpa using h)
    obtain ⟨ε, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨ε, h4, h3⟩

/-! ### The square root -/

/-- The square root `x^{1/2}` of an element of the closed cone. -/
noncomputable def Jordan.jroot (x : J) : J := fc x Real.sqrt

/-- The inverse square root `x^{-1/2}` of an element of the open cone. -/
noncomputable def Jordan.jrootInv (x : J) : J := fc x fun γ => (√γ)⁻¹

/-- `x^{1/2}` is the only element of the closed cone with the square `x`. -/
theorem Jordan.jroot_spec (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} (hx : x ∈ closedCone J) :
    jroot x ∈ closedCone J ∧ jroot x * jroot x = x ∧
      ∀ y ∈ closedCone J, y * y = x → y = jroot x := by
  have h0 := (mem_closedCone_iff_spec htr hpos).1 hx
  refine ⟨fc_mem_closedCone htr hpos x fun γ _ => Real.sqrt_nonneg γ, ?_, fun y hy hyx => ?_⟩
  · conv_rhs => rw [← fc_id htr hpos x]
    rw [jroot, fc_mul htr hpos]
    exact fc_congr' htr hpos x fun γ hγ => Real.mul_self_sqrt (h0 γ hγ)
  · obtain ⟨e1, e2, e3, e4, -⟩ := spectral_theorem htr hpos y
    have h1 : y * y = ∑ γ ∈ specSet y, (γ * γ) • specIdem y γ := by
      rw [← fc_eq_sum htr hpos y fun γ => γ * γ, ← fc_mul htr hpos y (fun γ => γ) fun γ => γ,
        fc_id htr hpos]
    rw [jroot, ← hyx, h1, fc_of_system e2 (fun γ _ => e3 γ) (fun γ _ δ _ h => e4 γ δ h)]
    conv_lhs => rw [← e1]
    refine sum_congr rfl fun γ hγ => ?_
    rw [Real.sqrt_mul_self ((mem_closedCone_iff_spec htr hpos).1 hy γ hγ)]

lemma Jordan.jroot_mem_openCone (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} (hx : x ∈ openCone J) : jroot x ∈ openCone J :=
  fc_mem_openCone htr hpos x fun γ hγ =>
    Real.sqrt_pos.2 ((mem_openCone_iff_spec htr hpos).1 hx γ hγ)

/-- `P(f(x)) P(g(x)) = 1` if `fg = 1` on the eigenvalues of `x`. -/
lemma Jordan.P_fc_mul (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) {f g : ℝ → ℝ}
    (h : ∀ γ ∈ specSet x, f γ * g γ = 1) : P (fc x f) * P (fc x g) = 1 := by
  set u := fc x f
  set v := fc x g
  have h1 : u * v = 1 := by
    rw [fc_mul htr hpos, ← fc_one htr hpos x]
    exact fc_congr' htr hpos x h
  have h2 : u * u * v = u := by
    rw [fc_mul htr hpos, fc_mul htr hpos]
    exact fc_congr' htr hpos x fun γ hγ => by rw [mul_assoc, h γ hγ, mul_one]
  have h3 : v * v * (u * u) = 1 := by
    rw [fc_mul htr hpos, fc_mul htr hpos, fc_mul htr hpos, ← fc_one htr hpos x]
    exact fc_congr' htr hpos x fun γ hγ => by linear_combination (f γ * g γ + 1) * h γ hγ
  have h4 : P u v = u := by rw [P_apply, h1, mul_one, h2]; module
  have h5 : P v (u * u) = 1 := by
    rw [P_apply, mul_comm v (u * u), h2, mul_comm v u, h1, h3]; module
  have h6 : P v * (P u * P u) * P v = 1 := by
    rw [← P_one (J := J), ← h5, fundamental_formula, ← P_apply_one u, fundamental_formula, P_one,
      mul_one]
  have h7 : P u * (P v * P v * P u) = 1 := mul_eq_one_comm.1 (by
    have := mul_eq_one_comm.1 h6
    simpa only [mul_assoc] using this)
  have h8 : P u = P u * P v * P u := by conv_lhs => rw [← h4, fundamental_formula]
  calc P u * P v = P u * P v * (P u * (P v * P v * P u)) := by rw [h7, mul_one]
    _ = P u * P v * P u * (P v * P v * P u) := by simp only [mul_assoc]
    _ = 1 := by rw [← h8, h7]

/-- `P(S^{-1/2}) = P(S^{1/2})⁻¹` for `S` in the open cone. -/
lemma Jordan.P_jrootInv (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} (hx : x ∈ openCone J) :
    P (jrootInv x) * P (jroot x) = 1 :=
  P_fc_mul htr hpos x fun γ hγ =>
    inv_mul_cancel₀ (Real.sqrt_pos.2 ((mem_openCone_iff_spec htr hpos).1 hx γ hγ)).ne'

/-- `P(a)` is invertible for `a` in the open cone. -/
lemma Jordan.isUnit_P (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {a : J} (ha : a ∈ openCone J) : IsUnit (P a) := by
  have h : P a * P (fc a fun γ => γ⁻¹) = 1 := by
    nth_rw 1 [← fc_id htr hpos a]
    exact P_fc_mul htr hpos a fun γ hγ =>
      mul_inv_cancel₀ ((mem_openCone_iff_spec htr hpos).1 ha γ hγ).ne'
  exact IsUnit.of_mul_eq_one _ h

/-- A point of the closed cone with invertible `P(x)` is in the open cone. -/
lemma Jordan.mem_openCone_of_isUnit (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {x : J} (hx : x ∈ closedCone J) (hu : IsUnit (P x)) :
    x ∈ openCone J := by
  refine (mem_openCone_iff_spec htr hpos).2 fun γ hγ => ?_
  refine lt_of_le_of_ne ((mem_closedCone_iff_spec htr hpos).1 hx γ hγ) fun h0 => ?_
  refine specIdem_ne_zero hγ ?_
  have h1 : x * specIdem x γ = 0 := by rw [mul_specIdem htr hpos, ← h0, zero_smul]
  have h2 : x * x * specIdem x γ = 0 := by
    have h3 : x * x = fc x fun t => t * t := by
      rw [← fc_mul htr hpos x (fun t => t) fun t => t, fc_id htr hpos]
    have h4 : (fun t : ℝ => t * t * if t = γ then (1 : ℝ) else 0) = fun _ => 0 * 1 := by
      ext t
      by_cases h : t = γ
      · rw [h, ← h0]; simp
      · rw [ite_eq_right h, mul_zero, zero_mul]
    rw [h3, specIdem, fc_mul htr hpos, h4, fc_smul, zero_smul]
  have h5 : P x (specIdem x γ) = 0 := by rw [P_apply, h1, h2]; simp
  exact ((Module.End.isUnit_iff _).1 hu).1 (by rw [h5, map_zero])

/-- `P(a)Ω ⊆ Ω` for `a ∈ Ω`. -/
theorem Jordan.P_mem_openCone (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {a K : J} (ha : a ∈ openCone J) (hK : K ∈ openCone J) :
    P a K ∈ openCone J := by
  set S : ℝ → J := fun t => P a ((1 - t) • 1 + t • K) with hS
  have hdiff : ∀ t η, S (t + η) = S t + η • (S 1 - S 0) := by
    intro t η
    simp only [hS, map_add, map_smul]
    module
  -- on the segment, membership in the closed cone is membership in the open cone
  have hopen : ∀ t ∈ Set.Icc (0 : ℝ) 1, S t ∈ closedCone J → S t ∈ openCone J := by
    intro t ht h
    refine mem_openCone_of_isUnit htr hpos h ?_
    have h1 : (1 - t) • (1 : J) + t • K ∈ openCone J := by
      refine (mem_openCone_iff htr hpos).2 fun z hz => ?_
      have h2 := (mem_openCone_iff htr hpos).1 hK z hz
      have h3 := hpos z hz
      simp only [add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul]
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]; simpa using h3
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) h3.le) (mul_pos h0 h2)
    rw [hS, fundamental_formula]
    exact ((isUnit_P htr hpos ha).mul (isUnit_P htr hpos h1)).mul (isUnit_P htr hpos ha)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ {t | S t ∈ closedCone J} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · refine IsClosed.inter ?_ isClosed_Icc
      have : {t | S t ∈ closedCone J} = ⋂ z, {t : ℝ | 0 ≤ tr (S t * z * z)} := by
        ext t; simp [mem_closedCone_iff htr hpos]
      rw [this]
      refine isClosed_iInter fun z => isClosed_le continuous_const ?_
      have h1 : ∀ t : ℝ, tr (S t * z * z) = tr (S 0 * z * z) + t * tr ((S 1 - S 0) * z * z) := by
        intro t
        have h2 := hdiff 0 t
        rw [zero_add] at h2
        rw [h2]
        simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
      rw [show (fun t => tr (S t * z * z)) = _ from funext h1]
      fun_prop
    · refine ⟨a, ?_⟩
      change P a ((1 - 0 : ℝ) • 1 + (0 : ℝ) • K) = a * a
      rw [sub_zero, one_smul, zero_smul, add_zero, P_apply_one]
    · rintro t ⟨ht, ht0, ht1⟩ y hy
      obtain ⟨ε, hε, h1⟩ := hopen t ⟨ht0, ht1.le⟩ ht
      obtain ⟨M, hM0, hM⟩ := exists_add_mem htr hpos (S 1 - S 0)
      have hy0 : 0 < y - t := sub_pos.2 hy
      set η := min (y - t) (ε / M) with hη
      have hη0 : 0 < η := lt_min hy0 (div_pos hε hM0)
      have hηM : η * M ≤ ε := (le_div_iff₀ hM0).1 (min_le_right _ _)
      refine ⟨t + η, ?_, by linarith, by linarith [min_le_left (y - t) (ε / M)]⟩
      change S (t + η) ∈ closedCone J
      have h2 : S (t + η) = (1 : ℝ) • ((1 : ℝ) • (S t - ε • 1) + η • (S 1 - S 0 + M • 1)) +
          (ε - η * M) • 1 := by rw [hdiff]; module
      rw [h2]
      exact closedCone_add htr hpos (closedCone_add htr hpos h1 hM zero_le_one hη0.le)
        one_mem_closedCone zero_le_one (sub_nonneg.2 hηM)
  have h1 := hopen 1 ⟨zero_le_one, le_rfl⟩ (hsub ⟨zero_le_one, le_rfl⟩)
  simpa [hS] using h1

/-- `P(a)Ω̄ ⊆ Ω̄` for `a ∈ Ω̄`, by the approximation `a + εe`, `K + εe` as in the paper. -/
theorem Jordan.P_mem_closedCone (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {a K : J} (ha : a ∈ closedCone J)
    (hK : K ∈ closedCone J) : P a K ∈ closedCone J := by
  refine (mem_closedCone_iff htr hpos).2 fun z => ?_
  have h1 : ∀ ε : ℝ, P (a + ε • 1) (K + ε • 1) = P a K + ε • (a * a + (2 : ℝ) • (a * K)) +
      ε ^ 2 • ((2 : ℝ) • a + K) + ε ^ 3 • 1 := by
    intro ε
    simp only [P_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    module
  have h2 : Continuous fun ε : ℝ => tr (P (a + ε • 1) (K + ε • 1) * z * z) := by
    simp_rw [h1, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
    fun_prop
  have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_smul, add_zero] at h3
  refine ge_of_tendsto h3 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (mem_closedCone_iff htr hpos).1 (openCone_subset htr hpos (P_mem_openCone htr hpos
    (ridge_mem_openCone ha hε) (ridge_mem_openCone hK hε))) z

/-! ### Theorem 4.1 -/

/-- Theorem 4.1(a), first part, in a Euclidean Jordan algebra: for `q`, `K` in the closed cone the
interaction element `S = P(q^{1/2})K` is in the closed cone, and `tr S = ⟨q, K⟩`. -/
theorem Jordan.closed_cone_trace (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {q K : J} (hq : q ∈ closedCone J)
    (hK : K ∈ closedCone J) :
    P (jroot q) K ∈ closedCone J ∧ tr (P (jroot q) K) = tr (q * K) := by
  obtain ⟨h1, h2, -⟩ := jroot_spec htr hpos hq
  exact ⟨P_mem_closedCone htr hpos h1 hK, by rw [trace_quad tr htr, h2]⟩

/-- Theorem 4.1(b) in a Euclidean Jordan algebra, with the spectral idempotents `E_γ` of `q`:
`tr S = ∑ γ tr(E_γ ∘ K) = ∑ γ ⟨E_γ, K_γγ⟩`, and every off-diagonal component of `K` pairs to zero
with `q`. The components are those of `peirce_decomposition`. -/
theorem Jordan.closed_cone_peirce (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {q : J} (hq : q ∈ closedCone J) (K : J) :
    tr (P (jroot q) K) = ∑ γ ∈ specSet q, γ * tr (specIdem q γ * K) ∧
    tr (P (jroot q) K) = ∑ γ ∈ specSet q, γ * tr (specIdem q γ * P (specIdem q γ) K) ∧
    ∀ γ ∈ specSet q, ∀ δ ∈ specSet q, γ ≠ δ →
      tr (q * peirce (specIdem q γ) (specIdem q δ) K) = 0 := by
  obtain ⟨e1, -, e3, e4, -⟩ := spectral_theorem htr hpos q
  have h := trace_peirce (s := specSet q) (E := specIdem q) (γ := fun γ => γ) tr htr
    (fun γ _ => e3 γ) (fun γ _ δ _ h => e4 γ δ h) K
  rw [e1] at h
  rw [trace_quad tr htr, (jroot_spec htr hpos hq).2.1]
  exact h

/-- Equation (4) in a Euclidean Jordan algebra: `𝒰(q, K) = P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})` with
`S = P(q^{1/2})K`. -/
noncomputable def Jordan.jtransporter (q K : J) : Module.End ℝ J :=
  P (jrootInv (P (jroot q) K)) * P (jroot q) * P (jroot K)

/-- Theorem 4.1(c), first sentence, in a Euclidean Jordan algebra: for `q`, `K` in the open cone
`S = P(q^{1/2})K` is in the open cone, `𝒰(q, K)` is an automorphism of `J`, and
`P(q^{1/2}) P(K^{1/2}) = P(S^{1/2}) 𝒰(q, K)`. -/
theorem Jordan.open_cone_lift (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {q K : J} (hq : q ∈ openCone J) (hK : K ∈ openCone J) :
    P (jroot q) K ∈ openCone J ∧ IsAut (jtransporter q K) ∧
    P (jroot q) * P (jroot K) = P (jroot (P (jroot q) K)) * jtransporter q K := by
  have h1 := P_mem_openCone htr hpos (jroot_mem_openCone htr hpos hq) hK
  have h2 := (jroot_spec htr hpos (openCone_subset htr hpos h1)).2.1
  have h3 := (jroot_spec htr hpos (openCone_subset htr hpos hK)).2.1
  exact ⟨h1, polar_lift (by rw [h2, h3]) (P_jrootInv htr hpos h1)⟩

/-- Theorem 4.1(d), the ridge convention, in a Euclidean Jordan algebra. For `q`, `K` in the closed
cone and every `ρ > 0` part (c) applies to `q_ρ = q + ρe` and `K_ρ = K + ρe`, and
`tr P(q_ρ^{1/2})K_ρ = ⟨q, K⟩ + ρ(tr q + tr K) + ρ² tr e`, which tends to `⟨q, K⟩` as `ρ ↓ 0`. The
limit points of the compact factors are treated on `Sym(d)` (`ridge_limit_point`). -/
theorem Jordan.ridge_lift (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) {q K : J} (hq : q ∈ closedCone J) (hK : K ∈ closedCone J)
    {ρ : ℝ} (hρ : 0 < ρ) :
    q + ρ • 1 ∈ openCone J ∧ K + ρ • 1 ∈ openCone J ∧
    IsAut (jtransporter (q + ρ • 1) (K + ρ • 1)) ∧
    P (jroot (q + ρ • 1)) * P (jroot (K + ρ • 1)) =
      P (jroot (P (jroot (q + ρ • 1)) (K + ρ • 1))) * jtransporter (q + ρ • 1) (K + ρ • 1) ∧
    tr (P (jroot (q + ρ • 1)) (K + ρ • 1)) = tr (q * K) + ρ * (tr q + tr K) + ρ ^ 2 * tr 1 := by
  have h1 := ridge_mem_openCone hq hρ
  have h2 := ridge_mem_openCone hK hρ
  have h3 := open_cone_lift htr hpos h1 h2
  refine ⟨h1, h2, h3.2.1, h3.2.2, ?_⟩
  rw [(closed_cone_trace htr hpos (openCone_subset htr hpos h1) (openCone_subset htr hpos h2)).2]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, map_add, map_smul,
    smul_eq_mul]
  ring

end CommunicationTransport
