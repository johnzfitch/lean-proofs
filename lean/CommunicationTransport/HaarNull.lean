/-
"Beyond the Communication Map", Proposition 4.4 without the Beta law: the mean and the variance of a
trace pairing under a Haar-distributed automorphism.

First the statement for an irreducible orthogonal representation of a compact group on a real space
`V`, by the argument of the paper: the average `T` of the rank-one operators `x ↦ ⟨ρ(g)v, x⟩ ρ(g)v`
is symmetric and commutes with the group, so one of its eigenspaces is invariant and is all of `V`,
and the trace gives the eigenvalue. Then the two displays of the proposition for a Jordan algebra
with a positive definite associative trace form, on whose trace-zero part a compact group of
automorphisms acts irreducibly.
-/
import CommunicationTransport.JordanLift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Moments.Variance

namespace CommunicationTransport

open MeasureTheory Finset ProbabilityTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [ContinuousMul G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [Group G] [ContinuousMul G] [μ.IsMulLeftInvariant] in
lemma integrable_of_continuous {f : G → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The mean of a coefficient of an irreducible orthogonal representation of a compact group on a
space of dimension different from one is zero: the average of the orbit of `v` is an invariant
vector. -/
theorem integral_coeff_inner (ρ : G →* Module.End ℝ V) (hinv : ∀ g x y, ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫)
    (hcont : ∀ u v, Continuous fun g => ⟪u, ρ g v⟫)
    (hirr : ∀ W : Submodule ℝ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hdim : Module.finrank ℝ V ≠ 1) (u v : V) : ∫ g, ⟪u, ρ g v⟫ ∂μ = 0 := by
  set b := stdOrthonormalBasis ℝ V
  set m : V := ∑ i, (∫ g, ⟪b i, ρ g v⟫ ∂μ) • b i with hm
  have hinvm : ∀ u, ⟪u, m⟫ = ∫ g, ⟪u, ρ g v⟫ ∂μ := by
    intro u
    rw [hm, inner_sum]
    simp_rw [inner_smul_right]
    have h1 : ∀ g, ⟪u, ρ g v⟫ = ∑ i, ⟪b i, ρ g v⟫ * ⟪u, b i⟫ := by
      intro g
      rw [← b.sum_inner_mul_inner u (ρ g v)]
      exact sum_congr rfl fun i _ => mul_comm _ _
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => (integrable_of_continuous (hcont _ _)).mul_const _]
    exact sum_congr rfl fun i _ => (integral_mul_const _ _).symm
  have hsymm : ∀ h x y, ⟪x, ρ h y⟫ = ⟪ρ h⁻¹ x, y⟫ := by
    intro h x y
    rw [← hinv h (ρ h⁻¹ x) y, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hfix : ∀ h, ρ h m = m := by
    intro h
    refine ext_inner_left ℝ fun u => ?_
    rw [hsymm, hinvm, hinvm, ← integral_mul_left_eq_self (fun g => ⟪u, ρ g v⟫) h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change ⟪ρ h⁻¹ u, ρ g v⟫ = ⟪u, ρ (h * g) v⟫
    rw [map_mul, Module.End.mul_apply, hsymm h]
  have hm0 : m = 0 := by
    by_contra hne
    rcases hirr (Submodule.span ℝ {m}) (by
      intro g w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, hfix]; exact hw) with h | h
    · exact hne (Submodule.span_singleton_eq_bot.1 h)
    · refine hdim ?_
      rw [← finrank_top ℝ V, ← h, finrank_span_singleton hne]
  rw [← hinvm, hm0, inner_zero_right]

/-- The second moments of the coefficients of an irreducible orthogonal representation of a compact
group: `∫ ⟨u, ρ(g)v⟩ ⟨w, ρ(g)v⟩ dμ = ⟨u, w⟩ ‖v‖² / dim V`. -/
theorem integral_coeff_mul_inner (ρ : G →* Module.End ℝ V)
    (hinv : ∀ g x y, ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫) (hcont : ∀ u v, Continuous fun g => ⟪u, ρ g v⟫)
    (hirr : ∀ W : Submodule ℝ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) (u w v : V) :
    ∫ g, ⟪u, ρ g v⟫ * ⟪w, ρ g v⟫ ∂μ = ⟪u, w⟫ * ⟪v, v⟫ / Module.finrank ℝ V := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have h0 : ∀ x : V, x = 0 := fun x => Subsingleton.elim _ _
    simp [h0 u]
  set b := stdOrthonormalBasis ℝ V
  set Φ : V → V → ℝ := fun u w => ∫ g, ⟪u, ρ g v⟫ * ⟪w, ρ g v⟫ ∂μ with hΦ
  have hint : ∀ u w, Integrable (fun g => ⟪u, ρ g v⟫ * ⟪w, ρ g v⟫) μ := fun u w =>
    integrable_of_continuous ((hcont u v).mul (hcont w v))
  have hΦadd : ∀ u w w', Φ u (w + w') = Φ u w + Φ u w' := by
    intro u w w'
    simp only [hΦ, inner_add_left, mul_add]
    exact integral_add (hint u w) (hint u w')
  have hΦsmul : ∀ u (c : ℝ) w, Φ u (c • w) = c * Φ u w := by
    intro u c w
    simp only [hΦ, real_inner_smul_left]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by ring)
  have hΦsymm : ∀ u w, Φ u w = Φ w u := by
    intro u w
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => mul_comm _ _)
  -- the averaged operator
  let T : V →ₗ[ℝ] V :=
    { toFun := fun w => ∑ i, Φ (b i) w • b i
      map_add' := fun w w' => by
        simp only [hΦadd, add_smul, sum_add_distrib]
      map_smul' := fun c w => by
        simp only [hΦsmul, mul_smul, RingHom.id_apply, smul_sum] }
  have hT : ∀ u w, ⟪u, T w⟫ = Φ u w := by
    intro u w
    have h1 : Φ u w = Φ w u := hΦsymm u w
    have h2 : u = ∑ i, ⟪b i, u⟫ • b i := (b.sum_repr' u).symm
    have h3 : Φ w u = ∑ i, ⟪b i, u⟫ * Φ w (b i) := by
      conv_lhs => rw [h2]
      have h4 : ∀ s : Finset (Fin (Module.finrank ℝ V)), Φ w (∑ i ∈ s, ⟪b i, u⟫ • b i) =
          ∑ i ∈ s, ⟪b i, u⟫ * Φ w (b i) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hΦ]
        | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hΦadd, hΦsmul, ih]
      exact h4 _
    rw [h1, h3]
    change ⟪u, ∑ i, Φ (b i) w • b i⟫ = _
    rw [inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, hΦsymm (b i) w, real_inner_comm, mul_comm]
  have hTsymm : T.IsSymmetric := by
    intro x y
    rw [real_inner_comm, hT, hT, hΦsymm]
  have hsymm : ∀ h x y, ⟪x, ρ h y⟫ = ⟪ρ h⁻¹ x, y⟫ := by
    intro h x y
    rw [← hinv h (ρ h⁻¹ x) y, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hcomm : ∀ h w, T (ρ h w) = ρ h (T w) := by
    intro h w
    refine ext_inner_left ℝ fun u => ?_
    rw [hsymm, hT, hT]
    change ∫ g, ⟪u, ρ g v⟫ * ⟪ρ h w, ρ g v⟫ ∂μ = ∫ g, ⟪ρ h⁻¹ u, ρ g v⟫ * ⟪w, ρ g v⟫ ∂μ
    rw [← integral_mul_left_eq_self (fun g => ⟪u, ρ g v⟫ * ⟪ρ h w, ρ g v⟫) h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change ⟪u, ρ (h * g) v⟫ * ⟪ρ h w, ρ (h * g) v⟫ = _
    rw [map_mul, Module.End.mul_apply, hinv, hsymm]
  -- an eigenspace is invariant, so `T` is a scalar
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Module.End.HasEigenvalue T c :=
    ⟨_, hTsymm.hasEigenvalue_iSup_of_finiteDimensional⟩
  have htop : Module.End.eigenspace T c = ⊤ := by
    refine (hirr _ fun g x hx => ?_).resolve_left hc
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hcomm, hx, map_smul]
  have hTc : ∀ x, T x = c • x := fun x =>
    Module.End.mem_eigenspace_iff.1 (htop ▸ Submodule.mem_top)
  -- the trace
  have htr : c * Module.finrank ℝ V = ⟪v, v⟫ := by
    have h1 : ∑ i, Φ (b i) (b i) = c * Module.finrank ℝ V := by
      have h2 : ∀ i, Φ (b i) (b i) = c := by
        intro i
        rw [← hT, hTc, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
      simp [h2, mul_comm]
    rw [← h1, ← integral_finsetSum _ fun i _ => hint _ _]
    have h3 : ∀ g, ∑ i, ⟪b i, ρ g v⟫ * ⟪b i, ρ g v⟫ = ⟪v, v⟫ := by
      intro g
      rw [← hinv g v v, ← b.sum_inner_mul_inner (ρ g v) (ρ g v)]
      exact sum_congr rfl fun i _ => by rw [real_inner_comm]
    simp_rw [h3]
    simp
  have hdim : (Module.finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  change Φ u w = _
  rw [← hT, hTc, real_inner_smul_right, eq_div_iff hdim, ← htr]; ring

end Inner

/-! ### The same for a positive definite form -/

section Form

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The inner product given by a symmetric positive definite form. -/
@[instance_reducible]
noncomputable def coreOfForm (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) : InnerProductSpace.Core ℝ V where
  inner x y := B x y
  conj_inner_symm x y := by simpa using hsymm y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (hpos x hx).le
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := by
    by_contra hne
    exact (hpos x hne).ne' hx

/-- The first and second moments for a representation that preserves a positive definite form `B`:
`∫ B(u, ρ(g)v) = 0` and `∫ B(u, ρ(g)v)² = B(u, u) B(v, v) / dim V`. -/
theorem integral_coeff_form (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (ρ : G →* Module.End ℝ V)
    (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hcont : ∀ u v, Continuous fun g => B u (ρ g v))
    (hirr : ∀ W : Submodule ℝ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hdim : Module.finrank ℝ V ≠ 1) (u v : V) :
    ∫ g, B u (ρ g v) ∂μ = 0 ∧
      ∫ g, B u (ρ g v) ^ 2 ∂μ = B u u * B v v / Module.finrank ℝ V := by
  let core := coreOfForm B hsymm hpos
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have h1 := integral_coeff_inner (μ := μ) ρ hinv hcont hirr hdim u v
  have h2 := integral_coeff_mul_inner (μ := μ) ρ hinv hcont hirr u u v
  refine ⟨h1, ?_⟩
  simp only [sq]
  exact h2

end Form

/-! ### Proposition 4.4 for a Jordan algebra -/

section Algebra

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
  [FiniteDimensional ℝ J]

/-- The trace-zero part `x₀ = x - (tr x / r) e`, with `r = tr e`. -/
noncomputable def centered (tr : J →ₗ[ℝ] ℝ) (x : J) : J := x - (tr x / tr 1) • 1

omit [SMulCommClass ℝ J J] [FiniteDimensional ℝ J] [IsScalarTower ℝ J J] in
lemma tr_centered {tr : J →ₗ[ℝ] ℝ} (hr : tr 1 ≠ 0) (x : J) : tr (centered tr x) = 0 := by
  rw [centered, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hr, sub_self]

omit [FiniteDimensional ℝ J] in
lemma tr_mul_eq {tr : J →ₗ[ℝ] ℝ} (hr : tr 1 ≠ 0) (x y : J) :
    tr (x * y) = tr x * tr y / tr 1 + tr (centered tr x * centered tr y) := by
  have h1 : centered tr x * centered tr y = x * y - (tr y / tr 1) • x - (tr x / tr 1) • y +
      (tr x / tr 1 * (tr y / tr 1)) • 1 := by
    simp only [centered, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, smul_sub]
    module
  rw [h1]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  field_simp
  ring

/-- Proposition 4.4, the mean and the variance. `J` is a finite-dimensional commutative algebra with
unit `e = 1` (a Jordan algebra in the paper) and a trace `tr` with positive definite form
`tr(x y)`, `r = tr e`, and `G` is a compact group acting by automorphisms that preserve `tr`,
irreducibly on `J₀ = ker tr`, with an invariant probability measure `μ`. Then for `q`, `K` with
nonzero traces the normalized pairing `⟨q, kK⟩/(tr q tr K)` has the mean `1/r` and the variance
`(1/dim J₀) (‖q₀‖²/(tr q)²) (‖K₀‖²/(tr K)²)`, which is also
`(1/dim J₀) (‖q‖²/(tr q)² - 1/r) (‖K‖²/(tr K)² - 1/r)`.

Irreducibility is a hypothesis in the paper as well. The hypothesis `dim J₀ ≠ 1` excludes the one
case in which an irreducible action can fix a nonzero vector; for a simple `J` it is automatic. -/
theorem haar_null (tr : J →ₗ[ℝ] ℝ) (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (ρ : G →* Module.End ℝ J)
    (haut : ∀ g, Jordan.IsAut (ρ g)) (htr : ∀ g x, tr (ρ g x) = tr x)
    (hcont : ∀ x y, Continuous fun g => tr (x * ρ g y))
    (hirr : ∀ W ≤ LinearMap.ker tr, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = LinearMap.ker tr)
    (hdim : Module.finrank ℝ (LinearMap.ker tr) ≠ 1) {q K : J} (hq : tr q ≠ 0) (hK : tr K ≠ 0) :
    ∫ g, tr (q * ρ g K) / (tr q * tr K) ∂μ = 1 / tr 1 ∧
    Var[fun g => tr (q * ρ g K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (centered tr q * centered tr q) / tr q ^ 2) *
        (tr (centered tr K * centered tr K) / tr K ^ 2) ∧
    Var[fun g => tr (q * ρ g K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ (LinearMap.ker tr) *
        (tr (q * q) / tr q ^ 2 - 1 / tr 1) * (tr (K * K) / tr K ^ 2 - 1 / tr 1) := by
  have h1 : (1 : J) ≠ 0 := fun h => hq (by rw [← mul_one q, h, mul_zero, map_zero])
  have hr : tr 1 ≠ 0 := by have := hpos 1 h1; rw [mul_one] at this; exact this.ne'
  have hone : ∀ g, ρ g 1 = 1 := by
    intro g
    obtain ⟨x, hx⟩ := (haut g).1.2 1
    have := (haut g).2 1 x
    rwa [one_mul, hx, mul_one, eq_comm] at this
  have hcent : ∀ g x, centered tr (ρ g x) = ρ g (centered tr x) := by
    intro g x
    rw [centered, centered, map_sub, map_smul, hone, htr]
  -- the form and the action on `J₀`
  set V := LinearMap.ker tr with hV
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => tr (x.1 * y.1))
    (fun x x' y => by simp [add_mul]) (fun c x y => by simp [smul_mul_assoc])
    (fun x y y' => by simp [mul_add]) (fun c x y => by simp [mul_smul_comm])
  have hmem : ∀ g, ∀ x ∈ V, ρ g x ∈ V := by
    intro g x hx
    rw [hV, LinearMap.mem_ker] at hx ⊢
    rw [htr, hx]
  let ρ₀ : G →* Module.End ℝ V :=
    { toFun := fun g => (ρ g).restrict (hmem g)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun g g' => LinearMap.ext fun x => Subtype.ext (by simp) }
  let q₀ : V := ⟨centered tr q, tr_centered hr q⟩
  let K₀ : V := ⟨centered tr K, tr_centered hr K⟩
  obtain ⟨m1, m2⟩ := integral_coeff_form (μ := μ) B (fun x y => by simp [B, mul_comm])
    (fun x hx => hpos x.1 fun h => hx (Subtype.ext h)) ρ₀
    (fun g x y => by
      change tr (ρ g x.1 * ρ g y.1) = tr (x.1 * y.1)
      rw [← (haut g).2, htr])
    (fun u v => hcont u.1 v.1)
    (fun W hW => by
      have hinj : Function.Injective (Submodule.map V.subtype) :=
        Submodule.map_injective_of_injective Subtype.val_injective
      rcases hirr (W.map V.subtype) (Submodule.map_subtype_le V W) (by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨ρ₀ g w, hW g w hw, rfl⟩) with h | h
      · exact Or.inl (hinj (by rw [h, Submodule.map_bot]))
      · exact Or.inr (hinj (by rw [h, Submodule.map_subtype_top])))
    hdim q₀ K₀
  -- the pairing is `1/r` plus the centered pairing
  have hY : ∀ g, tr (q * ρ g K) / (tr q * tr K) =
      1 / tr 1 + (tr q * tr K)⁻¹ * B q₀ (ρ₀ g K₀) := by
    intro g
    have e1 : B q₀ (ρ₀ g K₀) = tr (centered tr q * centered tr (ρ g K)) := by rw [hcent]; rfl
    rw [e1, tr_mul_eq hr, htr]
    field_simp
  have hYcont : Continuous fun g => B q₀ (ρ₀ g K₀) := hcont q₀.1 K₀.1
  have hmean : ∫ g, tr (q * ρ g K) / (tr q * tr K) ∂μ = 1 / tr 1 := by
    simp_rw [hY]
    rw [integral_add (integrable_const _) ((integrable_of_continuous hYcont).const_mul _),
      integral_const_mul, m1]
    simp
  have hvar : Var[fun g => tr (q * ρ g K) / (tr q * tr K); μ] =
      1 / Module.finrank ℝ V * (tr (centered tr q * centered tr q) / tr q ^ 2) *
        (tr (centered tr K * centered tr K) / tr K ^ 2) := by
    have hcont' : Continuous fun g => tr (q * ρ g K) / (tr q * tr K) :=
      (hcont q K).div_const _
    rw [variance_eq_integral hcont'.aemeasurable, hmean]
    simp_rw [hY, add_sub_cancel_left, mul_pow]
    rw [integral_const_mul, m2]
    change ((tr q * tr K)⁻¹) ^ 2 * (tr (centered tr q * centered tr q) *
      tr (centered tr K * centered tr K) / Module.finrank ℝ V) = _
    ring
  have hpur : ∀ {x : J}, tr x ≠ 0 →
      tr (centered tr x * centered tr x) / tr x ^ 2 = tr (x * x) / tr x ^ 2 - 1 / tr 1 := by
    intro x hx
    rw [tr_mul_eq hr x x]
    field_simp
    ring
  exact ⟨hmean, hvar, by rw [hvar, hpur hq, hpur hK]⟩

end Algebra

end CommunicationTransport
