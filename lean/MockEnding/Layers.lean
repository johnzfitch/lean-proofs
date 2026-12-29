/-
"The Mock Ending Completed", Section 9 and Section 13, three unnumbered statements: the cocycle of
an equivariant pseudo-measure, the exact sequence `0 → H¹ → QH¹ → H_b² → H²` for trivial real
coefficients, and the connecting homomorphism of `0 → ℤ → ℚ → ℚ/ℤ → 0` for a class that becomes a
coboundary over `ℚ`.

Cohomology with trivial coefficients is computed by functions on `G` and on `G × G`. The one
analytic step is that every quasimorphism `ψ` has bounded distance from a homogeneous one. That one
is the limit of `ψ(g^{2^n})/2^n`.
-/
import CompletionMachine.PseudoMeasure
import Mathlib.Algebra.Exact.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

namespace MockEnding

open CompletionMachine MulOpposite Filter Topology

/-! ### Pseudo-measures -/

section PseudoMeasure

variable {P W G : Type*} [AddCommGroup W] [Group G] [MulAction G P] [DistribMulAction Gᵐᵒᵖ W]
  {μ : P → P → W}

/-- **Section 9**: let `μ` be a pseudo-measure on a set `P` with an action of `G`, in the paper
`P = ℙ¹(ℚ)` and `G` a subgroup of `SL₂(ℤ)`, and let `μ(γ⁻¹α, γ⁻¹β) = μ(α, β)|γ`. For every base
point `α₀` the function `c_γ = μ(γ⁻¹α₀, α₀)` satisfies `c_{γη} = c_γ|η + c_η`. -/
theorem pseudoMeasure_cocycle (hμ : IsPseudoMeasure μ)
    (heq : ∀ (g : G) (a b : P), μ (g⁻¹ • a) (g⁻¹ • b) = op g • μ a b) (a₀ : P) (g h : G) :
    μ ((g * h)⁻¹ • a₀) a₀ = op h • μ (g⁻¹ • a₀) a₀ + μ (h⁻¹ • a₀) a₀ :=
  pseudoMeasure_isCocycle hμ heq a₀ g h

/-- A change of the base point changes the cocycle of a pseudo-measure by the coboundary of
`μ(β₀, α₀)`. So the class does not depend on the base point. The paper does not state this. -/
theorem pseudoMeasure_base_point (hμ : IsPseudoMeasure μ)
    (heq : ∀ (g : G) (a b : P), μ (g⁻¹ • a) (g⁻¹ • b) = op g • μ a b) (a₀ b₀ : P) (g : G) :
    μ (g⁻¹ • b₀) b₀ - μ (g⁻¹ • a₀) a₀ = defect (μ b₀ a₀) g := by
  have h1 := hμ.triangle (g⁻¹ • b₀) (g⁻¹ • a₀) a₀
  have h2 := hμ.triangle (g⁻¹ • b₀) a₀ b₀
  have h3 := hμ.symm b₀ a₀
  have h4 := hμ.symm a₀ (g⁻¹ • b₀)
  have h5 := hμ.symm (g⁻¹ • b₀) b₀
  rw [defect, ← heq g b₀ a₀]
  have e1 : μ (g⁻¹ • b₀) (g⁻¹ • a₀) = -(μ (g⁻¹ • a₀) a₀) - μ a₀ (g⁻¹ • b₀) := by
    rw [add_assoc] at h1
    rw [eq_neg_of_add_eq_zero_left h1]; abel
  have e2 : μ (g⁻¹ • b₀) a₀ = -μ a₀ (g⁻¹ • b₀) := by
    rw [add_comm] at h4; exact eq_neg_of_add_eq_zero_left h4
  have e3 : μ a₀ b₀ = -μ b₀ a₀ := by rw [add_comm] at h3; exact eq_neg_of_add_eq_zero_left h3
  have e4 : μ (g⁻¹ • b₀) b₀ = -μ b₀ (g⁻¹ • b₀) := eq_neg_of_add_eq_zero_left h5
  rw [e2, e3, add_assoc] at h2
  have e5 : μ (g⁻¹ • b₀) b₀ = -μ a₀ (g⁻¹ • b₀) - μ b₀ a₀ := by
    rw [e4, eq_neg_of_add_eq_zero_left h2]; abel
  rw [e1, e5]; abel

end PseudoMeasure

/-! ### Quasimorphisms -/

section Quasi

variable (G : Type*) [Group G]

/-- The coboundary `(δf)(g, h) = f(g) + f(h) - f(gh)` of a function `f : G → ℝ`, for trivial
coefficients. -/
def dOne : (G → ℝ) →ₗ[ℝ] (G → G → ℝ) where
  toFun f g h := f g + f h - f (g * h)
  map_add' f f' := by funext g h; simp only [Pi.add_apply]; ring
  map_smul' t f := by funext g h; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `H¹(G, ℝ)` for trivial coefficients: the homomorphisms `G → ℝ`. -/
def HOne : Submodule ℝ (G → ℝ) := LinearMap.ker (dOne G)

/-- The bounded functions `G → ℝ`. -/
def BddOne : Submodule ℝ (G → ℝ) where
  carrier := {f | ∃ C, ∀ g, |f g| ≤ C}
  zero_mem' := ⟨0, fun g => by simp⟩
  add_mem' := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun g =>
    (abs_add_le _ _).trans (add_le_add (h g) (h' g))⟩
  smul_mem' t _ := fun ⟨C, h⟩ => ⟨|t| * C, fun g => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h g) (abs_nonneg t)⟩

/-- The bounded functions `G × G → ℝ`. -/
def BddTwo : Submodule ℝ (G → G → ℝ) where
  carrier := {c | ∃ C, ∀ g h, |c g h| ≤ C}
  zero_mem' := ⟨0, fun g h => by simp⟩
  add_mem' := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun g l =>
    (abs_add_le _ _).trans (add_le_add (h g l) (h' g l))⟩
  smul_mem' t _ := fun ⟨C, h⟩ => ⟨|t| * C, fun g l => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h g l) (abs_nonneg t)⟩

/-- The `2`-cocycles `G × G → ℝ`. -/
def ZTwo : Submodule ℝ (G → G → ℝ) where
  carrier := {c | ∀ g h l, c h l - c (g * h) l + c g (h * l) - c g h = 0}
  zero_mem' g h l := by simp
  add_mem' h h' g m l := by
    have := h g m l
    have := h' g m l
    simp only [Pi.add_apply]
    linarith
  smul_mem' t c h g m l := by
    have := h g m l
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination t * this

/-- `QH¹(G)`: the homogeneous quasimorphisms, the functions `f : G → ℝ` with
`|f(g) + f(h) - f(gh)|` bounded and `f(g^n) = n f(g)` for all integers `n`. -/
def QHOne : Submodule ℝ (G → ℝ) where
  carrier := {f | dOne G f ∈ BddTwo G ∧ ∀ (g : G) (n : ℤ), f (g ^ n) = n * f g}
  zero_mem' := ⟨by rw [map_zero]; exact zero_mem _, fun g n => by simp⟩
  add_mem' h h' := ⟨by rw [map_add]; exact add_mem h.1 h'.1, fun g n => by
    rw [Pi.add_apply, h.2, h'.2, Pi.add_apply]; ring⟩
  smul_mem' t f h := ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ h.1, fun g n => by
    rw [Pi.smul_apply, h.2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring⟩

/-- The group cohomology `H²(G, ℝ)`. -/
abbrev HTwo : Type _ := ZTwo G ⧸ (LinearMap.range (dOne G)).submoduleOf (ZTwo G)

/-- The bounded cohomology `H_b²(G, ℝ)`: bounded cocycles modulo the coboundaries of bounded
functions. -/
abbrev HTwoBdd : Type _ :=
  (ZTwo G ⊓ BddTwo G : Submodule ℝ (G → G → ℝ)) ⧸
    ((BddOne G).map (dOne G)).submoduleOf (ZTwo G ⊓ BddTwo G)

variable {G}

lemma dOne_mem_ZTwo (f : G → ℝ) : dOne G f ∈ ZTwo G := fun g h l => by
  simp only [dOne, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  ring

lemma hOne_le_qhOne : HOne G ≤ QHOne G := fun f hf => by
  have h1 : ∀ g h, f (g * h) = f g + f h := fun g h => by
    have := congrFun (congrFun (LinearMap.mem_ker.1 hf) g) h
    simp only [dOne, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    linarith
  refine ⟨by rw [LinearMap.mem_ker.1 hf]; exact zero_mem _, fun g n => ?_⟩
  let φ : G →* Multiplicative ℝ := MonoidHom.mk' (fun g => Multiplicative.ofAdd (f g)) h1
  have h2 := congrArg Multiplicative.toAdd (map_zpow φ g n)
  rw [toAdd_zpow, zsmul_eq_mul] at h2
  exact h2

variable (G) in
/-- The map `QH¹ → H_b²`, `f ↦ [δf]`. -/
def quasiClass : QHOne G →ₗ[ℝ] HTwoBdd G :=
  Submodule.mkQ _ ∘ₗ (dOne G).restrict fun f hf => ⟨dOne_mem_ZTwo f, hf.1⟩

variable (G) in
/-- The comparison map `H_b² → H²`. -/
def comparison : HTwoBdd G →ₗ[ℝ] HTwo G :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_left) (by
    rintro x ⟨f, -, hf⟩
    exact ⟨f, hf⟩)

/-- A bounded homogeneous function is zero. -/
lemma eq_zero_of_bdd_homogeneous {f : G → ℝ} (hf : f ∈ BddOne G)
    (h : ∀ (g : G) (n : ℤ), f (g ^ n) = n * f g) : f = 0 := by
  obtain ⟨C, hC⟩ := hf
  funext g
  by_contra h0
  have h1 : 0 < |f g| := abs_pos.2 h0
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |f g|)
  have h2 := hC (g ^ (n : ℤ))
  rw [h, abs_mul, Int.cast_natCast, Nat.abs_cast] at h2
  rw [div_lt_iff₀ h1] at hn
  linarith

/-- Every quasimorphism has bounded distance from a homogeneous quasimorphism. -/
theorem exists_homogeneous {ψ : G → ℝ} (h : dOne G ψ ∈ BddTwo G) :
    ∃ f ∈ QHOne G, ψ - f ∈ BddOne G := by
  obtain ⟨D, hD⟩ := h
  have hD : ∀ g h, |ψ g + ψ h - ψ (g * h)| ≤ D := hD
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 1 1)
  let u : G → ℕ → ℝ := fun g n => ψ (g ^ 2 ^ n) / 2 ^ n
  have hu : ∀ g n, dist (u g n) (u g (n + 1)) ≤ D / 2 / 2 ^ n := fun g n => by
    have h1 := hD (g ^ 2 ^ n) (g ^ 2 ^ n)
    rw [← pow_add, show 2 ^ n + 2 ^ n = 2 ^ (n + 1) by ring] at h1
    have h2 : u g n - u g (n + 1) =
        (ψ (g ^ 2 ^ n) + ψ (g ^ 2 ^ n) - ψ (g ^ 2 ^ (n + 1))) / (2 * 2 ^ n) := by
      simp only [u, pow_succ']
      field_simp
      ring
    rw [Real.dist_eq, h2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * 2 ^ n), div_div]
    gcongr
  have hlim : ∀ g, ∃ l, Tendsto (u g) atTop (𝓝 l) := fun g =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hu g))
  choose f hf using hlim
  have hψ : ∀ g, |ψ g - f g| ≤ D := fun g => by
    have h1 := dist_le_of_le_geometric_two_of_tendsto₀ (hu g) (hf g)
    simpa [u, Real.dist_eq] using h1
  -- a sequence with bounded numerators tends to zero after the division by `2^n`
  have hsmall : ∀ (v : ℕ → ℝ) (C : ℝ), (∀ n, |v n| ≤ C) →
      Tendsto (fun n => v n / 2 ^ n) atTop (𝓝 0) := fun v C hv => by
    have h1 : Tendsto (fun n : ℕ => C / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    gcongr
    exact hv n
  have hnat : ∀ (g : G) (m : ℕ), f (g ^ m) = m * f g := fun g m => by
    have h1 : ∀ x : G, |ψ (x ^ m) - m * ψ x| ≤ m * D + |ψ 1| := fun x => by
      induction m with
      | zero => simp
      | succ m ih =>
        have h2 := hD (x ^ m) x
        rw [← pow_succ] at h2
        rw [abs_le] at h2 ih ⊢
        push_cast
        constructor <;> linarith [ih.1, ih.2, h2.1, h2.2]
    have h2 := hsmall (fun n => ψ ((g ^ 2 ^ n) ^ m) - m * ψ (g ^ 2 ^ n)) _ fun n => h1 _
    have h3 : Tendsto (fun n => u (g ^ m) n - m * u g n) atTop (𝓝 (f (g ^ m) - m * f g)) :=
      (hf _).sub ((hf g).const_mul _)
    have h4 : (fun n => u (g ^ m) n - m * u g n) =
        fun n => (ψ ((g ^ 2 ^ n) ^ m) - m * ψ (g ^ 2 ^ n)) / 2 ^ n := funext fun n => by
      simp only [u, ← pow_mul, mul_comm m]
      ring
    rw [h4] at h3
    exact sub_eq_zero.1 (tendsto_nhds_unique h3 h2)
  have hinv : ∀ g : G, f g⁻¹ = -f g := fun g => by
    have h2 := hsmall (fun n => ψ ((g ^ 2 ^ n)⁻¹) + ψ (g ^ 2 ^ n)) (D + |ψ 1|) fun n => by
      have h3 := hD (g ^ 2 ^ n)⁻¹ (g ^ 2 ^ n)
      rw [inv_mul_cancel] at h3
      have h4 := abs_le.1 (le_refl |ψ 1|)
      rw [abs_le] at h3 ⊢
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have h3 : Tendsto (fun n => u g⁻¹ n + u g n) atTop (𝓝 (f g⁻¹ + f g)) := (hf _).add (hf g)
    have h4 : (fun n => u g⁻¹ n + u g n) =
        fun n => (ψ ((g ^ 2 ^ n)⁻¹) + ψ (g ^ 2 ^ n)) / 2 ^ n := funext fun n => by
      simp only [u, inv_pow]
      ring
    rw [h4] at h3
    exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique h3 h2)
  refine ⟨f, ⟨⟨4 * D, fun g h => ?_⟩, fun g n => ?_⟩, D, hψ⟩
  · have h1 := abs_le.1 (hD g h)
    have h2 := abs_le.1 (hψ g)
    have h3 := abs_le.1 (hψ h)
    have h4 := abs_le.1 (hψ (g * h))
    change |f g + f h - f (g * h)| ≤ _
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  · obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, hnat, Int.cast_natCast]
    · rw [zpow_neg, zpow_natCast, hinv, hnat]
      push_cast
      ring

variable (G) in
/-- **Section 13**, the first further layer: for trivial real coefficients the sequence
`0 → H¹ → QH¹ → H_b² → H²` is exact. Here `H¹` is the space of the homomorphisms `G → ℝ`, `QH¹` that
of the homogeneous quasimorphisms and `H_b²` the bounded cohomology. The maps are the inclusion,
`f ↦ [δf]` and the comparison map. -/
theorem quasimorphism_exact :
    Function.Injective (Submodule.inclusion (hOne_le_qhOne (G := G))) ∧
      Function.Exact (Submodule.inclusion (hOne_le_qhOne (G := G))) (quasiClass G) ∧
      Function.Exact (quasiClass G) (comparison G) := by
  refine ⟨Submodule.inclusion_injective _, fun f => ?_, fun x => ?_⟩
  · change Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨b, hb, hb'⟩
      have hb' : dOne G b = dOne G f.1 := hb'
      have h1 : f.1 - b ∈ HOne G := by
        rw [HOne, LinearMap.mem_ker, map_sub, hb', sub_self]
      have h2 : b = 0 := by
        refine eq_zero_of_bdd_homogeneous hb fun g n => ?_
        have h3 := (hOne_le_qhOne h1).2 g n
        rw [Pi.sub_apply, Pi.sub_apply, f.2.2] at h3
        linarith
      rw [h2, sub_zero] at h1
      exact ⟨⟨f.1, h1⟩, rfl⟩
    · rintro ⟨f', rfl⟩
      exact ⟨0, zero_mem _, by rw [map_zero]; exact (LinearMap.mem_ker.1 f'.2).symm⟩
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (Submodule.inclusion inf_le_left c) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨ψ, hψ⟩
      have hψ : dOne G ψ = c.1 := hψ
      obtain ⟨f, hf, h1⟩ := exists_homogeneous (ψ := ψ) (by rw [hψ]; exact c.2.2)
      refine ⟨⟨f, hf⟩, (Submodule.Quotient.eq _).2 ⟨f - ψ, ?_, ?_⟩⟩
      · rw [← neg_sub]; exact neg_mem h1
      · change dOne G (f - ψ) = dOne G f - c.1
        rw [map_sub, hψ]
    · rintro ⟨f, hf⟩
      obtain ⟨b, -, hb⟩ := (Submodule.Quotient.eq _).1 hf
      have hb : dOne G b = dOne G f.1 - c.1 := hb
      refine ⟨f.1 - b, ?_⟩
      change dOne G (f.1 - b) = c.1
      rw [map_sub, hb, sub_sub_cancel]

end Quasi

/-! ### The connecting homomorphism -/

/-- **Section 13**, the second further layer, the formal part. Let the integral cocycle `c` on `G`
be the coboundary of `φ : G → ℚ`, that is `c(g, h) = φ(g) + φ(h) - φ(gh)`. Then `φ` modulo `ℤ` is a
homomorphism `G → ℚ/ℤ`. The connecting homomorphism sends it to the class of `c`: for every lift
`φ'` of it to a function `G → ℚ`, the coboundary of `φ'` has integral values and differs from `c`
by the coboundary of a function `G → ℤ`. In the paper `c` is the signature cocycle of Meyer and `φ`
the Meyer function; that this class is torsion for `g = 1, 2` is not proved here. -/
theorem connecting_recovers {G : Type*} [Group G] {c : G → G → ℤ} {φ : G → ℚ}
    (h : ∀ g h, (c g h : ℚ) = φ g + φ h - φ (g * h)) :
    (∀ g h, (φ (g * h) : ℚ ⧸ (Int.castAddHom ℚ).range) = φ g + φ h) ∧
      ∀ φ' : G → ℚ, (∀ g, (φ' g : ℚ ⧸ (Int.castAddHom ℚ).range) = φ g) →
        ∃ (c' : G → G → ℤ) (b : G → ℤ), (∀ g h, (c' g h : ℚ) = φ' g + φ' h - φ' (g * h)) ∧
          ∀ g h, c' g h - c g h = b g + b h - b (g * h) := by
  refine ⟨fun g h' => ?_, fun φ' hφ' => ?_⟩
  · rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    exact ⟨c g h', by change ((c g h' : ℤ) : ℚ) = _; rw [h]; ring⟩
  · have h1 : ∀ g, ∃ n : ℤ, (n : ℚ) = φ' g - φ g := fun g => by
      obtain ⟨n, hn⟩ := QuotientAddGroup.eq.1 (hφ' g).symm
      have hn : (n : ℚ) = -φ g + φ' g := hn
      exact ⟨n, by rw [hn]; ring⟩
    choose b hb using h1
    refine ⟨fun g h => c g h + (b g + b h - b (g * h)), b, fun g h' => ?_, fun g h => by ring⟩
    push_cast
    rw [h, hb, hb, hb]
    ring

end MockEnding
