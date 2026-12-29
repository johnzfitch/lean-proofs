/-
"The Householder Seam is the Self-Cup of the Tautological Class", Theorem 9.1: the cocycle
`θ(x, y) = (-1)^{xy}` on `ℤ/2`, its pull-backs to groups, and the Bott-carry cocycle.

Cochains have values in `μ₂ = {1, -1} = ℤˣ` with the trivial action; the groups are written
additively and need not be commutative. The file proves

* `theta_cocycle`, `theta_not_cob`, `cocycle_z2`: `θ` is a cocycle, it is not a coboundary, and
  every cocycle on `ℤ/2` is a coboundary or is cohomologous to `θ`; `thetaClass_ne_zero` and
  `eq_zero_or_eq_thetaClass` say the same in Mathlib's group `H²(ℤ/2; ℤ/2)`;
* `theta_cob_iff`: for a grading `χ : G → ℤ/2` the pull-back `θ(χ(x), χ(y))` is a coboundary iff `χ`
  lifts to a homomorphism `G → ℤ/4` (part (2) for groups);
* `beta_eq_theta`: the Bott-carry cocycle is the pull-back of `θ` along the parity of the floor
  count (part (1));
* `omega_eq`, `floor_cob`, `theta_zmod_cob_iff`, `four_dvd_period`: part (4);
* `omega_raw`, `omega_not_hom`: the closing paragraph of the theorem;
* `omega_ledger`, `weil_tower`: two exact lists of values from Section 11.
-/
import HouseholderSeam.EdgeLift
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

namespace HouseholderSeam

/-! ### Cochains on a group with values in a trivial module -/

section Cochains

variable {G H M : Type*} [AddGroup G] [AddGroup H] [CommGroup M]

/-- An inhomogeneous cocycle of degree two on `G`, with values in the trivial module `M`. -/
def IsGCocycle (k : G → G → M) : Prop :=
  ∀ x y z, k x y * k (x + y) z = k y z * k x (y + z)

/-- A coboundary of degree two: `k(x, y) = b(x) b(y) / b(x + y)`. -/
def IsGCob (k : G → G → M) : Prop := ∃ b : G → M, ∀ x y, k x y = b x * b y / b (x + y)

lemma IsGCob.isGCocycle {k : G → G → M} (h : IsGCob k) : IsGCocycle k := by
  obtain ⟨b, h⟩ := h
  intro x y z
  rw [h, h, h, h, add_assoc]
  simp only [div_eq_mul_inv]
  calc b x * b y * (b (x + y))⁻¹ * (b (x + y) * b z * (b (x + (y + z)))⁻¹)
      = b x * b y * b z * (b (x + (y + z)))⁻¹ * ((b (x + y))⁻¹ * b (x + y)) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = b x * b y * b z * (b (x + (y + z)))⁻¹ * ((b (y + z))⁻¹ * b (y + z)) := by
        rw [inv_mul_cancel, inv_mul_cancel]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

lemma IsGCocycle.comp {k : G → G → M} (h : IsGCocycle k) (f : H →+ G) :
    IsGCocycle fun x y => k (f x) (f y) := fun x y z => by
  simp only [map_add]; exact h _ _ _

lemma IsGCob.comp {k : G → G → M} (h : IsGCob k) (f : H →+ G) :
    IsGCob fun x y => k (f x) (f y) := by
  obtain ⟨b, h⟩ := h
  exact ⟨fun x => b (f x), fun x y => by simp only [map_add]; exact h _ _⟩

end Cochains

/-! ### The cocycle `θ` -/

/-- The isomorphism `ℤ/2 → μ₂`, `x ↦ (-1)^x`. -/
def sg (x : ZMod 2) : ℤˣ := (-1) ^ x.val

lemma sg_add : ∀ x y, sg (x + y) = sg x * sg y := by decide
lemma sg_zero : sg 0 = 1 := rfl
lemma sg_injective : Function.Injective sg := by decide
lemma sg_surjective : Function.Surjective sg := by decide
lemma sg_sub : ∀ x y, sg (x - y) = sg x / sg y := by decide

lemma sg_intCast (n : ℤ) : sg (n : ZMod 2) = (-1) ^ n := by
  rcases Int.even_or_odd n with h | h
  · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 (by exact_mod_cast h.two_dvd), sg_zero,
      h.neg_one_zpow]
  · obtain ⟨k, rfl⟩ := h
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [Int.cast_add, Int.cast_mul, h2, zero_mul, zero_add, Int.cast_one,
      (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_zpow]
    decide

/-- **Theorem 9.1**: `θ(x, y) = (-1)^{xy}` on `ℤ/2`. -/
def theta (x y : ZMod 2) : ℤˣ := (-1) ^ (x * y).val

lemma theta_eq_sg (x y : ZMod 2) : theta x y = sg (x * y) := rfl

/-- `θ` as a real sign, the form that is used for the triple defect in `EdgeLift.kappa_ordered`. -/
lemma theta_coe (x y : ZMod 2) : (((theta x y : ℤˣ) : ℤ) : ℝ) = pm (x * y) := by
  simp [theta, pm]

/-- `θ` is the defect of the lift `x ↦ i^x` in `μ₂ → μ₄ → μ₂`. -/
theorem theta_defect (x y : ZMod 2) :
    (Complex.I ^ x.val * Complex.I ^ y.val / Complex.I ^ (x + y).val : ℂ) = pm (x * y) := by
  have h : ∀ t : ZMod 2, Complex.I ^ t.val = i4 (lift4 t) := fun t => (i4_natCast _).symm
  rw [h, h, h, div_eq_mul_inv, ← i4_neg, ← i4_add, ← i4_add, ← i4_dbl, ← lift4_add, sub_eq_add_neg]

/-- `θ` is a cocycle. -/
theorem theta_cocycle : IsGCocycle theta := by unfold IsGCocycle; decide

/-- **Theorem 9.1(2)** for groups: for a grading `χ : G → ℤ/2` the pull-back `θ(χ(x), χ(y))`, the
square `χ ⌣ χ`, is a coboundary iff `χ` lifts to a homomorphism `G → ℤ/4`. -/
theorem theta_cob_iff {G : Type*} [AddGroup G] (χ : G →+ ZMod 2) :
    IsGCob (fun x y => theta (χ x) (χ y)) ↔ ∃ c : G →+ ZMod 4, ∀ x, red (c x) = χ x := by
  constructor
  · rintro ⟨b, hb⟩
    choose e he using fun x => sg_surjective (b x)
    have h1 : ∀ x y, χ x * χ y = e x + e y - e (x + y) := fun x y => sg_injective <| by
      rw [sg_sub, sg_add, he, he, he]; exact hb x y
    refine ⟨AddMonoidHom.mk' (fun x => lift4 (χ x) - dbl (e x)) fun x y => ?_, fun x => ?_⟩
    · have h2 := lift4_add (χ x) (χ y)
      rw [h1, dbl_sub, dbl_add, ← map_add] at h2
      linear_combination -h2
    · change red (lift4 (χ x) - dbl (e x)) = χ x
      rw [map_sub, red_lift4, red_dbl, sub_zero]
  · rintro ⟨c, hc⟩
    refine ⟨fun x => sg (half (c x - lift4 (χ x))), fun x y => ?_⟩
    beta_reduce
    rw [theta_eq_sg, ← sg_add, ← sg_sub, ← hc, ← hc, ← hc, map_add c]
    congr 1
    generalize c x = s; generalize c y = t
    revert s t; decide

/-- The class of the pull-back of `θ` is the image of `χ` under the connecting map of
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`: if `s` is any function lifting `χ` to `ℤ/4` and `k` is its coboundary,
then `(-1)^k` is cohomologous to `θ(χ(x), χ(y))`. -/
theorem theta_bockstein {G : Type*} [AddGroup G] (χ : G →+ ZMod 2) {s : G → ZMod 4}
    (hs : ∀ x, red (s x) = χ x) {k : G → G → ZMod 2}
    (hk : ∀ x y, dbl (k x y) = s x + s y - s (x + y)) :
    IsGCob fun x y => sg (k x y) / theta (χ x) (χ y) := by
  refine ⟨fun x => sg (half (s x - lift4 (χ x))), fun x y => ?_⟩
  have h1 := hs (x + y)
  rw [map_add, ← hs, ← hs] at h1
  beta_reduce
  rw [theta_eq_sg, ← sg_add, ← sg_sub, ← sg_sub, map_add, ← hs, ← hs]
  have h2 := hk x y
  congr 1
  generalize s x = p at *; generalize s y = q at *; generalize s (x + y) = r at *
  generalize k x y = t at *
  revert p q r t; decide

/-- The identity of `ℤ/2` does not lift to a homomorphism `ℤ/2 → ℤ/4`. -/
theorem id_no_lift : ¬ ∃ c : ZMod 2 →+ ZMod 4, ∀ x, red (c x) = x := by
  rintro ⟨c, hc⟩
  have h1 := map_add c 1 1
  rw [show (1 + 1 : ZMod 2) = 0 by decide, map_zero] at h1
  have h2 := hc 1
  revert h1 h2
  generalize c 1 = t
  revert t; decide

/-- `[θ] ≠ 0`. -/
theorem theta_not_cob : ¬ IsGCob theta := fun h =>
  id_no_lift ((theta_cob_iff (AddMonoidHom.id (ZMod 2))).1 h)

/-- `H²(ℤ/2; ℤ/2)` is generated by `[θ]`: every cocycle on `ℤ/2` with values in `μ₂` is a coboundary
or is cohomologous to `θ`. -/
theorem cocycle_z2 (k : ZMod 2 → ZMod 2 → ℤˣ) (hk : IsGCocycle k) :
    IsGCob k ∨ IsGCob fun x y => k x y / theta x y := by
  revert k; unfold IsGCocycle IsGCob; decide +kernel

section Mathlib

open groupCohomology

/-- The trivial module `ℤ/2` over the group `ℤ/2`. -/
abbrev trivZ2 : Rep (ZMod 2) (Multiplicative (ZMod 2)) := Rep.trivial _ _ (ZMod 2)

lemma mem_cocycles_theta : (fun p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) =>
    (p.1.toAdd * p.2.toAdd : ZMod 2)) ∈ cocycles₂ trivZ2 := by
  rw [mem_cocycles₂_iff]
  intro g h j
  change (g.toAdd + h.toAdd) * j.toAdd + g.toAdd * h.toAdd =
    h.toAdd * j.toAdd + g.toAdd * (h.toAdd + j.toAdd)
  ring

/-- The class of `θ` in Mathlib's `H²(ℤ/2; ℤ/2)`, with the coefficients written additively. -/
noncomputable def thetaClass : groupCohomology.H2 trivZ2 := H2π trivZ2 ⟨_, mem_cocycles_theta⟩

/-- `[θ] ≠ 0` in Mathlib's `H²(ℤ/2; ℤ/2)`. -/
theorem thetaClass_ne_zero : thetaClass ≠ 0 := by
  intro h
  rw [thetaClass, H2π_eq_zero_iff] at h
  obtain ⟨b, hb⟩ := h
  refine theta_not_cob ⟨fun x => sg (b (.ofAdd x)), fun x y => ?_⟩
  have h1 := congrFun hb (Multiplicative.ofAdd x, Multiplicative.ofAdd y)
  have h2 : b (.ofAdd y) - b (.ofAdd (x + y)) + b (.ofAdd x) = x * y := h1
  rw [theta_eq_sg, ← h2, ← sg_add, ← sg_sub]
  congr 1; ring

/-- `H²(ℤ/2; ℤ/2) = {0, [θ]}`: the group is `ℤ/2` and `[θ]` is its generator. -/
theorem eq_zero_or_eq_thetaClass (x : groupCohomology.H2 trivZ2) : x = 0 ∨ x = thetaClass := by
  induction x using H2_induction_on with | _ k
  let f : ZMod 2 → ZMod 2 → ℤˣ := fun x y => sg (k.1 (.ofAdd x, .ofAdd y))
  have hf : IsGCocycle f := fun x y z => by
    have h := (mem_cocycles₂_iff k.1).1 k.2 (.ofAdd x) (.ofAdd y) (.ofAdd z)
    have h' : k.1 (.ofAdd (x + y), .ofAdd z) + k.1 (.ofAdd x, .ofAdd y) =
      k.1 (.ofAdd y, .ofAdd z) + k.1 (.ofAdd x, .ofAdd (y + z)) := h
    simp only [f]
    rw [← sg_add, ← sg_add, ← h', add_comm]
  rcases cocycle_z2 f hf with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    choose e he using fun x => sg_surjective (b x)
  · refine Or.inl ((H2π_eq_zero_iff k).2 ⟨fun x => e x.toAdd, funext fun p => ?_⟩)
    change e p.2.toAdd - e (p.1.toAdd + p.2.toAdd) + e p.1.toAdd = k.1 p
    apply sg_injective
    rw [sg_add, sg_sub, he, he, he, div_mul_eq_mul_div, mul_comm (b _)]
    exact (hb _ _).symm
  · refine Or.inr ((H2π_eq_iff k _).2 ⟨fun x => e x.toAdd, funext fun p => ?_⟩)
    change e p.2.toAdd - e (p.1.toAdd + p.2.toAdd) + e p.1.toAdd = k.1 p - p.1.toAdd * p.2.toAdd
    apply sg_injective
    rw [sg_add, sg_sub, sg_sub, he, he, he, div_mul_eq_mul_div, mul_comm (b _)]
    exact (hb _ _).symm

end Mathlib

/-! ### The Bott-carry cocycle -/

/-- `ω(Δ) = (-1)^{⌊Δ/4⌋}`. The division is the floor division of integers. -/
def omega (Δ : ℤ) : ℤˣ := (-1) ^ (Δ / 4)

/-- `β(Δ₁, Δ₂) = ω(Δ₁) ω(Δ₂) / ω(Δ₁ + Δ₂)`. -/
def beta (Δ₁ Δ₂ : ℤ) : ℤˣ := omega Δ₁ * omega Δ₂ / omega (Δ₁ + Δ₂)

/-- `ω(Δ) = (-1)^{⌊q/2⌋}` for `Δ = 2q`. -/
theorem omega_two_mul (q : ℤ) : omega (2 * q) = (-1) ^ (q / 2) := by
  rw [omega]; congr 1; omega

/-- **Theorem 9.1(1)**: the Bott-carry cocycle is the pull-back of `θ` along the parity of the floor
count `q = Δ/2`. -/
theorem beta_eq_theta (q₁ q₂ : ℤ) : beta (2 * q₁) (2 * q₂) = theta q₁ q₂ := by
  rw [beta, ← mul_add, omega_two_mul, omega_two_mul, omega_two_mul, theta_eq_sg, ← zpow_add,
    div_eq_mul_inv, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, ← sg_intCast]
  congr 1
  obtain ⟨a, r, rfl, hr⟩ : ∃ a r : ℤ, q₁ = 2 * a + r ∧ (r = 0 ∨ r = 1) :=
    ⟨q₁ / 2, q₁ % 2, by omega, by omega⟩
  obtain ⟨b, s, rfl, hs⟩ : ∃ a r : ℤ, q₂ = 2 * a + r ∧ (r = 0 ∨ r = 1) :=
    ⟨q₂ / 2, q₂ % 2, by omega, by omega⟩
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  have e : (2 * a + r) / 2 + (2 * b + s) / 2 - (2 * a + r + (2 * b + s)) / 2 =
      -(r * s) := by rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> omega
  rw [e]
  push_cast
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_mul, zero_add, zero_add]
  exact ZMod.neg_eq_self_mod_two _

/-- **Theorem 9.1(4)**: `ω(Δ) = i^q / i^{(q mod 2)}` for `Δ = 2q`, the quotient of the lift `i^q` of
the grading `q mod 2` by the lift `x ↦ i^x` of the extension. -/
theorem omega_eq (q : ℤ) : (((omega (2 * q) : ℤˣ) : ℤ) : ℂ) =
    Complex.I ^ q / Complex.I ^ (q : ZMod 2).val := by
  obtain ⟨a, r, rfl, hr⟩ : ∃ a r : ℤ, q = 2 * a + r ∧ (r = 0 ∨ r = 1) :=
    ⟨q / 2, q % 2, by omega, by omega⟩
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [omega_two_mul, show (2 * a + r) / 2 = a by omega, zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have h3 : Complex.I ^ (2 : ℤ) = -1 := by exact_mod_cast Complex.I_sq
  rw [h3, Int.cast_add, Int.cast_mul, h2, zero_mul, zero_add]
  have h4 : ((((-1) ^ a : ℤˣ) : ℤ) : ℂ) = (-1) ^ a := by
    rcases Int.even_or_odd a with h | h <;> simp [h.neg_one_zpow]
  rw [h4]
  rcases hr with rfl | rfl
  · simp
  · rw [Int.cast_one, show (1 : ZMod 2).val = 1 from rfl, zpow_one, pow_one,
      mul_div_cancel_right₀ _ Complex.I_ne_zero]

/-- **Theorem 9.1(4)**: on the floor counts `q ∈ ℤ` the grading `q mod 2` lifts to `q mod 4`, and
the pull-back of `θ` is the coboundary of `q ↦ ω(2q)`. -/
theorem floor_cob : (∀ q : ℤ, red (q : ZMod 4) = (q : ZMod 2)) ∧
    ∀ q₁ q₂ : ℤ, theta q₁ q₂ = omega (2 * q₁) * omega (2 * q₂) / omega (2 * (q₁ + q₂)) :=
  ⟨fun q => map_intCast red q, fun q₁ q₂ => by rw [← beta_eq_theta, beta, mul_add]⟩

/-- **Theorem 9.1(4)**: the class of the pull-back of `θ` to `ℤ` is zero. -/
theorem floor_isGCob : IsGCob fun q₁ q₂ : ℤ => theta q₁ q₂ :=
  ⟨fun q => omega (2 * q), floor_cob.2⟩

/-- **Theorem 9.1(4)**: on `ℤ/N` with `N` even, the pull-back of `θ` along the reduction modulo two
is a coboundary iff `4 ∣ N`. -/
theorem theta_zmod_cob_iff {N : ℕ} (hN : 2 ∣ N) :
    IsGCob (fun x y : ZMod N => theta (ZMod.castHom hN (ZMod 2) x) (ZMod.castHom hN (ZMod 2) y)) ↔
      4 ∣ N := by
  refine (theta_cob_iff (ZMod.castHom hN (ZMod 2)).toAddMonoidHom).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨c, hc⟩
    have h1 : red (c 1) = 1 := by rw [hc 1]; exact map_one (ZMod.castHom hN (ZMod 2))
    have h2 : (N : ZMod 4) * c 1 = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
    have h3 : ∀ s t : ZMod 4, red t = 1 → s * t = 0 → s = 0 := by decide
    exact (ZMod.natCast_eq_zero_iff N 4).1 (h3 _ _ h1 h2)
  · refine ⟨(ZMod.castHom h (ZMod 4)).toAddMonoidHom, fun x => ?_⟩
    change (red.comp (ZMod.castHom h (ZMod 4))) x = ZMod.castHom hN (ZMod 2) x
    exact RingHom.congr_fun (Subsingleton.elim _ _) x

/-- **Theorem 9.1(4)**, "the period four of `ω` is the smallest possible": if `b` is any function on
the floor counts whose coboundary is the pull-back of `θ`, then every period of `b` is divisible by
four. -/
theorem four_dvd_period {b : ℤ → ℤˣ} (hb : ∀ x y : ℤ, theta x y = b x * b y / b (x + y)) {N : ℤ}
    (hN : ∀ q, b (q + N) = b q) : 4 ∣ N := by
  -- `h = b / ω` is a homomorphism
  let h : ℤ →+ Additive ℤˣ := AddMonoidHom.mk' (fun q => Additive.ofMul (b q / omega (2 * q)))
    fun x y => by
      have h1 := (hb x y).symm.trans (floor_cob.2 x y)
      apply Additive.toMul.injective
      change b (x + y) / omega (2 * (x + y)) = b x / omega (2 * x) * (b y / omega (2 * y))
      rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul, mul_comm (b (x + y))]
      rw [div_eq_div_iff_mul_eq_mul] at h1
      rw [h1, mul_comm]
  have hb0 : b 0 = 1 := by
    have h1 := hb 0 0
    rw [add_zero, mul_div_cancel_right] at h1
    rw [← h1]; decide
  have hbN : b N = 1 := by rw [← hb0, ← hN 0, zero_add]
  -- `N` is even
  have h2 : (N : ZMod 2) = 0 := by
    have h1 := hb 1 N
    rw [hN, hbN, mul_one, div_self'] at h1
    revert h1
    rw [Int.cast_one]
    generalize (N : ZMod 2) = t
    revert t; decide
  obtain ⟨k, rfl⟩ : (2 : ℤ) ∣ N := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd N 2).1 h2
  -- `ω(2N) = 1`
  have h3 : h (2 * k) = 0 := by
    have h4 : ∀ t : Additive ℤˣ, t + t = 0 := by decide
    rw [two_mul, map_add, h4]
  have h5 : omega (2 * (2 * k)) = 1 := by
    have h4 : b (2 * k) / omega (2 * (2 * k)) = 1 := h3
    rwa [hbN, one_div, inv_eq_one] at h4
  rw [omega_two_mul, show 2 * k / 2 = k by omega] at h5
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | h6
  · exact ⟨j, by ring⟩
  · rw [h6.neg_one_zpow] at h5; exact absurd h5 (by decide)

/-- **Theorem 9.1(4)**: `ω` has the period four in the floor count, and every period is divisible by
four. -/
theorem omega_period (N : ℤ) : (∀ q, omega (2 * (q + N)) = omega (2 * q)) ↔ 4 ∣ N := by
  constructor
  · exact fun h => four_dvd_period (b := fun q => omega (2 * q)) floor_cob.2 h
  · rintro ⟨k, rfl⟩ q
    rw [omega_two_mul, omega_two_mul, show (q + 4 * k) / 2 = q / 2 + 2 * k by omega, zpow_add,
      zpow_mul, show ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 by decide, one_zpow, mul_one]

/-- The closing paragraph of **Theorem 9.1**: the raw sign `ω(12) ω(6) ω(6) / ω(24)` of the cycle
`26 → 14 → 8 → 2 → 26` is `-1`; it comes from the pair `(6, 6)`. -/
theorem omega_raw : omega (26 - 14) * omega (14 - 8) * omega (8 - 2) / omega (26 - 2) = -1 ∧
    omega 12 = -1 ∧ omega 6 = -1 ∧ omega 24 = 1 ∧ beta 6 6 = -1 ∧ beta 12 12 = 1 := by
  decide

/-- Section 11: the values of `ω(Δ)` for `Δ = 2, 4, …, 24` are `+,-,-,+,+,-,-,+,+,-,-,+`. -/
theorem omega_ledger : (List.range 12).map (fun k => omega (2 * (k + 1))) =
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1] := by
  decide

/-- Section 11: the tower `e^{iπ/4} → i → -1` of squares, and the powers `12` and `24` of
`e^{iπ/4}`. -/
theorem weil_tower : Complex.exp (Real.pi / 4 * Complex.I) ^ 2 = Complex.I ∧
    Complex.I ^ 2 = -1 ∧ Complex.exp (Real.pi / 4 * Complex.I) ^ 12 = -1 ∧
    Complex.exp (Real.pi / 4 * Complex.I) ^ 24 = 1 := by
  have h : Complex.exp (Real.pi / 4 * Complex.I) ^ 2 = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1; push_cast; ring
  refine ⟨h, Complex.I_sq, ?_, ?_⟩
  · rw [show 12 = 2 * 6 from rfl, pow_mul, h, show 6 = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  · rw [show 24 = 2 * 12 from rfl, pow_mul, h, show 12 = 2 * 6 from rfl, pow_mul, Complex.I_sq]
    norm_num

/-- `ω` is not a homomorphism, although the class of its defect `β` is zero (`floor_isGCob`). -/
theorem omega_not_hom : ¬ ∀ q₁ q₂ : ℤ,
    omega (2 * (q₁ + q₂)) = omega (2 * q₁) * omega (2 * q₂) := fun h =>
  absurd (h 3 3) (by decide)

end HouseholderSeam
