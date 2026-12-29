/-
"A Mapping Calculus for the Hyperbolic Atlas", Section 8: the composition table.

The file proves the entries of the table that are identities between coordinates or between numbers.
M1 adds a last coordinate `0`. It commutes with the substitution N1 of M3. It does not commute
with the substitution N3 of M5, which multiplies the last coordinate by `i`, but it does when the
new coordinate is added before the last one. The reflections `s ↦ 2ρ - s` of two spaces with
different `ρ` differ by a translation. This is why M4 commutes with neither M1 nor M2. The weight
`(p - q) / 2` that M7 attaches to a form of signature `(p, q)` is changed by M1, M2, M3 and M5,
and it is the same at the two ends of a Hopf map. The Hopf map `(a, b) ↦ (|a|² - |b|², 2 a b̄)`
of M6 maps unit vectors to unit vectors, is constant on the orbits of the unit scalars, is
compatible with a change of the field, and has a real form after a Wick rotation.
-/
import AtlasMapping.Square
import Mathlib.Analysis.Quaternion

namespace AtlasMapping

open Matrix Complex

/-! ### M1 with M3 and M5 -/

/-- `ι_n` of Section 3.1 on coordinates: add a last coordinate `0`. -/
def addLast {n : ℕ} (z : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.snoc z 0

/-- Add the coordinate `0` before the last coordinate: `ι_n` followed by the swap of the last two
coordinates. -/
def addBeforeLast {n : ℕ} (z : Fin (n + 1) → ℂ) : Fin (n + 2) → ℂ :=
  Fin.snoc (addLast (Fin.init z)) (z (Fin.last n))

theorem addLast_castSucc {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : addLast z i.castSucc = z i :=
  Fin.snoc_castSucc (α := fun _ => ℂ) 0 z i

theorem addLast_last {n : ℕ} (z : Fin n → ℂ) : addLast z (Fin.last n) = 0 :=
  Fin.snoc_last (α := fun _ => ℂ) 0 z

theorem addBeforeLast_last {n : ℕ} (z : Fin (n + 1) → ℂ) :
    addBeforeLast z (Fin.last (n + 1)) = z (Fin.last n) :=
  Fin.snoc_last (α := fun _ => ℂ) _ _

theorem addBeforeLast_castSucc_last {n : ℕ} (z : Fin (n + 1) → ℂ) :
    addBeforeLast z (Fin.last n).castSucc = 0 :=
  (Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _).trans (addLast_last _)

theorem addBeforeLast_castSucc_castSucc {n : ℕ} (z : Fin (n + 1) → ℂ) (k : Fin n) :
    addBeforeLast z k.castSucc.castSucc = z k.castSucc :=
  (Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _).trans (addLast_castSucc _ k)

/-- `addBeforeLast` is `addLast` followed by the swap of the last two coordinates. -/
theorem addBeforeLast_eq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    addBeforeLast z = addLast z ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
  funext i
  rw [Function.comp_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Equiv.swap_apply_right, addLast_castSucc, addBeforeLast_last]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Equiv.swap_apply_left, addLast_last, addBeforeLast_castSucc_last]
    · have h1 : k.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h =>
        (Fin.castSucc_lt_last k).ne (Fin.castSucc_injective _ h)
      have h2 : k.castSucc.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, addLast_castSucc, addBeforeLast_castSucc_castSucc]

theorem N1_diag_castSucc {n : ℕ} (i : Fin (n + 2)) :
    (Fin.cons 1 fun _ => I : Fin (n + 3) → ℂ) i.castSucc =
      (Fin.cons 1 fun _ => I : Fin (n + 2) → ℂ) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]

/-- **Section 8**, M1 and M3 commute: `N1 ∘ ι_n = ι_n ∘ N1`. -/
theorem N1_addLast {n : ℕ} (z : Fin (n + 2) → ℂ) :
    N1 (n + 1) *ᵥ addLast z = addLast (N1 n *ᵥ z) := by
  funext i
  rw [N1, mulVec_diagonal]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [addLast_last, addLast_last, mul_zero]
  · rw [addLast_castSucc, addLast_castSucc, N1, mulVec_diagonal, N1_diag_castSucc]

/-- **Section 8**, M1 and M5: after `ι_n` the substitution N3 multiplies the new coordinate, which
is `0`, so `N3 ∘ ι_n = ι_n`. -/
theorem N3_addLast {n : ℕ} (z : Fin (n + 2) → ℂ) : N3 (n + 1) *ᵥ addLast z = addLast z := by
  funext i
  rw [N3, mulVec_diagonal]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [addLast_last, mul_zero]
  · rw [Fin.snoc_castSucc (α := fun _ => ℂ), one_mul]

/-- **Section 8**, M1 and M5 do not commute as they stand: `N3 ∘ ι_n ≠ ι_n ∘ N3`. -/
theorem N3_addLast_ne (n : ℕ) :
    ∃ z : Fin (n + 2) → ℂ, N3 (n + 1) *ᵥ addLast z ≠ addLast (N3 n *ᵥ z) := by
  refine ⟨fun _ => 1, fun h => ?_⟩
  have h1 := congrFun h (Fin.last (n + 1)).castSucc
  rw [N3_addLast, addLast_castSucc, addLast_castSucc, N3, mulVec_diagonal, snoc_last',
    mul_one] at h1
  have h2 := congrArg Complex.im h1
  rw [one_im, I_im] at h2
  exact zero_ne_one h2

/-- **Section 8**, M1 and M5 commute after the swap of the last two coordinates:
`N3 ∘ (σ ι_n) = (σ ι_n) ∘ N3`. -/
theorem N3_addBeforeLast {n : ℕ} (z : Fin (n + 2) → ℂ) :
    N3 (n + 1) *ᵥ addBeforeLast z = addBeforeLast (N3 n *ᵥ z) := by
  funext i
  rw [N3, mulVec_diagonal]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last (α := fun _ => ℂ), addBeforeLast_last, addBeforeLast_last, N3,
      mulVec_diagonal, snoc_last']
  · rw [Fin.snoc_castSucc (α := fun _ => ℂ), one_mul]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [addBeforeLast_castSucc_last, addBeforeLast_castSucc_last]
    · rw [addBeforeLast_castSucc_castSucc, addBeforeLast_castSucc_castSucc, N3, mulVec_diagonal,
        Fin.snoc_castSucc (α := fun _ => ℂ), one_mul]

theorem Q_eq_sum {n : ℕ} (v : Fin (n + 2) → ℂ) : Q v = ∑ i, v i ^ 2 - 2 * v 0 ^ 2 := by
  rw [Q, Fin.sum_univ_succ fun i => v i ^ 2]
  ring

/-- The swap of the last two coordinates keeps the form `Q` and the base point `(1, 0, …, 0)`: it
is an isometry of `ℍⁿ⁺¹` that fixes the base point. -/
theorem Q_swap {n : ℕ} (v : Fin (n + 3) → ℂ) :
    Q (v ∘ Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2))) = Q v ∧
      (Pi.single 0 1 : Fin (n + 3) → ℂ) ∘
          Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) = Pi.single 0 1 := by
  have h1 : (0 : Fin (n + 3)) ≠ (Fin.last (n + 1)).castSucc := by
    rw [Ne, Fin.ext_iff]
    simp
  have h2 : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
    rw [Ne, Fin.ext_iff]
    simp
  have h0 : Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne h1 h2
  constructor
  · rw [Q_eq_sum, Q_eq_sum, Function.comp_apply, h0]
    exact congrArg (· - 2 * v 0 ^ 2) (Equiv.sum_comp _ fun i => v i ^ 2)
  · funext i
    rw [Function.comp_apply]
    by_cases hi : i = 0
    · rw [hi, h0]
    · have h3 : Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) i ≠ 0 := fun h =>
        hi ((Equiv.injective _) (h.trans h0.symm))
      rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne h3]

/-- Both ways of adding a coordinate `0` keep the form `Q`, so both map the quadric `{Q = -1}` of
`ℍⁿ` into that of `ℍⁿ⁺¹`. -/
theorem Q_addLast {n : ℕ} (z : Fin (n + 2) → ℂ) :
    Q (addLast z) = Q z ∧ Q (addBeforeLast z) = Q z := by
  have h0 : addLast z 0 = z 0 := addLast_castSucc z 0
  have h1 (i : Fin (n + 1)) : addLast z i.castSucc.succ = z i.succ := addLast_castSucc z i.succ
  have h2 : addLast z (Fin.last (n + 1)).succ = 0 := addLast_last z
  have h : Q (addLast z) = Q z := by
    rw [Q, Q, Fin.sum_univ_castSucc, h0, h2]
    simp only [h1]
    ring
  exact ⟨h, by rw [addBeforeLast_eq, (Q_swap _).1, h]⟩

/-! ### M4 with M1 and M2 -/

/-- The reflection `s ↦ 2ρ - s` of the hyperbolic space of dimension `n` over a field of real
dimension `d`, with `ρ = rhoField d n`. -/
noncomputable def RF (d n : ℕ) : Equiv.Perm ℂ := Equiv.subLeft (2 * (rhoField d n : ℂ))

theorem RF_apply (d n : ℕ) (s : ℂ) : RF d n s = (d : ℂ) * (n - 1) + 2 * (d - 1) - s := by
  rw [RF, Equiv.subLeft_apply, rhoField]
  push_cast
  ring

/-- Over `ℝ` this is the reflection `R n` of Definition 5.2. -/
theorem RF_one (n : ℕ) : RF 1 n = R n := by
  ext s
  rw [RF_apply, R_apply]
  push_cast
  ring

/-- **Section 8**, M1 and M4 do not commute: on the ladder over a field of dimension `d` the
reflections of two neighbors differ by the translation `s ↦ s + d`. -/
theorem RF_succ (d n : ℕ) (s : ℂ) : RF d (n + 1) (RF d n s) = s + d := by
  rw [RF_apply, RF_apply]
  push_cast
  ring

/-- **Section 8**, M2 and M4 do not commute: the reflections of `ℍⁿ_ℝ ⊂ ℍⁿ_ℂ ⊂ ℍⁿ_ℍ` and
of `ℍ²_ℍ ⊂ ℍ²_𝕆` differ by the translations by `n + 1`, `2n + 2` and `12`. -/
theorem RF_field (n : ℕ) (s : ℂ) :
    RF 2 n (RF 1 n s) = s + (n + 1) ∧ RF 4 n (RF 2 n s) = s + (2 * n + 2) ∧
      RF 8 2 (RF 4 2 s) = s + 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [RF_apply, RF_apply] <;> push_cast <;> ring

/-! ### The weight of M7 -/

/-- **Section 3.7**: the weight `(p - q) / 2` of the Gaussian theta kernel of a form with `p`
positive and `q` negative squares. -/
noncomputable def weight (p q : ℕ) : ℝ := ((p : ℝ) - q) / 2

/-- For signature `(n, 1)` the weight is `ρ_n`. -/
theorem weight_hyp (n : ℕ) : weight n 1 = rho n := by
  rw [weight, rho, Nat.cast_one]

/-- **Section 8**, the row of M7. The form of `ℍⁿ` over a field of dimension `d` has signature
`(dn, d)` and the weight `d(n - 1)/2`. M1 raises the weight by `d / 2`, M2 doubles it, M3 turns
`(dn, d)` into `(0, dn + d)` and M5 turns `(p + 1, q)` into `(p, q + 1)`, which lowers the weight
by `1`. At the two ends of a Hopf map, `ℍ²` over the field and `ℍ^{d+1}` over `ℝ`, the weight is
`d / 2`. -/
theorem weight_table (d n p q : ℕ) :
    weight (d * n) d = d * ((n : ℝ) - 1) / 2 ∧
      weight (d * (n + 1)) d - weight (d * n) d = d / 2 ∧
      weight (2 * d * n) (2 * d) = 2 * weight (d * n) d ∧
      weight 0 (d * n + d) = -(d * ((n : ℝ) + 1) / 2) ∧
      weight p (q + 1) = weight (p + 1) q - 1 ∧
      weight (d * 2) d = d / 2 ∧ weight (d + 1) 1 = d / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [weight] <;> push_cast <;> ring

/-! ### The Hopf map of M6 -/

section Hopf

variable {F : Type*} [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F] [CStarRing F]

/-- **Section 3.6**, the Hopf map on coordinates: `(a, b) ↦ (|a|² - |b|², 2 a b̄)`, from `F²`
to `ℝ ⊕ F`. -/
noncomputable def hopf (a b : F) : ℝ × F :=
  (‖a‖ ^ 2 - ‖b‖ ^ 2, (2 : ℝ) • (a * star b))

theorem norm_hopf_snd (a b : F) : ‖(hopf a b).2‖ = 2 * ‖a‖ * ‖b‖ := by
  rw [hopf, norm_smul, norm_mul, norm_star, Real.norm_ofNat, mul_assoc]

/-- The Hopf map sends the unit sphere of `F²` to the unit sphere of `ℝ ⊕ F`. -/
theorem hopf_sphere (a b : F) :
    (hopf a b).1 ^ 2 + ‖(hopf a b).2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 := by
  rw [norm_hopf_snd, hopf]
  ring

/-- **Section 8**, M4 and M6: the Hopf map is constant on the orbits of the unit scalars. -/
theorem hopf_mul_unit (a b q : F) (hq : q * star q = 1) : hopf (a * q) (b * q) = hopf a b := by
  have h1 : ‖q‖ = 1 := by
    have h := congrArg norm hq
    rw [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg q]
  rw [hopf, hopf, norm_mul, norm_mul, h1, mul_one, mul_one, star_mul, mul_assoc a,
    ← mul_assoc q, hq, one_mul]

/-- **Section 8**, M5 and M6: after the Wick rotation of `b` the Hopf map is `(t, i w)` with
the real map `(t, w) = (|a|² + |b|², 2 a b̄)`, and this map sends `|a|² - |b|² = 1` into
`t² - |w|² = 1`. -/
theorem hopf_wick (a b : F) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 - ‖(hopf a b).2‖ ^ 2 = (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 := by
  rw [norm_hopf_snd]
  ring

omit [CStarRing F] in
/-- **Section 8**, M2 and M6: a homomorphism of fields that keeps the norm carries the Hopf map of
the smaller field to the Hopf map of the larger one. -/
theorem hopf_map {F' : Type*} [NormedDivisionRing F'] [NormedAlgebra ℝ F'] [StarRing F']
    (φ : F →⋆ₐ[ℝ] F') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (a b : F) :
    hopf (φ a) (φ b) = ((hopf a b).1, φ (hopf a b).2) := by
  rw [hopf, hopf, hφ, hφ, map_smul, map_mul, map_star]

end Hopf

/-- The Hopf map is defined over `ℝ`, `ℂ` and the quaternions, and the statements above hold
there. -/
example (a b : ℝ) (c e : ℂ) (p q : Quaternion ℝ) :
    (hopf a b).1 ^ 2 + ‖(hopf a b).2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 ∧
      (hopf c e).1 ^ 2 + ‖(hopf c e).2‖ ^ 2 = (‖c‖ ^ 2 + ‖e‖ ^ 2) ^ 2 ∧
      (hopf p q).1 ^ 2 + ‖(hopf p q).2‖ ^ 2 = (‖p‖ ^ 2 + ‖q‖ ^ 2) ^ 2 :=
  ⟨hopf_sphere a b, hopf_sphere c e, hopf_sphere p q⟩

end AtlasMapping
