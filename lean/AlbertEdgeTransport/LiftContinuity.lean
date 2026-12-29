/-
Section 6.8 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": the mixed jet of
Theorem 6.15 needs a lift that is continuous at `(e, e)`. The conditions (L) and (L₀) alone do not
give it.

This file constructs a lift on a neighbourhood of `(e, e)` with (L) and (L₀) whose pair transport is
not continuous along the curves of the theorem. Every derivation `Z ≠ 0` has a period: by the
compactness of `F₄` some `exp(n Z)` with `n ‖Z‖ ≥ r` is the exponential of a derivation `Y` in the
chart of radius `r`, and then `W = n Z - Y ≠ 0` commutes with `Z` and `exp W = 1`. With the least
such `n`, and after halving `W` as long as its exponential is `1`, the period `V(Z)` is
determined by `Z`, so that it is equivariant and odd. The lift is `Z + V(Z)` for `Z = Log 𝒰(q, k)`.
Half of the period gives an involution that is not `1`, and this has distance at least `2` from
`1`; so the compact factor with `2 c₅₂/3 = 1/2` does not tend to `1`.
-/
import AlbertEdgeTransport.PairTransport

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Filter Topology
open NormedSpace (exp)
open scoped RealInnerProductSpace

local notation "𝔼" => J →L[ℝ] J

/-- The chart of radius `r` in the derivations. -/
def ballC (r : ℝ) : Set 𝔼 := Metric.ball 0 r ∩ derC

lemma mem_ballC {r : ℝ} {Z : 𝔼} : Z ∈ ballC r ↔ ‖Z‖ < r ∧ Z ∈ derC := by
  rw [ballC, Set.mem_inter_iff, mem_ball_zero_iff]; rfl

lemma star_of_derC {Z : 𝔼} (hZ : Z ∈ derC) : star Z = -Z :=
  ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => by
    have h : ⟪Z x, y⟫ = -⟪x, Z y⟫ := DerJ.inner_left (D := Z.toLinearMap) hZ x y
    rw [star_inner, _root_.neg_apply, inner_neg_left, h, neg_neg]

lemma exp_add_comm {A C : 𝔼} (h : Commute A C) : exp (A + C) = exp A * exp C := by
  let := NormedAlgebra.restrictScalars ℚ ℝ 𝔼
  exact NormedSpace.exp_add_of_commute h

section period

variable {r : ℝ}

/-- The multiple `n` in the construction of the period (zero for `Z = 0`). -/
noncomputable def perN (r : ℝ) (Z : 𝔼) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ r ≤ n * ‖Z‖ ∧ ∃ Y ∈ ballC r, exp Y = exp ((n : ℝ) • Z)}

/-- The period `n Z - Y`. -/
noncomputable def perW (r : ℝ) (Z : 𝔼) : 𝔼 :=
  (perN r Z : ℝ) • Z - Function.invFunOn exp (ballC r) (exp ((perN r Z : ℝ) • Z))

/-- The number of the halvings. -/
noncomputable def perJ (r : ℝ) (Z : 𝔼) : ℕ :=
  sInf {j : ℕ | exp ((1 / 2 : ℝ) ^ (j + 1) • perW r Z) ≠ 1}

/-- The period `V(Z)`. -/
noncomputable def perV (r : ℝ) (Z : 𝔼) : 𝔼 := (1 / 2 : ℝ) ^ perJ r Z • perW r Z

lemma perN_spec (hB : IsLogChart (ballC r)) (Z : 𝔼) :
    ∃ Y ∈ ballC r, exp Y = exp ((perN r Z : ℝ) • Z) := by
  rcases Set.eq_empty_or_nonempty
    {n : ℕ | 1 ≤ n ∧ r ≤ n * ‖Z‖ ∧ ∃ Y ∈ ballC r, exp Y = exp ((n : ℝ) • Z)} with h | h
  · refine ⟨0, hB.zero_mem, ?_⟩
    rw [perN, h, Nat.sInf_empty, Nat.cast_zero, zero_smul]
  · exact (Nat.sInf_mem h).2.2

/-- The period is natural for the isometries of the operators that respect the exponential and the
derivations. -/
lemma perV_map (hB : IsLogChart (ballC r)) {T S : 𝔼 → 𝔼} (hS : ∀ Z, T (S Z) = Z)
    (hS' : ∀ Z, S (T Z) = Z) (ha : ∀ Z Y, T (Z - Y) = T Z - T Y)
    (hs : ∀ (c : ℝ) Z, T (c • Z) = c • T Z) (hn : ∀ Z, ‖T Z‖ = ‖Z‖)
    (he : ∀ Z, exp (T Z) = T (exp Z)) (h1 : T 1 = 1) (hd : ∀ Z, T Z ∈ derC ↔ Z ∈ derC) (Z : 𝔼) :
    perV r (T Z) = T (perV r Z) := by
  have hb : ∀ Y, T Y ∈ ballC r ↔ Y ∈ ballC r := fun Y => by rw [mem_ballC, mem_ballC, hn, hd]
  have hi : Function.Injective T := fun a b h => by rw [← hS' a, h, hS']
  have hex : ∀ A, (∃ Y ∈ ballC r, exp Y = T A) ↔ ∃ Y ∈ ballC r, exp Y = A := fun A => by
    constructor
    · rintro ⟨Y, hY, h⟩
      refine ⟨S Y, (hb _).1 (by rwa [hS]), hi ?_⟩
      rw [← he, hS, h]
    · rintro ⟨Y, hY, h⟩
      exact ⟨T Y, (hb Y).2 hY, by rw [he, h]⟩
  have hN : perN r (T Z) = perN r Z := by
    refine congrArg sInf (Set.ext fun n => ?_)
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [hn, ← hs, he, hex]
  have hinv : ∀ A, (∃ Y ∈ ballC r, exp Y = A) → Function.invFunOn exp (ballC r) (T A) =
      T (Function.invFunOn exp (ballC r) A) := fun A h => by
    have h2 := Function.invFunOn_pos h
    have h3 := Function.invFunOn_pos ((hex A).2 h)
    exact hB.injOn h3.1 ((hb _).2 h2.1) (by rw [h3.2, he, h2.2])
  have hW : perW r (T Z) = T (perW r Z) := by
    rw [perW, perW, hN, ha, ← hs, he, hinv _ (perN_spec hB Z)]
  have hJ : perJ r (T Z) = perJ r Z := by
    refine congrArg sInf (Set.ext fun j => ?_)
    change exp _ ≠ 1 ↔ exp _ ≠ 1
    rw [hW, ← hs, he, ne_eq, ne_eq, ← hi.eq_iff (a := exp _), h1]
  rw [perV, perV, hJ, hW, hs]

/-- The derivation `Y` in the chart. -/
lemma perN_inv (hB : IsLogChart (ballC r)) (Z : 𝔼) :
    ∃ Y ∈ ballC r, exp Y = exp ((perN r Z : ℝ) • Z) ∧ perW r Z = (perN r Z : ℝ) • Z - Y :=
  ⟨_, (Function.invFunOn_pos (perN_spec hB Z)).1, (Function.invFunOn_pos (perN_spec hB Z)).2, rfl⟩

/-- An operator that commutes with all `exp(t Z)` commutes with `Z`. -/
lemma commute_of_exp {Z Y : 𝔼} (h : ∀ t : ℝ, exp (t • Z) * Y = Y * exp (t • Z)) :
    Commute Z Y := by
  have h1 : HasDerivAt (fun t : ℝ => exp (t • Z)) Z 0 := by
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z (0 : ℝ)
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h2
  have h3 := h1.mul_const Y
  have h4 := h1.const_mul Y
  rw [funext h] at h3
  exact h3.unique h4

lemma neg_exp_mul (Z : 𝔼) : exp (-Z) * exp Z = 1 := (expU Z).4

lemma exp_mul_neg_exp (Z : 𝔼) : exp Z * exp (-Z) = 1 := (expU Z).3

/-- `V(Z)` is a derivation, it commutes with `Z`, and its exponential is `1`. -/
lemma perV_props (hB : IsLogChart (ballC r)) {Z : 𝔼} (hZ : Z ∈ derC) :
    perV r Z ∈ derC ∧ Commute Z (perV r Z) ∧ exp (perV r Z) = 1 := by
  obtain ⟨Y, hY, h1, h2⟩ := perN_inv hB Z
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = perN r Z := ⟨_, rfl⟩
  rw [← hn] at h1 h2
  have h3 : Commute Z Y := commute_of_exp fun t => by
    obtain ⟨g, hg⟩ := exp_mem_F4 (derC.smul_mem t hZ)
    have h4 : F4.toCLM g * Y * F4.toCLM g⁻¹ = Y := by
      refine hB.injOn (hB.conj g Y hY) hY ?_
      rw [exp_conj, h1, hg, ← exp_add_comm, add_comm,
        exp_add_comm, mul_assoc, ← hg, ← toCLM_mul, mul_inv_cancel, toCLM_one,
        mul_one]
      · exact ((Commute.refl Z).smul_left n).smul_right t
      · exact ((Commute.refl Z).smul_left t).smul_right n
    have h5 : F4.toCLM g⁻¹ * F4.toCLM g = 1 := by rw [← toCLM_mul, inv_mul_cancel, toCLM_one]
    rw [← hg]
    conv_rhs => rw [← h4]
    rw [mul_assoc, h5, mul_one]
  have h6 : Commute Z (perW r Z) := by
    rw [h2]; exact ((Commute.refl Z).smul_right n).sub_right h3
  have h7 : exp (perW r Z) = 1 := by
    rw [h2, sub_eq_add_neg, exp_add_comm ((h3.smul_left n).neg_right), ← h1]
    exact exp_mul_neg_exp Y
  have h8 : perW r Z ∈ derC := by
    rw [h2]; exact sub_mem (derC.smul_mem _ hZ) (mem_ballC.1 hY).2
  refine ⟨derC.smul_mem _ h8, h6.smul_right _, ?_⟩
  rw [perV]
  rcases Nat.eq_zero_or_pos (perJ r Z) with h | h
  · rw [h, pow_zero, one_smul, h7]
  · by_contra h9
    have h10 : perJ r Z ≤ perJ r Z - 1 := Nat.sInf_le (by
      change exp _ ≠ 1
      rwa [Nat.sub_add_cancel h])
    omega

/-- The exponentials `exp(n Z)` return to the chart. -/
lemma recurrence (hB : IsLogChart (ballC r)) {Z : 𝔼} (hZ : Z ∈ derC) (h0 : Z ≠ 0) :
    {n : ℕ | 1 ≤ n ∧ r ≤ n * ‖Z‖ ∧ ∃ Y ∈ ballC r, exp Y = exp ((n : ℝ) • Z)}.Nonempty := by
  obtain ⟨N, hN⟩ := exists_nat_ge (r / ‖Z‖)
  have hz := norm_pos_iff.2 h0
  rw [div_le_iff₀ hz] at hN
  obtain ⟨M, hM⟩ : ∃ M, M = N + 1 := ⟨_, rfl⟩
  have hM' : r ≤ M * ‖Z‖ := by rw [hM]; push_cast; nlinarith
  have hg : ∀ t : ℝ, ∃ g : F4, F4.toCLM g = exp (t • Z) := fun t => exp_mem_F4 (derC.smul_mem t hZ)
  obtain ⟨O, hO, h1⟩ := hB.image
  have h2 : (1 : 𝔼) ∈ O := by
    rw [← toCLM_one, h1]; exact ⟨0, hB.zero_mem, by rw [NormedSpace.exp_zero, toCLM_one]⟩
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 hO 1 h2
  obtain ⟨a, -, φ, hφ, h4⟩ := isCompact_range_toCLM.tendsto_subseq
    (x := fun k : ℕ => exp (((k * M : ℕ) : ℝ) • Z)) fun k => by
      obtain ⟨g, hg⟩ := hg ((k * M : ℕ) : ℝ); exact ⟨g, hg⟩
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 h4.cauchySeq ε hε
  have h5 := hK (K + 1) (by omega) K le_rfl
  have h6 : φ K < φ (K + 1) := hφ (Nat.lt_succ_self K)
  obtain ⟨m, hm⟩ : ∃ m, φ (K + 1) = φ K + m := ⟨φ (K + 1) - φ K, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have h7 : exp (((m * M : ℕ) : ℝ) • Z) - 1 = exp (-(((φ K * M : ℕ) : ℝ) • Z)) *
      (exp (((φ (K + 1) * M : ℕ) : ℝ) • Z) - exp (((φ K * M : ℕ) : ℝ) • Z)) := by
    rw [mul_sub, neg_exp_mul, ← neg_smul, ← exp_add_comm
      (((Commute.refl Z).smul_left _).smul_right _), ← add_smul, hm]
    congr 3; push_cast; ring
  obtain ⟨g, hg1⟩ := hg (((m * M : ℕ) : ℝ))
  obtain ⟨g', hg2⟩ := hg (-((φ K * M : ℕ) : ℝ))
  refine ⟨m * M, by rw [hM]; exact Nat.mul_pos hm1 (Nat.succ_pos N), ?_, ?_⟩
  · push_cast
    have h8 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h9 : (0 : ℝ) ≤ M * ‖Z‖ := by positivity
    nlinarith
  · rw [← hg1, ← h1, hg1]
    refine h3 ?_
    rw [mem_ball_iff_norm, h7, ← neg_smul, ← hg2]
    refine (norm_mul_le _ _).trans_lt ?_
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at h5
    calc _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right (F4.norm_toCLM_le g') (norm_nonneg _)
      _ < ε := by rw [one_mul]; exact h5

/-- For `Z ≠ 0` half of the period does not have the exponential `1`, and its exponential has
distance at least `2` from `1`. -/
lemma perV_half (hB : IsLogChart (ballC r)) (hr : 0 < r) {Z : 𝔼} (hZ : Z ∈ derC) (h0 : Z ≠ 0) :
    2 ≤ ‖exp ((1 / 2 : ℝ) • perV r Z) - 1‖ := by
  obtain ⟨Y, hY, h1, h2⟩ := perN_inv hB Z
  have h3 : r ≤ perN r Z * ‖Z‖ := (Nat.sInf_mem (recurrence hB hZ h0)).2.1
  have h4 : perW r Z ≠ 0 := fun h => by
    rw [h2, sub_eq_zero] at h
    have h5 := (mem_ballC.1 hY).1
    rw [← h, norm_smul, Real.norm_natCast] at h5
    exact absurd h5 (not_lt.2 h3)
  have h5 : perW r Z ∈ derC := by
    rw [h2]; exact sub_mem (derC.smul_mem _ hZ) (mem_ballC.1 hY).2
  have h6 : {j : ℕ | exp ((1 / 2 : ℝ) ^ (j + 1) • perW r Z) ≠ 1}.Nonempty := by
    have h7 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * ‖perW r Z‖) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const ‖perW r Z‖
      rwa [zero_mul] at this
    obtain ⟨j, hj⟩ := (h7.eventually (gt_mem_nhds hr)).exists
    refine ⟨j, fun h => ?_⟩
    have h8 : (1 / 2 : ℝ) ^ (j + 1) • perW r Z ∈ ballC r := mem_ballC.2
      ⟨by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact hj, derC.smul_mem _ h5⟩
    have h9 := hB.injOn h8 hB.zero_mem (by rw [h, NormedSpace.exp_zero])
    exact h4 ((smul_eq_zero.1 h9).resolve_left (by positivity))
  have h7 : exp ((1 / 2 : ℝ) • perV r Z) ≠ 1 := by
    have h8 := Nat.sInf_mem h6
    change exp ((1 / 2 : ℝ) ^ (perJ r Z + 1) • perW r Z) ≠ 1 at h8
    rwa [perV, smul_smul, ← pow_succ']
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = exp ((1 / 2 : ℝ) • perV r Z) := ⟨_, rfl⟩
  have h8 : σ * σ = 1 := by
    rw [hσ, ← exp_add_comm (Commute.refl _), ← add_smul]
    norm_num
    exact (perV_props hB hZ).2.2
  rw [← hσ] at h7 ⊢
  have h9 : (σ - 1) * (σ - 1) = -((2 : ℝ) • (σ - 1)) := by
    rw [sub_mul, mul_sub, h8, mul_one, one_mul]; module
  have h10 := norm_mul_le (σ - 1) (σ - 1)
  rw [h9, norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two] at h10
  exact le_of_mul_le_mul_right h10 (norm_pos_iff.2 (sub_ne_zero.2 h7))

lemma perV_zero (hB : IsLogChart (ballC r)) (hr : 0 < r) : perV r (0 : 𝔼) = 0 := by
  obtain ⟨Y, hY, h1, h2⟩ := perN_inv hB 0
  have h3 : perN r (0 : 𝔼) = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun n hn => ?_))
    have := hn.2.1
    rw [norm_zero, mul_zero] at this
    exact absurd hr (not_lt.2 this)
  rw [h3, Nat.cast_zero, zero_smul] at h1 h2
  rw [perV, h2, hB.injOn hY hB.zero_mem h1, sub_zero, smul_zero]

/-- The period is equivariant. -/
lemma perV_conj (hB : IsLogChart (ballC r)) (g : F4) (Z : 𝔼) :
    perV r (F4.toCLM g * Z * F4.toCLM g⁻¹) = F4.toCLM g * perV r Z * F4.toCLM g⁻¹ := by
  have h1 : ∀ g : F4, F4.toCLM g⁻¹ * F4.toCLM g = 1 := fun g => by
    rw [← toCLM_mul, inv_mul_cancel, toCLM_one]
  have h2 : ∀ g : F4, F4.toCLM g * F4.toCLM g⁻¹ = 1 := fun g => by
    rw [← toCLM_mul, mul_inv_cancel, toCLM_one]
  have h3 : ∀ Z, F4.toCLM g * (F4.toCLM g⁻¹ * Z * F4.toCLM g) * F4.toCLM g⁻¹ = Z := fun Z => by
    calc _ = (F4.toCLM g * F4.toCLM g⁻¹) * Z * (F4.toCLM g * F4.toCLM g⁻¹) := by
          simp only [mul_assoc]
      _ = Z := by rw [h2, one_mul, mul_one]
  have h4 : ∀ Z, F4.toCLM g⁻¹ * (F4.toCLM g * Z * F4.toCLM g⁻¹) * F4.toCLM g = Z := fun Z => by
    calc _ = (F4.toCLM g⁻¹ * F4.toCLM g) * Z * (F4.toCLM g⁻¹ * F4.toCLM g) := by
          simp only [mul_assoc]
      _ = Z := by rw [h1, one_mul, mul_one]
  have h5 : ∀ (g : F4) Z, Z ∈ derC → F4.toCLM g * Z * F4.toCLM g⁻¹ ∈ derC := fun g Z h x y => by
    change g (Z (g⁻¹ (x * y))) = g (Z (g⁻¹ x)) * y + x * g (Z (g⁻¹ y))
    rw [F4.map_mul, mem_derC.1 h, map_add, F4.map_mul, F4.map_mul, F4.apply_inv, F4.apply_inv]
  refine perV_map hB (T := fun Z => F4.toCLM g * Z * F4.toCLM g⁻¹)
    (S := fun Z => F4.toCLM g⁻¹ * Z * F4.toCLM g) h3 h4 (fun Z Y => by rw [mul_sub, sub_mul])
    (fun c Z => by rw [mul_smul_comm, smul_mul_assoc]) (fun Z => ?_) (exp_conj g)
    (by rw [mul_one, h2]) (fun Z => ⟨fun h => ?_, h5 g Z⟩) Z
  · refine le_antisymm (norm_conj_le g Z) ?_
    have h := norm_conj_le g⁻¹ (F4.toCLM g * Z * F4.toCLM g⁻¹)
    rwa [inv_inv, h4] at h
  · have h' := h5 g⁻¹ _ h
    rwa [inv_inv, h4] at h'

/-- The period is odd. -/
lemma perV_neg (hB : IsLogChart (ballC r)) {Z : 𝔼} (hZ : Z ∈ derC) :
    perV r (-Z) = -perV r Z := by
  have h1 : ∀ Z : 𝔼, Z ∈ derC → star Z ∈ derC := fun Z h => by
    rw [star_of_derC h]; exact neg_mem h
  have h := perV_map hB (T := star) (S := star) star_star star_star star_sub
    (fun c Z => by rw [star_smul, star_trivial]) norm_star (fun Z => (star_exp' Z).symm)
    (star_one _) (fun Z => ⟨fun h => by simpa using h1 _ h, h1 Z⟩) Z
  rwa [star_of_derC hZ, star_of_derC (perV_props hB hZ).1] at h

end period

/-- If `exp_J(a)` and `exp_J(b)` have commuting multiplications, then so do `a` and `b`. -/
lemma br_eq_zero_of_flat {a b : J} (h : Commute (L (expJ a)) (L (expJ b))) : br a b = 0 := by
  obtain ⟨g, d, d', h1, h2⟩ := (commute_iff_frame _ _).1 h
  have h3 := logJ_of h1
  have h4 := logJ_of h2
  rw [logJ_expJ] at h3 h4
  rw [br_eq]
  exact sub_eq_zero.2 ((commute_iff_frame a b).2 ⟨g, _, _, h3, h4⟩)

/-- Two elements of `V` whose multiplications do not commute. -/
lemma exists_br_ne : ∃ u v : V, br (u : J) v ≠ 0 := by
  refine ⟨⟨diag ![1, -1, 0], mem_V.2 ?_⟩, ⟨cell 2 1, mem_V.2 ?_⟩, fun h => ?_⟩
  · simp [tr_diag, Fin.sum_univ_three]
  · rw [AlbertPairChannels.tr_eq]; simp
  · have h1 := congrArg (fun x : J => (x.en 2).re) (LinearMap.congr_fun h (diag ![1, 0, 0]))
    rw [br_apply, mul_comm (cell 2 1) (diag _), diag_mul_diag, mul_comm (cell 2 1) (diag _)] at h1
    simp [en_diag_mul] at h1

/-- **Theorem 6.15** needs a continuous lift. There is a lift `ξ` on a neighbourhood of `(e, e)`
with (L) and (L₀), and there are `u, v` in `V`, such that for `c = (0, 0, 3/4)` and every `s ≠ 0`
the map `t ↦ Γ_c(exp_J(s u), exp_J(t v))` is not continuous at `t = 0`. So the mixed derivative of
the theorem does not exist; the function `mix`, which puts zero for a derivative that does not
exist, is not the right side either. -/
theorem lift_continuity_needed : ∃ (D : Set (J × J)) (ξ : J → J → 𝔼), IsLift D ξ ∧
    D ∈ 𝓝 ((1 : J), (1 : J)) ∧ ∃ u v : V,
    (∀ s : ℝ, s ≠ 0 → ¬ ContinuousAt
      (fun t : ℝ => Gam 0 0 (3 / 4) ξ (expJ (s • (u : J))) (expJ (t • (v : J)))) 0) ∧
    mix (fun p => Gam 0 0 (3 / 4) ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) ≠
      (0 : ℝ) • toC (Biso1 (projR 0 (u ⊗ₜ v))) + (0 : ℝ) • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        (3 / 4 : ℝ) • toC (Biso52 (projR 2 (u ⊗ₜ v))) := by
  obtain ⟨r, hr, hB'⟩ := exists_logChart
  have hB : IsLogChart (ballC r) := hB' r hr le_rfl
  obtain ⟨hL, hD, -⟩ := isLift_log hB fun Z hZ => mem_ballC.2
    ⟨by rw [norm_neg]; exact (mem_ballC.1 hZ).1, neg_mem (mem_ballC.1 hZ).2⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : J → J → 𝔼, Λ = fun q k => logF (ballC r) (Uc q k) := ⟨_, rfl⟩
  rw [← hΛ] at hL
  have hder : ∀ q k, Λ q k ∈ derC := fun q k => by rw [hΛ]; exact logF_mem hB _
  have hξ : IsLift (Dlog (ballC r)) fun q k => Λ q k + perV r (Λ q k) := by
    refine ⟨hL.cone, hL.swap, hL.map, fun q k h => add_mem (hder q k) (perV_props hB (hder q k)).1,
      fun q k h => ?_, fun q k h => ?_, fun g q k h => ?_, fun k h => ?_, fun q h => ?_⟩
    · obtain ⟨-, h1, h2⟩ := perV_props hB (hder q k)
      rw [exp_add_comm h1, h2, mul_one, hL.exp_eq q k h]
    · rw [hL.odd q k h, perV_neg hB (hder q k), neg_add]
    · rw [hL.equiv g q k h, perV_conj hB, mul_add, add_mul]
    · rw [hL.unit_left k h, perV_zero hB hr, add_zero]
    · rw [hL.unit_right q h, perV_zero hB hr, add_zero]
  obtain ⟨u, v, huv⟩ := exists_br_ne
  obtain ⟨ξ, hξe⟩ : ∃ ξ : J → J → 𝔼, ξ = fun q k => Λ q k + perV r (Λ q k) := ⟨_, rfl⟩
  rw [← hξe] at hξ
  have hG : ∀ q k, Gam 0 0 (3 / 4) ξ q k = exp ((1 / 2 : ℝ) • Λ q k) *
      exp ((1 / 2 : ℝ) • perV r (Λ q k)) := fun q k => by
    have e : toC (P 1) = 1 := by rw [P_one]; rfl
    have h1 := (perV_props hB (hder q k)).2.1
    rw [Gam, pairDil, pairShape, pairRot, zero_div, zero_mul, zero_smul, zero_div, zero_smul,
      expJ_zero, NormedSpace.exp_zero, e, one_mul, one_mul, hξe,
      ← exp_add_comm ((h1.smul_left _).smul_right _), ← smul_add]
    norm_num
  have hone : ∀ k ∈ Om, (k, (1 : J)) ∈ Dlog (ballC r) ∧ ((1 : J), k) ∈ Dlog (ballC r) :=
    fun k hk => by
      have h : ∀ x : J, Commute (L 1) (L x) := fun x => by
        have : L 1 = LinearMap.id := LinearMap.ext fun y => one_mul y
        rw [this]; exact Commute.one_left _
      exact ⟨flat_mem_Dlog hB hk one_mem_Om (h k).symm, flat_mem_Dlog hB one_mem_Om hk (h k)⟩
  have hG1 : ∀ q k, Λ q k = 0 → Gam 0 0 (3 / 4) ξ q k = 1 := fun q k h => by
    rw [hG, h, perV_zero hB hr, smul_zero, NormedSpace.exp_zero, mul_one]
  have key : ∀ s : ℝ, s ≠ 0 → ¬ ContinuousAt
      (fun t : ℝ => Gam 0 0 (3 / 4) ξ (expJ (s • (u : J))) (expJ (t • (v : J)))) 0 := by
    intro s hs hc
    have hq : expJ (s • (u : J)) ∈ Om := expJ_mem _
    obtain ⟨hm, -⟩ := hone _ hq
    have hk : ContinuousAt (fun t : ℝ => (expJ (s • (u : J)), expJ (t • (v : J)))) 0 := by
      have h := (an_curves (u : J) v ((0 : ℝ), (0 : ℝ))).2.continuousAt
      exact continuousAt_const.prodMk
        (h.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop))
    have h0 : expJ ((0 : ℝ) • (v : J)) = 1 := by rw [zero_smul, expJ_zero]
    have hz : Λ (expJ (s • (u : J))) 1 = 0 := hL.unit_right _ hm
    have h1 : Tendsto (fun t : ℝ => Λ (expJ (s • (u : J))) (expJ (t • (v : J)))) (𝓝 0) (𝓝 0) := by
      have h2 := (logF_Uc hB hm).2.2.continuousAt
      have h3 : Tendsto (fun t : ℝ => (expJ (s • (u : J)), expJ (t • (v : J)))) (𝓝 0)
          (𝓝 (expJ (s • (u : J)), 1)) := by have := hk.tendsto; rwa [h0] at this
      have h4 := h2.tendsto.comp h3
      have h5 : logF (ballC r) (Uc (expJ (s • (u : J))) 1) = 0 := by rw [← hz, hΛ]
      change Tendsto _ _ (𝓝 (logF (ballC r) (Uc (expJ (s • (u : J))) 1))) at h4
      rw [h5] at h4
      rw [hΛ]
      exact h4
    have h2 : Tendsto (fun t : ℝ =>
        exp (-((1 / 2 : ℝ) • Λ (expJ (s • (u : J))) (expJ (t • (v : J))))) *
        Gam 0 0 (3 / 4) ξ (expJ (s • (u : J))) (expJ (t • (v : J)))) (𝓝 0) (𝓝 1) := by
      have h3 := hc.tendsto
      rw [h0, hG1 _ _ hz] at h3
      have h4 := ((h1.const_smul (1 / 2 : ℝ)).neg)
      rw [smul_zero, neg_zero] at h4
      have h5 := (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : 𝔼)).continuousAt.tendsto.comp h4
      rw [NormedSpace.exp_zero] at h5
      have h6 := h5.mul h3
      rwa [mul_one] at h6
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, dist (exp (-((1 / 2 : ℝ) • Λ (expJ (s • (u : J)))
        (expJ (t • (v : J))))) *
        Gam 0 0 (3 / 4) ξ (expJ (s • (u : J))) (expJ (t • (v : J)))) 1 < 2 :=
      h2.eventually (Metric.ball_mem_nhds _ two_pos)
    have h4 : ∀ᶠ t : ℝ in 𝓝 0, (expJ (s • (u : J)), expJ (t • (v : J))) ∈ Dlog (ballC r) :=
      hk.tendsto.eventually ((isOpen_Dlog hB).mem_nhds (by rw [h0]; exact hm))
    obtain ⟨t, ⟨h5, h6⟩, h7⟩ := (((h3.and h4).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    rw [hG, ← mul_assoc, neg_exp_mul, one_mul, dist_eq_norm] at h5
    refine absurd h5 (not_lt.2 (perV_half hB hr (hder _ _) fun h => huv ?_))
    have h8 : Uc (expJ (s • (u : J))) (expJ (t • (v : J))) = 1 := by
      have h9 := hL.exp_eq _ _ h6
      rw [h, NormedSpace.exp_zero] at h9
      exact F4.ext fun x => (DFunLike.congr_fun h9 x).symm
    have h9 := br_eq_zero_of_flat (((flat_iff hq (expJ_mem _)).1).1 h8)
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul] at h9
    exact (smul_eq_zero.1 h9).resolve_left (mul_ne_zero h7 hs)
  refine ⟨_, ξ, hξ, hD, u, v, key, ?_⟩
  have hmix : mix (fun p => Gam 0 0 (3 / 4) ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) =
      0 := by
    have h1 : (fun s : ℝ => deriv (fun t : ℝ =>
        Gam 0 0 (3 / 4) ξ (expJ (s • (u : J))) (expJ (t • (v : J)))) 0) = fun _ => 0 := by
      funext s
      by_cases hs : s = 0
      · have h2 : (fun t : ℝ => Gam 0 0 (3 / 4) ξ (expJ (s • (u : J))) (expJ (t • (v : J)))) =
            fun _ => 1 := by
          funext t
          rw [hs, zero_smul, expJ_zero]
          exact hG1 _ _ (hL.unit_left _ (hone _ (expJ_mem _)).2)
        rw [h2, deriv_const]
      · exact deriv_zero_of_not_differentiableAt fun h => key s hs h.continuousAt
    change deriv (fun s : ℝ => deriv (fun t : ℝ =>
        Gam 0 0 (3 / 4) ξ (expJ (s • (u : J))) (expJ (t • (v : J)))) 0) 0 = 0
    rw [h1, deriv_const]
  rw [hmix, zero_smul, zero_smul, zero_add, zero_add, Biso52_tmul, map_smul, smul_smul]
  refine fun h => huv (toC_injective ?_)
  rw [map_zero]
  exact (smul_eq_zero.1 h.symm).resolve_left (by norm_num)

end AlbertEdgeTransport
