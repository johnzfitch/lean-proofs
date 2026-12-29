/-
"Three Models, One Forcing", Theorem 7.3, parts (1) and (2): the principal series `π_{s,3/2}` as a
space of functions on `Mp₂(ℝ)`, and the kernel of the intertwining operator `𝒥_0` at `s = 3/4`.

`π_{s,k}` is the space of functions `v` with `v(ñ(x)ã(y)g) = y^s v(g)` and
`v(k̃(π)g) = e^{iπk} v(g)`; the element `k̃(π)` generates the centralizer of `A` in `K̃`. A vector
is `K̃`-finite if it is a finite sum of vectors of a `K̃`-type. By the Iwasawa decomposition the
`K̃`-finite vectors of `π_{s,3/2}` are the combinations of `v_{s,3/2+2j}`, `j ∈ ℤ`, and `𝒥_0`
multiplies each of them by its scalar. At `s = 3/4` the scalar is zero exactly for `j ≥ 0`.
-/
import ThreeModels.Jacquet
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups

/-- The point `i` of the upper half-plane. -/
local notation "𝐢" => UpperHalfPlane.I

/-! ### The principal series -/

/-- The principal series `π_{s,k}` of Section 2 as a space of functions on `Mp₂(ℝ)`:
`v(ñ(x)ã(y)g) = y^s v(g)` and `v(k̃(π)g) = e^{iπk} v(g)`. -/
def InPS (s : ℂ) (k : ℝ) (v : Mp → ℂ) : Prop :=
  InI s v ∧ ∀ g, v (Mp.kUp Real.pi * g) = exp (Real.pi * k * I) * v g

/-- `v` is `K̃`-finite: a finite sum of vectors of a right `K̃`-type. -/
def KFinite (v : Mp → ℂ) : Prop := v ∈ Submodule.span ℂ {f : Mp → ℂ | ∃ k : ℝ, RightType k f}

lemma root_kUp_pi (τ : ℍ) : (Mp.kUp Real.pi).root τ = -I := by
  change exp (-((Real.pi : ℂ) / 2) * I) *
    (exp (Real.pi * I) * (Real.cos Real.pi - τ * Real.sin Real.pi)) ^ (1 / 2 : ℂ) = _
  rw [exp_pi_mul_I, Real.cos_pi, Real.sin_pi]
  have h : (-1 * (((-1 : ℝ) : ℂ) - τ * ((0 : ℝ) : ℂ))) = 1 := by push_cast; ring
  rw [h, one_cpow, mul_one, neg_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]

lemma mat_kUp_pi : (Mp.kUp Real.pi).mat = -1 := by
  ext i j
  change (Mp.kMat Real.pi) i j = _
  fin_cases i <;> fin_cases j <;> simp [Mp.kMat]

/-- `k̃(π)` is in the centre of `Mp₂(ℝ)`. -/
theorem kUp_pi_comm (g : Mp) : Mp.kUp Real.pi * g = g * Mp.kUp Real.pi := by
  refine Mp.ext (by rw [Mp.mat_mul, Mp.mat_mul, mat_kUp_pi]; simp) ?_
  funext τ
  have h : (Mp.kUp Real.pi).mat • τ = τ := by
    rw [mat_kUp_pi]
    ext
    rw [coe_act]
    simp [jac]
  rw [Mp.root_mul, Mp.root_mul, h, root_kUp_pi, root_kUp_pi, mul_comm]

/-- `v_{s,k'}` with `k' = m/2` is in `π_{s,k}` exactly when `k' ≡ k` modulo `2`. -/
theorem vec_inPS_iff (s : ℂ) (m m' : ℤ) :
    InPS s (m / 2) (vec s m') ↔ ∃ j : ℤ, m' = m + 4 * j := by
  have h1 : ∀ g, vec s m' (Mp.kUp Real.pi * g) = exp (((m' / 2 : ℝ) : ℂ) * Real.pi * I) *
      vec s m' g := fun g => by rw [kUp_pi_comm, vec_right]
  constructor
  · rintro ⟨-, h⟩
    have h2 := (h1 1).symm.trans (h 1)
    rw [vec_one, mul_one, mul_one, exp_eq_exp_iff_exists_int] at h2
    obtain ⟨j, hj⟩ := h2
    refine ⟨j, ?_⟩
    have h3 : ((m' : ℂ) - (m + 4 * j : ℤ)) * (Real.pi * I) = 0 := by
      push_cast at hj ⊢
      linear_combination 2 * hj
    have h4 := (mul_eq_zero.1 h3).resolve_right
      (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)
    exact_mod_cast sub_eq_zero.1 h4
  · rintro ⟨j, rfl⟩
    refine ⟨vec_left s _, fun g => ?_⟩
    rw [h1, exp_eq_exp_iff_exists_int.2 ⟨j, _⟩]
    push_cast; ring

/-! ### Independence of the `K̃`-types -/

/-- The characters `e^{imθ/2}` of `K̃`. -/
noncomputable def kChar (m : ℤ) : Multiplicative ℝ →* ℂ where
  toFun θ := exp (((m / 2 : ℝ) : ℂ) * (Multiplicative.toAdd θ : ℝ) * I)
  map_one' := by simp
  map_mul' a b := by
    rw [← exp_add]; congr 1; rw [toAdd_mul]; push_cast; ring

lemma kChar_injective : Function.Injective kChar := by
  intro m m' h
  have h1 : ∀ θ : ℝ, exp (((m / 2 : ℝ) : ℂ) * θ * I) = exp (((m' / 2 : ℝ) : ℂ) * θ * I) :=
    fun θ => DFunLike.congr_fun h (Multiplicative.ofAdd θ)
  by_contra hne
  have h2 : ((m : ℝ) - m') ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  have h3 := h1 (2 * Real.pi / (m - m'))
  have h2' : ((m : ℂ) - m') ≠ 0 := by exact_mod_cast h2
  have h4 : ((m / 2 : ℝ) : ℂ) * ((2 * Real.pi / (m - m') : ℝ) : ℂ) * I =
      ((m' / 2 : ℝ) : ℂ) * ((2 * Real.pi / (m - m') : ℝ) : ℂ) * I + Real.pi * I := by
    push_cast
    field_simp
    ring
  rw [h4, exp_add, exp_pi_mul_I] at h3
  have h5 := exp_ne_zero (((m' / 2 : ℝ) : ℂ) * ((2 * Real.pi / (m - m') : ℝ) : ℂ) * I)
  refine h5 ?_
  linear_combination -h3 / 2

/-- The vectors `v_{s,m/2}`, `m ∈ ℤ`, are linearly independent. -/
theorem linearIndependent_vec (s : ℂ) : LinearIndependent ℂ (vec s) := by
  have h1 := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp kChar kChar_injective
  refine LinearIndependent.of_comp
    (LinearMap.funLeft ℂ ℂ fun θ : Multiplicative ℝ => Mp.kUp (Multiplicative.toAdd θ)) ?_
  convert h1 using 1
  funext m θ
  change vec s m (Mp.kUp (Multiplicative.toAdd θ)) = _
  rw [← one_mul (Mp.kUp _), vec_right, vec_one, mul_one]
  rfl

/-- A combination of the vectors `v_{s,m/2}` with zero sum has zero coefficients. -/
lemma coef_zero (s : ℂ) {S : Finset ℤ} {c : ℤ → ℂ} (h : ∑ m ∈ S, c m • vec s m = 0) :
    ∀ m ∈ S, c m = 0 := linearIndependent_iff'.1 (linearIndependent_vec s) S c h

/-- **The `K̃`-finite vectors of `I(s)`** are the finite combinations of the `v_{s,m/2}`. -/
theorem exists_sum_of_kFinite {s : ℂ} {v : Mp → ℂ} (h1 : InI s v) (h2 : KFinite v) :
    ∃ (S : Finset ℤ) (c : ℤ → ℂ), v = ∑ m ∈ S, c m • vec s m := by
  have key : ∀ w : Mp → ℂ, KFinite w → ∃ (S : Finset ℤ) (c : ℤ → ℂ),
      ∀ θ, w (Mp.kUp θ) = ∑ m ∈ S, c m * vec s m (Mp.kUp θ) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, hk⟩ := hf
      rcases eq_or_ne f 0 with rfl | hf0
      · exact ⟨∅, 0, fun θ => by simp⟩
      · obtain ⟨m, rfl⟩ := rightType_half hk hf0
        refine ⟨{m}, fun _ => f 1, fun θ => ?_⟩
        rw [Finset.sum_singleton, ← one_mul (Mp.kUp θ), hk, vec_right, vec_one]
        ring
    | zero => exact ⟨∅, 0, fun θ => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨S, c, hS⟩ := hf
      obtain ⟨S', c', hS'⟩ := hg
      classical
      refine ⟨S ∪ S', fun m => (if m ∈ S then c m else 0) + (if m ∈ S' then c' m else 0),
        fun θ => ?_⟩
      simp only [Pi.add_apply, hS, hS', add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
        Finset.union_inter_cancel_right]
    | smul a f _ hf =>
      obtain ⟨S, c, hS⟩ := hf
      refine ⟨S, fun m => a * c m, fun θ => ?_⟩
      rw [Pi.smul_apply, hS, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
  obtain ⟨S, c, hS⟩ := key v h2
  refine ⟨S, c, ?_⟩
  funext g
  obtain ⟨θ, hθ⟩ := Mp.iwasawa g
  have h3 : ∀ m, vec s m g = (((g.mat • 𝐢 : ℍ).im : ℝ) : ℂ) ^ s * vec s m (Mp.kUp θ) := by
    intro m
    conv_lhs => rw [hθ]
    exact vec_left s m _ _ _ _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, h3]
  conv_lhs => rw [hθ]
  rw [h1, hS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **The `K̃`-types of `π_{s,k}` are `k + 2ℤ`, each once** (Section 2): for `k = m/2` the
`K̃`-finite vectors of `π_{s,k}` are the finite combinations of `v_{s,k+2j}`, `j ∈ ℤ`. -/
theorem kFinite_inPS (s : ℂ) (m : ℤ) :
    {v | InPS s (m / 2) v ∧ KFinite v} =
      (Submodule.span ℂ (range fun j : ℤ => vec s (m + 4 * j)) : Set (Mp → ℂ)) := by
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨S, c, rfl⟩ := exists_sum_of_kFinite h1.1 h2
    have h3 : ∑ m' ∈ S, (c m' * (exp (((m' / 2 : ℝ) : ℂ) * Real.pi * I) -
        exp (Real.pi * ((m / 2 : ℝ) : ℂ) * I))) • vec s m' = 0 := by
      funext g
      have h4 := h1.2 g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kUp_pi_comm, vec_right s _ _ _]
        at h4
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_sub, sub_mul,
        Finset.sum_sub_distrib]
      rw [sub_eq_zero, Finset.mul_sum] at *
      refine Eq.trans ?_ (h4.trans ?_) <;> exact Finset.sum_congr rfl fun _ _ => by ring
    refine Submodule.sum_mem _ fun m' hm' => ?_
    rcases mul_eq_zero.1 (coef_zero s h3 m' hm') with h5 | h5
    · rw [h5, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have h6 : InPS s (m / 2) (vec s m') := ⟨vec_left s m', fun g => by
        rw [kUp_pi_comm, vec_right, sub_eq_zero.1 h5]⟩
      obtain ⟨j, rfl⟩ := (vec_inPS_iff s m m').1 h6
      exact Submodule.subset_span ⟨j, rfl⟩
  · intro h
    induction h using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, rfl⟩ := hf
      exact ⟨(vec_inPS_iff s m _).2 ⟨j, rfl⟩, Submodule.subset_span ⟨_, vec_right s _⟩⟩
    | zero => exact ⟨⟨fun _ _ _ _ => by simp, fun _ => by simp⟩, Submodule.zero_mem _⟩
    | add f g _ _ hf hg =>
      refine ⟨⟨fun x y hy a => ?_, fun a => ?_⟩, Submodule.add_mem _ hf.2 hg.2⟩
      · rw [Pi.add_apply, Pi.add_apply, hf.1.1, hg.1.1]; ring
      · rw [Pi.add_apply, Pi.add_apply, hf.1.2, hg.1.2]; ring
    | smul a f _ hf =>
      refine ⟨⟨fun x y hy b => ?_, fun b => ?_⟩, Submodule.smul_mem _ _ hf.2⟩
      · rw [Pi.smul_apply, Pi.smul_apply, hf.1.1, smul_eq_mul, smul_eq_mul]; ring
      · rw [Pi.smul_apply, Pi.smul_apply, hf.1.2, smul_eq_mul, smul_eq_mul]; ring

/-! ### The kernel of `𝒥_0` at `s = 3/4` -/

/-- The integral of `𝒥_0 v_{s,k}` converges absolutely for `Re s > 1/2`. -/
theorem integrable_vec {s : ℂ} (hs : 1 / 2 < s.re) (m : ℤ) (g : Mp) :
    Integrable fun u : ℝ => vec s m (Mp.wUp * Mp.nUp u * g) := by
  have hz : 0 < ((g.mat • 𝐢 : ℍ) : ℂ).im := (g.mat • 𝐢 : ℍ).im_pos
  have hab : 1 < (s + ((m / 2 : ℝ) : ℂ) / 2 + (s - ((m / 2 : ℝ) : ℂ) / 2)).re := by
    rw [show s + ((m / 2 : ℝ) : ℂ) / 2 + (s - ((m / 2 : ℝ) : ℂ) / 2) = 2 * s by ring]
    simp; linarith
  have h1 := integrable_tInt (F := fun _ => 1) (M := 1) aestronglyMeasurable_const
    (fun _ => by simp) s hab hz
  simp only [mul_one] at h1
  have h2 := (h1.comp_neg).const_mul ((g.root 𝐢 / ‖g.root 𝐢‖) ^ (-m))
  refine h2.congr (.of_forall fun u => ?_)
  simp only
  rw [vec_w, poissonKernel_eq hz]

lemma jacquet_zero_sum {s : ℂ} (hs : 1 / 2 < s.re) (S : Finset ℤ) (c : ℤ → ℂ) :
    jacquet 0 (∑ m ∈ S, c m • vec s m) =
      ∑ m ∈ S, (c m * (exp (-(Real.pi * (m / 2 : ℝ) / 2) * I) * cFn s (m / 2))) •
        vec (1 - s) m := by
  have h1 : jacquet 0 (∑ m ∈ S, c m • vec s m) = ∑ m ∈ S, c m • jacquet 0 (vec s m) := by
    funext g
    simp only [jacquet, ofReal_zero, mul_zero, zero_mul, neg_zero, exp_zero, mul_one,
      Finset.sum_apply, Pi.smul_apply]
    rw [integral_finsetSum S (f := fun m u => c m • vec s m (Mp.wUp * Mp.nUp u * g))
      fun m _ => (integrable_vec hs m g).smul (c m)]
    exact Finset.sum_congr rfl fun m _ => integral_smul _ _
  rw [h1]
  exact Finset.sum_congr rfl fun m _ => by rw [jacquet_zero_vec, smul_smul]

/-- **Theorem 7.3(2), the zeros of the `c`-function at `s = 3/4`**: for an integer `j`,
`c(3/4, 3/2+2j) = 0` exactly when `j ≥ 0`. In particular `c(3/4, 3/2) = 0`. -/
theorem cFn_zero_iff (j : ℤ) : cFn (3 / 4) (((3 + 4 * j : ℤ) : ℝ) / 2) = 0 ↔ 0 ≤ j := by
  have hs : (1 / 2 : ℝ) < (3 / 4 : ℂ).re := by norm_num
  have e1 : (3 / 4 : ℂ) + ((((3 + 4 * j : ℤ) : ℝ) / 2 : ℝ) : ℂ) / 2 = 3 / 2 + j := by
    push_cast; ring
  have e2 : (3 / 4 : ℂ) - ((((3 + 4 * j : ℤ) : ℝ) / 2 : ℝ) : ℂ) / 2 = -j := by
    push_cast; ring
  have h0 : (Real.pi : ℂ) * 2 ^ (2 - 2 * (3 / 4) : ℂ) * Gamma (2 * (3 / 4) - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) ?_)
      (Gamma_ne_zero_of_re_pos (by norm_num))
    rw [cpow_def_of_ne_zero two_ne_zero]
    exact exp_ne_zero _
  rw [cFn_eq hs, e1, e2, div_eq_zero_iff, or_iff_right h0, mul_eq_zero, Gamma_eq_zero_iff,
    Gamma_eq_zero_iff]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exfalso
      have h1 : (3 + 2 * j : ℤ) = -(2 * n : ℤ) := by
        have : ((3 + 2 * j : ℤ) : ℂ) = ((-(2 * n : ℤ) : ℤ) : ℂ) := by
          push_cast
          linear_combination 2 * hn
        exact_mod_cast this
      omega
    · have h1 : (j : ℂ) = ((n : ℤ) : ℂ) := by push_cast; linear_combination -hn
      have h2 : j = n := by exact_mod_cast h1
      omega
  · intro h
    refine Or.inr ⟨j.toNat, ?_⟩
    have h1 : ((j.toNat : ℤ) : ℂ) = (j : ℂ) := by rw [Int.toNat_of_nonneg h]
    rw [← h1]
    push_cast; ring

/-- **Theorem 7.3(1), the `K`-side**: `𝒥_0` acts on the `K̃`-type `3/2` by `e^{-3πi/4} c(s,3/2)`. -/
theorem jacquet_zero_three_halves (s : ℂ) :
    jacquet 0 (vec s 3) = (exp (-(3 * Real.pi / 4) * I) * cFn s (3 / 2)) • vec (1 - s) 3 := by
  rw [jacquet_zero_vec]
  congr 3
  congr 1; push_cast; ring

/-- **Theorem 7.3(2), reducibility.** At `s = 3/4` the `K̃`-finite vectors of `π_{3/4,3/2}` in the
kernel of `𝒥_0` are the finite combinations of the vectors of `K̃`-type `3/2 + 2j`, `j ≥ 0`. -/
theorem ker_jacquet_zero :
    {v | InPS (3 / 4) (((3 : ℤ) : ℝ) / 2) v ∧ KFinite v ∧ jacquet 0 v = 0} =
      (Submodule.span ℂ (range fun j : ℕ => vec (3 / 4) (3 + 4 * j)) : Set (Mp → ℂ)) := by
  have hs : (1 / 2 : ℝ) < (3 / 4 : ℂ).re := by norm_num
  ext v
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : v ∈ (Submodule.span ℂ (range fun j : ℤ => vec (3 / 4) (3 + 4 * j)) :
        Set (Mp → ℂ)) := by rw [← kFinite_inPS]; exact ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h4
    have inj : Function.Injective fun j : ℤ => 3 + 4 * j := fun i j h => by simpa using h
    have h5 : (a.sum fun j x => x • vec (3 / 4) (3 + 4 * j)) =
        ∑ m ∈ a.support.map ⟨_, inj⟩, a ((m - 3) / 4) • vec (3 / 4) m := by
      rw [Finset.sum_map, Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.Embedding.coeFn_mk]
      rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [h5, jacquet_zero_sum hs] at h3
    have h6 := coef_zero _ h3
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have h7 := h6 (3 + 4 * j) (Finset.mem_map.2 ⟨j, hj, rfl⟩)
    rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)] at h7
    have h8 := (mul_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left
      (Finsupp.mem_support_iff.1 hj))).resolve_left (exp_ne_zero _)
    have h9 := (cFn_zero_iff j).1 h8
    refine Submodule.subset_span ⟨j.toNat, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg h9]
  · intro h
    have h1 : v ∈ (Submodule.span ℂ (range fun j : ℤ => vec (3 / 4) (3 + 4 * j)) :
        Set (Mp → ℂ)) :=
      Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨(j : ℤ), rfl⟩) h
    rw [← kFinite_inPS] at h1
    refine ⟨h1.1, h1.2, ?_⟩
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
    have inj : Function.Injective fun j : ℕ => 3 + 4 * (j : ℤ) := fun i j h => by simpa using h
    have h5 : (a.sum fun j x => x • vec (3 / 4) (3 + 4 * j)) =
        ∑ m ∈ a.support.map (⟨fun j : ℕ => 3 + 4 * (j : ℤ), inj⟩ : ℕ ↪ ℤ),
          a ((m - 3) / 4).toNat • vec (3 / 4) m := by
      rw [Finset.sum_map, Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.Embedding.coeFn_mk]
      rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_natCast]
    rw [h5, jacquet_zero_sum hs]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hm
    simp only [Function.Embedding.coeFn_mk]
    rw [(cFn_zero_iff (j : ℤ)).2 (Int.natCast_nonneg j), mul_zero, mul_zero, zero_smul]

end ThreeModels
