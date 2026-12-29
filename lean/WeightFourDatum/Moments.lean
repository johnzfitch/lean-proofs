/-
"The Weight-Four Datum", Appendix H: the moments `M₀`, `M₁` of `𝒪(a, b, c)` when `a` is diagonal
and `b`, `c` have zero diagonal, the formula (7) for `M₀ - 2 M₁`, and the estimate
`M₀ - 2 M₁ ≥ 0` for such a triple.

`bᵢ`, `cᵢ` are the octonion entries in the place `(i + 1, i + 2)`, `δᵢ = ½ (aᵢ₊₁ - aᵢ₊₂)`,
`βᵢ = |bᵢ|²`, `γᵢ = |cᵢ|²`, `sᵢ = ⟨bᵢ, cᵢ⟩`, `zᵢ = ⟨bᵢ₊₁ cᵢ₊₂, cᵢ₊₁ bᵢ₊₂⟩`. That the quadratic
form at the end is nonnegative is shown by writing it as a sum of three squares, where the paper
uses the signs of the coefficients of the characteristic polynomial.
-/
import WeightFourDatum.Rayleigh

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The moments as functions of three elements of the Albert algebra -/

/-- `M₀` as an expression in products and inner products. -/
def M0A (a b c : Albert) : ℝ :=
  inner ℝ (dd a b) (dd a b) * inner ℝ c c + inner ℝ (dd b c) (dd b c) * inner ℝ a a +
    inner ℝ (dd c a) (dd c a) * inner ℝ b b +
    2 * (inner ℝ (dd a b) (dd b c) * inner ℝ c a + inner ℝ (dd b c) (dd c a) * inner ℝ a b +
      inner ℝ (dd c a) (dd a b) * inner ℝ b c)

/-- `M₁` as an expression in products and inner products. -/
def M1A (a b c : Albert) : ℝ :=
  2 * (inner ℝ (ev (dd b c) c) (ev (dd a b) a) - inner ℝ (ev (dd a b) c) (ev (dd b c) a) +
    (inner ℝ (ev (dd c a) a) (ev (dd b c) b) - inner ℝ (ev (dd b c) a) (ev (dd c a) b)) +
    (inner ℝ (ev (dd a b) b) (ev (dd c a) c) - inner ℝ (ev (dd c a) b) (ev (dd a b) c)))

lemma norm_Ob_eq (a b c : V) : ‖Ob a b c‖ ^ 2 = M0A a b c := norm_Ob_sq a b c

lemma moment_Ob_eq (a b c : V) :
    (inner ℝ (Ob a b c) (cross (Ob a b c)) : ℝ) = M1A a b c := moment_Ob a b c

lemma M0A_map {g : Albert →L[ℝ] Albert} (hg : IsAut g) (a b c : Albert) :
    M0A (g a) (g b) (g c) = M0A a b c := by
  simp only [M0A, inner_dd_dd, ← hg.map_mul, hg.inner_map]

lemma M1A_map {g : Albert →L[ℝ] Albert} (hg : IsAut g) (a b c : Albert) :
    M1A (g a) (g b) (g c) = M1A a b c := by
  simp only [M1A, ev_dd_apply, ← hg.map_mul, ← map_sub, hg.inner_map]

/-! ### The vectors `D_{x,y} z` -/

lemma inner_mk (d e : Fin 3 → ℝ) (x y : Fin 3 → Oct) :
    (inner ℝ (Albert.mk d x) (Albert.mk e y) : ℝ) = ∑ i, (d i * e i + 2 * inner ℝ (x i) (y i)) :=
  inner_def _ _

section

variable (α : Fin 3 → ℝ) (b c : Fin 3 → Oct)

/-- `δᵢ = ½ (aᵢ₊₁ - aᵢ₊₂)`. -/
def del (i : Fin 3) : ℝ := 2⁻¹ * (α (i + 1) - α (i + 2))

/-- `D_{a,b} c` for a diagonal `a` and `b`, `c` with zero diagonal. -/
lemma ev_diag :
    ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 c) =
      Albert.mk (fun i => del α (i + 2) * inner ℝ (b (i + 2)) (c (i + 2)) -
          del α (i + 1) * inner ℝ (b (i + 1)) (c (i + 1)))
        (fun i => (2⁻¹ : ℝ) • star (del α (i + 1) • (b (i + 1) * c (i + 2)) -
          del α (i + 2) • (c (i + 1) * b (i + 2)))) := by
  rw [ev_dd_apply]
  ext1 i
  · simp only [sub_d, mul_d, mul_o, mk_d, mk_o, diag_d, diag_o, del, add_one_one, add_one_two,
      add_two_one, add_two_two, inner_zero_left, zero_mul, mul_zero, star_zero, zero_smul,
      add_zero, zero_add, Pi.zero_apply, inner_smul_right]
    ring
  · simp only [sub_o, mul_d, mul_o, mk_d, mk_o, diag_d, diag_o, del, add_one_one, add_one_two,
      add_two_one, add_two_two, inner_zero_left, zero_mul, mul_zero, star_zero, zero_smul,
      add_zero, zero_add, Pi.zero_apply, star_add, star_sub, star_smul, star_trivial,
      mul_smul_comm, smul_mul_assoc]
    module

lemma ev_diag_self : ev (dd (diag α) (Albert.mk 0 b)) (diag α) =
    Albert.mk 0 (fun i => (-(del α i ^ 2)) • b i) := by
  ext1 i
  · rw [ev_dd_apply, mul_comm (Albert.mk 0 b) (diag α), diag_mul_diag]
    simp only [sub_d, mul_d, mul_o, mk_d, mk_o, diag_d, diag_o, inner_zero_left, inner_zero_right,
      Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero]
  · rw [dd_diag_apply, mk_o, mk_o, del]
    congr 1
    ring

/-- The product of two elements with zero diagonal. -/
lemma zd_mul : Albert.mk 0 b * Albert.mk 0 c =
    Albert.mk (fun i => inner ℝ (b (i + 1)) (c (i + 1)) + inner ℝ (b (i + 2)) (c (i + 2)))
      (fun i => (2⁻¹ : ℝ) • star (b (i + 1) * c (i + 2) + c (i + 1) * b (i + 2))) := by
  ext1 i
  · simp only [mul_d, mk_d, mk_o, Pi.zero_apply, mul_zero, zero_add]
  · simp only [mul_o, mk_d, mk_o, Pi.zero_apply, add_zero, zero_smul, zero_add]

/-- `⟨D_{b,c} c, p⟩ = ⟨c², b p⟩ - ⟨b c, c p⟩`. -/
lemma inner_ev_dd (x y z p : Albert) : (inner ℝ (ev (dd x y) z) p : ℝ) =
    inner ℝ (y * z) (x * p) - inner ℝ (x * z) (y * p) := by
  rw [ev_dd_apply, inner_sub_left, inner_mul x (y * z) p, inner_mul y (x * z) p]

end

lemma inner_star_smul (r s : ℝ) (x y : Oct) :
    (inner ℝ (r • star x) (s • star y) : ℝ) = r * s * inner ℝ x y := by
  rw [real_inner_smul_left, real_inner_smul_right, Oct.inner_star_star]; ring

/-! ### The inner products -/

section

variable (α : Fin 3 → ℝ) (b c : Fin 3 → Oct)

/-- `βᵢ = |bᵢ|²`; also used for `γᵢ = |cᵢ|²`. -/
def nsq (i : Fin 3) : ℝ := inner ℝ (b i) (b i)

/-- `sᵢ = ⟨bᵢ, cᵢ⟩`. -/
def sip (i : Fin 3) : ℝ := inner ℝ (b i) (c i)

/-- `zᵢ = ⟨bᵢ₊₁ cᵢ₊₂, cᵢ₊₁ bᵢ₊₂⟩`. -/
def zip (i : Fin 3) : ℝ := inner ℝ (b (i + 1) * c (i + 2)) (c (i + 1) * b (i + 2))

lemma sip_comm (i : Fin 3) : sip c b i = sip b c i := real_inner_comm _ _

lemma zip_comm (i : Fin 3) : zip c b i = zip b c i := real_inner_comm _ _

lemma sip_self (i : Fin 3) : sip b b i = nsq b i := rfl

lemma inner_bb_cc (i : Fin 3) :
    (inner ℝ (b (i + 1) * b (i + 2)) (c (i + 1) * c (i + 2)) : ℝ) =
      2 * (sip b c (i + 1) * sip b c (i + 2)) - zip b c i := by
  have h := Oct.inner_mul_add (b (i + 1)) (b (i + 2)) (c (i + 1)) (c (i + 2))
  rw [zip, sip, sip]
  linarith

/-- `⟨D_{a,b} c, D_{a,b} c⟩`. -/
lemma inner_U : (inner ℝ (ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 c))
    (ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 c)) : ℝ) =
      ∑ i, ((del α (i + 2) * sip b c (i + 2) - del α (i + 1) * sip b c (i + 1)) ^ 2 +
        2⁻¹ * (del α (i + 1) ^ 2 * (nsq b (i + 1) * nsq c (i + 2)) -
          2 * (del α (i + 1) * del α (i + 2) * zip b c i) +
          del α (i + 2) ^ 2 * (nsq c (i + 1) * nsq b (i + 2)))) := by
  rw [ev_diag, inner_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_star_smul]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Oct.inner_mul_self, sip, nsq, zip,
    real_inner_comm (b (i + 1) * c (i + 2)) (c (i + 1) * b (i + 2))]
  ring

/-- `⟨D_{a,b} c, D_{a,c} b⟩`. -/
lemma inner_UV : (inner ℝ (ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 c))
    (ev (dd (diag α) (Albert.mk 0 c)) (Albert.mk 0 b)) : ℝ) =
      ∑ i, ((del α (i + 2) * sip b c (i + 2) - del α (i + 1) * sip b c (i + 1)) ^ 2 +
        2⁻¹ * ((del α (i + 1) ^ 2 + del α (i + 2) ^ 2) * zip b c i -
          del α (i + 1) * del α (i + 2) *
            (nsq b (i + 1) * nsq c (i + 2) + nsq c (i + 1) * nsq b (i + 2)))) := by
  rw [ev_diag, ev_diag, inner_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_star_smul]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Oct.inner_mul_self, sip, nsq, zip,
    real_inner_comm (b (i + 1) * c (i + 2)) (c (i + 1) * b (i + 2)),
    real_inner_comm (b (i + 1)) (c (i + 1)), real_inner_comm (b (i + 2)) (c (i + 2))]
  ring

/-- `⟨D_{a,b} b, D_{a,c} c⟩`. -/
lemma inner_BC : (inner ℝ (ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 b))
    (ev (dd (diag α) (Albert.mk 0 c)) (Albert.mk 0 c)) : ℝ) =
      ∑ i, ((del α (i + 2) * nsq b (i + 2) - del α (i + 1) * nsq b (i + 1)) *
          (del α (i + 2) * nsq c (i + 2) - del α (i + 1) * nsq c (i + 1)) +
        2⁻¹ * (del α (i + 1) - del α (i + 2)) ^ 2 *
          (2 * (sip b c (i + 1) * sip b c (i + 2)) - zip b c i)) := by
  rw [ev_diag, ev_diag, inner_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_star_smul, ← sub_smul, ← sub_smul, real_inner_smul_left, real_inner_smul_right,
    inner_bb_cc]
  simp only [nsq]
  ring

/-- Inner products of products of elements with zero diagonal. -/
lemma inner_zd_mul (x y u v : Fin 3 → Oct) :
    (inner ℝ (Albert.mk 0 x * Albert.mk 0 y) (Albert.mk 0 u * Albert.mk 0 v) : ℝ) =
      ∑ i, ((sip x y (i + 1) + sip x y (i + 2)) * (sip u v (i + 1) + sip u v (i + 2)) +
        2⁻¹ * inner ℝ (x (i + 1) * y (i + 2) + y (i + 1) * x (i + 2))
          (u (i + 1) * v (i + 2) + v (i + 1) * u (i + 2))) := by
  rw [zd_mul, zd_mul, inner_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_star_smul]
  simp only [sip]
  ring

/-- `⟨D_{b,c} c, D_{a,b} a⟩`. -/
lemma inner_CA : (inner ℝ (ev (dd (Albert.mk 0 b) (Albert.mk 0 c)) (Albert.mk 0 c))
    (ev (dd (diag α) (Albert.mk 0 b)) (diag α)) : ℝ) =
      ∑ i, (-((nsq c (i + 1) + nsq c (i + 2)) *
            (del α (i + 1) ^ 2 * nsq b (i + 1) + del α (i + 2) ^ 2 * nsq b (i + 2))) +
          (sip b c (i + 1) + sip b c (i + 2)) *
            (del α (i + 1) ^ 2 * sip b c (i + 1) + del α (i + 2) ^ 2 * sip b c (i + 2)) -
        (del α (i + 1) ^ 2 + del α (i + 2) ^ 2) *
          (2 * (sip b c (i + 1) * sip b c (i + 2)) - zip b c i) +
        2⁻¹ * (del α (i + 1) ^ 2 * (nsq b (i + 1) * nsq c (i + 2) + zip b c i) +
          del α (i + 2) ^ 2 * (nsq c (i + 1) * nsq b (i + 2) + zip b c i))) := by
  rw [ev_diag_self, inner_ev_dd, inner_zd_mul, inner_zd_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := inner_bb_cc b c i
  rw [real_inner_comm] at h
  simp only [sip, mul_smul_comm, smul_mul_assoc, inner_add_left, inner_add_right,
    inner_smul_right, h, Oct.inner_mul_self, nsq, zip,
    real_inner_comm (b (i + 1) * c (i + 2)) (c (i + 1) * b (i + 2)),
    real_inner_comm (b (i + 1)) (c (i + 1)), real_inner_comm (b (i + 2)) (c (i + 2))]
  ring

/-- `M₁` for a diagonal `a` and `b`, `c` with zero diagonal. -/
lemma M1A_eq : M1A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) =
    2 * (inner ℝ (ev (dd (Albert.mk 0 b) (Albert.mk 0 c)) (Albert.mk 0 c))
          (ev (dd (diag α) (Albert.mk 0 b)) (diag α)) +
        inner ℝ (ev (dd (Albert.mk 0 c) (Albert.mk 0 b)) (Albert.mk 0 b))
          (ev (dd (diag α) (Albert.mk 0 c)) (diag α)) +
        inner ℝ (ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 c))
          (ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 c)) +
        inner ℝ (ev (dd (diag α) (Albert.mk 0 c)) (Albert.mk 0 b))
          (ev (dd (diag α) (Albert.mk 0 c)) (Albert.mk 0 b)) -
        inner ℝ (ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 c))
          (ev (dd (diag α) (Albert.mk 0 c)) (Albert.mk 0 b)) -
        inner ℝ (ev (dd (diag α) (Albert.mk 0 b)) (Albert.mk 0 b))
          (ev (dd (diag α) (Albert.mk 0 c)) (Albert.mk 0 c))) := by
  set A := diag α
  set B := Albert.mk 0 b
  set C := Albert.mk 0 c
  have h0 : ev (dd B C) A = ev (dd A C) B - ev (dd A B) C := by
    have h := D_cyclic A B C
    have h1 : ev (dd A B) C + ev (dd B C) A + ev (dd C A) B = 0 := h
    rw [dd_swap A C, map_neg, LinearMap.neg_apply] at h1
    rw [← sub_eq_zero, ← h1]; abel
  rw [M1A, h0, dd_swap A C, dd_swap C B]
  simp only [map_neg, LinearMap.neg_apply, inner_neg_left, inner_neg_right, inner_sub_left,
    inner_sub_right, real_inner_comm (ev (dd A B) C) (ev (dd A C) B),
    real_inner_comm (ev (dd C B) B) (ev (dd A C) A)]
  ring

/-- `⟨D_{a,b}, D_{a,c}⟩ = ∑ᵢ δᵢ² ⟨bᵢ, cᵢ⟩`. -/
lemma inner_dd_diag : (inner ℝ (dd (diag α) (Albert.mk 0 b)) (dd (diag α) (Albert.mk 0 c)) : ℝ) =
    ∑ i, del α i ^ 2 * sip b c i := by
  rw [inner_dd, ← neg_inj, ← mul_neg, ← ev_skew, ev_diag_self, inner_mk, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_comm, Pi.zero_apply, sip]
  ring

/-- `‖D_{b,c}‖²`. -/
lemma inner_dd_zd : (inner ℝ (dd (Albert.mk 0 b) (Albert.mk 0 c))
    (dd (Albert.mk 0 b) (Albert.mk 0 c)) : ℝ) =
      2⁻¹ * ∑ i, ((nsq b (i + 1) + nsq b (i + 2)) * (nsq c (i + 1) + nsq c (i + 2)) -
        (sip b c (i + 1) + sip b c (i + 2)) ^ 2 +
        2 * (2 * (sip b c (i + 1) * sip b c (i + 2)) - zip b c i) -
        2⁻¹ * (nsq b (i + 1) * nsq c (i + 2) + 2 * zip b c i +
          nsq c (i + 1) * nsq b (i + 2))) := by
  rw [inner_dd_self, curv, inner_zd_mul, inner_zd_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := inner_bb_cc b c i
  simp only [sip] at h
  simp only [sip, inner_add_left, inner_add_right, h, Oct.inner_mul_self, nsq, zip,
    real_inner_comm (b (i + 1) * c (i + 2)) (c (i + 1) * b (i + 2))]
  ring

/-- `M₀` for a diagonal `a` and `b`, `c` with zero diagonal. -/
lemma M0A_eq : M0A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) =
    (∑ i, del α i ^ 2 * nsq b i) * (2 * ∑ i, nsq c i) +
      inner ℝ (dd (Albert.mk 0 b) (Albert.mk 0 c)) (dd (Albert.mk 0 b) (Albert.mk 0 c)) *
        ∑ i, α i ^ 2 +
      (∑ i, del α i ^ 2 * nsq c i) * (2 * ∑ i, nsq b i) -
      2 * ((∑ i, del α i ^ 2 * sip b c i) * (2 * ∑ i, sip b c i)) := by
  have h1 : (inner ℝ (diag α) (diag α) : ℝ) = ∑ i, α i ^ 2 := by
    rw [inner_def]; simp [pow_two]
  have h2 : ∀ x : Fin 3 → Oct, (inner ℝ (diag α) (Albert.mk 0 x) : ℝ) = 0 := fun x => by
    rw [inner_def]; simp
  have h3 : ∀ x y : Fin 3 → Oct, (inner ℝ (Albert.mk 0 x) (Albert.mk 0 y) : ℝ) =
      2 * ∑ i, sip x y i := fun x y => by
    rw [inner_mk, Finset.mul_sum]; simp [sip]
  have h4 := inner_dd_diag α b b
  have h5 := inner_dd_diag α c c
  have h6 := inner_dd_diag α c b
  simp only [sip_self] at h4 h5
  rw [M0A, h1, real_inner_comm (diag α), h2, h2, h3, h3, h3, dd_swap (diag α) (Albert.mk 0 c),
    inner_neg_left, inner_neg_right, inner_neg_left, h4, h5, h6]
  simp only [sip_self, sip_comm b c]
  ring

/-- The formula (7): `M₀ - 2 M₁` for a traceless diagonal `a` and `b`, `c` with zero diagonal. -/
theorem formula_seven (hα : α 0 + α 1 + α 2 = 0) :
    M0A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) -
        2 * M1A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) =
      4 / 3 * ∑ i, ((∑ j, del α j ^ 2) + 21 * del α i ^ 2) * (nsq b i * nsq c i - sip b c i ^ 2) +
      8 / 3 * ∑ i, (2 * (∑ j, del α j ^ 2) - 3 * del α i ^ 2) *
        (nsq b (i + 1) * nsq c (i + 2) + nsq b (i + 2) * nsq c (i + 1)) +
      4 / 3 * ∑ i, (7 * (∑ j, del α j ^ 2) - 6 * del α i ^ 2) *
        (sip b c (i + 1) * sip b c (i + 2)) -
      4 * ∑ i, (5 * (∑ j, del α j ^ 2) - 6 * del α i ^ 2) * zip b c i := by
  have h : α 2 = -(α 0 + α 1) := by linarith
  rw [M0A_eq, M1A_eq, inner_CA, inner_CA, inner_U, inner_U, inner_UV, inner_BC, inner_dd_zd]
  simp only [sip_comm b c, zip_comm b c, Fin.sum_univ_three, zero_add, Fin.isValue,
    show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl, del, h]
  ring

/-! ### The estimate -/

/-- `⟨x y, u v⟩ ≤ ⟨x, u⟩⟨v, y⟩ + |x ∧ u| |v ∧ y|` for octonions. -/
lemma inner_mul_le (x y u v : Oct) : (inner ℝ (x * y) (u * v) : ℝ) ≤ inner ℝ x u * inner ℝ v y +
    √(inner ℝ x x * inner ℝ u u - inner ℝ x u ^ 2) *
      √(inner ℝ v v * inner ℝ y y - inner ℝ v y ^ 2) := by
  have cs : ∀ p r : Oct, 0 ≤ (inner ℝ p p : ℝ) * inner ℝ r r - inner ℝ p r ^ 2 := fun p r => by
    have := real_inner_mul_inner_self_le p r
    linarith
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    simp only [zero_mul, inner_zero_left, zero_add]
    positivity
  rcases eq_or_ne v 0 with hv | hv
  · subst hv
    simp only [mul_zero, zero_mul, inner_zero_left, inner_zero_right, zero_add]
    positivity
  have hx' : 0 < (inner ℝ x x : ℝ) := real_inner_self_pos.2 hx
  have hv' : 0 < (inner ℝ v v : ℝ) := real_inner_self_pos.2 hv
  have h1 := real_inner_mul_inner_self_le
    (x * ((inner ℝ v v : ℝ) • y - (inner ℝ v y : ℝ) • v))
    (((inner ℝ x x : ℝ) • u - (inner ℝ x u : ℝ) • x) * v)
  have h2 : (inner ℝ (x * ((inner ℝ v v : ℝ) • y - (inner ℝ v y : ℝ) • v))
      (((inner ℝ x x : ℝ) • u - (inner ℝ x u : ℝ) • x) * v) : ℝ) =
      inner ℝ x x * inner ℝ v v * (inner ℝ (x * y) (u * v) - inner ℝ x u * inner ℝ v y) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, Oct.inner_mul_mul_left,
      Oct.inner_mul_mul_right, real_inner_comm v y]
    ring
  have h3 : ∀ p r : Oct, (inner ℝ ((inner ℝ p p : ℝ) • r - (inner ℝ p r : ℝ) • p)
      ((inner ℝ p p : ℝ) • r - (inner ℝ p r : ℝ) • p) : ℝ) =
      inner ℝ p p * (inner ℝ p p * inner ℝ r r - inner ℝ p r ^ 2) := fun p r => by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p r]
    ring
  rw [h2, Oct.inner_mul_self, Oct.inner_mul_self, h3, h3] at h1
  set S := (inner ℝ x x : ℝ) * inner ℝ u u - inner ℝ x u ^ 2
  set S' := (inner ℝ v v : ℝ) * inner ℝ y y - inner ℝ v y ^ 2
  have h4 : (inner ℝ (x * y) (u * v) - inner ℝ x u * inner ℝ v y : ℝ) ^ 2 ≤ (√S * √S') ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (cs x u), Real.sq_sqrt (cs v y)]
    have h5 : 0 < ((inner ℝ x x : ℝ) * inner ℝ v v) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h5
    linarith
  have h5 := abs_le_of_sq_le_sq h4 (by positivity)
  linarith [le_of_abs_le h5]

lemma zip_le (i : Fin 3) : zip b c i ≤ sip b c (i + 1) * sip b c (i + 2) +
    √(nsq b (i + 1) * nsq c (i + 1) - sip b c (i + 1) ^ 2) *
      √(nsq b (i + 2) * nsq c (i + 2) - sip b c (i + 2) ^ 2) :=
  inner_mul_le (b (i + 1)) (c (i + 2)) (c (i + 1)) (b (i + 2))

/-- `x y' + x' y ≥ 2 (s s' + t t')` when `x y = s² + t²` and `x' y' = s'² + t'²`. -/
lemma two_mul_le {x y x' y' s t s' t' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (h : x * y = s ^ 2 + t ^ 2) (h' : x' * y' = s' ^ 2 + t' ^ 2) :
    2 * (s * s' + t * t') ≤ x * y' + x' * y := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : (x * y' + x' * y) ^ 2 = (x * y' - x' * y) ^ 2 + 4 * ((x * y) * (x' * y')) := by ring
  rw [h1, h, h']
  nlinarith [sq_nonneg (x * y' - x' * y), sq_nonneg (s * t' - t * s')]

end

/-- The quadratic form at the end of the proof of Theorem H.2 is nonnegative; the paper's argument
by the characteristic polynomial is replaced by a sum of three squares. -/
lemma form_nonneg (δ t : Fin 3 → ℝ) (h : δ 0 + δ 1 + δ 2 = 0) :
    0 ≤ ∑ i, ((∑ j, δ j ^ 2) + 21 * δ i ^ 2) * t i ^ 2 -
      ∑ i, (7 * (∑ j, δ j ^ 2) - 6 * δ i ^ 2) * (t (i + 1) * t (i + 2)) := by
  have h2 : δ 2 = -(δ 0 + δ 1) := by linarith
  simp only [Fin.sum_univ_three, zero_add, Fin.isValue,
    show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl, h2]
  generalize δ 0 = x
  generalize δ 1 = y
  generalize t 0 = u
  generalize t 1 = v
  generalize t 2 = w
  have h3 : 0 ≤ 23 * (u * x + u * y / 23 - 4 * v * x / 23 - 2 * v * y / 23 - 7 * w * x / 23 -
      2 * w * y / 23) ^ 2 + 45 / 23 * (u * y + 3 * v * x / 5 - 2 * v * y - 12 * w * x / 5 -
      2 * w * y) ^ 2 + 3 / 5 * (v * x + 5 * v * y - 4 * w * x - 5 * w * y) ^ 2 := by positivity
  linarith

/-- `M₀ - 2 M₁ ≥ 0` for a traceless diagonal `a` and `b`, `c` with zero diagonal. -/
theorem moments_nonneg (α : Fin 3 → ℝ) (b c : Fin 3 → Oct) (hα : α 0 + α 1 + α 2 = 0) :
    0 ≤ M0A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) -
      2 * M1A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) := by
  rw [formula_seven α b c hα]
  set t : Fin 3 → ℝ := fun i => √(nsq b i * nsq c i - sip b c i ^ 2) with ht
  have h1 : ∀ i, nsq b i * nsq c i - sip b c i ^ 2 = t i ^ 2 := fun i => by
    rw [ht, Real.sq_sqrt]
    have := real_inner_mul_inner_self_le (b i) (c i)
    rw [nsq, nsq, sip]; linarith
  have hδ : del α 0 + del α 1 + del α 2 = 0 := by
    simp only [del, zero_add, Fin.isValue, show (1 + 1 : Fin 3) = 2 from rfl,
      show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
      show (2 + 2 : Fin 3) = 1 from rfl]
    ring
  have h2 := form_nonneg (del α) t hδ
  set σ := ∑ j, del α j ^ 2 with hσ
  have h3 : ∀ i, 3 * del α i ^ 2 ≤ 2 * σ := fun i => by
    have h : del α i + del α (i + 1) + del α (i + 2) = 0 := by
      simp only [del, add_one_one, add_one_two, add_two_one, add_two_two]; ring
    rw [hσ, sum_three i]
    have h' : del α i = -(del α (i + 1) + del α (i + 2)) := by linarith
    rw [h']
    nlinarith [sq_nonneg (del α (i + 1) - del α (i + 2))]
  have h4 : ∀ i, (2 * σ - 3 * del α i ^ 2) *
      (2 * (sip b c (i + 1) * sip b c (i + 2) + t (i + 1) * t (i + 2))) ≤
      (2 * σ - 3 * del α i ^ 2) *
        (nsq b (i + 1) * nsq c (i + 2) + nsq b (i + 2) * nsq c (i + 1)) := fun i =>
    mul_le_mul_of_nonneg_left (two_mul_le real_inner_self_nonneg real_inner_self_nonneg
      real_inner_self_nonneg real_inner_self_nonneg (by linarith [h1 (i + 1)])
      (by linarith [h1 (i + 2)])) (by linarith [h3 i])
  have h5 : ∀ i, (5 * σ - 6 * del α i ^ 2) * zip b c i ≤ (5 * σ - 6 * del α i ^ 2) *
      (sip b c (i + 1) * sip b c (i + 2) + t (i + 1) * t (i + 2)) := fun i =>
    mul_le_mul_of_nonneg_left (zip_le b c i) (by
      have : 0 ≤ σ := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith [h3 i])
  have h4' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
  have h5' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  simp only [h1]
  have h6 : 4 / 3 * (∑ i, (σ + 21 * del α i ^ 2) * t i ^ 2 -
      ∑ i, (7 * σ - 6 * del α i ^ 2) * (t (i + 1) * t (i + 2))) =
      4 / 3 * ∑ i, (σ + 21 * del α i ^ 2) * t i ^ 2 +
      8 / 3 * ∑ i, (2 * σ - 3 * del α i ^ 2) *
        (2 * (sip b c (i + 1) * sip b c (i + 2) + t (i + 1) * t (i + 2))) +
      4 / 3 * ∑ i, (7 * σ - 6 * del α i ^ 2) * (sip b c (i + 1) * sip b c (i + 2)) -
      4 * ∑ i, (5 * σ - 6 * del α i ^ 2) *
        (sip b c (i + 1) * sip b c (i + 2) + t (i + 1) * t (i + 2)) := by
    simp only [Fin.sum_univ_three]; ring
  linarith

end

end WeightFourDatum
