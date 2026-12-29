/-
"Three Models, One Forcing", Sections 3 and 4: the induced space `I(s)` as a space of functions on
`Mp₂(ℝ)`, its vector `v_{s,k}` of `K̃`-type `k`, and the integrals `𝒥_n` of Definition 4.1.

At `g = ñ(x)ã(y)k̃(θ)` and `z = x + iy` the value `v_{s,k}(w̃ ñ(u) g)` is `e^{ikθ}` times the
twisted Poisson kernel `P_s^{(k)}(z,-u)`. So `𝒥_0 v_{s,k}` is the Poisson transform of `1`
(Theorems 3.7 and 7.3(1)), and `𝒥_n v_{s,k}` for `n ≠ 0` is the Fourier transform of the kernel,
which is Whittaker's function (Theorem 4.2, Corollary 4.3) with the constant of equation (N-C).

The `K̃`-types are half-integers, so `k` is written as `m/2` with an integer `m`.
-/
import ThreeModels.Boundary
import ThreeModels.Continuation
import ThreeModels.Metaplectic
import Mathlib.Analysis.Complex.Liouville

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups

/-- The point `i` of the upper half-plane. -/
local notation "𝐢" => UpperHalfPlane.I

/-! ### The space `I(s)` and its `K̃`-types -/

/-- The left equivariance of `I(s)`: `v(ñ(x) ã(y) g) = y^s v(g)`. -/
def InI (s : ℂ) (v : Mp → ℂ) : Prop :=
  ∀ (x y : ℝ) (hy : 0 < y) (g : Mp), v (Mp.nUp x * Mp.aUp y hy * g) = (y : ℂ) ^ s * v g

/-- `v` is of right `K̃`-type `k`: `v(g k̃(θ)) = e^{ikθ} v(g)`. -/
def RightType (k : ℝ) (v : Mp → ℂ) : Prop :=
  ∀ (g : Mp) (θ : ℝ), v (g * Mp.kUp θ) = exp (k * θ * I) * v g

/-- The vector `v_{s,k}` of `I(s)` with `k = m/2`, in terms of the square root `r` of `ci + d`:
`v_{s,k}(g) = |r|^{-4s} (r/|r|)^{-m}`. By `vec_nak` its value at `ñ(x)ã(y)k̃(θ)` is
`y^s e^{ikθ}`. -/
noncomputable def vec (s : ℂ) (m : ℤ) (g : Mp) : ℂ :=
  (‖g.root 𝐢‖ : ℂ) ^ (-4 * s) * (g.root 𝐢 / ‖g.root 𝐢‖) ^ (-m)

lemma norm_root_pos (g : Mp) : 0 < ‖g.root 𝐢‖ := norm_pos_iff.2 (g.root_ne_zero _)

lemma root_left (x : ℝ) {y : ℝ} (hy : 0 < y) (g : Mp) :
    (Mp.nUp x * Mp.aUp y hy * g).root 𝐢 = (y ^ (-1 / 4 : ℝ) : ℝ) * g.root 𝐢 := by
  simp only [Mp.root_mul, Mp.root_nUp, one_mul, Mp.root_aUp]

lemma root_right (g : Mp) (θ : ℝ) :
    (g * Mp.kUp θ).root 𝐢 = g.root 𝐢 * exp ((-(θ / 2) : ℝ) * I) := by
  rw [Mp.root_mul, Mp.kUp_act, Mp.root_kUp_I]
  push_cast; ring

/-- `(y^a)^c = y^{ac}` for `y > 0` and real `a`. -/
lemma ofReal_rpow_cpow {y : ℝ} (hy : 0 < y) (a : ℝ) (c : ℂ) :
    ((y ^ a : ℝ) : ℂ) ^ c = (y : ℂ) ^ (a * c) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.rpow_pos_of_pos hy a).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hy.ne'), ← ofReal_log (Real.rpow_nonneg hy.le _),
    ← ofReal_log hy.le, Real.log_rpow hy]
  congr 1; push_cast; ring

lemma rpow_quarter {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ^ (-4 * s) = (y : ℂ) ^ s := by
  rw [ofReal_rpow_cpow hy]
  congr 1; push_cast; ring

/-- `v_{s,k}` is in `I(s)`. -/
theorem vec_left (s : ℂ) (m : ℤ) : InI s (vec s m) := by
  intro x y hy g
  have hq : 0 < y ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hy _
  have hr := norm_root_pos g
  rw [vec, root_left, norm_mul, norm_real, Real.norm_of_nonneg hq.le, ofReal_mul,
    mul_cpow_ofReal_nonneg hq.le hr.le, rpow_quarter hy,
    mul_div_mul_left _ _ (ofReal_ne_zero.2 hq.ne'), vec, mul_assoc]

lemma exp_zpow_half (m : ℤ) (θ : ℝ) :
    exp ((-(θ / 2) : ℝ) * I) ^ (-m) = exp (((m / 2 : ℝ) : ℂ) * θ * I) := by
  rw [← exp_int_mul]; congr 1; push_cast; ring

/-- `v_{s,k}` has right `K̃`-type `k`. -/
theorem vec_right (s : ℂ) (m : ℤ) : RightType (m / 2) (vec s m) := by
  intro g θ
  rw [vec, root_right, norm_mul, norm_exp_ofReal_mul_I, mul_one, mul_div_right_comm, mul_zpow,
    exp_zpow_half, vec]
  ring

/-- `v_{s,k}(1) = 1`. -/
theorem vec_one (s : ℂ) (m : ℤ) : vec s m 1 = 1 := by simp [vec]

/-- `v_{s,k}(ñ(x)ã(y)k̃(θ)) = y^s e^{ikθ}`. -/
theorem vec_nak (s : ℂ) (m : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    vec s m (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      (y : ℂ) ^ s * exp (((m / 2 : ℝ) : ℂ) * θ * I) := by
  rw [vec_right s m _ θ, ← mul_one (Mp.nUp x * Mp.aUp y hy), vec_left s m x y hy, vec_one]
  ring

/-- **Each `K̃`-type occurs once in `I(s)`**: a vector of `I(s)` of right `K̃`-type `m/2` is the
multiple `v(1)` of `v_{s,m/2}`. -/
theorem eq_smul_vec {s : ℂ} {m : ℤ} {v : Mp → ℂ} (h1 : InI s v) (h2 : RightType (m / 2) v) :
    v = v 1 • vec s m := by
  funext g
  obtain ⟨θ, hθ⟩ := Mp.iwasawa g
  have hy := (g.mat • 𝐢 : ℍ).im_pos
  rw [hθ, Pi.smul_apply, vec_nak, h2, ← mul_one (Mp.nUp _ * Mp.aUp _ _), h1, smul_eq_mul]
  ring

/-- The non-trivial element of the kernel of `Mp₂(ℝ) → SL₂(ℝ)` acts on a vector of type `k = m/2` by
`(-1)^m`. -/
theorem rightType_eps {m : ℤ} {v : Mp → ℂ} (h : RightType (m / 2) v) (g : Mp) :
    v (g * Mp.eps) = (-1) ^ m * v g := by
  rw [← Mp.kUp_two_pi, h]
  congr 1
  rw [← exp_pi_mul_I, ← exp_int_mul]
  congr 1; push_cast; ring

lemma kUp_four_pi : Mp.kUp (4 * Real.pi) = 1 := by
  rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Mp.kUp_add, Mp.kUp_two_pi,
    Mp.eps_mul_self]

/-- **The `K̃`-types of functions on `Mp₂(ℝ)` are half-integers**: if `v ≠ 0` has right `K̃`-type
`k`, then `2k` is an integer. -/
theorem rightType_half {k : ℝ} {v : Mp → ℂ} (h : RightType k v) (hv : v ≠ 0) :
    ∃ m : ℤ, k = m / 2 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hv
  have h1 := h g (4 * Real.pi)
  rw [kUp_four_pi, mul_one] at h1
  have h2 : exp (k * ((4 * Real.pi : ℝ) : ℂ) * I) = 1 := by
    have := mul_right_cancel₀ hg (h1.symm.trans (one_mul (v g)).symm)
    exact this
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h2
  refine ⟨n, ?_⟩
  have h3 : ((4 * Real.pi * k : ℝ) : ℂ) = ((2 * Real.pi * n : ℝ) : ℂ) := by
    refine mul_right_cancel₀ I_ne_zero ?_
    push_cast at hn ⊢
    linear_combination hn
  have h4 := ofReal_injective h3
  have := Real.pi_pos
  rw [eq_div_iff two_ne_zero]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero this.ne') ?_
  linarith

/-- **The `K̃`-types of functions on `SL₂(ℝ)` are integers** (first part of the proof of
Theorem 3.7): if `v ≠ 0` has right `K̃`-type `k` and factors through `Mp₂(ℝ) → SL₂(ℝ)`, then `k` is
an integer. In particular `3/2` does not occur. -/
theorem rightType_descends {k : ℝ} {u : SL(2, ℝ) → ℂ} (h : RightType k (fun g => u (Mp.proj g)))
    (hu : u ≠ 0) : ∃ m : ℤ, k = m := by
  obtain ⟨γ, hγ⟩ := Function.ne_iff.1 hu
  obtain ⟨g, hg⟩ := Mp.proj_surjective γ
  have hv : (fun g => u (Mp.proj g)) ≠ 0 := Function.ne_iff.2 ⟨g, by rw [hg]; exact hγ⟩
  obtain ⟨m, rfl⟩ := rightType_half h hv
  have h1 := rightType_eps h g
  simp only [map_mul, Mp.proj_apply, Mp.mat_eps, mul_one] at h1
  rw [Mp.proj_apply] at hg
  rw [hg] at h1
  have h2 : ((-1 : ℂ)) ^ m = 1 :=
    (mul_right_cancel₀ hγ ((one_mul (u γ)).trans h1)).symm
  rcases Int.even_or_odd m with he | ho
  · obtain ⟨j, rfl⟩ := he
    exact ⟨j, by push_cast; ring⟩
  · rw [ho.neg_one_zpow] at h2
    norm_num at h2

/-! ### The Weyl element -/

/-- The lift `w̃ = k̃(-π/2)` of `w = (0, -1; 1, 0)`. -/
noncomputable def Mp.wUp : Mp := Mp.kUp (-(Real.pi / 2))

/-- The matrix of `w̃` is `(0, -1; 1, 0)`. -/
theorem Mp.mat_wUp : (Mp.wUp.mat : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  change (Mp.kMat (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  simp [Mp.kMat]

/-- The square root of `w̃` is the principal branch of `τ^{1/2}`. -/
theorem Mp.root_wUp (τ : ℍ) : Mp.wUp.root τ = (τ : ℂ) ^ (1 / 2 : ℂ) := by
  have h0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hn : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.2 h0
  have h1 := arg_nonneg_iff.2 τ.im_pos.le
  have h2 := arg_le_pi (τ : ℂ)
  have e : exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) * ((Real.cos (-(Real.pi / 2)) : ℂ) -
      τ * (Real.sin (-(Real.pi / 2)) : ℂ)) =
      (‖(τ : ℂ)‖ : ℂ) * exp (((arg τ - Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have e2 : exp (((arg τ - Real.pi / 2 : ℝ) : ℂ) * I) =
        exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) * exp (arg τ * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [e2]
    push_cast
    linear_combination -exp (-(Real.pi / 2) * I : ℂ) * norm_mul_exp_arg_mul_I (τ : ℂ)
  change exp (-(((-(Real.pi / 2) : ℝ) : ℂ) / 2) * I) * (_ : ℂ) ^ (1 / 2 : ℂ) = _
  rw [e, cpow_polar hn (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  conv_rhs => rw [← norm_mul_exp_arg_mul_I (τ : ℂ),
    cpow_polar hn (by linarith [Real.pi_pos]) h2]
  rw [mul_left_comm, ← exp_add]
  congr 2
  push_cast; ring

/-- `v_{s,k}(w̃ ñ(u) g)` is the twisted Poisson kernel at `z = g i` and `-u`, times the phase of
`g`. -/
theorem vec_w (s : ℂ) (m : ℤ) (u : ℝ) (g : Mp) :
    vec s m (Mp.wUp * Mp.nUp u * g) = (g.root 𝐢 / ‖g.root 𝐢‖) ^ (-m) *
      poissonKernel s (m / 2) ((g.mat • 𝐢 : ℍ) : ℂ) (-u) := by
  have hr := norm_root_pos g
  have him := Mp.im_act g
  set z : ℍ := g.mat • 𝐢 with hz
  set w : ℍ := (Mp.nUp u).mat • z with hw
  have hw1 : (w : ℂ) = z - ((-u : ℝ) : ℂ) := by rw [hw, Mp.nUp_act]; push_cast; ring
  have hwn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 w.ne_zero
  have h1 : (Mp.wUp * Mp.nUp u * g).root 𝐢 = (w : ℂ) ^ (1 / 2 : ℂ) * g.root 𝐢 := by
    rw [Mp.root_mul, Mp.root_mul, Mp.root_nUp, mul_one, Mp.root_wUp]
  have h2 : (w : ℂ) ^ (1 / 2 : ℂ) =
      ((‖(w : ℂ)‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exp ((-(-arg (w : ℂ) / 2) : ℝ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (w : ℂ),
      cpow_polar hwn (neg_pi_lt_arg _) (arg_le_pi _)]
    rw [ofReal_cpow hwn.le]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  have hq : 0 < ‖(w : ℂ)‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hwn _
  have h3 : ‖(Mp.wUp * Mp.nUp u * g).root 𝐢‖ = ‖(w : ℂ)‖ ^ (1 / 2 : ℝ) * ‖g.root 𝐢‖ := by
    rw [h1, h2, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hq.le]
  have h4 : (Mp.wUp * Mp.nUp u * g).root 𝐢 / (‖(Mp.wUp * Mp.nUp u * g).root 𝐢‖ : ℂ) =
      exp ((-(-arg (w : ℂ) / 2) : ℝ) * I) * (g.root 𝐢 / ‖g.root 𝐢‖) := by
    rw [h3, h1, h2, ofReal_mul]
    have a1 : ((‖(w : ℂ)‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
    have a2 : (‖g.root 𝐢‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    field_simp
  have him' : (z : ℂ).im = (‖g.root 𝐢‖ ^ 4)⁻¹ := him
  have h5 : ((‖(w : ℂ)‖ ^ (1 / 2 : ℝ) * ‖g.root 𝐢‖ : ℝ) : ℂ) ^ (-4 * s) =
      (((z : ℂ).im / ‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s := by
    have hb : 0 < ‖(w : ℂ)‖ ^ (1 / 2 : ℝ) * ‖g.root 𝐢‖ := mul_pos hq hr
    have e : (z : ℂ).im / ‖(w : ℂ)‖ ^ 2 =
        (‖(w : ℂ)‖ ^ (1 / 2 : ℝ) * ‖g.root 𝐢‖) ^ (-4 : ℝ) := by
      rw [him', Real.rpow_neg hb.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        mul_pow, ← Real.rpow_natCast (‖(w : ℂ)‖ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hwn.le,
        show (1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [e, ofReal_rpow_cpow hb]
    congr 1
    push_cast; ring
  rw [vec, h4, h3, h5, mul_zpow, exp_zpow_half, poissonKernel, twist, ← hw1]
  have e6 : exp (((m / 2 : ℝ) : ℂ) * ((-arg (w : ℂ) : ℝ) : ℂ) * I) =
      exp (-(((m / 2 : ℝ) : ℂ) * arg (w : ℂ)) * I) := by
    congr 1; push_cast; ring
  rw [e6]
  ring

/-! ### The Jacquet integrals -/

/-- **Definition 4.1**, the integral `(𝒥_n v)(g) = ∫ v(w̃ ñ(u) g) e^{-2πinu} du`. For `n = 0` it is
the intertwining operator `𝒥_0` of Section 3. -/
noncomputable def jacquet (n : ℝ) (v : Mp → ℂ) (g : Mp) : ℂ :=
  ∫ u : ℝ, v (Mp.wUp * Mp.nUp u * g) * exp (-(2 * Real.pi * n * u) * I)

/-- **Theorem 4.2, the `N`-equivariance**, for every function `v` on the group:
`(𝒥_n v)(ñ(x) g) = e^{2πinx} (𝒥_n v)(g)`. -/
theorem jacquet_left (n : ℝ) (v : Mp → ℂ) (x : ℝ) (g : Mp) :
    jacquet n v (Mp.nUp x * g) = exp (2 * Real.pi * n * x * I) * jacquet n v g := by
  rw [jacquet, jacquet, ← integral_const_mul]
  rw [← integral_sub_right_eq_self (fun u : ℝ => v (Mp.wUp * Mp.nUp u * (Mp.nUp x * g)) *
    exp (-(2 * Real.pi * n * u) * I)) x]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [← mul_assoc, mul_assoc Mp.wUp, ← Mp.nUp_add, sub_add_cancel,
    show (-(2 * Real.pi * n * ((u - x : ℝ) : ℂ)) * I : ℂ) =
      2 * Real.pi * n * x * I + -(2 * Real.pi * n * u) * I by push_cast; ring, exp_add]
  ring

/-- **Theorem 4.2, the right `K̃`-covariance**: `𝒥_n` keeps the right `K̃`-type. -/
theorem jacquet_right (n : ℝ) {k : ℝ} {v : Mp → ℂ} (h : RightType k v) :
    RightType k (jacquet n v) := by
  intro g θ
  rw [jacquet, jacquet, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [← mul_assoc, h]
  ring

/-- `𝒥_n` commutes with the right translations of the group. -/
theorem jacquet_translate (n : ℝ) (v : Mp → ℂ) (h g : Mp) :
    jacquet n (fun g => v (g * h)) g = jacquet n v (g * h) := by
  simp only [jacquet, mul_assoc]

/-- `(yz)^c = y^c z^c` for `y > 0`. -/
lemma ofReal_mul_cpow {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    ((y : ℂ) * z) ^ c = (y : ℂ) ^ c * z ^ c := by
  have h0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero h0 hz), log_ofReal_mul hy hz, cpow_def_of_ne_zero h0,
    cpow_def_of_ne_zero hz, ← ofReal_log hy.le, add_mul, exp_add]

/-- `w̃ ñ(u) ã(y) = ã(1/y) w̃ ñ(u/y)`. -/
theorem Mp.w_n_a (u : ℝ) {y : ℝ} (hy : 0 < y) :
    Mp.wUp * Mp.nUp u * Mp.aUp y hy =
      Mp.aUp y⁻¹ (inv_pos.2 hy) * (Mp.wUp * Mp.nUp (y⁻¹ * u)) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hw : ∀ τ : ℍ, ((Mp.wUp.mat • τ : ℍ) : ℂ) = -1 / τ := by
    intro τ
    have h := Mp.mat_wUp
    have h00 : Mp.wUp.mat 0 0 = 0 := congrFun (congrFun h 0) 0
    have h01 : Mp.wUp.mat 0 1 = -1 := congrFun (congrFun h 0) 1
    have h10 : Mp.wUp.mat 1 0 = 1 := congrFun (congrFun h 1) 0
    have h11 : Mp.wUp.mat 1 1 = 0 := congrFun (congrFun h 1) 1
    rw [coe_act, jac, h00, h01, h10, h11]
    push_cast; ring
  have h1 : (((Mp.nUp u).mat • (Mp.aUp y hy).mat • 𝐢 : ℍ) : ℂ) =
      (y : ℂ) * ((Mp.nUp (y⁻¹ * u)).mat • 𝐢 : ℍ) := by
    rw [Mp.nUp_act, Mp.nUp_act, Mp.aUp_act, coe_I]
    push_cast
    field_simp
  refine Mp.ext_I ?_ ?_
  · ext
    simp only [Mp.mat_mul, mul_smul]
    rw [hw, h1, Mp.aUp_act, hw]
    have h2 := UpperHalfPlane.ne_zero ((Mp.nUp (y⁻¹ * u)).mat • 𝐢 : ℍ)
    push_cast
    field_simp
  · simp only [Mp.root_mul, Mp.root_nUp, mul_one, Mp.mat_mul, mul_smul]
    rw [Mp.root_wUp, Mp.root_wUp, h1, ofReal_mul_cpow hy (UpperHalfPlane.ne_zero _),
      Mp.root_aUp, Mp.root_aUp]
    have e : (y : ℂ) ^ (1 / 2 : ℂ) * ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
        (((y⁻¹) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hy.le,
        ← ofReal_mul, ← Real.rpow_add hy, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le]
      norm_num
    rw [← e]; ring

/-- **`𝒥_0` maps `I(s)` to `I(1-s)`** (Section 3, before Theorem 3.4). -/
theorem jacquet_zero_left {s : ℂ} {v : Mp → ℂ} (h : InI s v) : InI (1 - s) (jacquet 0 v) := by
  intro x y hy g
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [mul_assoc, jacquet_left]
  simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul]
  simp only [jacquet, ofReal_zero, mul_zero, zero_mul, neg_zero, exp_zero, mul_one]
  have h1 : ∀ u : ℝ, v (Mp.wUp * Mp.nUp u * (Mp.aUp y hy * g)) =
      (y : ℂ) ^ (-s) * v (Mp.wUp * Mp.nUp (y⁻¹ * u) * g) := by
    intro u
    have h2 := h 0 y⁻¹ (inv_pos.2 hy) (Mp.wUp * Mp.nUp (y⁻¹ * u) * g)
    have h3 : Mp.nUp 0 = 1 := Mp.ext_I (by ext; rw [Mp.nUp_act]; simp) (by simp)
    rw [h3, one_mul, ← mul_assoc, ← Mp.w_n_a u hy, mul_assoc] at h2
    rw [h2, ofReal_inv, inv_cpow _ _ (by
      rw [arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm), ← cpow_neg]
  simp_rw [h1]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ => v (Mp.wUp * Mp.nUp u * g)) y⁻¹, inv_inv,
    abs_of_pos hy, real_smul, sub_eq_add_neg, cpow_add _ _ hy0, cpow_one]
  ring

lemma im_cpow (g : Mp) (s : ℂ) :
    (((g.mat • 𝐢 : ℍ) : ℂ).im : ℂ) ^ s = (‖g.root 𝐢‖ : ℂ) ^ (-4 * s) := by
  have hr := norm_root_pos g
  have h : ((g.mat • 𝐢 : ℍ) : ℂ).im = ‖g.root 𝐢‖ ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hr.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Mp.im_act g
  rw [h, ofReal_rpow_cpow hr]
  congr 1; push_cast; ring

/-- **The scalar of `𝒥_0` on `v_{s,k}`** (Section 3, the first statement of Theorem 3.7):
`𝒥_0 v_{s,k} = e^{-iπk/2} c(s,k) v_{1-s,k}`. The integrals converge for `Re s > 1/2`. -/
theorem jacquet_zero_vec (s : ℂ) (m : ℤ) :
    jacquet 0 (vec s m) =
      (exp (-(Real.pi * (m / 2 : ℝ) / 2) * I) * cFn s (m / 2)) • vec (1 - s) m := by
  funext g
  have h1 := poisson_one s (m / 2) (z := ((g.mat • 𝐢 : ℍ) : ℂ)) (g.mat • 𝐢 : ℍ).im_pos
  simp only [jacquet, ofReal_zero, mul_zero, zero_mul, neg_zero, exp_zero, mul_one, vec_w]
  rw [integral_const_mul, integral_neg_eq_self (fun u : ℝ => poissonKernel s (m / 2)
    ((g.mat • 𝐢 : ℍ) : ℂ) u)]
  simp only [poisson, mul_one] at h1
  rw [h1, im_cpow, Pi.smul_apply, vec, smul_eq_mul]
  push_cast
  ring

/-- **Theorem 4.2 at a general `g`**: with `z = g i`,
`(𝒥_n v_{s,k})(g) = C_{n,s,k} e^{2πin Re z} (r/|r|)^{-2k} W_{κ_n,s-1/2}(4π|n| Im z)`. -/
theorem jacquet_vec {s : ℂ} (hs : 1 / 2 < s.re) (m : ℤ) {n : ℝ} (hn : n ≠ 0) (g : Mp) :
    jacquet n (vec s m) g = (g.root 𝐢 / ‖g.root 𝐢‖) ^ (-m) * (jacquetConst n s (m / 2) *
      exp (2 * Real.pi * n * ((g.mat • 𝐢 : ℍ) : ℂ).re * I) *
        whittaker (kap (m / 2) n) (s - 1 / 2) (4 * Real.pi * |n| * ((g.mat • 𝐢 : ℍ) : ℂ).im)) := by
  rw [← fourier_poissonKernel hs (m / 2) hn (g.mat • 𝐢 : ℍ).im_pos, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [vec_w, mul_assoc]

/-- The right side of equation (N-W) as a function on the group, for every `s`. -/
noncomputable def whitVec (n : ℝ) (s : ℂ) (m : ℤ) (g : Mp) : ℂ :=
  (g.root 𝐢 / ‖g.root 𝐢‖) ^ (-m) * (jacquetConst n s (m / 2) *
    exp (2 * Real.pi * n * ((g.mat • 𝐢 : ℍ) : ℂ).re * I) *
      whittaker (kap (m / 2) n) (s - 1 / 2) (4 * Real.pi * |n| * ((g.mat • 𝐢 : ℍ) : ℂ).im))

/-- **Theorem 4.2, equation (N-W), the right side in Iwasawa coordinates**: at
`g = ñ(x)ã(y)k̃(θ)` the function `whitVec` is
`C_{n,s,k} e^{2πinx} e^{ikθ} W_{sgn(n)k/2, s-1/2}(4π|n|y)`, `k = m/2`. -/
theorem whitVec_nak (n : ℝ) (s : ℂ) (m : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    whitVec n s m (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      jacquetConst n s (m / 2) * exp (2 * Real.pi * n * x * I) *
        exp (((m / 2 : ℝ) : ℂ) * θ * I) *
          whittaker (kap (m / 2) n) (s - 1 / 2) (4 * Real.pi * |n| * y) := by
  have hq : 0 < y ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hy _
  have h1 : (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ).root 𝐢 =
      (y ^ (-1 / 4 : ℝ) : ℝ) * exp ((-(θ / 2) : ℝ) * I) := by
    rw [Mp.nak_root]; push_cast; ring
  have h2 : (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ).root 𝐢 /
      (‖(Mp.nUp x * Mp.aUp y hy * Mp.kUp θ).root 𝐢‖ : ℂ) = exp ((-(θ / 2) : ℝ) * I) := by
    rw [h1, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hq.le,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hq.ne')]
  have h3 := Mp.nak_act x hy θ
  rw [whitVec, h2, h3, exp_zpow_half]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  ring

/-- **Theorem 4.2, equation (N-W)**, with the constant (N-C). For `n ≠ 0`, `k = m/2` and
`Re s > 1/2` the integral `𝒥_n v_{s,k}` at `g = ñ(x)ã(y)k̃(θ)` is
`C_{n,s,k} e^{2πinx} e^{ikθ} W_{sgn(n)k/2, s-1/2}(4π|n|y)`. -/
theorem jacquet_nak {s : ℂ} (hs : 1 / 2 < s.re) (m : ℤ) {n : ℝ} (hn : n ≠ 0) (x : ℝ) {y : ℝ}
    (hy : 0 < y) (θ : ℝ) :
    jacquet n (vec s m) (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      jacquetConst n s (m / 2) * exp (2 * Real.pi * n * x * I) *
        exp (((m / 2 : ℝ) : ℂ) * θ * I) *
          whittaker (kap (m / 2) n) (s - 1 / 2) (4 * Real.pi * |n| * y) :=
  (jacquet_vec hs m hn _).trans (whitVec_nak n s m x hy θ)

/-! ### The continuation in `s` -/

lemma differentiable_jacquetConst {n : ℝ} (hn : n ≠ 0) (k : ℝ) :
    Differentiable ℂ fun s => jacquetConst n s k := by
  have h1 : Differentiable ℂ fun s : ℂ => (Real.pi : ℂ) ^ s :=
    Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  have h2 : Differentiable ℂ fun s : ℂ => ((|n| : ℝ) : ℂ) ^ (s - 1) :=
    Differentiable.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 (abs_pos.2 hn).ne'))
  have h3 : Differentiable ℂ fun s : ℂ => (Gamma (s + kap k n))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  simp only [jacquetConst, div_eq_mul_inv _ (Gamma _)]
  exact ((h1.fun_mul h2).fun_mul h3).const_mul _

/-- **The analytic continuation in Definition 4.1**: for `n ≠ 0` and fixed `g` the integral
`(𝒥_n v_{s,k})(g)`, `Re s > 1/2`, has exactly one entire continuation in `s`. It is the right side
of (N-W). -/
theorem jacquet_continuation (m : ℤ) {n : ℝ} (hn : n ≠ 0) (g : Mp) :
    Differentiable ℂ (fun s => whitVec n s m g) ∧
    (∀ s : ℂ, 1 / 2 < s.re → jacquet n (vec s m) g = whitVec n s m g) ∧
    ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 1 / 2 < s.re → F s = jacquet n (vec s m) g) →
      F = fun s => whitVec n s m g := by
  have hy : 0 < 4 * Real.pi * |n| * ((g.mat • 𝐢 : ℍ) : ℂ).im :=
    mul_pos (by positivity) (g.mat • 𝐢 : ℍ).im_pos
  have h1 : Differentiable ℂ (fun s => whitVec n s m g) := by
    have h2 : Differentiable ℂ fun s : ℂ => whittaker (kap (m / 2) n) (s - 1 / 2)
        (4 * Real.pi * |n| * ((g.mat • 𝐢 : ℍ) : ℂ).im) :=
      (differentiable_whittaker _ hy).comp (by fun_prop : Differentiable ℂ fun s : ℂ => s - 1 / 2)
    exact (((differentiable_jacquetConst hn _).mul_const _).fun_mul h2).const_mul _
  refine ⟨h1, fun s hs => jacquet_vec hs m hn g, fun F hF h => ?_⟩
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 1)
    (analyticOnNhd_univ_iff_differentiable.2 hF) (analyticOnNhd_univ_iff_differentiable.2 h1) ?_
  have h3 : ∀ᶠ s : ℂ in 𝓝 1, 1 / 2 < s.re :=
    continuous_re.continuousAt.eventually_const_lt (by norm_num)
  filter_upwards [h3] with s hs
  rw [h s hs, jacquet_vec hs m hn g]
  rfl

/-- **Theorem 4.2, equation (N-U)**: the value of the continuation on the unitary axis
`s = 1/2 + iξ` is `C_{n,ξ,k} e^{2πinx} e^{ikθ} W_{sgn(n)k/2, iξ}(4π|n|y)`. -/
theorem whitVec_unitary (n ξ : ℝ) (m : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    whitVec n (1 / 2 + ξ * I) m (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      jacquetConst n (1 / 2 + ξ * I) (m / 2) * exp (2 * Real.pi * n * x * I) *
        exp (((m / 2 : ℝ) : ℂ) * θ * I) *
          whittaker (kap (m / 2) n) (ξ * I) (4 * Real.pi * |n| * y) := by
  rw [whitVec_nak, add_sub_cancel_left]

/-- **The zeros of the constant (N-C)**: for `n ≠ 0` it is `0` exactly when `s + sgn(n) k/2` is a
pole of `Γ`. -/
theorem jacquetConst_eq_zero_iff {n : ℝ} (hn : n ≠ 0) (s : ℂ) (k : ℝ) :
    jacquetConst n s k = 0 ↔ ∃ j : ℕ, s + kap k n = -j := by
  have h1 : (Real.pi : ℂ) ^ s ≠ 0 := fun h =>
    (ofReal_ne_zero.2 Real.pi_ne_zero) ((cpow_eq_zero_iff _ _).1 h).1
  have h2 : ((|n| : ℝ) : ℂ) ^ (s - 1) ≠ 0 := fun h =>
    (ofReal_ne_zero.2 (abs_ne_zero.2 hn)) ((cpow_eq_zero_iff _ _).1 h).1
  rw [jacquetConst, mul_eq_zero, or_iff_right (exp_ne_zero _), div_eq_zero_iff,
    or_iff_right (mul_ne_zero h1 h2), Complex.Gamma_eq_zero_iff]

/-- On the unitary axis and for half-integers `k = m/2`, `m` odd, the constant (N-C) is not `0`. -/
theorem jacquetConst_unitary_ne_zero {n : ℝ} (hn : n ≠ 0) (ξ : ℝ) {m : ℤ} (hm : Odd m) :
    jacquetConst n (1 / 2 + ξ * I) (m / 2) ≠ 0 := by
  rw [Ne, jacquetConst_eq_zero_iff hn]
  rintro ⟨j, hj⟩
  have h1 := congrArg Complex.re hj
  obtain ⟨l, rfl⟩ := hm
  rcases lt_or_gt_of_ne hn with h | h
  · rw [kap, Real.sign_of_neg h] at h1
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, neg_re, natCast_re, div_ofNat_re,
      one_re] at h1
    push_cast at h1
    have h2 : (2 : ℤ) * l = 1 + 4 * j := by
      have : (2 : ℝ) * l = 1 + 4 * j := by linarith
      exact_mod_cast this
    omega
  · rw [kap, Real.sign_of_pos h] at h1
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, neg_re, natCast_re, div_ofNat_re,
      one_re] at h1
    push_cast at h1
    have h2 : (2 : ℤ) * l = -(3 + 4 * j) := by
      have : (2 : ℝ) * l = -(3 + 4 * j) := by linarith
      exact_mod_cast this
    omega

/-- At the reducibility point `s = k/2` of Theorem 7.3(2) the constant (N-C) is `0` for the negative
modes, for every `k`: there the Jacquet integral `𝒥_n v_{s,k}`, `n < 0`, is the zero function. This
agrees with Remark 4.4: the lowest-weight constituent has only positive modes. -/
theorem jacquetConst_reducible {n : ℝ} (hn : n < 0) (k : ℝ) : jacquetConst n (k / 2) k = 0 := by
  rw [jacquetConst_eq_zero_iff hn.ne]
  refine ⟨0, ?_⟩
  rw [kap, Real.sign_of_neg hn]
  push_cast; ring

/-- **Corollary 4.3, positive modes**: at `k = 3/2` and `n > 0` the function is
`C e^{2πinx} e^{3iθ/2} W_{3/4, iξ}(4πny)`, `C = e^{-3πi/4} π^s n^{s-1} / Γ(s+3/4)`. -/
theorem whitVec_three_halves_pos {n : ℝ} (hn : 0 < n) (ξ x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    whitVec n (1 / 2 + ξ * I) 3 (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      exp (-(3 * Real.pi / 4) * I) * ((Real.pi : ℂ) ^ (1 / 2 + ξ * I) *
        (n : ℂ) ^ (-1 / 2 + ξ * I) / Gamma (5 / 4 + ξ * I)) * exp (2 * Real.pi * n * x * I) *
          exp (3 / 2 * θ * I) * whittaker (3 / 4) (ξ * I) (4 * Real.pi * n * y) := by
  have h1 : ((((3 : ℤ) : ℝ) / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; norm_num
  rw [whitVec_unitary, jacquetConst, kap_pos _ hn, abs_of_pos hn, h1,
    show (-(Real.pi * (3 / 2) / 2) : ℂ) = -(3 * Real.pi / 4) by ring,
    show (1 / 2 + ξ * I - 1 : ℂ) = -1 / 2 + ξ * I by ring,
    show (1 / 2 + ξ * I + 3 / 2 / 2 : ℂ) = 5 / 4 + ξ * I by ring,
    show (3 / 2 / 2 : ℂ) = 3 / 4 by norm_num]

/-- **Corollary 4.3, negative modes**: at `k = 3/2` and `n < 0` the function is
`C e^{2πinx} e^{3iθ/2} W_{-3/4, iξ}(4π|n|y)`, `C = e^{-3πi/4} π^s |n|^{s-1} / Γ(s-3/4)`. -/
theorem whitVec_three_halves_neg {n : ℝ} (hn : n < 0) (ξ x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    whitVec n (1 / 2 + ξ * I) 3 (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      exp (-(3 * Real.pi / 4) * I) * ((Real.pi : ℂ) ^ (1 / 2 + ξ * I) *
        ((|n| : ℝ) : ℂ) ^ (-1 / 2 + ξ * I) / Gamma (-1 / 4 + ξ * I)) *
          exp (2 * Real.pi * n * x * I) * exp (3 / 2 * θ * I) *
            whittaker (-3 / 4) (ξ * I) (4 * Real.pi * |n| * y) := by
  have h1 : ((((3 : ℤ) : ℝ) / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; norm_num
  rw [whitVec_unitary, jacquetConst, kap_neg _ hn, h1,
    show (-(Real.pi * (3 / 2) / 2) : ℂ) = -(3 * Real.pi / 4) by ring,
    show (1 / 2 + ξ * I - 1 : ℂ) = -1 / 2 + ξ * I by ring,
    show (1 / 2 + ξ * I + -(3 / 2 / 2) : ℂ) = -1 / 4 + ξ * I by ring,
    show (-(3 / 2 / 2) : ℂ) = -3 / 4 by norm_num]

end ThreeModels
