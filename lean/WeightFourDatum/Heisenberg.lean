/-
"The Weight-Four Datum", the Heisenberg part of Definition 3.1, and Proposition 3.1 (ii), (iii).

Let `E` be a Euclidean space of finite dimension. A vertex algebra `U` with a linear map `h : E → U`
is a Heisenberg vertex algebra on `E` (`IsHeisenberg`) if `h_a(1) h_b = ⟨a, b⟩ vac`,
`h_a(n) h_b = 0` for `n = 0` and `n ≥ 2`, the `h_a` generate `U`, and `vac ≠ 0`. This is the rank
`dim E` Heisenberg vertex algebra with the form `⟨ , ⟩`; that one exists is proved in
`HeisenbergFock.lean`. In the paper `E` is `V` with the trace form `T`, and "leading normalization
`κ₂ = 1`" is the coefficient 1 in `h_a(1) h_b = T(a, b) vac`, the second-order pole.

With an orthonormal basis `eᵢ` let `ω = ½ ∑ᵢ hᵢ(-1) hᵢ`. Proved are

* `[ω_(m), h_a(n)] = -n h_a(m+n-1)`, and `ω_(0) = L_{-1}` on all of `U`;
* `ω_(1) ω = 2 ω`, `ω_(2) ω = 0`, `ω_(3) ω = ½ (dim E) vac`, so `ω` is a Virasoro vector with the
  central charge `c = dim E`, which is 26 for `V` (`central_charge`, `virasoro`);
* for a trilinear form `t` the state `W_t = ∑ t(eᵢ,eⱼ,e_k) hᵢ(-1) hⱼ(-1) h_k` has weight 3,
  `ω_(2) W_t = 0`, and `ω_(3) W_t = ∑_k (∑ᵢ t(eᵢ,eᵢ,e_k) + t(eᵢ,e_k,eᵢ) + t(e_k,eᵢ,eᵢ)) h_k`.

The last expression is the coefficient of the fourth-order pole in `T(z) W_t(w)`, the "fourth-order
anomaly" of the paper. For the cubic norm it is zero, because the trace of `d_N` is zero, and `W_d`
is a nonzero primary state of weight three (`cubic_primary`).
-/
import WeightFourDatum.VertexFormulas
import WeightFourDatum.Symmetric
import WeightFourDatum.Identities

namespace WeightFourDatum

noncomputable section

open VertexAlgebra Albert
open Module (finrank)

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Heisenberg part of Definition 3.1: `U` with `h : E → U` is a Heisenberg vertex algebra on
the Euclidean space `E`. The rank is `dim E`. -/
structure IsHeisenberg (h : E →ₗ[ℝ] U) : Prop where
  /-- The coefficient of the second-order pole is the form: `κ₂ = 1`. -/
  prod_one : ∀ a b, prod 1 (h a) (h b) = (inner ℝ a b : ℝ) • vac
  prod_zero : ∀ a b, prod 0 (h a) (h b) = 0
  prod_of_two_le : ∀ (n : ℤ) (a b), 2 ≤ n → prod n (h a) (h b) = 0
  /-- `U` is spanned by the elements `h_{a₁}(n₁) ⋯ h_{a_k}(n_k) vac`. -/
  generates : ∀ S : Submodule ℝ U, vac ∈ S → (∀ a (n : ℤ), ∀ u ∈ S, prod n (h a) u ∈ S) → S = ⊤
  vac_ne_zero : (vac : U) ≠ 0

variable {h : E →ₗ[ℝ] U} (H : IsHeisenberg h)

include H in
/-- `[h_a(m), h_b(n)] = m ⟨a, b⟩ δ_{m+n,0}`. -/
theorem IsHeisenberg.comm (m n : ℤ) (a b : E) (c : U) :
    prod m (h a) (prod n (h b) c) = prod n (h b) (prod m (h a) c) +
      if m + n = 0 then ((m : ℝ) * inner ℝ a b) • c else 0 := by
  rw [commutator m n (h a) (h b) c (N := 2) fun k hk =>
      H.prod_of_two_le k a b (by exact_mod_cast hk),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, H.prod_zero, H.prod_one, map_zero, LinearMap.zero_apply,
    smul_zero, zero_add, map_smul, LinearMap.smul_apply, vac_prod, Ring.choose_one_right]
  congr 1
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, ite_eq_left (by omega), smul_smul]
  · rw [ite_eq_right hmn, ite_eq_right (by omega), smul_zero, smul_zero]

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)

/-- The conformal vector `ω = ½ ∑ᵢ hᵢ(-1) hᵢ`. -/
def omega (h : E →ₗ[ℝ] U) : U := (2⁻¹ : ℝ) • ∑ i, prod (-1) (h (e i)) (h (e i))

include H in
/-- The products `ω_(n) h_a` for `n ≥ 0`: `L_{-1} h_a`, `h_a`, and zero for `n ≥ 2`. -/
lemma IsHeisenberg.omega_h (a : E) : prod 0 (omega e h) (h a) = transl (h a) ∧
    prod 1 (omega e h) (h a) = h a ∧ ∀ n : ℤ, 2 ≤ n → prod n (omega e h) (h a) = 0 := by
  have key : ∀ n : ℕ, prod n (omega e h) (h a) = (2⁻¹ : ℝ) • ∑ i, ((inner ℝ (e i) a : ℝ) •
      (if n = 0 then prod (-2) (h (e i)) vac else if n = 1 then h (e i) else 0) +
      (inner ℝ (e i) a : ℝ) • prod ((n : ℤ) - 2) (h (e i)) (vac : U)) := fun n => by
    rw [omega, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normal_prod (n : ℤ) (h (e i)) (h (e i)) (h a) (N := 2)
      (fun k hk => H.prod_of_two_le k _ _ (by push_cast at hk; omega))
      (fun k hk => H.prod_of_two_le k _ _ (by exact_mod_cast hk)),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero, add_zero, H.prod_zero, H.prod_one, map_smul,
      map_zero, show ((-1 : ℤ) - 1) = -2 from rfl, show (n : ℤ) - 1 - 1 = n - 2 by ring]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [H.prod_zero, H.prod_one]
      · simp [H.prod_one, H.prod_of_two_le, prod_vac]
    · rw [H.prod_of_two_le _ _ _ (by omega), H.prod_of_two_le _ _ _ (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), map_zero, map_zero, smul_zero]
      abel
  have h1 : ∑ i, (inner ℝ (e i) a : ℝ) • h (e i) = h a := by
    have := congrArg h (e.sum_repr a)
    simpa [OrthonormalBasis.repr_apply_apply] using this
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · have := key 0
    rw [Nat.cast_zero] at this
    rw [this, ← h1, map_sum]
    simp only [ite_true, zero_sub, ← transl_apply, map_smul, Finset.sum_add_distrib]
    module
  · have := key 1
    rw [Nat.cast_one] at this
    rw [this]
    simp only [one_ne_zero, ite_false, ite_true, show (1 - 2 : ℤ) = -1 from rfl, prod_vac,
      Finset.sum_add_distrib, h1]
    module
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    rw [key m]
    refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (smul_zero _)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), prod_vac_nonneg _ _ (by omega),
      smul_zero, add_zero]

include H in
/-- `[ω_(m), h_a(n)] = -n h_a(m+n-1)`, that is `[L_m, h_a(n)] = -n h_a(m+n)`. -/
theorem IsHeisenberg.omega_comm (m n : ℤ) (a : E) (c : U) :
    prod m (omega e h) (prod n (h a) c) = prod n (h a) (prod m (omega e h) c) -
      (n : ℝ) • prod (m + n - 1) (h a) c := by
  obtain ⟨h0, h1, h2⟩ := H.omega_h e a
  rw [commutator m n (omega e h) (h a) c (N := 2) fun k hk => h2 k (by exact_mod_cast hk),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, h0, h1, Ring.choose_zero_right, Ring.choose_one_right,
    sub_zero, transl_prod, Int.cast_one, one_smul]
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  module

include H in
/-- `ω_(0) = L_{-1}` on all of `U`. -/
theorem IsHeisenberg.omega_zero (u : U) : prod 0 (omega e h) u = transl u := by
  have h1 : LinearMap.eqLocus (prod 0 (omega e h)) (transl : U →ₗ[ℝ] U) = ⊤ := by
    refine H.generates _ ?_ fun a n u hu => ?_
    · rw [LinearMap.mem_eqLocus, prod_vac_nonneg 0 _ le_rfl, transl_vac]
    · rw [LinearMap.mem_eqLocus] at hu ⊢
      rw [H.omega_comm, hu, transl_prod_right, transl_prod, zero_add,
        ← Int.cast_smul_eq_zsmul ℝ]
      abel
  have h2 : u ∈ LinearMap.eqLocus (prod 0 (omega e h)) (transl : U →ₗ[ℝ] U) := by rw [h1]; trivial
  exact h2

include H in
/-- The products `ω_(n) ω`: `ω` is a conformal vector with the central charge `dim E`. -/
theorem IsHeisenberg.omega_omega : prod 0 (omega e h) (omega e h) = transl (omega e h) ∧
    prod 1 (omega e h) (omega e h) = (2 : ℝ) • omega e h ∧ prod 2 (omega e h) (omega e h) = 0 ∧
    prod 3 (omega e h) (omega e h) = (2⁻¹ * (Fintype.card ι : ℝ)) • vac ∧
    ∀ n : ℤ, 4 ≤ n → prod n (omega e h) (omega e h) = 0 := by
  have key : ∀ n : ℤ, prod n (omega e h) (omega e h) = (2⁻¹ : ℝ) • ∑ i,
      (prod (-1) (h (e i)) (prod n (omega e h) (h (e i))) + prod (n - 2) (h (e i)) (h (e i))) :=
    fun n => by
      have h1 : prod n (omega e h) (omega e h) = (2⁻¹ : ℝ) • ∑ i,
          prod n (omega e h) (prod (-1) (h (e i)) (h (e i))) := by
        conv_lhs => rw [omega]
        rw [map_smul, map_sum]; rfl
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [H.omega_comm, show n + -1 - 1 = n - 2 by ring]
      push_cast
      module
  refine ⟨H.omega_zero e _, ?_, ?_, ?_, fun n hn => ?_⟩
  · rw [key]
    simp only [(H.omega_h e _).2.1, show (1 - 2 : ℤ) = -1 from rfl, Finset.sum_add_distrib]
    rw [omega]
    module
  · rw [key]
    simp only [(H.omega_h e _).2.2 2 le_rfl, sub_self, H.prod_zero, map_zero, add_zero,
      Finset.sum_const_zero, smul_zero]
  · rw [key]
    simp only [(H.omega_h e _).2.2 3 (by norm_num), show (3 - 2 : ℤ) = 1 from rfl, H.prod_one,
      map_zero, zero_add, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, one_smul,
      Finset.sum_const, Finset.card_univ, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  · rw [key]
    simp only [(H.omega_h e _).2.2 n (by omega), H.prod_of_two_le (n - 2) _ _ (by omega), map_zero,
      add_zero, Finset.sum_const_zero, smul_zero]

include H in
/-- The Virasoro relations: with `L_m = ω_(m+1)`,
`[L_m, L_n] = (m - n) L_{m+n} + c/12 (m³ - m) δ_{m+n,0}` for `c = dim E`. -/
theorem IsHeisenberg.virasoro (m n : ℤ) (u : U) :
    prod (m + 1) (omega e h) (prod (n + 1) (omega e h) u) -
        prod (n + 1) (omega e h) (prod (m + 1) (omega e h) u) =
      ((m : ℝ) - n) • prod (m + n + 1) (omega e h) u +
        if m + n = 0 then ((Fintype.card ι : ℝ) / 12 * ((m : ℝ) ^ 3 - m)) • u else 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := H.omega_omega e
  rw [commutator (m + 1) (n + 1) (omega e h) (omega e h) u (N := 4) fun k hk =>
    h4 k (by exact_mod_cast hk), add_sub_cancel_left]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, h0, h1, h2, h3, Ring.choose_zero_right, Ring.choose_one_right, sub_zero,
    transl_prod, Int.cast_one, one_smul, map_smul, LinearMap.smul_apply, map_zero,
    LinearMap.zero_apply, smul_zero, add_zero, vac_prod]
  have hc : ((Ring.choose (m + 1) 3 : ℤ) : ℝ) = ((m : ℝ) ^ 3 - m) / 6 := by
    have h5 := Ring.descPochhammer_eq_factorial_smul_choose (m + 1) 3
    have h6 : (2 : Polynomial ℤ).smeval (m + 1) = 2 := by
      rw [← Nat.cast_ofNat, Polynomial.smeval_natCast]; simp
    simp only [descPochhammer_succ_right, descPochhammer_zero, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, pow_one, pow_zero, one_mul, one_smul, Nat.factorial,
      h6] at h5
    have h7 := congrArg (fun z : ℤ => (z : ℝ)) h5
    simp only [nsmul_eq_mul] at h7
    push_cast at h7
    linarith
  rw [show m + 1 + (n + 1) - 1 = m + n + 1 by ring, ← Int.cast_smul_eq_zsmul ℝ, hc]
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, ite_eq_left (by omega)]
    push_cast
    module
  · rw [ite_eq_right hmn, ite_eq_right (by omega)]
    push_cast
    module

/-! ### The cubic state -/

/-- The state `h_a(-1) h_b(-1) h_c`. -/
def cub (h : E →ₗ[ℝ] U) (a b c : E) : U := prod (-1) (h a) (prod (-1) (h b) (h c))

/-- The state `W_t = ∑ t(eᵢ,eⱼ,e_k) hᵢ(-1) hⱼ(-1) h_k` of a trilinear form `t`. -/
def cubicState (h : E →ₗ[ℝ] U) (t : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : U :=
  ∑ i, ∑ j, ∑ k, t (e i) (e j) (e k) • cub h (e i) (e j) (e k)

include H in
lemma IsHeisenberg.omega_cub (n : ℤ) (a b c : E) : prod n (omega e h) (cub h a b c) =
    prod (n - 2) (h a) (prod (-1) (h b) (h c)) +
      prod (-1) (h a) (prod (n - 2) (h b) (h c)) +
      prod (-1) (h a) (prod (-1) (h b) (prod n (omega e h) (h c))) := by
  rw [cub, H.omega_comm, H.omega_comm, show n + -1 - 1 = n - 2 by ring, map_sub, map_smul]
  push_cast
  module

include H in
/-- `ω_(1) = L_0` has the value 3 on `h_a(-1) h_b(-1) h_c`. -/
lemma IsHeisenberg.omega_cub_one (a b c : E) :
    prod 1 (omega e h) (cub h a b c) = (3 : ℝ) • cub h a b c := by
  rw [H.omega_cub, (H.omega_h e c).2.1, show (1 - 2 : ℤ) = -1 from rfl, cub]
  module

include H in
/-- The products `h_a(n) h_b(-1) h_c` for `n ≥ 0`. -/
lemma IsHeisenberg.h_quad {n : ℤ} (hn : 0 ≤ n) (a b c : E) : prod n (h a) (prod (-1) (h b) (h c)) =
    if n = 1 then (inner ℝ a b : ℝ) • h c + (inner ℝ a c : ℝ) • h b else 0 := by
  rw [H.comm]
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [H.prod_one, map_smul, prod_vac, ite_eq_left (by norm_num), ite_eq_left rfl]
    push_cast
    module
  · rw [ite_eq_right (by omega), ite_eq_right hn1, add_zero]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [H.prod_zero, map_zero]
    · rw [H.prod_of_two_le n _ _ (by omega), map_zero]

include H in
/-- `ω_(3) = L_2` on `h_a(-1) h_b(-1) h_c`, and `ω_(n) = 0` there for `n = 2` and `n ≥ 4`. -/
lemma IsHeisenberg.omega_cub_pos {n : ℤ} (hn : 2 ≤ n) (a b c : E) :
    prod n (omega e h) (cub h a b c) = if n = 3 then
      (inner ℝ a b : ℝ) • h c + (inner ℝ a c : ℝ) • h b + (inner ℝ b c : ℝ) • h a else 0 := by
  rw [H.omega_cub, (H.omega_h e c).2.2 n hn, H.h_quad (by omega)]
  rcases eq_or_ne n 3 with rfl | hn3
  · rw [show (3 - 2 : ℤ) = 1 from rfl, H.prod_one, map_smul, prod_vac, ite_eq_left rfl,
      ite_eq_left rfl, map_zero, map_zero, add_zero]
  · rw [ite_eq_right (by omega), ite_eq_right hn3]
    rcases eq_or_ne n 2 with rfl | hn2
    · rw [sub_self, H.prod_zero]; simp
    · rw [H.prod_of_two_le (n - 2) _ _ (by omega)]; simp

/-- The contraction `y ↦ ∑ᵢ t(eᵢ,eᵢ,y) + t(eᵢ,y,eᵢ) + t(y,eᵢ,eᵢ)`. For a symmetric `t` it is three
times the trace `t_{ij}^j`. -/
def contraction (t : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (y : E) : ℝ :=
  ∑ i, (t (e i) (e i) y + t (e i) y (e i) + t y (e i) (e i))

include H in
/-- `W_t` has weight three, `ω_(n) W_t = 0` for `n = 2` and `n ≥ 4`, and the fourth-order pole of
`T(z) W_t(w)` has the coefficient `ω_(3) W_t = ∑_k t'(e_k) h_k`, where `t'` is the contraction. -/
theorem IsHeisenberg.omega_cubicState (t : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    prod 1 (omega e h) (cubicState e h t) = (3 : ℝ) • cubicState e h t ∧
    prod 2 (omega e h) (cubicState e h t) = 0 ∧
    prod 3 (omega e h) (cubicState e h t) = ∑ k, contraction e t (e k) • h (e k) ∧
    ∀ n : ℤ, 4 ≤ n → prod n (omega e h) (cubicState e h t) = 0 := by
  have key : ∀ n : ℤ, 2 ≤ n → n ≠ 3 → prod n (omega e h) (cubicState e h t) = 0 := fun n hn h3 => by
    simp only [cubicState, map_sum, map_smul, H.omega_cub_pos e hn, ite_eq_right h3, smul_zero,
      Finset.sum_const_zero]
  refine ⟨?_, key 2 le_rfl (by decide), ?_, fun n hn => key n (by omega) (by omega)⟩
  · simp only [cubicState, map_sum, map_smul, H.omega_cub_one, Finset.smul_sum]
    simp only [smul_comm (3 : ℝ)]
  · classical
    simp only [cubicState, map_sum, map_smul, H.omega_cub_pos e (by decide : (2 : ℤ) ≤ 3), ite_true,
      e.inner_eq_ite, smul_add, Finset.sum_add_distrib, contraction, add_smul, Finset.sum_smul]
    congr 1
    · congr 1
      · rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
        simp only [ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact Finset.sum_comm
      · simp only [ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact Finset.sum_comm
    · simp only [ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]

include H in
/-- `h_a(1) h_b(1) h_c(1) W_t` is the sum of `t` over the permutations of `a, b, c`, times `vac`. -/
lemma IsHeisenberg.modes_cubicState (t : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a b c : E) :
    prod 1 (h a) (prod 1 (h b) (prod 1 (h c) (cubicState e h t))) =
      (t a b c + t b a c + t a c b + t b c a + t c a b + t c b a) • vac := by
  have h1 : ∀ x y z, prod 1 (h a) (prod 1 (h b) (prod 1 (h c) (cub h x y z))) =
      (inner ℝ c x * (inner ℝ b y * inner ℝ a z + inner ℝ b z * inner ℝ a y) +
        inner ℝ c y * (inner ℝ b x * inner ℝ a z + inner ℝ b z * inner ℝ a x) +
        inner ℝ c z * (inner ℝ b x * inner ℝ a y + inner ℝ b y * inner ℝ a x) : ℝ) • vac := by
    intro x y z
    have h2 : prod 1 (h c) (cub h x y z) = (inner ℝ c x : ℝ) • prod (-1) (h y) (h z) +
        (inner ℝ c y : ℝ) • prod (-1) (h x) (h z) + (inner ℝ c z : ℝ) • prod (-1) (h x) (h y) := by
      rw [cub, H.comm, H.h_quad zero_le_one, ite_eq_left rfl, ite_eq_left (by norm_num), map_add,
        map_smul, map_smul]
      push_cast
      module
    simp only [h2, map_add, map_smul, H.h_quad zero_le_one, ite_true, H.prod_one]
    module
  have h3 : ∀ (f : E →ₗ[ℝ] ℝ) (x : E), ∑ i, f (e i) * inner ℝ x (e i) = f x := fun f x => by
    conv_rhs => rw [← e.sum_repr' x, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_eq_mul, mul_comm, real_inner_comm]
  have h4 : ∀ x y z, ∑ i, ∑ j, ∑ k, t (e i) (e j) (e k) *
      (inner ℝ x (e i) * inner ℝ y (e j) * inner ℝ z (e k)) = t x y z := fun x y z => by
    have h5 : ∀ i j, ∑ k, t (e i) (e j) (e k) *
        (inner ℝ x (e i) * inner ℝ y (e j) * inner ℝ z (e k)) =
        inner ℝ x (e i) * (t.flip.flip (e i) (e j) z * inner ℝ y (e j)) := fun i j => by
      rw [LinearMap.flip_flip, ← h3 (t (e i) (e j)) z, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h6 : ∀ i, ∑ j, t (e i) (e j) z * inner ℝ y (e j) = t (e i) y z := fun i =>
      h3 ((t (e i)).flip z) y
    have h7 : ∑ i, t (e i) y z * inner ℝ x (e i) = t x y z :=
      h3 ((LinearMap.applyₗ z) ∘ₗ (LinearMap.applyₗ y) ∘ₗ t) x
    simp only [h5, LinearMap.flip_flip, ← Finset.mul_sum, h6]
    rw [← h7]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [cubicState, map_sum, map_smul, h1, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [← h4 a b c, ← h4 b a c, ← h4 a c b, ← h4 b c a, ← h4 c a b, ← h4 c b a]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

/-- The polarization of the cubic norm on `V`, `d_N(x, y, z) = ⅓ T(x ∘ y, z)`, as a trilinear
form. -/
def dV : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (3⁻¹ : ℝ) • (innerₛₗ ℝ ((x : Albert) * y)) ∘ₗ V.subtype)
    (fun x y z => LinearMap.ext fun w => by
      change (3⁻¹ : ℝ) * (inner ℝ (((x : Albert) + (y : Albert)) * (z : Albert)) (w : Albert) : ℝ) =
        3⁻¹ * (inner ℝ ((x : Albert) * z) (w : Albert) : ℝ) +
        3⁻¹ * (inner ℝ ((y : Albert) * z) (w : Albert) : ℝ)
      rw [add_mul, inner_add_left, mul_add])
    (fun r x y => LinearMap.ext fun w => by
      change (3⁻¹ : ℝ) * (inner ℝ ((r • (x : Albert)) * (y : Albert)) (w : Albert) : ℝ) =
        r * (3⁻¹ * (inner ℝ ((x : Albert) * y) (w : Albert) : ℝ))
      rw [smul_mul_assoc, real_inner_smul_left, mul_left_comm])
    (fun x y z => LinearMap.ext fun w => by
      change (3⁻¹ : ℝ) * (inner ℝ ((x : Albert) * ((y : Albert) + (z : Albert))) (w : Albert) : ℝ) =
        3⁻¹ * (inner ℝ ((x : Albert) * y) (w : Albert) : ℝ) +
        3⁻¹ * (inner ℝ ((x : Albert) * z) (w : Albert) : ℝ)
      rw [mul_add, inner_add_left, mul_add])
    (fun r x y => LinearMap.ext fun w => by
      change (3⁻¹ : ℝ) * (inner ℝ ((x : Albert) * (r • (y : Albert))) (w : Albert) : ℝ) =
        r * (3⁻¹ * (inner ℝ ((x : Albert) * y) (w : Albert) : ℝ))
      rw [mul_smul_comm, real_inner_smul_left, mul_left_comm])

lemma dV_apply (x y z : V) :
    dV x y z = 3⁻¹ * (inner ℝ ((x : Albert) * y) (z : Albert) : ℝ) := rfl

/-- `dV` is the polarization `d_N` of the cubic norm. -/
lemma dV_eq_dN (x y z : V) : dV x y z = dN x y z := by
  have h1 := freudenthal x y z
  have hz : tr (z : Albert) = 0 := z.2
  rw [star0, real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_one, hz] at h1
  rw [dV_apply]
  linarith

/-- `d_N` is symmetric. -/
lemma dV_symm (x y z : V) : dV x y z = dV y x z ∧ dV x y z = dV x z y := by
  constructor
  · rw [dV_apply, dV_apply, mul_comm (x : Albert)]
  · rw [dV_apply, dV_apply, inner_mul, real_inner_comm]

/-- The trace of `d_N` is zero. -/
lemma contraction_dV (v : OrthonormalBasis ι ℝ V) (y : V) : contraction v dV y = 0 := by
  have h1 : ∀ i, dV (v i) (v i) y + dV (v i) y (v i) + dV y (v i) (v i) =
      inner ℝ ((v i : Albert) * v i) (y : Albert) := fun i => by
    rw [(dV_symm y (v i) (v i)).1, ← (dV_symm (v i) (v i) y).2, dV_apply]
    ring
  rw [contraction, Finset.sum_congr rfl fun i _ => h1 i, cubic_trace]

/-- Proposition 3.1 (ii): on `V` the vector `ω` satisfies the Virasoro relations with the central
charge 26. -/
theorem central_charge {h : V →ₗ[ℝ] U} (H : IsHeisenberg h) (v : OrthonormalBasis ι ℝ V) :
    prod 3 (omega v h) (omega v h) = (26 / 2 : ℝ) • (vac : U) ∧ ∀ (m n : ℤ) (u : U),
      prod (m + 1) (omega v h) (prod (n + 1) (omega v h) u) -
          prod (n + 1) (omega v h) (prod (m + 1) (omega v h) u) =
        ((m : ℝ) - n) • prod (m + n + 1) (omega v h) u +
          if m + n = 0 then ((26 : ℝ) / 12 * ((m : ℝ) ^ 3 - m)) • u else 0 := by
  have h1 : Fintype.card ι = 26 := by
    rw [← finrank_V, Module.finrank_eq_card_basis v.toBasis]
  have h2 := (H.omega_omega v).2.2.2.1
  have h3 := H.virasoro v
  rw [h1] at h2
  simp only [h1, Nat.cast_ofNat] at h3
  refine ⟨?_, h3⟩
  rw [h2]
  norm_num

/-- Proposition 3.1 (iii): the state `W_d = ∑ d_N(eᵢ,eⱼ,e_k) hᵢ(-1) hⱼ(-1) h_k` of the cubic norm is
not zero, it has weight three and it is primary, `ω_(n) W_d = 0` for all `n ≥ 2`. In particular
`ω_(3) W_d = 0`, that is, the fourth-order pole of `T(z) W_d(w)` vanishes. -/
theorem cubic_primary {h : V →ₗ[ℝ] U} (H : IsHeisenberg h) (v : OrthonormalBasis ι ℝ V) :
    cubicState v h dV ≠ 0 ∧ prod 1 (omega v h) (cubicState v h dV) = (3 : ℝ) • cubicState v h dV ∧
    ∀ n : ℤ, 2 ≤ n → prod n (omega v h) (cubicState v h dV) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := H.omega_cubicState v dV
  refine ⟨fun h0 => ?_, h1, fun n hn => ?_⟩
  · let x : V := ⟨diag ![1, 1, -2], by
      rw [LinearMap.mem_ker, tr_apply, Fin.sum_univ_three]; simp; norm_num⟩
    have h5 := H.modes_cubicState v dV x x x
    rw [h0, map_zero, map_zero, map_zero, dV_eq_dN, dN_self] at h5
    have h6 : norm3 (x : Albert) = -2 := by
      change norm3 (diag ![1, 1, -2]) = -2
      rw [norm3_eq]
      simp
    rw [h6] at h5
    exact H.vac_ne_zero ((smul_eq_zero.1 h5.symm).resolve_left (by norm_num))
  · rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · exact h2
    · rw [h3]
      exact Finset.sum_eq_zero fun k _ => by rw [contraction_dV, zero_smul]
    · exact h4 n hn4

end

end WeightFourDatum
