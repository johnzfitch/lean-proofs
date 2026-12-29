/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", first
part of the proof used here for Propositions 3.12, 4.6 and 4.17: the invariant forms in four
arguments of the pointwise stabilizer `H` of the diagonal frame, on the octonion entries.

* An invariant form in four arguments on one entry is a combination of `⟨a, b⟩⟨c, d⟩`,
  `⟨a, c⟩⟨b, d⟩`, `⟨a, d⟩⟨b, c⟩` (`form_same`).
* An invariant form in two arguments on the entry `k` and two on the entry `k + 1` is a combination
  of `⟨a, a'⟩⟨b, b'⟩` and `⟨a' b, a b'⟩` (`form_two`).

The first argument is moved to a multiple of `1` by the multiplication with a unit octonion. The
form in the remaining three arguments is invariant under the maps that fix `1`; these contain, for
every imaginary unit `u`, the map `θ_u` that fixes `1` and `u` and is `-1` on the complement,
together with the multiplication by `u` on the next entry. The paper reads the numbers off the
branching rules of `Spin(8)`, which it cites.
-/
import AlbertPairChannels.Restriction

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### Units orthogonal to given octonions -/

/-- There is a unit octonion that is orthogonal to at most seven given ones. -/
lemma exists_perp {n : ℕ} (hn : n < 8) (l : Fin n → Oct) :
    ∃ u : Oct, Oct.normSq u = 1 ∧ ∀ i, inn u (l i) = 0 := by
  let T : Oct →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun u i => inn u (l i)
      map_add' := fun a b => funext fun i => inn_add_left a b (l i)
      map_smul' := fun r a => funext fun i => inn_smul_left r a (l i) }
  have h1 : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_Oct, Module.finrank_fin_fun]; exact hn)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h1
  obtain ⟨r, u, hu, rfl⟩ := exists_unit v
  have hr : r ≠ 0 := fun h => hv0 (by rw [h, zero_smul])
  refine ⟨u, hu, fun i => ?_⟩
  have h2 : inn (r • u) (l i) = 0 := congrFun (LinearMap.mem_ker.1 hv) i
  rw [inn_smul_left] at h2
  exact (mul_eq_zero.1 h2).resolve_left hr

lemma inn_one_right (a : Oct) : inn a 1 = a.re := by rw [← ofR_one, inn_ofR, one_mul]

lemma normSq_one' : Oct.normSq 1 = 1 := by simp [Oct.normSq]

lemma inn_neg_left (a b : Oct) : inn (-a) b = -inn a b := by
  rw [← neg_one_smul ℝ a, inn_smul_left]; ring

lemma inn_neg_right (a b : Oct) : inn a (-b) = -inn a b := by
  rw [inn_comm, inn_neg_left, inn_comm]

/-- The multiplication by an octonion is adjoint to the multiplication by its conjugate. -/
lemma inn_mul_left' (u a b : Oct) : inn (u * a) b = inn a (star u * b) := by
  rw [← re_star_mul, ← re_star_mul, star_mul, re_mul_assoc]

lemma inn_mul_right' (u a b : Oct) : inn (a * u) b = inn a (b * star u) := by
  rw [← re_mul_star, ← re_mul_star, star_mul, star_star, re_mul_assoc]

lemma inn_unit_mul {u : Oct} (hu : Oct.normSq u = 1) (a b : Oct) :
    inn (u * a) (u * b) = inn a b := by
  rw [inn_mul_left', star_mul_cancel, hu, one_smul]

/-- Two imaginary octonions that are orthogonal anticommute. -/
lemma anticomm {v z : Oct} (hv : v.re = 0) (hz : z.re = 0) (h : inn v z = 0) :
    z * v = -(v * z) := by
  refine mul_anticomm hv hz ?_
  rw [← re_star_mul, star_of_re hv, neg_mul, re_neg'] at h
  linarith

/-- For orthogonal imaginary octonions `v (z x) = - z (v x)`. -/
lemma anticomm_apply {v z : Oct} (hv : v.re = 0) (hz : z.re = 0) (h : inn v z = 0) (x : Oct) :
    v * (z * x) = -(z * (v * x)) := by
  have key : ∀ w : Oct, w.re = 0 → w * (w * x) = -(Oct.normSq w • x) := fun w hw => by
    have := star_mul_cancel w x
    rw [star_of_re hw, neg_mul] at this
    rw [← this, neg_neg]
  have h1 := key (v + z) (by rw [re_add, hv, hz, add_zero])
  have h2 : Oct.normSq (v + z) = Oct.normSq v + Oct.normSq z := by
    rw [← inn_self, inn_add_left, inn_add_right, inn_add_right, inn_self, inn_self, h, inn_comm z v,
      h]; ring
  rw [h2, add_mul, add_mul, mul_add, mul_add, key v hv, key z hz, add_smul] at h1
  have h3 : v * (z * x) + z * (v * x) = 0 := by
    calc _ = -(Oct.normSq v • x) + v * (z * x) + (z * (v * x) + -(Oct.normSq z • x)) +
        Oct.normSq v • x + Oct.normSq z • x := by abel
      _ = 0 := by rw [h1]; abel
  exact eq_neg_of_add_eq_zero_left h3

lemma imag_sq {u : Oct} (hu : Oct.normSq u = 1) (h0 : u.re = 0) : u * u = -1 := by
  have := star_mul_self' u
  rw [star_of_re h0, hu, ofR_one, neg_mul] at this
  rw [← this, neg_neg]

lemma imag_sq_apply {u : Oct} (hu : Oct.normSq u = 1) (h0 : u.re = 0) (x : Oct) :
    u * (u * x) = -x := by
  have := star_mul_cancel u x
  rw [star_of_re h0, neg_mul, hu, one_smul] at this
  exact neg_eq_iff_eq_neg.1 this

/-- The map `v ↦ (ū v) ū` for an imaginary unit `u` fixes the `v` orthogonal to `1` and `u`. -/
lemma conj_perp {u v : Oct} (hu : Oct.normSq u = 1) (h0 : u.re = 0) (hv : v.re = 0)
    (huv : inn u v = 0) : (star u * v) * star u = v := by
  have h3 := mul_star_cancel u v
  rw [hu, one_smul] at h3
  rw [star_of_re h0, neg_mul, ← anticomm h0 hv huv, ← star_of_re h0, h3]

/-- The left multiplication as a linear map. -/
noncomputable def mulLO (a : Oct) : Oct →ₗ[ℝ] Oct where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' r x := mul_smul_oct r a x

/-- The real and the imaginary part. -/
lemma split_re (a : Oct) : ∃ v : Oct, v.re = 0 ∧ a = a.re • (1 : Oct) + v :=
  ⟨a - a.re • 1, by
    rw [sub_eq_add_neg, ← neg_smul, re_add, re_smul', re_one']; ring, by abel⟩

lemma eq_zero_of_neg_eq {a : ℝ} (h : a = -a) : a = 0 := by linarith

/-! ### Bilinear forms -/

/-- A bilinear form that is zero on orthogonal pairs of imaginary octonions is a multiple of the
inner product on the imaginary octonions. -/
lemma orth_form (B : Oct →ₗ[ℝ] Oct →ₗ[ℝ] ℝ)
    (h : ∀ v w : Oct, v.re = 0 → w.re = 0 → inn v w = 0 → B v w = 0) :
    ∃ l : ℝ, ∀ v w : Oct, v.re = 0 → w.re = 0 → B v w = l * inn v w := by
  obtain ⟨e, he, he1⟩ := exists_perp (n := 1) (by norm_num) ![1]
  have he0 : e.re = 0 := (inn_one_right e).symm.trans (he1 0)
  have key : ∀ v f : Oct, Oct.normSq v = 1 → Oct.normSq f = 1 → v.re = 0 → f.re = 0 →
      inn v f = 0 → B v v = B f f := fun v f hv hf hv0 hf0 hvf => by
    have hfv : inn f v = 0 := by rw [inn_comm, hvf]
    have h1 := h (v + f) (v - f) (by rw [re_add, hv0, hf0, add_zero]) (by
      rw [sub_eq_add_neg, re_add, re_neg', hv0, hf0]; ring) (by
      rw [inn_sub_right, inn_add_left, inn_add_left, hvf, hfv, inn_self, inn_self, hv, hf]; ring)
    rw [map_add, LinearMap.add_apply, map_sub, map_sub, h v f hv0 hf0 hvf, h f v hf0 hv0 hfv] at h1
    linarith
  refine ⟨B e e, fun v w hv0 hw0 => ?_⟩
  obtain ⟨r, u, hu, rfl⟩ := exists_unit v
  by_cases hr : r = 0
  · rw [hr, zero_smul, map_zero, LinearMap.zero_apply, inn_zero_left, mul_zero]
  have hu0 : u.re = 0 := by
    rw [re_smul'] at hv0; exact (mul_eq_zero.1 hv0).resolve_left hr
  obtain ⟨f, hf, hf1⟩ := exists_perp (n := 3) (by norm_num) ![1, e, u]
  have hf0 : f.re = 0 := (inn_one_right f).symm.trans (hf1 0)
  have h2 : B u u = B e e := (key u f hu hf hu0 hf0 (by rw [inn_comm]; exact hf1 2)).trans
    (key e f he hf he0 hf0 (by rw [inn_comm]; exact hf1 1)).symm
  have h3 := h u (w - inn u w • u) hu0 (by
    rw [sub_eq_add_neg, ← neg_smul, re_add, re_smul', hw0, hu0]; ring) (by
    rw [inn_sub_right, inn_smul_right, inn_self, hu]; ring)
  rw [map_sub, map_smul, smul_eq_mul, h2] at h3
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inn_smul_left]
  linear_combination r * h3

/-- A bilinear form that is invariant under the multiplications by the imaginary units orthogonal to
a given imaginary octonion `v` is a multiple of the inner product. -/
lemma left_form (v : Oct) (B : Oct →ₗ[ℝ] Oct →ₗ[ℝ] ℝ)
    (h : ∀ w : Oct, Oct.normSq w = 1 → w.re = 0 → inn w v = 0 → ∀ b b', B (w * b) (w * b') = B b b')
    (b b' : Oct) : B b b' = B 1 1 * inn b b' := by
  -- `B(1, x) = 0` for `x` imaginary
  have h1 : ∀ x : Oct, x.re = 0 → B 1 x = 0 := by
    intro x hx
    -- an orthonormal quaternion triple orthogonal to `x` and `v`
    obtain ⟨w₁, n1, p1⟩ := exists_perp (n := 3) (by norm_num) ![1, v, x]
    obtain ⟨w₂, n2, p2⟩ := exists_perp (n := 6) (by norm_num) ![1, v, x, w₁, w₁ * v, w₁ * x]
    have r1 : w₁.re = 0 := (inn_one_right _).symm.trans (p1 0)
    have r2 : w₂.re = 0 := (inn_one_right _).symm.trans (p2 0)
    have o1 : inn w₁ v = 0 := p1 1
    have o1' : inn w₁ x = 0 := p1 2
    have o2 : inn w₂ v = 0 := p2 1
    have o2' : inn w₂ x = 0 := p2 2
    have o12 : inn w₁ w₂ = 0 := by rw [inn_comm]; exact p2 3
    have o3 : ∀ y, inn w₂ (w₁ * y) = 0 → inn (w₁ * w₂) y = 0 := fun y hy => by
      rw [inn_mul_left', star_of_re r1, neg_mul, inn_neg_right, hy, neg_zero]
    have n3 : Oct.normSq (w₁ * w₂) = 1 := by rw [Oct.normSq_mul, n1, n2, one_mul]
    have r3 : (w₁ * w₂).re = 0 := by
      rw [← inn_one_right]; exact o3 1 (by rw [mul_one_oct, inn_comm]; exact o12)
    have flip : ∀ w : Oct, Oct.normSq w = 1 → w.re = 0 → inn w v = 0 → inn w x = 0 →
        ∀ y, B (w * y) (x * (w * y)) = -B y (x * y) := fun w n r o o' y => by
      rw [anticomm_apply hx r (by rw [inn_comm]; exact o'), map_neg, h w n r o]
    have e : w₁ * (w₂ * ((w₁ * w₂) * 1)) = -1 := by
      rw [mul_one_oct, ← neg_neg (w₁ * w₂), ← anticomm r1 r2 o12, mul_neg, mul_neg,
        imag_sq_apply n2 r2, mul_neg, neg_neg, imag_sq n1 r1]
    have h2 := flip w₁ n1 r1 o1 o1' (w₂ * ((w₁ * w₂) * 1))
    rw [flip w₂ n2 r2 o2 o2', flip (w₁ * w₂) n3 r3 (o3 v (p2 4)) (o3 x (p2 5)), e, mul_neg,
      map_neg, map_neg, LinearMap.neg_apply, mul_one_oct] at h2
    linarith
  have h2 : ∀ x : Oct, B 1 x = B 1 1 * x.re := fun x => by
    obtain ⟨y, hy, hx⟩ := split_re x
    conv_lhs => rw [hx, map_add, map_smul, h1 y hy, add_zero, smul_eq_mul]
    ring
  obtain ⟨r, u, hu, rfl⟩ := exists_unit b
  -- `u` is moved to `1` by two multiplications
  obtain ⟨q, nq, pq⟩ := exists_perp (n := 4) (by norm_num) ![1, v, star u, v * star u]
  have rq : q.re = 0 := (inn_one_right _).symm.trans (pq 0)
  have hqu : ∀ y, inn (q * u) y = inn q (y * star u) := fun y => inn_mul_right' _ _ _
  have np : Oct.normSq (q * u) = 1 := by rw [Oct.normSq_mul, nq, hu, one_mul]
  have rp : (q * u).re = 0 := by
    rw [← inn_one_right, hqu, one_mul_oct]; exact pq 2
  have ov : inn (-(q * u)) v = 0 := by
    rw [inn_neg_left, hqu]; exact neg_eq_zero.2 (pq 3)
  have e1 : -(q * u) * (q * u) = 1 := by rw [neg_mul, imag_sq np rp, neg_neg]
  have np' : Oct.normSq (-(q * u)) = 1 := by
    rw [← inn_self, inn_neg_left, inn_neg_right, neg_neg, inn_self, np]
  have h3 := h (-(q * u)) np' (by rw [re_neg', rp, neg_zero]) ov (q * u) (q * b')
  rw [h q nq rq (pq 1), e1, h2, ← inn_one_right, inn_comm] at h3
  have h4 : inn (1 : Oct) (-(q * u) * (q * b')) = inn u b' := by
    rw [← e1, inn_unit_mul np', inn_unit_mul nq]
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← h3, h4, inn_smul_left]
  ring

/-! ### The action of the stabilizer of the frame on the entries -/

lemma IsFr.inn_eq {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) (k : Fin 3) (a b : Oct) :
    inn (A k a) (A k b) = inn a b := by
  have h1 := F4.inner_map f (cell k a) (cell k b)
  have h2 : ∀ a b : Oct, inner ℝ (cell k a) (cell k b) = 2 * inn a b := fun a b => by
    rw [inner_coord, sum_eq_zero (fun i _ => by rw [dg_cell, zero_mul]), zero_add,
      sum_eq_single k]
    · rw [en_cell_self, en_cell_self]
    · intro i _ hi; rw [en_cell, ite_eq_right hi, inn_zero_left]
    · simp
  rw [h.map_cell, h.map_cell, h2, h2] at h1
  linarith

/-- The product of an entry `k` and an entry `k + 1`. -/
lemma cell_mul_cell (k : Fin 3) (a b : Oct) :
    cell k a * cell (k + 1) b = (1 / 2 : ℝ) • cell (k + 2) (star (a * b)) := by
  refine J.ext (fun i => ?_) fun i => ?_
  · rw [dg_mul, J.dg_smul]
    fin_cases k <;> fin_cases i <;> simp [en_cell, inn_zero_left, inn_zero_right]
  · rw [en_mul, J.en_smul]
    fin_cases k <;> fin_cases i <;> simp [en_cell]

lemma IsFr.mul_eq {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) (k : Fin 3) (a b : Oct) :
    star (A k a * A (k + 1) b) = A (k + 2) (star (a * b)) := by
  have h1 := congrArg (fun x => (f x).en (k + 2)) (cell_mul_cell k a b)
  simp only [F4.map_mul, F4.map_smul, h.map_cell] at h1
  rw [cell_mul_cell, J.en_smul, J.en_smul, en_cell_self, en_cell_self] at h1
  exact smul_right_injective Oct (by norm_num : (1 / 2 : ℝ) ≠ 0) h1

lemma inn_star_star (a b : Oct) : inn (star a) (star b) = inn a b := by
  rw [← re_star_mul, star_star, re_mul_star]

lemma IsFr.inn_mul {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) (k : Fin 3)
    (a a' b b' : Oct) :
    inn (A k a * A (k + 1) b) (A k a' * A (k + 1) b') = inn (a * b) (a' * b') := by
  rw [← inn_star_star, h.mul_eq, h.mul_eq, h.inn_eq, inn_star_star]

/-! ### Two entries -/

/-- An invariant form in two arguments on the entry `k` and two on the entry `k + 1` is a
combination of `⟨a, a'⟩⟨b, b'⟩` and `⟨a' b, a b'⟩`. -/
theorem form_two (k : Fin 3) (F : Oct →ₗ[ℝ] Oct →ₗ[ℝ] Oct →ₗ[ℝ] Oct →ₗ[ℝ] ℝ)
    (hF : ∀ f A, IsFr f A → ∀ a a' b b',
      F (A k a) (A k a') (A (k + 1) b) (A (k + 1) b') = F a a' b b') :
    ∃ α β : ℝ, ∀ a a' b b', F a a' b b' =
      α * (inn a a' * inn b b') + β * inn (a' * b) (a * b') := by
  -- the invariance under `θ_u`
  have key : ∀ u : Oct, Oct.normSq u = 1 → u.re = 0 → ∀ v b b' : Oct, v.re = 0 → inn u v = 0 →
      F 1 1 (u * b) (u * b') = F 1 1 b b' ∧ F 1 v (u * b) (u * b') = -F 1 v b b' := by
    intro u hu h0 v b b' hv huv
    obtain ⟨f, A, hf, h1, h2, -⟩ := exists_mult u hu k
    have e1 : A k 1 = -1 := by
      rw [h1, mul_one_oct, star_of_re h0, neg_mul_neg, imag_sq hu h0]
    have e2 : A k v = v := by
      rw [h1]; exact conj_perp hu h0 hv huv
    constructor
    · have h3 := hF f A hf 1 1 b b'
      rw [e1, h2, h2] at h3
      simp only [map_neg, LinearMap.neg_apply, neg_neg] at h3
      exact h3
    · have h3 := hF f A hf 1 v b b'
      rw [e1, e2, h2, h2, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        LinearMap.neg_apply] at h3
      linarith
  -- the form with the first two arguments `1`
  obtain ⟨c, hc⟩ : ∃ c, ∀ b b', F 1 1 b b' = c * inn b b' :=
    ⟨_, left_form 0 (F 1 1) fun w hw h0 _ b b' =>
      (key w hw h0 0 b b' (by simp) (inn_zero_right _)).1⟩
  -- the form with the first argument `1` and the second an imaginary unit
  have h1 : ∀ v : Oct, Oct.normSq v = 1 → v.re = 0 → ∃ d, ∀ b b', F 1 v b b' = d * inn (v * b) b' :=
    fun v hv h0 => by
      have h2 := left_form v ((F 1 v).comp (mulLO v)) fun w hw hw0 hwv b b' => by
        change F 1 v (v * (w * b)) (w * b') = F 1 v (v * b) b'
        rw [anticomm_apply h0 hw0 (by rw [inn_comm]; exact hwv), map_neg, LinearMap.neg_apply,
          (key w hw hw0 v _ b' h0 hwv).2, neg_neg]
      refine ⟨-F 1 v (v * 1) 1, fun b b' => ?_⟩
      have h3 := h2 (-(v * b)) b'
      change F 1 v (v * -(v * b)) b' = F 1 v (v * 1) 1 * _ at h3
      rw [mul_neg, imag_sq_apply hv h0, neg_neg, inn_neg_left] at h3
      rw [h3]; ring
  -- the factor does not depend on the unit
  have h2 : ∀ v w : Oct, Oct.normSq v = 1 → Oct.normSq w = 1 → v.re = 0 → w.re = 0 →
      inn v w = 0 → ∀ d d', (∀ b b', F 1 v b b' = d * inn (v * b) b') →
      (∀ b b', F 1 w b b' = d' * inn (w * b) b') → d = d' := by
    intro v w hv hw hv0 hw0 hvw d d' hd hd'
    have hwv : inn w v = 0 := by rw [inn_comm, hvw]
    obtain ⟨r, u, hu, hr⟩ := exists_unit (v + w)
    have hr0 : r ≠ 0 := fun h => by
      rw [h, zero_smul] at hr
      have h3 := congrArg (fun x => inn x v) hr
      simp only [inn_add_left, inn_self, hv, hwv, inn_zero_left] at h3
      norm_num at h3
    have hu0 : u.re = 0 := by
      have h3 := congrArg Oct.re hr
      rw [re_add, hv0, hw0, re_smul', add_zero] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left hr0
    obtain ⟨c', hc'⟩ := h1 u hu hu0
    have h3 : ∀ b b', F 1 (v + w) b b' = c' * inn ((v + w) * b) b' := fun b b' => by
      rw [hr, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hc', smul_mul_oct,
        inn_smul_left, smul_eq_mul]; ring
    have h4 := h3 1 v
    have h5 := h3 1 w
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hd, hd'] at h4 h5
    simp only [mul_one_oct, inn_add_left, inn_self, hv, hw, hvw, hwv] at h4 h5
    linarith
  obtain ⟨e, he, he1⟩ := exists_perp (n := 1) (by norm_num) ![1]
  have he0 : e.re = 0 := (inn_one_right e).symm.trans (he1 0)
  obtain ⟨d, hd⟩ := h1 e he he0
  have h3 : ∀ v b b' : Oct, v.re = 0 → F 1 v b b' = d * inn (v * b) b' := fun v b b' hv0 => by
    obtain ⟨r, u, hu, rfl⟩ := exists_unit v
    by_cases hr : r = 0
    · rw [hr, zero_smul, map_zero, zero_mul, inn_zero_left, mul_zero]; rfl
    have hu0 : u.re = 0 := by
      rw [re_smul'] at hv0; exact (mul_eq_zero.1 hv0).resolve_left hr
    obtain ⟨f, hf, hf1⟩ := exists_perp (n := 3) (by norm_num) ![1, e, u]
    have hf0 : f.re = 0 := (inn_one_right f).symm.trans (hf1 0)
    obtain ⟨d₁, hd₁⟩ := h1 u hu hu0
    obtain ⟨d₂, hd₂⟩ := h1 f hf hf0
    have e1 := h2 f e hf he hf0 he0 (hf1 1) d₂ d hd₂ hd
    have e2 := h2 f u hf hu hf0 hu0 (hf1 2) d₂ d₁ hd₂ hd₁
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hd₁, ← e2, e1, smul_mul_oct,
      inn_smul_left, smul_eq_mul]; ring
  refine ⟨c - d, d, fun a a' b b' => ?_⟩
  have h4 : ∀ a' b b', F 1 a' b b' = (c - d) * (inn 1 a' * inn b b') + d * inn (a' * b) (1 * b') :=
    fun a' b b' => by
      obtain ⟨v, hv, ha⟩ := split_re a'
      rw [inn_comm 1, inn_one_right, one_mul_oct]
      conv_lhs => rw [ha]
      conv_rhs => rw [ha]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hc, h3 v b b' hv,
        smul_eq_mul, add_mul, smul_mul_oct, one_mul_oct, inn_add_left, inn_smul_left, re_add,
        re_smul', re_one', hv]
      ring
  obtain ⟨r, u, hu, rfl⟩ := exists_unit a
  obtain ⟨f, A, hf, hA⟩ := exists_left k (star u) (by rw [normSq_star, hu])
  have e1 : A k u = 1 := by rw [hA, star_mul_self', hu, ofR_one]
  have h5 := hF f A hf u a' b b'
  rw [e1, h4, ← e1, hf.inn_eq, hf.inn_eq, hf.inn_mul] at h5
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, ← h5,
    smul_eq_mul, inn_smul_left, smul_mul_oct, inn_smul_right]
  ring

/-! ### One entry -/

/-- An invariant form in four arguments on one entry is a combination of the three products of inner
products. -/
theorem form_same (k : Fin 3) (F : Oct →ₗ[ℝ] Oct →ₗ[ℝ] Oct →ₗ[ℝ] Oct →ₗ[ℝ] ℝ)
    (hF : ∀ f A, IsFr f A → ∀ a b c d, F (A k a) (A k b) (A k c) (A k d) = F a b c d) :
    ∃ α β γ : ℝ, ∀ a b c d, F a b c d =
      α * (inn a b * inn c d) + β * (inn a c * inn b d) + γ * (inn a d * inn b c) := by
  -- the invariance under `θ_u`
  have key : ∀ u : Oct, Oct.normSq u = 1 → u.re = 0 → ∃ A : Oct →ₗ[ℝ] Oct, A 1 = 1 ∧ A u = u ∧
      (∀ v : Oct, v.re = 0 → inn u v = 0 → A v = -v) ∧
      ∀ b c d, F 1 (A b) (A c) (A d) = F 1 b c d := fun u hu h0 => by
    obtain ⟨f, A, hf, h1, -, -⟩ := exists_mult u hu k
    have e1 : A k 1 = -1 := by
      rw [h1, mul_one_oct, star_of_re h0, neg_mul_neg, imag_sq hu h0]
    refine ⟨-(A k).toLinearMap, ?_, ?_, fun v hv huv => ?_, fun b c d => ?_⟩
    · change -(A k 1) = 1; rw [e1, neg_neg]
    · change -(A k u) = u
      rw [h1, star_of_re h0, neg_mul, neg_mul_neg, imag_sq hu h0, neg_mul, one_mul_oct, neg_neg]
    · change -(A k v) = -v
      rw [h1, conj_perp hu h0 hv huv]
    · have h3 := hF f A hf 1 b c d
      rw [e1] at h3
      change F 1 (-(A k b)) (-(A k c)) (-(A k d)) = _
      simp only [map_neg, LinearMap.neg_apply, neg_neg] at h3 ⊢
      linarith
  have im : ∀ v : Oct, v.re = 0 → inn v 1 = 0 := fun v hv => by rw [inn_one_right, hv]
  -- an odd number of imaginary arguments
  have h3 : ∀ b c d : Oct, b.re = 0 → c.re = 0 → d.re = 0 → F 1 b c d = 0 ∧ F 1 b 1 1 = 0 ∧
      F 1 1 b 1 = 0 ∧ F 1 1 1 b = 0 := fun b c d hb hc hd => by
    obtain ⟨u, hu, hu1⟩ := exists_perp (n := 4) (by norm_num) ![1, b, c, d]
    obtain ⟨A, a1, -, a3, a4⟩ := key u hu ((inn_one_right u).symm.trans (hu1 0))
    have eb := a3 b hb (hu1 1)
    have ec := a3 c hc (hu1 2)
    have ed := a3 d hd (hu1 3)
    have h4 := a4 b c d
    have h5 := a4 b 1 1
    have h6 := a4 1 b 1
    have h7 := a4 1 1 b
    simp only [a1, eb, ec, ed, map_neg, LinearMap.neg_apply, neg_neg] at h4 h5 h6 h7
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- two imaginary arguments
  have h2 : ∀ v w : Oct, v.re = 0 → w.re = 0 → inn v w = 0 →
      F 1 1 v w = 0 ∧ F 1 v 1 w = 0 ∧ F 1 v w 1 = 0 := fun v w hv hw hvw => by
    obtain ⟨r, u, hu, rfl⟩ := exists_unit v
    by_cases hr : r = 0
    · simp [hr]
    have hu0 : u.re = 0 := by
      rw [re_smul'] at hv; exact (mul_eq_zero.1 hv).resolve_left hr
    rw [inn_smul_left] at hvw
    obtain ⟨A, a1, a2, a3, a4⟩ := key u hu hu0
    have ew := a3 w hw ((mul_eq_zero.1 hvw).resolve_left hr)
    have h4 := a4 1 u w
    have h5 := a4 u 1 w
    have h6 := a4 u w 1
    simp only [a1, a2, ew, map_neg, LinearMap.neg_apply] at h4 h5 h6
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨by rw [show F 1 1 u w = 0 by linarith, mul_zero],
      by rw [show F 1 u 1 w = 0 by linarith, mul_zero],
      by rw [show F 1 u w 1 = 0 by linarith, mul_zero]⟩
  obtain ⟨α, hα⟩ := orth_form (F 1 1) fun v w hv hw h => (h2 v w hv hw h).1
  obtain ⟨β, hβ⟩ := orth_form ((F 1).flip 1) fun v w hv hw h => (h2 v w hv hw h).2.1
  obtain ⟨γ, hγ⟩ := orth_form ((F 1).compr₂ (LinearMap.applyₗ (1 : Oct))) fun v w hv hw h =>
    (h2 v w hv hw h).2.2
  have hβ' : ∀ v w : Oct, v.re = 0 → w.re = 0 → F 1 v 1 w = β * inn v w := hβ
  have hγ' : ∀ v w : Oct, v.re = 0 → w.re = 0 → F 1 v w 1 = γ * inn v w := hγ
  -- the first argument is moved to `1`
  have mv : ∀ u : Oct, Oct.normSq u = 1 → ∀ b c d, F u b c d =
      F 1 (star u * b) (star u * c) (star u * d) := fun u hu b c d => by
    obtain ⟨f, A, hf, hA⟩ := exists_left k (star u) (by rw [normSq_star, hu])
    rw [← hF f A hf, hA, hA, hA, hA, star_mul_self', hu, ofR_one]
  -- the value at `(1, 1, 1, 1)`, by the invariance of `F (x, x, x, x)` for `x = 1 + u`
  have h1 : F 1 1 1 1 = α + β + γ := by
    obtain ⟨u, hu, hu1⟩ := exists_perp (n := 1) (by norm_num) ![1]
    have hu0 : u.re = 0 := (inn_one_right u).symm.trans (hu1 0)
    have hs : star u = -u := star_of_re hu0
    have hz : (0 : Oct).re = 0 := by simp
    have e1 : star u * 1 = -u := by rw [mul_one_oct, hs]
    have e2 : star u * u = 1 := by rw [star_mul_self', hu, ofR_one]
    have o := h3 u 0 0 hu0 hz hz
    have huu : inn u u = 1 := by rw [inn_self, hu]
    have t := h3 u u u hu0 hu0 hu0
    obtain ⟨r, y, hy, hr⟩ := exists_unit (1 + u)
    have hr2 : r ^ 2 = 2 := by
      have h4 : inn (1 + u) (1 + u) = inn (r • y) (r • y) := by rw [hr]
      rw [inn_add_left, inn_add_right, inn_add_right, inn_smul_left, inn_smul_right, inn_comm 1 u,
        im u hu0, huu, inn_self, inn_self, hy, normSq_one'] at h4
      linarith
    have h4 : F (1 + u) (1 + u) (1 + u) (1 + u) = 4 * F 1 1 1 1 := by
      rw [hr]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [mv y hy, star_mul_self', hy, ofR_one]
      linear_combination (r ^ 2 + 2) * F 1 1 1 1 * hr2
    simp only [map_add, LinearMap.add_apply] at h4
    simp only [mv u hu, e1, e2, map_neg, LinearMap.neg_apply, neg_neg, hα u u hu0 hu0,
      hβ' u u hu0 hu0, hγ' u u hu0 hu0, huu, o, t] at h4
    linarith
  have h0 : ∀ b c d, F 1 b c d =
      α * (inn 1 b * inn c d) + β * (inn 1 c * inn b d) + γ * (inn 1 d * inn b c) :=
    fun b c d => by
      obtain ⟨v, hv, hb⟩ := split_re b
      obtain ⟨w, hw, hc⟩ := split_re c
      obtain ⟨z, hz, hd⟩ := split_re d
      have hz0 : (0 : Oct).re = 0 := by simp
      generalize b.re = β₀ at hb
      generalize c.re = γ₀ at hc
      generalize d.re = δ₀ at hd
      subst hb hc hd
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1,
        hα w z hw hz, hβ' v z hv hz, hγ' v w hv hw, h3 v w z hv hw hz, h3 w 0 0 hw hz0 hz0,
        h3 z 0 0 hz hz0 hz0, inn_add_left, inn_add_right, inn_smul_left, inn_smul_right,
        inn_comm 1 v, inn_comm 1 w, inn_comm 1 z, im v hv, im w hw, im z hz, inn_self,
        normSq_one']
      ring
  refine ⟨α, β, γ, fun a b c d => ?_⟩
  obtain ⟨r, u, hu, rfl⟩ := exists_unit a
  have hus : Oct.normSq (star u) = 1 := by rw [normSq_star, hu]
  have e : ∀ b, inn 1 (star u * b) = inn u b := fun b => by
    rw [← inn_unit_mul hus u b, star_mul_self', hu, ofR_one]
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, mv u hu, h0,
    e, e, e, inn_unit_mul hus, inn_unit_mul hus, inn_unit_mul hus, smul_eq_mul, inn_smul_left,
    inn_smul_left, inn_smul_left]
  ring

end AlbertPairChannels
