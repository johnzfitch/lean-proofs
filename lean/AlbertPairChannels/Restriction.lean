/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", first
part of the proof that is used here for Theorem 3.2: an `F₄`-invariant form in four arguments on
`J` is determined by its values on the six matrices `E₁, E₂, E₃` and `X₁(1), X₂(1), X₃(1)`, that
is on the real symmetric matrices (`inv4_ext`).

By the diagonal form the first argument may be taken to be `E_i`. The automorphisms that fix the
diagonal act on the three octonion entries. Sign changes leave only the values on three diagonal
matrices, on one diagonal matrix and two entries of the same place, and on three entries of three
places. The multiplications by unit octonions show that an invariant bilinear form on one entry is
a multiple of `⟨a, b⟩`, and that an invariant trilinear form on the three entries is determined by
its value at `(1, 1, 1)`. The paper decomposes `V ⊗ V` with the theory of highest weights; this
argument and the computation in `Certificate.lean` replace it.
-/
import AlbertPairChannels.Frames

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### Automorphisms that fix the diagonal -/

lemma IsFr.map_E {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) (i : Fin 3) :
    f (E i) = E i :=
  J.ext (fun k => h.diag _ k) fun k => by rw [h.entry, en_E, map_zero]

lemma IsFr.map_cell {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) (k : Fin 3) (a : Oct) :
    f (cell k a) = cell k (A k a) :=
  J.ext (fun i => by rw [h.diag, dg_cell, dg_cell]) fun i => by
    rw [h.entry, en_cell, en_cell]
    split_ifs with hi
    · rw [hi]
    · rw [map_zero]

lemma exists_left (k : Fin 3) (u : Oct) (hu : Oct.normSq u = 1) :
    ∃ (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsFr f A ∧ ∀ z, A k z = u * z := by
  obtain ⟨f, A, hf, -, h, -⟩ := exists_mult u hu (k + 2)
  exact ⟨f, A, hf, fun z => by rw [← h, i21]⟩

lemma exists_right (k : Fin 3) (u : Oct) (hu : Oct.normSq u = 1) :
    ∃ (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsFr f A ∧ ∀ z, A k z = z * u := by
  obtain ⟨f, A, hf, -, -, h⟩ := exists_mult u hu (k + 1)
  exact ⟨f, A, hf, fun z => by rw [← h, i12]⟩

/-- The sign of the entry `k` under the conjugation with the diagonal matrix with one entry `-1`,
at the place `j`. -/
def sgn (j k : Fin 3) : ℤ := if k = j then 1 else -1

lemma exists_sign (j : Fin 3) : ∃ (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsFr f A ∧
    ∀ k z, A k z = (sgn j k : ℝ) • z := by
  have hs : star (-1 : Oct) = -1 := by rw [star_neg, star_one_oct]
  obtain ⟨f, A, hf, h0, h1, h2⟩ := exists_mult (-1) (by simp [Oct.normSq]) j
  refine ⟨f, A, hf, fun k z => ?_⟩
  have h3 : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2 := by decide
  have n1 : j + 1 ≠ j := (by decide : ∀ k : Fin 3, k + 1 ≠ k) j
  have n2 : j + 2 ≠ j := (by decide : ∀ k : Fin 3, k + 2 ≠ k) j
  rcases h3 j k with rfl | rfl | rfl
  · rw [h0, hs, sgn, ite_eq_left rfl, neg_mul, one_mul_oct, neg_mul_neg, mul_one_oct]; simp
  · rw [h1, sgn, ite_eq_right n1, neg_mul, one_mul_oct]; simp
  · rw [h2, sgn, ite_eq_right n2, mul_neg, mul_one_oct]; simp

/-! ### Imaginary octonions -/

lemma re_neg' (a : Oct) : (-a).re = -a.re := by
  have := re_smul' (-1) a
  rwa [neg_one_smul, neg_one_mul] at this

lemma re_one' : (1 : Oct).re = 1 := by rw [← ofR_one, re_ofR]

lemma star_of_re {x : Oct} (h : x.re = 0) : star x = -x := by
  have h1 : star x + x = 0 := by
    have : star (star x + x) = star x + x := by rw [star_add, star_star, add_comm]
    rw [RotationSeparation.star_eq_self this, re_add, re_star_oct, h, add_zero, ofR_zero]
  exact eq_neg_of_add_eq_zero_left h1

lemma mul_anticomm {v z : Oct} (hv : v.re = 0) (hz : z.re = 0) (hvz : (v * z).re = 0) :
    z * v = -(v * z) := by
  rw [← star_of_re hvz, star_mul, star_of_re hv, star_of_re hz, neg_mul_neg]

/-- Every octonion is a real multiple of a unit octonion. -/
lemma exists_unit (a : Oct) : ∃ (r : ℝ) (u : Oct), Oct.normSq u = 1 ∧ a = r • u := by
  by_cases h : a = 0
  · exact ⟨0, 1, by simp [Oct.normSq], by rw [h, zero_smul]⟩
  · have h0 : 0 < Oct.normSq a :=
      lt_of_le_of_ne (normSq_nonneg' a) fun h' => h (normSq_eq_zero' h'.symm)
    have hs : √(Oct.normSq a) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    refine ⟨√(Oct.normSq a), (√(Oct.normSq a))⁻¹ • a, ?_, ?_⟩
    · rw [← inn_self, inn_smul_left, inn_smul_right, inn_self, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-! ### Bilinear forms on one entry -/

/-- A bilinear form on the entry `k` that is invariant under the automorphisms that fix the
diagonal is a multiple of the inner product. -/
lemma bilin_eq (k : Fin 3) (B : Oct → Oct → ℝ) (hs1 : ∀ r a b, B (r • a) b = r * B a b)
    (ha2 : ∀ a b c, B a (b + c) = B a b + B a c) (hs2 : ∀ r a b, B a (r • b) = r * B a b)
    (hinv : ∀ f A, IsFr f A → ∀ a b, B (A k a) (A k b) = B a b) (a b : Oct) :
    B a b = B 1 1 * inn a b := by
  -- `B(1, z) = 0` for imaginary `z`
  have him : ∀ z : Oct, z.re = 0 → B 1 z = 0 := fun z hz => by
    obtain ⟨v, hv, hv0, hvz⟩ := exists_imag_unit z
    have hsv : Oct.normSq (star v) = 1 := by rw [normSq_star, hv]
    obtain ⟨f, A, hf, hA⟩ := exists_left k (star v) hsv
    obtain ⟨g, C, hg, hC⟩ := exists_right k v hv
    have h1 := hinv g C hg 1 z
    have h2 := hinv f A hf v (z * v)
    rw [hC, hC, one_mul_oct] at h1
    rw [hA, hA, mul_anticomm hv0 hz hvz, mul_neg, star_mul_cancel, star_mul_self', hv, one_smul,
      ofR_one] at h2
    have h3 : B 1 (-z) = -B 1 z := by
      have := hs2 (-1) 1 z
      rw [neg_one_smul] at this; linarith
    rw [mul_anticomm hv0 hz hvz] at h1
    linarith
  have hone : ∀ z : Oct, B 1 z = B 1 1 * z.re := fun z => by
    have h := him (z + (-z.re) • 1) (by
      rw [re_add, re_smul', re_one']; ring)
    rw [ha2, hs2] at h
    linarith
  obtain ⟨r, u, hu, rfl⟩ := exists_unit a
  obtain ⟨f, A, hf, hA⟩ := exists_left k (star u) (by rw [normSq_star, hu])
  have h1 := hinv f A hf u b
  rw [hA, hA, star_mul_self', hu, ofR_one, hone, re_star_mul] at h1
  rw [hs1, ← h1, inn_smul_left]
  ring

/-! ### Trilinear forms on the three entries -/

/-- A trilinear form on the three entries that is invariant under the automorphisms that fix the
diagonal vanishes if it vanishes at `(1, 1, 1)`. -/
lemma trilin_eq_zero (τ : Oct → Oct → Oct → ℝ)
    (ha : ∀ a a' b c, τ (a + a') b c = τ a b c + τ a' b c)
    (hs0 : ∀ r a b c, τ (r • a) b c = r * τ a b c) (hs1 : ∀ r a b c, τ a (r • b) c = r * τ a b c)
    (hs2 : ∀ r a b c, τ a b (r • c) = r * τ a b c)
    (hinv : ∀ f A, IsFr f A → ∀ a b c, τ (A 0 a) (A 1 b) (A 2 c) = τ a b c)
    (h1 : τ 1 1 1 = 0) (a b c : Oct) : τ a b c = 0 := by
  -- the composite of two multiplications by a cube root of unity
  have key : ∀ p a : Oct, Oct.normSq p = 1 → p.re = 0 → a.re = 0 → (p * a).re = 0 →
      -(√3 / 2) * τ (p * a) 1 1 = 3 / 2 * τ a 1 1 := fun p a hp hp0 ha0 hpa => by
    have hs3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    set s : ℝ := √3 / 2 with hs
    have hss : s ^ 2 = 3 / 4 := by rw [hs, div_pow, hs3]; norm_num
    have hpp : p * p = -1 := by
      have := star_mul_self' p
      rw [star_of_re hp0, hp, ofR_one, neg_mul] at this
      rw [← this, neg_neg]
    set u : Oct := (-1 / 2 : ℝ) • (1 : Oct) + s • p with hu
    have hsu : star u = (-1 / 2 : ℝ) • (1 : Oct) + (-s) • p := by
      rw [hu, star_add, oct_star_smul, oct_star_smul, star_one_oct, star_of_re hp0]; module
    have hun : Oct.normSq u = 1 := by
      rw [← inn_self, ← re_mul_star, hsu, hu]
      simp only [add_mul, mul_add, smul_mul_oct, mul_smul_oct, one_mul_oct, mul_one_oct, hpp,
        re_add, re_smul', re_neg', hp0, re_one']
      linear_combination hss
    have hun' : Oct.normSq (star u) = 1 := by rw [normSq_star, hun]
    obtain ⟨f, A, hf, f0, f1, f2⟩ := exists_mult u hun 0
    obtain ⟨g, C, hg, g2, g0, g1⟩ := exists_mult (star u) hun' 2
    have g0 : ∀ z, C 0 z = star u * z := g0
    have g1 : ∀ z, C 1 z = z * star u := g1
    have f1 : ∀ z, A 1 z = u * z := f1
    have f2 : ∀ z, A 2 z = z * u := f2
    have h2 := hinv g C hg (A 0 a) (A 1 1) (A 2 1)
    rw [hinv f A hf, f0, f1, f2, g0, g1, g2, star_star, mul_one_oct, one_mul_oct, mul_star_self',
      hun, ofR_one] at h2
    have huu : u * u = star u := by
      rw [hsu, hu]
      simp only [add_mul, mul_add, smul_mul_oct, mul_smul_oct, one_mul_oct, mul_one_oct, hpp]
      have : s * s = 3 / 4 := by rw [← pow_two, hss]
      rw [smul_neg, smul_neg, smul_smul s s, this]; module
    have hau : a * star u = u * a := by
      rw [hsu, hu]
      simp only [add_mul, mul_add, smul_mul_oct, mul_smul_oct, one_mul_oct, mul_one_oct,
        mul_anticomm hp0 ha0 hpa]
      module
    rw [huu, star_mul_self', hun, ofR_one, RotationSeparation.flexible, hau, star_mul_cancel, hun,
      one_smul, hsu, add_mul, smul_mul_oct, smul_mul_oct, one_mul_oct, ha, hs0, hs0] at h2
    linarith
  -- `τ(a, 1, 1) = 0` for imaginary `a`
  have him : ∀ a : Oct, a.re = 0 → τ a 1 1 = 0 := fun a ha0 => by
    obtain ⟨p, hp, hp0, hpa⟩ := exists_imag_unit a
    have e1 := key p a hp hp0 ha0 hpa
    have hpp : p * (p * a) = -a := by
      have := star_mul_cancel p a
      rw [star_of_re hp0, hp, one_smul, neg_mul] at this
      exact neg_eq_iff_eq_neg.1 this
    have e2 := key p (p * a) hp hp0 hpa (by rw [hpp, re_neg', ha0, neg_zero])
    have h3 : τ (-a) 1 1 = -τ a 1 1 := by
      have := hs0 (-1) a 1 1
      rw [neg_one_smul] at this; linarith
    rw [hpp, h3] at e2
    have hs3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    have h4 : τ (p * a) 1 1 = 0 := by
      linear_combination (-(√3 / 6)) * e1 - (1 / 2 : ℝ) * e2 - (τ (p * a) 1 1 / 12) * hs3
    rw [h4] at e1; linarith
  obtain ⟨f, A, hf, ⟨r, hr⟩, s, hs⟩ :=
    RotationSeparation.exists_real_pair (J.mk 0 ![a, b, c]) 0
  have hf' : IsFr (F4.ofAut f) A := ⟨fun x k => congrFun (hf.diag x) k, hf.entry⟩
  have e1 : A 1 b = ofR r :=
    (congrArg (A 1) (en_mk _ _ 1).symm).trans ((hf'.entry _ 1).symm.trans hr)
  have e2 : A 2 c = ofR s :=
    (congrArg (A 2) (en_mk _ _ 2).symm).trans ((hf'.entry _ 2).symm.trans hs)
  rw [← hinv _ A hf', e1, e2, ofR_eq_smul, ofR_eq_smul, hs1, hs2]
  have h := him (A 0 a + (-(A 0 a).re) • 1) (by
    rw [re_add, re_smul', re_one']; ring)
  rw [ha, hs0, h1] at h
  rw [show τ (A 0 a) 1 1 = 0 by linarith]; ring

/-! ### Forms in several arguments -/

/-- A linear map of `J` is zero if it is zero on the `E_i` and on the entries. -/
lemma lin_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {f : J →ₗ[ℝ] M} (h1 : ∀ i, f (E i) = 0)
    (h2 : ∀ k a, f (cell k a) = 0) : f = 0 :=
  LinearMap.ext fun x => by
    rw [eq_sum_cell x, map_add, map_sum, map_sum]
    simp [h1, h2]

/-- The six real symmetric matrices `E₁, E₂, E₃, X₁(1), X₂(1), X₃(1)`. -/
noncomputable def vv : Fin 6 → J := ![E 0, E 1, E 2, cell 0 1, cell 1 1, cell 2 1]

lemma E_eq_vv (i : Fin 3) : E i = vv (Fin.castLE (by norm_num) i) := by fin_cases i <;> rfl
lemma cell_eq_vv (k : Fin 3) : cell k 1 = vv (Fin.natAdd 3 k) := by fin_cases k <;> rfl

lemma cell_add (k : Fin 3) (a b : Oct) : cell k (a + b) = cell k a + cell k b :=
  (cellL k).map_add a b
lemma cell_smul (k : Fin 3) (r : ℝ) (a : Oct) : cell k (r • a) = r • cell k a :=
  (cellL k).map_smul r a

/-- A trilinear form that is invariant under the automorphisms that fix the diagonal and is zero on
the six real matrices is zero. -/
lemma tri_ext (S : J →ₗ[ℝ] J →ₗ[ℝ] J →ₗ[ℝ] ℝ)
    (hinv : ∀ f A, IsFr f A → ∀ x y z, S (f x) (f y) (f z) = S x y z)
    (h0 : ∀ i j k, S (vv i) (vv j) (vv k) = 0) : S = 0 := by
  have hE : ∀ (j : Fin 3), ∃ f A, IsFr f A ∧ (∀ i, f (E i) = E i) ∧
      ∀ k a, f (cell k a) = (sgn j k : ℝ) • cell k a := fun j => by
    obtain ⟨f, A, hf, hA⟩ := exists_sign j
    exact ⟨f, A, hf, hf.map_E, fun k a => by rw [hf.map_cell, hA, cell_smul]⟩
  have hneg : ∀ k : Fin 3, ∃ j, sgn j k = -1 := by decide
  have hneg2 : ∀ k k' : Fin 3, k ≠ k' → ∃ j, sgn j k * sgn j k' = -1 := by decide
  -- one entry
  have c1 : ∀ i j k a, S (E i) (E j) (cell k a) = 0 := fun i j k a => by
    obtain ⟨l, hl⟩ := hneg k
    obtain ⟨f, A, hf, f1, f2⟩ := hE l
    have h := hinv f A hf (E i) (E j) (cell k a)
    rw [f1, f1, f2, hl, map_smul, smul_eq_mul] at h
    push_cast at h; linarith
  have c2 : ∀ i j k a, S (E i) (cell k a) (E j) = 0 := fun i j k a => by
    obtain ⟨l, hl⟩ := hneg k
    obtain ⟨f, A, hf, f1, f2⟩ := hE l
    have h := hinv f A hf (E i) (cell k a) (E j)
    rw [f1, f1, f2, hl, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    push_cast at h; linarith
  have c3 : ∀ i j k a, S (cell k a) (E i) (E j) = 0 := fun i j k a => by
    obtain ⟨l, hl⟩ := hneg k
    obtain ⟨f, A, hf, f1, f2⟩ := hE l
    have h := hinv f A hf (cell k a) (E i) (E j)
    rw [f1, f1, f2, hl, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h
    push_cast at h; linarith
  -- two entries
  have hB : ∀ (k : Fin 3) (B : Oct → Oct → ℝ) (_ : ∀ r a b, B (r • a) b = r * B a b)
      (_ : ∀ a b c, B a (b + c) = B a b + B a c) (_ : ∀ r a b, B a (r • b) = r * B a b)
      (_ : ∀ f A, IsFr f A → ∀ a b, B (A k a) (A k b) = B a b) (_ : B 1 1 = 0) (a b : Oct),
      B a b = 0 := fun k B h1 h2 h3 h4 h5 a b => by
    rw [bilin_eq k B h1 h2 h3 h4, h5, zero_mul]
  have d1 : ∀ i k k' a b, S (E i) (cell k a) (cell k' b) = 0 := fun i k k' a b => by
    by_cases hk : k = k'
    · subst hk
      refine hB k (fun a b => S (E i) (cell k a) (cell k b)) (fun r a b => ?_) (fun a b c => ?_)
        (fun r a b => ?_) (fun f A hf a b => ?_) ?_ a b
      · rw [cell_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      · rw [cell_add, map_add]
      · rw [cell_smul, map_smul, smul_eq_mul]
      · simpa only [hf.map_E, hf.map_cell] using hinv f A hf (E i) (cell k a) (cell k b)
      · rw [E_eq_vv, cell_eq_vv, h0]
    · obtain ⟨l, hl⟩ := hneg2 k k' hk
      obtain ⟨f, A, hf, f1, f2⟩ := hE l
      have h := hinv f A hf (E i) (cell k a) (cell k' b)
      rw [f1, f2, f2, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul,
        mul_comm (sgn l k' : ℝ), ← Int.cast_mul, hl] at h
      push_cast at h; linarith
  have d2 : ∀ i k k' a b, S (cell k a) (E i) (cell k' b) = 0 := fun i k k' a b => by
    by_cases hk : k = k'
    · subst hk
      refine hB k (fun a b => S (cell k a) (E i) (cell k b)) (fun r a b => ?_) (fun a b c => ?_)
        (fun r a b => ?_) (fun f A hf a b => ?_) ?_ a b
      · rw [cell_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      · rw [cell_add, map_add]
      · rw [cell_smul, map_smul, smul_eq_mul]
      · simpa only [hf.map_E, hf.map_cell] using hinv f A hf (cell k a) (E i) (cell k b)
      · rw [E_eq_vv, cell_eq_vv, h0]
    · obtain ⟨l, hl⟩ := hneg2 k k' hk
      obtain ⟨f, A, hf, f1, f2⟩ := hE l
      have h := hinv f A hf (cell k a) (E i) (cell k' b)
      rw [f1, f2, f2, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_smul,
        smul_eq_mul, mul_comm (sgn l k' : ℝ), ← Int.cast_mul, hl] at h
      push_cast at h; linarith
  have d3 : ∀ i k k' a b, S (cell k a) (cell k' b) (E i) = 0 := fun i k k' a b => by
    by_cases hk : k = k'
    · subst hk
      refine hB k (fun a b => S (cell k a) (cell k b) (E i)) (fun r a b => ?_) (fun a b c => ?_)
        (fun r a b => ?_) (fun f A hf a b => ?_) ?_ a b
      · rw [cell_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      · rw [cell_add, map_add, LinearMap.add_apply]
      · rw [cell_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      · simpa only [hf.map_E, hf.map_cell] using hinv f A hf (cell k a) (cell k b) (E i)
      · rw [E_eq_vv, cell_eq_vv, h0]
    · obtain ⟨l, hl⟩ := hneg2 k k' hk
      obtain ⟨f, A, hf, f1, f2⟩ := hE l
      have h := hinv f A hf (cell k a) (cell k' b) (E i)
      rw [f1, f2, f2, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_smul, smul_eq_mul, mul_comm (sgn l k' : ℝ), ← Int.cast_mul,
        hl] at h
      push_cast at h; linarith
  -- three entries
  have hT : ∀ (τ : Oct → Oct → Oct → ℝ) (_ : ∀ a a' b c, τ (a + a') b c = τ a b c + τ a' b c)
      (_ : ∀ r a b c, τ (r • a) b c = r * τ a b c) (_ : ∀ r a b c, τ a (r • b) c = r * τ a b c)
      (_ : ∀ r a b c, τ a b (r • c) = r * τ a b c)
      (_ : ∀ f A, IsFr f A → ∀ a b c, τ (A 0 a) (A 1 b) (A 2 c) = τ a b c)
      (_ : τ 1 1 1 = 0) (a b c : Oct), τ a b c = 0 := trilin_eq_zero
  have e1 : ∀ k k' k'' a b c, S (cell k a) (cell k' b) (cell k'' c) = 0 := by
    intro k k' k'' a b c
    have hd : ∀ k k' k'' : Fin 3, (∃ j, sgn j k * (sgn j k' * sgn j k'') = -1) ∨
        (k = 0 ∧ k' = 1 ∧ k'' = 2) ∨ (k = 0 ∧ k' = 2 ∧ k'' = 1) ∨ (k = 1 ∧ k' = 0 ∧ k'' = 2) ∨
        (k = 1 ∧ k' = 2 ∧ k'' = 0) ∨ (k = 2 ∧ k' = 0 ∧ k'' = 1) ∨
        (k = 2 ∧ k' = 1 ∧ k'' = 0) := by decide
    rcases hd k k' k'' with ⟨l, hl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨f, A, hf, f1, f2⟩ := hE l
      have h := hinv f A hf (cell k a) (cell k' b) (cell k'' c)
      simp only [f2, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      have hl' : (sgn l k : ℝ) * (sgn l k' * sgn l k'') = -1 := by exact_mod_cast hl
      linear_combination (-1 / 2 : ℝ) * h + (S (cell k a) (cell k' b) (cell k'' c) / 2) * hl'
    · exact hT (fun x y z => S (cell 0 x) (cell 1 y) (cell 2 z)) (by simp [cell_add])
        (by simp [cell_smul]) (by simp [cell_smul]) (by simp [cell_smul])
        (fun f A hf x y z => by
          simpa only [hf.map_cell] using hinv f A hf (cell 0 x) (cell 1 y) (cell 2 z))
        (by simp only [cell_eq_vv, h0]) a b c
    · exact hT (fun x y z => S (cell 0 x) (cell 2 z) (cell 1 y)) (by simp [cell_add])
        (by simp [cell_smul]) (by simp [cell_smul]) (by simp [cell_smul])
        (fun f A hf x y z => by
          simpa only [hf.map_cell] using hinv f A hf (cell 0 x) (cell 2 z) (cell 1 y))
        (by simp only [cell_eq_vv, h0]) a c b
    · exact hT (fun x y z => S (cell 1 y) (cell 0 x) (cell 2 z)) (by simp [cell_add])
        (by simp [cell_smul]) (by simp [cell_smul]) (by simp [cell_smul])
        (fun f A hf x y z => by
          simpa only [hf.map_cell] using hinv f A hf (cell 1 y) (cell 0 x) (cell 2 z))
        (by simp only [cell_eq_vv, h0]) b a c
    · exact hT (fun x y z => S (cell 1 y) (cell 2 z) (cell 0 x)) (by simp [cell_add])
        (by simp [cell_smul]) (by simp [cell_smul]) (by simp [cell_smul])
        (fun f A hf x y z => by
          simpa only [hf.map_cell] using hinv f A hf (cell 1 y) (cell 2 z) (cell 0 x))
        (by simp only [cell_eq_vv, h0]) c a b
    · exact hT (fun x y z => S (cell 2 z) (cell 0 x) (cell 1 y)) (by simp [cell_add])
        (by simp [cell_smul]) (by simp [cell_smul]) (by simp [cell_smul])
        (fun f A hf x y z => by
          simpa only [hf.map_cell] using hinv f A hf (cell 2 z) (cell 0 x) (cell 1 y))
        (by simp only [cell_eq_vv, h0]) b c a
    · exact hT (fun x y z => S (cell 2 z) (cell 1 y) (cell 0 x)) (by simp [cell_add])
        (by simp [cell_smul]) (by simp [cell_smul]) (by simp [cell_smul])
        (fun f A hf x y z => by
          simpa only [hf.map_cell] using hinv f A hf (cell 2 z) (cell 1 y) (cell 0 x))
        (by simp only [cell_eq_vv, h0]) c b a
  refine lin_ext (fun i => lin_ext (fun j => lin_ext (fun k => ?_) fun k a => ?_) fun k a =>
    lin_ext (fun j => ?_) fun k' b => ?_) fun k a => lin_ext (fun i => lin_ext (fun j => ?_)
      fun k' b => ?_) fun k' b => lin_ext (fun i => ?_) fun k'' c => ?_
  · rw [E_eq_vv, E_eq_vv, E_eq_vv, h0]
  · exact c1 i j k a
  · exact c2 i j k a
  · exact d1 i k k' a b
  · exact c3 i j k a
  · exact d2 i k k' a b
  · exact d3 i k k' a b
  · exact e1 k k' k'' a b c

/-- An `F₄`-invariant form in four arguments that is zero on the six real symmetric matrices is
zero. -/
theorem inv4_ext (T : J →ₗ[ℝ] J →ₗ[ℝ] J →ₗ[ℝ] J →ₗ[ℝ] ℝ)
    (hinv : ∀ (g : F4) x y z w, T (g x) (g y) (g z) (g w) = T x y z w)
    (h0 : ∀ i j k l, T (vv i) (vv j) (vv k) (vv l) = 0) : T = 0 := by
  have hE : ∀ i, T (E i) = 0 := fun i => tri_ext (T (E i)) (fun f A hf x y z => by
    simpa only [hf.map_E] using hinv f (E i) x y z) fun j k l => by rw [E_eq_vv, h0]
  refine LinearMap.ext fun x => ?_
  obtain ⟨g, l, hg⟩ := exists_diag x
  refine LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  rw [← hinv g, hg, diag_eq_sum, map_sum]
  simp [hE]

end AlbertPairChannels
