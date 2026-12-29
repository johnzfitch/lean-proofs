/-
"The Triple Coincidence at c = 26", Section 8.5: the Heisenberg vertex algebra on the Fock space,
given by its state-field correspondence.

The vector space is the polynomial ring in the variables `X (i, n)`, `i ∈ ι`, `n ≥ 0`, where
`X (i, n)` stands for the state `a^i_{-n-1} 1` in an orthonormal basis; the paper writes `x_{n+1}`
for the vector of these states. The mode `a^i_{n+1}` acts as `(n + 1) ∂/∂X (i, n)`, the mode
`a^i_{-n-1}` as multiplication by `X (i, n)`, and `a^i_0` as `0`. The field of `X (i, n)` is
`∂^n a^i(z) / n!`, and the field of a product is the normally ordered product: `Y_X_mul` says
`Y(X_a f, z) v = A_a(z)₋ Y(f, z) v + Y(f, z) A_a(z)₊ v`. The product `u_(n) v` is the
coefficient of `z^{-n-1}` in `Y(u, z) v`.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.LaurentSeries

namespace TripleCoincidence

open MvPolynomial HahnSeries

variable {ι k : Type*} [Field k]

/-- The Fock space of `ι` free bosons: polynomials in the states `X (i, n) = a^i_{-n-1} 1`. -/
abbrev Fock (ι k : Type*) [Field k] := MvPolynomial (ι × ℕ) k

/-- The Laurent series in `z` with coefficients in the Fock space. -/
abbrev Ser (ι k : Type*) [Field k] := LaurentSeries (Fock ι k)

/-- Multiplication by a Laurent series. -/
noncomputable def mulS (c : Ser ι k) : Ser ι k →ₗ[k] Ser ι k where
  toFun s := c * s
  map_add' := mul_add c
  map_smul' r s := by
    have h : ∀ x : Ser ι k, r • x = HahnSeries.C (C r) * x := fun x => by
      rw [HahnSeries.C_mul_eq_smul]
      exact HahnSeries.ext (funext fun N => MvPolynomial.smul_eq_C_mul _ _)
    rw [h, RingHom.id_apply, h, mul_left_comm]

/-- The creation part of the field `∂^p a^i(z) / p!`, `a = (i, p)`: the series
`∑ₙ (n+p choose p) X (i, n+p) z^n`. -/
noncomputable def cre (a : ι × ℕ) : Ser ι k :=
  ofPowerSeries ℤ _ (PowerSeries.mk fun n => ((n + a.2).choose a.2 : Fock ι k) * X (a.1, n + a.2))

/-- The coefficient of `z^{-m-2-p} ∂/∂X (i, m)` in the annihilation part of `∂^p a^i(z) / p!`:
`(-m-2 choose p) (m + 1)`. -/
def cof (k : Type*) [Field k] (p m : ℕ) : k := (-1) ^ p * (m + 1 + p).choose p * (m + 1)

/-- The factor `cof p m z^{-m-2-p}`. -/
noncomputable def ann (ι : Type*) {k : Type*} [Field k] (p m : ℕ) : Ser ι k :=
  single (-(m : ℤ) - 2 - p) (C (cof k p m))

open scoped Classical in
/-- The partial derivatives with respect to the variables `X (i, m)`, `m ≥ 0`, together. -/
noncomputable def pd (i : ι) : Derivation k (Fock ι k) (ℕ →₀ Fock ι k) :=
  mkDerivation k fun a => if a.1 = i then Finsupp.single a.2 1 else 0

lemma pd_apply (i : ι) (v : Fock ι k) (m : ℕ) : pd i v m = pderiv (i, m) v := by
  classical
  have h : (Finsupp.lapply (R := Fock ι k) m).compDer (pd (k := k) i) = pderiv (i, m) := by
    refine MvPolynomial.derivation_ext fun a => ?_
    change pd i (X a) m = _
    rw [pd, mkDerivation_X, pderiv_X]
    rcases a with ⟨j, n⟩
    by_cases h : j = i
    · subst h
      simp [Finsupp.single_apply, Pi.single_apply]
    · simp [h]
  exact congrArg (fun D : Derivation k (Fock ι k) (Fock ι k) => D v) h

/-- The linear maps from the Fock space to the Laurent series: the fields `B(z)`, `v ↦ B(z) v`. -/
abbrev Fld (ι k : Type*) [Field k] := Fock ι k →ₗ[k] Ser ι k

/-- `B(z) ↦ B(z) A(z)₊`, where `A(z)₊` is the annihilation part of the field of `X a`. -/
noncomputable def annL (a : ι × ℕ) : Fld ι k →ₗ[k] Fld ι k where
  toFun B := (Finsupp.lsum ℕ fun m => (mulS (ann ι a.2 m)).comp B).comp
    (pd a.1).toLinearMap
  map_add' B B' := by
    refine LinearMap.ext fun v => ?_
    change ((pd a.1 v).sum fun m w => ann ι a.2 m * (B w + B' w)) =
      ((pd a.1 v).sum fun m w => ann ι a.2 m * B w) + (pd a.1 v).sum fun m w => ann ι a.2 m * B' w
    simp only [mul_add]
    exact Finsupp.sum_add
  map_smul' r B := by
    refine LinearMap.ext fun v => ?_
    change ((pd a.1 v).sum fun m w => mulS (ann ι a.2 m) (r • B w)) =
      r • (pd a.1 v).sum fun m w => mulS (ann ι a.2 m) (B w)
    simp only [_root_.map_smul]
    exact Finsupp.smul_sum.symm

/-- Every polynomial involves finitely many variables. -/
lemma exists_bound (v : Fock ι k) : ∃ M : ℕ, ∀ i m, M ≤ m → pderiv (i, m) v = 0 := by
  refine ⟨v.vars.sup Prod.snd + 1, fun i m hm => pderiv_eq_zero_of_notMem_vars fun h => ?_⟩
  have := Finset.le_sup (f := Prod.snd) h
  simp only at this
  omega

lemma annL_apply (a : ι × ℕ) (B : Fld ι k) {v : Fock ι k} {M : ℕ}
    (hM : ∀ m, M ≤ m → pderiv (a.1, m) v = 0) :
    annL a B v = ∑ m ∈ Finset.range M, ann ι a.2 m * B (pderiv (a.1, m) v) := by
  change ((pd a.1 v).sum fun m w => ann ι a.2 m * B w) = _
  rw [Finsupp.sum_of_support_subset _ _ _ fun m _ => by rw [_root_.map_zero, mul_zero]]
  · exact Finset.sum_congr rfl fun m _ => by rw [pd_apply]
  · intro m hm
    rw [Finsupp.mem_support_iff, pd_apply] at hm
    by_contra h
    exact hm (hM m (by simpa using h))

/-- `B(z) ↦ :A(z) B(z):`, the normally ordered product with the field of `X a`: the creation part
of `A(z)` on the left of `B(z)`, the annihilation part on the right. -/
noncomputable def wick (a : ι × ℕ) : Module.End k (Fld ι k) :=
  { toFun := fun B => (mulS (cre a)).comp B
    map_add' := fun _ _ => LinearMap.comp_add _ _ _
    map_smul' := fun _ _ => LinearMap.comp_smul _ _ _ } + annL a

lemma wick_apply (a : ι × ℕ) (B : Fld ι k) {v : Fock ι k} {M : ℕ}
    (hM : ∀ m, M ≤ m → pderiv (a.1, m) v = 0) :
    wick a B v = cre a * B v + ∑ m ∈ Finset.range M, ann ι a.2 m * B (pderiv (a.1, m) v) := by
  rw [← annL_apply a B hM]; rfl

/-- Normally ordered products do not depend on the order. -/
lemma wick_comm (a b : ι × ℕ) : Commute (wick (k := k) a) (wick b) := by
  refine LinearMap.ext fun B => LinearMap.ext fun v => ?_
  obtain ⟨M, hM⟩ := exists_bound v
  have h : ∀ i j m m', M ≤ m' → pderiv (j, m') (pderiv (i, m) v) = 0 := fun i j m m' hm => by
    rw [pderiv_comm, hM _ _ hm, _root_.map_zero]
  change wick a (wick b B) v = wick b (wick a B) v
  rw [wick_apply a _ (hM _), wick_apply b _ (hM _), wick_apply b _ (hM _), wick_apply a _ (hM _)]
  simp only [wick_apply _ _ (h _ _ _), mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range M) (t := Finset.range M)]
  have e : ∀ m m', pderiv (b.1, m') (pderiv (a.1, m) v) = pderiv (a.1, m) (pderiv (b.1, m') v) :=
    fun m m' => pderiv_comm _ _ _
  simp only [e, mul_left_comm (cre a) (ann ι b.2 _), mul_left_comm (cre b) (ann ι a.2 _),
    mul_left_comm (ann ι a.2 _) (ann ι b.2 _), mul_left_comm (cre a) (cre b)]
  abel

instance : IsMulCommutative (Algebra.adjoin k (Set.range (wick (ι := ι) (k := k)))) :=
  Algebra.isMulCommutative_adjoin k (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact wick_comm a b)

lemma mul_comm' (x y : Algebra.adjoin k (Set.range (wick (ι := ι) (k := k)))) : x * y = y * x :=
  IsMulCommutative.is_comm.comm x y

/-- The normally ordered product with the fields of a polynomial. -/
noncomputable def wickHom : Fock ι k →ₐ[k] Module.End k (Fld ι k) :=
  let S := Algebra.adjoin k (Set.range (wick (ι := ι) (k := k)))
  letI : CommRing S := { (inferInstance : Ring S) with mul_comm := mul_comm' }
  S.val.comp (aeval fun a => (⟨wick a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : S))

@[simp] lemma wickHom_X (a : ι × ℕ) : wickHom (k := k) (X a) = wick a := by
  let S := Algebra.adjoin k (Set.range (wick (ι := ι) (k := k)))
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := mul_comm' }
  exact congrArg S.val (aeval_X (R := k)
    (fun a => (⟨wick a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : S)) a)

/-- The identity field, `v ↦ v`. -/
noncomputable def idFld : Fld ι k where
  toFun := HahnSeries.C
  map_add' := _root_.map_add _
  map_smul' r v := by
    refine HahnSeries.ext (funext fun N => ?_)
    classical
    rw [RingHom.id_apply, HahnSeries.coeff_smul, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp

/-- The state-field correspondence: `Y f v` is the Laurent series `Y(f, z) v`. -/
noncomputable def Y : Fock ι k →ₗ[k] Fld ι k :=
  (LinearMap.applyₗ (idFld : Fld ι k)).comp wickHom.toLinearMap

theorem Y_one (v : Fock ι k) : Y 1 v = HahnSeries.C v := by
  change wickHom (1 : Fock ι k) _ v = _
  rw [_root_.map_one]; rfl

lemma Y_X_mul' (a : ι × ℕ) (f : Fock ι k) : Y (X a * f) = wick a (Y f) := by
  change wickHom (X a * f) _ = wick a (wickHom f _)
  rw [_root_.map_mul, wickHom_X]; rfl

/-- The field of `X a * f` is the normally ordered product of the field of `X a` and the field of
`f`. The sum runs over the modes that do not vanish on `v`. -/
theorem Y_X_mul (a : ι × ℕ) (f : Fock ι k) {v : Fock ι k} {M : ℕ}
    (hM : ∀ m, M ≤ m → pderiv (a.1, m) v = 0) :
    Y (X a * f) v =
      cre a * Y f v + ∑ m ∈ Finset.range M, ann ι a.2 m * Y f (pderiv (a.1, m) v) := by
  rw [Y_X_mul', wick_apply a _ hM]

/-- The `n`-th product `u_(n) v`, the coefficient of `z^{-n-1}` in `Y(u, z) v`. -/
noncomputable def nprod (n : ℤ) : Fock ι k →ₗ[k] Fock ι k →ₗ[k] Fock ι k :=
  LinearMap.mk₂ k (fun u v => (Y u v).coeff (-n - 1))
    (fun u u' v => by rw [_root_.map_add]; rfl) (fun r u v => by rw [_root_.map_smul]; rfl)
    (fun u v v' => by rw [_root_.map_add]; rfl) (fun r u v => by rw [_root_.map_smul]; rfl)

lemma nprod_apply (n : ℤ) (u v : Fock ι k) : nprod n u v = (Y u v).coeff (-n - 1) := rfl

/-! ### Coefficients -/

lemma coeff_cre_nat (a : ι × ℕ) (n : ℕ) :
    (cre a : Ser ι k).coeff n = ((n + a.2).choose a.2 : Fock ι k) * X (a.1, n + a.2) := by
  rw [cre, ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

lemma coeff_cre_neg (a : ι × ℕ) {n : ℤ} (hn : n < 0) : (cre a : Ser ι k).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun n =>
    ((n + a.2).choose a.2 : Fock ι k) * X (a.1, n + a.2)) n
  rw [ite_eq_left hn] at this
  exact this

/-- The coefficients of a product with a creation part. -/
lemma coeff_cre_mul (a : ι × ℕ) (s : Ser ι k) (N : ℤ) {K : ℕ}
    (hK : ∀ j : ℕ, K ≤ j → s.coeff (N - j) = 0) :
    (cre a * s).coeff N = ∑ j ∈ Finset.range K,
      ((j + a.2).choose a.2 : Fock ι k) * X (a.1, j + a.2) * s.coeff (N - j) := by
  classical
  rw [HahnSeries.coeff_mul]
  have hinj : Set.InjOn (fun j : ℕ => ((j : ℤ), N - j)) (Finset.range K) := fun a _ b _ h => by
    simpa using h
  have h1 : ∀ j ∈ Finset.range K, ((j + a.2).choose a.2 : Fock ι k) * X (a.1, j + a.2) *
      s.coeff (N - j) = (cre a : Ser ι k).coeff (j : ℤ) * s.coeff (N - j) := fun j _ => by
    rw [coeff_cre_nat]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_image (f := fun p : ℤ × ℤ =>
    (cre a : Ser ι k).coeff p.1 * s.coeff p.2) hinj]
  refine Finset.sum_subset (fun p hp => ?_) fun p _ hp => ?_
  · rw [Finset.mem_antidiagonal] at hp
    obtain ⟨h2, h3, h4⟩ := hp
    rw [HahnSeries.mem_support] at h2 h3
    obtain ⟨j, hj⟩ : ∃ j : ℕ, p.1 = j := by
      by_contra hc
      push Not at hc
      exact h2 (coeff_cre_neg a (by
        by_contra h5
        exact hc p.1.toNat (by omega)))
    refine Finset.mem_image.2 ⟨j, ?_, Prod.ext hj.symm (by simp only; omega)⟩
    rw [Finset.mem_range]
    by_contra h5
    exact h3 (by rw [show p.2 = N - j by omega]; exact hK j (by omega))
  · by_contra h2
    refine hp ?_
    have h3 : p.1 + p.2 = N := by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ‹_›
      simp
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support]
    exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2, h3⟩

/-- The coefficients of a Laurent series vanish far to the left. -/
lemma exists_coeff_bound (s : Ser ι k) (N : ℤ) : ∃ K : ℕ, ∀ j : ℕ, K ≤ j → s.coeff (N - j) = 0 := by
  by_cases h : s = 0
  · exact ⟨0, fun j _ => by rw [h]; rfl⟩
  · refine ⟨(N - s.order).toNat + 1, fun j hj => ?_⟩
    refine HahnSeries.coeff_eq_zero_of_lt_order ?_
    omega

lemma coeff_ann_mul (p m : ℕ) (s : Ser ι k) (N : ℤ) :
    (ann ι p m * s).coeff N = cof k p m • s.coeff (N + p + m + 2) := by
  rw [ann, HahnSeries.coeff_single_mul, MvPolynomial.smul_eq_C_mul]
  congr 2
  ring

/-- The coefficients of the normally ordered product with the field of `X (i, p)`. -/
theorem coeff_Y_X_mul (a : ι × ℕ) (f : Fock ι k) {v : Fock ι k} {M : ℕ}
    (hM : ∀ m, M ≤ m → pderiv (a.1, m) v = 0) (N : ℤ) {K : ℕ}
    (hK : ∀ j : ℕ, K ≤ j → (Y f v).coeff (N - j) = 0) :
    (Y (X a * f) v).coeff N =
      ∑ j ∈ Finset.range K,
        ((j + a.2).choose a.2 : Fock ι k) * X (a.1, j + a.2) * (Y f v).coeff (N - j) +
      ∑ m ∈ Finset.range M,
        cof k a.2 m • (Y f (pderiv (a.1, m) v)).coeff (N + a.2 + m + 2) := by
  rw [Y_X_mul a f hM, HahnSeries.coeff_add, coeff_cre_mul a _ N hK, HahnSeries.coeff_sum]
  simp only [coeff_ann_mul]

/-- The mode `a^i_m`: multiplication by `X (i, -m-1)` for `m < 0`, and `m ∂/∂X (i, m-1)` for
`m ≥ 0`. -/
noncomputable def mode (i : ι) (m : ℤ) : Fock ι k →ₗ[k] Fock ι k :=
  if m < 0 then LinearMap.mulLeft k (X (i, (-m - 1).toNat))
  else (m : k) • (pderiv (i, (m - 1).toNat)).toLinearMap

lemma mode_of_neg (i : ι) {m : ℤ} (hm : m < 0) (v : Fock ι k) :
    mode i m v = X (i, (-m - 1).toNat) * v := by rw [mode, ite_eq_left hm]; rfl

lemma mode_of_nonneg (i : ι) {m : ℤ} (hm : 0 ≤ m) (v : Fock ι k) :
    mode i m v = (m : k) • pderiv (i, (m - 1).toNat) v := by
  rw [mode, ite_eq_right (not_lt.2 hm)]; rfl

/-- The field of `X (i, 0) = a^i_{-1} 1` is `a^i(z) = ∑ a^i_m z^{-m-1}`. -/
theorem coeff_Y_X (i : ι) (v : Fock ι k) (N : ℤ) :
    (Y (X (i, 0)) v).coeff N = mode i (-N - 1) v := by
  obtain ⟨M, hM⟩ := exists_bound v
  have h1 : (Y (1 : Fock ι k) v) = single 0 v := Y_one v
  have h2 : ∀ w : Fock ι k, Y (1 : Fock ι k) w = single 0 w := Y_one
  rw [← mul_one (X (i, 0)), Y_X_mul (i, 0) 1 (hM i), HahnSeries.coeff_add, HahnSeries.coeff_sum, h1,
    HahnSeries.coeff_mul_single]
  simp only [h2, coeff_ann_mul, sub_zero]
  rcases le_or_gt 0 N with hN | hN
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN
    rw [mode, ite_eq_left (by omega), coeff_cre_nat, Finset.sum_eq_zero, add_zero]
    · simp
    · intro m _
      rw [HahnSeries.coeff_single_of_ne (by push_cast; omega), smul_zero]
  · rw [mode, ite_eq_right (by omega), coeff_cre_neg _ hN, zero_mul, zero_add]
    by_cases h3 : N = -1
    · subst h3
      rw [Finset.sum_eq_zero]
      · simp
      · intro m _
        rw [HahnSeries.coeff_single_of_ne (by push_cast; omega), smul_zero]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = -(n : ℤ) - 2 := ⟨(-N - 2).toNat, by omega⟩
      have h4 : (-(-(n : ℤ) - 2) - 1 - 1).toNat = n := by omega
      rw [h4]
      have h5 : ∀ m ∈ Finset.range M, m ≠ n → cof k 0 m • (single 0 (pderiv (i, m) v)).coeff
          (-(n : ℤ) - 2 + ((0 : ℕ) : ℤ) + m + 2) = 0 := fun m _ hm => by
        rw [HahnSeries.coeff_single_of_ne (by push_cast; omega), smul_zero]
      have h6 : cof k 0 n • (single 0 (pderiv (i, n) v)).coeff
          (-(n : ℤ) - 2 + ((0 : ℕ) : ℤ) + n + 2) = ((-(-(n : ℤ) - 2) - 1 : ℤ) : k) •
            pderiv (i, n) v := by
        rw [show -(n : ℤ) - 2 + ((0 : ℕ) : ℤ) + n + 2 = 0 by push_cast; ring,
          HahnSeries.coeff_single_same]
        congr 1
        simp only [cof]
        push_cast
        rw [pow_zero, Nat.choose_zero_right, Nat.cast_one]
        ring
      change _ = ((-(-(n : ℤ) - 2) - 1 : ℤ) : k) • pderiv (i, n) v
      by_cases h7 : n < M
      · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.2 h7) h5]
        exact h6
      · rw [hM i n (by omega), smul_zero]
        exact Finset.sum_eq_zero fun m hm => h5 m hm fun h => h7 (h ▸ Finset.mem_range.1 hm)

end TripleCoincidence
