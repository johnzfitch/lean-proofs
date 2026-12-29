/-
"The Albert-Griess Carrier", Remark 5.1: free bosons exist.

For a real vertex algebra `U` the complex vector space `ℂ ⊗ U` is a complex vertex algebra with the
`ℂ`-bilinear extensions of the products (`complexify`). The library `WeightFourDatum` constructs the
real Heisenberg vertex algebra on a Euclidean space. Its complexification contains free bosons
`h_1, …, h_d` in the sense of `IsFreeBosons`, and its vacuum is not zero (`exists_freeBosons`).

`skew_counterexample` concerns Remark 3.2. The identity `x_(0) y + y_(0) x = ∂(x_(1) y)`, which the
remark states for the fields `X_a`, is not true for all even fields of weight two. For one free
boson `h` and `ω = ½ h(-1) h` the vectors `x = ∂h` and `y = h(-1) h` have weight two, `x_(1) y = 0`,
and `x_(0) y + y_(0) x = 2 ∂²h`, which is not zero.
-/
import AlbertCarrier.FreeBosons
import AlbertCarrier.Grading
import WeightFourDatum.HeisenbergFock
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace AlbertCarrier

noncomputable section

open VertexAlgebra
open scoped TensorProduct

/-! ### The complexification of a real vertex algebra -/

section Complexify

variable (U : Type*) [AddCommGroup U] [Module ℝ U] [WeightFourDatum.VertexAlgebra U]

/-- The product `a_(n) b` on `ℂ ⊗ U`. -/
def cprod (n : ℤ) : (ℂ ⊗[ℝ] U) →ₗ[ℂ] (ℂ ⊗[ℝ] U) →ₗ[ℂ] (ℂ ⊗[ℝ] U) :=
  LinearMap.BilinMap.baseChange ℂ (WeightFourDatum.VertexAlgebra.prod n)

variable {U}

lemma cprod_tmul (n : ℤ) (z w : ℂ) (a b : U) : cprod U n (z ⊗ₜ[ℝ] a) (w ⊗ₜ[ℝ] b) =
    (z * w) ⊗ₜ[ℝ] WeightFourDatum.VertexAlgebra.prod n a b := rfl

lemma cprod_truncation (a b : ℂ ⊗[ℝ] U) : ∃ N : ℤ, ∀ n, N ≤ n → cprod U n a b = 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul z x =>
    induction b using TensorProduct.inductionOn with
    | tmul w y =>
      obtain ⟨N, hN⟩ := WeightFourDatum.VertexAlgebra.truncation x y
      exact ⟨N, fun n hn => by rw [cprod_tmul, hN n hn, TensorProduct.tmul_zero]⟩
    | add s t hs ht =>
      obtain ⟨N, hN⟩ := hs
      obtain ⟨M, hM⟩ := ht
      exact ⟨max N M, fun n hn => by
        rw [map_add, hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), add_zero]⟩
  | add s t hs ht =>
    obtain ⟨N, hN⟩ := hs
    obtain ⟨M, hM⟩ := ht
    exact ⟨max N M, fun n hn => by
      rw [map_add, LinearMap.add_apply, hN n (le_of_max_le_left hn),
        hM n (le_of_max_le_right hn), add_zero]⟩

/-- The terms on the left side of the Borcherds identity. -/
def lhsT (m n r : ℤ) (a b c : ℂ ⊗[ℝ] U) (j : ℕ) : ℂ ⊗[ℝ] U :=
  Ring.choose m j • cprod U (m + n - j) (cprod U (r + j) a b) c

/-- The terms on the right side of the Borcherds identity. -/
def rhsT (m n r : ℤ) (a b c : ℂ ⊗[ℝ] U) (j : ℕ) : ℂ ⊗[ℝ] U :=
  ((-1) ^ j * Ring.choose r j) • (cprod U (m + r - j) a (cprod U (n + j) b c) -
    (r.negOnePow : ℤ) • cprod U (n + r - j) b (cprod U (m + j) a c))

lemma lhsT_finite (m n r : ℤ) (a b c : ℂ ⊗[ℝ] U) : (lhsT m n r a b c).HasFiniteSupport := by
  obtain ⟨N, hN⟩ := cprod_truncation a b
  refine (Set.finite_lt_nat (N - r).toNat).subset fun j hj => ?_
  by_contra hlt
  refine hj ?_
  simp only [Set.mem_ofPred_eq] at hlt
  rw [lhsT, hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]

lemma rhsT_finite (m n r : ℤ) (a b c : ℂ ⊗[ℝ] U) : (rhsT m n r a b c).HasFiniteSupport := by
  obtain ⟨N, hN⟩ := cprod_truncation b c
  obtain ⟨M, hM⟩ := cprod_truncation a c
  refine (Set.finite_lt_nat (max (N - n).toNat (M - m).toNat)).subset fun j hj => ?_
  by_contra hlt
  refine hj ?_
  simp only [Set.mem_ofPred_eq, not_lt, max_le_iff] at hlt
  rw [rhsT, hN _ (by omega), hM _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]

lemma cprod_borcherds (m n r : ℤ) (a b c : ℂ ⊗[ℝ] U) :
    ∑ᶠ j, lhsT m n r a b c j = ∑ᶠ j, rhsT m n r a b c j := by
  -- both sides are additive in `a`, `b` and `c`
  have key : ∀ {a a' a'' b b' b'' c c' c'' : ℂ ⊗[ℝ] U},
      (∀ j, lhsT m n r a'' b'' c'' j = lhsT m n r a b c j + lhsT m n r a' b' c' j) →
      (∀ j, rhsT m n r a'' b'' c'' j = rhsT m n r a b c j + rhsT m n r a' b' c' j) →
      ∑ᶠ j, lhsT m n r a b c j = ∑ᶠ j, rhsT m n r a b c j →
      ∑ᶠ j, lhsT m n r a' b' c' j = ∑ᶠ j, rhsT m n r a' b' c' j →
      ∑ᶠ j, lhsT m n r a'' b'' c'' j = ∑ᶠ j, rhsT m n r a'' b'' c'' j :=
    fun {a a' _ b b' _ c c' _} h1 h2 h3 h4 => by
      rw [finsum_congr h1, finsum_congr h2,
        finsum_add_distrib (lhsT_finite m n r a b c) (lhsT_finite m n r a' b' c'),
        finsum_add_distrib (rhsT_finite m n r a b c) (rhsT_finite m n r a' b' c'), h3, h4]
  induction a using TensorProduct.inductionOn with
  | add s t hs ht =>
    refine key (fun j => ?_) (fun j => ?_) hs ht
    · simp only [lhsT, map_add, LinearMap.add_apply, smul_add]
    · simp only [rhsT, map_add, LinearMap.add_apply, smul_add, smul_sub]; abel
  | tmul z x =>
  induction b using TensorProduct.inductionOn with
  | add s t hs ht =>
    refine key (fun j => ?_) (fun j => ?_) hs ht
    · simp only [lhsT, map_add, LinearMap.add_apply, smul_add]
    · simp only [rhsT, map_add, LinearMap.add_apply, smul_add, smul_sub]; abel
  | tmul w y =>
  induction c using TensorProduct.inductionOn with
  | add s t hs ht =>
    refine key (fun j => ?_) (fun j => ?_) hs ht
    · simp only [lhsT, map_add, smul_add]
    · simp only [rhsT, map_add, smul_add, smul_sub]; abel
  | tmul v u =>
    let f : U →+ ℂ ⊗[ℝ] U := (TensorProduct.mk ℝ ℂ U (z * w * v)).toAddMonoidHom
    have hf : ∀ (k : ℤ) (x : U), k • ((z * w * v) ⊗ₜ[ℝ] x) = f (k • x) := fun k x =>
      (map_zsmul f k x).symm
    have h1 : ∀ j, lhsT m n r (z ⊗ₜ[ℝ] x) (w ⊗ₜ[ℝ] y) (v ⊗ₜ[ℝ] u) j =
        f (Ring.choose m j • WeightFourDatum.VertexAlgebra.prod (m + n - j)
          (WeightFourDatum.VertexAlgebra.prod (r + j) x y) u) := fun j => by
      rw [lhsT, cprod_tmul, cprod_tmul, hf]
    have h2 : ∀ j, rhsT m n r (z ⊗ₜ[ℝ] x) (w ⊗ₜ[ℝ] y) (v ⊗ₜ[ℝ] u) j =
        f (((-1) ^ j * Ring.choose r j) • (WeightFourDatum.VertexAlgebra.prod (m + r - j) x
            (WeightFourDatum.VertexAlgebra.prod (n + j) y u) -
          (r.negOnePow : ℤ) • WeightFourDatum.VertexAlgebra.prod (n + r - j) y
            (WeightFourDatum.VertexAlgebra.prod (m + j) x u))) := fun j => by
      rw [rhsT, cprod_tmul, cprod_tmul, cprod_tmul, cprod_tmul, ← mul_assoc, ← mul_assoc,
        mul_comm w z, hf]
      exact (congrArg _ (map_sub f _ _).symm).trans (map_zsmul f _ _).symm
    obtain ⟨N, hN⟩ := WeightFourDatum.VertexAlgebra.truncation x y
    obtain ⟨M, hM⟩ := WeightFourDatum.VertexAlgebra.truncation y u
    obtain ⟨L, hL⟩ := WeightFourDatum.VertexAlgebra.truncation x u
    rw [finsum_congr h1, finsum_congr h2, ← AddMonoidHom.map_finsum, ← AddMonoidHom.map_finsum]
    · exact congrArg f (WeightFourDatum.VertexAlgebra.borcherds m n r x y u)
    · refine (Set.finite_lt_nat (max (M - n).toNat (L - m).toNat)).subset fun j hj => ?_
      by_contra hlt
      refine hj ?_
      simp only [Set.mem_ofPred_eq, not_lt, max_le_iff] at hlt
      beta_reduce
      rw [hM _ (by omega), hL _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]
    · refine (Set.finite_lt_nat (N - r).toNat).subset fun j hj => ?_
      by_contra hlt
      refine hj ?_
      simp only [Set.mem_ofPred_eq] at hlt
      beta_reduce
      rw [hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]

variable (U)

/-- The complex vertex algebra `ℂ ⊗ U` of a real vertex algebra `U`. -/
@[instance_reducible] def complexify : VertexAlgebra (ℂ ⊗[ℝ] U) where
  prod := cprod U
  vac := 1 ⊗ₜ[ℝ] WeightFourDatum.VertexAlgebra.vac
  truncation := cprod_truncation
  vac_prod n a := by
    induction a using TensorProduct.inductionOn with
    | tmul z x =>
      rw [cprod_tmul, one_mul, WeightFourDatum.VertexAlgebra.vac_prod]
      split_ifs
      · rfl
      · rw [TensorProduct.tmul_zero]
    | add s t hs ht => rw [map_add, hs, ht]; split_ifs <;> simp
  prod_vac a := by
    induction a using TensorProduct.inductionOn with
    | tmul z x => rw [cprod_tmul, mul_one, WeightFourDatum.VertexAlgebra.prod_vac]
    | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]
  prod_vac_nonneg n a hn := by
    induction a using TensorProduct.inductionOn with
    | tmul z x =>
      rw [cprod_tmul, WeightFourDatum.VertexAlgebra.prod_vac_nonneg n x hn, TensorProduct.tmul_zero]
    | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, add_zero]
  borcherds := cprod_borcherds

end Complexify

/-! ### Free bosons -/

/-- Remark 5.1: for every finite `ι` there is a vertex algebra over `ℂ` with free bosons `h_i`,
`i ∈ ι`. Its vacuum is not zero, and `ω = ½ ∑ h_i(-1) h_i` has `ω_(0) = ∂`. -/
theorem exists_freeBosons (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : VertexAlgebra U) (h : ι → U),
      IsFreeBosons h ∧ (vac : U) ≠ 0 ∧
        ∀ u, prod 0 ((1 / 2 : ℂ) • ∑ i, prod (-1) (h i) (h i)) u = transl u := by
  obtain ⟨U, _, _, _, h, H⟩ := WeightFourDatum.exists_heisenberg (EuclideanSpace ℝ ι)
  let e := EuclideanSpace.basisFun ι ℝ
  let _ := complexify U
  refine ⟨ℂ ⊗[ℝ] U, inferInstance, inferInstance, inferInstance, fun i => 1 ⊗ₜ[ℝ] h (e i),
    ⟨fun i j => ?_, fun i j => ?_, fun n i j hn => ?_⟩, fun h0 => H.vac_ne_zero ?_, fun u => ?_⟩
  · change cprod U 1 _ _ = _
    rw [cprod_tmul, H.prod_one, e.inner_eq_ite, one_mul]
    split_ifs
    · rw [one_smul]; rfl
    · rw [zero_smul, TensorProduct.tmul_zero]
  · change cprod U 0 _ _ = _
    rw [cprod_tmul, H.prod_zero, TensorProduct.tmul_zero]
  · change cprod U n _ _ = _
    rw [cprod_tmul, H.prod_of_two_le n _ _ hn, TensorProduct.tmul_zero]
  · have h1 := congrArg ((TensorProduct.lid ℝ U).toLinearMap ∘ₗ Complex.reLm.rTensor U) h0
    rw [map_zero] at h1
    change (1 : ℝ) • (WeightFourDatum.VertexAlgebra.vac : U) = 0 at h1
    rwa [one_smul] at h1
  · have h1 : (1 / 2 : ℂ) • ∑ i, cprod U (-1) (1 ⊗ₜ[ℝ] h (e i)) (1 ⊗ₜ[ℝ] h (e i)) =
        1 ⊗ₜ[ℝ] WeightFourDatum.omega e h := by
      simp only [cprod_tmul, one_mul]
      rw [← TensorProduct.tmul_sum, WeightFourDatum.omega, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]
      norm_num
    change cprod U 0 ((1 / 2 : ℂ) • ∑ i, cprod U (-1) (1 ⊗ₜ[ℝ] h (e i)) (1 ⊗ₜ[ℝ] h (e i))) u =
      cprod U (-2) u (1 ⊗ₜ[ℝ] WeightFourDatum.VertexAlgebra.vac)
    rw [h1]
    induction u using TensorProduct.inductionOn with
    | tmul z x =>
      rw [cprod_tmul, cprod_tmul, one_mul, mul_one, H.omega_zero e]; rfl
    | add s t hs ht => rw [map_add, map_add, LinearMap.add_apply, hs, ht]

/-! ### Remark 3.2 without the relation (13) -/

/-- For one free boson `h`, `x = ∂h` and `y = h(-1) h` have weight two for `ω = ½ h(-1) h`, and
`x_(0) y + y_(0) x` is not `∂(x_(1) y)`. -/
lemma skew_fails {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] {h : Unit → U}
    (H : IsFreeBosons h) (hv : (vac : U) ≠ 0) (ω x y : U)
    (hω : ω = (1 / 2 : ℂ) • prod (-1) (h ()) (h ())) (hx : x = transl (h ()))
    (hy : y = prod (-1) (h ()) (h ())) :
    prod 1 ω x = (2 : ℂ) • x ∧ prod 1 ω y = (2 : ℂ) • y ∧
      prod 0 x y + prod 0 y x ≠ transl (prod 1 x y) := by
  let M : Matrix Unit Unit ℂ := 1
  have hM : M.IsSymm := Matrix.transpose_one
  have hp : y = pair h (-1) M := by simp [pair, M, hy]
  have hωp : ω = (1 / 2 : ℂ) • pair h (-1) M := by rw [hω, ← hp, hy]
  have hl := fun n hn => H.lower_pair n hn () hM
  rw [← hp] at hl
  have h1 : prod 1 (h ()) y = (2 : ℂ) • h () := by
    rw [hl 1 zero_le_one, ite_eq_left rfl]; simp [M]
  have h0 : prod 0 (h ()) y = 0 := by rw [hl 0 le_rfl, ite_eq_right (by norm_num)]
  have h2 : ∀ n, 2 ≤ n → prod n (h ()) y = 0 := fun n hn => by
    rw [hl n (by omega), ite_eq_right (by omega)]
  have hh := fun n hn => H.pair_h n hn () hM
  -- the weight of `x`
  have ex : prod 1 ω x = (2 : ℂ) • x := by
    have h3 := transl_prod_right 1 y (h ())
    have h4 : prod 1 y (h ()) = (2 : ℂ) • h () := by
      rw [hp, hh 1 zero_le_one]; simp [M, prod_vac]
    have h5 : prod 0 y (h ()) = (2 : ℂ) • transl (h ()) := by
      rw [hp, hh 0 le_rfl]; simp [M, transl_apply]
    rw [h4, transl_prod, sub_self, h5, one_smul, map_smul] at h3
    rw [hω, ← hy, hx, map_smul, LinearMap.smul_apply]
    linear_combination (norm := module) (-1 / 2 : ℂ) • h3
  have ey : prod 1 ω y = (2 : ℂ) • y := by
    rw [hωp, map_smul, LinearMap.smul_apply, hp, H.pair_one_pair hM]
    simp only [M, one_mul]
    rw [pair_add]
    module
  refine ⟨ex, ey, fun he => hv ?_⟩
  have e1 : ∀ n, prod n x y = -(n • prod (n - 1) (h ()) y) := fun n => by rw [hx, transl_prod]
  have x2 : prod 2 x y = (-4 : ℂ) • h () := by
    rw [e1, show (2 : ℤ) - 1 = 1 by norm_num, h1, ← Int.cast_smul_eq_zsmul ℂ]; push_cast; module
  have x3 : ∀ n, 3 ≤ n → prod n x y = 0 := fun n hn => by
    rw [e1, h2 _ (by omega), smul_zero, neg_zero]
  have hs := skew_zero x y fun n hn => x3 n (by omega)
  rw [he, x2, x3 3 le_rfl] at hs
  have h3 : transl (transl (h ())) = 0 := by
    have h4 : (2 : ℂ) • transl (transl (h ())) = 0 := by
      simp only [map_smul, map_zero] at hs
      linear_combination (norm := module) -hs
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  -- `h_(3) ∂²h = 6`
  have c1 : prod 2 (h ()) (transl (h ())) = (2 : ℂ) • vac := by
    have h4 := transl_prod_right 2 (h ()) (h ())
    rw [H.prod_of_two_le 2 _ _ le_rfl, map_zero, transl_prod, show (2 : ℤ) - 1 = 1 by norm_num,
      H.prod_one, ite_eq_left rfl, ← Int.cast_smul_eq_zsmul ℂ] at h4
    push_cast at h4
    linear_combination (norm := module) -h4
  have c2 : prod 3 (h ()) (transl (h ())) = 0 := by
    have h4 := transl_prod_right 3 (h ()) (h ())
    rwa [H.prod_of_two_le 3 _ _ (by norm_num), map_zero, transl_prod,
      show (3 : ℤ) - 1 = 2 by norm_num, H.prod_of_two_le 2 _ _ le_rfl, smul_zero, neg_zero,
      zero_add, eq_comm] at h4
  have h5 := transl_prod_right 3 (h ()) (transl (h ()))
  rw [c2, map_zero, h3, map_zero, add_zero, transl_prod, show (3 : ℤ) - 1 = 2 by norm_num, c1,
    ← Int.cast_smul_eq_zsmul ℂ, smul_smul, eq_comm, neg_eq_zero] at h5
  exact (smul_eq_zero.1 h5).resolve_left (by norm_num)

/-- Remark 3.2 uses `x_(0) y + y_(0) x = ∂(x_(1) y)` for the fields `X_a` of weight two. Without a
condition on the products `x_(2) y` and `x_(3) y` this is false: there are a vertex algebra over
`ℂ`, a vector `ω` with `ω_(0) = ∂`, and two vectors `x` and `y` of weight two for `ω_(1)` for which
it does not hold. In the paper's setting it holds by (12) and (13), see `skew_X`. -/
theorem skew_counterexample : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (_ : VertexAlgebra U) (ω x y : U), (∀ u, prod 0 ω u = transl u) ∧
      prod 1 ω x = (2 : ℂ) • x ∧ prod 1 ω y = (2 : ℂ) • y ∧
        prod 0 x y + prod 0 y x ≠ transl (prod 1 x y) := by
  obtain ⟨U, _, _, _, h, H, hv, h0⟩ := exists_freeBosons Unit
  exact ⟨U, _, _, _, (1 / 2 : ℂ) • ∑ i, prod (-1) (h i) (h i), _, _, h0,
    skew_fails H hv _ _ _ (by simp) rfl rfl⟩

end

end AlbertCarrier
