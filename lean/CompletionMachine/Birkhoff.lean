/-
"Ramanujan's Completion Machine", Theorem 18.5 (Renormalized shadow factorization), the algebraic
statement: the Birkhoff factorization of a character of a connected graded commutative Hopf algebra
with values in a commutative algebra with a Rota-Baxter projection.

The recursion for `φ₋` is solved as a fixed point. With `e = η ∘ ε` and `ψ = φ - e` the recursion
says `φ₋ = e - R ∘ (φ₋ ⋆ ψ)`. In degree `n` the right side depends only on `φ₋` in degrees `< n`, so
the iterates `e, e - R ∘ (e ⋆ ψ), …` are constant on `H^n` from the `n`-th on.

That `φ₋` is multiplicative is proved by induction on the degree. If `φ₋` is multiplicative in
smaller degrees, then `φ₊(xy) - φ₊(x)φ₊(y) = φ₋(xy) - φ₋(x)φ₋(y)` for the convolution
`φ₊ = φ₋ ⋆ φ`. The left side lies in `ker R` and the right side in `R(A)`, so both are zero.
Uniqueness is proved in the same way. For the first statement the paper refers to Connes and
Kreimer.

Everything holds over a commutative ring `K`; the paper has `K = ℂ`. The last paragraph of
Theorem 18.5, on decorated wall data, has a Hopf algebra as a hypothesis that is not constructed in
the paper. `WallFactorization.lean` proves it under this hypothesis.
-/
import CompletionMachine.RotaBaxter
import Mathlib.Tactic.LinearCombination

namespace CompletionMachine

open TensorProduct Coalgebra WithConv

variable {K H A : Type*} [CommRing K] [CommRing H] [HopfAlgebra K H] [CommRing A] [Algebra K A]

/-- The convolution `f ⋆ g = m ∘ (f ⊗ g) ∘ Δ` of linear maps `H → A`. -/
noncomputable def conv (f g : H →ₗ[K] A) : H →ₗ[K] A := (toConv f * toConv g).ofConv

/-- `(f ⋆ g)(x) = ∑ f(x₁) g(x₂)` for `Δ(x) = ∑ x₁ ⊗ x₂`. -/
lemma conv_apply (f g : H →ₗ[K] A) (x : H) :
    conv f g x = LinearMap.mul' K A (TensorProduct.map f g (comul (R := K) x)) := rfl

lemma mul'_map_tmul (f g : H →ₗ[K] A) (x y : H) :
    LinearMap.mul' K A (TensorProduct.map f g (x ⊗ₜ[K] y)) = f x * g y := by simp

/-- The unit `e = η ∘ ε` of the convolution product. -/
noncomputable def convUnit (K H A : Type*) [CommRing K] [CommRing H] [HopfAlgebra K H] [CommRing A]
    [Algebra K A] : H →ₗ[K] A := Algebra.linearMap K A ∘ₗ counit

lemma convUnit_apply (x : H) : convUnit K H A x = algebraMap K A (counit x) := rfl

lemma conv_convUnit (f : H →ₗ[K] A) : conv f (convUnit K H A) = f := by
  rw [conv]
  exact congrArg WithConv.ofConv (mul_one (toConv f))

lemma conv_sub (f g h : H →ₗ[K] A) : conv f (g - h) = conv f g - conv f h := by
  exact congrArg WithConv.ofConv (mul_sub (toConv f) (toConv g) (toConv h))

section Graded

variable {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜] (h𝒜 : IsConnectedGraded 𝒜)

lemma one_mem_zero : (1 : H) ∈ 𝒜 0 := SetLike.GradedOne.one_mem

omit [GradedAlgebra 𝒜] in
include h𝒜 in
lemma apply_of_mem_zero {x : H} (hx : x ∈ 𝒜 0) :
    ∃ c : K, x = c • 1 := by
  rw [h𝒜.zero_eq] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨c, rfl⟩

variable (𝒜) in
/-- Two linear maps on `H` are equal if they agree on homogeneous elements. -/
lemma ext_homogeneous {f g : H →ₗ[K] A} (h : ∀ n, ∀ x ∈ 𝒜 n, f x = g x) : f = g := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, map_zero]
  | homogeneous x => exact h _ _ x.2
  | add x y hx hy => rw [map_add, map_add, hx, hy]

include h𝒜 in
/-- If `ψ(1) = 0`, then `(f ⋆ ψ)(x)` for `x` of degree `n` depends only on `f` in degrees `< n`. -/
lemma conv_congr {n : ℕ} {x : H} (hx : x ∈ 𝒜 n) {f f' ψ : H →ₗ[K] A} (hψ : ψ 1 = 0)
    (h : ∀ l < n, ∀ y ∈ 𝒜 l, f y = f' y) : conv f ψ x = conv f' ψ x := by
  obtain ⟨r, d, a, b, hd, ha, hb, hΔ⟩ := h𝒜.exists_comul hx
  simp only [conv_apply, hΔ, map_add, map_sum, mul'_map_tmul, hψ, mul_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h _ (hd i).1 _ (ha i)]

/-! ### The recursion for `φ₋` -/

variable (R : A →ₗ[K] A) (φ : H →ₐ[K] A)

/-- The iterates of `f ↦ e - R ∘ (f ⋆ (φ - e))`, starting with `e`. -/
noncomputable def birkhoffIter : ℕ → (H →ₗ[K] A)
  | 0 => convUnit K H A
  | n + 1 => convUnit K H A - R ∘ₗ conv (birkhoffIter n) (φ.toLinearMap - convUnit K H A)

lemma sub_convUnit_one : (φ.toLinearMap - convUnit K H A) 1 = 0 := by
  rw [LinearMap.sub_apply, convUnit_apply, Bialgebra.counit_one, AlgHom.toLinearMap_apply,
    map_one, map_one, sub_self]

include h𝒜 in
lemma birkhoffIter_succ (n : ℕ) : ∀ m ≤ n, ∀ x ∈ 𝒜 m,
    birkhoffIter R φ (n + 1) x = birkhoffIter R φ n x := by
  induction n with
  | zero =>
    intro m hm x hx
    obtain rfl : m = 0 := by omega
    have h1 : conv (birkhoffIter R φ 0) (φ.toLinearMap - convUnit K H A) x =
        conv 0 (φ.toLinearMap - convUnit K H A) x :=
      conv_congr h𝒜 hx (sub_convUnit_one φ) fun l hl => absurd hl (Nat.not_lt_zero l)
    change convUnit K H A x - R (conv (birkhoffIter R φ 0) _ x) = convUnit K H A x
    rw [h1, conv_apply, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero, map_zero,
      sub_zero]
  | succ n ih =>
    intro m hm x hx
    have h1 : conv (birkhoffIter R φ (n + 1)) (φ.toLinearMap - convUnit K H A) x =
        conv (birkhoffIter R φ n) (φ.toLinearMap - convUnit K H A) x :=
      conv_congr h𝒜 hx (sub_convUnit_one φ) fun l hl y hy => ih l (by omega) y hy
    change convUnit K H A x - R (conv (birkhoffIter R φ (n + 1)) _ x) = _
    rw [h1]
    rfl

include h𝒜 in
lemma birkhoffIter_eq {m n : ℕ} (h : m ≤ n) {x : H} (hx : x ∈ 𝒜 m) :
    birkhoffIter R φ n x = birkhoffIter R φ m x := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [birkhoffIter_succ h𝒜 R φ n m hn x hx, ih]

variable (𝒜) in
/-- The linear map `φ₋`: on `H^n` it is the `n`-th iterate. -/
noncomputable def minusLin : H →ₗ[K] A :=
  DirectSum.toModule K ℕ A (fun n => birkhoffIter R φ n ∘ₗ (𝒜 n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

lemma minusLin_apply {n : ℕ} {x : H} (hx : x ∈ 𝒜 n) :
    minusLin 𝒜 R φ x = birkhoffIter R φ n x := by
  rw [minusLin, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem 𝒜 hx]
  exact DirectSum.toModule_lof (φ := fun n => birkhoffIter R φ n ∘ₗ (𝒜 n).subtype) K n ⟨x, hx⟩

include h𝒜 in
/-- The recursion for `φ₋` in the form `φ₋ = e - R ∘ (φ₋ ⋆ (φ - e))`. -/
lemma minusLin_fix : minusLin 𝒜 R φ = convUnit K H A -
    R ∘ₗ conv (minusLin 𝒜 R φ) (φ.toLinearMap - convUnit K H A) := by
  refine ext_homogeneous 𝒜 fun n x hx => ?_
  rw [minusLin_apply R φ hx, ← birkhoffIter_succ h𝒜 R φ n n le_rfl x hx, birkhoffIter,
    LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  congr 2
  refine conv_congr h𝒜 hx (sub_convUnit_one φ) fun l hl y hy => ?_
  rw [minusLin_apply R φ hy, birkhoffIter_eq h𝒜 R φ hl.le hy]

end Graded

/-! ### Factorizations -/

/-- The conditions of the factorization for linear maps `f` (in place of `φ₋`) and
`g = f ⋆ φ` (in place of `φ₊`): `f(1) = 1`, `f(ker ε) ⊆ R(A)` and `g(ker ε) ⊆ ker R`. -/
structure IsFactor (R : A →ₗ[K] A) (φ : H →ₐ[K] A) (f : H →ₗ[K] A) : Prop where
  one : f 1 = 1
  range : ∀ x, counit (R := K) x = 0 → f x ∈ LinearMap.range R
  ker : ∀ x, counit (R := K) x = 0 → conv f φ.toLinearMap x ∈ LinearMap.ker R

section Graded

variable {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜] (h𝒜 : IsConnectedGraded 𝒜)
  {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R) {φ : H →ₐ[K] A}

include h𝒜 hR in
lemma minusLin_isFactor : IsFactor R φ (minusLin 𝒜 R φ) := by
  have key : ∀ x, minusLin 𝒜 R φ x = convUnit K H A x -
      R (conv (minusLin 𝒜 R φ) φ.toLinearMap x - minusLin 𝒜 R φ x) := by
    intro x
    have h1 := LinearMap.congr_fun (minusLin_fix h𝒜 R φ) x
    rw [LinearMap.sub_apply, LinearMap.comp_apply, conv_sub, conv_convUnit] at h1
    exact h1
  have hker : ∀ x, counit (R := K) x = 0 → minusLin 𝒜 R φ x =
      -R (conv (minusLin 𝒜 R φ) φ.toLinearMap x - minusLin 𝒜 R φ x) := by
    intro x hx
    rw [← zero_sub, ← map_zero (algebraMap K A), ← hx]
    exact key x
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := LinearMap.congr_fun (minusLin_fix h𝒜 R φ) 1
    have h2 : conv (minusLin 𝒜 R φ) (φ.toLinearMap - convUnit K H A) 1 = 0 := by
      rw [conv_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def, mul'_map_tmul,
        sub_convUnit_one, mul_zero]
    rw [LinearMap.sub_apply, LinearMap.comp_apply, h2, map_zero, sub_zero, convUnit_apply,
      Bialgebra.counit_one, (algebraMap K A).map_one] at h1
    exact h1
  · rw [hker x hx]
    exact neg_mem ⟨_, rfl⟩
  · have h1 := hker x hx
    set p := conv (minusLin 𝒜 R φ) φ.toLinearMap x
    set m := minusLin 𝒜 R φ x
    have h2 : R m = m := hR.apply_of_mem (by rw [h1]; exact neg_mem ⟨_, rfl⟩)
    rw [LinearMap.mem_ker]
    rw [map_sub, h2] at h1
    linear_combination h1

include h𝒜 hR in
/-- A solution `f` of the conditions is determined by them. -/
lemma IsFactor.unique {f f' : H →ₗ[K] A} (hf : IsFactor R φ f) (hf' : IsFactor R φ f') :
    f = f' := by
  refine ext_homogeneous 𝒜 fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨c, rfl⟩ := apply_of_mem_zero h𝒜 hx
      rw [map_smul, map_smul, hf.one, hf'.one]
    · have hε := h𝒜.counit_eq_zero hn hx
      obtain ⟨r, d, a, b, hd, ha, hb, hΔ⟩ := h𝒜.exists_comul hx
      have h1 : conv f φ.toLinearMap x - conv f' φ.toLinearMap x = f x - f' x := by
        simp only [conv_apply, hΔ, map_add, map_sum, mul'_map_tmul, AlgHom.toLinearMap_apply,
          map_one, mul_one]
        have : ∑ i, f (a i) * φ (b i) = ∑ i, f' (a i) * φ (b i) :=
          Finset.sum_congr rfl fun i _ => by rw [ih _ (hd i).1 _ (ha i)]
        rw [this]; ring
      refine sub_eq_zero.1 (hR.eq_zero (sub_mem (hf.range x hε) (hf'.range x hε)) ?_)
      rw [← h1]
      exact sub_mem (hf.ker x hε) (hf'.ker x hε)

include h𝒜 hR in
/-- A solution `f` of the conditions is multiplicative. -/
lemma IsFactor.map_mul {f : H →ₗ[K] A} (hf : IsFactor R φ f) (x y : H) :
    f (x * y) = f x * f y := by
  have key : ∀ N m n, m + n = N → ∀ x ∈ 𝒜 m, ∀ y ∈ 𝒜 n, f (x * y) = f x * f y := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro m n hN x hx y hy
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain ⟨c, rfl⟩ := apply_of_mem_zero h𝒜 hx
        rw [smul_mul_assoc, one_mul, map_smul, map_smul, hf.one, smul_mul_assoc, one_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨c, rfl⟩ := apply_of_mem_zero h𝒜 hy
        rw [mul_smul_comm, mul_one, map_smul, map_smul, hf.one, mul_smul_comm, mul_one]
      have hεx := h𝒜.counit_eq_zero hm hx
      have hεy := h𝒜.counit_eq_zero hn hy
      have hεxy : counit (R := K) (x * y) = 0 := by rw [Bialgebra.counit_mul, hεx, zero_mul]
      obtain ⟨r, d, a, b, hd, ha, hb, hΔ⟩ := h𝒜.exists_comul hx
      obtain ⟨r', d', a', b', hd', ha', hb', hΔ'⟩ := h𝒜.exists_comul hy
      have hx1 : conv f φ.toLinearMap x = f x + ∑ i, f (a i) * φ (b i) := by
        simp only [conv_apply, hΔ, map_add, map_sum, mul'_map_tmul, AlgHom.toLinearMap_apply,
          map_one, mul_one]
      have hy1 : conv f φ.toLinearMap y = f y + ∑ j, f (a' j) * φ (b' j) := by
        simp only [conv_apply, hΔ', map_add, map_sum, mul'_map_tmul, AlgHom.toLinearMap_apply,
          map_one, mul_one]
      have hxy : conv f φ.toLinearMap (x * y) - conv f φ.toLinearMap x * conv f φ.toLinearMap y =
          f (x * y) - f x * f y := by
        have e1 : ∀ j, f (x * a' j) = f x * f (a' j) := fun j =>
          ih (m + (d' j).1) (by have := (hd' j).1; omega) _ _ rfl _ hx _ (ha' j)
        have e2 : ∀ i, f (a i * y) = f (a i) * f y := fun i =>
          ih ((d i).1 + n) (by have := (hd i).1; omega) _ _ rfl _ (ha i) _ hy
        have e3 : ∀ i j, f (a i * a' j) = f (a i) * f (a' j) := fun i j =>
          ih ((d i).1 + (d' j).1) (by have := (hd i).1; have := (hd' j).1; omega) _ _ rfl _ (ha i) _
            (ha' j)
        rw [hx1, hy1, conv_apply, Bialgebra.comul_mul, hΔ, hΔ']
        simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
          Algebra.TensorProduct.tmul_mul_tmul, map_add, map_sum, mul'_map_tmul,
          AlgHom.toLinearMap_apply, mul_one, one_mul, _root_.map_mul, map_one, e1, e2, e3]
        have s1 : ∑ i, f (a i) * f y * φ (b i) = ∑ i, f (a i) * φ (b i) * f y :=
          Finset.sum_congr rfl fun i _ => by ring
        have s2 : ∀ j, f x * f (a' j) * φ (b' j) + ∑ i, f (a i) * f (a' j) * (φ (b i) * φ (b' j)) =
            f x * (f (a' j) * φ (b' j)) + ∑ i, f (a i) * φ (b i) * (f (a' j) * φ (b' j)) :=
          fun j => congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ => by ring)
        rw [s1, Finset.sum_congr rfl fun j _ => s2 j]
        ring
      refine sub_eq_zero.1 (hR.eq_zero (sub_mem (hf.range _ hεxy)
        (hR.mul_mem_range (hf.range x hεx) (hf.range y hεy))) ?_)
      rw [← hxy]
      exact sub_mem (hf.ker _ hεxy) (hR.mul_mem_ker (hf.ker x hεx) (hf.ker y hεy))
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous y => exact key _ _ _ rfl _ x.2 _ y.2
    | add y y' h1 h2 => rw [mul_add, map_add, h1, h2, map_add, mul_add]
  | add x x' h1 h2 => rw [add_mul, map_add, h1, h2, map_add, add_mul]

/-! ### Theorem 18.5 -/

include h𝒜 hR in
/-- **Theorem 18.5**, existence for the character `φ`: the character `φ₋`. -/
noncomputable def birkhoffMinus (φ : H →ₐ[K] A) : H →ₐ[K] A :=
  AlgHom.ofLinearMap (minusLin 𝒜 R φ) (minusLin_isFactor h𝒜 hR).one
    ((minusLin_isFactor h𝒜 hR).map_mul h𝒜 hR)

/-- The character `φ₊ = φ₋ ⋆ φ`. -/
noncomputable def birkhoffPlus (φ : H →ₐ[K] A) : H →ₐ[K] A :=
  (toConv (birkhoffMinus h𝒜 hR φ) * toConv φ).ofConv

end Graded

/-- The inverse of a character for the convolution product: `a⁻¹ = a ∘ S` with the antipode `S`. -/
noncomputable def charInv (a : H →ₐ[K] A) : H →ₐ[K] A :=
  a.comp (HopfAlgebra.antipodeAlgHom K H)

/-- `a⁻¹ ⋆ a = 1` and `a ⋆ a⁻¹ = 1`, where `1 = η ∘ ε`. -/
theorem charInv_mul (a : H →ₐ[K] A) :
    toConv (charInv a) * toConv a = 1 ∧ toConv a * toConv (charInv a) = 1 := by
  constructor
  · have h := AlgHom.comp_convMul_distrib a (toConv (HopfAlgebra.antipodeAlgHom K H))
      (toConv (AlgHom.id K H))
    rw [AlgHom.antipode_id_cancel] at h
    refine WithConv.ext (h.symm.trans ?_)
    ext x
    simp [AlgHom.convOne_def]
  · have h := AlgHom.comp_convMul_distrib a (toConv (AlgHom.id K H))
      (toConv (HopfAlgebra.antipodeAlgHom K H))
    rw [AlgHom.id_antipode_cancel] at h
    refine WithConv.ext (h.symm.trans ?_)
    ext x
    simp [AlgHom.convOne_def]

/-- `φ = a⁻¹ ⋆ b` exactly when `a ⋆ φ = b`. -/
lemma eq_charInv_mul_iff {φ a b : H →ₐ[K] A} :
    toConv φ = toConv (charInv a) * toConv b ↔ toConv a * toConv φ = toConv b := by
  constructor
  · intro h
    rw [h, ← mul_assoc, (charInv_mul a).2, one_mul]
  · intro h
    rw [← h, ← mul_assoc, (charInv_mul a).1, one_mul]

lemma conv_toLinearMap (a φ : H →ₐ[K] A) :
    conv a.toLinearMap φ.toLinearMap = (toConv a * toConv φ).ofConv.toLinearMap :=
  (congrArg WithConv.ofConv (AlgHom.toLinearMap_convMul (toConv a) (toConv φ))).symm

/-- The conditions on the pair `(φ₋, φ₊)` in **Theorem 18.5**: `φ = φ₋⁻¹ ⋆ φ₊`,
`φ₋(ker ε) ⊆ R(A)` and `φ₊(ker ε) ⊆ ker R`. -/
structure IsBirkhoff (R : A →ₗ[K] A) (φ : H →ₐ[K] A) (p : (H →ₐ[K] A) × (H →ₐ[K] A)) : Prop where
  factor : toConv φ = toConv (charInv p.1) * toConv p.2
  minus_mem : ∀ x, counit (R := K) x = 0 → p.1 x ∈ LinearMap.range R
  plus_mem : ∀ x, counit (R := K) x = 0 → p.2 x ∈ LinearMap.ker R

lemma IsBirkhoff.isFactor {R : A →ₗ[K] A} {φ : H →ₐ[K] A} {p : (H →ₐ[K] A) × (H →ₐ[K] A)}
    (h : IsBirkhoff R φ p) : IsFactor R φ p.1.toLinearMap where
  one := map_one p.1
  range := h.minus_mem
  ker x hx := by
    rw [conv_toLinearMap, eq_charInv_mul_iff.1 h.factor]
    exact h.plus_mem x hx

section Main

variable {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜] (h𝒜 : IsConnectedGraded 𝒜)
  {R : A →ₗ[K] A} (hR : IsRotaBaxterProj R)

/-- **Theorem 18.5**, existence: `(φ₋, φ₊)` is a factorization of `φ` with the required
properties. -/
theorem birkhoff_exists (φ : H →ₐ[K] A) :
    IsBirkhoff R φ (birkhoffMinus h𝒜 hR φ, birkhoffPlus h𝒜 hR φ) := by
  refine ⟨eq_charInv_mul_iff.2 rfl, (minusLin_isFactor h𝒜 hR).range, fun x hx => ?_⟩
  have h := (minusLin_isFactor h𝒜 hR (φ := φ)).ker x hx
  have h1 : conv (minusLin 𝒜 R φ) φ.toLinearMap = (birkhoffPlus h𝒜 hR φ).toLinearMap :=
    conv_toLinearMap (birkhoffMinus h𝒜 hR φ) φ
  rwa [h1] at h

include h𝒜 hR in
/-- **Theorem 18.5** (Renormalized shadow factorization), first statement. Let `H` be a connected
graded commutative Hopf algebra, `A` a commutative algebra, and `R : A → A` a linear idempotent map
with the Rota-Baxter identity. Every character `φ : H → A` has exactly one factorization
`φ = φ₋⁻¹ ⋆ φ₊` into characters with `φ₋(ker ε) ⊆ R(A)` and `φ₊(ker ε) ⊆ ker R`. -/
theorem birkhoff_factorization (φ : H →ₐ[K] A) :
    ∃! p : (H →ₐ[K] A) × (H →ₐ[K] A), IsBirkhoff R φ p := by
  refine ⟨_, birkhoff_exists h𝒜 hR φ, fun p hp => ?_⟩
  have h1 : p.1 = birkhoffMinus h𝒜 hR φ :=
    AlgHom.toLinearMap_injective (hp.isFactor.unique h𝒜 hR (birkhoff_exists h𝒜 hR φ).isFactor)
  have h2 : toConv p.2 = toConv (birkhoffPlus h𝒜 hR φ) := by
    rw [← eq_charInv_mul_iff.1 hp.factor, h1]; rfl
  exact Prod.ext h1 (toConv_injective h2)

omit [GradedAlgebra 𝒜] in
include hR in
/-- **Theorem 18.5**, the recursion. Let `(φ₋, φ₊)` be the factorization of `φ`. For `X ∈ ker ε`
with `Δ(X) = X ⊗ 1 + 1 ⊗ X + ∑ X' ⊗ X''`,
`φ₋(X) = -R(φ(X) + ∑ φ₋(X') φ(X''))` and `φ₊(X) = (1 - R)(φ(X) + ∑ φ₋(X') φ(X''))`. By
`IsConnectedGraded.exists_reduced` every homogeneous `X` of positive degree has such a form of
`Δ(X)`, with `X'` and `X''` of smaller degrees. -/
theorem birkhoff_recursion {φ : H →ₐ[K] A} {p : (H →ₐ[K] A) × (H →ₐ[K] A)} (hp : IsBirkhoff R φ p)
    {r : ℕ} {X : H} {X' X'' : Fin r → H} (hX : counit (R := K) X = 0)
    (hΔ : comul (R := K) X = X ⊗ₜ[K] 1 + 1 ⊗ₜ[K] X + ∑ i, X' i ⊗ₜ[K] X'' i) :
    p.1 X = -R (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) ∧
      p.2 X = (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) - R (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) := by
  have h1 : p.2 X = p.1 X + (φ X + ∑ i, p.1 (X' i) * φ (X'' i)) := by
    have h2 : p.2 X = conv p.1.toLinearMap φ.toLinearMap X := by
      rw [conv_toLinearMap, eq_charInv_mul_iff.1 hp.factor]; rfl
    rw [h2, conv_apply, hΔ]
    simp only [map_add, map_sum, mul'_map_tmul, AlgHom.toLinearMap_apply, map_one, mul_one,
      one_mul, add_assoc]
  have h2 : R (p.1 X) = p.1 X := hR.apply_of_mem (hp.minus_mem X hX)
  have h3 : R (p.2 X) = 0 := hp.plus_mem X hX
  set w := φ X + ∑ i, p.1 (X' i) * φ (X'' i)
  have h4 : R (p.2 X) = p.1 X + R w := by rw [h1, map_add, h2]
  constructor
  · linear_combination h3 - h4
  · linear_combination h1 + h3 - h4

end Main

end CompletionMachine
