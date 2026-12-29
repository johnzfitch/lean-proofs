/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 5.1, Proposition 5.2 and Proposition 5.6 for every Euclidean Jordan algebra.

`J` is a Euclidean Jordan algebra in the sense of the library `GibbsChart`, with the trace form as
its inner product. For `q, K` in the cone `Ω` the operator `A(q, K) = P(q^{1/2}) P(K^{1/2})` is
`P(S^{1/2}) 𝒰(q, K)` with `S = P(q^{1/2}) K` and an automorphism `𝒰(q, K)`. `GibbsChart` has the
automorphism (`Ut`). This file adds that the two factors are unique, the splitting of `S` into
scale and shape, the associator identities and the two symmetries of `𝒰`.

The uniqueness is a statement on operators of a Euclidean space: a symmetric positive definite
operator is the only positive operator with its square. The identities of Proposition 5.2 follow
from the equivariance of the section `x ↦ P(x^{1/2})` and from the fact that an expression
`P(p^{1/2}) φ` with an automorphism `φ` determines `p` and `φ`.
-/
import GibbsChart.Transporter
import GibbsChart.Jacobian
import Mathlib.Analysis.InnerProductSpace.Positive

namespace AlbertPairChannels

open GibbsChart
open LinearMap (adjoint)
open scoped InnerProductSpace

/-! ### Uniqueness of the polar decomposition -/

section generic

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A positive operator with the same square as a symmetric positive definite operator is equal
to it. -/
lemma eq_of_sq_eq_of_isPositive {A B : W →ₗ[ℝ] W} (hA : A.IsSymmetric)
    (pA : ∀ v, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (hB : B.IsPositive) (h : A ∘ₗ A = B ∘ₗ B) : A = B := by
  have hD : (A - B).IsSymmetric := hA.sub hB.isSymmetric
  refine sub_eq_zero.1 ((hD.eigenvectorBasis rfl).toBasis.ext fun i => ?_)
  rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply]
  set v := hD.eigenvectorBasis rfl i
  set m := hD.eigenvalues rfl i
  have h1 : (A - B) v = m • v := hD.apply_eigenvectorBasis rfl i
  have hv : v ≠ 0 := (hD.eigenvectorBasis rfl).orthonormal.ne_zero i
  have h2 : A ((A - B) v) + (A - B) (B v) = 0 := by
    have h3 := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply] at h3
    simp only [LinearMap.sub_apply, map_sub, h3]
    abel
  have h3 : m * (⟪A v, v⟫_ℝ + ⟪B v, v⟫_ℝ) = 0 := by
    have h4 := congrArg (fun z => ⟪z, v⟫_ℝ) h2
    simp only [inner_add_left, inner_zero_left] at h4
    rw [hD (B v) v, h1, map_smul, real_inner_smul_left, real_inner_smul_right] at h4
    linarith
  have h4 : m = 0 :=
    (mul_eq_zero.1 h3).resolve_right (by linarith [pA v hv, hB.inner_nonneg_left v])
  rw [h1, h4, zero_smul]

/-- The left polar decomposition with a positive definite factor is unique: if `A U = B Q` with
`A` symmetric and positive definite, `B` positive and `U`, `Q` orthogonal, then `B = A` and
`Q = U`. -/
lemma polar_unique_of_isPositive {A B U Q : W →ₗ[ℝ] W} (hA : A.IsSymmetric)
    (pA : ∀ v, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (hB : B.IsPositive)
    (hU : ∀ y z, ⟪U y, U z⟫_ℝ = ⟪y, z⟫_ℝ) (hQ : ∀ y z, ⟪Q y, Q z⟫_ℝ = ⟪y, z⟫_ℝ)
    (h : A ∘ₗ U = B ∘ₗ Q) : B = A ∧ Q = U := by
  have key : ∀ {T : W →ₗ[ℝ] W}, (∀ y z, ⟪T y, T z⟫_ℝ = ⟪y, z⟫_ℝ) → T ∘ₗ adjoint T = 1 := by
    intro T hT
    refine mul_eq_one_comm.1 (LinearMap.ext fun y => ext_inner_right ℝ fun z => ?_)
    change ⟪adjoint T (T y), z⟫_ℝ = ⟪y, z⟫_ℝ
    rw [LinearMap.adjoint_inner_left, hT]
  have hAs : adjoint A = A := ((LinearMap.eq_adjoint_iff A A).2 hA).symm
  have h1 : A ∘ₗ A = B ∘ₗ B := by
    have h2 := congrArg (fun T : W →ₗ[ℝ] W => T ∘ₗ adjoint T) h
    simp only [LinearMap.adjoint_comp, hB.adjoint_eq, hAs] at h2
    calc A ∘ₗ A = A ∘ₗ (U ∘ₗ adjoint U) ∘ₗ A := by rw [key hU]; rfl
      _ = B ∘ₗ (Q ∘ₗ adjoint Q) ∘ₗ B := by simpa only [LinearMap.comp_assoc] using h2
      _ = B ∘ₗ B := by rw [key hQ]; rfl
  have h2 := eq_of_sq_eq_of_isPositive hA pA hB h1
  refine ⟨h2.symm, LinearMap.ext fun y => sub_eq_zero.1 ?_⟩
  rw [← h2] at h
  have h3 : A (Q y - U y) = 0 := by
    rw [map_sub, sub_eq_zero]; exact (LinearMap.congr_fun h y).symm
  by_contra hne
  have h4 := pA _ hne
  rw [h3, inner_zero_left] at h4
  exact lt_irrefl _ h4

end generic

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J]

/-! ### The section and the compact factor -/

/-- The operation `x ⋆ y = 𝔰(x) y = P(x^{1/2}) y` on the cone `Ω`, with the canonical section
`𝔰(x) = P(x^{1/2})`. The element `S` of Theorem 5.1 is `q ⋆ K`. This is the action of the
section `secG x` of `GibbsChart`, and the element is the score `score J x y` of `GibbsChart`. -/
noncomputable def coneStar (x y : ocone J) : ocone J := coneAct (secG x) y

@[simp] lemma coneStar_coe (x y : ocone J) : (coneStar x y : J) = P (jsqrt x.1) y.1 := rfl

/-- `𝔰(x) 𝔰(y) = 𝔰(x ⋆ y) 𝒰(x, y)`, applied to a vector. -/
lemma sec_sec (x y : ocone J) (w : J) :
    P (jsqrt x.1) (P (jsqrt y.1) w) = P (jsqrt (coneStar x y).1) ((Ut x y).1 w) := by
  rw [Ut_apply, transporter_apply]
  exact (P_jsqrt_jisqrt_apply (coneStar x y).2 _).symm

/-- The equivariance `φ 𝔰(z) = 𝔰(φ z) φ` of the section. -/
lemma sec_map (g : JAut J) (z : ocone J) (w : J) :
    g.1 (P (jsqrt z.1) w) = P (jsqrt (g.act z).1) (g.1 w) := by
  rw [g.map_P, g.map_jsqrt]; rfl

lemma P_jsqrt_injective (x : ocone J) : Function.Injective (P (jsqrt x.1)) := fun v w h => by
  have := congrArg (P (jisqrt x.1)) h
  rwa [P_jisqrt_jsqrt_apply x.2, P_jisqrt_jsqrt_apply x.2] at this

/-- An expression `𝔰(x) 𝔰(y) = 𝔰(p) φ` with `p` in `Ω` and an automorphism `φ` determines
`p = x ⋆ y` and `φ = 𝒰(x, y)`. -/
lemma Ut_unique (x y p : ocone J) (φ : JAut J)
    (h : ∀ w, P (jsqrt x.1) (P (jsqrt y.1) w) = P (jsqrt p.1) (φ.1 w)) :
    p = coneStar x y ∧ φ = Ut x y := by
  have h1 : p = coneStar x y := by
    refine Subtype.ext ?_
    have := h e
    rw [φ.map_e, P_jsqrt_e (ocone_subset p.2), P_jsqrt_e (ocone_subset y.2)] at this
    exact this.symm
  refine ⟨h1, Subtype.ext (LinearEquiv.ext fun w => P_jsqrt_injective p ?_)⟩
  rw [← h, h1, sec_sec]

/-- **Theorem 5.1**, for every Euclidean Jordan algebra `J`. For `q, K` in the cone `Ω` and
`S = P(q^{1/2}) K`, the operator `A(q, K) = P(q^{1/2}) P(K^{1/2})` is the product of
`P(S^{1/2})`, which is self-adjoint and positive definite, and of
`𝒰(q, K) = P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})`, which is an automorphism of `J` and orthogonal.
This is the only expression of `A(q, K)` as a product of a positive self-adjoint operator and an
orthogonal one. -/
theorem polar_eja (q K : ocone J) :
    P (jsqrt q.1) ∘ₗ P (jsqrt K.1) =
      P (jsqrt (coneStar q K).1) ∘ₗ (Ut q K).1.toLinearMap ∧
    (P (jsqrt (coneStar q K).1)).IsPositive ∧
    (∀ v, v ≠ 0 → 0 < ⟪P (jsqrt (coneStar q K).1) v, v⟫_ℝ) ∧
    (∀ y, (Ut q K).1 y = P (jisqrt (coneStar q K).1) (P (jsqrt q.1) (P (jsqrt K.1) y))) ∧
    (∀ y z, ⟪(Ut q K).1 y, (Ut q K).1 z⟫_ℝ = ⟪y, z⟫_ℝ) ∧
    ∀ B W : J →ₗ[ℝ] J, B.IsPositive → (∀ y z, ⟪W y, W z⟫_ℝ = ⟪y, z⟫_ℝ) →
      P (jsqrt q.1) ∘ₗ P (jsqrt K.1) = B ∘ₗ W →
      B = P (jsqrt (coneStar q K).1) ∧ W = (Ut q K).1.toLinearMap := by
  have h1 : P (jsqrt q.1) ∘ₗ P (jsqrt K.1) =
      P (jsqrt (coneStar q K).1) ∘ₗ (Ut q K).1.toLinearMap := LinearMap.ext fun w => sec_sec q K w
  have hp : ∀ v, v ≠ 0 → 0 < ⟪P (jsqrt (coneStar q K).1) v, v⟫_ℝ := fun v hv =>
    inner_P_pos (jsqrt_mem_ocone (coneStar q K).2) hv
  refine ⟨h1, ⟨P_symmetric _, fun v => ?_⟩, hp, fun y => rfl, (Ut q K).inner_map_map,
    fun B W hB hW h => ?_⟩
  · by_cases hv : v = 0
    · rw [hv, inner_zero_right]; simp
    · exact (hp v hv).le
  · exact polar_unique_of_isPositive (P_symmetric _) hp hB (Ut q K).inner_map_map hW
      (h1.symm.trans h)

/-! ### Scale and shape -/

/-- The Jordan determinant is homogeneous of degree `r`, the rank. -/
lemma jdet_smul (t : ℝ) (x : J) : jdet (t • x) = t ^ rank J * jdet x := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank x
  rw [← F.diag_smul, jdet_diag, jdet_diag]
  simp [Finset.prod_mul_distrib]

/-- The Jordan determinant is positive on the cone `Ω`. -/
lemma jdet_pos {x : J} (hx : x ∈ ocone J) : 0 < jdet x := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank x
  rw [jdet_diag]
  exact Finset.prod_pos fun i _ => F.diag_mem_ocone.1 hx i

/-- The scale `δ(q, K) = (1/r) log det S` of Theorem 5.1, with `S = P(q^{1/2}) K`, the Jordan
determinant `det` and the rank `r` of `J`. -/
noncomputable def scaleLog (q K : ocone J) : ℝ := Real.log (jdet (coneStar q K).1) / rank J

/-- The shape `S̃ = e^{-δ} S` of Theorem 5.1. -/
noncomputable def shape (q K : ocone J) : J := Real.exp (-scaleLog q K) • (coneStar q K).1

/-- **Theorem 5.1**, the splitting into scale, shape and rotation, for every Euclidean Jordan
algebra: with `δ = (1/r) log det S` and `S̃ = e^{-δ} S` one has `det S̃ = 1` and
`A(q, K) = e^δ P(S̃^{1/2}) 𝒰(q, K)`. -/
theorem scale_shape_rotation_eja (q K : ocone J) :
    jdet (shape q K) = 1 ∧
    P (jsqrt q.1) ∘ₗ P (jsqrt K.1) =
      Real.exp (scaleLog q K) • (P (jsqrt (shape q K)) ∘ₗ (Ut q K).1.toLinearMap) := by
  have hS := (coneStar q K).2
  constructor
  · rw [shape, jdet_smul, ← Real.exp_nat_mul]
    by_cases hr : rank J = 0
    · have h1 : jdet (coneStar q K).1 = 1 := by
        rw [jdet, Multiset.card_eq_zero.1 ((card_spec _).trans hr), Multiset.prod_zero]
      rw [hr, h1]; simp
    · have h : (rank J : ℝ) * -scaleLog q K = -Real.log (jdet (coneStar q K).1) := by
        rw [scaleLog]; field_simp
      rw [h, Real.exp_neg, Real.exp_log (jdet_pos hS), inv_mul_cancel₀ (jdet_pos hS).ne']
  · have h1 : P (jsqrt (shape q K)) =
        Real.exp (-scaleLog q K) • P (jsqrt (coneStar q K).1) := by
      rw [shape, jsqrt_smul (Real.exp_pos _).le, P_smul, Real.sq_sqrt (Real.exp_pos _).le]
    rw [h1, LinearMap.smul_comp, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
    exact (polar_eja q K).1

/-! ### The associator -/

/-- **Proposition 5.2**, for every Euclidean Jordan algebra: `𝔰(x) 𝔰(y) = 𝔰(x ⋆ y) 𝒰(x, y)`,
`x ⋆ (y ⋆ z) = (x ⋆ y) ⋆ (𝒰(x, y) z)` and
`𝒰(x, y ⋆ z) 𝒰(y, z) = 𝒰(x ⋆ y, 𝒰(x, y) z) 𝒰(x, y)`, for `x, y, z` in the cone `Ω`. -/
theorem associator_eja (x y z : ocone J) :
    P (jsqrt x.1) ∘ₗ P (jsqrt y.1) =
      P (jsqrt (coneStar x y).1) ∘ₗ (Ut x y).1.toLinearMap ∧
    coneStar x (coneStar y z) = coneStar (coneStar x y) ((Ut x y).act z) ∧
    Ut x (coneStar y z) * Ut y z = Ut (coneStar x y) ((Ut x y).act z) * Ut x y := by
  have h3 : coneStar x (coneStar y z) = coneStar (coneStar x y) ((Ut x y).act z) :=
    Subtype.ext (sec_sec x y z.1)
  refine ⟨LinearMap.ext fun w => sec_sec x y w, h3, Subtype.ext (LinearEquiv.ext fun w => ?_)⟩
  have h1 : P (jsqrt x.1) (P (jsqrt y.1) (P (jsqrt z.1) w)) =
      P (jsqrt (coneStar x (coneStar y z)).1) ((Ut x (coneStar y z)).1 ((Ut y z).1 w)) := by
    rw [sec_sec y z, sec_sec x (coneStar y z)]
  have h2 : P (jsqrt x.1) (P (jsqrt y.1) (P (jsqrt z.1) w)) =
      P (jsqrt (coneStar (coneStar x y) ((Ut x y).act z)).1)
        ((Ut (coneStar x y) ((Ut x y).act z)).1 ((Ut x y).1 w)) := by
    rw [sec_sec x y, sec_map, sec_sec (coneStar x y)]
  rw [h1, h3] at h2
  exact P_jsqrt_injective _ h2

/-! ### The inverse and the symmetries -/

/-- The inverse `x⁻¹` in the Jordan algebra, by the spectral calculus: for `x = ∑ λ_i c_i` it is
`∑ λ_i⁻¹ c_i`. It is the inverse of `x` if no `λ_i` is zero. -/
noncomputable def jinv (x : J) : J := jfun (fun t => t⁻¹) x

omit [TraceForm J] in
lemma jinv_diag {ι : Type*} [Fintype ι] (F : Frame J ι) (a : ι → ℝ) :
    jinv (F.diag a) = F.diag fun i => (a i)⁻¹ := jfun_diag F a _

lemma jinv_mem_ocone {x : J} (hx : x ∈ ocone J) : jinv x ∈ ocone J := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jinv_diag, F.diag_mem_ocone]
  exact fun i => inv_pos.2 (F.diag_mem_ocone.1 hx i)

/-- On the cone `jinv x` is the inverse of `x` in the Jordan algebra: `x ∘ x⁻¹ = e` and
`x² ∘ x⁻¹ = x`. Also `P(x⁻¹) = P(x)⁻¹`. -/
theorem jinv_spec {x : J} (hx : x ∈ ocone J) :
    x ∘ⱼ jinv x = e ∧ (x ∘ⱼ x) ∘ⱼ jinv x = x ∧ P (jinv x) ∘ₗ P x = LinearMap.id := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  have ha : ∀ i, a i ≠ 0 := fun i => (F.diag_mem_ocone.1 hx i).ne'
  rw [jinv_diag, F.diag_mul, F.diag_mul, F.diag_mul, P_diag_mul, ← P_e, ← F.diag_one]
  refine ⟨?_, ?_, ?_⟩
  · congr 1; funext i; exact mul_inv_cancel₀ (ha i)
  · congr 1; funext i; simp [ha i]
  · congr 2; funext i; exact inv_mul_cancel₀ (ha i)

omit [TraceForm J] in
/-- `(x⁻¹)^{1/2} = x^{-1/2}`. -/
lemma jsqrt_jinv (x : J) : jsqrt (jinv x) = jisqrt x := by
  rw [jsqrt, jinv, jfun_comp, jisqrt]
  congr 1; funext t; exact Real.sqrt_inv t

/-- The inverse as a map of the cone `Ω` to itself. -/
noncomputable def coneInv (x : ocone J) : ocone J := ⟨jinv x.1, jinv_mem_ocone x.2⟩

/-- **Proposition 5.6**, for every Euclidean Jordan algebra: `𝒰(K, q) = 𝒰(q, K)⁻¹` and
`𝒰(q⁻¹, K⁻¹) = 𝒰(q, K)` for `q, K` in the cone `Ω`. -/
theorem symmetries_eja (q K : ocone J) :
    Ut K q = (Ut q K)⁻¹ ∧ Ut (coneInv q) (coneInv K) = Ut q K := by
  -- the adjoint of `𝔰(q) 𝔰(K) = 𝔰(S) 𝒰`
  have key : ∀ z, P (jsqrt K.1) (P (jsqrt q.1) z) =
      (Ut q K)⁻¹.1 (P (jsqrt (coneStar q K).1) z) := fun z => by
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_P, inner_P, sec_sec, ← inner_P, real_inner_comm, JAut.inner_map_left,
      real_inner_comm]
  constructor
  · refine ((Ut_unique K q ((Ut q K)⁻¹.act (coneStar q K)) (Ut q K)⁻¹ fun z => ?_).2).symm
    rw [key, sec_map]
  · refine ((Ut_unique (coneInv q) (coneInv K) (coneInv (coneStar q K)) (Ut q K)
      fun z => ?_).2).symm
    change P (jsqrt (jinv q.1)) (P (jsqrt (jinv K.1)) z) =
      P (jsqrt (jinv (coneStar q K).1)) ((Ut q K).1 z)
    rw [jsqrt_jinv, jsqrt_jinv, jsqrt_jinv]
    -- both sides are inverse to the adjoint
    have h1 := key (P (jisqrt (coneStar q K).1) ((Ut q K).1 z))
    rw [P_jsqrt_jisqrt_apply (coneStar q K).2, JAut.coe_inv_apply] at h1
    have h2 := congrArg (fun v => P (jisqrt q.1) (P (jisqrt K.1) v)) h1
    simp only [P_jisqrt_jsqrt_apply K.2, P_jisqrt_jsqrt_apply q.2] at h2
    exact h2.symm

end AlbertPairChannels
