/-
Section 6.9 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": the two
off-structure channels, Proposition 6.20 and Construction 6.21.

`A_R(Π_R θ, ·)` is the operator of the tensor `Π_R θ` under `V ⊗ V ≅ End(V)`. So the exchange of
the two factors of `θ` is the adjoint, and the trace is the inner product with the invariant
tensor, which is orthogonal to the summands `273` and `324`.

An operator of `V`, extended by the identity on `ℝ e`, fixes `e`; if it belongs to `Str₊(J)` it is
an automorphism. A positive definite self-adjoint orthogonal operator is the identity, which
settles the symmetric channel. For the skew channel, a logarithm of an automorphism that is close to
`0` is a derivation; the derivations are the summand `52`, and `52` meets `273` in `0`. The pairs
`(u, v)` for which the exponential is an automorphism are the common zeros of analytic functions
that do not vanish identically, so their complement is open and dense.
-/
import AlbertEdgeTransport.PairTransport
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Analytic.Uniqueness

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Exponentials of operators -/

section exponentials

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']

/-- The exponential series respects maps that intertwine two operators. -/
lemma exp_intertwine {A : H →L[ℝ] H} {C : H' →L[ℝ] H'} (T : H →L[ℝ] H')
    (h : ∀ x, T (A x) = C (T x)) (x : H) : T (exp A x) = exp C (T x) := by
  have h1 := (T.comp (ContinuousLinearMap.apply ℝ H x)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have h2 := (ContinuousLinearMap.apply ℝ H' (T x)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) C)
  change HasSum _ (T (exp A x)) at h1
  change HasSum _ (exp C (T x)) at h2
  refine h1.unique ?_
  convert h2 using 1
  funext n
  have h3 : ∀ n : ℕ, T ((A ^ n) x) = (C ^ n) (T x) := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, h, ih]; rfl
  change T ((((n.factorial : ℝ)⁻¹) • A ^ n) x) = (((n.factorial : ℝ)⁻¹) • C ^ n) (T x)
  rw [_root_.smul_apply, _root_.smul_apply, map_smul, h3]

lemma exp_eigen' {A : H →L[ℝ] H} {y : H} {c : ℝ} (h : A y = c • y) :
    exp A y = Real.exp c • y := by
  have h1 := exp_intertwine (A := c • ContinuousLinearMap.id ℝ ℝ) (C := A)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight y) (fun r => by
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul, h,
        _root_.smul_apply, smul_eq_mul, smul_smul, mul_comm]) 1
  have h2 : exp (c • ContinuousLinearMap.id ℝ ℝ) = Real.exp c • ContinuousLinearMap.id ℝ ℝ := by
    have h3 := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := ℝ →L[ℝ] ℝ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] at h3
    exact h3.symm
  rw [h2] at h1
  simpa using h1.symm

lemma exp_split (A : H →L[ℝ] H) : exp A = exp ((1 / 2 : ℝ) • A) * exp ((1 / 2 : ℝ) • A) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul, add_halves, one_smul]

lemma star_exp_clm (Z : H →L[ℝ] H) : star (exp Z) = exp (star Z) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  exact NormedSpace.star_exp Z

lemma star_inner' (A : H →L[ℝ] H) (x y : H) : ⟪star A x, y⟫ = ⟪x, A y⟫ :=
  ContinuousLinearMap.adjoint_inner_left A y x

lemma det_adjoint' (A : Module.End ℝ H) : LinearMap.det (adjoint A) = LinearMap.det A := by
  have b := stdOrthonormalBasis ℝ H
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose,
    LinearMap.det_toMatrix, star_trivial]

/-- The exponential of a skew-adjoint operator is a rotation: it preserves the inner product and
its determinant is `1`. -/
theorem exp_skew {K : H →L[ℝ] H} (hK : star K = -K) :
    (∀ x y, ⟪exp K x, exp K y⟫ = ⟪x, y⟫) ∧ LinearMap.det (exp K).toLinearMap = 1 := by
  have h1 : ∀ {K : H →L[ℝ] H}, star K = -K → ∀ x y, ⟪exp K x, exp K y⟫ = ⟪x, y⟫ := by
    intro K hK x y
    rw [← star_inner', star_exp_clm, hK]
    have h2 : exp (-K) * exp K = 1 := (expU K).4
    have h3 := DFunLike.congr_fun h2 x
    change exp (-K) (exp K x) = x at h3
    rw [h3]
  refine ⟨h1 hK, ?_⟩
  have h2 : star ((1 / 2 : ℝ) • K) = -((1 / 2 : ℝ) • K) := by
    rw [star_smul, star_trivial, hK, smul_neg]
  set U := exp ((1 / 2 : ℝ) • K) with hU
  have h3 : adjoint U.toLinearMap * U.toLinearMap = 1 := by
    refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [Module.End.mul_apply, LinearMap.adjoint_inner_left]
    exact h1 h2 x y
  have h4 := congrArg LinearMap.det h3
  rw [map_mul, map_one, det_adjoint'] at h4
  have h5 : (exp K).toLinearMap = U.toLinearMap * U.toLinearMap := by rw [exp_split K]; rfl
  rw [h5, map_mul]
  simpa using h4

/-- The exponential of a self-adjoint operator is self-adjoint and positive definite, and its
determinant is `e^{tr A}`. -/
theorem exp_selfAdjoint {A : H →L[ℝ] H} (hA : star A = A) :
    star (exp A) = exp A ∧ (∀ x ≠ 0, 0 < ⟪exp A x, x⟫) ∧
      LinearMap.det (exp A).toLinearMap = Real.exp (LinearMap.trace ℝ H A.toLinearMap) := by
  have hs : star (exp A) = exp A := by rw [star_exp_clm, hA]
  have h2 : star ((1 / 2 : ℝ) • A) = (1 / 2 : ℝ) • A := by rw [star_smul, star_trivial, hA]
  refine ⟨hs, fun x hx => ?_, ?_⟩
  · set U := exp ((1 / 2 : ℝ) • A) with hU
    have h3 : star U = U := by rw [hU, star_exp_clm, h2]
    have h4 : ⟪exp A x, x⟫ = ⟪U x, U x⟫ := by
      rw [exp_split A, ← hU]
      change ⟪U (U x), x⟫ = _
      conv_lhs => rw [← h3]
      rw [star_inner', h3]
    rw [h4]
    refine real_inner_self_pos.2 fun h0 => hx ?_
    have h5 : exp (-((1 / 2 : ℝ) • A)) * U = 1 := (expU ((1 / 2 : ℝ) • A)).4
    have h6 := DFunLike.congr_fun h5 x
    change exp (-((1 / 2 : ℝ) • A)) (U x) = x at h6
    rw [← h6, h0, map_zero]
  · have hAs : A.toLinearMap.IsSymmetric := fun x y => by
      have h := star_inner' A x y
      rw [hA] at h; exact h
    set b := hAs.eigenvectorBasis rfl with hb
    have h3 : ∀ i, exp A (b i) = Real.exp (hAs.eigenvalues rfl i) • b i := fun i =>
      exp_eigen' (hAs.apply_eigenvectorBasis rfl i)
    have h4 : LinearMap.toMatrix b.toBasis b.toBasis (exp A).toLinearMap =
        Matrix.diagonal fun i => Real.exp (hAs.eigenvalues rfl i) := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
      change b.toBasis.repr (exp A (b j)) i = _
      rw [h3, map_smul]
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [← LinearMap.det_toMatrix b.toBasis, h4, Matrix.det_diagonal, ← Real.exp_sum]
    congr 1
    exact (hAs.trace_eq_sum_eigenvalues rfl).symm

end exponentials

/-! ### The operators of the channels -/

section channels

/-- `Ac_R(θ)`: the operator `z ↦ A_R(Π_R θ, z)` of `V`. -/
noncomputable def AO (i : Fin 5) (θ : V ⊗[ℝ] V) : Module.End ℝ V where
  toFun z := AR i (projR i θ ⊗ₜ z)
  map_add' x y := by rw [tmul_add, map_add]
  map_smul' r x := by rw [tmul_smul, map_smul]; rfl

lemma AO_apply (i : Fin 5) (θ : V ⊗[ℝ] V) (z : V) : AO i θ z = AR i (projR i θ ⊗ₜ z) := rfl

lemma Pr_Pr (i : Fin 5) (θ : V ⊗[ℝ] V) : Pr i (Pr i θ) = Pr i θ := by
  have h := LinearMap.congr_fun (Pr_mul i i) θ
  rw [ite_eq_left rfl] at h
  exact h

/-- The operator of the channel is the operator of the tensor `Π_R θ`. -/
lemma AO_eq (i : Fin 5) (θ : V ⊗[ℝ] V) : AO i θ = tensorHom V V (Pr i θ) := by
  refine LinearMap.ext fun z => ext_inner_right ℝ fun w => ?_
  rw [AO_apply, inner_AR, coe_projR, inner_tensorHom, ← Pr_symm, Pr_Pr]

lemma AO_eq_zero {i : Fin 5} {θ : V ⊗[ℝ] V} : AO i θ = 0 ↔ Pr i θ = 0 := by
  rw [AO_eq, map_eq_zero_iff _ (tensorHom V V).injective]

lemma AO_add (i : Fin 5) (θ η : V ⊗[ℝ] V) : AO i (θ + η) = AO i θ + AO i η := by
  rw [AO_eq, map_add, map_add, ← AO_eq, ← AO_eq]

lemma AO_smul (i : Fin 5) (r : ℝ) (θ : V ⊗[ℝ] V) : AO i (r • θ) = r • AO i θ := by
  rw [AO_eq, map_smul, map_smul, ← AO_eq]

lemma Pr_swap (i : Fin 5) (u v : V) :
    Pr i (v ⊗ₜ u) = (![1, 1, -1, -1, 1] i : ℝ) • Pr i (u ⊗ₜ v) := by
  have c : ∀ θ, Pr i (swapT θ) = swapT (Pr i θ) := fun θ => by
    have h : Pr i * swapT = swapT * Pr i := by
      have h1 : swapT * PiSym = PiSym * swapT := by
        rw [PiSym, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul]
      have h2 : swapT * PiAlt = PiAlt * swapT := by
        rw [PiAlt, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul]
      fin_cases i
      · exact s1'.trans s1.symm
      · exact s2'.trans s2.symm
      · exact s3'.trans s3.symm
      · change Pi273 * swapT = swapT * Pi273
        rw [Pi273, sub_mul, mul_sub, h2, s3, s3']
      · change Pi324 * swapT = swapT * Pi324
        rw [Pi324, sub_mul, sub_mul, mul_sub, mul_sub, h1, s1, s1', s2, s2']
    exact LinearMap.congr_fun h θ
  rw [← swapT_tmul, c, swapT_Pr]

/-- `log_J` followed by the projection to the traceless part. -/
noncomputable def lg (q : J) : V := pi0 (logJ q)

/-- The skew off-structure field `K₂₇₃(q, k) = Ac₂₇₃(Π₂₇₃(u ⊗ v))`, `u = Π_V log q`,
`v = Π_V log k`. -/
noncomputable def K273 (q k : J) : Module.End ℝ V := AO 3 (lg q ⊗ₜ lg k)

/-- The symmetric off-structure field `S₃₂₄(q, k) = Ac₃₂₄(Π₃₂₄(u ⊗ v))`. -/
noncomputable def S324 (q k : J) : Module.End ℝ V := AO 4 (lg q ⊗ₜ lg k)

lemma trace_AO {i : Fin 5} (hi : i ≠ 0) (θ : V ⊗[ℝ] V) : LinearMap.trace ℝ V (AO i θ) = 0 := by
  have h : Pr 0 delta = delta := by
    change Pi1 delta = delta
    rw [Pi1_apply, inner_delta_delta, one_smul]
  have h1 := LinearMap.congr_fun (Pr_mul i 0) delta
  rw [ite_eq_right hi] at h1
  change Pr i (Pr 0 delta) = 0 at h1
  rw [AO_eq, trace_tensorHom, ← Pr_symm, ← h, h1, inner_zero_left, mul_zero]

lemma AO_adjoint (i : Fin 5) (θ : V ⊗[ℝ] V) :
    adjoint (AO i θ) = (![1, 1, -1, -1, 1] i : ℝ) • AO i θ := by
  rw [AO_eq, ← tensorHom_swap, swapT_Pr, map_smul]

/-- The operators of `V` as bounded operators. -/
noncomputable def toV : Module.End ℝ V →ₐ[ℝ] (V →L[ℝ] V) :=
  (Module.End.toContinuousLinearMap (𝕜 := ℝ) (E := V)).toAlgHom

@[simp] lemma toV_apply (A : Module.End ℝ V) (x : V) : toV A x = A x := rfl

lemma star_toV (A : Module.End ℝ V) : star (toV A) = toV (adjoint A) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [star_inner', toV_apply, toV_apply, LinearMap.adjoint_inner_left]

/-- **Proposition 6.20**, the algebraic part: `K₂₇₃` is odd and `S₃₂₄` is even under the exchange,
both have trace zero, `K₂₇₃* = -K₂₇₃` and `S₃₂₄* = S₃₂₄`. So `exp(γ K₂₇₃)` preserves the inner
product and has determinant one, and `exp(γ S₃₂₄)` is self-adjoint, positive definite and has
determinant one, for every gate `γ`. -/
theorem parity_off (q k : J) :
    (K273 k q = -K273 q k ∧ S324 k q = S324 q k) ∧
    (LinearMap.trace ℝ V (K273 q k) = 0 ∧ LinearMap.trace ℝ V (S324 q k) = 0) ∧
    (adjoint (K273 q k) = -K273 q k ∧ adjoint (S324 q k) = S324 q k) ∧
    ∀ γ : ℝ, ((∀ x y, ⟪exp (γ • toV (K273 q k)) x, exp (γ • toV (K273 q k)) y⟫ = ⟪x, y⟫) ∧
        LinearMap.det (exp (γ • toV (K273 q k))).toLinearMap = 1) ∧
      star (exp (γ • toV (S324 q k))) = exp (γ • toV (S324 q k)) ∧
      (∀ x ≠ 0, 0 < ⟪exp (γ • toV (S324 q k)) x, x⟫) ∧
      LinearMap.det (exp (γ • toV (S324 q k))).toLinearMap = 1 := by
  have a1 : adjoint (K273 q k) = -K273 q k := (AO_adjoint 3 _).trans (neg_one_smul ℝ _)
  have a2 : adjoint (S324 q k) = S324 q k := (AO_adjoint 4 _).trans (one_smul ℝ _)
  have t2 : LinearMap.trace ℝ V (S324 q k) = 0 := trace_AO (by decide) _
  refine ⟨⟨?_, ?_⟩, ⟨trace_AO (by decide) _, t2⟩, ⟨a1, a2⟩, fun γ => ⟨exp_skew ?_, ?_⟩⟩
  · rw [K273, K273, AO_eq, Pr_swap, map_smul, ← AO_eq]; exact neg_one_smul ℝ _
  · rw [S324, S324, AO_eq, Pr_swap, map_smul, ← AO_eq]; exact one_smul ℝ _
  · rw [star_smul, star_trivial, star_toV, a1, map_neg, smul_neg]
  · obtain ⟨h1, h2, h3⟩ := exp_selfAdjoint (A := γ • toV (S324 q k)) (by
      rw [star_smul, star_trivial, star_toV, a2])
    refine ⟨h1, h2, h3.trans ?_⟩
    have h4 : (γ • toV (S324 q k)).toLinearMap = γ • S324 q k := rfl
    rw [h4, map_smul, t2, smul_zero, Real.exp_zero]

end channels

end AlbertEdgeTransport
