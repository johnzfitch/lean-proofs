/-
"Softmax Beyond the Simplex", Section 9.8: the Peirce projectors (Proposition 9.23), the positive
kernels from transported Peirce projections (Theorem 9.24) and the cross-channel Gram kernel
(Proposition 9.25).

The Hilbert-Schmidt inner product on `End(J)` is `tr(A* B)`. For the proofs an operator is replaced
by the tuple `(A b_i)_i` of its values on an orthonormal basis, whose Euclidean inner product is
`tr(A* B)`. The second variation is `sphere_curvature` of `Orbit.lean` for the curve `U(t) Π
U(t)⁻¹`. Parts (a), (b), (c) and (e) of Theorem 9.24 are proved for every orthogonal projection `Π`.
-/
import GibbsChart.Contrast
import GibbsChart.Representation
import Mathlib.Analysis.InnerProductSpace.Trace

namespace GibbsChart

open scoped InnerProductSpace Topology ContDiff
open Finset Module Filter

/-! ### The Hilbert-Schmidt inner product -/

section HS
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [FiniteDimensional ℝ J]

/-- The operator trace. -/
noncomputable def opTr (A : J →L[ℝ] J) : ℝ := LinearMap.trace ℝ J A.toLinearMap

/-- The square of the Hilbert-Schmidt norm, `tr(A* A)`. -/
noncomputable def hsNormSq (A : J →L[ℝ] J) : ℝ :=
  LinearMap.trace ℝ J (LinearMap.adjoint A.toLinearMap ∘ₗ A.toLinearMap)

variable (J) in
/-- The values of an operator on an orthonormal basis. -/
noncomputable def hsVec : (J →L[ℝ] J) →L[ℝ] PiLp 2 fun _ : Fin (finrank ℝ J) => J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => WithLp.toLp 2 fun i => A (stdOrthonormalBasis ℝ J i)
      map_add' := fun A B => by ext i; simp
      map_smul' := fun t A => by ext i; simp }

lemma hsVec_apply (A : J →L[ℝ] J) (i : Fin (finrank ℝ J)) :
    hsVec J A i = A (stdOrthonormalBasis ℝ J i) := rfl

lemma trace_adjoint_comp (A B : J →L[ℝ] J) :
    LinearMap.trace ℝ J (LinearMap.adjoint A.toLinearMap ∘ₗ B.toLinearMap) =
      ⟪hsVec J A, hsVec J B⟫_ℝ := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ J), PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]; rfl

lemma hsNormSq_eq (A : J →L[ℝ] J) : hsNormSq A = ‖hsVec J A‖ ^ 2 := by
  rw [hsNormSq, trace_adjoint_comp, real_inner_self_eq_norm_sq]

lemma hsNormSq_nonneg (A : J →L[ℝ] J) : 0 ≤ hsNormSq A := by rw [hsNormSq_eq]; positivity

lemma hsVec_injective : Function.Injective (hsVec J) := fun A B h => by
  ext x
  exact LinearMap.congr_fun ((stdOrthonormalBasis ℝ J).toBasis.ext (f₁ := A.toLinearMap)
    (f₂ := B.toLinearMap) fun i => by
      rw [OrthonormalBasis.coe_toBasis]
      exact congrArg (fun v : PiLp 2 fun _ : Fin (finrank ℝ J) => J => v i) h) x

lemma hsNormSq_eq_zero {A : J →L[ℝ] J} : hsNormSq A = 0 ↔ A = 0 := by
  rw [hsNormSq_eq, sq_eq_zero_iff, norm_eq_zero, map_eq_zero_iff _ hsVec_injective]

/-- For a symmetric operator `A`, `tr(A B)` is the Hilbert-Schmidt inner product. -/
lemma opTr_mul {A : J →L[ℝ] J} (hA : A.toLinearMap.IsSymmetric) (B : J →L[ℝ] J) :
    opTr (A * B) = ⟪hsVec J A, hsVec J B⟫_ℝ := by
  have h : LinearMap.adjoint A.toLinearMap = A.toLinearMap :=
    LinearMap.IsSymmetric.adjoint_eq hA
  rw [← trace_adjoint_comp, h]; rfl

omit [FiniteDimensional ℝ J] in
lemma opTr_mul_comm (A B : J →L[ℝ] J) : opTr (A * B) = opTr (B * A) :=
  LinearMap.trace_mul_comm ℝ A.toLinearMap B.toLinearMap

/-- An orthogonal projection: a symmetric idempotent operator. -/
structure IsOrthProj (A : J →L[ℝ] J) : Prop where
  symm : A.toLinearMap.IsSymmetric
  sq : A * A = A

lemma IsOrthProj.opTr_eq {A : J →L[ℝ] J} (hA : IsOrthProj A) : opTr A = ‖hsVec J A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← opTr_mul hA.symm, hA.sq]

/-- The trace of an orthogonal projection is the dimension of its range. -/
lemma IsOrthProj.opTr_eq_finrank {A : J →L[ℝ] J} (hA : IsOrthProj A) :
    opTr A = finrank ℝ (LinearMap.range A.toLinearMap) := by
  have h : LinearMap.IsProj (LinearMap.range A.toLinearMap) A.toLinearMap :=
    ⟨fun x => ⟨x, rfl⟩, by
      rintro _ ⟨x, rfl⟩
      exact congrArg (fun B : J →L[ℝ] J => B x) hA.sq⟩
  exact h.trace

/-- `tr(P Q) = ‖P Q‖²_HS` for orthogonal projections. -/
lemma IsOrthProj.opTr_mul_eq {A B : J →L[ℝ] J} (hA : IsOrthProj A) (hB : IsOrthProj B) :
    opTr (A * B) = hsNormSq (A * B) := by
  have h1 : LinearMap.adjoint (A * B).toLinearMap = (B * A).toLinearMap := by
    have e1 := LinearMap.IsSymmetric.adjoint_eq hA.symm
    have e2 := LinearMap.IsSymmetric.adjoint_eq hB.symm
    change LinearMap.adjoint (A.toLinearMap ∘ₗ B.toLinearMap) = B.toLinearMap ∘ₗ A.toLinearMap
    rw [LinearMap.adjoint_comp, e1, e2]
  rw [hsNormSq, h1]
  change opTr (A * B) = opTr (B * A * (A * B))
  rw [show B * A * (A * B) = B * (A * A * B) by noncomm_ring, hA.sq, opTr_mul_comm B,
    mul_assoc, hB.sq]

end HS

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J]

/-! ### Transported projections -/

omit [TraceForm J] in
/-- Conjugation by an automorphism preserves the trace. -/
lemma opTr_conj (g : JAut J) (A : J →L[ℝ] J) : opTr (conjRep g A) = opTr A := by
  have h : (conjRep g A).toLinearMap = g.1.conj A.toLinearMap := by ext x; rfl
  rw [opTr, h, LinearMap.trace_conj']; rfl

omit [TraceForm J] in
lemma conjRep_mul (g : JAut J) (A B : J →L[ℝ] J) :
    conjRep g (A * B) = conjRep g A * conjRep g B := by
  ext x
  change g.1 (A (B (g⁻¹.1 x))) = g.1 (A (g⁻¹.1 (g.1 (B (g⁻¹.1 x)))))
  rw [JAut.coe_inv_apply]

lemma IsOrthProj.conj {A : J →L[ℝ] J} (hA : IsOrthProj A) (g : JAut J) :
    IsOrthProj (conjRep g A) where
  symm x y := by
    change ⟪g.1 (A (g⁻¹.1 x)), y⟫_ℝ = ⟪x, g.1 (A (g⁻¹.1 y))⟫_ℝ
    rw [g.inner_map_left, real_inner_comm (g.1 _) x, g.inner_map_left, real_inner_comm (g⁻¹.1 x)]
    exact hA.symm _ _
  sq := by rw [← conjRep_mul, hA.sq]

/-- The transported operator `Π(q) = U(q, K) Π U(q, K)⁻¹`. -/
noncomputable def transported (A : J →L[ℝ] J) (K q : ocone J) : J →L[ℝ] J := conjRep (Ut q K) A

/-- The kernel `tr(Π(q) Π(q'))`. -/
noncomputable def projKernel (A : J →L[ℝ] J) (K q q' : ocone J) : ℝ :=
  opTr (transported A K q * transported A K q')

/-- Theorem 9.24(a): `Π(q)` is the orthogonal projection onto `U(q, K) Π(J)`, and the kernel is
positive semidefinite, `∑ a_k a_l 𝓚(q_k, q_l) = ‖∑ a_k Π(q_k)‖²_HS ≥ 0`. -/
theorem projKernel_posSemidef {A : J →L[ℝ] J} (hA : IsOrthProj A) (K : ocone J) :
    (∀ q, IsOrthProj (transported A K q)) ∧
      (∀ q, LinearMap.range (transported A K q).toLinearMap =
        (LinearMap.range A.toLinearMap).map (transporter q.1 K.1)) ∧
      ∀ {κ : Type*} [Fintype κ] (q : κ → ocone J) (a : κ → ℝ),
        ∑ k, ∑ l, a k * a l * projKernel A K (q k) (q l) =
            hsNormSq (∑ k, a k • transported A K (q k)) ∧
          0 ≤ hsNormSq (∑ k, a k • transported A K (q k)) := by
  refine ⟨fun q => hA.conj _, fun q => ?_, fun {κ} _ q a => ⟨?_, hsNormSq_nonneg _⟩⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨A ((Ut q K)⁻¹.1 y), ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨(Ut q K).1 y, ?_⟩
      change (Ut q K).1 (A ((Ut q K)⁻¹.1 ((Ut q K).1 y))) = (Ut q K).1 (A y)
      rw [JAut.coe_inv_apply]
  · rw [hsNormSq_eq, ← real_inner_self_eq_norm_sq, map_sum, _root_.sum_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun l _ => ?_
    have h1 : projKernel A K (q k) (q l) =
        ⟪hsVec J (transported A K (q k)), hsVec J (transported A K (q l))⟫_ℝ :=
      opTr_mul (hA.conj (Ut (q k) K)).symm _
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, h1, RCLike.conj_to_real, mul_assoc]

lemma norm_hsVec_transported {A : J →L[ℝ] J} (hA : IsOrthProj A) (K q : ocone J) :
    ‖hsVec J (transported A K q)‖ ^ 2 = opTr A := by
  have h := (hA.conj (Ut q K)).opTr_eq
  rw [opTr_conj] at h
  exact h.symm

/-- Theorem 9.24(b): `𝓚(q, q) = δ` and `0 ≤ 𝓚(q, q') ≤ δ` with `δ = tr Π`, and `𝓚(q, q') = δ`
exactly if `Π(q) = Π(q')`. -/
theorem projKernel_bounds {A : J →L[ℝ] J} (hA : IsOrthProj A) (K : ocone J) :
    (∀ q, projKernel A K q q = opTr A) ∧
      ∀ q q', 0 ≤ projKernel A K q q' ∧ projKernel A K q q' ≤ opTr A ∧
        (projKernel A K q q' = opTr A ↔ transported A K q = transported A K q') := by
  have h1 : ∀ q q', projKernel A K q q' =
      ⟪hsVec J (transported A K q), hsVec J (transported A K q')⟫_ℝ := fun q q' =>
    opTr_mul (hA.conj (Ut q K)).symm _
  have h2 : ∀ q, projKernel A K q q = opTr A := fun q => by
    rw [h1, real_inner_self_eq_norm_sq, norm_hsVec_transported hA]
  have h3 : ∀ q q', ‖hsVec J (transported A K q) - hsVec J (transported A K q')‖ ^ 2 =
      2 * (opTr A - projKernel A K q q') := fun q q' => by
    rw [norm_sub_sq_real, norm_hsVec_transported hA, norm_hsVec_transported hA, h1]; ring
  refine ⟨h2, fun q q' => ⟨?_, ?_, ?_⟩⟩
  · exact (hsNormSq_nonneg _).trans_eq
      ((hA.conj (Ut q K)).opTr_mul_eq (hA.conj (Ut q' K))).symm
  · have := h3 q q'
    have h4 := sq_nonneg ‖hsVec J (transported A K q) - hsVec J (transported A K q')‖
    linarith
  · constructor
    · intro h
      have := h3 q q'
      rw [h, sub_self, mul_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
      exact hsVec_injective this
    · intro h; rw [projKernel, ← h]; exact h2 q

/-- Theorem 9.24(c): along `q(t) = exp_J(t h)` the kernel `𝓚(e, q(t))` equals
`δ - t²/2 ‖[A_K(h), Π]‖²_HS + O(t³)`; the first derivative at `0` is zero, the second is
`-‖[A_K(h), Π]‖²_HS ≤ 0`, which is zero exactly if `[A_K(h), Π] = 0`. -/
theorem projKernel_variation {A : J →L[ℝ] J} (hA : IsOrthProj A) (K : ocone J) (h : J) :
    let k := fun t : ℝ => projKernel A K ⟨e, e_mem_ocone⟩ ⟨jexp (t • h), jexp_mem_ocone _⟩
    let B := Ac K.1 h * A - A * Ac K.1 h
    deriv k 0 = 0 ∧ deriv (deriv k) 0 = -hsNormSq B ∧ deriv (deriv k) 0 ≤ 0 ∧
      (deriv (deriv k) 0 = 0 ↔ B = 0) ∧
      (fun t => k t - (opTr A - t ^ 2 / 2 * hsNormSq B)) =O[𝓝 0] fun t => t ^ 3 := by
  intro k B
  obtain ⟨h1, h2⟩ := rep_curve conjRep_smooth K h
  set u : ℝ → PiLp 2 fun _ : Fin (finrank ℝ J) => J := fun t =>
    hsVec J (transported A K ⟨jexp (t • h), jexp_mem_ocone _⟩) with hu
  have h3 : ContDiffAt ℝ 2 u 0 :=
    (hsVec J).contDiff.contDiffAt.comp (0 : ℝ) (h1.clm_apply (contDiffAt_const (c := A)))
  have h4 : deriv u 0 = hsVec J B := by
    have e1 := (h1.differentiableAt (by simp)).hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) A)
    have e2 := (hsVec J).hasFDerivAt.comp_hasDerivAt (0 : ℝ) e1
    have e3 : deriv u 0 = _ := e2.deriv
    rw [e3, h2, map_zero, add_zero, dRep_conjRep]
    rfl
  have h0 : (⟨jexp ((0 : ℝ) • h), jexp_mem_ocone _⟩ : ocone J) = ⟨e, e_mem_ocone⟩ :=
    Subtype.ext (by simp)
  have h5 : k = fun t => ⟪u 0, u t⟫_ℝ := by
    funext t
    simp only [hu, h0]
    exact opTr_mul (hA.conj (Ut ⟨e, e_mem_ocone⟩ K)).symm _
  have h6 : ∀ t, ‖u t‖ ^ 2 = opTr A := fun t => norm_hsVec_transported hA K _
  have h7 := sphere_curvature h3 fun t => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h6, h6]
  rw [h6, h4, ← hsNormSq_eq, ← h5] at h7
  refine ⟨h7.1, h7.2.1, ?_, ?_, h7.2.2.congr_left fun t => by rw [congrFun h5 t]⟩
  · rw [h7.2.1]; exact neg_nonpos.2 (hsNormSq_nonneg _)
  · rw [h7.2.1, neg_eq_zero, hsNormSq_eq_zero]

/-- Theorem 9.24(e): transporting the key, the operator and both queries by a common automorphism
does not change the kernel. -/
theorem projKernel_equivariant (g : JAut J) (A : J →L[ℝ] J) (K q q' : ocone J) :
    projKernel (conjRep g A) (g.act K) (g.act q) (g.act q') = projKernel A K q q' := by
  have h1 : ∀ q, transported (conjRep g A) (g.act K) (g.act q) = conjRep g (transported A K q) :=
    fun q => by
      rw [transported, Ut_equivariant, transported, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply]
      change (conjRep (g * Ut q K * g⁻¹) * conjRep g) A = (conjRep g * conjRep (Ut q K)) A
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  rw [projKernel, h1, h1, ← conjRep_mul, opTr_conj, projKernel]

/-! ### Proposition 9.23 -/

variable {ι : Type*} [Fintype ι]

/-- The Peirce projector `Π_ij = 4 L_{c_i} L_{c_j}` as a continuous operator. -/
noncomputable def Frame.Pij (F : Frame J ι) (i j : ι) : J →L[ℝ] J := clm (F.proj i j)

omit [TraceForm J] in
@[simp] lemma Frame.Pij_apply (F : Frame J ι) (i j : ι) (x : J) : F.Pij i j x = F.proj i j x := rfl

omit [TraceForm J] in
/-- `Π_ij = 4 L_{c_i} L_{c_j}`. -/
lemma Frame.Pij_eq (F : Frame J ι) (i j : ι) :
    F.Pij i j = (4 : ℝ) • (clm (L (F.c i)) * clm (L (F.c j))) := by ext x; rfl

omit [TraceForm J] [FiniteDimensional ℝ J] in
lemma Frame.range_proj (F : Frame J ι) {i j : ι} (hij : i ≠ j) :
    LinearMap.range (F.proj i j) = F.blk i j := by
  refine le_antisymm ?_ fun v hv => ⟨v, F.proj_of_mem hv⟩
  rintro _ ⟨v, rfl⟩; exact F.proj_mem hij v

omit [TraceForm J] in
lemma Frame.isOrthProj_Pij (F : Frame J ι) {i j : ι} (hij : i ≠ j) : IsOrthProj (F.Pij i j) where
  symm x y := by
    change ⟪F.proj i j x, y⟫_ℝ = ⟪x, F.proj i j y⟫_ℝ
    rw [F.proj_apply, F.proj_apply, inner_smul_left, inner_smul_right, inner_L, inner_L,
      F.c_comm j i]
    rfl
  sq := by ext x; exact F.proj_of_mem (F.proj_mem hij x)

variable [LinearOrder ι]

/-- The total frame projector `Π_Frm = ∑_{i<j} Π_ij`. -/
noncomputable def Frame.PFrm (F : Frame J ι) : J →L[ℝ] J := ∑ p : Pair ι, F.Pij p.1.1 p.1.2

omit [TraceForm J] in
lemma Frame.PFrm_apply (F : Frame J ι) (x : J) :
    F.PFrm x = ∑ p : Pair ι, F.proj p.1.1 p.1.2 x := by
  rw [Frame.PFrm, _root_.sum_apply]; rfl

omit [TraceForm J] in
lemma Frame.Pij_mul_Pij (F : Frame J ι) {p q : Pair ι} (h : p ≠ q) :
    F.Pij p.1.1 p.1.2 * F.Pij q.1.1 q.1.2 = 0 := by
  ext x; exact F.proj_blk h (F.proj_mem q.ne x)

omit [TraceForm J] in
lemma Frame.isOrthProj_PFrm (F : Frame J ι) : IsOrthProj F.PFrm where
  symm x y := by
    change ⟪F.PFrm x, y⟫_ℝ = ⟪x, F.PFrm y⟫_ℝ
    rw [F.PFrm_apply, F.PFrm_apply, _root_.sum_inner, inner_sum]
    exact sum_congr rfl fun p _ => (F.isOrthProj_Pij p.ne).symm x y
  sq := by
    rw [Frame.PFrm, sum_mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single p (fun q _ hq => F.Pij_mul_Pij hq.symm) (by simp),
      (F.isOrthProj_Pij p.ne).sq]

omit [TraceForm J] in
lemma Frame.PFrm_offDiag (F : Frame J ι) (z : F.Blocks) : F.PFrm (F.offDiag z) = F.offDiag z := by
  rw [F.PFrm_apply, F.offDiag_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [map_sum, sum_eq_single p (fun q _ hq => F.proj_blk hq.symm (z q).2) (by simp),
    F.proj_of_mem (z p).2]

omit [TraceForm J] in
lemma Frame.range_PFrm (F : Frame J ι) :
    LinearMap.range F.PFrm.toLinearMap = LinearMap.range F.offDiag := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨fun p => ⟨F.proj p.1.1 p.1.2 x, F.proj_mem p.ne x⟩, (F.PFrm_apply x).symm⟩
  · rintro _ ⟨z, rfl⟩; exact ⟨_, F.PFrm_offDiag z⟩

/-- Proposition 9.23 (Peirce projectors): `Π_ij = 4 L_{c_i} L_{c_j}` is the orthogonal projection
onto `J_ij`, with trace `d_ij`; `Π_Frm` is the orthogonal projection onto the frame tangent
`⨁_{i<j} J_ij`, with trace `dim J - r`; and `Π_ij Π_kl = 0` for distinct index pairs. -/
theorem peirce_projectors (F : Frame J ι) :
    (∀ i j, i ≠ j → IsOrthProj (F.Pij i j) ∧
      LinearMap.range (F.Pij i j).toLinearMap = F.blk i j ∧
      opTr (F.Pij i j) = finrank ℝ (F.blk i j)) ∧
      IsOrthProj F.PFrm ∧ LinearMap.range F.PFrm.toLinearMap = LinearMap.range F.offDiag ∧
      opTr F.PFrm = finrank ℝ J - rank J ∧
      ∀ p q : Pair ι, p ≠ q → F.Pij p.1.1 p.1.2 * F.Pij q.1.1 q.1.2 = 0 := by
  have h1 : ∀ i j, i ≠ j → opTr (F.Pij i j) = finrank ℝ (F.blk i j) := fun i j hij => by
    rw [(F.isOrthProj_Pij hij).opTr_eq_finrank]
    exact congrArg (fun S : Submodule ℝ J => (finrank ℝ S : ℝ)) (F.range_proj hij)
  refine ⟨fun i j hij => ⟨F.isOrthProj_Pij hij, F.range_proj hij, h1 i j hij⟩, F.isOrthProj_PFrm,
    F.range_PFrm, ?_, fun p q h => F.Pij_mul_Pij h⟩
  have h2 : opTr F.PFrm = ∑ p : Pair ι, opTr (F.Pij p.1.1 p.1.2) := by
    simp only [opTr, Frame.PFrm]
    rw [← map_sum]; congr 1
    ext x; simp
  rw [h2, sum_congr rfl fun p _ => h1 _ _ p.ne, F.finrank_eq, ← card_eq_rank F]
  push_cast; ring

/-! ### Theorem 9.24(d) -/

/-- The operator `A_K(h)` maps the frame into the frame tangent. -/
lemma PFrm_AcBlk_c (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (h : F.Blocks) (k : ι) :
    F.PFrm (AcBlk F κ h (F.c k)) = AcBlk F κ h (F.c k) := by
  have h1 : AcBlk F κ h (F.c k) = F.offDiag fun p =>
      ((if k = p.1.1 then (1 : ℝ) else 0) - if k = p.1.2 then 1 else 0) • F.filter κ h p := by
    rw [AcBlk_c F hκ]; rfl
  rw [h1, F.PFrm_offDiag]

/-- Theorem 9.24(d): for the total projector `[A_K(h), Π_Frm] = 0` exactly if `A_K(h) = 0`, that is,
if `h_ij = 0` on all blocks with `κ_i ≠ κ_j`. For pairwise distinct `κ_i` the second variation of
`𝓚_Frm` is negative at every nonzero `h` of the frame tangent. -/
theorem total_projector_degeneracy (F : Frame J ι) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    (∀ h, AcBlk F κ h * F.PFrm - F.PFrm * AcBlk F κ h = 0 ↔ AcBlk F κ h = 0) ∧
      (∀ h, AcBlk F κ h * F.PFrm - F.PFrm * AcBlk F κ h = 0 ↔
        ∀ p : Pair ι, κ p.1.1 ≠ κ p.1.2 → h p = 0) ∧
      (Function.Injective κ → ∀ h : F.Blocks, h ≠ 0 →
        deriv (deriv fun t : ℝ => projKernel F.PFrm ⟨F.diag κ, F.diag_mem_ocone.2 hκ⟩
          ⟨e, e_mem_ocone⟩ ⟨jexp (t • F.offDiag h), jexp_mem_ocone _⟩) 0 < 0) := by
  have h1 : ∀ h, AcBlk F κ h * F.PFrm - F.PFrm * AcBlk F κ h = 0 ↔ AcBlk F κ h = 0 := fun h => by
    refine ⟨fun h1 => ?_, fun h1 => by rw [h1, zero_mul, mul_zero, sub_zero]⟩
    rw [AcBlk_eq_zero F hκ, ← filter_eq_zero F hκ, ← map_eq_zero_iff F.tangent F.tangent_injective]
    refine funext fun k => ?_
    rw [← AcBlk_c F hκ, ← PFrm_AcBlk_c F hκ]
    have h2 := congrArg (fun A : J →L[ℝ] J => A (F.c k)) h1
    have h3 : F.PFrm (F.c k) = 0 := by
      rw [F.PFrm_apply]; exact sum_eq_zero fun p _ => F.proj_c p.ne k
    change AcBlk F κ h (F.PFrm (F.c k)) - F.PFrm (AcBlk F κ h (F.c k)) = 0 at h2
    rw [h3, map_zero, zero_sub, neg_eq_zero] at h2
    exact h2
  refine ⟨h1, fun h => (h1 h).trans (AcBlk_eq_zero F hκ h), fun hi h hh => ?_⟩
  have h2 := projKernel_variation F.isOrthProj_PFrm ⟨F.diag κ, F.diag_mem_ocone.2 hκ⟩ (F.offDiag h)
  refine lt_of_le_of_ne h2.2.2.1 fun h3 => hh (AcBlk_injective F hκ hi ?_)
  rw [map_zero]
  exact (h1 h).1 (h2.2.2.2.1.1 h3)

omit [LinearOrder ι] [TraceForm J] in
/-- The Peirce projector of a transported frame is the transported Peirce projector. -/
lemma Frame.map_Pij (F : Frame J ι) (g : JAut J) (i j : ι) :
    (F.map g).Pij i j = conjRep g (F.Pij i j) := by
  ext x
  rw [conjRep_apply, Frame.Pij_apply, Frame.Pij_apply, Frame.proj_apply, Frame.proj_apply, map_smul,
    g.map_mul, g.map_mul, JAut.coe_apply_inv]
  rfl

omit [TraceForm J] in
lemma Frame.map_PFrm (F : Frame J ι) (g : JAut J) : (F.map g).PFrm = conjRep g F.PFrm := by
  rw [Frame.PFrm, Frame.PFrm, map_sum]; exact sum_congr rfl fun p _ => F.map_Pij g _ _

/-- Theorem 9.24 (positive kernels from transported Peirce projections) for the two families of the
paper, the block projectors `Π_ij` and the total projector `Π_Frm`: positivity, the values
`𝓚_ij(q, q) = d_ij` and `𝓚_Frm(q, q) = dim J - r`, and the equivariance (e) with the frame
transported along with the key and the queries. -/
theorem peirce_kernels (F : Frame J ι) (K : ocone J) :
    (∀ p : Pair ι, ∀ {N : Type*} [Fintype N] (q : N → ocone J) (a : N → ℝ),
      0 ≤ ∑ k, ∑ l, a k * a l * projKernel (F.Pij p.1.1 p.1.2) K (q k) (q l)) ∧
      (∀ {N : Type*} [Fintype N] (q : N → ocone J) (a : N → ℝ),
        0 ≤ ∑ k, ∑ l, a k * a l * projKernel F.PFrm K (q k) (q l)) ∧
      (∀ p : Pair ι, ∀ q, projKernel (F.Pij p.1.1 p.1.2) K q q = finrank ℝ (F.blk p.1.1 p.1.2)) ∧
      (∀ q, projKernel F.PFrm K q q = finrank ℝ J - rank J) ∧
      ∀ (g : JAut J) (q q' : ocone J),
        (∀ i j, projKernel ((F.map g).Pij i j) (g.act K) (g.act q) (g.act q') =
          projKernel (F.Pij i j) K q q') ∧
        projKernel (F.map g).PFrm (g.act K) (g.act q) (g.act q') = projKernel F.PFrm K q q' := by
  have h := peirce_projectors F
  refine ⟨fun p N _ q a => ?_, fun {N} _ q a => ?_, fun p q => ?_, fun q => ?_, fun g q q' =>
    ⟨fun i j => ?_, ?_⟩⟩
  · rw [((projKernel_posSemidef (F.isOrthProj_Pij p.ne) K).2.2 q a).1]; exact hsNormSq_nonneg _
  · rw [((projKernel_posSemidef F.isOrthProj_PFrm K).2.2 q a).1]; exact hsNormSq_nonneg _
  · rw [(projKernel_bounds (F.isOrthProj_Pij p.ne) K).1, (h.1 _ _ p.ne).2.2]
  · rw [(projKernel_bounds F.isOrthProj_PFrm K).1, h.2.2.2.1]
  · rw [F.map_Pij, projKernel_equivariant]
  · rw [F.map_PFrm, projKernel_equivariant]

/-! ### Proposition 9.25 -/

/-- The entry `tr(Π_ij(q) Π_kl(q'))` of the cross-channel kernel. -/
noncomputable def crossEntry (F : Frame J ι) (K q q' : ocone J) (i j k l : ι) : ℝ :=
  opTr (transported (F.Pij i j) K q * transported (F.Pij k l) K q')

/-- The matrix-valued kernel `𝐊(q, q')_{αβ} = tr(Π_α(q) Π_β(q'))`, indexed by the edges `i < j`. -/
noncomputable def crossKernel (F : Frame J ι) (K q q' : ocone J) : Matrix (Pair ι) (Pair ι) ℝ :=
  Matrix.of fun α β => crossEntry F K q q' α.1.1 α.1.2 β.1.1 β.1.2

/-- The feature map `Φ(q) v = ∑ v_α Π_α(q)`. -/
noncomputable def feature (F : Frame J ι) (K q : ocone J) (v : Pair ι → ℝ) : J →L[ℝ] J :=
  ∑ α, v α • transported (F.Pij α.1.1 α.1.2) K q

/-- Proposition 9.25(a): `𝐊(q, q') = Φ(q)* Φ(q')`, that is `⟨v, 𝐊(q, q') w⟩ = ⟨Φ(q) v, Φ(q') w⟩_HS`,
and `𝐊` is a positive semidefinite operator-valued kernel. -/
theorem crossKernel_gram (F : Frame J ι) (K : ocone J) :
    (∀ q q' (v w : Pair ι → ℝ), dotProduct v ((crossKernel F K q q').mulVec w) =
      LinearMap.trace ℝ J (LinearMap.adjoint (feature F K q v).toLinearMap ∘ₗ
        (feature F K q' w).toLinearMap)) ∧
      ∀ {N : Type*} [Fintype N] (q : N → ocone J) (v : N → Pair ι → ℝ),
        ∑ k, ∑ l, dotProduct (v k) ((crossKernel F K (q k) (q l)).mulVec (v l)) =
          hsNormSq (∑ k, feature F K (q k) (v k)) ∧
        0 ≤ hsNormSq (∑ k, feature F K (q k) (v k)) := by
  have h1 : ∀ q q' (v w : Pair ι → ℝ), dotProduct v ((crossKernel F K q q').mulVec w) =
      ⟪hsVec J (feature F K q v), hsVec J (feature F K q' w)⟫_ℝ := fun q q' v w => by
    simp only [feature, map_sum, map_smul, _root_.sum_inner, dotProduct, Matrix.mulVec]
    refine sum_congr rfl fun α _ => ?_
    rw [inner_smul_left, inner_sum, RCLike.conj_to_real]
    congr 1
    refine sum_congr rfl fun β _ => ?_
    rw [inner_smul_right, mul_comm]
    congr 1
    exact opTr_mul ((F.isOrthProj_Pij α.ne).conj (Ut q K)).symm _
  refine ⟨fun q q' v w => by rw [h1, trace_adjoint_comp], fun {N} _ q v => ⟨?_, hsNormSq_nonneg _⟩⟩
  rw [hsNormSq_eq, ← real_inner_self_eq_norm_sq, map_sum, _root_.sum_inner]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_sum]
  exact sum_congr rfl fun l _ => h1 _ _ _ _

/-- Proposition 9.25(b): `𝐊(q, q) = diag(d_α)`. -/
theorem crossKernel_diag (F : Frame J ι) (K q : ocone J) :
    crossKernel F K q q =
      Matrix.diagonal fun α : Pair ι => (finrank ℝ (F.blk α.1.1 α.1.2) : ℝ) := by
  ext α β
  change opTr (transported _ K q * transported _ K q) = _
  rw [transported, transported, ← conjRep_mul, opTr_conj]
  by_cases h : α = β
  · subst h
    rw [(F.isOrthProj_Pij α.ne).sq, Matrix.diagonal_apply_eq,
      ((peirce_projectors F).1 _ _ α.ne).2.2]
  · rw [F.Pij_mul_Pij h, Matrix.diagonal_apply_ne _ h]; exact map_zero _

/-- Proposition 9.25(c): `𝓚_α = 𝐊_αα`, and `𝓚_Frm` is the sum of all entries of `𝐊`. -/
theorem crossKernel_sum (F : Frame J ι) (K q q' : ocone J) :
    (∀ α : Pair ι, projKernel (F.Pij α.1.1 α.1.2) K q q' = crossKernel F K q q' α α) ∧
      projKernel F.PFrm K q q' = ∑ α, ∑ β, crossKernel F K q q' α β ∧
      (crossKernel F K q q').trace = ∑ α : Pair ι, projKernel (F.Pij α.1.1 α.1.2) K q q' := by
  refine ⟨fun α => rfl, ?_, rfl⟩
  have h1 : ∀ q, transported F.PFrm K q = ∑ α : Pair ι, transported (F.Pij α.1.1 α.1.2) K q :=
    fun q => by simp only [transported, Frame.PFrm, map_sum]
  rw [projKernel, h1, h1, sum_mul_sum]
  simp only [opTr]
  have h2 : ∀ {N : Type _} (s : Finset N) (A : N → J →L[ℝ] J),
      LinearMap.trace ℝ J (∑ i ∈ s, A i).toLinearMap =
        ∑ i ∈ s, LinearMap.trace ℝ J (A i).toLinearMap := fun s A => by
    rw [← map_sum]; congr 1; ext x; simp
  rw [h2]
  exact sum_congr rfl fun α _ => h2 _ _

/-- Proposition 9.25(d): if the automorphism `g` permutes the frame, `g c_i = c_{σ i}`, then
transporting the key and the queries by `g` permutes the block labels of `𝐊` by `σ`. The labels are
pairs `(i, j)`, `i ≠ j`, and `Π_ij = Π_ji`. The total kernel is unchanged. -/
theorem crossKernel_permute (F : Frame J ι) (g : JAut J) (σ : Equiv.Perm ι)
    (hg : ∀ i, g.1 (F.c i) = F.c (σ i)) (K q q' : ocone J) :
    (∀ i j k l, crossEntry F (g.act K) (g.act q) (g.act q') (σ i) (σ j) (σ k) (σ l) =
      crossEntry F K q q' i j k l) ∧
      projKernel F.PFrm (g.act K) (g.act q) (g.act q') = projKernel F.PFrm K q q' := by
  have h1 : ∀ i j, F.Pij (σ i) (σ j) = conjRep g (F.Pij i j) := fun i j => by
    rw [← F.map_Pij]; ext x
    simp only [Frame.Pij_apply, Frame.proj_apply, Frame.map_c, hg]
  have h2 : ∀ A : J →L[ℝ] J, ∀ q,
      transported (conjRep g A) (g.act K) (g.act q) = conjRep g (transported A K q) := fun A q => by
    rw [transported, Ut_equivariant, transported]
    change (conjRep (g * Ut q K * g⁻¹) * conjRep g) A = (conjRep g * conjRep (Ut q K)) A
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  have h3 : F.PFrm = conjRep g F.PFrm := by
    refine ContinuousLinearMap.ext fun x => ?_
    -- `Π_Frm x = x - ∑ ⟨x, c_i⟩ c_i`, which does not depend on the order of the frame
    have e1 : ∀ x, F.PFrm x = x - ∑ i, ⟪x, F.c i⟫_ℝ • F.c i := fun x => by
      rw [F.PFrm_apply, eq_sub_iff_add_eq, add_comm]; exact (F.decomp x).symm
    rw [conjRep_apply, e1, e1, map_sub, JAut.coe_apply_inv, map_sum]
    congr 1
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, hg, ← hg, ← real_inner_comm, g.inner_map_left, real_inner_comm]
  constructor
  · intro i j k l
    rw [crossEntry, h1, h1, h2, h2, ← conjRep_mul, opTr_conj]; rfl
  · conv_lhs => rw [h3]
    exact projKernel_equivariant g _ K q q'

end GibbsChart
