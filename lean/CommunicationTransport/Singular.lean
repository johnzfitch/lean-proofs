/-
"Beyond the Communication Map", Theorem 4.1(d): states on the boundary of the cone.

* On the active supports: `q^{1/2} K^{1/2} = S^{1/2} V'` with a unique partial isometry `V'` with
  final space `ran S`; an orthogonal matrix can replace `V'` exactly when it agrees with `V'` on
  `ker(q^{1/2} K^{1/2})^⊥`, and the orthogonal matrices with this property form one orbit.
* Ridge: `q + ρI` and `K + ρI` are positive definite for `ρ > 0`, so part (c) applies. As `ρ → 0`,
  `S_ρ → S` and `tr S_ρ → tr S`, and every limit point of `Q_ρ` is one of these orthogonal
  extensions of `V'`.

The proof of the last statement uses that the square root is continuous on the positive
semidefinite matrices and that the orthogonal group is compact.
-/
import CommunicationTransport.PolarLift
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.Algebra.Star.Unitary

namespace CommunicationTransport

open Matrix Finset Filter Topology
open scoped MatrixOrder

variable {n : Type*} [Fintype n] {q K : Matrix n n ℝ}

/-! ### Continuity of the square root, compactness of the orthogonal group -/

/-- The square root is continuous on the closed cone. -/
theorem continuousOn_root :
    ContinuousOn (root : Matrix n n ℝ → Matrix n n ℝ) {A | A.PosSemidef} := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have h : ContinuousOn (fun A : Matrix n n ℝ => cfc NNReal.sqrt A) {A | A.PosSemidef} :=
    ContinuousOn.cfc_nnreal_of_mem_nhdsSet (s := Set.univ) NNReal.sqrt Filter.univ_mem
      continuousOn_id (fun A hA => PosSemidef.nonneg hA) NNReal.continuous_sqrt.continuousOn
  exact h.congr fun A _ => CFC.sqrt_eq_cfc

variable [DecidableEq n]

/-- The orthogonal group is compact. -/
theorem isCompact_orthogonalGroup :
    IsCompact (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
  have h1 : IsClosed (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
    have : (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) = {A | A * Aᵀ = 1} := by
      ext A; exact mem_orthogonalGroup_iff _ _
    rw [this]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  have h2 : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine h2.of_isClosed_subset h1 fun (A : Matrix n n ℝ) (hA' : A ∈ orthogonalGroup n ℝ) => ?_
  have hA := (mem_orthogonalGroup_iff _ _).1 hA'
  intro i _ j _
  have h3 : ∑ k, A i k * A i k = 1 := by
    have := congrFun (congrFun hA i) i
    rwa [mul_apply, one_apply_eq] at this
  have h4 : A i j * A i j ≤ 1 := by
    rw [← h3]
    exact single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _) (mem_univ j)
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 h4)

/-! ### The active supports -/

omit [DecidableEq n] in
/-- Theorem 4.1(d), first convention: for arbitrary states in the closed cone,
`q^{1/2} K^{1/2} = S^{1/2} V'` with `S = q^{1/2} K q^{1/2}` and a unique partial isometry `V'` whose
final space is the range of `S`. -/
theorem singular_polar (hK : K.PosSemidef) : ∃! V : Matrix n n ℝ,
    root q * root K = root (interaction q K) * V ∧ IsPartialIsometry V ∧
      LinearMap.range V.mulVecLin = LinearMap.range (interaction q K).mulVecLin := by
  have h := exists_unique_orientation (root q * root K)
  rwa [writerGram, root_mul_root_gram hK] at h

/-- Theorem 4.1(d), "determined on `ker(q^{1/2} K^{1/2})^⊥` and arbitrary on the complement": an
orthogonal `W` satisfies `q^{1/2} K^{1/2} = S^{1/2} W` iff it agrees with the partial isometry `V'`
on `ker(q^{1/2} K^{1/2})^⊥`. -/
theorem singular_extension_iff (hK : K.PosSemidef) {W : Matrix n n ℝ}
    (hW : W ∈ orthogonalGroup n ℝ) : root q * root K = root (interaction q K) * W ↔
      ∀ x, (∀ y, (root q * root K) *ᵥ y = 0 → y ⬝ᵥ x = 0) →
        W *ᵥ x = orientation (root q * root K) *ᵥ x := by
  have h := extension_iff (M := root q * root K) hW
  rwa [root_mul_root_gram hK] at h

/-- Theorem 4.1(d): the orthogonal extensions of `V'` form one orbit under the orthogonal matrices
that fix `ker(q^{1/2} K^{1/2})^⊥`, the stabilizer of that space. -/
theorem singular_extension_orbit (hK : K.PosSemidef) {W W' : Matrix n n ℝ}
    (hW : W ∈ orthogonalGroup n ℝ) (h : root q * root K = root (interaction q K) * W) :
    (W' ∈ orthogonalGroup n ℝ ∧ root q * root K = root (interaction q K) * W') ↔
      ∃ R ∈ orthogonalGroup n ℝ,
        (∀ x, (∀ y, (root q * root K) *ᵥ y = 0 → y ⬝ᵥ x = 0) → R *ᵥ x = x) ∧ W' = W * R := by
  have h1 := extension_orbit (M := root q * root K) (W := W) (W' := W') hW
  rw [root_mul_root_gram hK] at h1
  exact h1 h

/-! ### The ridge -/

/-- The ridge state `q + ρI`. -/
def ridge (q : Matrix n n ℝ) (ρ : ℝ) : Matrix n n ℝ := q + ρ • (1 : Matrix n n ℝ)

omit [Fintype n] in
lemma ridge_posDef [Finite n] (hq : q.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) : (ridge q ρ).PosDef :=
  posDef_ridge hq hρ

omit [Fintype n] in
lemma tendsto_ridge (q : Matrix n n ℝ) : Tendsto (ridge q) (𝓝[>] 0) (𝓝 q) := by
  have h : Continuous (ridge q) := by unfold ridge; fun_prop
  have h1 := h.tendsto 0
  simp only [ridge, zero_smul, add_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

lemma tendsto_root_ridge (hq : q.PosSemidef) :
    Tendsto (fun ρ => root (ridge q ρ)) (𝓝[>] 0) (𝓝 (root q)) := by
  refine (continuousOn_root q hq).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_ridge q, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (ridge_posDef hq hρ).posSemidef

/-- As `ρ → 0`, the interaction elements converge: `S_ρ → S`. -/
theorem tendsto_interaction_ridge (hq : q.PosSemidef) (K : Matrix n n ℝ) :
    Tendsto (fun ρ => interaction (ridge q ρ) (ridge K ρ)) (𝓝[>] 0) (𝓝 (interaction q K)) :=
  ((tendsto_root_ridge hq).mul (tendsto_ridge K)).mul (tendsto_root_ridge hq)

/-- As `ρ → 0`, `tr S_ρ → tr S`. -/
theorem tendsto_trace_ridge (hq : q.PosSemidef) (K : Matrix n n ℝ) :
    Tendsto (fun ρ => trace (interaction (ridge q ρ) (ridge K ρ))) (𝓝[>] 0)
      (𝓝 (trace (interaction q K))) :=
  ((continuous_id.matrix_trace).tendsto _).comp (tendsto_interaction_ridge hq K)

/-- Theorem 4.1(d), the ridge convention: at every `ρ > 0` part (c) applies to `q + ρI` and
`K + ρI`. -/
theorem ridge_polar (hq : q.PosSemidef) (hK : K.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    polarQ (ridge q ρ) (ridge K ρ) ∈ orthogonalGroup n ℝ ∧
    root (ridge q ρ) * root (ridge K ρ) =
      root (interaction (ridge q ρ) (ridge K ρ)) * polarQ (ridge q ρ) (ridge K ρ) ∧
    transporter (ridge q ρ) (ridge K ρ) = Ad (polarQ (ridge q ρ) (ridge K ρ)) :=
  ⟨polarQ_mem (ridge_posDef hq hρ) (ridge_posDef hK hρ),
    (root_mul_polarQ (ridge_posDef hq hρ) (ridge_posDef hK hρ)).symm,
    (transporter_spec (ridge_posDef hq hρ) (ridge_posDef hK hρ)).2.2⟩

/-- Theorem 4.1(d), the limit `ρ → 0`: every limit point `W` of the rotations `Q_ρ` is orthogonal
and satisfies `q^{1/2} K^{1/2} = S^{1/2} W`, so it is one of the orthogonal extensions of `V'`. -/
theorem ridge_limit_point (hq : q.PosSemidef) (hK : K.PosSemidef) {W : Matrix n n ℝ}
    (hW : MapClusterPt W (𝓝[>] 0) fun ρ => polarQ (ridge q ρ) (ridge K ρ)) :
    W ∈ orthogonalGroup n ℝ ∧ root q * root K = root (interaction q K) * W := by
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨U, hU, hUW⟩ := mapClusterPt_iff_ultrafilter.1 hW
  constructor
  · refine isCompact_orthogonalGroup.isClosed.mem_of_tendsto hUW ?_
    filter_upwards [hU hpos] with ρ hρ using (ridge_polar hq hK hρ).1
  · have h1 : Tendsto (fun ρ => root (ridge q ρ) * root (ridge K ρ)) U (𝓝 (root q * root K)) :=
      ((tendsto_root_ridge hq).mul (tendsto_root_ridge hK)).mono_left hU
    have h2 : Tendsto (fun ρ => root (interaction (ridge q ρ) (ridge K ρ))) (𝓝[>] 0)
        (𝓝 (root (interaction q K))) := by
      refine (continuousOn_root _ (interaction_posSemidef hK)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_interaction_ridge hq K, ?_⟩)
      filter_upwards [hpos] with ρ hρ
      exact interaction_posSemidef (ridge_posDef hK hρ).posSemidef
    refine tendsto_nhds_unique_of_eventuallyEq h1 ((h2.mono_left hU).mul hUW) ?_
    filter_upwards [hU hpos] with ρ hρ using (ridge_polar hq hK hρ).2.1

/-- The rotations `Q_ρ` have limit points as `ρ → 0`. In particular orthogonal extensions of `V'`
exist. -/
theorem exists_ridge_limit_point (hq : q.PosSemidef) (hK : K.PosSemidef) :
    ∃ W ∈ orthogonalGroup n ℝ,
      MapClusterPt W (𝓝[>] 0) fun ρ => polarQ (ridge q ρ) (ridge K ρ) := by
  refine isCompact_orthogonalGroup.exists_mapClusterPt (le_principal_iff.2 (mem_map.2 ?_))
  filter_upwards [self_mem_nhdsWithin] with ρ hρ using (ridge_polar hq hK hρ).1

/-- The space on which `V'` leaves the rotation open is `ker(q^{1/2} K^{1/2})`, which can be larger
than the common nullspace of the two states. For `q = diag(1, 0)` and `K = diag(0, 1)` the common
nullspace is zero, but `S = 0`, `V' = 0`, and every orthogonal matrix extends `V'`. -/
theorem open_space_example :
    let q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    (∀ v, q *ᵥ v = 0 → K *ᵥ v = 0 → v = 0) ∧ root q * root K = 0 ∧ interaction q K = 0 ∧
      ∀ W, root q * root K = root (interaction q K) * W := by
  intro q K
  have hq : root q = q := by
    refine root_eq (posSemidef_diagonal_iff.2 fun i => by fin_cases i <;> simp) ?_
    rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  have hK : root K = K := by
    refine root_eq (posSemidef_diagonal_iff.2 fun i => by fin_cases i <;> simp) ?_
    rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  have h1 : q * K = 0 := by
    rw [diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext i; fin_cases i <;> simp
  have h2 : interaction q K = 0 := by rw [interaction, hq, h1, Matrix.zero_mul]
  have h3 : root (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := root_eq PosSemidef.zero (by simp)
  refine ⟨fun v h h' => ?_, by rw [hq, hK, h1], h2, fun W => ?_⟩
  · ext i
    have e1 := congrFun h 0
    have e2 := congrFun h' 1
    fin_cases i
    · simpa [q, mulVec_diagonal] using e1
    · simpa [K, mulVec_diagonal] using e2
  · rw [h2, h3, hq, hK, h1, Matrix.zero_mul]

end CommunicationTransport
