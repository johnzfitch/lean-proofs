/-
"Beyond the Communication Map", Proposition 4.4 on `Sym(d)`, `d ≥ 2`, for Haar measure on the group
of the paper, `Aut(Sym(d))°`.

`Aut(Sym(d))° = {x ↦ R x Rᵀ | R ∈ SO(d)}`, so it acts irreducibly on the traceless matrices, and the
mean and the variance follow from `haar_null_aut`.

Mathlib does not have the statement that `SO(d)` is connected. It follows here from two facts that
are there: every orthogonal matrix is a product of reflections, and the unit sphere of `ℝ^d` is
connected for `d ≥ 2`. By the second, a product of two reflections lies in the identity component of
`O(d)`, and a matrix of determinant one is a product of an even number of reflections.
-/
import CommunicationTransport.SymAut
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

namespace CommunicationTransport

open Matrix Finset MeasureTheory ProbabilityTheory Jordan

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### `SO(d)` lies in the identity component of `O(d)` -/

/-- The reflection `I - 2 u uᵀ` in the hyperplane orthogonal to the unit vector `u`. -/
def mirror (u : n → ℝ) : Matrix n n ℝ := 1 - (2 : ℝ) • vecMulVec u u

lemma mirror_mem {u : n → ℝ} (hu : u ⬝ᵥ u = 1) : mirror u ∈ orthogonalGroup n ℝ := by
  have h1 : (mirror u)ᵀ = mirror u := by
    rw [mirror, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have h2 : vecMulVec u u * vecMulVec u u = vecMulVec u u := by
    rw [vecMulVec_mul_vecMulVec, hu, one_smul]
  rw [mem_orthogonalGroup_iff, h1, mirror, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h2]
  module

lemma mirror_mul_self {u : n → ℝ} (hu : u ⬝ᵥ u = 1) : mirror u * mirror u = 1 := by
  have h1 : (mirror u)ᵀ = mirror u := by
    rw [mirror, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have h2 := (mem_orthogonalGroup_iff _ _).1 (mirror_mem hu)
  rwa [h1] at h2

lemma det_mirror {u : n → ℝ} (hu : u ⬝ᵥ u = 1) : (mirror u).det = -1 := by
  have h : mirror u = 1 + replicateCol Unit (-(2 : ℝ) • u) * replicateRow Unit u := by
    rw [mirror, sub_eq_add_neg]
    congr 1
    ext i j
    simp [vecMulVec_apply, Matrix.mul_apply]; ring
  rw [h, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hu]
  norm_num

omit [DecidableEq n] in
lemma dotProduct_ofLp (w : EuclideanSpace ℝ n) : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_congr rfl fun i _ => (sq _).symm

/-- `mirror u`, `u = v/|v|`, is the matrix of the reflection in the hyperplane orthogonal to `v`. -/
lemma reflection_eq_mirror {v : EuclideanSpace ℝ n} (hv : v ≠ 0) (w : EuclideanSpace ℝ n) :
    (ℝ ∙ v)ᗮ.reflection w = WithLp.toLp 2 (mirror (‖v‖⁻¹ • v).ofLp *ᵥ w.ofLp) := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : inner ℝ v w = v.ofLp ⬝ᵥ w.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have h2 : ∀ u : n → ℝ, mirror u *ᵥ w.ofLp = w.ofLp - (2 * (u ⬝ᵥ w.ofLp)) • u := by
    intro u
    rw [mirror, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul]
    ring
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, two_nsmul, h1,
    h2]
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  have h3 : (‖v‖⁻¹ • v).ofLp = ‖v‖⁻¹ • v.ofLp := rfl
  rw [h3, smul_dotProduct]
  simp only [WithLp.ofLp_neg, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.neg_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]
  field_simp
  ring

/-- Every orthogonal matrix is a product of reflections. This is Mathlib's theorem of Cartan and
Dieudonné, in the form of an induction. -/
lemma mirror_induction {p : Matrix n n ℝ → Prop} (h1 : p 1)
    (hmul : ∀ u R, u ⬝ᵥ u = 1 → R ∈ orthogonalGroup n ℝ → p R → p (mirror u * R))
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) : p R := by
  have key : ∀ (l : List (EuclideanSpace ℝ n)) (S : Matrix n n ℝ), S ∈ orthogonalGroup n ℝ →
      (∀ w : EuclideanSpace ℝ n, (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod w =
        WithLp.toLp 2 (S *ᵥ w.ofLp)) → p S := by
    intro l
    induction l with
    | nil =>
      intro S _ h
      have : S = 1 := by
        refine ext_of_mulVec_single fun i => ?_
        have h2 := congrArg WithLp.ofLp (h (WithLp.toLp 2 (Pi.single i 1)))
        rw [one_mulVec]
        exact h2.symm
      rw [this]; exact h1
    | cons v l IH =>
      intro S hS h
      rw [List.map_cons, List.prod_cons] at h
      have h5 : ∀ w, (ℝ ∙ v)ᗮ.reflection ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod w) =
        WithLp.toLp 2 (S *ᵥ w.ofLp) := h
      by_cases hv : v = 0
      · refine IH S hS fun w => ?_
        rw [← h5 w]
        refine (Submodule.reflection_mem_subspace_eq_self ?_).symm
        rw [hv, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_zero_right]
      · set u : n → ℝ := (‖v‖⁻¹ • v).ofLp with hu
        have huu : u ⬝ᵥ u = 1 := by
          rw [hu, dotProduct_ofLp, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), one_pow]
        have h4 : mirror u * (mirror u * S) = S := by
          rw [← Matrix.mul_assoc, mirror_mul_self huu, Matrix.one_mul]
        rw [← h4]
        refine hmul u _ huu (mul_mem (mirror_mem huu) hS) (IH _ (mul_mem (mirror_mem huu) hS) ?_)
        intro w
        have h6 := congrArg (ℝ ∙ v)ᗮ.reflection (h5 w)
        rw [Submodule.reflection_reflection, reflection_eq_mirror hv] at h6
        rw [← mulVec_mulVec]
        exact h6
  have hiso : ∀ w : EuclideanSpace ℝ n, ‖toEuclideanLin R w‖ = ‖w‖ := by
    intro w
    have h1 : ‖toEuclideanLin R w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← dotProduct_ofLp, ← dotProduct_ofLp]
      change (R *ᵥ w.ofLp) ⬝ᵥ (R *ᵥ w.ofLp) = _
      rw [dotProduct_mulVec, vecMul_mulVec, mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hR),
        vecMul_one]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  let φ : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    LinearIsometry.toLinearIsometryEquiv ⟨toEuclideanLin R, hiso⟩ rfl
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  refine key l R hR fun w => ?_
  rw [← hl]
  rfl

/-- The product of two reflections lies in the identity component of `O(d)`, because the unit sphere
is connected. -/
lemma mirror_mul_mirror_mem [Nontrivial n] {u v : n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (⟨mirror u, mirror_mem hu⟩ * ⟨mirror v, mirror_mem hv⟩ : orthogonalGroup n ℝ) ∈
      Subgroup.connectedComponentOfOne (orthogonalGroup n ℝ) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ n) 1
  have hunit : ∀ w : S, w.1.ofLp ⬝ᵥ w.1.ofLp = 1 := by
    intro w
    rw [dotProduct_ofLp, mem_sphere_zero_iff_norm.1 w.2, one_pow]
  have hS : ∀ {w : n → ℝ}, w ⬝ᵥ w = 1 → WithLp.toLp 2 w ∈ S := by
    intro w hw
    refine mem_sphere_zero_iff_norm.2 ?_
    have h1 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ n)‖ ^ 2 = 1 := by
      rw [← dotProduct_ofLp]; exact hw
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  let f : S → orthogonalGroup n ℝ := fun w =>
    ⟨mirror w.1.ofLp, mirror_mem (hunit w)⟩ * ⟨mirror v, mirror_mem hv⟩
  have hf : Continuous f := by
    refine Continuous.mul (Continuous.subtype_mk ?_ _) continuous_const
    have h1 : Continuous fun w : S => w.1.ofLp :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
    have h2 : Continuous fun w : S => (2 : ℝ) • vecMulVec w.1.ofLp w.1.ofLp :=
      (continuous_const (y := (2 : ℝ))).smul (h1.matrix_vecMulVec h1)
    exact continuous_const.sub h2
  have : PreconnectedSpace S := Subtype.preconnectedSpace (isPreconnected_sphere (by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun n ℝ).toBasis]
    exact_mod_cast Fintype.one_lt_card (α := n)) 0 1)
  refine (isPreconnected_range hf).subset_connectedComponent ⟨⟨_, hS hv⟩, ?_⟩ ⟨⟨_, hS hu⟩, rfl⟩
  exact Subtype.ext (mirror_mul_self hv)

/-- `SO(d)` lies in the identity component of `O(d)`. -/
theorem mem_component_of_det [Nontrivial n] {R : orthogonalGroup n ℝ}
    (hR : (R : Matrix n n ℝ).det = 1) :
    R ∈ Subgroup.connectedComponentOfOne (orthogonalGroup n ℝ) := by
  set C := Subgroup.connectedComponentOfOne (orthogonalGroup n ℝ) with hC
  let i₀ : n := Classical.arbitrary n
  have hu₀ : (Pi.single i₀ 1 : n → ℝ) ⬝ᵥ Pi.single i₀ 1 = 1 := by simp
  set m₀ : orthogonalGroup n ℝ := ⟨mirror (Pi.single i₀ 1), mirror_mem hu₀⟩ with hm₀
  have hm₀2 : m₀ * m₀ = 1 := Subtype.ext (mirror_mul_self hu₀)
  have key : ∀ h : (R : Matrix n n ℝ) ∈ orthogonalGroup n ℝ,
      (⟨R, h⟩ : orthogonalGroup n ℝ) ∈ C ∨ m₀ * ⟨R, h⟩ ∈ C := by
    refine mirror_induction (p := fun M => ∀ h : M ∈ orthogonalGroup n ℝ,
      (⟨M, h⟩ : orthogonalGroup n ℝ) ∈ C ∨ m₀ * ⟨M, h⟩ ∈ C) (fun _ => Or.inl C.one_mem) ?_ R.2
    intro u S hu hS IH h
    have h1 : (⟨mirror u * S, h⟩ : orthogonalGroup n ℝ) = ⟨mirror u, mirror_mem hu⟩ * ⟨S, hS⟩ := rfl
    rw [h1]
    rcases IH hS with h2 | h2
    · right
      rw [← mul_assoc]
      exact C.mul_mem (mirror_mul_mirror_mem hu₀ hu) h2
    · left
      have h3 := C.mul_mem (mirror_mul_mirror_mem hu hu₀) h2
      rwa [mul_assoc, ← mul_assoc m₀ m₀, hm₀2, one_mul] at h3
  rcases key R.2 with h | h
  · exact h
  · exfalso
    have hdet : Continuous fun S : orthogonalGroup n ℝ => (S : Matrix n n ℝ).det :=
      Continuous.matrix_det continuous_subtype_val
    have h1 : IsPreconnected ((fun S : orthogonalGroup n ℝ => (S : Matrix n n ℝ).det) ''
        connectedComponent 1) := isPreconnected_connectedComponent.image _ hdet.continuousOn
    have h2 := h1.Icc_subset (a := -1) (b := 1) ⟨_, h, by
        change (mirror (Pi.single i₀ 1) * (R : Matrix n n ℝ)).det = -1
        rw [det_mul, det_mirror hu₀, hR, mul_one]⟩ ⟨1, mem_connectedComponent, by
        change (1 : Matrix n n ℝ).det = 1
        rw [det_one]⟩
    obtain ⟨S, -, hS⟩ := h2 (show (0 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)
    have h3 := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).1 S.2)
    rw [det_mul, det_one] at h3
    change (S : Matrix n n ℝ).det = 0 at hS
    rw [hS, zero_mul] at h3
    exact zero_ne_one h3

/-! ### The identity component of `Aut(Sym(d))` -/

/-- `Ad(R)` preserves the trace. -/
lemma Sym.tr_Ad {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) (x : Sym n) :
    Sym.tr (Ad R x) = Sym.tr x := by
  rw [Sym.tr_apply, Sym.tr_apply, coe_Ad, trace_mul_comm, ← Matrix.mul_assoc,
    mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hR), Matrix.one_mul]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {b : Module.Basis κ ℝ (Sym n)}

/-- `Ad(R)` as an element of the group `Aut(Sym(d))`. -/
noncomputable def adAut (hb : IsOrthonormalBasis Sym.tr b) (R : orthogonalGroup n ℝ) :
    autGroup Sym.tr b :=
  (exists_autGroup hb (isAut_Ad R.2) (Sym.tr_Ad R.2)).choose

lemma autRep_adAut (hb : IsOrthonormalBasis Sym.tr b) (R : orthogonalGroup n ℝ) :
    autRep Sym.tr b (adAut hb R) = Ad (R : Matrix n n ℝ) :=
  (exists_autGroup hb (isAut_Ad R.2) (Sym.tr_Ad R.2)).choose_spec

lemma autRep_injective : Function.Injective (autRep Sym.tr b) := by
  intro R S h
  exact Subtype.ext (Subtype.ext ((toLin b b).injective h))

lemma continuous_adAut (hb : IsOrthonormalBasis Sym.tr b) : Continuous (adAut hb) := by
  refine Continuous.subtype_mk (f := fun R => (adAut hb R).1) ?_ fun R => (adAut hb R).2
  refine Continuous.subtype_mk (f := fun R => (adAut hb R).1.1) ?_ fun R => (adAut hb R).1.2
  refine continuous_matrix fun i j => ?_
  have h : ∀ R : orthogonalGroup n ℝ, (adAut hb R).1.1 i j =
      trace ((b i).1 * ((R : Matrix n n ℝ) * (b j).1 * (R : Matrix n n ℝ)ᵀ)) := by
    intro R
    have h1 : (adAut hb R).1.1 = LinearMap.toMatrix b b (Ad (R : Matrix n n ℝ)) := by
      rw [← autRep_adAut hb R]; exact (LinearMap.toMatrix_toLin b b _).symm
    rw [h1, LinearMap.toMatrix_apply, hb.repr, Sym.tr_mul, coe_Ad]
  simp_rw [h]
  have h2 : Continuous fun R : orthogonalGroup n ℝ => (R : Matrix n n ℝ) := continuous_subtype_val
  exact (continuous_const.matrix_mul
    ((h2.matrix_mul continuous_const).matrix_mul h2.matrix_transpose)).matrix_trace

/-- `Aut(Sym(d))°` contains `Ad(R)` for `R ∈ SO(d)`. -/
theorem adAut_mem_component [Nontrivial n] (hb : IsOrthonormalBasis Sym.tr b)
    {R : orthogonalGroup n ℝ} (hR : (R : Matrix n n ℝ).det = 1) :
    adAut hb R ∈ AutComponent Sym.tr b := by
  have h1 : adAut hb (1 : orthogonalGroup n ℝ) = 1 := autRep_injective (by
    rw [autRep_adAut, map_one]; exact Ad_one)
  have h2 := (continuous_adAut hb).image_connectedComponent_subset 1
    ⟨R, mem_component_of_det hR, rfl⟩
  rwa [h1] at h2

/-- `Aut(Sym(d))° = {Ad(R) | R ∈ SO(d)}`, `d ≥ 2`. -/
theorem mem_autComponent_iff [Nontrivial n] (hb : IsOrthonormalBasis Sym.tr b)
    (k : autGroup Sym.tr b) : k ∈ AutComponent Sym.tr b ↔
      ∃ R ∈ specialOrthogonalGroup n ℝ, autRep Sym.tr b k = Ad R := by
  constructor
  · intro hk
    let C : ℝ → Set (autGroup Sym.tr b) := fun s =>
      adAut hb '' {R | (R : Matrix n n ℝ).det = s}
    have hC : ∀ s, IsClosed (C s) := by
      intro s
      have h1 : IsClosed {R : orthogonalGroup n ℝ | (R : Matrix n n ℝ).det = s} :=
        isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const
      exact (h1.isCompact.image (continuous_adAut hb)).isClosed
    have hdet : ∀ R : orthogonalGroup n ℝ, (R : Matrix n n ℝ).det = 1 ∨
        (R : Matrix n n ℝ).det = -1 := by
      intro R
      have h3 := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).1 R.2)
      rw [det_mul, det_transpose, det_one] at h3
      exact mul_self_eq_one_iff.1 h3
    have hcover : ∀ l, l ∈ C 1 ∨ l ∈ C (-1) := by
      intro l
      obtain ⟨R, hR, hl, -⟩ := isAut_iff.1 (isAut_autRep l)
      have hl' : adAut hb ⟨R, hR⟩ = l := autRep_injective (by rw [autRep_adAut, hl])
      exact (hdet ⟨R, hR⟩).imp (fun h => ⟨_, h, hl'⟩) (fun h => ⟨_, h, hl'⟩)
    have h1 : (1 : autGroup Sym.tr b) ∈ C 1 := ⟨1, det_one, autRep_injective (by
      rw [autRep_adAut, map_one]; exact Ad_one)⟩
    have h2 : k ∈ C 1 := by
      by_cases hmeet : ∃ l, l ∈ C 1 ∧ l ∈ C (-1)
      · -- then `-I` has determinant `-1`
        obtain ⟨l, ⟨R, hR, h3⟩, ⟨S, hS, h4⟩⟩ := hmeet
        have h5 : Ad (R : Matrix n n ℝ) = Ad (S : Matrix n n ℝ) := by
          rw [← autRep_adAut hb, ← autRep_adAut hb, h3, h4]
        have h6 : (R : Matrix n n ℝ) = -S := by
          refine (eq_or_eq_neg_of_Ad h5).resolve_left fun h => ?_
          rw [Set.mem_ofPred_eq] at hR hS
          rw [h, hS] at hR; norm_num at hR
        have h7 : (-1 : ℝ) ^ Fintype.card n = -1 := by
          rw [Set.mem_ofPred_eq] at hR hS
          rw [h6, det_neg, hS] at hR; linarith
        refine (hcover k).elim id ?_
        rintro ⟨T, hT, rfl⟩
        refine ⟨-T, ?_, autRep_injective ?_⟩
        · rw [Set.mem_ofPred_eq] at hT ⊢
          change (-(T : Matrix n n ℝ)).det = 1
          rw [det_neg, h7, hT]; norm_num
        · rw [autRep_adAut, autRep_adAut]; exact Ad_neg _
      · have h3 : C 1 = (C (-1))ᶜ := by
          ext l
          refine ⟨fun h h' => hmeet ⟨l, h, h'⟩, fun h => (hcover l).resolve_right h⟩
        have h4 : IsClopen (C 1) := ⟨hC 1, by rw [h3]; exact (hC (-1)).isOpen_compl⟩
        exact h4.connectedComponent_subset h1 hk
    obtain ⟨R, hR, rfl⟩ := h2
    exact ⟨R, mem_specialOrthogonalGroup_iff.2 ⟨R.2, hR⟩, autRep_adAut hb R⟩
  · rintro ⟨R, hR, h⟩
    obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 hR
    have h3 : adAut hb ⟨R, h1⟩ = k := autRep_injective (by rw [autRep_adAut, h])
    rw [← h3]
    exact adAut_mem_component hb h2

/-- The traceless symmetric matrices are irreducible under `Aut(Sym(d))°`, `d ≥ 2`: this is the
hypothesis of Proposition 4.4 for `J = Sym(d)`. -/
theorem sym_irreducible_aut [Nontrivial n] (hb : IsOrthonormalBasis Sym.tr b)
    {W : Submodule ℝ (Sym n)} (hW : W ≤ LinearMap.ker Sym.tr)
    (hinv : ∀ k : AutComponent Sym.tr b, ∀ w ∈ W, act k w ∈ W) :
    W = ⊥ ∨ W = LinearMap.ker Sym.tr := by
  refine sym_irreducible hW fun R hR x hx => ?_
  obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 hR
  have h3 := hinv ⟨_, adAut_mem_component hb (R := ⟨R, h1⟩) h2⟩ x hx
  rwa [act, autRep_adAut] at h3

/-- Proposition 4.4 for `J = Sym(d)`, `d ≥ 2`, with Haar measure on `Aut(J)°` itself: the chance
level is `1/d`, and the prefactor of the variance is `1/dim J₀ = 2/((d-1)(d+2))`. -/
theorem sym_null_aut [Nontrivial n] (hb : IsOrthonormalBasis Sym.tr b)
    [MeasurableSpace (AutComponent Sym.tr b)] [BorelSpace (AutComponent Sym.tr b)]
    {μ : Measure (AutComponent Sym.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {q K : Sym n} (hq : Sym.tr q ≠ 0) (hK : Sym.tr K ≠ 0) :
    let X : AutComponent Sym.tr b → ℝ := fun k =>
      Sym.tr (q * act k K) / (Sym.tr q * Sym.tr K)
    let d : ℝ := Fintype.card n
    ∫ k, X k ∂μ = 1 / d ∧
    Var[X; μ] = 2 / ((d - 1) * (d + 2)) * (Sym.tr (q * q) / Sym.tr q ^ 2 - 1 / d) *
      (Sym.tr (K * K) / Sym.tr K ^ 2 - 1 / d) := by
  intro X d
  have hcard : (2 : ℝ) ≤ d := by
    have : 2 ≤ Fintype.card n := Fintype.one_lt_card
    change (2 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast this
  have hdim := finrank_traceless (n := n)
  have hd : ((d - 1) * (d + 2) / 2 : ℝ) ≠ 1 := by nlinarith
  have h1 := haar_null_aut (μ := μ) (fun _ hx => Sym.tr_mul_self_pos hx) hb
    (fun W hW h => sym_irreducible_aut hb hW h)
    (fun h => hd (by rw [← hdim, h, Nat.cast_one])) hq hK
  rw [Sym.tr_one, hdim] at h1
  refine ⟨h1.1, h1.2.2.trans ?_⟩
  rw [one_div_div]

end CommunicationTransport
