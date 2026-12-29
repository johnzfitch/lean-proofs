/-
"Beyond the Communication Map", Section 3.1: the carrier `Sym(d)` as a simple Euclidean Jordan
algebra.

The general statements of `JordanCone.lean` and `SimpleNull.lean` apply to `Sym(d)`, and they give
there the matrix objects of the other files: the closed cone is the set of the positive semidefinite
matrices, the open cone is the set of the positive definite matrices, `x^{1/2}` is the matrix square
root, and the operator `𝒰(q, K)` of equation (4) is `transporter q K`. The algebra `Sym(d)` is
simple, and its primitive idempotents have the trace one.
-/
import CommunicationTransport.JordanCone
import CommunicationTransport.SimplePeirce
import CommunicationTransport.SymAut

namespace CommunicationTransport

open Matrix Finset Jordan
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The cones -/

/-- The closed cone of `Sym(d)` is the set of the positive semidefinite matrices. -/
theorem Sym.mem_closedCone_iff {x : Sym n} :
    x ∈ closedCone (Sym n) ↔ (x : Matrix n n ℝ).PosSemidef := by
  constructor
  · rintro ⟨y, rfl⟩
    have h : ((y * y : Sym n) : Matrix n n ℝ) = y.1 * y.1ᵀ := by
      rw [Sym.coe_mul, Sym.transpose_coe]; module
    rw [h]
    exact writerGram_posSemidef y.1
  · intro h
    refine ⟨symRoot x.1, Subtype.ext ?_⟩
    rw [Sym.coe_mul]
    change _ = (1 / 2 : ℝ) • (root x.1 * root x.1 + root x.1 * root x.1)
    rw [root_mul_root h]; module

/-- The open cone of `Sym(d)` is the set of the positive definite matrices. -/
theorem Sym.mem_openCone_iff {x : Sym n} : x ∈ openCone (Sym n) ↔ (x : Matrix n n ℝ).PosDef := by
  constructor
  · rintro ⟨ε, hε, h⟩
    have h1 := posDef_ridge (Sym.mem_closedCone_iff.1 h) hε
    have h2 : ((x - ε • 1 : Sym n) : Matrix n n ℝ) + ε • (1 : Matrix n n ℝ) = x := by
      rw [Submodule.coe_sub, Submodule.coe_smul, Sym.coe_one, sub_add_cancel]
    rwa [h2] at h1
  · intro h
    refine (Jordan.mem_openCone_iff Sym.tr_assoc fun _ => Sym.tr_mul_self_pos).2 fun z hz => ?_
    have h1 : Sym.tr (x * z * z) = trace ((root x.1 * z.1) * (root x.1 * z.1)ᵀ) := by
      rw [Sym.tr_assoc, Sym.tr_mul, Sym.coe_mul, transpose_mul, root_transpose, Sym.transpose_coe,
        trace_mul_comm (root x.1 * z.1), Matrix.mul_assoc, ← Matrix.mul_assoc (root x.1),
        root_mul_root h.posSemidef, trace_mul_comm z.1, Matrix.mul_assoc]
      congr 2
      module
    rw [h1]
    refine lt_of_le_of_ne ?_ (Ne.symm fun h2 => hz (Subtype.ext ?_))
    · rw [trace_mul_transpose_self]; positivity
    · have h3 := trace_mul_transpose_self_eq_zero.1 h2
      have h4 := congrArg (fun M => (root x.1)⁻¹ * M) h3
      simpa [← Matrix.mul_assoc, inv_mul_of_posDef (root_posDef h)] using h4

/-- The square root of the Jordan algebra `Sym(d)` is the matrix square root. -/
theorem Sym.jroot_eq {x : Sym n} (hx : (x : Matrix n n ℝ).PosSemidef) : jroot x = symRoot x.1 := by
  refine ((jroot_spec Sym.tr_assoc (fun _ => Sym.tr_mul_self_pos)
    (Sym.mem_closedCone_iff.2 hx)).2.2 _ (Sym.mem_closedCone_iff.2 (root_posSemidef x.1))
    (Subtype.ext ?_)).symm
  rw [Sym.coe_mul]
  change (1 / 2 : ℝ) • (root x.1 * root x.1 + root x.1 * root x.1) = _
  rw [root_mul_root hx]; module

/-- The operator `𝒰(q, K)` of equation (4) in the Jordan algebra `Sym(d)` is `transporter q K`. -/
theorem Sym.jtransporter_eq {q K : Sym n} (hq : (q : Matrix n n ℝ).PosDef)
    (hK : (K : Matrix n n ℝ).PosDef) : jtransporter q K = transporter q.1 K.1 := by
  have hS : P (jroot q) K = ⟨interaction q.1 K.1, transpose_of_posSemidef
      (interaction_posSemidef hK.posSemidef)⟩ := by
    refine Subtype.ext ?_
    rw [Sym.jroot_eq hq.posSemidef, Sym.coe_P]
    rfl
  have hSpos : (interaction q.1 K.1).PosDef := interaction_posDef hq hK
  -- both inverse roots invert `P(S^{1/2})`
  have h1 := P_jrootInv (x := (⟨interaction q.1 K.1, transpose_of_posDef hSpos⟩ : Sym n))
    Sym.tr_assoc (fun _ => Sym.tr_mul_self_pos) (Sym.mem_openCone_iff.2 hSpos)
  rw [Sym.jroot_eq hSpos.posSemidef] at h1
  have h2 : P (symRootInv (interaction q.1 K.1)) * P (symRoot (interaction q.1 K.1)) = 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [Module.End.mul_apply, Sym.coe_P, Sym.coe_P]
    change (root (interaction q.1 K.1))⁻¹ * (root (interaction q.1 K.1) * x.1 *
      root (interaction q.1 K.1)) * (root (interaction q.1 K.1))⁻¹ = x.1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_mul_of_posDef (root_posDef hSpos),
      Matrix.one_mul, Matrix.mul_assoc, mul_inv_of_posDef (root_posDef hSpos), Matrix.mul_one]
  have h3 : P (jrootInv (P (jroot q) K)) = P (symRootInv (interaction q.1 K.1)) := by
    rw [hS]
    exact left_inv_eq_right_inv h1 (mul_eq_one_comm.1 h2)
  rw [jtransporter, h3, Sym.jroot_eq hq.posSemidef, Sym.jroot_eq hK.posSemidef, transporter]

/-! ### Simplicity and the primitive idempotents -/

/-- The Jordan algebra `Sym(d)` is simple: it has no ideal besides `0` and itself. -/
theorem sym_simple (I : Submodule ℝ (Sym n)) (hI : ∀ x, ∀ y ∈ I, x * y ∈ I) : I = ⊥ ∨ I = ⊤ := by
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨i, j, hij⟩ : ∃ i j, x.1 i j ≠ 0 := by
    by_contra! h
    exact hx0 (Subtype.ext (Matrix.ext h))
  -- `E_aa ∈ I` for one index `a`
  have hedge : ∀ i j : n, i ≠ j → unitSym i * (edgeSym i j * edgeSym i j) = unitSym i := by
    intro i j hij
    refine Subtype.ext ?_
    simp only [Sym.coe_mul, coe_unitSym, edgeSym, Matrix.mul_add, Matrix.add_mul,
      single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
      single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.smul_mul, Matrix.mul_smul, zero_add,
      add_zero, mul_one]
    module
  obtain ⟨a, ha⟩ : ∃ a, unitSym a ∈ I := by
    by_cases h : i = j
    · subst h
      refine ⟨i, ?_⟩
      have h1 : P (unitSym i) x = x.1 i i • unitSym i := by
        refine Subtype.ext ?_
        rw [Sym.coe_P, coe_unitSym, single_mul_mul_single, one_mul, mul_one, Submodule.coe_smul,
          coe_unitSym, smul_single, smul_eq_mul, mul_one]
      have h2 : P (unitSym i) x ∈ I := by
        rw [P_apply]
        exact I.sub_mem (I.smul_mem _ (hI _ _ (hI _ _ hx))) (hI _ _ hx)
      rw [h1] at h2
      simpa [smul_smul, inv_mul_cancel₀ hij] using I.smul_mem (x.1 i i)⁻¹ h2
    · refine ⟨i, ?_⟩
      have h1 : edgeSym i j ∈ I := by
        have h2 := I.smul_mem (4 : ℝ) (hI (unitSym i) _ (hI (unitSym j) _ hx))
        rw [projection_edgeSym h] at h2
        simpa [smul_smul, inv_mul_cancel₀ hij] using I.smul_mem (x.1 i j)⁻¹ h2
      rw [← hedge i j h]
      exact hI _ _ (hI _ _ h1)
  have hall : ∀ c, unitSym c ∈ I := by
    intro c
    by_cases h : c = a
    · rw [h]; exact ha
    have h1 : edgeSym c a = (2 : ℝ) • (edgeSym c a * unitSym a) := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_smul, Sym.coe_mul, coe_unitSym, edgeSym, Matrix.mul_add,
        Matrix.add_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ h,
        single_mul_single_of_ne _ _ _ _ (Ne.symm h), zero_add, add_zero, mul_one]
      module
    have h2 : edgeSym c a ∈ I := by
      rw [h1]; exact I.smul_mem _ (hI _ _ ha)
    rw [← hedge c a h]
    exact hI _ _ (hI _ _ h2)
  have h1 : (1 : Sym n) ∈ I := by
    rw [← jordanFrame_unitSym.sum]; exact I.sum_mem fun c _ => hall c
  refine (Submodule.eq_top_iff').2 fun y => ?_
  rw [← mul_one y]
  exact hI _ _ h1

/-- The matrices `E_ii` are primitive idempotents. -/
lemma isPrimIdem_unitSym (i : n) : IsPrimIdem (unitSym i) := by
  have hF := jordanFrame_unitSym (n := n)
  refine ⟨hF.idem i, fun h => ?_, fun a b ha hb hab hsum => ?_⟩
  · have := hF.trace i
    rw [h, map_zero] at this
    exact zero_ne_one this
  · obtain ⟨t, ht⟩ := hF.prim i a (by rw [← hsum, add_mul, ha, mul_comm b a, hab, add_zero])
    have h1 : (t * t - t) • unitSym i = 0 := by
      have h2 := ha
      rw [ht, smul_mul_assoc, mul_smul_comm, hF.idem, smul_smul] at h2
      rw [sub_smul, h2, sub_self]
    have h2 := congrArg Sym.tr h1
    rw [map_smul, hF.trace, map_zero, smul_eq_mul, mul_one] at h2
    have h3 : t * (t - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left; rw [ht, h4, zero_smul]
    · right
      have h5 : a = unitSym i := by rw [ht, sub_eq_zero.1 h4, one_smul]
      rw [h5] at hsum
      exact add_eq_left.1 hsum

/-- The primitive idempotents of `Sym(d)` are the idempotents of trace one. In particular the matrix
trace has the normalization of `beta_law_simple`. -/
theorem Sym.isPrimIdem_iff {c : Sym n} : IsPrimIdem c ↔ c * c = c ∧ Sym.tr c = 1 := by
  have hpos : ∀ x : Sym n, x ≠ 0 → 0 < Sym.tr (x * x) := fun _ => Sym.tr_mul_self_pos
  have h1 : ∀ c : Sym n, IsPrimIdem c → Sym.tr c = 1 := by
    intro c hc
    obtain ⟨i⟩ : Nonempty n := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hc.2.1 (Subtype.ext (Matrix.ext fun i => isEmptyElim i))
    rw [tr_eq_of_primitive Sym.tr_assoc hpos sym_simple hc (isPrimIdem_unitSym i),
      jordanFrame_unitSym.trace]
  -- a nonzero idempotent is a sum of at least one primitive idempotent
  have h2 : ∀ a : Sym n, a * a = a → a ≠ 0 → 1 ≤ Sym.tr a := by
    intro a ha ha0
    obtain ⟨s, hs, hsum⟩ := exists_primitive_sum ha
    have h3 : s.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      exact ha0 (by rw [← hsum, sum_empty])
    rw [← hsum, map_sum, sum_congr rfl fun c hc => h1 c (hs.prim c hc), sum_const, nsmul_eq_mul,
      mul_one]
    exact_mod_cast h3.card_pos
  refine ⟨fun hc => ⟨hc.1, h1 c hc⟩, fun ⟨hc, htc⟩ => ⟨hc, ?_, fun a b ha hb hab hsum => ?_⟩⟩
  · rintro rfl
    rw [map_zero] at htc
    exact zero_ne_one htc
  · by_contra! h
    have h3 := h2 a ha h.1
    have h4 := h2 b hb h.2
    rw [← hsum, map_add] at htc
    linarith

end CommunicationTransport
