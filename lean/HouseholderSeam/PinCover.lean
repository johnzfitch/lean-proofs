/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2), the class
`w₂(E ⊕ E)`: the projection `Pin(n) → O(n)` is a double cover of topological groups.

`PinGroup.lean` defines the projection and computes its kernel `{1, -1}`. This file proves that the
projection is surjective (`pinProj_surjective`) and has continuous local sections
(`exists_section_near_one`). Both proofs are the Householder reduction. If `g` fixes the basis
vectors `e_i` with `i ∉ s ∪ {k}` and `g e_k ≠ e_k`, then the reflector of `g e_k - e_k` maps `e_k`
to `g e_k` and fixes the same `e_i`, and one goes on with `s`. The vector `g e_k - e_k` is zero at
the identity, so this choice is not continuous there. For the local section the vector `g e_k + e_k`
is used, which is near `2 e_k` for `g` near the identity: the product of its reflector and the
reflector of `e_k` maps `e_k` to `g e_k`.
-/
import HouseholderSeam.PinGroup

namespace HouseholderSeam

noncomputable section

open Matrix CliffordAlgebra Set Topology

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The orthogonal group is a topological group: the inverse is the transposed matrix. -/
instance : IsTopologicalGroup (orthogonalGroup n ℝ) where
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    exact continuous_subtype_val.matrix_transpose

/-! ### Unit vectors as elements of `Pin(n)` -/

open Classical in
/-- A unit vector as an element of `Pin(n)`; for other vectors the value is `1`. -/
def pinVec (v : n → ℝ) : Pin n :=
  if h : v ⬝ᵥ v = 1 then ⟨unitVec v h, Subgroup.subset_closure (Or.inr ⟨v, h, rfl⟩)⟩ else 1

omit [DecidableEq n] in
lemma pinVec_val {v : n → ℝ} (h : v ⬝ᵥ v = 1) : ((pinVec v : (Cl n)ˣ) : Cl n) = cvec v := by
  rw [pinVec, dite_eq_left h]; rfl

omit [DecidableEq n] in
lemma pinVec_inv_val {v : n → ℝ} (h : v ⬝ᵥ v = 1) :
    ((↑(pinVec v : (Cl n)ˣ)⁻¹ : Cl n)) = cvec v := by
  rw [pinVec, dite_eq_left h]; rfl

/-- A unit vector acts by its Householder reflector. -/
theorem pinProj_pinVec {v : n → ℝ} (h : v ⬝ᵥ v = 1) : (pinProj (pinVec v)).1 = hrefl v :=
  pinProj_eq fun w => by rw [pinVec_val h]; exact (pinSpec_unitVec h).act w

omit [DecidableEq n] in
lemma continuousOn_pinVec : ContinuousOn (pinVec : (n → ℝ) → Pin n) {v | v ⬝ᵥ v = 1} := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_iff_continuous_domRestrict.2
    (Units.continuous_iff.2 ⟨?_, ?_⟩))
  · exact (continuous_cvec.comp continuous_subtype_val).congr fun v => (pinVec_val v.2).symm
  · exact (continuous_cvec.comp continuous_subtype_val).congr fun v => (pinVec_inv_val v.2).symm

/-- The unit vector of the direction of `a`. -/
def nvec (a : n → ℝ) : n → ℝ := (√(a ⬝ᵥ a))⁻¹ • a

omit [DecidableEq n] in
lemma dot_pos {a : n → ℝ} (h : a ≠ 0) : 0 < a ⬝ᵥ a :=
  (show 0 ≤ a ⬝ᵥ a from Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)).lt_of_ne'
    fun h0 => h (dotProduct_self_eq_zero.1 h0)

omit [DecidableEq n] in
lemma nvec_dot {a : n → ℝ} (h : a ≠ 0) : nvec a ⬝ᵥ nvec a = 1 := by
  have h1 := dot_pos h
  rw [nvec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']

omit [DecidableEq n] in
lemma continuousOn_nvec : ContinuousOn (nvec : (n → ℝ) → n → ℝ) {a | a ≠ 0} := by
  have h : Continuous fun a : n → ℝ => √(a ⬝ᵥ a) :=
    Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)
  exact (h.continuousOn.inv₀ fun a ha => (Real.sqrt_pos.2 (dot_pos ha)).ne').smul continuousOn_id

lemma hrefl_nvec_mulVec {a : n → ℝ} (h : a ≠ 0) (w : n → ℝ) :
    hrefl (nvec a) *ᵥ w = w - (2 * (a ⬝ᵥ w) / (a ⬝ᵥ a)) • a := by
  have h1 := dot_pos h
  rw [hrefl_mulVec, nvec, smul_dotProduct, smul_smul]
  congr 2
  rw [smul_eq_mul, ← Real.mul_self_sqrt h1.le, div_eq_mul_inv, mul_inv,
    Real.sqrt_mul_self (Real.sqrt_nonneg _)]
  ring

/-! ### The Householder reduction -/

lemma orth_dot {g : Matrix n n ℝ} (hg : g ∈ orthogonalGroup n ℝ) (v w : n → ℝ) :
    (g *ᵥ v) ⬝ᵥ (g *ᵥ w) = v ⬝ᵥ w := by
  have h : gᵀ * g = 1 := (mem_orthogonalGroup_iff' n ℝ).1 hg
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

/-- The matrix fixes the basis vectors `e_i` with `i ∉ s`. -/
def Fixes (s : Finset n) (g : orthogonalGroup n ℝ) : Prop :=
  ∀ i ∉ s, g.1 *ᵥ Pi.single i 1 = Pi.single i 1

lemma eq_one_of_fixes {g : orthogonalGroup n ℝ} (h : Fixes ∅ g) : g = 1 :=
  Subtype.ext (ext_of_mulVec_single fun i => by
    rw [h i (Finset.notMem_empty i), Submonoid.coe_one, one_mulVec])

/-- If `h` maps `e_i` to `g e_i`, then `h⁻¹ g` fixes `e_i`. -/
lemma inv_mul_fix {g h : orthogonalGroup n ℝ} {w : n → ℝ} (e : h.1 *ᵥ w = g.1 *ᵥ w) :
    (h⁻¹ * g).1 *ᵥ w = w := by
  rw [Submonoid.coe_mul, ← mulVec_mulVec, ← e, mulVec_mulVec, ← Submonoid.coe_mul,
    inv_mul_cancel, Submonoid.coe_one, one_mulVec]

section Step

variable {s : Finset n} {k : n} {g : orthogonalGroup n ℝ}

lemma dot_of_fixes (hg : Fixes (insert k s) g) {i : n} (hi : i ∉ insert k s) :
    (g.1 *ᵥ Pi.single k 1) ⬝ᵥ (Pi.single i (1 : ℝ)) = 0 := by
  have h : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self _ _)
  rw [← hg i hi, orth_dot g.2]; simp [h.symm]

lemma dot_self_col (g : orthogonalGroup n ℝ) (k : n) :
    (g.1 *ᵥ Pi.single k 1) ⬝ᵥ (g.1 *ᵥ Pi.single k (1 : ℝ)) = 1 := by
  rw [orth_dot g.2]; simp

/-- One step of the reduction with the vector `g e_k - e_k`. -/
lemma fixes_minus (hk : k ∉ s) (hg : Fixes (insert k s) g)
    (h0 : g.1 *ᵥ Pi.single k 1 - Pi.single k 1 ≠ 0) :
    Fixes s ((pinProj (pinVec (nvec (g.1 *ᵥ Pi.single k 1 - Pi.single k 1))))⁻¹ * g) := by
  intro i hi
  refine inv_mul_fix ?_
  rw [pinProj_pinVec (nvec_dot h0), hrefl_nvec_mulVec h0]
  have h1 := dot_self_col g k
  have h2 : (Pi.single k (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single k 1 = 1 := by simp
  by_cases hik : i = k
  · subst hik
    have h3 := dot_pos h0
    generalize g.1 *ᵥ Pi.single i 1 = x at *
    generalize (Pi.single i (1 : ℝ) : n → ℝ) = y at *
    have h4 : (x - y) ⬝ᵥ (x - y) = 2 - 2 * (x ⬝ᵥ y) := by
      simp only [sub_dotProduct, dotProduct_sub, h1, h2, dotProduct_comm y x]; ring
    have h5 : 2 * ((x - y) ⬝ᵥ y) / ((x - y) ⬝ᵥ (x - y)) = -1 := by
      rw [div_eq_iff h3.ne', h4, sub_dotProduct, h2]; ring
    rw [h5]; module
  · have hi' : i ∉ insert k s := by simp [hik, hi]
    rw [sub_dotProduct, dot_of_fixes hg hi', hg i hi']
    simp [Ne.symm hik]

/-- One step of the reduction with the vector `g e_k + e_k`. -/
lemma fixes_plus (hk : k ∉ s) (hg : Fixes (insert k s) g)
    (h0 : g.1 *ᵥ Pi.single k 1 + Pi.single k 1 ≠ 0) :
    Fixes s ((pinProj (pinVec (nvec (g.1 *ᵥ Pi.single k 1 + Pi.single k 1)) *
      pinVec (Pi.single k 1)))⁻¹ * g) := by
  intro i hi
  have h2 : (Pi.single k (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single k 1 = 1 := by simp
  refine inv_mul_fix ?_
  rw [map_mul, Submonoid.coe_mul, pinProj_pinVec (nvec_dot h0), pinProj_pinVec h2, ← mulVec_mulVec,
    hrefl_nvec_mulVec h0, hrefl_mulVec]
  have h1 := dot_self_col g k
  by_cases hik : i = k
  · subst hik
    have h3 := dot_pos h0
    generalize g.1 *ᵥ Pi.single i 1 = x at *
    generalize (Pi.single i (1 : ℝ) : n → ℝ) = y at *
    have h4 : (x + y) ⬝ᵥ (x + y) = 2 + 2 * (x ⬝ᵥ y) := by
      simp only [add_dotProduct, dotProduct_add, h1, h2, dotProduct_comm y x]; ring
    have h6 : y - (2 * (y ⬝ᵥ y)) • y = -y := by rw [h2]; module
    have h5 : 2 * ((x + y) ⬝ᵥ -y) / ((x + y) ⬝ᵥ (x + y)) = -1 := by
      rw [div_eq_iff h3.ne', h4, dotProduct_neg, add_dotProduct, h2]; ring
    rw [h6, h5]; module
  · have hi' : i ∉ insert k s := by simp [hik, hi]
    have h3 : (Pi.single k (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single i 1 = 0 := by simp [Ne.symm hik]
    rw [h3, mul_zero, zero_smul, sub_zero, add_dotProduct, dot_of_fixes hg hi', hg i hi', h3]
    simp

end Step

/-- The projection `Pin(n) → O(n)` is surjective: every orthogonal matrix is a product of
Householder reflectors. -/
theorem pinProj_surjective : Function.Surjective (pinProj : Pin n → orthogonalGroup n ℝ) := by
  have key : ∀ (s : Finset n) (g : orthogonalGroup n ℝ), Fixes s g → ∃ x : Pin n, pinProj x = g :=
    fun s => by
      induction s using Finset.induction_on with
      | empty => exact fun g hg => ⟨1, by rw [map_one, eq_one_of_fixes hg]⟩
      | insert k s hk ih =>
        intro g hg
        by_cases h0 : g.1 *ᵥ Pi.single k 1 - Pi.single k 1 = 0
        · refine ih g fun i hi => ?_
          by_cases hik : i = k
          · subst hik; exact sub_eq_zero.1 h0
          · exact hg i (by simp [hik, hi])
        · obtain ⟨x, hx⟩ := ih _ (fixes_minus hk hg h0)
          exact ⟨pinVec _ * x, by rw [map_mul, hx, mul_inv_cancel_left]⟩
  exact fun g => key Finset.univ g fun i hi => absurd (Finset.mem_univ i) hi

/-- The projection has a continuous section near the identity. -/
theorem exists_section_near_one : ∃ N : Set (orthogonalGroup n ℝ), IsOpen N ∧ 1 ∈ N ∧
    ∃ σ : orthogonalGroup n ℝ → Pin n, ContinuousOn σ N ∧ ∀ g ∈ N, pinProj (σ g) = g := by
  have key : ∀ s : Finset n, ∃ N : Set (orthogonalGroup n ℝ), IsOpen N ∧ 1 ∈ N ∧
      ∃ σ : orthogonalGroup n ℝ → Pin n, ContinuousOn σ N ∧
        ∀ g ∈ N, Fixes s g → pinProj (σ g) = g := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨univ, isOpen_univ, trivial, fun _ => 1, continuousOn_const,
        fun g _ hg => by rw [map_one, eq_one_of_fixes hg]⟩
    | insert k s hk ih =>
      obtain ⟨N, hN, h1N, σ, hσ, h⟩ := ih
      let a : orthogonalGroup n ℝ → n → ℝ := fun g => g.1 *ᵥ Pi.single k 1 + Pi.single k 1
      let τ : orthogonalGroup n ℝ → Pin n := fun g => pinVec (nvec (a g)) * pinVec (Pi.single k 1)
      let A : Set (orthogonalGroup n ℝ) := {g | a g ≠ 0}
      have ha : Continuous a :=
        (continuous_subtype_val.matrix_mulVec continuous_const).add continuous_const
      have hA : IsOpen A := isOpen_ne.preimage ha
      have hτ : ContinuousOn τ A :=
        (continuousOn_pinVec.comp (continuousOn_nvec.comp ha.continuousOn fun _ hg => hg)
          fun g hg => nvec_dot hg).mul continuousOn_const
      have hf : ContinuousOn (fun g => (pinProj (τ g))⁻¹ * g) A :=
        (continuous_pinProj.comp_continuousOn hτ).inv.mul continuousOn_id
      have h2 : (Pi.single k (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single k 1 = 1 := by simp
      have h1A : (1 : orthogonalGroup n ℝ) ∈ A := fun h0 => by
        have h3 := congrArg (fun v : n → ℝ => v ⬝ᵥ Pi.single k 1) h0
        simp [a] at h3
      have h1f : (pinProj (τ 1))⁻¹ * 1 = 1 := by
        refine eq_one_of_fixes fun i _ => ?_
        by_cases hik : i = k
        · subst hik
          exact fixes_plus (s := ∅) (Finset.notMem_empty i)
            (fun j _ => by rw [Submonoid.coe_one, one_mulVec]) h1A i (Finset.notMem_empty i)
        · exact fixes_plus (s := ∅) (Finset.notMem_empty k)
            (fun j _ => by rw [Submonoid.coe_one, one_mulVec]) h1A i (Finset.notMem_empty i)
      refine ⟨A ∩ (fun g => (pinProj (τ g))⁻¹ * g) ⁻¹' N, hf.isOpen_inter_preimage hA hN,
        ⟨h1A, ?_⟩, fun g => τ g * σ ((pinProj (τ g))⁻¹ * g), ?_, fun g hg hfix => ?_⟩
      · change (pinProj (τ 1))⁻¹ * 1 ∈ N
        rw [h1f]; exact h1N
      · exact (hτ.mono inter_subset_left).mul
          (hσ.comp (hf.mono inter_subset_left) fun g hg => hg.2)
      · rw [map_mul, h _ hg.2 (fixes_plus hk hfix hg.1), mul_inv_cancel_left]
  obtain ⟨N, h1, h2, σ, h3, h4⟩ := key Finset.univ
  exact ⟨N, h1, h2, σ, h3, fun g hg => h4 g hg fun i hi => absurd (Finset.mem_univ i) hi⟩

/-- The double cover `Pin(n) → O(n)`. -/
def pinCover (n : Type) [Fintype n] [DecidableEq n] :
    DoubleCover (Pin n) (orthogonalGroup n ℝ) where
  p := pinProj
  continuous_p := continuous_pinProj
  ε := pinEps
  ε_ne_one := pinEps_ne_one
  p_eq_one_iff := pinProj_eq_one_iff
  exists_local_section g₀ := by
    obtain ⟨N, hN, h1, σ, hσ, h⟩ := exists_section_near_one (n := n)
    obtain ⟨x, hx⟩ := pinProj_surjective g₀
    have hc : Continuous fun g : orthogonalGroup n ℝ => g₀⁻¹ * g :=
      continuous_const.mul continuous_id
    refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' N, hN.preimage hc, ?_, fun g => x * σ (g₀⁻¹ * g),
      continuousOn_const.mul (hσ.comp hc.continuousOn fun _ hg => hg), fun g hg => ?_⟩
    · change g₀⁻¹ * g₀ ∈ N
      rw [inv_mul_cancel]; exact h1
    · rw [map_mul, h _ hg, hx, mul_inv_cancel_left]

end

end HouseholderSeam
