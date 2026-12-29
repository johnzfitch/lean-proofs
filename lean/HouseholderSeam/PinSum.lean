/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2), the Whitney
formula for `w₂`: the groups `Pin(n)` and `Pin(n')` in `Pin(n ⊕ n')`.

The inclusions of the two summands `ℝ^n` and `ℝ^{n'}` in `ℝ^n ⊕ ℝ^{n'}` give homomorphisms
`pinL` and `pinR` of the groups `Pin`. The file proves that `y x` lies over `diag(g, g')` if `x`
lies over `g` and `y` over `g'` (`pinProj_mul`), and that `x y = ± y x`, where the sign is `-1` iff
both determinants are `-1` (`pin_comm`). An element of `Pin(n)` over a matrix of determinant `-1` is
odd in the Clifford algebra, and odd elements of the two summands anticommute because orthogonal
vectors do.
-/
import HouseholderSeam.PinCover
import HouseholderSeam.Bundle

namespace HouseholderSeam

noncomputable section

open Matrix CliffordAlgebra Set Topology

variable {n n' : Type} [Fintype n] [Fintype n']

/-! ### The Clifford algebras of the two summands -/

/-- The inclusion `ℝ^n → ℝ^n ⊕ ℝ^{n'}`. -/
def isoL (n n' : Type) [Fintype n] [Fintype n'] : qf n →qᵢ qf (n ⊕ n') where
  toFun v := Sum.elim v 0
  map_add' v w := by ext (i | i) <;> simp
  map_smul' r v := by ext (i | i) <;> simp
  map_app' v := by simp [qf_apply, dotProduct]

/-- The inclusion `ℝ^{n'} → ℝ^n ⊕ ℝ^{n'}`. -/
def isoR (n n' : Type) [Fintype n] [Fintype n'] : qf n' →qᵢ qf (n ⊕ n') where
  toFun v := Sum.elim 0 v
  map_add' v w := by ext (i | i) <;> simp
  map_smul' r v := by ext (i | i) <;> simp
  map_app' v := by simp [qf_apply, dotProduct]

/-- The inclusion `Cl(ℝ^n) → Cl(ℝ^n ⊕ ℝ^{n'})`. -/
def clL (n n' : Type) [Fintype n] [Fintype n'] : Cl n →ₐ[ℝ] Cl (n ⊕ n') :=
  CliffordAlgebra.map (isoL n n')

/-- The inclusion `Cl(ℝ^{n'}) → Cl(ℝ^n ⊕ ℝ^{n'})`. -/
def clR (n n' : Type) [Fintype n] [Fintype n'] : Cl n' →ₐ[ℝ] Cl (n ⊕ n') :=
  CliffordAlgebra.map (isoR n n')

lemma clL_cvec (v : n → ℝ) : clL n n' (cvec v) = cvec (Sum.elim v 0) := map_apply_ι _ _
lemma clR_cvec (v : n' → ℝ) : clR n n' (cvec v) = cvec (Sum.elim 0 v) := map_apply_ι _ _

lemma clL_involute (x : Cl n) : clL n n' (involute x) = involute (clL n n' x) := by
  have h : (clL n n').comp involute = involute.comp (clL n n') := by
    ext v
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    rw [involute_ι, map_neg, clL_cvec, involute_ι]
  exact DFunLike.congr_fun h x

lemma clR_involute (x : Cl n') : clR n n' (involute x) = involute (clR n n' x) := by
  have h : (clR n n').comp involute = involute.comp (clR n n') := by
    ext v
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    rw [involute_ι, map_neg, clR_cvec, involute_ι]
  exact DFunLike.congr_fun h x

/-- `x̂ w = w x` for `x` in the first algebra and a vector `w` of the second summand. -/
lemma clL_act (x : Cl n) (w : n' → ℝ) :
    clL n n' (involute x) * cvec (Sum.elim 0 w) = cvec (Sum.elim 0 w) * clL n n' x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | ι v =>
    rw [involute_ι, map_neg, clL_cvec, neg_mul, cvec_anticomm (by simp [dotProduct]), neg_neg]
  | mul a b ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, map_mul, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, add_mul, ha, hb, map_add, mul_add]

/-- `x̂ w = w x` for `x` in the second algebra and a vector `w` of the first summand. -/
lemma clR_act (x : Cl n') (w : n → ℝ) :
    clR n n' (involute x) * cvec (Sum.elim w 0) = cvec (Sum.elim w 0) * clR n n' x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | ι v =>
    rw [involute_ι, map_neg, clR_cvec, neg_mul, cvec_anticomm (by simp [dotProduct]), neg_neg]
  | mul a b ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, map_mul, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, add_mul, ha, hb, map_add, mul_add]

/-- An even element of the first algebra commutes with the second algebra. -/
lemma clL_mul_clR_even {x : Cl n} (hx : involute x = x) (y : Cl n') :
    clL n n' x * clR n n' y = clR n n' y * clL n n' x := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι v =>
    have h := clL_act x v
    rwa [hx, ← clR_cvec] at h
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, add_mul]

/-- For an odd element `x` of the first algebra `x y = ŷ x`, for all `y` in the second algebra. -/
lemma clL_mul_clR_odd {x : Cl n} (hx : involute x = -x) (y : Cl n') :
    clL n n' x * clR n n' y = clR n n' (involute y) * clL n n' x := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | ι v =>
    have h := clL_act x v
    rw [hx, map_neg, neg_mul, neg_eq_iff_eq_neg, ← clR_cvec] at h
    rw [h, involute_ι, map_neg, neg_mul]
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]

/-! ### The homomorphisms `Pin(n) → Pin(n ⊕ n')` -/

/-- The inclusion `Pin(n) → Pin(n ⊕ n')`. -/
def pinL (n n' : Type) [Fintype n] [Fintype n'] : Pin n →* Pin (n ⊕ n') :=
  ((Units.map (clL n n' : Cl n →* Cl (n ⊕ n'))).comp (Pin n).subtype).codRestrict _ fun x => by
    obtain ⟨x, hx⟩ := x
    change Units.map _ x ∈ _
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨v, h, rfl⟩
      · refine Subgroup.subset_closure (Or.inl (Units.ext ?_))
        change clL n n' (-1) = -1
        rw [map_neg, map_one]
      · refine Subgroup.subset_closure (Or.inr ⟨Sum.elim v 0, by simpa [dotProduct] using h,
          Units.ext (clL_cvec v)⟩)
    | one => rw [map_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact inv_mem hx

/-- The inclusion `Pin(n') → Pin(n ⊕ n')`. -/
def pinR (n n' : Type) [Fintype n] [Fintype n'] : Pin n' →* Pin (n ⊕ n') :=
  ((Units.map (clR n n' : Cl n' →* Cl (n ⊕ n'))).comp (Pin n').subtype).codRestrict _ fun x => by
    obtain ⟨x, hx⟩ := x
    change Units.map _ x ∈ _
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨v, h, rfl⟩
      · refine Subgroup.subset_closure (Or.inl (Units.ext ?_))
        change clR n n' (-1) = -1
        rw [map_neg, map_one]
      · refine Subgroup.subset_closure (Or.inr ⟨Sum.elim 0 v, by simpa [dotProduct] using h,
          Units.ext (clR_cvec v)⟩)
    | one => rw [map_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact inv_mem hx

lemma pinL_val (x : Pin n) :
    ((pinL n n' x : (Cl (n ⊕ n'))ˣ) : Cl (n ⊕ n')) = clL n n' (x : (Cl n)ˣ) := rfl
lemma pinR_val (x : Pin n') :
    ((pinR n n' x : (Cl (n ⊕ n'))ˣ) : Cl (n ⊕ n')) = clR n n' (x : (Cl n')ˣ) := rfl

lemma continuous_pinL : Continuous (pinL n n') :=
  Continuous.subtype_mk ((Continuous.units_map _ (continuous_of_cl (clL n n').toLinearMap)).comp
    continuous_subtype_val) _

lemma continuous_pinR : Continuous (pinR n n') :=
  Continuous.subtype_mk ((Continuous.units_map _ (continuous_of_cl (clR n n').toLinearMap)).comp
    continuous_subtype_val) _

lemma pinL_eps : pinL n n' pinEps = pinEps :=
  Subtype.ext (Units.ext (by rw [pinL_val]; change clL n n' (-1) = -1; rw [map_neg, map_one]))

lemma pinR_eps : pinR n n' pinEps = pinEps :=
  Subtype.ext (Units.ext (by rw [pinR_val]; change clR n n' (-1) = -1; rw [map_neg, map_one]))

variable [DecidableEq n] [DecidableEq n']

lemma pinCover_e_map {f : Pin n →* Pin n'} (hf : f pinEps = pinEps) (k : ZMod 2) :
    f ((pinCover n).e k) = (pinCover n').e k := by
  rw [DoubleCover.e, map_pow]; exact congrArg (· ^ k.val) hf

/-- `y x` lies over `diag(g, g')` if `x` lies over `g` and `y` lies over `g'`. -/
lemma pinProj_mul (x : Pin n) (y : Pin n') :
    (pinProj (pinR n n' y * pinL n n' x)).1 = fromBlocks (pinProj x).1 0 0 (pinProj y).1 := by
  refine pinProj_eq fun w => ?_
  have h1 := (pinSpec x).act (w ∘ Sum.inl)
  have h2 := (pinSpec y).act (w ∘ Sum.inr)
  have hw : w = Sum.elim (w ∘ Sum.inl) (0 : n' → ℝ) + Sum.elim (0 : n → ℝ) (w ∘ Sum.inr) := by
    ext (i | i) <;> simp
  have e1 : involute (clL n n' (x : (Cl n)ˣ)) * cvec (Sum.elim (w ∘ Sum.inl) 0) =
      cvec (Sum.elim ((pinProj x).1 *ᵥ (w ∘ Sum.inl)) 0) * clL n n' (x : (Cl n)ˣ) := by
    rw [← clL_involute, ← clL_cvec, ← clL_cvec, ← map_mul, ← map_mul, h1]
  have e2 : involute (clR n n' (y : (Cl n')ˣ)) * cvec (Sum.elim 0 (w ∘ Sum.inr)) =
      cvec (Sum.elim 0 ((pinProj y).1 *ᵥ (w ∘ Sum.inr))) * clR n n' (y : (Cl n')ˣ) := by
    rw [← clR_involute, ← clR_cvec, ← clR_cvec, ← map_mul, ← map_mul, h2]
  have e3 : involute (clL n n' (x : (Cl n)ˣ)) * cvec (Sum.elim 0 (w ∘ Sum.inr)) =
      cvec (Sum.elim 0 (w ∘ Sum.inr)) * clL n n' (x : (Cl n)ˣ) := by
    rw [← clL_involute, clL_act]
  have e4 : ∀ v : n → ℝ, involute (clR n n' (y : (Cl n')ˣ)) * cvec (Sum.elim v 0) =
      cvec (Sum.elim v 0) * clR n n' (y : (Cl n')ˣ) := fun v => by
    rw [← clR_involute, clR_act]
  have hg : fromBlocks (pinProj x).1 0 0 (pinProj y).1 *ᵥ w =
      Sum.elim ((pinProj x).1 *ᵥ (w ∘ Sum.inl)) (0 : n' → ℝ) +
        Sum.elim (0 : n → ℝ) ((pinProj y).1 *ᵥ (w ∘ Sum.inr)) := by
    rw [fromBlocks_mulVec]; ext (i | i) <;> simp
  change involute (clR n n' (y : (Cl n')ˣ) * clL n n' (x : (Cl n)ˣ)) * cvec w =
    cvec _ * (clR n n' (y : (Cl n')ˣ) * clL n n' (x : (Cl n)ˣ))
  rw [hg, map_mul, map_add, add_mul]
  conv_lhs => rw [hw]
  rw [map_add, mul_add, mul_assoc, e1, mul_assoc, e3, ← mul_assoc, ← mul_assoc, e4, e2, mul_assoc,
    mul_assoc]

/-- The exponent of the determinant of the matrix under an element of `Pin(n)`. -/
def pinBit (x : Pin n) : ZMod 2 := sb (pinProj x).1.det

/-- Elements over matrices of determinant `-1` in the two summands anticommute, and all other pairs
commute: `x y = (-1)^{a b} y x`, where `(-1)^a` and `(-1)^b` are the determinants. -/
theorem pin_comm (x : Pin n) (y : Pin n') :
    pinL n n' x * pinR n n' y =
      (pinCover (n ⊕ n')).e (pinBit x * pinBit y) * (pinR n n' y * pinL n n' x) := by
  have hx := (pinSpec x).parity
  have hy := (pinSpec y).parity
  refine Subtype.ext (Units.ext ?_)
  change clL n n' (x : (Cl n)ˣ) * clR n n' (y : (Cl n')ˣ) =
    (((pinCover (n ⊕ n')).e (pinBit x * pinBit y) : (Cl (n ⊕ n'))ˣ) : Cl (n ⊕ n')) *
      (clR n n' (y : (Cl n')ˣ) * clL n n' (x : (Cl n)ˣ))
  have h0 : (((pinCover (n ⊕ n')).e 0 : (Cl (n ⊕ n'))ˣ) : Cl (n ⊕ n')) = 1 := by
    rw [DoubleCover.e_zero]; rfl
  have h1 : (((pinCover (n ⊕ n')).e 1 : (Cl (n ⊕ n'))ˣ) : Cl (n ⊕ n')) = -1 := by
    rw [DoubleCover.e_one]; rfl
  rcases det_orth (pinProj x).2 with h | h
  · rw [h, one_smul] at hx
    rw [clL_mul_clR_even hx, pinBit, h, sb_of_pos one_pos, zero_mul, h0, one_mul]
  · rw [h, neg_one_smul] at hx
    have hb : pinBit x = 1 := by rw [pinBit, h, sb_of_neg (by norm_num)]
    rw [clL_mul_clR_odd hx, hy, hb, one_mul]
    rcases det_orth (pinProj y).2 with h' | h'
    · rw [pinBit, h', sb_of_pos one_pos, h0, one_mul, one_smul]
    · rw [pinBit, h', sb_of_neg (by norm_num), h1, neg_one_smul, map_neg, neg_mul, neg_mul, one_mul]

end

end HouseholderSeam
