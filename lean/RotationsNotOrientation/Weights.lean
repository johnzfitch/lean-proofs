/-
"Rotation Maps and Copying", Theorem 3.4 (single-offset limit), the general statement: a trilinear
form `T` on `V` that is invariant under `e^{tX}`, used on every slot.

`T` is extended to the complexification `ℂ ⊗ V`. On weight vectors `u`, `v`, `w` of `X` with
weights `λ₁`, `λ₂`, `λ₃` the term `T(u, e^{xX} v, e^{yX} w)` is `T(u, v, w) e^{i(λ₂x + λ₃y)}`, and
`T(u, v, w) ≠ 0` forces `λ₁ + λ₂ + λ₃ = 0`. For a bounded group the weight vectors span `ℂ ⊗ V`, so
all scores are sums of single-offset functions if and only if every nonzero term has a zero weight
(`singleOffset_iff_weights`). A term with three nonzero weights makes the score of generic inputs
escape (`generic_of_weights`). At integer positions the same holds with "zero" replaced by
"`≡ 0 (mod 2π)`" (`term_singleOffset_int_iff`, `singleOffset_int_iff_weights`).
-/
import RotationsNotOrientation.Offsets
import RotationsNotOrientation.Semisimple

namespace RotationsNotOrientation

open NormedSpace TensorProduct

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The complexified form -/

/-- A real linear map into a complex vector space, extended to the complexification. This is
real linear in the map. -/
noncomputable def liftCx (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup E]
    [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] :
    (V →ₗ[ℝ] E) →ₗ[ℝ] (Cx V →ₗ[ℂ] E) where
  toFun f := f.liftBaseChange ℂ
  map_add' f g := by ext v; simp
  map_smul' r f := by ext v; simp

lemma liftCx_tmul {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
    (f : V →ₗ[ℝ] E) (a : ℂ) (v : V) : liftCx V E f (a ⊗ₜ v) = a • f v :=
  LinearMap.liftBaseChange_tmul ..

/-- The complex trilinear extension of `T` to `ℂ ⊗ V`. -/
noncomputable def Tri.cx (T : Tri V) : Cx V →ₗ[ℂ] Cx V →ₗ[ℂ] Cx V →ₗ[ℂ] ℂ :=
  liftCx V _ (liftCx V _ ∘ₗ LinearMap.llcomp ℝ V (V →ₗ[ℝ] ℝ) (Cx V →ₗ[ℂ] ℂ)
    (liftCx V ℂ ∘ₗ LinearMap.llcomp ℝ V ℝ ℂ Complex.ofRealCLM.toLinearMap) ∘ₗ T)

lemma Tri.cx_tmul (T : Tri V) (a b c : ℂ) (u v w : V) :
    T.cx (a ⊗ₜ u) (b ⊗ₜ v) (c ⊗ₜ w) = a * b * c * T u v w := by
  simp only [Tri.cx, liftCx_tmul, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.llcomp_apply, smul_eq_mul]
  simp
  ring

/-- To prove a statement that is closed under complex linear combinations for all vectors of
`ℂ ⊗ V`, it is enough to prove it for the real vectors `1 ⊗ v`. -/
lemma cx_induction {p : Cx V → Prop} (h1 : ∀ v : V, p (1 ⊗ₜ v))
    (ha : ∀ u v, p u → p v → p (u + v)) (hs : ∀ (a : ℂ) u, p u → p (a • u)) (u : Cx V) : p u := by
  induction u using TensorProduct.inductionOn with
  | tmul a v =>
    have : a ⊗ₜ[ℝ] v = a • ((1 : ℂ) ⊗ₜ[ℝ] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]; exact hs a _ (h1 v)
  | add u v hu hv => exact ha u v hu hv

/-- Stabilizer maps of `T` stabilize the complexified form. -/
lemma Tri.cx_stab {T : Tri V} {A B C : V →L[ℝ] V} (h : (A, B, C) ∈ Stab T) (u v w : Cx V) :
    T.cx (cxMap A u) (cxMap B v) (cxMap C w) = T.cx u v w := by
  induction u using cx_induction with
  | h1 u =>
    induction v using cx_induction with
    | h1 v =>
      induction w using cx_induction with
      | h1 w => simp only [cxMap_tmul, Tri.cx_tmul]; rw [h u v w]
      | ha w w' hw hw' => simp only [map_add, hw, hw']
      | hs a w hw => simp only [map_smul, hw]
    | ha v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
    | hs a v hv => simp only [map_smul, LinearMap.smul_apply, hv]
  | ha u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | hs a u hu => simp only [map_smul, LinearMap.smul_apply, hu]

/-! ### Terms -/

variable [FiniteDimensional ℝ V] {T : Tri V} {X : V →L[ℝ] V}

/-- **Theorem 3.4**: each nonzero term of `T` in the weight spaces of `X` has weights with
`λ₁ + λ₂ + λ₃ = 0`. -/
theorem weight_sum_zero (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    {l₁ l₂ l₃ : ℝ} {u v w : Cx V} (hu : IsWeightVec X l₁ u) (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (hne : T.cx u v w ≠ 0) : l₁ + l₂ + l₃ = 0 := by
  by_contra h
  have hh0 : 0 < 1 / |l₁ + l₂ + l₃| := by positivity
  refine exp_ne_one h hh0 (by rw [mul_one_div, div_self (abs_ne_zero.2 h)]) ?_
  set t := 1 / |l₁ + l₂ + l₃|
  have h1 := Tri.cx_stab (hT t) u v w
  rw [hu.exp, hv.exp, hw.exp] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 : Complex.exp (Complex.I * ((l₁ + l₂ + l₃ : ℝ) * t)) =
      Complex.exp (Complex.I * (l₁ * t)) * Complex.exp (Complex.I * (l₂ * t)) *
        Complex.exp (Complex.I * (l₃ * t)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2]
  refine (mul_eq_zero.1 ?_).resolve_right hne
  linear_combination h1

/-- **Theorem 3.4**: a term with weights `(λ₁, λ₂, λ₃)` contributes the phase
`e^{i(λ₂ x + λ₃ y)}`. -/
theorem weight_phase (T : Tri V) {l₂ l₃ : ℝ} (u : Cx V) {v w : Cx V} (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (x y : ℝ) :
    T.cx u (cxMap (exp (x • X)) v) (cxMap (exp (y • X)) w) = T.cx u v w * phase l₂ l₃ x y := by
  rw [hv.exp, hw.exp, phase, mul_add, Complex.exp_add]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Theorem 3.4**: a nonzero term is a sum of single-offset functions if and only if some
`λ_k` is zero. -/
theorem term_singleOffset_iff
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    {l₁ l₂ l₃ : ℝ} {u v w : Cx V} (hu : IsWeightVec X l₁ u) (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (hne : T.cx u v w ≠ 0) :
    SingleOffset (fun x y : ℝ => T.cx u (cxMap (exp (x • X)) v) (cxMap (exp (y • X)) w)) ↔
      l₁ = 0 ∨ l₂ = 0 ∨ l₃ = 0 := by
  rw [← phase_singleOffset_iff (weight_sum_zero hT hu hv hw hne)]
  simp only [weight_phase T u hv hw]
  constructor
  · intro h
    have := h.const_mul (T.cx u v w)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using this
  · exact fun h => h.const_mul _

/-- **Theorem 3.4** at integer positions ("Integer positions"): a nonzero term is a sum of
single-offset functions of integer offsets if and only if some `λ_k ≡ 0 (mod 2π)`. -/
theorem term_singleOffset_int_iff
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    {l₁ l₂ l₃ : ℝ} {u v w : Cx V} (hu : IsWeightVec X l₁ u) (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (hne : T.cx u v w ≠ 0) :
    SingleOffset (fun x y : ℤ =>
        T.cx u (cxMap (exp ((x : ℝ) • X)) v) (cxMap (exp ((y : ℝ) • X)) w)) ↔
      IsZeroMod l₁ ∨ IsZeroMod l₂ ∨ IsZeroMod l₃ := by
  have h0 := weight_sum_zero hT hu hv hw hne
  rw [← phase_singleOffset_int_iff (h0 ▸ isZeroMod_zero)]
  simp only [weight_phase T u hv hw]
  constructor
  · intro h
    have := h.const_mul (T.cx u v w)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using this
  · exact fun h => h.const_mul _

/-! ### Scores -/

/-- If a term of `T` is not zero and the triple difference of its phase is not zero, then some real
inputs have a score with a nonzero triple difference. -/
lemma exists_tripleDiff_ne {l₂ l₃ s : ℝ} {u v w : Cx V} (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (hne : T.cx u v w ≠ 0) (hs : tripleDiff s (phase l₂ l₃) 0 0 ≠ 0) :
    ∃ q k k' : V, tripleDiff s
      (fun x y : ℝ => T q (exp (x • X) k) (exp (y • X) k')) 0 0 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ u v w : Cx V, tripleDiff s (fun x y : ℝ =>
      T.cx u (cxMap (exp (x • X)) v) (cxMap (exp (y • X)) w)) 0 0 = 0 := by
    intro u v w
    induction u using cx_induction with
    | h1 u =>
      induction v using cx_induction with
      | h1 v =>
        induction w using cx_induction with
        | h1 w =>
          have := congrArg (fun r : ℝ => (r : ℂ)) (hcon u v w)
          simp only [tripleDiff, cxMap_tmul, Tri.cx_tmul, one_mul] at this ⊢
          exact_mod_cast this
        | ha w w' hw hw' =>
          simp only [tripleDiff, map_add] at hw hw' ⊢
          linear_combination hw + hw'
        | hs a w hw =>
          simp only [tripleDiff, map_smul, smul_eq_mul] at hw ⊢
          linear_combination a * hw
      | ha v v' hv hv' =>
        simp only [tripleDiff, map_add, LinearMap.add_apply] at hv hv' ⊢
        linear_combination hv + hv'
      | hs a v hv =>
        simp only [tripleDiff, map_smul, LinearMap.smul_apply, smul_eq_mul] at hv ⊢
        linear_combination a * hv
    | ha u u' hu hu' =>
      simp only [tripleDiff, map_add, LinearMap.add_apply] at hu hu' ⊢
      linear_combination hu + hu'
    | hs a u hu =>
      simp only [tripleDiff, map_smul, LinearMap.smul_apply, smul_eq_mul] at hu ⊢
      linear_combination a * hu
  have h5 : tripleDiff s (fun x y : ℝ =>
      T.cx u (cxMap (exp (x • X)) v) (cxMap (exp (y • X)) w)) 0 0 =
      T.cx u v w * tripleDiff s (phase l₂ l₃) 0 0 := by
    simp only [weight_phase T u hv hw, tripleDiff]; ring
  exact mul_ne_zero hne hs (h5 ▸ key u v w)

/-- For a bounded group `e^{tX}` the score is a sum of single-offset functions if every nonzero term
is. The offsets are taken in a group `G` with a map `ι` to `ℝ`, for real and for integer
positions. -/
lemma singleOffset_of_terms {G : Type*} [AddCommGroup G] (ι : G → ℝ)
    (hb : BoundedMap fun t => exp (t • X))
    (h : ∀ (l₁ l₂ l₃ : ℝ) (u v w : Cx V), IsWeightVec X l₁ u → IsWeightVec X l₂ v →
      IsWeightVec X l₃ w → T.cx u v w ≠ 0 → SingleOffset fun x y : G => phase l₂ l₃ (ι x) (ι y))
    (q k k' : V) :
    SingleOffset fun x y : G => T q (exp (ι x • X) k) (exp (ι y • X) k') := by
  rw [← singleOffset_ofReal]
  have hspan : ∀ u : Cx V, u ∈ Submodule.span ℂ {u : Cx V | ∃ lam : ℝ, IsWeightVec X lam u} :=
    fun u => by rw [span_weightVec hb]; trivial
  have key : ∀ u v w : Cx V, SingleOffset fun x y : G =>
      T.cx u (cxMap (exp (ι x • X)) v) (cxMap (exp (ι y • X)) w) := by
    intro u v w
    induction hspan u using Submodule.span_induction with
    | mem u hu =>
      induction hspan v using Submodule.span_induction with
      | mem v hv =>
        induction hspan w using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨l₁, hu⟩ := hu
          obtain ⟨l₂, hv⟩ := hv
          obtain ⟨l₃, hw⟩ := hw
          simp only [weight_phase T u hv hw]
          by_cases hne : T.cx u v w = 0
          · simp only [hne, zero_mul]
            exact SingleOffset.zero
          · exact (h l₁ l₂ l₃ u v w hu hv hw hne).const_mul _
        | zero => simpa only [map_zero] using SingleOffset.zero
        | add w w' _ _ hw hw' => simpa only [map_add] using hw.add hw'
        | smul a w _ hw => simpa only [map_smul, smul_eq_mul] using hw.const_mul a
      | zero => simpa only [map_zero, LinearMap.zero_apply] using SingleOffset.zero
      | add v v' _ _ hv hv' => simpa only [map_add, LinearMap.add_apply] using hv.add hv'
      | smul a v _ hv =>
        simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using hv.const_mul a
    | zero => simpa only [map_zero, LinearMap.zero_apply] using SingleOffset.zero
    | add u u' _ _ hu hu' => simpa only [map_add, LinearMap.add_apply] using hu.add hu'
    | smul a u _ hu =>
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using hu.const_mul a
  simpa only [cxMap_tmul, Tri.cx_tmul, one_mul] using
    key ((1 : ℂ) ⊗ₜ q) ((1 : ℂ) ⊗ₜ k) ((1 : ℂ) ⊗ₜ k')

variable [CompleteSpace V]

/-- `X` and `T` have a nonzero term with three nonzero weights. -/
def HasEscapingTerm (T : Tri V) (X : V →L[ℝ] V) : Prop :=
  ∃ (l₁ l₂ l₃ : ℝ) (u v w : Cx V), IsWeightVec X l₁ u ∧ IsWeightVec X l₂ v ∧ IsWeightVec X l₃ w ∧
    T.cx u v w ≠ 0 ∧ l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ l₃ ≠ 0

/-- `X` and `T` have a nonzero term none of whose weights is a multiple of `2π`. -/
def HasEscapingTermInt (T : Tri V) (X : V →L[ℝ] V) : Prop :=
  ∃ (l₁ l₂ l₃ : ℝ) (u v w : Cx V), IsWeightVec X l₁ u ∧ IsWeightVec X l₂ v ∧ IsWeightVec X l₃ w ∧
    T.cx u v w ≠ 0 ∧ ¬ IsZeroMod l₁ ∧ ¬ IsZeroMod l₂ ∧ ¬ IsZeroMod l₃

omit [FiniteDimensional ℝ V] in
/-- The score of the group `e^{tX}`, reduced to the query position `0`. -/
lemma score_exp_iff (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (q k k' : V) :
    ScoreSingleOffset T (OnePar.exp X) (OnePar.exp X) (OnePar.exp X) q k k' ↔
      SingleOffset fun x y : ℝ => T q (exp (x • X) k) (exp (y • X) k') :=
  scoreSingleOffset_iff (OnePar.map_zero _)
    ((relative_iff_stab T (OnePar.exp X) (OnePar.exp X) (OnePar.exp X)).2 hT) q k k'

omit [FiniteDimensional ℝ V] in
/-- The same at integer positions. -/
lemma score_exp_int_iff (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (q k k' : V) :
    ScoreSingleOffset T (fun n : ℤ => OnePar.exp X n) (fun n => OnePar.exp X n)
        (fun n => OnePar.exp X n) q k k' ↔
      SingleOffset fun x y : ℤ => T q (exp ((x : ℝ) • X) k) (exp ((y : ℝ) • X) k') :=
  scoreSingleOffset_iff (A := fun n : ℤ => (OnePar.exp X n : V →L[ℝ] V))
    (by rw [Int.cast_zero, OnePar.map_zero])
    ((relative_iff_stab T (OnePar.exp X) (OnePar.exp X) (OnePar.exp X)).2 hT).int q k k'

/-- **Theorem 3.4**, consequence for the score: a term with three nonzero weights makes the score
escape the sums of single-offset functions, for generic inputs. -/
theorem generic_of_weights (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (h : HasEscapingTerm T X) :
    ForGenericInputs fun q k k' =>
      ¬ ScoreSingleOffset T (OnePar.exp X) (OnePar.exp X) (OnePar.exp X) q k k' := by
  obtain ⟨l₁, l₂, l₃, u, v, w, hu, hv, hw, hne, h1, h2, h3⟩ := h
  have h0 := weight_sum_zero hT hu hv hw hne
  obtain ⟨s, hs⟩ := exists_step h2 h3 fun h23 => h1 (by linarith)
  simp only [score_exp_iff hT]
  obtain ⟨q, k, k', hq⟩ := exists_tripleDiff_ne hv hw hne (hs 0 0)
  exact generic_of_ne s 0 0 hq

/-- **Theorem 3.4**, consequence for the score, both directions: for a bounded group `e^{tX}` that
stabilizes `T`, the scores of all inputs are sums of single-offset functions if and only if every
nonzero term of `T` in the weight spaces of `X` has a zero weight. -/
theorem singleOffset_iff_weights
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (hb : BoundedMap fun t => exp (t • X)) :
    (∀ q k k', ScoreSingleOffset T (OnePar.exp X) (OnePar.exp X) (OnePar.exp X) q k k') ↔
      ¬ HasEscapingTerm T X := by
  constructor
  · intro h hE
    exact (generic_of_weights hT hE).not_forall h
  · intro hE q k k'
    rw [score_exp_iff hT]
    refine singleOffset_of_terms id hb (fun l₁ l₂ l₃ u v w hu hv hw hne => ?_) q k k'
    refine (phase_singleOffset_iff (weight_sum_zero hT hu hv hw hne)).2 ?_
    by_contra h0
    push Not at h0
    exact hE ⟨l₁, l₂, l₃, u, v, w, hu, hv, hw, hne, h0⟩

/-- **Theorem 3.4** at integer positions, consequence for the score: a term none of whose weights is
a multiple of `2π` makes the score at integer positions escape, for generic inputs. -/
theorem generic_of_weights_int
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (h : HasEscapingTermInt T X) :
    ForGenericInputs fun q k k' => ¬ ScoreSingleOffset T (fun n : ℤ => OnePar.exp X n)
      (fun n => OnePar.exp X n) (fun n => OnePar.exp X n) q k k' := by
  obtain ⟨l₁, l₂, l₃, u, v, w, hu, hv, hw, hne, h1, h2, h3⟩ := h
  have h0 := weight_sum_zero hT hu hv hw hne
  have h23 : ¬ IsZeroMod (l₂ + l₃) := fun ⟨n, hn⟩ => h1 ⟨-n, by push_cast; linarith⟩
  simp only [score_exp_int_iff hT]
  obtain ⟨q, k, k', hq⟩ := exists_tripleDiff_ne hv hw hne (tripleDiff_phase_one h2 h3 h23 0 0)
  refine generic_of_ne (1 : ℤ) 0 0 (u := q) (v := k) (w := k') ?_
  have := tripleDiff_int (fun x y : ℝ => T q (exp (x • X) k) (exp (y • X) k')) 0 0
  rw [Int.cast_zero] at this
  exact this.trans_ne hq

/-- **Theorem 3.4** at integer positions, both directions: for a bounded group `e^{tX}` that
stabilizes `T`, the scores of all inputs at integer positions are sums of single-offset functions if
and only if every nonzero term has a weight `λ_k ≡ 0 (mod 2π)`. -/
theorem singleOffset_int_iff_weights
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (hb : BoundedMap fun t => exp (t • X)) :
    (∀ q k k', ScoreSingleOffset T (fun n : ℤ => OnePar.exp X n) (fun n => OnePar.exp X n)
      (fun n => OnePar.exp X n) q k k') ↔ ¬ HasEscapingTermInt T X := by
  constructor
  · intro h hE
    exact (generic_of_weights_int hT hE).not_forall h
  · intro hE q k k'
    rw [score_exp_int_iff hT]
    refine singleOffset_of_terms (fun n : ℤ => (n : ℝ)) hb
      (fun l₁ l₂ l₃ u v w hu hv hw hne => ?_) q k k'
    have h0 := weight_sum_zero hT hu hv hw hne
    refine (phase_singleOffset_int_iff (h0 ▸ isZeroMod_zero)).2 ?_
    by_contra h0
    push Not at h0
    exact hE ⟨l₁, l₂, l₃, u, v, w, hu, hv, hw, hne, h0⟩

end RotationsNotOrientation
