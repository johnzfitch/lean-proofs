/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2), Corollary 8.2
and FIG. 1: the metaplectic group is a double cover, and the lifting problem up to isomorphism.

The file proves that `Mp(2r, ℝ)` is a topological group (the half space is locally compact, so the
evaluation `(φ, Z) ↦ φ(Z)` is continuous), that the projection to `Sp(2r, ℝ)` is a covering map
(`Mp.isCoveringMap_proj`), and that the two elements `1` and `ε` over `1` are joined by a path
(`Mp.joined_one_eps`), so that the cover is not the trivial one.

A local section of the projection chooses a square root of `det(CZ₀ + D)` at the base point `Z₀` for
the matrices near a given one and continues it along the segments from `Z₀` in the half space.

`MpStructure` is the lifting problem of FIG. 1 for principal bundles, where the lift is given only
up to an isomorphism of `Sp(2r, ℝ)`-bundles. Since the projection has local sections, this is the
same as a lift of the cocycle `ρ(g_{ij})` on some refinement (`mpStructure_iff_mpLifts`).
-/
import HouseholderSeam.MetaplecticLift
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace HouseholderSeam

noncomputable section

open Matrix Complex Set Topology

variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The half space is locally compact: it is open in the closed set of the symmetric matrices. -/
instance : LocallyCompactSpace (siegel n) := by
  have h1 : IsClosed {Z : Matrix n n ℂ | Zᵀ = Z} :=
    isClosed_eq (continuous_id.matrix_transpose) continuous_id
  let S : Set (n → ℝ) := Metric.sphere 0 1
  have h2 : IsOpen {Z : Matrix n n ℂ | ∀ v ∈ S, 0 < v ⬝ᵥ (Z.map Complex.im) *ᵥ v} := by
    refine isOpen_iff_mem_nhds.2 fun Z hZ => ?_
    refine (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : Continuous fun p : Matrix n n ℂ × (n → ℝ) =>
        p.2 ⬝ᵥ (p.1.map Complex.im) *ᵥ p.2 :=
      continuous_snd.dotProduct ((continuous_fst.matrix_map Complex.continuous_im).matrix_mulVec
        continuous_snd)
    exact (isOpen_Ioi.preimage hc).mem_nhds (hZ v hv)
  have h3 : siegel n = {Z : Matrix n n ℂ | ∀ v ∈ S, 0 < v ⬝ᵥ (Z.map Complex.im) *ᵥ v} ∩
      {Z : Matrix n n ℂ | Zᵀ = Z} := by
    ext Z
    constructor
    · rintro ⟨hs, hp⟩
      refine ⟨fun v hv => hp.dotProduct_mulVec_pos ?_, hs⟩
      rintro rfl
      simp [S] at hv
    · rintro ⟨hp, hs⟩
      refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
      · ext i j
        have := congrFun (congrFun hs i) j
        simp only [transpose_apply] at this
        simp [this]
      · have h4 : 0 < ‖x‖ := norm_pos_iff.2 hx
        have h5 := hp (‖x‖⁻¹ • x) (by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4.ne'])
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc] at h5
        rw [star_trivial]
        exact (mul_pos_iff_of_pos_left (mul_pos (inv_pos.2 h4) (inv_pos.2 h4))).1 h5
  have : LocallyCompactSpace (Matrix n n ℂ) :=
    inferInstanceAs (LocallyCompactSpace (n → n → ℂ))
  rw [h3]
  exact (h2.isLocallyClosed.inter h1.isLocallyClosed).locallyCompactSpace

lemma continuous_den₂ : Continuous fun p : symplecticGroup n ℝ × siegel n => den p.1 p.2 := by
  have h : Continuous fun p : symplecticGroup n ℝ × siegel n => cx p.1 :=
    (continuous_subtype_val.comp continuous_fst).matrix_map Complex.continuous_ofReal
  exact ((h.matrix_submatrix Sum.inr Sum.inl).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).add
    (h.matrix_submatrix Sum.inr Sum.inr)

lemma continuous_num₂ : Continuous fun p : symplecticGroup n ℝ × siegel n => num p.1 p.2 := by
  have h : Continuous fun p : symplecticGroup n ℝ × siegel n => cx p.1 :=
    (continuous_subtype_val.comp continuous_fst).matrix_map Complex.continuous_ofReal
  exact ((h.matrix_submatrix Sum.inl Sum.inl).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).add
    (h.matrix_submatrix Sum.inl Sum.inr)

/-- The action of `Sp(2r, ℝ)` on the half space is jointly continuous. -/
lemma continuous_act₂ : Continuous fun p : symplecticGroup n ℝ × siegel n => act p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_num₂.matrix_mul ?_) _
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine (continuousAt_matrix_inv _ ?_).comp continuous_den₂.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isUnit_den p.1 p.2.2).ne_zero

lemma continuous_inv_symplectic : Continuous fun M : symplecticGroup n ℝ => M⁻¹ := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
    continuous_const

lemma Mp.continuous_M : Continuous (Mp.M : Mp n → symplecticGroup n ℝ) := Mp.continuous_proj

/-- The evaluation `(x, Z) ↦ φ_x(Z)` is continuous. -/
lemma Mp.continuous_eval₂ : Continuous fun p : Mp n × siegel n => p.1.φ p.2 :=
  ((continuous_snd.comp isInducing_pair.continuous).comp continuous_fst).eval continuous_snd

/-- A map to `Mp(2r, ℝ)` is continuous if its two components are. -/
lemma Mp.continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Mp n} :
    Continuous f ↔ (Continuous fun x => (f x).M) ∧
      Continuous fun p : X × siegel n => (f p.1).φ p.2 := by
  constructor
  · intro h
    exact ⟨continuous_M.comp h, continuous_eval₂.comp ((h.comp continuous_fst).prodMk
      continuous_snd)⟩
  · rintro ⟨h1, h2⟩
    exact isInducing_pair.continuous_iff.2 (h1.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ h2))

lemma continuous_mul_symplectic :
    Continuous fun p : symplecticGroup n ℝ × symplecticGroup n ℝ => p.1 * p.2 :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)) _

lemma Mp.continuous_mul' : Continuous fun p : Mp n × Mp n => p.1 * p.2 := by
  have h1 : Continuous fun p : Mp n × Mp n => p.1.M := Mp.continuous_M.comp continuous_fst
  have h2 : Continuous fun p : Mp n × Mp n => p.2.M := Mp.continuous_M.comp continuous_snd
  have h3 : Continuous fun p : (Mp n × Mp n) × siegel n => act p.1.2.M p.2 :=
    (continuous_act₂.comp ((h2.comp continuous_fst).prodMk continuous_snd) :)
  have h4 : Continuous fun p : (Mp n × Mp n) × siegel n => p.1.1.φ (act p.1.2.M p.2) :=
    Mp.continuous_eval₂.comp ((continuous_fst.comp continuous_fst).prodMk h3)
  have h5 : Continuous fun p : (Mp n × Mp n) × siegel n => p.1.2.φ p.2 :=
    Mp.continuous_eval₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h6 : Continuous fun p : (Mp n × Mp n) × siegel n => (p.1.1 * p.1.2).φ p.2 := by
    have e : (fun p : (Mp n × Mp n) × siegel n => (p.1.1 * p.1.2).φ p.2) = fun p =>
      p.1.1.φ (act p.1.2.M p.2) * p.1.2.φ p.2 := funext fun p => Mp.mul_φ _ _ _
    rw [e]
    exact continuous_mul.comp (h4.prodMk h5)
  have h7 : Continuous fun p : Mp n × Mp n => (p.1 * p.2).M := by
    exact continuous_mul_symplectic.comp (h1.prodMk h2)
  exact Mp.continuous_iff.2 ⟨h7, h6⟩

lemma Mp.continuous_inv' : Continuous fun x : Mp n => x⁻¹ := by
  have h1 : Continuous fun x : Mp n => x.M⁻¹ :=
    continuous_inv_symplectic.comp Mp.continuous_M
  have h3 : Continuous fun p : Mp n × siegel n => act p.1.M⁻¹ p.2 :=
    (continuous_act₂.comp ((h1.comp continuous_fst).prodMk continuous_snd) :)
  have h4 : Continuous fun p : Mp n × siegel n => p.1.φ (act p.1.M⁻¹ p.2) :=
    Mp.continuous_eval₂.comp (continuous_fst.prodMk h3)
  have h5 : Continuous fun p : Mp n × siegel n => (p.1⁻¹).φ p.2 := by
    have e : (fun p : Mp n × siegel n => (p.1⁻¹).φ p.2) = fun p =>
      (p.1.φ (act p.1.M⁻¹ p.2))⁻¹ := funext fun p => Mp.inv_φ _ _
    rw [e]
    exact Continuous.inv₀ h4 fun p => p.1.ne_zero _
  exact Mp.continuous_iff.2 ⟨h1, h5⟩

/-- `Mp(2r, ℝ)` is a topological group. -/
instance : IsTopologicalGroup (Mp n) where
  continuous_mul := Mp.continuous_mul'
  continuous_inv := Mp.continuous_inv'

/-! ### Local sections -/

/-- The squaring map of `ℂ ∖ 0` is a covering map. -/
lemma sqCov : IsCoveringMap fun z : {z : ℂ // z ≠ 0} =>
    (⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩ : {z : ℂ // z ≠ 0}) :=
  isCoveringMap_npow 2 (by norm_num)

/-- The point `(1 - t) Z₀ + t Z` of the segment from the base point `Z₀` to `Z`. -/
def seg (t : unitInterval) (Z : siegel n) : siegel n :=
  ⟨(1 - t.1) • (basePt n).1 + t.1 • Z.1, convex_siegel (basePt n).2 Z.2
    (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩

lemma continuous_seg : Continuous fun p : unitInterval × siegel n => seg p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun p : unitInterval × siegel n => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub h).smul continuous_const).add
    (h.smul (continuous_subtype_val.comp continuous_snd))

lemma seg_zero (Z : siegel n) : seg 0 Z = basePt n := Subtype.ext (by simp [seg])
lemma seg_one (Z : siegel n) : seg 1 Z = Z := Subtype.ext (by simp [seg])

/-- A continuous square root `w` of `det(C Z₀ + D)` on a family of symplectic matrices extends to a
continuous square root of `det(CZ + D)` for all `Z` in the half space: it is continued along the
segments from the base point `Z₀`. -/
lemma exists_sqrt_family {N : Type*} [TopologicalSpace N] {M : N → symplecticGroup n ℝ}
    (hM : Continuous M) {w : N → ℂ} (hw : Continuous w)
    (h : ∀ a, w a ^ 2 = (den (M a) (basePt n)).det) :
    ∃ F : C(N × siegel n, ℂ), ∀ a Z, F (a, Z) ^ 2 = (den (M a) Z).det := by
  have hne : ∀ a (Z : siegel n), (den (M a) Z).det ≠ 0 := fun a Z =>
    (isUnit_den (M a) Z.2).ne_zero
  have hw0 : ∀ a, w a ≠ 0 := fun a h1 => by
    have h2 := h a
    rw [h1, zero_pow two_ne_zero] at h2
    exact hne _ _ h2.symm
  have h1 : Continuous fun p : unitInterval × (N × siegel n) => M p.2.1 :=
    hM.comp (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun p : unitInterval × (N × siegel n) => seg p.1 p.2.2 :=
    continuous_seg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have h3 : Continuous fun p : unitInterval × (N × siegel n) =>
      (den (M p.2.1) (seg p.1 p.2.2)).det := (continuous_den₂.comp (h1.prodMk h2)).matrix_det
  let f : C(N × siegel n, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨w p.1, hw0 p.1⟩, (hw.comp continuous_fst).subtype_mk _⟩
  let H : C(unitInterval × (N × siegel n), {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨_, hne p.2.1 (seg p.1 p.2.2)⟩, h3.subtype_mk _⟩
  have H0 : ∀ a, H (0, a) = ⟨(f a).1 ^ 2, pow_ne_zero 2 (f a).2⟩ := fun a => Subtype.ext (by
    change (den (M a.1) (seg 0 a.2)).det = _
    rw [seg_zero]; exact (h a.1).symm)
  refine ⟨⟨fun p => (sqCov.liftHomotopy H f H0 (1, p)).1, by fun_prop⟩, fun a Z => ?_⟩
  refine (congrArg Subtype.val (congrFun (sqCov.liftHomotopy_lifts H f H0) (1, (a, Z)))).trans ?_
  change (den (M a) (seg 1 Z)).det = _
  rw [seg_one]

/-- The projection `Mp(2r, ℝ) → Sp(2r, ℝ)` has continuous local sections: the square root of
`det(CZ + D)` is chosen at the base point near a given matrix, and it is continued along the
segments from the base point. -/
theorem Mp.exists_local_section (M₀ : symplecticGroup n ℝ) :
    ∃ N : Set (symplecticGroup n ℝ), IsOpen N ∧ M₀ ∈ N ∧
      ∃ s : symplecticGroup n ℝ → Mp n, ContinuousOn s N ∧ ∀ M ∈ N, (s M).M = M := by
  classical
  let d : symplecticGroup n ℝ → ℂ := fun M => (den M (basePt n)).det
  have hd : Continuous d :=
    (continuous_den₂.comp (continuous_id.prodMk continuous_const)).matrix_det
  have hd0 : ∀ M, d M ≠ 0 := fun M => (isUnit_den M (basePt n).2).ne_zero
  let N : Set (symplecticGroup n ℝ) := {M | d M / d M₀ ∈ slitPlane}
  have hN : IsOpen N := isOpen_slitPlane.preimage (hd.div_const _)
  have hM₀ : M₀ ∈ N := by
    change d M₀ / d M₀ ∈ slitPlane
    rw [div_self (hd0 _)]; exact one_mem_slitPlane
  -- the square root at the base point
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = d M₀ := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hw : ∀ M : N, ((d M.1 / d M₀) ^ (1 / 2 : ℂ) * z) ^ 2 = d M.1 := fun M => by
    rw [mul_pow, hz, ← Complex.cpow_nat_mul]
    norm_num
    exact div_mul_cancel₀ _ (hd0 _)
  have hwc : Continuous fun M : N => (d M.1 / d M₀) ^ (1 / 2 : ℂ) * z :=
    (((hd.comp continuous_subtype_val).div_const _).cpow continuous_const fun M => M.2).mul
      continuous_const
  obtain ⟨F, hF⟩ := exists_sqrt_family continuous_subtype_val hwc hw
  let s : N → Mp n := fun M => ⟨M.1, ⟨fun Z => F (M, Z), by fun_prop⟩, hF M⟩
  have hs : Continuous s := continuous_iff.2 ⟨continuous_subtype_val, F.continuous⟩
  refine ⟨N, hN, hM₀, fun M => if h : M ∈ N then s ⟨M, h⟩ else 1, ?_, fun M hM => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (hs.congr fun M => ?_)
    rw [domRestrict_apply, dite_eq_left M.2]
  · beta_reduce; rw [dite_eq_left hM]

lemma Mp.eps_pow_mul_M (k : ZMod 2) (y : Mp n) : (eps ^ k.val * y).M = y.M := by
  rcases z2_cases k with rfl | rfl
  · rw [ZMod.val_zero, pow_zero, one_mul]
  · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, mul_M]; exact one_mul _

lemma epsBit_eps_pow (k : ZMod 2) : epsBit (Mp.eps ^ k.val : Mp n) = k := by
  have h : ((Mp.eps ^ k.val : Mp n)).val = (pm k : ℂ) := by
    rcases z2_cases k with rfl | rfl
    · rw [ZMod.val_zero, pow_zero, pm_zero, ofReal_one]; rfl
    · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, pm_one, ofReal_neg, ofReal_one]; rfl
  rw [epsBit, h, sgnBit_pm]

/-- The bit of an element of the kernel `{1, ε}` is locally constant. -/
lemma continuousOn_epsBit : ContinuousOn (epsBit : Mp n → ZMod 2) {x | x.M = 1} := by
  refine cont1 half (continuousOn_log4.comp (Mp.continuous_eval _).continuousOn fun x hx => ?_)
  have h : x.M.1 = rhoMat 1 := (congrArg Subtype.val hx).trans fromBlocks_one.symm
  have h1 := (Mp.eq_const h).1
  rw [det_one, ofReal_one] at h1
  change x.val ^ 4 = 1
  rw [show 4 = 2 * 2 from rfl, pow_mul, h1, one_pow]

/-- The projection `Mp(2r, ℝ) → Sp(2r, ℝ)` is a covering map. By `Mp.eq_or_eq_eps_mul` its fibres
are the pairs `{x, εx}`, so it is a double cover. -/
theorem Mp.isCoveringMap_proj : IsCoveringMap (proj : Mp n → symplecticGroup n ℝ) := fun M₀ => by
  obtain ⟨N, hN, hM₀, s, hs, hs'⟩ := exists_local_section M₀
  have h1 : ∀ x : Mp n, x.M ∈ N → (x * (s x.M)⁻¹).M = 1 := fun x hx => by
    rw [mul_M, inv_M, hs' _ hx, mul_inv_cancel]
  have h2 : Continuous fun x : (proj ⁻¹' N : Set (Mp n)) => x.1 * (s x.1.M)⁻¹ :=
    continuous_subtype_val.mul (hs.comp_continuous (continuous_M.comp continuous_subtype_val)
      fun x => x.2).inv
  let H : (proj ⁻¹' N : Set (Mp n)) ≃ₜ N × ZMod 2 :=
    { toFun := fun x => (⟨x.1.M, x.2⟩, epsBit (x.1 * (s x.1.M)⁻¹))
      invFun := fun p => ⟨eps ^ p.2.val * s p.1, by
        change (_ * _ : Mp n).M ∈ N
        rw [eps_pow_mul_M, hs' _ p.1.2]; exact p.1.2⟩
      left_inv := fun x => Subtype.ext (by
        change eps ^ (epsBit _).val * s x.1.M = x.1
        rw [← epsBit_spec (h1 _ x.2), inv_mul_cancel_right])
      right_inv := fun p => by
        have h3 : (eps ^ p.2.val * s p.1.1).M = p.1.1 := by rw [eps_pow_mul_M, hs' _ p.1.2]
        have h4 : epsBit (eps ^ p.2.val * s p.1.1 * (s (eps ^ p.2.val * s p.1.1).M)⁻¹) = p.2 := by
          rw [h3, mul_inv_cancel_right, epsBit_eps_pow]
        exact Prod.ext (Subtype.ext h3) h4
      continuous_toFun := ((continuous_M.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuousOn_epsBit.comp_continuous h2 fun x => h1 _ x.2)
      continuous_invFun := by
        have h5 : Continuous fun p : N × ZMod 2 => (eps ^ p.2.val : Mp n) :=
          (continuous_of_discreteTopology (f := fun k : ZMod 2 => (eps ^ k.val : Mp n))).comp
            continuous_snd
        have h6 : Continuous fun p : N × ZMod 2 => s p.1.1 :=
          hs.comp_continuous (continuous_subtype_val.comp continuous_fst) fun p => p.1.2
        exact (h5.mul h6).subtype_mk _ }
  have h1 : IsEvenlyCovered (proj : Mp n → symplecticGroup n ℝ) M₀ (ZMod 2) :=
    ⟨inferInstance, N, hM₀, hN, hN.preimage continuous_proj, H, fun _ => rfl⟩
  exact h1.to_isEvenlyCovered_preimage

/-! ### The cover is not trivial -/

/-- The rotation by the angle `θ` in the coordinate plane `(p_i, q_i)`. -/
def rotMat (i : n) (θ : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (diagonal (Function.update 1 i (Real.cos θ)))
    (diagonal (Function.update 0 i (Real.sin θ))) (-diagonal (Function.update 0 i (Real.sin θ)))
    (diagonal (Function.update 1 i (Real.cos θ)))

lemma rotMat_mem (i : n) (θ : ℝ) : rotMat i θ ∈ symplecticGroup n ℝ := by
  rw [rotMat, SymplecticGroup.fromBlocks_mem_iff]
  simp only [diagonal_transpose, transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
    diagonal_mul_diagonal, sub_neg_eq_add, diagonal_add, ← diagonal_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_inj]; congr 1; funext j; ring
  · congr 1; funext j; ring
  · congr 1; funext j
    rcases eq_or_ne j i with rfl | h
    · simp only [Function.update_self]
      linear_combination Real.sin_sq_add_cos_sq θ
    · simp [Function.update_of_ne h]

/-- The rotation as an element of `Sp(2r, ℝ)`. -/
def rot (i : n) (θ : ℝ) : symplecticGroup n ℝ := ⟨rotMat i θ, rotMat_mem i θ⟩

lemma continuous_rot (i : n) : Continuous (rot i) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun θ => diagonal (Function.update (1 : n → ℝ) i (Real.cos θ)) :=
    (continuous_const.update i Real.continuous_cos).matrix_diagonal
  have h2 : Continuous fun θ => diagonal (Function.update (0 : n → ℝ) i (Real.sin θ)) :=
    (continuous_const.update i Real.continuous_sin).matrix_diagonal
  exact h1.matrix_fromBlocks h2 h2.neg h1

lemma den_rot (i : n) (θ : ℝ) : (den (rot i θ) (basePt n)).det = exp (-θ * I) := by
  have h : den (rot i θ) (basePt n) = diagonal (Function.update 1 i (exp (-θ * I))) := by
    rw [den, cx, show (rot i θ).1 = rotMat i θ from rfl, rotMat, fromBlocks_map,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    ext a b
    have hb : (basePt n).1 = I • 1 := rfl
    rw [hb, Matrix.mul_smul, Matrix.mul_one]
    rcases eq_or_ne a b with rfl | hab
    · rcases eq_or_ne a i with rfl | h
      · simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, Matrix.neg_apply,
          diagonal_apply_eq, Function.update_self, smul_eq_mul]
        rw [Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]; ring
      · simp [Function.update_of_ne h]
    · simp [diagonal_apply_ne _ hab]
  rw [h, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp

/-- The elements `1` and `ε` are joined by a path in `Mp(2r, ℝ)`, `r ≥ 1`, which lies over a full
turn in one coordinate plane. So the double cover is not the trivial one. -/
theorem Mp.joined_one_eps [Nonempty n] : Joined (1 : Mp n) eps := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have h0 : ∀ θ : ℝ, Real.cos θ = 1 → Real.sin θ = 0 → rot i θ = 1 := fun θ h1 h2 => by
    refine Subtype.ext ?_
    change rotMat i θ = 1
    rw [rotMat, h1, h2]
    have e1 : Function.update (1 : n → ℝ) i 1 = 1 := Function.update_eq_self i (1 : n → ℝ)
    have e2 : Function.update (0 : n → ℝ) i 0 = 0 := Function.update_eq_self i (0 : n → ℝ)
    rw [e1, e2]; simp
  let γ : C(unitInterval, symplecticGroup n ℝ) :=
    ⟨fun t => rot i (2 * Real.pi * t.1), (continuous_rot i).comp (by fun_prop)⟩
  have hγ0 : γ 0 = proj 1 := h0 _ (by simp) (by simp)
  let Γ := isCoveringMap_proj.liftPath γ 1 hγ0
  have hΓ : ∀ t, (Γ t).M = γ t := fun t => congrFun (isCoveringMap_proj.liftPath_lifts γ 1 hγ0) t
  have hΓ0 : Γ 0 = 1 := isCoveringMap_proj.liftPath_zero γ 1 hγ0
  -- the value at the base point is `e^{-iπt}`
  have h1 : ∀ t : unitInterval, (Γ t).val ^ 2 = exp (-(Real.pi * t.1 : ℝ) * I) ^ 2 := fun t => by
    rw [val, (Γ t).sq, hΓ]
    refine (den_rot i _).trans ?_
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h2 : ∀ t : unitInterval, (Γ t).val = exp (-(Real.pi * t.1 : ℝ) * I) := by
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq
      (f := fun t : unitInterval => (Γ t).val)
      (g := fun t => exp (-(Real.pi * t.1 : ℝ) * I))
      ((continuous_eval _).comp Γ.continuous).continuousOn
      (by fun_prop) (fun t _ => h1 t) (fun {t} _ => exp_ne_zero _) with h | h
    · exact fun t => h (mem_univ t)
    · have h3 : (Γ 0).val = -exp (-(Real.pi * (0 : unitInterval).1 : ℝ) * I) := h (mem_univ 0)
      rw [hΓ0] at h3
      have h4 : (1 : Mp n).val = 1 := rfl
      rw [h4] at h3
      norm_num at h3
  have h3 : Γ 1 = eps := by
    have h4 : (Γ 1).M = 1 := (hΓ 1).trans (h0 _ (by simp) (by simp))
    refine ((proj_eq_one_iff (Γ 1)).1 h4).resolve_left fun h5 => ?_
    have h6 := h2 1
    rw [h5] at h6
    have h7 : (1 : Mp n).val = 1 := rfl
    rw [h7] at h6
    simp [Complex.exp_neg, Complex.exp_pi_mul_I] at h6
    norm_num at h6
  exact ⟨⟨Γ, hΓ0, h3⟩⟩

/-! ### The lifting problem up to isomorphism -/

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A continuous map to `Sp(2r, ℝ)` on an open set `U` lifts to `Mp(2r, ℝ)` near every point. -/
lemma Mp.exists_local_lift {U : Set X} (hU : IsOpen U) {h : X → symplecticGroup n ℝ}
    (hh : ContinuousOn h U) {x : X} (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ l : X → Mp n, ContinuousOn l V ∧ ∀ y ∈ V, (l y).M = h y := by
  obtain ⟨N, hN, hxN, s, hs, hs'⟩ := exists_local_section (h x)
  refine ⟨U ∩ h ⁻¹' N, hh.isOpen_inter_preimage hU hN, ⟨hx, hxN⟩, inter_subset_left,
    fun y => s (h y), hs.comp (hh.mono inter_subset_left) fun y hy => hy.2, fun y hy => hs' _ hy.2⟩

/-- A metaplectic structure on the symplectic bundle `E ⊕ E`: a principal `Mp(2r, ℝ)`-bundle, given
by a continuous cocycle `m_{ij}` on a refinement of the cover, and an isomorphism of its image in
`Sp(2r, ℝ)` with the bundle of `ρ(g_{ij})`, given by continuous `h_i : W_i → Sp(2r, ℝ)` with
`h_i ρ(g_{ij}) = m_{ij} h_j`. This is the lifting problem of FIG. 1. -/
def MpStructure (T : OBundle X n) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → T.ι) (m : κ → κ → X → Mp n)
    (h : κ → X → symplecticGroup n ℝ), IsCover W ∧
    (∀ k, W k ⊆ T.U (r k)) ∧ (∀ i j, ContinuousOn (m i j) (W i ∩ W j)) ∧
    (∀ i j l x, x ∈ W i → x ∈ W j → x ∈ W l → m i j x * m j l x = m i l x) ∧
    (∀ i, ContinuousOn (h i) (W i)) ∧
    ∀ i j x, x ∈ W i → x ∈ W j →
      (h i x).1 * rhoMat (T.g (r i) (r j) x) = (m i j x).M.1 * (h j x).1

/-- The isomorphism can be removed from the lifting problem: `E ⊕ E` has a metaplectic structure iff
`ρ(g_{ij})` lifts to a cocycle with values in `Mp(2r, ℝ)` on some refinement. -/
theorem mpStructure_iff_mpLifts (T : OBundle X n) : MpStructure T ↔ MpLifts T := by
  constructor
  · rintro ⟨κ, W, r, m, h, hW, hr, hm, hc, hh, hiso⟩
    have key : ∀ x, ∃ (k : κ) (V : Set X), IsOpen V ∧ x ∈ V ∧ V ⊆ W k ∧
        ∃ l : X → Mp n, ContinuousOn l V ∧ ∀ y ∈ V, (l y).M = h k y := fun x => by
      obtain ⟨k, hk⟩ := hW.exists_mem x
      obtain ⟨V, h1, h2, h3, h4⟩ := Mp.exists_local_lift (hW.isOpen k) (hh k) hk
      exact ⟨k, V, h1, h2, h3, h4⟩
    choose k V hVo hxV hVW l hl hl' using key
    refine ⟨X, V, fun x => r (k x), fun a b x => (l a x)⁻¹ * m (k a) (k b) x * l b x,
      ⟨hVo, fun x => ⟨x, hxV x⟩⟩, fun a => (hVW a).trans (hr _), fun a b => ?_,
      fun a b x ha hb => ?_, fun a b c x ha hb hc' => ?_⟩
    · exact (((hl a).mono inter_subset_left).inv.mul ((hm _ _).mono
        (inter_subset_inter (hVW a) (hVW b)))).mul ((hl b).mono inter_subset_right)
    · have e1 := hiso _ _ x (hVW a ha) (hVW b hb)
      rw [Mp.mul_M, Mp.mul_M, Mp.inv_M, hl' a x ha, hl' b x hb, mul_assoc, Submonoid.coe_mul,
        Submonoid.coe_mul, ← e1, ← Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
        Submonoid.coe_one, Matrix.one_mul]
    · beta_reduce
      rw [← hc _ (k b) _ x (hVW a ha) (hVW b hb) (hVW c hc')]
      group
  · rintro ⟨κ, W, r, m, hW, hr, hm, hl, hc⟩
    refine ⟨κ, W, r, m, fun _ _ => 1, hW, hr, hm, hc, fun _ => continuousOn_const,
      fun i j x hi hj => ?_⟩
    rw [hl i j x hi hj, Submonoid.coe_one, Matrix.one_mul, Matrix.mul_one]

/-- **Proposition 3.1(2)**: `E ⊕ E` has a metaplectic structure iff `w₁(E) ⌣ w₁(E) = 0`. -/
theorem mpStructure_iff (T : OBundle X n) : MpStructure T ↔ T.w1.sq = 0 :=
  (mpStructure_iff_mpLifts T).trans (mpLifts_iff T)

/-- **Corollary 8.2** and FIG. 1: over the space of reflectors the symplectic bundle `λ ⊕ λ` has a
metaplectic structure iff `m ≤ 2`. -/
theorem axis_mpStructure_iff {m : ℕ} (F : Framing (axis m) Unit) :
    MpStructure F.toOBundle ↔ m ≤ 2 :=
  (mpStructure_iff_mpLifts _).trans (axis_mpLifts_iff F)

end

end HouseholderSeam
