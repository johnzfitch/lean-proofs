/-
"Softmax Beyond the Simplex", the spin factors `V_m = ℝ ⊕ ℝ^m`: Example 2.1, the row of Table 1 and
Example 8.2 (the radial `tanh`).

For a finite-dimensional real inner product space `V ≠ 0`, of dimension `m`, the space `ℝ ⊕ V` with
`(a, u) ∘ (b, v) = (ab + ⟨u, v⟩, a v + b u)` and `⟨(a, u), (b, v)⟩ = 2 (ab + ⟨u, v⟩)` is a Euclidean
Jordan algebra with its canonical trace form. It has rank two and multiplicity `m - 1`, and it is
simple exactly for `m ≥ 2`. The eigenvalues of `(a, u)` are `a ± ‖u‖`, the state space is the ball
of radius `1/2`, and the Gibbs chart is a radial `tanh`. Its automorphisms are the linear isometries
of `V`.
-/
import GibbsChart.CanonicalTrace
import GibbsChart.Dimension
import GibbsChart.Frameless
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The spin factor `ℝ ⊕ V`. -/
def Spin : Type _ := ℝ × V

noncomputable instance : AddCommGroup (Spin V) := inferInstanceAs (AddCommGroup (ℝ × V))
noncomputable instance : Module ℝ (Spin V) := inferInstanceAs (Module ℝ (ℝ × V))

/-- The element `(a, u)`. -/
def Spin.mk (a : ℝ) (u : V) : Spin V := (a, u)

omit [InnerProductSpace ℝ V] in
lemma Spin.mk_add (a b : ℝ) (u v : V) : mk a u + mk b v = mk (a + b) (u + v) := rfl
lemma Spin.smul_mk (t a : ℝ) (u : V) : t • mk a u = mk (t * a) (t • u) := rfl
omit [InnerProductSpace ℝ V] in
lemma Spin.mk_sub (a b : ℝ) (u v : V) : mk a u - mk b v = mk (a - b) (u - v) := rfl
omit [InnerProductSpace ℝ V] in
lemma Spin.mk_zero : (mk 0 0 : Spin V) = 0 := rfl
omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
lemma Spin.mk_inj {a b : ℝ} {u v : V} : mk a u = mk b v ↔ a = b ∧ u = v := Prod.ext_iff
omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
lemma Spin.exists_mk (x : Spin V) : ∃ a u, x = mk a u := ⟨x.1, x.2, rfl⟩

/-- The inner product `2 (ab + ⟨u, v⟩)`. -/
@[instance_reducible] noncomputable def Spin.core : InnerProductSpace.Core ℝ (Spin V) where
  inner x y := 2 * (x.1 * y.1 + ⟪x.2, y.2⟫_ℝ)
  conj_inner_symm x y := by rw [RCLike.conj_to_real, real_inner_comm, mul_comm y.1]
  re_inner_nonneg x := by
    change 0 ≤ 2 * (x.1 * x.1 + ⟪x.2, x.2⟫_ℝ)
    have h1 := mul_self_nonneg x.1
    have h2 := real_inner_self_nonneg (x := x.2)
    linarith
  add_left x y z := by
    change 2 * ((x.1 + y.1) * z.1 + ⟪x.2 + y.2, z.2⟫_ℝ) = _
    rw [inner_add_left]; ring
  smul_left x y t := by
    change 2 * ((t * x.1) * y.1 + ⟪t • x.2, y.2⟫_ℝ) = t * (2 * (x.1 * y.1 + ⟪x.2, y.2⟫_ℝ))
    rw [inner_smul_left, RCLike.conj_to_real]; ring
  definite x h := by
    change 2 * (x.1 * x.1 + ⟪x.2, x.2⟫_ℝ) = 0 at h
    have h1 := mul_self_nonneg x.1
    have h2 := real_inner_self_nonneg (x := x.2)
    exact Prod.ext (mul_self_eq_zero.1 (by linarith)) (inner_self_eq_zero (𝕜 := ℝ).1 (by linarith))

open Spin

noncomputable instance : NormedAddCommGroup (Spin V) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ (Spin V) := .ofCore core.toCore

/-- The canonical trace form of `V_m`: `⟨(a, u), (b, v)⟩ = 2 (ab + ⟨u, v⟩)`. -/
theorem Spin.inner_mk (a b : ℝ) (u v : V) : ⟪mk a u, mk b v⟫_ℝ = 2 * (a * b + ⟪u, v⟫_ℝ) := rfl

/-- The product `(a, u) ∘ (b, v) = (ab + ⟨u, v⟩, a v + b u)`. -/
noncomputable def Spin.mulL : Spin V →ₗ[ℝ] Spin V →ₗ[ℝ] Spin V :=
  LinearMap.mk₂ ℝ (fun x y => mk (x.1 * y.1 + ⟪x.2, y.2⟫_ℝ) (x.1 • y.2 + y.1 • x.2))
    (fun x y z => mk_inj.2 ⟨by
      change (x.1 + y.1) * z.1 + ⟪x.2 + y.2, z.2⟫_ℝ =
        (x.1 * z.1 + ⟪x.2, z.2⟫_ℝ) + (y.1 * z.1 + ⟪y.2, z.2⟫_ℝ)
      rw [inner_add_left]; ring, by
      change (x.1 + y.1) • z.2 + z.1 • (x.2 + y.2) =
        (x.1 • z.2 + z.1 • x.2) + (y.1 • z.2 + z.1 • y.2)
      module⟩)
    (fun t x y => mk_inj.2 ⟨by
      change (t * x.1) * y.1 + ⟪t • x.2, y.2⟫_ℝ = t * (x.1 * y.1 + ⟪x.2, y.2⟫_ℝ)
      rw [inner_smul_left, RCLike.conj_to_real]; ring, by
      change (t * x.1) • y.2 + y.1 • (t • x.2) = t • (x.1 • y.2 + y.1 • x.2)
      module⟩)
    (fun x y z => mk_inj.2 ⟨by
      change x.1 * (y.1 + z.1) + ⟪x.2, y.2 + z.2⟫_ℝ =
        (x.1 * y.1 + ⟪x.2, y.2⟫_ℝ) + (x.1 * z.1 + ⟪x.2, z.2⟫_ℝ)
      rw [inner_add_right]; ring, by
      change x.1 • (y.2 + z.2) + (y.1 + z.1) • x.2 =
        (x.1 • y.2 + y.1 • x.2) + (x.1 • z.2 + z.1 • x.2)
      module⟩)
    (fun t x y => mk_inj.2 ⟨by
      change x.1 * (t * y.1) + ⟪x.2, t • y.2⟫_ℝ = t * (x.1 * y.1 + ⟪x.2, y.2⟫_ℝ)
      rw [inner_smul_right]; ring, by
      change x.1 • (t • y.2) + (t * y.1) • x.2 = t • (x.1 • y.2 + y.1 • x.2)
      module⟩)

lemma Spin.mulL_mk (a b : ℝ) (u v : V) :
    mulL (mk a u) (mk b v) = mk (a * b + ⟪u, v⟫_ℝ) (a • v + b • u) := rfl

/-- The spin factor is a Euclidean Jordan algebra. -/
noncomputable instance : EuclideanJordan (Spin V) where
  L := mulL
  e := mk 1 0
  comm' x y := by
    obtain ⟨a, u, rfl⟩ := exists_mk x
    obtain ⟨b, v, rfl⟩ := exists_mk y
    rw [mulL_mk, mulL_mk, mul_comm, real_inner_comm, add_comm (a • v)]
  one' x := by
    obtain ⟨a, u, rfl⟩ := exists_mk x
    rw [mulL_mk]; simp
  jordan' x y := by
    obtain ⟨a, u, rfl⟩ := exists_mk x
    obtain ⟨b, v, rfl⟩ := exists_mk y
    simp only [mulL_mk, mk_inj, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    exact ⟨by ring, by module⟩
  symm' x y z := by
    obtain ⟨a, u, rfl⟩ := exists_mk x
    obtain ⟨b, v, rfl⟩ := exists_mk y
    obtain ⟨c, w, rfl⟩ := exists_mk z
    simp only [mulL_mk, inner_mk, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_comm u v]
    ring

/-- The product of `V_m`: `(a, u) ∘ (b, v) = (ab + ⟨u, v⟩, a v + b u)`. -/
theorem Spin.jmul_mk (a b : ℝ) (u v : V) :
    mk a u ∘ⱼ mk b v = mk (a * b + ⟪u, v⟫_ℝ) (a • v + b • u) := rfl

lemma Spin.e_eq : (e : Spin V) = mk 1 0 := rfl

/-- `tr (a, u) = 2a`. -/
theorem Spin.tr_mk (a : ℝ) (u : V) : tr (mk a u) = 2 * a := by
  rw [tr, e_eq, inner_mk, inner_zero_right]; ring

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (Spin V) :=
  inferInstanceAs (FiniteDimensional ℝ (ℝ × V))

/-- `dim V_m = m + 1`. -/
theorem Spin.finrank_eq [FiniteDimensional ℝ V] : finrank ℝ (Spin V) = finrank ℝ V + 1 := by
  change finrank ℝ (ℝ × V) = _
  rw [finrank_prod, finrank_self, add_comm]

/-! ### Frames and the spectrum -/

/-- The idempotent `(1, w)/2` of a unit vector `w`. -/
noncomputable def Spin.pt (w : V) : Spin V := mk (1 / 2) ((1 / 2 : ℝ) • w)

lemma Spin.isPrim_pt {w : V} (hw : ‖w‖ = 1) : IsPrim (pt w) := by
  have h1 : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  refine isPrim_of_line ?_ (fun h => ?_) fun x hx => ?_
  · change pt w ∘ⱼ pt w = pt w
    rw [pt, jmul_mk, inner_smul_left, inner_smul_right, h1, mk_inj, RCLike.conj_to_real]
    exact ⟨by norm_num, by module⟩
  · rw [pt, ← mk_zero, mk_inj] at h; norm_num at h
  · obtain ⟨b, v, rfl⟩ := exists_mk x
    rw [pt, jmul_mk, mk_inj] at hx
    refine ⟨2 * b, ?_⟩
    rw [pt, smul_mk, mk_inj]
    exact ⟨by ring, by linear_combination (norm := module) (-2 : ℝ) • hx.2⟩

/-- The Jordan frame `((1, w)/2, (1, -w)/2)` of a unit vector `w`. -/
noncomputable def Spin.frameOf (w : V) (hw : ‖w‖ = 1) : Frame (Spin V) (Fin 2) where
  c := ![pt w, pt (-w)]
  prim i := by
    have h1 := isPrim_pt hw
    have h2 : IsPrim (pt (-w)) := isPrim_pt (by rw [norm_neg, hw])
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [h1, h2]
  orth i j hij := by
    have h1 : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have h2 : pt w ∘ⱼ pt (-w) = 0 := by
      rw [pt, pt, jmul_mk, inner_smul_left, inner_smul_right, inner_neg_right, h1, ← mk_zero,
        mk_inj, RCLike.conj_to_real]
      exact ⟨by norm_num, by module⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    · exact h2
    · exact (jcomm _ _).trans h2
  sum_eq := by
    rw [Fin.sum_univ_two]
    change pt w + pt (-w) = e
    rw [pt, pt, mk_add, e_eq, mk_inj]
    exact ⟨by norm_num, by module⟩

lemma Spin.frameOf_diag (w : V) (hw : ‖w‖ = 1) (a : Fin 2 → ℝ) :
    (frameOf w hw).diag a = mk ((a 0 + a 1) / 2) (((a 0 - a 1) / 2) • w) := by
  rw [Frame.diag_def, Fin.sum_univ_two]
  change a 0 • pt w + a 1 • pt (-w) = _
  rw [pt, pt, smul_mk, smul_mk, mk_add, mk_inj]
  exact ⟨by ring, by module⟩

lemma Spin.exists_unit [Nontrivial V] (u : V) : ∃ w : V, ‖w‖ = 1 ∧ u = ‖u‖ • w := by
  rcases eq_or_ne u 0 with rfl | hu
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨‖v‖⁻¹ • v, ?_, by rw [norm_zero, zero_smul]⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  · refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]

/-- The eigenvalues of `(a, u)` are `a ± ‖u‖`, with the frame `(1, ±u/‖u‖)/2` for `u ≠ 0` and any
frame for `u = 0`. -/
theorem Spin.spectral_mk {a : ℝ} {u w : V} (hw : ‖w‖ = 1) (hu : u = ‖u‖ • w) :
    mk a u = (frameOf w hw).diag ![a + ‖u‖, a - ‖u‖] := by
  rw [frameOf_diag, mk_inj]
  change a = (a + ‖u‖ + (a - ‖u‖)) / 2 ∧ u = ((a + ‖u‖ - (a - ‖u‖)) / 2) • w
  refine ⟨by ring, ?_⟩
  rw [show (a + ‖u‖ - (a - ‖u‖)) / 2 = ‖u‖ by ring, ← hu]

variable [FiniteDimensional ℝ V] [Nontrivial V]

/-- `2 (ab + ⟨u, v⟩)` is the canonical trace form. -/
instance : TraceForm (Spin V) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw, -⟩ := exists_unit v
  have h1 : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  refine traceForm_of_frame (frameOf w hw) fun i => ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change ⟪pt w, pt w⟫_ℝ = 1
    rw [pt, inner_mk, inner_smul_left, inner_smul_right, h1, RCLike.conj_to_real]; norm_num
  · change ⟪pt (-w), pt (-w)⟫_ℝ = 1
    rw [pt, inner_mk, inner_smul_left, inner_smul_right, inner_neg_neg, h1, RCLike.conj_to_real]
    norm_num

instance : Nontrivial (Spin V) := inferInstanceAs (Nontrivial (ℝ × V))

/-- The spin factor has rank two. -/
theorem Spin.rank_eq : rank (Spin V) = 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw, -⟩ := exists_unit v
  exact (card_eq_rank (frameOf w hw)).symm

/-- The Peirce block of every Jordan frame has dimension `m - 1`. -/
theorem Spin.finrank_blk (F : Frame (Spin V) (Fin 2)) :
    finrank ℝ (F.blk 0 1) + 1 = finrank ℝ V := by
  have h := F.finrank_eq
  have h1 : ∑ p : Pair (Fin 2), finrank ℝ (F.blk p.1.1 p.1.2) = finrank ℝ (F.blk 0 1) := by
    rw [Finset.sum_eq_single ⟨(0, 1), by decide⟩]
    · rintro ⟨⟨i, j⟩, hij⟩ - h
      exfalso; apply h
      have hij' : i < j := hij
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      rfl
    · exact fun h => absurd (mem_univ _) h
  rw [h1, finrank_eq, Fintype.card_fin] at h
  omega

/-- The spin factor `V_m` is simple exactly for `m ≥ 2`. -/
theorem Spin.isSimple_iff : IsSimple (Spin V) ↔ 2 ≤ finrank ℝ V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw, -⟩ := exists_unit v
  have h := finrank_blk (frameOf w hw)
  constructor
  · intro hs
    have := (hs.finrank_blk (frameOf w hw) (zero_ne_one (α := Fin 2)) (zero_ne_one (α := Fin 2))).2
    omega
  · intro h2
    have h3 : (frameOf w hw).blk 0 1 ≠ ⊥ := fun h3 => by
      rw [h3, finrank_bot] at h; omega
    refine isSimple_of_connected (frameOf w hw) fun i j => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact .refl
    · refine .single ⟨hij, ?_⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      · exact h3
      · rwa [Frame.blk_comm]

/-- The boundary case: `V_1 ≅ ℝ²` is simplicial. -/
theorem Spin.isSimplicial_iff : IsSimplicial (Spin V) ↔ finrank ℝ V = 1 := by
  have h := (frameless_iff (J := Spin V)).out 2 6
  rw [← h, finrank_eq, rank_eq]; omega

/-! ### The cone, the state space and the chart -/

/-- The closed cone is the solid Lorentz cone `‖u‖ ≤ a`. -/
theorem Spin.mem_cone_iff {a : ℝ} {u : V} : mk a u ∈ cone (Spin V) ↔ ‖u‖ ≤ a := by
  obtain ⟨w, hw, hu⟩ := exists_unit u
  rw [spectral_mk hw hu, Frame.diag_mem_cone, Fin.forall_fin_two]
  change 0 ≤ a + ‖u‖ ∧ 0 ≤ a - ‖u‖ ↔ _
  have := norm_nonneg u
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

/-- The open cone is `‖u‖ < a`. -/
theorem Spin.mem_ocone_iff {a : ℝ} {u : V} : mk a u ∈ ocone (Spin V) ↔ ‖u‖ < a := by
  obtain ⟨w, hw, hu⟩ := exists_unit u
  rw [spectral_mk hw hu, Frame.diag_mem_ocone, Fin.forall_fin_two]
  change 0 < a + ‖u‖ ∧ 0 < a - ‖u‖ ↔ _
  have := norm_nonneg u
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

/-- The state space is the closed ball of radius `1/2`, at height `1/2`. -/
theorem Spin.state_eq : state (Spin V) = {x | ∃ v : V, ‖v‖ ≤ 1 / 2 ∧ x = mk (1 / 2) v} := by
  ext x
  obtain ⟨a, u, rfl⟩ := exists_mk x
  rw [state, Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_cone_iff, tr_mk]
  constructor
  · rintro ⟨h1, h2⟩
    have : a = 1 / 2 := by linarith
    exact ⟨u, by rwa [← this], by rw [this]⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨rfl, rfl⟩ := mk_inj.1 h
    exact ⟨hv, by norm_num⟩

/-- The open state space is the open ball of radius `1/2`, at height `1/2`. -/
theorem Spin.stateO_eq : stateO (Spin V) = {x | ∃ v : V, ‖v‖ < 1 / 2 ∧ x = mk (1 / 2) v} := by
  ext x
  obtain ⟨a, u, rfl⟩ := exists_mk x
  rw [stateO, Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_ocone_iff, tr_mk]
  constructor
  · rintro ⟨h1, h2⟩
    have : a = 1 / 2 := by linarith
    exact ⟨u, by rwa [← this], by rw [this]⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨rfl, rfl⟩ := mk_inj.1 h
    exact ⟨hv, by norm_num⟩

/-- The primitive idempotents, that is the extreme states, are the `(1, w)/2` with `w` in the unit
sphere of `V`. -/
theorem Spin.isPrim_iff_exists {x : Spin V} : IsPrim x ↔ ∃ w : V, ‖w‖ = 1 ∧ x = pt w := by
  constructor
  · intro hx
    obtain ⟨a, u, rfl⟩ := exists_mk x
    have h1 := hx.tr
    have h2 := TraceForm.prim_norm _ hx
    rw [tr_mk] at h1
    have ha : a = 1 / 2 := by linarith
    rw [inner_mk, real_inner_self_eq_norm_sq, ha] at h2
    refine ⟨(2 : ℝ) • u, ?_, ?_⟩
    · rw [norm_smul, Real.norm_ofNat]
      have h3 : (2 * ‖u‖) ^ 2 = 1 := by linarith
      have h4 := norm_nonneg u
      nlinarith
    · rw [pt, mk_inj, smul_smul]; exact ⟨ha, by norm_num⟩
  · rintro ⟨w, hw, rfl⟩
    exact isPrim_pt hw

/-- `exp (a, u) = e^a (cosh ρ, (sinh ρ / ρ) u)` with `ρ = ‖u‖`; at `u = 0` the second entry is
zero. -/
theorem Spin.jexp_mk (a : ℝ) (u : V) : jexp (mk a u) =
    Real.exp a • mk (Real.cosh ‖u‖) ((Real.sinh ‖u‖ / ‖u‖) • u) := by
  obtain ⟨w, hw, hu⟩ := exists_unit u
  rw [spectral_mk hw hu, jexp_diag, frameOf_diag, smul_mk, mk_inj]
  change (Real.exp (a + ‖u‖) + Real.exp (a - ‖u‖)) / 2 = _ ∧
    ((Real.exp (a + ‖u‖) - Real.exp (a - ‖u‖)) / 2) • w = _
  rw [Real.exp_add, sub_eq_add_neg a, Real.exp_add, Real.cosh_eq, Real.sinh_eq]
  refine ⟨by ring, ?_⟩
  rcases eq_or_ne ‖u‖ 0 with h | h
  · rw [norm_eq_zero.1 h]; simp
  · conv_rhs => rw [hu]
    rw [norm_smul, norm_norm, hw, mul_one, smul_smul, smul_smul]
    congr 1
    field_simp

/-- Example 8.2: `Γ(a, u) = (1/2, (tanh ρ / (2ρ)) u)` with `ρ = ‖u‖`, and
`Γ(a, 0) = (1/2, 0) = e/2`. -/
theorem Spin.gibbs_mk (a : ℝ) (u : V) :
    gibbs (mk a u) = mk (1 / 2) ((Real.tanh ‖u‖ / (2 * ‖u‖)) • u) ∧
      gibbs (mk a (0 : V)) = (1 / 2 : ℝ) • e := by
  have key : ∀ u : V, gibbs (mk a u) = mk (1 / 2) ((Real.tanh ‖u‖ / (2 * ‖u‖)) • u) := by
    intro u
    have h1 := (Real.cosh_pos ‖u‖).ne'
    have h2 := (Real.exp_pos a).ne'
    rw [gibbs, normalize, jexp_mk, smul_mk, tr_mk, smul_mk, mk_inj, smul_smul, smul_smul,
      Real.tanh_eq_sinh_div_cosh]
    refine ⟨by field_simp, ?_⟩
    congr 1
    rcases eq_or_ne ‖u‖ 0 with h | h
    · rw [h]; simp
    · field_simp
  refine ⟨key u, ?_⟩
  rw [key 0, smul_zero, e_eq, smul_mk, smul_zero, mul_one]

/-! ### The automorphism group -/

/-- A linear isometry of `V` acts by automorphisms. -/
noncomputable def Spin.ofIso (φ : V ≃ₗᵢ[ℝ] V) : JAut (Spin V) :=
  ⟨(LinearEquiv.refl ℝ ℝ).prodCongr φ.toLinearEquiv, mem_autGroup.2 fun x y => by
    obtain ⟨a, u, rfl⟩ := exists_mk x
    obtain ⟨b, v, rfl⟩ := exists_mk y
    change mk (a * b + ⟪u, v⟫_ℝ) (φ (a • v + b • u)) =
      mk (a * b + ⟪φ u, φ v⟫_ℝ) (a • φ v + b • φ u)
    rw [φ.inner_map_map, map_add, map_smul, map_smul]⟩

omit [FiniteDimensional ℝ V] [Nontrivial V] in
lemma Spin.ofIso_mk (φ : V ≃ₗᵢ[ℝ] V) (a : ℝ) (u : V) : (ofIso φ).1 (mk a u) = mk a (φ u) := rfl

/-- `Aut(V_m) = O(m)`: every automorphism is `(a, u) ↦ (a, φ u)` for a unique linear isometry
`φ`. -/
theorem Spin.aut_eq (g : JAut (Spin V)) : ∃! φ : V ≃ₗᵢ[ℝ] V, g = ofIso φ := by
  have hV : ∀ (g : JAut (Spin V)) (u : V), g.1 (mk 0 u) = mk 0 (g.1 (mk 0 u)).2 := fun g u => by
    have h1 := g.tr_map (mk 0 u)
    obtain ⟨b, v, hv⟩ := exists_mk (g.1 (mk 0 u))
    rw [hv, tr_mk, tr_mk] at h1
    rw [hv, mk_inj]
    exact ⟨by linarith, rfl⟩
  have hinv : ∀ (g : JAut (Spin V)) (u : V),
      ((g⁻¹).1 (mk 0 (g.1 (mk 0 u)).2)).2 = u := fun g u => by
    rw [← hV]
    have : (g⁻¹).1 (g.1 (mk 0 u)) = mk 0 u := g.1.symm_apply_apply _
    rw [this]; rfl
  let φ : V ≃ₗᵢ[ℝ] V :=
    { toFun := fun u => (g.1 (mk 0 u)).2
      map_add' := fun u v => by
        have : (mk 0 (u + v) : Spin V) = mk 0 u + mk 0 v := by rw [mk_add, add_zero]
        rw [this, map_add]; rfl
      map_smul' := fun t u => by
        have : (mk 0 (t • u) : Spin V) = t • mk 0 u := by rw [smul_mk, mul_zero]
        rw [this, map_smul]; rfl
      invFun := fun u => ((g⁻¹).1 (mk 0 u)).2
      left_inv := hinv g
      right_inv := fun u => by
        have := hinv g⁻¹ u
        rwa [inv_inv] at this
      norm_map' := fun u => by
        have h1 := g.inner_map_map (mk 0 u) (mk 0 u)
        rw [hV, inner_mk, inner_mk, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
        have h2 : ‖(g.1 (mk 0 u)).2‖ ^ 2 = ‖u‖ ^ 2 := by linarith
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2 }
  have hφ : ∀ u, φ u = (g.1 (mk 0 u)).2 := fun u => rfl
  refine ⟨φ, Subtype.ext (LinearEquiv.ext fun x => ?_), fun ψ hψ => ?_⟩
  · obtain ⟨a, u, rfl⟩ := exists_mk x
    rw [ofIso_mk, hφ]
    have h1 : (mk a u : Spin V) = a • e + mk 0 u := by
      rw [e_eq, smul_mk, mk_add, mk_inj]; simp
    rw [h1, map_add, map_smul, g.map_e, hV, e_eq, smul_mk, mk_add, mk_inj]
    simp [mk]
  · refine LinearIsometryEquiv.ext fun u => ?_
    rw [hφ, hψ, ofIso_mk]; rfl

end GibbsChart
