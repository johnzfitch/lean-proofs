/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 5.20 (the compact factor is trivial if and only if the two elements have a common
Jordan frame) and Proposition 5.21 (the canonical transport between the fibers of the bundle of
frames over the cone).

The homogeneous spaces of Proposition 5.21 are treated as sets with a group action:
`Str₊/F₄ ≃ Ω`, `F₄/H ≃ {Jordan frames}` for the pointwise stabilizer `H` of the diagonal frame, and
the orbit of the diagonal frame under `Str₊`, which is `Str₊/H`, is mapped to `Ω` by the sum of the
three elements, with the Jordan frames as the fiber over the unit. The dimensions are those of the
Lie algebras: the derivations that vanish on the frame have dimension `28`. That `H` is the group
`Spin(8)` and that the maps are smooth bundles is not formalized.
-/
import AlbertPairChannels.Polar
import AlbertPairChannels.StructureAlgebra
import Mathlib.GroupTheory.GroupAction.Quotient

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### Flatness -/

section flat

lemma commute_aeval {A C : Module.End ℝ J} (h : Commute A C) (p : Polynomial ℝ) :
    Commute (Polynomial.aeval A p) C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial]
    exact Commute.mul_left (Algebra.commutes r C) (h.pow_left n)

variable {q K : J}

/-- **Proposition 5.20**: `𝒰(q, K) = I` if and only if `L_q` and `L_K` commute, and this holds if
and only if `q` and `K` are diagonal in a common Jordan frame. -/
theorem flat_iff (hq : q ∈ Om) (hK : K ∈ Om) :
    (Uc q K = 1 ↔ Commute (L q) (L K)) ∧
    (Commute (L q) (L K) ↔ ∃ (e : Fin 3 → J) (l m : Fin 3 → ℝ), IsFrame e ∧
      q = ∑ i, l i • e i ∧ K = ∑ i, m i • e i) := by
  constructor
  · constructor
    · intro h
      have h1 : ∀ z, Ps q (Ps K z) = Ps (starJ q K) z := fun z => by rw [Ps_Ps hq hK, h]; rfl
      have h2 : Commute (Ps q) (Ps K) := LinearMap.ext fun z => ext_inner_right ℝ fun w => by
        change ⟪Ps q (Ps K z), w⟫ = ⟪Ps K (Ps q z), w⟫
        rw [Ps_symm K, Ps_symm q z, h1, h1, Ps_symm]
      obtain ⟨p, hp⟩ := exists_poly_log (sqrtJ_mem hq)
      obtain ⟨p', hp'⟩ := exists_poly_log (sqrtJ_mem hK)
      have h3 : Commute (L (logJ (sqrtJ q))) (L (logJ (sqrtJ K))) := by
        rw [hp, hp']
        exact commute_aeval (commute_aeval h2.symm p').symm p
      obtain ⟨g, d, d', h4, h5⟩ := (commute_iff_frame _ _).1 h3
      have key : ∀ {x : J} {d : Fin 3 → ℝ}, x ∈ Om → g (logJ (sqrtJ x)) = diag d →
          g x = diag ((Real.exp ∘ d) * (Real.exp ∘ d)) := by
        intro x d hx h
        have h6 := expJ_of h
        rw [expJ_logJ (sqrtJ_mem hx)] at h6
        rw [← sqrtJ_mul_self hx, F4.map_mul, h6, diag_mul_diag]
      exact (commute_iff_frame _ _).2 ⟨g, _, _, key hq h4, key hK h5⟩
    · intro h
      obtain ⟨g, d, d', h1, h2⟩ := (commute_iff_frame _ _).1 h
      have p1 := (mem_Om_of h1).1 hq
      have p2 := (mem_Om_of h2).1 hK
      have s1 : g (sqrtJ q) = diag fun i => √(d i) := fc_of _ h1
      have s2 : g (sqrtJ K) = diag fun i => √(d' i) := fc_of _ h2
      have s3 : g (starJ q K) = diag fun i => d i * d' i := by
        rw [starJ, Ps, ← F4.P_map, s1, h2]
        refine J.ext (fun k => ?_) fun k => ?_
        · rw [dg_P_diag, dg_diag, dg_diag, Real.sq_sqrt (p1 k).le]
        · rw [en_P_diag, en_diag, en_diag, smul_zero]
      have s4 : g (sqrtJ (starJ q K)) = diag fun i => √(d i * d' i) := fc_of _ s3
      refine ((Uc_unique hq hK (starJ_mem hq hK) (φ := 1) fun z => ?_).2).symm
      refine F4.injective g ?_
      change g (P (sqrtJ q) (P (sqrtJ K) z)) = g (P (sqrtJ (starJ q K)) z)
      rw [← F4.P_map, ← F4.P_map, ← F4.P_map, s1, s2, s4]
      have e : ∀ i, √(d i * d' i) = √(d i) * √(d' i) := fun i => Real.sqrt_mul (p1 i).le _
      refine J.ext (fun k => ?_) fun k => ?_
      · rw [dg_P_diag, dg_P_diag, dg_P_diag, e]; ring
      · rw [en_P_diag, en_P_diag, en_P_diag, e, e, smul_smul]; congr 1; ring
  · rw [commute_iff_frame]
    constructor
    · rintro ⟨g, d, d', h1, h2⟩
      have key : ∀ {x : J} {d : Fin 3 → ℝ}, g x = diag d → x = ∑ i, d i • g⁻¹ (E i) := by
        intro x d h
        refine F4.injective g ?_
        rw [h, diag_eq_sum, F4.map_sum]
        exact sum_congr rfl fun i _ => by rw [F4.map_smul, F4.apply_inv]
      exact ⟨fun i => g⁻¹ (E i), d, d', isFrame_E.map g⁻¹, key h1, key h2⟩
    · rintro ⟨e, l, m, he, rfl, rfl⟩
      obtain ⟨g, hg⟩ := frame_conj he
      have key : ∀ l : Fin 3 → ℝ, g (∑ i, l i • e i) = diag l := fun l => by
        rw [F4.map_sum, diag_eq_sum]
        exact sum_congr rfl fun i _ => by rw [F4.map_smul, hg]
      exact ⟨g, l, m, key l, key m⟩

end flat

/-! ### The frames over the cone -/

/-- The pointwise stabilizer `H` of the diagonal frame in `F₄`. In the paper this group is
`Spin(8)`; the identification is not formalized. -/
def FrameAut : Subgroup F4 where
  carrier := {g | ∀ i, g (E i) = E i}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh i := by rw [F4.mul_apply, hh i, hg i]
  inv_mem' {g} hg i := F4.injective g (by rw [F4.apply_inv, hg i])

lemma mem_FrameAut {g : F4} : g ∈ FrameAut ↔ ∀ i, g (E i) = E i := Iff.rfl

/-- `Str₊` acts transitively on `Ω`, the stabilizer of the unit is `F₄`. -/
theorem cone_homogeneous : (∀ x : J, x ∈ Om ↔ ∃ g ∈ StrP, g 1 = x) ∧
    ∀ g : J ≃ₗ[ℝ] J, (g ∈ StrP ∧ g 1 = 1) ↔ g ∈ F4 := by
  refine ⟨fun x => ⟨fun hx => ⟨PsE x hx, PsE_mem hx, Ps_one hx⟩, ?_⟩, fun g => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨g, hg, rfl⟩
    exact (hg.2 1).2 one_mem_Om
  · exact Str.fix_one h.1.1 h.2
  · exact fun h => ⟨F4_le_StrP h, F4.map_one ⟨g, h⟩⟩

/-- `Str₊ / F₄ ≃ Ω`, `g F₄ ↦ g e`. -/
noncomputable def coneEquiv : StrP ⧸ F4.subgroupOf StrP ≃ Om :=
  Equiv.ofBijective (fun c => Quotient.liftOn' c (fun g => (⟨g.1 1, (g.2.2 1).2 one_mem_Om⟩ : Om))
    fun g h hgh => Subtype.ext (by
      have h1 : g⁻¹ * h ∈ F4.subgroupOf StrP := QuotientGroup.leftRel_apply.1 hgh
      have h2 : (g⁻¹ * h).1 1 = 1 := F4.map_one ⟨_, h1⟩
      have h3 := congrArg g.1 h2
      change (g.1 * (g.1⁻¹ * h.1)) 1 = g.1 1 at h3
      rw [mul_inv_cancel_left] at h3
      exact h3.symm)) (by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      refine QuotientGroup.eq.2 ?_
      refine (cone_homogeneous.2 _).1 ⟨(g⁻¹ * h).2, ?_⟩
      have h1 : g.1 1 = h.1 1 := congrArg Subtype.val hgh
      change (g.1⁻¹ * h.1) 1 = 1
      rw [LinearEquiv.mul_apply, ← h1, ← LinearEquiv.mul_apply, inv_mul_cancel]; rfl
    · rintro ⟨x, hx⟩
      obtain ⟨g, hg, h⟩ := (cone_homogeneous.1 x).1 hx
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, Subtype.ext h⟩)

/-- `F₄ / H ≃ {Jordan frames}`, `g H ↦ (g E₁, g E₂, g E₃)`. -/
noncomputable def frameEquiv : F4 ⧸ FrameAut ≃ {e : Fin 3 → J // IsFrame e} :=
  Equiv.ofBijective (fun c => Quotient.liftOn' c
    (fun g => (⟨fun i => g (E i), isFrame_E.map g⟩ : {e : Fin 3 → J // IsFrame e}))
    fun g h hgh => Subtype.ext (funext fun i => by
      have h1 : g⁻¹ * h ∈ FrameAut := QuotientGroup.leftRel_apply.1 hgh
      have h2 := congrArg g (h1 i)
      rw [F4.mul_apply, F4.apply_inv] at h2
      exact h2.symm)) (by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      refine QuotientGroup.eq.2 fun i => ?_
      have h1 : g (E i) = h (E i) := congrFun (congrArg Subtype.val hgh) i
      rw [F4.mul_apply, ← h1, F4.inv_apply]
    · rintro ⟨e, he⟩
      obtain ⟨g, hg⟩ := frame_conj he
      exact ⟨QuotientGroup.mk g⁻¹, Subtype.ext (funext fun i => by
        change g⁻¹ (E i) = e i
        rw [← hg, F4.inv_apply])⟩)

/-- The frames over the cone: the orbit of the diagonal frame under `Str₊`. The sum of the three
elements is the base point in `Ω`; the elements of `Str₊` that fix the diagonal frame are those
of `H`; and the fiber over the unit is the set of the Jordan frames. -/
theorem cone_frame_bundle :
    (∀ g ∈ StrP, ∑ i, g (E i) = g 1 ∧ ∑ i, g (E i) ∈ Om) ∧
    (∀ g ∈ StrP, (∀ i, g (E i) = E i) ↔ ∃ h : g ∈ F4, (⟨g, h⟩ : F4) ∈ FrameAut) ∧
    ∀ e : Fin 3 → J, (∃ g ∈ StrP, (∀ i, g (E i) = e i) ∧ ∑ i, e i = 1) ↔ IsFrame e := by
  have h1 : ∀ g : J ≃ₗ[ℝ] J, ∑ i, g (E i) = g 1 := fun g => by rw [← map_sum, sum_E]
  refine ⟨fun g hg => ⟨h1 g, ?_⟩, fun g hg => ⟨fun h => ?_, fun ⟨h, h'⟩ => h'⟩, fun e => ?_⟩
  · rw [h1]; exact (hg.2 1).2 one_mem_Om
  · have h2 : g 1 = 1 := by rw [← h1, ← sum_E]; exact sum_congr rfl fun i _ => h i
    exact ⟨Str.fix_one hg.1 h2, h⟩
  · constructor
    · rintro ⟨g, hg, h2, h3⟩
      have h4 : g 1 = 1 := by rw [← h1, ← h3]; exact sum_congr rfl fun i _ => h2 i
      have h5 := isFrame_E.map ⟨g, Str.fix_one hg.1 h4⟩
      convert h5 using 1
      funext i; exact (h2 i).symm
    · intro he
      obtain ⟨g, hg⟩ := frame_conj he
      have h2 : ∀ i, g⁻¹ (E i) = e i := fun i => by rw [← hg, F4.inv_apply]
      refine ⟨(g⁻¹).1, F4_le_StrP (g⁻¹).2, h2, ?_⟩
      rw [← F4.map_one g⁻¹, ← sum_E, F4.map_sum]
      exact sum_congr rfl fun i _ => (h2 i).symm

/-! ### The canonical transport -/

section transport

variable {x y : J}

/-- The transport `τ_{y←x} = P(x^{1/2}) P(c^{1/2}) P(x^{-1/2})`, `c = P(x^{-1/2}) y`. -/
noncomputable def tauE (x y : J) (hx : x ∈ Om) (hy : y ∈ Om) : J ≃ₗ[ℝ] J :=
  PsE x hx * PsE (Pn x y) (Pn_mem_Om hx hy) * (PsE x hx)⁻¹

lemma tauE_apply (hx : x ∈ Om) (hy : y ∈ Om) (z : J) : tauE x y hx hy z =
    P (sqrtJ x) (P (sqrtJ (P (invJ (sqrtJ x)) y)) (P (invJ (sqrtJ x)) z)) := rfl

/-- **Proposition 5.21**: `τ_{y←x}` belongs to `Str₊`, it maps `x` to `y`, and
`𝔰(y)⁻¹ τ_{y←x} 𝔰(x) = 𝒰(x, c) = hol(x, y)` with `c = P(x^{-1/2}) y`. -/
theorem transport (hx : x ∈ Om) (hy : y ∈ Om) :
    tauE x y hx hy ∈ StrP ∧ tauE x y hx hy x = y ∧
    (∀ z, P (invJ (sqrtJ y)) (tauE x y hx hy (P (sqrtJ x) z)) =
      Uc x (P (invJ (sqrtJ x)) y) z) ∧
    ∀ z, P (invJ (sqrtJ y)) (tauE x y hx hy (P (sqrtJ x) z)) = hol x y z := by
  have hc := Pn_mem_Om hx hy
  have h1 : ∀ z, P (invJ (sqrtJ y)) (tauE x y hx hy (P (sqrtJ x) z)) = hol x y z := fun z => by
    rw [tauE_apply]
    have h2 : P (invJ (sqrtJ x)) (P (sqrtJ x) z) = z := Pn_Ps hx z
    rw [h2]; rfl
  refine ⟨StrP.mul_mem (StrP.mul_mem (PsE_mem hx) (PsE_mem hc)) (StrP.inv_mem (PsE_mem hx)), ?_,
    fun z => ?_, h1⟩
  · change Ps x (Ps (Pn x y) (Pn x x)) = y
    rw [Pn_self hx, Ps_one hc, Ps_Pn hx]
  · rw [h1, basepoint hx hy]; rfl

/-- **Proposition 5.21**, the covariance: if `g_x e = x` and `g_y e = y` for `g_x, g_y` in `Str₊`,
then `r = g_y⁻¹ τ_{y←x} g_x` fixes the unit and is an automorphism, and the replacement of
`g_x, g_y` by `g_x h_x, g_y h_y` replaces `r` by `h_y⁻¹ r h_x`. -/
theorem transport_covariance (hx : x ∈ Om) (hy : y ∈ Om) {gx gy : J ≃ₗ[ℝ] J} (hgx : gx ∈ StrP)
    (hgy : gy ∈ StrP) (h1 : gx 1 = x) (h2 : gy 1 = y) :
    (gy⁻¹ * tauE x y hx hy * gx) 1 = 1 ∧ gy⁻¹ * tauE x y hx hy * gx ∈ F4 ∧
    ∀ a b : FrameAut, (gx * a.1.1) 1 = x ∧ (gy * b.1.1) 1 = y ∧
      (gy * b.1.1)⁻¹ * tauE x y hx hy * (gx * a.1.1) =
        b.1.1⁻¹ * (gy⁻¹ * tauE x y hx hy * gx) * a.1.1 := by
  have h3 : (gy⁻¹ * tauE x y hx hy * gx) 1 = 1 := by
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, h1, (transport hx hy).2.1, ← h2,
      ← LinearEquiv.mul_apply, inv_mul_cancel]; rfl
  refine ⟨h3, Str.fix_one (StrP.mul_mem (StrP.mul_mem (StrP.inv_mem hgy) (transport hx hy).1)
    hgx).1 h3, fun a b => ⟨?_, ?_, ?_⟩⟩
  · rw [LinearEquiv.mul_apply, show a.1.1 1 = 1 from F4.map_one a.1, h1]
  · rw [LinearEquiv.mul_apply, show b.1.1 1 = 1 from F4.map_one b.1, h2]
  · rw [mul_inv_rev]; simp only [mul_assoc]

end transport

/-! ### Dimensions -/

/-- The derivations that vanish on the diagonal frame, the Lie algebra of `H`. -/
def derFrame : Submodule ℝ DerJ where
  carrier := {D | ∀ i, D.1 (E i) = 0}
  zero_mem' _ := rfl
  add_mem' h h' i := (congrArg₂ (· + ·) (h i) (h' i)).trans (add_zero 0)
  smul_mem' r _ h i := (congrArg (r • ·) (h i)).trans (smul_zero r)

/-- The entries of the images of the frame under a derivation. -/
noncomputable def derEntries : DerJ →ₗ[ℝ] (Fin 3 → Oct) where
  toFun D k := (D.1 (E (k + 1))).en k
  map_add' _ _ := funext fun k => J.en_add _ _ k
  map_smul' _ _ := funext fun k => J.en_smul _ _ k

lemma ker_derEntries : LinearMap.ker derEntries = derFrame := by
  ext D
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    have h1 : ∀ k, (D.1 (E (k + 1))).en k = 0 := fun k => congrFun h k
    have hD := D.2
    -- `D p = 2 p (D p)` for an idempotent `p`
    have h2 : ∀ i, D.1 (E i) = (2 : ℝ) • (E i * D.1 (E i)) := fun i => by
      have h3 := hD (E i) (E i)
      rw [E_mul_self, mul_comm (D.1 (E i)), ← two_smul ℝ] at h3
      exact h3
    have h3 : ∀ i j, i ≠ j → E i * D.1 (E j) + E j * D.1 (E i) = 0 := fun i j hij => by
      have h4 := hD (E i) (E j)
      rw [E_mul_E hij, map_zero, mul_comm (D.1 (E i))] at h4
      rw [add_comm]; exact h4.symm
    have h5 : ∀ k, (D.1 (E (k + 2))).en k = 0 := fun k => by
      have hne := (by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k
      have h6 := congrArg (fun z => z.en k) (h3 _ _ hne)
      have a1 := (by decide : ∀ k : Fin 3, k ≠ k + 1) k
      have a2 := (by decide : ∀ k : Fin 3, k ≠ k + 2) k
      simp only [J.en_add, en_E_mul, ite_eq_right a1, ite_eq_right a2, h1, smul_zero, add_zero,
        en_zero] at h6
      exact (smul_eq_zero.1 h6).resolve_left (by norm_num)
    refine J.ext (fun k => ?_) fun k => ?_
    · have h6 := congrArg (fun z => z.dg k) (h2 i)
      simp only [J.dg_smul, dg_E_mul] at h6
      rw [dg_zero]
      split_ifs at h6 with hk
      · linarith
      · rw [h6, mul_zero]
    · rw [en_zero]
      rcases fin3_cases i k with rfl | rfl | rfl
      · have h6 := congrArg (fun z => z.en i) (h2 i)
        simp only [J.en_smul, en_E_mul, ite_true, smul_zero] at h6
        exact h6
      · exact h1 k
      · exact h5 k
  · intro h
    funext k
    change (D.1 (E (k + 1))).en k = 0
    rw [h, en_zero]

lemma derEntries_br (k : Fin 3) (z : Oct) :
    derEntries ⟨br (E (k + 1)) (cell k z), br_mem_DerJ _ _⟩ = Pi.single k (-(1 / 4 : ℝ) • z) := by
  funext j
  change (br (E (k + 1)) (cell k z) (E (j + 1))).en j = _
  rw [br_apply, J.en_sub, en_E_mul, mul_comm (cell k z) (E (j + 1)), en_E_mul,
    ite_eq_right ((by decide : ∀ j : Fin 3, j ≠ j + 1) j)]
  by_cases hjk : j = k
  · rw [hjk, E_mul_self, mul_comm (cell k z), en_E_mul, en_cell_self, Pi.single_eq_same]
    simp only [ite_eq_right ((by decide : ∀ j : Fin 3, j ≠ j + 1) k)]
    module
  · rw [E_mul_E fun h => hjk (add_right_cancel h).symm, mul_zero, en_zero, en_cell,
      ite_eq_right hjk, smul_zero, smul_zero, Pi.single_eq_of_ne hjk, ite_self, sub_zero]

/-- The derivations that vanish on the frame have dimension `28`. -/
theorem finrank_derFrame : Module.finrank ℝ derFrame = 28 := by
  have h1 : LinearMap.range derEntries = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have h : f = ∑ k, derEntries ⟨br (E (k + 1)) (cell k ((-4 : ℝ) • f k)), br_mem_DerJ _ _⟩ := by
      simp only [derEntries_br, smul_smul]
      norm_num
      exact (univ_sum_single f).symm
    rw [h]
    exact Submodule.sum_mem _ fun k _ => LinearMap.mem_range_self _ _
  have h2 := derEntries.finrank_range_add_finrank_ker
  rw [h1, finrank_top, ker_derEntries, finrank_DerJ, Module.finrank_pi_fintype] at h2
  simp only [finrank_Oct, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- The dimensions of Proposition 5.21, on the level of the Lie algebras:
`dim G/H = 79 - 28 = 51 = 27 + 24`, with `dim Ω = 27` and `dim F₄/H = 52 - 28 = 24`. -/
theorem bundle_dimensions :
    Module.finrank ℝ strJ - Module.finrank ℝ derFrame = 51 ∧ Module.finrank ℝ J = 27 ∧
      Module.finrank ℝ DerJ - Module.finrank ℝ derFrame = 24 := by
  rw [finrank_strJ, finrank_derFrame, finrank_DerJ, finrank_J]
  decide

end AlbertPairChannels
