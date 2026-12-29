/-
"Albert 27", Theorem 2.4 (the determinant-one slice) and Theorem 3.1 (the magical family).

`IsCarrier.determinant_slice` puts together the parts of Theorem 2.4 for a carrier, that is for the
Jordan algebras `J = ℝ1 ⊕ V` of rank three with `dim V = 5, 8, 14, 26`. The paper states the theorem
for simple Euclidean Jordan algebras of every rank. `magical_family` is Theorem 3.1.

`Str₀(J)` is the identity component of the group of the linear maps that preserve the norm `N`, and
the tangent spaces are the sets of the velocities of curves. The manifold structure of `M` and of
`G/K` is not used.
-/
import Albert27.AutConnected
import Albert27.PeirceAt
import Albert27.Similarity

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

noncomputable section

attribute [local instance] glTop

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- **Theorem 2.4** (the determinant-one slice), for the algebras `J = ℝ1 ⊕ V` of rank three. Let
`M = {x ∈ Ω : N(x) = 1}`, `G = Str₀(J)` and `K` the stabilizer of `1` in `G`.
* `G` is transitive on `M` and maps `M` into itself.
* `K = Aut(J) ∩ G`, and `K` is all of `Aut(J)` for `dim V ≠ 8`.
* `gK ↦ g1` is a bijection `G/K ≅ M` that commutes with `G`.
* `T₁M = ker (dN)₁ = ker tr = V`: here `(dN)₁ = tr`, as `N(1 + tX) = 1 + t tr X + O(t²)`. The group
  `Aut(J)` acts on `T₁M`.
* `T₁Ω = J = ℝ1 ⊕ V`, and no nonzero multiple of `1` lies in `T₁M`. -/
theorem IsCarrier.determinant_slice :
    ((∀ x ∈ slice E, ∃ g ∈ str0 E, g 1 = x) ∧ ∀ g ∈ str0 E, ∀ x ∈ slice E, g x ∈ slice E) ∧
    (MulAction.stabilizer (str0 E) (1 : E.J) = (JAut E).subgroupOf (str0 E) ∧
      (finrank ℝ V ≠ 8 → JAut E ≤ str0 E)) ∧
    (∃ Φ : (str0 E ⧸ (JAut E).subgroupOf (str0 E)) ≃ slice E,
      (∀ g : str0 E, (Φ (g : str0 E ⧸ (JAut E).subgroupOf (str0 E)) : E.J) = g.1 1) ∧
        ∀ (g : str0 E) (x : str0 E ⧸ (JAut E).subgroupOf (str0 E)),
          (Φ (g • x) : E.J) = g.1 (Φ x)) ∧
    ((∀ (t : ℝ) (X : E.J),
        E.norm (1 + t • X) = 1 + t * E.tr X + t ^ 2 * E.quadTrace X + t ^ 3 * E.norm X) ∧
      tangentAt (slice E) 1 = LinearMap.ker E.tr ∧
      LinearMap.ker E.tr = LinearMap.range (J.ofV E) ∧
      ∀ φ ∈ JAut E, ∀ X ∈ tangentAt (slice E) 1, φ X ∈ tangentAt (slice E) 1) ∧
    tangentAt (cone E) 1 = Set.univ ∧
    IsCompl (Submodule.span ℝ {(1 : E.J)}) (LinearMap.range (J.ofV E)) ∧
    ∀ a : ℝ, a • (1 : E.J) ∈ tangentAt (slice E) 1 → a = 0 := by
  have hT : tangentAt (slice E) 1 = LinearMap.ker E.tr := hE.tangent_slice
  refine ⟨⟨fun x hx => hE.str0_transitive hx, fun g hg x hx =>
      ⟨hE.str0_cone hg hx.1, (str0_le hg x).trans hx.2⟩⟩,
    ⟨hE.isotropy_eq, fun hn => hE.jaut_le_str0 (hE.jaut_connected hn)⟩, hE.slice_equiv,
    ⟨norm_one_add, hT, ker_tr, fun φ hφ X hX => ?_⟩, hE.tangent_cone, ?_, fun a ha => ?_⟩
  · rw [hT] at hX ⊢
    exact LinearMap.mem_ker.2 ((tr_eq_of_fix (hE.jaut_le hφ) (hE.fix_one_iff.2 hφ).2 X).1.trans
      (LinearMap.mem_ker.1 hX))
  · refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨v, hv⟩ := hx'
      have h : (0 : ℝ) = a := by simpa using congrArg J.re hv
      rw [← h, zero_smul]
    · have h : x = x.re • (1 : E.J) + J.ofV E x.im := by ext <;> simp
      rw [h]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        ⟨_, rfl⟩
  · rw [hT] at ha
    have h : 3 * (a • (1 : E.J)).re = 0 := LinearMap.mem_ker.1 ha
    simpa using h

omit hE in
/-- **Theorem 2.4** for `H₃(𝕆)`: the slice is `Str₀(J)/Aut(J)`, the paper's `E_{6(-26)}/F₄`, all of
`Aut(J)` lies in `Str₀(J)`, and `T₁M = V` has dimension 26. -/
theorem slice_octonions :
    (∃ Φ : (str0 carrierO ⧸ (JAut carrierO).subgroupOf (str0 carrierO)) ≃ slice carrierO,
      ∀ (g : str0 carrierO) (x : str0 carrierO ⧸ (JAut carrierO).subgroupOf (str0 carrierO)),
        (Φ (g • x) : carrierO.J) = g.1 (Φ x)) ∧
    JAut carrierO ≤ str0 carrierO ∧
    tangentAt (slice carrierO) 1 = LinearMap.range (J.ofV carrierO) ∧
    finrank ℝ (LinearMap.range (J.ofV carrierO)) = 26 := by
  obtain ⟨-, ⟨-, h1⟩, ⟨Φ, -, h2⟩, ⟨-, h3, h4, -⟩, -⟩ := isCarrier_O.determinant_slice
  refine ⟨⟨Φ, h2⟩, h1 (by rw [finrank_VO]; norm_num), by rw [h3, h4], ?_⟩
  rw [LinearMap.finrank_range_of_inj J.ofV_injective, finrank_VO]

/-- **Theorem 3.1** (the magical family) for one carrier with `dim V = 3δ + 2`: the slice, the
tangent space, the group `K`, and the dimensions `3δ + 2 = 2δ + (δ + 1) + 1` of the Peirce pieces
`V_½(w)`, `V_{-1}(w)`, `ℝw` at an idempotent vector `w = 3p - 1`. -/
theorem IsCarrier.magical_row {δ : ℕ} (hδ : finrank ℝ V = 3 * δ + 2) :
    (∃ Φ : (str0 E ⧸ (JAut E).subgroupOf (str0 E)) ≃ slice E,
      (∀ g : str0 E, (Φ (g : str0 E ⧸ (JAut E).subgroupOf (str0 E)) : E.J) = g.1 1) ∧
        ∀ (g : str0 E) (x : str0 E ⧸ (JAut E).subgroupOf (str0 E)),
          (Φ (g • x) : E.J) = g.1 (Φ x)) ∧
    tangentAt (slice E) 1 = LinearMap.ker E.tr ∧
    finrank ℝ (LinearMap.ker E.tr) = 3 * δ + 2 ∧
    (δ ≠ 2 → JAut E ≤ str0 E) ∧
    ∀ w : V, IsIdem E w → finrank ℝ (half E w) = 2 * δ ∧ finrank ℝ (neg E w) = δ + 1 ∧
      finrank ℝ (Submodule.span ℝ {w}) = 1 ∧ 3 * δ + 2 = 2 * δ + (δ + 1) + 1 := by
  obtain ⟨-, ⟨-, h1⟩, h2, ⟨-, h3, h4, -⟩, -⟩ := hE.determinant_slice
  refine ⟨h2, h3, ?_, fun h => h1 (by omega), fun w hw => ?_⟩
  · rw [h4, LinearMap.finrank_range_of_inj J.ofV_injective, hδ]
  · obtain ⟨-, -, -, -, -, -, e1, e2, -⟩ := hE.peirce_resolution hw
    exact ⟨by omega, by omega, finrank_span_singleton hw.1, by omega⟩

omit hE in
variable (E) in
/-- `M ≅ G/K`: there is a bijection of `G/K` onto the slice `M` that commutes with the action of
`G`, for `G = Str₀(J)` and `K = Aut(J) ∩ G`. -/
def HomogeneousSlice : Prop :=
  ∃ Φ : (str0 E ⧸ (JAut E).subgroupOf (str0 E)) ≃ slice E,
    ∀ (g : str0 E) (x : str0 E ⧸ (JAut E).subgroupOf (str0 E)), (Φ (g • x) : E.J) = g.1 (Φ x)

/-- `IsCarrier.magical_row` in the form that is used in `magical_family`. -/
lemma IsCarrier.row {δ : ℕ} (hδ : finrank ℝ V = 3 * δ + 2) :
    HomogeneousSlice E ∧ tangentAt (slice E) 1 = LinearMap.ker E.tr ∧
      finrank ℝ (LinearMap.ker E.tr) = 3 * δ + 2 ∧ (δ ≠ 2 → JAut E ≤ str0 E) := by
  obtain ⟨⟨Φ, -, a⟩, b, c, d, -⟩ := hE.magical_row hδ
  exact ⟨⟨Φ, a⟩, b, c, d⟩

omit hE in
/-- **Theorem 3.1** (the magical family), for `H₃(ℝ)`, `H₃(ℂ)`, `H₃(ℍ)`, `H₃(𝕆)`: the slices are
`G/K` with `G = Str₀(J)` and `K = Aut(J) ∩ G`, the tangent spaces are the trace-free parts, of
dimension 5, 8, 14, 26, and `K = Aut(J)` in the rows `ℝ`, `ℍ`, `𝕆`. `IsCarrier.magical_row` has the
Peirce pieces. The classical names of the groups in the table of the paper are not treated. -/
theorem magical_family :
    (HomogeneousSlice carrierR ∧ tangentAt (slice carrierR) 1 = LinearMap.ker carrierR.tr ∧
      finrank ℝ (LinearMap.ker carrierR.tr) = 5 ∧ JAut carrierR ≤ str0 carrierR) ∧
    (HomogeneousSlice carrierC ∧ tangentAt (slice carrierC) 1 = LinearMap.ker carrierC.tr ∧
      finrank ℝ (LinearMap.ker carrierC.tr) = 8) ∧
    (HomogeneousSlice carrierH ∧ tangentAt (slice carrierH) 1 = LinearMap.ker carrierH.tr ∧
      finrank ℝ (LinearMap.ker carrierH.tr) = 14 ∧ JAut carrierH ≤ str0 carrierH) ∧
    (HomogeneousSlice carrierO ∧ tangentAt (slice carrierO) 1 = LinearMap.ker carrierO.tr ∧
      finrank ℝ (LinearMap.ker carrierO.tr) = 26 ∧ JAut carrierO ≤ str0 carrierO) := by
  obtain ⟨a₁, b₁, c₁, d₁⟩ := isCarrier_R.row (δ := 1) finrank_VR
  obtain ⟨a₂, b₂, c₂, -⟩ := isCarrier_C.row (δ := 2) finrank_VC
  obtain ⟨a₃, b₃, c₃, d₃⟩ := isCarrier_H.row (δ := 4) finrank_VH
  obtain ⟨a₄, b₄, c₄, d₄⟩ := isCarrier_O.row (δ := 8) finrank_VO
  exact ⟨⟨a₁, b₁, c₁, d₁ (by norm_num)⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, b₃, c₃, d₃ (by norm_num)⟩,
    ⟨a₄, b₄, c₄, d₄ (by norm_num)⟩⟩

end

end Albert27
