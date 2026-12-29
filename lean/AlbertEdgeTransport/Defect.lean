/-
Section 5 and Sections 6.10 to 6.12 of "Exactly Three Channels Generate F₄-Equivariant Pair
Transport": defect certificates.

This file proves the statements that are pure linear algebra: the defect interface
(Definition 5.1), defect closure (Proposition 5.2), closure naturality (Proposition 5.3), the
factorization lemma (Lemma 5.4), the vertex gauge acting on edge maps (Construction 6.26) and on
a whole interface (Lemma 6.28), the transport of certificates (Corollary 6.29) and the closure
gate of Section 6.12.

An interface is given by a linear map `d : W → D` with a right inverse `Q`; that `d` is onto
follows. The paper takes `W` finite-dimensional over the reals. Nothing here needs that, so the
statements are for modules over a commutative ring, except the two places where a division or a
sign decides (`gate_eq_iff`, `d_gate_eq_iff`), which are over a field. Lemma 5.4 is proved for
maps onto `D` that need not have a right inverse, and the formula `R = d_i T Q_j` for any right
inverse.
-/
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module

namespace AlbertEdgeTransport

open LinearMap

/-- **Definition 5.1.** A defect interface on `W`: a linear map `d : W → D` onto `D` together with
a right inverse `Q : D → W`. That `d` is onto is `DefectInterface.surjective`. -/
structure DefectInterface (K W D : Type*) [CommRing K] [AddCommGroup W] [Module K W]
    [AddCommGroup D] [Module K D] where
  /-- the defect map -/
  d : W →ₗ[K] D
  /-- the chosen right inverse -/
  Q : D →ₗ[K] W
  /-- `d Q = I_D` -/
  dQ : d ∘ₗ Q = LinearMap.id

variable {K W D : Type*} [CommRing K] [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]
  (S : DefectInterface K W D)

@[simp] lemma DefectInterface.d_Q (σ : D) : S.d (S.Q σ) = σ := LinearMap.congr_fun S.dQ σ

lemma DefectInterface.surjective : Function.Surjective S.d := fun σ => ⟨S.Q σ, S.d_Q σ⟩

lemma DefectInterface.Q_injective : Function.Injective S.Q := fun σ τ h => by
  rw [← S.d_Q σ, h, S.d_Q]

/-- `Π^ker = I - Q d` (Definition 5.1). -/
def DefectInterface.proj : W →ₗ[K] W := LinearMap.id - S.Q ∘ₗ S.d

lemma DefectInterface.proj_apply (p : W) : S.proj p = p - S.Q (S.d p) := rfl

@[simp] lemma DefectInterface.d_proj (p : W) : S.d (S.proj p) = 0 := by simp [proj_apply]

@[simp] lemma DefectInterface.proj_Q (σ : D) : S.proj (S.Q σ) = 0 := by simp [proj_apply]

lemma DefectInterface.proj_of_mem {x : W} (h : S.d x = 0) : S.proj x = x := by simp [proj_apply, h]

/-- **Definition 5.1**: `Π^ker` is the projection onto `ker d` along `im Q`: it is idempotent, its
range is `ker d` and its kernel is `im Q`. -/
theorem DefectInterface.proj_isProj : S.proj ∘ₗ S.proj = S.proj ∧ range S.proj = ker S.d ∧
    ker S.proj = range S.Q := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; exact S.proj_of_mem (S.d_proj x)
  · ext x
    exact ⟨fun ⟨p, hp⟩ => by simp [← hp], fun h => ⟨x, S.proj_of_mem h⟩⟩
  · ext x
    refine ⟨fun h => ⟨S.d x, ?_⟩, fun ⟨σ, h⟩ => by simp [← h]⟩
    have h1 : x - S.Q (S.d x) = 0 := h
    exact (sub_eq_zero.mp h1).symm

/-- A state is defect-closed at `σ` when `d y = σ` (Definition 5.1). -/
def DefectInterface.IsClosedAt (y : W) (σ : D) : Prop := S.d y = σ

/-- The closed state `Q σ + Π^ker p` of Proposition 5.2. -/
def DefectInterface.close (σ : D) (p : W) : W := S.Q σ + S.proj p

/-- `Q σ + Π^ker p = p + Q (σ - d p)`. -/
lemma DefectInterface.close_eq (σ : D) (p : W) : S.close σ p = p + S.Q (σ - S.d p) := by
  rw [close, proj_apply, map_sub]; abel

/-- **Proposition 5.2.** For every `σ` and `p` the state `y = Q σ + Π^ker p` satisfies `d y = σ`;
every element of `W` is of this form; and `Q σ + Π^ker p = p + Q (σ - d p)`, which equals `p`
exactly when `σ = d p`. -/
theorem DefectInterface.closure :
    (∀ σ p, S.IsClosedAt (S.close σ p) σ) ∧ (∀ y, ∃ σ p, S.close σ p = y) ∧
      (∀ σ p, S.close σ p = p + S.Q (σ - S.d p)) ∧ ∀ σ p, S.close σ p = p ↔ σ = S.d p := by
  refine ⟨fun σ p => ?_, fun y => ⟨S.d y, y, ?_⟩, S.close_eq, fun σ p => ?_⟩
  · simp [IsClosedAt, close]
  · rw [close_eq, sub_self, map_zero, add_zero]
  · rw [close_eq, add_eq_left, ← map_zero S.Q, S.Q_injective.eq_iff, sub_eq_zero]

/-- **Proposition 5.3** (1). With the interface held fixed, a map `T` applied after closure keeps
the certificate of every closed state if and only if `d T = d`, and this is equivalent to
`d T Q = I_D` together with `T (ker d) ⊆ ker d`. The paper takes `T` invertible, which is not
used. -/
theorem DefectInterface.fixed_interface (T : W →ₗ[K] W) :
    ((∀ σ p, S.d (T (S.close σ p)) = σ) ↔ S.d ∘ₗ T = S.d) ∧
      (S.d ∘ₗ T = S.d ↔ S.d ∘ₗ T ∘ₗ S.Q = LinearMap.id ∧ ∀ x ∈ ker S.d, T x ∈ ker S.d) := by
  refine ⟨⟨fun h => ?_, fun h σ p => ?_⟩, fun h => ⟨?_, fun x hx => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · ext y
    obtain ⟨σ, p, rfl⟩ := S.closure.2.1 y
    rw [comp_apply, h, S.closure.1 σ p]
  · rw [← comp_apply, h, S.closure.1 σ p]
  · rw [← comp_assoc, h, S.dQ]
  · rw [mem_ker, ← comp_apply, h, mem_ker.mp hx]
  · ext x
    have e : x = S.Q (S.d x) + S.proj x := by rw [proj_apply]; abel
    have h3 : S.d (T (S.Q (S.d x))) = S.d x := LinearMap.congr_fun h1 (S.d x)
    have h4 : S.d (T (S.proj x)) = 0 := h2 _ (S.d_proj x)
    rw [comp_apply]
    conv_lhs => rw [e]
    rw [map_add, map_add, h3, h4, add_zero]

section transported

variable {K : Type*} [CommRing K] {Wi Wj Di Dj : Type*} [AddCommGroup Wi] [Module K Wi]
  [AddCommGroup Wj] [Module K Wj] [AddCommGroup Di] [Module K Di] [AddCommGroup Dj] [Module K Dj]

/-- **Proposition 5.3** (2). If `d_i T = R d_j` then `d_j y = σ` gives `d_i (T y) = R σ`. -/
theorem transported_certificate {di : Wi →ₗ[K] Di} {dj : Wj →ₗ[K] Dj} {T : Wj →ₗ[K] Wi}
    {R : Dj →ₗ[K] Di} (h : di ∘ₗ T = R ∘ₗ dj) {y : Wj} {σ : Dj} (hy : dj y = σ) :
    di (T y) = R σ := by
  rw [← hy, ← comp_apply, h, comp_apply]

/-- **Lemma 5.4.** Let `d_j` be onto and `T : W_j → W_i` linear. A linear `R` with `d_i T = R d_j`
exists if and only if `d_i T` vanishes on `ker d_j`; it is then unique, and it equals `d_i T Q_j`
for every right inverse `Q_j` of `d_j`. -/
theorem transported_interface {dj : Wj →ₗ[K] Dj} (hj : Function.Surjective dj)
    (di : Wi →ₗ[K] Di) (T : Wj →ₗ[K] Wi) :
    ((∃ R : Dj →ₗ[K] Di, di ∘ₗ T = R ∘ₗ dj) ↔ ∀ x ∈ ker dj, di (T x) = 0) ∧
      (∀ R R' : Dj →ₗ[K] Di, di ∘ₗ T = R ∘ₗ dj → di ∘ₗ T = R' ∘ₗ dj → R = R') ∧
      ∀ R : Dj →ₗ[K] Di, di ∘ₗ T = R ∘ₗ dj →
        ∀ Q : Dj →ₗ[K] Wj, dj ∘ₗ Q = LinearMap.id → R = di ∘ₗ T ∘ₗ Q := by
  refine ⟨⟨fun ⟨R, hR⟩ x hx => ?_, fun h => ?_⟩, fun R R' h h' => ?_, fun R h Q hQ => ?_⟩
  · rw [← comp_apply, hR, comp_apply, mem_ker.mp hx, map_zero]
  · have h' : ker dj ≤ ker (di ∘ₗ T) := fun x hx => mem_ker.mpr (h x hx)
    refine ⟨((ker dj).liftQ (di ∘ₗ T) h') ∘ₗ
      (dj.quotKerEquivOfSurjective hj).symm.toLinearMap, ?_⟩
    ext x
    have e : (dj.quotKerEquivOfSurjective hj).symm (dj x) = (ker dj).mkQ x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change di (T x) = (ker dj).liftQ (di ∘ₗ T) h' ((dj.quotKerEquivOfSurjective hj).symm (dj x))
    rw [e, Submodule.mkQ_apply, Submodule.liftQ_apply, comp_apply]
  · ext σ
    obtain ⟨x, rfl⟩ := hj σ
    rw [← comp_apply, ← h, h', comp_apply]
  · rw [← comp_assoc, h, comp_assoc, hQ, comp_id]

end transported

/-! ### Vertex gauges -/

section gauge

variable {K W D ι : Type*} [CommRing K] [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

/-- **Construction 6.26.** The gauged edge map `E_ij = G_i B_ij G_j⁻¹`. -/
def gaugedEdge (B : ι → ι → W →ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i j : ι) : W →ₗ[K] W :=
  (G i).toLinearMap ∘ₗ B i j ∘ₗ (G j).symm.toLinearMap

@[simp] lemma gaugedEdge_apply (B : ι → ι → W →ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i j : ι) (w : W) :
    gaugedEdge B G i j w = G i (B i j ((G j).symm w)) := rfl

/-- **Construction 6.26**, the aggregated form: with `w̃_j = G_j⁻¹ w_j`,
`Σ_j α_ij E_ij w_j = G_i Σ_j α_ij B_ij w̃_j`. -/
theorem gauged_layer (B : ι → ι → W →ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i : ι) (s : Finset ι)
    (α : ι → ι → K) (w : ι → W) :
    ∑ j ∈ s, α i j • gaugedEdge B G i j (w j) =
      G i (∑ j ∈ s, α i j • B i j ((G j).symm (w j))) := by
  simp

/-- The curvature of the gauged edge maps is `G_i F^B_ijk G_k⁻¹`, for
`F_ijk = E_ik - E_ij E_jk` (Lemma 4.8, used in Theorem 6.31 (4)). -/
theorem gaugedEdge_curvature (B : ι → ι → W →ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i j k : ι) :
    gaugedEdge B G i k - gaugedEdge B G i j ∘ₗ gaugedEdge B G j k =
      (G i).toLinearMap ∘ₗ (B i k - B i j ∘ₗ B j k) ∘ₗ (G k).symm.toLinearMap := by
  ext x; simp

/-- Invertible edge maps: the holonomy `E_ij E_jk E_ik⁻¹` of the gauged family is
`G_i (B_ij B_jk B_ik⁻¹) G_i⁻¹` (Lemma 4.8, used in Theorem 6.31 (4)). -/
theorem gaugedEdge_holonomy (B : ι → ι → W ≃ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i j k : ι) :
    (G i * B i j * (G j)⁻¹) * (G j * B j k * (G k)⁻¹) * (G i * B i k * (G k)⁻¹)⁻¹ =
      G i * (B i j * B j k * (B i k)⁻¹) * (G i)⁻¹ := by
  group

/-- **Lemma 6.28**, the gauged interface: `d_i = d_0 G_i⁻¹`, `Q_i = G_i Q_0`. -/
def DefectInterface.gauge (S : DefectInterface K W D) (g : W ≃ₗ[K] W) : DefectInterface K W D where
  d := S.d ∘ₗ g.symm.toLinearMap
  Q := g.toLinearMap ∘ₗ S.Q
  dQ := by ext σ; simp

@[simp] lemma DefectInterface.gauge_d (S : DefectInterface K W D) (g : W ≃ₗ[K] W) (x : W) :
    (S.gauge g).d x = S.d (g.symm x) := rfl

@[simp] lemma DefectInterface.gauge_Q (S : DefectInterface K W D) (g : W ≃ₗ[K] W) (σ : D) :
    (S.gauge g).Q σ = g (S.Q σ) := rfl

/-- **Lemma 6.28.** `(d_i, D, Q_i)` is a defect interface, which is the content of `gauge`; its
projection `I - Q_i d_i` is `G_i Π^ker_0 G_i⁻¹`; and if the ungauged edge maps satisfy
`d_0 B_ij = R_ij d_0`, the gauged ones satisfy `d_i E_ij = R_ij d_j`. -/
theorem DefectInterface.gauge_interface (S : DefectInterface K W D) (G : ι → W ≃ₗ[K] W) :
    (∀ i, Function.Surjective (S.gauge (G i)).d ∧
      (S.gauge (G i)).d ∘ₗ (S.gauge (G i)).Q = LinearMap.id) ∧
      (∀ i, (S.gauge (G i)).proj =
        (G i).toLinearMap ∘ₗ S.proj ∘ₗ (G i).symm.toLinearMap) ∧
      ∀ (B : ι → ι → W →ₗ[K] W) (R : ι → ι → D →ₗ[K] D),
        (∀ i j, S.d ∘ₗ B i j = R i j ∘ₗ S.d) →
          ∀ i j, (S.gauge (G i)).d ∘ₗ gaugedEdge B G i j = R i j ∘ₗ (S.gauge (G j)).d := by
  refine ⟨fun i => ⟨(S.gauge (G i)).surjective, (S.gauge (G i)).dQ⟩, fun i => ?_,
    fun B R h i j => ?_⟩
  · ext x; simp [proj_apply]
  · ext x
    simpa using LinearMap.congr_fun (h i j) ((G j).symm x)

/-- **Corollary 6.29.** If `d_j w_j = σ_j` for each source and the ungauged edge maps satisfy
`d_0 B_ij = R_ij d_0`, then `p_i = Σ_j α_ij E_ij w_j` has `d_i p_i = Σ_j α_ij R_ij σ_j`, and closure
at that target returns `p_i`. -/
theorem DefectInterface.certificate_transport (S : DefectInterface K W D) (G : ι → W ≃ₗ[K] W)
    (B : ι → ι → W →ₗ[K] W) (R : ι → ι → D →ₗ[K] D) (h : ∀ i j, S.d ∘ₗ B i j = R i j ∘ₗ S.d)
    (s : Finset ι) (α : ι → ι → K) (w : ι → W) (σ : ι → D)
    (hw : ∀ j ∈ s, (S.gauge (G j)).d (w j) = σ j) (i : ι) :
    let p := ∑ j ∈ s, α i j • gaugedEdge B G i j (w j)
    let σR := ∑ j ∈ s, α i j • R i j (σ j)
    (S.gauge (G i)).d p = σR ∧ (S.gauge (G i)).Q σR + (S.gauge (G i)).proj p = p := by
  intro p σR
  have h1 : (S.gauge (G i)).d p = σR := by
    simp only [p, σR, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [transported_certificate ((S.gauge_interface G).2.2 B R h i j) (hw j hj)]
  refine ⟨h1, ?_⟩
  exact ((S.gauge (G i)).closure.2.2.2 σR p).mpr h1.symm

end gauge

/-! ### The closure gate -/

variable {K W D : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]
  (S : DefectInterface K W D)

/-- The gated closure `y(g) = ỹ + g Q (σ̄ - d ỹ)` of Section 6.12. -/
def DefectInterface.gate (g : K) (σ : D) (y : W) : W := y + g • S.Q (σ - S.d y)

lemma DefectInterface.d_gate (g : K) (σ : D) (y : W) :
    S.d (S.gate g σ y) = (1 - g) • S.d y + g • σ := by
  rw [gate, map_add, map_smul, d_Q]; module

/-- **The closure gate**, end points: `y(0) = ỹ`, `d y(1) = σ̄`, `y(1)` is the closed state of
Proposition 5.2, and `y(g)` is the closure of `ỹ` at the target `(1 - g) d ỹ + g σ̄`. -/
theorem DefectInterface.gate_endpoints (σ : D) (y : W) :
    S.gate 0 σ y = y ∧ S.d (S.gate 1 σ y) = σ ∧ S.gate 1 σ y = S.close σ y ∧
      ∀ g : K, S.gate g σ y = S.close ((1 - g) • S.d y + g • σ) y := by
  refine ⟨by simp [gate], by simp [d_gate], by simp [gate, close_eq], fun g => ?_⟩
  rw [gate, close_eq, ← map_smul]
  congr 2
  module

/-- **The closure gate**: `y(g) = ỹ` exactly when `g = 0` or the mismatch `σ̄ - d ỹ` vanishes. -/
theorem DefectInterface.gate_eq_iff (g : K) (σ : D) (y : W) :
    S.gate g σ y = y ↔ g = 0 ∨ σ - S.d y = 0 := by
  rw [gate, add_eq_left, smul_eq_zero, ← map_zero S.Q, S.Q_injective.eq_iff]

/-- **The closure gate**: `d y(g) = σ̄` exactly when `g = 1` or the mismatch `σ̄ - d ỹ` vanishes. -/
theorem DefectInterface.d_gate_eq_iff (g : K) (σ : D) (y : W) :
    S.d (S.gate g σ y) = σ ↔ g = 1 ∨ σ - S.d y = 0 := by
  have e : S.d (S.gate g σ y) - σ = (g - 1) • (σ - S.d y) := by rw [d_gate]; module
  rw [← sub_eq_zero, e, smul_eq_zero, sub_eq_zero]

/-- The gated output is linear in the target and the state together, and commutes with a gauge:
closing `g y` through the gauged interface is `g` applied to the closure through the reference
interface. -/
lemma DefectInterface.gauge_gate (φ : W ≃ₗ[K] W) (g : K) (σ : D) (y : W) :
    (S.gauge φ).gate g σ (φ y) = φ (S.gate g σ y) := by
  simp [gate]

end AlbertEdgeTransport
