/-
"The Weight-Four Datum", Section 5: the cyclic Jacobi tensor
`𝒪(a, b, c) = D_{a,b} ⊗ c + D_{b,c} ⊗ a + D_{c,a} ⊗ b` (Definition 5.1), Lemmas 5.1 and 5.2, and the
statement `im 𝒪 = ker q` of Theorem 5.5.

The paper takes `im 𝒪 = 273 ⊕ 1053` from Schur's lemma and one witness. Here the preimages are
written down: with an orthonormal basis `eᵢ`,

  `∑ᵢ 𝒪(X eᵢ, eᵢ, d) = 3 X ⊗ d - 2 N(X ⊗ d)`,  `N = ½ (Δ + q* q)`

(`sum_Ob`). On `ker q` the right side is `(3 - Δ)(X ⊗ d)`, and `(3 - Δ)(Δ + 5) = 12` there, because
`(Δ + 3)(Δ - 1) = 0`. So every element of `ker q` is a value of `𝒪` (`range_Ob`). The dimensions
1326 of the image and 1274 of the kernel follow.
-/
import WeightFourDatum.Channels
import Mathlib.Analysis.InnerProductSpace.ExteriorPower

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Definition 5.1: the cyclic Jacobi tensor
`𝒪(a, b, c) = D_{a,b} ⊗ c + D_{b,c} ⊗ a + D_{c,a} ⊗ b`. -/
def Ob (a b c : V) : T :=
  dd (a : Albert) b ⊗ₜ[ℝ] c + dd (b : Albert) c ⊗ₜ[ℝ] a + dd (c : Albert) a ⊗ₜ[ℝ] b

lemma Ob_rotate (a b c : V) : Ob b c a = Ob a b c := by rw [Ob, Ob]; abel

lemma Ob_swap (a b c : V) : Ob b a c = -Ob a b c := by
  rw [Ob, Ob, dd_swap (a : Albert) b, dd_swap (c : Albert) a, dd_swap (b : Albert) c]
  simp only [TensorProduct.neg_tmul]
  abel

lemma Ob_self (a c : V) : Ob a a c = 0 := by
  rw [Ob, dd_self, dd_swap (a : Albert) c, TensorProduct.zero_tmul, TensorProduct.neg_tmul]
  abel

/-- Lemma 5.1: `𝒪` is an alternating trilinear map. -/
def ObAlt : V [⋀^Fin 3]→ₗ[ℝ] T :=
  { MultilinearMap.mk' (fun v : Fin 3 → V => Ob (v 0) (v 1) (v 2))
      (fun v i x y => by
        fin_cases i <;> simp [Ob, TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel)
      (fun v i r x => by
        fin_cases i <;> simp [Ob, TensorProduct.smul_tmul', TensorProduct.tmul_smul]) with
    map_eq_zero_of_eq' := fun v i j h hij => by
      change Ob (v 0) (v 1) (v 2) = 0
      have h1 : ∀ a b : V, Ob a b a = 0 := fun a b => by rw [← Ob_rotate, ← Ob_rotate, Ob_self]
      have h2 : ∀ a b : V, Ob a b b = 0 := fun a b => by rw [← Ob_rotate, Ob_self]
      fin_cases i <;> fin_cases j <;> simp_all [Ob_self] }

@[simp] lemma ObAlt_apply (v : Fin 3 → V) : ObAlt v = Ob (v 0) (v 1) (v 2) := rfl

/-- The linear map `Λ³V → 𝔣₄ ⊗ V` given by `𝒪`. -/
def ObL : ⋀[ℝ]^3 V →ₗ[ℝ] T := exteriorPower.alternatingMapLinearEquiv ObAlt

/-- The element `a ∧ b ∧ c` of `Λ³V`. -/
def wedge (a b c : V) : ⋀[ℝ]^3 V := exteriorPower.ιMulti ℝ 3 ![a, b, c]

@[simp] lemma ObL_wedge (a b c : V) : ObL (wedge a b c) = Ob a b c := by
  rw [ObL, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

lemma span_wedge : Submodule.span ℝ {x | ∃ a b c : V, x = wedge a b c} = ⊤ := by
  rw [← exteriorPower.ιMulti_span]
  congr 1
  ext x
  constructor
  · rintro ⟨a, b, c, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, v 2, by
      rw [wedge]; exact congrArg _ (funext fun i => by fin_cases i <;> rfl)⟩

/-- Two linear maps on `Λ³V` that agree on the elements `a ∧ b ∧ c` are equal. -/
lemma wedge_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : ⋀[ℝ]^3 V →ₗ[ℝ] M}
    (h : ∀ a b c, f (wedge a b c) = g (wedge a b c)) : f = g :=
  LinearMap.ext_on span_wedge (by rintro _ ⟨a, b, c, rfl⟩; exact h a b c)

/-- Lemma 5.2: `q(𝒪(a, b, c)) = 0`. -/
theorem q_Ob (a b c : V) : q (Ob a b c) = 0 := by
  refine Subtype.ext ?_
  have h := D_cyclic (a : Albert) b c
  rw [Ob, map_add, map_add, q_tmul, q_tmul, q_tmul, Submodule.coe_add, Submodule.coe_add, coe_act,
    coe_act, coe_act, ev_dd_apply, ev_dd_apply, ev_dd_apply]
  exact h

theorem q_comp_ObL : q ∘ₗ ObL = 0 := wedge_ext fun a b c => by
  rw [LinearMap.comp_apply, ObL_wedge, q_Ob, LinearMap.zero_apply]

/-! ### The image -/

/-- The traceless part of an element. -/
def traceless : Albert →ₗ[ℝ] V where
  toFun x := ⟨x - (3⁻¹ * tr x) • (1 : Albert), by
    rw [LinearMap.mem_ker, map_sub, map_smul, tr_one, smul_eq_mul]; ring⟩
  map_add' x y := Subtype.ext (by
    simp only [map_add, Submodule.coe_add]; module)
  map_smul' r x := Subtype.ext (by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul]; module)

lemma coe_traceless (x : Albert) :
    (traceless x : Albert) = x - (3⁻¹ * tr x) • (1 : Albert) := rfl

lemma dd_traceless_right (a x : Albert) : dd a (traceless x : Albert) = dd a x := by
  rw [coe_traceless, map_sub, map_smul, dd_one, smul_zero, sub_zero]

lemma dd_traceless_left (a x : Albert) : dd (traceless x : Albert) a = dd x a := by
  rw [dd_swap, dd_traceless_right, ← dd_swap]

lemma ev_traceless (X : f4) (x : Albert) : ev X (traceless x : Albert) = ev X x := by
  rw [coe_traceless, map_sub, map_smul, ev_one, smul_zero, sub_zero]

section Basis

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Albert)

/-- `∑ᵢ D_{X eᵢ, eᵢ} = 3 X`. -/
lemma sum_dd_ev (X : f4) : ∑ i, dd (ev X (e i)) (e i) = (3 : ℝ) • X := by
  refine ext_inner_right ℝ fun Y => ?_
  rw [sum_inner, inner_smul_left, RCLike.conj_to_real, inner_f4_eq_sum e, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_dd]; ring

/-- `∑ᵢ 𝒪(X eᵢ, eᵢ, d) = 3 X ⊗ d - 2 N(X ⊗ d)`; the `eᵢ` are replaced by their traceless parts. -/
lemma sum_Ob (X : f4) (d : V) : ∑ i, Ob (act X (e i)) (traceless (e i)) d =
    (3 : ℝ) • X ⊗ₜ[ℝ] d - (2 : ℝ) • crossN (X ⊗ₜ[ℝ] d) := by
  have h1 : ∀ i, Ob (act X (e i)) (traceless (e i)) d = dd (ev X (e i)) (e i) ⊗ₜ[ℝ] d -
      dd (d : Albert) (e i) ⊗ₜ[ℝ] act X (e i) +
        dd (d : Albert) (ev X (e i)) ⊗ₜ[ℝ] traceless (e i) := fun i => by
    rw [Ob, dd_traceless_right, dd_traceless_left, coe_act, dd_swap (d : Albert) (e i),
      TensorProduct.neg_tmul]
    abel
  have h2 : ∑ i, dd (d : Albert) (ev X (e i)) ⊗ₜ[ℝ] traceless (e i) = -crossN (X ⊗ₜ[ℝ] d) := by
    refine TensorProduct.ext_iff_inner_right.2 fun Y u => ?_
    have h3 : ∀ i, (inner ℝ (dd (d : Albert) (ev X (e i)) ⊗ₜ[ℝ] traceless (e i))
        (Y ⊗ₜ[ℝ] u) : ℝ) =
        2⁻¹ * (inner ℝ (ev X (ev Y d)) (e i) * inner ℝ (u : Albert) (e i)) := fun i => by
      have h4 : (inner ℝ (traceless (e i)) u : ℝ) = inner ℝ (e i) (u : Albert) := by
        change (inner ℝ (traceless (e i) : Albert) (u : Albert) : ℝ) = _
        rw [coe_traceless, inner_sub_left, inner_smul_left, inner_one, u.2, mul_zero, sub_zero]
      rw [TensorProduct.inner_tmul, inner_dd, h4, ev_skew X, ev_skew Y, neg_neg,
        real_inner_comm (u : Albert)]
      ring
    rw [sum_inner, Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum,
      sum_inner_mul_inner', inner_neg_left, inner_crossN, ev_skew X]
    ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, ← TensorProduct.sum_tmul,
    sum_dd_ev, ← crossN_tmul e, TensorProduct.smul_tmul']
  module

end Basis

/-- `im 𝒪 = ker q`; by `ker_q` this is the sum of the channels **273** and **1053**. -/
theorem range_ObL : LinearMap.range ObL = LinearMap.ker q := by
  refine le_antisymm ?_ fun t ht => ?_
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun q_comp_ObL x
  · have h : ∀ t : T, (3 : ℝ) • t - (2 : ℝ) • crossN t ∈ LinearMap.range ObL := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul X d =>
        rw [← sum_Ob (unitBasis Oct.stdBasis)]
        exact sum_mem fun i _ => ⟨_, ObL_wedge _ _ _⟩
      | add x y hx hy =>
        have := add_mem hx hy
        rwa [show (3 : ℝ) • x - (2 : ℝ) • crossN x + ((3 : ℝ) • y - (2 : ℝ) • crossN y) =
          (3 : ℝ) • (x + y) - (2 : ℝ) • crossN (x + y) by rw [map_add]; module] at this
    rw [LinearMap.mem_ker] at ht
    have h1 := h (cross t + (5 : ℝ) • t)
    have hq : q (cross t + (5 : ℝ) • t) = 0 := by
      have h2 := LinearMap.congr_fun q_cross t
      rw [LinearMap.comp_apply, LinearMap.smul_apply, ht, smul_zero] at h2
      rw [map_add, map_smul, h2, ht, smul_zero, add_zero]
    have h3 : (3 : ℝ) • (cross t + (5 : ℝ) • t) - (2 : ℝ) • crossN (cross t + (5 : ℝ) • t) =
        (12 : ℝ) • t := by
      rw [crossN, LinearMap.smul_apply, LinearMap.add_apply, qq_apply_eq_zero hq, map_add, map_smul,
        cross_sq_of_ker ht]
      module
    rw [h3] at h1
    have h4 := Submodule.smul_mem _ (12 : ℝ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h4

theorem finrank_wedge : finrank ℝ (⋀[ℝ]^3 V) = 2600 := by
  rw [exteriorPower.finrank_eq, finrank_V]; rfl

/-- The image of `𝒪` has dimension 1326. -/
theorem finrank_range_ObL : finrank ℝ (LinearMap.range ObL) = 1326 := by
  rw [range_ObL, finrank_ker_q]

/-- The kernel of `𝒪` has dimension 1274. -/
theorem finrank_ker_ObL : finrank ℝ (LinearMap.ker ObL) = 1274 := by
  have h := LinearMap.finrank_range_add_finrank_ker ObL
  rw [finrank_range_ObL, finrank_wedge] at h
  omega

end

end WeightFourDatum
