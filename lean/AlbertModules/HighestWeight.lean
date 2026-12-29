/-
"The Weight-Four Datum", Section 2.2: the meaning of the label `V_λ`.

The paper writes `V_λ` for the irreducible representation of `F₄` with the highest weight `λ`, and
`λ` is a combination of the fundamental weights `ω₁, …, ω₄` of Bourbaki. `HasHighestWeight φ S n`
says this for a real module `S` and `λ = n₁ ω₁ + … + n₄ ω₄`. After extension of the scalars to `ℂ`
the module is irreducible, and for every split basis of `ℂ ⊗ V`, that is for a Cartan subalgebra and
a system of positive roots with explicit root vectors, the vectors that are killed by the 24 root
vectors `E_α` form a line, on which the Cartan subalgebra acts by `λ`.

A module has at most one highest weight (`HasHighestWeight.unique`), an isomorphism of modules keeps
it (`HasHighestWeight.map`), and maps between modules with different highest weights are zero
(`HasHighestWeight.hom_eq_zero`). `hasHighestWeight_of_scan` is the criterion that is used for the
summands: the module is irreducible over `ℝ`, the Casimir operator is a number `c`, and a list of
weight vectors that spans has, up to factors, one vector whose weight `μ` satisfies
`(μ + 2ρ, μ) = c`. The irreducibility over `ℂ` follows, as this vector lies in every stable subspace
`N ≠ 0` and so in `N` and in its complex conjugate.

That there is exactly one such module for every dominant `λ` is the theorem of the highest weight.
It is not used and not proved.
-/
import AlbertModules.DerModule
import AlbertModules.RealModel
import WeightFourDatum.Weyl
import Mathlib.LinearAlgebra.Complex.Module

namespace AlbertModules

noncomputable section

open EiconalAlgebra WeightFourDatum
open Module (Basis finrank End)
open scoped TensorProduct ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']

/-! ### Complex conjugation -/

/-- The complex conjugation of `ℂ ⊗ W`. -/
def conjT : ℂ ⊗[ℝ] W →ₗ[ℝ] ℂ ⊗[ℝ] W :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

lemma conjT_tmul (z : ℂ) (w : W) : conjT (z ⊗ₜ[ℝ] w) = conj z ⊗ₜ[ℝ] w := rfl

lemma conjT_smul (z : ℂ) (x : ℂ ⊗[ℝ] W) : conjT (z • x) = conj z • conjT x := by
  induction x with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul a w =>
    rw [TensorProduct.smul_tmul', conjT_tmul, conjT_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, map_mul]

lemma conjT_conjT (x : ℂ ⊗[ℝ] W) : conjT (conjT x) = x := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a w => rw [conjT_tmul, conjT_tmul, Complex.conj_conj]

lemma conjT_baseChange (A : W →ₗ[ℝ] W') (x : ℂ ⊗[ℝ] W) :
    conjT (A.baseChange ℂ x) = A.baseChange ℂ (conjT x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a w => rfl

/-- A vector of `ℂ ⊗ W` is `1 ⊗ a + i ⊗ b`. -/
lemma exists_re_im (x : ℂ ⊗[ℝ] W) :
    ∃ a b : W, x = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I • (1 : ℂ) ⊗ₜ[ℝ] b := by
  induction x with
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [TensorProduct.tmul_add, smul_add]; abel⟩
  | tmul z w =>
    refine ⟨z.re • w, z.im • w, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp

lemma conjT_mem {S : Submodule ℝ W} {x : ℂ ⊗[ℝ] W} (hx : x ∈ S.baseChange ℂ) :
    conjT x ∈ S.baseChange ℂ := by
  rw [Submodule.baseChange_eq_span] at hx ⊢
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => ?_) (fun a u _ hu => ?_) hx
  · rintro _ ⟨w, hw, rfl⟩
    refine Submodule.subset_span ⟨w, hw, ?_⟩
    rw [TensorProduct.mk_apply, conjT_tmul, map_one]
  · rw [map_add]; exact add_mem hu hv
  · rw [conjT_smul]; exact Submodule.smul_mem _ _ hu

/-- `1 ⊗ w` lies in `ℂ ⊗ S` only for `w` in `S`. -/
lemma mem_of_tmul_mem {S : Submodule ℝ W} {w : W} (h : (1 : ℂ) ⊗ₜ[ℝ] w ∈ S.baseChange ℂ) :
    w ∈ S := by
  by_contra hw
  have h1 : Disjoint S (Submodule.span ℝ {w}) := by
    rw [Submodule.disjoint_span_singleton]
    exact fun h2 => (hw h2).elim
  have h2 := eq_zero_of_mem_baseChange ℂ h1 h
    (Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) (Submodule.mem_span_singleton_self w))
  have h3 := congrArg (TensorProduct.lid ℝ W ∘ Complex.reLm.rTensor W) h2
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, map_zero, TensorProduct.lid_tmul,
    Complex.reLm_coe, Complex.one_re, one_smul] at h3
  exact hw (h3 ▸ S.zero_mem)

/-- The conjugate of a complex subspace. -/
def conjS (N : Submodule ℂ (ℂ ⊗[ℝ] W)) : Submodule ℂ (ℂ ⊗[ℝ] W) where
  carrier := {x | conjT x ∈ N}
  add_mem' hx hy := by
    change conjT _ ∈ N
    rw [map_add]; exact N.add_mem hx hy
  zero_mem' := by
    change conjT _ ∈ N
    rw [map_zero]; exact N.zero_mem
  smul_mem' z x hx := by
    change conjT _ ∈ N
    rw [conjT_smul]; exact N.smul_mem _ hx

lemma mem_conjS {N : Submodule ℂ (ℂ ⊗[ℝ] W)} {x : ℂ ⊗[ℝ] W} : x ∈ conjS N ↔ conjT x ∈ N := Iff.rfl

/-! ### The operators of `𝔣₄` on `ℂ ⊗ W` -/

variable {φ : End ℝ V →ₗ[ℝ] End ℝ W} {φ' : End ℝ V →ₗ[ℝ] End ℝ W'}

lemma conjT_rep (x y : ℂ ⊗[ℝ] V) (u : ℂ ⊗[ℝ] W) :
    conjT (extRep ℂ φ ((realE.baseChange ℂ).delta x y) u) =
      extRep ℂ φ ((realE.baseChange ℂ).delta (conjT x) (conjT y)) (conjT u) := by
  rw [← deltaL_apply, ← deltaL_apply]
  induction x with
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply] at hx hx' ⊢; rw [hx, hx']
  | tmul a x =>
  induction y with
  | add y y' hy hy' =>
    simp only [map_add, LinearMap.add_apply] at hy hy' ⊢; rw [hy, hy']
  | tmul c y =>
    rw [conjT_tmul, conjT_tmul, deltaL_apply, deltaL_apply, delta_tmul, delta_tmul, map_smul,
      map_smul, LinearMap.smul_apply, LinearMap.smul_apply, conjT_smul, extRep_baseChange,
      conjT_baseChange, map_mul]

lemma Stable.conjS {N : Submodule ℂ (ℂ ⊗[ℝ] W)} (hN : Stable (realE.baseChange ℂ) (extRep ℂ φ) N) :
    Stable (realE.baseChange ℂ) (extRep ℂ φ) (conjS N) := fun x y u hu => by
  rw [mem_conjS, conjT_rep]
  exact hN _ _ _ hu

/-- If `S` is irreducible over `ℝ` and there is a vector `v ≠ 0` that lies in every stable subspace
`N ≠ 0` of `ℂ ⊗ S`, then `ℂ ⊗ S` is irreducible: `v` lies in `N` and in the conjugate of `N`, the
intersection of the two is the complexification of a real subspace, and this subspace is `S`. -/
theorem irreducible_complex {S : Submodule ℝ W}
    (hirr : ∀ U ≤ S, Stable realE φ U → U = ⊥ ∨ U = S) {v : ℂ ⊗[ℝ] W}
    (hv : ∀ N ≤ S.baseChange ℂ, N ≠ ⊥ → Stable (realE.baseChange ℂ) (extRep ℂ φ) N →
      v ∈ N ∧ v ≠ 0) {N : Submodule ℂ (ℂ ⊗[ℝ] W)} (hNS : N ≤ S.baseChange ℂ)
    (hN : Stable (realE.baseChange ℂ) (extRep ℂ φ) N) : N = ⊥ ∨ N = S.baseChange ℂ := by
  refine or_iff_not_imp_left.2 fun h0 => le_antisymm hNS ?_
  have h1 : conjS N ≤ S.baseChange ℂ := fun x hx => by
    have h2 := conjT_mem (hNS hx)
    rwa [conjT_conjT] at h2
  have h2 : conjS N ≠ ⊥ := fun h2 => h0 <| (Submodule.eq_bot_iff _).2 fun x hx => by
    have h3 : conjT x ∈ conjS N := by rw [mem_conjS, conjT_conjT]; exact hx
    rw [h2, Submodule.mem_bot] at h3
    rw [← conjT_conjT x, h3, map_zero]
  obtain ⟨h3, h5⟩ := hv N hNS h0 hN
  have h4 := (hv _ h1 h2 hN.conjS).1
  let U : Submodule ℝ W := ((N ⊓ conjS N).restrictScalars ℝ).comap (TensorProduct.mk ℝ ℂ W 1)
  have hU : ∀ w, w ∈ U ↔ (1 : ℂ) ⊗ₜ[ℝ] w ∈ N := fun w => by
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    change conjT ((1 : ℂ) ⊗ₜ[ℝ] w) ∈ N
    rwa [conjT_tmul, map_one]
  have h6 : U ≠ ⊥ := fun h6 => by
    obtain ⟨a, b, rfl⟩ := exists_re_im v
    rw [mem_conjS, map_add, conjT_smul, conjT_tmul, conjT_tmul, map_one, Complex.conj_I] at h4
    have ha : (1 : ℂ) ⊗ₜ[ℝ] a ∈ N := by
      have h7 := N.smul_mem (2⁻¹ : ℂ) (N.add_mem h3 h4)
      convert h7 using 1
      module
    have hb : (1 : ℂ) ⊗ₜ[ℝ] b ∈ N := by
      have h7 := N.smul_mem (-Complex.I) (N.sub_mem h3 ha)
      rw [add_sub_cancel_left, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h7
      exact h7
    have h8 := (hU a).2 ha
    have h9 := (hU b).2 hb
    rw [h6, Submodule.mem_bot] at h8 h9
    exact h5 (by rw [h8, h9]; simp)
  have h7 : U = S := (hirr U (fun w hw => mem_of_tmul_mem (hNS ((hU w).1 hw))) fun x y w hw => by
    rw [hU] at hw ⊢
    have h8 := hN (1 ⊗ₜ x) (1 ⊗ₜ y) _ hw
    rwa [delta_tmul, mul_one, one_smul, extRep_baseChange, LinearMap.baseChange_tmul] at h8
    ).resolve_left h6
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  exact (hU w).1 (h7 ▸ hw)

/-! ### The label `V_λ` -/

/-- The real module `S ⊂ W` is `V_λ` for `λ = n₁ ω₁ + … + n₄ ω₄`: it is stable and not zero, the
complexification `ℂ ⊗ S` is irreducible, and for every split basis `b` of `ℂ ⊗ V` the vectors of
`ℂ ⊗ S` that are killed by the root vectors `E_α` of the 24 positive roots are the multiples of one
vector `v ≠ 0`, on which `Hⱼ` acts by the coordinate `λⱼ`. (`Weyl.wt n` is `λ` multiplied by 2.) -/
structure HasHighestWeight (φ : End ℝ V →ₗ[ℝ] End ℝ W) (S : Submodule ℝ W) (n : Fin 4 → ℤ) :
    Prop where
  stable : Stable realE φ S
  ne_bot : S ≠ ⊥
  irreducible : ∀ N ≤ S.baseChange ℂ, Stable (realE.baseChange ℂ) (extRep ℂ φ) N →
    N = ⊥ ∨ N = S.baseChange ℂ
  top_line : ∀ b : Basis (Fin 26) ℂ (ℂ ⊗[ℝ] V),
    IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b → ∃ v ∈ S.baseChange ℂ, v ≠ 0 ∧
      (∀ i : Fin 24, extRep ℂ φ (rootE (realE.baseChange ℂ) b i) v = 0) ∧
      (∀ j : Fin 4, extRep ℂ φ (cartan (realE.baseChange ℂ) b j) v =
        ((Weyl.wt n j : ℂ) / 2) • v) ∧
      ∀ u ∈ S.baseChange ℂ, (∀ i : Fin 24, extRep ℂ φ (rootE (realE.baseChange ℂ) b i) u = 0) →
        u ∈ Submodule.span ℂ {v}

/-- The criterion for the summands: `S` is irreducible over `ℝ`, the Casimir operator is `c` on `S`,
and for every split basis there is a list of weight vectors that spans `ℂ ⊗ S`, in which all vectors
with `(μ + 2ρ, μ) = c` are multiples of one vector of weight `λ`. -/
theorem hasHighestWeight_of_scan [FiniteDimensional ℝ W] (hφ : IsRep realE φ) {S : Submodule ℝ W}
    (hS : Stable realE φ S) (h0 : S ≠ ⊥) (hirr : ∀ U ≤ S, Stable realE φ U → U = ⊥ ∨ U = S) {c : ℤ}
    (hc : ∀ u ∈ S, casimir realE_nondegenerate φ u = (c : ℝ) • u) {n : Fin 4 → ℤ}
    (hv : ∀ b, IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b → ∃ v,
      IsScan (realE.baseChange ℂ) b (extRep ℂ φ) (S.baseChange ℂ) c v ∧
        IsWeight (realE.baseChange ℂ) b (extRep ℂ φ) (Weyl.wt n) v) : HasHighestWeight φ S n := by
  have hB := baseChange_nondegenerate ℂ realE_nondegenerate
  have hc' : ∀ u ∈ S.baseChange ℂ, casimir hB (extRep ℂ φ) u = (c : ℂ) • u := fun u hu => by
    rw [casimir_extend_of_eq ℂ realE_nondegenerate hc u hu]; simp
  have hSK : S.baseChange ℂ ≠ ⊥ := fun h1 => h0 <| Submodule.baseChange_injective (A := ℂ) (by
    rw [h1, Submodule.baseChange_bot])
  refine ⟨hS, h0, fun N hN hst => ?_, fun b h => ?_⟩
  · obtain ⟨b, h⟩ := exists_splitBasis_complex
    obtain ⟨v, h1, -⟩ := hv b h
    exact irreducible_complex hirr (fun N hN hN0 hst => h1.mem h hB (hφ.extend ℂ) hN hN0 hst
      fun u hu => hc' u (hN hu)) hN hst
  · obtain ⟨v, h1, h2⟩ := hv b h
    have h3 := h1.mem h hB (hφ.extend ℂ) le_rfl hSK (hS.extend ℂ) hc'
    obtain ⟨ι, _, s, w, k1, k2, k3, k4⟩ := id h1
    obtain ⟨u, hu, hu0, hu1, -⟩ := exists_top h hB (hφ.extend ℂ) k1 k3 hSK (hS.extend ℂ) k2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
      (h1.mem_span h hB (hφ.extend ℂ) (hS.extend ℂ) hc' hu hu1)
    have ha : a ≠ 0 := fun ha => hu0 (by rw [ha, zero_smul])
    refine ⟨v, h3.1, h3.2, fun i => ?_, h2, fun u hu h4 => ?_⟩
    · have h4 := (isTop_iff h (extRep ℂ φ) _).1 hu1 i
      rw [map_smul, smul_eq_zero] at h4
      exact h4.resolve_left ha
    · exact h1.mem_span h hB (hφ.extend ℂ) (hS.extend ℂ) hc' hu ((isTop_iff h _ _).2 h4)

/-! ### Uniqueness and isomorphisms -/

lemma wt_injective {n n' : Fin 4 → ℤ} (h : Weyl.wt n = Weyl.wt n') : n = n' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [Weyl.wt, Weyl.om, Fin.sum_univ_four, Matrix.cons_val] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp <;> omega

/-- A module has at most one highest weight. -/
theorem HasHighestWeight.unique {S : Submodule ℝ W} {n n' : Fin 4 → ℤ} (h : HasHighestWeight φ S n)
    (h' : HasHighestWeight φ S n') : n = n' := by
  obtain ⟨b, hb⟩ := exists_splitBasis_complex
  obtain ⟨v, h1, h2, h3, h4, -⟩ := h.top_line b hb
  obtain ⟨v', -, -, -, h4', h5'⟩ := h'.top_line b hb
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (h5' v h1 h3)
  refine wt_injective (funext fun j => ?_)
  have h6 := h4 j
  rw [map_smul, h4', smul_comm] at h6
  have h7 := smul_left_injective ℂ h2 h6
  have h8 : (Weyl.wt n' j : ℂ) = Weyl.wt n j := by linear_combination 2 * h7
  exact_mod_cast h8.symm

/-- A module with a highest weight is irreducible over `ℝ`. -/
theorem HasHighestWeight.irreducible_real {S : Submodule ℝ W} {n : Fin 4 → ℤ}
    (h : HasHighestWeight φ S n) {U : Submodule ℝ W} (hU : U ≤ S) (hst : Stable realE φ U) :
    U = ⊥ ∨ U = S := by
  have h1 : U.baseChange ℂ ≤ S.baseChange ℂ := by
    rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span]
    exact Submodule.span_mono (Submodule.map_mono hU)
  refine (h.irreducible _ h1 (hst.extend ℂ)).imp (fun h2 => ?_) fun h2 => ?_
  · exact Submodule.baseChange_injective (A := ℂ) (by rw [h2, Submodule.baseChange_bot])
  · exact Submodule.baseChange_injective (A := ℂ) h2

variable {f : W →ₗ[ℝ] W'}

lemma baseChange_rep {S : Submodule ℝ W}
    (hf : ∀ x y, ∀ u ∈ S, f (φ (realE.delta x y) u) = φ' (realE.delta x y) (f u))
    (x y : ℂ ⊗[ℝ] V) {u : ℂ ⊗[ℝ] W} (hu : u ∈ S.baseChange ℂ) :
    f.baseChange ℂ (extRep ℂ φ ((realE.baseChange ℂ).delta x y) u) =
      extRep ℂ φ' ((realE.baseChange ℂ).delta x y) (f.baseChange ℂ u) := by
  refine delta_induction ℂ (p := fun A => f.baseChange ℂ (extRep ℂ φ A u) =
    extRep ℂ φ' A (f.baseChange ℂ u)) (fun x y => ?_) (fun A A' h h' => ?_) (fun a A h => ?_) x y
  · rw [extRep_baseChange, extRep_baseChange]
    rw [Submodule.baseChange_eq_span] at hu
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => ?_) (fun a u _ hu => ?_) hu
    · rintro _ ⟨w, hw, rfl⟩
      simp only [TensorProduct.mk_apply, LinearMap.baseChange_tmul, hf x y w hw]
    · simp only [map_add, hu, hv]
    · simp only [map_smul, hu]
  · simp only [map_add, LinearMap.add_apply, h, h']
  · simp only [map_smul, LinearMap.smul_apply, h]

lemma map_baseChange (S : Submodule ℝ W) :
    (S.map f).baseChange ℂ = (S.baseChange ℂ).map (f.baseChange ℂ) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ w, ⟨w, hw, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨f w, ⟨w, hw, rfl⟩, by simp⟩

lemma baseChange_injOn {S : Submodule ℝ W} (hinj : ∀ u ∈ S, f u = 0 → u = 0) {u : ℂ ⊗[ℝ] W}
    (hu : u ∈ S.baseChange ℂ) (h0 : f.baseChange ℂ u = 0) : u = 0 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (f ∘ₗ S.subtype)
    (LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext (hinj w w.2 hw))
  have h1 : (S.subtype ∘ₗ g).baseChange ℂ (f.baseChange ℂ u) = u := by
    rw [Submodule.baseChange_eq_span] at hu
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => ?_) (fun a u _ hu => ?_) hu
    · rintro _ ⟨w, hw, rfl⟩
      have h2 := LinearMap.congr_fun hg ⟨w, hw⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h2
      simp [h2]
    · rw [map_add, map_add, hu, hv]
    · rw [map_smul, map_smul, hu]
  rw [← h1, h0, map_zero]

/-- An isomorphism of modules keeps the highest weight. It is given by a linear map `f` that is
injective on `S` and commutes with the operators on `S`. -/
theorem HasHighestWeight.map {S : Submodule ℝ W} {n : Fin 4 → ℤ} (h : HasHighestWeight φ S n)
    (hf : ∀ x y, ∀ u ∈ S, f (φ (realE.delta x y) u) = φ' (realE.delta x y) (f u))
    (hinj : ∀ u ∈ S, f u = 0 → u = 0) : HasHighestWeight φ' (S.map f) n := by
  have hS := h.stable.extend ℂ
  have hR : ∀ b (i : Fin 24), ∀ u ∈ S.baseChange ℂ,
      f.baseChange ℂ (extRep ℂ φ (rootE (realE.baseChange ℂ) b i) u) =
        extRep ℂ φ' (rootE (realE.baseChange ℂ) b i) (f.baseChange ℂ u) :=
    fun b i u hu => baseChange_rep hf _ _ hu
  refine ⟨?_, fun h0 => h.ne_bot ?_, fun N hN hst => ?_, fun b hb => ?_⟩
  · rintro x y _ ⟨u, hu, rfl⟩
    exact ⟨_, h.stable x y u hu, hf x y u hu⟩
  · refine (Submodule.eq_bot_iff _).2 fun u hu => hinj u hu ?_
    have h1 : f u ∈ S.map f := ⟨u, hu, rfl⟩
    rwa [h0, Submodule.mem_bot] at h1
  · rw [map_baseChange] at hN ⊢
    have h1 : N = (S.baseChange ℂ ⊓ N.comap (f.baseChange ℂ)).map (f.baseChange ℂ) := by
      refine le_antisymm (fun x hx => ?_) ?_
      · obtain ⟨u, hu, rfl⟩ := hN hx
        exact ⟨u, ⟨hu, hx⟩, rfl⟩
      · rintro _ ⟨u, hu, rfl⟩; exact hu.2
    rcases h.irreducible (S.baseChange ℂ ⊓ N.comap (f.baseChange ℂ)) inf_le_left
      (fun x y u hu => ⟨hS x y u hu.1, by
        change f.baseChange ℂ _ ∈ N
        rw [baseChange_rep hf _ _ hu.1]; exact hst _ _ _ hu.2⟩) with h2 | h2
    · left; rw [h1, h2, Submodule.map_bot]
    · right; rw [h1, h2]
  · obtain ⟨v, h1, h2, h3, h4, h5⟩ := h.top_line b hb
    refine ⟨f.baseChange ℂ v, ?_, fun h0 => h2 (baseChange_injOn hinj h1 h0), fun i => ?_,
      fun j => ?_, fun u hu hu' => ?_⟩
    · rw [map_baseChange]; exact ⟨v, h1, rfl⟩
    · rw [← hR b i v h1, h3, map_zero]
    · have h6 := congrArg (f.baseChange ℂ) (h4 j)
      rw [cartan, map_smul, LinearMap.smul_apply] at h6 ⊢
      rw [← baseChange_rep hf _ _ h1, ← map_smul, h6, map_smul]
    · rw [map_baseChange] at hu
      obtain ⟨u, hu, rfl⟩ := hu
      have h6 : u ∈ Submodule.span ℂ {v} := h5 u hu fun i =>
        baseChange_injOn hinj (hS _ _ u hu) (by rw [hR b i u hu]; exact hu' i)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h6
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The other direction: `S` has the highest weight of its image. -/
theorem HasHighestWeight.of_map {S : Submodule ℝ W} {n : Fin 4 → ℤ} (hS : Stable realE φ S)
    (hf : ∀ x y, ∀ u ∈ S, f (φ (realE.delta x y) u) = φ' (realE.delta x y) (f u))
    (hinj : ∀ u ∈ S, f u = 0 → u = 0) (h : HasHighestWeight φ' (S.map f) n) :
    HasHighestWeight φ S n := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (f ∘ₗ S.subtype)
    (LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext (hinj w w.2 hw))
  have hg' : ∀ u ∈ S, (S.subtype ∘ₗ g) (f u) = u := fun u hu =>
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨u, hu⟩)
  have h1 := h.map (f := S.subtype ∘ₗ g) (φ' := φ) (fun x y u hu => by
    obtain ⟨u, hu, rfl⟩ := hu
    rw [← hf x y u hu, hg' _ (hS x y u hu), hg' u hu]) (fun u hu h0 => by
    obtain ⟨u, hu, rfl⟩ := hu
    rw [hg' u hu] at h0
    rw [h0, map_zero])
  have h2 : (S.map f).map (S.subtype ∘ₗ g) = S := by
    ext u
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rw [hg' w hw]; exact hw
    · exact fun hu => ⟨f u, ⟨u, hu, rfl⟩, hg' u hu⟩
  rwa [h2] at h1

/-- Between modules with different highest weights there is no equivariant map except zero. -/
theorem HasHighestWeight.hom_eq_zero {S : Submodule ℝ W} {S' : Submodule ℝ W'} {n n' : Fin 4 → ℤ}
    (h : HasHighestWeight φ S n) (h' : HasHighestWeight φ' S' n') (hn : n ≠ n')
    (hf : ∀ x y, ∀ u ∈ S, f (φ (realE.delta x y) u) = φ' (realE.delta x y) (f u))
    (hS : ∀ u ∈ S, f u ∈ S') : ∀ u ∈ S, f u = 0 := by
  rcases h.irreducible_real (U := S ⊓ LinearMap.ker f) inf_le_left (fun x y u hu =>
    ⟨h.stable x y u hu.1, LinearMap.mem_ker.2 (by
      rw [hf x y u hu.1, LinearMap.mem_ker.1 hu.2, map_zero])⟩) with h1 | h1
  · have h2 := h.map hf fun u hu h0 => by
      have h3 : u ∈ S ⊓ LinearMap.ker f := ⟨hu, h0⟩
      rwa [h1, Submodule.mem_bot] at h3
    have h3 := (h'.irreducible_real (Submodule.map_le_iff_le_comap.2 hS) h2.stable).resolve_left
      h2.ne_bot
    rw [h3] at h2
    exact (hn (h2.unique h')).elim
  · intro u hu
    rw [← h1] at hu
    exact LinearMap.mem_ker.1 hu.2

end

end AlbertModules
