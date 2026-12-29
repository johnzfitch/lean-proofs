/-
"The Weight-Four Datum", Section 2.2: the real Albert algebra of that paper as a case of the eiconal
algebras of "Eiconal Algebras in Dimension Twenty-Six".

The traceless part `V` with the trace form and the product `a * b = (a ∘ b)°` is an eiconal algebra
of dimension 26 with `ρ = 0`, and its operators `δ(a, b)` are the derivations `D_{a,b}`
(`delta_realE`). A representation `r` of the Lie algebra `𝔣₄` gives a module in the sense of
`TopVector.lean` (`ofRep r`). The Casimir operator of that file is the operator `C₂ = -∑_C T_C T_C`
over an orthonormal basis `T_C` of `𝔣₄` for the root form (`casimir_ofRep`). The complex numbers are
an algebraically closed extension of the real numbers, so `ℂ ⊗ V` has a split basis.
-/
import AlbertModules.Extension
import WeightFourDatum.EquivariantMaps
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.PID

namespace AlbertModules

noncomputable section

open EiconalAlgebra WeightFourDatum
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The traceless part `V` of the real Albert algebra as an eiconal algebra. -/
def realE : EiconalAlgebra ℝ V where
  B := innerₗ V
  mul := starV
  symm x y := real_inner_comm y x
  comm := starV_comm
  assoc_form x y z := by
    change (inner ℝ (starV x y) z : ℝ) = inner ℝ x (starV y z)
    rw [starV_comm, starV_symm]
  eiconal x := by
    have h := starV_polar x x x
    change starV x (starV x x) = (6⁻¹ * (inner ℝ x x : ℝ)) • x
    linear_combination (norm := module) (3⁻¹ : ℝ) • h

lemma realE_B (x y : V) : realE.B x y = inner ℝ x y := rfl

lemma realE_mul (x y : V) : realE.mul x y = starV x y := rfl

/-- `δ(a, b)` is the derivation `D_{a,b}`. -/
theorem delta_realE (a b : V) : realE.delta a b = actV (dd (a : Albert) b) := by
  refine LinearMap.ext fun c => ?_
  rw [actV_apply, act_dd_starV, MetricAlgebra.delta_apply]; rfl

/-- The form of the real model is nondegenerate, since it is positive definite. -/
theorem realE_nondegenerate : realE.B.Nondegenerate := by
  have key : ∀ x, (∀ y, realE.B x y = 0) → x = 0 := fun x h => inner_self_eq_zero.1 (h x)
  exact ⟨key, fun y h => key y fun x => (real_inner_comm x y).trans (h x)⟩

lemma dualBasis_realE {ι : Type*} [Fintype ι] [DecidableEq ι] (v : OrthonormalBasis ι ℝ V) (i : ι) :
    realE.B.dualBasis realE_nondegenerate v.toBasis i = v i := by
  refine sub_eq_zero.1 (MetricAlgebra.eq_zero realE_nondegenerate fun y => ?_)
  refine basis_induction v.toBasis (p := fun y => realE.B _ y = 0) (map_zero _) (fun j => ?_)
    (fun x y h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun a x h1 => by rw [map_smul, h1, smul_zero]) y
  rw [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.apply_dualBasis_left, realE_B,
    OrthonormalBasis.coe_toBasis, v.inner_eq_ite]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

/-- In the real model `ρ = ∑ vᵢ ⋆ vᵢ` is zero. -/
theorem realE_rho : realE.rho realE_nondegenerate = 0 := by
  rw [MetricAlgebra.rho_eq_sum realE_nondegenerate (stdOrthonormalBasis ℝ V).toBasis,
    ← sum_starV (stdOrthonormalBasis ℝ V)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dualBasis_realE, OrthonormalBasis.coe_toBasis]; rfl

/-- `ℂ ⊗ V` has a split basis. -/
theorem exists_splitBasis_complex : ∃ b : Basis (Fin 26) ℂ (ℂ ⊗[ℝ] V),
    IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b :=
  exists_splitBasis (baseChange_nondegenerate ℂ realE_nondegenerate)
    (baseChange_rho_eq_zero ℂ realE_nondegenerate realE_rho)
    (by rw [Module.finrank_baseChange, finrank_V])

/-! ### Representations of `𝔣₄` -/

/-- The derivations `D_{a,b}` with traceless `a`, `b` span `𝔣₄`. -/
theorem span_dd_V : Submodule.span ℝ (Set.range fun p : V × V => dd (p.1 : Albert) p.2) = ⊤ := by
  rw [← span_dd]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨p, rfl⟩; exact ⟨(p.1, p.2), rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨(traceless p.1, traceless p.2), by simp only [dd_traceless_left, dd_traceless_right]⟩

lemma actV_injective : Function.Injective actV := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  refine ev_injective (LinearMap.ext fun x => ?_)
  have h1 := congrArg Subtype.val (LinearMap.congr_fun hX (traceless x))
  rw [actV_apply, coe_act, ev_traceless] at h1
  rw [h1, map_zero]; rfl

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A linear map on `End V` that takes `Z` in `𝔣₄` to `r Z`. -/
def ofRep (r : f4 →ₗ[ℝ] End ℝ W) : End ℝ V →ₗ[ℝ] End ℝ W :=
  r ∘ₗ (LinearMap.exists_leftInverse_of_injective actV
    (LinearMap.ker_eq_bot.2 actV_injective)).choose

@[simp] lemma ofRep_actV (r : f4 →ₗ[ℝ] End ℝ W) (Z : f4) : ofRep r (actV Z) = r Z := by
  have h := (LinearMap.exists_leftInverse_of_injective actV
    (LinearMap.ker_eq_bot.2 actV_injective)).choose_spec
  exact congrArg r (LinearMap.congr_fun h Z)

lemma ofRep_delta (r : f4 →ₗ[ℝ] End ℝ W) (a b : V) :
    ofRep r (realE.delta a b) = r (dd (a : Albert) b) := by rw [delta_realE, ofRep_actV]

/-- A representation of `𝔣₄` is a module in the sense of `IsRep`. -/
theorem isRep_ofRep {r : f4 →ₗ[ℝ] End ℝ W} (hr : ∀ X Y, r ⁅X, Y⁆ = r X * r Y - r Y * r X) :
    IsRep realE (ofRep r) := fun x y z w => by
  have h : realE.delta x y * realE.delta z w - realE.delta z w * realE.delta x y =
      actV ⁅dd (x : Albert) y, dd (z : Albert) w⁆ := by
    rw [delta_realE, delta_realE]
    refine LinearMap.ext fun c => Subtype.ext ?_
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Submodule.coe_sub]
    simp only [actV_apply, coe_act]
    rw [ev_lie_apply]
  rw [h, ofRep_actV, hr, ofRep_delta, ofRep_delta]

/-- To prove a statement about all `Z` in `𝔣₄` that is linear in `Z` it is enough to prove it for
the `D_{a,b}`. -/
lemma f4_induction {p : f4 → Prop} (h : ∀ a b : V, p (dd (a : Albert) b)) (h0 : p 0)
    (ha : ∀ X Y, p X → p Y → p (X + Y)) (hs : ∀ (a : ℝ) X, p X → p (a • X)) (Z : f4) : p Z := by
  have hZ : Z ∈ Submodule.span ℝ (Set.range fun p : V × V => dd (p.1 : Albert) p.2) := by
    rw [span_dd_V]; trivial
  refine Submodule.span_induction ?_ h0 (fun x y _ _ => ha x y) (fun a x _ => hs a x) hZ
  rintro _ ⟨p, rfl⟩; exact h p.1 p.2

/-- A subspace is stable if and only if it is stable under `𝔣₄`. -/
theorem stable_ofRep (r : f4 →ₗ[ℝ] End ℝ W) (N : Submodule ℝ W) :
    Stable realE (ofRep r) N ↔ ∀ Z, ∀ u ∈ N, r Z u ∈ N := by
  constructor
  · intro h Z
    refine f4_induction (p := fun Z => ∀ u ∈ N, r Z u ∈ N) (fun a b u hu => ?_) (fun u _ => ?_)
      (fun X Y hX hY u hu => ?_) (fun a X hX u hu => ?_) Z
    · rw [← ofRep_delta]; exact h a b u hu
    · rw [map_zero]; exact N.zero_mem
    · rw [map_add]; exact N.add_mem (hX u hu) (hY u hu)
    · rw [map_smul]; exact N.smul_mem _ (hX u hu)
  · intro h x y u hu
    rw [ofRep_delta]; exact h _ u hu

/-- `⟨X, Y⟩ = ⅙ ∑ ⟨X vᵢ, Y vᵢ⟩` over an orthonormal basis of `V`. -/
lemma inner_f4_V {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ V) (X Y : f4) :
    (inner ℝ X Y : ℝ) = 6⁻¹ * ∑ i, inner ℝ (act X (v i : Albert)) (act Y (v i : Albert)) := by
  have h1 : LinearMap.trace ℝ Albert (ev X * ev Y) = LinearMap.trace ℝ V (actV X * actV Y) :=
    (LinearMap.trace_restrict_eq_of_forall_mem V (ev X * ev Y) (fun x => tr_ev X _)
      fun x _ => tr_ev X _).symm
  rw [inner_f4, h1, LinearMap.trace_eq_sum_inner _ v, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have h2 := ev_skew X (v i) (act Y (v i : Albert) : Albert)
  exact h2.symm

/-- The Casimir operator of `TopVector.lean` is `C₂ = -∑_C T_C T_C`. -/
theorem casimir_ofRep (r : f4 →ₗ[ℝ] End ℝ W) {κ : Type*} [Fintype κ]
    (t : OrthonormalBasis κ ℝ f4) :
    casimir realE_nondegenerate (ofRep r) = -∑ c, r (t c) * r (t c) := by
  classical
  let v := stdOrthonormalBasis ℝ V
  have h1 : ∀ i j, r (dd (v i : Albert) (v j)) =
      ∑ c, (2⁻¹ * (inner ℝ (v i) (act (t c) (v j : Albert)) : ℝ)) • r (t c) := fun i j => by
    conv_lhs => rw [← t.sum_repr' (dd (v i : Albert) (v j)), map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, real_inner_comm, inner_dd]; rfl
  have h2 : ∀ c c', ∑ i, ∑ j, (2⁻¹ * (inner ℝ (v i) (act (t c) (v j : Albert)) : ℝ)) *
      (2⁻¹ * (inner ℝ (v i) (act (t c') (v j : Albert)) : ℝ)) = if c = c' then 3 / 2 else 0 :=
    fun c c' => by
      have h3 := inner_f4_V v (t c) (t c')
      rw [t.inner_eq_ite] at h3
      have h4 : ∑ i, ∑ j, (2⁻¹ * (inner ℝ (v i) (act (t c) (v j : Albert)) : ℝ)) *
          (2⁻¹ * (inner ℝ (v i) (act (t c') (v j : Albert)) : ℝ)) =
          4⁻¹ * ∑ j, inner ℝ (act (t c) (v j : Albert)) (act (t c') (v j : Albert)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← v.sum_inner_mul_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_comm (act (t c) (v j : Albert))]; ring
      rw [h4, show ∑ j, (inner ℝ (act (t c) (v j : Albert)) (act (t c') (v j : Albert)) : ℝ) =
        6 * if c = c' then (1 : ℝ) else 0 by rw [h3]; ring]
      split_ifs <;> norm_num
  have h5 : casSum realE_nondegenerate v.toBasis (ofRep r) =
      ∑ c, (3 / 2 : ℝ) • (r (t c) * r (t c)) := by
    rw [casSum]
    simp only [dualBasis_realE, OrthonormalBasis.coe_toBasis, ofRep_delta, h1]
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
    calc _ = ∑ c, ∑ c', (∑ i, ∑ j, (2⁻¹ * (inner ℝ (v i) (act (t c) (v j : Albert)) : ℝ)) *
          (2⁻¹ * (inner ℝ (v i) (act (t c') (v j : Albert)) : ℝ))) • (r (t c) * r (t c')) := by
          simp only [Finset.sum_smul]
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by simp only [h2, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [casimir_eq realE_nondegenerate v.toBasis, h5, ← Finset.smul_sum, smul_smul]
  norm_num

/-- The Casimir operator of a module that is given on all of `End V`. -/
theorem casimir_actV (φ : End ℝ V →ₗ[ℝ] End ℝ W) {κ : Type*} [Fintype κ]
    (t : OrthonormalBasis κ ℝ f4) :
    casimir realE_nondegenerate φ = -∑ c, φ (actV (t c)) * φ (actV (t c)) := by
  refine Eq.trans ?_ (casimir_ofRep (φ ∘ₗ actV) t)
  exact casimir_congr _ fun x y => by rw [ofRep_delta, delta_realE]; rfl

/-- A subspace is stable if and only if it is stable under `𝔣₄`. -/
theorem stable_actV (φ : End ℝ V →ₗ[ℝ] End ℝ W) (N : Submodule ℝ W) :
    Stable realE φ N ↔ ∀ Z, ∀ u ∈ N, φ (actV Z) u ∈ N := by
  refine Iff.trans ?_ (stable_ofRep (φ ∘ₗ actV) N)
  simp only [Stable, ofRep_delta]
  simp only [delta_realE]; rfl

/-- An invariant inner product is an invariant form. -/
lemma isInvariant_ofRep {r : f4 →ₗ[ℝ] End ℝ W} {β : LinearMap.BilinForm ℝ W}
    (h : ∀ Z u v, β (r Z u) v = -β u (r Z v)) : IsInvariant realE (ofRep r) β := fun x y u v => by
  rw [ofRep_delta]; exact h _ u v

/-- An equivariant bilinear map for representations of `𝔣₄`. -/
lemma isEquivariant_ofRep {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂]
    [Module ℝ W₂] {r₁ : f4 →ₗ[ℝ] End ℝ W₁} {r₂ : f4 →ₗ[ℝ] End ℝ W₂} {r : f4 →ₗ[ℝ] End ℝ W}
    {m : W₁ →ₗ[ℝ] W₂ →ₗ[ℝ] W} (h : ∀ Z u v, r Z (m u v) = m (r₁ Z u) v + m u (r₂ Z v)) :
    IsEquivariant realE (ofRep r₁) (ofRep r₂) (ofRep r) m := fun x y u v => by
  rw [ofRep_delta, ofRep_delta, ofRep_delta]; exact h _ u v

/-! ### Representations of the group `F₄` -/

/-- The derivative of a curve in a subspace lies in the subspace. -/
lemma mem_of_hasDerivAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Submodule ℝ W} {γ : ℝ → W} (h : ∀ s, γ s ∈ U) {v : W}
    (hd : HasDerivAt γ v 0) : v ∈ U := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hd
  refine U.closed_of_finiteDimensional.mem_of_tendsto h1 (.of_forall fun s => ?_)
  rw [slope_def_module]
  exact U.smul_mem _ (U.sub_mem (h s) (h 0))

/-- The representation on an invariant subspace is irreducible if the subspace is not zero and
contains no other invariant subspace. -/
lemma irreducible_subrep {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
    {ρ : Representation k G W} (S : Subrepresentation ρ) (h0 : S.toSubmodule ≠ ⊥)
    (h : ∀ U ≤ S.toSubmodule, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = S.toSubmodule) :
    S.toRepresentation.IsIrreducible := by
  have key : ∀ W' : Subrepresentation S.toRepresentation,
      W'.toSubmodule = ⊥ ∨ W'.toSubmodule = ⊤ := fun W' => by
    refine (h (W'.toSubmodule.map S.toSubmodule.subtype) (Submodule.map_subtype_le _ _)
      ?_).imp (fun h1 => ?_) fun h1 => ?_
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨S.toRepresentation g x, W'.apply_mem_toSubmodule g hx, rfl⟩
    · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      have h2 : (x : W) ∈ W'.toSubmodule.map S.toSubmodule.subtype := ⟨x, hx, rfl⟩
      rw [h1] at h2
      exact Subtype.ext h2
    · rw [eq_top_iff]
      rintro ⟨x, hx⟩ -
      obtain ⟨y, hy, hxy⟩ := h1.ge hx
      rwa [← show y = ⟨x, hx⟩ from Subtype.ext hxy]
  have hn : (⊥ : Subrepresentation S.toRepresentation) ≠ ⊤ := fun h1 => h0 <| by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h2 : (⟨x, hx⟩ : S.toSubmodule) ∈ (⊤ : Subrepresentation S.toRepresentation) := trivial
    rw [← h1] at h2
    exact congrArg Subtype.val h2
  exact { exists_pair_ne := ⟨⊥, ⊤, hn⟩
          eq_bot_or_eq_top := fun W' => (key W').imp
            (fun h1 => Subrepresentation.toSubmodule_injective h1)
            fun h1 => Subrepresentation.toSubmodule_injective h1 }

/-- If the derivative at `0` of `s ↦ ℓ(γ s)` is `ℓ(v)` for every linear form `ℓ` and the curve `γ`
stays in the subspace `U`, then `v` lies in `U`. No norm is needed. -/
lemma mem_of_forall_hasDerivAt {W : Type*} [AddCommGroup W] [Module ℝ W] {U : Submodule ℝ W}
    {γ : ℝ → W} (h : ∀ s, γ s ∈ U) {v : W}
    (hd : ∀ l : W →ₗ[ℝ] ℝ, HasDerivAt (fun s => l (γ s)) (l v) 0) : v ∈ U := by
  by_contra hv
  obtain ⟨l, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hv
  have h3 : (fun s => l (γ s)) = fun _ => 0 := funext fun s => LinearMap.mem_ker.1 (h2 (h s))
  have h4 := hd l
  rw [h3] at h4
  exact h1 (h4.unique (hasDerivAt_const _ _))

end

end AlbertModules
