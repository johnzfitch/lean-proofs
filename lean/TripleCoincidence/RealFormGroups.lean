/-
"The Triple Coincidence at c = 26", Proposition 5.2 (ii): the connected linear groups.

Proposition 5.2 (ii) states that every continuous homomorphism from a connected real form of
`F₄`, compact or not, to `O(25,1)` is trivial. `RealForms` proves the statement for the Lie
algebras of the real forms and for the compact group `F₄`. This file passes from the group to
the Lie algebra for every connected linear group.

A connected linear group is given here by a subgroup `G` of the invertible elements of a Banach
algebra `A` of finite dimension, for example the operators on a real vector space, and a Lie
subalgebra `𝔤` of `A`: an element `X` of `A` lies in `𝔤` if and only if all `e^{tX}` lie in `G`,
and the elements `e^X` with `X` in `𝔤` generate `G`. The group has the topology of `A`. A closed
connected subgroup of `GL(V)` and its Lie algebra satisfy both conditions. A continuous
homomorphism from `G` to the invertible elements of a Banach algebra has a differential
(`exists_differential_linear`), by the proof of `exists_differential`. If `𝔤` is the image of a
real form of `𝔣₄`, a continuous homomorphism from `G` to the linear maps that keep the Minkowski
form has the differential `0` by `no_minkowski`, so it is trivial (`no_minkowski_linear_group`).
The compact group `F₄` with its action on `J₃(𝕆)` is an example (`exists_linear_group_F4`).
-/
import TripleCoincidence.RealForms

namespace TripleCoincidence

open F4Rigidity (IsTypeF4)
open NormedSpace (exp)
open Filter Topology TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Differential

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
variable {C : Type*} [NormedRing C] [NormedAlgebra ℝ C] [CompleteSpace C]

omit [CompleteSpace A] in
/-- A linear map `l` from a Lie subalgebra of `A` to `C` that carries `e^{tX} Y e^{-tX}` to
`e^{t l(X)} l(Y) e^{-t l(X)}` for all `t` carries the bracket of `X` and `Y` to the commutator. -/
lemma lie_of_conj {𝔤 : LieSubalgebra ℝ A} (l : 𝔤 →ₗ[ℝ] C) {X Y : 𝔤}
    (h : ∀ t : ℝ, ∃ Y' : 𝔤, (Y' : A) = exp (t • (X : A)) * (Y : A) * exp (t • -(X : A)) ∧
      l Y' = exp (t • l X) * l Y * exp (t • -l X)) : l ⁅X, Y⁆ = l X * l Y - l Y * l X := by
  obtain ⟨L, hL⟩ : ∃ L : A →ₗ[ℝ] C, ∀ X : 𝔤, L (X : A) = l X := by
    let i : 𝔤 →ₗ[ℝ] A := (𝔤 : Submodule ℝ A).subtype
    have hi : LinearMap.ker i = ⊥ := LinearMap.ker_eq_bot.2 Subtype.val_injective
    obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective hi
    exact ⟨l ∘ₗ p, fun X => congrArg l (LinearMap.congr_fun hp X)⟩
  have h3 := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_conj (X : A) (Y : A))
  have h8 : HasDerivAt (fun t : ℝ => exp (t • l X) * l Y * exp (t • -l X))
      (L ((X : A) * Y - Y * X)) 0 :=
    h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      obtain ⟨Y', h6, h7⟩ := h t
      change _ = L (exp (t • (X : A)) * (Y : A) * exp (t • -(X : A)))
      rw [← h6, hL, h7])
  rw [← h8.unique (hasDerivAt_conj (l X) (l Y)), ← hL]
  rfl

/-- Let `G` be a group of invertible elements of a Banach algebra `A` of finite dimension, and
`𝔤` the Lie algebra of the `X` with `e^{tX}` in `G` for all `t`. A continuous homomorphism from
`G` to the units of a Banach algebra has a differential, a homomorphism of Lie algebras `δ` with
`π(e^X) = e^{δ(X)}`. -/
theorem exists_differential_linear (hA : ‖(1 : A)‖ ≤ 1) (hC : ‖(1 : C)‖ ≤ 1)
    {𝔤 : LieSubalgebra ℝ A} {G : Subgroup Aˣ}
    (h𝔤 : ∀ X : A, X ∈ 𝔤 ↔ ∀ t : ℝ, ∃ g ∈ G, (g : A) = exp (t • X))
    (π : G →* C) (hπ : Continuous π) :
    ∃ δ : 𝔤 →ₗ⁅ℝ⁆ C, ∀ (X : 𝔤) (g : G), ((g : Aˣ) : A) = exp (X : A) → π g = exp (δ X) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  let _ := NormedAlgebra.restrictScalars ℚ ℝ C
  let val : G → A := fun g => ((g : Aˣ) : A)
  have hind : IsInducing val := Units.isOpenEmbedding_val.isInducing.comp IsInducing.subtypeVal
  have hinj : ∀ g g' : G, val g = val g' → g = g' := fun g g' h => Subtype.ext (Units.ext h)
  have hmul : ∀ g g' : G, val (g * g') = val g * val g' := fun g g' => rfl
  have key : ∀ (X : 𝔤) (t : ℝ), ∃ g : G, val g = exp (t • (X : A)) := fun X t => by
    obtain ⟨g, hg, h⟩ := (h𝔤 X).1 X.2 t
    exact ⟨⟨g, hg⟩, h⟩
  choose e he using key
  have e0 : ∀ X, e X 0 = 1 := fun X => hinj _ _ (by
    rw [he, zero_smul, NormedSpace.exp_zero]; rfl)
  have eadd : ∀ X s t, e X (s + t) = e X s * e X t := fun X s t => hinj _ _ (by
    rw [hmul, he, he, he, add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t))
  have einv : ∀ X t, (e X t)⁻¹ = e X (-t) := fun X t => inv_eq_of_mul_eq_one_right (by
    rw [← eadd, add_neg_cancel, e0])
  have econt : ∀ X, Continuous fun t : ℝ => e X t := fun X => by
    rw [hind.continuous_iff]
    have h : val ∘ (fun t : ℝ => e X t) = fun t => exp (t • (X : A)) := funext fun t => he X t
    rw [h]
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have h1 : ∀ X : 𝔤, ∃ Y : C, ∀ t : ℝ, π (e X t) = exp (t • Y) := fun X =>
    exists_eq_exp (hπ.comp (econt X)) (by rw [e0, map_one]) fun s t => by rw [eadd, map_mul]
  choose d hd using h1
  have hsmul : ∀ (r : ℝ) (X : 𝔤), d (r • X) = r • d X := fun r X => eq_of_exp_smul_eq fun t => by
    have h2 : e (r • X) t = e X (t * r) := hinj _ _ (by
      rw [he, he, mul_smul]; rfl)
    rw [← hd, h2, hd, mul_smul]
  have hadd : ∀ X Y : 𝔤, d (X + Y) = d X + d Y := fun X Y => eq_of_exp_smul_eq fun t => by
    have h2 : Tendsto (fun n : ℕ => (e X (((n : ℝ) + 1)⁻¹ * t) * e Y (((n : ℝ) + 1)⁻¹ * t)) ^
        (n + 1)) atTop (𝓝 (e (X + Y) t)) := by
      rw [hind.tendsto_nhds_iff]
      have h3 := tendsto_mul_pow hA (t • (X : A)) (t • (Y : A))
      have h4 : t • (X : A) + t • (Y : A) = t • ((X + Y : 𝔤) : A) := (smul_add t _ _).symm
      rw [h4, ← he] at h3
      refine h3.congr fun n => ?_
      have h5 : ∀ (g : G) (m : ℕ), val (g ^ m) = val g ^ m := fun g m => by
        induction m with
        | zero => rw [pow_zero, pow_zero]; rfl
        | succ m ih => rw [pow_succ, pow_succ, hmul, ih]
      rw [Function.comp_apply, h5, hmul, he, he, mul_smul, mul_smul]
    have h3 := (hπ.tendsto _).comp h2
    have h4 := tendsto_mul_pow hC (t • d X) (t • d Y)
    have h5 : exp (t • d X + t • d Y) = π (e (X + Y) t) :=
      tendsto_nhds_unique (h4.congr fun n => by
        rw [Function.comp_apply, map_pow, map_mul, hd, hd, mul_smul, mul_smul]) h3
    rw [← hd, ← h5, smul_add]
  let l : 𝔤 →ₗ[ℝ] C := { toFun := d, map_add' := hadd, map_smul' := hsmul }
  have hconj : ∀ (g : G) (X : 𝔤), ∃ X' : 𝔤, (X' : A) = val g * X * val g⁻¹ ∧
      d X' = π g * d X * π g⁻¹ := fun g X => by
    have h2 : ∀ t : ℝ, t • (val g * (X : A) * val g⁻¹) = (g : Aˣ) * (t • (X : A)) *
        ↑(g : Aˣ)⁻¹ := fun t => by
      rw [mul_smul_comm, smul_mul_assoc]; rfl
    have h3 : val g * (X : A) * val g⁻¹ ∈ 𝔤 := (h𝔤 _).2 fun t =>
      ⟨g * e X t * g⁻¹, (g * e X t * g⁻¹).2, by
        rw [h2, NormedSpace.exp_units_conj, ← he]; rfl⟩
    refine ⟨⟨_, h3⟩, rfl, eq_of_exp_smul_eq fun t => ?_⟩
    have h4 : e ⟨_, h3⟩ t = g * e X t * g⁻¹ := hinj _ _ (by
      rw [he, h2, NormedSpace.exp_units_conj, ← he]; rfl)
    let u : Cˣ := ⟨π g, π g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩
    have h5 : t • (π g * d X * π g⁻¹) = u * (t • d X) * ↑u⁻¹ := by
      rw [mul_smul_comm, smul_mul_assoc]; rfl
    rw [← hd, h4, map_mul, map_mul, hd, h5, NormedSpace.exp_units_conj]
    rfl
  refine ⟨{ l with map_lie' := fun {X Y} => ?_ }, fun X g hg => ?_⟩
  swap
  · have h := hd X 1
    rw [one_smul] at h
    change π g = exp (d X)
    rw [← h]
    exact congrArg π (hinj _ _ (by rw [he, one_smul]; exact hg))
  exact lie_of_conj l (fun t => by
    obtain ⟨Y', h6, h7⟩ := hconj (e X t) Y
    rw [einv, he, he, hd, hd] at *
    refine ⟨Y', ?_, ?_⟩
    · rw [h6, smul_neg, neg_smul]
    · rw [smul_neg, ← neg_smul]; exact h7)

end Differential

section Minkowski

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The differential of a homomorphism to the group of the linear maps that keep the Minkowski form
is zero: if `δ` is a homomorphism of Lie algebras from `L`, the Lie algebra of a real form of `F₄`,
to the operators, and all `e^{δ(D)}` keep the Minkowski form, then `δ = 0`. -/
lemma differential_eq_zero (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L))
    (δ : L →ₗ⁅ℝ⁆ (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ)))
    (h : ∀ D x y, minkowski (exp (δ D) x) (exp (δ D) y) = minkowski x y) : δ = 0 := by
  let σ : L →ₗ⁅ℝ⁆ Module.End ℝ ((Fin 25 → ℝ) × ℝ) :=
    { toFun := fun D => (δ D).toLinearMap
      map_add' := fun X Y => by rw [map_add]; rfl
      map_smul' := fun r X => by rw [map_smul]; rfl
      map_lie' := fun {X Y} => by rw [LieHom.map_lie]; rfl }
  have hσ : σ = 0 := no_minkowski hL σ fun D x y => by
    have h3 : ∀ z, HasDerivAt (fun t : ℝ => exp (t • δ D) z) (δ D z) 0 := fun z => by
      have h4 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (δ D) (0 : ℝ)).clm_apply
        (hasDerivAt_const (0 : ℝ) z)
      simpa [NormedSpace.exp_zero] using h4
    let M := LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : _ ≃ₗ[ℝ] _).toLinearMap ∘ₗ minkowski)
    have h5 : HasDerivAt (fun t : ℝ => M (exp (t • δ D) x) (exp (t • δ D) y))
        (M (δ D x) y + M x (δ D y)) 0 := by
      have h6 := (M.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3 x)).clm_apply (h3 y)
      simpa [NormedSpace.exp_zero] using h6
    have h7 : (fun t : ℝ => M (exp (t • δ D) x) (exp (t • δ D) y)) = fun _ => minkowski x y :=
      funext fun t => by rw [← map_smul]; exact h (t • D) x y
    rw [h7] at h5
    exact eq_neg_of_add_eq_zero_left (h5.unique (hasDerivAt_const _ _))
  exact LieHom.ext fun D => ContinuousLinearMap.ext fun x =>
    LinearMap.congr_fun (LieHom.congr_fun hσ D) x

/-- **Proposition 5.2** (ii) for the connected linear groups. Let `L` be the Lie algebra of a real
form of `F₄`, compact or not: a real Lie algebra whose complexification is of type `F₄`. Let `ι`
be a representation of `L` on a real vector space `V` of finite dimension, and let `G` be a group
of invertible operators on `V`, with the topology of the operators, whose Lie algebra is the
image of `ι`: an operator `X` lies in the image if and only if `e^{tX}` lies in `G` for all `t`,
and the `e^{ι(D)}` generate `G`. Then every continuous homomorphism from `G` to the group of the
linear maps that keep the Minkowski form is trivial. -/
theorem no_minkowski_linear_group {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] (ι : L →ₗ⁅ℝ⁆ (V →L[ℝ] V))
    (G : Subgroup (V →L[ℝ] V)ˣ)
    (hι : ∀ X : V →L[ℝ] V, X ∈ ι.range ↔ ∀ t : ℝ, ∃ g ∈ G, (g : V →L[ℝ] V) = exp (t • X))
    (hG : Subgroup.closure {g : (V →L[ℝ] V)ˣ | ∃ D : L, (g : V →L[ℝ] V) = exp (ι D)} = G)
    (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L))
    (π : G →* (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ))) (hπ : Continuous π)
    (h : ∀ g x y, minkowski (π g x) (π g y) = minkowski x y) : π = 1 := by
  obtain ⟨δ, hδ⟩ := exists_differential_linear ContinuousLinearMap.norm_id_le
    ContinuousLinearMap.norm_id_le hι π hπ
  have hδ0 : δ.comp ι.rangeRestrict = 0 := differential_eq_zero hL _ fun D x y => by
    obtain ⟨g, hg, hg'⟩ := (hι _).1 (ι.rangeRestrict D).2 1
    rw [one_smul] at hg'
    rw [LieHom.comp_apply, ← hδ (ι.rangeRestrict D) ⟨g, hg⟩ hg']
    exact h _ x y
  subst hG
  refine MonoidHom.ext fun g => ?_
  obtain ⟨u, hu⟩ := g
  refine Subgroup.closure_induction (p := fun u hu => π ⟨u, hu⟩ = 1) ?_ ?_ ?_ ?_ hu
  · rintro u ⟨D, hu⟩
    rw [hδ (ι.rangeRestrict D) _ hu, ← LieHom.comp_apply, hδ0, zero_apply,
      NormedSpace.exp_zero]
  · exact map_one π
  · intro u v hu hv h1 h2
    have h3 := map_mul π ⟨u, hu⟩ ⟨v, hv⟩
    rw [h1, h2, mul_one] at h3
    exact h3
  · intro u hu h1
    have h3 := map_mul π ⟨u, hu⟩ ⟨u, hu⟩⁻¹
    rw [mul_inv_cancel, map_one, h1, one_mul] at h3
    exact h3.symm

end Minkowski

/-! ### The compact group as an example -/

open AlbertPairChannels AlbertPairChannels.J

/-- The compact group `F₄`, as a group of operators on `J₃(𝕆)`, and its Lie algebra `𝔣₄` satisfy
the conditions of `no_minkowski_linear_group`. -/
theorem exists_linear_group_F4 : ∃ (ι : DerJ →ₗ⁅ℝ⁆ (J →L[ℝ] J)) (G : Subgroup (J →L[ℝ] J)ˣ),
    (∀ X : J →L[ℝ] J, X ∈ ι.range ↔ ∀ t : ℝ, ∃ g ∈ G, (g : J →L[ℝ] J) = exp (t • X)) ∧
      Subgroup.closure {g : (J →L[ℝ] J)ˣ | ∃ D : DerJ, (g : J →L[ℝ] J) = exp (ι D)} = G := by
  let ι : DerJ →ₗ⁅ℝ⁆ (J →L[ℝ] J) :=
    { toFun := fun D => toC D.1
      map_add' := fun D E => map_add toC D.1 E.1
      map_smul' := fun r D => map_smul toC r D.1
      map_lie' := fun {D E} => by
        change toC (D.1 * E.1 - E.1 * D.1) = toC D.1 * toC E.1 - toC E.1 * toC D.1
        rw [map_sub, map_mul, map_mul] }
  let G : Subgroup (J →L[ℝ] J)ˣ :=
    { carrier := Set.range F4.toU
      mul_mem' := by
        rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
        exact ⟨g * g', Units.ext (toCLM_mul g g')⟩
      one_mem' := ⟨1, Units.ext rfl⟩
      inv_mem' := by
        rintro _ ⟨g, rfl⟩
        exact ⟨g⁻¹, Units.ext rfl⟩ }
  refine ⟨ι, G, fun X => ⟨?_, fun hX => ?_⟩, le_antisymm ?_ ?_⟩
  · rintro ⟨D, rfl⟩ t
    exact ⟨F4.toU (expF (t • D)), ⟨_, rfl⟩, toCLM_expF_smul t D⟩
  · have h1 : X ∈ derC := mem_DerJ_of_exp fun t => by
      obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hX t
      exact ⟨g, hg⟩
    have h2 : toC X.toLinearMap = X := ContinuousLinearMap.ext fun x => rfl
    exact ⟨⟨X.toLinearMap, toC_mem_derC.1 (by rwa [h2])⟩, h2⟩
  · refine (Subgroup.closure_le G).2 ?_
    rintro u ⟨D, hu⟩
    exact ⟨expF D, Units.ext ((toCLM_expF D).trans hu.symm)⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨D, rfl⟩ := expF_surjective g
    exact Subgroup.subset_closure ⟨D, toCLM_expF D⟩

end TripleCoincidence
