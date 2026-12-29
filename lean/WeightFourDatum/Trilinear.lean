/-
"The Weight-Four Datum", tools for Remark 7.1: trilinear maps on `V` and the sum
`f̂(D) = ∑ f(D(vⱼ * v_k), vⱼ, v_k)` over an orthonormal basis of `V` (`trip`).

If a trilinear map `f` commutes with `𝔣₄`, then so does `f̂` (`trip_lie`). By the Casimir operator,
which is `18` on `𝔣₄`, `f̂` is zero for a map with values in `V` or in `𝔣₄ ⊗ V` (`trip_V`,
`trip_T`). For `f(a, b, c) = D_{a, b*c} - D_{b, a*c}` it is `f̂(D) = 7/2 ∑ D_{D vᵢ, vᵢ}`
(`trip_jac`), and this map is surjective (`trip_jac_surjective`).
-/
import WeightFourDatum.EquivariantMaps

namespace WeightFourDatum

noncomputable section

open Albert
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The sum over an orthonormal basis -/

section Trip

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- `f̂(D) = ∑ f(D(vⱼ * v_k), vⱼ, v_k)`. -/
def trip (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] M) : f4 →ₗ[ℝ] M where
  toFun X := ∑ j, ∑ k, f (act X (starV (stdOrthonormalBasis ℝ V j) (stdOrthonormalBasis ℝ V k) : V))
    (stdOrthonormalBasis ℝ V j) (stdOrthonormalBasis ℝ V k)
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, LinearMap.add_apply]
  map_smul' r X := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]

lemma trip_apply (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] M) (X : f4) : trip f X =
    ∑ j, ∑ k, f (act X (starV (stdOrthonormalBasis ℝ V j) (stdOrthonormalBasis ℝ V k) : V))
      (stdOrthonormalBasis ℝ V j) (stdOrthonormalBasis ℝ V k) := rfl

/-- If `f` commutes with the action of `𝔣₄`, then so does `f̂`. -/
lemma trip_lie {f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] M} {τ : f4 → Module.End ℝ M}
    (h : ∀ Z a b c, τ Z (f a b c) = f (act Z a) b c + f a (act Z b) c + f a b (act Z c))
    (Z X : f4) : τ Z (trip f X) = trip f ⁅Z, X⁆ := by
  rw [trip_apply, trip_apply]
  generalize stdOrthonormalBasis ℝ V = v
  have hs : ∀ x y : V, (inner ℝ (actV Z x) y : ℝ) = -inner ℝ x (actV Z y) := fun x y =>
    ev_skew Z x y
  have h1 : ∀ k, ∑ j, f (act X (starV (act Z (v j)) (v k) : V)) (v j) (v k) +
      ∑ j, f (act X (starV (v j) (v k) : V)) (act Z (v j)) (v k) = 0 := fun k => by
    let B : V →ₗ[ℝ] V →ₗ[ℝ] M :=
      (f ∘ₗ actV X ∘ₗ starV.flip (v k)).compr₂ (LinearMap.applyₗ (v k))
    have hB : ∀ x y, B x y = f (act X (starV x (v k) : V)) y (v k) := fun x y => rfl
    have h := sum_skew_bil v B hs
    simp only [hB, actV_apply] at h
    exact h
  have h2 : ∀ j, ∑ k, f (act X (starV (v j) (act Z (v k)) : V)) (v j) (v k) +
      ∑ k, f (act X (starV (v j) (v k) : V)) (v j) (act Z (v k)) = 0 := fun j => by
    let B : V →ₗ[ℝ] V →ₗ[ℝ] M := LinearMap.applyₗ (v j) ∘ₗ (f ∘ₗ actV X ∘ₗ starV (v j))
    have hB : ∀ x y, B x y = f (act X (starV (v j) x : V)) (v j) y := fun x y => rfl
    have h := sum_skew_bil v B hs
    simp only [hB, actV_apply] at h
    exact h
  have h3 : ∀ u : V, act ⁅Z, X⁆ (u : Albert) = act Z (act X u : V) - act X (act Z u : V) :=
    fun u => Subtype.ext (ev_lie_apply Z X u)
  have h4 : ∀ j k, τ Z (f (act X (starV (v j) (v k) : V)) (v j) (v k)) =
      f (act ⁅Z, X⁆ (starV (v j) (v k) : V)) (v j) (v k) +
      (f (act X (starV (act Z (v j)) (v k) : V)) (v j) (v k) +
        f (act X (starV (v j) (v k) : V)) (act Z (v j)) (v k)) +
      (f (act X (starV (v j) (act Z (v k)) : V)) (v j) (v k) +
        f (act X (starV (v j) (v k) : V)) (v j) (act Z (v k))) := fun j k => by
    rw [h, h3, act_starV Z (v j) (v k), Submodule.coe_add, map_add, map_sub, map_add,
      LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  simp only [map_sum]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => h4 j k]
  simp only [Finset.sum_add_distrib]
  have h5 := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => h1 k
  have h6 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h2 j
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero] at h5 h6
  rw [Finset.sum_comm (f := fun k j => f (act X (starV (act Z (v j)) (v k) : V)) (v j) (v k)),
    Finset.sum_comm (f := fun k j => f (act X (starV (v j) (v k) : V)) (act Z (v j)) (v k))] at h5
  rw [h5, h6, add_zero, add_zero]

/-- `f̂ = 0` for an equivariant `f` with values in `V`. -/
lemma trip_V {f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V}
    (h : ∀ (Z : f4) a b c, act Z (f a b c : V) = f (act Z a) b c + f a (act Z b) c +
      f a b (act Z c)) : trip f = 0 :=
  hom_f4 (τ := fun Z => actV Z) (l := 12) (stdOrthonormalBasis ℝ f4) (trip_lie h)
    (fun X => sum_act_act' _ _) (by norm_num)

/-- `f̂ = 0` for an equivariant `f` with values in `𝔣₄ ⊗ V`. -/
lemma trip_T {f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] T}
    (h : ∀ (Z : f4) a b c, lieT Z (f a b c) = f (act Z a) b c + f a (act Z b) c +
      f a b (act Z c)) : trip f = 0 := by
  let t := stdOrthonormalBasis ℝ f4
  refine LinearMap.ext fun X => ?_
  have h1 := LinearMap.congr_fun (cross_eq_casimir t) (trip f X)
  have h2 : ∀ c, (lieT (t c) * lieT (t c)) (trip f X) = trip f ⁅t c, ⁅t c, X⁆⁆ := fun c => by
    rw [Module.End.mul_apply, trip_lie h, trip_lie h]
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun c _ => h2 c, ← map_sum, sum_lie_lie, map_neg, map_smul,
    LinearMap.smul_apply, Module.End.one_apply] at h1
  have h3 : cross (trip f X) = (-6 : ℝ) • trip f X := by rw [h1]; module
  have h4 := LinearMap.congr_fun cross_cubic (trip f X)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, h3, map_sub, map_smul, map_add, LinearMap.zero_apply] at h4
  have h5 : (63 : ℝ) • trip f X = 0 := by linear_combination (norm := module) h4
  exact (smul_eq_zero.1 h5).resolve_left (by norm_num)

/-! ### The trilinear maps of the proof -/

/-- The trilinear map `Φ(a, Ψ(b, c))`. -/
def cmp {N : Type*} [AddCommGroup N] [Module ℝ N] (Φ : V →ₗ[ℝ] N →ₗ[ℝ] M)
    (Ψ : V →ₗ[ℝ] V →ₗ[ℝ] N) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] M :=
  LinearMap.mk₂ ℝ (fun a b => Φ a ∘ₗ Ψ b)
    (fun a a' b => by rw [map_add, LinearMap.add_comp])
    (fun r a b => by rw [map_smul, LinearMap.smul_comp])
    (fun a b b' => by rw [map_add, LinearMap.comp_add])
    (fun r a b => by rw [map_smul, LinearMap.comp_smul])

lemma cmp_apply {N : Type*} [AddCommGroup N] [Module ℝ N] (Φ : V →ₗ[ℝ] N →ₗ[ℝ] M)
    (Ψ : V →ₗ[ℝ] V →ₗ[ℝ] N) (a b c : V) : cmp Φ Ψ a b c = Φ a (Ψ b c) := rfl

/-- `D_{a,b}` as a bilinear map on `V`. -/
def ddV : V →ₗ[ℝ] V →ₗ[ℝ] f4 := (dd : Albert →ₗ[ℝ] Albert →ₗ[ℝ] f4).domRestrict₁₂ V V

lemma ddV_apply (a b : V) : ddV a b = dd (a : Albert) b := rfl

lemma lie_ddV (Z : f4) (a b : V) : ⁅Z, ddV a b⁆ = ddV (act Z a) b + ddV a (act Z b) := by
  rw [ddV_apply, ddV_apply, ddV_apply, lie_dd, coe_act, coe_act]

/-- The map `f(a, b, c) = D_{a, b*c} - D_{b, a*c}`. -/
def jac : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] f4 := cmp ddV starV - (cmp ddV starV).flip

lemma jac_apply (a b c : V) : jac a b c = ddV a (starV b c) - ddV b (starV a c) := by
  simp only [jac, LinearMap.sub_apply, LinearMap.flip_apply, cmp_apply]

/-- The linearized Jordan identity: `D_{a, b*c} + D_{b, c*a} + D_{c, a*b} = 0`. -/
lemma ddV_cyclic (a b c : V) :
    ddV a (starV b c) + ddV b (starV c a) + ddV c (starV a b) = 0 := by
  have h : ∀ x : Albert, dd x (x * x) = 0 := fun x => by
    refine ev_injective (LinearMap.ext fun y => ?_)
    have h1 := IsCommJordan.lmul_comm_rmul_rmul x y
    rw [ev_dd_apply, map_zero, LinearMap.zero_apply, mul_comm (x * x) y, ← h1,
      mul_comm (x * x) (x * y), sub_self]
  simp only [ddV_apply, dd_starV]
  have h1 := h (a + b + c)
  have h2 := h (a + b)
  have h3 := h (b + c)
  have h4 := h (a + c)
  have ha := h a
  have hb := h b
  have hc := h c
  simp only [mul_add, add_mul, map_add, LinearMap.add_apply, mul_comm (b : Albert) a,
    mul_comm (c : Albert) a, mul_comm (c : Albert) b] at h1 h2 h3 h4 ⊢
  linear_combination (norm := module) (2⁻¹ : ℝ) • h1 - (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h3 -
    (2⁻¹ : ℝ) • h4 + (2⁻¹ : ℝ) • ha + (2⁻¹ : ℝ) • hb + (2⁻¹ : ℝ) • hc

/-- `f̂(D) = 7/2 ∑ D_{D vᵢ, vᵢ}` for `f(a, b, c) = D_{a, b*c} - D_{b, a*c}`. -/
lemma trip_jac (X : f4) : trip jac X = (7 / 2 : ℝ) •
    ∑ i, ddV (act X (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V i) := by
  rw [trip_apply]
  generalize stdOrthonormalBasis ℝ V = v
  have h1 : ∑ j, ∑ k, ddV (act X (starV (v j) (v k) : V)) (starV (v j) (v k)) =
      (7 / 3 : ℝ) • ∑ i, ddV (act X (v i)) (v i) := by
    have h2 : ∀ j, ∑ k, ddV (act X (starV (v j) (v k) : V)) (starV (v j) (v k)) =
        ∑ k, ddV (act X (starV (v j) (starV (v j) (v k)) : V)) (v k) := fun j => by
      let B : V →ₗ[ℝ] V →ₗ[ℝ] f4 := ddV ∘ₗ actV X ∘ₗ starV (v j)
      have hB : ∀ x y, B x y = ddV (act X (starV (v j) x : V)) y := fun x y => rfl
      have h := sum_adj v B (F := starV (v j)) (G := starV (v j)) fun x y => starV_symm _ _ _
      simp only [hB] at h
      exact h
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 := congrArg (fun u : V => ddV (actV X u) (v k)) (sum_starV_starV v (v k))
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] at h3
    exact h3
  have h2 : ∑ j, ∑ k, ddV (act X (starV (v j) (v k) : V)) (starV (v j) (v k)) +
      ∑ j, ∑ k, ddV (v j) (starV (act X (starV (v j) (v k) : V)) (v k)) +
      ∑ j, ∑ k, ddV (v j) (starV (act X (starV (v j) (v k) : V)) (v k)) = 0 := by
    have h3 : ∑ j, ∑ k, ddV (v j) (starV (act X (starV (v j) (v k) : V)) (v k)) =
        ∑ j, ∑ k, ddV (v k) (starV (act X (starV (v j) (v k) : V)) (v j)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [starV_comm (v k) (v j)]
    nth_rewrite 2 [h3]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
      have h4 := ddV_cyclic (act X (starV (v j) (v k) : V)) (v j) (v k)
      rwa [starV_comm (v k)] at h4
  rw [h1] at h2
  have h3 : ∑ j, ∑ k, jac (act X (starV (v j) (v k) : V)) (v j) (v k) =
      ∑ j, ∑ k, ddV (act X (starV (v j) (v k) : V)) (starV (v j) (v k)) -
        ∑ j, ∑ k, ddV (v j) (starV (act X (starV (v j) (v k) : V)) (v k)) := by
    simp only [jac_apply, Finset.sum_sub_distrib]
  rw [h3, h1]
  linear_combination (norm := module) (-2⁻¹ : ℝ) • h2

/-- For `f(a, b, c) = D_{a, b*c} - D_{b, a*c}` the map `f̂` is surjective. -/
lemma trip_jac_surjective : Function.Surjective (trip jac) := by
  refine LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_))
  intro X hX
  rw [trip_jac, smul_eq_zero, or_iff_right (by norm_num)] at hX
  let v := stdOrthonormalBasis ℝ V
  have h1 : ∑ i, 2⁻¹ * (inner ℝ (act X (v i)) (act X (v i)) : ℝ) = 0 := by
    have h2 := congrArg (fun Y : f4 => (inner ℝ Y X : ℝ)) hX
    simp only [sum_inner, inner_zero_left] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => (inner_dd _ _ X).symm
  have h2 : ∀ i, act X (v i) = 0 := fun i => by
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (by norm_num) real_inner_self_nonneg).1 h1 i (Finset.mem_univ i)
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by norm_num))
  have h3 : ∀ u : V, act X (u : Albert) = 0 := fun u => by
    change actV X u = 0
    rw [← v.sum_repr' u, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, actV_apply, h2, smul_zero]
  refine ev_injective (LinearMap.ext fun x => ?_)
  have h4 := congrArg (Subtype.val : V → Albert) (h3 (traceless x))
  rw [coe_act, ev_traceless] at h4
  rw [h4, map_zero]; rfl

end Trip

end

end WeightFourDatum
