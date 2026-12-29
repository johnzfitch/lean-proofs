/-
"Albert 27", Sections 9 and 10: the universal vacuum module of an affine Lie algebra.

Let `g` be a Lie algebra over a field `K` with an invariant symmetric form `Φ`. The loop algebra
`g[t,t⁻¹]` has the cocycle `ω(t^m u, t^n v) = m δ_{m+n,0} Φ(u,v)` and the subalgebras `L₊` of the
positive modes and `L₋` of the modes `t^n u` with `n ≤ 0`. The results of `UniversalModule.lean`,
with `U` the span of the modes `t^n u` with `n ≥ 0`, give the universal vacuum module, its operators
`L_n` for `n ≥ -1` and its invariant form.
-/
import Albert27.UniversalModule
import Mathlib.Algebra.Lie.Loop
import Mathlib.Tactic.LinearCombination

namespace Albert27

noncomputable section

open LieAlgebra TensorProduct

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g]

/-- The mode `t^n u`. -/
def tl (n : ℤ) : g →ₗ[K] loopAlgebra K ℤ g :=
  TensorProduct.mk K _ _ (AddMonoidAlgebra.single n 1)

lemma tl_lie (m n : ℤ) (u v : g) :
    ⁅(tl m u : loopAlgebra K ℤ g), (tl n v : loopAlgebra K ℤ g)⁆ = tl (m + n) ⁅u, v⁆ := by
  change ⁅AddMonoidAlgebra.single m (1 : K) ⊗ₜ[K] u, AddMonoidAlgebra.single n (1 : K) ⊗ₜ[K] v⁆ = _
  rw [LieAlgebra.ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

lemma loop_ind {C : loopAlgebra K ℤ g → Prop} (h : ∀ n u, C (tl n u))
    (ha : ∀ x y, C x → C y → C (x + y)) (x) : C x := by
  rw [← (LoopAlgebra.toFinsupp K ℤ g).symm_apply_apply x]
  induction LoopAlgebra.toFinsupp K ℤ g x using Finsupp.induction_linear with
  | zero => rw [map_zero, ← map_zero (tl (K := K) (g := g) 0)]; exact h 0 0
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | single n u => rw [LoopAlgebra.toFinsupp_symm_single]; exact h n u

/-- The linear map on the loop algebra with `t^n u ↦ φ_n(u)`. -/
def lft {N : Type*} [AddCommGroup N] [Module K N] (φ : ℤ → g →ₗ[K] N) :
    loopAlgebra K ℤ g →ₗ[K] N :=
  Finsupp.lsum K φ ∘ₗ (LoopAlgebra.toFinsupp K ℤ g).toLinearMap

lemma lft_tl {N : Type*} [AddCommGroup N] [Module K N] (φ : ℤ → g →ₗ[K] N) (n : ℤ) (u : g) :
    lft φ (tl n u) = φ n u := by
  change Finsupp.lsum K φ (LoopAlgebra.toFinsupp K ℤ g (AddMonoidAlgebra.single n 1 ⊗ₜ[K] u)) = _
  rw [LoopAlgebra.toFinsupp_single_tmul, Finsupp.lsum_single]

variable (Φ : LinearMap.BilinForm K g)

/-- The projection onto the positive modes. -/
def posProj : loopAlgebra K ℤ g →ₗ[K] loopAlgebra K ℤ g := lft fun n => if 0 < n then tl n else 0

lemma posProj_tl (n : ℤ) (u : g) :
    posProj (tl n u : loopAlgebra K ℤ g) = if 0 < n then tl n u else 0 := by
  rw [posProj, lft_tl]
  split_ifs <;> rfl

/-- The cocycle. -/
def loopCocycle : loopAlgebra K ℤ g →ₗ[K] loopAlgebra K ℤ g →ₗ[K] K :=
  lft fun m => LinearMap.flip (lft fun n => if m + n = 0 then (m : K) • Φ.flip else 0)

lemma loopCocycle_tl (m n : ℤ) (u v : g) :
    loopCocycle Φ (tl m u) (tl n v) = if m + n = 0 then (m : K) * Φ u v else 0 := by
  rw [loopCocycle, lft_tl, LinearMap.flip_apply, lft_tl]
  split_ifs <;> rfl

variable {Φ} (hs : ∀ u v, Φ u v = Φ v u) (hi : ∀ u v w, Φ ⁅u, v⁆ w = Φ u ⁅v, w⁆)

/-- The polarization of the loop algebra. -/
def loopPol : Polarization K (loopAlgebra K ℤ g) where
  ω := loopCocycle Φ
  P := posProj
  skew x y := by
    induction x using loop_ind with
    | ha x x' h h' => rw [map_add, LinearMap.add_apply, h, h', map_add]; ring
    | h m u =>
      induction y using loop_ind with
      | ha y y' h h' => rw [map_add, h, h', map_add, LinearMap.add_apply]; ring
      | h n v =>
        rw [loopCocycle_tl, loopCocycle_tl, add_comm n m, hs v u]
        split_ifs with h
        · obtain rfl : n = -m := by omega
          push_cast; ring
        · rw [neg_zero]
  cocycle x y z := by
    induction x using loop_ind with
    | ha x x' h h' =>
      simp only [map_add, LinearMap.add_apply, add_lie, h, h']; ring
    | h a u =>
      induction y using loop_ind with
      | ha y y' h h' => simp only [map_add, LinearMap.add_apply, add_lie, lie_add, h, h']; ring
      | h b v =>
        induction z using loop_ind with
        | ha z z' h h' => simp only [map_add, lie_add, h, h']; ring
        | h c w =>
          rw [tl_lie, tl_lie, tl_lie, loopCocycle_tl, loopCocycle_tl, loopCocycle_tl, hi u v w,
            ← hi v u w, ← lie_skew v u, map_neg, LinearMap.neg_apply, hi u v w, add_assoc,
            show b + (a + c) = a + (b + c) by ring]
          split_ifs
          · push_cast; ring
          · rw [add_zero]
  proj x := by
    induction x using loop_ind with
    | ha x y h h' => rw [map_add, map_add, h, h']
    | h n u =>
      rw [posProj_tl]
      split_ifs with h
      · rw [posProj_tl, ite_eq_left h]
      · rw [map_zero]
  pos x y := by
    induction x using loop_ind with
    | ha x x' h h' =>
      rw [map_add, add_lie, map_add, h.1, h'.1, map_add, LinearMap.add_apply, h.2, h'.2, add_zero]
      exact ⟨rfl, rfl⟩
    | h m u =>
      induction y using loop_ind with
      | ha y y' h h' =>
        rw [map_add, lie_add, map_add, h.1, h'.1, map_add, h.2, h'.2, add_zero]
        exact ⟨rfl, rfl⟩
      | h n v =>
        rw [posProj_tl, posProj_tl]
        by_cases hm : 0 < m
        · by_cases hn : 0 < n
          · rw [ite_eq_left hm, ite_eq_left hn, tl_lie, posProj_tl, ite_eq_left (by omega),
              loopCocycle_tl, ite_eq_right (by omega)]
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hn, lie_zero, map_zero, map_zero]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hm, zero_lie, map_zero, map_zero, LinearMap.zero_apply]; exact ⟨rfl, rfl⟩
  neg x y hx hy := by
    have key : ∀ x y : loopAlgebra K ℤ g, posProj ⁅x - posProj x, y - posProj y⁆ = 0 ∧
        loopCocycle Φ (x - posProj x) (y - posProj y) = 0 := fun x y => by
      induction x using loop_ind with
      | ha x x' h h' =>
        rw [map_add, add_sub_add_comm, add_lie, map_add, h.1, h'.1, map_add, LinearMap.add_apply,
          h.2, h'.2, add_zero, add_zero]
        exact ⟨rfl, rfl⟩
      | h m u =>
        induction y using loop_ind with
        | ha y y' h h' =>
          rw [map_add, add_sub_add_comm, lie_add, map_add, h.1, h'.1, map_add, h.2, h'.2, add_zero,
            add_zero]
          exact ⟨rfl, rfl⟩
        | h n v =>
          rw [posProj_tl, posProj_tl]
          by_cases hm : 0 < m
          · rw [ite_eq_left hm, sub_self, zero_lie, map_zero, map_zero, LinearMap.zero_apply]
            exact ⟨rfl, rfl⟩
          · by_cases hn : 0 < n
            · rw [ite_eq_left hn, sub_self, lie_zero, map_zero, map_zero]; exact ⟨rfl, rfl⟩
            · rw [ite_eq_right hm, ite_eq_right hn, sub_zero, sub_zero, tl_lie, posProj_tl,
                ite_eq_right (by omega), loopCocycle_tl]
              refine ⟨rfl, ?_⟩
              split_ifs with h
              · obtain rfl : m = 0 := by omega
                rw [Int.cast_zero, zero_mul]
              · rfl
    have h := key x y
    rwa [hx, hy, sub_zero, sub_zero] at h

variable (K g) in
/-- The span of the modes `t^n u` with `n ≥ 0`. -/
def nonneg : Submodule K (loopAlgebra K ℤ g) := Submodule.span K {x | ∃ n u, 0 ≤ n ∧ x = tl n u}

lemma tl_mem_nonneg {n : ℤ} (hn : 0 ≤ n) (u : g) : (tl n u : loopAlgebra K ℤ g) ∈ nonneg K g :=
  Submodule.subset_span ⟨n, u, hn, rfl⟩

lemma nonneg_stable (x : loopAlgebra K ℤ g) : ∀ u ∈ nonneg K g,
    ⁅(loopPol hs hi).P x, u⁆ ∈ nonneg K g ∧ (loopPol hs hi).ω ((loopPol hs hi).P x) u = 0 := by
  intro u hu
  change ⁅posProj x, u⁆ ∈ nonneg K g ∧ loopCocycle Φ (posProj x) u = 0
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨n, v, hn, rfl⟩ := h
    induction x using loop_ind with
    | ha x x' h h' =>
      rw [map_add, add_lie, map_add, LinearMap.add_apply, h.2, h'.2, add_zero]
      exact ⟨add_mem h.1 h'.1, rfl⟩
    | h m w =>
      rw [posProj_tl]
      by_cases hm : 0 < m
      · rw [ite_eq_left hm, tl_lie, loopCocycle_tl, ite_eq_right (by omega)]
        exact ⟨tl_mem_nonneg (by omega) _, rfl⟩
      · rw [ite_eq_right hm, zero_lie, map_zero, LinearMap.zero_apply]
        exact ⟨zero_mem _, rfl⟩
  | zero => rw [lie_zero, map_zero]; exact ⟨zero_mem _, rfl⟩
  | add u v _ _ h h' =>
    rw [lie_add, map_add, h.2, h'.2, add_zero]; exact ⟨add_mem h.1 h'.1, rfl⟩
  | smul r u _ h =>
    rw [lie_smul, map_smul, h.2, smul_zero]; exact ⟨Submodule.smul_mem _ _ h.1, rfl⟩

/-- The universal vacuum module of the affine Lie algebra. -/
abbrev LoopVac : Type _ := VacMod (loopPol hs hi) (nonneg K g)

/-- The mode `u_n`. -/
def loopMode (n : ℤ) : g →ₗ[K] Module.End K (LoopVac hs hi) := VacMod.act _ _ ∘ₗ tl n

theorem loopMode_comm (m n : ℤ) (u v : g) (x : LoopVac hs hi) :
    loopMode hs hi m u (loopMode hs hi n v x) = loopMode hs hi n v (loopMode hs hi m u x) +
      loopMode hs hi (m + n) ⁅u, v⁆ x + (if m + n = 0 then (m : K) * Φ u v else 0) • x := by
  have h := VacMod.act_comm (S := loopPol hs hi) (U := nonneg K g) (tl m u) (tl n v) x
  rw [tl_lie] at h
  change _ = _ + _ + loopCocycle Φ (tl m u) (tl n v) • x at h
  rw [loopCocycle_tl] at h
  exact h

theorem loopMode_vac {n : ℤ} (hn : 0 ≤ n) (u : g) :
    loopMode hs hi n u (VacMod.vac (loopPol hs hi) (nonneg K g)) = 0 :=
  VacMod.act_vac (tl_mem_nonneg hn u)

theorem loop_generated (N : Submodule K (LoopVac hs hi))
    (hN : ∀ n u, ∀ x ∈ N, loopMode hs hi n u x ∈ N)
    (h0 : VacMod.vac (loopPol hs hi) (nonneg K g) ∈ N) : N = ⊤ := by
  refine VacMod.generated N (fun x v hv => ?_) h0
  induction x using loop_ind with
  | ha x y h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
  | h n u => exact hN n u v hv

/-- The universal property. -/
theorem loop_lift {N : Type*} [AddCommGroup N] [Module K N] (f : ℤ → g →ₗ[K] Module.End K N) (v : N)
    (hf : ∀ m n u w x, f m u (f n w x) = f n w (f m u x) + f (m + n) ⁅u, w⁆ x +
      (if m + n = 0 then (m : K) * Φ u w else 0) • x)
    (hv : ∀ n, 0 ≤ n → ∀ u, f n u v = 0) :
    ∃ φ : LoopVac hs hi →ₗ[K] N, φ (VacMod.vac _ _) = v ∧
      ∀ n u x, φ (loopMode hs hi n u x) = f n u (φ x) := by
  obtain ⟨φ, h1, h2⟩ := VacMod.lift_exists (S := loopPol hs hi) (U := nonneg K g) (lft f) v
    (fun x y w => by
      change _ = _ + _ + loopCocycle Φ x y • w
      induction x using loop_ind with
      | ha x x' h h' =>
        simp only [map_add, LinearMap.add_apply, add_lie, add_smul, h, h']; abel
      | h m u =>
        induction y using loop_ind with
        | ha y y' h h' => simp only [map_add, LinearMap.add_apply, lie_add, add_smul, h, h']; abel
        | h n u' => rw [tl_lie, lft_tl, lft_tl, lft_tl, loopCocycle_tl, hf])
    (fun u hu => by
      induction hu using Submodule.span_induction with
      | mem u h => obtain ⟨n, w, hn, rfl⟩ := h; rw [lft_tl, hv n hn]
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add x y _ _ h h' => rw [map_add, LinearMap.add_apply, h, h', add_zero]
      | smul r x _ h => rw [map_smul, LinearMap.smul_apply, h, smul_zero])
  exact ⟨φ, h1, fun n u x => (h2 _ x).trans (by rw [lft_tl])⟩

/-- The operators `L_r` for `r ≥ -1`: they kill the vacuum, and `[L_r, u_n] = -n u_{n+r}`. In the
polarization the derivation `t^n u ↦ -n t^{n+r} u` preserves the span of the `t^n u` with
`n ≥ 0`. -/
theorem loop_virasoro {r : ℤ} (hr : -1 ≤ r) :
    ∃ D : Module.End K (LoopVac hs hi), D (VacMod.vac _ _) = 0 ∧
    ∀ n u x, D (loopMode hs hi n u x) =
      loopMode hs hi n u (D x) - (n : K) • loopMode hs hi (n + r) u x := by
  let δ : loopAlgebra K ℤ g →ₗ[K] loopAlgebra K ℤ g := lft fun n => (-(n : K)) • tl (n + r)
  have hδ : ∀ n u, δ (tl n u) = (-(n : K)) • tl (n + r) u := fun n u => by rw [lft_tl]; rfl
  obtain ⟨D, h1, h2⟩ := VacMod.derivation_exists (S := loopPol hs hi) (U := nonneg K g) δ
    (fun x y => by
      induction x using loop_ind with
      | ha x x' h h' => simp only [map_add, add_lie, h, h']; abel
      | h m u =>
        induction y using loop_ind with
        | ha y y' h h' => simp only [map_add, lie_add, h, h']; abel
        | h n v =>
          rw [tl_lie, hδ, hδ, hδ, smul_lie, lie_smul, tl_lie, tl_lie,
            show m + r + n = m + n + r by ring, show m + (n + r) = m + n + r by ring]
          push_cast; module)
    (fun x y => by
      change loopCocycle Φ (δ x) y + loopCocycle Φ x (δ y) = 0
      induction x using loop_ind with
      | ha x x' h h' =>
        simp only [map_add, LinearMap.add_apply]
        linear_combination h + h'
      | h m u =>
        induction y using loop_ind with
        | ha y y' h h' =>
          simp only [map_add]
          linear_combination h + h'
        | h n v =>
          rw [hδ, hδ, map_smul, map_smul, LinearMap.smul_apply, loopCocycle_tl, loopCocycle_tl]
          split_ifs with h h'
          · obtain rfl : n = -m - r := by omega
            simp only [smul_eq_mul]; push_cast; ring
          · omega
          · omega
          · rw [smul_zero, smul_zero, add_zero])
    (fun u hu => by
      induction hu using Submodule.span_induction with
      | mem u h =>
        obtain ⟨n, w, hn, rfl⟩ := h
        rw [hδ]
        by_cases h0 : n = 0
        · rw [h0, Int.cast_zero, neg_zero, zero_smul]; exact zero_mem _
        · exact Submodule.smul_mem _ _ (tl_mem_nonneg (by omega) w)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
      | smul r x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h)
  refine ⟨D, h1, fun n u x => (h2 _ x).trans ?_⟩
  rw [hδ, map_smul, LinearMap.smul_apply, neg_smul, ← sub_eq_add_neg]
  rfl

/-- The invariant form with `(|0⟩,|0⟩) = 1` and `(u_n x, y) = -(x, u_{-n} y)`. -/
theorem loop_form : ∃ F : LinearMap.BilinForm K (LoopVac hs hi),
    F (VacMod.vac _ _) (VacMod.vac _ _) = 1 ∧
      ∀ n u x y, F (loopMode hs hi n u x) y = -F x (loopMode hs hi (-n) u y) := by
  let σ : loopAlgebra K ℤ g →ₗ[K] loopAlgebra K ℤ g := lft fun n => tl (-n)
  have hσ : ∀ n u, σ (tl n u) = tl (-n) u := fun n u => lft_tl _ n u
  obtain ⟨F, h1, h2⟩ := VacMod.form_exists (S := loopPol hs hi) (U := nonneg K g)
    (nonneg_stable hs hi) σ
    (fun x y => by
      induction x using loop_ind with
      | ha x x' h h' => simp only [map_add, add_lie, h, h']
      | h m u =>
        induction y using loop_ind with
        | ha y y' h h' => simp only [map_add, lie_add, h, h']
        | h n v => rw [tl_lie, hσ, hσ, hσ, tl_lie, neg_add])
    (fun x y => by
      change loopCocycle Φ (σ x) (σ y) = -loopCocycle Φ x y
      induction x using loop_ind with
      | ha x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']; ring
      | h m u =>
        induction y using loop_ind with
        | ha y y' h h' => simp only [map_add, h, h']; ring
        | h n v =>
          rw [hσ, hσ, loopCocycle_tl, loopCocycle_tl]
          by_cases h : m + n = 0
          · rw [ite_eq_left h, ite_eq_left (by omega)]; push_cast; ring
          · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero])
    (fun u hu => by
      change posProj (σ u) = 0
      induction hu using Submodule.span_induction with
      | mem u h =>
        obtain ⟨n, w, hn, rfl⟩ := h
        rw [hσ, posProj_tl, ite_eq_right (by omega)]
      | zero => rw [map_zero, map_zero]
      | add x y _ _ h h' => rw [map_add, map_add, h, h', add_zero]
      | smul r x _ h => rw [map_smul, map_smul, h, smul_zero])
  exact ⟨F, h1, fun n u x y => (h2 _ x y).trans (by rw [hσ]; rfl)⟩

end

end Albert27
