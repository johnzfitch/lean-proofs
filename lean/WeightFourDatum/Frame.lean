/-
"The Weight-Four Datum", Theorem H.2, the good frame: three orthonormal traceless vectors `a, b, c`
with `T(a ∘ a, b) = T(a ∘ a, c) = 0` can be moved by `F₄` so that `a` becomes diagonal and `b`, `c`
get zero diagonal, and every 3-dimensional subspace of `V` has such a basis.

If two eigenvalues of `a` coincide, the paper uses that `Spin(9)` is transitive on the unit sphere
of the 9-dimensional space of traceless elements in the corresponding `2 × 2` block. Here the
rotation is found by maximizing `⟨p, g n⟩` over the automorphisms `g` that fix `a`, where `n` is the
vector to be made diagonal and `p` is diagonal in the block (`exists_max`).
-/
import WeightFourDatum.Moments
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace WeightFourDatum

noncomputable section

open Albert
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Moving a frame by automorphisms -/

lemma tr_three (x : Albert) (k : Fin 3) : tr x = x.d k + x.d (k + 1) + x.d (k + 2) := by
  rw [tr_apply, sum_three k]

lemma inner_diag (α : Fin 3 → ℝ) (x : Albert) (k : Fin 3) : (inner ℝ (diag α) x : ℝ) =
    α k * x.d k + α (k + 1) * x.d (k + 1) + α (k + 2) * x.d (k + 2) := by
  rw [inner_def, sum_three k]; simp

lemma cases_three (i k : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by revert i k; decide

lemma ne_three (k : Fin 3) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by revert k; decide

/-- The case of a double eigenvalue. -/
lemma exists_frame_double {α : Fin 3 → ℝ} {b c : Albert} (k : Fin 3)
    (hα : α (k + 1) = α (k + 2)) (h0 : α (k + 1) ≠ 0) (hk : α k = -(2 * α (k + 1)))
    (hb : tr b = 0) (hc : tr c = 0) (hab : (inner ℝ (diag α) b : ℝ) = 0)
    (hac : (inner ℝ (diag α) c : ℝ) = 0) :
    ∃ g : Albert →L[ℝ] Albert, IsAut g ∧ g (diag α) = diag α ∧ (g b).d = 0 ∧ (g c).d = 0 := by
  set l := α (k + 1) with hl
  obtain ⟨ne1, ne2, ne3⟩ := ne_three k
  -- the diagonal vector of the block
  let pv : Fin 3 → ℝ := Pi.single (k + 1) 1 - Pi.single (k + 2) 1
  have p0 : pv k = 0 := by simp [pv, ne1.symm, ne2.symm]
  have p1 : pv (k + 1) = 1 := by simp [pv, ne3]
  have p2 : pv (k + 2) = -1 := by simp [pv, ne3.symm]
  -- the map from the 9-dimensional space
  let e : ℝ × Oct →ₗ[ℝ] Albert :=
    (LinearMap.toSpanSingleton ℝ Albert (diag pv)).coprod (off k)
  have he : ∀ x v, e (x, v) = x • diag pv + off k v := fun x v => rfl
  have he0 : ∀ u, e u = 0 → u = 0 := fun ⟨x, v⟩ h => by
    rw [he] at h
    have h1 := congrArg (fun y : Albert => y.d (k + 1)) h
    have h2 := congrArg (fun y : Albert => y.o k) h
    simp only [add_d, smul_d, diag_d, p1, off_d, zero_d, mul_one, add_zero] at h1
    simp only [add_o, smul_o, diag_o, off_o, zero_o, smul_zero, zero_add, Pi.single_eq_same] at h2
    rw [h1, h2]; rfl
  have heα : ∀ u, diag α * e u = l • e u := fun ⟨x, v⟩ => by
    rw [he, mul_add, mul_smul_comm, diag_mul_diag, diag_mul_off, smul_add, ← hα, ← hl, smul_comm]
    congr 1
    · congr 1
      rw [← map_smul]
      congr 1
      funext i
      obtain rfl | rfl | rfl : i = k ∨ i = k + 1 ∨ i = k + 2 := cases_three i k
      · rw [Pi.mul_apply, Pi.smul_apply, p0]; simp
      · rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← hl]
      · rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← hα]
    · congr 1; ring
  -- a vector orthogonal to `b` and `c`
  let φ : ℝ × Oct →ₗ[ℝ] ℝ × ℝ := ((innerₗ Albert b).prod (innerₗ Albert c)) ∘ₗ e
  have hφ : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_prod, Oct.finrank_eq, Module.finrank_self]; norm_num)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hφ
  have hn0 : e u ≠ 0 := fun h => hu0 (he0 u h)
  have hbn : (inner ℝ b (e u) : ℝ) = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 hu)
  have hcn : (inner ℝ c (e u) : ℝ) = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hu)
  have htn : tr (e u) = 0 := by
    obtain ⟨x, v⟩ := u
    rw [he, tr_three _ k]
    simp only [add_d, smul_d, diag_d, p0, p1, p2, off_d]; ring
  -- make it diagonal
  obtain ⟨g, hg, hga, hgp⟩ := exists_max (diag α) (diag pv) (e u)
  have hαn : diag α * g (e u) = l • g (e u) := by
    rw [← hga, ← hg.map_mul, heα, map_smul]
  have hαp : diag α * diag pv = l • diag pv := by
    have := heα (1, 0)
    rwa [he, map_zero, one_smul, add_zero] at this
  have hfix : ev (dd (diag pv) (g (e u))) (diag α) = 0 := by
    rw [ev_dd_apply, mul_comm _ (diag α), hαn, mul_comm (diag pv) (diag α), hαp, mul_smul_comm,
      mul_smul_comm, mul_comm (g (e u)), sub_self]
  have hdd := dd_eq_zero_of_max (hgp _ hfix)
  have hdiag : g (e u) = diag (g (e u)).d := by
    refine eq_diag_of_dd (d := pv) (fun i => ?_) hdd
    obtain rfl | rfl | rfl : i = k ∨ i = k + 1 ∨ i = k + 2 := cases_three i k
    · rw [p1, p2]; norm_num
    · rw [add_one_one, add_one_two, p2, p0]; norm_num
    · rw [add_two_one, add_two_two, p0, p1]; norm_num
  set ν := (g (e u)).d with hν
  have n0 : ν k = 0 := by
    have h := congrArg (fun y : Albert => y.d k) hαn
    rw [hdiag, diag_mul_diag] at h
    simp only [diag_d, smul_d, Pi.mul_apply, hk] at h
    have : (3 * l) * ν k = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have n1 : ν (k + 2) = -ν (k + 1) := by
    have h := hg.tr_map (e u)
    rw [htn, tr_three _ k, ← hν, n0] at h
    linarith
  have n2 : ν (k + 1) ≠ 0 := fun h => by
    have h1 : g (e u) = 0 := by
      rw [hdiag]
      have : ν = 0 := funext fun i => by
        obtain rfl | rfl | rfl : i = k ∨ i = k + 1 ∨ i = k + 2 := cases_three i k
        · exact n0
        · exact h
        · rw [n1, h, neg_zero]; rfl
      rw [this, map_zero]
    exact hn0 (hg.injective (by rw [h1, map_zero]))
  have key : ∀ x : Albert, tr x = 0 → (inner ℝ (diag α) x : ℝ) = 0 → (inner ℝ x (e u) : ℝ) = 0 →
      (g x).d = 0 := fun x h1 h2 h3 => by
    rw [← hg.tr_map, tr_three _ k] at h1
    rw [← hg.inner_map, hga, inner_diag _ _ k, ← hα, ← hl, hk] at h2
    rw [← hg.inner_map, real_inner_comm, hdiag, inner_diag _ _ k, n0, n1] at h3
    have e1 : (3 * l) * (g x).d k = 0 := by linear_combination l * h1 - h2
    have e2 := (mul_eq_zero.1 e1).resolve_left (by positivity)
    have e3 : ν (k + 1) * ((g x).d (k + 1) - (g x).d (k + 2)) = 0 := by linear_combination h3
    have e4 := (mul_eq_zero.1 e3).resolve_left n2
    funext i
    obtain rfl | rfl | rfl : i = k ∨ i = k + 1 ∨ i = k + 2 := cases_three i k
    · exact e2
    · change _ = (0 : ℝ); linarith
    · change _ = (0 : ℝ); linarith
  exact ⟨g, hg, hga, key b hb hab hbn, key c hc hac hcn⟩

/-- The case of three different eigenvalues. -/
lemma d_eq_zero {α : Fin 3 → ℝ} (h : ∀ i, α (i + 1) ≠ α (i + 2)) {x : Albert} (h1 : tr x = 0)
    (h2 : (inner ℝ (diag α) x : ℝ) = 0) (h3 : (inner ℝ (diag α * diag α) x : ℝ) = 0) :
    x.d = 0 := by
  funext k
  rw [tr_three _ k] at h1
  rw [inner_diag _ _ k] at h2
  rw [diag_mul_diag, inner_diag _ _ k] at h3
  simp only [Pi.mul_apply] at h3
  have e : (α k - α (k + 1)) * (α k - α (k + 2)) * x.d k = 0 := by
    linear_combination h3 - (α (k + 1) + α (k + 2)) * h2 + α (k + 1) * α (k + 2) * h1
  have n1 : α k - α (k + 1) ≠ 0 := fun h' => h (k + 2) (by
    rw [add_two_one, add_two_two]; linarith)
  have n2 : α k - α (k + 2) ≠ 0 := fun h' => h (k + 1) (by
    rw [add_one_one, add_one_two]; linarith)
  exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero n1 n2)

/-- The good frame: `a` diagonal, `b` and `c` with zero diagonal. -/
theorem exists_frame {a b c : Albert} (ha0 : a ≠ 0) (ha : tr a = 0) (hb : tr b = 0) (hc : tr c = 0)
    (hab : (inner ℝ a b : ℝ) = 0) (hac : (inner ℝ a c : ℝ) = 0)
    (hab' : (inner ℝ (a * a) b : ℝ) = 0) (hac' : (inner ℝ (a * a) c : ℝ) = 0) :
    ∃ g : Albert →L[ℝ] Albert, IsAut g ∧ ∃ (α : Fin 3 → ℝ) (x y : Fin 3 → Oct),
      α 0 + α 1 + α 2 = 0 ∧ g a = diag α ∧ g b = Albert.mk 0 x ∧ g c = Albert.mk 0 y := by
  obtain ⟨g, hg, α, hα⟩ := exists_diag a
  have hs : ∀ k, α k + α (k + 1) + α (k + 2) = 0 := fun k => by
    rw [← hg.tr_map, hα, tr_three _ k] at ha; exact ha
  have hs0 : α 0 + α 1 + α 2 = 0 := hs 0
  rw [← hg.tr_map] at hb hc
  rw [← hg.inner_map, hα] at hab hac
  rw [← hg.inner_map, hg.map_mul, hα] at hab' hac'
  by_cases h : ∀ i, α (i + 1) ≠ α (i + 2)
  · refine ⟨g, hg, α, (g b).o, (g c).o, hs0, hα, ?_, ?_⟩
    · exact Prod.ext (d_eq_zero h hb hab hab') rfl
    · exact Prod.ext (d_eq_zero h hc hac hac') rfl
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have hk' : α k = -(2 * α (k + 1)) := by linarith [hs k]
    have h0 : α (k + 1) ≠ 0 := fun h0 => ha0 (hg.injective (by
      rw [hα, map_zero]
      have : α = 0 := funext fun i => by
        obtain rfl | rfl | rfl : i = k ∨ i = k + 1 ∨ i = k + 2 := cases_three i k
        · rw [hk', h0]; simp
        · exact h0
        · rw [← hk]; exact h0
      rw [this, map_zero]))
    obtain ⟨g', hg', h1, h2, h3⟩ := exists_frame_double k hk h0 hk' hb hc hab hac
    refine ⟨g' * g, hg'.mul hg, α, (g' (g b)).o, (g' (g c)).o, hs0, ?_, ?_, ?_⟩
    · change g' (g a) = _; rw [hα, h1]
    · exact Prod.ext h2 rfl
    · exact Prod.ext h3 rfl

end

end WeightFourDatum
