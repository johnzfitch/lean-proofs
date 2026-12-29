/-
"Rotation Maps and Copying", Proposition 3.3, the part that `det` and `φ` have in common.

Both forms are cyclic and alternating, and `T(y, x, ·) = 0` with `x ≠ 0` forces `y ∥ x`
(`IsCrossForm`). For such a form the generators `(X, Y, Z)` of continuous relative position maps
preserve every chunk, and on each chunk they differ by multiples of the identity. This is the
paper's argument, carried out for the generators instead of the maps. If the maps are bounded, the
multiples vanish. So the three maps agree, and on each chunk they are `exp(t X_c)` for a
derivation `X_c` of the form (`bounded_relative`).
-/
import RotationsNotOrientation.Semisimple
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Center

namespace RotationsNotOrientation

open NormedSpace

/-! ### A linear differential equation -/

section ODE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A solution of `f' = X f` is `f(t) = exp(t X) f(0)`. -/
lemma eq_exp_apply {X : V →L[ℝ] V} {f : ℝ → V} (h : ∀ t, HasDerivAt f (X (f t)) t) (t : ℝ) :
    f t = exp (t • X) (f 0) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (s • -X) (f s)) 0 t := fun t => by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) t).clm_apply (h t)
    simpa using this
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  have h3 := exp_neg_mul (-t) X
  simp only [zero_smul, neg_zero, exp_zero, one_apply_eq_self, smul_neg, neg_neg, neg_smul]
    at h2 h3
  rw [← h2, ← mul_apply_eq_comp, h3, one_apply_eq_self]

lemma exp_smul_add_smul_one (X : V →L[ℝ] V) (p t : ℝ) :
    exp (t • (X + p • 1)) = Real.exp (t * p) • exp (t • X) := by
  symm
  refine eq_exp_of_hasDerivAt (F := fun t => Real.exp (t * p) • exp (t • X)) (by simp)
    (fun t => ?_) t
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (s * p)) (Real.exp (t * p) * (1 * p)) t :=
    ((hasDerivAt_id t).mul_const p).exp
  convert h1.smul (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t) using 1
  ext v
  simp [mul_add, smul_smul]
  ring_nf

end ODE

/-! ### Forms of cross product type -/

/-- The properties of `det` on `ℝ³` and of `φ` on `ℝ⁷` that Proposition 3.3 rests on: the form is
cyclic, it is alternating, and `T(y, x, ·) = 0` only when `x = 0` or `y` is a multiple of `x`.
The last property gives the zero annihilator in one slot. -/
structure IsCrossForm {n : ℕ} (T₀ : Tri (Fin n → ℝ)) : Prop where
  cyclic : ∀ x y z, T₀ x y z = T₀ y z x
  alt : ∀ x y, T₀ x x y = 0
  parallel : ∀ {x y}, x ≠ 0 → (∀ z, T₀ y x z = 0) → ∃ r : ℝ, y = r • x
  nondeg : ∀ {x}, (∀ y z, T₀ x y z = 0) → x = 0

lemma isCrossForm_det3 : IsCrossForm det3T where
  cyclic x y z := by simp only [det3T_apply, det3_eq]; ring
  alt x y := (det3_alternating x y).1
  parallel := parallel_of_det3
  nondeg {x} h := by
    have h0 := h (Pi.single 1 1) (Pi.single 2 1)
    have h1 := h (Pi.single 2 1) (Pi.single 0 1)
    have h2 := h (Pi.single 0 1) (Pi.single 1 1)
    simp [det3_eq] at h0 h1 h2
    ext i; fin_cases i <;> simpa

lemma isCrossForm_phi : IsCrossForm phiT where
  cyclic x y z := by simp only [phiT_apply, phi_eq]; ring
  alt x y := (phi_alternating x y).1
  parallel := parallel_of_phi
  nondeg := eq_zero_of_phi

namespace IsCrossForm

variable {n : ℕ} {T₀ : Tri (Fin n → ℝ)}

lemma swap (h : IsCrossForm T₀) (x y z : Fin n → ℝ) : T₀ y x z = -T₀ x y z := by
  have := h.alt (x + y) z
  simp only [map_add, LinearMap.add_apply, h.alt x z, h.alt y z] at this
  linarith

/-- One chunk: if `T(Xu, v, w) + T(u, Yv, w) + T(u, v, Zw) = 0`, then `Y = X + p` for a real
number `p`. -/
lemma scalar (h : IsCrossForm T₀) {X Y Z : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hX : ∀ u v w, T₀ (X u) v w + T₀ u (Y v) w + T₀ u v (Z w) = 0) :
    ∃ p : ℝ, Y = X + p • 1 := by
  obtain ⟨p, hp⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := ((Y - X : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) fun u => by
      rw [LinearIndependent.pair_iff]
      intro hli
      by_cases hu : u = 0
      · have := (hli 1 0 (by simp [hu])).1
        norm_num at this
      · obtain ⟨r, hr⟩ := h.parallel (y := (Y - X) u) hu fun w => by
          have h1 := hX u u w
          rw [h.alt, add_zero, h.swap u (X u) w] at h1
          have h2 := h.swap u ((Y - X) u) w
          simp only [sub_apply, map_sub, LinearMap.sub_apply] at h2 ⊢
          linarith
        have := (hli (-r) 1 (by simpa [neg_smul] using by rw [← hr]; simp)).2
        norm_num at this
  refine ⟨p, ?_⟩
  ext1 u
  have := LinearMap.congr_fun hp u
  simp only [ContinuousLinearMap.coe_coe, sub_apply, LinearMap.smul_apply,
    Module.End.one_apply] at this
  simp [← this]

end IsCrossForm

/-! ### Chunks -/

section Chunks

variable {m n : ℕ}

lemma norm_single (a : Fin m) (u : Fin n → ℝ) : ‖(single a u : Chunked m n)‖ = ‖u‖ := by
  exact Pi.norm_single (G := fun _ : Fin m => Fin n → ℝ) u

/-- The vector `u` in chunk `a`, as a continuous map. -/
noncomputable def singleC (m n : ℕ) (a : Fin m) : (Fin n → ℝ) →L[ℝ] Chunked m n :=
  LinearMap.toContinuousLinearMap (singleL n a)

@[simp] lemma singleC_apply (a : Fin m) (u : Fin n → ℝ) : singleC m n a u = single a u := rfl

/-- The diagonal block of `X` on the chunk `c`. -/
noncomputable def block (X : Chunked m n →L[ℝ] Chunked m n) (c : Fin m) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.proj c : Chunked m n →L[ℝ] (Fin n → ℝ)) ∘L X ∘L singleC m n c

@[simp] lemma block_apply (X : Chunked m n →L[ℝ] Chunked m n) (c : Fin m) (u : Fin n → ℝ) :
    block X c u = X (single c u) c := rfl

/-- `X` preserves every chunk: it maps `V_d` into `V_d`. -/
def PreservesChunks (X : Chunked m n →L[ℝ] Chunked m n) : Prop :=
  ∀ c d, c ≠ d → ∀ u, X (single d u) c = 0

lemma PreservesChunks.apply {X : Chunked m n →L[ℝ] Chunked m n} (h : PreservesChunks X)
    (x : Chunked m n) (c : Fin m) : X x c = block X c (x c) := by
  conv_lhs => rw [← sum_single x]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single c]
  · rfl
  · intro d _ hd; exact h c d hd.symm _
  · simp

/-- A generator that preserves the chunks gives maps that act on each chunk by the exponential of
its block. -/
lemma PreservesChunks.exp_apply {X : Chunked m n →L[ℝ] Chunked m n} (h : PreservesChunks X)
    (t : ℝ) (x : Chunked m n) (c : Fin m) : exp (t • X) x c = exp (t • block X c) (x c) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (s • X) x c)
      (block X c (exp (t • X) x c)) t := fun t => by
    have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t).clm_apply (hasDerivAt_const t x)
    have h3 := (hasDerivAt_pi.1 h2) c
    rw [← h.apply]
    simpa using h3
  simpa using eq_exp_apply h1 t

lemma PreservesChunks.bounded_block {X : Chunked m n →L[ℝ] Chunked m n} (h : PreservesChunks X)
    (hb : BoundedMap fun t => exp (t • X)) (c : Fin m) :
    BoundedMap fun t => exp (t • block X c) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨M, fun t => ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM 0))
    fun u => ?_⟩
  have h1 := h.exp_apply t (single c u) c
  rw [single_same] at h1
  rw [← h1]
  calc _ ≤ ‖exp (t • X) (single c u)‖ := norm_le_pi_norm _ c
    _ ≤ ‖exp (t • X)‖ * ‖(single c u : Chunked m n)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖u‖ := by
      rw [norm_single]; exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)

variable {T₀ : Tri (Fin n → ℝ)}

lemma stabLie_cyclic (h : IsCrossForm T₀) {X Y Z : Chunked m n →L[ℝ] Chunked m n}
    (hX : (X, Y, Z) ∈ StabLie (chunkSum T₀ m)) : (Y, Z, X) ∈ StabLie (chunkSum T₀ m) := by
  have hc : ∀ x y z, chunkSum T₀ m x y z = chunkSum T₀ m y z x := fun x y z => by
    simp only [chunkSum_apply]
    exact Finset.sum_congr rfl fun c _ => h.cyclic _ _ _
  intro u v w
  have := hX w u v
  simp only at this ⊢
  rw [hc (X w), hc w (Y u), hc w u] at this
  linarith

lemma chunkSum_single (T₀ : Tri (Fin n → ℝ)) (c : Fin m) (x : Chunked m n) (v w : Fin n → ℝ) :
    chunkSum T₀ m x (single c v) (single c w) = T₀ (x c) v w := by
  rw [chunkSum_apply, Finset.sum_eq_single c]
  · rw [single_same, single_same]
  · intro d _ hd; rw [single_ne hd, map_zero, LinearMap.zero_apply]
  · simp

/-- A generator of continuous relative maps preserves every chunk. -/
lemma preservesChunks_of_stabLie (h : IsCrossForm T₀) {X Y Z : Chunked m n →L[ℝ] Chunked m n}
    (hX : (X, Y, Z) ∈ StabLie (chunkSum T₀ m)) : PreservesChunks X := by
  intro c d hcd u
  refine h.nondeg fun v w => ?_
  have h1 := hX (single d u) (single c v) (single c w)
  simp only [chunkSum_single] at h1
  have h2 : chunkSum T₀ m (single d u) (Y (single c v)) (single c w) = 0 := by
    rw [chunkSum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = c
    · subst ha; rw [single_ne hcd]; simp
    · rw [single_ne ha, map_zero]
  have h3 : chunkSum T₀ m (single d u) (single c v) (Z (single c w)) = 0 := by
    rw [chunkSum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = c
    · subst ha; rw [single_ne hcd]; simp
    · rw [single_ne ha, map_zero, LinearMap.zero_apply]
  linarith

/-- The equation of the Lie algebra on one chunk. -/
lemma stabLie_block (h : IsCrossForm T₀) {X Y Z : Chunked m n →L[ℝ] Chunked m n}
    (hX : (X, Y, Z) ∈ StabLie (chunkSum T₀ m)) (c : Fin m) (u v w : Fin n → ℝ) :
    T₀ (block X c u) v w + T₀ u (block Y c v) w + T₀ u v (block Z c w) = 0 := by
  have h1 := hX (single c u) (single c v) (single c w)
  have hc : ∀ x y z, chunkSum T₀ m x y z = chunkSum T₀ m y z x := fun x y z => by
    simp only [chunkSum_apply]
    exact Finset.sum_congr rfl fun c _ => h.cyclic _ _ _
  simp only at h1
  rw [hc (single c u) (Y _), hc (single c u) (single c v) (Z _), hc (single c v) (Z _),
    chunkSum_single, chunkSum_single, chunkSum_single] at h1
  rw [h.cyclic u, h.cyclic u v, h.cyclic v]
  exact h1

/-- If `exp(t X)` and `exp(t (X + p))` are both bounded, then `p = 0`. -/
lemma scalar_eq_zero [NeZero n] {X : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {p : ℝ}
    (h1 : BoundedMap fun t => exp (t • X)) (h2 : BoundedMap fun t => exp (t • (X + p • 1))) :
    p = 0 := by
  obtain ⟨M, hM⟩ := h1
  obtain ⟨N, hN⟩ := h2
  refine eq_zero_of_bounded_exp (C := N * M) fun t => ?_
  have h3 : Real.exp (t * p) • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
      exp (t • (X + p • 1)) * exp ((-t) • X) := by
    rw [exp_smul_add_smul_one, smul_mul_assoc]
    have := exp_neg_mul (-t) X
    rw [neg_neg] at this
    rw [this]
  have h4 : ‖Real.exp (t * p) • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ = Real.exp (t * p) := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← h4, h3]
  exact (norm_mul_le _ _).trans (mul_le_mul (hN t) (hM (-t)) (norm_nonneg _)
    ((norm_nonneg _).trans (hN 0)))

end Chunks

/-! ### Relative position maps for a sum of forms of cross product type -/

section Main

variable {m n : ℕ} {T₀ : Tri (Fin n → ℝ)}

/-- **Proposition 3.3**, first step of the proof: continuous relative position maps preserve every
chunk. (The full stabilizer also contains the maps that exchange two chunks, see
`swap_mem_stab`.) -/
theorem relative_preservesChunks (h : IsCrossForm T₀) (A B C : OnePar (Chunked m n))
    (hr : IsRelative (chunkSum T₀ m) A B C) (t : ℝ) :
    PreservesChunks (A t) ∧ PreservesChunks (B t) ∧ PreservesChunks (C t) := by
  obtain ⟨X, Y, Z, hg, -, hs⟩ := relative_iff_generator (chunkSum T₀ m) A B C
  have h1 := hs.1 hr
  have key : ∀ {X : Chunked m n →L[ℝ] Chunked m n}, PreservesChunks X →
      PreservesChunks (exp (t • X)) := fun hX c d hcd u => by
    rw [hX.exp_apply, single_ne hcd, map_zero]
  rw [(hg t).1, (hg t).2.1, (hg t).2.2]
  exact ⟨key (preservesChunks_of_stabLie h h1),
    key (preservesChunks_of_stabLie h (stabLie_cyclic h h1)),
    key (preservesChunks_of_stabLie h (stabLie_cyclic h (stabLie_cyclic h h1)))⟩

/-- Exchanging chunks by a permutation, on all three slots, stabilizes the head form. -/
theorem swap_mem_stab (e : Equiv.Perm (Fin m)) (x y z : Chunked m n) :
    chunkSum T₀ m (x ∘ e) (y ∘ e) (z ∘ e) = chunkSum T₀ m x y z := by
  simp only [chunkSum_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun c => T₀ (x c) (y c) (z c)

/-- An exchange of chunks that is not the identity does not occur in continuous relative position
maps: no `A_t` is the map `x ↦ x ∘ e`. This is what the paper's remark says about the chunk swaps
and the identity component of the stabilizer, for one-parameter groups. -/
theorem swap_not_relative [NeZero n] (h : IsCrossForm T₀) (A B C : OnePar (Chunked m n))
    (hr : IsRelative (chunkSum T₀ m) A B C) {e : Equiv.Perm (Fin m)} (he : e ≠ 1) (t : ℝ) :
    ¬ ∀ x, A t x = x ∘ e := by
  intro hA
  obtain ⟨c, hc⟩ : ∃ c, e c ≠ c := by
    by_contra hcon
    push Not at hcon
    exact he (Equiv.ext hcon)
  have h1 := (relative_preservesChunks h A B C hr t).1 c (e c) hc.symm fun _ => 1
  rw [hA, Function.comp_apply, single_same] at h1
  simpa using congrFun h1 0

/-- Bounded relative position maps for `∑_c T₀`: the three maps are the same, and on the chunk `c`
they are `exp(t X_c)`, where `X_c` satisfies `T₀(Xu, v, w) + T₀(u, Xv, w) + T₀(u, v, Xw) = 0`. -/
theorem bounded_relative [NeZero n] (h : IsCrossForm T₀) (A B C : OnePar (Chunked m n))
    (hr : IsRelative (chunkSum T₀ m) A B C) (hA : BoundedMap A) (hB : BoundedMap B)
    (hC : BoundedMap C) :
    (∀ t, B t = A t ∧ C t = A t) ∧ ∃ X : Fin m → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      (∀ c, BoundedMap fun t => exp (t • X c)) ∧
      (∀ c u v w, T₀ (X c u) v w + T₀ u (X c v) w + T₀ u v (X c w) = 0) ∧
      ∀ t x c, A t x c = exp (t • X c) (x c) := by
  obtain ⟨X, Y, Z, hg, -, hs⟩ := relative_iff_generator (chunkSum T₀ m) A B C
  have h1 := hs.1 hr
  have h2 := stabLie_cyclic h h1
  have h3 := stabLie_cyclic h h2
  have pX := preservesChunks_of_stabLie h h1
  have pY := preservesChunks_of_stabLie h h2
  have pZ := preservesChunks_of_stabLie h h3
  have hX : BoundedMap fun t => exp (t • X) := by simpa only [← (hg _).1] using hA
  have hY : BoundedMap fun t => exp (t • Y) := by simpa only [← (hg _).2.1] using hB
  have hZ : BoundedMap fun t => exp (t • Z) := by simpa only [← (hg _).2.2] using hC
  have eY : ∀ c, block Y c = block X c := fun c => by
    obtain ⟨p, hp⟩ := h.scalar (stabLie_block h h1 c)
    have := pY.bounded_block hY c
    rw [hp] at this
    rw [hp, scalar_eq_zero (pX.bounded_block hX c) this, zero_smul, add_zero]
  have eZ : ∀ c, block Z c = block X c := fun c => by
    obtain ⟨p, hp⟩ := h.scalar (stabLie_block h h2 c)
    have := pZ.bounded_block hZ c
    rw [hp] at this
    rw [hp, scalar_eq_zero (pY.bounded_block hY c) this, zero_smul, add_zero, eY]
  refine ⟨fun t => ⟨?_, ?_⟩, block X, pX.bounded_block hX, fun c u v w => ?_, fun t x c => ?_⟩
  · ext1 x; funext c
    rw [(hg t).2.1, (hg t).1, pY.exp_apply, pX.exp_apply, eY]
  · ext1 x; funext c
    rw [(hg t).2.2, (hg t).1, pZ.exp_apply, pX.exp_apply, eZ]
  · have := stabLie_block h h1 c u v w
    rwa [eY, eZ] at this
  · rw [(hg t).1, pX.exp_apply]

end Main

/-! ### Groups given by a fixed conjugate of a matrix group on every chunk -/

section Conj

variable {m n : ℕ}

/-- Matrices `M_c`, acting chunkwise, as a linear map on the head space. -/
noncomputable def matMap (m n : ℕ) :
    (Fin m → Matrix (Fin n) (Fin n) ℝ) →ₗ[ℝ] Chunked m n →L[ℝ] Chunked m n where
  toFun M := LinearMap.toContinuousLinearMap
    { toFun := act M
      map_add' := fun x y => by ext c i; simp [Matrix.mulVec_add]
      map_smul' := fun r x => by ext c i; simp [Matrix.mulVec_smul] }
  map_add' M N := by ext x c i; simp [Matrix.add_mulVec]
  map_smul' r M := by ext x c i; simp [Matrix.smul_mulVec]

@[simp] lemma matMap_apply (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Chunked m n) (c : Fin m) :
    matMap m n M x c = Matrix.mulVec (M c) (x c) := rfl

@[ext] lemma OnePar.ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A B : OnePar V}
    (h : ∀ t, A t = B t) : A = B := by
  cases A; cases B
  congr 1
  exact funext h

/-- The one-parameter group that acts on the chunk `c` by the fixed conjugate `P_c R_c(t) P_c⁻¹` of
a matrix group `R_c`. -/
noncomputable def conjGroup (P : Fin m → GL (Fin n) ℝ) (R : Fin m → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h0 : ∀ c, R c 0 = 1) (hadd : ∀ c s t, R c (s + t) = R c s * R c t)
    (hc : ∀ c, Continuous (R c)) : OnePar (Chunked m n) where
  toFun t := matMap m n fun c => (P c).1 * R c t * (P c)⁻¹.1
  map_zero' := by
    ext1 x; funext c
    rw [matMap_apply, h0, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
    rfl
  map_add' s t := by
    ext1 x; funext c
    rw [mul_apply_eq_comp, matMap_apply, matMap_apply, matMap_apply, Matrix.mulVec_mulVec, hadd]
    congr 1
    have h : (P c)⁻¹.1 * (P c).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (P c).1 * (R c s * R c t) * (P c)⁻¹.1 =
        (P c).1 * R c s * 1 * (R c t * (P c)⁻¹.1) := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← h]; simp only [mul_assoc]
  continuous' := by
    refine (matMap m n).continuous_of_finiteDimensional.comp (continuous_pi fun c => ?_)
    exact (continuous_const.matrix_mul (hc c)).matrix_mul continuous_const

lemma conjGroup_apply (P : Fin m → GL (Fin n) ℝ) (R : Fin m → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h0 hadd hc) (t : ℝ) (x : Chunked m n) (c : Fin m) :
    conjGroup P R h0 hadd hc t x c =
      Matrix.mulVec (P c).1 (Matrix.mulVec (R c t) (Matrix.mulVec (P c)⁻¹.1 (x c))) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl

/-- If the entries of the `R_c(t)` are at most `1` in absolute value, the group is bounded. -/
lemma conjGroup_bounded (P : Fin m → GL (Fin n) ℝ) (R : Fin m → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h0 hadd hc) (h : ∀ c t i j, |R c t i j| ≤ 1) : BoundedMap (conjGroup P R h0 hadd hc) := by
  refine banach_steinhaus fun x => ?_
  refine ⟨∑ c, ∑ i, ∑ j, |(P c).1 i j| * ∑ k, |Matrix.mulVec (P c)⁻¹.1 (x c) k|, fun t => ?_⟩
  have hn : ∀ c, 0 ≤ ∑ i, ∑ j, |(P c).1 i j| * ∑ k, |Matrix.mulVec (P c)⁻¹.1 (x c) k| :=
    fun c => by positivity
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun c _ => hn c)).2 fun c => ?_
  refine le_trans ?_ (Finset.single_le_sum (fun c _ => hn c) (Finset.mem_univ c))
  have hn' : ∀ i, 0 ≤ ∑ j, |(P c).1 i j| * ∑ k, |Matrix.mulVec (P c)⁻¹.1 (x c) k| :=
    fun i => by positivity
  refine (pi_norm_le_iff_of_nonneg (hn c)).2 fun i => ?_
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => hn' i) (Finset.mem_univ i))
  change ‖conjGroup P R h0 hadd hc t x c i‖ ≤ _
  rw [conjGroup_apply, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h c t j k)

end Conj

end RotationsNotOrientation
