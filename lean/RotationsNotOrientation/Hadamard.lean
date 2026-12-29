/-
"Rotation Maps and Copying", Proposition 3.3(c) and its last sentences: the continuous relative
position maps of the Hadamard form are the per-coordinate exponentials, the only bounded one is
the identity, and RoPE with adjacent pairs is relative neither for the chunked alternating forms,
when a pair crosses a chunk boundary, nor for the Hadamard form.

The paper uses Kruskal's uniqueness theorem for (c). The proof here works with the generators
`(X, Y, Z)`. Inserting the basis vectors `(e_j, e_i, e_i)` into
`T(Xu, v, w) + T(u, Yv, w) + T(u, v, Zw) = 0` gives `X_{ij} = 0` for `i ≠ j`.
-/
import RotationsNotOrientation.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace RotationsNotOrientation

open NormedSpace

/-! ### The Hadamard form -/

section Had

variable {d : ℕ}

lemma had_cyclic (x y z : Fin d → ℝ) : had x y z = had y z x :=
  Finset.sum_congr rfl fun _ _ => by ring

lemma had_single_right (x : Fin d → ℝ) (i : Fin d) (w : Fin d → ℝ) :
    had x (Pi.single i 1) w = x i * w i := by
  rw [had, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma stabLie_had_cyclic {X Y Z : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (h : (X, Y, Z) ∈ StabLie (hadForm d)) : (Y, Z, X) ∈ StabLie (hadForm d) := by
  intro u v w
  have := h w u v
  simp only [hadForm_apply] at this ⊢
  rw [had_cyclic (X w), had_cyclic w (Y u), had_cyclic w u] at this
  linarith

/-- The first generator of a stabilizing triple of the Hadamard form is diagonal. -/
lemma had_diagonal {X Y Z : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (h : (X, Y, Z) ∈ StabLie (hadForm d)) (u : Fin d → ℝ) (i : Fin d) :
    X u i = X (Pi.single i 1) i * u i := by
  have h0 : ∀ i j, i ≠ j → X (Pi.single j 1) i = 0 := by
    intro i j hij
    have := h (Pi.single j 1) (Pi.single i 1) (Pi.single i 1)
    simp only [hadForm_apply] at this
    rw [(had_symm (Pi.single j 1) _ _).2, had_single_right, had_single_right, had_single_right,
      Pi.single_eq_of_ne hij] at this
    simpa using this
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [show Pi.single i (u i) = u i • Pi.single i (1 : ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · intro j _ hj
    rw [show Pi.single j (u j) = u j • Pi.single j (1 : ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, h0 i j hj.symm,
      smul_zero]
  · simp

/-- The exponential of a diagonal map. -/
lemma exp_diagonal {X : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {a : Fin d → ℝ}
    (h : ∀ u i, X u i = a i * u i) (t : ℝ) (u : Fin d → ℝ) (i : Fin d) :
    exp (t • X) u i = Real.exp (a i * t) * u i := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun (s : ℝ) (i : Fin d) => Real.exp (a i * s) * u i)
      (X fun i => Real.exp (a i * t) * u i) t := fun t => by
    refine hasDerivAt_pi.2 fun i => ?_
    rw [h]
    have h2 : HasDerivAt (fun s : ℝ => a i * s) (a i * 1) t := (hasDerivAt_id t).const_mul (a i)
    have := (h2.exp).mul_const (u i)
    convert this using 1
    ring
  have h3 := congrFun (eq_exp_apply h1 t) i
  simp only [mul_zero, Real.exp_zero, one_mul] at h3
  exact h3.symm

/-- **Proposition 3.3(c)**, the relative maps. Continuous position maps `A`, `B`, `C` are relative
for the Hadamard form if and only if they are per-coordinate exponentials: coordinate `m` is
multiplied by `e^{-(μ_m + ν_m) t}`, `e^{μ_m t}` and `e^{ν_m t}` on the three slots. -/
theorem had_relative_iff (A B C : OnePar (Fin d → ℝ)) :
    IsRelative (hadForm d) A B C ↔ ∃ μ ν : Fin d → ℝ, ∀ t u m,
      A t u m = Real.exp (-(μ m + ν m) * t) * u m ∧ B t u m = Real.exp (μ m * t) * u m ∧
        C t u m = Real.exp (ν m * t) * u m := by
  constructor
  · intro hr
    obtain ⟨X, Y, Z, hg, -, hs⟩ := relative_iff_generator (hadForm d) A B C
    have h1 := hs.1 hr
    have h2 := stabLie_had_cyclic h1
    have h3 := stabLie_had_cyclic h2
    refine ⟨fun m => Y (Pi.single m 1) m, fun m => Z (Pi.single m 1) m, fun t u m => ?_⟩
    have h4 : X (Pi.single m 1) m = -(Y (Pi.single m 1) m + Z (Pi.single m 1) m) := by
      have := h1 (Pi.single m 1) (Pi.single m 1) (Pi.single m 1)
      simp only [hadForm_apply] at this
      rw [had_single_right, had_cyclic, had_single_right, had_cyclic, had_cyclic,
        had_single_right] at this
      simp only [Pi.single_eq_same, mul_one] at this
      linarith
    rw [(hg t).1, (hg t).2.1, (hg t).2.2, exp_diagonal (had_diagonal h1),
      exp_diagonal (had_diagonal h2), exp_diagonal (had_diagonal h3), h4]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨μ, ν, h⟩
    rw [relative_iff_stab]
    intro t u v w
    simp only [hadForm_apply, had]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(h t u m).1, (h t v m).2.1, (h t w m).2.2]
    have : Real.exp (-(μ m + ν m) * t) * Real.exp (μ m * t) * Real.exp (ν m * t) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    linear_combination (u m * v m * w m) * this

/-- **Proposition 3.3(c)**, the score: relative maps multiply coordinate `m` of the Hadamard score
by `e^{-μ_m (i-j) - ν_m (i-l)}`. -/
theorem had_relative_score (A B C : OnePar (Fin d → ℝ)) (hr : IsRelative (hadForm d) A B C) :
    ∃ μ ν : Fin d → ℝ, ∀ i j l q k k', score (hadForm d) A B C i j l q k k' =
      ∑ m, Real.exp (-μ m * (i - j) - ν m * (i - l)) * (q m * k m * k' m) := by
  obtain ⟨μ, ν, h⟩ := (had_relative_iff A B C).1 hr
  refine ⟨μ, ν, fun i j l q k k' => ?_⟩
  simp only [score, hadForm_apply, had]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(h i q m).1, (h j k m).2.1, (h l k' m).2.2]
  have : Real.exp (-(μ m + ν m) * i) * Real.exp (μ m * j) * Real.exp (ν m * l) =
      Real.exp (-μ m * (i - j) - ν m * (i - l)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← this]; ring

/-- **Proposition 3.3(c)**, bounded maps: for the Hadamard form the only bounded relative position
map is the identity. -/
theorem had_bounded (A B C : OnePar (Fin d → ℝ)) (hr : IsRelative (hadForm d) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) (t : ℝ) :
    A t = 1 ∧ B t = 1 ∧ C t = 1 := by
  obtain ⟨μ, ν, h⟩ := (had_relative_iff A B C).1 hr
  have key : ∀ (F : OnePar (Fin d → ℝ)) (a : Fin d → ℝ), BoundedMap F →
      (∀ t u m, F t u m = Real.exp (a m * t) * u m) → F t = 1 := by
    intro F a ⟨M, hM⟩ hF
    have ha : ∀ m, a m = 0 := fun m => by
      refine eq_zero_of_bounded_exp (C := M) fun s => ?_
      have h1 := (F s).le_of_opNorm_le (hM s) (Pi.single m 1)
      have h2 := (norm_le_pi_norm (F s (Pi.single m 1)) m).trans h1
      have h3 : ‖(Pi.single m 1 : Fin d → ℝ)‖ = 1 := by
        rw [Pi.norm_single (G := fun _ => ℝ) (1 : ℝ), norm_one]
      rwa [hF, h3, Pi.single_eq_same, mul_one, mul_one, mul_comm,
        Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    ext u m
    rw [hF, ha]; simp
  exact ⟨key A _ hA fun t u m => (h t u m).1, key B _ hB fun t u m => (h t u m).2.1,
    key C _ hC fun t u m => (h t u m).2.2⟩

end Had

/-! ### RoPE with adjacent pairs -/

section Rope

variable {N : ℕ}

/-- The generator of RoPE on `ℝᴺ`: coordinates `2p` and `2p + 1` form a pair, which turns at the
rate `ω_p`. If `N` is odd, the last coordinate has no partner and stays fixed. -/
noncomputable def ropeGen (N : ℕ) (ω : ℕ → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i =>
        if i.1 % 2 = 0 then if h : i.1 + 1 < N then -ω (i.1 / 2) * x ⟨i.1 + 1, h⟩ else 0
        else ω (i.1 / 2) * x ⟨i.1 - 1, by omega⟩
      map_add' := fun x y => by
        ext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r x => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

lemma ropeGen_apply (ω : ℕ → ℝ) (x : Fin N → ℝ) (i : Fin N) : ropeGen N ω x i =
    if i.1 % 2 = 0 then if h : i.1 + 1 < N then -ω (i.1 / 2) * x ⟨i.1 + 1, h⟩ else 0
    else ω (i.1 / 2) * x ⟨i.1 - 1, by omega⟩ := rfl

/-- RoPE with adjacent pairs, as a one-parameter group on `ℝᴺ`. -/
noncomputable def rope (N : ℕ) (ω : ℕ → ℝ) : OnePar (Fin N → ℝ) := OnePar.exp (ropeGen N ω)

/-- `rope` is the usual map: it turns the pair `(x_{2p}, x_{2p+1})` by the angle `ω_p t`. -/
theorem rope_apply (ω : ℕ → ℝ) (t : ℝ) (x : Fin N → ℝ) (p : ℕ) (hp : 2 * p + 1 < N) :
    rope N ω t x ⟨2 * p, by omega⟩ =
        Real.cos (ω p * t) * x ⟨2 * p, by omega⟩ - Real.sin (ω p * t) * x ⟨2 * p + 1, hp⟩ ∧
      rope N ω t x ⟨2 * p + 1, hp⟩ =
        Real.sin (ω p * t) * x ⟨2 * p, by omega⟩ + Real.cos (ω p * t) * x ⟨2 * p + 1, hp⟩ := by
  set f : ℝ → Fin N → ℝ := fun t i =>
    if i.1 % 2 = 0 then
      if h : i.1 + 1 < N then
        Real.cos (ω (i.1 / 2) * t) * x i - Real.sin (ω (i.1 / 2) * t) * x ⟨i.1 + 1, h⟩
      else x i
    else Real.sin (ω (i.1 / 2) * t) * x ⟨i.1 - 1, by omega⟩ + Real.cos (ω (i.1 / 2) * t) * x i
    with hf
  have h1 : ∀ t, HasDerivAt f (ropeGen N ω (f t)) t := by
    intro t
    refine hasDerivAt_pi.2 fun i => ?_
    have hlin : HasDerivAt (fun s : ℝ => ω (i.1 / 2) * s) (ω (i.1 / 2) * 1) t :=
      (hasDerivAt_id t).const_mul _
    have hc := hlin.cos
    have hs := hlin.sin
    rw [ropeGen_apply]
    by_cases h0 : i.1 % 2 = 0
    · by_cases h2 : i.1 + 1 < N
      · have e1 : (i.1 + 1) / 2 = i.1 / 2 := by omega
        have e2 : ¬ (i.1 + 1) % 2 = 0 := by omega
        simp only [hf, h0, h2, e1, e2, ite_true, ite_false, dite_true, Nat.add_sub_cancel]
        convert (hc.mul_const (x i)).sub (hs.mul_const (x ⟨i.1 + 1, h2⟩)) using 1
        ring
      · simp only [hf, h0, h2, ite_true, dite_false]
        exact hasDerivAt_const t _
    · have e1 : (i.1 - 1) / 2 = i.1 / 2 := by omega
      have e2 : (i.1 - 1) % 2 = 0 := by omega
      have e3 : i.1 - 1 + 1 = i.1 := by omega
      simp only [hf, h0, e1, e2, ite_true, ite_false, dite_true, e3, i.isLt, Fin.eta]
      convert (hs.mul_const (x ⟨i.1 - 1, by omega⟩)).add (hc.mul_const (x i)) using 1
      ring
  have h2 : f 0 = x := by
    ext i; simp only [hf]; split_ifs <;> simp
  have h3 := eq_exp_apply h1 t
  rw [h2] at h3
  have e1 : ¬ (2 * p + 1) % 2 = 0 := by omega
  have e2 : (2 * p + 1) / 2 = p := by omega
  have e3 : 2 * p / 2 = p := by omega
  have e4 : (2 * p) % 2 = 0 := by omega
  rw [rope, OnePar.exp_apply, ← h3]
  simp only [hf, e1, e2, e3, e4, hp, ite_true, ite_false, dite_true, Nat.add_sub_cancel, and_self]

/-- **Proposition 3.3**, last sentence: RoPE is not relative for the Hadamard form. If some pair
turns at a nonzero rate, then RoPE on the first slot gives no relative score, whatever continuous
position maps are used on the other two slots. -/
theorem rope_not_relative_had (ω : ℕ → ℝ) (p : ℕ) (hp : 2 * p + 1 < N) (hω : ω p ≠ 0)
    (B C : OnePar (Fin N → ℝ)) : ¬ IsRelative (hadForm N) (rope N ω) B C := by
  intro hr
  obtain ⟨μ, ν, h⟩ := (had_relative_iff _ B C).1 hr
  have h1 := (h (Real.pi / 2 / ω p) (Pi.single ⟨2 * p, by omega⟩ 1) ⟨2 * p + 1, hp⟩).1
  rw [(rope_apply ω _ _ p hp).2, mul_div_cancel₀ _ hω, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Pi.single_eq_same, Pi.single_eq_of_ne (by simp [Fin.ext_iff])] at h1
  norm_num at h1

/-- The coordinates of a chunked vector in one row, chunk after chunk: coordinate `h` of the chunk
`c` has the number `n c + h`. -/
noncomputable def flat (m n : ℕ) : Chunked m n ≃L[ℝ] (Fin (m * n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun y c h => y (finProdFinEquiv (c, h))
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl
      left_inv := fun x => by ext c h; simp
      right_inv := fun y => by
        ext k
        change y (finProdFinEquiv (finProdFinEquiv.symm k)) = y k
        rw [Equiv.apply_symm_apply] }

lemma flat_apply {m n : ℕ} (x : Chunked m n) (c : Fin m) (h : Fin n) :
    flat m n x (finProdFinEquiv (c, h)) = x c h := by
  change x (finProdFinEquiv.symm (finProdFinEquiv (c, h))).1 _ = _
  rw [Equiv.symm_apply_apply]

/-- RoPE with adjacent pairs on the row of all `m n` coordinates of a chunked vector. -/
noncomputable def ropeChunk (m n : ℕ) (ω : ℕ → ℝ) : OnePar (Chunked m n) :=
  OnePar.exp ((flat m n).symm ∘L ropeGen (m * n) ω ∘L flat m n)

lemma flat_ropeChunk {m n : ℕ} (ω : ℕ → ℝ) (t : ℝ) (x : Chunked m n) :
    flat m n (ropeChunk m n ω t x) = rope (m * n) ω t (flat m n x) := by
  have h1 : ∀ t, HasDerivAt (fun t => (flat m n).symm (rope (m * n) ω t (flat m n x)))
      (((flat m n).symm ∘L ropeGen (m * n) ω ∘L flat m n)
        ((flat m n).symm (rope (m * n) ω t (flat m n x)))) t := fun t => by
    have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (ropeGen (m * n) ω) t).clm_apply
      (hasDerivAt_const t (flat m n x))
    have h3 := ((flat m n).symm : (Fin (m * n) → ℝ) →L[ℝ] Chunked m n).hasFDerivAt.comp_hasDerivAt
      t h2
    simpa [rope, Function.comp_def] using h3
  have h2 := eq_exp_apply h1 t
  simp only [OnePar.map_zero, one_apply_eq_self, ContinuousLinearEquiv.symm_apply_apply] at h2
  rw [ropeChunk, OnePar.exp_apply, ← h2, ContinuousLinearEquiv.apply_symm_apply]

/-- **Proposition 3.3**, last sentence, for the chunked alternating forms. Use RoPE with adjacent
pairs on the first slot, and let the pair `(2p, 2p + 1)` cross a chunk boundary: `2p + 1 = n c` is
the first coordinate of the chunk `c`. If this pair turns at a nonzero rate, the score is not
relative, whatever continuous position maps are used on the other two slots. -/
theorem rope_not_relative {m n : ℕ} {T₀ : Tri (Fin n → ℝ)} (hT : IsCrossForm T₀) (ω : ℕ → ℝ)
    {p c : ℕ} (hc : c < m) (hpc : 2 * p + 1 = n * c) (hω : ω p ≠ 0) (B C : OnePar (Chunked m n)) :
    ¬ IsRelative (chunkSum T₀ m) (ropeChunk m n ω) B C := by
  intro hr
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hpc
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hpc
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
  have hlt : 2 * p + 1 < m * n := by
    rw [hpc, mul_comm m]; exact Nat.mul_lt_mul_of_pos_left hc hn
  set c' : Fin m := ⟨b + 1, hc⟩ with hc'
  set d : Fin m := ⟨b, by omega⟩ with hd
  have hcd : c' ≠ d := by simp [hc', hd, Fin.ext_iff]
  have e1 : (⟨2 * p + 1, hlt⟩ : Fin (m * n)) = finProdFinEquiv (c', ⟨0, hn⟩) := by
    ext; simp [hc', hpc]
  have e2 : (⟨2 * p, by omega⟩ : Fin (m * n)) = finProdFinEquiv (d, ⟨n - 1, by omega⟩) := by
    ext
    simp only [hd, finProdFinEquiv_apply_val]
    rw [mul_add] at hpc
    omega
  set t : ℝ := Real.pi / 2 / ω p
  set x : Chunked m n := single d (Pi.single ⟨n - 1, by omega⟩ 1) with hx
  have h1 := (relative_preservesChunks hT _ B C hr t).1 c' d hcd (Pi.single ⟨n - 1, by omega⟩ 1)
  have h2 := (rope_apply ω t (flat m n x) p hlt).2
  rw [← flat_ropeChunk, e1, e2, flat_apply, flat_apply, flat_apply, h1, hx, single_same,
    single_ne hcd, mul_div_cancel₀ _ hω, Real.sin_pi_div_two] at h2
  simp at h2

/-- The case of the determinant: with at least two chunks, the pair of coordinates `2` and `3`
crosses the first chunk boundary. -/
theorem rope_not_relative_det {m : ℕ} (hm : 2 ≤ m) (ω : ℕ → ℝ) (hω : ω 1 ≠ 0)
    (B C : OnePar (Chunked m 3)) : ¬ IsRelative (detForm m) (ropeChunk m 3 ω) B C :=
  rope_not_relative isCrossForm_det3 ω (p := 1) (c := 1) hm rfl hω B C

/-- The case of `φ`: with at least two chunks, the pair of coordinates `6` and `7` crosses the first
chunk boundary. -/
theorem rope_not_relative_phi {m : ℕ} (hm : 2 ≤ m) (ω : ℕ → ℝ) (hω : ω 3 ≠ 0)
    (B C : OnePar (Chunked m 7)) : ¬ IsRelative (phiForm m) (ropeChunk m 7 ω) B C :=
  rope_not_relative isCrossForm_phi ω (p := 3) (c := 1) hm rfl hω B C

end Rope

end RotationsNotOrientation
