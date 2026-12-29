/-
"The Weight-Four Datum", Section 2.3: the bilinear forms on `𝔣₄` that are invariant under the
stabilizer of `E₀ = diag(1, 0, 0)` in `F₄`. They are the combinations of the root form and of
`T(X E₀, Y E₀)` (`stab_form`). In the language of the paper the stabilizer is `Spin(9)`, and `𝔣₄`
is the sum of two of its representations, of dimensions 36 and 16.
-/
import WeightFourDatum.Block

namespace WeightFourDatum

noncomputable section

open Albert

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Three automorphisms -/

/-- The conjugation by a diagonal sign matrix: it changes the sign of the two entries that are not
in place `i`. -/
def sgn (i : Fin 3) : F4 :=
  ⟨LinearEquiv.ofInvolutive
    { toFun := fun x => mk x.d fun j => if j = i then x.o j else -x.o j
      map_add' := fun x y => by
        ext1 j
        · rfl
        · by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun r x => by
        ext1 j
        · rfl
        · by_cases h : j = i <;> simp [h] }
    fun x => by
      ext1 j
      · rfl
      · by_cases h : j = i <;> simp [h], fun x y => by
    change mk _ _ = mk _ _ * mk _ _
    ext1 j
    · fin_cases i <;> fin_cases j <;> simp [mul_d]
    · fin_cases i <;> fin_cases j <;> simp [mul_o]
      all_goals abel⟩

lemma sgn_apply (i : Fin 3) (x : Albert) :
    (sgn i).1 x = mk x.d fun j => if j = i then x.o j else -x.o j := rfl

lemma sgn_E (i j : Fin 3) : (sgn i).1 (E j) = E j := by
  rw [sgn_apply]; ext1 k <;> simp

lemma sgn_off (i j : Fin 3) (u : Oct) :
    (sgn i).1 (off j u) = if i = j then off j u else -off j u := by
  rw [sgn_apply]
  fin_cases i <;> fin_cases j <;> ext1 k <;> fin_cases k <;> simp

lemma sgn_W9 {a : Albert} (ha : a ∈ W9) : (sgn 0).1 a = a := by
  obtain ⟨-, -, h1, h2⟩ := ha
  rw [sgn_apply]
  ext1 k
  · rfl
  · fin_cases k <;> simp [h1, h2]

/-- The cyclic permutation of the three places. -/
def rot : F4 :=
  ⟨{ toFun := fun x => mk (fun j => x.d (j + 1)) fun j => x.o (j + 1)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun x => mk (fun j => x.d (j + 2)) fun j => x.o (j + 2)
     left_inv := fun x => by ext1 j <;> simp [add_assoc]
     right_inv := fun x => by ext1 j <;> simp [add_assoc] }, fun x y => by
    change mk _ _ = mk _ _ * mk _ _
    ext1 j <;> fin_cases j <;> simp [mul_d, mul_o]⟩

lemma rot_E (i : Fin 3) : rot.1 (E (i + 1)) = E i := by
  change mk _ _ = _
  fin_cases i <;> ext1 k <;> fin_cases k <;> simp

/-! ### The invariant forms -/

/-- A bilinear form on a Euclidean space is given by an operator. -/
lemma exists_op {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ∃ A : Module.End ℝ W, ∀ u v, (inner ℝ (A u) v : ℝ) = b u v := by
  let e := stdOrthonormalBasis ℝ W
  refine ⟨∑ i, LinearMap.toSpanSingleton ℝ W (e i) ∘ₗ b.flip (e i), fun u v => ?_⟩
  conv_rhs => rw [← e.sum_repr v, map_sum]
  rw [LinearMap.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, real_inner_smul_left, map_smul,
    e.repr_apply_apply, smul_eq_mul, mul_comm]
  rfl

/-- The invariant bilinear forms on `𝔣₄` under the stabilizer of `E₀`: they are the combinations of
the root form and of `T(X E₀, Y E₀)`. Of the group only two sign changes are used, besides the
derivations that kill `E₀`. -/
theorem stab_form {S : f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ}
    (hS : ∀ Z X Y : f4, ev Z (E 0) = 0 → S ⁅Z, X⁆ Y + S X ⁅Z, Y⁆ = 0)
    (h0 : ∀ X Y, S (F4.onF (sgn 0) X) (F4.onF (sgn 0) Y) = S X Y)
    (h1 : ∀ X Y, S (F4.onF (sgn 1) X) (F4.onF (sgn 1) Y) = S X Y) :
    ∃ α β : ℝ, ∀ X Y, S X Y = α * inner ℝ X Y + β * inner ℝ (ev X (E 0)) (ev Y (E 0)) := by
  obtain ⟨k, hk⟩ := so9_form hS
  -- the two blocks are orthogonal
  have g1 : ∀ i, i ≠ 0 → ∀ u, F4.onF (sgn 0) (dd (E 0) (off i u)) = -dd (E 0) (off i u) :=
    fun i hi u => by rw [F4.onF_dd, sgn_E, sgn_off, ite_eq_right hi.symm, map_neg]
  have g2 : ∀ a ∈ W9, ∀ b ∈ W9, F4.onF (sgn 0) (dd a b) = dd a b :=
    fun a ha b hb => by rw [F4.onF_dd, sgn_W9 ha, sgn_W9 hb]
  have k1 : ∀ a ∈ W9, ∀ b ∈ W9, ∀ i, i ≠ 0 → ∀ u, S (dd a b) (dd (E 0) (off i u)) = 0 :=
    fun a ha b hb i hi u => by
      have h := h0 (dd a b) (dd (E 0) (off i u))
      rw [g1 i hi, g2 a ha b hb, map_neg] at h
      linarith
  have k2 : ∀ a ∈ W9, ∀ b ∈ W9, ∀ i, i ≠ 0 → ∀ u, S (dd (E 0) (off i u)) (dd a b) = 0 :=
    fun a ha b hb i hi u => by
      have h := h0 (dd (E 0) (off i u)) (dd a b)
      rw [g1 i hi, g2 a ha b hb, map_neg, LinearMap.neg_apply] at h
      linarith
  -- the places 1 and 2 are orthogonal
  have g3 : ∀ u, F4.onF (sgn 1) (dd (E 0) (off 1 u)) = dd (E 0) (off 1 u) := fun u => by
    rw [F4.onF_dd, sgn_E, sgn_off, ite_eq_left rfl]
  have g4 : ∀ u, F4.onF (sgn 1) (dd (E 0) (off 2 u)) = -dd (E 0) (off 2 u) := fun u => by
    rw [F4.onF_dd, sgn_E, sgn_off, ite_eq_right (by decide), map_neg]
  have k3 : ∀ u v, S (dd (E 0) (off 1 u)) (dd (E 0) (off 2 v)) = 0 := fun u v => by
    have h := h1 (dd (E 0) (off 1 u)) (dd (E 0) (off 2 v))
    rw [g3, g4, map_neg] at h
    linarith
  have k4 : ∀ u v, S (dd (E 0) (off 2 u)) (dd (E 0) (off 1 v)) = 0 := fun u v => by
    have h := h1 (dd (E 0) (off 2 u)) (dd (E 0) (off 1 v))
    rw [g3, g4, map_neg, LinearMap.neg_apply] at h
    linarith
  -- the places 1 and 2
  obtain ⟨A, hA⟩ := exists_op (S.compl₁₂ (dd (E 0) ∘ₗ off 1) (dd (E 0) ∘ₗ off 1))
  obtain ⟨A', hA'⟩ := exists_op (S.compl₁₂ (dd (E 0) ∘ₗ off 2) (dd (E 0) ∘ₗ off 2))
  replace hA : ∀ u v, (inner ℝ (A u) v : ℝ) = S (dd (E 0) (off 1 u)) (dd (E 0) (off 1 v)) := hA
  replace hA' : ∀ u v, (inner ℝ (A' u) v : ℝ) = S (dd (E 0) (off 2 u)) (dd (E 0) (off 2 v)) := hA'
  obtain ⟨r, hr, hr'⟩ := oct_scalar (A := A) (B := A') fun w u => by
    refine ext_inner_right ℝ fun v => ?_
    have h := hS (dd del9 (off 0 w)) (dd (E 0) (off 1 u)) (dd (E 0) (off 2 v))
      (dd_W9_E0 del9_mem (off_mem_W9 w))
    rw [lie_dd, lie_dd, dd_W9_E0 del9_mem (off_mem_W9 w), (dd_del9_off w u).1,
      (dd_del9_off w v).2, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, zero_add, zero_add,
      map_smul, map_neg, map_smul, map_smul, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, ← hA, ← hA'] at h
    have h' : (inner ℝ (star (w * A u)) v : ℝ) = inner ℝ (A u) (star (v * w)) := by
      rw [Oct.inner_cyc, real_inner_comm, Oct.inner_cyc]
    linarith
  -- the comparison
  have i1 : ∀ i j, i ≠ 0 → j ≠ 0 → ∀ u v,
      (inner ℝ (dd (E 0) (off i u)) (dd (E 0) (off j v)) : ℝ) = 8⁻¹ * inner ℝ (off i u) (off j v) ∧
      (inner ℝ (ev (dd (E 0) (off i u)) (E 0)) (ev (dd (E 0) (off j v)) (E 0)) : ℝ) =
        16⁻¹ * inner ℝ (off i u) (off j v) := fun i j hi hj u v => by
    have e1 : (inner ℝ (ev (dd (E 0) (off i u)) (E 0)) (off j v) : ℝ) =
        -(4⁻¹ * inner ℝ (off i u) (off j v)) := by
      rw [dd_E0_off i hi, inner_neg_left, real_inner_smul_left]
    constructor
    · rw [real_inner_comm, inner_dd, ← neg_eq_iff_eq_neg.2 (ev_skew _ (E 0) (off j v)), e1]
      ring
    · rw [dd_E0_off i hi, dd_E0_off j hj, inner_neg_neg, real_inner_smul_left,
        real_inner_smul_right]
      ring
  have i2 : ∀ a ∈ W9, ∀ b ∈ W9, ∀ i u, (inner ℝ (dd (E 0) (off i u)) (dd a b) : ℝ) = 0 :=
    fun a ha b hb i u => by
      rw [inner_dd, ← neg_eq_iff_eq_neg.2 (ev_skew _ (E 0) (off i u)), dd_W9_E0 ha hb,
        inner_zero_left]
      ring
  have i3 : ∀ u v, S (dd (E 0) (off 1 u)) (dd (E 0) (off 1 v)) = r * inner ℝ u v ∧
      S (dd (E 0) (off 2 u)) (dd (E 0) (off 2 v)) = r * inner ℝ u v := fun u v => by
    rw [← hA, ← hA', hr, hr', real_inner_smul_left]; exact ⟨rfl, rfl⟩
  let R : f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ := k • innerₗ f4 +
    (8 * r - 2 * k) • (innerₗ Albert).compl₁₂ (ev.flip (E 0)) (ev.flip (E 0))
  have hR : ∀ X Y, R X Y = k * inner ℝ X Y +
    (8 * r - 2 * k) * inner ℝ (ev X (E 0)) (ev Y (E 0)) := fun X Y => rfl
  suffices S = R from ⟨k, 8 * r - 2 * k, fun X Y => by rw [this, hR]⟩
  refine ext_block (fun a ha b hb => ext_block (fun c hc d hd => ?_) (fun u => ?_) fun u => ?_)
    (fun u => ext_block (fun c hc d hd => ?_) (fun v => ?_) fun v => ?_)
    fun u => ext_block (fun c hc d hd => ?_) (fun v => ?_) fun v => ?_
  · rw [hk a ha b hb c hc d hd, hR, dd_W9_E0 ha hb, inner_zero_left, mul_zero, add_zero]
  · rw [k1 a ha b hb 1 (by decide), hR, dd_W9_E0 ha hb, inner_zero_left, real_inner_comm,
      i2 a ha b hb]; ring
  · rw [k1 a ha b hb 2 (by decide), hR, dd_W9_E0 ha hb, inner_zero_left, real_inner_comm,
      i2 a ha b hb]; ring
  · rw [k2 c hc d hd 1 (by decide), hR, dd_W9_E0 hc hd, inner_zero_right, i2 c hc d hd]; ring
  · rw [(i3 u v).1, hR, (i1 1 1 (by decide) (by decide) u v).1,
      (i1 1 1 (by decide) (by decide) u v).2, inner_off_off, ite_eq_left rfl]; ring
  · rw [k3, hR, (i1 1 2 (by decide) (by decide) u v).1,
      (i1 1 2 (by decide) (by decide) u v).2, inner_off_off, ite_eq_right (by decide)]; ring
  · rw [k2 c hc d hd 2 (by decide), hR, dd_W9_E0 hc hd, inner_zero_right, i2 c hc d hd]; ring
  · rw [k4, hR, (i1 2 1 (by decide) (by decide) u v).1,
      (i1 2 1 (by decide) (by decide) u v).2, inner_off_off, ite_eq_right (by decide)]; ring
  · rw [(i3 u v).2, hR, (i1 2 2 (by decide) (by decide) u v).1,
      (i1 2 2 (by decide) (by decide) u v).2, inner_off_off, ite_eq_left rfl]; ring

end

end WeightFourDatum
