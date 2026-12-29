/-
"How many points can a rotation separate?", fact (F1) for `K = 𝕆`, second part: a rotation of a
Euclidean space of dimension `2 n` turns `n` orthogonal planes. The planes are found one after the
other from the eigenvectors of `A + A⁻¹`.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace RotationSeparation

open Module Finset InnerProductSpace

universe u

/-- A rotation of a space of dimension `2 n ≥ 2` turns a plane. -/
lemma exists_plane {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗᵢ[ℝ] E) {n : ℕ} (hn : finrank ℝ E = 2 * (n + 1))
    (hdet : LinearMap.det A.toLinearMap = 1) :
    ∃ (x y : E) (θ : ℝ), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ inner ℝ x y = 0 ∧
      A x = Real.cos θ • x + Real.sin θ • y ∧ A y = -Real.sin θ • x + Real.cos θ • y := by
  set f : E →ₗ[ℝ] E := A.toLinearMap with hf
  set T : E →ₗ[ℝ] E := f + A.symm.toLinearMap with hT
  have hTa : ∀ x, T x = A x + A.symm x := fun _ => rfl
  have hin : ∀ x z, inner ℝ (A.symm x) z = inner ℝ x (A z) := fun x z => by
    rw [← A.inner_map_map (A.symm x), A.apply_symm_apply]
  have hin' : ∀ x z, inner ℝ x (A.symm z) = inner ℝ (A x) z := fun x z => by
    rw [← A.inner_map_map x, A.apply_symm_apply]
  have hsym : T.IsSymmetric := fun x z => by
    rw [hTa, hTa, inner_add_left, inner_add_right, hin, hin']; ring
  set b := hsym.eigenvectorBasis hn with hb
  set c : Fin (2 * (n + 1)) → ℝ := fun i => inner ℝ (b i) (A (b i)) with hc
  have hnb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hii : ∀ i, inner ℝ (b i) (b i) = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hnb]; norm_num
  have hTb : ∀ i, A (b i) + A.symm (b i) = (2 * c i) • b i := fun i => by
    have h1 := hsym.apply_eigenvectorBasis hn i
    rw [← hb, hTa] at h1
    have h2 := congrArg (fun z => inner ℝ (b i) z) h1
    simp only [inner_add_right, hin'] at h2
    rw [real_inner_comm (b i) (A (b i)), inner_smul_right, hii, mul_one] at h2
    have h3 : 2 * c i = c i + c i := two_mul _
    rw [h1, h3]
    exact congrArg (fun r : ℝ => r • b i) h2.symm
  have hsq : ∀ i, A (A (b i)) = (2 * c i) • A (b i) - b i := fun i => by
    have := congrArg A (hTb i)
    rw [map_add, map_smul, A.apply_symm_apply] at this
    rw [← this, add_sub_cancel_right]
  have hw : ∀ i, ‖A (b i) - c i • b i‖ ^ 2 = 1 - c i ^ 2 := fun i => by
    rw [@norm_sub_sq_real, A.norm_map, hnb, inner_smul_right, real_inner_comm, norm_smul, hnb,
      mul_one, Real.norm_eq_abs, sq_abs]
    change 1 ^ 2 - 2 * (c i * c i) + c i ^ 2 = _
    ring
  by_cases hex : ∃ i, c i ^ 2 < 1
  · obtain ⟨i, hi⟩ := hex
    have hs : 0 < 1 - c i ^ 2 := by linarith
    have hs1 : -1 ≤ c i ∧ c i ≤ 1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hi.le)
    set s := √(1 - c i ^ 2) with hsd
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have hs2 : s ^ 2 = 1 - c i ^ 2 := Real.sq_sqrt hs.le
    refine ⟨b i, s⁻¹ • (A (b i) - c i • b i), Real.arccos (c i), hnb i, ?_, ?_, ?_, ?_⟩
    · have h1 := hw i
      rw [← hs2] at h1
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 h1, inv_mul_cancel₀ hs0]
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, hii, mul_one]
      change s⁻¹ * (c i - c i) = 0
      rw [sub_self, mul_zero]
    · rw [Real.cos_arccos hs1.1 hs1.2, Real.sin_arccos, ← hsd, smul_smul, mul_inv_cancel₀ hs0,
        one_smul, add_sub_cancel]
    · rw [Real.cos_arccos hs1.1 hs1.2, Real.sin_arccos, ← hsd, map_smul, map_sub, map_smul, hsq]
      have h1 : s⁻¹ * (c i ^ 2 - 1) = -s := by
        rw [show c i ^ 2 - 1 = -s ^ 2 by rw [hs2]; ring]; field_simp
      rw [← h1]; module
  · push Not at hex
    have hab : ∀ i, A (b i) = c i • b i := fun i => by
      have h1 := hw i
      have h2 : ‖A (b i) - c i • b i‖ ^ 2 = 0 :=
        le_antisymm (by rw [h1]; linarith [hex i]) (sq_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
    have hc1 : ∀ i, c i = 1 ∨ c i = -1 := fun i => by
      have h1 := hw i
      have h2 := sq_nonneg ‖A (b i) - c i • b i‖
      have h3 : (c i - 1) * (c i + 1) = 0 := by linarith [hex i]
      rcases mul_eq_zero.1 h3 with h | h
      · left; linarith
      · right; linarith
    -- two eigenvectors with the same eigenvalue
    by_cases hij : ∃ i j, i ≠ j ∧ c i = c j
    · obtain ⟨i, j, h1, h2⟩ := hij
      have h3 : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 h1
      rcases hc1 i with h4 | h4
      · refine ⟨b i, b j, 0, hnb i, hnb j, h3, ?_, ?_⟩
        · rw [hab, h4]; simp
        · rw [hab, ← h2, h4]; simp
      · refine ⟨b i, b j, Real.pi, hnb i, hnb j, h3, ?_, ?_⟩
        · rw [hab, h4]; simp
        · rw [hab, ← h2, h4]; simp
    · exfalso
      push Not at hij
      have hdc : LinearMap.det f = ∏ i, c i := by
        rw [← LinearMap.det_toMatrix b.toBasis, ← Matrix.det_diagonal]
        congr 1
        ext i j
        rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
        change b.toBasis.repr (A (b.toBasis j)) i = _
        rw [b.coe_toBasis, hab]
        change b.repr (c j • b j) i = _
        rw [map_smul, OrthonormalBasis.repr_self]
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      have h0 : (0 : Fin (2 * (n + 1))) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : (univ : Finset (Fin (2 * (n + 1)))) = {0, 1} := by
        refine (eq_univ_of_forall fun k => ?_).symm
        rw [mem_insert, mem_singleton]
        by_contra hk
        push Not at hk
        have e1 := hij 0 1 h0
        have e2 := hij k 0 hk.1
        have e3 := hij k 1 hk.2
        rcases hc1 0 with a | a <;> rcases hc1 1 with d | d <;> rcases hc1 k with e | e <;>
          rw [a, d] at e1 <;> rw [e, a] at e2 <;> rw [e, d] at e3 <;>
          first | exact e1 rfl | exact e2 rfl | exact e3 rfl
      rw [hdc, h1, prod_pair h0] at hdet
      have e1 := hij 0 1 h0
      rcases hc1 0 with a | a <;> rcases hc1 1 with d | d <;> rw [a, d] at hdet e1 <;>
        first | exact e1 rfl | norm_num at hdet

/-- **Planes of a rotation.** A rotation of a Euclidean space of dimension `2 n` has an orthonormal
basis `e_s`, `f_s` for which it turns the plane of `e_s` and `f_s` by an angle `θ_s`. -/
theorem exists_planes (n : ℕ) : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗᵢ[ℝ] E), finrank ℝ E = 2 * n →
    LinearMap.det A.toLinearMap = 1 → ∃ (e f : Fin n → E) (θ : Fin n → ℝ),
      Orthonormal ℝ (Sum.elim e f) ∧ ∀ s, A (e s) = Real.cos (θ s) • e s + Real.sin (θ s) • f s ∧
        A (f s) = -Real.sin (θ s) • e s + Real.cos (θ s) • f s := by
  induction n with
  | zero =>
    intro E _ _ _ A _ _
    refine ⟨fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, ⟨fun i => ?_, fun i => ?_⟩,
      fun s => s.elim0⟩ <;> rcases i with i | i <;> exact i.elim0
  | succ n ih =>
    intro E _ _ _ A hn hdet
    obtain ⟨x, y, t, hx, hy, hxy, hAx, hAy⟩ := exists_plane A hn hdet
    set W := (Submodule.span ℝ {x, y})ᗮ with hW
    have hmem : ∀ w, w ∈ W ↔ inner ℝ x w = 0 ∧ inner ℝ y w = 0 := fun w => by
      rw [hW, Submodule.mem_orthogonal]
      constructor
      · intro h
        exact ⟨h x (Submodule.subset_span (by simp)), h y (Submodule.subset_span (by simp))⟩
      · rintro ⟨h1, h2⟩ u hu
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]; ring
    have hcs := Real.cos_sq_add_sin_sq t
    have hAW : ∀ w ∈ W, A w ∈ W := fun w hw => by
      obtain ⟨h1, h2⟩ := (hmem w).1 hw
      have h3 : inner ℝ (A x) (A w) = 0 := by rw [A.inner_map_map, h1]
      have h4 : inner ℝ (A y) (A w) = 0 := by rw [A.inner_map_map, h2]
      rw [hAx, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h3
      rw [hAy, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h4
      refine (hmem _).2 ⟨?_, ?_⟩
      · linear_combination Real.cos t * h3 - Real.sin t * h4 - inner ℝ x (A w) * hcs
      · linear_combination Real.sin t * h3 + Real.cos t * h4 - inner ℝ y (A w) * hcs
    -- the restriction of `A` to the complement
    let g : W →ₗ[ℝ] W := A.toLinearMap.restrict hAW
    have hgn : ∀ w : W, ‖g w‖ = ‖w‖ := fun w => A.norm_map w.1
    let gi : W →ₗᵢ[ℝ] W := ⟨g, hgn⟩
    let G : W ≃ₗᵢ[ℝ] W := gi.toLinearIsometryEquiv rfl
    have hG : ∀ w : W, ((G w : W) : E) = A w.1 := fun w => rfl
    -- the space is the sum of the plane and the complement
    let p : ℂ →ₗ[ℝ] E := Complex.reLm.smulRight x + Complex.imLm.smulRight y
    have hp : ∀ z : ℂ, p z = z.re • x + z.im • y := fun z => rfl
    let ι : (ℂ × W) →ₗ[ℝ] E := p.coprod W.subtype
    have hι : ∀ z w, ι (z, w) = z.re • x + z.im • y + w.1 := fun z w => rfl
    have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
    have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
    have hιi : Function.Injective ι := by
      refine (injective_iff_map_eq_zero ι).2 ?_
      rintro ⟨z, w⟩ h
      rw [hι] at h
      obtain ⟨h1, h2⟩ := (hmem _).1 w.2
      have h3 := congrArg (fun v => inner ℝ x v) h
      have h4 := congrArg (fun v => inner ℝ y v) h
      simp only [inner_add_right, inner_smul_right, hxx, hyy, hxy, hyx, h1, h2, inner_zero_right,
        mul_one, mul_zero, add_zero, zero_add] at h3 h4
      rw [h3, h4, zero_smul, zero_smul, zero_add, zero_add] at h
      exact Prod.ext (Complex.ext h3 h4) (Subtype.ext h)
    have hfr : finrank ℝ W = 2 * n := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {x, y})
      have h2 : LinearIndependent ℝ ![x, y] := by
        refine LinearIndependent.pair_iff.2 fun a b h => ?_
        have h3 := congrArg (fun v => inner ℝ x v) h
        have h4 := congrArg (fun v => inner ℝ y v) h
        simp only [inner_add_right, inner_smul_right, hxx, hyy, hxy, hyx, inner_zero_right,
          mul_one, mul_zero, add_zero, zero_add] at h3 h4
        exact ⟨h3, h4⟩
      have h3 := finrank_span_eq_card h2
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Fintype.card_fin] at h3
      have h4 : ({x} ∪ {y} : Set E) = {x, y} := rfl
      rw [h4] at h3
      rw [h3, hn] at h1
      change 2 + finrank ℝ W = _ at h1
      omega
    have hdim : finrank ℝ (ℂ × W) = finrank ℝ E := by
      rw [finrank_prod, Complex.finrank_real_complex, hfr, hn]; ring
    let Φ : (ℂ × W) ≃ₗ[ℝ] E := ι.linearEquivOfInjective hιi hdim
    have hΦ : ∀ z w, Φ (z, w) = z.re • x + z.im • y + w.1 := fun z w => rfl
    set u : ℂ := ⟨Real.cos t, Real.sin t⟩ with hu
    have hconj : A.toLinearMap = Φ.toLinearMap ∘ₗ ((LinearMap.mul ℝ ℂ u).prodMap g) ∘ₗ
        Φ.symm.toLinearMap := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨⟨z, w⟩, rfl⟩ := Φ.surjective v
      change A (Φ (z, w)) = Φ (((LinearMap.mul ℝ ℂ u).prodMap g) (Φ.symm (Φ (z, w))))
      rw [Φ.symm_apply_apply]
      change _ = Φ (u * z, g w)
      rw [hΦ, hΦ, map_add, map_add, map_smul, map_smul, hAx, hAy, Complex.mul_re, Complex.mul_im]
      change _ = _ + A w.1
      rw [← hG]
      simp only [hu, hG]
      module
    have hdG : LinearMap.det G.toLinearMap = 1 := by
      have h1 : LinearMap.det (LinearMap.mul ℝ ℂ u) = 1 := by
        have := Algebra.norm_complex_apply u
        rw [Algebra.norm_apply] at this
        refine Eq.trans ?_ (this.trans ?_)
        · rfl
        · rw [Complex.normSq_apply]; simp only [hu]; linarith
      have h2 := congrArg LinearMap.det hconj
      rw [hdet, LinearMap.det_conj, LinearMap.det_prodMap, h1, one_mul]
        at h2
      exact h2.symm
    obtain ⟨e, f, θ, ⟨ho1, ho2⟩, hA⟩ := ih W G hfr hdG
    refine ⟨Fin.cons x fun s => (e s : E), Fin.cons y fun s => (f s : E), Fin.cons t θ,
      ⟨?_, ?_⟩, fun s => ?_⟩
    · rintro (s | s) <;> refine Fin.cases ?_ (fun s => ?_) s
      · exact hx
      · exact ho1 (Sum.inl s)
      · exact hy
      · exact ho1 (Sum.inr s)
    · have hx0 : ∀ w : W, inner ℝ x (w : E) = 0 := fun w => ((hmem _).1 w.2).1
      have hy0 : ∀ w : W, inner ℝ y (w : E) = 0 := fun w => ((hmem _).1 w.2).2
      have hx1 : ∀ w : W, inner ℝ (w : E) x = 0 := fun w => by rw [real_inner_comm, hx0]
      have hy1 : ∀ w : W, inner ℝ (w : E) y = 0 := fun w => by rw [real_inner_comm, hy0]
      rintro (s | s) (r | r) <;> refine Fin.cases ?_ (fun s => ?_) s <;>
        refine Fin.cases ?_ (fun r => ?_) r <;> intro h
      · exact absurd rfl h
      · exact hx0 _
      · exact hx1 _
      · exact ho2 (i := Sum.inl s) (j := Sum.inl r) fun h' => h (by
          rw [Sum.inl.inj h'])
      · exact hxy
      · exact hx0 _
      · exact hy1 _
      · exact ho2 (i := Sum.inl s) (j := Sum.inr r) Sum.inl_ne_inr
      · exact hyx
      · exact hy0 _
      · exact hx1 _
      · exact ho2 (i := Sum.inr s) (j := Sum.inl r) Sum.inr_ne_inl
      · exact absurd rfl h
      · exact hy0 _
      · exact hy1 _
      · exact ho2 (i := Sum.inr s) (j := Sum.inr r) fun h' => h (by
          rw [Sum.inr.inj h'])
    · refine Fin.cases ⟨hAx, hAy⟩ (fun s => ?_) s
      obtain ⟨h1, h2⟩ := hA s
      exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

end RotationSeparation
