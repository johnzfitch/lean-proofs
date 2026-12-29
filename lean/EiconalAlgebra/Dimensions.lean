/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 10.10 (The four dimensions): if `ρ = 0` and
`n ≥ 3` then `n` is `5`, `8`, `14` or `26`; and the last sentence of Remark 10.3: for `n = 2` the
algebra `J` is `k × k × k` over an algebraically closed field. No classification is used.

The argument is Hurwitz's, through Clifford modules, as in the paper. Over an algebraically closed
field let `w` be an idempotent vector, `N = dim V_{-1}(w) = (n+1)/3` and `h = dim V_½(w) = 2N - 2`.
For an orthogonal basis of `V_{-1}(w)`, suitably scaled, the multiplications by its elements act on
`V_½(w)` as `N` involutions that anticommute. From `2m` anticommuting involutions one gets `m`
commuting ones, each of which splits the space into halves, so `2^m` divides the dimension of the
space. For `m = ⌊N/2⌋` this leaves `N = 2, 3, 5, 9`.
-/
import EiconalAlgebra.Dichotomy
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra
open TensorProduct

universe u v w

/-- If `2m` involutions of a finite-dimensional space anticommute in pairs, then `2^m` divides the
dimension. -/
theorem two_pow_dvd_finrank {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] (m : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      (T : ℕ → Module.End K M), (∀ i < 2 * m, T i * T i = 1) →
      (∀ i < 2 * m, ∀ j < 2 * m, i ≠ j → T i * T j = -(T j * T i)) → 2 ^ m ∣ finrank K M := by
  induction m with
  | zero => intro M _ _ _ T _ _; simp
  | succ m ih =>
    intro M _ _ _ T h1 h2
    obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by norm_num)
    let A := T (2 * m)
    let A' := T (2 * m + 1)
    have hA : A * A = 1 := h1 _ (by omega)
    have hA' : A' * A' = 1 := h1 _ (by omega)
    have hAA : A' * A = -(A * A') := h2 _ (by omega) _ (by omega) (by omega)
    -- the involution `G = i A A'`
    let G := I • (A * A')
    have hAG : A * G = -(G * A) := by
      simp only [G, mul_smul_comm, smul_mul_assoc]
      rw [mul_assoc A A' A, hAA, mul_neg, smul_neg, neg_neg]
    have hG : G * G = 1 := by
      have e : A * A' * (A * A') = -1 := by
        rw [mul_assoc, ← mul_assoc A', hAA, neg_mul, mul_neg, mul_assoc A A' A', hA', mul_one, hA]
      simp only [G, mul_smul_comm, smul_mul_assoc]
      rw [e, smul_smul, ← sq, hI, neg_one_smul, neg_neg]
    have hT : ∀ j < 2 * m, T j * G = G * T j := by
      intro j hj
      have e1 : T j * A = -(A * T j) := h2 _ (by omega) _ (by omega) (by omega)
      have e2 : T j * A' = -(A' * T j) := h2 _ (by omega) _ (by omega) (by omega)
      simp only [G, mul_smul_comm, smul_mul_assoc]
      rw [← mul_assoc, e1, neg_mul, mul_assoc, e2, mul_neg, neg_neg, mul_assoc]
    let P : Submodule K M := LinearMap.ker (G - 1)
    let Q : Submodule K M := LinearMap.ker (G + 1)
    have hP : ∀ x, x ∈ P ↔ G x = x := fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have hQ : ∀ x, x ∈ Q ↔ G x = -x := fun x => by
      rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg]
    have hGG : ∀ x, G (G x) = x := fun x => LinearMap.congr_fun hG x
    have hc : IsCompl P Q := by
      refine ⟨?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
      · rw [Submodule.disjoint_def]
        intro x h3 h4
        rw [hP] at h3
        rw [hQ, h3] at h4
        have h5 : (2 : K) • x = 0 := by
          rw [two_smul]; nth_rewrite 1 [h4]; exact neg_add_cancel x
        exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
      · have e : x = (2⁻¹ : K) • (x + G x) + (2⁻¹ : K) • (x - G x) := by module
        rw [e]
        refine Submodule.add_mem_sup ?_ ?_
        · rw [hP, map_smul, map_add, hGG, add_comm]
        · rw [hQ, map_smul, map_sub, hGG]; module
    have hAA' : ∀ x, A (A x) = x := fun x => LinearMap.congr_fun hA x
    have hAGx : ∀ x, G (A x) = -A (G x) := fun x => by
      have := LinearMap.congr_fun hAG x
      simp only [Module.End.mul_apply, LinearMap.neg_apply] at this
      rw [this, neg_neg]
    let τ : M ≃ₗ[K] M := LinearEquiv.ofInvolutive A hAA'
    have hPQ : finrank K P = finrank K Q := by
      refine le_antisymm ?_ ?_
      · rw [← LinearEquiv.finrank_map_eq τ P]
        refine Submodule.finrank_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [hQ]
        change G (A x) = -A x
        rw [hAGx, (hP x).1 hx]
      · rw [← LinearEquiv.finrank_map_eq τ Q]
        refine Submodule.finrank_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [hP]
        change G (A x) = A x
        rw [hAGx, (hQ x).1 hx, map_neg, neg_neg]
    have hTP : ∀ j < 2 * m, ∀ x ∈ P, T j x ∈ P := fun j hj x hx => by
      have := LinearMap.congr_fun (hT j hj) x
      simp only [Module.End.mul_apply] at this
      rw [hP, ← this, (hP x).1 hx]
    have h3 : 2 ^ m ∣ finrank K P := by
      refine ih P (fun j => if h : j < 2 * m then (T j).restrict (hTP j h) else 1) ?_ ?_
      · intro i hi
        rw [dite_eq_left hi]
        ext x
        exact LinearMap.congr_fun (h1 i (by omega)) (x : M)
      · intro i hi j hj hij
        rw [dite_eq_left hi, dite_eq_left hj]
        ext x
        exact LinearMap.congr_fun (h2 i (by omega) j (by omega) hij) (x : M)
    have h4 := Submodule.finrank_add_eq_of_isCompl hc
    rw [← hPQ] at h4
    rw [← h4, pow_succ, ← mul_two]
    exact Nat.mul_dvd_mul_right h3 2

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V] {E : EiconalAlgebra k V}

omit [FiniteDimensional k V] in
/-- The last formula of (36): `y⋆(y'⋆x) + y'⋆(y⋆x) = ¼ B(y,y') x` for `x` in `V_½(w)` and `y, y'` in
`V_{-1}(w)`. -/
lemma IsIdem.clifford {w x y y' : V} (hw : IsIdem E w) (hx : x ∈ half E w) (hy : y ∈ neg E w)
    (hy' : y' ∈ neg E w) :
    E.mul y (E.mul y' x) + E.mul y' (E.mul y x) = (4⁻¹ * E.B y y') • x := by
  have h := E.polarized x y y'
  rw [hw.neg_mul_neg hy hy', map_neg, map_smul, E.comm x w, mem_half.1 hx, form_half_neg hx hy,
    E.symm y' x, form_half_neg hx hy', E.comm x y] at h
  linear_combination (norm := module) h

/-- The dimensions over an algebraically closed field. -/
lemma dimensions_of_isAlgClosed [IsAlgClosed k] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
    (hn : 3 ≤ finrank k V) : finrank k V ∈ ({5, 8, 14, 26} : Finset ℕ) := by
  obtain ⟨w, hw⟩ := exists_isIdem_of_pos hB (by omega : 0 < finrank k V)
  have hN := hw.finrank_neg_rho hB h0
  have hh := hw.finrank_half_rho hB h0
  -- an orthogonal basis of `V_{-1}(w)`
  let β : LinearMap.BilinForm k (neg E w) := E.B.restrict (neg E w)
  have hs : LinearMap.IsSymm β := ⟨fun x y => E.symm _ _⟩
  have hβ : β.Nondegenerate := by
    have key : ∀ x, (∀ y, β x y = 0) → x = 0 := fun x h =>
      Subtype.ext (hw.neg_nondeg hB x.2 fun y hy => h ⟨y, hy⟩)
    exact ⟨key, fun y h => key y fun x => by rw [← h x]; exact E.symm _ _⟩
  have : Invertible (2 : k) := invertibleOfNonzero two_ne
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have hb0 : ∀ i, β (b i) (b i) ≠ 0 := fun i h =>
    LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hb hβ i h
  have hc : ∀ i, ∃ c : k, c ^ 2 = 8 / β (b i) (b i) := fun i =>
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose c hc using hc
  let y : ℕ → V := fun i => if h : i < finrank k (neg E w) then c ⟨i, h⟩ • (b ⟨i, h⟩ : V) else 0
  have hy : ∀ i, y i ∈ neg E w := fun i => by
    by_cases h : i < finrank k (neg E w)
    · simp only [y, dite_eq_left h]; exact Submodule.smul_mem _ _ (b _).2
    · simp only [y, dite_eq_right h]; exact Submodule.zero_mem _
  have hyy : ∀ i < finrank k (neg E w), E.B (y i) (y i) = 8 := fun i h => by
    simp only [y, dite_eq_left h, map_smul, LinearMap.smul_apply, smul_eq_mul]
    change c ⟨i, h⟩ * (c ⟨i, h⟩ * β (b ⟨i, h⟩) (b ⟨i, h⟩)) = 8
    rw [← mul_assoc, ← sq, hc, div_mul_cancel₀ _ (hb0 _)]
  have hyy' : ∀ i < finrank k (neg E w), ∀ j < finrank k (neg E w), i ≠ j →
      E.B (y i) (y j) = 0 := fun i hi j hj hij => by
    simp only [y, dite_eq_left hi, dite_eq_left hj, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h : β (b ⟨i, hi⟩) (b ⟨j, hj⟩) = 0 := hb fun h => hij (congrArg Fin.val h)
    change c ⟨j, hj⟩ * (c ⟨i, hi⟩ * β (b ⟨i, hi⟩) (b ⟨j, hj⟩)) = 0
    rw [h, mul_zero, mul_zero]
  have hm : ∀ i, ∀ x ∈ half E w, E.L (y i) x ∈ half E w := fun i x hx => by
    rw [L, E.comm]; exact hw.half_mul_neg hx (hy i)
  have hdvd : 2 ^ (finrank k (neg E w) / 2) ∣ finrank k (half E w) := by
    refine two_pow_dvd_finrank _ (half E w) (fun i => (E.L (y i)).restrict (hm i)) ?_ ?_
    · intro i hi
      ext x
      have h := hw.clifford x.2 (hy i) (hy i)
      rw [hyy i (by omega)] at h
      change E.mul (y i) (E.mul (y i) x) = x
      linear_combination (norm := module) (2⁻¹ : k) • h
    · intro i hi j hj hij
      ext x
      have h := hw.clifford x.2 (hy i) (hy j)
      rw [hyy' i (by omega) j (by omega) hij] at h
      change E.mul (y i) (E.mul (y j) x) = -E.mul (y j) (E.mul (y i) x)
      linear_combination (norm := module) h
  generalize finrank k (neg E w) = N at hN hdvd
  generalize finrank k (half E w) = h at hh hdvd
  generalize finrank k V = n at hN hh hn
  have hN9 : N < 10 := by
    by_contra hN'
    have h5 : 5 ≤ N / 2 := by omega
    have key : ∀ m ≥ 5, 4 * m < 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; omega
    have h6 := key _ h5
    have h7 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hN2 : 2 ≤ N := by omega
  have hhN : h = 2 * N - 2 := by omega
  have hnN : n = 3 * N - 1 := by omega
  subst hhN hnN
  clear hN hh hn hyy hyy'
  interval_cases N <;> simp_all

/-- Theorem 10.10 (The four dimensions): if `ρ = 0` and `n ≥ 3` then `n` is `5`, `8`, `14` or
`26`. By `four_rows_occur` the four values occur. No classification is used. -/
theorem dimensions (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V) :
    finrank k V ∈ ({5, 8, 14, 26} : Finset ℕ) := by
  have h := dimensions_of_isAlgClosed (baseChange_nondegenerate (AlgebraicClosure k) hB)
    (baseChange_rho_eq_zero (AlgebraicClosure k) hB h0) (by rw [finrank_baseChange]; exact hn)
  rwa [finrank_baseChange] at h

/-! ### `n = 2` -/

/-- For `n = 2`, a frame `a, b, c` gives the isomorphism
`(x, y, z) ↦ ⅓x(e + a) + ⅓y(e + b) + ⅓z(e + c)` of `k × k × k` with `J`. -/
noncomputable def Frame.cube (f : Frame E) (hn : finrank k V = 2) :
    JordanEquiv k (k × k × k) E.J :=
  let F : (k × k × k) →ₗ[k] E.J :=
    { toFun := fun x => ⟨3⁻¹ * (x.1 + x.2.1 + x.2.2),
        (3⁻¹ : k) • (x.1 • f.a + x.2.1 • f.b + x.2.2 • f.c)⟩
      map_add' := fun x y => by
        ext
        · simp only [Prod.fst_add, Prod.snd_add, J.add_re]; ring
        · simp only [Prod.fst_add, Prod.snd_add, J.add_im]; module
      map_smul' := fun r x => by
        ext
        · simp only [Prod.smul_fst, Prod.smul_snd, J.smul_re, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [Prod.smul_fst, Prod.smul_snd, J.smul_im, smul_eq_mul, RingHom.id_apply]
          module }
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y, z⟩ h
    have h1 : 3⁻¹ * (x + y + z) = 0 := congrArg J.re h
    have h2 : (3⁻¹ : k) • (x • f.a + y • f.b + z • f.c) = 0 := congrArg J.im h
    have h3 := congrArg (E.B f.a) h2
    have h4 := congrArg (E.B f.b) h2
    simp only [f.c_eq, map_smul, map_add, map_sub, map_neg, f.ha.form, f.hb.form, f.form_ab,
      E.symm f.b f.a, smul_eq_mul, map_zero] at h3 h4
    have hx : x = 0 := by linear_combination h1 + (1 / 3 : k) * h3
    have hy : y = 0 := by linear_combination h1 + (1 / 3 : k) * h4
    have hz : z = 0 := by linear_combination 3 * h1 - hx - hy
    rw [hx, hy, hz]; rfl
  have hd : finrank k (k × k × k) = finrank k E.J := by
    rw [J.finrank_eq, hn]; simp
  { LinearEquiv.ofInjectiveOfFinrankEq F hF hd with
    map_mul' := fun x y => by
      change F (x * y) = F x * F y
      have hca : E.B f.c f.a = -3 := f.rot.rot.form_ab
      have hbc : E.B f.b f.c = -3 := f.rot.form_ab
      have mca : E.mul f.c f.a = f.b := f.rot.rot.mul_ab
      have mbc : E.mul f.b f.c = f.a := f.rot.mul_ab
      ext
      · simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul, J.mul_re,
          map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, f.ha.form, f.hb.form,
          f.hc.form, f.form_ab, E.symm f.b f.a, hca, E.symm f.a f.c, hbc, E.symm f.c f.b,
          smul_eq_mul]
        ring
      · simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul, J.mul_im,
          map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, f.ha.2, f.hb.2,
          f.hc.2, f.mul_ab, E.comm f.b f.a, mca, E.comm f.a f.c, mbc, E.comm f.c f.b]
        rw [f.c_eq]
        module }

/-- Remark 10.3, last sentence: for `n = 2` the vector `ρ` is zero, but over an algebraically closed
extension `K` of `k` the algebra `K ⊗ J` is isomorphic to `K × K × K`, so it is not simple. -/
theorem dimension_two (hB : E.B.Nondegenerate) (hn : finrank k V = 2) (K : Type w) [Field K]
    [Algebra k K] [IsAlgClosed K] :
    E.rho hB = 0 ∧ Nonempty (JordanEquiv K (K ⊗[k] E.J) (K × K × K)) ∧
      ¬ IsSimpleRing (K ⊗[k] E.J) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h0 := rho_eq_zero_of_two hB hn
  have hnK : finrank K (K ⊗[k] V) = 2 := by rw [finrank_baseChange, hn]
  obtain ⟨f⟩ := exists_frame (baseChange_nondegenerate K hB) (baseChange_rho_eq_zero K hB h0)
    (by omega)
  have e : JordanEquiv K (K ⊗[k] E.J) (K × K × K) := (baseChangeIso E K).trans (f.cube hnK).symm
  exact ⟨h0, ⟨e⟩, fun hs => not_isSimpleRing_prod (IsSimpleRing.of_ringEquiv e.toRingEquiv hs)⟩

/-- If `n ≥ 3` and `J` is simple then `n` is `5`, `8`, `14` or `26`. -/
theorem dimensions_of_isSimpleRing (hB : E.B.Nondegenerate) (hn : 3 ≤ finrank k V)
    (hs : IsSimpleRing E.J) : finrank k V ∈ ({5, 8, 14, 26} : Finset ℕ) :=
  dimensions hB ((tracevector_exclusive hB hn).1.1 hs) hn

end EiconalAlgebra
