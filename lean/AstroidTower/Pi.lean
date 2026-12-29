/-
"The Astroid Tower", Section 8: the number `π` is transcendental (Lindemann). The paper uses this in
Proposition 8.1 without proof.

The analytic part, the approximation of the exponentials of the roots of an integer polynomial, is
in Mathlib. Here is the arithmetic part. If `iπ` were algebraic, the product of the `1 + e^r` over
its conjugates `r` would be zero. Multiplied out it says that a positive integer plus the
exponentials of the non-zero sums of conjugates is zero. These sums are permuted by the Galois
group, so the approximations add up to a rational number with a bounded denominator, and a large
prime gives a contradiction.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Algebra.Order.Floor

namespace AstroidTower

open Polynomial Filter Topology
open scoped Real Nat

/-- An integer polynomial of degree at most `m` at `x`, times `Dᵐ`, is integral if `Dx` is. -/
lemma isIntegral_pow_mul_aeval {K : Type*} [Field K] {D : ℤ} {x : K}
    (hx : IsIntegral ℤ ((D : K) * x)) {g : ℤ[X]} {m : ℕ} (hg : g.natDegree ≤ m) :
    IsIntegral ℤ ((D : K) ^ m * aeval x g) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hg), Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have e : (D : K) ^ m * g.coeff j • x ^ j =
      ((g.coeff j * D ^ (m - j) : ℤ) : K) * ((D : K) * x) ^ j := by
    rw [zsmul_eq_mul, mul_pow, ← Nat.sub_add_cancel hj', pow_add, Nat.add_sub_cancel_right]
    push_cast; ring
  rw [e]
  exact (isIntegral_algebraMap (R := ℤ) (A := K) (x := g.coeff j * D ^ (m - j))).mul (hx.pow j)

/-- Let `s i` be non-zero algebraic numbers, given in a field `K` with an embedding `ψ` in `ℂ`, such
that the sum of the values `g(s i)` is rational for each integer polynomial `g`. Then the sum of the
`e^{s i}` is not a negative integer. -/
lemma sum_exp_ne {K : Type*} [Field K] [Algebra ℚ K] (ψ : K →ₐ[ℚ] ℂ) {ι : Type*} (N : Finset ι)
    (s : ι → K) (h0 : ∀ i ∈ N, s i ≠ 0) (halg : ∀ i ∈ N, IsAlgebraic ℤ (s i))
    (hsum : ∀ g : ℤ[X], ∃ q : ℚ, ∑ i ∈ N, aeval (s i) g = algebraMap ℚ K q) {k : ℕ} (hk : 0 < k) :
    (k : ℂ) + ∑ i ∈ N, Complex.exp (ψ (s i)) ≠ 0 := by
  classical
  intro hzero
  -- one integer polynomial with the roots `s i` and a constant term
  have hq : ∀ i : N, ∃ q : ℤ[X], q.coeff 0 ≠ 0 ∧ aeval (s i) q = 0 := fun i =>
    (halg i i.2).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero (h0 i i.2))
  choose q hq0 hqr using hq
  set f : ℤ[X] := ∏ i : N, q i with hf
  have hf0 : f.eval 0 ≠ 0 := by
    rw [hf, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [← coeff_zero_eq_eval_zero]; exact hq0 i
  have hfne : f ≠ 0 := fun h => hf0 (by rw [h, eval_zero])
  have hfr : ∀ i ∈ N, ψ (s i) ∈ f.aroots ℂ := by
    intro i hi
    rw [mem_aroots]
    refine ⟨hfne, ?_⟩
    have h1 : aeval (ψ (s i)) (q ⟨i, hi⟩) = 0 := by
      have := congrArg ψ (hqr ⟨i, hi⟩)
      rw [map_zero] at this
      rw [← this]
      exact aeval_algHom_apply (ψ.restrictScalars ℤ) (s i) _
    rw [hf, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : N)) h1
  -- a common denominator
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℤ, D ≠ 0 ∧ ∀ i ∈ N, IsIntegral ℤ ((D : K) * s i) := by
    have : ∀ i : N, ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ ((y : K) * s i) := fun i => by
      obtain ⟨y, hy, h⟩ := (halg i i.2).exists_integral_multiple
      exact ⟨y, hy, by rwa [zsmul_eq_mul] at h⟩
    choose y hy hy' using this
    refine ⟨∏ i : N, y i, Finset.prod_ne_zero_iff.2 fun i _ => hy i, fun i hi => ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : N))]
    push_cast
    rw [mul_assoc, mul_comm (∏ _ ∈ _, _) (s i), ← mul_assoc]
    refine (hy' ⟨i, hi⟩).mul ?_
    have := isIntegral_algebraMap (R := ℤ) (A := K) (x := ∏ j ∈ Finset.univ.erase ⟨i, hi⟩, y j)
    simpa using this
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set E : ℝ := |(D : ℝ)| ^ f.natDegree * |c| with hE
  have hE0 : 0 ≤ E := by positivity
  -- choose the prime
  have hlim : Tendsto (fun n : ℕ => (N.card * E : ℝ) * (E ^ n / n !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop E).const_mul (N.card * E : ℝ)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes
    (n₀ + 1 + (eval 0 f).natAbs + 1 + k + D.natAbs + 1)
  obtain ⟨n, hn, g, hg, hgr⟩ := hc p (by omega) hp
  set m := p * f.natDegree - 1 with hm
  -- the integer `M = Dᵐ ∑ g(s i)`
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (D : K) ^ m * ∑ i ∈ N, aeval (s i) g = (M : K) := by
    obtain ⟨r, hr⟩ := hsum g
    have h1 : IsIntegral ℤ ((D : K) ^ m * ∑ i ∈ N, aeval (s i) g) := by
      rw [Finset.mul_sum]
      exact IsIntegral.sum _ fun i hi => isIntegral_pow_mul_aeval (hD i hi) hg
    have h2 : (D : K) ^ m * ∑ i ∈ N, aeval (s i) g = algebraMap ℚ K ((D : ℚ) ^ m * r) := by
      rw [hr, map_mul, map_pow, map_intCast]
    rw [h2] at h1 ⊢
    have h3 : IsIntegral ℤ ((D : ℚ) ^ m * r) :=
      isIntegral_algebraMap_iff.1 h1
    obtain ⟨M, hM⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
    exact ⟨M, by rw [← hM]; simp⟩
  have hM' : (D : ℂ) ^ m * ∑ i ∈ N, aeval (ψ (s i)) g = (M : ℂ) := by
    have h1 := congrArg ψ hM
    rw [map_mul, map_pow, map_intCast, map_sum, map_intCast] at h1
    rw [← h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => aeval_algHom_apply (ψ.restrictScalars ℤ) (s i) g
  -- the integer `Dᵐ n k + p M` is small and not divisible by `p`
  have hint : ((D ^ m * n * k + p * M : ℤ) : ℂ) =
      -((D : ℂ) ^ m * ∑ i ∈ N, (n • Complex.exp (ψ (s i)) - p • aeval (ψ (s i)) g)) := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← hM']
    linear_combination (D : ℂ) ^ m * n * hzero
  have hD1 : (1 : ℝ) ≤ |(D : ℝ)| := by
    have := Int.one_le_abs hD0
    exact_mod_cast this
  have hbound : |((D ^ m * n * k + p * M : ℤ) : ℝ)| < 1 := by
    have h1 : ‖((D ^ m * n * k + p * M : ℤ) : ℂ)‖ = |((D ^ m * n * k + p * M : ℤ) : ℝ)| := by
      rw [Complex.norm_intCast]
    rw [← h1, hint, norm_neg, norm_mul, norm_pow, Complex.norm_intCast]
    have h2 : ‖∑ i ∈ N, (n • Complex.exp (ψ (s i)) - p • aeval (ψ (s i)) g)‖ ≤
        N.card * (|c| ^ p / (p - 1)!) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun i hi => (hgr (hfr i hi)).trans ?_
      have : c ^ p ≤ |c| ^ p := (le_abs_self _).trans (abs_pow c p).le
      gcongr
    have h3 : |(D : ℝ)| ^ m ≤ (|(D : ℝ)| ^ f.natDegree) ^ p := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hD1 (by rw [hm, mul_comm]; omega)
    have h4 : |(D : ℝ)| ^ m * (N.card * (|c| ^ p / (p - 1)!)) ≤
        (N.card * E : ℝ) * (E ^ (p - 1) / (p - 1)!) := by
      have h5 : (N.card * E : ℝ) * (E ^ (p - 1) / (p - 1)!) =
          (|(D : ℝ)| ^ f.natDegree) ^ p * (N.card * (|c| ^ p / (p - 1)!)) := by
        have h6 : E * E ^ (p - 1) = (|(D : ℝ)| ^ f.natDegree) ^ p * |c| ^ p := by
          rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hE, mul_pow]
        calc (N.card * E : ℝ) * (E ^ (p - 1) / (p - 1)!) =
            N.card * (E * E ^ (p - 1)) / (p - 1)! := by ring
          _ = _ := by rw [h6]; ring
      rw [h5]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    calc _ ≤ |(D : ℝ)| ^ m * (N.card * (|c| ^ p / (p - 1)!)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h4
      _ < 1 := hn₀ (p - 1) (by omega)
  have hz : D ^ m * n * k + p * M = 0 := by
    have : |D ^ m * n * k + p * M| < 1 := by exact_mod_cast hbound
    exact Int.abs_lt_one_iff.1 this
  have hdvd : (p : ℤ) ∣ D ^ m * n * k := ⟨-M, by linear_combination hz⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpi.dvd_or_dvd hdvd with h | h
  · rcases hpi.dvd_or_dvd h with h | h
    · have h1 := Int.natAbs_dvd_natAbs.2 (hpi.dvd_of_dvd_pow h)
      have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) h1
      rw [Int.natAbs_natCast] at h2; omega
    · exact hn h
  · have h1 := Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 h)
    omega

/-- **Lindemann's theorem**: `π` is transcendental over `ℚ`. -/
theorem transcendental_pi : Transcendental ℚ π := by
  classical
  intro hπ
  -- `iπ` is algebraic
  have hI : IsAlgebraic ℚ Complex.I :=
    ⟨X ^ 2 + 1, by
      intro h
      have := congrArg (eval 0) h
      simp at this, by simp⟩
  have hα : IsAlgebraic ℚ (π * Complex.I : ℂ) :=
    (hπ.algebraMap (A := ℂ)).mul hI
  set α : ℂ := π * Complex.I with hαd
  have hint : IsIntegral ℚ α := hα.isIntegral
  set F := minpoly ℚ α with hF
  have hirr : Irreducible F := minpoly.irreducible hint
  let K := F.SplittingField
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field (p := F) hirr.separable
  let ψ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  set R : Finset K := (F.rootSet K).toFinset with hR
  have himg : ψ '' F.rootSet K = F.rootSet ℂ := (SplittingField.splits F).image_rootSet ψ
  obtain ⟨a, haR, ha⟩ : ∃ a ∈ R, ψ a = α := by
    have : α ∈ F.rootSet ℂ := by
      rw [mem_rootSet]; exact ⟨hirr.ne_zero, minpoly.aeval ℚ α⟩
    rw [← himg] at this
    obtain ⟨a, ha, h⟩ := this
    exact ⟨a, by rw [hR, Set.mem_toFinset]; exact ha, h⟩
  let σ : Finset K → K := fun T => ∑ r ∈ T, r
  have hprod : ∑ T ∈ R.powerset, Complex.exp (ψ (σ T)) = 0 := by
    have h1 : ∏ r ∈ R, (1 + Complex.exp (ψ r)) = 0 :=
      Finset.prod_eq_zero haR (by rw [ha, hαd, Complex.exp_pi_mul_I]; ring)
    rw [Finset.prod_one_add] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun T _ => by rw [map_sum, Complex.exp_sum]
  set N := R.powerset.filter fun T => σ T ≠ 0 with hN
  set Z := R.powerset.filter fun T => ¬ σ T ≠ 0 with hZ
  have hsplit : (Z.card : ℂ) + ∑ T ∈ N, Complex.exp (ψ (σ T)) = 0 := by
    rw [← hprod, ← Finset.sum_filter_add_sum_filter_not R.powerset (fun T => σ T ≠ 0), add_comm]
    congr 1
    have : ∀ T ∈ Z, Complex.exp (ψ (σ T)) = 1 := fun T hT => by
      rw [not_not.1 (Finset.mem_filter.1 hT).2, map_zero, Complex.exp_zero]
    rw [Finset.sum_congr rfl this]; simp
  have hZ0 : 0 < Z.card := Finset.card_pos.2 ⟨∅, Finset.mem_filter.2
    ⟨Finset.empty_mem_powerset _, by simp [σ]⟩⟩
  refine sum_exp_ne ψ N σ (fun T hT => (Finset.mem_filter.1 hT).2) (fun T _ => ?_) (fun g => ?_)
    hZ0 hsplit
  · exact (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic _)
  · -- the sum is fixed by the Galois group
    have hfix : ∀ τ : K ≃ₐ[ℚ] K, τ (∑ T ∈ N, aeval (σ T) g) = ∑ T ∈ N, aeval (σ T) g := by
      intro τ
      have hroot : ∀ (τ : K ≃ₐ[ℚ] K), ∀ r ∈ R, τ r ∈ R := fun τ r hr => by
        rw [hR, Set.mem_toFinset, mem_rootSet] at hr ⊢
        refine ⟨hr.1, ?_⟩
        have := aeval_algHom_apply (τ : K →ₐ[ℚ] K) r F
        rw [AlgEquiv.coe_toAlgHom, hr.2] at this
        rw [this]; exact map_zero τ
      have hσ : ∀ (τ : K ≃ₐ[ℚ] K) (T : Finset K), σ (T.image τ) = τ (σ T) := fun τ T => by
        simp only [σ]
        rw [Finset.sum_image fun x _ y _ h => τ.injective h, map_sum]
      have hmem : ∀ (τ : K ≃ₐ[ℚ] K), ∀ T ∈ N, T.image τ ∈ N := fun τ T hT => by
        rw [hN, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        refine ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          exact hroot τ y (hT.1 hy)
        · rw [hσ]; exact fun h => hT.2 ((map_eq_zero_iff τ τ.injective).1 h)
      have h1 : ∀ T, τ (aeval (σ T) g) = aeval (σ (T.image τ)) g := fun T => by
        rw [hσ]
        exact (aeval_algHom_apply ((τ : K →ₐ[ℚ] K).restrictScalars ℤ) (σ T) g).symm
      rw [map_sum, Finset.sum_congr rfl fun T _ => h1 T]
      refine Finset.sum_bij' (fun T _ => T.image τ) (fun T _ => T.image τ.symm) (hmem τ)
        (hmem τ.symm) (fun T _ => ?_) (fun T _ => ?_) fun T _ => rfl
      · rw [Finset.image_image, show (τ.symm : K → K) ∘ τ = id by ext x; simp, Finset.image_id]
      · rw [Finset.image_image, show (τ : K → K) ∘ τ.symm = id by ext x; simp, Finset.image_id]
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 hfix)
    exact ⟨q, hq.symm⟩

end AstroidTower
