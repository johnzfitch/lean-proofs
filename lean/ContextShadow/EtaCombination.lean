/-
"Every Context Casts a Shadow", Proposition D.1 and Proposition 4.11: finite combinations of the
functions `η(24tτ)` are cusp forms.

`EtaCusp.lean` has the law of weight `1/2` for each `η(24tτ)`, with a multiplier that depends on
`t`. A sum of two such functions has a law of this kind only where the multipliers agree. The
quotient `η(24tτ)/η(24τ)` is multiplied by a character of `Γ₀(24t)`. Its values are roots of unity
of order `24`, because `η^24 = Δ` has a law without multiplier, so the kernel of the character has
finite index. On the intersection of the kernels all the functions have the multiplier of `η(24τ)`.

The paper says more: the combinations lie in `S_{1/2}(Γ₁(M))` for a suitable `M`. Neither the group
nor the multiplier is computed here.
-/
import ContextShadow.EtaCusp
import ContextShadow.Examples

namespace ContextShadow

open Complex hiding eta
open Set Filter Topology MatrixGroups ModularForm
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-- For `γ ∈ Γ₀(N)` the map `Nτ ↦ N(γτ)` is the action of a matrix in `SL(2,ℤ)`. -/
lemma exists_scaled {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    ∃ B : SL(2, ℤ), ∀ τ : ℂ, den B (N * τ) = den γ τ ∧ act B (N * τ) = N * act γ τ := by
  obtain ⟨c, hc⟩ : (N : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  refine ⟨⟨!![γ 0 0, N * γ 0 1; c, γ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [hc] at hdet; linarith⟩, fun τ => ?_⟩
  have hcC : (γ 1 0 : ℂ) = N * c := by exact_mod_cast hc
  simp only [act, den, hcC, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · ring
  · rw [mul_div_assoc']
    push_cast
    congr 1 <;> ring

/-- The multiplier of `η(Nτ)` is a root of unity of order `24`. -/
lemma eta_multiplier_pow {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (hN : 0 < N) {u : ℂ} (h : ∀ τ : ℂ, 0 < τ.im →
      eta (N * act γ τ) = u * den γ τ ^ ((1 / 2 : ℝ) : ℂ) * eta (N * τ)) : u ^ 24 = 1 := by
  obtain ⟨B, hB⟩ := exists_scaled hγ
  obtain ⟨h1, h2⟩ := hB I
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hz : 0 < ((N : ℂ) * I).im := by simpa using hN'
  have h3 := law_ext (slash_discriminant B) hz
  have h4 : ∀ τ : ℂ, 0 < τ.im → ext ModularForm.discriminant τ = eta τ ^ 24 := fun τ hτ => by
    rw [ext_apply _ hτ, ModularForm.discriminant]
  rw [h4 _ (act_im_pos B hz), h4 _ hz, h2, h1, h I (by simp), one_mul, mul_pow, mul_pow,
    ← cpow_nat_mul] at h3
  have hd : den γ I ≠ 0 := den_ne_zero γ (by simp)
  have he : eta (N * I) ^ 24 ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero hz)
  have h5 : ((24 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = (((12 : ℤ) : ℝ) : ℂ) := by push_cast; norm_num
  rw [h5] at h3
  have h6 : den γ I ^ ((((12 : ℤ) : ℝ) : ℂ)) ≠ 0 := by
    rw [cpow_ne_zero_iff]; exact .inl hd
  exact mul_right_cancel₀ (mul_ne_zero h6 he) (by linear_combination h3)

/-- A function that is multiplied by roots of unity of a fixed order under a subgroup of finite
index is invariant under a smaller subgroup of finite index. -/
lemma exists_invariant_subgroup {K : Subgroup SL(2, ℤ)} [K.FiniteIndex] {h : ℂ → ℂ}
    (h0 : h I ≠ 0) {n : ℕ} (hn : 0 < n)
    (hK : ∀ γ ∈ K, ∃ u : ℂ, u ^ n = 1 ∧ ∀ τ : ℂ, 0 < τ.im → h (act γ τ) = u * h τ) :
    ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ Γ ≤ K ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → h (act γ τ) = h τ := by
  have hI : 0 < I.im := by simp
  have hχ : ∀ γ ∈ K, (h (act γ I) / h I) ^ n = 1 ∧
      ∀ τ : ℂ, 0 < τ.im → h (act γ τ) = h (act γ I) / h I * h τ := fun γ hγ => by
    obtain ⟨u, hu, h1⟩ := hK γ hγ
    have h2 : h (act γ I) / h I = u := by rw [h1 I hI, mul_div_cancel_right₀ _ h0]
    rw [h2]
    exact ⟨hu, h1⟩
  let χ : K →* ℂ :=
    { toFun := fun γ => h (act γ I) / h I
      map_one' := by simp [act, den, h0]
      map_mul' := fun A B => by
        rw [Subgroup.coe_mul, act_mul _ _ hI, (hχ A A.2).2 _ (act_im_pos _ hI), mul_div_assoc] }
  have hfin : Finite χ.toHomUnits.range := by
    have : NeZero n := ⟨hn.ne'⟩
    refine Finite.of_injective (β := rootsOfUnity n ℂ) (fun u => ⟨u, ?_⟩) fun u v huv => ?_
    · obtain ⟨γ, hγ⟩ := u.2
      rw [mem_rootsOfUnity, ← hγ]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact (hχ γ γ.2).1)
    · exact Subtype.ext (congrArg (fun w : rootsOfUnity n ℂ => (w : ℂˣ)) huv)
  refine ⟨χ.toHomUnits.ker.map K.subtype, ⟨?_⟩, Subgroup.map_subtype_le _, ?_⟩
  · rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨γ, hγ, rfl⟩ τ hτ
    have h1 : χ γ = 1 := by
      have h2 : χ.toHomUnits γ = 1 := hγ
      simpa using congrArg (fun u : ℂˣ => (u : ℂ)) h2
    have h3 := (hχ γ γ.2).2 τ hτ
    change h (act γ τ) = χ γ * h τ at h3
    rw [h1, one_mul] at h3
    exact h3

/-- **Finite combinations of the `η(24tτ)` are cusp forms of weight `1/2`** for some subgroup of
finite index of `SL(2,ℤ)`, with a multiplier of modulus one. These are the functions that
approximate every profile in Proposition D.1. The paper says that they lie in `S_{1/2}(Γ₁(M))`; that
the subgroup can be taken as `Γ₁(M)`, and what the multiplier is, is not proved. -/
theorem eta_combination_isCuspForm (S : Finset ℕ) (hS : ∀ t ∈ S, t ≠ 0) (c : ℕ → ℂ) :
    ∃ (Γ : Subgroup SL(2, ℤ)) (ν : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
      IsCuspForm (1 / 2) ν Γ (fun τ => ∑ t ∈ S, c t * eta (24 * t * τ)) := by
  classical
  -- the subgroup for one `t`
  have key : ∀ t ∈ S, ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      eta (24 * t * act γ τ) / eta (24 * act γ τ) = eta (24 * t * τ) / eta (24 * τ) := by
    intro t ht
    have ht0 : 0 < 24 * t := by have := hS t ht; omega
    have : NeZero (24 * t) := ⟨ht0.ne'⟩
    have hpos : ∀ N : ℕ, 0 < N → ∀ τ : ℂ, 0 < τ.im → eta (N * τ) ≠ 0 := fun N hN τ hτ => by
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      exact ModularForm.eta_ne_zero (by simpa using mul_pos hN' hτ)
    obtain ⟨Γ, h1, -, h2⟩ := exists_invariant_subgroup (K := CongruenceSubgroup.Gamma0 (24 * t))
      (h := fun τ => eta ((24 * t : ℕ) * τ) / eta ((24 : ℕ) * τ))
      (div_ne_zero (hpos _ ht0 I (by simp)) (hpos 24 (by norm_num) I (by simp)))
      (n := 24) (by norm_num) fun γ hγ => by
        have hγ' : γ ∈ CongruenceSubgroup.Gamma0 24 := by
          rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
          exact dvd_trans (by exact_mod_cast Dvd.intro t rfl) hγ
        obtain ⟨u, hu, e1⟩ := eta_mul_law hγ ht0
        obtain ⟨v, hv, e2⟩ := eta_mul_law hγ' (by norm_num)
        have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; exact zero_ne_one hv
        refine ⟨u / v, by rw [div_pow, eta_multiplier_pow hγ ht0 e1,
          eta_multiplier_pow hγ' (by norm_num) e2, div_one], fun τ hτ => ?_⟩
        have hd : den γ τ ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
          rw [cpow_ne_zero_iff]; exact .inl (den_ne_zero γ hτ.ne')
        have := hpos 24 (by norm_num) τ hτ
        rw [e1 τ hτ, e2 τ hτ]
        field_simp
    refine ⟨Γ, h1, fun γ hγ τ hτ => ?_⟩
    have := h2 γ hγ τ hτ
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
  choose! G hG1 hG2 using key
  obtain ⟨ν, hν⟩ := eta_isCuspForm (N := 24) (by norm_num)
  have hcusp : ∀ t ∈ S, ∃ μ : SL(2, ℤ) → ℂ, IsCuspForm (1 / 2) μ
      (CongruenceSubgroup.Gamma0 (24 * t)) (fun τ => eta (24 * t * τ)) := fun t ht => by
    simpa using eta_isCuspForm (N := 24 * t) (by have := hS t ht; omega)
  -- the sum tends to zero at every cusp
  have hzero : ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
      ‖atCusp (1 / 2) (fun τ => ∑ t ∈ S, c t * eta (24 * t * τ)) A τ‖ ≤ ε := by
    intro A ε hε
    set C : ℝ := ∑ t ∈ S, ‖c t‖ with hC
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1 : ∀ t ∈ S, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
        ‖atCusp (1 / 2) (fun τ => eta (24 * t * τ)) A τ‖ ≤ ε / (C + 1) := fun t ht => by
      obtain ⟨μ, hμ⟩ := hcusp t ht
      exact hμ.zero A _ (by positivity)
    choose! Y hY using h1
    refine ⟨∑ t ∈ S, |Y t|, fun τ hτ => ?_⟩
    have h2 : atCusp (1 / 2) (fun τ => ∑ t ∈ S, c t * eta (24 * t * τ)) A τ =
        ∑ t ∈ S, c t * atCusp (1 / 2) (fun τ => eta (24 * t * τ)) A τ := by
      simp only [atCusp]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h2]
    calc ‖∑ t ∈ S, c t * atCusp (1 / 2) (fun τ => eta (24 * t * τ)) A τ‖
        ≤ ∑ t ∈ S, ‖c t‖ * (ε / (C + 1)) := norm_sum_le_of_le _ fun t ht => by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left (hY t ht τ ?_) (norm_nonneg _)
          exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun t => |Y t|)
            (fun _ _ => abs_nonneg _) ht).trans hτ)
      _ = C * (ε / (C + 1)) := by rw [← Finset.sum_mul]
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  refine ⟨CongruenceSubgroup.Gamma0 24 ⊓ ⨅ t ∈ S, G t, ν, ?_,
    ⟨?_, fun γ hγ => hν.norm_mult γ hγ.1, fun γ hγ τ hτ => ?_, fun A => ?_⟩, hzero⟩
  · have := Subgroup.finiteIndex_iInf' (s := S) G hG1
    infer_instance
  · intro τ hτ
    refine DifferentiableWithinAt.fun_sum fun t ht => ?_
    obtain ⟨μ, hμ⟩ := hcusp t ht
    exact (hμ.holo τ hτ).const_mul _
  · have h1 : ∀ σ : ℂ, 0 < σ.im → eta (24 * σ) ≠ 0 := fun σ hσ =>
      ModularForm.eta_ne_zero (by simpa using hσ)
    have h2 := hν.law γ hγ.1 τ hτ
    simp only [Nat.cast_ofNat] at h2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h3 : γ ∈ G t := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hγ.2 t) ht
    have h4 := hG2 t ht γ h3 τ hτ
    rw [div_eq_div_iff (h1 _ (act_im_pos γ hτ)) (h1 τ hτ), h2] at h4
    refine mul_right_cancel₀ (h1 τ hτ) ?_
    linear_combination c t * h4
  · obtain ⟨Y, hY⟩ := hzero A 1 one_pos
    exact ⟨1, Y, hY⟩

/-- The shadow `η(24τ) - c η(48τ)` of `axis_cancellation_of_sign_change` is a cusp form. -/
theorem eta_sub_isCuspForm (c : ℂ) : ∃ (Γ : Subgroup SL(2, ℤ)) (ν : SL(2, ℤ) → ℂ),
    Γ.FiniteIndex ∧ IsCuspForm (1 / 2) ν Γ (fun τ => eta (24 * τ) - c * eta (48 * τ)) := by
  obtain ⟨Γ, ν, h1, h2⟩ := eta_combination_isCuspForm {1, 2} (by simp)
    fun t => if t = 1 then 1 else -c
  refine ⟨Γ, ν, h1, ?_⟩
  convert h2 using 2 with τ
  rw [Finset.sum_pair (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num), one_mul,
    sub_eq_add_neg, neg_mul]
  congr 4
  · push_cast; ring
  · push_cast; ring

end ContextShadow
