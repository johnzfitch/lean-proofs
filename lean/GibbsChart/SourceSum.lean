/-
"Softmax Beyond the Simplex", Proposition 7.14: the source of the Gibbs Monge-Ampère equation on a
direct sum `J = ⨁ K_a` of simple algebras.

The carrier is the `ℓ²`-sum of the `K_a`, and the frame is the union of frames of the factors. The
index type `Σ a, ι a` of that frame carries an arbitrary linear order, which is used only to list
the pairs of indices. Every carrier is isomorphic to such a sum (`SimpleDecomp.iso`), every frame of
the sum is a union of frames of the factors (`Frame.exists_sum`), and an isomorphism does not change
the source (`source_mapIso`). So the results hold for every carrier.
-/
import GibbsChart.Ideals
import GibbsChart.MongeAmpere

namespace GibbsChart

open scoped InnerProductSpace Topology
open Finset Module Filter

/-- A product over ordered pairs of distinct indices, for a symmetric function. -/
lemma prod_pair_sq {ι : Type*} [Fintype ι] [LinearOrder ι] {f : ι → ι → ℝ}
    (hf : ∀ i j, f i j = f j i) :
    (∏ p : Pair ι, f p.1.1 p.1.2) ^ 2 = ∏ i, ∏ j, if j = i then 1 else f i j := by
  have h := sum_ne_eq_sum_pair (M := Additive ℝ) fun i j => Additive.ofMul (f i j)
  have h1 : ∏ i, ∏ j with j ≠ i, f i j = ∏ p : Pair ι, f p.1.1 p.1.2 * f p.1.2 p.1.1 := h
  simp only [fun p : Pair ι => hf p.1.2 p.1.1, prod_mul_distrib] at h1
  rw [pow_two, ← h1]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_filter]
  exact prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

/-- An isomorphism does not change the source. -/
theorem source_mapIso {J K ι : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordan J] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [EuclideanJordan K]
    [Fintype ι] [LinearOrder ι] (F : Frame J ι) (φ : JIso J K) (w : ι → ℝ) :
    source (F.mapIso φ) w = source F w :=
  prod_congr rfl fun p _ => by rw [(F.blkMapIso φ p.1.1 p.1.2).finrank_eq]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {K : κ → Type*}
  [∀ a, NormedAddCommGroup (K a)] [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)]
  {ι : κ → Type*} [∀ a, Fintype (ι a)]

/-- Every frame of a direct sum is a union of frames of the summands. -/
theorem Frame.exists_sum {ι' : Type*} [Fintype ι'] (G : Frame (PiLp 2 K) ι') :
    ∃ (t : ι' → κ) (F : ∀ a, Frame (K a) {i // t i = a}),
      ∀ i, G.c i = single (t i) ((F (t i)).c ⟨i, rfl⟩) := by
  choose t c hc hG using fun i => pi_isPrim.1 (G.prim i)
  let c' : ∀ a, {i // t i = a} → K a := fun a i => G.c i a
  have h1 : ∀ i : ι', G.c i = single (t i) (c' (t i) ⟨i, rfl⟩) := fun i => by
    change _ = single (t i) (G.c i (t i))
    rw [hG, single_same]
  refine ⟨t, fun a => ⟨c' a, ?_, ?_, ?_⟩, h1⟩
  · rintro ⟨i, rfl⟩
    change IsPrim (G.c i (t i))
    rw [hG, single_same]
    exact hc i
  · intro i j h
    exact congrArg (fun x : PiLp 2 K => x a) (G.orth i j fun h' => h (Subtype.ext h'))
  · have h2 : ∑ i, G.c i a = e := by
      rw [← Finset.sum_apply, ← WithLp.ofLp_sum, G.sum_eq]; rfl
    have h3 : ∑ i with t i = a, G.c i a = ∑ i, G.c i a := sum_filter_of_ne fun i _ h => by
      by_contra hi
      rw [hG, single_ne (Ne.symm hi)] at h
      exact h rfl
    rw [← h2, ← h3]
    exact (sum_subtype (univ.filter fun i => t i = a) (by simp) fun i => G.c i a).symm

/-- The block of two indices of the same factor is the block of the factor. -/
noncomputable def sumBlkEquiv (F : ∀ a, Frame (K a) (ι a)) (a : κ) (i j : ι a) :
    (Frame.sum F).blk ⟨a, i⟩ ⟨a, j⟩ ≃ₗ[ℝ] (F a).blk i j where
  toFun v := ⟨(v : PiLp 2 K) a, by
    obtain ⟨h1, h2⟩ := Frame.mem_blk.1 v.2
    have e1 := congrArg (fun x : PiLp 2 K => x a) h1
    have e2 := congrArg (fun x : PiLp 2 K => x a) h2
    simp only [Frame.sum_c, pi_mul_apply, single_same, PiLp.smul_apply] at e1 e2
    exact Frame.mem_blk.2 ⟨e1, e2⟩⟩
  map_add' v w := rfl
  map_smul' t v := rfl
  invFun v := ⟨single a (v : K a), by
    obtain ⟨h1, h2⟩ := Frame.mem_blk.1 v.2
    refine Frame.mem_blk.2 ⟨?_, ?_⟩
    · rw [Frame.sum_c, single_mul_single, h1]
      ext b; rcases eq_or_ne b a with rfl | h
      · simp
      · simp [single_ne h]
    · rw [Frame.sum_c, single_mul_single, h2]
      ext b; rcases eq_or_ne b a with rfl | h
      · simp
      · simp [single_ne h]⟩
  left_inv v := by
    refine Subtype.ext ?_
    ext b; rcases eq_or_ne b a with rfl | h
    · simp
    · have h1 := congrArg (fun x : PiLp 2 K => x b) (Frame.mem_blk.1 v.2).1
      simp only [Frame.sum_c, pi_mul_apply, single_ne h, PiLp.smul_apply, map_zero,
        LinearMap.zero_apply] at h1
      have h2 := (smul_eq_zero.1 h1.symm).resolve_left (by norm_num)
      simp [single_ne h, h2]
  right_inv v := Subtype.ext (by simp)

/-- The blocks that join two different factors vanish. -/
lemma sum_blk_ne (F : ∀ a, Frame (K a) (ι a)) {a b : κ} (h : a ≠ b) (i : ι a) (j : ι b) :
    (Frame.sum F).blk ⟨a, i⟩ ⟨b, j⟩ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨h1, h2⟩ := Frame.mem_blk.1 hv
  rw [Submodule.mem_bot]
  have key : ∀ (a : κ) (i : ι a), (Frame.sum F).c ⟨a, i⟩ ∘ⱼ v = (1 / 2 : ℝ) • v → ∀ d, d ≠ a →
      v d = 0 := fun a i h1 d hd => by
    have h3 := congrArg (fun x : PiLp 2 K => x d) h1
    simp only [Frame.sum_c, pi_mul_apply, single_ne hd, PiLp.smul_apply, map_zero,
      LinearMap.zero_apply] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (by norm_num)
  ext d
  rcases eq_or_ne d a with rfl | hd
  · exact key b j h2 d h
  · exact key a i h1 d hd

variable [∀ a, FiniteDimensional ℝ (K a)] [∀ a, TraceForm (K a)] [∀ a, LinearOrder (ι a)]
  [LinearOrder (Σ a, ι a)]

/-- Proposition 7.14, the factorization: with `w_{a,i} = α_a v_{a,i}`,
`Src_J(w) = ∏_a α_a^{f_a} Src_{K_a}(v_a)`, where `f_a = dim K_a - r_a`. -/
theorem source_factor (F : ∀ a, Frame (K a) (ι a)) {α : κ → ℝ} {v : ∀ a, ι a → ℝ}
    (hα : ∀ a, 0 < α a) (hv : ∀ a i, 0 < v a i) :
    source (Frame.sum F) (fun x => α x.1 * v x.1 x.2) =
      ∏ a, α a ^ (finrank ℝ (K a) - rank (K a)) * source (F a) (v a) := by
  have hw : ∀ x : Σ a, ι a, 0 < α x.1 * v x.1 x.2 := fun x => mul_pos (hα _) (hv _ _)
  have hpos : 0 ≤ ∏ a, α a ^ (finrank ℝ (K a) - rank (K a)) * source (F a) (v a) :=
    (prod_pos fun a _ => mul_pos (pow_pos (hα a) _) (source_pos (F a) (hv a))).le
  refine (sq_eq_sq₀ (source_pos _ hw).le hpos).1 ?_
  have h1 : ∀ a, α a ^ (finrank ℝ (K a) - rank (K a)) * source (F a) (v a) =
      ∏ p : Pair (ι a), Lm (α a * v a p.1.1) (α a * v a p.1.2) ^
        finrank ℝ ((F a).blk p.1.1 p.1.2) := fun a => by
    rw [← (F a).sum_finrank, ← prod_pow_eq_pow_sum, source, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by rw [Lm_mul (hα a) (hv a _) (hv a _), mul_pow]
  simp only [h1]
  rw [← prod_pow, source, prod_pair_sq (f := fun x y : Σ a, ι a =>
    Lm (α x.1 * v x.1 x.2) (α y.1 * v y.1 y.2) ^ finrank ℝ ((Frame.sum F).blk x y))
    fun x y => by rw [Lm_comm, Frame.blk_comm], Fintype.prod_sigma]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_pair_sq (f := fun i j : ι a =>
    Lm (α a * v a i) (α a * v a j) ^ finrank ℝ ((F a).blk i j))
    fun i j => by rw [Lm_comm, Frame.blk_comm]]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_sigma, prod_eq_single a]
  · refine prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by simpa using h')),
        (sumBlkEquiv F a i j).finrank_eq]
  · intro b _ hb
    refine prod_eq_one fun j _ => ?_
    rw [sum_blk_ne F hb.symm, finrank_bot, pow_zero, ite_self]
  · simp

/-- The number `F = ∑ f_a = dim J - r`. -/
noncomputable def frameDim (K : κ → Type*) [∀ a, NormedAddCommGroup (K a)]
    [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)]
    [∀ a, FiniteDimensional ℝ (K a)] : ℕ := ∑ a, (finrank ℝ (K a) - rank (K a))

/-- The supremum `∏_{f_a > 0} (f_a / (F r_a))^{f_a}` of Proposition 7.14. -/
noncomputable def sourceSup (K : κ → Type*) [∀ a, NormedAddCommGroup (K a)]
    [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)]
    [∀ a, FiniteDimensional ℝ (K a)] : ℝ :=
  ∏ a with 0 < finrank ℝ (K a) - rank (K a),
    (((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) / (frameDim K * rank (K a))) ^
      (finrank ℝ (K a) - rank (K a))

lemma prod_pow_le_exp {κ : Type*} (s : Finset κ) {t : κ → ℝ} (n : κ → ℕ) (ht : ∀ k ∈ s, 0 < t k) :
    ∏ k ∈ s, t k ^ n k ≤ Real.exp (∑ k ∈ s, (n k : ℝ) * (t k - 1)) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k hk => (pow_pos (ht k hk) (n k)).le) fun k hk => ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (ht k hk).le (by linarith [Real.add_one_le_exp (t k - 1)]) _

omit [∀ a, TraceForm (K a)] [∀ a, LinearOrder (ι a)] [LinearOrder (Σ a, ι a)]
  [∀ a, Fintype (ι a)] [DecidableEq κ] in
lemma sourceSup_eq : sourceSup K = ∏ a, (((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) /
    frameDim K / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)) := by
  rw [sourceSup, prod_filter]
  refine prod_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [div_div]
  · rw [Nat.eq_zero_of_not_pos h, pow_zero]

section
variable (hK : ∀ a, IsSimple (K a)) (F : ∀ a, Frame (K a) (ι a)) {w : (Σ a, ι a) → ℝ}
  (hw : ∀ x, 0 < w x) (h1 : ∑ x, w x = 1)
include hK hw

omit [LinearOrder (Σ a, ι a)] [DecidableEq κ] [Fintype κ] in
omit [(a : κ) → LinearOrder (ι a)] in
lemma mass_pos (F : ∀ a, Frame (K a) (ι a)) (a : κ) : 0 < ∑ i, w ⟨a, i⟩ := by
  have := (hK a).1
  have := (F a).nonempty
  exact sum_pos (fun i _ => hw _) univ_nonempty

/-- The first estimate: the source is at most `∏ (α_a / r_a)^{f_a}`, with equality only if the
weights are constant in every factor with `f_a > 0`. -/
lemma source_sum_le :
    source (Frame.sum F) w ≤ ∏ a, ((∑ i, w ⟨a, i⟩) / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)) ∧
      (source (Frame.sum F) w =
        ∏ a, ((∑ i, w ⟨a, i⟩) / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)) →
        ∀ a, 0 < finrank ℝ (K a) - rank (K a) → ∀ i, w ⟨a, i⟩ = (∑ i, w ⟨a, i⟩) / rank (K a)) := by
  set α : κ → ℝ := fun a => ∑ i, w ⟨a, i⟩ with hα
  have hαp : ∀ a, 0 < α a := mass_pos hK hw F
  set v : ∀ a, ι a → ℝ := fun a i => w ⟨a, i⟩ / α a with hv
  have hvp : ∀ a i, 0 < v a i := fun a i => div_pos (hw _) (hαp a)
  have hv1 : ∀ a, ∑ i, v a i = 1 := fun a => by
    simp only [hv]; rw [← sum_div, div_self (hαp a).ne']
  have hwv : w = fun x => α x.1 * v x.1 x.2 := funext fun x => by
    simp only [hv]; rw [mul_div_cancel₀ _ (hαp x.1).ne']
  have h2 : source (Frame.sum F) w =
      ∏ a, α a ^ (finrank ℝ (K a) - rank (K a)) * source (F a) (v a) := by
    rw [← source_factor F hαp hvp, ← hwv]
  have h3 : ∀ a, α a ^ (finrank ℝ (K a) - rank (K a)) * source (F a) (v a) ≤
      (α a / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)) := fun a => by
    rw [div_eq_mul_one_div, mul_pow]
    exact mul_le_mul_of_nonneg_left (source_simple (hK a) (F a) (hvp a) (hv1 a)).1
      (pow_pos (hαp a) _).le
  have hpos : ∀ a, 0 < α a ^ (finrank ℝ (K a) - rank (K a)) * source (F a) (v a) := fun a =>
    mul_pos (pow_pos (hαp a) _) (source_pos (F a) (hvp a))
  rw [h2]
  refine ⟨Finset.prod_le_prod₀ (fun a _ => (hpos a).le) fun a _ => h3 a, fun h4 a _ i => ?_⟩
  have h5 : α a ^ (finrank ℝ (K a) - rank (K a)) * source (F a) (v a) =
      (α a / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)) := by
    by_contra hne
    exact (prod_lt_prod₀ (fun a _ => hpos a) (fun a _ => h3 a)
      ⟨a, mem_univ a, lt_of_le_of_ne (h3 a) hne⟩).ne h4
  rw [div_eq_mul_one_div, mul_pow] at h5
  have h6 := (source_simple (hK a) (F a) (hvp a) (hv1 a)).2.1
    (mul_left_cancel₀ (pow_pos (hαp a) _).ne' h5) i
  simp only [hv] at h6
  rw [div_eq_iff (hαp a).ne'] at h6
  rw [h6]; ring

include h1

/-- The second estimate: with the masses `α_a`, the source is at most the supremum times
`exp (-F ∑_{f_a = 0} α_a)`. -/
lemma source_sum_le_exp (hN : 0 < frameDim K) :
    source (Frame.sum F) w ≤ sourceSup K *
      Real.exp (-(frameDim K * ∑ a with ¬ 0 < finrank ℝ (K a) - rank (K a), ∑ i, w ⟨a, i⟩)) ∧
      (source (Frame.sum F) w = sourceSup K → ∀ a, 0 < finrank ℝ (K a) - rank (K a) →
        ∀ i, w ⟨a, i⟩ = ((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) / (frameDim K * rank (K a))) := by
  set α : κ → ℝ := fun a => ∑ i, w ⟨a, i⟩ with hα
  have hαp : ∀ a, 0 < α a := mass_pos hK hw F
  have hα1 : ∑ a, α a = 1 := by rw [← h1, Fintype.sum_sigma]
  set f : κ → ℕ := fun a => finrank ℝ (K a) - rank (K a) with hf
  have hN' : (0 : ℝ) < frameDim K := by exact_mod_cast hN
  have hr : ∀ a, (0 : ℝ) < rank (K a) := fun a => by
    have := (hK a).1; exact_mod_cast rank_pos
  set s := univ.filter fun a => 0 < f a with hs
  have hfs : ∀ a ∈ s, (0 : ℝ) < f a := fun a ha => by exact_mod_cast (mem_filter.1 ha).2
  have h2 : ∏ a, (α a / rank (K a)) ^ f a =
      sourceSup K * ∏ a ∈ s, (α a * frameDim K / f a) ^ f a := by
    rw [sourceSup, ← prod_mul_distrib, ← prod_filter_mul_prod_filter_not univ fun a => 0 < f a,
      prod_eq_one (s := univ.filter fun a => ¬ 0 < f a) fun a ha => by
        rw [Nat.eq_zero_of_not_pos (mem_filter.1 ha).2, pow_zero], mul_one]
    refine prod_congr rfl fun a ha => ?_
    have h3 := (hfs a ha).ne'
    have h4 := (hr a).ne'
    rw [← mul_pow]; congr 1
    change _ = (f a : ℝ) / _ * _
    field_simp
  have htp : ∀ a ∈ s, 0 < α a * frameDim K / f a := fun a ha =>
    div_pos (mul_pos (hαp a) hN') (hfs a ha)
  have hsum : ∑ a ∈ s, (f a : ℝ) * (α a * frameDim K / f a - 1) =
      -(frameDim K * ∑ a with ¬ 0 < f a, α a) := by
    have h3 : ∀ a ∈ s, (f a : ℝ) * (α a * frameDim K / f a - 1) = frameDim K * α a - f a :=
      fun a ha => by have := (hfs a ha).ne'; field_simp
    have h4 : ∑ a ∈ s, (f a : ℝ) = frameDim K := by
      rw [frameDim, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ fun a => 0 < f a,
        sum_eq_zero (s := univ.filter fun a => ¬ 0 < f a) fun a ha => ?_, add_zero]
      exact_mod_cast Nat.eq_zero_of_not_pos (mem_filter.1 ha).2
    have h5 := sum_filter_add_sum_filter_not univ (fun a => 0 < f a) α
    rw [hα1] at h5
    rw [sum_congr rfl h3, sum_sub_distrib, ← mul_sum, h4]
    linear_combination (frameDim K : ℝ) * h5
  have hS : 0 < sourceSup K := prod_pos fun a ha =>
    pow_pos (div_pos (hfs a ha) (mul_pos hN' (hr a))) _
  have h3 := source_sum_le hK F hw
  have hneg : ∑ a ∈ s, (f a : ℝ) * (α a * frameDim K / f a - 1) ≤ 0 := by
    rw [hsum, neg_nonpos]
    exact mul_nonneg hN'.le (sum_nonneg fun a _ => (hαp a).le)
  constructor
  · refine h3.1.trans ?_
    change ∏ a, (α a / rank (K a)) ^ f a ≤ _
    rw [h2, ← hsum]
    exact mul_le_mul_of_nonneg_left (prod_pow_le_exp s f htp) hS.le
  · intro h4 a ha i
    have h5 := prod_pow_le_one s f htp hneg
    have h6 : sourceSup K * ∏ a ∈ s, (α a * frameDim K / f a) ^ f a ≤ sourceSup K :=
      mul_le_of_le_one_right hS.le h5.1
    have h7 : sourceSup K * ∏ a ∈ s, (α a * frameDim K / f a) ^ f a = sourceSup K :=
      le_antisymm h6 (by rw [← h2]; exact h4 ▸ h3.1)
    have h8 := h5.2 (mul_left_cancel₀ hS.ne' (h7.trans (mul_one _).symm)) a
      (mem_filter.2 ⟨mem_univ a, ha⟩) ha.ne'
    have h9 := h3.2 (h4.trans (h7.symm.trans h2.symm)) a ha i
    rw [h9]
    change α a / _ = (f a : ℝ) / _
    have hfa : (f a : ℝ) ≠ 0 := (hfs a (mem_filter.2 ⟨mem_univ a, ha⟩)).ne'
    rw [div_eq_iff hfa, one_mul] at h8
    rw [← h8]
    have := hN'.ne'; have := (hr a).ne'
    field_simp

end

omit [∀ a, TraceForm (K a)] [∀ a, LinearOrder (ι a)] [LinearOrder (Σ a, ι a)]
  [∀ a, Fintype (ι a)] [DecidableEq κ] in
lemma frameDim_eq_zero_iff : frameDim K = 0 ↔ ∀ a, finrank ℝ (K a) - rank (K a) = 0 := by
  simp [frameDim, sum_eq_zero_iff]

/-- The barycenters of the factors, with arbitrary masses. -/
lemma source_sum_barycenters (hK : ∀ a, IsSimple (K a)) (F : ∀ a, Frame (K a) (ι a)) {α : κ → ℝ}
    (hα : ∀ a, 0 < α a) : source (Frame.sum F) (fun x => α x.1 * (1 / rank (K x.1))) =
      ∏ a, (α a / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)) := by
  have hr : ∀ a, (0 : ℝ) < rank (K a) := fun a => by
    have := (hK a).1; exact_mod_cast rank_pos
  rw [source_factor F (v := fun a _ => 1 / rank (K a)) hα fun a _ => one_div_pos.2 (hr a)]
  exact prod_congr rfl fun a _ => by
    rw [source_barycenter, ← mul_pow, div_eq_mul_one_div (α a)]

omit [DecidableEq κ] in
lemma sum_sigma_fst (ι : κ → Type*) [∀ a, Fintype (ι a)] (g : κ → ℝ) :
    ∑ x : Σ a, ι a, g x.1 = ∑ a, (Fintype.card (ι a) : ℝ) * g a := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun a _ => by
    change ∑ _y : ι a, g a = _
    rw [sum_const, card_univ, nsmul_eq_mul]

/-- Proposition 7.14: the supremum of the source over the positive weights of sum one is
`∏_{f_a > 0} (f_a / (F r_a))^{f_a}`. -/
theorem source_sup [Nonempty κ] (hK : ∀ a, IsSimple (K a)) (F : ∀ a, Frame (K a) (ι a)) :
    IsLUB {s | ∃ w : (Σ a, ι a) → ℝ, (∀ x, 0 < w x) ∧ ∑ x, w x = 1 ∧
      s = source (Frame.sum F) w} (sourceSup K) := by
  have hr : ∀ a, (0 : ℝ) < rank (K a) := fun a => by
    have := (hK a).1; exact_mod_cast rank_pos
  constructor
  · rintro _ ⟨w, hw, h1, rfl⟩
    rcases Nat.eq_zero_or_pos (frameDim K) with hN | hN
    · have h2 := (source_sum_le hK F hw).1
      rw [frameDim_eq_zero_iff] at hN
      rw [sourceSup_eq]
      simp only [hN, pow_zero] at h2 ⊢
      exact h2
    · refine (source_sum_le_exp hK F hw h1 hN).1.trans ?_
      have hS : 0 ≤ sourceSup K := prod_nonneg fun a _ => by positivity
      refine mul_le_of_le_one_right hS (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun a _ => sum_nonneg fun i _ => (hw _).le)
  · intro M hM
    have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    rcases Nat.eq_zero_or_pos (frameDim K) with hN | hN
    · -- constant source
      have h2 := hM ⟨fun x => (1 / Fintype.card κ) * (1 / rank (K x.1)),
        fun x => mul_pos (one_div_pos.2 hc) (one_div_pos.2 (hr _)), ?_, rfl⟩
      · rw [source_sum_barycenters hK F fun _ => one_div_pos.2 hc] at h2
        rw [sourceSup_eq]
        rw [frameDim_eq_zero_iff] at hN
        simp only [hN, pow_zero] at h2 ⊢
        exact h2
      · refine (sum_sigma_fst ι fun a => 1 / Fintype.card κ * (1 / rank (K a))).trans ?_
        rw [sum_congr rfl fun a _ => show (Fintype.card (ι a) : ℝ) *
          (1 / Fintype.card κ * (1 / rank (K a))) = 1 / Fintype.card κ by
            have := (hr a).ne'; rw [card_eq_rank (F a)]; field_simp, sum_const, card_univ,
          nsmul_eq_mul]
        field_simp
    · have hN' : (0 : ℝ) < frameDim K := by exact_mod_cast hN
      let α : ℝ → κ → ℝ := fun ε a =>
        (1 - ε) * (((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) / frameDim K) + ε / Fintype.card κ
      have hα : ∀ ε, 0 < ε → ε < 1 → ∀ a, 0 < α ε a := fun ε h0 h1 a => by
        have : 0 ≤ (1 - ε) * (((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) / frameDim K) :=
          mul_nonneg (by linarith) (by positivity)
        have : 0 < ε / Fintype.card κ := div_pos h0 hc
        simp only [α]; linarith
      have hα1 : ∀ ε, ∑ a, α ε a = 1 := fun ε => by
        simp only [α, sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        rw [← Nat.cast_sum, show ∑ a, (finrank ℝ (K a) - rank (K a)) = frameDim K from rfl,
          div_self hN'.ne']
        field_simp; ring
      have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∏ a, (α ε a / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)) ≤ M := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
        rw [← source_sum_barycenters hK F (hα ε hε.1 hε.2)]
        refine hM ⟨_, fun x => mul_pos (hα ε hε.1 hε.2 _) (one_div_pos.2 (hr _)), ?_, rfl⟩
        refine (sum_sigma_fst ι fun a => α ε a * (1 / rank (K a))).trans ?_
        refine (sum_congr rfl fun a _ => ?_).trans (hα1 ε)
        have := (hr a).ne'
        rw [card_eq_rank (F a)]; field_simp
      have hlim : Tendsto (fun ε => ∏ a, (α ε a / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)))
          (𝓝[>] (0 : ℝ)) (𝓝 (sourceSup K)) := by
        have h2 : ContinuousAt (fun ε => ∏ a, (α ε a / rank (K a)) ^
            (finrank ℝ (K a) - rank (K a))) 0 := by
          simp only [α]; fun_prop
        have h3 := h2.tendsto
        have h4 : ∏ a, (α 0 a / rank (K a)) ^ (finrank ℝ (K a) - rank (K a)) = sourceSup K := by
          rw [sourceSup_eq]; simp only [α]; simp
        rw [h4] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim hle

/-- Proposition 7.14: if every `f_a > 0`, the supremum is attained exactly at
`w_{a,i} = f_a / (F r_a)`, that is `α_a = f_a / F` and `v_{a,i} = 1 / r_a`. -/
theorem source_sup_attained [Nonempty κ] (hK : ∀ a, IsSimple (K a))
    (F : ∀ a, Frame (K a) (ι a)) (hf : ∀ a, 0 < finrank ℝ (K a) - rank (K a))
    {w : (Σ a, ι a) → ℝ} (hw : ∀ x, 0 < w x) (h1 : ∑ x, w x = 1) :
    source (Frame.sum F) w = sourceSup K ↔
      ∀ a i, w ⟨a, i⟩ = ((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) / (frameDim K * rank (K a)) := by
  have hN : 0 < frameDim K := sum_pos (fun a _ => hf a) univ_nonempty
  have hN' : (0 : ℝ) < frameDim K := by exact_mod_cast hN
  refine ⟨fun h a i => (source_sum_le_exp hK F hw h1 hN).2 h a (hf a) i, fun h => ?_⟩
  have h2 : w = fun x => (((finrank ℝ (K x.1) - rank (K x.1) : ℕ) : ℝ) / frameDim K) *
      (1 / rank (K x.1)) := funext fun x => by rw [h x.1 x.2, div_mul_div_comm, mul_one]
  rw [h2, source_sum_barycenters hK F
    (α := fun a => ((finrank ℝ (K a) - rank (K a) : ℕ) : ℝ) / frameDim K)
    fun a => div_pos (by exact_mod_cast hf a) hN', sourceSup_eq]

/-- Proposition 7.14: if some `f_b = 0` while `F > 0`, the supremum is not attained; and along every
family of weights whose source tends to the supremum the mass of every factor with `f_b = 0`
tends to zero. -/
theorem source_sup_not_attained (hK : ∀ a, IsSimple (K a)) (F : ∀ a, Frame (K a) (ι a))
    (hN : 0 < frameDim K) {b : κ} (hb : finrank ℝ (K b) - rank (K b) = 0) :
    (∀ w : (Σ a, ι a) → ℝ, (∀ x, 0 < w x) → ∑ x, w x = 1 →
      source (Frame.sum F) w < sourceSup K) ∧
      ∀ {β : Type*} {l : Filter β} (w : β → (Σ a, ι a) → ℝ), (∀ n x, 0 < w n x) →
        (∀ n, ∑ x, w n x = 1) →
        Tendsto (fun n => source (Frame.sum F) (w n)) l (𝓝 (sourceSup K)) →
        Tendsto (fun n => ∑ i, w n ⟨b, i⟩) l (𝓝 0) := by
  have hN' : (0 : ℝ) < frameDim K := by exact_mod_cast hN
  have hr : ∀ a, (0 : ℝ) < rank (K a) := fun a => by
    have := (hK a).1; exact_mod_cast rank_pos
  have hS : 0 < sourceSup K := prod_pos fun a ha => by
    have : (0 : ℝ) < (finrank ℝ (K a) - rank (K a) : ℕ) := by exact_mod_cast (mem_filter.1 ha).2
    exact pow_pos (div_pos this (mul_pos hN' (hr a))) _
  have key : ∀ w : (Σ a, ι a) → ℝ, (∀ x, 0 < w x) → ∑ x, w x = 1 →
      source (Frame.sum F) w ≤ sourceSup K * Real.exp (-(frameDim K * ∑ i, w ⟨b, i⟩)) := by
    intro w hw h1
    refine (source_sum_le_exp hK F hw h1 hN).1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hN'.le))) hS.le)
    exact single_le_sum (f := fun a => ∑ i, w ⟨a, i⟩)
      (fun a _ => sum_nonneg fun i _ => (hw _).le) (mem_filter.2 ⟨mem_univ b, by omega⟩)
  constructor
  · intro w hw h1
    refine (key w hw h1).trans_lt (mul_lt_of_lt_one_right hS (Real.exp_lt_one_iff.2 ?_))
    exact neg_neg_of_pos (mul_pos hN' (mass_pos hK hw F b))
  · intro β l w hw h1 hl
    have h2 : Tendsto (fun n => -Real.log (source (Frame.sum F) (w n) / sourceSup K) / frameDim K)
        l (𝓝 0) := by
      have h3 := (hl.div_const (sourceSup K))
      rw [div_self hS.ne'] at h3
      have h4 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h3).neg.div_const
        (frameDim K : ℝ)
      simpa using h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => (mass_pos hK (hw n) F b).le) fun n => ?_
    have h5 := key (w n) (hw n) (h1 n)
    have h6 := source_pos (Frame.sum F) (hw n)
    have h7 : Real.log (source (Frame.sum F) (w n) / sourceSup K) ≤
        -(frameDim K * ∑ i, w n ⟨b, i⟩) := by
      rw [Real.log_le_iff_le_exp (div_pos h6 hS), div_le_iff₀ hS, mul_comm]
      exact h5
    change _ ≤ _ / _
    rw [le_div_iff₀ hN']
    linarith

omit [∀ a, LinearOrder (ι a)] in
/-- Proposition 7.14: if `F = 0`, then every factor is one-dimensional, `J ≅ ℝ^r`, and the source is
identically one. -/
theorem source_trivial [Nonempty κ] (hK : ∀ a, IsSimple (K a)) (F : ∀ a, Frame (K a) (ι a))
    (hN : frameDim K = 0) :
    (∀ a, finrank ℝ (K a) = 1 ∧ rank (K a) = 1) ∧ IsSimplicial (PiLp 2 K) ∧
      ∀ w : (Σ a, ι a) → ℝ, source (Frame.sum F) w = 1 := by
  have hnt : ∀ a, Nontrivial (K a) := fun a => (hK a).1
  rw [frameDim_eq_zero_iff] at hN
  have h1 : ∀ a, finrank ℝ (K a) = rank (K a) := fun a => by
    have := (finrank_J0 (K a)).2.2; have := hN a; omega
  have h2 : finrank ℝ (PiLp 2 K) = rank (PiLp 2 K) := by
    rw [pi_rank, ← sum_congr rfl fun a _ => h1 a, ← finrank_pi_fintype ℝ (M := K)]
    exact (WithLp.linearEquiv 2 ℝ (∀ a, K a)).finrank_eq
  refine ⟨fun a => ?_, ((frameless_iff (J := PiLp 2 K)).out 2 6).1 h2, fun w => ?_⟩
  · have hr : rank (K a) = 1 := by
      by_contra hne
      have h3 : 0 < rank (K a) := rank_pos
      have h4 : Nontrivial (Fin (rank (K a))) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨G, -⟩ := exists_frame_rank (0 : K a)
      obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin (rank (K a)))
      have h5 := ((hK a).finrank_blk G hij hij).2
      have h7 : finrank ℝ (K a) = rank (K a) ↔ ∀ (F : Frame (K a) (Fin (rank (K a))))
          (i j : Fin (rank (K a))), i ≠ j → F.blk i j = ⊥ := frameless_iff.out 2 3
      have h6 : G.blk i j = ⊥ := h7.1 (h1 a) G i j hij
      rw [h6, finrank_bot] at h5
      exact lt_irrefl _ h5
    exact ⟨(h1 a).trans hr, hr⟩
  · have h3 := (Frame.sum F).sum_finrank
    rw [h2, Nat.sub_self, sum_eq_zero_iff] at h3
    exact prod_eq_one fun p hp => by rw [h3 p hp, pow_zero]

end GibbsChart
