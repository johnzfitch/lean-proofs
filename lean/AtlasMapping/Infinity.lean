/-
Proposition 5.1 of "A Mapping Calculus for the Hyperbolic Atlas", the space `ℍ^∞_ℝ` as a union and
its completion.

The spaces `ℍⁿ` are the `Hyp ℝⁿ` of `Hyperbolic.lean`, and `ι_n` adds a coordinate `0`. All of them
lie in `Hyp ℓ²`, and `ℍ^∞ = ⋃ ℍⁿ` consists of the points with finitely many nonzero coordinates. It
is the colimit of the `ℍⁿ` as a metric space: compatible isometric embeddings of the `ℍⁿ` into a
metric space `Y` come from exactly one isometric embedding of `ℍ^∞`. The union is dense in
`Hyp ℓ²`, which is complete and isometric to the unit ball of `ℓ²` with the Klein metric.
-/
import AtlasMapping.Hyperbolic
import AtlasMapping.Pairs
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.Completion

namespace AtlasMapping

open Filter Topology Real
open scoped RealInnerProductSpace ENNReal

/-! ### The ladder of the spaces -/

/-- `ℍⁿ_ℝ` as a metric space. -/
abbrev HypR (n : ℕ) := Hyp (EuclideanSpace ℝ (Fin n))

/-- The isometric embedding `ℝⁿ → ℝⁿ⁺¹`, `x ↦ (x, 0)`. -/
noncomputable def stepIso (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc x 0 : Fin (n + 1) → ℝ)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (Fin.snoc x 0 : Fin (n + 1) → ℝ)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp

/-- It is the map of the matrix `incl n`, from which the ladder of Lie algebras is made. -/
theorem stepIso_eq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (stepIso n x).ofLp = (incl n).mulVec x.ofLp := by
  ext i
  change (Fin.snoc x 0 : Fin (n + 1) → ℝ) i = ∑ j, incl n i j * x j
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [incl, Fin.castSucc_ne_last, eq_comm]
  · simp [incl]

/-- The ladder map M1, `ι_n : ℍⁿ → ℍⁿ⁺¹`. -/
noncomputable def step (n : ℕ) : HypR n → HypR (n + 1) := Hyp.map (stepIso n)

theorem step_isometry (n : ℕ) : Isometry (step n) := Hyp.map_isometry _

/-- **Section 3.1**: `ι_n` realizes `ℍⁿ` as the fixed locus of the reflection of `ℍⁿ⁺¹` that negates
the last coordinate. -/
theorem range_step (n : ℕ) :
    Set.range (step n) = {p | Hyp.map
      ((ℝ ∙ (EuclideanSpace.single (Fin.last n) (1 : ℝ)))ᗮ.reflection.toLinearIsometry) p = p} := by
  ext p
  rw [Set.mem_ofPred_eq, Hyp.fixed_reflection]
  have h : ⟪EuclideanSpace.single (Fin.last n) (1 : ℝ), p.space⟫ = p.space (Fin.last n) := by
    simp [EuclideanSpace.inner_single_left]
  rw [h]
  constructor
  · rintro ⟨q, rfl⟩
    change (Fin.snoc q.space 0 : Fin (n + 1) → ℝ) (Fin.last n) = 0
    simp
  · intro h0
    refine ⟨Hyp.ofSpace (WithLp.toLp 2 fun i => p.space i.castSucc), ?_⟩
    rw [step, Hyp.map_ofSpace, ← Hyp.ofSpace_space p]
    congr 1
    ext i
    change (Fin.snoc (fun i : Fin n => p.space i.castSucc) 0 : Fin (n + 1) → ℝ) i = p.space i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [h0]
    · simp

/-- The real Hilbert space `ℓ²`. -/
abbrev Ell2 := lp (fun _ : ℕ => ℝ) 2

/-- The isometric embedding `ℝⁿ → ℓ²`, `x ↦ (x_1, …, x_n, 0, 0, …)`. -/
noncomputable def toEll (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] Ell2 where
  toFun x := ⟨fun i => if h : i < n then x ⟨i, h⟩ else 0, by
    have h1 : Memℓp (fun i => if h : i < n then x ⟨i, h⟩ else 0 : ℕ → ℝ) 0 :=
      memℓp_zero ((Set.finite_lt_nat n).subset fun i hi => by
        by_contra h
        exact hi (dite_eq_right h))
    exact h1.of_exponent_ge zero_le⟩
  map_add' x y := by
    ext i
    change (if h : i < n then (x + y) ⟨i, h⟩ else 0) =
      (if h : i < n then x ⟨i, h⟩ else 0) + if h : i < n then y ⟨i, h⟩ else 0
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    change (if h : i < n then (c • x) ⟨i, h⟩ else 0) = c • if h : i < n then x ⟨i, h⟩ else 0
    split_ifs <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, EuclideanSpace.norm_sq_eq,
      tsum_eq_sum (s := Finset.range n), Finset.sum_range]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change ⟪(if h : (i : ℕ) < n then x ⟨i, h⟩ else 0), (if h : (i : ℕ) < n then x ⟨i, h⟩ else 0)⟫
        = _
      rw [dite_eq_left i.2, real_inner_self_eq_norm_sq]
    · intro i hi
      change ⟪(if h : i < n then x ⟨i, h⟩ else 0), (if h : i < n then x ⟨i, h⟩ else 0)⟫ = (0 : ℝ)
      rw [dite_eq_right (by simpa using hi), inner_zero_left]

theorem toEll_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    toEll n x i = if h : i < n then x ⟨i, h⟩ else 0 := rfl

theorem toEll_step (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    toEll (n + 1) (stepIso n x) = toEll n x := by
  ext i
  rw [toEll_apply, toEll_apply]
  change (if h : i < n + 1 then (Fin.snoc x 0 : Fin (n + 1) → ℝ) ⟨i, h⟩ else 0) = _
  rcases lt_trichotomy i n with h | rfl | h
  · rw [dite_eq_left (by omega), dite_eq_left h]
    exact Fin.snoc_castSucc (α := fun _ => ℝ) (0 : ℝ) x.ofLp ⟨i, h⟩
  · rw [dite_eq_left (by omega), dite_eq_right (by omega)]
    exact Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) x.ofLp
  · rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- The range of `toEll n`: the sequences that are zero from the index `n` on. -/
theorem mem_range_toEll {n : ℕ} {x : Ell2} : x ∈ Set.range (toEll n) ↔ ∀ i, n ≤ i → x i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [toEll_apply, dite_eq_right (by omega)]
  · intro h
    refine ⟨WithLp.toLp 2 fun i => x i, ?_⟩
    ext i
    rw [toEll_apply]
    split_ifs with hi
    · rfl
    · exact (h i (by omega)).symm

/-! ### The union -/

/-- `ℍⁿ` as a part of `Hyp ℓ²`. -/
noncomputable def incH (n : ℕ) : HypR n → Hyp Ell2 := Hyp.map (toEll n)

theorem incH_isometry (n : ℕ) : Isometry (incH n) := Hyp.map_isometry _

theorem incH_step (n : ℕ) (p : HypR n) : incH (n + 1) (step n p) = incH n p :=
  Hyp.ext rfl (toEll_step n p.space)

theorem mem_range_incH {n : ℕ} {p : Hyp Ell2} :
    p ∈ Set.range (incH n) ↔ ∀ i, n ≤ i → p.space i = 0 := by
  rw [← mem_range_toEll]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.space, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨Hyp.ofSpace x, ?_⟩
    rw [incH, Hyp.map_ofSpace, hx, Hyp.ofSpace_space]

theorem range_incH_mono : Monotone fun n => Set.range (incH n) := fun _ _ h _ hp =>
  mem_range_incH.2 fun i hi => mem_range_incH.1 hp i (h.trans hi)

/-- **Proposition 5.1**: `ℍ^∞_ℝ` as the increasing union `⋃_{n ≥ 2} ℍⁿ`. -/
def HypInf : Set (Hyp Ell2) := ⋃ k : ℕ, Set.range (incH (k + 2))

theorem mem_hypInf {p : Hyp Ell2} : p ∈ HypInf ↔ ∃ n, ∀ i, n ≤ i → p.space i = 0 := by
  rw [HypInf, Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 2, mem_range_incH.1 hk⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, mem_range_incH.2 fun i hi => hn i (by omega)⟩

/-- `ℍᵏ⁺² → ℍ^∞`. -/
noncomputable def toInf (k : ℕ) (p : HypR (k + 2)) : HypInf :=
  ⟨incH (k + 2) p, Set.mem_iUnion.2 ⟨k, p, rfl⟩⟩

theorem toInf_isometry (k : ℕ) : Isometry (toInf k) := Isometry.of_dist_eq fun p q =>
  (incH_isometry (k + 2)).dist_eq p q

theorem toInf_step (k : ℕ) (p : HypR (k + 2)) : toInf (k + 1) (step (k + 2) p) = toInf k p :=
  Subtype.ext (incH_step (k + 2) p)

theorem exists_toInf (p : HypInf) : ∃ k q, toInf k q = p := by
  obtain ⟨k, q, hq⟩ := Set.mem_iUnion.1 p.2
  exact ⟨k, q, Subtype.ext hq⟩

/-- **Proposition 5.1**: the union is the colimit of the ladder. Compatible maps `ℍⁿ → Y`, `n ≥ 2`,
come from one and only one map `ℍ^∞ → Y`, and it is an isometric embedding if they are. -/
theorem existsUnique_desc {Y : Type*} [PseudoMetricSpace Y] (f : ∀ k, HypR (k + 2) → Y)
    (hf : ∀ k p, f (k + 1) (step (k + 2) p) = f k p) :
    ∃ F : HypInf → Y, (∀ k p, F (toInf k p) = f k p) ∧
      (∀ G : HypInf → Y, (∀ k p, G (toInf k p) = f k p) → G = F) ∧
      ((∀ k, Isometry (f k)) → Isometry F) := by
  have hlift (k j : ℕ) (p : HypR (k + 2)) :
      ∃ q : HypR (k + j + 2), toInf (k + j) q = toInf k p ∧ f (k + j) q = f k p := by
    induction j with
    | zero => exact ⟨p, rfl, rfl⟩
    | succ j ih =>
      obtain ⟨q, h1, h2⟩ := ih
      exact ⟨step _ q, (toInf_step _ q).trans h1, (hf _ q).trans h2⟩
  have hwell (k l : ℕ) (p : HypR (k + 2)) (q : HypR (l + 2)) (h : toInf k p = toInf l q) :
      f k p = f l q := by
    obtain ⟨p', h1, h2⟩ := hlift k l p
    obtain ⟨q', h3, h4⟩ := hlift l k q
    obtain ⟨q'', h5, h6⟩ : ∃ q'' : HypR (k + l + 2), toInf (k + l) q'' = toInf l q ∧
        f (k + l) q'' = f l q := by
      rw [Nat.add_comm k l]
      exact ⟨q', h3, h4⟩
    have h7 : p' = q'' := (toInf_isometry _).injective (by rw [h1, h5, h])
    rw [← h2, ← h6, h7]
  choose k q hq using exists_toInf
  refine ⟨fun p => f (k p) (q p), fun l p => hwell _ _ _ _ (hq _), fun G hG => ?_, fun hi => ?_⟩
  · funext p
    rw [← hG, hq]
  · refine Isometry.of_dist_eq fun a b => ?_
    obtain ⟨a', h1, h2⟩ := hlift (k a) (k b) (q a)
    obtain ⟨b'', h5, h6⟩ : ∃ b'' : HypR (k a + k b + 2), toInf (k a + k b) b'' = toInf (k b) (q b) ∧
        f (k a + k b) b'' = f (k b) (q b) := by
      rw [Nat.add_comm (k a) (k b)]
      exact hlift (k b) (k a) (q b)
    rw [← h2, ← h6, (hi _).dist_eq, ← (toInf_isometry _).dist_eq, h1, h5, hq, hq]

/-! ### The completion -/

/-- The sequences with finitely many nonzero terms are dense in `ℓ²`, so `ℍ^∞` is dense in
`Hyp ℓ²`. -/
theorem hypInf_dense : Dense HypInf := by
  intro p
  rw [← Hyp.ofSpace_space p]
  have h1 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, lp.single 2 i (p.space i)) atTop
      (𝓝 p.space) := (lp.hasSum_single (by norm_num) p.space).tendsto_sum_nat
  refine mem_closure_of_tendsto ((Hyp.continuous_ofSpace.tendsto _).comp h1)
    (Eventually.of_forall fun N => mem_hypInf.2 ⟨N, fun i hi => ?_⟩)
  change (∑ j ∈ Finset.range N, lp.single 2 j (p.space j) : Ell2) i = 0
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [lp.single_apply_ne]
  have := Finset.mem_range.1 hj
  omega

/-- `ℍ^∞` is dense in `Hyp ℓ²` and not all of it, so it is not complete. -/
theorem hypInf_ne_univ : HypInf ≠ Set.univ := by
  have h1 : Memℓp (fun i => (1 / 2) ^ i : ℕ → ℝ) 2 := by
    refine memℓp_gen ?_
    refine (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).congr fun i => ?_
    rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.rpow_ofNat, ← pow_mul,
      mul_comm, pow_mul]
    norm_num
  intro h
  obtain ⟨n, hn⟩ := mem_hypInf.1 (h ▸ Set.mem_univ (Hyp.ofSpace (⟨_, h1⟩ : Ell2)))
  exact absurd (hn n le_rfl) (pow_ne_zero n (by norm_num : (1 / 2 : ℝ) ≠ 0))

/-- A dense isometric embedding into a complete space gives the completion. -/
noncomputable def completionEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (f : X → Y) (hf : Isometry f) (hd : DenseRange f) : UniformSpace.Completion X ≃ᵢ Y :=
  have h1 : Isometry (UniformSpace.Completion.extension f) := hf.completion_extension
  have h2 : Function.Surjective (UniformSpace.Completion.extension f) := by
    rw [← Set.range_eq_univ, ← h1.isClosedEmbedding.isClosed_range.closure_eq]
    refine (hd.mono ?_).closure_eq
    rintro _ ⟨x, rfl⟩
    exact ⟨x, UniformSpace.Completion.extension_coe hf.uniformContinuous x⟩
  IsometryEquiv.mk (Equiv.ofBijective _ ⟨h1.injective, h2⟩) h1

theorem completionEquiv_coe {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (f : X → Y) (hf : Isometry f) (hd : DenseRange f) (x : X) : completionEquiv f hf hd x = f x :=
  UniformSpace.Completion.extension_coe hf.uniformContinuous x

/-- The open unit ball of `E`, as the Klein model of the hyperbolic space. -/
@[ext] structure Klein (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the point of the ball -/
  pt : E
  norm_lt : ‖pt‖ < 1

namespace Klein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem one_sub_pos (u : Klein E) : 0 < 1 - ‖u.pt‖ ^ 2 := by
  have := u.norm_lt
  nlinarith [norm_nonneg u.pt]

/-- The central projection `x / t`, as a bijection between the ball and `Hyp E`. -/
noncomputable def toHyp : Klein E ≃ Hyp E where
  toFun u := ⟨(√(1 - ‖u.pt‖ ^ 2))⁻¹, (√(1 - ‖u.pt‖ ^ 2))⁻¹ • u.pt,
    inv_pos.2 (Real.sqrt_pos.2 u.one_sub_pos), by
      have h := u.one_sub_pos
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h.le]
      field_simp⟩
  invFun p := ⟨p.time⁻¹ • p.space, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 p.pos), inv_mul_lt_one₀ p.pos]
    exact lt_of_pow_lt_pow_left₀ 2 p.pos.le (by linarith [p.eq_one])⟩
  left_inv u := by
    refine Klein.ext ?_
    have h := Real.sqrt_pos.2 u.one_sub_pos
    change ((√(1 - ‖u.pt‖ ^ 2))⁻¹)⁻¹ • (√(1 - ‖u.pt‖ ^ 2))⁻¹ • u.pt = u.pt
    rw [smul_smul, inv_inv, mul_inv_cancel₀ h.ne', one_smul]
  right_inv p := by
    have h1 : √(1 - ‖p.time⁻¹ • p.space‖ ^ 2) = p.time⁻¹ := by
      have h2 := p.pos.ne'
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        show 1 - p.time⁻¹ ^ 2 * ‖p.space‖ ^ 2 = p.time⁻¹ ^ 2 by
          field_simp
          linarith [p.eq_one]]
      exact Real.sqrt_sq (inv_pos.2 p.pos).le
    refine Hyp.ext ?_ ?_
    · change (√(1 - ‖p.time⁻¹ • p.space‖ ^ 2))⁻¹ = p.time
      rw [h1, inv_inv]
    · change (√(1 - ‖p.time⁻¹ • p.space‖ ^ 2))⁻¹ • p.time⁻¹ • p.space = p.space
      rw [h1, inv_inv, smul_smul, mul_inv_cancel₀ p.pos.ne', one_smul]

/-- The Klein metric, see `dist_eq` for the formula. -/
noncomputable instance : MetricSpace (Klein E) :=
  MetricSpace.induced toHyp toHyp.injective inferInstance

/-- The ball with the Klein metric is isometric to the sheet `Hyp E`. -/
noncomputable def isometryEquiv : Klein E ≃ᵢ Hyp E :=
  IsometryEquiv.mk toHyp (Isometry.of_dist_eq fun _ _ => rfl)

end Klein

/-- **The Klein metric** on the unit ball:
`cosh d(u, v) = (1 - ⟪u, v⟫) / (√(1 - ‖u‖²) √(1 - ‖v‖²))`. -/
theorem Klein.dist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Klein E) : dist u v =
    arcosh ((1 - ⟪u.pt, v.pt⟫) / (√(1 - ‖u.pt‖ ^ 2) * √(1 - ‖v.pt‖ ^ 2))) := by
  change dist (toHyp u) (toHyp v) = _
  rw [Hyp.dist_eq, Hyp.B_eq]
  congr 1
  change (√(1 - ‖u.pt‖ ^ 2))⁻¹ * (√(1 - ‖v.pt‖ ^ 2))⁻¹ -
    ⟪(√(1 - ‖u.pt‖ ^ 2))⁻¹ • u.pt, (√(1 - ‖v.pt‖ ^ 2))⁻¹ • v.pt⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]
  ring

/-- **Proposition 5.1**, last sentence: the metric completion of `ℍ^∞_ℝ` is the unit ball of the
real `ℓ²` with the Klein metric. -/
noncomputable def hypInfCompletion : UniformSpace.Completion HypInf ≃ᵢ Klein Ell2 :=
  (completionEquiv ((↑) : HypInf → Hyp Ell2) isometry_subtype_coe
    hypInf_dense.denseRange_val).trans Klein.isometryEquiv.symm

/-- On `ℍ^∞` the isometry is the central projection `(t, x) ↦ x / t`. -/
theorem hypInfCompletion_coe (p : HypInf) :
    (hypInfCompletion p).pt = p.1.time⁻¹ • p.1.space := by
  rw [hypInfCompletion, IsometryEquiv.trans_apply, completionEquiv_coe]
  rfl

end AtlasMapping
