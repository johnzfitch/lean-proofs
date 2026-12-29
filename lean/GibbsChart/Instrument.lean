/-
"Softmax Beyond the Simplex": the Jordan instrument and its adjoint (Proposition 9.9), the additive
moments of central-value routing (Theorem 9.15), the positive encoding of signed values
(Proposition A.1) and the readout by contraction (Proposition B.1).

The carrier `J^{⊕m}` is `PiLp 2 fun _ : m => J` with the structure of `DirectSum.lean`:
componentwise product, unit and cone, and the sum of the traces.
-/
import GibbsChart.Effects
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

namespace GibbsChart

open scoped InnerProductSpace TensorProduct
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {m : Type*} [Fintype m]

/-! ### Proposition 9.9 -/

/-- The Jordan instrument `V ↦ (P(E_j^{1/2}) V)_j`. -/
noncomputable def instrument (E : m → J) : J →ₗ[ℝ] PiLp 2 fun _ : m => J where
  toFun V := WithLp.toLp 2 fun j => P (jsqrt (E j)) V
  map_add' V W := by ext j; simp
  map_smul' t V := by ext j; simp

omit [Fintype m] in
@[simp] lemma instrument_apply (E : m → J) (V : J) (j : m) :
    instrument E V j = P (jsqrt (E j)) V := rfl

/-- The map `(V_j) ↦ ∑ P(E_j^{1/2}) V_j`, which is the adjoint of the instrument. -/
noncomputable def instrumentAdj (E : m → J) : (PiLp 2 fun _ : m => J) →ₗ[ℝ] J where
  toFun V := ∑ j, P (jsqrt (E j)) (V j)
  map_add' V W := by simp [sum_add_distrib]
  map_smul' t V := by simp [smul_sum]

lemma instrumentAdj_apply (E : m → J) (V : PiLp 2 fun _ : m => J) :
    instrumentAdj E V = ∑ j, P (jsqrt (E j)) (V j) := rfl

/-- The common-value channel `T_E(V) = 𝓘_E^*(V, …, V)`. -/
noncomputable def channel (E : m → J) (V : J) : J := instrumentAdj E (WithLp.toLp 2 fun _ => V)

/-- Proposition 9.9(b): the adjoint of the instrument for the two trace forms. -/
theorem instrument_adjoint (E : m → J) (V : J) (W : PiLp 2 fun _ : m => J) :
    ⟪instrument E V, W⟫_ℝ = ⟪V, instrumentAdj E W⟫_ℝ := by
  rw [PiLp.inner_apply, instrumentAdj_apply, inner_sum]
  exact sum_congr rfl fun j _ => inner_P _ _ _

/-- Proposition 9.9(b), with the adjoint of Mathlib. -/
theorem instrumentAdj_eq_adjoint (E : m → J) :
    instrumentAdj E = LinearMap.adjoint (instrument E) :=
  (LinearMap.eq_adjoint_iff _ _).2 fun W V => by
    rw [real_inner_comm, ← instrument_adjoint, real_inner_comm]

/-- Proposition 9.9, equivariance under `Aut(J)`. -/
theorem instrument_equivariant (g : JAut J) (E : m → J) (V : J) (W : PiLp 2 fun _ : m => J) :
    (∀ j, instrument (fun j => g.1 (E j)) (g.1 V) j = g.1 (instrument E V j)) ∧
      instrumentAdj (fun j => g.1 (E j)) (WithLp.toLp 2 fun j => g.1 (W j)) =
        g.1 (instrumentAdj E W) := by
  constructor
  · intro j; rw [instrument_apply, instrument_apply, g.map_P, g.map_jsqrt]
  · rw [instrumentAdj_apply, instrumentAdj_apply, map_sum]
    exact sum_congr rfl fun j _ => by rw [g.map_P, g.map_jsqrt]

variable [TraceForm J]

/-- Proposition 9.9(a): the instrument is positive and, for effects with `∑ E_j = e`,
trace-preserving. -/
theorem instrument_positive_trace {E : m → J} (hE : ∀ j, E j ∈ cone J) (h1 : ∑ j, E j = e) :
    (∀ V ∈ cone J, instrument E V ∈ cone (PiLp 2 fun _ : m => J)) ∧
      ∀ V, tr (instrument E V) = tr V := by
  refine ⟨fun V hV => pi_mem_cone.2 fun j => P_mem_cone _ hV, fun V => ?_⟩
  rw [pi_tr, tr, ← h1, inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [instrument_apply, tr, inner_P, P_jsqrt_e (hE j)]

/-- Proposition 9.9(e): the adjoint maps tuples of cone elements to cone elements. -/
theorem instrumentAdj_positive (E : m → J) {V : PiLp 2 fun _ : m => J} (hV : ∀ j, V j ∈ cone J) :
    instrumentAdj E V ∈ cone J :=
  sum_mem_cone fun j _ => P_mem_cone _ (hV j)

/-- Proposition 9.9(c): the adjoint is positive and unital. -/
theorem instrumentAdj_unital {E : m → J} (hE : ∀ j, E j ∈ cone J) (h1 : ∑ j, E j = e) :
    (∀ V ∈ cone (PiLp 2 fun _ : m => J), instrumentAdj E V ∈ cone J) ∧
      instrumentAdj E e = e := by
  refine ⟨fun V hV => instrumentAdj_positive E (pi_mem_cone.1 hV), ?_⟩
  rw [instrumentAdj_apply]
  conv_rhs => rw [← h1]
  exact sum_congr rfl fun j _ => by rw [pi_e_apply, P_jsqrt_e (hE j)]

/-- Proposition 9.9(d): the common-value channel is positive, unital and trace-preserving. -/
theorem channel_properties {E : m → J} (hE : ∀ j, E j ∈ cone J) (h1 : ∑ j, E j = e) :
    (∀ V ∈ cone J, channel E V ∈ cone J) ∧ channel E e = e ∧ ∀ V, tr (channel E V) = tr V := by
  refine ⟨fun V hV => instrumentAdj_positive E fun _ => hV, (instrumentAdj_unital hE h1).2,
    fun V => ?_⟩
  rw [← (instrument_positive_trace hE h1).2 V, pi_tr, channel, instrumentAdj_apply, tr_sum]
  rfl

/-- Proposition 9.9, the scalar case: on `ℝ` the adjoint is the weighted sum `∑ E_j V_j`. -/
theorem instrumentAdj_real {E : m → ℝ} (hE : ∀ j, 0 ≤ E j) (V : PiLp 2 fun _ : m => ℝ) :
    instrumentAdj E V = ∑ j, E j * V j := by
  rw [instrumentAdj_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [P_apply, jsqrt, real_jfun]
  simp only [real_mul, smul_eq_mul]
  linear_combination V j * Real.mul_self_sqrt (hE j)

/-- Proposition 9.9, the case `J = ℝ^r`: the adjoint is the componentwise sum `∑ E_j ∘ V_j`. -/
theorem instrumentAdj_eucl {ι : Type*} [Fintype ι] {E : m → EuclideanSpace ℝ ι}
    (hE : ∀ j i, 0 ≤ E j i) (V : PiLp 2 fun _ : m => EuclideanSpace ℝ ι) (i : ι) :
    instrumentAdj E V i = ∑ j, E j i * V j i := by
  rw [instrumentAdj_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [pi_P_apply, pi_jsqrt_apply, P_apply, jsqrt, real_jfun]
  simp only [real_mul, smul_eq_mul]
  linear_combination V j i * Real.mul_self_sqrt (hE j i)

/-! ### Theorem 9.15 -/

/-- The effects `E_j(q) = P(S(q)^{-1/2}) P(q^{1/2}) k_j` of the scores `P(q^{1/2}) k_j`. -/
noncomputable def queryEffect (q : J) (k : m → J) (j : m) : J :=
  effect (fun i => P (jsqrt q) (k i)) j

omit [TraceForm J] in
lemma queryEffect_eq (q : J) (k : m → J) (j : m) :
    queryEffect q k j = P (jisqrt (score J q (∑ i, k i))) (P (jsqrt q) (k j)) := by
  rw [queryEffect, effect, ← map_sum]; rfl

omit [TraceForm J] in
/-- Theorem 9.15, the linear part of the formula: `∑ a_j E_j(q) = P(S^{-1/2}) P(q^{1/2}) M` with
`M = ∑ a_j k_j`. -/
lemma sum_smul_queryEffect (q : J) (k : m → J) (a : m → ℝ) :
    ∑ j, a j • queryEffect q k j =
      P (jisqrt (score J q (∑ i, k i))) (P (jsqrt q) (∑ j, a j • k j)) := by
  simp only [map_sum, map_smul, queryEffect_eq]

/-- Theorem 9.15 (exact additive moments): for keys `k_j ∈ Ω̄` with `K = ∑ k_j` and central values
`a_j e`, the output `𝓘*_{E(q)}(a_1 e, …, a_m e)` equals `∑ a_j E_j(q)` and
`P(S(q)^{-1/2}) P(q^{1/2}) M` with `M = ∑ a_j k_j` and `S(q) = P(q^{1/2}) K`. If all `a_j ≥ 0`, then
`M` and the output lie in the closed cone. The paper assumes `K ∈ Ω`, which is not needed here. -/
theorem additive_moments (q : J) {k : m → J} (hk : ∀ j, k j ∈ cone J) (a : m → ℝ) :
    instrumentAdj (queryEffect q k) (WithLp.toLp 2 fun j => a j • e) =
        ∑ j, a j • queryEffect q k j ∧
      ∑ j, a j • queryEffect q k j =
        P (jisqrt (score J q (∑ i, k i))) (P (jsqrt q) (∑ j, a j • k j)) ∧
      ((∀ j, 0 ≤ a j) → ∑ j, a j • k j ∈ cone J ∧
        instrumentAdj (queryEffect q k) (WithLp.toLp 2 fun j => a j • e) ∈ cone J) := by
  have hE : ∀ j, queryEffect q k j ∈ cone J := fun j => P_mem_cone _ (P_mem_cone _ (hk j))
  refine ⟨?_, sum_smul_queryEffect q k a, fun ha => ⟨?_, ?_⟩⟩
  · rw [instrumentAdj_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul, P_jsqrt_e (hE j)]
  · exact sum_mem_cone fun j _ => smul_mem_cone (ha j) (hk j)
  · exact instrumentAdj_positive _ fun j => smul_mem_cone (ha j) e_mem_cone

/-- The two additive moments `(K, M)` of a block `B` of positions. -/
noncomputable def moments (k : m → J) (a : m → ℝ) (B : Finset m) : J × J :=
  (∑ j ∈ B, k j, ∑ j ∈ B, a j • k j)

omit [FiniteDimensional ℝ J] [EuclideanJordan J] [Fintype m] [TraceForm J] in
/-- Theorem 9.15, the block merge law. -/
theorem moments_union [DecidableEq m] (k : m → J) (a : m → ℝ) {B C : Finset m}
    (h : Disjoint B C) : moments k a (B ∪ C) = moments k a B + moments k a C :=
  Prod.ext (sum_union h) (sum_union h)

/-- Theorem 9.15: the output depends on the sequence only through the two moments. Two families,
possibly of different lengths, with the same `(K, M)` have the same output at every query. -/
theorem output_of_moments {n : Type*} [Fintype n] (q : J) {k : m → J} {k' : n → J}
    (hk : ∀ j, k j ∈ cone J) (hk' : ∀ j, k' j ∈ cone J) {a : m → ℝ} {a' : n → ℝ}
    (h : moments k a univ = moments k' a' univ) :
    instrumentAdj (queryEffect q k) (WithLp.toLp 2 fun j => a j • e) =
      instrumentAdj (queryEffect q k') (WithLp.toLp 2 fun j => a' j • e) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  change ∑ j, k j = ∑ j, k' j at h1
  change ∑ j, a j • k j = ∑ j, a' j • k' j at h2
  rw [(additive_moments q hk a).1, (additive_moments q hk a).2.1, (additive_moments q hk' a').1,
    (additive_moments q hk' a').2.1, h1, h2]

/-- Channel `α` of an element of `J ⊗ ℝ^d`. -/
noncomputable def tensorChannel {d : Type*} (α : d) : J ⊗[ℝ] (d → ℝ) →ₗ[ℝ] J :=
  (TensorProduct.rid ℝ J).toLinearMap ∘ₗ LinearMap.lTensor J (LinearMap.proj α)

omit [FiniteDimensional ℝ J] [EuclideanJordan J] [TraceForm J] in
lemma tensorChannel_tmul {d : Type*} (α : d) (x : J) (a : d → ℝ) :
    tensorChannel α (x ⊗ₜ[ℝ] a) = a α • x := by
  simp [tensorChannel]

/-- Theorem 9.15 with `d` scalar value channels, `a_j ∈ ℝ^d` and `𝖬 = ∑ k_j ⊗ a_j ∈ J ⊗ ℝ^d`: the
output in channel `α` is `P(S^{-1/2}) P(q^{1/2}) 𝖬_α`, and the whole output `∑ E_j ⊗ a_j` is the
operator applied to the factor `J` of `𝖬`. -/
theorem additive_moments_channels {d : Type*} (q : J) {k : m → J} (hk : ∀ j, k j ∈ cone J)
    (a : m → d → ℝ) :
    (∀ α, instrumentAdj (queryEffect q k) (WithLp.toLp 2 fun j => a j α • e) =
        P (jisqrt (score J q (∑ i, k i))) (P (jsqrt q)
          (tensorChannel α (∑ j, k j ⊗ₜ[ℝ] a j)))) ∧
      ∑ j, queryEffect q k j ⊗ₜ[ℝ] a j =
        LinearMap.rTensor (d → ℝ) (P (jisqrt (score J q (∑ i, k i))) ∘ₗ P (jsqrt q))
          (∑ j, k j ⊗ₜ[ℝ] a j) := by
  constructor
  · intro α
    have h := additive_moments q hk fun j => a j α
    rw [h.1, h.2.1, map_sum (tensorChannel α)]
    simp only [tensorChannel_tmul]
  · rw [map_sum]
    exact sum_congr rfl fun j _ => by
      rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, queryEffect_eq]

/-! ### Proposition B.1 -/

/-- The vector `ξ_{q,ρ} = P(q^{1/2}) P(S^{-1/2}) ρ`. -/
noncomputable def readoutVec (q K ρ : J) : J := P (jsqrt q) (P (jisqrt (score J q K)) ρ)

omit [TraceForm J] in
/-- Proposition B.1 (readout by contraction): with `𝖬 = ∑ k_j ⊗ V_j ∈ J ⊗ W`,
`∑ ⟨ρ, E_j⟩ V_j = (⟨ξ_{q,ρ}, ·⟩ ⊗ id_W) 𝖬`. -/
theorem readout_contraction {W : Type*} [AddCommGroup W] [Module ℝ W] (q : J) (k : m → J) (ρ : J)
    (V : m → W) :
    ∑ j, ⟪ρ, queryEffect q k j⟫_ℝ • V j =
      TensorProduct.lid ℝ W (LinearMap.rTensor W (innerₛₗ ℝ (readoutVec q (∑ i, k i) ρ))
        (∑ j, k j ⊗ₜ[ℝ] V j)) := by
  rw [map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, queryEffect_eq, innerₛₗ_apply_apply,
    readoutVec, inner_P, inner_P]

omit [FiniteDimensional ℝ J] [EuclideanJordan J] [Fintype m] [TraceForm J] in
/-- Proposition B.1: the two quantities `K` and `𝖬` through which the sequence enters are additive
over blocks. -/
theorem tensorMoments_union [DecidableEq m] {W : Type*} [AddCommGroup W] [Module ℝ W] (k : m → J)
    (V : m → W) {B C : Finset m} (h : Disjoint B C) :
    ∑ j ∈ B ∪ C, k j = ∑ j ∈ B, k j + ∑ j ∈ C, k j ∧
      ∑ j ∈ B ∪ C, k j ⊗ₜ[ℝ] V j = ∑ j ∈ B, k j ⊗ₜ[ℝ] V j + ∑ j ∈ C, k j ⊗ₜ[ℝ] V j :=
  ⟨sum_union h, sum_union h⟩

/-! ### Proposition A.1 -/

/-- `|V| = (V²)^{1/2}`. -/
noncomputable def jabs (V : J) : J := jsqrt (V ∘ⱼ V)

/-- `V⁺ = (|V| + V) / 2`. -/
noncomputable def jpos (V : J) : J := (1 / 2 : ℝ) • (jabs V + V)

/-- `V⁻ = (|V| - V) / 2`. -/
noncomputable def jneg (V : J) : J := (1 / 2 : ℝ) • (jabs V - V)

section
omit [TraceForm J]
variable {ι : Type*} [Fintype ι]

lemma jabs_diag (F : Frame J ι) (a : ι → ℝ) : jabs (F.diag a) = F.diag fun i => |a i| := by
  rw [jabs, F.diag_mul, jsqrt_diag]
  congr 1; funext i; exact Real.sqrt_mul_self_eq_abs _

lemma jpos_diag (F : Frame J ι) (a : ι → ℝ) : jpos (F.diag a) = F.diag fun i => max (a i) 0 := by
  rw [jpos, jabs_diag, ← F.diag_add, ← F.diag_smul]
  congr 1; funext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rcases le_total 0 (a i) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

lemma jneg_diag (F : Frame J ι) (a : ι → ℝ) : jneg (F.diag a) = F.diag fun i => max (-a i) 0 := by
  rw [jneg, jabs_diag, ← F.diag_sub, ← F.diag_smul]
  congr 1; funext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rcases le_total 0 (a i) with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring

end

/-- The lift `ι(V) = (V⁺, V⁻)` in `J ⊕ J`. -/
noncomputable def signedLift (V : J) : PiLp 2 fun _ : Fin 2 => J := WithLp.toLp 2 ![jpos V, jneg V]

/-- The doubled effect `(E, E)` in `J ⊕ J`. -/
noncomputable def doubled (E : J) : PiLp 2 fun _ : Fin 2 => J := WithLp.toLp 2 fun _ => E

/-- Proposition A.1, the lift: `V^± ∈ Ω̄`, `V = V⁺ - V⁻`, `V⁺ ∘ V⁻ = 0`, `ι(V)` lies in the cone of
`J ⊕ J`, and `ι` is `Aut(J)`-equivariant. -/
theorem signed_lift (V : J) :
    jpos V ∈ cone J ∧ jneg V ∈ cone J ∧ V = jpos V - jneg V ∧ jpos V ∘ⱼ jneg V = 0 ∧
      signedLift V ∈ cone (PiLp 2 fun _ : Fin 2 => J) ∧
      ∀ g : JAut J, signedLift (g.1 V) = WithLp.toLp 2 ![g.1 (jpos V), g.1 (jneg V)] := by
  have h1 : jpos V ∈ cone J ∧ jneg V ∈ cone J ∧ jpos V ∘ⱼ jneg V = 0 := by
    obtain ⟨n, F, a, rfl⟩ := exists_frame V
    rw [jpos_diag, jneg_diag, F.diag_mem_cone, F.diag_mem_cone, F.diag_mul]
    refine ⟨fun i => le_max_right _ _, fun i => le_max_right _ _, ?_⟩
    rw [← zero_smul ℝ (e : J), ← F.diag_const]
    congr 1; funext i
    rcases le_total 0 (a i) with h | h
    · simp [max_eq_right (show -a i ≤ 0 by linarith)]
    · simp [max_eq_right h]
  refine ⟨h1.1, h1.2.1, by rw [jpos, jneg]; module, h1.2.2, ?_, fun g => ?_⟩
  · exact pi_mem_cone.2 fun i => by fin_cases i; exacts [h1.1, h1.2.1]
  · have h2 : jabs (g.1 V) = g.1 (jabs V) := by rw [jabs, jabs, g.map_jsqrt, g.map_mul]
    simp only [signedLift, jpos, jneg, h2, map_smul, map_add, map_sub]

/-- Proposition A.1, the doubled instrument: for effects `E_j` with `∑ E_j = e` the family
`(E_j, E_j)` is an effect family in `J ⊕ J`, its adjoint instrument maps `(ι(V_j))` to
`(∑ P(E_j^{1/2}) V_j⁺, ∑ P(E_j^{1/2}) V_j⁻)`, which lies in the cone, and the two components differ
by `∑ P(E_j^{1/2}) V_j`. -/
theorem doubled_instrument {E : m → J} (hE : ∀ j, E j ∈ cone J) (h1 : ∑ j, E j = e) (V : m → J) :
    (∀ j, doubled (E j) ∈ cone (PiLp 2 fun _ : Fin 2 => J)) ∧
      ∑ j, doubled (E j) = e ∧
      instrumentAdj (fun j => doubled (E j)) (WithLp.toLp 2 fun j => signedLift (V j)) =
        WithLp.toLp 2 ![∑ j, P (jsqrt (E j)) (jpos (V j)), ∑ j, P (jsqrt (E j)) (jneg (V j))] ∧
      instrumentAdj (fun j => doubled (E j)) (WithLp.toLp 2 fun j => signedLift (V j)) ∈
        cone (PiLp 2 fun _ : Fin 2 => J) ∧
      ∑ j, P (jsqrt (E j)) (jpos (V j)) - ∑ j, P (jsqrt (E j)) (jneg (V j)) =
        ∑ j, P (jsqrt (E j)) (V j) := by
  refine ⟨fun j => pi_mem_cone.2 fun _ => hE j, ?_, ?_, ?_, ?_⟩
  · refine PiLp.ext fun i => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact h1
  · refine PiLp.ext fun i => ?_
    rw [instrumentAdj_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have h2 : ∀ j, (P (jsqrt (doubled (E j))) (signedLift (V j))) i =
        P (jsqrt (E j)) (signedLift (V j) i) := fun j => by
      rw [pi_P_apply, pi_jsqrt_apply]; rfl
    refine (sum_congr rfl fun j _ => h2 j).trans ?_
    fin_cases i <;> rfl
  · exact instrumentAdj_positive _ fun j => (signed_lift (V j)).2.2.2.2.1
  · rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [← map_sub, ← (signed_lift (V j)).2.2.1]

end GibbsChart
