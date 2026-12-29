/-
"Beyond the Communication Map", Theorem 4.1(c) on the carrier `Sym(d)`: the intrinsic polar rotation
`Q` of two positive definite states, the lift `𝒰(q, K) = Ad(Q)` to `Aut(Sym(d))`, the factorization
`M_r M_w = U S^{1/2} Q V`, and when `Q` is the identity.
-/
import CommunicationTransport.Carrier
import CommunicationTransport.Orientation

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {q K G H Mr Mw Q R : Matrix n n ℝ}

/-! ### The intrinsic polar rotation -/

/-- The intrinsic polar rotation `Q = S^{-1/2} q^{1/2} K^{1/2}` of a pair of states
(Definition 4.2), `S = q^{1/2} K q^{1/2}`. -/
noncomputable def polarQ (q K : Matrix n n ℝ) : Matrix n n ℝ :=
  (root (interaction q K))⁻¹ * root q * root K

omit [DecidableEq n] in
lemma interaction_posDef (hq : q.PosDef) (hK : K.PosDef) : (interaction q K).PosDef :=
  posDef_conj_root hq hK

omit [DecidableEq n] in
/-- `S = M Mᵀ` for `M = q^{1/2} K^{1/2}`. -/
lemma root_mul_root_gram (hK : K.PosSemidef) :
    root q * root K * (root q * root K)ᵀ = interaction q K := by
  rw [transpose_mul, root_transpose, root_transpose, interaction]
  calc root q * root K * (root K * root q) = root q * (root K * root K) * root q := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [root_mul_root hK]

/-- The matrix polar decomposition `q^{1/2} K^{1/2} = S^{1/2} Q`. -/
theorem root_mul_polarQ (hq : q.PosDef) (hK : K.PosDef) :
    root (interaction q K) * polarQ q K = root q * root K := by
  rw [polarQ, Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_inv_of_posDef (root_posDef (interaction_posDef hq hK)), Matrix.one_mul]

/-- `Q` is the only matrix with `q^{1/2} K^{1/2} = S^{1/2} Q`. -/
lemma eq_polarQ (hq : q.PosDef) (hK : K.PosDef) (h : root q * root K = root (interaction q K) * R) :
    R = polarQ q K := by
  rw [polarQ, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    inv_mul_of_posDef (root_posDef (interaction_posDef hq hK)), Matrix.one_mul]

/-- Definition 4.2 and Theorem 4.1(c): `Q ∈ O(d)`. -/
theorem polarQ_mem (hq : q.PosDef) (hK : K.PosDef) : polarQ q K ∈ orthogonalGroup n ℝ := by
  have hS := root_posDef (interaction_posDef hq hK)
  rw [mem_orthogonalGroup_iff]
  set s := root (interaction q K)
  have h1 : (s⁻¹)ᵀ = s⁻¹ := by rw [transpose_nonsing_inv, root_transpose]
  have h2 : polarQ q K * (polarQ q K)ᵀ = s⁻¹ * (root q * root K * (root q * root K)ᵀ) * s⁻¹ := by
    rw [polarQ, Matrix.mul_assoc s⁻¹, transpose_mul (s⁻¹), h1]
    simp only [Matrix.mul_assoc]
  rw [h2, root_mul_root_gram hK.posSemidef, ← root_mul_root (interaction_posDef hq hK).posSemidef]
  calc s⁻¹ * (s * s) * s⁻¹ = (s⁻¹ * s) * (s * s⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [inv_mul_of_posDef hS, mul_inv_of_posDef hS, Matrix.one_mul]

/-- For positive definite states `Q` is the orientation of `q^{1/2} K^{1/2}`. -/
lemma polarQ_eq_orientation (hq : q.PosDef) (hK : K.PosDef) :
    polarQ q K = orientation (root q * root K) := by
  refine (eq_polarQ hq hK ?_).symm
  conv_lhs => rw [← root_mul_orientation (root q * root K)]
  rw [root_mul_root_gram hK.posSemidef]

omit [DecidableEq n] in
lemma interaction_smul {μ ν : ℝ} (hμ : 0 ≤ μ) (hq : q.PosSemidef) :
    interaction (μ • q) (ν • K) = (μ * ν) • interaction q K := by
  rw [interaction, interaction, root_smul hq hμ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [mul_left_comm, Real.mul_self_sqrt hμ, mul_comm]

/-- The polar rotation does not see scale: `Q(μq, νK) = Q(q, K)`. In particular the raw Grams and
the Gram states have the same `Q`. -/
theorem polarQ_smul (hq : q.PosDef) (hK : K.PosDef) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    polarQ (μ • q) (ν • K) = polarQ q K := by
  symm
  refine eq_polarQ (hq.smul hμ) (hK.smul hν) ?_
  rw [interaction_smul hμ.le hq.posSemidef, root_smul hq.posSemidef hμ.le,
    root_smul hK.posSemidef hν.le, root_smul (interaction_posDef hq hK).posSemidef (by positivity),
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, root_mul_polarQ hq hK, smul_smul,
    Real.sqrt_mul hμ.le]

omit [DecidableEq n] in
lemma state_posDef [Nonempty n] (hq : q.PosDef) : (state q).PosDef :=
  hq.smul (inv_pos.2 hq.trace_pos)

/-- `Q` of the raw Grams is `Q` of the Gram states. -/
theorem polarQ_state [Nonempty n] (hG : G.PosDef) (hH : H.PosDef) :
    polarQ (state G) (state H) = polarQ G H :=
  polarQ_smul hG hH (inv_pos.2 hG.trace_pos) (inv_pos.2 hH.trace_pos)

/-! ### Theorem 4.1(c), the lift to `Aut(Sym(d))` -/

/-- `q^{1/2}` as an element of `Sym(d)`. -/
noncomputable def symRoot (q : Matrix n n ℝ) : Sym n := ⟨root q, root_transpose q⟩

/-- `q^{-1/2}` as an element of `Sym(d)`. -/
noncomputable def symRootInv (q : Matrix n n ℝ) : Sym n :=
  ⟨(root q)⁻¹, by rw [mem_Sym, transpose_nonsing_inv, root_transpose]⟩

/-- Equation (4): `𝒰(q, K) = P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})`. -/
noncomputable def transporter (q K : Matrix n n ℝ) : Module.End ℝ (Sym n) :=
  Jordan.P (symRootInv (interaction q K)) * Jordan.P (symRoot q) * Jordan.P (symRoot K)

/-- `Ad(R) x = R x Rᵀ` on `Sym(d)`. -/
def Ad (R : Matrix n n ℝ) : Module.End ℝ (Sym n) where
  toFun x := ⟨R * x.1 * Rᵀ, by
    rw [mem_Sym, transpose_mul, transpose_mul, transpose_transpose, Sym.transpose_coe,
      Matrix.mul_assoc]⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

lemma coe_Ad (R : Matrix n n ℝ) (x : Sym n) : (Ad R x : Matrix n n ℝ) = R * x.1 * Rᵀ := rfl

/-- Theorem 4.1(c), equation (4) on `Sym(d)`: `𝒰(q, K)` is an automorphism of the Jordan algebra,
`P(q^{1/2}) P(K^{1/2}) = P(S^{1/2}) 𝒰(q, K)`, and `𝒰(q, K) = Ad(Q)`. -/
theorem transporter_spec (hq : q.PosDef) (hK : K.PosDef) :
    Jordan.IsAut (transporter q K) ∧
    Jordan.P (symRoot q) * Jordan.P (symRoot K) =
      Jordan.P (symRoot (interaction q K)) * transporter q K ∧
    transporter q K = Ad (polarQ q K) := by
  have hS := interaction_posDef hq hK
  have h1 : symRoot (interaction q K) * symRoot (interaction q K) =
      Jordan.P (symRoot q) (symRoot K * symRoot K) := by
    refine Subtype.ext ?_
    rw [Sym.coe_P, Sym.coe_mul, Sym.coe_mul]
    change (1 / 2 : ℝ) • (root (interaction q K) * root (interaction q K) +
      root (interaction q K) * root (interaction q K)) =
        root q * ((1 / 2 : ℝ) • (root K * root K + root K * root K)) * root q
    rw [root_mul_root hS.posSemidef, root_mul_root hK.posSemidef, ← two_smul ℝ, ← two_smul ℝ K,
      smul_smul, smul_smul]
    norm_num [interaction]
  have h2 : Jordan.P (symRootInv (interaction q K)) * Jordan.P (symRoot (interaction q K)) = 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [Module.End.mul_apply, Sym.coe_P, Sym.coe_P]
    change (root (interaction q K))⁻¹ * (root (interaction q K) * x.1 * root (interaction q K)) *
      (root (interaction q K))⁻¹ = x.1
    set s := root (interaction q K)
    calc s⁻¹ * (s * x.1 * s) * s⁻¹ = (s⁻¹ * s) * x.1 * (s * s⁻¹) := by simp only [Matrix.mul_assoc]
      _ = x.1 := by
        rw [inv_mul_of_posDef (root_posDef hS), mul_inv_of_posDef (root_posDef hS),
          Matrix.one_mul, Matrix.mul_one]
  have h3 := Jordan.polar_lift h1 h2
  refine ⟨h3.1, h3.2, LinearMap.ext fun x => Subtype.ext ?_⟩
  rw [transporter, Module.End.mul_apply, Module.End.mul_apply, Sym.coe_P, Sym.coe_P, Sym.coe_P,
    coe_Ad]
  change (root (interaction q K))⁻¹ * (root q * (root K * x.1 * root K) * root q) *
    (root (interaction q K))⁻¹ = _
  rw [polarQ, transpose_mul, transpose_mul, root_transpose, root_transpose, transpose_nonsing_inv,
    root_transpose]
  simp only [Matrix.mul_assoc]

/-- Remark 4.1: if the state `K` is not invertible, then `P(K^{1/2})` is not injective on `Sym(d)`,
so it is not an element of the structure group. -/
theorem not_injective_P_root (hK : K.PosSemidef) (hK' : ¬K.PosDef) :
    ¬Function.Injective (Jordan.P (symRoot K)) := by
  obtain ⟨X, hX, hX0, h⟩ := exists_conj_root_eq_zero hK hK'
  intro hinj
  have h1 : (⟨X, hX⟩ : Sym n) = 0 := by
    refine hinj (Subtype.ext ?_)
    rw [map_zero, Sym.coe_P]
    exact h
  exact hX0 (congrArg Subtype.val h1)

/-! ### Theorem 4.1(c), the composite `M_r M_w` -/

/-- The reader's fiber orientation `U`, with `M = U G^{1/2}`. -/
noncomputable def readerOrientation (M : Matrix n n ℝ) : Matrix n n ℝ := (orientation Mᵀ)ᵀ

lemma readerOrientation_mul_root (M : Matrix n n ℝ) :
    readerOrientation M * root (readerGram M) = M := by
  have h := congrArg transpose (root_mul_orientation Mᵀ)
  rw [transpose_mul, root_transpose, transpose_transpose] at h
  exact h

lemma transpose_mem_orthogonalGroup (hR : R ∈ orthogonalGroup n ℝ) :
    Rᵀ ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_transpose]
  exact mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hR)

lemma writerGram_posDef (hM : IsUnit Mw) : (writerGram Mw).PosDef := by
  have h := posDef_conj PosDef.one hM
  rwa [Matrix.mul_one] at h

lemma readerGram_posDef (hM : IsUnit Mr) : (readerGram Mr).PosDef := by
  have h := writerGram_posDef (Mw := Mrᵀ) ((isUnit_transpose Mr).2 hM)
  rwa [writerGram, transpose_transpose] at h

/-- Theorem 4.1(c), the three orthogonal factors of the composite: for an invertible reader and
writer, `M_r M_w = U S^{1/2} Q V` with `S = G^{1/2} H G^{1/2}`, the fiber orientations `U`, `V` and
the intrinsic polar rotation `Q` of the pair of Grams, all three orthogonal. -/
theorem composite_factorization (hr : IsUnit Mr) (hw : IsUnit Mw) :
    Mr * Mw = readerOrientation Mr * root (interaction (readerGram Mr) (writerGram Mw)) *
      polarQ (readerGram Mr) (writerGram Mw) * orientation Mw ∧
    readerOrientation Mr ∈ orthogonalGroup n ℝ ∧
    polarQ (readerGram Mr) (writerGram Mw) ∈ orthogonalGroup n ℝ ∧
    orientation Mw ∈ orthogonalGroup n ℝ := by
  have hG := readerGram_posDef hr
  have hH := writerGram_posDef hw
  refine ⟨?_, ?_, polarQ_mem hG hH, orientation_mem_orthogonalGroup hH⟩
  · rw [Matrix.mul_assoc (readerOrientation Mr), root_mul_polarQ hG hH, ← Matrix.mul_assoc,
      readerOrientation_mul_root, Matrix.mul_assoc]
    congr 1
    exact (root_mul_orientation Mw).symm
  · refine transpose_mem_orthogonalGroup (orientation_mem_orthogonalGroup ?_)
    rwa [writerGram, transpose_transpose]

/-- The Frobenius norm is bi-orthogonally invariant. -/
theorem frobSq_orthogonal {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) (A : Matrix n n ℝ) : frobSq (U * A * V) = frobSq A := by
  rw [← trace_writerGram, writerGram, transpose_mul, transpose_mul]
  calc trace (U * A * V * (Vᵀ * (Aᵀ * Uᵀ))) = trace (U * (A * (V * Vᵀ) * Aᵀ) * Uᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = trace (Uᵀ * U * (A * Aᵀ)) := by
        rw [(mem_orthogonalGroup_iff _ _).1 hV, Matrix.mul_one, trace_mul_comm, Matrix.mul_assoc]
    _ = frobSq A := by
        rw [mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hU), Matrix.one_mul]
        exact trace_writerGram A

/-- Theorem 4.1(c), "reads none of the three orthogonal factors": if `U`, `Q`, `V` are replaced by
any other orthogonal matrices, `‖U S^{1/2} Q V‖_F² = tr S` does not change. -/
theorem frobSq_composite {S U V : Matrix n n ℝ} (hS : S.PosSemidef) (hU : U ∈ orthogonalGroup n ℝ)
    (hR : R ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ) :
    frobSq (U * root S * R * V) = trace S := by
  rw [Matrix.mul_assoc _ R, frobSq_orthogonal hU (mul_mem hR hV), ← trace_writerGram, writerGram,
    root_transpose, root_mul_root hS]

/-! ### When `Q` is the identity -/

/-- Theorem 4.1(c): `Q = I` if and only if the two states commute. -/
theorem polarQ_eq_one_iff (hq : q.PosDef) (hK : K.PosDef) : polarQ q K = 1 ↔ Commute q K := by
  rw [← commute_root_iff hq.posSemidef hK.posSemidef]
  constructor
  · intro h
    have h1 := root_mul_polarQ hq hK
    rw [h, Matrix.mul_one] at h1
    have h2 := congrArg transpose h1
    rw [root_transpose, transpose_mul, root_transpose, root_transpose, h1] at h2
    exact h2
  · intro h
    refine (eq_polarQ hq hK ?_).symm
    rw [Matrix.mul_one]
    symm
    have h1 : root q * root K = root (root q) * root K * root (root q) := by
      rw [(commute_root h).eq, Matrix.mul_assoc, root_mul_root (root_posSemidef q), h.eq]
    refine root_eq ?_ ?_
    · rw [h1]; exact posSemidef_conj_symm (root_posSemidef K) (root_transpose _)
    · rw [← root_mul_root_gram hK.posSemidef, transpose_mul, root_transpose, root_transpose, ← h.eq]

/-- `Q = I` if and only if the blocks `E_a K E_b` vanish for the spectral idempotents of `q` with
`a ≠ b`. -/
theorem polarQ_eq_one_iff_blocks (hq : q.PosDef) (hK : K.PosDef) : polarQ q K = 1 ↔
    ∀ a ∈ spec q, ∀ b ∈ spec q, a ≠ b → specProj q a * K * specProj q b = 0 := by
  rw [polarQ_eq_one_iff hq hK, commute_iff_blocks (transpose_of_posDef hq)]

/-- On `Sym(d)` the off-diagonal Peirce component is `K_ab = E_a K E_b + E_b K E_a`. -/
lemma Sym.coe_peirce (E F x : Sym n) :
    (Jordan.peirce E F x : Matrix n n ℝ) = E.1 * x.1 * F.1 + F.1 * x.1 * E.1 := by
  have h : (Jordan.peirce E F x : Matrix n n ℝ) =
      (Jordan.P (E + F) x).1 - (Jordan.P E x).1 - (Jordan.P F x).1 := rfl
  rw [h, Sym.coe_P, Sym.coe_P, Sym.coe_P, Submodule.coe_add]
  noncomm_ring

/-- The spectral idempotent of `q` for the value `γ`, as an element of `Sym(d)`. -/
noncomputable def specSym (hq : qᵀ = q) (γ : ℝ) : Sym n := ⟨specProj q γ, specProj_transpose hq γ⟩

/-- Theorem 4.1(c): `Q = I` if and only if the off-diagonal components `K_ab`, `a ≠ b`, of part (b)
vanish, the Peirce components of `K` for the spectral idempotents of `q`. -/
theorem polarQ_eq_one_iff_peirce (hq : q.PosDef) (hK : K.PosDef) : polarQ q K = 1 ↔
    ∀ a ∈ spec q, ∀ b ∈ spec q, a ≠ b →
      Jordan.peirce (specSym (transpose_of_posDef hq) a) (specSym (transpose_of_posDef hq) b)
        ⟨K, transpose_of_posDef hK⟩ = 0 := by
  have hqt := transpose_of_posDef hq
  rw [polarQ_eq_one_iff_blocks hq hK]
  constructor
  · intro h a ha b hb hab
    refine Subtype.ext ?_
    rw [Sym.coe_peirce]
    change specProj q a * K * specProj q b + specProj q b * K * specProj q a = 0
    rw [h a ha b hb hab, h b hb a ha hab.symm, add_zero]
  · intro h a ha b hb hab
    have h1 : specProj q a * K * specProj q b + specProj q b * K * specProj q a = 0 := by
      have := congrArg Subtype.val (h a ha b hb hab)
      rwa [Sym.coe_peirce] at this
    calc specProj q a * K * specProj q b
        = specProj q a * (specProj q a * K * specProj q b + specProj q b * K * specProj q a) *
            specProj q b := by
          have e1 := specProj_mul_self hqt a
          have e2 := specProj_mul_self hqt b
          have e3 := specProj_mul_of_ne hqt hab
          calc _ = specProj q a * specProj q a * K * (specProj q b * specProj q b) +
                specProj q a * specProj q b * K * specProj q a * specProj q b := by
                rw [e1, e2, e3]; simp
            _ = _ := by noncomm_ring
      _ = 0 := by rw [h1]; simp

omit [DecidableEq n] in
/-- `tr(q^{1/2} K^{1/2}) > 0`. -/
lemma trace_root_mul_root_pos [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) :
    0 < trace (root q * root K) := by
  have h1 := (posDef_conj_root (root_posDef hq) (root_posDef hK)).trace_pos
  rwa [trace_mul_comm, ← Matrix.mul_assoc, root_mul_root (root_posSemidef q)] at h1

/-- The representative `-I` does not occur. -/
theorem polarQ_ne_neg_one [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) : polarQ q K ≠ -1 := by
  intro h
  have h1 := root_mul_polarQ hq hK
  have h2 := trace_root_mul_root_pos hq hK
  rw [← h1, h, Matrix.mul_neg, Matrix.mul_one, trace_neg] at h2
  have h3 := (root_posDef (interaction_posDef hq hK)).trace_pos
  linarith

/-- If `A X Aᵀ = B X Bᵀ` for all symmetric `X`, then `A = B` or `A = -B`. -/
lemma eq_or_eq_neg_of_Ad {A B : Matrix n n ℝ} (h : Ad A = Ad B) : A = B ∨ A = -B := by
  -- on `X = v vᵀ` the hypothesis says `(Av)(Av)ᵀ = (Bv)(Bv)ᵀ`
  have h1 : ∀ (v : n → ℝ) (i j : n), (A *ᵥ v) i * (A *ᵥ v) j = (B *ᵥ v) i * (B *ᵥ v) j := by
    intro v i j
    have hv : (vecMulVec v v)ᵀ = vecMulVec v v := by
      ext i j; simp [vecMulVec_apply, mul_comm]
    have h2 := congrArg Subtype.val (LinearMap.congr_fun h ⟨vecMulVec v v, hv⟩)
    have h3 : ∀ C : Matrix n n ℝ, C * vecMulVec v v * Cᵀ = vecMulVec (C *ᵥ v) (C *ᵥ v) := by
      intro C; rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
    rw [coe_Ad, coe_Ad, h3, h3] at h2
    simpa [vecMulVec_apply] using congrFun (congrFun h2 i) j
  -- polarized: `A_ik A_jl + A_il A_jk = B_ik B_jl + B_il B_jk`
  have h4 : ∀ i j k l, A i k * A j l + A i l * A j k = B i k * B j l + B i l * B j k := by
    intro i j k l
    have e1 := h1 (Pi.single k 1 + Pi.single l 1) i j
    have e2 := h1 (Pi.single k 1) i j
    have e3 := h1 (Pi.single l 1) i j
    simp only [mulVec_add, mulVec_single_one, Pi.add_apply, col_apply] at e1 e2 e3
    linarith
  have h5 : ∀ i j k, A i k * A j k = B i k * B j k := fun i j k => by linarith [h4 i j k k]
  by_cases hA : A = 0
  · left
    subst hA
    ext i k
    have := h5 i i k
    rw [Matrix.zero_apply, mul_zero] at this
    rw [Matrix.zero_apply]
    exact (mul_self_eq_zero.1 this.symm).symm
  · obtain ⟨i, k, hik⟩ : ∃ i k, A i k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hA (ext fun i j => hc i j)
    -- all products with `A i k` are determined, up to the sign of `B i k`
    have h6 : A i k = B i k ∨ A i k = -B i k := mul_self_eq_mul_self_iff.1 (h5 i i k)
    have h7 : ∀ j, A i k * A j k = B i k * B j k := fun j => h5 i j k
    have h8 : ∀ l, A i k * A i l = B i k * B i l := fun l => by linarith [h4 i i k l]
    rcases h6 with h6 | h6
    · left
      ext j l
      have e1 : A j k = B j k := mul_left_cancel₀ hik (by rw [h7, h6])
      have e2 : A i l = B i l := mul_left_cancel₀ hik (by rw [h8, h6])
      have e3 := h4 i j k l
      rw [e1, e2] at e3
      exact mul_left_cancel₀ hik (by rw [h6] at e3 ⊢; linarith)
    · right
      ext j l
      have e1 : A j k = -B j k := mul_left_cancel₀ hik (by rw [h7, h6]; ring)
      have e2 : A i l = -B i l := mul_left_cancel₀ hik (by rw [h8, h6]; ring)
      have e3 := h4 i j k l
      rw [e1, e2] at e3
      refine mul_left_cancel₀ hik ?_
      rw [Matrix.neg_apply]
      rw [h6] at e3 ⊢
      linarith

lemma Ad_neg (R : Matrix n n ℝ) : Ad (-R) = Ad R := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [coe_Ad, coe_Ad]; simp

lemma Ad_one : Ad (1 : Matrix n n ℝ) = 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [coe_Ad]; simp

/-- `R` and `-R` induce the same automorphism, and only they do: `Ad(R) = Ad(R')` iff `[R] = [R']`
in `O(d)/{±I}`. -/
theorem Ad_eq_iff {R' : Matrix n n ℝ} : Ad R = Ad R' ↔ R = R' ∨ R = -R' :=
  ⟨eq_or_eq_neg_of_Ad, by rintro (rfl | rfl); exacts [rfl, Ad_neg _]⟩

/-- Theorem 4.1(c), "at the level of `Aut(J)`": `𝒰(q, K)` is the identity iff `Q = ±I`, and because
`Q = -I` does not occur, iff the states commute. -/
theorem transporter_eq_one_iff [Nonempty n] (hq : q.PosDef) (hK : K.PosDef) :
    (transporter q K = 1 ↔ polarQ q K = 1 ∨ polarQ q K = -1) ∧
    (transporter q K = 1 ↔ Commute q K) := by
  have h1 : transporter q K = 1 ↔ polarQ q K = 1 ∨ polarQ q K = -1 := by
    rw [(transporter_spec hq hK).2.2, ← Ad_one, Ad_eq_iff]
  refine ⟨h1, ?_⟩
  rw [h1, or_iff_left (polarQ_ne_neg_one hq hK), polarQ_eq_one_iff hq hK]

end CommunicationTransport
