/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.3 (the independence of the pair words) and Appendix D, the witnesses `W₁` and `W₂`.

At the integer points of the paper the determinants of the diagonal blocks of the Jacobian are
computed over `ℤ` in the kernel, with the certificate `det_cert'`. The determinants are the printed
numbers `4520192/3` for the ten words of a pair and `67109845982021353472/243` for the twenty-one
words of a triple. A minor of the Jacobian is an analytic (polynomial) function, so the words are
independent on an open dense set of full measure.
-/
import AlbertPairChannels.Words
import AlbertPairChannels.AnalyticPolar

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### Blocks of the Jacobian at integer points -/

/-- The certificate for the determinant of an integer matrix `A`: `T` is lower triangular, `S` lower
triangular with `1` on the diagonal, and `T * (A * S) = U` is upper triangular. -/
lemma det_cert' {n : ℕ} {T A A' S U : Matrix (Fin n) (Fin n) ℤ} {d : ℤ} (hA : A = A')
    (h : T * (A' * S) = U) (hT : ∀ p : Fin n × Fin n, ¬ p.1 < p.2 ∨ T p.1 p.2 = 0)
    (hS : ∀ p : Fin n × Fin n, ¬ p.1 < p.2 ∨ S p.1 p.2 = 0) (hS1 : ∀ i, S i i = 1)
    (hU : ∀ p : Fin n × Fin n, ¬ p.2 < p.1 ∨ U p.1 p.2 = 0)
    (h0 : ∏ i, T i i ≠ 0) (hd : ∏ i, U i i = (∏ i, T i i) * d) : A.det = d := by
  have h1 := det_cert h (fun i j hij => (hT (i, j)).resolve_left (not_not.2 hij))
    fun i j hij => (hU (i, j)).resolve_left (not_not.2 hij)
  have h2 : S.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular S fun i j hij =>
      (hS (i, j)).resolve_left (not_not.2 hij)]
    exact prod_eq_one fun i _ => hS1 i
  rw [Matrix.det_mul, h2, mul_one, hd] at h1
  rw [hA]
  exact mul_left_cancel₀ h0 h1

/-- The integer rows of the gradients of `w3`. -/
def gz3 (x : JZ) : Fin 3 → JZ := ![.one, (JZ.one.smul x.tr).add (x.smul (-1)), x.sharp]

/-- The integer rows of the gradients of `w7`: the two mixed cubic rows are multiplied by `3`. -/
def gz7 (x y : JZ) : Fin 7 → JZ := ![.one, (JZ.one.smul x.tr).add (x.smul (-1)), x.sharp,
  y, x.cross y, y.sharp, x.cross y.sharp]

/-- The integer rows of the gradients of `w11`: the four mixed cubic rows are multiplied by `3`. -/
def gz11 (x y z : JZ) : Fin 11 → JZ := ![.one, (JZ.one.smul x.tr).add (x.smul (-1)), x.sharp,
  y, x.cross y, y.sharp, x.cross y.sharp, z, x.cross z, z.sharp, x.cross z.sharp]

/-- The factors `1/3` of the mixed cubic rows. -/
noncomputable def s7 : Fin 7 → ℝ := ![1, 1, 1, 1, 1 / 3, 1 / 3, 1]

/-- The factors `1/3` of the mixed cubic rows. -/
noncomputable def s11 : Fin 11 → ℝ := ![1, 1, 1, 1, 1 / 3, 1 / 3, 1, 1, 1 / 3, 1 / 3, 1]

/-- The packed basis vector with the zero-based number `n`. -/
noncomputable def pb (n : ℕ) : J := JZ.toJ (JZ.unit n)

/-- The integer block with the rows `g` and the packed columns `c`; the entries are the derivatives
in the direction of the packed basis vectors. -/
def blockZ {m n : ℕ} (g : Fin m → JZ) (c : Fin n → ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (g i).dot (JZ.unit (c j))

/-- The block with the rows `g` and the packed columns `c`. -/
noncomputable def blockR {m n : ℕ} (g : Fin m → J) (c : Fin n → ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪g i, pb (c j)⟫

lemma toJ_adj (x : JZ) :
    tr x.toJ • (1 : J) - x.toJ = ((JZ.one.smul x.tr).add (x.smul (-1))).toJ := by
  rw [JZ.toJ_add, JZ.toJ_smul, JZ.toJ_smul, JZ.toJ_one, JZ.tr_toJ]; push_cast; module

lemma toJ_sharps (x y : JZ) : cross x.toJ (sharp y.toJ) = (x.cross y.sharp).toJ := by
  rw [JZ.toJ_cross, JZ.toJ_sharp]

lemma toJ_g3 (x : JZ) (i : Fin 3) : g3 x.toJ i = (gz3 x i).toJ := by
  fin_cases i
  exacts [JZ.toJ_one.symm, toJ_adj x, (JZ.toJ_sharp x).symm]

lemma eq_one_smul' {a b : J} (h : a = b) : a = (1 : ℝ) • b := by rw [h, one_smul]

lemma toJ_g7 (x y : JZ) (i : Fin 7) : g7 x.toJ y.toJ i = s7 i • (gz7 x y i).toJ := by
  fin_cases i
  exacts [eq_one_smul' JZ.toJ_one.symm, eq_one_smul' (toJ_adj x),
    eq_one_smul' (JZ.toJ_sharp x).symm, eq_one_smul' rfl,
    congrArg (_ • ·) (JZ.toJ_cross x y).symm, congrArg (_ • ·) (JZ.toJ_sharp y).symm,
    eq_one_smul' (toJ_sharps x y)]

lemma toJ_g11 (x y z : JZ) (i : Fin 11) :
    g11 x.toJ y.toJ z.toJ i = s11 i • (gz11 x y z i).toJ := by
  fin_cases i
  exacts [eq_one_smul' JZ.toJ_one.symm, eq_one_smul' (toJ_adj x),
    eq_one_smul' (JZ.toJ_sharp x).symm, eq_one_smul' rfl,
    congrArg (_ • ·) (JZ.toJ_cross x y).symm, congrArg (_ • ·) (JZ.toJ_sharp y).symm,
    eq_one_smul' (toJ_sharps x y), eq_one_smul' rfl,
    congrArg (_ • ·) (JZ.toJ_cross x z).symm, congrArg (_ • ·) (JZ.toJ_sharp z).symm,
    eq_one_smul' (toJ_sharps x z)]

lemma det_blockR {n : ℕ} {g : Fin n → J} {s : Fin n → ℝ} {z : Fin n → JZ}
    (h : ∀ i, g i = s i • (z i).toJ) (c : Fin n → ℕ) :
    (blockR g c).det = (∏ i, s i) * ((blockZ z c).det : ℝ) := by
  have e : blockR g c = Matrix.of fun i j => s i * ((blockZ z c).map (Int.castRingHom ℝ)) i j :=
    Matrix.ext fun i j => by
      change ⟪g i, pb (c j)⟫ = s i * (((z i).dot (JZ.unit (c j)) : ℤ) : ℝ)
      rw [h, inner_smul_left, pb, JZ.inner_toJ]; rfl
  rw [e, Matrix.det_mul_column]
  exact congrArg _ (RingHom.map_det (Int.castRingHom ℝ) (blockZ z c)).symm

lemma prod_s7 : ∏ i, s7 i = 1 / 9 := by simp [Fin.prod_univ_succ, s7]; norm_num
lemma prod_s11 : ∏ i, s11 i = 1 / 81 := by simp [Fin.prod_univ_succ, s11]; norm_num

lemma det_g3 (x : JZ) (c : Fin 3 → ℕ) :
    (blockR (g3 x.toJ) c).det = ((blockZ (gz3 x) c).det : ℝ) := by
  rw [det_blockR (s := fun _ => 1) (fun i => by rw [toJ_g3, one_smul]) c, prod_const_one, one_mul]

lemma det_g7 (x y : JZ) (c : Fin 7 → ℕ) :
    (blockR (g7 x.toJ y.toJ) c).det = 1 / 9 * ((blockZ (gz7 x y) c).det : ℝ) := by
  rw [det_blockR (toJ_g7 x y) c, prod_s7]

lemma det_g11 (x y z : JZ) (c : Fin 11 → ℕ) :
    (blockR (g11 x.toJ y.toJ z.toJ) c).det = 1 / 81 * ((blockZ (gz11 x y z) c).det : ℝ) := by
  rw [det_blockR (toJ_g11 x y z) c, prod_s11]

/-- Rows are independent if a square block is regular. -/
lemma independent_of_det {n : ℕ} {g : Fin n → J} {c : Fin n → ℕ} (h : (blockR g c).det ≠ 0) :
    LinearIndependent ℝ g := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h1 : Matrix.vecMul a (blockR g c) = 0 := funext fun j => by
    have h2 := congrArg (fun x => ⟪x, pb (c j)⟫) ha
    simp only [sum_inner, inner_smul_left, inner_zero_left] at h2
    exact h2
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h h1)

/-! ### The Jacobians -/

/-- The minor of the Jacobian of the ten pair words with the packed columns `c` of `q` and `c'` of
`p`. -/
noncomputable def pairMinor (x : J × J) (c : Fin 3 → ℕ) (c' : Fin 7 → ℕ) :
    Matrix (Fin 3 ⊕ Fin 7) (Fin 3 ⊕ Fin 7) ℝ :=
  Matrix.of fun i j => dPair x i (Sum.elim (fun k => (0, pb (c k))) (fun k => (pb (c' k), 0)) j)

/-- The minor of the Jacobian of the twenty-one triple words with the packed columns `c` of `r`,
`c'` of `q` and `c''` of `p`. -/
noncomputable def tripleMinor (x : J × J × J) (c : Fin 3 → ℕ) (c' : Fin 7 → ℕ)
    (c'' : Fin 11 → ℕ) :
    Matrix (Fin 3 ⊕ Fin 7 ⊕ Fin 11) (Fin 3 ⊕ Fin 7 ⊕ Fin 11) ℝ :=
  Matrix.of fun i j => dTriple x i (Sum.elim (fun k => (0, 0, pb (c k)))
    (Sum.elim (fun k => (0, pb (c' k), 0)) (fun k => (pb (c'' k), 0, 0))) j)

/-- The pair minor is block triangular. -/
theorem det_pairMinor (x : J × J) (c : Fin 3 → ℕ) (c' : Fin 7 → ℕ) :
    (pairMinor x c c').det = (blockR (g3 x.2) c).det * (blockR (g7 x.1 x.2) c').det := by
  have e : pairMinor x c c' = Matrix.fromBlocks (blockR (g3 x.2) c) 0
      (Matrix.of fun i j => pairMinor x c c' (.inr i) (.inl j)) (blockR (g7 x.1 x.2) c') := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact dPair_inl _ _ _
    · exact (dPair_inl _ _ _).trans (inner_zero_right _)
    · rfl
    · refine (dPair_inr _ _ _).trans ?_
      change ⟪g7 x.1 x.2 i, pb (c' j)⟫ + ⟪h7 x.1 x.2 i, (0 : J)⟫ = _
      rw [inner_zero_right, add_zero]; rfl
  rw [e, Matrix.det_fromBlocks_zero₁₂]

/-- The triple minor is block triangular: the factorization of Appendix D. -/
theorem det_tripleMinor (x : J × J × J) (c : Fin 3 → ℕ) (c' : Fin 7 → ℕ) (c'' : Fin 11 → ℕ) :
    (tripleMinor x c c' c'').det = (blockR (g3 x.2.2) c).det *
      ((blockR (g7 x.2.1 x.2.2) c').det * (blockR (g11 x.1 x.2.1 x.2.2) c'').det) := by
  have e : tripleMinor x c c' c'' = Matrix.fromBlocks (blockR (g3 x.2.2) c) 0
      (Matrix.of fun i j => tripleMinor x c c' c'' (.inr i) (.inl j))
      (Matrix.fromBlocks (blockR (g7 x.2.1 x.2.2) c') 0
        (Matrix.of fun i j => tripleMinor x c c' c'' (.inr (.inr i)) (.inr (.inl j)))
        (blockR (g11 x.1 x.2.1 x.2.2) c'')) := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j
    · exact dTriple_inl _ _ _
    · exact (dTriple_inl _ _ _).trans (inner_zero_right _)
    · exact (dTriple_inl _ _ _).trans (inner_zero_right _)
    · rfl
    · refine (dTriple_inm _ _ _).trans ?_
      change ⟪g7 x.2.1 x.2.2 i, pb (c' j)⟫ + ⟪h7 x.2.1 x.2.2 i, (0 : J)⟫ = _
      rw [inner_zero_right, add_zero]; rfl
    · refine (dTriple_inm _ _ _).trans ?_
      change ⟪g7 x.2.1 x.2.2 i, (0 : J)⟫ + ⟪h7 x.2.1 x.2.2 i, (0 : J)⟫ = 0
      rw [inner_zero_right, inner_zero_right, add_zero]
    · rfl
    · rfl
    · refine (dTriple_inr _ _ _).trans ?_
      change ⟪g11 x.1 x.2.1 x.2.2 i, pb (c'' j)⟫ + ⟪h11 x.1 x.2.1 i, (0 : J)⟫ +
        ⟪k11 x.1 x.2.2 i, (0 : J)⟫ = _
      rw [inner_zero_right, inner_zero_right, add_zero, add_zero]; rfl
  rw [e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]

lemma dPair_of_det {x : J × J} {c : Fin 3 → ℕ} {c' : Fin 7 → ℕ} (h : (pairMinor x c c').det ≠ 0) :
    LinearIndependent ℝ (dPair x) := by
  rw [det_pairMinor] at h
  exact dPair_independent (independent_of_det (left_ne_zero_of_mul h))
    (independent_of_det (right_ne_zero_of_mul h))

lemma dTriple_of_det {x : J × J × J} {c : Fin 3 → ℕ} {c' : Fin 7 → ℕ} {c'' : Fin 11 → ℕ}
    (h : (tripleMinor x c c' c'').det ≠ 0) : LinearIndependent ℝ (dTriple x) := by
  rw [det_tripleMinor] at h
  have h1 := right_ne_zero_of_mul h
  exact dTriple_independent (independent_of_det (left_ne_zero_of_mul h))
    (independent_of_det (left_ne_zero_of_mul h1)) (independent_of_det (right_ne_zero_of_mul h1))

/-! ### The minors are analytic -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : E → J} {x : E}

lemma an_sharp (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => sharp (f y)) x := by
  simp only [sharp_eq, sig]
  have h1 := an_mul hf hf
  have h2 := an_lin tr hf
  exact (h1.sub (h2.smul hf)).add
    ((((h2.pow 2).sub (an_lin tr h1)).div_const).smul analyticAt_const)

lemma an_cross (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => cross (f y) (g y)) x :=
  ((an_sharp (hf.add hg)).sub (an_sharp hf)).sub (an_sharp hg)

lemma an_third (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => (1 / 3 : ℝ) • f y) x :=
  an_lin ((1 / 3 : ℝ) • LinearMap.id) hf

lemma an_g3 (hf : AnalyticAt ℝ f x) (i : Fin 3) : AnalyticAt ℝ (fun y => g3 (f y) i) x := by
  fin_cases i
  exacts [analyticAt_const, ((an_lin tr hf).smul analyticAt_const).sub hf, an_sharp hf]

lemma an_g7 (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (i : Fin 7) :
    AnalyticAt ℝ (fun y => g7 (f y) (g y) i) x := by
  fin_cases i
  exacts [analyticAt_const, ((an_lin tr hf).smul analyticAt_const).sub hf, an_sharp hf, hg,
    an_third (an_cross hf hg), an_third (an_sharp hg), an_cross hf (an_sharp hg)]

lemma an_g11 (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x) (i : Fin 11) :
    AnalyticAt ℝ (fun y => g11 (f y) (g y) (h y) i) x := by
  fin_cases i
  exacts [analyticAt_const, ((an_lin tr hf).smul analyticAt_const).sub hf, an_sharp hf, hg,
    an_third (an_cross hf hg), an_third (an_sharp hg), an_cross hf (an_sharp hg), hh,
    an_third (an_cross hf hh), an_third (an_sharp hh), an_cross hf (an_sharp hh)]

lemma an_inner (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => ⟪f y, g y⟫) x := ((innerSL ℝ).analyticAt_bilinear _).comp₂ hf hg

lemma an_sig (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => sig (f y)) x :=
  (((an_lin tr hf).pow 2).sub (an_lin tr (an_mul hf hf))).div_const

lemma an_w3 (hf : AnalyticAt ℝ f x) (i : Fin 3) : AnalyticAt ℝ (fun y => w3 (f y) i) x := by
  fin_cases i
  exacts [an_lin tr hf, an_sig hf, an_nrm hf]

lemma an_dN (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x) :
    AnalyticAt ℝ (fun y => dN (f y) (g y) (h y)) x := (an_inner (an_cross hf hg) hh).div_const

lemma an_w7 (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (i : Fin 7) :
    AnalyticAt ℝ (fun y => w7 (f y) (g y) i) x := by
  fin_cases i
  exacts [an_lin tr hf, an_sig hf, an_nrm hf, an_inner hf hg, an_dN hf hf hg, an_dN hf hg hg,
    an_inner (an_sharp hf) (an_sharp hg)]

lemma an_w11 (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x) (i : Fin 11) :
    AnalyticAt ℝ (fun y => w11 (f y) (g y) (h y) i) x := by
  fin_cases i
  exacts [an_lin tr hf, an_sig hf, an_nrm hf, an_inner hf hg, an_dN hf hf hg, an_dN hf hg hg,
    an_inner (an_sharp hf) (an_sharp hg), an_inner hf hh, an_dN hf hf hh, an_dN hf hh hh,
    an_inner (an_sharp hf) (an_sharp hh)]

lemma an_blockR {n : ℕ} {G : E → Fin n → J} (hG : ∀ i, AnalyticAt ℝ (fun y => G y i) x)
    (c : Fin n → ℕ) : AnalyticAt ℝ (fun y => (blockR (G y) c).det) x := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact ((innerSL ℝ).analyticAt_bilinear _).comp₂ (hG _) analyticAt_const

end

lemma pairMinor_analytic (c : Fin 3 → ℕ) (c' : Fin 7 → ℕ) :
    AnalyticOnNhd ℝ (fun x => (pairMinor x c c').det) Set.univ := fun x _ => by
  simp only [det_pairMinor]
  exact (an_blockR (fun i => an_g3 analyticAt_snd i) c).mul
    (an_blockR (fun i => an_g7 analyticAt_fst analyticAt_snd i) c')

lemma an_mid (x : J × J × J) : AnalyticAt ℝ (fun y : J × J × J => y.2.1) x :=
  (ContinuousLinearMap.analyticAt (ContinuousLinearMap.fst ℝ J J) _).comp analyticAt_snd

lemma an_last (x : J × J × J) : AnalyticAt ℝ (fun y : J × J × J => y.2.2) x :=
  (ContinuousLinearMap.analyticAt (ContinuousLinearMap.snd ℝ J J) _).comp analyticAt_snd

lemma tripleMinor_analytic (c : Fin 3 → ℕ) (c' : Fin 7 → ℕ) (c'' : Fin 11 → ℕ) :
    AnalyticOnNhd ℝ (fun x => (tripleMinor x c c' c'').det) Set.univ := fun x _ => by
  simp only [det_tripleMinor]
  exact (an_blockR (fun i => an_g3 (an_last x) i) c).mul
    ((an_blockR (fun i => an_g7 (an_mid x) (an_last x) i) c').mul
      (an_blockR (fun i => an_g11 analyticAt_fst (an_mid x) (an_last x) i) c''))

lemma pairWords_contDiff (i : Fin 3 ⊕ Fin 7) : ContDiff ℝ 1 fun y => pairWords y i := by
  refine AnalyticOnNhd.contDiff fun x _ => ?_
  rcases i with i | i
  exacts [an_w3 analyticAt_snd i, an_w7 analyticAt_fst analyticAt_snd i]

lemma tripleWords_contDiff (i : Fin 3 ⊕ Fin 7 ⊕ Fin 11) :
    ContDiff ℝ 1 fun y => tripleWords y i := by
  refine AnalyticOnNhd.contDiff fun x _ => ?_
  rcases i with i | i | i
  exacts [an_w3 (an_last x) i, an_w7 (an_mid x) (an_last x) i,
    an_w11 analyticAt_fst (an_mid x) (an_last x) i]

/-! ### The witness `W₂` -/

/-- The point `p` of the witness `W₂`. -/
def zp2 : JZ := ⟨9, 7, 9, ⟨-1, -1, 1, 0, 0, -1, 1, -1⟩,
  ⟨1, -2, -1, 2, -2, 0, -1, -1⟩, ⟨0, 0, 0, 1, -2, 1, 1, 0⟩⟩

/-- The point `q` of the witness `W₂`. -/
def zq2 : JZ := ⟨10, 8, 10, ⟨1, 1, 0, 1, 2, -2, 2, 2⟩,
  ⟨-1, 1, 2, 0, 2, 0, -2, 1⟩, ⟨-2, -2, 2, -1, 0, -2, -2, -1⟩⟩

lemma det_W2_q : (blockZ (gz3 zq2)
    (fun i => i)).det = -6 := det_cert' (A' :=
    !![1, 1, 1; 18, 20, 18; 61, 85, 58])
  (T :=
    !![1, 0, 0; -18, 1, 0; 155, -12, 1])
  (S := 1)
  (U :=
    !![1, 1, 1; 0, 2, 0; 0, 0, -3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma det_W2_p : (blockZ (gz7 zp2 zq2)
    (fun i => i)).det = -2260096 := det_cert' (A' :=
    !![1, 1, 1, 0, 0, 0, 0; 16, 18, 16, 2, 2, -2, 0; 57, 65, 56, 8, 26, -16, 4; 10, 8, 10, 2, 2, 0,
      2; 142, 196, 152, 4, -16, -12, -2; 61, 85, 58, -26, 0, 14, -38; 1155, 1027, 1068, 390, 250,
      -376, 122])
  (T :=
    !![1, 0, 0, 0, 0, 0, 0; -16, 1, 0, 0, 0, 0, 0; 7, -4, 1, 0, 0, 0, 0; -26, 1, 0, 1, 0, 0, 0; 70,
      -109, 20, 25, 2, 0, 0; -16710, 237, -100, 1175, 14, 80, 0; -1709878, -568189, 18707, 267224,
      25247, 17659, 2078])
  (S := 1)
  (U :=
    !![1, 1, 1, 0, 0, 0, 0; 0, 2, 0, 2, 2, -2, 0; 0, 0, -1, 0, 18, -8, 4; 0, 0, 0, 4, 4, -2, 2; 0,
      0, 0, 0, 320, -126, 126; 0, 0, 0, 0, 0, 2078, -1118; 0, 0, 0, 0, 0, 0, 141256])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An integer point is in the cone if its three coefficients are positive. -/
lemma JZ.mem_Om {x : JZ} (h1 : 0 < x.tr) (h2 : 0 < x.tr * x.tr - x.dot x)
    (h3 : 0 < x.sharp.dot x) : x.toJ ∈ Om := by
  have k2 := sig_toJ x
  have k3 := nrm_toJ x
  have l1 : (0 : ℝ) < x.tr := by exact_mod_cast h1
  have l2 : (0 : ℝ) < (x.tr * x.tr - x.dot x : ℤ) := by exact_mod_cast h2
  have l3 : (0 : ℝ) < (x.sharp.dot x : ℤ) := by exact_mod_cast h3
  refine mem_Om_iff_coeff.2 ⟨by rw [tr_toJ]; exact l1, by linarith, by linarith⟩

lemma JZ.coeffs {x : JZ} {a b c : ℤ} (h1 : x.tr = a) (h2 : x.tr * x.tr - x.dot x = 2 * b)
    (h3 : x.sharp.dot x = 3 * c) : AlbertPairChannels.tr x.toJ = a ∧ sig x.toJ = b ∧
      nrm x.toJ = c := by
  have k2 := sig_toJ x
  have k3 := nrm_toJ x
  rw [h2] at k2
  rw [h3] at k3
  push_cast at k2 k3
  exact ⟨by rw [tr_toJ, h1], by linarith, by linarith⟩

/-- **Appendix D, the witness `W₂`**: two points of the cone `Ω` with the certificates
`(25, 178, 354)` and `(28, 204, 286)`, at which the minor of the Jacobian of the ten pair words with
the zero-based packed columns `0, …, 6` of `p` and `0, 1, 2` of `q` is `4520192/3`. -/
theorem witness_two :
    (tr zp2.toJ = 25 ∧ sig zp2.toJ = 178 ∧ nrm zp2.toJ = 354) ∧
    (tr zq2.toJ = 28 ∧ sig zq2.toJ = 204 ∧ nrm zq2.toJ = 286) ∧
    zp2.toJ ∈ Om ∧ zq2.toJ ∈ Om ∧
    (pairMinor (zp2.toJ, zq2.toJ) (fun i => i) (fun i => i)).det = 4520192 / 3 ∧
    LinearIndependent ℝ (dPair (zp2.toJ, zq2.toJ)) := by
  have h : (pairMinor (zp2.toJ, zq2.toJ) (fun i => i) (fun i => i)).det = 4520192 / 3 := by
    rw [det_pairMinor, det_g3, det_g7, det_W2_q, det_W2_p]; norm_num
  have h1 := JZ.coeffs (x := zp2) (a := 25) (b := 178) (c := 354) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 := JZ.coeffs (x := zq2) (a := 28) (b := 204) (c := 286) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2,
    JZ.mem_Om (by decide +kernel) (by decide +kernel) (by decide +kernel),
    JZ.mem_Om (by decide +kernel) (by decide +kernel) (by decide +kernel), h,
    dPair_of_det (by rw [h]; norm_num)⟩

/-- **Theorem 6.3** (the pair words): the ten polynomial invariants of a pair have independent
differentials on an open dense subset of `J × J` whose complement has measure zero; the subset
contains the set where one minor of the Jacobian, a polynomial, is different from zero. -/
theorem pair_words_independent :
    IsOpen {x : J × J | LinearIndependent ℝ (dPair x)} ∧
    Dense {x : J × J | LinearIndependent ℝ (dPair x)} ∧
    ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
      [μ.IsAddHaarMeasure], μ {x | ¬ LinearIndependent ℝ (dPair x)} = 0 := by
  have h0 : (pairMinor (zp2.toJ, zq2.toJ) (fun i => i) (fun i => i)).det ≠ 0 := by
    rw [witness_two.2.2.2.2.1]; norm_num
  have h1 : {x : J × J | (pairMinor x (fun i => i) (fun i => i)).det ≠ 0} ⊆
      {x : J × J | LinearIndependent ℝ (dPair x)} := fun x hx => dPair_of_det hx
  refine ⟨?_, (dense_ne_zero (pairMinor_analytic _ _) h0).mono h1, fun μ _ =>
    MeasureTheory.measure_mono_null (fun x hx => ?_)
      (measure_zeros (pairMinor_analytic _ _) h0 μ)⟩
  · have hc : Continuous dPair := continuous_pi fun i => by
      have : ContDiff ℝ 1 fun y => pairWords y i := pairWords_contDiff i
      exact this.continuous_fderiv one_ne_zero
    exact isOpen_setOfPred_linearIndependent.preimage hc
  · by_contra h
    exact hx (h1 h)

/-! ### The witness `W₁` -/

/-- The point `p` of the witness `W₁`. -/
def zp1 : JZ := ⟨7, 8, 10, ⟨2, -2, 2, -1, -1, 1, 1, 2⟩,
  ⟨0, 2, -2, 1, -2, 0, 0, 2⟩, ⟨-2, -2, -1, -1, 0, -2, -2, 0⟩⟩

/-- The point `q` of the witness `W₁`. -/
def zq1 : JZ := ⟨10, 11, 8, ⟨0, 2, 0, -1, -1, -2, 1, 2⟩,
  ⟨2, -1, -2, 0, 2, 1, -2, 0⟩, ⟨1, -2, -1, -2, -1, 1, 2, -2⟩⟩

/-- The point `k` of the witness `W₁`. -/
def zk1 : JZ := ⟨7, 7, 8, ⟨0, -2, -2, 0, -1, -1, 0, -1⟩,
  ⟨0, 2, -2, -2, 1, 1, 0, 0⟩, ⟨-1, 1, -2, -2, 1, -1, -2, 0⟩⟩

lemma det_W1_k : (blockZ (gz3 zk1)
    (fun i => i)).det = -3 := det_cert' (A' :=
    !![1, 1, 1; 15, 15, 14; 45, 42, 33])
  (T :=
    !![1, 0, 0; -15, 1, 0; 180, -15, 1])
  (S := 
    !![1, 0, 0; 0, 1, 0; 0, 1, 1])
  (U :=
    !![1, 2, 1; 0, -1, -1; 0, 0, 3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma det_W1_q : (blockZ (gz7 zq1 zk1)
    (fun i => i)).det = 4140448 := det_cert' (A' :=
    !![1, 1, 1, 0, 0, 0, 0; 19, 18, 21, 0, -4, 0, 2; 73, 62, 90, 6, -36, 12, 50; 7, 7, 8, 0, -4, -4,
      0; 150, 126, 153, -24, -8, 40, 30; 45, 42, 33, -20, 36, 24, -4; 649, 780, 841, 406, -434,
      -228, 58])
  (T :=
    !![1, 0, 0, 0, 0, 0, 0; -19, 1, 0, 0, 0, 0, 0; 136, -11, 1, 0, 0, 0, 0; 101, -11, 1, 5, 0, 0, 0;
      395, -68, 4, 65, 1, 0, 0; 4420, -901, 158, 520, -48, 105, 0; -604708, 48319, -10282, -23712,
      4344, -4075, 208])
  (S := 1)
  (U :=
    !![1, 1, 1, 0, 0, 0, 0; 0, -1, 2, 0, -4, 0, 2; 0, 0, -5, 6, 8, 12, 28; 0, 0, 0, 6, -12, -8, 28;
      0, 0, 0, 0, -140, -172, 94; 0, 0, 0, 0, 0, 416, 4238; 0, 0, 0, 0, 0, 0, -258778])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma det_W1_p : (blockZ (gz11 zp1 zq1 zk1)
    (fun i => i)).det = -16208353777664 := det_cert' (A' :=
    !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 18, 17, 15, -4, 4, -4, 2, 2, -2, -2, -4; 60, 53, 38, -22,
      30, -52, 30, 10, 2, -22, -32; 10, 11, 8, 0, 4, 0, -2, -2, -4, 2, 4; 172, 160, 159, -48, 2,
      -22, 30, 58, 36, -34, -68; 73, 62, 90, 6, -36, 12, 50, 10, 40, -32, -50; 1384, 1356, 1058,
      -202, 604, -354, -128, -250, -656, 146, 32; 7, 7, 8, 0, -4, -4, 0, -2, -2, 0, -2; 138, 118,
      85, -28, 64, -42, 24, 44, -4, 8, -36; 45, 42, 33, -20, 36, 24, -4, 18, 6, 8, -2; 752, 687,
      786, 6, -226, -68, 98, -152, -96, -370, -50])
  (T :=
    !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -18, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 66, -7, 1, 0, 0, 0, 0, 0,
      0, 0, 0; -358, 36, -5, 1, 0, 0, 0, 0, 0, 0, 0; 1852, -457, 46, 69, 17, 0, 0, 0, 0, 0, 0;
      -18505, 796, -115, 690, -5, 69, 0, 0, 0, 0, 0; -2061344, -402503, 11947, 133688, 21787, 12622,
      1867, 0, 0, 0, 0; -11904147, -1639055, 7598, 413327, 90472, 53236, 11712, 165881, 0, 0, 0;
      -78941204, -36173509, 688134, 4935994, 1903870, 483727, 182411, 480039, 150881, 0, 0;
      347284590, 122132419, 1425300, -3999572, -10950500, -2061047, -1196929, 70466665, 1025935,
      10321246, 0; 687048369330, 190149586609, 2195622108, -13703195444, -15709133224, -4244047589,
      -1753504951, 74872684127, 781283861, 12653213222, 176689340])
  (S := 1)
  (U :=
    !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, -3, -4, 4, -4, 2, 2, -2, -2, -4; 0, 0, -1, 6, 2, -24,
      16, -4, 16, -8, -4; 0, 0, 0, -34, -2, 116, -80, 20, -86, 40, 20; 0, 0, 0, 0, -138, -938, 838,
      394, 1342, -538, -524; 0, 0, 0, 0, 0, 3734, 62, -538, -2002, 280, 146; 0, 0, 0, 0, 0, 0,
      331762, -29796, 358608, -62532, -290412; 0, 0, 0, 0, 0, 0, 0, -1508810, -988404, 867960,
      -804482; 0, 0, 0, 0, 0, 0, 0, 0, 20642492, 14708268, -11786428; 0, 0, 0, 0, 0, 0, 0, 0, 0,
      70675736, 60737576; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126627763888])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Appendix D, the witness `W₁`**: three points of the cone `Ω` with the certificates
`(25, 151, 52)`, `(29, 225, 328)`, `(22, 120, 101)`, at which the minor of the Jacobian of the
twenty-one words with the zero-based packed columns `0, …, 10` of `p`, `0, …, 6` of `q` and
`0, 1, 2` of `k` is `67109845982021353472/243`. -/
theorem witness_one :
    (tr zp1.toJ = 25 ∧ sig zp1.toJ = 151 ∧ nrm zp1.toJ = 52) ∧
    (tr zq1.toJ = 29 ∧ sig zq1.toJ = 225 ∧ nrm zq1.toJ = 328) ∧
    (tr zk1.toJ = 22 ∧ sig zk1.toJ = 120 ∧ nrm zk1.toJ = 101) ∧
    zp1.toJ ∈ Om ∧ zq1.toJ ∈ Om ∧ zk1.toJ ∈ Om ∧
    (tripleMinor (zp1.toJ, zq1.toJ, zk1.toJ) (fun i => i) (fun i => i) (fun i => i)).det =
      67109845982021353472 / 243 ∧
    LinearIndependent ℝ (dTriple (zp1.toJ, zq1.toJ, zk1.toJ)) := by
  have h : (tripleMinor (zp1.toJ, zq1.toJ, zk1.toJ) (fun i => i) (fun i => i) (fun i => i)).det =
      67109845982021353472 / 243 := by
    rw [det_tripleMinor, det_g3, det_g7, det_g11, det_W1_k, det_W1_q, det_W1_p]; norm_num
  have h1 := JZ.coeffs (x := zp1) (a := 25) (b := 151) (c := 52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 := JZ.coeffs (x := zq1) (a := 29) (b := 225) (c := 328) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h3 := JZ.coeffs (x := zk1) (a := 22) (b := 120) (c := 101) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
    JZ.mem_Om (by decide +kernel) (by decide +kernel) (by decide +kernel),
    JZ.mem_Om (by decide +kernel) (by decide +kernel) (by decide +kernel),
    JZ.mem_Om (by decide +kernel) (by decide +kernel) (by decide +kernel), h,
    dTriple_of_det (by rw [h]; norm_num)⟩

/-- **Theorem 6.3** (the words of a triple): the twenty-one unary and pairwise words of a triple
have independent differentials on an open dense subset of `J × J × J` whose complement has measure
zero. -/
theorem triple_words_independent :
    IsOpen {x : J × J × J | LinearIndependent ℝ (dTriple x)} ∧
    Dense {x : J × J × J | LinearIndependent ℝ (dTriple x)} ∧
    ∀ [MeasurableSpace (J × J × J)] [BorelSpace (J × J × J)]
      (μ : MeasureTheory.Measure (J × J × J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ LinearIndependent ℝ (dTriple x)} = 0 := by
  have h0 : (tripleMinor (zp1.toJ, zq1.toJ, zk1.toJ) (fun i => i) (fun i => i)
      (fun i => i)).det ≠ 0 := by
    rw [witness_one.2.2.2.2.2.2.1]; norm_num
  have h1 : {x : J × J × J | (tripleMinor x (fun i => i) (fun i => i) (fun i => i)).det ≠ 0} ⊆
      {x : J × J × J | LinearIndependent ℝ (dTriple x)} := fun x hx => dTriple_of_det hx
  refine ⟨?_, (dense_ne_zero (tripleMinor_analytic _ _ _) h0).mono h1, fun μ _ =>
    MeasureTheory.measure_mono_null (fun x hx => ?_)
      (measure_zeros (tripleMinor_analytic _ _ _) h0 μ)⟩
  · have hc : Continuous dTriple := continuous_pi fun i => by
      have : ContDiff ℝ 1 fun y => tripleWords y i := tripleWords_contDiff i
      exact this.continuous_fderiv one_ne_zero
    exact isOpen_setOfPred_linearIndependent.preimage hc
  · by_contra h
    exact hx (h1 h)

end AlbertPairChannels
