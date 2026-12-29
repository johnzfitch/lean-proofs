/-
"Beyond the Communication Map", Section 4.1 and Proposition 4.4: the automorphisms of `Sym(d)`.

* `Aut(Sym(d)) = O(d)/{±I}`: every automorphism of the Jordan algebra `Sym(d)` is `x ↦ R x Rᵀ` with
  `R` orthogonal, and `R` is determined up to its sign (the second part is `eq_or_eq_neg_of_Ad`).
  An automorphism sends the matrices `E_ii` to a Jordan frame, and after a rotation it fixes them.
  Then it sends the matrix with all entries `1` to `w wᵀ` with `w_i = ±1`, and after a change of
  signs it fixes this matrix too. The matrices `E_ij + E_ji` are Jordan products of the matrices
  that are fixed.
* The matrices `E_ii` are a Jordan frame of `Sym(d)` with Peirce constant `a = 1`, so the general
  Beta law of `AutGroup.lean` applies to `Sym(d)` and gives `Beta(1/2, (d-1)/2)`.
-/
import CommunicationTransport.AutGroup

namespace CommunicationTransport

open Matrix Finset MeasureTheory ProbabilityTheory Jordan

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal unit `E_ii`. -/
def unitSym (i : n) : Sym n := diagSym (Pi.single i 1)

omit [Fintype n] in
lemma coe_unitSym (i : n) : (unitSym i : Matrix n n ℝ) = single i i 1 := diagonal_single i 1

lemma unitSym_mul_apply (i : n) (x : Sym n) (a b : n) : (unitSym i * x : Sym n).1 a b =
    ((if a = i then x.1 a b else 0) + if b = i then x.1 a b else 0) / 2 := by
  have h1 : (diagonal (Pi.single i 1) * x.1 : Matrix n n ℝ) a b =
      if a = i then x.1 a b else 0 := by
    rw [diagonal_mul, Pi.single_apply]; split_ifs <;> simp
  have h2 : (x.1 * diagonal (Pi.single i 1) : Matrix n n ℝ) a b =
      if b = i then x.1 a b else 0 := by
    rw [mul_diagonal, Pi.single_apply]; split_ifs <;> simp
  rw [Sym.coe_mul, Matrix.smul_apply, Matrix.add_apply]
  change (1 / 2 : ℝ) • ((diagonal (Pi.single i 1) * x.1 : Matrix n n ℝ) a b +
    (x.1 * diagonal (Pi.single i 1) : Matrix n n ℝ) a b) = _
  rw [h1, h2, smul_eq_mul]; ring

omit [Fintype n] in
lemma unitSym_apply (i a b : n) :
    (unitSym i : Sym n).1 a b = if a = i then (if b = i then 1 else 0) else 0 := by
  rw [coe_unitSym, single_apply, ite_and]
  simp only [eq_comm]

/-- The matrices `E_ii` are a Jordan frame of `Sym(d)`. -/
theorem jordanFrame_unitSym : JordanFrame Sym.tr (unitSym (n := n)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_, fun i x hx => ?_, fun i => ?_⟩
  · ext a b
    rw [unitSym_mul_apply, unitSym_apply]
    by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2]
  · ext a b
    rw [unitSym_mul_apply, unitSym_apply]
    by_cases h1 : a = i <;> by_cases h2 : b = i <;>
      simp [h1, h2, hij]
  · refine Subtype.ext ?_
    have h : (∑ i, unitSym i : Sym n) = diagSym (∑ i, Pi.single i 1) := (map_sum _ _ _).symm
    rw [h, Finset.univ_sum_single (fun _ => (1 : ℝ))]
    exact diagonal_one
  · refine ⟨x.1 i i, Subtype.ext ?_⟩
    ext a b
    have h := congrArg (fun y : Sym n => y.1 a b) hx
    simp only [unitSym_mul_apply] at h
    rw [Submodule.coe_smul, Matrix.smul_apply, unitSym_apply]
    by_cases h1 : a = i <;> by_cases h2 : b = i
    · simp [h1, h2]
    · simp [h1, h2] at h ⊢; linarith
    · simp [h1, h2] at h ⊢; linarith
    · simp only [h1, h2, ite_false, add_zero, zero_div] at h
      simp [h1, ← h]
  · rw [Sym.tr_apply, coe_unitSym, trace_single_eq_same]

/-- The symmetric matrix `E_ij + E_ji`. -/
def edgeSym (i j : n) : Sym n :=
  ⟨single i j 1 + single j i 1, by simp [mem_Sym, transpose_add, add_comm]⟩

/-- `4 E_ii ∘ (E_jj ∘ x) = x_ij (E_ij + E_ji)`. -/
lemma projection_edgeSym {i j : n} (hij : i ≠ j) (x : Sym n) :
    (4 : ℝ) • (unitSym i * (unitSym j * x)) = x.1 i j • edgeSym i j := by
  have hx : x.1 j i = x.1 i j := congrFun (congrFun x.2 i) j
  ext a b
  rw [Submodule.coe_smul, Submodule.coe_smul, Matrix.smul_apply, Matrix.smul_apply,
    unitSym_mul_apply, unitSym_mul_apply]
  change _ = x.1 i j • (single i j (1 : ℝ) a b + single j i 1 a b)
  rw [single_apply, single_apply]
  by_cases h1 : a = i <;> by_cases h2 : b = i <;> by_cases h3 : a = j <;> by_cases h4 : b = j <;>
    simp_all [eq_comm] <;> ring

/-- The Peirce constant of `Sym(d)` is one. -/
theorem finrank_peirceSpace_unitSym {i j : n} (hij : i ≠ j) :
    Module.finrank ℝ (peirceSpace (unitSym i) (unitSym j)) = 1 := by
  have hF := jordanFrame_unitSym (n := n)
  have hproj : ∀ x ∈ peirceSpace (unitSym i) (unitSym j), x = x.1 i j • edgeSym i j := by
    intro x hx
    rw [← projection_edgeSym hij, hx.2, mul_smul_comm, hx.1]; module
  have hne : edgeSym i j ≠ 0 := by
    intro h
    have h1 := congrArg (fun y : Sym n => y.1 i j) h
    simp [edgeSym, hij] at h1
  have hmem : edgeSym i j ∈ peirceSpace (unitSym i) (unitSym j) := by
    have h := projection_mem (hF.idem i) (hF.idem j) (hF.orth i j hij) (edgeSym i j)
    rw [projection_edgeSym hij] at h
    have h1 : (edgeSym i j).1 i j = 1 := by simp [edgeSym, hij]
    rwa [h1, one_smul] at h
  refine finrank_eq_one (⟨edgeSym i j, hmem⟩ : peirceSpace (unitSym i) (unitSym j))
    (fun h => hne (congrArg Subtype.val h)) fun x => ⟨x.1.1 i j, Subtype.ext ?_⟩
  exact (hproj x.1 x.2).symm

/-! ### The automorphism group -/

lemma Ad_mul (R S : Matrix n n ℝ) : Ad (R * S) = Ad R * Ad S :=
  LinearMap.ext fun x => Subtype.ext (by
    rw [Module.End.mul_apply, coe_Ad, coe_Ad, coe_Ad, transpose_mul]
    simp only [Matrix.mul_assoc])

omit [DecidableEq n] in
lemma isAut_mul {S T : Module.End ℝ (Sym n)} [DecidableEq n] (hS : IsAut S) (hT : IsAut T) :
    IsAut (S * T) :=
  ⟨hS.1.comp hT.1, fun x y => by
    rw [Module.End.mul_apply, hT.2, hS.2, Module.End.mul_apply, Module.End.mul_apply]⟩

/-- An automorphism that fixes the `E_ii` and the matrix with all entries one is the identity. -/
lemma eq_one_of_fixes {T : Module.End ℝ (Sym n)} (hT : IsAut T)
    (h1 : ∀ i, T (unitSym i) = unitSym i) {y : Sym n} (hy : ∀ i j, y.1 i j = 1) (h2 : T y = y) :
    T = 1 := by
  have h3 : ∀ i j, T (edgeSym i j) = edgeSym i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h : edgeSym i i = (2 : ℝ) • unitSym i := by
        refine Subtype.ext ?_
        rw [Submodule.coe_smul, coe_unitSym, two_smul]; rfl
      rw [h, map_smul, h1]
    · have h := projection_edgeSym hij y
      rw [hy, one_smul] at h
      rw [← h, map_smul, hT.2, hT.2, h1, h1, h2]
  refine LinearMap.ext fun x => ?_
  have h4 : x = (1 / 2 : ℝ) • ∑ i, ∑ j, x.1 i j • edgeSym i j := by
    have h5 : ∑ i, ∑ j, x.1 i j • single i j (1 : ℝ) = x.1 := by
      conv_rhs => rw [matrix_eq_sum_single x.1]
      simp
    have h6 : ∑ i, ∑ j, x.1 i j • single j i (1 : ℝ) = x.1 := by
      rw [sum_comm]
      conv_rhs => rw [← h5]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show x.1 j i = x.1 i j from congrFun (congrFun x.2 i) j]
    refine Subtype.ext ?_
    rw [Submodule.coe_smul]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    change _ = (1 / 2 : ℝ) • ∑ i, ∑ j, x.1 i j • (single i j (1 : ℝ) + single j i 1)
    simp only [smul_add, sum_add_distrib]
    rw [h5, h6]; module
  conv_lhs => rw [h4]
  simp only [map_smul, map_sum, h3]
  rw [← h4, Module.End.one_apply]

/-- The images of the `E_ii` under an automorphism are the frame of an orthogonal matrix. -/
lemma exists_frame_of_aut {T : Module.End ℝ (Sym n)} (hT : IsAut T) :
    ∃ B : Matrix n n ℝ, Bᵀ * B = 1 ∧ ∀ i, (T (unitSym i)).1 = B * single i i 1 * Bᵀ := by
  have hF := jordanFrame_unitSym (n := n)
  have hsq : ∀ x : Sym n, (x * x).1 = x.1 * x.1 := by
    intro x; rw [Sym.coe_mul]; module
  have hproj : ∀ i, IsProj (T (unitSym i)).1 := fun i =>
    ⟨(T (unitSym i)).2, by rw [← hsq, ← hT.2, hF.idem]⟩
  have hone : T 1 = 1 := by
    obtain ⟨x, hx⟩ := hT.1.2 1
    have := hT.2 1 x
    rwa [one_mul, hx, mul_one, eq_comm] at this
  have hsum : ∑ i, (T (unitSym i)).1 = 1 := by
    rw [← Submodule.coe_sum, ← map_sum, hF.sum, hone, Sym.coe_one]
  -- each trace is a positive integer, and they add up to `d`
  choose k hk using fun i => (hproj i).trace_nat
  have hk1 : ∀ i, 1 ≤ k i := by
    intro i
    by_contra h
    have h0 : k i = 0 := by omega
    have h2 : T (unitSym i) = 0 := Subtype.ext ((hproj i).eq_zero (by rw [hk, h0, Nat.cast_zero]))
    have h3 := hT.1.1 (h2.trans (map_zero T).symm)
    have h4 := hF.trace i
    rw [h3, map_zero] at h4
    exact zero_ne_one h4
  have hk2 : ∑ i : n, 1 = ∑ i, k i := by
    have h := congrArg trace hsum
    rw [trace_sum, trace_one] at h
    simp only [hk] at h
    rw [sum_const, card_univ, smul_eq_mul, mul_one]
    exact_mod_cast h.symm
  have hk3 : ∀ i, k i = 1 := fun i =>
    ((sum_eq_sum_iff_of_le fun i _ => hk1 i).1 hk2 i (mem_univ i)).symm
  have hframe : IsFrame (1 : Matrix n n ℝ) fun i => (T (unitSym i)).1 := by
    refine ⟨fun i => (isPrimitive_iff (hproj i)).2 (by rw [hk, hk3, Nat.cast_one]),
      fun i j hij => ?_, hsum⟩
    set p := (T (unitSym i)).1
    set q := (T (unitSym j)).1
    have h1 : p * q + q * p = 0 := by
      have h := congrArg Subtype.val (hT.2 (unitSym i) (unitSym j))
      rw [hF.orth i j hij, map_zero, Sym.coe_mul] at h
      exact (smul_eq_zero.1 h.symm).resolve_left (by norm_num)
    have hp : p * p = p := (hproj i).2
    have h2 : p * q + p * q * p = 0 := by
      have h := congrArg (p * ·) h1
      simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, hp] at h
      exact h
    have h3 : p * q * p + q * p = 0 := by
      have h := congrArg (· * p) h1
      simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hp] at h
      rw [Matrix.mul_assoc]; exact h
    have h4 : (2 : ℝ) • (p * q) = 0 := by
      linear_combination (norm := module) h1 + h2 - h3
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  obtain ⟨B, hB, hBc⟩ := hframe.exists_basis
  refine ⟨B, hB.1, fun i => ?_⟩
  rw [← congrFun hBc i, frameOf]
  have h : single i i (1 : ℝ) = vecMulVec (Pi.single i 1) (Pi.single i 1) := by
    ext a b
    rw [← coe_unitSym, unitSym_apply, vecMulVec_apply, Pi.single_apply, Pi.single_apply]
    by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2]
  rw [h, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, mulVec_single_one]

/-- `Aut(Sym(d)) = O(d)/{±I}`: the automorphisms of the Jordan algebra `Sym(d)` are the maps
`x ↦ R x Rᵀ` with `R` orthogonal, and `R` is unique up to its sign. -/
theorem isAut_iff {T : Module.End ℝ (Sym n)} : IsAut T ↔
    ∃ R ∈ orthogonalGroup n ℝ, T = Ad R ∧ ∀ R', T = Ad R' → R' = R ∨ R' = -R := by
  constructor
  swap
  · rintro ⟨R, hR, rfl, -⟩; exact isAut_Ad hR
  intro hT
  suffices h : ∃ R ∈ orthogonalGroup n ℝ, T = Ad R by
    obtain ⟨R, hR, rfl⟩ := h
    exact ⟨R, hR, rfl, fun R' h' => eq_or_eq_neg_of_Ad h'.symm⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, one_mem _, LinearMap.ext fun x => Subtype.ext (Subsingleton.elim _ _)⟩
  obtain ⟨B, hB, hBT⟩ := exists_frame_of_aut hT
  have hB' : B * Bᵀ = 1 := mul_eq_one_comm.1 hB
  have hBt : Bᵀ ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose, hB]
  set T₁ : Module.End ℝ (Sym n) := Ad Bᵀ * T with hT₁
  have hA₁ : IsAut T₁ := isAut_mul (isAut_Ad hBt) hT
  have hfix₁ : ∀ i, T₁ (unitSym i) = unitSym i := by
    intro i
    refine Subtype.ext ?_
    rw [hT₁, Module.End.mul_apply, coe_Ad, hBT, transpose_transpose, coe_unitSym]
    calc _ = (Bᵀ * B) * single i i 1 * (Bᵀ * B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB, Matrix.one_mul, Matrix.mul_one]
  -- the matrix with all entries one goes to `w wᵀ` with `w_i = ±1`
  let y : Sym n := ⟨Matrix.of fun _ _ => 1, by ext; rfl⟩
  set d : ℝ := ((Fintype.card n : ℕ) : ℝ) with hd
  have hd0 : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  have hy2 : y * y = d • y := by
    refine Subtype.ext ?_
    rw [Sym.coe_mul, Submodule.coe_smul]
    ext a b
    simp [y, Matrix.mul_apply, hd]; ring
  have hentry : ∀ i, (T₁ y).1 i i = 1 := by
    intro i
    have hP : ∀ x : Sym n, P (unitSym i) x = x.1 i i • unitSym i := by
      intro x
      refine Subtype.ext ?_
      rw [Sym.coe_P, Submodule.coe_smul, coe_unitSym, single_mul_mul_single]
      simp
    have h1 : T₁ (P (unitSym i) y) = P (unitSym i) (T₁ y) := by
      rw [P_apply, P_apply, map_sub, map_smul, hA₁.2, hA₁.2, hA₁.2, hA₁.2, hfix₁]
    rw [hP, hP, map_smul, hfix₁] at h1
    have h2 := congrArg (fun x : Sym n => x.1 i i) h1
    simp only [Submodule.coe_smul, Matrix.smul_apply, unitSym_apply, ite_true, smul_eq_mul,
      mul_one] at h2
    exact h2.symm
  have hYproj : IsProj (d⁻¹ • (T₁ y).1) := by
    refine ⟨by rw [transpose_smul, Sym.transpose_coe], ?_⟩
    have h1 := congrArg Subtype.val (hA₁.2 y y)
    rw [hy2, map_smul, Submodule.coe_smul, Sym.coe_mul] at h1
    have h2 : (T₁ y).1 * (T₁ y).1 = d • (T₁ y).1 := by rw [h1]; module
    rw [Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul]
    congr 1; field_simp
  have hYtr : trace (d⁻¹ • (T₁ y).1) = 1 := by
    rw [trace_smul, trace]
    simp only [diag_apply, hentry, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact inv_mul_cancel₀ hd0.ne'
  obtain ⟨v, -, hv⟩ := hYproj.exists_basis (κ := Unit) (by rw [hYtr]; simp)
  set w : n → ℝ := fun i => Real.sqrt d * v i () with hw
  have hww : ∀ i j, w i * w j = (T₁ y).1 i j := by
    intro i j
    have h1 := congrFun (congrFun hv i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
    simp only [univ_unique, PUnit.default_eq_unit, transpose_apply, sum_singleton] at h1
    calc w i * w j = (Real.sqrt d * Real.sqrt d) * (v i () * v j ()) := by rw [hw]; ring
      _ = _ := by rw [Real.mul_self_sqrt hd0.le, h1]; field_simp
  have hw1 : ∀ i, w i * w i = 1 := fun i => by rw [hww, hentry]
  have hD : diagonal w * diagonal w = 1 := by
    rw [diagonal_mul_diagonal]; simp only [hw1, diagonal_one]
  have hDmem : diagonal w ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, hD]
  have hentryD : ∀ (x : Sym n) i j, (Ad (diagonal w) x).1 i j = w i * x.1 i j * w j := by
    intro x i j
    rw [coe_Ad, diagonal_transpose, mul_diagonal, diagonal_mul]
  have h3 : Ad (diagonal w) * T₁ = 1 := by
    refine eq_one_of_fixes (isAut_mul (isAut_Ad hDmem) hA₁) (fun i => ?_) (y := y)
      (fun _ _ => rfl) ?_
    · rw [Module.End.mul_apply, hfix₁]
      refine Subtype.ext ?_
      ext a b
      rw [hentryD, unitSym_apply]
      by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2, hw1]
    · rw [Module.End.mul_apply]
      refine Subtype.ext ?_
      ext a b
      rw [hentryD, ← hww]
      change _ = (1 : ℝ)
      calc w a * (w a * w b) * w b = (w a * w a) * (w b * w b) := by ring
        _ = 1 := by rw [hw1, hw1, one_mul]
  refine ⟨B * diagonal w, mul_mem ((mem_orthogonalGroup_iff _ _).2 hB') hDmem, ?_⟩
  calc T = Ad (B * (diagonal w * diagonal w) * Bᵀ) * T := by
        rw [hD, Matrix.mul_one, hB', Ad_one, one_mul]
    _ = Ad (B * diagonal w) * (Ad (diagonal w) * T₁) := by
        rw [hT₁]
        simp only [Ad_mul, mul_assoc]
    _ = _ := by rw [h3, mul_one]

/-- The general Beta law on the carrier `Sym(d)`, `d ≥ 2`: rank `d`, Peirce constant `1`, and `k`
with the law of Haar measure on `Aut(Sym(d))°`. -/
theorem beta_law_sym_aut [Nontrivial n] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b : Module.Basis κ ℝ (Sym n)} (hb : IsOrthonormalBasis Sym.tr b)
    [MeasurableSpace (AutComponent Sym.tr b)] [BorelSpace (AutComponent Sym.tr b)]
    {μ : Measure (AutComponent Sym.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i : n)
    {c' : Sym n} (hc' : c' * c' = c') (htc' : Sym.tr c' = 1) :
    μ.map (fun k => Sym.tr (unitSym i * act k c')) =
      betaMeasure (1 / 2) (((Fintype.card n : ℝ) - 1) / 2) := by
  have h := beta_law_aut (μ := μ) Sym.tr_assoc (fun _ hx => Sym.tr_mul_self_pos hx) hb
    jordanFrame_unitSym one_pos Fintype.one_lt_card
    (fun j hj => finrank_peirceSpace_unitSym (Ne.symm hj)) (i := i) hc' htc'
  rwa [Nat.cast_one, one_mul] at h

end CommunicationTransport
