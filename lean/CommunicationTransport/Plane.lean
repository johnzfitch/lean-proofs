/-
"Beyond the Communication Map", Lemma 8.2: a degenerate face has no canonical two-plane.

`F` is the spectral projector of an eigenvalue `γ` of a symmetric matrix `x`, of rank `k`. An
orthonormal basis of `im F` is a matrix `B` with `k` columns, `Bᵀ B = I` and `B Bᵀ = F`. A subspace
of `im F` is written as its orthogonal projector `P`, with `F P = P`; for a two-plane `tr P = 2`.
The orthogonal group of `im F` is the group of orthogonal matrices that are the identity on the
complement, `R (I - F) = I - F`; it is `O(k)` in the coordinates `B`.
-/
import CommunicationTransport.Carrier
import CommunicationTransport.PolarLift
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Coset.Basic

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

variable {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n] [DecidableEq κ]
  {x F P P' E R : Matrix n n ℝ} {γ : ℝ}

/-- An orthogonal projector, written as a symmetric idempotent matrix. -/
def IsProj (E : Matrix n n ℝ) : Prop := Eᵀ = E ∧ E * E = E

/-- `B` is an orthonormal basis of the image of `F`. -/
def IsBasis (F : Matrix n n ℝ) (B : Matrix n κ ℝ) : Prop := Bᵀ * B = 1 ∧ B * Bᵀ = F

omit [DecidableEq n] in
lemma IsBasis.mul_left {B : Matrix n κ ℝ} (hB : IsBasis F B) : F * B = B := by
  rw [← hB.2, Matrix.mul_assoc, hB.1, Matrix.mul_one]

omit [DecidableEq n] in
lemma IsBasis.isProj {B : Matrix n κ ℝ} (hB : IsBasis F B) : IsProj F := by
  refine ⟨by rw [← hB.2, transpose_mul, transpose_transpose], ?_⟩
  calc F * F = F * (B * Bᵀ) := by rw [hB.2]
    _ = F * B * Bᵀ := by rw [Matrix.mul_assoc]
    _ = F := by rw [hB.mul_left, hB.2]

omit [DecidableEq n] in
lemma IsBasis.trace_eq {B : Matrix n κ ℝ} (hB : IsBasis F B) : trace F = Fintype.card κ := by
  rw [← hB.2, trace_mul_comm, hB.1, trace_one]

omit [DecidableEq n] in
/-- A projector of trace zero is zero. -/
lemma IsProj.eq_zero (hE : IsProj E) (h : trace E = 0) : E = 0 := by
  rw [← hE.2] at h
  nth_rw 2 [← hE.1] at h
  exact trace_mul_transpose_self_eq_zero.1 h

lemma isProj_eigenvalues {U : Matrix n n ℝ} {d : n → ℝ} (hU : Uᵀ * U = 1)
    (hE : IsProj (U * diagonal d * Uᵀ)) (i : n) : d i = 0 ∨ d i = 1 := by
  have h1 := hE.2
  rw [frame_mul hU] at h1
  have e : ∀ c : n → ℝ, Uᵀ * (U * diagonal c * Uᵀ) * U = diagonal c := by
    intro c
    calc _ = (Uᵀ * U) * diagonal c * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have h2 : diagonal (fun i => d i * d i) = diagonal d := by rw [← e, h1, e]
  have h3 := congrFun (diagonal_injective h2) i
  have h4 : d i * (d i - 1) = 0 := by rw [mul_sub, h3]; ring
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact Or.inl h5
  · exact Or.inr (by linarith)

lemma trace_proj_card {U : Matrix n n ℝ} {d : n → ℝ} (hU : Uᵀ * U = 1)
    (hE : IsProj (U * diagonal d * Uᵀ)) :
    trace (U * diagonal d * Uᵀ) = Fintype.card {i // d i = 1} := by
  have h1 : trace (U * diagonal d * Uᵀ) = ∑ i, d i := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]
  have h2 : ∑ i, d i = ∑ i, if d i = 1 then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rcases isProj_eigenvalues hU hE i with h | h <;> simp [h]
  rw [h1, h2, sum_boole, Fintype.card_subtype]

omit [DecidableEq n] in
/-- The trace of a projector is a natural number. -/
lemma IsProj.trace_nat (hE : IsProj E) : ∃ k : ℕ, trace E = k := by
  classical
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hE.1
  exact ⟨_, trace_proj_card hU hE⟩

omit [DecidableEq n] in
/-- Every projector of trace `k` has an orthonormal basis with `k` columns. -/
lemma IsProj.exists_basis (hE : IsProj E) (h : trace E = Fintype.card κ) :
    ∃ B : Matrix n κ ℝ, IsBasis E B := by
  classical
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hE.1
  have hd := isProj_eigenvalues hU hE
  have hcard : Fintype.card κ = Fintype.card {i // d i = 1} := by
    rw [trace_proj_card hU hE] at h
    exact_mod_cast h.symm
  let e : κ ≃ {i // d i = 1} := Fintype.equivOfCardEq hcard
  refine ⟨Matrix.of fun i j => U i (e j), ?_, ?_⟩
  · ext i j
    have h1 := congrFun (congrFun hU (e i)) (e j)
    rw [Matrix.mul_apply] at h1 ⊢
    simp only [transpose_apply, of_apply] at h1 ⊢
    rw [h1, one_apply, one_apply]
    simp [Subtype.ext_iff.symm, e.injective.eq_iff]
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [transpose_apply, of_apply, mul_diagonal]
    rw [Equiv.sum_comp e (fun k => U i k * U j k)]
    have h1 : ∑ k, U i k * d k * U j k = ∑ k ∈ univ.filter (fun k => d k = 1), U i k * U j k := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rcases hd k with h | h <;> simp [h]
    rw [h1]
    exact (sum_subtype _ (fun k => by simp) (fun k => U i k * U j k)).symm

/-! ### The face and its frames -/

lemma specProj_isProj (hx : xᵀ = x) (γ : ℝ) : IsProj (specProj x γ) :=
  ⟨specProj_transpose hx γ, specProj_mul_self hx γ⟩

/-- `P(F)x = γF`, and every orthonormal basis of `im F` consists of eigenvectors of `x`. -/
theorem face_diagonal (hx : xᵀ = x) {B : Matrix n κ ℝ} (hB : IsBasis (specProj x γ) B) :
    specProj x γ * x * specProj x γ = γ • specProj x γ ∧ x * B = γ • B := by
  constructor
  · rw [specProj_mul hx, Matrix.smul_mul, specProj_mul_self hx]
  · rw [← hB.mul_left, ← Matrix.mul_assoc, mul_specProj hx, Matrix.smul_mul]

/-- A primitive idempotent: a nonzero idempotent that is not a sum of two orthogonal nonzero
idempotents. -/
def IsPrimitive (c : Matrix n n ℝ) : Prop :=
  IsProj c ∧ c ≠ 0 ∧ ∀ a b, IsProj a → IsProj b → a * b = 0 → a + b = c → a = 0 ∨ b = 0

/-- The idempotents `c_i = b_i b_iᵀ` of the columns of `B`. -/
def frameOf (B : Matrix n κ ℝ) (i : κ) : Matrix n n ℝ := vecMulVec (B.col i) (B.col i)

omit [DecidableEq n] [Fintype κ] in
lemma frameOf_mul [Finite κ] {B : Matrix n κ ℝ} (hB : Bᵀ * B = 1) (i j : κ) :
    frameOf B i * frameOf B j = if i = j then frameOf B i else 0 := by
  have h1 : B.col i ⬝ᵥ B.col j = (1 : Matrix κ κ ℝ) i j := by rw [← hB]; rfl
  rw [frameOf, frameOf, vecMulVec_mul_vecMulVec, h1, one_apply]
  split_ifs with h
  · subst h; rw [one_smul]
  · rw [zero_smul, vecMulVec_zero]

omit [DecidableEq n] [Fintype κ] in
lemma frameOf_isProj [Finite κ] {B : Matrix n κ ℝ} (hB : Bᵀ * B = 1) (i : κ) :
    IsProj (frameOf B i) := by
  refine ⟨by ext a b; simp [frameOf, vecMulVec_apply, mul_comm], ?_⟩
  rw [frameOf_mul hB, ite_eq_left rfl]

omit [DecidableEq n] [Fintype κ] in
lemma trace_frameOf [Finite κ] {B : Matrix n κ ℝ} (hB : Bᵀ * B = 1) (i : κ) :
    trace (frameOf B i) = 1 := by
  have h1 : B.col i ⬝ᵥ B.col i = (1 : Matrix κ κ ℝ) i i := by rw [← hB]; rfl
  rw [frameOf, trace_vecMulVec, h1, one_apply_eq]

omit [DecidableEq κ] [Fintype n] [DecidableEq n] in
lemma sum_frameOf (B : Matrix n κ ℝ) : ∑ i, frameOf B i = B * Bᵀ := by
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

omit [DecidableEq n] in
/-- A projector is primitive exactly when its trace is one. -/
theorem isPrimitive_iff (hE : IsProj E) : IsPrimitive E ↔ trace E = 1 := by
  constructor
  · rintro ⟨-, h0, h1⟩
    obtain ⟨k, hk⟩ := hE.trace_nat
    obtain ⟨B, hB⟩ := hE.exists_basis (κ := Fin k) (by rw [hk, Fintype.card_fin])
    match k, B, hB, hk with
    | 0, _, _, hk => exact absurd (hE.eq_zero (by simpa using hk)) h0
    | k + 1, B, hB, hk =>
      have h2 := frameOf_isProj hB.1 0
      have hsum := sum_frameOf B
      rw [hB.2] at hsum
      have h3 : E * frameOf B 0 = frameOf B 0 := by
        rw [← hsum, Matrix.sum_mul]
        simp [frameOf_mul hB.1]
      have h4 : frameOf B 0 * E = frameOf B 0 := by
        have := congrArg transpose h3
        rwa [transpose_mul, h2.1, hE.1] at this
      have h5 : IsProj (E - frameOf B 0) := by
        refine ⟨by rw [transpose_sub, hE.1, h2.1], ?_⟩
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hE.2, h3, h4, h2.2]; abel
      rcases h1 _ _ h2 h5 (by rw [Matrix.mul_sub, h4, h2.2, sub_self]) (by abel) with h | h
      · have := trace_frameOf hB.1 0
        rw [h, trace_zero] at this
        exact absurd this (by norm_num)
      · rw [sub_eq_zero.1 h, trace_frameOf hB.1]
  · intro h
    refine ⟨hE, fun h0 => by rw [h0, trace_zero] at h; exact absurd h (by norm_num), ?_⟩
    intro a b ha hb hab hsum
    obtain ⟨j, hj⟩ := ha.trace_nat
    obtain ⟨k, hk⟩ := hb.trace_nat
    have h1 : j + k = 1 := by
      have : (j : ℝ) + k = 1 := by rw [← hj, ← hk, ← trace_add, hsum, h]
      exact_mod_cast this
    rcases Nat.add_eq_one_iff.1 h1 with ⟨hj0, -⟩ | ⟨-, hk0⟩
    · exact Or.inl (ha.eq_zero (by rw [hj, hj0]; simp))
    · exact Or.inr (hb.eq_zero (by rw [hk, hk0]; simp))

/-- An ordered Jordan frame of the face `P(F)J`: orthogonal primitive idempotents `c_i` with sum
`F`, the unit of the face. -/
structure IsFrame (F : Matrix n n ℝ) (c : κ → Matrix n n ℝ) : Prop where
  /-- Each `c_i` is a primitive idempotent. -/
  prim : ∀ i, IsPrimitive (c i)
  /-- Different `c_i` are orthogonal. -/
  orth : ∀ i j, i ≠ j → c i * c j = 0
  /-- The `c_i` sum to the unit of the face. -/
  sum : ∑ i, c i = F

omit [DecidableEq n] in
/-- Lemma 8.2, first sentence: every orthonormal basis of `im F` gives a Jordan frame of the
face. -/
theorem frameOf_isFrame {B : Matrix n κ ℝ} (hB : IsBasis F B) : IsFrame F (frameOf B) :=
  ⟨fun i => (isPrimitive_iff (frameOf_isProj hB.1 i)).2 (trace_frameOf hB.1 i),
    fun i j hij => by rw [frameOf_mul hB.1, ite_eq_right hij], by rw [sum_frameOf, hB.2]⟩

omit [DecidableEq n] in
/-- Every ordered Jordan frame of the face comes from an orthonormal basis. -/
theorem IsFrame.exists_basis {c : κ → Matrix n n ℝ} (hc : IsFrame F c) :
    ∃ B : Matrix n κ ℝ, IsBasis F B ∧ frameOf B = c := by
  have h1 : ∀ i, ∃ b : Matrix n Unit ℝ, IsBasis (c i) b := fun i =>
    (hc.prim i).1.exists_basis (by simpa using (isPrimitive_iff (hc.prim i).1).1 (hc.prim i))
  choose b hb using h1
  set B : Matrix n κ ℝ := Matrix.of fun a i => b i a () with hBdef
  have hframe : frameOf B = c := by
    ext i a a'
    rw [← (hb i).2, Matrix.mul_apply]
    simp [frameOf, vecMulVec_apply, hBdef]
  refine ⟨B, ⟨?_, by rw [← sum_frameOf, hframe, hc.sum]⟩, hframe⟩
  ext i j
  have h2 : (Bᵀ * B) i j = ((b i)ᵀ * b j) () () := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  rw [h2]
  by_cases hij : i = j
  · subst hij; rw [(hb i).1, one_apply_eq, one_apply_eq]
  · have h3 : (b i)ᵀ * b j = 0 := by
      calc (b i)ᵀ * b j = (c i * b i)ᵀ * (c j * b j) := by rw [(hb i).mul_left, (hb j).mul_left]
        _ = (b i)ᵀ * (c i * c j) * b j := by
          rw [transpose_mul, (hc.prim i).1.1]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hc.orth i j hij, Matrix.mul_zero, Matrix.zero_mul]
    rw [h3, one_apply_ne hij]; rfl

omit [DecidableEq n] in
/-- `O(k)` acts simply transitively on the orthonormal bases of `im F`: if `B` is one of them, the
others are exactly the `B R` with `R ∈ O(k)`, and `R` is unique. -/
theorem isBasis_iff {B B' : Matrix n κ ℝ} (hB : IsBasis F B) :
    IsBasis F B' ↔ ∃! R : Matrix κ κ ℝ, R ∈ orthogonalGroup κ ℝ ∧ B' = B * R := by
  constructor
  · intro hB'
    have h1 : B * (Bᵀ * B') = B' := by rw [← Matrix.mul_assoc, hB.2, hB'.mul_left]
    refine ⟨Bᵀ * B', ⟨(mem_orthogonalGroup_iff _ _).2 ?_, h1.symm⟩, ?_⟩
    · rw [transpose_mul, transpose_transpose]
      calc _ = Bᵀ * (B' * B'ᵀ) * B := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB'.2, Matrix.mul_assoc, hB.mul_left, hB.1]
    · rintro R ⟨-, rfl⟩
      rw [← Matrix.mul_assoc, hB.1, Matrix.one_mul]
  · rintro ⟨R, ⟨hR, rfl⟩, -⟩
    have h1 := (mem_orthogonalGroup_iff _ _).1 hR
    refine ⟨?_, ?_⟩
    · rw [transpose_mul]
      calc _ = Rᵀ * (Bᵀ * B) * R := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB.1, Matrix.mul_one, mul_eq_one_comm.1 h1]
    · rw [transpose_mul]
      calc _ = B * (R * Rᵀ) * Bᵀ := by simp only [Matrix.mul_assoc]
        _ = F := by rw [h1, Matrix.mul_one, hB.2]

/-- The subgroup `O(1)^k` of the diagonal matrices in `O(k)`; their entries are `1` or `-1`. -/
def signGroup (κ : Type*) [Fintype κ] [DecidableEq κ] : Subgroup (orthogonalGroup κ ℝ) where
  carrier := {R | ∃ d : κ → ℝ, (R : Matrix κ κ ℝ) = diagonal d}
  one_mem' := ⟨fun _ => 1, by rw [diagonal_one]; rfl⟩
  mul_mem' := by
    rintro R R' ⟨d, hd⟩ ⟨d', hd'⟩
    refine ⟨fun i => d i * d' i, ?_⟩
    rw [Submonoid.coe_mul, hd, hd', diagonal_mul_diagonal]
  inv_mem' := by
    rintro R ⟨d, hd⟩
    refine ⟨d, ?_⟩
    change star (R : Matrix κ κ ℝ) = _
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hd, diagonal_transpose]

lemma signGroup_entries {R : orthogonalGroup κ ℝ} {d : κ → ℝ}
    (h : (R : Matrix κ κ ℝ) = diagonal d) (i : κ) : d i = 1 ∨ d i = -1 := by
  have h1 := (mem_orthogonalGroup_iff _ _).1 R.2
  rw [h, diagonal_transpose, diagonal_mul_diagonal] at h1
  have h2 := congrFun (congrFun h1 i) i
  rw [diagonal_apply_eq, one_apply_eq] at h2
  exact mul_self_eq_one_iff.1 h2

omit [DecidableEq n] in
/-- Two bases `B R`, `B R'` give the same ordered frame exactly when `R⁻¹ R'` is a sign matrix. -/
theorem frameOf_eq_iff {B : Matrix n κ ℝ} (hB : IsBasis F B) (R R' : orthogonalGroup κ ℝ) :
    frameOf (B * (R : Matrix κ κ ℝ)) = frameOf (B * (R' : Matrix κ κ ℝ)) ↔
      R⁻¹ * R' ∈ signGroup κ := by
  set C := B * (R : Matrix κ κ ℝ) with hC
  set C' := B * (R' : Matrix κ κ ℝ) with hC'
  have hCb : IsBasis F C := (isBasis_iff hB).2 ⟨R, ⟨R.2, rfl⟩, by
    rintro X ⟨-, hX⟩
    have := congrArg (Bᵀ * ·) hX
    simpa only [hC, ← Matrix.mul_assoc, hB.1, Matrix.one_mul] using this.symm⟩
  have hCb' : IsBasis F C' := (isBasis_iff hB).2 ⟨R', ⟨R'.2, rfl⟩, by
    rintro X ⟨-, hX⟩
    have := congrArg (Bᵀ * ·) hX
    simpa only [hC', ← Matrix.mul_assoc, hB.1, Matrix.one_mul] using this.symm⟩
  have hS : ((R⁻¹ * R' : orthogonalGroup κ ℝ) : Matrix κ κ ℝ) = Cᵀ * C' := by
    have h1 : ((R⁻¹ * R' : orthogonalGroup κ ℝ) : Matrix κ κ ℝ) =
        (R : Matrix κ κ ℝ)ᵀ * (R' : Matrix κ κ ℝ) := by
      change star (R : Matrix κ κ ℝ) * _ = _
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [h1, hC, hC', transpose_mul]
    calc _ = (R : Matrix κ κ ℝ)ᵀ * (Bᵀ * B) * (R' : Matrix κ κ ℝ) := by
          rw [hB.1, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdot : ∀ i j, (Cᵀ * C') i j = C.col i ⬝ᵥ C'.col j := fun _ _ => rfl
  constructor
  · intro h
    refine ⟨fun i => (Cᵀ * C') i i, ?_⟩
    rw [hS]
    ext i j
    by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij, hdot]
      have h1 : frameOf C i *ᵥ C'.col j = frameOf C' i *ᵥ C'.col j := by rw [h]
      have h2 : C'.col i ⬝ᵥ C'.col j = 0 := by
        have : (C'ᵀ * C') i j = 0 := by rw [hCb'.1, one_apply_ne hij]
        exact this
      have h3 : C.col i ⬝ᵥ C.col i = 1 := by
        have : (Cᵀ * C) i i = 1 := by rw [hCb.1, one_apply_eq]
        exact this
      rw [frameOf, frameOf, vecMulVec_mulVec, vecMulVec_mulVec, h2] at h1
      have h4 := congrArg (C.col i ⬝ᵥ ·) h1
      simpa [h3] using h4
  · rintro ⟨d, hd⟩
    have hsq : ∀ i, d i * d i = 1 := fun i => mul_self_eq_one_iff.2 (signGroup_entries hd i)
    rw [hS] at hd
    have h1 : C' = C * diagonal d := by
      rw [← hd, ← Matrix.mul_assoc, hCb.2, hCb'.mul_left]
    ext i a b
    rw [h1, frameOf, frameOf, vecMulVec_apply, vecMulVec_apply]
    simp only [col_apply, mul_diagonal]
    linear_combination (-(C a i * C b i)) * hsq i

/-- Lemma 8.2: the set of ordered Jordan frames of the face is `O(k)/O(1)^k`. The bijection sends
the class of `R` to the frame of the basis `B R`. -/
noncomputable def frameEquiv {B : Matrix n κ ℝ} (hB : IsBasis F B) :
    (orthogonalGroup κ ℝ ⧸ signGroup κ) ≃ {c : κ → Matrix n n ℝ // IsFrame F c} := by
  have hBR : ∀ R : orthogonalGroup κ ℝ, IsBasis F (B * (R : Matrix κ κ ℝ)) := by
    intro R
    refine (isBasis_iff hB).2 ⟨R, ⟨R.2, rfl⟩, ?_⟩
    rintro X ⟨-, hX⟩
    have := congrArg (Bᵀ * ·) hX
    simpa only [← Matrix.mul_assoc, hB.1, Matrix.one_mul] using this.symm
  refine Equiv.ofBijective (fun c => Quotient.liftOn' c
    (fun R => ⟨frameOf (B * (R : Matrix κ κ ℝ)), frameOf_isFrame (hBR R)⟩)
    (fun R R' h => Subtype.ext ((frameOf_eq_iff hB R R').2 (QuotientGroup.leftRel_apply.1 h))))
    ⟨?_, ?_⟩
  · rintro ⟨R⟩ ⟨R'⟩ h
    exact Quotient.sound' (QuotientGroup.leftRel_apply.2
      ((frameOf_eq_iff hB R R').1 (congrArg Subtype.val h)))
  · rintro ⟨c, hc⟩
    obtain ⟨B', hB', rfl⟩ := hc.exists_basis
    obtain ⟨R, ⟨hR, rfl⟩, -⟩ := (isBasis_iff hB).1 hB'
    exact ⟨Quotient.mk'' ⟨R, hR⟩, rfl⟩

omit [DecidableEq n] in
lemma frameEquiv_mk {B : Matrix n κ ℝ} (hB : IsBasis F B) (R : orthogonalGroup κ ℝ) :
    (frameEquiv hB (R : orthogonalGroup κ ℝ ⧸ signGroup κ) : κ → Matrix n n ℝ) =
      frameOf (B * (R : Matrix κ κ ℝ)) := rfl

/-! ### The face is `Sym(k)` -/

/-- The face `P(F)J`: the symmetric matrices with `F y F = y`. -/
def face (F : Matrix n n ℝ) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {y | yᵀ = y ∧ F * y * F = y}
  add_mem' := by
    rintro y z ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [transpose_add, h1, h3], by rw [Matrix.mul_add, Matrix.add_mul, h2, h4]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c y ⟨h1, h2⟩
    exact ⟨by rw [transpose_smul, h1], by rw [Matrix.mul_smul, Matrix.smul_mul, h2]⟩

/-- `P(F)J` is the image of `J` under `P(F) y = F y F`. -/
lemma mem_face_iff (hF : IsProj F) {y : Matrix n n ℝ} :
    y ∈ face F ↔ ∃ z : Sym n, y = F * z.1 * F := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1⟩, h2.symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨by rw [transpose_mul, transpose_mul, hF.1, Sym.transpose_coe, Matrix.mul_assoc], ?_⟩
    calc _ = (F * F) * z.1 * (F * F) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hF.2]

/-- Lemma 8.2, `P(F)J ≅ Sym(k)`: in the coordinates of an orthonormal basis `B` of `im F`,
`y ↦ Bᵀ y B`. -/
def faceEquiv {B : Matrix n κ ℝ} (hB : IsBasis F B) : face F ≃ₗ[ℝ] Sym κ where
  toFun y := ⟨Bᵀ * y.1 * B, by
    rw [mem_Sym, transpose_mul, transpose_mul, transpose_transpose, y.2.1, Matrix.mul_assoc]⟩
  map_add' y z := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c y := Subtype.ext (by simp)
  invFun z := ⟨B * z.1 * Bᵀ, by
    refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, z.2, Matrix.mul_assoc], ?_⟩
    have h1 : Bᵀ * F = Bᵀ := by
      have := congrArg transpose hB.mul_left
      rwa [transpose_mul, hB.isProj.1] at this
    calc _ = (F * B) * z.1 * (Bᵀ * F) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.mul_left, h1]⟩
  left_inv y := Subtype.ext (by
    change B * (Bᵀ * y.1 * B) * Bᵀ = y.1
    calc _ = (B * Bᵀ) * y.1 * (B * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.2, y.2.2])
  right_inv z := Subtype.ext (by
    change Bᵀ * (B * z.1 * Bᵀ) * B = z.1
    calc _ = (Bᵀ * B) * z.1 * (Bᵀ * B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.1, Matrix.one_mul, Matrix.mul_one])

/-- `faceEquiv` respects the matrix product, hence the Jordan product, and sends the unit `F` of the
face to `I`. -/
theorem faceEquiv_mul {B : Matrix n κ ℝ} (hB : IsBasis F B) (y z : face F) :
    Bᵀ * ((1 / 2 : ℝ) • (y.1 * z.1 + z.1 * y.1)) * B =
      ((faceEquiv hB y * faceEquiv hB z : Sym κ) : Matrix κ κ ℝ) ∧ Bᵀ * F * B = 1 := by
  have key : ∀ y z : face F, Bᵀ * (y.1 * z.1) * B = (Bᵀ * y.1 * B) * (Bᵀ * z.1 * B) := by
    intro y z
    have h1 : y.1 * F = y.1 := by
      rw [← y.2.2]; simp only [Matrix.mul_assoc]; rw [hB.isProj.2]
    calc _ = Bᵀ * (y.1 * F * z.1) * B := by rw [h1]
      _ = Bᵀ * (y.1 * (B * Bᵀ) * z.1) * B := by rw [hB.2]
      _ = _ := by simp only [Matrix.mul_assoc]
  constructor
  · rw [Sym.coe_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, key, key]
    rfl
  · rw [Matrix.mul_assoc, hB.mul_left, hB.1]

/-! ### Two-planes -/

/-- `P` is the projector onto a two-plane inside `im F`. -/
def IsPlane (F P : Matrix n n ℝ) : Prop := IsProj P ∧ F * P = P ∧ trace P = 2

omit [DecidableEq n] in
lemma IsPlane.mul_right (hF : IsProj F) (hP : IsPlane F P) : P * F = P := by
  have h := congrArg transpose hP.2.1
  rwa [transpose_mul, hP.1.1, hF.1] at h

omit [DecidableEq n] in
lemma IsPlane.compl (hF : IsProj F) (hP : IsPlane F P) : IsProj (F - P) := by
  refine ⟨by rw [transpose_sub, hF.1, hP.1.1], ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hF.2, hP.2.1, hP.mul_right hF, hP.1.2]; abel

omit [DecidableEq n] in
/-- Orthonormal bases of `P` and of its complement in `F` form an orthonormal basis of `F`. -/
lemma isBasis_fromCols {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (hF : IsProj F)
    (hP : IsPlane F P) {B₁ : Matrix n κ ℝ} {B₂ : Matrix n κ' ℝ} (h₁ : IsBasis P B₁)
    (h₂ : IsBasis (F - P) B₂) : IsBasis F (fromCols B₁ B₂) := by
  have h12 : B₁ᵀ * B₂ = 0 := by
    calc B₁ᵀ * B₂ = (P * B₁)ᵀ * ((F - P) * B₂) := by rw [h₁.mul_left, h₂.mul_left]
      _ = B₁ᵀ * (P * (F - P)) * B₂ := by
        rw [transpose_mul, hP.1.1]; simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [Matrix.mul_sub, hP.mul_right hF, hP.1.2, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  have h21 : B₂ᵀ * B₁ = 0 := by
    have := congrArg transpose h12
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  refine ⟨?_, ?_⟩
  · rw [transpose_fromCols, fromRows_mul_fromCols, h₁.1, h₂.1, h12, h21, fromBlocks_one]
  · rw [transpose_fromCols, fromCols_mul_fromRows, h₁.2, h₂.2]; abel

/-- Two orthonormal bases of `im F` are related by an orthogonal matrix that is the identity on the
complement of `im F` and commutes with `x`. -/
lemma exists_rotation (hx : xᵀ = x) {B B' : Matrix n κ ℝ} (hB : IsBasis (specProj x γ) B)
    (hB' : IsBasis (specProj x γ) B') : ∃ R ∈ orthogonalGroup n ℝ,
      R * (1 - specProj x γ) = 1 - specProj x γ ∧ Commute R x ∧ R * B = B' := by
  have hF := specProj_isProj hx γ
  set F := specProj x γ with hFdef
  have e1 : (1 - F) * (1 - F) = 1 - F := by
    rw [Matrix.sub_mul, Matrix.mul_sub F, hF.2]; simp
  have e2 : Bᵀ * F = Bᵀ := by
    have := congrArg transpose hB.mul_left
    rwa [transpose_mul, hF.1] at this
  have e2' : B'ᵀ * F = B'ᵀ := by
    have := congrArg transpose hB'.mul_left
    rwa [transpose_mul, hF.1] at this
  have e3 : Bᵀ * (1 - F) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, e2, sub_self]
  have e4 : (1 - F) * B = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hB.mul_left, sub_self]
  have e5 : (1 - F)ᵀ = 1 - F := by rw [transpose_sub, transpose_one, hF.1]
  refine ⟨B' * Bᵀ + (1 - F), ?_, ?_, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_add, transpose_mul, transpose_transpose, e5]
    calc _ = B' * (Bᵀ * B) * B'ᵀ + B' * (Bᵀ * (1 - F)) + ((1 - F) * B) * B'ᵀ +
          (1 - F) * (1 - F) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
            simp only [Matrix.mul_assoc]; abel
      _ = 1 := by
        rw [hB.1, e3, e4, e1, Matrix.mul_one, hB'.2, Matrix.mul_zero, Matrix.zero_mul]; abel
  · rw [Matrix.add_mul, Matrix.mul_assoc, e3, Matrix.mul_zero, zero_add, e1]
  · have h1 : x * B' = γ • B' := (face_diagonal hx hB').2
    have h2 : Bᵀ * x = γ • Bᵀ := by
      have := congrArg transpose (face_diagonal hx hB).2
      rwa [transpose_mul, transpose_smul, hx] at this
    rw [Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h2,
      ← Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub,
      hFdef, mul_specProj hx, specProj_mul hx, Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.add_mul, Matrix.mul_assoc, hB.1, Matrix.mul_one, e4, add_zero]

/-- Lemma 8.2: `O(im F) ≅ O(k)` acts transitively on the two-planes inside `im F`. The matrix `R` is
the identity on the complement of `im F`, and it commutes with `x`. -/
theorem plane_transitive (hx : xᵀ = x) (hP : IsPlane (specProj x γ) P)
    (hP' : IsPlane (specProj x γ) P') : ∃ R ∈ orthogonalGroup n ℝ,
      R * (1 - specProj x γ) = 1 - specProj x γ ∧ Commute R x ∧ R * P * Rᵀ = P' := by
  have hF := specProj_isProj hx γ
  obtain ⟨k, hk⟩ := (hP.compl hF).trace_nat
  have hk' : trace (specProj x γ - P') = k := by
    rw [trace_sub, hP'.2.2, ← hk, trace_sub, hP.2.2]
  obtain ⟨B₁, h₁⟩ := hP.1.exists_basis (κ := Fin 2) (by rw [hP.2.2]; simp)
  obtain ⟨B₂, h₂⟩ := (hP.compl hF).exists_basis (κ := Fin k) (by rw [hk]; simp)
  obtain ⟨B₁', h₁'⟩ := hP'.1.exists_basis (κ := Fin 2) (by rw [hP'.2.2]; simp)
  obtain ⟨B₂', h₂'⟩ := (hP'.compl hF).exists_basis (κ := Fin k) (by rw [hk']; simp)
  obtain ⟨R, hR, h3, h4, h5⟩ :=
    exists_rotation hx (isBasis_fromCols hF hP h₁ h₂) (isBasis_fromCols hF hP' h₁' h₂')
  refine ⟨R, hR, h3, h4, ?_⟩
  rw [mul_fromCols] at h5
  have h6 : R * B₁ = B₁' := (fromCols_inj h5).1
  calc R * P * Rᵀ = (R * B₁) * (R * B₁)ᵀ := by
        rw [← h₁.2, transpose_mul]; simp only [Matrix.mul_assoc]
    _ = P' := by rw [h6, h₁'.2]

omit [DecidableEq n] in
/-- For `k ≥ 3` there is more than one two-plane inside `im F`. -/
theorem exists_two_planes {k : ℕ} (hk : 3 ≤ k) (hF : IsProj F) (hrk : trace F = k) :
    ∃ P P', IsPlane F P ∧ IsPlane F P' ∧ P ≠ P' := by
  obtain ⟨B, hB⟩ := hF.exists_basis (κ := Fin k) (by rw [hrk]; simp)
  have hsum : ∀ i, F * frameOf B i = frameOf B i := by
    intro i
    rw [← hB.2, ← sum_frameOf, Matrix.sum_mul]
    simp [frameOf_mul hB.1]
  have key : ∀ i j : Fin k, i ≠ j → IsPlane F (frameOf B i + frameOf B j) := by
    intro i j hij
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [transpose_add, (frameOf_isProj hB.1 i).1, (frameOf_isProj hB.1 j).1]
    · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp [frameOf_mul hB.1, hij, hij.symm]
    · rw [Matrix.mul_add, hsum, hsum]
    · rw [trace_add, trace_frameOf hB.1, trace_frameOf hB.1]; norm_num
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have hbc : b ≠ c := by simp [b, c]
  refine ⟨_, _, key a b hab, key a c hac, fun h => ?_⟩
  have h1 := congrArg (fun X => trace (X * frameOf B b)) h
  simp only [Matrix.add_mul, frameOf_mul hB.1, hab, hbc.symm, ite_true, ite_false, zero_add,
    trace_frameOf hB.1, add_zero, trace_zero] at h1
  exact one_ne_zero h1

omit [DecidableEq n] in
/-- For `k = 2` the only two-plane inside `im F` is `im F` itself. -/
theorem plane_unique (hF : IsProj F) (hrk : trace F = 2) : IsPlane F P ↔ P = F := by
  constructor
  · intro hP
    exact (sub_eq_zero.1 ((hP.compl hF).eq_zero (by rw [trace_sub, hrk, hP.2.2, sub_self]))).symm
  · rintro rfl
    exact ⟨hF, hF.2, hrk⟩

/-- Lemma 8.2, "no canonical two-plane": for `k ≥ 3` no two-plane inside `im F` is fixed by all
orthogonal matrices that commute with `x`. -/
theorem no_invariant_plane {k : ℕ} (hk : 3 ≤ k) (hx : xᵀ = x) (hrk : trace (specProj x γ) = k)
    (hP : IsPlane (specProj x γ) P) : ∃ R ∈ orthogonalGroup n ℝ, Commute R x ∧ R * P * Rᵀ ≠ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨P₁, P₂, h1, h2, hne⟩ := exists_two_planes hk (specProj_isProj hx γ) hrk
  obtain ⟨R₁, hR₁, -, hc₁, e₁⟩ := plane_transitive hx hP h1
  obtain ⟨R₂, hR₂, -, hc₂, e₂⟩ := plane_transitive hx hP h2
  exact hne (by rw [← e₁, ← e₂, hcon R₁ hR₁ hc₁, hcon R₂ hR₂ hc₂])

/-- Lemma 8.2 for selection rules: there is no rule `f` that is equivariant,
`f(R x Rᵀ) = R f(x) Rᵀ` for all orthogonal `R`, and selects a two-plane inside `im F`. -/
theorem no_equivariant_selection {k : ℕ} (hk : 3 ≤ k) (hx : xᵀ = x)
    (hrk : trace (specProj x γ) = k) : ¬∃ f : Matrix n n ℝ → Matrix n n ℝ,
      (∀ R ∈ orthogonalGroup n ℝ, f (R * x * Rᵀ) = R * f x * Rᵀ) ∧
        IsPlane (specProj x γ) (f x) := by
  rintro ⟨f, hf, hP⟩
  obtain ⟨R, hR, hc, hne⟩ := no_invariant_plane hk hx hrk hP
  refine hne ?_
  rw [← hf R hR, hc.eq, Matrix.mul_assoc, (mem_orthogonalGroup_iff _ _).1 hR, Matrix.mul_one]

/-- Lemma 8.2, last sentence: the projector `F` itself is canonical, `F(R x Rᵀ) = R F(x) Rᵀ`. -/
theorem specProj_equivariant (hx : xᵀ = x) (hR : R ∈ orthogonalGroup n ℝ) (γ : ℝ) :
    specProj (R * x * Rᵀ) γ = R * specProj x γ * Rᵀ := by
  obtain ⟨U, d, hU, rfl⟩ := exists_frame hx
  have hRU : (R * U)ᵀ * (R * U) = 1 := by
    rw [transpose_mul]
    calc _ = Uᵀ * (Rᵀ * R) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hR), Matrix.mul_one, hU]
  have h1 : ∀ c : n → ℝ, R * (U * diagonal c * Uᵀ) * Rᵀ = R * U * diagonal c * (R * U)ᵀ := by
    intro c; rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, specProj_frame hRU, specProj_frame hU, h1]

end CommunicationTransport
