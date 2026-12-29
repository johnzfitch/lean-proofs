/-
Proposition 4.1 and Appendix B of "A Mapping Calculus for the Hyperbolic Atlas": the square of
negatives.

On `ℂⁿ⁺¹` with `Q = -x₀² + x₁² + ⋯ + x_n²` the substitutions `N1 = diag(1, i, …, i)` and
`N3 = diag(1, …, 1, i)` commute and carry `{Q = -1}` to the quadrics of `S^n`, `AdS_n` and `dS_n`.
The square `N1² = diag(1, -1, …, -1)` is the geodesic symmetry (`Hyp.geodesic_symmetry` in
`Hyperbolic.lean`). Conjugation by it is the Cartan involution of `𝔰𝔬(n,1)`, which is `-1` on `𝔭`
and so on the line `𝔞`. This is the action `λ ↦ -λ` of the nontrivial Weyl element. The number
`ρ = (n - 1) / 2` is the same for the positive root of `H` and of `-H`, and in `s = ρ + iλ` the
action is `s ↦ 2ρ - s`. The coordinates are indexed by `Fin (n + 2)`, so the paper's `n` is `n + 1`
here and the last coordinate is not the first one.
-/
import AtlasMapping.Ladder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

namespace AtlasMapping

open Matrix Module Complex
open LieAlgebra.Orthogonal (so so')

/-! ### The substitutions -/

/-- `Q = -x₀² + x₁² + ⋯`, over a commutative ring (here `ℝ` or `ℂ`). -/
def Q {R : Type*} [CommRing R] {n : ℕ} (z : Fin (n + 2) → R) : R :=
  -(z 0) ^ 2 + ∑ i : Fin (n + 1), z i.succ ^ 2

/-- `N1 = diag(1, i, …, i)`. -/
noncomputable def N1 (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  diagonal (Fin.cons 1 fun _ => I)

/-- `N3 = diag(1, …, 1, i)`. -/
noncomputable def N3 (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  diagonal (Fin.snoc (fun _ => 1) I)

/-- A real vector as a complex vector. -/
def toC {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

/-- **Proposition 4.1**, `N1 ∘ N3 = N3 ∘ N1`. -/
theorem N1_mul_N3 (n : ℕ) : N1 n * N3 n = N3 n * N1 n := by
  rw [N1, N3, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => mul_comm _ _)

theorem Q_diagonal {n : ℕ} (d x : Fin (n + 2) → ℂ) : Q (diagonal d *ᵥ x) =
    -(d 0 ^ 2 * x 0 ^ 2) + ∑ i : Fin (n + 1), d i.succ ^ 2 * x i.succ ^ 2 := by
  simp only [Q, mulVec_diagonal, mul_pow]

theorem snoc_zero (n : ℕ) : (Fin.snoc (fun _ => 1) I : Fin (n + 2) → ℂ) 0 = 1 :=
  Fin.snoc_castSucc (α := fun _ => ℂ) (n := n + 1) I (fun _ => 1) 0

theorem snoc_succ_castSucc {n : ℕ} (i : Fin n) :
    (Fin.snoc (fun _ => 1) I : Fin (n + 2) → ℂ) i.succ.castSucc = 1 :=
  Fin.snoc_castSucc (α := fun _ => ℂ) (n := n + 1) I (fun _ => 1) i.succ

theorem snoc_last' (n : ℕ) : (Fin.snoc (fun _ => 1) I : Fin (n + 2) → ℂ) (Fin.last _) = I :=
  Fin.snoc_last (α := fun _ => ℂ) (n := n + 1) I (fun _ => 1)

/-- `Q` after `N1` is `-(x₀² + ⋯ + x_n²)`. As an identity of quadratic forms this also says that
the metric induced by `Q` is minus the usual one. -/
theorem Q_N1 {n : ℕ} (x : Fin (n + 2) → ℝ) :
    Q (N1 n *ᵥ toC x) = ((-∑ i, x i ^ 2 : ℝ) : ℂ) := by
  rw [N1, Q_diagonal, Fin.sum_univ_succ (fun i => x i ^ 2)]
  simp only [toC, Fin.cons_zero, Fin.cons_succ, I_sq, one_pow, one_mul, neg_mul,
    Finset.sum_neg_distrib]
  push_cast
  ring

/-- `Q` after `N3` is `-x₀² + x₁² + ⋯ + x_{n-1}² - x_n²`. -/
theorem Q_N3 {n : ℕ} (x : Fin (n + 2) → ℝ) :
    Q (N3 n *ᵥ toC x) =
      ((-(x 0) ^ 2 + ∑ i : Fin n, x i.succ.castSucc ^ 2 - x (Fin.last _) ^ 2 : ℝ) : ℂ) := by
  rw [N3, Q_diagonal, Fin.sum_univ_castSucc]
  simp only [toC, Fin.succ_castSucc, Fin.succ_last, snoc_zero, snoc_succ_castSucc, snoc_last',
    I_sq, one_pow, one_mul, neg_mul]
  push_cast
  ring

/-- `Q` after both is `-(x₀² + ⋯ + x_{n-1}² - x_n²)`, minus the form of `dS_n`. -/
theorem Q_N1_N3 {n : ℕ} (x : Fin (n + 2) → ℝ) :
    Q ((N1 n * N3 n) *ᵥ toC x) =
      ((-(∑ i : Fin (n + 1), x i.castSucc ^ 2 - x (Fin.last _) ^ 2) : ℝ) : ℂ) := by
  rw [N1, N3, diagonal_mul_diagonal, Q_diagonal, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i : Fin (n + 1) => x i.castSucc ^ 2)]
  simp only [toC, Fin.succ_castSucc, Fin.succ_last, snoc_zero, snoc_succ_castSucc, snoc_last',
    Fin.cons_zero, Fin.castSucc_zero]
  have h1 (i : Fin n) : (Fin.cons 1 (fun _ => I) : Fin (n + 2) → ℂ) i.succ.castSucc = I := by
    rw [← Fin.succ_castSucc]
    exact Fin.cons_succ _ _ _
  have h2 : (Fin.cons 1 (fun _ => I) : Fin (n + 2) → ℂ) (Fin.last _) = I := by
    rw [← Fin.succ_last]
    exact Fin.cons_succ _ _ _
  simp only [h1, h2, mul_one, I_sq, I_mul_I, one_pow, one_mul, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

/-! ### The four quadrics -/

/-- The quadric `{Q = -1}` in `ℝⁿ⁺¹`. The space `ℍⁿ` is its sheet `x₀ > 0`. -/
def hyperboloid (n : ℕ) : Set (Fin (n + 2) → ℝ) := {x | Q x = -1}

/-- `S^n = {x₀² + ⋯ + x_n² = 1}`. -/
def sphereQuadric (n : ℕ) : Set (Fin (n + 2) → ℝ) := {x | ∑ i, x i ^ 2 = 1}

/-- `AdS_n = {-x₀² + x₁² + ⋯ + x_{n-1}² - x_n² = -1}`. -/
def adsQuadric (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  {x | -(x 0) ^ 2 + ∑ i : Fin n, x i.succ.castSucc ^ 2 - x (Fin.last _) ^ 2 = -1}

/-- `dS_n = {x₀² + ⋯ + x_{n-1}² - x_n² = 1}`. -/
def dsQuadric (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  {x | ∑ i : Fin (n + 1), x i.castSucc ^ 2 - x (Fin.last _) ^ 2 = 1}

/-- **Proposition 4.1.** The equation `Q = -1` becomes `S^n` after N1, `AdS_n` after N3 and `dS_n`
after both. -/
theorem quadrics (n : ℕ) :
    {x : Fin (n + 2) → ℝ | Q (toC x) = -1} = hyperboloid n ∧
      {x : Fin (n + 2) → ℝ | Q (N1 n *ᵥ toC x) = -1} = sphereQuadric n ∧
      {x : Fin (n + 2) → ℝ | Q (N3 n *ᵥ toC x) = -1} = adsQuadric n ∧
      {x : Fin (n + 2) → ℝ | Q ((N1 n * N3 n) *ᵥ toC x) = -1} = dsQuadric n := by
  have h (r : ℝ) : (r : ℂ) = -1 ↔ r = -1 := by
    rw [← ofReal_one, ← ofReal_neg, ofReal_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x
  · have h1 : Q (toC x) = ((Q x : ℝ) : ℂ) := by simp [Q, toC]
    simp only [Set.mem_ofPred_eq, hyperboloid]
    rw [h1, h]
  · simp only [Set.mem_ofPred_eq, sphereQuadric]
    rw [Q_N1, h, neg_inj]
  · simp only [Set.mem_ofPred_eq, adsQuadric]
    rw [Q_N3, h]
  · simp only [Set.mem_ofPred_eq, dsQuadric]
    rw [Q_N1_N3, h, neg_inj]

/-- The quadric `{Q = -1}` has two sheets: it contains the base point and its negative. -/
theorem two_sheets (n : ℕ) :
    (Pi.single 0 1 : Fin (n + 2) → ℝ) ∈ hyperboloid n ∧
      -(Pi.single 0 1 : Fin (n + 2) → ℝ) ∈ hyperboloid n := by
  constructor <;> simp [hyperboloid, Q, Fin.succ_ne_zero]

/-! ### The square of N1 -/

/-- `N1² = diag(1, -1, …, -1)`. -/
theorem N1_sq (n : ℕ) : N1 n * N1 n = diagonal (Fin.cons 1 fun _ => -1) := by
  rw [N1, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The coordinates `x₁, …, x_n, x₀` of `so1` and the coordinates `x₀, x₁, …, x_n` of the paper. -/
def coord {n : ℕ} : Fin (n + 1) ⊕ Fin 1 → Fin (n + 2) := Sum.elim Fin.succ fun _ => 0

/-- **Proposition 4.1**, "Conjugation by it is the Cartan involution": `X ↦ N1² X N1²` is the
Cartan involution of `𝔰𝔬(n,1)`. -/
theorem N1_sq_conj {n : ℕ} (X : so1 (n + 1)) :
    (N1 n * N1 n).submatrix coord coord * X.1.map ofReal *
        (N1 n * N1 n).submatrix coord coord = (cartan X).1.map ofReal := by
  have h : (N1 n * N1 n).submatrix coord coord =
      diagonal (Sum.elim (fun _ => -1) fun _ => 1 : Fin (n + 1) ⊕ Fin 1 → ℂ) := by
    rw [N1_sq]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [coord, diagonal_apply]
    · simp [coord, Fin.succ_ne_zero]
    · simp [coord, (Fin.succ_ne_zero _).symm]
    · rw [Subsingleton.elim i j]
      simp [coord]
  rw [h, cartan_coe]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

section Weyl

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- "So it is `-1` on `𝔭` and hence on `𝔞`." -/
theorem cartan_boost (v : m → ℝ) : cartan (el (0 : so m ℝ) v) = -el 0 v :=
  (cartan_eq_neg_iff _).2 rfl

/-- The line `𝔞 = ℝ H` for the boost `H` along `e`. -/
def boostLine (e : m → ℝ) : Submodule ℝ (so' m (Fin 1) ℝ) := Submodule.span ℝ {el 0 e}

theorem cartan_boostLine (e : m → ℝ) (X : boostLine e) : cartan X.1 = -X.1 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 X.2
  rw [← hc, map_smul, cartan_boost, smul_neg]

/-- **Proposition 4.1**, "acts as `λ ↦ -λ` on the imaginary spectral coordinate". A spectral
parameter is a linear functional `ν : 𝔞 → ℂ`, and the involution carries it to `-ν`. -/
theorem cartan_param (e : m → ℝ) (ν : boostLine e →ₗ[ℝ] ℂ) (X : boostLine e) :
    ν ⟨cartan X.1, (cartan_boostLine e X).symm ▸ (boostLine e).neg_mem X.2⟩ = -ν X := by
  rw [← map_neg]
  exact congrArg ν (Subtype.ext (cartan_boostLine e X))

/-- "The involution permutes the restricted root spaces": it maps the root space of `H` to that of
`-H`, so it exchanges the two choices of the positive root. -/
theorem cartan_mem_rootSpace (e : m → ℝ) (X : so' m (Fin 1) ℝ) :
    cartan X ∈ rootSpace (-e) ↔ X ∈ rootSpace e := by
  have h : el (0 : so m ℝ) (-e) = cartan (el 0 e) := rfl
  change ⁅el 0 (-e), cartan X⁆ = cartan X ↔ ⁅el 0 e, X⁆ = X
  rw [h, ← LieEquiv.map_lie]
  exact cartan.injective.eq_iff

/-- `N1²` "leaves the number `ρ` unchanged": half the multiplicity of the positive root is the
number `ρ_n` for `H` and for its image `-H`. -/
theorem rho_neg {n : ℕ} {e : Fin n → ℝ} (he : e ⬝ᵥ e = 1) :
    (finrank ℝ (rootSpace e) : ℝ) / 2 = rho n ∧ (finrank ℝ (rootSpace (-e)) : ℝ) / 2 = rho n :=
  ⟨(rho_eq_multiplicity he).symm, (rho_eq_multiplicity (by simpa using he)).symm⟩

/-- **Proposition 4.1**, "so it reproduces N2 on the spectral side". A parameter `ν : 𝔞 → ℂ` has
the coordinate `s = ρ_n + ν(H)`. The involution changes `s` to `2ρ_n - s`. -/
theorem cartan_reflects {n : ℕ} (e : Fin n → ℝ) (ν : boostLine e →ₗ[ℝ] ℂ) (X : boostLine e) :
    (rho n : ℂ) + ν ⟨cartan X.1, (cartan_boostLine e X).symm ▸ (boostLine e).neg_mem X.2⟩ =
      R n (rho n + ν X) := by
  rw [cartan_param, R, Equiv.subLeft_apply]
  ring

/-- The Weyl group has only the two elements `±1`: a rotation `k` that maps the direction `e` of `𝔞`
to a multiple of itself maps it to `e` or to `-e`. -/
theorem weyl_group (k : orthogonalGroup m ℝ) {e : m → ℝ} (he : e ≠ 0) {c : ℝ}
    (h : k.1 *ᵥ e = c • e) : c = 1 ∨ c = -1 := by
  have h1 : (k.1 *ᵥ e) ⬝ᵥ (k.1 *ᵥ e) = e ⬝ᵥ e := by
    have h2 : k.1ᵀ * k.1 = 1 := (mem_orthogonalGroup_iff' m ℝ).1 k.2
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]
  rw [h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h1
  have h3 : e ⬝ᵥ e ≠ 0 := fun h => he (dotProduct_self_eq_zero.1 h)
  have h4 : c * c = 1 := mul_right_cancel₀ h3 (h1.trans (one_mul _).symm)
  exact mul_self_eq_one_iff.1 h4

/-- For `n ≥ 2` the nontrivial element is realized in `K = SO(n)`: there is a rotation with
`e_i ↦ -e_i`. -/
theorem exists_weyl_element [Nontrivial m] (i : m) :
    ∃ k ∈ specialOrthogonalGroup m ℝ, k *ᵥ Pi.single i 1 = -Pi.single i 1 := by
  obtain ⟨j, hj⟩ := exists_ne i
  let d (a : m) : m → ℝ := Function.update 1 a (-1)
  have hd (a b : m) : d a b * d a b = 1 := by
    rcases eq_or_ne b a with rfl | h <;> simp [d, *]
  have hp (a : m) : ∏ b, d a b = -1 := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ a)]
    simp
  refine ⟨diagonal fun a => d i a * d j a, mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun a => ?_)
    linear_combination (d j a * d j a) * hd i a + hd j a
  · rw [det_diagonal, Finset.prod_mul_distrib, hp, hp]
    norm_num
  · ext a
    rw [mulVec_diagonal]
    rcases eq_or_ne a i with rfl | h
    · simp [d, hj.symm]
    · simp [h]

end Weyl

/-- `N1²` has determinant `(-1)ⁿ`. So for odd `n` it is an element of `O(n,1)` and not of
`SO(n,1)`. -/
theorem det_N1_sq (n : ℕ) : (N1 n * N1 n).det = (-1) ^ (n + 1) := by
  rw [N1_sq, det_diagonal, Fin.prod_univ_succ]
  simp

/-! ### The reflection of the spectral parameter -/

/-- N2 in the coordinate `s = ρ + iλ`: the involution `λ ↦ -λ` is `s ↦ 2ρ - s`. -/
theorem reflect_param (ρ lam : ℂ) : 2 * ρ - (ρ + I * lam) = ρ + I * -lam := by ring

/-- N2 "has the single fixed point `s = ρ`". -/
theorem reflect_fixed_iff (ρ s : ℂ) : 2 * ρ - s = s ↔ s = ρ := by
  constructor
  · intro h
    linear_combination (-1 / 2 : ℂ) * h
  · rintro rfl
    ring

/-- N2 "maps the unitary axis `Re s = ρ` to itself". -/
theorem reflect_axis (ρ : ℝ) {s : ℂ} (h : s.re = ρ) : (2 * (ρ : ℂ) - s).re = ρ := by
  simp [h]
  ring

/-- The eigenvalue `s (2ρ - s)` is invariant under the reflection. -/
theorem eigenvalue_reflect (ρ s : ℂ) :
    (2 * ρ - s) * (2 * ρ - (2 * ρ - s)) = s * (2 * ρ - s) := by ring

/-! ### Appendix B: the loop around the square -/

/-- The diagonal of `(N1 N3)²`: `1, -1, …, -1, 1`. -/
def loopDiag (n : ℕ) : Fin (n + 2) → ℂ := Fin.cons 1 (Fin.snoc (fun _ => -1) 1 : Fin (n + 1) → ℂ)

@[simp] theorem loopDiag_zero (n : ℕ) : loopDiag n 0 = 1 := rfl

@[simp] theorem loopDiag_mid {n : ℕ} (i : Fin n) : loopDiag n i.castSucc.succ = -1 :=
  Fin.snoc_castSucc (α := fun _ => ℂ) (n := n) 1 (fun _ => -1) i

@[simp] theorem loopDiag_last (n : ℕ) : loopDiag n (Fin.last n).succ = 1 :=
  Fin.snoc_last (α := fun _ => ℂ) (n := n) 1 (fun _ => -1)

theorem loopDiag_sq {n : ℕ} (i : Fin (n + 2)) : loopDiag n i ^ 2 = 1 := by
  refine Fin.cases (by simp) (fun j => ?_) i
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [loopDiag_last, one_pow]
  · rw [loopDiag_mid, neg_one_sq]

/-- **Appendix B**, for every `n`: `(N1 N3)² = N1² N3² = diag(1, -1, …, -1, 1)`. -/
theorem loop (n : ℕ) :
    (N1 n * N3 n) ^ 2 = N1 n ^ 2 * N3 n ^ 2 ∧ (N1 n * N3 n) ^ 2 = diagonal (loopDiag n) := by
  have h1 : Commute (N1 n) (N3 n) := N1_mul_N3 n
  refine ⟨h1.mul_pow 2, ?_⟩
  rw [N1, N3, diagonal_mul_diagonal, diagonal_pow]
  refine congrArg diagonal (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Pi.pow_apply, Fin.cons_succ, Fin.succ_last, snoc_last', ← Fin.succ_last, loopDiag_last,
        I_mul_I]
      norm_num
    · rw [Pi.pow_apply, Fin.cons_succ, Fin.succ_castSucc, snoc_succ_castSucc, ← Fin.succ_castSucc,
        loopDiag_mid, mul_one, I_sq]

/-- **Appendix B**: for `ℍ⁴` the loop is `diag(1, -1, -1, -1, 1)`. -/
theorem loop_four : (N1 3 * N3 3) ^ 2 = diagonal ![1, -1, -1, -1, 1] := by
  rw [(loop 3).2]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The loop preserves `Q`. -/
theorem Q_loop {n : ℕ} (z : Fin (n + 2) → ℂ) : Q ((N1 n * N3 n) ^ 2 *ᵥ z) = Q z := by
  rw [(loop n).2, Q_diagonal]
  simp only [loopDiag_sq, one_mul]
  rfl

/-- The loop fixes the base point `e₀`, and it keeps the coordinate `x₀`, so also the sheet. -/
theorem loop_base {n : ℕ} (z : Fin (n + 2) → ℂ) :
    (N1 n * N3 n) ^ 2 *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧ ((N1 n * N3 n) ^ 2 *ᵥ z) 0 = z 0 := by
  rw [(loop n).2]
  constructor
  · ext i
    rw [mulVec_diagonal]
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [h]
  · rw [mulVec_diagonal, loopDiag_zero, one_mul]

/-- The loop is `-1` on the direction `𝔞` along `x₁` (and along `x₁, …, x_{n-1}`): conjugation by it
maps the boost along such a direction to its negative. -/
theorem loop_boost {n : ℕ} (i : Fin n) :
    ((N1 n * N3 n) ^ 2).submatrix coord coord *
        (el (0 : so (Fin (n + 1)) ℝ) (Pi.single i.castSucc 1)).1.map ofReal *
        ((N1 n * N3 n) ^ 2).submatrix coord coord =
      -(el (0 : so (Fin (n + 1)) ℝ) (Pi.single i.castSucc 1)).1.map ofReal := by
  have hinj : Function.Injective (coord (n := n)) := by
    rintro (a | a) (b | b) h
    · exact congrArg _ (Fin.succ_injective _ h)
    · exact absurd h (Fin.succ_ne_zero a)
    · exact absurd h.symm (Fin.succ_ne_zero b)
    · exact congrArg _ (Subsingleton.elim a b)
  rw [(loop n).2, submatrix_diagonal _ _ hinj]
  ext a b
  rw [mul_diagonal, diagonal_mul]
  rcases a with a | a <;> rcases b with b | b
  · simp [el, elMat]
  · rcases eq_or_ne a i.castSucc with rfl | h
    · simp [el, elMat, coord]
    · simp [el, elMat, h]
  · rcases eq_or_ne b i.castSucc with rfl | h
    · simp [el, elMat, coord]
    · simp [el, elMat, h]
  · simp [el, elMat]

/-- The loop has the determinant `(-1)ⁿ⁻¹`, for the paper's `n`. So for `ℍ⁴` it is an element of
`O(4,1)` and not of `SO(4,1)`. -/
theorem det_loop (n : ℕ) : ((N1 n * N3 n) ^ 2).det = (-1) ^ n := by
  rw [(loop n).2, det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp [-Fin.succ_last]

/-- "If the two return arrows use the inverse substitutions instead, the loop is the identity." -/
theorem loop_inverse (n : ℕ) : (N3 n)⁻¹ * (N1 n)⁻¹ * N3 n * N1 n = 1 := by
  have h1 : IsUnit (N1 n * N3 n) := by
    have h2 : (N1 n * N3 n) ^ 2 * (N1 n * N3 n) ^ 2 = 1 := by
      rw [(loop n).2, diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i => by rw [← sq, loopDiag_sq])
    have h3 : IsUnit ((N1 n * N3 n) ^ 2) := IsUnit.of_mul_eq_one _ h2
    exact (isUnit_pow_iff two_ne_zero).1 h3
  rw [← Matrix.mul_inv_rev, Matrix.mul_assoc, ← N1_mul_N3]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h1)

end AtlasMapping
