/-
"Ramanujan's Completion Machine", Section 8: slash actions and the triangular packaging of a defect,
Theorem 8.1(1) and (3).

A group `G` acts on a set `X`, in the paper `Γ₀(4f²)` on the upper half-plane, and `J(γ, τ)` is an
automorphy factor with values in `ℂˣ`. Then `(F|γ)(τ) = J(γ, τ)⁻¹ F(γτ)` is a right action on the
functions on `X`, and the defect of `F` is the off-diagonal entry of a matrix that is a cocycle
twisted by `J`. The paper states this for `P_χ` and `J_χ`; the proof uses nothing about them, and
the statements here are for every `F` and every `J`.
-/
import CompletionMachine.Cohomology
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CompletionMachine

open MulOpposite Matrix

variable {G X : Type*} [Group G] [MulAction G X]

/-- An automorphy factor: a function `J : G → X → ℂˣ` with
`J(γ₁γ₂, τ) = J(γ₁, γ₂τ) J(γ₂, τ)`. -/
def IsAutomorphyFactor (J : G → X → ℂˣ) : Prop :=
  ∀ g h x, J (g * h) x = J g (h • x) * J h x

lemma IsAutomorphyFactor.one {J : G → X → ℂˣ} (hJ : IsAutomorphyFactor J) (x : X) : J 1 x = 1 := by
  have := hJ 1 1 x
  rwa [one_smul, one_mul, eq_comm, mul_eq_left] at this

/-- The space of functions on `X`, with the slash action of the automorphy factor `J`. -/
@[nolint unusedArguments]
def SlashFun {J : G → X → ℂˣ} (_ : IsAutomorphyFactor J) : Type _ := X → ℂ

section Action

variable {J : G → X → ℂˣ} (hJ : IsAutomorphyFactor J)

noncomputable instance : AddCommGroup (SlashFun hJ) := inferInstanceAs (AddCommGroup (X → ℂ))

noncomputable instance : Module ℂ (SlashFun hJ) := inferInstanceAs (Module ℂ (X → ℂ))

/-- The slash action `(F|g)(x) = J(g, x)⁻¹ F(gx)`, a right action of `G`. -/
noncomputable instance : DistribMulAction Gᵐᵒᵖ (SlashFun hJ) where
  smul g F := fun x => ((J g.unop x)⁻¹ : ℂˣ) * F (g.unop • x)
  one_smul F := funext fun x => by
    change (((J 1 x)⁻¹ : ℂˣ) : ℂ) * F ((1 : G) • x) = F x
    rw [hJ.one, one_smul]; simp
  mul_smul g h F := funext fun x => by
    change (((J (h.unop * g.unop) x)⁻¹ : ℂˣ) : ℂ) * F ((h.unop * g.unop) • x) =
      ((J g.unop x)⁻¹ : ℂˣ) * (((J h.unop (g.unop • x))⁻¹ : ℂˣ) * F (h.unop • g.unop • x))
    rw [hJ, mul_smul, mul_inv, Units.val_mul]; ring
  smul_zero g := funext fun x => by
    change _ * (0 : ℂ) = 0
    rw [mul_zero]
  smul_add g F F' := funext fun x => by
    change _ * (F _ + F' _) = _ * F _ + _ * F' _
    rw [mul_add]

instance : SMulCommClass Gᵐᵒᵖ ℂ (SlashFun hJ) := ⟨fun g t F => funext fun x => by
  change ((J g.unop x)⁻¹ : ℂˣ) * (t * F (g.unop • x)) = t * (((J g.unop x)⁻¹ : ℂˣ) * F _)
  ring⟩

/-- The formula for the slash action. -/
theorem slash_apply (F : SlashFun hJ) (g : G) (x : X) :
    (op g • F) x = (J g x : ℂ)⁻¹ * F (g • x) := by
  rw [← Units.val_inv_eq_inv_val]; rfl

theorem slash_defect_apply (F : SlashFun hJ) (g : G) (x : X) :
    defect F g x = (J g x : ℂ)⁻¹ * F (g • x) - F x := by rw [← slash_apply]; rfl

/-! ### The triangular packaging -/

/-- `φ(γ, τ) = (F|γ)(τ) - F(τ)`. -/
noncomputable def offDiag (F : SlashFun hJ) (g : G) (x : X) : ℂ := defect F g x

/-- `M(γ, τ) = [[1, φ(γ, τ)], [0, 1]]`. -/
noncomputable def triM (F : SlashFun hJ) (g : G) (x : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, offDiag hJ F g x; 0, 1]

/-- `Δ(γ, τ) = diag(J(γ, τ), 1)`. -/
noncomputable def diagJ (J : G → X → ℂˣ) (g : G) (x : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(J g x : ℂ), 0; 0, 1]

/-- The column vector `𝐅(τ) = (F(τ), 1)ᵀ`. -/
def packed (F : SlashFun hJ) (x : X) : Fin 2 → ℂ := ![F x, 1]

/-- The mixed-weight slash `(𝐅|γ)(τ) = diag(J(γ, τ), 1)⁻¹ 𝐅(γτ)`. -/
noncomputable def mixedSlash (J : G → X → ℂˣ) (v : X → Fin 2 → ℂ) (g : G) (x : X) : Fin 2 → ℂ :=
  (diagJ J g x)⁻¹ *ᵥ v (g • x)

omit [Group G] [MulAction G X] in
lemma diagJ_inv (J : G → X → ℂˣ) (g : G) (x : X) :
    (diagJ J g x)⁻¹ = !![(J g x : ℂ)⁻¹, 0; 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagJ, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp

/-- The mixed-weight slash of `𝐅` is `((F|γ)(τ), 1)ᵀ`. -/
theorem mixedSlash_packed (F : SlashFun hJ) (g : G) (x : X) :
    mixedSlash J (packed hJ F) g x = ![(op g • F) x, 1] := by
  rw [mixedSlash, diagJ_inv, slash_apply, packed]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Theorem 8.1**(1), for every `F` and every automorphy factor `J`:
`(𝐅|γ)(τ) = M(γ, τ) 𝐅(τ)`. -/
theorem triangular_one (F : SlashFun hJ) (g : G) (x : X) :
    mixedSlash J (packed hJ F) g x = triM hJ F g x *ᵥ packed hJ F x := by
  rw [mixedSlash_packed, packed, triM, offDiag]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, slash_defect_apply, slash_apply]
    simp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Theorem 8.1**(3), first formula, for every `F` and every automorphy factor `J`:
`φ(γ₁γ₂, τ) = J(γ₂, τ)⁻¹ φ(γ₁, γ₂τ) + φ(γ₂, τ)`. -/
theorem offDiag_mul (F : SlashFun hJ) (g h : G) (x : X) :
    offDiag hJ F (g * h) x = (J h x : ℂ)⁻¹ * offDiag hJ F g (h • x) + offDiag hJ F h x := by
  have := congrFun (defect_mul F g h) x
  rw [offDiag, this]
  change (op h • defect F g) x + defect F h x = _
  rw [slash_apply]; rfl

/-- **Theorem 8.1**(3), second formula:
`M(γ₁γ₂, τ) = Δ(γ₂, τ)⁻¹ M(γ₁, γ₂τ) Δ(γ₂, τ) M(γ₂, τ)`. -/
theorem triM_mul (F : SlashFun hJ) (g h : G) (x : X) :
    triM hJ F (g * h) x =
      (diagJ J h x)⁻¹ * triM hJ F g (h • x) * diagJ J h x * triM hJ F h x := by
  rw [diagJ_inv, triM, offDiag_mul, triM, triM, diagJ]
  simp only [Matrix.mul_fin_two]
  have hne : (J h x : ℂ) ≠ 0 := (J h x).ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  field_simp
  ring

/-- The two formulas of **Theorem 8.1**(3) are equivalent: for any function `φ` on `G × X` the
formula for `φ(γ₁γ₂, τ)` holds exactly when the formula for the matrices `[[1, φ], [0, 1]]` does. -/
theorem triangular_iff (J : G → X → ℂˣ) (φ : G → X → ℂ) (g h : G) (x : X) :
    φ (g * h) x = (J h x : ℂ)⁻¹ * φ g (h • x) + φ h x ↔
      (!![1, φ (g * h) x; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
        (diagJ J h x)⁻¹ * !![1, φ g (h • x); 0, 1] * diagJ J h x * !![1, φ h x; 0, 1] := by
  have hne : (J h x : ℂ) ≠ 0 := (J h x).ne_zero
  have e : (diagJ J h x)⁻¹ * !![1, φ g (h • x); 0, 1] * diagJ J h x * !![1, φ h x; 0, 1] =
      !![1, (J h x : ℂ)⁻¹ * φ g (h • x) + φ h x; 0, 1] := by
    rw [diagJ_inv, diagJ]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
    ring
  rw [e]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  simpa using congrFun (congrFun h 0) 1

end Action

end CompletionMachine
