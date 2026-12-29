/-
"Three Models, One Forcing", Section 2: the metaplectic group `Mp₂(ℝ)`, in the concrete model of the
paper. An element is a pair of a matrix `γ ∈ SL₂(ℝ)` and a holomorphic square root of `cτ+d` on the
upper half-plane. Mathlib has no metaplectic group.

The file proves that this is a double cover of `SL₂(ℝ)` that does not split, defines the lifts of
the subgroups `N`, `A` and `K`, and proves the Iwasawa decomposition. An element is determined by
its action on the point `i` and by the value of its square root there, and all identities are
checked at this point.
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

namespace ThreeModels

open Complex Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups Manifold

/-- The point `i` of the upper half-plane. -/
local notation "𝐢" => UpperHalfPlane.I

/-! ### The automorphy factor -/

/-- The automorphy factor `j(γ,τ) = cτ + d`. -/
noncomputable def jac (γ : SL(2, ℝ)) (τ : ℍ) : ℂ := (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)

lemma jac_eq_denom (γ : SL(2, ℝ)) (τ : ℍ) : jac γ τ = denom (γ : GL (Fin 2) ℝ) τ := rfl

lemma jac_ne_zero (γ : SL(2, ℝ)) (τ : ℍ) : jac γ τ ≠ 0 := by
  rw [jac_eq_denom]; exact denom_ne_zero _ _

lemma coe_act (γ : SL(2, ℝ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + γ 0 1) / jac γ τ :=
  coe_specialLinearGroup_apply γ τ

lemma jac_mul (γ δ : SL(2, ℝ)) (τ : ℍ) : jac (γ * δ) τ = jac γ (δ • τ) * jac δ τ := by
  have h := jac_ne_zero δ τ
  rw [jac, jac, coe_act]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  rw [jac]
  push_cast
  ring

lemma jac_one (τ : ℍ) : jac 1 τ = 1 := by simp [jac]

lemma mdiff_jac (γ : SL(2, ℝ)) : MDiff (jac γ) := mdifferentiable_denom (γ : GL (Fin 2) ℝ)

lemma mdiff_act (γ : SL(2, ℝ)) : MDiff (fun τ : ℍ => γ • τ) :=
  mdifferentiable_smul (g := (γ : GL (Fin 2) ℝ)) (by simp)

/-! ### The group -/

/-- An element of the metaplectic group `Mp₂(ℝ)`: a matrix `γ ∈ SL₂(ℝ)` with a holomorphic square
root `root` of the automorphy factor `τ ↦ cτ+d` on the upper half-plane. -/
@[ext]
structure Mp where
  /-- The matrix `γ`. -/
  mat : SL(2, ℝ)
  /-- The square root `j̃(γ̃, ·)`. -/
  root : ℍ → ℂ
  holo : MDiff root
  sq : ∀ τ, root τ ^ 2 = jac mat τ

lemma Mp.root_ne_zero (g : Mp) (τ : ℍ) : g.root τ ≠ 0 := fun h =>
  jac_ne_zero g.mat τ (by rw [← g.sq, h]; ring)

noncomputable instance : One Mp :=
  ⟨⟨1, fun _ => 1, mdifferentiable_const, fun τ => by rw [jac_one, one_pow]⟩⟩

/-- The product `(γ, r)(δ, s) = (γδ, τ ↦ r(δτ) s(τ))`. -/
noncomputable instance : Mul Mp :=
  ⟨fun g h => ⟨g.mat * h.mat, fun τ => g.root (h.mat • τ) * h.root τ,
    (g.holo.comp (mdiff_act h.mat)).mul h.holo, fun τ => by
      rw [mul_pow, g.sq, h.sq, jac_mul]⟩⟩

noncomputable instance : Inv Mp :=
  ⟨fun g => ⟨g.mat⁻¹, fun τ => g.root (g.mat⁻¹ • τ) * jac g.mat⁻¹ τ,
    (g.holo.comp (mdiff_act g.mat⁻¹)).mul (mdiff_jac _), fun τ => by
      have h := jac_mul g.mat g.mat⁻¹ τ
      rw [mul_inv_cancel, jac_one] at h
      rw [mul_pow, g.sq, pow_two, ← mul_assoc, ← h, one_mul]⟩⟩

@[simp] lemma Mp.mat_one : (1 : Mp).mat = 1 := rfl
@[simp] lemma Mp.root_one (τ : ℍ) : (1 : Mp).root τ = 1 := rfl
@[simp] lemma Mp.mat_mul (g h : Mp) : (g * h).mat = g.mat * h.mat := rfl
@[simp] lemma Mp.root_mul (g h : Mp) (τ : ℍ) :
    (g * h).root τ = g.root (h.mat • τ) * h.root τ := rfl
@[simp] lemma Mp.mat_inv (g : Mp) : (g⁻¹).mat = g.mat⁻¹ := rfl
lemma Mp.root_inv (g : Mp) (τ : ℍ) : (g⁻¹).root τ = g.root (g.mat⁻¹ • τ) * jac g.mat⁻¹ τ := rfl

/-- `Mp₂(ℝ)` is a group. -/
noncomputable instance Mp.instGroup : Group Mp := Group.ofLeftAxioms
  (fun a b c => Mp.ext (mul_assoc _ _ _) (by
    funext τ
    simp only [root_mul, mat_mul, mul_smul, mul_assoc]))
  (fun a => Mp.ext (one_mul _) (by funext τ; simp))
  (fun a => Mp.ext (inv_mul_cancel _) (by
    funext τ
    have h := jac_mul a.mat⁻¹ a.mat τ
    rw [inv_mul_cancel, jac_one] at h
    rw [root_mul, root_inv, inv_smul_smul, root_one, mul_right_comm, ← pow_two, a.sq, mul_comm]
    exact h.symm))

/-- The projection `Mp₂(ℝ) → SL₂(ℝ)`. -/
noncomputable def Mp.proj : Mp →* SL(2, ℝ) where
  toFun := mat
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma Mp.proj_apply (g : Mp) : proj g = g.mat := rfl

/-- The non-trivial element `(1, -1)` of the kernel of `Mp₂(ℝ) → SL₂(ℝ)`. -/
noncomputable def Mp.eps : Mp :=
  ⟨1, fun _ => -1, mdifferentiable_const, fun τ => by rw [jac_one]; ring⟩

@[simp] lemma Mp.mat_eps : eps.mat = 1 := rfl
@[simp] lemma Mp.root_eps (τ : ℍ) : eps.root τ = -1 := rfl

theorem Mp.eps_ne_one : eps ≠ 1 := fun h => by
  have h1 := congrArg (fun g => root g 𝐢) h
  simp only [root_eps, root_one] at h1
  norm_num at h1

theorem Mp.eps_mul_self : eps * eps = 1 := Mp.ext (by simp) (by funext τ; simp)

theorem Mp.eps_comm (g : Mp) : eps * g = g * eps := Mp.ext (by simp) (by funext τ; simp)

/-- Two elements over the same matrix differ at most by `eps`. -/
theorem Mp.eq_or_eq_mul_eps {g h : Mp} (hm : g.mat = h.mat) : g = h ∨ g = h * eps := by
  have h1 : (fun τ => g.root τ - h.root τ) * (fun τ => g.root τ + h.root τ) = 0 := by
    funext τ
    have h2 := g.sq τ
    rw [hm, ← h.sq] at h2
    simp only [Pi.mul_apply, Pi.zero_apply]
    linear_combination h2
  rcases (UpperHalfPlane.mul_eq_zero_iff (g.holo.sub h.holo) (g.holo.add h.holo)).1 h1 with h2 | h2
  · exact Or.inl (Mp.ext hm (funext fun τ => sub_eq_zero.1 (congrFun h2 τ)))
  · refine Or.inr (Mp.ext (by simpa using hm) (funext fun τ => ?_))
    have h3 := congrFun h2 τ
    simp only [Pi.add_apply, Pi.zero_apply] at h3
    simp only [root_mul, mat_eps, one_smul, root_eps]
    linear_combination h3

/-- **The kernel of `Mp₂(ℝ) → SL₂(ℝ)`** is `{1, eps}`, a group of order two. -/
theorem Mp.proj_eq_one_iff (g : Mp) : proj g = 1 ↔ g = 1 ∨ g = eps := by
  constructor
  · intro h
    have := eq_or_eq_mul_eps (g := g) (h := 1) h
    rwa [one_mul] at this
  · rintro (rfl | rfl) <;> simp

/-- A matrix is determined by its action on `i` and by `j(γ,i)`. -/
lemma Mp.sl_ext {γ δ : SL(2, ℝ)} (h1 : γ • 𝐢 = δ • 𝐢) (h2 : jac γ 𝐢 = jac δ 𝐢) : γ = δ := by
  have h3 : ((γ • 𝐢 : ℍ) : ℂ) = ((δ • 𝐢 : ℍ) : ℂ) := by rw [h1]
  rw [coe_act, coe_act, h2, div_left_inj' (jac_ne_zero _ _)] at h3
  simp only [jac, coe_I] at h2 h3
  have a1 := congrArg re h2
  have a2 := congrArg im h2
  have a3 := congrArg re h3
  have a4 := congrArg im h3
  simp at a1 a2 a3 a4
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a1, a2, a3, a4]

/-- An element of `Mp₂(ℝ)` is determined by its action on `i` and by the value of its square root
at `i`. -/
theorem Mp.ext_I {g h : Mp} (h1 : g.mat • 𝐢 = h.mat • 𝐢) (h2 : g.root 𝐢 = h.root 𝐢) : g = h := by
  have hm : g.mat = h.mat := sl_ext h1 (by rw [← g.sq, ← h.sq, h2])
  rcases eq_or_eq_mul_eps hm with h3 | h3
  · exact h3
  · rw [h3] at h2
    simp only [root_mul, mat_eps, one_smul, root_eps] at h2
    exact absurd (by linear_combination -h2 / 2) (h.root_ne_zero 𝐢)

/-- **The projection is onto**: `cτ+d` has a holomorphic square root on the upper half-plane. -/
theorem Mp.proj_surjective : Function.Surjective proj := by
  intro γ
  rcases eq_or_ne (γ 1 0) 0 with hc | hc
  · refine ⟨⟨γ, fun _ => ((γ 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ), mdifferentiable_const, fun τ => ?_⟩, rfl⟩
    rw [jac, hc, ofReal_zero, zero_mul, zero_add, ← cpow_nat_mul]
    norm_num
  · have hs : ∀ τ : ℍ, jac γ τ ∈ slitPlane := fun τ => Or.inr (by
      simp only [jac, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero hc τ.im_pos.ne')
    refine ⟨⟨γ, fun τ => jac γ τ ^ (1 / 2 : ℂ), ?_, fun τ => ?_⟩, rfl⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      have h := UpperHalfPlane.mdifferentiable_iff.1 (mdiff_jac γ)
      exact h.cpow (differentiableOn_const _) fun z _ => hs _
    · rw [← cpow_nat_mul]
      norm_num

/-- **The cover does not split**: there is no group homomorphism `SL₂(ℝ) → Mp₂(ℝ)` that is a section
of the projection. The matrix `-1` has order two, and its lifts have order four. -/
theorem Mp.not_split : ¬ ∃ s : SL(2, ℝ) →* Mp, ∀ γ, proj (s γ) = γ := by
  rintro ⟨s, hs⟩
  have h1 : (s (-1)) * s (-1) = 1 := by rw [← map_mul]; simp
  have h2 := congrArg (fun g => root g 𝐢) h1
  have h3 : (s (-1)).mat = -1 := hs (-1)
  have h4 : ((-1 : SL(2, ℝ)) • 𝐢 : ℍ) = 𝐢 := by
    ext
    rw [coe_act]
    simp [jac]
  have h5 := (s (-1)).sq 𝐢
  simp only [root_mul, root_one, h3, h4] at h2 h5
  rw [← pow_two, h5] at h2
  simp only [jac] at h2
  norm_num at h2

/-! ### The lifts of `N`, `A`, `K` -/

/-- The matrix `n(x) = (1, x; 0, 1)`. -/
noncomputable def Mp.nMat (x : ℝ) : SL(2, ℝ) := ⟨!![1, x; 0, 1], by simp⟩

/-- The matrix `a(y) = (y^{1/2}, 0; 0, y^{-1/2})`. -/
noncomputable def Mp.aMat (y : ℝ) (hy : 0 < y) : SL(2, ℝ) := ⟨!![√y, 0; 0, 1 / √y], by
  simp [mul_inv_cancel₀ (Real.sqrt_pos.2 hy).ne']⟩

/-- The matrix `k(θ) = (cos θ, sin θ; -sin θ, cos θ)`. -/
noncomputable def Mp.kMat (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq θ]⟩

lemma Mp.jac_nMat (x : ℝ) (τ : ℍ) : jac (nMat x) τ = 1 := by simp [jac, nMat]

lemma Mp.jac_aMat {y : ℝ} (hy : 0 < y) (τ : ℍ) : jac (aMat y hy) τ = ((√y)⁻¹ : ℝ) := by
  simp [jac, aMat]

lemma Mp.jac_kMat (θ : ℝ) (τ : ℍ) : jac (kMat θ) τ = Real.cos θ - τ * Real.sin θ := by
  simp only [jac, kMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast; ring

/-- The lift `ñ(x)` of `n(x)`, with the square root `1`. -/
noncomputable def Mp.nUp (x : ℝ) : Mp :=
  ⟨nMat x, fun _ => 1, mdifferentiable_const, fun τ => by rw [jac_nMat, one_pow]⟩

/-- The lift `ã(y)` of `a(y)`, with the square root `y^{-1/4}`. -/
noncomputable def Mp.aUp (y : ℝ) (hy : 0 < y) : Mp :=
  ⟨aMat y hy, fun _ => (y ^ (-1 / 4 : ℝ) : ℝ), mdifferentiable_const, fun τ => by
    rw [jac_aMat, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hy.le]
    norm_num⟩

/-- `e^{iθ}(cos θ - τ sin θ)` is not in `(-∞, 0]` for `τ` in the upper half-plane. -/
lemma Mp.kRoot_mem (θ : ℝ) (τ : ℍ) :
    exp (θ * I) * (Real.cos θ - τ * Real.sin θ) ∈ slitPlane := by
  have hy := τ.im_pos
  have h1 := Real.sin_sq_add_cos_sq θ
  have hτ : (τ : ℂ) = τ.re + τ.im * I := (re_add_im (τ : ℂ)).symm
  have e : exp (θ * I) * (Real.cos θ - τ * Real.sin θ) =
      ((Real.cos θ * (Real.cos θ - τ.re * Real.sin θ) + τ.im * Real.sin θ ^ 2 : ℝ) : ℂ) +
      ((Real.sin θ * ((Real.cos θ - τ.re * Real.sin θ) - τ.im * Real.cos θ) : ℝ) : ℂ) *
        I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, hτ]
    push_cast
    linear_combination -(τ.im * sin θ ^ 2 : ℂ) * I_sq
  rw [e, mem_slitPlane_iff]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rcases eq_or_ne (Real.sin θ) 0 with hs | hs
  · left; rw [hs] at h1 ⊢; nlinarith
  · by_cases h : Real.cos θ - τ.re * Real.sin θ - τ.im * Real.cos θ = 0
    · left
      rw [sub_eq_zero.1 h]
      nlinarith
    · right; exact mul_ne_zero hs h

/-- The lift `k̃(θ)` of `k(θ)`: the square root of `cos θ - τ sin θ` with the value `e^{-iθ/2}` at
`τ = i`. -/
noncomputable def Mp.kUp (θ : ℝ) : Mp :=
  ⟨kMat θ, fun τ => exp (-(θ / 2) * I) *
    (exp (θ * I) * (Real.cos θ - τ * Real.sin θ)) ^ (1 / 2 : ℂ), by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h : MDiff (fun τ : ℍ => exp (θ * I) * (Real.cos θ - τ * Real.sin θ)) := by
      have h1 := (mdiff_jac (kMat θ)).const_smul (exp (θ * I))
      have h2 : (fun τ : ℍ => exp (θ * I) * (Real.cos θ - τ * Real.sin θ)) =
          exp (θ * I) • jac (kMat θ) := by
        funext τ; simp [jac_kMat]
      rw [h2]; exact h1
    exact ((UpperHalfPlane.mdifferentiable_iff.1 h).cpow (differentiableOn_const _)
      fun z _ => kRoot_mem θ _).const_mul _, fun τ => by
    rw [jac_kMat, mul_pow, ← cpow_nat_mul, ← exp_nat_mul]
    norm_num
    rw [← mul_assoc, ← exp_add]
    ring_nf
    simp⟩

lemma Mp.root_kUp_I (θ : ℝ) : (kUp θ).root 𝐢 = exp (-(θ / 2) * I) := by
  have h : exp (θ * I) * (Real.cos θ - (𝐢 : ℍ) * Real.sin θ) = 1 := by
    have h1 : (Real.cos θ - (𝐢 : ℍ) * Real.sin θ : ℂ) = exp (-θ * I) := by
      rw [exp_mul_I, cos_neg, sin_neg, ofReal_cos, ofReal_sin, coe_I]; ring
    rw [h1, ← exp_add]; simp
  change exp (-(θ / 2) * I) *
    (exp (θ * I) * (Real.cos θ - (𝐢 : ℍ) * Real.sin θ)) ^ (1 / 2 : ℂ) = _
  rw [h, one_cpow, mul_one]

@[simp] lemma Mp.root_nUp (x : ℝ) (τ : ℍ) : (nUp x).root τ = 1 := rfl

@[simp] lemma Mp.root_aUp {y : ℝ} (hy : 0 < y) (τ : ℍ) :
    (aUp y hy).root τ = (y ^ (-1 / 4 : ℝ) : ℝ) := rfl

lemma Mp.nUp_act (x : ℝ) (τ : ℍ) : (((nUp x).mat • τ : ℍ) : ℂ) = τ + x := by
  rw [coe_act]
  change _ / jac (nMat x) τ = _
  rw [jac_nMat]
  simp [nUp, nMat]

lemma Mp.aUp_act {y : ℝ} (hy : 0 < y) (τ : ℍ) : (((aUp y hy).mat • τ : ℍ) : ℂ) = y * τ := by
  rw [coe_act]
  change _ / jac (aMat y hy) τ = _
  have h : ((√y : ℝ) : ℂ) * (√y : ℝ) = y := by rw [← ofReal_mul, Real.mul_self_sqrt hy.le]
  rw [jac_aMat]
  simp only [aUp, aMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ofReal_zero, add_zero, ofReal_inv, div_inv_eq_mul]
  linear_combination (τ : ℂ) * h

lemma Mp.kUp_act (θ : ℝ) : (kUp θ).mat • 𝐢 = 𝐢 := by
  ext
  rw [coe_act]
  change _ / jac (kMat θ) 𝐢 = _
  rw [div_eq_iff (jac_ne_zero _ _), jac_kMat]
  simp only [kUp, kMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, coe_I]
  linear_combination (Real.sin θ : ℂ) * I_sq

/-- `N` lifts to a one-parameter group. -/
theorem Mp.nUp_add (x t : ℝ) : nUp (x + t) = nUp x * nUp t :=
  ext_I (by ext; simp only [mat_mul, mul_smul, nUp_act]; push_cast; ring) (by simp)

/-- `A` lifts to a one-parameter group. -/
theorem Mp.aUp_mul {y r : ℝ} (hy : 0 < y) (hr : 0 < r) :
    aUp (y * r) (mul_pos hy hr) = aUp y hy * aUp r hr :=
  ext_I (by ext; simp only [mat_mul, mul_smul, aUp_act]; push_cast; ring) (by
    simp only [root_mul, root_aUp]; rw [Real.mul_rpow hy.le hr.le]; push_cast; ring)

/-- `θ ↦ k̃(θ)` is a one-parameter group. -/
theorem Mp.kUp_add (θ φ : ℝ) : kUp (θ + φ) = kUp θ * kUp φ :=
  ext_I (by simp only [mat_mul, mul_smul, kUp_act]) (by
    rw [root_mul, kUp_act, root_kUp_I, root_kUp_I, root_kUp_I, ← exp_add]
    congr 1; push_cast; ring)

/-- `k̃(2π)` is the non-trivial element of the kernel of `Mp₂(ℝ) → SL₂(ℝ)`: the group `K̃` is a
double cover of `K = SO(2)`. -/
theorem Mp.kUp_two_pi : kUp (2 * Real.pi) = eps :=
  ext_I (by rw [kUp_act, mat_eps, one_smul]) (by
    rw [root_kUp_I, root_eps]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, neg_mul, exp_neg, exp_pi_mul_I]
    norm_num)

/-- The height of `g·i` is `|j̃(g,i)|^{-4}`. -/
lemma Mp.im_act (g : Mp) : (g.mat • 𝐢 : ℍ).im = (‖g.root 𝐢‖ ^ 4)⁻¹ := by
  have h1 : (g.mat • 𝐢 : ℍ).im = (𝐢 : ℍ).im / normSq (jac g.mat 𝐢) := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq (g.mat : GL (Fin 2) ℝ) 𝐢
    have hd : (g.mat : GL (Fin 2) ℝ).det.val = 1 := by simp
    rw [hd, abs_one, one_mul] at h
    exact h
  rw [h1, ← g.sq, normSq_eq_norm_sq, norm_pow, UpperHalfPlane.I_im, ← pow_mul, one_div]

/-- **The Iwasawa decomposition**: every element is `ñ(x) ã(y) k̃(θ)`, where `x + iy = g·i` and
`e^{-iθ/2}` is the phase of `j̃(g,i)`. -/
theorem Mp.iwasawa (g : Mp) : ∃ θ : ℝ,
    g = nUp (g.mat • 𝐢 : ℍ).re * aUp (g.mat • 𝐢 : ℍ).im (g.mat • 𝐢 : ℍ).im_pos * kUp θ := by
  refine ⟨-2 * arg (g.root 𝐢), ext_I ?_ ?_⟩
  · ext
    simp only [mat_mul, mul_smul, kUp_act, nUp_act, aUp_act, UpperHalfPlane.coe_I]
    rw [add_comm]
    exact (re_add_im _).symm
  · have h0 : 0 < ‖g.root 𝐢‖ := norm_pos_iff.2 (g.root_ne_zero _)
    simp only [root_mul, root_nUp, one_mul, root_aUp, root_kUp_I]
    have e1 : ((‖g.root 𝐢‖ ^ 4)⁻¹) ^ (-1 / 4 : ℝ) = ‖g.root 𝐢‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg h0.le, ← Real.rpow_mul h0.le]
      norm_num
    have e2 : (-(((-2 * arg (g.root 𝐢) : ℝ) : ℂ) / 2) * I : ℂ) = arg (g.root 𝐢) * I := by
      push_cast; ring
    rw [im_act, e1, e2]
    exact (norm_mul_exp_arg_mul_I _).symm

/-- The coordinates `x`, `y` and `e^{iθ/2}` of `ñ(x) ã(y) k̃(θ)`. -/
lemma Mp.nak_act (x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    (((nUp x * aUp y hy * kUp θ).mat • 𝐢 : ℍ) : ℂ) = x + y * I := by
  simp only [mat_mul, mul_smul, kUp_act, nUp_act, aUp_act, UpperHalfPlane.coe_I]
  ring

lemma Mp.nak_root (x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    (nUp x * aUp y hy * kUp θ).root 𝐢 = (y ^ (-1 / 4 : ℝ) : ℝ) * exp (-(θ / 2) * I) := by
  simp only [root_mul, root_nUp, one_mul, root_aUp, root_kUp_I]

/-- The Iwasawa coordinates are unique, with `θ` modulo `4π`. -/
theorem Mp.iwasawa_unique {x x' y y' θ θ' : ℝ} (hy : 0 < y) (hy' : 0 < y')
    (h : nUp x * aUp y hy * kUp θ = nUp x' * aUp y' hy' * kUp θ') :
    x = x' ∧ y = y' ∧ ∃ n : ℤ, θ = θ' + n * (4 * Real.pi) := by
  have h1 := nak_act x hy θ
  rw [h, nak_act x' hy' θ'] at h1
  have hx : x = x' := by simpa using (congrArg re h1).symm
  have hy2 : y = y' := by simpa using (congrArg im h1).symm
  refine ⟨hx, hy2, ?_⟩
  have h2 := nak_root x hy θ
  rw [h, nak_root x' hy' θ', ← hy2] at h2
  have h3 : ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hy _).ne'
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h3 h2)
  refine ⟨n, ?_⟩
  have h4 := congrArg im hn
  simp at h4
  linarith

/-! ### Proposition 6.5 -/

/-- **Proposition 6.5, the conjugation law** in `SL₂(ℝ)`: `a(r) n(x) a(r)^{-1} = n(rx)`. -/
theorem Mp.conj_mat (x : ℝ) {r : ℝ} (hr : 0 < r) :
    aMat r hr * nMat x * (aMat r hr)⁻¹ = nMat (r * x) := by
  rw [mul_inv_eq_iff_eq_mul]
  have h : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have h2 : √r * x = r * x * (1 / √r) := by
    field_simp
    rw [Real.sq_sqrt hr.le, mul_comm]
  refine Subtype.ext ?_
  change !![√r, 0; 0, 1 / √r] * !![1, x; 0, 1] = !![1, r * x; 0, 1] * !![√r, 0; 0, 1 / √r]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [mul_one, mul_zero, add_zero, zero_mul, zero_add, one_mul, h2]

/-- **Proposition 6.5, the conjugation law** in `Mp₂(ℝ)`: `ã(r) ñ(x) ã(r)^{-1} = ñ(rx)`. -/
theorem Mp.conj_up (x : ℝ) {r : ℝ} (hr : 0 < r) :
    aUp r hr * nUp x * (aUp r hr)⁻¹ = nUp (r * x) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine ext_I ?_ (by simp)
  ext
  simp only [mat_mul, mul_smul, nUp_act, aUp_act]
  push_cast; ring

end ThreeModels
