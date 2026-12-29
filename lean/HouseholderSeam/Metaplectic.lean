/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2), (3) and
Corollary 8.2: the metaplectic group and the elements over `ρ(O(r))`.

`Mp n` is the metaplectic group in the usual model: pairs `(M, φ)` of a real symplectic matrix `M`
and a continuous function `φ` on the Siegel upper half space with `φ(Z)² = det(CZ + D)`. It is a
group, and the projection `(M, φ) ↦ M` to `Sp(2r, ℝ)` is surjective with kernel `{1, ε}`,
`ε = (1, -1)` (`Mp.proj_surjective`, `Mp.proj_eq_one_iff`), and the extension does not split
(`Mp.no_section`). For the homomorphism `ρ(g) = diag(g, g)` from `O(r)` to `Sp(2r, ℝ)` the elements
of `Mp n` over `ρ(g)` are the pairs `(ρ(g), ζ)` with a constant `ζ`, `ζ² = det g` (`Mp.eq_hat`), so
the edge lifts of Proposition 3.1 are the local lifts of `ρ(g_{ij})`.

The lifting problem of FIG. 1 is in `MetaplecticLift.lean`. That the projection is a double covering
map is proved in `MetaplecticCover.lean`.
-/
import HouseholderSeam.Siegel
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Topology.Algebra.Field
import Mathlib.LinearAlgebra.UnitaryGroup

namespace HouseholderSeam

noncomputable section

open Matrix Complex Set Topology

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The metaplectic group `Mp(2r, ℝ)`, `r = |n|`: pairs `(M, φ)` with `M ∈ Sp(2r, ℝ)` and `φ` a
continuous square root of `Z ↦ det(CZ + D)` on the Siegel upper half space. -/
@[ext] structure Mp (n : Type) [Fintype n] [DecidableEq n] where
  /-- the symplectic matrix -/
  M : symplecticGroup n ℝ
  /-- the square root of the factor of automorphy -/
  φ : C(siegel n, ℂ)
  sq : ∀ Z, φ Z ^ 2 = (den M Z).det

section

lemma Mp.ne_zero (x : Mp n) (Z : siegel n) : x.φ Z ≠ 0 := fun h => by
  have h1 := x.sq Z
  rw [h, zero_pow two_ne_zero] at h1
  exact (isUnit_den x.M Z.2).ne_zero h1.symm

instance : Mul (Mp n) := ⟨fun x y =>
  ⟨x.M * y.M, ⟨fun Z => x.φ (act y.M Z) * y.φ Z,
    (x.φ.continuous.comp (continuous_act _)).mul y.φ.continuous⟩, fun Z => by
      change (x.φ (act y.M Z) * y.φ Z) ^ 2 = _
      rw [mul_pow, x.sq, y.sq, den_mul, det_mul]⟩⟩

instance : One (Mp n) := ⟨⟨1, ContinuousMap.const _ 1, fun Z => by simp [den_one]⟩⟩

instance : Inv (Mp n) := ⟨fun x =>
  ⟨x.M⁻¹, ⟨fun Z => (x.φ (act x.M⁻¹ Z))⁻¹,
    (x.φ.continuous.comp (continuous_act _)).inv₀ fun _ => x.ne_zero _⟩, fun Z => by
      change ((x.φ (act x.M⁻¹ Z))⁻¹) ^ 2 = _
      have h : (den x.M (act x.M⁻¹ Z)).det * (den x.M⁻¹ Z).det = 1 := by
        rw [← det_mul, ← den_mul, mul_inv_cancel, den_one, det_one]
      rw [inv_pow, x.sq]
      exact (eq_inv_of_mul_eq_one_right h).symm⟩⟩

@[simp] lemma Mp.mul_M (x y : Mp n) : (x * y).M = x.M * y.M := rfl
@[simp] lemma Mp.one_M : (1 : Mp n).M = 1 := rfl
@[simp] lemma Mp.inv_M (x : Mp n) : (x⁻¹).M = x.M⁻¹ := rfl
lemma Mp.mul_φ (x y : Mp n) (Z : siegel n) : (x * y).φ Z = x.φ (act y.M Z) * y.φ Z := rfl
lemma Mp.one_φ (Z : siegel n) : (1 : Mp n).φ Z = 1 := rfl
lemma Mp.inv_φ (x : Mp n) (Z : siegel n) : (x⁻¹).φ Z = (x.φ (act x.M⁻¹ Z))⁻¹ := rfl

lemma Mp.ext' {x y : Mp n} (h : x.M = y.M) (h' : ∀ Z, x.φ Z = y.φ Z) : x = y :=
  Mp.ext h (ContinuousMap.ext h')

instance : Group (Mp n) where
  mul_assoc x y z := Mp.ext' (mul_assoc _ _ _) fun Z => by
    simp only [Mp.mul_φ, Mp.mul_M, act_mul, mul_assoc]
  one_mul x := Mp.ext' (one_mul _) fun Z => by simp only [Mp.mul_φ, Mp.one_φ, one_mul]
  mul_one x := Mp.ext' (mul_one _) fun Z => by
    simp only [Mp.mul_φ, Mp.one_φ, Mp.one_M, act_one, mul_one]
  inv_mul_cancel x := Mp.ext' (inv_mul_cancel _) fun Z => by
    rw [Mp.mul_φ, Mp.inv_φ, Mp.one_φ, ← act_mul, inv_mul_cancel, act_one,
      inv_mul_cancel₀ (x.ne_zero Z)]

/-- The projection `Mp(2r, ℝ) → Sp(2r, ℝ)`. -/
def Mp.proj : Mp n →* symplecticGroup n ℝ where
  toFun := M
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The central element `ε = (1, -1)`. -/
def Mp.eps : Mp n := ⟨1, ContinuousMap.const _ (-1), fun Z => by simp [den_one]⟩

lemma Mp.eps_ne_one : (eps : Mp n) ≠ 1 := fun h => by
  have h1 := congrArg (fun x : Mp n => x.φ (basePt n)) h
  change (-1 : ℂ) = 1 at h1
  norm_num at h1

lemma Mp.eps_mul_self : (eps * eps : Mp n) = 1 := ext' (mul_one _) fun Z => by
  change (-1 : ℂ) * -1 = 1; norm_num

lemma Mp.eps_comm (x : Mp n) : eps * x = x * eps :=
  ext' (by rw [mul_M, mul_M, eps]; simp) fun Z => by
    rw [mul_φ, mul_φ, show (eps : Mp n).M = 1 from rfl, act_one]
    change (-1 : ℂ) * x.φ Z = x.φ Z * -1
    ring

/-- Two elements of `Mp(2r, ℝ)` over the same symplectic matrix are equal or differ by `ε`. -/
theorem Mp.eq_or_eq_eps_mul {x y : Mp n} (h : x.M = y.M) : x = y ∨ x = eps * y := by
  have h1 := isPreconnected_univ.eq_or_eq_neg_of_sq_eq x.φ.continuous.continuousOn
    y.φ.continuous.continuousOn (fun Z _ => by
      change x.φ Z ^ 2 = y.φ Z ^ 2
      rw [x.sq, y.sq, h]) fun {Z} _ => y.ne_zero Z
  rcases h1 with h1 | h1
  · exact Or.inl (ext' h fun Z => h1 (mem_univ Z))
  · refine Or.inr (ext' (by rw [mul_M, h, eps, one_mul]) fun Z => ?_)
    rw [mul_φ, h1 (mem_univ Z)]
    change -y.φ Z = -1 * y.φ Z
    ring

/-- The kernel of `Mp(2r, ℝ) → Sp(2r, ℝ)` is `{1, ε}`. -/
theorem Mp.proj_eq_one_iff (x : Mp n) : proj x = 1 ↔ x = 1 ∨ x = eps := by
  constructor
  · intro h
    have h1 := eq_or_eq_eps_mul (x := x) (y := 1) h
    rwa [mul_one] at h1
  · rintro (rfl | rfl) <;> rfl

/-- `Mp(2r, ℝ) → Sp(2r, ℝ)` is surjective: `det(CZ + D)` has a continuous square root on the half
space, because the half space is simply connected. -/
theorem Mp.proj_surjective : Function.Surjective (proj : Mp n → symplecticGroup n ℝ) := fun M => by
  have hc : Continuous fun Z : siegel n => (den M Z).det := (continuous_den M).matrix_det
  have hs : IsSimplyConnected (univ : Set (siegel n)) :=
    (Homeomorph.Set.univ (siegel n)).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨f, hf, h⟩ := Complex.exists_continuousOn_pow_eq hs isOpen_univ hc.continuousOn
    (by rintro ⟨Z, -, h⟩; exact (isUnit_den M Z.2).ne_zero h) two_ne_zero
  exact ⟨⟨M, ⟨f, continuousOn_univ.1 hf⟩, h⟩, rfl⟩

/-- The topology of `Mp(2r, ℝ)`, as a subspace of `Sp(2r, ℝ) × C(half space, ℂ)`. -/
instance : TopologicalSpace (Mp n) :=
  TopologicalSpace.induced (fun x => (x.M, x.φ)) inferInstance

lemma Mp.isInducing_pair : IsInducing fun x : Mp n => (x.M, x.φ) := ⟨rfl⟩

lemma Mp.continuous_proj : Continuous (proj : Mp n → symplecticGroup n ℝ) :=
  continuous_fst.comp isInducing_pair.continuous

lemma Mp.continuous_eval (Z : siegel n) : Continuous fun x : Mp n => x.φ Z :=
  (continuous_eval_const Z).comp (continuous_snd.comp isInducing_pair.continuous)

end

/-! ### The homomorphism `ρ(g) = diag(g, g)` -/

/-- `diag(g, g)`. -/
def rhoMat (A : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks A 0 0 A

/-- **Proposition 3.1(2)**: `ρ(g)ᵀ J ρ(g) = J`, so `ρ(O(r)) ⊂ Sp(2r, ℝ)`. -/
theorem rhoMat_mem {A : Matrix n n ℝ} (hA : A ∈ orthogonalGroup n ℝ) :
    rhoMat A ∈ symplecticGroup n ℝ := by
  rw [rhoMat, SymplecticGroup.fromBlocks_mem_iff]
  simp [(mem_orthogonalGroup_iff' n ℝ).1 hA]

/-- **Proposition 3.1(2)**, "the image lies in `U(r)`": `ρ(g)` commutes with the complex structure
`J`, so under `(u, v) ↔ u + iv` it is a complex linear map, and it acts by `g`. -/
theorem rhoMat_mul_J (A : Matrix n n ℝ) : rhoMat A * J n ℝ = J n ℝ * rhoMat A ∧
    ∀ u v : n → ℝ, rhoMat A *ᵥ Sum.elim u v = Sum.elim (A *ᵥ u) (A *ᵥ v) := by
  refine ⟨?_, fun u v => ?_⟩
  · rw [rhoMat, J, fromBlocks_multiply, fromBlocks_multiply]; simp
  · rw [rhoMat, fromBlocks_mulVec]; simp

/-- **Proposition 3.1(2)**: the homomorphism `ρ : O(r) → Sp(2r, ℝ)`, `ρ(g) = diag(g, g)`. -/
def rho : orthogonalGroup n ℝ →* symplecticGroup n ℝ where
  toFun A := ⟨rhoMat A.1, rhoMat_mem A.2⟩
  map_one' := Subtype.ext fromBlocks_one
  map_mul' A B := Subtype.ext (by
    change fromBlocks (A.1 * B.1) 0 0 (A.1 * B.1) = fromBlocks A.1 0 0 A.1 * fromBlocks B.1 0 0 B.1
    rw [fromBlocks_multiply]; simp)

/-- **Corollary 8.2**: for `r = 1` the group `Sp(2, ℝ)` is `SL₂(ℝ)`. -/
theorem mem_symplectic_unit_iff (M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) :
    M ∈ symplecticGroup Unit ℝ ↔ M.det = 1 := by
  refine ⟨SymplecticGroup.det_eq_one, fun h => ?_⟩
  let e : Fin 2 ≃ Unit ⊕ Unit := finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.equivPUnit (Fin 1)) (Equiv.equivPUnit (Fin 1)))
  rw [← det_submatrix_equiv_self e, det_fin_two] at h
  have h' : M (.inl ()) (.inl ()) * M (.inr ()) (.inr ()) -
    M (.inl ()) (.inr ()) * M (.inr ()) (.inl ()) = 1 := h
  rw [← fromBlocks_toBlocks M, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ext ⟨⟩ ⟨⟩ <;>
    simp [Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂] <;> linarith

lemma den_rho {M : symplecticGroup n ℝ} {A : Matrix n n ℝ} (h : M.1 = rhoMat A)
    (Z : Matrix n n ℂ) : (den M Z).det = (A.det : ℂ) := by
  have h1 : den M Z = A.map ofReal := by
    rw [den, cx, h, rhoMat, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    simp
  rw [h1]
  exact (Complex.ofRealHom.map_det A).symm

section

/-- The value of an element of `Mp(2r, ℝ)` at the base point. -/
def Mp.val (x : Mp n) : ℂ := x.φ (basePt n)

/-- The elements over `ρ(g)` are the pairs `(ρ(g), ζ)` with a constant `ζ`, `ζ² = det g`. -/
theorem Mp.eq_const {x : Mp n} {A : Matrix n n ℝ} (h : x.M.1 = rhoMat A) :
    x.val ^ 2 = (A.det : ℂ) ∧ ∀ Z, x.φ Z = x.val := by
  have h0 : x.val ^ 2 = (A.det : ℂ) := (x.sq _).trans (den_rho h _)
  refine ⟨h0, fun Z => ?_⟩
  have h1 := isPreconnected_univ.eq_or_eq_neg_of_sq_eq x.φ.continuous.continuousOn
    (continuousOn_const (c := x.val)) (fun Z _ => by
      change x.φ Z ^ 2 = x.val ^ 2
      rw [x.sq, den_rho h, h0]) fun {_} _ => x.ne_zero _
  rcases h1 with h1 | h1
  · exact h1 (mem_univ Z)
  · have h2 : x.val = -x.val := h1 (mem_univ (basePt n))
    exact absurd (self_eq_neg.1 h2) (x.ne_zero _)

open Classical in
/-- The element `(ρ(g), ζ)` for `g ∈ O(r)` and `ζ² = det g`; for other arguments the value is
`1`. -/
def Mp.hat (A : Matrix n n ℝ) (ζ : ℂ) : Mp n :=
  if h : A ∈ orthogonalGroup n ℝ ∧ ζ ^ 2 = (A.det : ℂ) then
    ⟨⟨rhoMat A, rhoMat_mem h.1⟩, ContinuousMap.const _ ζ, fun Z => by
      rw [den_rho (A := A) rfl]; exact h.2⟩
  else 1

section Hat

variable {A B : Matrix n n ℝ} {ζ ξ : ℂ}

lemma Mp.hat_M (hA : A ∈ orthogonalGroup n ℝ) (h : ζ ^ 2 = (A.det : ℂ)) :
    (hat A ζ).M.1 = rhoMat A := by rw [hat, dite_eq_left ⟨hA, h⟩]

lemma Mp.hat_φ (hA : A ∈ orthogonalGroup n ℝ) (h : ζ ^ 2 = (A.det : ℂ)) (Z : siegel n) :
    (hat A ζ).φ Z = ζ := by rw [hat, dite_eq_left ⟨hA, h⟩]; rfl

lemma Mp.hat_val (hA : A ∈ orthogonalGroup n ℝ) (h : ζ ^ 2 = (A.det : ℂ)) : (hat A ζ).val = ζ :=
  hat_φ hA h _

theorem Mp.eq_hat {x : Mp n} (hA : A ∈ orthogonalGroup n ℝ) (h : x.M.1 = rhoMat A) :
    x = hat A x.val := by
  obtain ⟨h1, h2⟩ := eq_const h
  exact ext' (Subtype.ext (h.trans (hat_M hA h1).symm)) fun Z => by rw [h2, hat_φ hA h1]

/-- `(ρ(g), ζ)(ρ(h), ξ) = (ρ(gh), ζξ)`. -/
theorem Mp.hat_mul (hA : A ∈ orthogonalGroup n ℝ) (h : ζ ^ 2 = (A.det : ℂ))
    (hB : B ∈ orthogonalGroup n ℝ) (h' : ξ ^ 2 = (B.det : ℂ)) :
    hat A ζ * hat B ξ = hat (A * B) (ζ * ξ) := by
  have h1 : (ζ * ξ) ^ 2 = ((A * B).det : ℂ) := by rw [mul_pow, h, h', det_mul, ofReal_mul]
  have hAB := mul_mem hA hB
  refine ext' (Subtype.ext ?_) fun Z => by rw [mul_φ, hat_φ hA h, hat_φ hB h', hat_φ hAB h1]
  rw [hat_M hAB h1, mul_M, Submonoid.coe_mul, hat_M hA h, hat_M hB h', rhoMat, rhoMat, rhoMat,
    fromBlocks_multiply]
  simp

lemma Mp.eps_eq_hat : (eps : Mp n) = hat 1 (-1) := by
  refine ext' (Subtype.ext ?_) fun Z => ?_
  · rw [hat_M (one_mem _) (by simp)]; exact fromBlocks_one.symm
  · rw [hat_φ (one_mem _) (by simp)]; rfl

/-- The step of the proof of **Proposition 3.1(3)**: if `g² = 1` and `det g = -1`, then every
element `x` over `ρ(g)` has `x² = ε ≠ 1`; so no section can satisfy `s(g)² = ε` and `s(g) = s(g)⁻¹`,
and a section of the cover does not respect inversion. -/
theorem Mp.mul_self_eq_eps {x : Mp n} (hA : A ∈ orthogonalGroup n ℝ) (h : x.M.1 = rhoMat A)
    (h2 : A * A = 1) (hd : A.det = -1) : x * x = eps ∧ x⁻¹ ≠ x := by
  have h1 := (eq_const h).1
  have h3 : x * x = eps := by
    rw [eq_hat hA h, hat_mul hA h1 hA h1, h2, eps_eq_hat, ← pow_two, h1, hd,
      ofReal_neg, ofReal_one]
  refine ⟨h3, fun h4 => eps_ne_one (n := n) ?_⟩
  rw [← h3]; nth_rw 1 [← h4]; exact inv_mul_cancel x

/-- The extension `{1, ε} → Mp(2r, ℝ) → Sp(2r, ℝ)` does not split for `r ≥ 1`: no homomorphism is a
section. A reflection `g` has `ρ(g)² = 1`, and the elements over `ρ(g)` have order four. -/
theorem Mp.no_section [Nonempty n] :
    ¬ ∃ s : symplecticGroup n ℝ →* Mp n, ∀ M, proj (s M) = M := by
  rintro ⟨s, hs⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  let d : n → ℝ := Function.update 1 i (-1)
  have hd : ∀ j, d j * d j = 1 := fun j => by
    rcases eq_or_ne j i with rfl | h
    · simp [d]
    · simp [d, Function.update_of_ne h]
  have h1 : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext hd)
  have h2 : (diagonal d).det = -1 := by
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp
  have hA : diagonal d ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, h1]
  have h3 := (mul_self_eq_eps (x := s (rho ⟨_, hA⟩)) hA
    (congrArg Subtype.val (hs _)) h1 h2).1
  have h4 : (⟨_, hA⟩ : orthogonalGroup n ℝ) * ⟨_, hA⟩ = 1 := Subtype.ext h1
  rw [← map_mul, ← map_mul, h4, map_one, map_one] at h3
  exact eps_ne_one h3.symm

lemma Mp.continuousOn_hat {X : Type*} [TopologicalSpace X] {s : Set X} {A : X → Matrix n n ℝ}
    {ζ : X → ℂ} (hA : ContinuousOn A s) (hζ : ContinuousOn ζ s)
    (h : ∀ x ∈ s, A x ∈ orthogonalGroup n ℝ ∧ ζ x ^ 2 = ((A x).det : ℂ)) :
    ContinuousOn (fun x => hat (A x) (ζ x)) s := by
  refine isInducing_pair.continuousOn_iff.2 (ContinuousOn.prodMk ?_ ?_)
  · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun x => rhoMat (A x)) ?_ fun x hx =>
      hat_M (h x hx).1 (h x hx).2
    exact (Continuous.matrix_fromBlocks continuous_id continuous_const continuous_const
      continuous_id).comp_continuousOn hA
  · refine ContinuousOn.congr (f := fun x => ContinuousMap.const (siegel n) (ζ x)) ?_ fun x hx =>
      ContinuousMap.ext fun Z => hat_φ (h x hx).1 (h x hx).2 Z
    exact ContinuousMap.continuous_const'.comp_continuousOn hζ

end Hat

end

end

end HouseholderSeam
