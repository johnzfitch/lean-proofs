/-
"The Triple Coincidence at c = 26", Remark 8.2, the last part, which is the summand `1` in Theorem
8.2: the `F₄`-invariant vectors of weight 3 in a vacuum module of the affine algebra of `f₄` are the
multiples of `Ω = ∑_a J^a_{-2} J^a_{-1} 1` (`invariant_iff_singlet`), and `Ω` is a multiple of the
descendant `L_{-1} T` (`singlet_descendant`).

An invariant real linear function `f` on the space of weight 3 is determined by its values on the
multiples of `Ω`: on the vectors `J^D_{-3} 1` and `J^D_{-1} J^D_{-1} J^D_{-1} 1` it is zero because
it is odd in `D`, and on the vectors `J^D_{-2} J^F_{-1} 1` it is a multiple of `⟨D, F⟩`. The vectors
follow from the functions by an invariant inner product.
-/
import TripleCoincidence.AffineField
import AlbertPairChannels.Channels
import Mathlib.Analysis.InnerProductSpace.CanonicalTensor

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open Representation (IntertwiningMap)
open scoped RealInnerProductSpace TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Schur's lemma for `f₄`: a linear map of `f₄` that commutes with `F₄` is a real multiple of the
identity. -/
theorem schur_der {φ : DerJ →ₗ[ℝ] DerJ} (h : ∀ g D, φ (rhoD g D) = rhoD g (φ D)) :
    ∃ c : ℝ, ∀ D, φ D = c • D := by
  let e : (IntertwiningMap (rhoR 2) (rhoR 2)) :=
    (e52.toIntertwiningMap.comp ⟨φ, fun g => LinearMap.ext fun D => h g D⟩).comp
      e52.symm.toIntertwiningMap
  have h1 : (IntertwiningMap.id (rhoR 2)) ≠ 0 := fun h0 => by
    have h2 := finrank_R 2
    have h3 : ∀ x : (R 2).toSubmodule, x = 0 := fun x =>
      congrArg (fun f : IntertwiningMap (rhoR 2) (rhoR 2) => f x) h0
    have : Subsingleton (R 2).toSubmodule := ⟨fun x y => (h3 x).trans (h3 y).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at h2
    exact absurd h2 (by decide)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 (ledger_end 2) e
  refine ⟨c, fun D => ?_⟩
  have h2 : c • e52 D = e52 (φ (e52.symm (e52 D))) :=
    congrArg (fun f : IntertwiningMap (rhoR 2) (rhoR 2) => f (e52 D)) hc
  have h3 : ∀ x, e52.symm (e52 x) = x := fun x => e52.toLinearEquiv.symm_apply_apply x
  rw [h3] at h2
  have h4 := congrArg (fun x => e52.symm x) h2
  simp only [h3, map_smul] at h4
  exact h4.symm

/-- An invariant bilinear form on `f₄` is a multiple of the trace form. -/
theorem bilinear_der_eq {b : DerJ →ₗ[ℝ] DerJ →ₗ[ℝ] ℝ}
    (h : ∀ g D F, b (rhoD g D) (rhoD g F) = b D F) : ∃ c : ℝ, ∀ D F, b D F = c * ⟪D, F⟫ := by
  let I := InnerProductSpace.toDual ℝ DerJ
  let φ : DerJ →ₗ[ℝ] DerJ :=
    { toFun := fun x => I.symm (LinearMap.toContinuousLinearMap (b x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by rw [map_smul, map_smul, I.symm.map_smulₛₗ]; rfl }
  have hφ : ∀ x y, ⟪φ x, y⟫ = b x y := fun x y => InnerProductSpace.toDual_symm_apply
  obtain ⟨c, hc⟩ := schur_der (φ := φ) fun g x => ext_inner_right ℝ fun y => by
    have h1 : y = rhoD g (rhoD g⁻¹ y) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hφ, h1, h, rhoD_ortho, hφ]
  exact ⟨c, fun x y => by rw [← hφ, hc, real_inner_smul_left]⟩

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (A : AffineVacuum M)

/-- An orthonormal basis of `f₄` for the form `⟨D, F⟩ = -tr_J (D F)`. -/
noncomputable def AffineVacuum.bD := stdOrthonormalBasis ℝ DerJ

/-- The vector `∑_a J^a_{-2} J^a_{-1} 1`. -/
noncomputable def AffineVacuum.singlet : M := ∑ a, A.cur (-2) (bD a) (A.cur (-1) (bD a) A.vac)

/-- The two orders of the modes give the same vector. -/
lemma AffineVacuum.singlet_eq : A.singlet = ∑ a, A.cur (-1) (bD a) (A.cur (-2) (bD a) A.vac) :=
  Finset.sum_congr rfl fun a _ => by
    rw [A.comm, lie_self, map_zero]
    norm_num

/-- An invariant real linear function on the space of weight 3 that is zero on the multiples of
`Ω` is zero. -/
lemma AffineVacuum.eq_zero_of_singlet (f : M →ₗ[ℝ] ℝ)
    (hf : ∀ g : F4, ∀ v ∈ A.weightSpace 3, f (A.act g v) = f v)
    (hs : ∀ c : ℂ, f (c • A.singlet) = 0) : ∀ v ∈ A.weightSpace 3, f v = 0 := by
  have hg : ∀ (c : ℂ) (g : F4) l, (l.map fun p : ℕ × DerJ => p.1 + 1).sum = 3 →
      f (c • A.word (l.map fun p => (p.1, rhoD g p.2))) = f (c • A.word l) :=
    fun c g l h => by rw [← hf g _ (A.smul_word_mem c h), (A.act g).map_smul, A.act_word]
  have two : ∀ (c : ℂ) (m n : ℤ), (∀ g D F, f (c • A.cur m (rhoD g D) (A.cur n (rhoD g F) A.vac)) =
      f (c • A.cur m D (A.cur n F A.vac))) →
      f (c • ∑ a, A.cur m (bD a) (A.cur n (bD a) A.vac)) = 0 → ∀ D F,
      f (c • A.cur m D (A.cur n F A.vac)) = 0 := fun c m n h h0 D F => by
    let b : DerJ →ₗ[ℝ] DerJ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun D F => f (c • A.cur m D (A.cur n F A.vac)))
      (fun D D' F => by simp only [map_add, LinearMap.add_apply, smul_add])
      (fun r D F => by
        rw [(A.cur m).map_smul, LinearMap.smul_apply, smul_comm c r, f.map_smul])
      (fun D F F' => by simp only [map_add, LinearMap.add_apply, smul_add])
      (fun r D F => by
        rw [(A.cur n).map_smul, LinearMap.smul_apply, (A.cur m D).map_smul_of_tower, smul_comm c r,
          f.map_smul])
    obtain ⟨r, hr⟩ := bilinear_der_eq (b := b) fun g D F => h g D F
    have h1 : r * (52 : ℝ) = 0 := by
      rw [Finset.smul_sum, map_sum] at h0
      have h2 : ∀ a, f (c • A.cur m (bD a) (A.cur n (bD a) A.vac)) = r := fun a => by
        have := hr (bD a) (bD a)
        rwa [bD.inner_eq_one, mul_one] at this
      rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, finrank_DerJ, nsmul_eq_mul] at h0
      rw [mul_comm]; exact_mod_cast h0
    have h3 : r = 0 := by linarith
    have := hr D F
    rw [h3, zero_mul] at this
    exact this
  refine A.eq_zero_of_low f (fun c D => ?_)
    (fun c => two c _ _ (fun g D F => hg c g [(1, D), (0, F)] rfl) (hs c))
    (fun c => two c _ _ (fun g D F => hg c g [(0, D), (1, F)] rfl) (by
      rw [← singlet_eq]; exact hs c)) fun c D => ?_
  · refine congrFun (odd_invariant_eq_zero (p := fun D => f (c • A.cur (-3) D A.vac))
      (fun g D => hg c g [(2, D)] rfl) fun D => ?_) D
    simp only [map_neg, LinearMap.neg_apply, smul_neg]
  · refine congrFun (odd_invariant_eq_zero
      (p := fun D => f (c • A.cur (-1) D (A.cur (-1) D (A.cur (-1) D A.vac))))
      (fun g D => hg c g [(0, D), (0, D), (0, D)] rfl) fun D => ?_) D
    simp only [map_neg, LinearMap.neg_apply, smul_neg, neg_neg]

lemma AffineVacuum.singlet_mem : A.singlet ∈ A.weightSpace 3 := Submodule.sum_mem _ fun a _ =>
  Submodule.subset_span ⟨[(1, bD a), (0, bD a)], rfl, rfl⟩

/-- The vector `Ω` is invariant. -/
lemma AffineVacuum.act_singlet (g : F4) : A.act g A.singlet = A.singlet := by
  let e : DerJ ≃ₗᵢ[ℝ] DerJ := LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (rhoD g) (rhoD g⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)) (rhoD_ortho g)
  have h1 : ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ DerJ)) ℝ DerJ,
      ∑ a, A.cur (-2) (b a) (A.cur (-1) (b a) A.vac) =
        A.Ln (-2) (A.L1 (-1)) (InnerProductSpace.canonicalCovariantTensor DerJ) := fun b => by
    rw [InnerProductSpace.canonicalCovariantTensor_eq_sum DerJ b, map_sum]
    rfl
  rw [singlet, map_sum]
  refine Eq.trans ?_ ((h1 (bD.map e)).trans (h1 bD).symm)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [A.act_cur, A.act_cur, A.act_vac]; rfl

/-- **Remark 8.2**, the last part, and the summand `1` in **Theorem 8.2**: a vector of weight 3 in a
vacuum module of the affine algebra of `f₄` is invariant under `F₄` if and only if it is a multiple
of `Ω = ∑_a J^a_{-2} J^a_{-1} 1`. -/
theorem AffineVacuum.invariant_iff_singlet {w : M} (hw : w ∈ A.weightSpace 3) :
    (∀ g, A.act g w = w) ↔ ∃ c : ℂ, w = c • A.singlet := by
  constructor
  swap
  · rintro ⟨c, rfl⟩ g
    rw [map_smul, act_singlet]
  intro hinv
  set P := threeAct.prod threeAct with hP
  obtain ⟨σ, hσ, hσg⟩ := exists_section P.inv P.symm P.pos P.inva
    (act := fun g => (A.act g).restrictScalars ℝ) (π := A.allWords) fun g x => by
      change A.realWords (threeAct.ρ g x.1) + Complex.I • A.realWords (threeAct.ρ g x.2) =
        A.act g (A.realWords x.1 + Complex.I • A.realWords x.2)
      rw [act_realWords, act_realWords, map_add, map_smul]
  have hr : ∀ {v}, v ∈ A.weightSpace 3 → v ∈ LinearMap.range A.allWords := fun h =>
    A.mem_range_allWords.2 h
  let ω : ℂ → LinearMap.range A.allWords := fun c =>
    ⟨c • A.singlet, hr (Submodule.smul_mem _ c A.singlet_mem)⟩
  have hω : ∀ c : ℂ, ω c = c.re • ω 1 + c.im • ω Complex.I := fun c => Subtype.ext (by
    change c • A.singlet = c.re • (1 : ℂ) • A.singlet + c.im • Complex.I • A.singlet
    rw [one_smul, ← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_smul, ← add_smul,
      Complex.re_add_im])
  let S : Submodule ℝ (Three × Three) := Submodule.span ℝ {σ (ω 1), σ (ω Complex.I)}
  have hS : ∀ c, σ (ω c) ∈ S := fun c => by
    rw [hω, map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1
    ((isCompl_orth P.symm P.pos S).sup_eq_top.ge (Submodule.mem_top (x := σ ⟨w, hr hw⟩)))
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
  let c : ℂ := ⟨a, b⟩
  have hxc : x = σ (ω c) := by rw [hω, map_add, map_smul, map_smul]; exact hab.symm
  let w' : LinearMap.range A.allWords := ⟨w, hr hw⟩ - ω c
  have hyw : y = σ w' := by
    rw [map_sub, ← hxc, ← hxy, add_sub_cancel_left]
  have hw' : (w' : M) = w - c • A.singlet := rfl
  have hinv' : ∀ g, P.ρ g y = y := fun g => by
    rw [hyw]
    refine (hσg g w' w' ?_).symm
    change (w' : M) = A.act g w'
    rw [hw', map_sub, map_smul, hinv, act_singlet]
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((P.B.flip y) ∘ₗ σ)
  have hf' : ∀ m : LinearMap.range A.allWords, f m = P.B (σ m) y := fun m =>
    LinearMap.congr_fun hf m
  have h1 := A.eq_zero_of_singlet f (fun g v hv => by
    have h2 : f (A.act g v) = P.B (σ ⟨A.act g v, hr (A.act_mem g hv)⟩) y := hf' ⟨_, _⟩
    rw [h2, hσg g ⟨v, hr hv⟩ ⟨A.act g v, hr (A.act_mem g hv)⟩ rfl]
    nth_rw 1 [← hinv' g]
    rw [P.inva]; exact (hf' ⟨v, hr hv⟩).symm) fun c' => (hf' (ω c')).trans (hy _ (hS c'))
  have h2 : P.B y y = 0 := by
    have h3 := h1 w' (A.mem_range_allWords.1 w'.2)
    rwa [hf', ← hyw] at h3
  have h3 : y = 0 := by
    by_contra h0; exact absurd h2 (P.pos y h0).ne'
  have h4 : (w' : M) = 0 := by rw [← hσ, ← hyw, h3, map_zero]
  exact ⟨c, by rwa [hw', sub_eq_zero] at h4⟩

/-- **Remark 8.2**: `2 Ω` is the image of `∑_a J^a_{-1} J^a_{-1} 1`, which is a multiple of the
Virasoro vector `T`, under any operator with the commutators of `L_{-1}`,
`[L_{-1}, J_n] = -n J_{n-1}`, that is zero on the vacuum. -/
theorem AffineVacuum.singlet_descendant (δ : Module.End ℂ M) (hv : δ A.vac = 0)
    (hδ : ∀ (n : ℤ) D v, δ (A.cur n D v) = A.cur n D (δ v) - (n : ℂ) • A.cur (n - 1) D v) :
    δ (∑ a, A.cur (-1) (bD a) (A.cur (-1) (bD a) A.vac)) = (2 : ℂ) • A.singlet := by
  rw [map_sum, two_smul]
  nth_rw 2 [singlet_eq]
  rw [singlet, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hδ, hδ, hv, map_zero, zero_sub, ← neg_smul]
  norm_num
  rw [add_comm]

end TripleCoincidence
