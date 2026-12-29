/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.3 (the dimensions for pairs) and Proposition 6.12: the centralizer of the stabilizer of
a generic pair.

`H` is the second factor of `SU(3) × SU(3)` and `H'` the first. The automorphisms that commute
with `H` are the elements of `H'`, and the derivations that commute with `H` are those of the
Lie algebra `h'`. The compact factor of a pair commutes with its stabilizer; so it lies in the
group `H'` of the pair, and its logarithm lies in `h'`.
-/
import AlbertPairChannels.Decomposition
import AlbertPairChannels.LogChart

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### `SU(3)` spans the hermitian matrices -/

/-- The hermitian element `[[0, z, 0], [z̄, 0, 0], [0, 0, -1]]` of `SU(3)` for `|z| = 1`, and its
cyclic images. -/
noncomputable def refl3 (z : ℂ) (hz : z * conj z = 1) : Fin 3 → SU3 := by
  have key : ∀ A : M3, Aᴴ = A → A * A = 1 → A.det = 1 → A ∈ specialUnitaryGroup (Fin 3) ℂ :=
    fun A h1 h2 h3 => mem_specialUnitaryGroup_iff.2
      ⟨mem_unitaryGroup_iff.2 (by rw [star_eq_conjTranspose, h1, h2]), h3⟩
  have hz' : conj z * z = 1 := by rw [mul_comm]; exact hz
  exact ![⟨!![-1, 0, 0; 0, 0, z; 0, conj z, 0], key _
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [hz, hz'])
      (by rw [det_fin_three]; simp [hz])⟩,
    ⟨!![0, 0, conj z; 0, -1, 0; z, 0, 0], key _
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [hz, hz'])
      (by rw [det_fin_three]; simp [hz'])⟩,
    ⟨!![0, z, 0; conj z, 0, 0; 0, 0, -1], key _
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [hz, hz'])
      (by rw [det_fin_three]; simp [hz])⟩]

/-- A real subspace that contains `SU(3)` contains the hermitian matrices. -/
lemma herm_mem_of_SU3 {A : Submodule ℝ M3} (hA : ∀ h : SU3, (h : M3) ∈ A) {y : M3}
    (hy : y.IsHermitian) : y ∈ A := by
  obtain ⟨a, b, c, u, v, w, rfl⟩ := herm_eq hy
  have hI : Complex.I * conj Complex.I = 1 := by simp
  have h1 : (1 : ℂ) * conj 1 = 1 := by simp
  have e : (!![(a : ℂ), u, conj v; conj u, (b : ℂ), w; v, conj w, (c : ℂ)] : M3) =
      ((a + w.re + w.im) / 2) • ((1 : SU3) : M3) + ((a + w.re + w.im) / 2) • (sg3 0 : M3) +
      ((b + v.re + v.im) / 2) • ((1 : SU3) : M3) + ((b + v.re + v.im) / 2) • (sg3 1 : M3) +
      ((c + u.re + u.im) / 2) • ((1 : SU3) : M3) + ((c + u.re + u.im) / 2) • (sg3 2 : M3) +
      w.re • (refl3 1 h1 0 : M3) + w.im • (refl3 _ hI 0 : M3) +
      v.re • (refl3 1 h1 1 : M3) + v.im • (refl3 _ hI 1 : M3) +
      u.re • (refl3 1 h1 2 : M3) + u.im • (refl3 _ hI 2 : M3) := by
    ext i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;> simp [sg3, refl3] <;> ring
  rw [e]
  have h : ∀ (r : ℝ) (g : SU3), r • (g : M3) ∈ A := fun r g => A.smul_mem r (hA g)
  exact A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem
    (A.add_mem (A.add_mem (A.add_mem (h _ _) (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _))
    (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _)

/-- A real linear map of `M₃(ℂ)` that commutes with the right multiplications by the elements of
`SU(3)` is a left multiplication. -/
lemma left_mul_of_commute {T : M3 →ₗ[ℝ] M3} (h : ∀ (a : SU3) (m : M3), T (m * a) = T m * a)
    (m : M3) : T m = T 1 * m := by
  let T' : M3 →ₗ[ℝ] M3 :=
    { toFun := fun m => (T mᵀ)ᵀ
      map_add' := fun a b => by rw [transpose_add, map_add, transpose_add]
      map_smul' := fun r a => by rw [transpose_smul, map_smul, transpose_smul, RingHom.id_apply] }
  have hT' : ∀ m, T' m = (T mᵀ)ᵀ := fun _ => rfl
  have h1 : ∀ z : M3, z.IsHermitian → ∀ m, T' (z * m) = z * T' m := by
    intro z hz m
    let A : Submodule ℝ M3 :=
      { carrier := {a | T (mᵀ * a) = T mᵀ * a}
        zero_mem' := by
          change T (mᵀ * 0) = T mᵀ * 0
          rw [mul_zero, mul_zero, map_zero]
        add_mem' := fun {a b} ha hb => by
          change T (mᵀ * (a + b)) = T mᵀ * (a + b)
          change T (mᵀ * a) = T mᵀ * a at ha
          change T (mᵀ * b) = T mᵀ * b at hb
          rw [mul_add, mul_add, map_add, ha, hb]
        smul_mem' := fun r a ha => by
          change T (mᵀ * (r • a)) = T mᵀ * (r • a)
          change T (mᵀ * a) = T mᵀ * a at ha
          rw [mul_smul_comm, mul_smul_comm, map_smul, ha] }
    have h2 : zᵀ ∈ A := herm_mem_of_SU3 (fun g => h g mᵀ) hz.transpose
    change T (mᵀ * zᵀ) = T mᵀ * zᵀ at h2
    rw [hT', hT', transpose_mul, h2, transpose_mul, transpose_transpose]
  have h2 := right_mul_of_commute h1 mᵀ
  rw [hT', hT', transpose_transpose, transpose_one] at h2
  have h3 := congrArg Matrix.transpose h2
  rwa [transpose_transpose, transpose_mul, transpose_transpose, transpose_transpose] at h3

/-! ### The conjugation of derivations -/

/-- The adjoint action of an automorphism on the derivations. -/
noncomputable def AdJ (g : F4) : DerJ ≃ₗ[ℝ] DerJ where
  toFun D := ⟨g.1.toLinearMap ∘ₗ (D : Module.End ℝ J) ∘ₗ (g⁻¹).1.toLinearMap, fun x y => by
    change g ((D : Module.End ℝ J) (g⁻¹ (x * y))) = g ((D : Module.End ℝ J) (g⁻¹ x)) * y +
      x * g ((D : Module.End ℝ J) (g⁻¹ y))
    rw [F4.map_mul, D.2, F4.map_add, F4.map_mul, F4.map_mul, F4.apply_inv, F4.apply_inv]⟩
  invFun D := ⟨(g⁻¹).1.toLinearMap ∘ₗ (D : Module.End ℝ J) ∘ₗ g.1.toLinearMap, fun x y => by
    change g⁻¹ ((D : Module.End ℝ J) (g (x * y))) = g⁻¹ ((D : Module.End ℝ J) (g x)) * y +
      x * g⁻¹ ((D : Module.End ℝ J) (g y))
    rw [F4.map_mul, D.2, F4.map_add, F4.map_mul, F4.map_mul, F4.inv_apply, F4.inv_apply]⟩
  map_add' D D' := Subtype.ext (LinearMap.ext fun x => F4.map_add g _ _)
  map_smul' r D := Subtype.ext (LinearMap.ext fun x => F4.map_smul g _ _)
  left_inv D := Subtype.ext (LinearMap.ext fun x => by
    change g⁻¹ (g ((D : Module.End ℝ J) (g⁻¹ (g x)))) = _
    rw [F4.inv_apply, F4.inv_apply])
  right_inv D := Subtype.ext (LinearMap.ext fun x => by
    change g (g⁻¹ ((D : Module.End ℝ J) (g (g⁻¹ x)))) = _
    rw [F4.apply_inv, F4.apply_inv])

lemma AdJ_apply (g : F4) (D : DerJ) (x : J) :
    (AdJ g D : Module.End ℝ J) x = g ((D : Module.End ℝ J) (g⁻¹ x)) := rfl

lemma AdJ_mul (g h : F4) (D : DerJ) : AdJ (g * h) D = AdJ g (AdJ h D) :=
  Subtype.ext (LinearMap.ext fun x => by
    rw [AdJ_apply, AdJ_apply, AdJ_apply, _root_.mul_inv_rev, F4.mul_apply, F4.mul_apply])

/-- The action of `(W, 1)` on the data of a derivation. -/
lemma AdJ_act (W : SU3) (p : DerData) : AdJ (act (W, 1)) (cder p) = cder (conjData W p) :=
  Subtype.ext (LinearMap.ext fun x => by
    rw [AdJ_apply, act_cder, F4.apply_inv])

/-! ### The dimensions for pairs -/

/-- The derivations that annihilate a pair. -/
noncomputable def stabDer (q K : J) : Submodule ℝ DerJ where
  carrier := {D | (D : Module.End ℝ J) q = 0 ∧ (D : Module.End ℝ J) K = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {D D'} h h' := ⟨by
    change (D : Module.End ℝ J) q + (D' : Module.End ℝ J) q = 0
    rw [h.1, h'.1, add_zero], by
    change (D : Module.End ℝ J) K + (D' : Module.End ℝ J) K = 0
    rw [h.2, h'.2, add_zero]⟩
  smul_mem' r D h := ⟨by
    change r • (D : Module.End ℝ J) q = 0
    rw [h.1, smul_zero], by
    change r • (D : Module.End ℝ J) K = 0
    rw [h.2, smul_zero]⟩

lemma mem_stabDer {q K : J} {D : DerJ} :
    D ∈ stabDer q K ↔ (D : Module.End ℝ J) q = 0 ∧ (D : Module.End ℝ J) K = 0 := Iff.rfl

lemma finrank_stabDer_map (g : F4) (q K : J) :
    Module.finrank ℝ (stabDer (g q) (g K)) = Module.finrank ℝ (stabDer q K) := by
  have h : stabDer (g q) (g K) = (stabDer q K).map (AdJ g).toLinearMap := by
    ext D
    rw [Submodule.mem_map]
    constructor
    · intro hD
      refine ⟨(AdJ g).symm D, ?_, (AdJ g).apply_symm_apply D⟩
      change g⁻¹ ((D : Module.End ℝ J) (g q)) = 0 ∧ g⁻¹ ((D : Module.End ℝ J) (g K)) = 0
      rw [hD.1, hD.2, F4.map_zero]; exact ⟨rfl, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      change (AdJ g D : Module.End ℝ J) (g q) = 0 ∧ (AdJ g D : Module.End ℝ J) (g K) = 0
      rw [AdJ_apply, AdJ_apply, F4.inv_apply, F4.inv_apply, hD.1, hD.2, F4.map_zero]
      exact ⟨rfl, rfl⟩
  rw [h]
  exact LinearEquiv.finrank_map_eq (AdJ g) _

/-- The inclusion of the Lie algebra `h` of the second factor. -/
noncomputable def hInc : su3 →ₗ[ℝ] DerJ :=
  cder ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _

/-- The inclusion of the Lie algebra `h'` of the first factor. -/
noncomputable def hInc' : su3 →ₗ[ℝ] DerJ :=
  cder ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _

/-- The inclusion of the part `m`. -/
noncomputable def mInc : (Fin 3 → Sym3) →ₗ[ℝ] DerJ := cder ∘ₗ LinearMap.inr ℝ _ _

lemma hInc_apply (X : su3) : hInc X = cder ((0, X), 0) := rfl
lemma hInc'_apply (Z : su3) : hInc' Z = cder ((Z, 0), 0) := rfl
lemma mInc_apply (S : Fin 3 → Sym3) : mInc S = cder (0, S) := rfl

lemma hInc_injective : Function.Injective hInc := fun X X' h => by
  have := cder_injective h
  exact congrArg (fun p : DerData => p.1.2) this

lemma hInc'_injective : Function.Injective hInc' := fun X X' h => by
  have := cder_injective h
  exact congrArg (fun p : DerData => p.1.1) this

lemma mInc_injective : Function.Injective mInc := fun X X' h => by
  have := cder_injective h
  exact congrArg (fun p : DerData => p.2) this

/-- The derivations of `h` are those that annihilate the copy of `H₃(ℂ)`. -/
theorem mem_range_hInc {D : DerJ} :
    D ∈ LinearMap.range hInc ↔ ∀ x ∈ HC, (D : Module.End ℝ J) x = 0 := by
  constructor
  · rintro ⟨X, rfl⟩ x hx
    have hc : cj ((0 : su3) : M3) = 0 := by ext i j; simp [cj]
    have h0 : mM (fun l => (((0 : Fin 3 → Sym3) l : Sym3) : M3)) (yp x) = 0 := by
      have := mM_smul_left (0 : Fin 3 → M3) (yp x) 0
      rwa [zero_smul, zero_smul] at this
    rw [eq_phi hx, hInc_apply, cder_phi _ (yp_herm x), h0]
    change phi ((0 : M3) * yp x + yp x * (0 : M3)ᴴ) + psi 0 = 0
    rw [conjTranspose_zero, zero_mul, mul_zero, add_zero, map_zero, map_zero, add_zero]
  · intro h
    obtain ⟨p, rfl⟩ := derEquiv.surjective D
    rw [derEquiv_apply] at h ⊢
    have h1 : p.2 = 0 := snd_eq_zero_of fun y _ => by rw [h _ (phi_mem_HC y)]; exact HC.zero_mem
    have h2 : p.1.1 = 0 := by
      refine Subtype.ext (commute_scalar (fun y hy => ?_) p.1.1.2.2)
      have h3 := cder_phi p hy
      rw [h _ (phi_mem_HC y), zero_eq_phi_psi] at h3
      have h4 := (phi_psi_inj (by simp [Matrix.IsHermitian]) (herm_ad _ hy) h3).1
      rw [p.1.1.2.1, mul_neg] at h4
      exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h4.symm)
    refine ⟨p.1.2, ?_⟩
    rw [hInc_apply]; congr 1
    exact Prod.ext (Prod.ext h2.symm rfl) h1.symm

lemma finrank_range_hInc : Module.finrank ℝ (LinearMap.range hInc) = 8 := by
  rw [LinearMap.finrank_range_of_inj hInc_injective, finrank_su3]

/-- Theorem 6.3: the stabilizer of every pair in the Lie algebra has dimension at least `8`. -/
theorem stabDer_ge (q K : J) : 8 ≤ Module.finrank ℝ (stabDer q K) := by
  obtain ⟨g, -, h1, h2⟩ := exists_pair_copy q K
  rw [← finrank_stabDer_map g, ← finrank_range_hInc]
  refine Submodule.finrank_mono fun D hD => ?_
  exact ⟨mem_range_hInc.1 hD _ h1, mem_range_hInc.1 hD _ h2⟩

/-- For a generic pair in the copy the annihilator is `h`. -/
lemma stabDer_copy {q K : J} (hq : q ∈ HC) (hK : K ∈ HC) (h : IsGeneric q K) :
    stabDer q K = LinearMap.range hInc := by
  ext D
  rw [mem_range_hInc, mem_stabDer]
  constructor
  · intro hD x hx
    have hm : ∀ {a b : J}, (D : Module.End ℝ J) a = 0 → (D : Module.End ℝ J) b = 0 →
        (D : Module.End ℝ J) (a * b) = 0 := fun ha hb => by
      rw [D.2, ha, hb, zero_mul, mul_zero, add_zero]
    have h1 := hm hD.1 hD.1
    have h2 := hm hD.2 hD.2
    rw [← span_nineWords hq hK h] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      exacts [DerJ.map_one D.2, hD.1, h1, hD.2, h2, hm hD.1 hD.2, hm h1 hD.2, hm hD.1 h2, hm h1 h2]
    | zero => exact map_zero _
    | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul r x _ h1 => rw [map_smul, h1, smul_zero]
  · intro hD; exact ⟨hD q hq, hD K hK⟩

/-- **Theorem 6.3**, the dimensions for pairs: the annihilator of a generic pair in the Lie algebra
has dimension `8`, and the tangent space of its orbit has dimension `44 = 52 - 8`; the codimension
of the orbit is `54 - 44 = 10`. -/
theorem generic_pair_dims {q K : J} (h : IsGeneric q K) :
    Module.finrank ℝ (stabDer q K) = 8 ∧
    Module.finrank ℝ (LinearMap.range (((LinearMap.applyₗ q).prod (LinearMap.applyₗ K)) ∘ₗ
      DerJ.toSubmodule.subtype : DerJ →ₗ[ℝ] J × J)) = 44 ∧
    Module.finrank ℝ (J × J) = 54 := by
  have h8 : Module.finrank ℝ (stabDer q K) = 8 := by
    obtain ⟨g, -, h1, h2⟩ := exists_pair_copy q K
    rw [← finrank_stabDer_map g, stabDer_copy h1 h2 ((isGeneric_map g).2 h), finrank_range_hInc]
  refine ⟨h8, ?_, by rw [Module.finrank_prod, finrank_J]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (((LinearMap.applyₗ q).prod (LinearMap.applyₗ K)) ∘ₗ
      DerJ.toSubmodule.subtype : DerJ →ₗ[ℝ] J × J)
  have h2 : LinearMap.ker (((LinearMap.applyₗ q).prod (LinearMap.applyₗ K)) ∘ₗ
      DerJ.toSubmodule.subtype : DerJ →ₗ[ℝ] J × J) = stabDer q K := by
    ext D
    rw [LinearMap.mem_ker, mem_stabDer]
    exact Prod.ext_iff
  rw [h2, h8] at h1
  have h3 := finrank_DerJ
  change _ + 8 = Module.finrank ℝ DerJ at h1
  omega

end AlbertPairChannels
