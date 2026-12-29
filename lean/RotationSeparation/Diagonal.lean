/-
"How many points can a rotation separate?", the fact (F1) of Section 8.1 for `ℂ` and `ℍ`, first
part: a unitary `3 × 3` matrix over `ℂ` or `ℍ` has an orthonormal basis of eigenvectors, with
eigenvalues `e^{iθ}`.

Both cases are treated together: `A` is a real subspace of `ℍ` that contains the complex numbers and
is closed under products and conjugation (`ℂ` or `ℍ`). An eigenvector is found in a real subspace
`F` that is mapped to itself by `U`, by `U*` and by the right multiplications with `e^{iθ}`: the
symmetric real operator `U + U*` has an eigenvector `v` in `F`, `U v + U* v = 2 cos θ v`, and then
`U v - v e^{-iθ}` or `v` is an eigenvector of `U`. The next eigenvector is looked for in the
orthogonal complement of those already found.
-/
import RotationSeparation.Rotation
import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace RotationSeparation

open Quaternion Finset Matrix

/-- `3 × 3` matrices of quaternions. -/
abbrev M3H := Matrix (Fin 3) (Fin 3) ℍ[ℝ]

/-- The product `v* w = ∑ v̄ᵢ wᵢ`. -/
noncomputable def hh (v w : Fin 3 → ℍ[ℝ]) : ℍ[ℝ] := ∑ i, star (v i) * w i

/-- The right multiple `v a` of a vector. -/
noncomputable def rm (v : Fin 3 → ℍ[ℝ]) (a : ℍ[ℝ]) : Fin 3 → ℍ[ℝ] := fun i => v i * a

lemma hh_rm (v w : Fin 3 → ℍ[ℝ]) (a : ℍ[ℝ]) : hh v (rm w a) = hh v w * a := by
  simp only [hh, rm, sum_mul, mul_assoc]

lemma hh_star (v w : Fin 3 → ℍ[ℝ]) : star (hh v w) = hh w v := by
  simp only [hh, star_sum, star_mul, star_star]

lemma rm_hh (v w : Fin 3 → ℍ[ℝ]) (a : ℍ[ℝ]) : hh (rm v a) w = star a * hh v w := by
  rw [← hh_star, hh_rm, star_mul, hh_star]

lemma hh_mulVec (U : M3H) (v w : Fin 3 → ℍ[ℝ]) : hh v (U *ᵥ w) = hh (Uᴴ *ᵥ v) w := by
  simp only [hh, mulVec, dotProduct, star_sum, star_mul, conjTranspose_apply, star_star, mul_sum,
    sum_mul, mul_assoc]
  exact sum_comm

lemma mulVec_rm (U : M3H) (v : Fin 3 → ℍ[ℝ]) (a : ℍ[ℝ]) : U *ᵥ rm v a = rm (U *ᵥ v) a := by
  funext i; simp only [mulVec, dotProduct, rm, sum_mul, mul_assoc]

lemma hh_self (v : Fin 3 → ℍ[ℝ]) : hh v v = ((∑ i, normSq (v i) : ℝ) : ℍ[ℝ]) := by
  simp only [hh, Quaternion.star_mul_self]
  exact (map_sum (algebraMap ℝ ℍ[ℝ]) _ _).symm

lemma hh_self_eq_zero {v : Fin 3 → ℍ[ℝ]} (h : hh v v = 0) : v = 0 := by
  rw [hh_self] at h
  have h1 : ∑ i, normSq (v i) = 0 := by simpa using congrArg (fun q : ℍ[ℝ] => q.re) h
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg] at h1
  exact funext fun i => normSq_eq_zero.1 (h1 i (mem_univ i))

lemma hh_add (a b c : Fin 3 → ℍ[ℝ]) : hh a (b + c) = hh a b + hh a c := by
  simp only [hh, Pi.add_apply, mul_add, sum_add_distrib]

lemma add_hh (a b c : Fin 3 → ℍ[ℝ]) : hh (a + b) c = hh a c + hh b c := by
  simp only [hh, Pi.add_apply, star_add, add_mul, sum_add_distrib]

lemma hh_smul (r : ℝ) (a b : Fin 3 → ℍ[ℝ]) : hh a (r • b) = r • hh a b := by
  simp only [hh, Pi.smul_apply, mul_smul_comm, smul_sum]

lemma smul_hh (r : ℝ) (a b : Fin 3 → ℍ[ℝ]) : hh (r • a) b = r • hh a b := by
  simp only [hh, Pi.smul_apply, Quaternion.star_smul, smul_mul_assoc, smul_sum]

lemma uq_add_star (θ : ℝ) : uq θ + star (uq θ) = ((2 * Real.cos θ : ℝ) : ℍ[ℝ]) := by
  ext <;> simp [uq]; ring

lemma uq_neg (θ : ℝ) : uq (-θ) = star (uq θ) := by ext <;> simp [uq]

/-- An eigenvector of `U` in a subspace that `U`, `U*` and the right multiplications by `e^{iθ}`
map to itself. -/
lemma exists_eigenvector {U : M3H} (hU : Uᴴ * U = 1) {F : Submodule ℝ (Fin 3 → ℍ[ℝ])}
    (hF : F ≠ ⊥) (h1 : ∀ v ∈ F, U *ᵥ v ∈ F) (h2 : ∀ v ∈ F, Uᴴ *ᵥ v ∈ F)
    (h3 : ∀ v ∈ F, ∀ θ, rm v (uq θ) ∈ F) :
    ∃ v ∈ F, v ≠ 0 ∧ ∃ θ, U *ᵥ v = rm v (uq θ) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  -- the operator `U + U*` on `F`, with the inner product `Re v* w`
  let E := PiLp 2 fun _ : Fin 3 => ℍ[ℝ]
  let e : E ≃ₗ[ℝ] (Fin 3 → ℍ[ℝ]) := WithLp.linearEquiv 2 ℝ _
  let F' : Submodule ℝ E := F.comap (e : E →ₗ[ℝ] (Fin 3 → ℍ[ℝ]))
  have hin : ∀ x y : E, inner ℝ x y = (hh (e x) (e y)).re := fun x y => by
    rw [PiLp.inner_apply]
    simp only [Quaternion.inner_def, hh]
    have : ∀ f : Fin 3 → ℍ[ℝ], (∑ i, f i).re = ∑ i, (f i).re := fun f => by
      simp [Fin.sum_univ_three]
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    change _ = (x i).re * (y i).re - -(x i).imI * (y i).imI - -(x i).imJ * (y i).imJ -
      -(x i).imK * (y i).imK
    ring
  let S : F' →ₗ[ℝ] F' :=
    { toFun := fun x => ⟨e.symm (U *ᵥ e x.1 + Uᴴ *ᵥ e x.1), by
        change e (e.symm _) ∈ F
        rw [LinearEquiv.apply_symm_apply]
        exact F.add_mem (h1 _ x.2) (h2 _ x.2)⟩
      map_add' := fun x y => Subtype.ext (by
        change e.symm _ = e.symm _ + e.symm _
        rw [← e.symm.map_add]
        change e.symm (U *ᵥ e (x.1 + y.1) + Uᴴ *ᵥ e (x.1 + y.1)) = _
        rw [e.map_add, mulVec_add, mulVec_add]
        congr 1; abel)
      map_smul' := fun r x => Subtype.ext (by
        change e.symm _ = r • e.symm _
        rw [← e.symm.map_smul]
        change e.symm (U *ᵥ e (r • x.1) + Uᴴ *ᵥ e (r • x.1)) = _
        rw [e.map_smul, mulVec_smul, mulVec_smul, smul_add]) }
  have hSe : ∀ x : F', e (S x).1 = U *ᵥ e x.1 + Uᴴ *ᵥ e x.1 := fun x =>
    LinearEquiv.apply_symm_apply _ _
  have hS : S.IsSymmetric := fun x y => by
    rw [Submodule.coe_inner, Submodule.coe_inner, hin, hin, hSe, hSe, hh_add, add_hh, hh_mulVec,
      hh_mulVec, conjTranspose_conjTranspose, add_comm]
  have hne : Nontrivial F' := by
    obtain ⟨v, hv, h0⟩ := F.ne_bot_iff.1 hF
    refine ⟨⟨⟨e.symm v, by change e (e.symm v) ∈ F; rwa [LinearEquiv.apply_symm_apply]⟩, 0,
      fun h => h0 ?_⟩⟩
    have := congrArg (fun x : F' => e x.1) h
    simpa using this
  obtain ⟨x, hx⟩ := hS.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  generalize (⨆ x : { x : F' // x ≠ 0 }, _ : ℝ) = c at hx
  have hx0 := hx.2
  have hxe := congrArg (fun x : F' => e x.1) hx.apply_eq_smul
  simp only [hSe] at hxe
  set v := e x.1 with hv
  have hvF : v ∈ F := x.2
  have hv0 : v ≠ 0 := fun h => hx0 (Subtype.ext (e.injective (by rw [← hv, h]; simp)))
  have hxe : U *ᵥ v + Uᴴ *ᵥ v = c • v := hxe
  -- `|c| ≤ 2`
  have hpos : 0 < ∑ i, normSq (v i) := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => normSq_nonneg) fun h => hv0 (hh_self_eq_zero ?_)
    rw [hh_self, ← h]; rfl
  have hiso : hh (U *ᵥ v) (U *ᵥ v) = hh v v := by
    rw [hh_mulVec, mulVec_mulVec, hU, one_mulVec]
  have hc : |c / 2| ≤ 1 := by
    set r : ℝ := (hh v (U *ᵥ v)).re with hr
    set N : ℝ := ∑ i, normSq (v i) with hN
    have hvv : (hh v v).re = N := by rw [hh_self]; rfl
    have e1 : c * N = 2 * r := by
      have h4 := congrArg (fun w => (hh v w).re) hxe
      simp only [hh_add] at h4
      rw [Quaternion.re_add, hh_mulVec Uᴴ, conjTranspose_conjTranspose, ← hh_star v (U *ᵥ v),
        Quaternion.re_star] at h4
      rw [hh_smul, Quaternion.re_smul, hvv, smul_eq_mul] at h4
      linarith
    have e2 : ∀ s : ℝ, 0 ≤ (1 + s ^ 2) * N - 2 * s * r := fun s => by
      have h6 : (hh (U *ᵥ v + (-s) • v) (U *ᵥ v + (-s) • v)).re =
          (1 + s ^ 2) * N - 2 * s * r := by
        rw [hh_add, add_hh, add_hh, hh_smul, hh_smul, smul_hh, smul_hh, hiso]
        simp only [Quaternion.re_add, Quaternion.re_smul, smul_eq_mul, hvv]
        rw [← hh_star v (U *ᵥ v), Quaternion.re_star]
        ring
      rw [← h6, hh_self, Quaternion.re_coe]
      exact sum_nonneg fun _ _ => normSq_nonneg
    have h8 := e2 1
    have h9 := e2 (-1)
    rw [abs_le]
    constructor <;> nlinarith
  set θ := Real.arccos (c / 2)
  have hcos : 2 * Real.cos θ = c := by
    rw [Real.cos_arccos (abs_le.1 hc).1 (abs_le.1 hc).2]; ring
  have hUU : U *ᵥ (U *ᵥ v) + v = c • (U *ᵥ v) := by
    have h4 := congrArg (fun w => U *ᵥ w) hxe
    simp only [mulVec_add, mulVec_smul] at h4
    rwa [mulVec_mulVec v U Uᴴ, hU', one_mulVec] at h4
  have hcv : ∀ w : Fin 3 → ℍ[ℝ], c • w = rm w (uq θ) + rm w (star (uq θ)) := fun w => by
    funext i
    change c • w i = w i * uq θ + w i * star (uq θ)
    rw [← mul_add, uq_add_star, hcos, Quaternion.mul_coe_eq_smul]
  by_cases h0 : U *ᵥ v = rm v (star (uq θ))
  · exact ⟨v, hvF, hv0, -θ, by rw [h0, uq_neg]⟩
  · refine ⟨U *ᵥ v - rm v (star (uq θ)), F.sub_mem (h1 _ hvF) ?_, sub_ne_zero.2 h0, θ, ?_⟩
    · rw [← uq_neg]; exact h3 _ hvF _
    · have h4 : rm (rm v (star (uq θ))) (uq θ) = v := by
        funext i
        change v i * star (uq θ) * uq θ = v i
        rw [mul_assoc, star_uq_mul, mul_one]
      have h5 : rm (U *ᵥ v - rm v (star (uq θ))) (uq θ) =
          rm (U *ᵥ v) (uq θ) - rm (rm v (star (uq θ))) (uq θ) := by
        funext i; exact sub_mul _ _ _
      rw [h5, h4, mulVec_sub, mulVec_rm, sub_eq_sub_iff_add_eq_add, hUU, hcv]

/-- What `ℂ` and `ℍ` have in common as real subspaces of `ℍ`. -/
structure IsScalars (A : Submodule ℝ ℍ[ℝ]) : Prop where
  mul_mem : ∀ {a b}, a ∈ A → b ∈ A → a * b ∈ A
  star_mem : ∀ {a}, a ∈ A → star a ∈ A
  uq_mem : ∀ θ, uq θ ∈ A

lemma IsScalars.one_mem {A : Submodule ℝ ℍ[ℝ]} (hA : IsScalars A) : (1 : ℍ[ℝ]) ∈ A := by
  have := hA.mul_mem (hA.star_mem (hA.uq_mem 0)) (hA.uq_mem 0)
  rwa [star_uq_mul] at this

/-- Fewer than three vectors have a common orthogonal vector `≠ 0`: there are `3 dim A` unknowns
and `m dim A` equations. -/
lemma exists_orth {A : Submodule ℝ ℍ[ℝ]} (hA : IsScalars A) {m : ℕ} (hm : m < 3)
    {v : Fin m → Fin 3 → ℍ[ℝ]} (hvA : ∀ j i, v j i ∈ A) :
    ∃ w : Fin 3 → ℍ[ℝ], w ≠ 0 ∧ (∀ i, w i ∈ A) ∧ ∀ j, hh (v j) w = 0 := by
  let f : (Fin 3 → A) →ₗ[ℝ] (Fin m → A) :=
    { toFun := fun w j => ⟨hh (v j) fun i => (w i : ℍ[ℝ]),
        A.sum_mem fun i _ => hA.mul_mem (hA.star_mem (hvA j i)) (w i).2⟩
      map_add' := fun a b => funext fun j => Subtype.ext
        (hh_add (v j) (fun i => (a i : ℍ[ℝ])) fun i => (b i : ℍ[ℝ]))
      map_smul' := fun r a => funext fun j => Subtype.ext
        (hh_smul r (v j) fun i => (a i : ℍ[ℝ])) }
  have hApos : 0 < Module.finrank ℝ A := by
    have : Nontrivial A := ⟨⟨⟨1, hA.one_mem⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hdim : Module.finrank ℝ (Fin m → A) < Module.finrank ℝ (Fin 3 → A) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_lt_mul_of_pos_right hm hApos
  obtain ⟨w, hw, hw0⟩ := (LinearMap.ker f).ne_bot_iff.1 (f.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨fun i => (w i : ℍ[ℝ]), fun h => hw0 ?_, fun i => (w i).2, fun j => ?_⟩
  · exact funext fun i => Subtype.ext (congrFun h i)
  · exact congrArg Subtype.val (congrFun hw j)

/-- A vector `≠ 0` has a multiple of length `1`. -/
lemma exists_unit {w : Fin 3 → ℍ[ℝ]} (hw : w ≠ 0) : ∃ r : ℝ, hh (r • w) (r • w) = 1 := by
  set N : ℝ := ∑ i, normSq (w i) with hN
  have hNpos : 0 < N := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => normSq_nonneg) fun h => hw (hh_self_eq_zero ?_)
    rw [hh_self, ← hN, ← h]; rfl
  refine ⟨(√N)⁻¹, ?_⟩
  have hrN : (√N)⁻¹ * (√N)⁻¹ * N = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
  rw [hh_smul, smul_hh, hh_self, ← hN, Quaternion.smul_coe, Quaternion.smul_coe, ← mul_assoc, hrN]
  simp

/-- `m ≤ 3` orthonormal eigenvectors of `U` with entries in `A`. -/
lemma exists_orthonormal {A : Submodule ℝ ℍ[ℝ]} (hA : IsScalars A) {U : M3H} (hU : Uᴴ * U = 1)
    (hUA : ∀ i j, U i j ∈ A) : ∀ m ≤ 3, ∃ (v : Fin m → Fin 3 → ℍ[ℝ]) (θ : Fin m → ℝ),
      (∀ j i, v j i ∈ A) ∧ (∀ i j, hh (v i) (v j) = if i = j then 1 else 0) ∧
        ∀ j, U *ᵥ v j = rm (v j) (uq (θ j)) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hmul : ∀ {V : M3H}, (∀ i j, V i j ∈ A) → ∀ {w : Fin 3 → ℍ[ℝ]}, (∀ i, w i ∈ A) →
      ∀ i, (V *ᵥ w) i ∈ A := fun {V} hV w hw i => by
    change ∑ j, V i j * w j ∈ A
    exact A.sum_mem fun j _ => hA.mul_mem (hV i j) (hw j)
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨v, θ, hvA, hvo, hve⟩ := ih (by omega)
    let F : Submodule ℝ (Fin 3 → ℍ[ℝ]) :=
      { carrier := {w | (∀ i, w i ∈ A) ∧ ∀ j, hh (v j) w = 0}
        zero_mem' := ⟨fun _ => A.zero_mem, fun j => by simp [hh]⟩
        add_mem' := fun {a b} ha hb => ⟨fun i => A.add_mem (ha.1 i) (hb.1 i), fun j => by
          rw [hh_add, ha.2, hb.2, add_zero]⟩
        smul_mem' := fun r a ha => ⟨fun i => A.smul_mem r (ha.1 i), fun j => by
          rw [hh_smul, ha.2, smul_zero]⟩ }
    have hF : F ≠ ⊥ := by
      obtain ⟨w, hw0, hwA, hw⟩ := exists_orth hA (by omega) hvA
      exact F.ne_bot_iff.2 ⟨w, ⟨hwA, hw⟩, hw0⟩
    have hvs : ∀ j, Uᴴ *ᵥ v j = rm (v j) (star (uq (θ j))) := fun j => by
      have h4 := congrArg (fun w => rm (Uᴴ *ᵥ w) (star (uq (θ j)))) (hve j)
      simp only [mulVec_mulVec, hU, one_mulVec, mulVec_rm] at h4
      rw [h4]
      funext i
      change _ = _ * uq (θ j) * star (uq (θ j))
      rw [mul_assoc, uq_mul_star, mul_one]
    have hUsA : ∀ i j, Uᴴ i j ∈ A := fun i j => hA.star_mem (hUA j i)
    obtain ⟨w, ⟨hwA, hwo⟩, hw0, α, hw⟩ := exists_eigenvector hU hF
      (fun w hw => ⟨hmul hUA hw.1, fun j => by rw [hh_mulVec, hvs, rm_hh, hw.2, mul_zero]⟩)
      (fun w hw => ⟨hmul hUsA hw.1, fun j => by
        rw [hh_mulVec, conjTranspose_conjTranspose, hve, rm_hh, hw.2, mul_zero]⟩)
      (fun w hw a => ⟨fun i => hA.mul_mem (hw.1 i) (hA.uq_mem a), fun j => by
        rw [hh_rm, hw.2, zero_mul]⟩)
    obtain ⟨r, hr⟩ := exists_unit hw0
    refine ⟨Fin.snoc v (r • w), Fin.snoc θ α, fun j => ?_, fun i j => ?_, fun j => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]; exact fun i => A.smul_mem r (hwA i)
      · rw [Fin.snoc_castSucc]; exact hvA j
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last, hr]; simp
      · rw [Fin.snoc_last, Fin.snoc_castSucc, smul_hh, ← hh_star, hwo]
        simp [(Fin.castSucc_lt_last j).ne']
      · rw [Fin.snoc_last, Fin.snoc_castSucc, hh_smul, hwo]
        simp [(Fin.castSucc_lt_last i).ne]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hvo]; simp
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last, Fin.snoc_last, mulVec_smul, hw]
        funext i; exact (smul_mul_assoc r (w i) (uq α)).symm
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hve]

/-- A unitary matrix over `ℂ` or `ℍ` is `W diag(e^{iθ₁}, e^{iθ₂}, e^{iθ₃}) W*` with a unitary
`W`. -/
theorem exists_diag {A : Submodule ℝ ℍ[ℝ]} (hA : IsScalars A) {U : M3H} (hU : Uᴴ * U = 1)
    (hUA : ∀ i j, U i j ∈ A) : ∃ (W : M3H) (θ : Fin 3 → ℝ), Wᴴ * W = 1 ∧ (∀ i j, W i j ∈ A) ∧
      U = W * diagonal (fun j => uq (θ j)) * Wᴴ := by
  obtain ⟨v, θ, h1, h2, h3⟩ := exists_orthonormal hA hU hUA 3 le_rfl
  set W : M3H := of fun i j => v j i with hW
  have hWW : Wᴴ * W = 1 := by
    ext1 i j
    rw [mul_apply, one_apply, ← h2 i j]; rfl
  refine ⟨W, θ, hWW, fun i j => h1 j i, ?_⟩
  have h4 : U * W = W * diagonal (fun j => uq (θ j)) := by
    ext1 i j
    rw [mul_diagonal, mul_apply]
    exact congrFun (h3 j) i
  rw [← h4, mul_assoc, mul_eq_one_comm.1 hWW, mul_one]

end RotationSeparation
