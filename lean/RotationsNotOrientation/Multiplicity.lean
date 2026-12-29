/-
"Rotation Maps and Copying", the paragraph after Theorem 3.1: the dimensions of the spaces of
invariant trilinear forms.

The paper checked Theorem 3.1 by ranks modulo `2³¹ - 1` and by a character computation: the trivial
representation occurs in `Λ³V` with multiplicity `m` and in neither `Sym³V` nor the mixed Schur
functor. Here `V` is a sum of `m` chunks `ℝ³` or `ℝ⁷`, the group is `SO(3)^m` or `G₂^m`, and the
multiplicities are proved as the dimensions of the invariant subspaces in the spaces of the
alternating, the symmetric and the mixed forms on `V`. A form on `V × V × V` is a vector of the dual
of `V ⊗ V ⊗ V`; `V` is isomorphic to its dual by the inner product, which both groups preserve.
-/
import RotationsNotOrientation.Invariant
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RotationsNotOrientation

open Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### The three types of symmetry as subspaces -/

/-- The alternating forms: the dual of `Λ³V`. -/
def altForms (V : Type*) [AddCommGroup V] [Module ℝ V] : Submodule ℝ (Tri V) where
  carrier := {T | T.IsAlt}
  zero_mem' := fun _ _ => ⟨rfl, rfl, rfl⟩
  add_mem' := fun {S T} hS hT x y => by
    obtain ⟨a1, a2, a3⟩ := hS x y
    obtain ⟨b1, b2, b3⟩ := hT x y
    simp [a1, a2, a3, b1, b2, b3]
  smul_mem' := fun r T hT x y => by
    obtain ⟨a1, a2, a3⟩ := hT x y
    simp [a1, a2, a3]

/-- The symmetric forms: the dual of `Sym³V`. -/
def symForms (V : Type*) [AddCommGroup V] [Module ℝ V] : Submodule ℝ (Tri V) where
  carrier := {T | T.IsSymm}
  zero_mem' := fun _ _ _ => ⟨rfl, rfl⟩
  add_mem' := fun {S T} hS hT x y z => by
    simp only [LinearMap.add_apply]
    exact ⟨by rw [(hS x y z).1, (hT x y z).1], by rw [(hS x y z).2, (hT x y z).2]⟩
  smul_mem' := fun r T hT x y z => by
    simp only [LinearMap.smul_apply]
    exact ⟨by rw [(hT x y z).1], by rw [(hT x y z).2]⟩

/-- The forms of mixed symmetry: the dual of the part of `V ⊗ V ⊗ V` that belongs to the mixed
Schur functor. -/
def mixedForms (V : Type*) [AddCommGroup V] [Module ℝ V] : Submodule ℝ (Tri V) where
  carrier := {T | T.IsMixed}
  zero_mem' := fun _ _ _ => by simp
  add_mem' := fun {S T} hS hT x y z => by
    obtain ⟨a1, a2⟩ := hS x y z
    obtain ⟨b1, b2⟩ := hT x y z
    simp only [LinearMap.add_apply]
    exact ⟨by linear_combination a1 + b1, by linear_combination a2 + b2⟩
  smul_mem' := fun r T hT x y z => by
    obtain ⟨a1, a2⟩ := hT x y z
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination r * a1, by linear_combination r * a2⟩

@[simp] lemma mem_altForms {T : Tri V} : T ∈ altForms V ↔ T.IsAlt := Iff.rfl
@[simp] lemma mem_symForms {T : Tri V} : T ∈ symForms V ↔ T.IsSymm := Iff.rfl
@[simp] lemma mem_mixedForms {T : Tri V} : T ∈ mixedForms V ↔ T.IsMixed := Iff.rfl

/-- The three types make up all forms: every trilinear form is the sum of an alternating, a
symmetric and a mixed form. -/
theorem alt_sup_sym_sup_mixed : altForms V ⊔ symForms V ⊔ mixedForms V = ⊤ := by
  rw [eq_top_iff]
  intro T _
  set A : Tri V := Tri.of (fun x y z => (1 / 6 : ℝ) *
      (T x y z + T y z x + T z x y - T y x z - T x z y - T z y x))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) with hA
  set S : Tri V := Tri.of (fun x y z => (1 / 6 : ℝ) *
      (T x y z + T y z x + T z x y + T y x z + T x z y + T z y x))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) with hS
  have h1 : A ∈ altForms V := fun x y => by
    simp only [hA, Tri.of_apply]
    exact ⟨by ring, by ring, by ring⟩
  have h2 : S ∈ symForms V := fun x y z => by
    simp only [hS, Tri.of_apply]
    exact ⟨by ring, by ring⟩
  have h3 : T - A - S ∈ mixedForms V := fun x y z => by
    simp only [hA, hS, LinearMap.sub_apply, Tri.of_apply]
    exact ⟨by ring, by ring⟩
  have e : T = A + S + (T - A - S) := by abel
  rw [e]
  exact add_mem (Submodule.mem_sup_left (add_mem (Submodule.mem_sup_left h1)
    (Submodule.mem_sup_right h2))) (Submodule.mem_sup_right h3)

/-! ### The invariant forms -/

/-- The trilinear forms on `V = (ℝ³)^m` that are invariant under `SO(3)^m` acting chunkwise. -/
def invForms3 (m : ℕ) : Submodule ℝ (Tri (Chunked m 3)) where
  carrier := {T | ∀ g : Fin m → specialOrthogonalGroup (Fin 3) ℝ, ∀ x y z,
    T (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) x)
      (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) y)
      (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) z) = T x y z}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {S T} hS hT g x y z => by simp only [LinearMap.add_apply, hS g x y z, hT g x y z]
  smul_mem' := fun r T hT g x y z => by simp only [LinearMap.smul_apply, hT g x y z]

/-- The trilinear forms on `V = (ℝ⁷)^m` that are invariant under `G₂^m` acting chunkwise. -/
def invForms7 (m : ℕ) : Submodule ℝ (Tri (Chunked m 7)) where
  carrier := {T | ∀ g : Fin m → G2, ∀ x y z,
    T (act (fun c => (g c).1.1) x) (act (fun c => (g c).1.1) y)
      (act (fun c => (g c).1.1) z) = T x y z}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {S T} hS hT g x y z => by simp only [LinearMap.add_apply, hS g x y z, hT g x y z]
  smul_mem' := fun r T hT g x y z => by simp only [LinearMap.smul_apply, hT g x y z]

/-- The linear map `λ ↦ ∑_c λ_c T₀(x_c, y_c, z_c)`. -/
def combo {n : ℕ} (T₀ : Tri (Fin n → ℝ)) (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] Tri (Chunked m n) where
  toFun lam := Tri.of (fun x y z => ∑ c, lam c * T₀ (x c) (y c) (z c))
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
  map_add' a b := LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => by
    simp [Finset.mul_sum, mul_assoc]

@[simp] lemma combo_apply {n : ℕ} (T₀ : Tri (Fin n → ℝ)) {m : ℕ} (lam : Fin m → ℝ)
    (x y z : Chunked m n) : combo T₀ m lam x y z = ∑ c, lam c * T₀ (x c) (y c) (z c) := rfl

lemma invForms3_eq_range (m : ℕ) : invForms3 m = (combo det3T m).range := by
  ext T
  rw [LinearMap.mem_range]
  refine (invariant_so3 T).trans ⟨?_, ?_⟩
  · rintro ⟨lam, h⟩
    exact ⟨lam, LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => (h x y z).symm⟩
  · rintro ⟨lam, rfl⟩
    exact ⟨lam, fun _ _ _ => rfl⟩

lemma invForms7_eq_range (m : ℕ) : invForms7 m = (combo phiT m).range := by
  ext T
  rw [LinearMap.mem_range]
  refine (invariant_g2 T).trans ⟨?_, ?_⟩
  · rintro ⟨lam, h⟩
    exact ⟨lam, LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => (h x y z).symm⟩
  · rintro ⟨lam, rfl⟩
    exact ⟨lam, fun _ _ _ => rfl⟩

/-- The invariant forms of `SO(3)^m` on `(ℝ³)^m` are a space of dimension `m`. -/
theorem finrank_invForms3 (m : ℕ) : Module.finrank ℝ (invForms3 m) = m := by
  rw [invForms3_eq_range, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro a b h
  exact coeff_det3_unique fun x y z =>
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h x) y) z

/-- The invariant forms of `G₂^m` on `(ℝ⁷)^m` are a space of dimension `m`. -/
theorem finrank_invForms7 (m : ℕ) : Module.finrank ℝ (invForms7 m) = m := by
  rw [invForms7_eq_range, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro a b h
  exact coeff_phi_unique fun x y z =>
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h x) y) z

/-- **After Theorem 3.1**, the multiplicities for `SO(3)^m`: the trivial representation occurs `m`
times in the alternating forms and not at all in the symmetric and the mixed forms. -/
theorem multiplicity_so3 (m : ℕ) :
    Module.finrank ℝ (invForms3 m ⊓ altForms (Chunked m 3) : Submodule ℝ _) = m ∧
      invForms3 m ⊓ symForms (Chunked m 3) = ⊥ ∧ invForms3 m ⊓ mixedForms (Chunked m 3) = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inf_eq_left.mpr fun T hT => (invariant_so3_alternating T hT).1, finrank_invForms3]
  · exact (Submodule.eq_bot_iff _).mpr fun T hT => (invariant_so3_alternating T hT.1).2.1 hT.2
  · exact (Submodule.eq_bot_iff _).mpr fun T hT => (invariant_so3_alternating T hT.1).2.2 hT.2

/-- **After Theorem 3.1**, the multiplicities for `G₂^m`: the trivial representation occurs `m`
times in the alternating forms and not at all in the symmetric and the mixed forms. -/
theorem multiplicity_g2 (m : ℕ) :
    Module.finrank ℝ (invForms7 m ⊓ altForms (Chunked m 7) : Submodule ℝ _) = m ∧
      invForms7 m ⊓ symForms (Chunked m 7) = ⊥ ∧ invForms7 m ⊓ mixedForms (Chunked m 7) = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inf_eq_left.mpr fun T hT => (invariant_g2_alternating T hT).1, finrank_invForms7]
  · exact (Submodule.eq_bot_iff _).mpr fun T hT => (invariant_g2_alternating T hT.1).2.1 hT.2
  · exact (Submodule.eq_bot_iff _).mpr fun T hT => (invariant_g2_alternating T hT.1).2.2 hT.2

end RotationsNotOrientation
