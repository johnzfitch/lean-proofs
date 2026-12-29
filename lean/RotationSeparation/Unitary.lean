/-
"How many points can a rotation separate?", the fact (F1) of Section 8.1 for `ℂ` and `ℍ`: the
conjugations `x ↦ U x U*` by the unitary `3 × 3` matrices over `K = ℂ` or `ℍ`, that is the groups
`PU(3)` and `PSp(3)` of the paper, are automorphisms of `H₃(K)`, and each of them is conjugate to
an element of the torus of `Rotation.lean`.

So for `ℂ` and `ℍ` the supremum `Λ_k(L)` of `Main.lean` is the supremum over all these
conjugations (`LamU_eq`), and the theorems of `Main.lean` hold for it. That they are the identity
component of the automorphism group is proved in `IdentityComponent.lean`.
-/
import RotationSeparation.Diagonal
import RotationSeparation.EigenAngle

namespace RotationSeparation

open Quaternion Oct Finset Matrix

variable {K : Alg}

/-! ### Quaternion matrices as octonion matrices -/

/-- A quaternion as an octonion. -/
def qO (a : ℍ[ℝ]) : Oct := Oct.mk a 0

@[simp] lemma fst_qO (a : ℍ[ℝ]) : (qO a).fst = a := rfl
@[simp] lemma snd_qO (a : ℍ[ℝ]) : (qO a).snd = 0 := rfl

lemma qO_mul (a b : ℍ[ℝ]) : qO (a * b) = qO a * qO b := by ext1 <;> simp
lemma qO_star (a : ℍ[ℝ]) : qO (star a) = star (qO a) := by ext1 <;> simp

/-- `a ↦ qO a` as a linear map. -/
def qL : ℍ[ℝ] →ₗ[ℝ] Oct where
  toFun := qO
  map_add' a b := by ext1 <;> simp
  map_smul' r a := by ext1 <;> simp

/-- `ℂ` or `ℍ` as a real subspace of `ℍ`. -/
noncomputable def scal (K : Alg) : Submodule ℝ ℍ[ℝ] := K.sub.comap qL

lemma mem_scal {a : ℍ[ℝ]} : a ∈ scal K ↔ qO a ∈ K.sub := Iff.rfl

lemma mem_scal_C {a : ℍ[ℝ]} : a ∈ scal .C ↔ a.imJ = 0 ∧ a.imK = 0 := by
  rw [mem_scal, mem_sub_C]; simp

lemma mem_scal_H (a : ℍ[ℝ]) : a ∈ scal .H := mem_sub_H.2 rfl

lemma isScalars (K : Alg) : IsScalars (scal K) where
  mul_mem ha hb := by rw [mem_scal, qO_mul]; exact K.mul_mem ha hb
  star_mem ha := by rw [mem_scal, qO_star]; exact K.star_mem ha
  uq_mem θ := by
    cases K with
    | C => exact mem_scal_C.2 ⟨rfl, rfl⟩
    | H => exact mem_scal_H _
    | O => trivial

/-- A quaternion matrix as an octonion matrix. -/
def QO (A : M3H) : M3O := A.map qO
/-- The first components of an octonion matrix. -/
def FO (x : M3O) : M3H := x.map Oct.fst

lemma FO_QO (A : M3H) : FO (QO A) = A := rfl

lemma QO_apply (A : M3H) (i j : Fin 3) : QO A i j = qO (A i j) := rfl

lemma QO_mul (A B : M3H) : QO (A * B) = QO A * QO B := by
  refine Matrix.ext fun i j => ?_
  rw [QO_apply, mul_apply, mul_apply]
  exact (map_sum qL _ _).trans (sum_congr rfl fun l _ => qO_mul _ _)

lemma QO_add (A B : M3H) : QO (A + B) = QO A + QO B :=
  Matrix.ext fun i j => qL.map_add (A i j) (B i j)

lemma QO_smul (r : ℝ) (A : M3H) : QO (r • A) = r • QO A :=
  Matrix.ext fun i j => qL.map_smul r (A i j)

lemma QO_star (A : M3H) : QO Aᴴ = (QO A)ᴴ := Matrix.ext fun i j => qO_star (A j i)

lemma FO_add (x y : M3O) : FO (x + y) = FO x + FO y := rfl
lemma FO_smul (r : ℝ) (x : M3O) : FO (r • x) = r • FO x := Matrix.ext fun _ _ => fst_smul _ _

lemma snd_eq_zero (hK : K ≠ .O) {a : Oct} (ha : a ∈ K.sub) : a.snd = 0 := by
  cases K with
  | C => exact (mem_sub_C.1 ha).1
  | H => exact mem_sub_H.1 ha
  | O => exact absurd rfl hK

lemma QO_FO (hK : K ≠ .O) {x : M3O} (hx : x ∈ H3 K) : QO (FO x) = x :=
  Matrix.ext fun i j => Oct.ext rfl (snd_eq_zero hK (hx.2 i j)).symm

lemma FO_herm {x : M3O} (hx : xᴴ = x) : (FO x)ᴴ = FO x := by
  conv_rhs => rw [← hx]
  exact Matrix.ext fun i j => (fst_star _).symm

lemma jmul_QO (A B : M3H) : jmul (QO A) (QO B) = QO ((1 / 2 : ℝ) • (A * B + B * A)) := by
  rw [jmul, QO_smul, QO_add, QO_mul, QO_mul]

/-! ### Conjugation by a unitary matrix -/

/-- `U` is a unitary matrix with entries in `K`. -/
def IsUn (K : Alg) (U : M3H) : Prop := Uᴴ * U = 1 ∧ ∀ i j, U i j ∈ scal K

lemma IsUn.mul_star {U : M3H} (hU : IsUn K U) : U * Uᴴ = 1 := mul_eq_one_comm.1 hU.1

lemma IsUn.star {U : M3H} (hU : IsUn K U) : IsUn K Uᴴ :=
  ⟨by rw [conjTranspose_conjTranspose, hU.mul_star], fun i j => (isScalars K).star_mem (hU.2 j i)⟩

lemma scal_mul {A B : M3H} (hA : ∀ i j, A i j ∈ scal K) (hB : ∀ i j, B i j ∈ scal K) (i j : Fin 3) :
    (A * B) i j ∈ scal K := by
  rw [mul_apply]
  exact (scal K).sum_mem fun l _ => (isScalars K).mul_mem (hA i l) (hB l j)

/-- `x ↦ U x U*`. -/
def adM (U : M3H) (x : M3O) : M3O := QO (U * FO x * Uᴴ)

lemma FO_mem (hK : K ≠ .O) {x : M3O} (hx : x ∈ H3 K) (i j : Fin 3) : FO x i j ∈ scal K := by
  have h := hx.2 i j
  rw [← QO_FO hK hx] at h; exact h

lemma adM_mem (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) {x : M3O} (hx : x ∈ H3 K) :
    adM U x ∈ H3 K := by
  refine ⟨?_, fun i j => scal_mul (scal_mul hU.2 (FO_mem hK hx)) hU.star.2 i j⟩
  rw [adM, ← QO_star, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    FO_herm hx.1, mul_assoc]

lemma adM_adM {U V : M3H} (x : M3O) : adM U (adM V x) = adM (U * V) x := by
  rw [adM, adM, adM, FO_QO, conjTranspose_mul]; simp only [mul_assoc]

lemma adM_one (hK : K ≠ .O) {x : M3O} (hx : x ∈ H3 K) : adM 1 x = x := by
  rw [adM, one_mul, conjTranspose_one, mul_one, QO_FO hK hx]

/-- The linear map `x ↦ U x U*` of `H₃(K)`. -/
noncomputable def adL (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) : H3 K →ₗ[ℝ] H3 K where
  toFun x := ⟨adM U x.1, adM_mem hK hU x.2⟩
  map_add' x y := Subtype.ext (by
    change adM U (x.1 + y.1) = adM U x.1 + adM U y.1
    rw [adM, FO_add, mul_add, add_mul, QO_add]; rfl)
  map_smul' r x := Subtype.ext (by
    change adM U (r • x.1) = r • adM U x.1
    rw [adM, FO_smul, mul_smul_comm, smul_mul_assoc, QO_smul]; rfl)

/-- `x ↦ U x U*` as an automorphism of `H₃(K)`, `K = ℂ` or `ℍ`. -/
noncomputable def adU (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) : AutJ K :=
  ⟨LinearEquiv.ofLinearMap (adL hK hU) (adL hK hU.star)
    (LinearMap.ext fun x => Subtype.ext (by
      change adM U (adM Uᴴ x.1) = x.1
      rw [adM_adM, hU.mul_star, adM_one hK x.2]))
    (LinearMap.ext fun x => Subtype.ext (by
      change adM Uᴴ (adM U x.1) = x.1
      rw [adM_adM, hU.1, adM_one hK x.2])),
    fun x y => Subtype.ext (by
      change adM U (jmul x.1 y.1) = jmul (adM U x.1) (adM U y.1)
      have h : ∀ A B : M3H, U * (A * B) * Uᴴ = U * A * Uᴴ * (U * B * Uᴴ) := fun A B => by
        rw [show U * A * Uᴴ * (U * B * Uᴴ) = U * A * (Uᴴ * U) * (B * Uᴴ) by simp only [mul_assoc],
          hU.1, mul_one]
        simp only [mul_assoc]
      conv_lhs => rw [← QO_FO hK x.2, ← QO_FO hK y.2, jmul_QO, adM, FO_QO]
      rw [adM, adM, jmul_QO, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h])⟩

lemma adU_apply (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) (x : H3 K) :
    (adU hK hU x).1 = QO (U * FO x.1 * Uᴴ) := rfl

lemma aut_ext {g h : AutJ K} (H : ∀ x, g x = h x) : g = h := Subtype.ext (LinearEquiv.ext H)

/-- The torus element `exp(t)` of `Rotation.lean` is the conjugation by
`diag(e^{it₁}, e^{it₂}, e^{it₃})`. -/
lemma torAut_eq (hK : K ≠ .O) {t : Fin 4 → ℝ} (x : H3 K) :
    (torAut K t x).1 = adM (diagonal fun j => uq (t j.succ)) x.1 := by
  refine Matrix.ext fun i j => Oct.ext ?_ ?_
  · change uq (t i.succ) * (x.1 i j).fst * star (uq (t j.succ)) =
      (diagonal (fun j : Fin 3 => uq (t j.succ)) * FO x.1 *
        (diagonal fun j : Fin 3 => uq (t j.succ))ᴴ) i j
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
  · change uq (t 0) * (x.1 i j).snd * star (uq (t (third i j).succ)) = 0
    rw [snd_eq_zero hK (x.2.2 i j)]; simp

lemma adU_conj_diag (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) :
    ∃ (W : M3H) (hW : IsUn K W) (θ : Fin 3 → ℝ), U = W * diagonal (fun j => uq (θ j)) * Wᴴ ∧
      adU hK hU = adU hK hW * torAut K ![0, θ 0, θ 1, θ 2] * (adU hK hW)⁻¹ := by
  obtain ⟨W, θ, h1, h2, h3⟩ := exists_diag (isScalars K) hU.1 hU.2
  have hW : IsUn K W := ⟨h1, h2⟩
  refine ⟨W, hW, θ, h3, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  refine aut_ext fun x => Subtype.ext ?_
  change adM U (adM W x.1) = adM W (torAut K ![0, θ 0, θ 1, θ 2] x).1
  rw [torAut_eq hK, adM_adM, adM_adM]
  congr 1
  have h4 : (fun j : Fin 3 => uq ((![0, θ 0, θ 1, θ 2] : Fin 4 → ℝ) j.succ)) =
      fun j => uq (θ j) := by
    funext j; fin_cases j <;> rfl
  rw [h4, h3, mul_assoc, h1, mul_one]

/-- The angles `θ` as a point of the torus; for `ℂ` the mean is subtracted. -/
lemma exists_torus_diag (hK : K ≠ .O) (θ : Fin 3 → ℝ) :
    ∃ t ∈ torus K, torAut K ![0, θ 0, θ 1, θ 2] = torAut K t := by
  cases K with
  | C =>
    set s := (θ 0 + θ 1 + θ 2) / 3 with hs
    refine ⟨![0, θ 0 - s, θ 1 - s, θ 2 - s], ⟨rfl, ?_⟩, (torAut_congr fun w hw => ⟨0, ?_⟩).symm⟩
    · simp only [Matrix.cons_val]; rw [hs]; ring
    · obtain ⟨k1, k2, k3, -⟩ := ang_values ![0, θ 0 - s, θ 1 - s, θ 2 - s]
      obtain ⟨l1, l2, l3, -⟩ := ang_values ![0, θ 0, θ 1, θ 2]
      simp only [Matrix.cons_val] at k1 k2 k3 l1 l2 l3
      have hw2 : w.2 = 0 := by
        have h4 := mem_planes.1 hw
        have h5 : w.2.val < 1 := h4
        exact Fin.ext (by omega)
      obtain ⟨k, s'⟩ := w
      simp only at hw2
      subst hw2
      rw [Int.cast_zero, mul_zero, add_zero]
      fin_cases k
      · exact k1.trans ((by ring : _ = θ 1 - θ 2).trans l1.symm)
      · exact k2.trans ((by ring : _ = θ 2 - θ 0).trans l2.symm)
      · exact k3.trans ((by ring : _ = θ 0 - θ 1).trans l3.symm)
  | H => exact ⟨![0, θ 0, θ 1, θ 2], rfl, rfl⟩
  | O => exact absurd rfl hK

/-- **(F1)** for `K = ℂ, ℍ`: the conjugation by a unitary matrix over `K` is conjugate, by such a
conjugation, to an element of the torus. -/
theorem adU_conj_torus (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) :
    ∃ (W : M3H) (hW : IsUn K W), ∃ t ∈ torus K,
      adU hK hU = adU hK hW * torAut K t * (adU hK hW)⁻¹ := by
  obtain ⟨W, hW, θ, -, h⟩ := adU_conj_diag hK hU
  obtain ⟨t, ht, h1⟩ := exists_torus_diag hK θ
  exact ⟨W, hW, t, ht, by rw [h, h1]⟩

/-- The conjugation by a unitary matrix over `ℂ` or `ℍ` is a rotation in the sense of
`Main.lean`. -/
theorem isRot_adU (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) : IsRot (adU hK hU) := by
  obtain ⟨W, hW, t, ht, h⟩ := adU_conj_torus hK hU
  exact ⟨_, t, ht, h⟩

/-- The torus elements are conjugations by unitary matrices. -/
lemma exists_adU_torAut (hK : K ≠ .O) (t : Fin 4 → ℝ) :
    ∃ (U : M3H) (hU : IsUn K U), adU hK hU = torAut K t := by
  refine ⟨diagonal fun j => uq (t j.succ), ⟨?_, fun i j => ?_⟩, aut_ext fun x => Subtype.ext ?_⟩
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, star_uq_mul, diagonal_one]
  · by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq]; exact (isScalars K).uq_mem _
    · rw [diagonal_apply_ne _ hij]; exact (scal K).zero_mem
  · exact (torAut_eq hK x).symm

/-- **Definition 1.1** for `K = ℂ, ℍ` with the groups `PU(3)`, `PSp(3)` written out: `Λ_k(L)` is the
supremum of `λ_k(g, p)` over the conjugations `g` by unitary matrices over `K` with `Δ(g) ≤ L` and
the primitive idempotents `p`. -/
noncomputable def LamU (hK : K ≠ .O) (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ (U : M3H) (hU : IsUn K U), ∃ p : H3 K, IsPrimIdem p ∧ defectJ (adU hK hU) ≤ L ∧
    l = lamJ k (adU hK hU) (xhat p)}

/-- For `K = ℂ, ℍ` the supremum over the conjugations by unitary matrices is the function `LamJ` of
the theorems in `Main.lean`. -/
theorem LamU_eq (hK : K ≠ .O) (k : ℕ) (L : ℝ) : LamU hK k L = LamJ K k L := by
  refine congrArg sSup (Set.ext fun l => ⟨?_, ?_⟩)
  · rintro ⟨U, hU, p, hp, hd, h⟩
    exact ⟨_, p, isRot_adU hK hU, hp, hd, h⟩
  · rintro ⟨_, p, ⟨h, t, ht, rfl⟩, hp, hd, rfl⟩
    obtain ⟨U, hU, h1⟩ := exists_adU_torAut hK t
    refine ⟨U, hU, h⁻¹ p, hp.map _, by rw [h1]; rwa [defectJ_conj] at hd, ?_⟩
    rw [lamJ, lamJ, h1, gramJ_isRot h t (isUnitV_xhat hp), xhat_map,
      gramJ_torAut k t (isUnitV_xhat (hp.map _))]

/-- The unitary matrices over `ℂ ⊂ ℍ` are those of `U(3)`. -/
theorem isUn_C_iff {V : M3H} : IsUn .C V ↔
    ∃ U ∈ unitaryGroup (Fin 3) ℂ, V = U.map fun z => (z : ℍ[ℝ]) := by
  have hinj : Function.Injective (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) := fun a b h => by
    have h1 := congrArg (fun q : ℍ[ℝ] => (q.re, q.imI)) h
    simp only [Quaternion.coe_ofComplex, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Prod.mk.injEq] at h1
    exact Complex.ext h1.1 h1.2
  have key : ∀ U : Matrix (Fin 3) (Fin 3) ℂ, (U.map fun z => (z : ℍ[ℝ]))ᴴ *
      (U.map fun z => (z : ℍ[ℝ])) = (star U * U).map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) := by
    intro U
    have h2 : (U.map fun z => (z : ℍ[ℝ]))ᴴ =
        (star U).map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) := by
      refine Matrix.ext fun i j => ?_
      rw [conjTranspose_apply, map_apply, map_apply, star_apply]
      ext <;> simp
    rw [Matrix.map_mul, ← h2]; rfl
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ).map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  constructor
  · rintro ⟨h1, h2⟩
    have hV : V = (V.map fun q => (⟨q.re, q.imI⟩ : ℂ)).map fun z => (z : ℍ[ℝ]) := by
      refine Matrix.ext fun i j => ?_
      obtain ⟨h3, h4⟩ := mem_scal_C.1 (h2 i j)
      ext <;> simp [h3, h4]
    refine ⟨_, mem_unitaryGroup_iff'.2 ?_, hV⟩
    rw [hV, key, ← hone] at h1
    exact Matrix.map_injective hinj h1
  · rintro ⟨U, hU, rfl⟩
    refine ⟨?_, fun i j => mem_scal_C.2 ⟨rfl, rfl⟩⟩
    rw [key, mem_unitaryGroup_iff'.1 hU, hone]

end RotationSeparation
