# How many points can a rotation separate?: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`rotation-separation/paper`](https://github.com/johnzfitch/rotation-separation). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Setting: the algebras, the Jordan algebra, points

`J = H₃(K)` for `K = ℂ, ℍ, 𝕆`, `d = 2, 4, 8`, with `x ∘ y = (xy + yx)/2` and `⟨x, y⟩ = tr (x ∘ y)`; `V` is the trace-free part, of dimension `n = 3d + 2`. The point of a primitive idempotent `p` is `x̂ = √(3/2) (p - I/3)`.

```lean
-- Weights.lean
inductive Alg
  | C
  | H
  | O
deriving DecidableEq

def Alg.h : Alg → ℕ
  | .C => 1
  | .H => 2
  | .O => 4

def Alg.d (K : Alg) : ℕ := 2 * K.h

def Alg.n (K : Alg) : ℕ := 3 * K.d + 2
```

```lean
-- Octonion.lean
def Oct : Type := ℍ[ℝ] × ℍ[ℝ]

noncomputable def normSq (x : Oct) : ℝ := Quaternion.normSq x.fst + Quaternion.normSq x.snd

noncomputable def Alg.sub : Alg → Submodule ℝ Oct
  | .C => { carrier := {x | x.snd = 0 ∧ x.fst.imJ = 0 ∧ x.fst.imK = 0}
            zero_mem' := by simp
            add_mem' := fun {x y} hx hy => by
              simp only [Set.mem_ofPred_eq] at hx hy ⊢
              simp [hx, hy]
            smul_mem' := fun r x hx => by
              simp only [Set.mem_ofPred_eq] at hx ⊢
              simp [hx] }
  | .H => { carrier := {x | x.snd = 0}
            zero_mem' := by simp
            add_mem' := fun {x y} hx hy => by
              simp only [Set.mem_ofPred_eq] at hx hy ⊢
              simp [hx, hy]
            smul_mem' := fun r x hx => by
              simp only [Set.mem_ofPred_eq] at hx ⊢
              simp [hx] }
  | .O => ⊤
```

```lean
-- Jordan.lean
abbrev M3O := Matrix (Fin 3) (Fin 3) Oct

noncomputable def H3 (K : Alg) : Submodule ℝ M3O where
  carrier := {x | x.conjTranspose = x ∧ ∀ i j, x i j ∈ K.sub}
  zero_mem' := ⟨by simp, fun _ _ => K.sub.zero_mem⟩
  add_mem' hx hy := ⟨by rw [Matrix.conjTranspose_add, hx.1, hy.1],
    fun i j => K.sub.add_mem (hx.2 i j) (hy.2 i j)⟩
  smul_mem' r x hx := ⟨by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun hx.1 i) j
    rw [Matrix.conjTranspose_apply] at h ⊢
    rw [Matrix.smul_apply, Matrix.smul_apply, ← h]
    ext1 <;> simp, fun i j => K.sub.smul_mem r (hx.2 i j)⟩

noncomputable def jmul (x y : M3O) : M3O := (1 / 2 : ℝ) • (x * y + y * x)
```

```lean
-- Automorphism.lean
def tr (x : M3O) : ℝ := x.trace.re

noncomputable def ip (x y : M3O) : ℝ := tr (jmul x y)

noncomputable def Jm (x y : H3 K) : H3 K := ⟨jmul x.1 y.1, jmul_mem x.2 y.2⟩

noncomputable def AutJ (K : Alg) : Subgroup (H3 K ≃ₗ[ℝ] H3 K) where
  carrier := {g | ∀ x y, g (Jm x y) = Jm (g x) (g y)}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x y := by
    change g (h (Jm x y)) = Jm (g (h x)) (g (h y))
    rw [hh, hg]
  inv_mem' {g} hg x y := by
    change g.symm (Jm x y) = Jm (g.symm x) (g.symm y)
    rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

noncomputable def oneJ (K : Alg) : H3 K := elt (fun _ => 1) 0 fun _ _ => rfl

noncomputable def VJ (K : Alg) : Submodule ℝ (H3 K) := LinearMap.ker (trL K)

noncomputable def onV (g : AutJ K) : VJ K →ₗ[ℝ] VJ K :=
  (g.1 : H3 K →ₗ[ℝ] H3 K).restrict fun x hx => by
    rw [mem_VJ] at hx ⊢
    exact (AutJ.tr_map g x).trans hx

theorem finrank_VJ (K : Alg) : Module.finrank ℝ (VJ K) = K.n

theorem AutJ.tr_map (g : AutJ K) (x : H3 K) : tr (g x).1 = tr x.1

theorem AutJ.ip_map (g : AutJ K) (x y : H3 K) : ip (g x).1 (g y).1 = ip x.1 y.1

theorem AutJ.map_one' (g : AutJ K) : g (oneJ K) = oneJ K
```

```lean
-- Rotation.lean
def IsPrimIdem (p : H3 K) : Prop := Jm p p = p ∧ p.1.trace = 1

noncomputable def xhat (p : H3 K) : H3 K := √(3 / 2) • (p - (1 / 3 : ℝ) • oneJ K)

def IsUnitV (x : H3 K) : Prop := x ∈ VJ K ∧ ip x.1 x.1 = 1

lemma isUnitV_xhat {p : H3 K} (hp : IsPrimIdem p) : IsUnitV (xhat p)
```

## Section 8.1, (F1) to (F3): the group and the torus

(F1) Every element of `G`, the identity component of the automorphism group of `H₃(K)`, is conjugate to an element `exp(t)` of a maximal torus, and `G` acts faithfully on `V`. (F2) The weights are `0` (twice) and `±t_i ± t_j`. (F3) Every weight space lies in one Peirce space `J_ij`, and `|p_ij|² = a_i a_j`. The paper cites these facts and the description `G = PU(3), PSp(3), F₄`. In Lean `IsRot` says that an automorphism is conjugate to an element of the torus, and `isRot_iff` says that these are the elements of the identity component. For `ℂ` and `ℍ` they are the conjugations by unitary matrices, and for `𝕆` they are all automorphisms.

```lean
-- Weights.lean
abbrev Pl := Fin 3 × Fin 4

def planes (K : Alg) : Finset Pl := univ.filter fun w => w.2.val < K.h

def wt (w : Pl) : Fin 4 → ℤ :=
  match w.2 with
  | 0 => Pi.single (w.1 + 1).succ 1 - Pi.single (w.1 + 2).succ 1
  | 1 => Pi.single (w.1 + 1).succ 1 + Pi.single (w.1 + 2).succ 1
  | 2 => Pi.single 0 1 - Pi.single w.1.succ 1
  | 3 => Pi.single 0 1 + Pi.single w.1.succ 1

def dotR (v : Fin 4 → ℤ) (t : Fin 4 → ℝ) : ℝ := ∑ a, (v a : ℝ) * t a

def ang (w : Pl) (t : Fin 4 → ℝ) : ℝ := dotR (wt w) t

lemma ang_values (t : Fin 4 → ℝ) :
    ang (0, 0) t = t 2 - t 3 ∧ ang (1, 0) t = t 3 - t 1 ∧ ang (2, 0) t = t 1 - t 2 ∧
    ang (0, 1) t = t 2 + t 3 ∧ ang (1, 1) t = t 3 + t 1 ∧ ang (2, 1) t = t 1 + t 2 ∧
    ang (0, 2) t = t 0 - t 1 ∧ ang (1, 2) t = t 0 - t 2 ∧ ang (2, 2) t = t 0 - t 3 ∧
    ang (0, 3) t = t 0 + t 1 ∧ ang (1, 3) t = t 0 + t 2 ∧ ang (2, 3) t = t 0 + t 3

def torus : Alg → Set (Fin 4 → ℝ)
  | .C => {t | t 0 = 0 ∧ t 1 + t 2 + t 3 = 0}
  | .H => {t | t 0 = 0}
  | .O => Set.univ

def nsq (t : Fin 4 → ℝ) : ℝ := 2 * ∑ a, t a ^ 2

noncomputable def defT (K : Alg) (t : Fin 4 → ℝ) : ℝ :=
  1 - (2 + ∑ w ∈ planes K, 2 * Real.cos (ang w t)) / K.n
```

```lean
-- Rotation.lean
noncomputable def torM (t : Fin 4 → ℝ) (x : M3O) : M3O := Matrix.of fun i j =>
  Oct.mk (uq (t i.succ) * (x i j).fst * star (uq (t j.succ)))
    (uq (t 0) * (x i j).snd * star (uq (t (third i j).succ)))

noncomputable def torAut (K : Alg) (t : Fin 4 → ℝ) : AutJ K :=
  ⟨LinearEquiv.ofLinearMap (torL K t) (torL K (-t))
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← torL_add, add_neg_cancel, torL_zero]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← torL_add, neg_add_cancel, torL_zero]; rfl),
    fun x y => Subtype.ext (torM_jmul t x.2.1 y.2.1)⟩

theorem defectJ_torAut (K : Alg) (t : Fin 4 → ℝ) : defectJ (torAut K t) = defT K t

theorem IsPrimIdem.normSq_entry {p : H3 K} (hp : IsPrimIdem p) :
    (∀ i, 0 ≤ dg p.1 i) ∧ ∑ i, dg p.1 i = 1 ∧
      ∀ k, normSq (p.1 (k + 1) (k + 2)) = dg p.1 (k + 1) * dg p.1 (k + 2)
```

```lean
-- Main.lean
def IsRot (g : AutJ K) : Prop := ∃ h : AutJ K, ∃ t ∈ torus K, g = h * torAut K t * h⁻¹
```

```lean
-- EigenAngle.lean
def InIdentityComponent (g : AutJ K) : Prop :=
  ∃ γ : ℝ → AutJ K, γ 0 = 1 ∧ γ 1 = g ∧ ∀ x, Continuous fun s => γ s x

theorem IsRot.path {g : AutJ K} (hg : IsRot g) : InIdentityComponent g
```

```lean
-- Unitary.lean
def IsUn (K : Alg) (U : M3H) : Prop := Uᴴ * U = 1 ∧ ∀ i j, U i j ∈ scal K

def adM (U : M3H) (x : M3O) : M3O := QO (U * FO x * Uᴴ)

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

theorem adU_conj_torus (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) :
    ∃ (W : M3H) (hW : IsUn K W), ∃ t ∈ torus K,
      adU hK hU = adU hK hW * torAut K t * (adU hK hW)⁻¹

theorem isRot_adU (hK : K ≠ .O) {U : M3H} (hU : IsUn K U) : IsRot (adU hK hU)

theorem isUn_C_iff {V : M3H} : IsUn .C V ↔
    ∃ U ∈ unitaryGroup (Fin 3) ℂ, V = U.map fun z => (z : ℍ[ℝ])
```

```lean
-- TorusConjugate.lean
theorem isRot_O (g : AutJ .O) : IsRot g
```

```lean
-- IdentityComponent.lean
theorem inIdentityComponent_iff_adU (hK : K ≠ .O) (g : AutJ K) :
    InIdentityComponent g ↔ ∃ (U : M3H) (hU : IsUn K U), g = adU hK hU

theorem isRot_iff (g : AutJ K) : IsRot g ↔ InIdentityComponent g

theorem inIdentityComponent_of_ne_C (hK : K ≠ .C) (g : AutJ K) : InIdentityComponent g

theorem eq_one_of_onV {g : AutJ K} (h : ∀ x ∈ VJ K, g x = x) : g = 1
```

## Steps of the proof of (F1) for `𝕆`

Every automorphism of `H₃(𝕆)` fixes a primitive idempotent, and it is conjugate to one that fixes `E₁₁`, `E₂₂`, `E₃₃` and so acts on each of the three entries by an orthogonal map of the octonions. A rotation of `ℝ^{2n}` turns `n` orthogonal planes. An orthogonal map of the octonions that belongs to a triple is the action of an automorphism on the entry `(1,2)`.

```lean
-- Stabilizer.lean
structure IsDg (f : AutJ .O) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)) : Prop where
  diag : ∀ x, dg (f x).1 = dg x.1
  entry : ∀ x k, en (f x) k = A k (en x k)
```

```lean
-- FixedPoint.lean
theorem exists_fixed (g : AutJ .O) : ∃ p : H3 .O, IsPrimIdem p ∧ g p = p

theorem exists_conj_diag (g : AutJ .O) : ∃ (h : AutJ .O) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)),
    IsDg (h * g * h⁻¹) A
```

```lean
-- NormalForm.lean
-- assumes [FiniteDimensional ℝ E]
theorem exists_planes (n : ℕ) : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗᵢ[ℝ] E), finrank ℝ E = 2 * n →
    LinearMap.det A.toLinearMap = 1 → ∃ (e f : Fin n → E) (θ : Fin n → ℝ),
      Orthonormal ℝ (Sum.elim e f) ∧ ∀ s, A (e s) = Real.cos (θ s) • e s + Real.sin (θ s) • f s ∧
        A (f s) = -Real.sin (θ s) • e s + Real.cos (θ s) • f s
```

```lean
-- TorusConjugate.lean
lemma exists_lift {Q : Oct ≃ₗ[ℝ] Oct} (hT : Q ∈ Tri)
    (hQ : ∀ x, Oct.normSq (Q x) = Oct.normSq x) :
    ∃ (f : AutJ .O) (B : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsDg f B ∧ B 2 = Q

noncomputable def turn (θ : Fin 4 → ℝ) (z : Oct) : Oct := oct fun s => circ (θ s) * cpt s z

lemma exists_turn {A : Oct ≃ₗ[ℝ] Oct} (hT : A ∈ Tri)
    (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    ∃ (Q : Oct ≃ₗ[ℝ] Oct) (θ : Fin 4 → ℝ), Q ∈ Tri ∧
      (∀ x, Oct.normSq (Q x) = Oct.normSq x) ∧ ∀ z, A (Q z) = Q (turn θ z)

lemma eq_one_or_sign {z : AutJ .O} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (hz : IsDg z A)
    (h2 : ∀ a, A 2 a = a) : z = 1 ∨ z = torAut .O tSign
```

## Definition 1.1

`Γ_k(g, p)` is the Gram matrix of `x̂, g x̂, …, g^{k-1} x̂` and `λ_k(g, p)` its least eigenvalue. The defect is `Δ(g) = 1 - tr (g|_V) / n`. `Λ_k(L)` is the supremum of `λ_k(g, p)` over the rotations with `Δ(g) ≤ L` and the primitive idempotents `p`.

```lean
-- LamMin.lean
noncomputable def lamMin {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : ℝ := sInf (spectrum ℝ M)
```

```lean
-- Automorphism.lean
noncomputable def defectJ (g : AutJ K) : ℝ := 1 - LinearMap.trace ℝ (VJ K) (onV g) / K.n
```

```lean
-- Rotation.lean
noncomputable def gramJ (k : ℕ) (g : AutJ K) (x : H3 K) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ip ((g ^ (i : ℕ)) x).1 ((g ^ (j : ℕ)) x).1
```

```lean
-- Main.lean
noncomputable def lamJ (k : ℕ) (g : AutJ K) (x : H3 K) : ℝ := lamMin (gramJ k g x)

noncomputable def LamJ (K : Alg) (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ g : AutJ K, ∃ p : H3 K, IsRot g ∧ IsPrimIdem p ∧ defectJ g ≤ L ∧
    l = lamJ k g (xhat p)}
```

```lean
-- IdentityComponent.lean
theorem LamJ_identityComponent (K : Alg) (k : ℕ) (L : ℝ) : LamJ K k L =
    sSup {l | ∃ g : AutJ K, ∃ p : H3 K, InIdentityComponent g ∧ IsPrimIdem p ∧ defectJ g ≤ L ∧
      l = lamJ k g (xhat p)}
```

```lean
-- Unitary.lean
noncomputable def LamU (hK : K ≠ .O) (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ (U : M3H) (hU : IsUn K U), ∃ p : H3 K, IsPrimIdem p ∧ defectJ (adU hK hU) ≤ L ∧
    l = lamJ k (adU hK hU) (xhat p)}

theorem LamU_eq (hK : K ≠ .O) (k : ℕ) (L : ℝ) : LamU hK k L = LamJ K k L
```

## Equation (1)

`Γ_k(hgh⁻¹, hp) = Γ_k(g, p)` and `Δ(hgh⁻¹) = Δ(g)`.

```lean
-- Rotation.lean
theorem gramJ_conj (k : ℕ) (g h : AutJ K) (x : H3 K) :
    gramJ k (h * g * h⁻¹) (h x) = gramJ k g x
```

```lean
-- Automorphism.lean
theorem defectJ_conj (g h : AutJ K) : defectJ (h * g * h⁻¹) = defectJ g
```

## Lemma 1.2 (Reference rotation), equation (2)

For every `K` and `φ`, `r_φ : x ↦ R x Rᵀ`, with `R` the rotation by `φ` in the coordinates `1, 2`, is a rotation. On `V` it fixes the `d`-dimensional space spanned by `E₁₁ + E₂₂ - 2E₃₃` and the imaginary parts of the `(1,2)` entry; it turns the `2d`-dimensional space of the `(1,3)` and `(2,3)` entries by `φ`, in `d` planes; and it turns the plane spanned by `E₁₁ - E₂₂` and the real part of the `(1,2)` entry by `2φ`. Hence `tr (r_φ|_V) = d + 2d cos φ + 2 cos 2φ` and `Δ_φ := Δ(r_φ) = (2d (1 - cos φ) + 2 (1 - cos 2φ)) / n`, increasing on `[0, π/2]`.

```lean
-- Reference.lean
noncomputable def realM (A : Matrix (Fin 3) (Fin 3) ℝ) : M3O := A.map ofR

noncomputable def rotR (A : Matrix (Fin 3) (Fin 3) ℝ) (x : M3O) : M3O :=
  realM A * x * realM A.transpose

noncomputable def conjR (K : Alg) (A : Matrix.orthogonalGroup (Fin 3) ℝ) : AutJ K :=
  ⟨LinearEquiv.ofLinearMap (rotL K A.1) (rotL K A.1.transpose)
    (LinearMap.ext fun x => Subtype.ext (by
      change rotR A.1 (rotR A.1.transpose x.1) = x.1
      rw [← rotR_mul_apply, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 A.2, rotR_one]))
    (LinearMap.ext fun x => Subtype.ext (by
      change rotR A.1.transpose (rotR A.1 x.1) = x.1
      rw [← rotR_mul_apply, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 A.2, rotR_one])),
    fun x y => Subtype.ext (by
      have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 A.2
      change rotR A.1 (jmul x.1 y.1) = jmul (rotR A.1 x.1) (rotR A.1 y.1)
      rw [jmul, rotR_smul, rotR_add, jmul, rotR_mul h, rotR_mul h])⟩

noncomputable def Rmat (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, 1]

noncomputable def Rorth (φ : ℝ) : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Rmat φ, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
    change Rmat φ * (Rmat φ).transpose = 1
    rw [Rmat_transpose, Rmat_mul, add_neg_cancel, Rmat_zero])⟩

noncomputable def refRot (K : Alg) (φ : ℝ) : AutJ K := conjR K (Rorth φ)

lemma refRot_apply (φ : ℝ) (x : H3 K) :
    (refRot K φ x).1 = realM (Rmat φ) * x.1 * realM (Rmat φ).transpose

theorem isRot_refRot (K : Alg) (φ : ℝ) : IsRot (refRot K φ) ∧ InIdentityComponent (refRot K φ)

noncomputable def X12 (a : Oct) : M3O := !![0, a, 0; star a, 0, 0; 0, 0, 0]

noncomputable def X13 (a : Oct) : M3O := !![0, 0, a; 0, 0, 0; star a, 0, 0]

noncomputable def X23 (a : Oct) : M3O := !![0, 0, 0; 0, 0, a; 0, star a, 0]

theorem refRot_fixed (φ : ℝ) :
    realM (Rmat φ) * realM !![1, 0, 0; 0, 1, 0; 0, 0, -2] * realM (Rmat φ).transpose =
      realM !![1, 0, 0; 0, 1, 0; 0, 0, -2] ∧
    ∀ a : Oct, a.re = 0 → realM (Rmat φ) * X12 a * realM (Rmat φ).transpose = X12 a

theorem refRot_turn_one (φ : ℝ) (a : Oct) :
    realM (Rmat φ) * X13 a * realM (Rmat φ).transpose =
      Real.cos φ • X13 a + Real.sin φ • X23 a ∧
    realM (Rmat φ) * X23 a * realM (Rmat φ).transpose =
      -Real.sin φ • X13 a + Real.cos φ • X23 a

theorem refRot_turn_two (φ : ℝ) :
    realM (Rmat φ) * realM !![1, 0, 0; 0, -1, 0; 0, 0, 0] * realM (Rmat φ).transpose =
      Real.cos (2 * φ) • realM !![1, 0, 0; 0, -1, 0; 0, 0, 0] +
        Real.sin (2 * φ) • realM !![0, 1, 0; 1, 0, 0; 0, 0, 0] ∧
    realM (Rmat φ) * realM !![0, 1, 0; 1, 0, 0; 0, 0, 0] * realM (Rmat φ).transpose =
      -Real.sin (2 * φ) • realM !![1, 0, 0; 0, -1, 0; 0, 0, 0] +
        Real.cos (2 * φ) • realM !![0, 1, 0; 1, 0, 0; 0, 0, 0]

theorem trace_refRot (K : Alg) (φ : ℝ) : LinearMap.trace ℝ (VJ K) (onV (refRot K φ)) =
    K.d + 2 * K.d * Real.cos φ + 2 * Real.cos (2 * φ)

theorem defectJ_refRot (K : Alg) (φ : ℝ) : defectJ (refRot K φ) = Dref K.d φ

theorem deriv_Dref (d : ℕ) : (∀ φ, HasDerivAt (Dref d)
    ((2 * d * Real.sin φ + 4 * Real.sin (2 * φ)) / (3 * d + 2)) φ) ∧
    StrictMonoOn (Dref d) (Set.Icc 0 (Real.pi / 2))
```

```lean
-- Weights.lean
noncomputable def Dref (d : ℕ) (φ : ℝ) : ℝ :=
  (2 * d * (1 - Real.cos φ) + 2 * (1 - Real.cos (2 * φ))) / (3 * d + 2)

theorem strictMonoOn_Dref (d : ℕ) : StrictMonoOn (Dref d) (Set.Icc 0 (Real.pi / 2))

theorem existsUnique_phi (d : ℕ) {L : ℝ} (hL : L ∈ Set.Icc 0 (Dref d (Real.pi / 2))) :
    ∃! φ, φ ∈ Set.Icc 0 (Real.pi / 2) ∧ Dref d φ = L
```

```lean
-- Limit.lean
noncomputable def phiL (d : ℕ) (L : ℝ) : ℝ :=
  Real.arccos ((√((d + 4) ^ 2 - 4 * L * (3 * d + 2)) - d) / 4)

theorem phiL_spec {d : ℕ} {L : ℝ} (hL : L ∈ Set.Icc 0 (Dref d (Real.pi / 2))) :
    phiL d L ∈ Set.Icc 0 (Real.pi / 2) ∧ Dref d (phiL d L) = L
```

## Theorem 1.3 (Chebyshev bound)

For every `k ≥ 2`, `m = k - 1`, and every `L ≤ Δ_{π/2}`: `Λ_k(L) ≤ B_k(L) := 1 / ⟨T_m(sin α / sin φ_L)²⟩`. In particular `B_2 = 2 sin² φ_L`, `B_3 = 2 sin⁴ φ_L / (1 + 2 cos⁴ φ_L)` and `B_4 = 2 sin⁶ φ_L / (1 + 9 cos⁴ φ_L)`. The function `B m φ` is `B_{m+1}` at `φ = φ_L`; `chebyshev_bound` has the parameter `m = k - 1` and `lamJ_le_B` is the bound for one rotation and one point.

```lean
-- HalfAngle.lean
noncomputable def avg (f : ℝ → ℝ) : ℝ := Real.pi⁻¹ * ∫ a in (0)..Real.pi, f a

noncomputable def scaledT (m : ℕ) (σ : ℝ) : ℝ[X] := (Chebyshev.T ℝ m).comp (C σ⁻¹ * X)

noncomputable def B (m : ℕ) (φ : ℝ) : ℝ :=
  if φ = 0 then 0 else
    (avg fun a => (Chebyshev.T ℝ m).eval (Real.sin a / Real.sin φ) ^ 2)⁻¹

lemma B_zero (m : ℕ) : B m 0 = 0

theorem B_one (φ : ℝ) : B 1 φ = 2 * Real.sin φ ^ 2

theorem B_two {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    B 2 φ = 2 * Real.sin φ ^ 4 / (1 + 2 * Real.cos φ ^ 4)

theorem B_three {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    B 3 φ = 2 * Real.sin φ ^ 6 / (1 + 9 * Real.cos φ ^ 4)
```

```lean
-- Main.lean
theorem chebyshev_bound (K : Alg) (hn : 1 ≤ n) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamJ K (n + 1) (Dref K.d φ) ≤ B n φ

theorem chebyshev_bound' (K : Alg) (hk : 2 ≤ k) (hL : L ∈ Set.Icc 0 (Dref K.d (Real.pi / 2))) :
    LamJ K k L ≤ B (k - 1) (phiL K.d L)

theorem lamJ_le_B {g : AutJ K} (hg : IsRot g) {x : H3 K} (hx : IsUnitV x) (hn : 1 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (hd : defectJ g ≤ Dref K.d φ) :
    lamJ (n + 1) g x ≤ B n φ
```

## Theorem 1.4 (Three points)

For every `L ≤ Δ_{π/2}`, `Λ_3(L) = min {1, B_3(L)}`. The minimum is `B_3(L)` exactly when `L ≤ Δ_{π/3} = (d+3)/(3d+2)`, the least defect at which three points can be orthonormal.

```lean
-- Main.lean
theorem three_points (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamJ K 3 (Dref K.d φ) = min 1 (B 2 φ)

theorem three_points_min_iff (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    min 1 (B 2 φ) = B 2 φ ↔ Dref K.d φ ≤ Dref K.d (Real.pi / 3)

theorem least_defect_three (K : Alg) :
    IsLeast {L | ∃ g : AutJ K, ∃ p : H3 K, IsRot g ∧ IsPrimIdem p ∧ defectJ g = L ∧
      gramJ 3 g (xhat p) = 1} (((K.d : ℝ) + 3) / (3 * K.d + 2))
```

```lean
-- ThreePoints.lean
theorem Dref_pi_div_three (d : ℕ) : Dref d (Real.pi / 3) = (d + 3) / (3 * d + 2)
```

## Theorem 1.5 (Small defect)

For every `K` and every `k ≥ 2` the limit `lim_{L→0} Λ_k(L) / B_k(L)` exists. It is `3/4` for `k = 2`, it is `1` for `k = 3` and `k = 4`, and it is less than `1` for every `k ≥ 5`.

```lean
-- Main.lean
theorem small_defect (K : Alg) (hk : 2 ≤ k) :
    ∃ s, Tendsto (fun L => LamJ K k L / B (k - 1) (phiL K.d L)) (𝓝[>] 0) (𝓝 s) ∧
      (k = 2 → s = 3 / 4) ∧ (k = 3 ∨ k = 4 → s = 1) ∧ (5 ≤ k → s < 1)
```

## Definition 2.1 (Spectral measure)

For `t` in the torus and a primitive idempotent `p` with the diagonal `a`, the spectral measure of `p` under `exp(t)` is `ν = (3/2 ∑ a_i² - 1/2) δ₀ + ∑_{i<j} (3 a_i a_j / 2)(δ_{t_i - t_j} + δ_{t_j - t_i})`, a symmetric probability measure on the circle. Here the mass on the plane `w` is `massV (xhat p) w`, and for `K = ℂ` these are the numbers `3 a_i a_j` (`massC`). `nu_xhat_C` is the printed formula.

```lean
-- Rotation.lean
noncomputable def massV (x : H3 K) : Pl → ℝ := fun w => 2 * Complex.normSq (co w x.1)

lemma massV_xhat (p : H3 K) (w : Pl) : massV (xhat p) w = 3 * Complex.normSq (co w p.1)
```

```lean
-- Spectral.lean
structure IsMass (K : Alg) (m : Pl → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ m w
  supp : ∀ w ∉ planes K, m w = 0
  sum_le : ∑ w, m w ≤ 1

noncomputable def nu (m : Pl → ℝ) (t : Fin 4 → ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ∑ w, m w) • Measure.dirac 0 +
    ∑ w, ENNReal.ofReal (m w / 2) • (Measure.dirac (ang w t) + Measure.dirac (-ang w t))

lemma integral_nu (hm : IsMass K m) (t : Fin 4 → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(nu m t) =
      (1 - ∑ w, m w) * f 0 + ∑ w, m w / 2 * (f (ang w t) + f (-ang w t))

lemma nu_prob (hm : IsMass K m) (t : Fin 4 → ℝ) : IsProbabilityMeasure (nu m t)

lemma nu_symm (m : Pl → ℝ) (t : Fin 4 → ℝ) : IsSymm (nu m t)
```

```lean
-- SixPoints.lean
def massC (a : Fin 3 → ℝ) : Pl → ℝ := fun w => if w.2 = 0 then 3 * a (w.1 + 1) * a (w.1 + 2) else 0

lemma idemMass_C {m : Pl → ℝ} (hm : m ∈ idemMass .C) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) ∧ a 0 + a 1 + a 2 = 1 ∧ m = massC a
```

```lean
-- Hexagon.lean
lemma massV_xhat_C {p : H3 .C} (hp : IsPrimIdem p) : massV (xhat p) = massC (dg p.1)

theorem nu_xhat_C {p : H3 .C} (hp : IsPrimIdem p) (t : Fin 4 → ℝ) :
    nu (massV (xhat p)) t = ENNReal.ofReal
        (3 / 2 * (dg p.1 0 ^ 2 + dg p.1 1 ^ 2 + dg p.1 2 ^ 2) - 1 / 2) • Measure.dirac 0 +
      (ENNReal.ofReal (3 * dg p.1 0 * dg p.1 1 / 2) •
          (Measure.dirac (t 1 - t 2) + Measure.dirac (t 2 - t 1)) +
        ENNReal.ofReal (3 * dg p.1 0 * dg p.1 2 / 2) •
          (Measure.dirac (t 1 - t 3) + Measure.dirac (t 3 - t 1)) +
        ENNReal.ofReal (3 * dg p.1 1 * dg p.1 2 / 2) •
          (Measure.dirac (t 2 - t 3) + Measure.dirac (t 3 - t 2)))
```

```lean
-- LamMin.lean
def IsSymm (ν : Measure ℝ) : Prop := ν.map Neg.neg = ν
```

## Lemma 2.2 (Toeplitz form)

For `g = exp(t)` the Gram matrix of `x̂, g x̂, …, g^{k-1} x̂` is the Toeplitz matrix of `ν`: `Γ_k(g, p)_{jl} = ν̂(j - l)`. For `c ∈ ℝ^k` and `P_c(z) = ∑ c_l z^l`, `cᵀ Γ_k(g, p) c = ∫ |P_c(e^{iθ})|² dν`.

```lean
-- LamMin.lean
noncomputable def toep (k : ℕ) (ν : Measure ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∫ x, Real.cos (((i : ℝ) - j) * x) ∂ν

noncomputable def circ (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

noncomputable def trig (c : Fin k → ℝ) (x : ℝ) : ℂ := ∑ l, (c l : ℂ) * circ x ^ (l : ℕ)

theorem quad_toep (ν : Measure ℝ) [IsFiniteMeasure ν] (c : Fin k → ℝ) :
    c ⬝ᵥ (toep k ν *ᵥ c) = ∫ x, ‖trig c x‖ ^ 2 ∂ν
```

```lean
-- Rotation.lean
theorem gramJ_torAut (k : ℕ) (t : Fin 4 → ℝ) {x : H3 K} (hx : IsUnitV x) :
    gramJ k (torAut K t) x = toep k (nu (massV x) t)
```

## Example 2.3

Under `r_φ` an idempotent with `a = (1/2, 1/2, 0)` has `ν = (1/4) δ₀ + (3/8)(δ_{2φ} + δ_{-2φ})` and the Gram matrix with the entries `1` and `ν̂(1) = 1/4 + (3/4) cos 2φ`.

```lean
-- ThreePoints.lean
def tref (φ : ℝ) : Fin 4 → ℝ := ![0, φ, -φ, 0]
```

```lean
-- Constructions.lean
theorem example_two_points {p : H3 .C} (hp : IsPrimIdem p) (h0 : dg p.1 0 = 1 / 2)
    (h1 : dg p.1 1 = 1 / 2) (h2 : dg p.1 2 = 0) (φ : ℝ) :
    nu (massV (xhat p)) (tref φ) = ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
      ENNReal.ofReal (3 / 8) • (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ))) ∧
    gramJ 2 (torAut .C (tref φ)) (xhat p) = !![1, 1 / 4 + 3 / 4 * Real.cos (2 * φ);
      1 / 4 + 3 / 4 * Real.cos (2 * φ), 1]
```

## Equation (3)

`Δ(exp t) = (1/4) ∑_{i<j} (1 - cos (t_i - t_j))` on `H₃(ℂ)`; in general `Δ(exp t) = (2/n) ∑_ω (1 - cos ⟨ω, t⟩)`, the sum over one of each pair `±ω` of nonzero weights.

```lean
-- Weights.lean
noncomputable def defT (K : Alg) (t : Fin 4 → ℝ) : ℝ :=
  1 - (2 + ∑ w ∈ planes K, 2 * Real.cos (ang w t)) / K.n
```

```lean
-- Rotation.lean
theorem defectJ_torAut (K : Alg) (t : Fin 4 → ℝ) : defectJ (torAut K t) = defT K t
```

```lean
-- Hexagon.lean
theorem defectJ_torAut_C (t : Fin 4 → ℝ) : defectJ (torAut .C t) =
    1 / 4 * ((1 - Real.cos (t 1 - t 2)) + (1 - Real.cos (t 1 - t 3)) +
      (1 - Real.cos (t 2 - t 3)))
```

## Lemma 3.1 and Lemma 8.1 (Eigen-angle bound)

If `Θ ∈ [0, π]` is an eigen-angle of the rotation `g`, then `tr (g|_V) ≤ d + 2d cos (Θ/2) + 2 cos Θ = tr (r_{Θ/2}|_V)`. If moreover `Θ < π` and equality holds, every eigen-angle of `g` is `0`, `±Θ/2` or `±Θ`. Hence `Δ(g) ≥ Δ_{Θ/2}`, and if `Δ(g) ≤ L ≤ Δ_{π/2}`, every eigen-angle `θ` of `g` has `|θ| ≤ 2φ_L`.

```lean
-- EigenAngle.lean
def IsEigenAngle (g : AutJ K) (Θ : ℝ) : Prop := ∃ x ∈ VJ K, ∃ y ∈ VJ K, (x ≠ 0 ∨ y ≠ 0) ∧
  g x = Real.cos Θ • x - Real.sin Θ • y ∧ g y = Real.sin Θ • x + Real.cos Θ • y

theorem isEigenAngle_torAut {t : Fin 4 → ℝ} {Θ : ℝ} : IsEigenAngle (torAut K t) Θ ↔
    (∃ N : ℤ, Θ = 2 * Real.pi * N) ∨
      ∃ w ∈ planes K, ∃ N : ℤ, ang w t = Θ + 2 * Real.pi * N ∨ ang w t = -Θ + 2 * Real.pi * N

theorem trace_le_of_eigenAngle {g : AutJ K} (hg : IsRot g) {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi)
    (he : IsEigenAngle g Θ) : LinearMap.trace ℝ (VJ K) (onV g) ≤
      K.d + 2 * K.d * Real.cos (Θ / 2) + 2 * Real.cos Θ

theorem eigenAngles_of_trace_eq {g : AutJ K} (hg : IsRot g) {Θ : ℝ} (hΘ : Θ ∈ Set.Ico 0 Real.pi)
    (he : IsEigenAngle g Θ) (htr : LinearMap.trace ℝ (VJ K) (onV g) =
      K.d + 2 * K.d * Real.cos (Θ / 2) + 2 * Real.cos Θ) {θ : ℝ} (hθ : IsEigenAngle g θ) :
    ∃ M : ℤ, ∃ ψ ∈ ({0, Θ / 2, -(Θ / 2), Θ, -Θ} : Set ℝ), θ = ψ + 2 * Real.pi * M

theorem Dref_le_defect {g : AutJ K} (hg : IsRot g) {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi)
    (h : IsEigenAngle g Θ) : Dref K.d (Θ / 2) ≤ defectJ g

theorem abs_eigenAngle_le {g : AutJ K} (hg : IsRot g) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2))
    (hd : defectJ g ≤ Dref K.d φ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi)
    (h : IsEigenAngle g θ) : |θ| ≤ 2 * φ
```

## Lemma 4.1 (Half-angle form)

Let `m ≥ 1` and let `ν` be a symmetric probability measure on the circle. (a) `Toep_{m+1}(ν)` commutes with the reversal, maps the two spaces `{c : c_{m-l} = ± c_l}` into themselves, and its least eigenvalue is the smaller of its least eigenvalues on the two. (b) The vectors with `c_{m-l} = (-1)^m c_l` correspond linearly and bijectively to the real polynomials `Q` of degree at most `m` with all terms of degree `≡ m (mod 2)`, so that `|P_c(e^{iθ})| = |Q(sin (θ/2))|` and `|c|² = ⟨Q(sin α)²⟩`; the least eigenvalue on this space is `λ_A(ν)`. (c) The vectors with `c_{m-l} = (-1)^{m+1} c_l` correspond likewise to the `Q` of degree at most `m - 1`, with the factor `cos (θ/2)`, and give `λ_B(ν)`. So `λ_min = min {λ_A, λ_B}`.

```lean
-- HalfAngleForm.lean
noncomputable def lamOn (M : Matrix (Fin n) (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ)) : ℝ :=
  sInf {μ | ∃ c ∈ W, c ≠ 0 ∧ M *ᵥ c = μ • c}

theorem lamOn_spec {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    {W : Submodule ℝ (Fin n → ℝ)} (hW : ∀ c ∈ W, M *ᵥ c ∈ W) (hne : ∃ c ∈ W, c ≠ 0) :
    (∃ c ∈ W, c ≠ 0 ∧ M *ᵥ c = lamOn M W • c) ∧
      ∀ d ∈ W, lamOn M W * (d ⬝ᵥ d) ≤ d ⬝ᵥ (M *ᵥ d)

def revSpace (m : ℕ) (ε : ℝ) : Submodule ℝ (Fin (m + 1) → ℝ) where
  carrier := {c | ∀ l, c l.rev = ε * c l}
  add_mem' {c d} hc hd l := by
    change c l.rev + d l.rev = ε * (c l + d l); rw [hc l, hd l]; ring
  zero_mem' l := by simp
  smul_mem' r c hc l := by
    change r * c l.rev = ε * (r * c l); rw [hc l]; ring

theorem toep_reversal (ν : Measure ℝ) (c : Fin (m + 1) → ℝ) :
    toep (m + 1) ν *ᵥ (fun l => c l.rev) = fun l => (toep (m + 1) ν *ᵥ c) l.rev

theorem toep_mem_revSpace (ν : Measure ℝ) {ε : ℝ} {c : Fin (m + 1) → ℝ}
    (hc : c ∈ revSpace m ε) : toep (m + 1) ν *ᵥ c ∈ revSpace m ε

theorem lamMin_eq_min (ν : Measure ℝ) (hm : 1 ≤ m) : lamMin (toep (m + 1) ν) =
    min (lamOn (toep (m + 1) ν) (revSpace m 1)) (lamOn (toep (m + 1) ν) (revSpace m (-1)))
```

```lean
-- HalfAngle.lean
def parityPoly (m : ℕ) : Submodule ℝ ℝ[X] where
  carrier := {Q | ∀ j, ¬(j ≤ m ∧ j % 2 = m % 2) → Q.coeff j = 0}
  add_mem' hp hq j hj := by rw [coeff_add, hp j hj, hq j hj, add_zero]
  zero_mem' j _ := coeff_zero j
  smul_mem' c p hp j hj := by rw [coeff_smul, hp j hj, smul_zero]
```

```lean
-- HalfAngleForm.lean
theorem half_angle_b (n : ℕ) :
    ∃ e : parityPoly (n + 1) ≃ₗ[ℝ] revSpace (n + 1) ((-1) ^ (n + 1)), ∀ Q : parityPoly (n + 1),
      (∀ θ, ‖trig (e Q : Fin (n + 1 + 1) → ℝ) θ‖ = |(Q : ℝ[X]).eval (Real.sin (θ / 2))|) ∧
      (e Q : Fin (n + 1 + 1) → ℝ) ⬝ᵥ (e Q : Fin (n + 1 + 1) → ℝ) =
        avg fun a => (Q : ℝ[X]).eval (Real.sin a) ^ 2

theorem half_angle_c (n : ℕ) :
    ∃ e : parityPoly n ≃ₗ[ℝ] revSpace (n + 1) ((-1) ^ n), ∀ Q : parityPoly n,
      (∀ θ, ‖trig (e Q : Fin (n + 1 + 1) → ℝ) θ‖ =
        |Real.cos (θ / 2) * (Q : ℝ[X]).eval (Real.sin (θ / 2))|) ∧
      (e Q : Fin (n + 1 + 1) → ℝ) ⬝ᵥ (e Q : Fin (n + 1 + 1) → ℝ) =
        avg fun a => Real.cos a ^ 2 * (Q : ℝ[X]).eval (Real.sin a) ^ 2

noncomputable def lamA (m : ℕ) (ν : Measure ℝ) : ℝ :=
  sInf {r | ∃ Q ∈ parityPoly m, Q ≠ 0 ∧ r = (∫ θ, Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν) /
    avg fun a => Q.eval (Real.sin a) ^ 2}

noncomputable def lamB (n : ℕ) (ν : Measure ℝ) : ℝ :=
  sInf {r | ∃ Q ∈ parityPoly n, Q ≠ 0 ∧
    r = (∫ θ, Real.cos (θ / 2) ^ 2 * Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν) /
      avg fun a => Real.cos a ^ 2 * Q.eval (Real.sin a) ^ 2}

theorem lamOn_A (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    lamOn (toep (n + 1 + 1) ν) (revSpace (n + 1) ((-1) ^ (n + 1))) = lamA (n + 1) ν ∧
    ∃ Q ∈ parityPoly (n + 1), Q ≠ 0 ∧ lamA (n + 1) ν =
      (∫ θ, Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν) / avg fun a => Q.eval (Real.sin a) ^ 2

theorem lamOn_B (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    lamOn (toep (n + 1 + 1) ν) (revSpace (n + 1) ((-1) ^ n)) = lamB n ν ∧
    ∃ Q ∈ parityPoly n, Q ≠ 0 ∧ lamB n ν =
      (∫ θ, Real.cos (θ / 2) ^ 2 * Q.eval (Real.sin (θ / 2)) ^ 2 ∂ν) /
        avg fun a => Real.cos a ^ 2 * Q.eval (Real.sin a) ^ 2

theorem half_angle_min (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    lamMin (toep (n + 1 + 1) ν) = min (lamA (n + 1) ν) (lamB n ν)
```

## Equation (4)

`B_k = 4 sin^{2m} φ_L / C(2m, m) · (1 + O(sin² φ_L))`.

```lean
-- HalfAngle.lean
theorem B_small (hm : 1 ≤ m) : ∃ C : ℝ, ∀ φ ∈ Set.Ioc 0 (Real.pi / 2), ∃ η : ℝ,
    |η| ≤ C * Real.sin φ ^ 2 ∧
      B m φ = 4 * Real.sin φ ^ (2 * m) / m.centralBinom * (1 + η)

theorem tendsto_B (hm : 1 ≤ m) :
    Tendsto (fun φ => B m φ / Real.sin φ ^ (2 * m)) (𝓝[>] 0) (𝓝 (4 / m.centralBinom))
```

## Definition 6.1

For a probability measure `μ` on `[-1, 1]`, `κ_m(μ) = min ∫ q² dμ` over the real monic polynomials of degree `m`. For a unit vector `u` of the torus, `μ_{u,p}` is the spectral measure with the angles replaced by the projections `⟨ω, u⟩`, and `E_m(K) = sup κ_m(μ_{u,p})`.

```lean
-- Extremal.lean
def OnUnit (μ : Measure ℝ) : Prop := μ (Set.Icc (-1) 1)ᶜ = 0

noncomputable def kappa (m : ℕ) (μ : Measure ℝ) : ℝ :=
  sInf {r | ∃ q : ℝ[X], q.Monic ∧ q.natDegree = m ∧ r = ∫ x, q.eval x ^ 2 ∂μ}

theorem exists_isMin_kappa [IsFiniteMeasure μ] (h : OnUnit μ) (m : ℕ) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = m ∧ kappa m μ = ∫ x, q.eval x ^ 2 ∂μ
```

```lean
-- Main.lean
noncomputable def EJ (K : Alg) (n : ℕ) : ℝ :=
  sSup {r | ∃ u ∈ torus K, ∃ p : H3 K, nsq u = 1 ∧ IsPrimIdem p ∧
    r = kappa n (nu (massV (xhat p)) u)}
```

## Example 6.2

For `u = ω₁₂` the projections are `1, 1/2, -1/2`, so `μ_{u,p} = (3/2 ∑ a_i² - 1/2) δ₀ + (3 a₁a₂/2)(δ₁ + δ_{-1}) + (3 a₃(a₁+a₂)/2)(δ_{1/2} + δ_{-1/2})`. And `κ_1(μ) = ∫ x² dμ` for symmetric `μ`.

```lean
-- Spectral.lean
noncomputable def om : Fin 4 → ℝ := ![0, 1 / 2, -1 / 2, 0]

lemma nsq_om : nsq om = 1
```

```lean
-- Dichotomy.lean
lemma ang_om : ang (0, 0) om = -1 / 2 ∧ ang (1, 0) om = -1 / 2 ∧ ang (2, 0) om = 1

lemma integral_nu_om (hm : IsMass .C m) (f : ℝ → ℝ) :
    ∫ x, f x ∂(nu m om) = (1 - ∑ w, m w) * f 0 + m (2, 0) / 2 * (f 1 + f (-1)) +
      (m (0, 0) + m (1, 0)) / 2 * (f (1 / 2) + f (-1 / 2))

theorem kappa_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : OnUnit μ) (hs : IsSymm μ) :
    kappa 1 μ = ∫ x, x ^ 2 ∂μ
```

```lean
-- Hexagon.lean
theorem nu_om_xhat_C {p : H3 .C} (hp : IsPrimIdem p) :
    nu (massV (xhat p)) om = ENNReal.ofReal
        (3 / 2 * (dg p.1 0 ^ 2 + dg p.1 1 ^ 2 + dg p.1 2 ^ 2) - 1 / 2) • Measure.dirac 0 +
      ENNReal.ofReal (3 * dg p.1 0 * dg p.1 1 / 2) •
          (Measure.dirac 1 + Measure.dirac (-1)) +
      ENNReal.ofReal (3 * dg p.1 2 * (dg p.1 0 + dg p.1 1) / 2) •
          (Measure.dirac (1 / 2) + Measure.dirac (-1 / 2))
```

## Before Lemma 6.3, the orthogonal polynomials

If `μ` has at least `m + 1` support points, it has monic orthogonal polynomials `π_0, …, π_m`, and `π_j` has `j` simple zeros inside the smallest interval that contains the support. Next, `κ_j(μ) = ∫ π_j² dμ`. If `μ` is symmetric, `π_j` has the parity of `j`. In Lean `hS` says that no set of at most `m` points carries `μ`, and `(a, b)` is any interval with `μ (ℝ \ [a, b]) = 0`.

```lean
-- Zeros.lean
structure IsOrthPoly (μ : Measure ℝ) (j : ℕ) (q : ℝ[X]) : Prop where
  monic : q.Monic
  natDegree : q.natDegree = j
  orth : ∀ p : ℝ[X], p.degree < j → ∫ x, q.eval x * p.eval x ∂μ = 0

theorem existsUnique_isOrthPoly [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) : ∃! q, IsOrthPoly μ j q

theorem IsOrthPoly.kappa_eq [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) {q : ℝ[X]}
    (hq : IsOrthPoly μ j q) : kappa j μ = ∫ x, q.eval x ^ 2 ∂μ

theorem IsOrthPoly.zeros [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) {q : ℝ[X]}
    (hq : IsOrthPoly μ j q) : ∃ Z : Finset ℝ, #Z = j ∧ q = ∏ z ∈ Z, (X - C z) ∧
      ∀ a b, μ (Set.Icc a b)ᶜ = 0 → ∀ z ∈ Z, z ∈ Set.Ioo a b

theorem IsOrthPoly.parity [IsFiniteMeasure μ] (h : OnUnit μ) (hsym : IsSymm μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) {q : ℝ[X]}
    (hq : IsOrthPoly μ j q) (x : ℝ) : q.eval (-x) = (-1) ^ j * q.eval x
```

## Equation (5) (Heine's formula)

`κ_m(μ) = D_m(μ) / D_{m-1}(μ)` for the Hankel determinants `D_j(μ) = det (∫ x^{l+l'} dμ)`, `0 ≤ l, l' ≤ j`, if `μ` has at least `m` support points, and `D_j(μ) = 1/(j+1)! ∫ ∏_{l<l'} (x_l - x_{l'})² dμ(x_0) ⋯ dμ(x_j)`. If `μ` has at most `m` support points, `κ_m(μ) = 0`. In Lean `hankel μ (j + 1)` is `D_j(μ)`.

```lean
-- Hankel.lean
noncomputable def hankel (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (Matrix.of fun l l' : Fin n => ∫ x, x ^ ((l : ℕ) + l') ∂μ).det

lemma orthogonal_of_min [IsFiniteMeasure μ] (h : OnUnit μ) {q : ℝ[X]} (hq : q.Monic)
    (hm : q.natDegree = m) (hk : kappa m μ = ∫ x, q.eval x ^ 2 ∂μ) {p : ℝ[X]}
    (hp : p.degree < q.degree) : ∫ x, q.eval x * p.eval x ∂μ = 0

theorem hankel_succ [IsFiniteMeasure μ] (h : OnUnit μ) (m : ℕ) :
    hankel μ (m + 1) = kappa m μ * hankel μ m

theorem hankel_pos [IsFiniteMeasure μ] (h : OnUnit μ) :
    ∀ m : ℕ, (∀ S : Finset ℝ, #S < m → μ (S : Set ℝ)ᶜ ≠ 0) → 0 < hankel μ m

theorem kappa_eq_hankel_div [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S < m → μ (S : Set ℝ)ᶜ ≠ 0) :
    kappa m μ = hankel μ (m + 1) / hankel μ m

theorem heine [IsFiniteMeasure μ] (h : OnUnit μ) (n : ℕ) : hankel μ n =
    1 / (n.factorial : ℝ) * ∫ x : Fin n → ℝ, ∏ l, ∏ l' ∈ Ioi l, (x l - x l') ^ 2
      ∂(Measure.pi fun _ => μ)
```

```lean
-- Extremal.lean
lemma kappa_eq_zero_of_finset (S : Finset ℝ) (hS : μ (S : Set ℝ)ᶜ = 0) (hm : #S ≤ m) :
    kappa m μ = 0
```

## Lemma 6.3 (Narrow measures)

For every `m` there are `s₀ > 0` and `C` such that for every symmetric probability measure `μ` on `[-1, 1]` and every `0 < s ≤ s₀` the image `ν_s` of `μ` under `x ↦ s x` satisfies `λ_min Toep_{m+1}(ν_s) = s^{2m} / C(2m, m) · κ_m(μ) (1 + η)` with `|η| ≤ C s²`.

```lean
-- Narrow.lean
theorem narrow (m : ℕ) : ∃ s₀ > 0, ∃ C : ℝ, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    OnUnit μ → IsSymm μ → ∀ s, 0 < s → s ≤ s₀ → ∃ η : ℝ, |η| ≤ C * s ^ 2 ∧
      lamMin (toep (m + 1) (μ.map fun x => s * x)) =
        s ^ (2 * m) / m.centralBinom * kappa m μ * (1 + η)
```

## Lemma 6.4 and Lemma 8.2 (Isotropy)

`∑_ω ⟨ω, u⟩² = (d+4)/2 · |u|²` over the `3d` nonzero weights (`3` for `K = ℂ` and a unit vector). Hence `Δ(exp(su)) = (d+4)/(4n) · s² + R` with `|R| ≤ (d+4)/(48n) · s⁴` (`(3/16) s² + R`, `|R| ≤ s⁴/64` for `ℂ`).

```lean
-- Weights.lean
def roots (K : Alg) : Finset (Fin 4 → ℤ) :=
  (planes K).image wt ∪ (planes K).image fun w => -wt w

theorem isotropy {u : Fin 4 → ℝ} (hu : u ∈ torus K) :
    ∑ v ∈ roots K, dotR v u ^ 2 = (K.d + 4) / 2 * nsq u

theorem defT_smul {u : Fin 4 → ℝ} (hu : u ∈ torus K) (h1 : nsq u = 1) (s : ℝ) :
    |defT K (s • u) - (K.d + 4) / (4 * K.n) * s ^ 2| ≤ (K.d + 4) / (48 * K.n) * s ^ 4
```

## Lemma 6.5 and Lemma 8.3 (Short torus parameter)

If `n Δ(g) < 16/9` (`Δ(g) < 2/9` for `ℂ`), then `g = exp(t)` after conjugation, for some `t` with `|t|² ≤ (π² n / (d+4)) Δ(g)` (`(4π²/3) Δ(g)` for `ℂ`).

```lean
-- EigenAngle.lean
theorem exists_short_torus {g : AutJ K} (hg : IsRot g) (hd : K.n * defectJ g < 16 / 9) :
    ∃ h : AutJ K, ∃ t ∈ torus K, g = h * torAut K t * h⁻¹ ∧
      nsq t ≤ Real.pi ^ 2 * K.n / (K.d + 4) * defectJ g
```

## Proposition 6.6 and Proposition 8.4 (Small-defect limit)

For every `K` and every `k ≥ 2`, `m = k - 1`: `Λ_k(L) = (4nL/(d+4))^m (E_m(K) + O(L)) / C(2m, m)` as `L → 0`, and `lim_{L→0} Λ_k(L) / B_k(L) = 4^{m-1} E_m(K)`.

```lean
-- Main.lean
theorem small_defect_asymp (K : Alg) (hn : 1 ≤ n) : ∃ C : ℝ, ∃ L₀ > 0, ∀ L, 0 < L → L < L₀ →
    ∃ R, |R| ≤ C * L ∧
      LamJ K (n + 1) L = (4 * K.n * L / (K.d + 4)) ^ n * (EJ K n + R) / n.centralBinom

theorem small_defect_ratio (K : Alg) (hn : 1 ≤ n) :
    Tendsto (fun L => LamJ K (n + 1) L / B n (phiL K.d L)) (𝓝[>] 0)
      (𝓝 (4 ^ (n - 1) * EJ K n))
```

## Lemma 7.1 (Chebyshev extremal measures)

For every probability measure `μ` on `[-1, 1]`, `κ_m(μ) ≤ 4^{1-m}`. If equality holds, the support of `μ` is exactly `X_m = {cos (jπ/m) : 0 ≤ j ≤ m}`.

```lean
-- Extremal.lean
theorem kappa_le_four_zpow [IsProbabilityMeasure μ] (h : OnUnit μ) (hm : 1 ≤ m) :
    kappa m μ ≤ 4 ^ (1 - (m : ℤ))

noncomputable def chebPts (m : ℕ) : Finset ℝ :=
  (range (m + 1)).image fun j : ℕ => Real.cos (j * Real.pi / m)

theorem support_of_kappa_eq [IsProbabilityMeasure μ] (h : OnUnit μ) (hm : 1 ≤ m)
    (he : kappa m μ = 4 ^ (1 - (m : ℤ))) :
    μ.support = {x | ∃ j ≤ m, x = Real.cos (j * Real.pi / m)}
```

## Lemma 7.2 (Chebyshev–Lobatto measures)

`χ_2 = (1/4) δ_{-1} + (1/2) δ₀ + (1/4) δ₁` and `χ_3 = (1/6)(δ_{-1} + δ₁) + (1/3)(δ_{-1/2} + δ_{1/2})` have `κ_2(χ_2) = 1/4` and `κ_3(χ_3) = 1/16`.

```lean
-- Dichotomy.lean
noncomputable def chi2 : Measure ℝ :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (-1) + ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 4) • Measure.dirac 1

noncomputable def chi3 : Measure ℝ :=
  ENNReal.ofReal (1 / 6) • (Measure.dirac (-1) + Measure.dirac 1) +
    ENNReal.ofReal (1 / 3) • (Measure.dirac (-1 / 2) + Measure.dirac (1 / 2))

theorem kappa_chi2 : kappa 2 chi2 = 1 / 4

theorem kappa_chi3 : kappa 3 chi3 = 1 / 16
```

## Lemma 7.3 (Attainment)

`(u, p) ↦ κ_m(μ_{u,p})` attains its supremum.

```lean
-- Main.lean
theorem EJ_attained (K : Alg) (n : ℕ) : ∃ u ∈ torus K, nsq u = 1 ∧ ∃ p : H3 K, IsPrimIdem p ∧
    EJ K n = kappa n (nu (massV (xhat p)) u)
```

## Lemma 7.4 and Proposition 8.6 (Two points)

`E_1(K) = 3/4` for `K = ℂ, ℍ, 𝕆`.

```lean
-- Main.lean
theorem EJ_one (K : Alg) : EJ K 1 = 3 / 4
```

## Proposition 7.5 (Dichotomy)

`E_m(K) ≤ 4^{1-m}` for every `m ≥ 1`, with equality exactly for `m = 2` and `m = 3`; and `E_1(K) = 3/4`.

```lean
-- Main.lean
theorem dichotomy (K : Alg) :
    (∀ n : ℕ, 1 ≤ n → EJ K n ≤ 4 ^ (1 - (n : ℤ))) ∧
      (∀ n : ℕ, 1 ≤ n → (EJ K n = 4 ^ (1 - (n : ℤ)) ↔ n = 2 ∨ n = 3)) ∧ EJ K 1 = 3 / 4
```

## Lemma 8.5 (Constructions)

Let `i` be an imaginary unit of `K`. For `0 ≤ w ≤ 3/4` let `p_w` be the matrix with the block `[[1/2, z], [z̄, 1/2]]`, `z = √(w/3) + i √(1/4 - w/3)`, and let `p_⋆` be `1/3` times the matrix of ones. Both are primitive idempotents. Under `r_φ`, `p_w` has `ν = (1-w) δ₀ + (w/2)(δ_{2φ} + δ_{-2φ})` and `p_⋆` has `ν = (1/3)(δ_φ + δ_{-φ}) + (1/6)(δ_{2φ} + δ_{-2φ})`. In Lean: for every `k` the Gram matrix of the first `k` points is the Toeplitz matrix of this measure.

```lean
-- Constructions.lean
noncomputable def zW (w : ℝ) (i : Oct) : Oct := √(w / 3) • 1 + √(1 / 4 - w / 3) • i

noncomputable def matW (w : ℝ) (i : Oct) : M3O :=
  !![ofR (1 / 2), zW w i, 0; star (zW w i), ofR (1 / 2), 0; 0, 0, 0]

noncomputable def pW (K : Alg) (w : ℝ) (i : Oct) (hi : i ∈ K.sub) : H3 K :=
  ⟨matW w i, by
    rw [matW_lit]
    refine lit_mem fun k => ?_
    fin_cases k
    · exact K.sub.zero_mem
    · exact K.sub.zero_mem
    · exact K.sub.add_mem (K.sub.smul_mem _ K.one_mem) (K.sub.smul_mem _ hi)⟩

noncomputable def pStar (K : Alg) : H3 K :=
  ⟨realM !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3], by
    have h : realM !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3] =
        lit (fun _ => 1 / 3) fun _ => ofR (1 / 3) := by
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp [realM, lit, star_ofR]
    rw [h]; exact lit_mem fun _ => ofR_mem K _⟩

theorem constructions_idem (K : Alg) : (∀ {w : ℝ}, w ∈ Set.Icc (0 : ℝ) (3 / 4) → ∀ {i : Oct}
    (hi : i ∈ K.sub), i.re = 0 → normSq i = 1 → IsPrimIdem (pW K w i hi)) ∧
    IsPrimIdem (pStar K)

theorem constructions_pair {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (3 / 4)) {i : Oct} (hi : i ∈ K.sub)
    (h0 : i.re = 0) (h1 : normSq i = 1) (φ : ℝ) (k : ℕ) :
    gramJ k (refRot K φ) (xhat (pW K w i hi)) =
      toep k (ENNReal.ofReal (1 - w) • Measure.dirac 0 + ENNReal.ofReal (w / 2) •
        (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ)))) ∧
    ∀ a b : Fin k, gramJ k (refRot K φ) (xhat (pW K w i hi)) a b =
      1 - w + w * Real.cos (((a : ℝ) - b) * (2 * φ))

theorem constructions_star (K : Alg) (φ : ℝ) (k : ℕ) :
    gramJ k (refRot K φ) (xhat (pStar K)) =
      toep k (ENNReal.ofReal (1 / 3) • (Measure.dirac φ + Measure.dirac (-φ)) +
        ENNReal.ofReal (1 / 6) • (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ)))) ∧
    ∀ a b : Fin k, gramJ k (refRot K φ) (xhat (pStar K)) a b =
      2 / 3 * Real.cos (((a : ℝ) - b) * φ) + 1 / 3 * Real.cos (((a : ℝ) - b) * (2 * φ))
```

```lean
-- ThreePoints.lean
def massPair (w : ℝ) : Pl → ℝ := fun v => if v = (2, 0) then w else 0

noncomputable def massStar : Pl → ℝ := fun v => if v.2 = 0 then 1 / 3 else 0
```

## Proposition 9.1 (Four or more points at a positive defect)

For every `K`, every `k ≥ 4` and every `0 < L ≤ Δ_{π/2}`, `Λ_k(L) < B_k(L)`.

```lean
-- Main.lean
theorem four_plus (K : Alg) (hn : 3 ≤ n) {φ : ℝ} (hφ : φ ∈ Set.Ioc 0 (Real.pi / 2)) :
    LamJ K (n + 1) (Dref K.d φ) < B n φ
```

## Proposition 9.2 (Monotonicity in `K`)

`E_m(ℂ) ≤ E_m(ℍ) ≤ E_m(𝕆)` for every `m ≥ 1`.

```lean
-- Main.lean
theorem EJ_mono (n : ℕ) : EJ .C n ≤ EJ .H n ∧ EJ .H n ≤ EJ .O n
```

## Proposition 9.3 (Long orbits)

The spectral measure has at most `3d + 1` atoms, so `E_m(K) = 0` for `m ≥ 3d + 1`: the share is `0` for `k ≥ 3d + 2 = n` points.

```lean
-- Hexagon.lean
theorem atoms_nu (hm : IsMass K m) (u : Fin 4 → ℝ) :
    (∃ F : Finset ℝ, #F ≤ 3 * K.d + 1 ∧ nu m u (F : Set ℝ)ᶜ = 0) ∧
      {x | nu m u {x} ≠ 0}.Finite ∧ {x | nu m u {x} ≠ 0}.ncard ≤ 3 * K.d + 1
```

```lean
-- Main.lean
theorem long_orbits (K : Alg) (hn : 3 * K.d + 1 ≤ n) : EJ K n = 0

theorem long_orbits_share (K : Alg) (hk : K.n ≤ k) :
    Tendsto (fun L => LamJ K k L / B (k - 1) (phiL K.d L)) (𝓝[>] 0) (𝓝 0)
```

## Proposition 9.4 (Four orthonormal points)

If `x̂, g x̂, g² x̂, g³ x̂` are orthonormal, for any unit vector `x̂` of `V`, then `g` has an eigen-angle of absolute value at least `3π/4`, and `Δ(g) ≥ Δ_{3π/8}`, which is `0.73543`, `0.59662` and `0.51120` for `ℂ`, `ℍ`, `𝕆`.

```lean
-- EigenAngle.lean
theorem four_orthonormal_points {g : AutJ K} (hg : IsRot g) {x : H3 K} (hx : IsUnitV x)
    (h : gramJ 4 g x = 1) :
    (∃ θ ∈ Set.Icc (-Real.pi) Real.pi, IsEigenAngle g θ ∧ 3 * Real.pi / 4 ≤ |θ|) ∧
      Dref K.d (3 * Real.pi / 8) ≤ defectJ g
```

```lean
-- Consequences.lean
theorem Dref_three_pi_div_eight_values :
    |Dref 2 (3 * Real.pi / 8) - 0.73543| < 0.000005 ∧
      |Dref 4 (3 * Real.pi / 8) - 0.59662| < 0.000005 ∧
      |Dref 8 (3 * Real.pi / 8) - 0.51120| < 0.000005
```

## Proposition 10.1 (Six points on `H₃(ℂ)`)

`E_5(ℂ) = 27/12500`, attained at a direction with `cos 6ψ = 1/125`. So the share of the Chebyshev bound that six points reach on `H₃(ℂ)` is `4⁴ E_5(ℂ) = 1728/3125 = 0.55296`.

```lean
-- SixPointsValue.lean
noncomputable def dirC (ψ : ℝ) : Fin 4 → ℝ :=
  ![0, (Real.cos ψ - Real.cos (ψ + 2 * Real.pi / 3)) / 3,
    (Real.cos (ψ - 2 * Real.pi / 3) - Real.cos ψ) / 3,
    (Real.cos (ψ + 2 * Real.pi / 3) - Real.cos (ψ - 2 * Real.pi / 3)) / 3]

lemma dirC_spec (ψ : ℝ) : dirC ψ ∈ torus .C ∧ nsq (dirC ψ) = 1 ∧
    ang (0, 0) (dirC ψ) = Real.cos (ψ - 2 * Real.pi / 3) ∧
    ang (1, 0) (dirC ψ) = Real.cos (ψ + 2 * Real.pi / 3) ∧ ang (2, 0) (dirC ψ) = Real.cos ψ

theorem E_five : EJ .C 5 = 27 / 12500

theorem E_five_attained {ψ : ℝ} (hψ : Real.cos (6 * ψ) = 1 / 125) :
    dirC ψ ∈ torus .C ∧ nsq (dirC ψ) = 1 ∧ ang (2, 0) (dirC ψ) = Real.cos ψ ∧
    ∃ p : H3 .C, IsPrimIdem p ∧ EJ .C 5 = kappa 5 (nu (massV (xhat p)) (dirC ψ))

theorem share_six : Tendsto (fun L => LamJ .C 6 L / B 5 (phiL 2 L)) (𝓝[>] 0)
    (𝓝 (1728 / 3125)) ∧ (1728 / 3125 : ℝ) = 0.55296
```

## Proposition 10.2 (Two points at every defect)

For every `K` and every `L ≤ Δ_{π/2}`, `Λ_2(L) = min {1, (3/2) sin² φ_L} = min {1, (3/4) B_2(L)}`. The minimum is `(3/2) sin² φ_L` exactly when `L ≤ L_2 := (2d (1 - 1/√3) + 8/3)/n`, the least defect at which two points can be orthonormal: `L_2 = (5 - √3)/6`, `(16 - 4√3)/21`, `(28 - 8√3)/39` for `ℂ`, `ℍ`, `𝕆`.

```lean
-- EveryDefect.lean
theorem two_points (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamJ K 2 (Dref K.d φ) = min 1 (3 / 2 * Real.sin φ ^ 2)

theorem le_two_points (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    min 1 (3 / 2 * Real.sin φ ^ 2) ≤ LamJ K 2 (Dref K.d φ)

theorem two_points_B (φ : ℝ) :
    min 1 (3 / 2 * Real.sin φ ^ 2) = min 1 (3 / 4 * B 1 φ)

noncomputable def Ltwo (d : ℕ) : ℝ := (2 * d * (1 - 1 / √3) + 8 / 3) / (3 * d + 2)

theorem two_points_min_iff (d : ℕ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    min 1 (3 / 2 * Real.sin φ ^ 2) = 3 / 2 * Real.sin φ ^ 2 ↔ Dref d φ ≤ Ltwo d

theorem least_defect_two (K : Alg) : IsLeast {L | ∃ g : AutJ K, ∃ p : H3 K, IsRot g ∧
    IsPrimIdem p ∧ defectJ g = L ∧ gramJ 2 g (xhat p) = 1} (Ltwo K.d)

theorem Ltwo_values : Ltwo 2 = (5 - √3) / 6 ∧ Ltwo 4 = (16 - 4 * √3) / 21 ∧
    Ltwo 8 = (28 - 8 * √3) / 39 ∧ |Ltwo 2 - 0.5447| < 0.00005 ∧ |Ltwo 4 - 0.4320| < 0.00005 ∧
    |Ltwo 8 - 0.3627| < 0.00005
```

## Lemma 10.3 (Trace at a fixed overlap)

Let `g` be a rotation and `p` a primitive idempotent, `c = ⟨p, gp⟩^{1/2}`. Then `0 ≤ c ≤ 1`, and with `φ = arccos c`, `tr (g|_V) ≤ d - 2 + 2dc + 4c² = tr (r_φ|_V)`, so that `Δ(g) ≥ Δ_φ`.

```lean
-- EveryDefect.lean
theorem trace_at_overlap {g : AutJ K} (hg : IsRot g) {p : H3 K} (hp : IsPrimIdem p) :
    0 ≤ ip p.1 (g p).1 ∧ √(ip p.1 (g p).1) ≤ 1 ∧
      LinearMap.trace ℝ (VJ K) (onV g) ≤
        K.d - 2 + 2 * K.d * √(ip p.1 (g p).1) + 4 * √(ip p.1 (g p).1) ^ 2

theorem defect_at_overlap {g : AutJ K} (hg : IsRot g) {p : H3 K} (hp : IsPrimIdem p)
    {c φ : ℝ} (hc : c = √(ip p.1 (g p).1)) (hφ : φ = Real.arccos c) :
    LinearMap.trace ℝ (VJ K) (onV g) ≤ K.d - 2 + 2 * K.d * c + 4 * c ^ 2 ∧
      K.d - 2 + 2 * K.d * c + 4 * c ^ 2 = LinearMap.trace ℝ (VJ K) (onV (refRot K φ)) ∧
      Dref K.d φ ≤ defectJ g
```

```lean
-- OctonionTrace.lean
theorem trace_at_overlap_O (g : AutJ .O) {p : H3 .O} (hp : IsPrimIdem p) :
    0 ≤ ip p.1 (g p).1 ∧ √(ip p.1 (g p).1) ≤ 1 ∧
      LinearMap.trace ℝ (VJ .O) (onV g) ≤
        Alg.O.d - 2 + 2 * Alg.O.d * √(ip p.1 (g p).1) + 4 * √(ip p.1 (g p).1) ^ 2
```

## Steps of the proof of Lemma 10.3 for `𝕆`

The automorphisms of `H₃(𝕆)` are transitive on the primitive idempotents, and an automorphism that fixes `E₁₁` moves `gp` to `r_φ E₁₁`. The block on the entry `(1,2)` is `b Q` with `0 ≤ b ≤ 1` and `Q` a rotation of `ℝ⁸`, and `tr (I - Q) ≥ 2 (1 - ⟨y, Qy⟩)` for a rotation `Q` and a unit vector `y`.

```lean
-- Stabilizer.lean
lemma exists_move {p : H3 .O} (hp : IsPrimIdem p) : ∃ h : AutJ .O, h p = unitD .O 0

lemma exists_stab {q : H3 .O} (hq : IsPrimIdem q) {φ : ℝ}
    (hφ : φ = Real.arccos √(dg q.1 0)) :
    ∃ k : AutJ .O, k (unitD .O 0) = unitD .O 0 ∧ k q = refRot .O φ (unitD .O 0)
```

```lean
-- Triality.lean
def Tri : Subgroup (Oct ≃ₗ[ℝ] Oct) where
  carrier := {A | ∃ B C : Oct ≃ₗ[ℝ] Oct, ∀ x y, A x * B y = C (x * y)}
  one_mem' := ⟨1, 1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro A A' ⟨B, C, h⟩ ⟨B', C', h'⟩
    refine ⟨B * B', C * C', fun x y => ?_⟩
    change A (A' x) * B (B' y) = C (C' (x * y))
    rw [h, h']
  inv_mem' := by
    rintro A ⟨B, C, h⟩
    refine ⟨B⁻¹, C⁻¹, fun x y => ?_⟩
    change A.symm x * B.symm y = C.symm (x * y)
    rw [LinearEquiv.eq_symm_apply, ← h, A.apply_symm_apply, B.apply_symm_apply]

lemma det_tri {A : Oct ≃ₗ[ℝ] Oct} (hT : A ∈ Tri) (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    LinearMap.det (isoE A hA).toLinearMap = 1

theorem trace_tri_le {A : Oct ≃ₗ[ℝ] Oct} (hT : A ∈ Tri)
    (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    LinearMap.trace ℝ Oct (A : Oct →ₗ[ℝ] Oct) ≤ 6 + 2 * (A 1).re
```

```lean
-- TraceRotation.lean
-- assumes [FiniteDimensional ℝ E]
theorem trace_rotation_le (A : E ≃ₗᵢ[ℝ] E) (hdet : LinearMap.det A.toLinearMap = 1) {y : E}
    (hy : ‖y‖ = 1) :
    2 * (1 - inner ℝ y (A y)) ≤ finrank ℝ E - LinearMap.trace ℝ E A.toLinearMap
```

```lean
-- OctonionTrace.lean
lemma exists_block {k : AutJ .O} (hk : k (unitD .O 0) = unitD .O 0) :
    ∃ (b : ℝ) (A : Oct ≃ₗ[ℝ] Oct), 0 ≤ b ∧ b ≤ 1 ∧ dg (k (unitD .O 1)).1 1 = b ^ 2 ∧ A ∈ Tri ∧
      (∀ x, Oct.normSq (A x) = Oct.normSq x) ∧ ∀ a, en (k (X 2 a)) 2 = b • A a

lemma trace_block_le {k : AutJ .O} (hk : k (unitD .O 0) = unitD .O 0) {φ : ℝ}
    (hc : 0 ≤ Real.cos φ) : LinearMap.trace ℝ (VJ .O) (onV (refRot .O φ * k)) ≤
      6 + 16 * Real.cos φ + 4 * Real.cos φ ^ 2
```

## Proposition 11.1 (An arbitrary unit vector)

With an arbitrary unit vector `x` of `V` in place of `x̂`, and `Λ'_k`, `E'_m(K)` defined as before, Theorem 1.3 and Proposition 8.4 hold, and `4^{m-1} E'_m(K)` is `1` for `m = 1, 2, 3` and less than `1` for `m ≥ 4`. For two points `Λ'_2(L) = min {1, B_2(L)}`.

```lean
-- Main.lean
noncomputable def LamV (K : Alg) (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ g : AutJ K, ∃ x : H3 K, IsRot g ∧ IsUnitV x ∧ defectJ g ≤ L ∧ l = lamJ k g x}

noncomputable def EV (K : Alg) (n : ℕ) : ℝ :=
  sSup {r | ∃ u ∈ torus K, ∃ x : H3 K, nsq u = 1 ∧ IsUnitV x ∧ r = kappa n (nu (massV x) u)}

theorem chebyshev_boundV (K : Alg) (hn : 1 ≤ n) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamV K (n + 1) (Dref K.d φ) ≤ B n φ

theorem small_defectV (K : Alg) (hn : 1 ≤ n) :
    (∃ C : ℝ, ∃ L₀ > 0, ∀ L, 0 < L → L < L₀ → ∃ R, |R| ≤ C * L ∧
      LamV K (n + 1) L = (4 * K.n * L / (K.d + 4)) ^ n * (EV K n + R) / n.centralBinom) ∧
    Tendsto (fun L => LamV K (n + 1) L / B n (phiL K.d L)) (𝓝[>] 0)
      (𝓝 (4 ^ (n - 1) * EV K n))

theorem EV_share (K : Alg) : (∀ n : ℕ, n = 1 ∨ n = 2 ∨ n = 3 → 4 ^ (n - 1) * EV K n = 1) ∧
    ∀ n : ℕ, 4 ≤ n → 4 ^ (n - 1) * EV K n < 1

theorem two_pointsV (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamV K 2 (Dref K.d φ) = min 1 (B 1 φ)
```

```lean
-- IdentityComponent.lean
theorem LamV_identityComponent (K : Alg) (k : ℕ) (L : ℝ) : LamV K k L =
    sSup {l | ∃ g : AutJ K, ∃ x : H3 K, InIdentityComponent g ∧ IsUnitV x ∧ defectJ g ≤ L ∧
      l = lamJ k g x}
```

## Proposition 11.3 (The real case)

On `H₃(ℝ)` (`d = 1`, `n = 5`, `G = SO(3)`) every rotation is conjugate to some `r_φ`, `0 ≤ φ ≤ π`, whose eigen-angles on `V` are `0, ±φ, ±2φ`, and `Δ(r_φ) < 4/5` only for `φ < π/3`; so Theorem 1.3 holds for `L < 4/5 = Δ_{π/3}`. A real idempotent `p = v vᵀ` with `a₃ = v₃²` has under `r_φ` the measure `ν = (1/4)(1-3a₃)² δ₀ + (3a₃(1-a₃)/2)(δ_φ + δ_{-φ}) + (3/8)(1-a₃)² (δ_{2φ} + δ_{-2φ})`. Consequently `Λ_3(L) < B_3(L)` for `0 < L < 4/5`, `lim Λ_3/B_3 = 3/4`, and `lim Λ_4/B_4 = 1`.

```lean
-- RealCase.lean
abbrev SO3 : Submonoid (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.specialOrthogonalGroup (Fin 3) ℝ

def SymV : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {x | x.transpose = x ∧ x.trace = 0}
  add_mem' {x y} hx hy := by
    refine ⟨by rw [transpose_add, hx.1, hy.1], ?_⟩
    rw [trace_add, hx.2, hy.2, add_zero]
  zero_mem' := by simp
  smul_mem' r x hx := by
    refine ⟨by rw [transpose_smul, hx.1], ?_⟩
    rw [trace_smul, hx.2, smul_zero]

theorem finrank_SymV : Module.finrank ℝ SymV = 5

def actR (A : SO3) : SymV →ₗ[ℝ] SymV where
  toFun x := ⟨A.1 * x.1 * A.1.transpose, by
    constructor
    · rw [transpose_mul, transpose_mul, transpose_transpose, x.2.1, Matrix.mul_assoc]
    · rw [trace_mul_comm, ← Matrix.mul_assoc, SO3.tr_mul, Matrix.one_mul]; exact x.2.2⟩
  map_add' x y := Subtype.ext (by
    change A.1 * (x.1 + y.1) * _ = _; rw [Matrix.mul_add, Matrix.add_mul]; rfl)
  map_smul' r x := Subtype.ext (by
    change A.1 * (r • x.1) * _ = _; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl)

noncomputable def defR (A : SO3) : ℝ := 1 - LinearMap.trace ℝ SymV (actR A) / 5

noncomputable def RSO (φ : ℝ) : SO3 := ⟨Rmat φ, mem_specialOrthogonalGroup_iff.2
  ⟨(Rorth φ).2, by
    rw [det_fin_three]; simp [Rmat]
    linear_combination Real.cos_sq_add_sin_sq φ⟩⟩

theorem trace_RSO (φ : ℝ) :
    LinearMap.trace ℝ SymV (actR (RSO φ)) = 1 + 2 * Real.cos φ + 2 * Real.cos (2 * φ) ∧
      defR (RSO φ) = Dref 1 φ

theorem RSO_turns (φ : ℝ) :
    (Rmat φ * !![1, 0, 0; 0, 1, 0; 0, 0, -2] * (Rmat φ).transpose = !![1, 0, 0; 0, 1, 0; 0, 0, -2] ∧
    ∀ a b : ℝ,
      Rmat φ * !![0, 0, a; 0, 0, b; a, b, 0] * (Rmat φ).transpose =
        !![0, 0, Real.cos φ * a - Real.sin φ * b; 0, 0, Real.sin φ * a + Real.cos φ * b;
          Real.cos φ * a - Real.sin φ * b, Real.sin φ * a + Real.cos φ * b, 0] ∧
      Rmat φ * !![a, b, 0; b, -a, 0; 0, 0, 0] * (Rmat φ).transpose =
        !![Real.cos (2 * φ) * a - Real.sin (2 * φ) * b,
            Real.sin (2 * φ) * a + Real.cos (2 * φ) * b, 0;
          Real.sin (2 * φ) * a + Real.cos (2 * φ) * b,
            -(Real.cos (2 * φ) * a - Real.sin (2 * φ) * b), 0; 0, 0, 0]) ∧
    LinearIndependent ℝ (![!![1, 0, 0; 0, 1, 0; 0, 0, -2], !![0, 0, 1; 0, 0, 0; 1, 0, 0],
      !![0, 0, 0; 0, 0, 1; 0, 1, 0], !![1, 0, 0; 0, -1, 0; 0, 0, 0],
      !![0, 1, 0; 1, 0, 0; 0, 0, 0]] : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ)

theorem exists_conj_RSO (A : SO3) :
    ∃ B : SO3, ∃ φ ∈ Set.Icc 0 Real.pi, A = B * RSO φ * SO3.tr B
```

```lean
-- RealMeasure.lean
theorem Dref_one_lt_iff (hφ : φ ∈ Set.Icc 0 Real.pi) :
    (Dref 1 φ < 4 / 5 ↔ φ < Real.pi / 3) ∧ Dref 1 (Real.pi / 3) = 4 / 5

noncomputable def massR (a : ℝ) : Pl → ℝ := massC ![(1 - a) / 2, (1 - a) / 2, a]

theorem nu_massR (ha : a ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) : nu (massR a) (tref φ) =
    ENNReal.ofReal (1 / 4 * (1 - 3 * a) ^ 2) • Measure.dirac 0 +
      ENNReal.ofReal (3 * a * (1 - a) / 2) • (Measure.dirac φ + Measure.dirac (-φ)) +
      ENNReal.ofReal (3 / 8 * (1 - a) ^ 2) •
        (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ)))
```

```lean
-- RealPoints.lean
def IsPrimIdemR (p : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  p.transpose = p ∧ p * p = p ∧ p.trace = 1

noncomputable def xhatR (p : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  √(3 / 2) • (p - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

noncomputable def gramR (k : ℕ) (A : SO3) (x : SymV) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (((actR A ^ (i : ℕ)) x).1 * ((actR A ^ (j : ℕ)) x).1).trace

noncomputable def LamR (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ A : SO3, ∃ x : SymV, ∃ p, IsPrimIdemR p ∧ x.1 = xhatR p ∧ defR A ≤ L ∧
    l = lamMin (gramR k A x)}

theorem isPrimIdemR_iff (p : Matrix (Fin 3) (Fin 3) ℝ) :
    IsPrimIdemR p ↔ ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ p = vecMulVec v v

theorem xhatR_mem {p : Matrix (Fin 3) (Fin 3) ℝ} (hp : IsPrimIdemR p) :
    xhatR p ∈ SymV ∧ (xhatR p * xhatR p).trace = 1

theorem gramR_eq (B : SO3) (φ : ℝ) {x : SymV} {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hx : x.1 = xhatR (vecMulVec v v)) :
    ((SO3.tr B).1 *ᵥ v) 2 ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧ gramR k (B * RSO φ * SO3.tr B) x =
      toep k (nu (massR (((SO3.tr B).1 *ᵥ v) 2 ^ 2)) (tref φ))

theorem real_chebyshev_bound (hL : L ∈ Set.Ico (0 : ℝ) (4 / 5)) (hn : 1 ≤ n) :
    LamR (n + 1) L ≤ B n (phiL 1 L) ∧ Dref 1 (Real.pi / 3) = 4 / 5

theorem real_three_lt (hL : L ∈ Set.Ioo (0 : ℝ) (4 / 5)) : LamR 3 L < B 2 (phiL 1 L)

theorem real_limits :
    Tendsto (fun L => LamR 3 L / B 2 (phiL 1 L)) (𝓝[>] 0) (𝓝 (3 / 4)) ∧
    Tendsto (fun L => LamR 4 L / B 3 (phiL 1 L)) (𝓝[>] 0) (𝓝 1)
```

```lean
-- RealLimits.lean
theorem kappa_two_massR (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    kappa 2 (nu (massR a) om) = 3 / 16 * (1 - a)
```

## *When is operator-valued attention more than scalar attention?*, Example 4.9

This example is from another paper, [`operator-attention-gauge`](https://github.com/johnzfitch/operator-attention-gauge). Every element of `F₄` fixes a Jordan frame
pointwise. So the fixed space of a holonomy `H = T_ij T_jk T_ik⁻¹` in `F₄` has dimension at least three, and the residual
`F u` of the triangle, `F = T_ik - T_ij T_jk`, vanishes on a space of payloads of dimension at least three. If `F ≠ 0`, a
generic payload avoids this space. `AutJ .O` is the automorphism group of `H₃(𝕆)`, and `oneJ` is its unit. In
`three_le_finrank_ker_of_holonomy` only the holonomy has to be in `F₄`, as in the paper; the last two statements are for three edge
maps in `F₄`.

```lean
-- FixedFrame.lean
structure IsJordanFrame {K : Alg} (c : Fin 3 → H3 K) : Prop where
  prim : ∀ i, IsPrimIdem (c i)
  orth : ∀ i j, i ≠ j → Jm (c i) (c j) = 0
  sum : ∑ i, c i = oneJ K

theorem IsPrimIdem.primitive {p : H3 .O} (hp : IsPrimIdem p) : p ≠ 0 ∧
    ∀ a b : H3 .O, Jm a a = a → Jm b b = b → Jm a b = 0 → a + b = p → a = 0 ∨ b = 0

theorem exists_fixed_frame (g : AutJ .O) :
    ∃ c : Fin 3 → H3 .O, IsJordanFrame c ∧ ∀ i, g (c i) = c i

noncomputable def fixJ {K : Alg} (g : AutJ K) : Submodule ℝ (H3 K) :=
  LinearMap.eqLocus (g.1 : H3 K →ₗ[ℝ] H3 K) LinearMap.id

theorem three_le_finrank_fixJ (g : AutJ .O) : 3 ≤ Module.finrank ℝ (fixJ g)

noncomputable def curvature (Tij Tjk Tik : AutJ .O) : H3 .O →ₗ[ℝ] H3 .O :=
  (Tik.1 : H3 .O →ₗ[ℝ] H3 .O) - ((Tij * Tjk).1 : H3 .O →ₗ[ℝ] H3 .O)

theorem three_le_finrank_ker_of_holonomy {W W' : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] (Tik : W ≃ₗ[ℝ] H3 .O) (Tjk : W →ₗ[ℝ] W')
    (Tij : W' →ₗ[ℝ] H3 .O) (H : AutJ .O) (hH : ∀ x, H x = Tij (Tjk (Tik.symm x))) :
    3 ≤ Module.finrank ℝ (LinearMap.ker ((Tik : W →ₗ[ℝ] H3 .O) - Tij ∘ₗ Tjk))

theorem three_le_finrank_ker_curvature (Tij Tjk Tik : AutJ .O) :
    3 ≤ Module.finrank ℝ (LinearMap.ker (curvature Tij Tjk Tik))

theorem generic_payload {Tij Tjk Tik : AutJ .O} (hF : curvature Tij Tjk Tik ≠ 0) :
    IsOpen {u | curvature Tij Tjk Tik u ≠ 0} ∧ Dense {u | curvature Tij Tjk Tik u ≠ 0}
```
