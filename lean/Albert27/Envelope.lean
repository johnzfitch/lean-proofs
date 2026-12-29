/-
"Albert 27", Theorem 7.4 (the curvature envelope) and Lemma 9.7.

For a carrier `V` with Jordan algebra `J = ℝ ⊕ V` let `D_{x,y} = [L_x, L_y]`. On `V` this operator
is `E.delta x y`, and `Der(J)` is the Lie algebra `E.kerDefect` of operators on `V`. The file proves
that the operators `D_{x,y}` span `Der(J)`, that `Der(J) ⊕ V` with the bracket (23) is a Lie
algebra, and that `(A,x) ↦ A + L_x` is an isomorphism onto `str₀(J)`, the Lie algebra of the linear
maps `X` of `J` with `(dN)_z(Xz) = 0` for all `z`.

The Cartan decomposition is proved in the following form: `θ(A,x) = (A,-x)` is an involution of the
Lie algebra, and `κ(p, θp) < 0` for `p ≠ 0`, where `κ` is the Killing form. So `κ` is negative
definite on `Der(J)`, positive definite on `V`, and the Lie algebra is semisimple. Proof: the
transpose of `ad p` with respect to the form `Tr_J(X Yᵗ)` is `-ad(θp)`.

Lemma 9.7 is proved for the Killing form: `κ(L_x, L_y) = ½(n-2) q(x,y)`, that is `12 q(x,y)` for
`n = 26`. The invariant form for which the long roots of `E₆` have squared length 2 is `κ/24`.
-/
import Albert27.TraceForm
import Albert27.Tangent
import Albert27.Contractions
import EiconalAlgebra.Constructors
import Mathlib.Algebra.Lie.Killing

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ### The Lie algebra `str₀(J)` -/

section Strz

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (E : EiconalAlgebra ℝ V)

/-- The symmetric trilinear form of the norm: `normTri z z z = 6 N(z)`. -/
def normTri (z w v : E.J) : ℝ :=
  6 * z.re * w.re * v.re - z.re * E.B w.im v.im - w.re * E.B z.im v.im - v.re * E.B z.im w.im +
    2 * E.c z.im w.im v.im

lemma normTri_eq (z w : E.J) : normTri E z z w = 2 * E.traceForm (E.sharp z) w := by
  simp only [normTri, traceForm_apply, sharp, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, MetricAlgebra.c]
  ring

lemma normTri_comm (z w v : E.J) : normTri E z w v = normTri E z v w := by
  simp only [normTri, E.c_swap' z.im w.im v.im, E.symm w.im v.im]; ring

/-- `str₀(J)`: the Lie algebra of the linear maps `X` of `J` with `(dN)_z(Xz) = 0` for all `z`, the
infinitesimal form of `N ∘ g = N`. -/
def strz : LieSubalgebra ℝ (Module.End ℝ E.J) :=
  { normStab E with
    lie_mem' := fun {X Y} hX hY => by
      have key : ∀ X ∈ normStab E, ∀ z w,
          2 * normTri E z w (X z) + normTri E z z (X w) = 0 := fun X hX z w => by
        have h : ∀ u, normTri E u u (X u) = 0 := fun u => by
          rw [normTri_eq, mem_normStab.1 hX, mul_zero]
        have h1 := h (z + w)
        have h2 := h (z - w)
        have h3 := h w
        simp only [normTri, MetricAlgebra.c, map_add, map_sub, J.add_re, J.add_im, J.sub_re,
          J.sub_im, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2 h3 ⊢
        have e1 := E.comm w.im z.im
        have e2 := E.symm w.im z.im
        simp only [e1, e2] at h1 h2 ⊢
        linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 - h3
      refine mem_normStab.2 fun z => ?_
      have h1 := key X hX z (Y z)
      have h2 := key Y hY z (X z)
      rw [normTri_comm] at h2
      have h3 := normTri_eq E z (⁅X, Y⁆ z)
      have h4 : normTri E z z (⁅X, Y⁆ z) = normTri E z z (X (Y z)) - normTri E z z (Y (X z)) := by
        rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
        simp only [normTri, MetricAlgebra.c, map_sub, J.sub_re, J.sub_im]
        ring
      linarith }

variable {E}

/-- `X ∈ str₀(J)` means that the derivative of the norm at `z` in the direction `Xz` is 0. -/
lemma mem_strz {X : Module.End ℝ E.J} :
    X ∈ strz E ↔ ∀ z, E.traceForm (E.sharp z) (X z) = 0 := mem_normStab

/-- The derivation of `J` that is given on `V` by the operator `A`. -/
def extDer (E : EiconalAlgebra ℝ V) (A : Module.End ℝ V) : Module.End ℝ E.J :=
  J.ofV E ∘ₗ A ∘ₗ J.imL E

@[simp] lemma extDer_apply (A : Module.End ℝ V) (z : E.J) : extDer E A z = J.ofV E (A z.im) := rfl

lemma extDer_lie (A B : Module.End ℝ V) : ⁅extDer E A, extDer E B⁆ = extDer E ⁅A, B⁆ := by
  ext z <;> simp [Ring.lie_def]

/-- `[A, L_y] = L_{Ay}` for a derivation `A`. -/
lemma extDer_lie_mulV {A : Module.End ℝ V} (hA : A ∈ E.kerDefect) (hB : E.B.Nondegenerate)
    (y : V) : ⁅extDer E A, mulV E y⁆ = mulV E (A y) := by
  have h := fun y z => (E.Dc_eq_zero_iff hB hA.1).1 hA.2 y z
  have h1 := fun y z => mem_so.1 hA.1 y z
  ext z
  · simp [Ring.lie_def, mulV_apply, h1]
  · simp [Ring.lie_def, mulV_apply, h]
    abel

/-- `[L_x, L_y] = D_{x,y}`. -/
lemma mulV_lie (x y : V) : ⁅mulV E x, mulV E y⁆ = extDer E (E.delta x y) := by
  obtain ⟨h1, h2⟩ := lie_mulLeft E x y
  refine LinearMap.ext fun z => ?_
  conv_lhs => rw [J.eq_add z]
  rw [map_add, map_smul]
  change z.re •
      (⁅LinearMap.mulLeft ℝ (J.ofV E x), LinearMap.mulLeft ℝ (J.ofV E y)⁆ (1 : E.J)) +
    ⁅LinearMap.mulLeft ℝ (J.ofV E x), LinearMap.mulLeft ℝ (J.ofV E y)⁆ (J.ofV E z.im) = _
  rw [h1, h2, smul_zero, zero_add, extDer_apply]

end Strz

/-! ### The operators `D_{x,y}` span the derivations -/

section Span

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- `D_{x,y}` for all `y` determines `x`. -/
lemma IsCarrier.delta_eq_zero {x : V} (h : ∀ y, E.delta x y = 0) : x = 0 := by
  have := hE.finite
  classical
  have h1 := ricci hE.nondeg (Module.finBasis ℝ V) x
  rw [Finset.sum_eq_zero fun i _ => by rw [delta_swap, h, neg_zero, LinearMap.zero_apply],
    hE.rho, map_zero, LinearMap.zero_apply, smul_zero, sub_zero, eq_comm, neg_eq_zero,
    smul_eq_zero] at h1
  refine h1.resolve_left ?_
  have h3 : (3 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hE.three_le
  intro h4
  linarith

/-- Theorem 7.4, `𝔨 = Der(J)`: the operators `D_{x,z} = [L_x, L_z]`, `x, z ∈ V`, span the Lie
algebra of the derivations of `J`. -/
theorem IsCarrier.span_delta :
    Submodule.span ℝ (Set.range fun p : V × V => E.delta p.1 p.2) = E.kerDefect.toSubmodule := by
  have := hE.finite
  have h2 : 2 ≤ finrank ℝ V := by have := hE.three_le; omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun A hA => ?_
  · rintro _ ⟨p, rfl⟩
    exact delta_mem_kerDefect hE.nondeg p.1 p.2
  · have h1 : (⟨A, hA.1⟩ : E.so) ∈ LinearMap.range (Rstar hE.nondeg) := by
      rw [range_Rstar hE.nondeg h2]; exact hA.2
    obtain ⟨X, hX⟩ := h1
    have h3 : ∀ X : E.so, ((Rstar hE.nondeg X : E.so) : Module.End ℝ V) ∈
        Submodule.span ℝ (Set.range fun p : V × V => E.delta p.1 p.2) := fun X => by
      have h4 : X ∈ Submodule.span ℝ (Set.range fun p : V × V => E.wedgeSo p.1 p.2) := by
        rw [span_wedge hE.nondeg]; trivial
      induction h4 using Submodule.span_induction with
      | mem X hX =>
        obtain ⟨p, rfl⟩ := hX
        rw [Rstar_wedge]
        exact Submodule.subset_span ⟨p, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add X Y _ _ hX hY => rw [map_add]; exact add_mem hX hY
      | smul a X _ hX => rw [map_smul]; exact Submodule.smul_mem _ a hX
    have h5 := h3 X
    rwa [hX] at h5

end Span

/-! ### The Lie algebra `Der(J) ⊕ V` -/

section Env

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- The vector space `𝔨 ⊕ V`, `𝔨 = Der(J)`, of Theorem 7.4. Its Lie bracket is (23), see
`Env.lie_def`. -/
def Env {E : EiconalAlgebra ℝ V} (_ : IsCarrier E) : Type _ := E.kerDefect × V

variable (hE : IsCarrier E)

section EnvDecls

instance : AddCommGroup (Env hE) := inferInstanceAs (AddCommGroup (E.kerDefect × V))
instance : Module ℝ (Env hE) := inferInstanceAs (Module ℝ (E.kerDefect × V))

variable {hE}

/-- The element `(A, x)`. -/
def Env.mk (A : E.kerDefect) (x : V) : Env hE := (A, x)

/-- The component in `𝔨`. -/
def Env.der (p : Env hE) : E.kerDefect := Prod.fst p

/-- The component in `V`. -/
def Env.vec (p : Env hE) : V := Prod.snd p

@[ext] lemma Env.ext {p q : Env hE} (h1 : p.der = q.der) (h2 : p.vec = q.vec) : p = q :=
  Prod.ext h1 h2

@[simp] lemma Env.der_mk (A : E.kerDefect) (x : V) : (mk A x : Env hE).der = A := rfl
@[simp] lemma Env.vec_mk (A : E.kerDefect) (x : V) : (mk A x : Env hE).vec = x := rfl
@[simp] lemma Env.der_add (p q : Env hE) : (p + q).der = p.der + q.der := rfl
@[simp] lemma Env.vec_add (p q : Env hE) : (p + q).vec = p.vec + q.vec := rfl
@[simp] lemma Env.der_smul (a : ℝ) (p : Env hE) : (a • p).der = a • p.der := rfl
@[simp] lemma Env.vec_smul (a : ℝ) (p : Env hE) : (a • p).vec = a • p.vec := rfl
@[simp] lemma Env.der_zero : (0 : Env hE).der = 0 := rfl
@[simp] lemma Env.vec_zero : (0 : Env hE).vec = 0 := rfl

/-- The map `(A, x) ↦ A + L_x` into the linear maps of `J`. -/
def Env.toEnd (hE : IsCarrier E) : Env hE →ₗ[ℝ] Module.End ℝ E.J where
  toFun p := extDer E p.der + mulV E p.vec
  map_add' p q := by
    ext z
    · simp [extDer]
    · simp [extDer]; abel
  map_smul' a p := by
    ext z <;> simp [extDer]

lemma Env.toEnd_apply (p : Env hE) : toEnd hE p = extDer E p.der + mulV E p.vec := rfl

lemma Env.toEnd_one (p : Env hE) : toEnd hE p 1 = J.ofV E p.vec := by
  rw [toEnd_apply, LinearMap.add_apply, mulV_apply, mul_one, extDer_apply, J.one_im, map_zero,
    map_zero, zero_add]

lemma Env.toEnd_injective : Function.Injective (toEnd hE) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h1 : p.vec = 0 := J.ofV_injective (by rw [← toEnd_one, hp]; simp)
  refine Env.ext (Subtype.ext (LinearMap.ext fun x => ?_)) h1
  have h2 := congrArg (fun X : Module.End ℝ E.J => (X (J.ofV E x)).im) hp
  simpa [toEnd_apply, h1] using h2

/-- The bracket (23): `[(A,x),(B,y)] = ([A,B] + D_{x,y}, Ay - Bx)`. -/
instance Env.instBracket : Bracket (Env hE) (Env hE) :=
  ⟨fun p q => mk (⁅p.der, q.der⁆ + ⟨E.delta p.vec q.vec, delta_mem_kerDefect hE.nondeg _ _⟩)
    ((p.der : Module.End ℝ V) q.vec - (q.der : Module.End ℝ V) p.vec)⟩

/-- Equation (23). -/
lemma Env.lie_def (A B : E.kerDefect) (x y : V) : ⁅(mk A x : Env hE), (mk B y : Env hE)⁆ =
    mk (⁅A, B⁆ + ⟨E.delta x y, delta_mem_kerDefect hE.nondeg x y⟩)
      ((A : Module.End ℝ V) y - (B : Module.End ℝ V) x) := rfl

lemma Env.der_lie (p q : Env hE) : ((⁅p, q⁆ : Env hE).der : Module.End ℝ V) =
    ⁅(p.der : Module.End ℝ V), (q.der : Module.End ℝ V)⁆ + E.delta p.vec q.vec := rfl

lemma Env.vec_lie (p q : Env hE) : (⁅p, q⁆ : Env hE).vec =
    (p.der : Module.End ℝ V) q.vec - (q.der : Module.End ℝ V) p.vec := rfl

/-- Theorem 7.4: `[A + L_x, B + L_y] = [A,B] + [L_x,L_y] + L_{Ay - Bx}` in the linear maps
of `J`. -/
theorem Env.toEnd_lie (p q : Env hE) : ⁅toEnd hE p, toEnd hE q⁆ = toEnd hE ⁅p, q⁆ := by
  have h1 := extDer_lie_mulV p.der.2 hE.nondeg q.vec
  have h2 := extDer_lie_mulV q.der.2 hE.nondeg p.vec
  have h3 := mulV_lie (E := E) p.vec q.vec
  have h4 := extDer_lie (E := E) (p.der : Module.End ℝ V) (q.der : Module.End ℝ V)
  have h6 : ⁅mulV E p.vec, extDer E (q.der : Module.End ℝ V)⁆ =
      -mulV E ((q.der : Module.End ℝ V) p.vec) := by rw [← h2, lie_skew]
  rw [toEnd_apply, toEnd_apply, toEnd_apply, der_lie, vec_lie, add_lie, lie_add, lie_add, h1, h3,
    h4, h6, map_sub]
  have h5 : ∀ A B : Module.End ℝ V, extDer E (A + B) = extDer E A + extDer E B := fun A B => by
    ext z <;> simp
  rw [h5]
  abel

instance Env.instLieRing : LieRing (Env hE) where
  add_lie p q r := toEnd_injective (by
    rw [map_add, ← toEnd_lie, ← toEnd_lie, ← toEnd_lie, map_add, add_lie])
  lie_add p q r := toEnd_injective (by
    rw [map_add, ← toEnd_lie, ← toEnd_lie, ← toEnd_lie, map_add, lie_add])
  lie_self p := toEnd_injective (by rw [← toEnd_lie, lie_self, map_zero])
  leibniz_lie p q r := toEnd_injective (by
    simp only [map_add, ← toEnd_lie]; exact leibniz_lie _ _ _)

instance Env.instLieAlgebra : LieAlgebra ℝ (Env hE) where
  lie_smul a p q := toEnd_injective (by
    rw [map_smul, ← toEnd_lie, ← toEnd_lie, map_smul, lie_smul])

lemma Env.toEnd_mem (p : Env hE) : toEnd hE p ∈ strz E := by
  have := hE.finite
  have h2 : 2 ≤ finrank ℝ V := by have := hE.three_le; omega
  refine Submodule.add_mem (normStab E) (der_mem hE.nondeg h2 ?_) (mulV_mem E _)
  exact extend_mem_Der hE.nondeg p.der.2

lemma Env.exists_toEnd {X : Module.End ℝ E.J} (hX : X ∈ strz E) : ∃ p : Env hE, toEnd hE p = X := by
  have := hE.finite
  have h2 : 2 ≤ finrank ℝ V := by have := hE.three_le; omega
  have h1 : X ∈ LinearMap.range (mulV E) ⊔ (Der ℝ E.J).toSubmodule := by
    rw [← (normStab_eq hE.nondeg h2).1]; exact hX
  obtain ⟨_, ⟨x, rfl⟩, D, hD, rfl⟩ := Submodule.mem_sup.1 h1
  refine ⟨mk (derEquiv hE.nondeg h2 ⟨D, hD⟩) x, ?_⟩
  rw [toEnd_apply, add_comm, der_mk, vec_mk]
  congr 1
  refine LinearMap.ext fun z => ?_
  rw [extDer_apply, J.der_apply hD z, ← derEquiv_apply hE.nondeg h2 ⟨D, hD⟩ z.im]

/-- Theorem 7.4 (The curvature envelope): `(A, x) ↦ A + L_x` is an isomorphism of the Lie algebra
`Der(J) ⊕ V` with the bracket (23) onto `str₀(J)`. -/
def Env.equivStrz (hE : IsCarrier E) : Env hE ≃ₗ⁅ℝ⁆ strz E :=
  LieEquiv.ofBijective
    { toFun := fun p => ⟨toEnd hE p, toEnd_mem p⟩
      map_add' := fun p q => Subtype.ext (map_add _ p q)
      map_smul' := fun a p => Subtype.ext (map_smul _ a p)
      map_lie' := fun {p q} => Subtype.ext (toEnd_lie p q).symm }
    ⟨fun p q h => toEnd_injective (congrArg Subtype.val h), fun X => by
      obtain ⟨p, hp⟩ := exists_toEnd (hE := hE) X.2
      exact ⟨p, Subtype.ext hp⟩⟩

/-- `equivStrz (A, x) = A + L_x`. -/
theorem Env.equivStrz_apply (A : E.kerDefect) (x : V) (z : E.J) :
    (equivStrz hE (mk A x) : Module.End ℝ E.J) z =
      J.ofV E ((A : Module.End ℝ V) z.im) + J.ofV E x * z := rfl

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (Env hE) :=
  inferInstanceAs (FiniteDimensional ℝ (E.kerDefect × V))

/-- The dimensions of `Der(J) ⊕ V ≅ str₀(J)`: `3 + 5 = 8`, `8 + 8 = 16`, `21 + 14 = 35`,
`52 + 26 = 78`. -/
theorem Env.finrank_eq (hE : IsCarrier E) :
    finrank ℝ (Env hE) = finrank ℝ E.kerDefect + finrank ℝ V ∧
      finrank ℝ (strz E) = finrank ℝ (Env hE) ∧
      (finrank ℝ V = 5 → finrank ℝ (Env hE) = 8) ∧ (finrank ℝ V = 8 → finrank ℝ (Env hE) = 16) ∧
      (finrank ℝ V = 14 → finrank ℝ (Env hE) = 35) ∧
      (finrank ℝ V = 26 → finrank ℝ (Env hE) = 78) := by
  have := hE.finite
  have h1 : finrank ℝ (Env hE) = finrank ℝ E.kerDefect + finrank ℝ V :=
    Module.finrank_prod (R := ℝ) (M := E.kerDefect) (M' := V)
  obtain ⟨a, b, c, d⟩ := hE.finrank_der
  exact ⟨h1, (equivStrz hE).toLinearEquiv.finrank_eq.symm, fun h => by rw [h1, a h, h],
    fun h => by rw [h1, b h, h], fun h => by rw [h1, c h, h], fun h => by rw [h1, d h, h]⟩

/-! ### The Cartan decomposition -/

/-- The involution `θ(A, x) = (A, -x)`, that is `θ(A + L_x) = A - L_x`. -/
def Env.theta (hE : IsCarrier E) : Env hE ≃ₗ⁅ℝ⁆ Env hE where
  toFun p := mk p.der (-p.vec)
  map_add' p q := Env.ext rfl (by simp; abel)
  map_smul' a p := Env.ext rfl (by simp)
  map_lie' {p q} := by
    refine Env.ext (Subtype.ext ?_) ?_
    · rw [der_mk, der_lie, der_lie]
      simp only [der_mk, vec_mk]
      congr 1
      ext z
      simp [delta_apply]
    · rw [vec_mk, vec_lie, vec_lie]
      simp only [der_mk, vec_mk, map_neg]
      abel
  invFun p := mk p.der (-p.vec)
  left_inv p := Env.ext rfl (by simp)
  right_inv p := Env.ext rfl (by simp)

@[simp] lemma Env.der_theta (p : Env hE) : (theta hE p).der = p.der := rfl
@[simp] lemma Env.vec_theta (p : Env hE) : (theta hE p).vec = -p.vec := rfl

lemma Env.theta_theta (p : Env hE) : theta hE (theta hE p) = p := Env.ext rfl (by simp)

/-- The transpose of `A + L_x` with respect to the trace form of `J` is `-A + L_x`. -/
lemma Env.traceForm_toEnd (p : Env hE) (z w : E.J) :
    E.traceForm (toEnd hE p z) w = E.traceForm z (-toEnd hE (theta hE p) w) := by
  have h1 := mem_so.1 p.der.2.1 z.im w.im
  have h2 := E.traceForm_assoc z (J.ofV E p.vec) w
  have h3 : toEnd hE p z = J.ofV E ((p.der : Module.End ℝ V) z.im) + z * J.ofV E p.vec := by
    rw [toEnd_apply, LinearMap.add_apply, mulV_apply, mul_comm z]; rfl
  have h4 : -toEnd hE (theta hE p) w =
      -J.ofV E ((p.der : Module.End ℝ V) w.im) + J.ofV E p.vec * w := by
    rw [toEnd_apply, LinearMap.add_apply, mulV_apply, vec_theta, map_neg, neg_mul, neg_add,
      neg_neg]; rfl
  rw [h3, h4, map_add, LinearMap.add_apply, map_add, h2, traceForm_apply, traceForm_apply]
  simp [h1]

lemma Env.traceForm_toEnd' (p : Env hE) (z w : E.J) :
    E.traceForm (-toEnd hE (theta hE p) z) w = E.traceForm z (toEnd hE p w) := by
  have h := traceForm_toEnd (theta hE p) z w
  rw [theta_theta] at h
  rw [map_neg, LinearMap.neg_apply, h, map_neg, neg_neg]

lemma Env.traceForm_pos (hE : IsCarrier E) (z : E.J) (hz : z ≠ 0) : 0 < E.traceForm z z := by
  rw [traceForm_apply]
  by_cases h : z.im = 0
  · have h1 : z.re ≠ 0 := fun h1 => hz (J.ext h1 h)
    rw [h, map_zero, add_zero]
    have := mul_self_pos.2 h1
    linarith
  · have h1 := hE.pos _ h
    nlinarith [mul_self_nonneg z.re]

/-- The form `Tr_J(X Yᵗ)` on `Der(J) ⊕ V`. -/
def Env.pform (hE : IsCarrier E) : LinearMap.BilinForm ℝ (Env hE) :=
  LinearMap.mk₂ ℝ (fun p q => trace ℝ E.J (toEnd hE p * -toEnd hE (theta hE q)))
    (fun p p' q => by rw [map_add, add_mul, map_add]) (fun a p q => by
      rw [map_smul, smul_mul_assoc, map_smul])
    (fun p q q' => by rw [map_add, map_add, neg_add, mul_add, map_add]) (fun a p q => by
      rw [map_smul, map_smul, ← smul_neg, mul_smul_comm, map_smul])

lemma Env.pform_apply (p q : Env hE) :
    pform hE p q = trace ℝ E.J (toEnd hE p * -toEnd hE (theta hE q)) := rfl

lemma Env.pform_symm (p q : Env hE) : pform hE p q = pform hE q p := by
  have := hE.finite
  rw [pform_apply, pform_apply]
  refine trace_adjoint (β := E.traceForm) E.traceForm_symm (traceForm_pos hE) fun z w => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, traceForm_toEnd, LinearMap.neg_apply,
    traceForm_toEnd', LinearMap.neg_apply]

lemma Env.pform_pos (p : Env hE) (hp : p ≠ 0) : 0 < pform hE p p := by
  have := hE.finite
  rw [pform_apply, LinearMap.trace_mul_comm]
  exact trace_adj_mul_pos (β := E.traceForm) E.traceForm_symm (traceForm_pos hE)
    (traceForm_toEnd p) fun h => hp (toEnd_injective (h.trans (map_zero _).symm))

/-- The transpose of `ad p` with respect to `Tr_J(X Yᵗ)` is `-ad(θp)`. -/
lemma Env.pform_ad (p q r : Env hE) :
    pform hE (LieAlgebra.ad ℝ _ p q) r = pform hE q (-(LieAlgebra.ad ℝ _ (theta hE p)) r) := by
  rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, map_neg, pform_apply, pform_apply, ← toEnd_lie,
    LieEquiv.map_lie, theta_theta, ← toEnd_lie, Ring.lie_def, Ring.lie_def]
  have h := LinearMap.trace_mul_comm ℝ (toEnd hE p) (toEnd hE q * toEnd hE (theta hE r))
  simp only [mul_neg, sub_mul, mul_sub, map_sub, neg_sub, mul_assoc] at h ⊢
  rw [h]

private lemma Env.eq_zero_of_eq_neg {W : Type*} [AddCommGroup W] [Module ℝ W] {x : W}
    (h : x = -x) : x = 0 := by
  have h1 : (2 : ℝ) • x = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel x
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- Theorem 7.4, the Cartan decomposition: `θ(A + L_x) = A - L_x` is an involutive automorphism of
the Lie algebra `Der(J) ⊕ V ≅ str₀(J)`, the fixed algebra is `Der(J)`, the `(-1)`-eigenspace is `V`,
and for the Killing form `κ` one has `κ(p, θp) < 0` if `p ≠ 0`. -/
theorem Env.cartan (hE : IsCarrier E) :
    (∀ p, theta hE (theta hE p) = p) ∧ (∀ p, theta hE p = p ↔ p.vec = 0) ∧
      (∀ p, theta hE p = -p ↔ p.der = 0) ∧
      ∀ p : Env hE, p ≠ 0 → killingForm ℝ (Env hE) p (theta hE p) < 0 := by
  have := hE.finite
  refine ⟨theta_theta, fun p => ⟨fun h => ?_, fun h => Env.ext rfl (by simp [h])⟩,
    fun p => ⟨fun h => ?_, fun h => Env.ext ?_ rfl⟩, fun p hp => ?_⟩
  · have h1 := congrArg vec h
    rw [vec_theta] at h1
    exact eq_zero_of_eq_neg h1.symm
  · have h1 := congrArg der h
    exact eq_zero_of_eq_neg h1
  · change p.der = -p.der
    rw [h, neg_zero]
  · have h1 : LieAlgebra.ad ℝ (Env hE) p ≠ 0 := fun h0 => hp <| by
      have h2 : ∀ q : Env hE, ⁅p, q⁆ = 0 := fun q => by
        rw [← LieAlgebra.ad_apply ℝ, h0]; rfl
      have h3 : ∀ y : V, (p.der : Module.End ℝ V) y = 0 ∧ E.delta p.vec y = 0 := fun y => by
        have h4 := h2 (mk 0 y)
        have h5 := congrArg vec h4
        have h6 := congrArg (fun q : Env hE => (q.der : Module.End ℝ V)) h4
        simp only [vec_lie, der_lie, vec_mk, der_mk] at h5 h6
        refine ⟨by simpa using h5, by simpa using h6⟩
      exact Env.ext (Subtype.ext (LinearMap.ext fun y => (h3 y).1))
        (hE.delta_eq_zero fun y => (h3 y).2)
    have h2 := trace_adj_mul_pos (β := pform hE) pform_symm pform_pos
      (T := LieAlgebra.ad ℝ (Env hE) p) (T' := -LieAlgebra.ad ℝ (Env hE) (theta hE p))
      (fun q r => by rw [pform_ad]; rfl) h1
    rw [LinearMap.trace_mul_comm, mul_neg, map_neg] at h2
    rw [killingForm_apply_apply]
    exact neg_pos.1 h2

/-- The Killing form of `Der(J) ⊕ V` is nondegenerate, so the Lie algebra is semisimple. -/
theorem Env.isKilling (hE : IsCarrier E) : LieAlgebra.IsKilling ℝ (Env hE) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).2 fun p hp => ?_⟩
  by_contra h
  have h1 := (cartan hE).2.2.2 p h
  rw [LieIdeal.mem_killingCompl] at hp
  have h2 := hp (theta hE p) trivial
  rw [LieModule.traceForm_comm] at h2
  exact h1.ne h2

/-- Theorem 7.4, equation (24): with the convention `R(x,z)y = -[[x,z],y]` on the summand `V` one
has `R(x,z)y = -D_{x,z} y`, and in `J` this is the associator `A(x,y,z) = (x∘y)∘z - x∘(y∘z)`. -/
theorem Env.curvature (hE : IsCarrier E) (x y z : V) :
    -⁅⁅(mk 0 x : Env hE), (mk 0 z : Env hE)⁆, (mk 0 y : Env hE)⁆ = mk 0 (-E.delta x z y) ∧
      J.ofV E (-E.delta x z y) =
        (J.ofV E x * J.ofV E y) * J.ofV E z - J.ofV E x * (J.ofV E y * J.ofV E z) := by
  constructor
  · refine Env.ext (Subtype.ext ?_) ?_
    · change -(⁅((⁅(mk 0 x : Env hE), (mk 0 z : Env hE)⁆ : Env hE).der : Module.End ℝ V),
        (0 : Module.End ℝ V)⁆ + E.delta (⁅(mk 0 x : Env hE), (mk 0 z : Env hE)⁆ : Env hE).vec y) = 0
      rw [vec_lie]
      ext v
      simp [delta_apply]
    · change -(((⁅(mk 0 x : Env hE), (mk 0 z : Env hE)⁆ : Env hE).der : Module.End ℝ V) y -
        (0 : Module.End ℝ V) _) = -E.delta x z y
      rw [der_lie]
      simp
  · rw [map_neg, ← (inner_der x z y).1, neg_sub, mul_comm (J.ofV E z) (J.ofV E x * J.ofV E y),
      mul_comm (J.ofV E z) (J.ofV E y)]

/-- Lemma 9.7: for the Killing form `κ` of `str₀(J) ≅ Der(J) ⊕ V` one has `[L_x, L_y] = D_{x,y}` and
`κ(L_x, L_y) = ½(n-2) q(x,y)`. For `n = 26` this is `12 q(x,y)`. The paper uses the invariant form
of `E₆` for which long roots have squared length 2; it is `κ/(2h) = κ/24`, since the dual Coxeter
number is `h = 12`. That form has the value `½ q(x,y)`. The two facts on `E₆` are quoted. -/
theorem Env.killing_vec (hE : IsCarrier E) (x y : V) :
    ⁅(mk 0 x : Env hE), (mk 0 y : Env hE)⁆ =
        mk ⟨E.delta x y, delta_mem_kerDefect hE.nondeg x y⟩ 0 ∧
      killingForm ℝ (Env hE) (mk 0 x) (mk 0 y) = ((finrank ℝ V : ℝ) - 2) / 2 * E.B x y ∧
      (finrank ℝ V = 26 →
        (1 / 24 : ℝ) * killingForm ℝ (Env hE) (mk 0 x) (mk 0 y) = 1 / 2 * E.B x y) := by
  have := hE.finite
  classical
  have key : killingForm ℝ (Env hE) (mk 0 x) (mk 0 y) =
      ((finrank ℝ V : ℝ) - 2) / 2 * E.B x y := by
    let P : V → V →ₗ[ℝ] E.kerDefect := fun x =>
      { toFun := fun z => ⟨E.delta x z, delta_mem_kerDefect hE.nondeg x z⟩
        map_add' := fun z z' => Subtype.ext (LinearMap.ext fun v => by
          change E.delta x (z + z') v = E.delta x z v + E.delta x z' v
          simp only [delta_apply, map_add, LinearMap.add_apply]
          module)
        map_smul' := fun a z => Subtype.ext (LinearMap.ext fun v => by
          change E.delta x (a • z) v = a • E.delta x z v
          simp only [delta_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          module) }
    let Q : V → E.kerDefect →ₗ[ℝ] V := fun y =>
      { toFun := fun B => -(B : Module.End ℝ V) y
        map_add' := fun B B' => by simp; abel
        map_smul' := fun a B => by simp }
    have h1 : ∀ x y, trace ℝ V (Q y ∘ₗ P x) = ((finrank ℝ V : ℝ) - 2) / 4 * E.B x y := by
      intro x y
      let b := Module.finBasis ℝ V
      have h2 := congrArg (E.B y) (ricci hE.nondeg b x)
      rw [hE.rho, map_zero, LinearMap.zero_apply, smul_zero, sub_zero, map_neg, map_smul,
        map_sum, E.symm y x, smul_eq_mul] at h2
      rw [trace_eq_sum hE.nondeg b, ← neg_neg (((finrank ℝ V : ℝ) - 2) / 4 * E.B x y), ← h2,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change E.B (-(E.delta x (b i) y)) _ = -E.B y (E.delta (b i) x _)
      rw [E.toMetricAlgebra.delta_swap (b i) x, LinearMap.neg_apply, neg_neg,
        mem_so.1 (E.delta_mem (b i) x)]
    have h2 : (LieAlgebra.ad ℝ (Env hE) (mk 0 x) * LieAlgebra.ad ℝ (Env hE) (mk 0 y) :
        Module.End ℝ (Env hE)) = LinearMap.prodMap (P x ∘ₗ Q y) (Q x ∘ₗ P y) := by
      refine LinearMap.ext fun p => Env.ext (Subtype.ext ?_) ?_
      · change ((⁅(mk 0 x : Env hE), ⁅(mk 0 y : Env hE), p⁆⁆ : Env hE).der : Module.End ℝ V) =
          E.delta x (-(p.der : Module.End ℝ V) y)
        rw [der_lie, vec_lie]
        simp
      · change (⁅(mk 0 x : Env hE), ⁅(mk 0 y : Env hE), p⁆⁆ : Env hE).vec = -(E.delta y p.vec x)
        rw [vec_lie, der_lie]
        simp
    rw [killingForm_apply_apply]
    change trace ℝ (Env hE) (LieAlgebra.ad ℝ (Env hE) (mk 0 x) *
      LieAlgebra.ad ℝ (Env hE) (mk 0 y)) = _
    rw [h2]
    change trace ℝ (E.kerDefect × V) (LinearMap.prodMap (P x ∘ₗ Q y) (Q x ∘ₗ P y)) = _
    rw [LinearMap.trace_prodMap', LinearMap.trace_comp_comm', h1, h1, E.symm y x]
    ring
  refine ⟨?_, key, fun hn => ?_⟩
  · refine Env.ext (Subtype.ext ?_) ?_
    · rw [der_lie]; simp
    · rw [vec_lie]; simp
  · rw [key, hn]; norm_num; ring

/-- The trace form of `J`: `Tr_J(L_x L_y) = ((n+10)/12) q(x,y)` for `x, y ∈ V`, that is `3 q(x,y)`
for `n = 26`. -/
theorem Env.trace_mulV (hE : IsCarrier E) (x y : V) :
    trace ℝ E.J (mulV E x * mulV E y) = ((finrank ℝ V : ℝ) + 10) / 12 * E.B x y ∧
      (finrank ℝ V = 26 → trace ℝ E.J (mulV E x * mulV E y) = 3 * E.B x y) := by
  have := hE.finite
  obtain ⟨b, hb⟩ := hE.exists_onb
  have key : trace ℝ E.J (mulV E x * mulV E y) = ((finrank ℝ V : ℝ) + 10) / 12 * E.B x y := by
    let φ : Option (Fin (finrank ℝ V)) → E.J →ₗ[ℝ] ℝ := fun o =>
      o.elim (J.reL E) fun i => E.B.flip (b i) ∘ₗ J.imL E
    let u : Option (Fin (finrank ℝ V)) → E.J := fun o => o.elim 1 fun i => J.ofV E (b i)
    rw [trace_of_frame φ u fun z => ?_, Fintype.sum_option]
    · have h1 := contr_gram hE hb x y
      have h2 : ∑ i, E.B x (b i) * E.B y (b i) = E.B x y := by
        have h := MetricAlgebra.sum_form hb.nondeg b x y
        rwa [hb.dualBasis] at h
      have h3 : ∑ i, φ (some i) ((mulV E x * mulV E y) (u (some i))) =
          3⁻¹ * ∑ i, E.B x (b i) * E.B y (b i) + ∑ i, E.B (E.mul x (E.mul y (b i))) (b i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change E.B (J.ofV E x * (J.ofV E y * J.ofV E (b i))).im (b i) = _
        simp
        ring
      have h4 : ∑ i, E.B (E.mul x (E.mul y (b i))) (b i) =
          ((finrank ℝ V : ℝ) + 2) / 12 * E.B x y := by
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := MetricAlgebra.sum_form hb.nondeg b (E.mul x (b i)) (E.mul y (b i))
        rw [hb.dualBasis] at h
        rw [E.mul_adj, E.symm]
        exact h.symm
      rw [h3, h2, h4]
      change (J.ofV E x * (J.ofV E y * 1)).re + _ = _
      simp
      ring
    · rw [Fintype.sum_option]
      change z.re • (1 : E.J) + ∑ i, E.B z.im (b i) • J.ofV E (b i) = z
      conv_rhs => rw [J.eq_add z, ← hb.sum_form z.im, map_sum]
      simp
  exact ⟨key, fun hn => by rw [key, hn]; norm_num⟩

end EnvDecls

end Env

end

end Albert27
