/-
"Softmax Beyond the Simplex", Section 2: Euclidean Jordan algebras (Definition 2.1), the linearized
Jordan identity, powers, derivations, idempotents and the trace.

The product is a bilinear map `L`, so that `L x y = x ∘ y` and `L x` is the multiplication operator
of the paper. The inner product is the one the type carries. `EuclideanJordan` is Definition 2.1.
`TraceForm` says that the inner product is the canonical one, `⟨x, y⟩ = tr (x ∘ y)`, which the paper
uses throughout after Definition 2.1; `CanonicalTrace.lean` proves that every Euclidean Jordan
algebra has such an inner product.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace GibbsChart

open scoped InnerProductSpace Polynomial

/-- Definition 2.1: a commutative bilinear product `x ∘ y = L x y` with unit `e` that satisfies the
Jordan identity, and an inner product for which every `L x` is self-adjoint. The paper also asks
for finite dimension, which is a separate hypothesis `[FiniteDimensional ℝ J]`. -/
class EuclideanJordan (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J] where
  /-- The product, as a bilinear map. -/
  L : J →ₗ[ℝ] J →ₗ[ℝ] J
  /-- The unit. -/
  e : J
  comm' : ∀ x y, L x y = L y x
  one' : ∀ x, L e x = x
  jordan' : ∀ x y, L x (L (L x x) y) = L (L x x) (L x y)
  symm' : ∀ x y z, ⟪L x y, z⟫_ℝ = ⟪y, L x z⟫_ℝ

export EuclideanJordan (L e)

/-- The Jordan product. -/
scoped notation:70 x:70 " ∘ⱼ " y:71 => EuclideanJordan.L x y

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]

lemma jcomm (x y : J) : x ∘ⱼ y = y ∘ⱼ x := EuclideanJordan.comm' x y

@[simp] lemma e_jmul (x : J) : e ∘ⱼ x = x := EuclideanJordan.one' x

@[simp] lemma jmul_e (x : J) : x ∘ⱼ e = x := by rw [jcomm, e_jmul]

lemma L_e : L (e : J) = LinearMap.id := LinearMap.ext e_jmul

lemma inner_L (x y z : J) : ⟪x ∘ⱼ y, z⟫_ℝ = ⟪y, x ∘ⱼ z⟫_ℝ := EuclideanJordan.symm' x y z

lemma L_symmetric (x : J) : (L x).IsSymmetric := fun y z => inner_L x y z

lemma jordan (x y : J) : x ∘ⱼ ((x ∘ⱼ x) ∘ⱼ y) = (x ∘ⱼ x) ∘ⱼ (x ∘ⱼ y) :=
  EuclideanJordan.jordan' x y

/-! ### The linearized Jordan identity -/

/-- The full linearization of the Jordan identity. -/
theorem jlin (x y z w : J) :
    (x ∘ⱼ y) ∘ⱼ (z ∘ⱼ w) + (y ∘ⱼ z) ∘ⱼ (x ∘ⱼ w) + (z ∘ⱼ x) ∘ⱼ (y ∘ⱼ w) =
      x ∘ⱼ ((y ∘ⱼ z) ∘ⱼ w) + y ∘ⱼ ((z ∘ⱼ x) ∘ⱼ w) + z ∘ⱼ ((x ∘ⱼ y) ∘ⱼ w) := by
  have h (a : J) := jordan a w
  have h1 := h (x + y + z)
  have h2 := h (x + y)
  have h3 := h (y + z)
  have h4 := h (x + z)
  have h5 := h x
  have h6 := h y
  have h7 := h z
  simp only [map_add, LinearMap.add_apply, jcomm y x, jcomm z x, jcomm z y]
    at h1 h2 h3 h4 h5 h6 h7 ⊢
  linear_combination (norm := module) (-(1 / 2 : ℝ)) • (h1 - h2 - h3 - h4 + h5 + h6 + h7)

/-- The left side minus the right side of `jlin`. -/
def J4 (x y z w : J) : J :=
  (x ∘ⱼ y) ∘ⱼ (z ∘ⱼ w) + (y ∘ⱼ z) ∘ⱼ (x ∘ⱼ w) + (z ∘ⱼ x) ∘ⱼ (y ∘ⱼ w) -
    (x ∘ⱼ ((y ∘ⱼ z) ∘ⱼ w) + y ∘ⱼ ((z ∘ⱼ x) ∘ⱼ w) + z ∘ⱼ ((x ∘ⱼ y) ∘ⱼ w))

lemma J4_eq_zero (x y z w : J) : J4 x y z w = 0 := sub_eq_zero.2 (jlin x y z w)

/-- The linearized identity read as a formula for the multiplication by a triple product. -/
lemma L_triple (x y z : J) :
    L ((x ∘ⱼ y) ∘ⱼ z) = L (x ∘ⱼ y) * L z + L (y ∘ⱼ z) * L x + L (x ∘ⱼ z) * L y -
      L x * L z * L y - L y * L z * L x := by
  ext w
  have h := jlin w x y z
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply]
  rw [jcomm (L (L x y) z) w, jcomm z w, jcomm (y ∘ⱼ z) (x ∘ⱼ w), jcomm x w, jcomm (x ∘ⱼ z), jcomm z,
    jcomm z, jcomm y w]
  rw [jcomm y w] at h
  linear_combination (norm := module) -h

/-- `[L_c, L_a] = 0` when `c` is idempotent and `a` lies in the sum of its Peirce spaces for the
eigenvalues `0` and `1`. -/
lemma commute_of_idem {c a : J} (hc : c ∘ⱼ c = c) (ha : c ∘ⱼ (c ∘ⱼ a) = c ∘ⱼ a) :
    Commute (L c) (L a) := by
  have h1 : ∀ w, c ∘ⱼ (a ∘ⱼ w) - a ∘ⱼ (c ∘ⱼ w) =
      (2 : ℝ) • (c ∘ⱼ ((c ∘ⱼ a) ∘ⱼ w) - (c ∘ⱼ a) ∘ⱼ (c ∘ⱼ w)) := fun w => by
    have h := jlin c c a w
    rw [hc, jcomm a c] at h
    linear_combination (norm := module) h
  have h2 : ∀ w, c ∘ⱼ ((c ∘ⱼ a) ∘ⱼ w) - (c ∘ⱼ a) ∘ⱼ (c ∘ⱼ w) =
      (2 : ℝ) • (c ∘ⱼ ((c ∘ⱼ a) ∘ⱼ w) - (c ∘ⱼ a) ∘ⱼ (c ∘ⱼ w)) := fun w => by
    have h := jlin c c (c ∘ⱼ a) w
    rw [hc, jcomm (c ∘ⱼ a) c, ha] at h
    linear_combination (norm := module) h
  ext w
  have h3 := h1 w
  rw [← h2 w] at h3
  have h4 := h2 w
  simp only [Module.End.mul_apply]
  linear_combination (norm := module) h3 + ((-1 : ℝ) • h4)

/-! ### Powers -/

/-- The power `x^{∘n}`. -/
def jpow (x : J) : ℕ → J
  | 0 => e
  | n + 1 => x ∘ⱼ jpow x n

@[simp] lemma jpow_zero (x : J) : jpow x 0 = e := rfl

lemma jpow_succ (x : J) (n : ℕ) : jpow x (n + 1) = x ∘ⱼ jpow x n := rfl

@[simp] lemma jpow_one (x : J) : jpow x 1 = x := by simp [jpow_succ]

lemma jpow_two (x : J) : jpow x 2 = x ∘ⱼ x := by simp [jpow_succ]

lemma jpow_eq (x : J) (n : ℕ) : jpow x n = (L x ^ n) e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jpow_succ, ih, pow_succ', Module.End.mul_apply]

lemma commute_L_sq (x : J) : Commute (L x) (L (x ∘ⱼ x)) :=
  LinearMap.ext fun y => jordan x y

lemma commute_jpow (x : J) (n : ℕ) :
    Commute (L (jpow x n)) (L x) ∧ Commute (L (jpow x n)) (L (x ∘ⱼ x)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp only [jpow_zero, L_e]; exact ⟨.one_left _, .one_left _⟩
    | 1, _ => simp only [jpow_one]; exact ⟨.refl _, commute_L_sq x⟩
    | n + 2, ih =>
      have h : jpow x (n + 2) = (x ∘ⱼ x) ∘ⱼ jpow x n := by
        rw [jpow_eq, jpow_eq, ← Module.End.mul_apply, ((commute_L_sq x).pow_left n).symm.eq,
          Module.End.mul_apply, jmul_e, pow_add, Module.End.mul_apply]
        congr 1
        rw [pow_two, Module.End.mul_apply, jmul_e]
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      rw [h, L_triple]
      have hx := commute_L_sq x
      have hr := Commute.refl (L x)
      rw [← jpow_succ]
      exact ⟨((((hx.symm.mul_left h0.1).add_left (h1.1.mul_left hr)).add_left
        (h1.1.mul_left hr)).sub_left ((hr.mul_left h0.1).mul_left hr)).sub_left
          ((hr.mul_left h0.1).mul_left hr),
        ((((Commute.refl _).mul_left h0.2).add_left (h1.2.mul_left hx)).add_left
        (h1.2.mul_left hx)).sub_left ((hx.mul_left h0.2).mul_left hx) |>.sub_left
          ((hx.mul_left h0.2).mul_left hx)⟩

/-- The value `p(x)` of a polynomial at `x`. -/
noncomputable def jev (x : J) (p : ℝ[X]) : J := Polynomial.aeval (L x) p e

@[simp] lemma jev_add (x : J) (p q : ℝ[X]) : jev x (p + q) = jev x p + jev x q := by simp [jev]

@[simp] lemma jev_sub (x : J) (p q : ℝ[X]) : jev x (p - q) = jev x p - jev x q := by simp [jev]

@[simp] lemma jev_zero (x : J) : jev x 0 = 0 := by simp [jev]

@[simp] lemma jev_one (x : J) : jev x 1 = e := by simp [jev]

@[simp] lemma jev_smul (x : J) (a : ℝ) (p : ℝ[X]) : jev x (a • p) = a • jev x p := by simp [jev]

@[simp] lemma jev_X (x : J) : jev x Polynomial.X = x := by simp [jev]

@[simp] lemma jev_X_pow (x : J) (n : ℕ) : jev x (Polynomial.X ^ n) = jpow x n := by
  simp [jev, jpow_eq]

lemma jev_C (x : J) (a : ℝ) : jev x (Polynomial.C a) = a • e := by
  simp [jev, Algebra.algebraMap_eq_smul_one]

lemma jev_sum {ι : Type*} (x : J) (s : Finset ι) (p : ι → ℝ[X]) :
    jev x (∑ i ∈ s, p i) = ∑ i ∈ s, jev x (p i) := by
  simp [jev, LinearMap.sum_apply]

lemma commute_jev (x : J) (p : ℝ[X]) : Commute (L (jev x p)) (L x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [jev_add, map_add]; exact hp.add_left hq
  | monomial n a =>
    rw [← Polynomial.smul_X_eq_monomial, jev_smul, jev_X_pow, map_smul]
    exact (commute_jpow x n).1.smul_left a

/-- Power associativity: `(p q)(x) = p(x) ∘ q(x)`. -/
theorem jev_mul (x : J) (p q : ℝ[X]) : jev x (p * q) = jev x p ∘ⱼ jev x q := by
  have h : Commute (L (jev x p)) (Polynomial.aeval (L x) q) := by
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => rw [map_add]; exact hq.add_right hq'
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_right a _).mul_right ((commute_jev x p).pow_right n)
  rw [show jev x q = Polynomial.aeval (L x) q e from rfl, ← Module.End.mul_apply, h.eq,
    Module.End.mul_apply, jmul_e, jev, mul_comm, map_mul, Module.End.mul_apply, jev]

/-- `x^{∘m} ∘ x^{∘n} = x^{∘(m+n)}`: powers are unambiguous. -/
theorem jpow_add (x : J) (m n : ℕ) : jpow x (m + n) = jpow x m ∘ⱼ jpow x n := by
  rw [← jev_X_pow, pow_add, jev_mul, jev_X_pow, jev_X_pow]

/-! ### Derivations -/

variable (J) in
/-- The derivations of `J`. -/
def Der : Submodule ℝ (J →ₗ[ℝ] J) where
  carrier := {D | ∀ x y, D (x ∘ⱼ y) = D x ∘ⱼ y + x ∘ⱼ D y}
  zero_mem' := by simp
  add_mem' := fun {D D'} h h' x y => by
    simp only [LinearMap.add_apply, h x y, h' x y, map_add]; abel
  smul_mem' := fun a D h x y => by
    simp only [LinearMap.smul_apply, h x y, map_smul, smul_add]

lemma mem_Der {D : J →ₗ[ℝ] J} : D ∈ Der J ↔ ∀ x y, D (x ∘ⱼ y) = D x ∘ⱼ y + x ∘ⱼ D y := Iff.rfl

/-- The commutator `[L_a, L_b]`. -/
def brL (a b : J) : J →ₗ[ℝ] J := L a ∘ₗ L b - L b ∘ₗ L a

lemma brL_apply (a b x : J) : brL a b x = a ∘ⱼ (b ∘ⱼ x) - b ∘ⱼ (a ∘ⱼ x) := rfl

/-- `[L_a, L_b]` is a derivation. -/
theorem brL_mem_Der (a b : J) : brL a b ∈ Der J := fun x y => by
  have h1 := J4_eq_zero b x y a
  have h2 := J4_eq_zero a x y b
  simp only [J4, brL_apply, map_sub, LinearMap.sub_apply] at h1 h2 ⊢
  simp only [jcomm] at h1 h2 ⊢
  linear_combination (norm := module) h1 - h2

lemma Der_e {D : J →ₗ[ℝ] J} (h : D ∈ Der J) : D e = 0 := by
  have := h e e
  simpa using this

lemma Der_lie {D D' : J →ₗ[ℝ] J} (h : D ∈ Der J) (h' : D' ∈ Der J) :
    D ∘ₗ D' - D' ∘ₗ D ∈ Der J := fun x y => by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, h x y, h' x y, map_add, h (D' x) y,
    h x (D' y), h' (D x) y, h' x (D y), map_sub]
  abel

/-- `[D, L_a] = L_{D a}` for a derivation `D`. -/
lemma Der_comm_L {D : J →ₗ[ℝ] J} (h : D ∈ Der J) (a : J) : D ∘ₗ L a - L a ∘ₗ D = L (D a) := by
  ext x; simp [h a x]

/-! ### Idempotents and the trace -/

/-- An idempotent. -/
def IsIdem (c : J) : Prop := c ∘ⱼ c = c

/-- A primitive idempotent: not zero, and not a sum of two orthogonal nonzero idempotents. -/
structure IsPrim (c : J) : Prop where
  idem : IsIdem c
  ne_zero : c ≠ 0
  indec : ∀ a b : J, IsIdem a → IsIdem b → a ∘ⱼ b = 0 → a + b = c → a = 0 ∨ b = 0

variable (J) in
/-- The inner product is the canonical one: primitive idempotents have norm one. By the spectral
theorem this is the same as `⟨x, y⟩ = tr (x ∘ y)` with `tr x` the sum of the eigenvalues
(`tr_eq_sum`, `inner_eq_tr`). -/
class TraceForm : Prop where
  prim_norm : ∀ c : J, IsPrim c → ⟪c, c⟫_ℝ = 1

/-- The trace `tr x = ⟨x, e⟩`. For the canonical inner product it is the sum of the eigenvalues,
`tr_eq_sum`. -/
noncomputable def tr (x : J) : ℝ := ⟪x, e⟫_ℝ

variable (J) in
/-- The trace as a linear map. -/
noncomputable def trL : J →ₗ[ℝ] ℝ where
  toFun := tr
  map_add' x y := by simp [tr, inner_add_left]
  map_smul' a x := by simp [tr, inner_smul_left]

@[simp] lemma trL_apply (x : J) : trL J x = tr x := rfl

@[simp] lemma tr_add (x y : J) : tr (x + y) = tr x + tr y := map_add (trL J) x y

@[simp] lemma tr_sub (x y : J) : tr (x - y) = tr x - tr y := map_sub (trL J) x y

@[simp] lemma tr_neg (x : J) : tr (-x) = -tr x := map_neg (trL J) x

@[simp] lemma tr_smul (a : ℝ) (x : J) : tr (a • x) = a * tr x := map_smul (trL J) a x

@[simp] lemma tr_zero : tr (0 : J) = 0 := map_zero (trL J)

@[simp] lemma tr_sum {ι : Type*} (s : Finset ι) (x : ι → J) :
    tr (∑ i ∈ s, x i) = ∑ i ∈ s, tr (x i) := map_sum (trL J) x s

/-- `⟨x, y⟩ = tr (x ∘ y)`. -/
theorem inner_eq_tr (x y : J) : ⟪x, y⟫_ℝ = tr (x ∘ⱼ y) := by
  rw [tr, inner_L, jmul_e, real_inner_comm]

/-- Equation (2): the trace form is associative. -/
theorem tr_assoc (x y z : J) : tr ((x ∘ⱼ y) ∘ⱼ z) = tr (x ∘ⱼ (y ∘ⱼ z)) := by
  rw [← inner_eq_tr, ← inner_eq_tr, jcomm x y, inner_L]

variable (J) in
/-- The traceless hyperplane `J₀`. -/
noncomputable def J0 : Submodule ℝ J := LinearMap.ker (trL J)

lemma mem_J0 {x : J} : x ∈ J0 J ↔ tr x = 0 := LinearMap.mem_ker

lemma IsIdem.zero : IsIdem (0 : J) := by simp [IsIdem]

lemma IsIdem.e : IsIdem (e : J) := e_jmul _

lemma IsIdem.compl {c : J} (h : IsIdem c) : IsIdem (EuclideanJordan.e - c) := by
  have h : c ∘ⱼ c = c := h
  simp [IsIdem, h]

lemma IsIdem.mul_compl {c : J} (h : IsIdem c) : c ∘ⱼ (EuclideanJordan.e - c) = 0 := by
  have h : c ∘ⱼ c = c := h
  simp [h]

lemma IsIdem.add {a b : J} (ha : IsIdem a) (hb : IsIdem b) (h : a ∘ⱼ b = 0) : IsIdem (a + b) := by
  have ha : a ∘ⱼ a = a := ha
  have hb : b ∘ⱼ b = b := hb
  simp [IsIdem, ha, hb, h, jcomm b a]

lemma IsIdem.norm_sq {c : J} (h : IsIdem c) : ⟪c, c⟫_ℝ = tr c := by
  rw [inner_eq_tr, show c ∘ⱼ c = c from h]

lemma IsPrim.sq {c : J} (h : IsPrim c) : c ∘ⱼ c = c := h.idem

lemma IsPrim.inner_self [TraceForm J] {c : J} (h : IsPrim c) : ⟪c, c⟫_ℝ = 1 :=
  TraceForm.prim_norm c h

lemma IsPrim.tr [TraceForm J] {c : J} (h : IsPrim c) : tr c = 1 := by
  rw [← h.idem.norm_sq, h.inner_self]

lemma IsPrim.norm [TraceForm J] {c : J} (h : IsPrim c) : ‖c‖ = 1 := by
  have := h.inner_self
  rw [real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg c]

/-! ### The quadratic representation -/

/-- The quadratic representation `P(a) = 2 L_a² - L_{a²}`. -/
def P (a : J) : J →ₗ[ℝ] J := (2 : ℝ) • (L a ∘ₗ L a) - L (a ∘ⱼ a)

lemma P_apply (a b : J) : P a b = (2 : ℝ) • (a ∘ⱼ (a ∘ⱼ b)) - (a ∘ⱼ a) ∘ⱼ b := rfl

lemma P_smul (t : ℝ) (a : J) : P (t • a) = t ^ 2 • P a := by
  ext x; simp only [P_apply, map_smul, LinearMap.smul_apply]; module

lemma P_zero : P (0 : J) = 0 := by ext x; simp [P_apply]

@[simp] lemma P_e : P (e : J) = LinearMap.id := by
  ext x; simp only [P_apply, e_jmul, LinearMap.id_apply]; module

lemma P_apply_e (a : J) : P a e = a ∘ⱼ a := by
  simp only [P_apply, jmul_e]; module

lemma P_symmetric (a : J) : (P a).IsSymmetric := fun x y => by
  simp only [P_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_L,
    RCLike.conj_to_real]

end GibbsChart
