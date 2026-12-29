/-
"Albert 27", Sections 9 and 10 (Theorems 9.9, 10.2, 10.3), third part: the statements for the
affine algebra of the curvature envelope `str₀(J) = Der ⊕ V`, which is `e₆` for `dim V = 26`.

An `AffineModule` of level `k` is a module of this affine algebra with a vector `|0⟩` that is killed
by the nonnegative modes. The bracket is that of `Env` (`Envelope.lean`) and the form is the Killing
form divided by `2h^∨ = 24`. The universal vacuum module `V^k(e₆)` and its quotients are examples.
The paper quotes the invariant form of `V^k(e₆)` from the literature. Here the form is a hypothesis
of the statements that use it; `UniversalE6.lean` constructs `V^k(e₆)` and its form, so that for
this module the hypotheses are removed.

The proof of the converse in Theorem 10.2 differs from the paper, see `AffineForm.lean`.
-/
import Albert27.AffineForm
import Albert27.Envelope
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open LinearMap (trace)
open Polynomial (aeval)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-! ### The Killing form of the envelope -/

section EnvDecls

variable (hE : IsCarrier E)

theorem Env.killing_der_vec (A : E.kerDefect) (x : V) :
    killingForm ℝ (Env hE) (mk A 0) (mk 0 x) = 0 := by
  have h := LieAlgebra.killingForm_of_equiv_apply (theta hE) (mk A 0) (mk 0 x)
  have e1 : theta hE (mk A 0) = mk A 0 := Env.ext rfl (by simp)
  have e2 : theta hE (mk 0 x) = -mk 0 x := by
    rw [eq_neg_iff_add_eq_zero]
    exact Env.ext (by simp) (by simp)
  rw [e1, e2, map_neg] at h
  linarith

/-- The Killing form on the derivations is a multiple of the trace form of `V`. For `n = 26` the
factor is 4. -/
theorem Env.killing_der (A A' : E.kerDefect) : killingForm ℝ (Env hE) (mk A 0) (mk A' 0) =
    6 * ((finrank ℝ V : ℝ) - 2) / ((finrank ℝ V : ℝ) + 10) *
      trace ℝ V ((A : Module.End ℝ V) * A') := by
  have := hE.finite
  have hpos : (finrank ℝ V : ℝ) + 10 ≠ 0 := by positivity
  have hmem : ∀ {T : Module.End ℝ V},
      T ∈ Submodule.span ℝ (Set.range fun p : V × V => E.delta p.1 p.2) → T ∈ E.kerDefect :=
    fun {T} hT => by rw [hE.span_delta] at hT; exact hT
  have key : ∀ (T : Module.End ℝ V)
      (hT : T ∈ Submodule.span ℝ (Set.range fun p : V × V => E.delta p.1 p.2)),
      killingForm ℝ (Env hE) (mk ⟨T, hmem hT⟩ 0) (mk A' 0) =
        6 * ((finrank ℝ V : ℝ) - 2) / ((finrank ℝ V : ℝ) + 10) *
          trace ℝ V (T * (A' : Module.End ℝ V)) := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem T h =>
      obtain ⟨⟨x, y⟩, rfl⟩ := h
      have e : ⁅(mk 0 y : Env hE), (mk A' 0 : Env hE)⁆ = mk 0 (-(A' : Module.End ℝ V) y) := by
        rw [lie_def]
        refine Env.ext (Subtype.ext ?_) (by simp)
        ext z
        simp [delta_apply]
      rw [hE.trace_delta_der x y A'.2, ← (killing_vec hE x y).1,
        LieModule.traceForm_apply_lie_apply, e, (killing_vec hE x _).2.1, map_neg, der_skew A'.2]
      field_simp
      ring
    | zero =>
      rw [show (mk ⟨0, hmem (Submodule.zero_mem _)⟩ 0 : Env hE) = 0 from rfl, map_zero,
        LinearMap.zero_apply, zero_mul, map_zero, mul_zero]
    | add T T' hT hT' h h' =>
      have e : (mk ⟨T + T', hmem (Submodule.add_mem _ hT hT')⟩ 0 : Env hE) =
          mk ⟨T, hmem hT⟩ 0 + mk ⟨T', hmem hT'⟩ 0 := Env.ext rfl (by simp)
      rw [e, map_add, LinearMap.add_apply, h, h', add_mul, map_add]
      ring
    | smul a T hT h =>
      have e : (mk ⟨a • T, hmem (Submodule.smul_mem _ a hT)⟩ 0 : Env hE) =
          a • mk ⟨T, hmem hT⟩ 0 := Env.ext rfl (by simp)
      rw [e, map_smul, LinearMap.smul_apply, h, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  exact key A (by rw [hE.span_delta]; exact A.2)

end EnvDecls

/-! ### Modules of the affine algebra -/

/-- A module of the affine algebra of `str₀(J)` at level `k` with a vacuum vector:
`[u_m, v_n] = [u,v]_{m+n} + m k ⟨u,v⟩ δ_{m+n,0}` and `u_n|0⟩ = 0` for `n ≥ 0`, where `⟨u,v⟩` is
`1/24` of the Killing form. For `dim V = 26` the algebra is `e₆`, `h^∨ = 12`, and this is the form
for which the long roots have squared length 2, so `k` is the level. The coefficients are in a field
`K` that contains `ℝ`, for example `ℂ`; the modes of `K ⊗ str₀(J)` are the linear extension. -/
structure AffineModule (hE : IsCarrier E) (K M : Type*) [Field K] [Algebra ℝ K] [AddCommGroup M]
    [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] (k : K) where
  /-- The mode `u_n` of the current `u`. -/
  mode : ℤ → Env hE →ₗ[ℝ] Module.End K M
  /-- The vacuum. -/
  vac : M
  comm : ∀ m n p q u, mode m p (mode n q u) = mode n q (mode m p u) + mode (m + n) ⁅p, q⁆ u +
    if m + n = 0 then ((m : K) * k) • ((1 / 24 : ℝ) * killingForm ℝ (Env hE) p q) • u else 0
  mode_vac : ∀ n, 0 ≤ n → ∀ p, mode n p vac = 0

section AffineModuleDecls

variable {hE : IsCarrier E} {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M]
  [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {k : K} (S : AffineModule hE K M k)

/-- The mode `X_{x,n}`. -/
def AffineModule.X (n : ℤ) (x : V) : Module.End K M := S.mode n (Env.mk 0 x)

/-- The mode `J_{A,n}`. -/
def AffineModule.J (n : ℤ) (A : E.kerDefect) : Module.End K M := S.mode n (Env.mk A 0)

lemma AffineModule.mode_eq (n : ℤ) (p : Env hE) (u : M) :
    S.mode n p u = S.J n p.der u + S.X n p.vec u := by
  rw [J, X, ← LinearMap.add_apply, ← map_add]
  congr 2
  exact Env.ext (by simp) (by simp)

/-- For `dim V = 26` this is a vacuum module in the sense of `Affine.lean` with `ℓ = k/2`. -/
def AffineModule.toVacuum (hn : finrank ℝ V = 26) : VacuumModule hE K M (k / 2) where
  X n := S.mode n ∘ₗ
    { toFun := Env.mk 0, map_add' := fun _ _ => Env.ext (by simp) (by simp)
      map_smul' := fun _ _ => Env.ext (by simp) (by simp) }
  J n := S.mode n ∘ₗ
    { toFun := fun A => Env.mk A 0, map_add' := fun _ _ => Env.ext (by simp) (by simp)
      map_smul' := fun _ _ => Env.ext (by simp) (by simp) }
  vac := S.vac
  comm_X_X m n x y u := by
    change S.X m x (S.X n y u) = S.X n y (S.X m x u) + S.J (m + n) (innerDer hE x y) u + _
    rw [X, X, J, S.comm, (Env.killing_vec hE x y).1, (Env.killing_vec hE x y).2.2 hn]
    congr 1
    split_ifs
    · rw [← algebraMap_smul K (1 / 2 * E.B x y), ← algebraMap_smul K (E.B x y), smul_smul,
        smul_smul, map_mul, map_div₀, map_one, map_ofNat]
      congr 1
      ring
    · rfl
  comm_J_X m n A x u := by
    change S.J m A (S.X n x u) = S.X n x (S.J m A u) + S.X (m + n) ((A : Module.End ℝ V) x) u
    have e : ⁅(Env.mk A 0 : Env hE), (Env.mk 0 x : Env hE)⁆ =
        Env.mk 0 ((A : Module.End ℝ V) x) := by
      rw [Env.lie_def]
      refine Env.ext (Subtype.ext ?_) (by simp)
      ext z
      simp [delta_apply]
    rw [X, X, J, S.comm, e, Env.killing_der_vec, mul_zero, zero_smul, smul_zero, ite_self, add_zero]
  comm_J_J m n A A' u := by
    change S.J m A (S.J n A' u) = S.J n A' (S.J m A u) + S.J (m + n) ⁅A, A'⁆ u + _
    have e : ⁅(Env.mk A 0 : Env hE), (Env.mk A' 0 : Env hE)⁆ = Env.mk ⁅A, A'⁆ 0 := by
      rw [Env.lie_def]
      refine Env.ext (Subtype.ext ?_) (by simp)
      ext z
      simp [delta_apply]
    rw [J, J, J, S.comm, e, Env.killing_der, hn]
    congr 1
    split_ifs
    · rw [← algebraMap_smul K (1 / 24 * _ : ℝ), ← algebraMap_smul K (12 / _ * _ : ℝ), smul_smul,
        smul_smul]
      congr 1
      generalize trace ℝ V ((A : Module.End ℝ V) * A') = t
      rw [show (1 / 24 * (6 * (((26 : ℕ) : ℝ) - 2) / (((26 : ℕ) : ℝ) + 10) * t) : ℝ) = 1 / 6 * t by
          norm_num; ring,
        show (12 / (((26 : ℕ) : ℝ) + 10) * t : ℝ) = 1 / 3 * t by norm_num]
      rw [map_mul, map_mul, map_div₀, map_div₀, map_one, map_ofNat, map_ofNat]
      have : (6 : K) ≠ 0 := by
        have := (map_ne_zero (algebraMap ℝ K)).2 (by norm_num : (6 : ℝ) ≠ 0)
        rwa [map_ofNat] at this
      have : (3 : K) ≠ 0 := by
        have := (map_ne_zero (algebraMap ℝ K)).2 (by norm_num : (3 : ℝ) ≠ 0)
        rwa [map_ofNat] at this
      have : (2 : K) ≠ 0 := by
        have := (map_ne_zero (algebraMap ℝ K)).2 (by norm_num : (2 : ℝ) ≠ 0)
        rwa [map_ofNat] at this
      field_simp
      ring
    · rfl
  X_vac n hn x := S.mode_vac n hn _
  J_vac n hn A := S.mode_vac n hn _

/-! ### Submodules and the invariant form -/

/-- A subspace that is stable under all modes. -/
def AffineModule.Stable (N : Submodule K M) : Prop := ∀ n p u, u ∈ N → S.mode n p u ∈ N

/-- The module is generated by the vacuum, as `V^k(e₆)` and its quotients are. -/
def AffineModule.Generated : Prop := ∀ N : Submodule K M, S.Stable N → S.vac ∈ N → N = ⊤

/-- The invariant bilinear form: `(u_n v, w) = -(v, u_{-n} w)` for the currents `u`. -/
def AffineModule.IsInvariant (F : LinearMap.BilinForm K M) : Prop :=
  ∀ n p u v, F (S.mode n p u) v = -F u (S.mode (-n) p v)

/-- The operator `L_0`: `[L_0, u_n] = -n u_n` and `L_0|0⟩ = 0`. -/
def AffineModule.IsEnergy (D : Module.End K M) : Prop :=
  (∀ n p u, D (S.mode n p u) = S.mode n p (D u) - (n : K) • S.mode n p u) ∧ D S.vac = 0

/-- The radical of a form. -/
def AffineModule.rad (F : LinearMap.BilinForm K M) : Submodule K M := LinearMap.ker
    (LinearMap.flip F)

omit [Algebra ℝ K] [Module ℝ M] [IsScalarTower ℝ K M] in
lemma AffineModule.mem_rad {F : LinearMap.BilinForm K M} {v : M} : v ∈ rad F ↔ ∀ u, F u v = 0 :=
  ⟨fun h u => LinearMap.congr_fun (LinearMap.mem_ker.1 h) u, fun h => LinearMap.ext h⟩

/-- The vectors that come from `v` by linear combinations and by the modes `u_n` with `n < r`. -/
inductive AffineModule.Word (r : ℤ) (v : M) : M → Prop
  | base : Word r v v
  | add {x y : M} : Word r v x → Word r v y → Word r v (x + y)
  | smul (a : K) {x : M} : Word r v x → Word r v (a • x)
  | mode {n : ℤ} (hn : n < r) (p : Env hE) {x : M} : Word r v x → Word r v (S.mode n p x)

variable {S}

lemma AffineModule.Word.zero {r : ℤ} {v : M} : S.Word r v 0 := by
  have := Word.smul (S := S) 0 (Word.base (r := r) (v := v))
  rwa [zero_smul] at this

/-- If the modes `u_n` with `n ≥ r` kill `v`, then the words form a stable subspace. -/
lemma AffineModule.Word.stable {r : ℤ} {v : M} (hv : ∀ n, r ≤ n → ∀ p, S.mode n p v = 0) {x : M}
    (hx : S.Word r v x) : ∀ n p, S.Word r v (S.mode n p x) := by
  induction hx with
  | base =>
    intro n p
    by_cases h : n < r
    · exact .mode h p .base
    · rw [hv n (not_lt.1 h)]; exact .zero
  | add _ _ h h' => intro n p; rw [map_add]; exact (h n p).add (h' n p)
  | smul a _ h => intro n p; rw [map_smul]; exact (h n p).smul a
  | @mode m hm q x hx h =>
    intro n p
    rw [S.comm]
    refine ((Word.mode hm q (h n p)).add (h _ _)).add ?_
    split_ifs
    · rw [← algebraMap_smul K (_ : ℝ) x]; exact (hx.smul _).smul _
    · exact .zero

lemma AffineModule.Word.of_generated (hg : S.Generated) (x : M) : S.Word 0 S.vac x := by
  have := hg
    { carrier := {x | S.Word 0 S.vac x}
      add_mem' := .add
      zero_mem' := .zero
      smul_mem' := fun a _ h => .smul a h }
    (fun n p u hu => Word.stable S.mode_vac hu n p) .base
  exact (this ▸ Submodule.mem_top : x ∈ _)

variable {F : LinearMap.BilinForm K M} (hF : S.IsInvariant F) (hg : S.Generated)

include hF

lemma AffineModule.rad_stable : S.Stable (rad F) := fun n p v hv => mem_rad.2 fun u => by
  have := hF (-n) p u v
  rw [mem_rad.1 hv, neg_neg] at this
  linear_combination this

lemma AffineModule.form_vac_neg {n : ℤ} (hn : n < 0) (p : Env hE) (u : M) :
    F S.vac (S.mode n p u) = 0 := by
  have := hF (-n) p S.vac u
  rw [S.mode_vac _ (by omega), map_zero, LinearMap.zero_apply, neg_neg] at this
  linear_combination this

include hg

/-- A vector is in the radical if it is orthogonal to the vacuum and its positive modes are in the
radical. -/
lemma AffineModule.mem_rad_of_pos {v : M} (h0 : F S.vac v = 0)
    (h : ∀ n, 1 ≤ n → ∀ p, S.mode n p v ∈ rad F) :
    v ∈ rad F := by
  refine mem_rad.2 fun u => ?_
  induction Word.of_generated hg u with
  | base => exact h0
  | add _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  | @mode n hn p x _ _ => rw [hF, mem_rad.1 (h (-n) (by omega) p), neg_zero]

omit hF hg in
/-- A mode shifts the eigenvalues of `L_0`. -/
lemma AffineModule.aeval_mode {D : Module.End K M}
    (hD : ∀ n p u, D (S.mode n p u) = S.mode n p (D u) - (n : K) • S.mode n p u) (n : ℤ)
    (p : Env hE) (x : M) (T : Polynomial K) :
    aeval D (T.comp (Polynomial.X + Polynomial.C (n : K))) (S.mode n p x) =
      S.mode n p (aeval D T x) := by
  have e : aeval D (Polynomial.X + Polynomial.C (n : K)) = D + algebraMap K _ (n : K) := by
    rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
  have hs : SemiconjBy (S.mode n p) D (D + algebraMap K _ (n : K)) := by
    ext u
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply,
      Module.algebraMap_end_apply, hD, sub_add_cancel]
  rw [Polynomial.aeval_comp, e, Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  congr 1
  exact (LinearMap.congr_fun (hs.pow_right j) x).symm

omit hF hg [Algebra ℝ K] [Module ℝ M] [IsScalarTower ℝ K M] in
lemma AffineModule.aeval_mul_zero {D : Module.End K M} {T T' : Polynomial K} {x : M}
    (h : aeval D T x = 0) :
    aeval D (T * T') x = 0 := by
  rw [mul_comm, map_mul, Module.End.mul_apply, h, map_zero]

omit hF hg [Algebra ℝ K] [Module ℝ M] [IsScalarTower ℝ K M] in
lemma AffineModule.aeval_zero_eigen {D : Module.End K M} {x : M} (h : D x = 0) (T : Polynomial K) :
    aeval D T x = T.eval 0 • x := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_eq_single 0]
  · rw [pow_zero, LinearMap.smul_apply, Module.End.one_apply, Polynomial.coeff_zero_eq_eval_zero]
  · intro j _ hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [LinearMap.smul_apply, pow_succ, Module.End.mul_apply, h, map_zero, smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0

omit hF hg in
/-- The words over `v` are sums of eigenvectors of `L_0` with eigenvalues `≥ m`, if `v` has the
eigenvalue `m`: some polynomial in `L_0` without a root in the integers below `m` kills them. -/
lemma AffineModule.Word.exists_poly {D : Module.End K M}
    (hD : ∀ n p u, D (S.mode n p u) = S.mode n p (D u) - (n : K) • S.mode n p u) {r m : ℤ}
    (hr : r ≤ 1) {v x : M} (hv : D v = (m : K) • v) (hx : S.Word r v x) :
    ∃ T : Polynomial K, aeval D T x = 0 ∧ ∀ i : ℤ, i < m → T.eval (i : K) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  induction hx with
  | base =>
    refine ⟨Polynomial.X - Polynomial.C (m : K), ?_, fun i hi => ?_⟩
    · rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, hv,
        Module.algebraMap_end_apply, sub_self]
    · rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact_mod_cast hi.ne
  | add _ _ h h' =>
    obtain ⟨T, h1, h2⟩ := h
    obtain ⟨T', h1', h2'⟩ := h'
    refine ⟨T * T', ?_, fun i hi => ?_⟩
    · rw [map_add, aeval_mul_zero h1, mul_comm, aeval_mul_zero h1', add_zero]
    · rw [Polynomial.eval_mul]; exact mul_ne_zero (h2 i hi) (h2' i hi)
  | smul a _ h =>
    obtain ⟨T, h1, h2⟩ := h
    exact ⟨T, by rw [map_smul, h1, smul_zero], h2⟩
  | @mode n hn p x _ h =>
    obtain ⟨T, h1, h2⟩ := h
    refine ⟨T.comp (Polynomial.X + Polynomial.C (n : K)), ?_, fun i hi => ?_⟩
    · rw [aeval_mode hD, h1, map_zero]
    · rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have := h2 (i + n) (by omega)
      rwa [Int.cast_add] at this

/-- The radical of the invariant form is the largest proper submodule. This is quoted in the paper
as: the radical is the maximal ideal. -/
theorem AffineModule.rad_maximal {D : Module.End K M} (hD : S.IsEnergy D) (h1 : F S.vac S.vac = 1) :
    S.Stable (rad F) ∧ (∀ u ∈ rad F, D u ∈ rad F) ∧ S.vac ∉ rad F ∧
      ∀ N : Submodule K M, S.Stable N → (∀ u ∈ N, D u ∈ N) → S.vac ∉ N → N ≤ rad F := by
  have hvD : ∀ v, F S.vac (D v) = 0 := fun v => by
    induction Word.of_generated hg v with
    | base => rw [hD.2, map_zero]
    | add _ _ h h' => rw [map_add, map_add, h, h', add_zero]
    | smul a _ h => rw [map_smul, map_smul, h, smul_zero]
    | @mode n hn p x _ _ =>
      rw [hD.1, map_sub, map_smul, form_vac_neg hF hn, form_vac_neg hF hn, smul_zero, sub_zero]
  have hadj : ∀ u v, F u (D v) = F (D u) v := fun u => by
    induction Word.of_generated hg u with
    | base => intro v; rw [hvD, hD.2, map_zero, LinearMap.zero_apply]
    | add _ _ h h' =>
      intro v; rw [map_add, LinearMap.add_apply, h, h', map_add, map_add, LinearMap.add_apply]
    | smul a _ h =>
      intro v; rw [map_smul, LinearMap.smul_apply, h, map_smul, map_smul, LinearMap.smul_apply]
    | @mode n hn p x _ h =>
      intro v
      have e := hD.1 (-n) p v
      have e' : S.mode (-n) p (D v) = D (S.mode (-n) p v) - (n : K) • S.mode (-n) p v := by
        rw [e]; push_cast; module
      rw [hF, e', map_sub, h, map_smul, hD.1, map_sub, LinearMap.sub_apply, hF, map_smul,
        LinearMap.smul_apply, hF, smul_eq_mul, smul_eq_mul]
      ring
  refine ⟨rad_stable hF, fun u hu => mem_rad.2 fun v => by rw [hadj, mem_rad.1 hu], fun h => ?_,
    fun N hN hND hv v hvN => mem_rad.2 fun u => ?_⟩
  · have := mem_rad.1 h S.vac
    rw [h1] at this
    exact one_ne_zero this
  · have hT : ∀ T : Polynomial K, ∀ v ∈ N, aeval D T v ∈ N := fun T v hv => by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [LinearMap.smul_apply]
      refine Submodule.smul_mem _ _ ?_
      clear * - hND hv
      induction j with
      | zero => exact hv
      | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hND _ ih
    have hdec : ∀ v, ∃ (c : K) (v' : M) (T : Polynomial K), v = c • S.vac + v' ∧ F S.vac v' = 0 ∧
        aeval D T v' = 0 ∧ T.eval 0 ≠ 0 := fun v => by
      induction Word.of_generated hg v with
      | base => exact ⟨1, 0, 1, by simp, by simp, by simp, by simp⟩
      | add _ _ h h' =>
        obtain ⟨c, v', T, e1, e2, e3, e4⟩ := h
        obtain ⟨c', w', T', e1', e2', e3', e4'⟩ := h'
        refine ⟨c + c', v' + w', T * T', by rw [e1, e1']; module,
          by rw [map_add, e2, e2', add_zero], ?_,
          by rw [Polynomial.eval_mul]; exact mul_ne_zero e4 e4'⟩
        rw [map_add, aeval_mul_zero e3, mul_comm, aeval_mul_zero e3', add_zero]
      | smul a _ h =>
        obtain ⟨c, v', T, e1, e2, e3, e4⟩ := h
        exact ⟨a * c, a • v', T, by rw [e1]; module, by rw [map_smul, e2, smul_zero],
          by rw [map_smul, e3, smul_zero], e4⟩
      | @mode n hn p x hx _ =>
        obtain ⟨T, h1, h2⟩ := Word.exists_poly (m := 0) hD.1 zero_le_one
          (by rw [hD.2, Int.cast_zero, zero_smul]) hx
        refine ⟨0, S.mode n p x, T.comp (Polynomial.X + Polynomial.C (n : K)), by simp,
          form_vac_neg hF hn p x, ?_, ?_⟩
        · rw [aeval_mode hD.1, h1, map_zero]
        · rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
            zero_add]
          exact h2 n hn
    have hvac : ∀ v ∈ N, F S.vac v = 0 := fun v hvN => by
      obtain ⟨c, v', T, e1, e2, e3, e4⟩ := hdec v
      have e6 := hT T v hvN
      rw [e1, map_add, e3, add_zero, map_smul, aeval_zero_eigen hD.2, smul_smul] at e6
      by_cases hc : c = 0
      · rw [e1, hc, zero_smul, zero_add, e2]
      · exact absurd ((Submodule.smul_mem_iff _ (mul_ne_zero hc e4)).1 e6) hv
    induction Word.of_generated hg u generalizing v with
    | base => exact hvac v hvN
    | add _ _ h h' => rw [map_add, LinearMap.add_apply, h _ hvN, h' _ hvN, add_zero]
    | smul a _ h => rw [map_smul, LinearMap.smul_apply, h _ hvN, smul_zero]
    | @mode n hn p x _ h => rw [hF, h _ (hN _ _ _ hvN), neg_zero]

end AffineModuleDecls

end

end Albert27
