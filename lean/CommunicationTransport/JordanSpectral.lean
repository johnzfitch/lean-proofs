/-
"Beyond the Communication Map", Section 3.1 and Theorem 4.1 for a general Euclidean Jordan algebra:
the spectral theorem, the cone and the square root.

`J` is a finite-dimensional real Jordan algebra with an associative positive definite trace form
`tr(x ∘ y)`; simplicity is not used. The powers of `x` are associative because every `L_{x^k}` is a
polynomial in the commuting operators `L_x` and `L_{x²}`. `L_x` is symmetric for the
trace form, hence diagonalizable, so `p(x)` depends only on the values of the polynomial `p` on the
eigenvalues of `L_x`. This gives a functional calculus `fc x f`, and with the
functions that are `1` at one point and `0` elsewhere the spectral idempotents of `x`.
-/
import CommunicationTransport.JordanLift
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace CommunicationTransport

open Finset Polynomial

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]

/-! ### Powers -/

/-- The value of a polynomial at `x`: `p(x) = p(L_x) e`. -/
noncomputable def Jordan.ev (x : J) : ℝ[X] →ₗ[ℝ] J where
  toFun p := aeval (L x) p 1
  map_add' p q := by simp
  map_smul' c p := by simp

lemma Jordan.ev_apply (x : J) (p : ℝ[X]) : ev x p = aeval (L x) p 1 := rfl

lemma Jordan.ev_one (x : J) : ev x 1 = 1 := by simp [ev_apply]

lemma Jordan.ev_X (x : J) : ev x X = x := by simp [ev_apply, L_apply]

/-- A polynomial in `L_x` acts on an eigenvector by its value at the eigenvalue. -/
lemma Jordan.aeval_eigen {x v : J} {γ : ℝ} (h : x * v = γ • v) (p : ℝ[X]) :
    aeval (L x) p v = p.eval γ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial k a =>
    have hk : ∀ k : ℕ, (L x ^ k) v = γ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, L_apply, h, smul_smul, pow_succ]
    rw [aeval_monomial, Module.End.mul_apply, hk, eval_monomial, Module.algebraMap_end_apply,
      smul_smul]

section Jordan
variable [IsCommJordan J]

/-- The operator form of the linearized Jordan identity. -/
lemma Jordan.L_triple (b c d : J) : L (b * c * d) = L (b * c) * L d + L (b * d) * L c +
    L (c * d) * L b - L b * L d * L c - L c * L d * L b := by
  ext a
  have h := linearized a b c d
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, L_apply]
  rw [mul_comm (b * c * d) a, mul_comm d a, mul_comm (b * d) (c * a), mul_comm (c * d) (b * a),
    mul_comm d (c * a), mul_comm d (b * a), mul_comm b a]
  linear_combination (norm := module) h

/-- An operator that commutes with `L_x` and `L_{x²}` commutes with all `L_{p(x)}`. -/
lemma Jordan.commute_L_ev {T : Module.End ℝ J} {x : J} (h1 : Commute T (L x))
    (h2 : Commute T (L (x * x))) (p : ℝ[X]) : Commute T (L (ev x p)) := by
  have hk : ∀ k : ℕ, Commute T (L ((L x ^ k) 1)) ∧ Commute T (L ((L x ^ (k + 1)) 1)) := by
    intro k
    induction k with
    | zero =>
      have e : L (1 : J) = 1 := by ext y; simp [L_apply]
      exact ⟨by simp [e], by simpa [L_apply] using h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      set y := (L x ^ k) 1
      have e1 : (L x ^ (k + 1)) 1 = y * x := by
        rw [pow_succ', Module.End.mul_apply, L_apply, mul_comm]
      have e2 : (L x ^ (k + 1 + 1)) 1 = y * x * x := by
        rw [pow_succ', Module.End.mul_apply, L_apply, e1, mul_comm]
      rw [e1] at ih
      rw [e2, L_triple]
      exact (((((ih.2.mul_right h1).add_right (ih.2.mul_right h1)).add_right
        (h2.mul_right ih.1)).sub_right ((ih.1.mul_right h1).mul_right h1)).sub_right
        ((h1.mul_right h1).mul_right ih.1))
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact hp.add_right hq
  | monomial k a =>
    have : ev x (monomial k a) = a • (L x ^ k) 1 := by
      rw [ev_apply, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    rw [this, map_smul]
    exact (hk k).1.smul_right a

/-- Power associativity: `(pq)(x) = p(x) ∘ q(x)`. -/
theorem Jordan.ev_mul (x : J) (p q : ℝ[X]) : ev x (p * q) = ev x p * ev x q := by
  have h0 : Commute (L x) (L (x * x)) := by
    have h := L_cyclic x x x
    have h' : (3 : ℝ) • (L x * L (x * x) - L (x * x) * L x) = 0 := by
      linear_combination (norm := module) h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_left (by norm_num))
  have h1 : Commute (L x) (L (ev x q)) := commute_L_ev (Commute.refl _) h0 q
  have h2 : Commute (aeval (L x) p) (L (ev x q)) := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add]; exact hp.add_left hr
    | monomial k a =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_left a _).mul_left (h1.pow_left k)
  have h3 := LinearMap.congr_fun h2.eq 1
  rw [Module.End.mul_apply, Module.End.mul_apply, L_apply, L_apply, mul_one] at h3
  rw [ev_apply, map_mul, Module.End.mul_apply, ← ev_apply, h3, mul_comm, ev_apply x p]

end Jordan

/-! ### The functional calculus -/

variable [FiniteDimensional ℝ J] {tr : J →ₗ[ℝ] ℝ}

/-- The eigenvalues of `L_x`. -/
noncomputable def Jordan.eig (x : J) : Finset ℝ :=
  (Module.End.finite_hasEigenvalue (L x)).toFinset

lemma Jordan.mem_eig {x : J} {γ : ℝ} : γ ∈ eig x ↔ ∃ v, v ≠ 0 ∧ x * v = γ • v := by
  rw [eig, Set.Finite.mem_toFinset]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, Module.End.mem_eigenspace_iff.1 hv.1⟩
  · rintro ⟨v, hv0, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩

/-- `L_x` is symmetric for the trace form, so its eigenspaces span `J`. -/
lemma Jordan.iSup_eigenspace (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) :
    ⨆ γ, Module.End.eigenspace (L x) γ = ⊤ := by
  let core : InnerProductSpace.Core ℝ J :=
    { inner := fun x y => tr (x * y)
      conj_inner_symm := fun x y => by simp [mul_comm]
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · simpa using (hpos x hx).le
      add_left := fun x y z => by simp [add_mul]
      smul_left := fun x y r => by simp [smul_mul_assoc]
      definite := fun x hx => by
        by_contra hne
        exact (hpos x hne).ne' hx }
  let : NormedAddCommGroup J := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ J := InnerProductSpace.ofCore core.toCore
  have hs : LinearMap.IsSymmetric (L x) := by
    intro y z
    change tr (x * y * z) = tr (y * (x * z))
    rw [mul_comm x y, htr]
  have h := hs.orthogonalComplement_iSup_eigenspaces_eq_bot
  exact Submodule.orthogonal_eq_bot_iff.1 h

/-- `p(x)` depends only on the values of `p` on the eigenvalues of `L_x`. -/
lemma Jordan.ev_congr (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) {p q : ℝ[X]}
    (h : ∀ γ ∈ eig x, p.eval γ = q.eval γ) : ev x p = ev x q := by
  have h1 : (⊤ : Submodule ℝ J) ≤ LinearMap.eqLocus (aeval (L x) p) (aeval (L x) q) := by
    rw [← iSup_eigenspace htr hpos x]
    refine iSup_le fun γ v hv => ?_
    rw [LinearMap.mem_eqLocus]
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv' : x * v = γ • v := Module.End.mem_eigenspace_iff.1 hv
      rw [aeval_eigen hv', aeval_eigen hv', h γ (mem_eig.2 ⟨v, hv0, hv'⟩)]
  exact h1 (Submodule.mem_top (x := (1 : J)))

/-- The functional calculus: `f(x)` is `p(x)` for a polynomial `p` that agrees with `f` on the
eigenvalues of `L_x`. -/
noncomputable def Jordan.fc (x : J) (f : ℝ → ℝ) : J := ev x (Lagrange.interpolate (eig x) id f)

lemma Jordan.eval_interp (x : J) (f : ℝ → ℝ) {γ : ℝ} (h : γ ∈ eig x) :
    (Lagrange.interpolate (eig x) id f).eval γ = f γ :=
  Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn h

lemma Jordan.fc_eq_ev (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) {f : ℝ → ℝ} {p : ℝ[X]}
    (h : ∀ γ ∈ eig x, f γ = p.eval γ) : fc x f = ev x p :=
  ev_congr htr hpos x fun γ hγ => by rw [eval_interp x f hγ, h γ hγ]

lemma Jordan.fc_congr (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) {f g : ℝ → ℝ}
    (h : ∀ γ ∈ eig x, f γ = g γ) : fc x f = fc x g :=
  fc_eq_ev htr hpos x fun γ hγ => by rw [h γ hγ, eval_interp x g hγ]

lemma Jordan.fc_mul [IsCommJordan J] (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) (f g : ℝ → ℝ) :
    fc x f * fc x g = fc x fun γ => f γ * g γ := by
  rw [fc, fc, ← ev_mul]
  exact (fc_eq_ev htr hpos x fun γ hγ => by rw [eval_mul, eval_interp x f hγ,
    eval_interp x g hγ]).symm

lemma Jordan.fc_one (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) : fc x (fun _ => 1) = 1 := by
  rw [fc_eq_ev htr hpos x (p := 1) fun γ _ => by simp, ev_one]

lemma Jordan.fc_id (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) : fc x (fun γ => γ) = x := by
  rw [fc_eq_ev htr hpos x (p := X) fun γ _ => by simp, ev_X]

lemma Jordan.fc_smul (x : J) (c : ℝ) (f : ℝ → ℝ) : fc x (fun γ => c * f γ) = c • fc x f := by
  rw [fc, fc, ← map_smul, ← map_smul]; rfl

/-! ### The spectral idempotents -/

/-- The spectral idempotent of `x` for the value `γ`. It is `0` if `γ` is not an eigenvalue. -/
noncomputable def Jordan.specIdem (x : J) (γ : ℝ) : J := fc x fun t => if t = γ then 1 else 0

/-- The eigenvalues of `x`: the values with a nonzero spectral idempotent. -/
noncomputable def Jordan.specSet (x : J) : Finset ℝ := by
  classical exact (eig x).filter fun γ => specIdem x γ ≠ 0

/-- `f(x) = ∑ f(γ) E_γ` over the eigenvalues of `x`. -/
theorem Jordan.fc_eq_sum (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) (f : ℝ → ℝ) :
    fc x f = ∑ γ ∈ specSet x, f γ • specIdem x γ := by
  classical
  have h1 : fc x f = ∑ γ ∈ eig x, f γ • specIdem x γ := by
    rw [fc_eq_ev htr hpos x (p := ∑ γ ∈ eig x, f γ • Lagrange.interpolate (eig x) id
      fun t => if t = γ then 1 else 0)]
    · rw [map_sum]
      exact sum_congr rfl fun γ _ => by rw [map_smul]; rfl
    · intro γ hγ
      rw [eval_finsetSum, sum_eq_single_of_mem γ hγ]
      · rw [eval_smul, eval_interp x _ hγ]; simp
      · intro δ _ hne
        rw [eval_smul, eval_interp x _ hγ, ite_eq_right hne.symm, smul_zero]
  rw [h1, specSet, sum_filter_of_ne]
  intro γ _ h h0
  exact h (by rw [h0, smul_zero])

/-- The spectral theorem for a Euclidean Jordan algebra: `x = ∑ γ E_γ` over the eigenvalues of `x`,
and the `E_γ` are nonzero orthogonal idempotents with sum `e`. -/
theorem Jordan.spectral_theorem [IsCommJordan J]
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) :
    ∑ γ ∈ specSet x, γ • specIdem x γ = x ∧ ∑ γ ∈ specSet x, specIdem x γ = 1 ∧
    (∀ γ, specIdem x γ * specIdem x γ = specIdem x γ) ∧
    (∀ γ δ, γ ≠ δ → specIdem x γ * specIdem x δ = 0) ∧
    ∀ γ ∈ specSet x, specIdem x γ ≠ 0 := by
  classical
  refine ⟨?_, ?_, fun γ => ?_, fun γ δ h => ?_, fun γ h => (mem_filter.1 h).2⟩
  · rw [← fc_eq_sum htr hpos x fun γ => γ, fc_id htr hpos]
  · have h := fc_eq_sum htr hpos x fun _ => 1
    rw [fc_one htr hpos] at h
    simpa using h.symm
  · rw [specIdem, fc_mul htr hpos]
    exact congrArg _ (funext fun t => by split_ifs <;> simp)
  · rw [specIdem, specIdem, fc_mul htr hpos]
    have : (fun t => (if t = γ then (1 : ℝ) else 0) * if t = δ then 1 else 0) = fun _ => 0 := by
      ext t
      by_cases h1 : t = γ
      · rw [ite_eq_right (h1 ▸ h : ¬t = δ), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [this, fc_eq_sum htr hpos]
    simp

lemma Jordan.specIdem_ne_zero {x : J} {γ : ℝ} (h : γ ∈ specSet x) : specIdem x γ ≠ 0 := by
  classical exact (mem_filter.1 h).2

/-- `E_γ` is an eigenvector: `x E_γ = γ E_γ`. -/
lemma Jordan.mul_specIdem [IsCommJordan J] (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) (γ : ℝ) :
    x * specIdem x γ = γ • specIdem x γ := by
  have h1 : x * specIdem x γ = fc x (fun t => t) * specIdem x γ := by rw [fc_id htr hpos]
  rw [h1, specIdem, fc_mul htr hpos, ← fc_smul]
  refine congrArg _ (funext fun t => ?_)
  by_cases h : t = γ
  · rw [h]
  · rw [ite_eq_right h, mul_zero, mul_zero]

/-- The functional calculus in any complete system of orthogonal idempotents. -/
theorem Jordan.fc_of_system {ι : Type*} {s : Finset ι} {E : ι → J} {γ : ι → ℝ}
    (h1 : ∑ i ∈ s, E i = 1) (hi : ∀ i ∈ s, E i * E i = E i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i * E j = 0) (f : ℝ → ℝ) :
    fc (∑ i ∈ s, γ i • E i) f = ∑ i ∈ s, f (γ i) • E i := by
  set x := ∑ i ∈ s, γ i • E i with hx
  have h2 : ∀ i ∈ s, x * E i = γ i • E i := by
    intro i hi'
    rw [hx, sum_mul, sum_eq_single_of_mem i hi']
    · rw [smul_mul_assoc, hi i hi']
    · intro j hj hji
      rw [smul_mul_assoc, ho j hj i hi' hji, smul_zero]
  rw [fc, ev_apply, ← h1, map_sum]
  refine sum_congr rfl fun i hi' => ?_
  rw [aeval_eigen (h2 i hi')]
  by_cases h0 : E i = 0
  · simp [h0]
  · rw [eval_interp x f (mem_eig.2 ⟨E i, h0, h2 i hi'⟩)]

/-- Uniqueness in the spectral theorem: if `x = ∑ γ_i E_i` with different `γ_i` and a complete
system of nonzero orthogonal idempotents `E_i`, then the `γ_i` are the eigenvalues of `x` and the
`E_i` its spectral idempotents. -/
theorem Jordan.spectral_unique {ι : Type*} {s : Finset ι} {E : ι → J} {γ : ι → ℝ}
    (h1 : ∑ i ∈ s, E i = 1) (hi : ∀ i ∈ s, E i * E i = E i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i * E j = 0) (h0 : ∀ i ∈ s, E i ≠ 0)
    (hγ : ∀ i ∈ s, ∀ j ∈ s, γ i = γ j → i = j) :
    (∀ i ∈ s, specIdem (∑ i ∈ s, γ i • E i) (γ i) = E i) ∧
    ∀ t, t ∈ specSet (∑ i ∈ s, γ i • E i) ↔ ∃ i ∈ s, γ i = t := by
  classical
  have h2 : ∀ t, specIdem (∑ i ∈ s, γ i • E i) t =
      ∑ i ∈ s, (if γ i = t then (1 : ℝ) else 0) • E i := fun t => fc_of_system h1 hi ho _
  have h3 : ∀ i ∈ s, specIdem (∑ i ∈ s, γ i • E i) (γ i) = E i := by
    intro i hi'
    rw [h2, sum_eq_single_of_mem i hi', ite_eq_left rfl, one_smul]
    intro j hj hji
    rw [ite_eq_right fun h => hji (hγ j hj i hi' h), zero_smul]
  refine ⟨h3, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · by_contra! hne
    refine (mem_filter.1 ht).2 ?_
    rw [h2]
    exact sum_eq_zero fun i hi' => by rw [ite_eq_right (hne i hi'), zero_smul]
  · rintro ⟨i, hi', rfl⟩
    refine mem_filter.2 ⟨mem_eig.2 ⟨E i, h0 i hi', ?_⟩, by rw [h3 i hi']; exact h0 i hi'⟩
    rw [sum_mul, sum_eq_single_of_mem i hi']
    · rw [smul_mul_assoc, hi i hi']
    · intro j hj hji
      rw [smul_mul_assoc, ho j hj i hi' hji, smul_zero]

end CommunicationTransport
