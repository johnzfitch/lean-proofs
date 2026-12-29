/-
"The Triple Coincidence at c = 26", Section 8.6: vertex subalgebras of the Fock space, and the modes
of the quadratic states `x_p · x_q = ∑ᵢ a^i_{-p} a^i_{-q} 1`.

The modes of `x_p · x_1` for all `p` are combinations of the operators `:a_j · a_l:` with
coefficients that are polynomials in `j`. So a subspace that is closed under these modes is closed
under every single operator `:a_j · a_l:` (`mem_of_modes`): the products with `x_p · x_q`, the
polarizations `x_p · ∂_q` and the Laplacians `∂_p · ∂_q`. This is how the theorem of Section 8.6 is
reduced to a statement on polynomials.
-/
import TripleCoincidence.Fock
import Mathlib.LinearAlgebra.Lagrange

namespace TripleCoincidence

open MvPolynomial

variable {ι k : Type*} [Field k]

/-! ### Interpolation -/

/-- If a subspace contains all the sums `∑ₐ t(a)^r w(a)` with distinct nodes `t(a)`, it contains
each `w(a)`. -/
lemma mem_of_powers {A E : Type*} [AddCommGroup E] [Module k E] (U : Submodule k E) (s : Finset A)
    (t : A → k) (ht : Set.InjOn t s) (w : A → E) (h : ∀ r : ℕ, ∑ a ∈ s, t a ^ r • w a ∈ U) {a : A}
    (ha : a ∈ s) : w a ∈ U := by
  classical
  have h1 : ∀ P : Polynomial k, ∑ b ∈ s, P.eval (t b) • w b ∈ U := fun P => by
    have : ∑ b ∈ s, P.eval (t b) • w b =
        ∑ r ∈ P.support, P.coeff r • ∑ b ∈ s, t b ^ r • w b := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_smul]
    rw [this]
    exact U.sum_mem fun r _ => U.smul_mem _ (h r)
  have h2 := h1 (Lagrange.basis s t a)
  rw [Finset.sum_eq_single_of_mem a ha] at h2
  · rwa [Lagrange.eval_basis_self ht ha, one_smul] at h2
  · intro b hb hba
    rw [Lagrange.eval_basis_of_ne (Ne.symm hba) hb, zero_smul]

/-- The value at `p` of the binomial polynomial of degree `p`, at the node `J` for a creation
operator and at the node `-m-2` for an annihilation operator. -/
def binPoly (k : Type*) [Field k] (p : ℕ) : ℕ ⊕ ℕ → k
  | .inl J => J.choose p
  | .inr m => (-1) ^ p * (m + 1 + p).choose p

/-- The nodes `J` and `-m-2`. -/
def node (k : Type*) [Field k] : ℕ ⊕ ℕ → k
  | .inl J => J
  | .inr m => -m - 2

lemma node_injective [CharZero k] : Function.Injective (node k) := by
  have h : ∀ J m : ℕ, (J : k) ≠ -m - 2 := fun J m h => by
    have : ((J + m + 2 : ℕ) : k) = 0 := by push_cast; rw [h]; ring
    exact absurd (Nat.cast_eq_zero.1 this) (by omega)
  rintro (J | m) (J' | m') e
  · exact congrArg _ (Nat.cast_injective e)
  · exact absurd e (h _ _)
  · exact absurd e.symm (h _ _)
  · have : (m : k) = m' := by
      change -(m : k) - 2 = -m' - 2 at e
      linear_combination -e
    exact congrArg _ (Nat.cast_injective this)

lemma node_mul_binPoly (p : ℕ) (a : ℕ ⊕ ℕ) :
    node k a * binPoly k p a = (p + 1) * binPoly k (p + 1) a + p * binPoly k p a := by
  rcases a with J | m
  · change (J : k) * J.choose p = (p + 1) * J.choose (p + 1) + p * J.choose p
    rcases le_or_gt p J with h | h
    · have := Nat.choose_succ_right_eq J p
      have h1 : ((J.choose (p + 1) * (p + 1) : ℕ) : k) = (J.choose p * (J - p) : ℕ) := by rw [this]
      push_cast [Nat.cast_sub h] at h1
      linear_combination -h1
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · change (-(m : k) - 2) * ((-1) ^ p * (m + 1 + p).choose p) =
      (p + 1) * ((-1) ^ (p + 1) * (m + 1 + (p + 1)).choose (p + 1)) +
        p * ((-1) ^ p * (m + 1 + p).choose p)
    have := Nat.add_one_mul_choose_eq (m + 1 + p) p
    have h1 : (((m + 1 + p + 1) * (m + 1 + p).choose p : ℕ) : k) =
        ((m + 1 + p + 1).choose (p + 1) * (p + 1) : ℕ) := by rw [this]
    push_cast at h1
    rw [show m + 1 + (p + 1) = m + 1 + p + 1 by ring, pow_succ]
    linear_combination -(-1) ^ p * h1

/-- Interpolation with the binomial polynomials. -/
lemma mem_of_binPoly [CharZero k] {E : Type*} [AddCommGroup E] [Module k E] (U : Submodule k E)
    (s : Finset (ℕ ⊕ ℕ)) (w : ℕ ⊕ ℕ → E) (h : ∀ p : ℕ, ∑ a ∈ s, binPoly k p a • w a ∈ U) {a : ℕ ⊕ ℕ}
    (ha : a ∈ s) : w a ∈ U := by
  refine mem_of_powers U s (node k) (node_injective.injOn) w (fun r => ?_) ha
  have h1 : ∀ r p : ℕ, ∑ a ∈ s, (node k a ^ r * binPoly k p a) • w a ∈ U := by
    intro r
    induction r with
    | zero => intro p; simpa using h p
    | succ r ih =>
      intro p
      have : ∑ a ∈ s, (node k a ^ (r + 1) * binPoly k p a) • w a =
          ((p : k) + 1) • ∑ a ∈ s, (node k a ^ r * binPoly k (p + 1) a) • w a +
            (p : k) • ∑ a ∈ s, (node k a ^ r * binPoly k p a) • w a := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [pow_succ, mul_assoc, node_mul_binPoly]; ring
      rw [this]
      exact U.add_mem (U.smul_mem _ (ih _)) (U.smul_mem _ (ih _))
  have h2 := h1 r 0
  have h3 : ∀ a, binPoly k 0 a = 1 := by
    rintro (J | m) <;> simp [binPoly]
  simpa only [h3, mul_one] using h2

/-! ### Vertex subalgebras -/

/-- A vertex subalgebra of the Fock space: a subspace that contains the vacuum and is closed under
all products `u_(n) v`. -/
structure IsVertexSubalgebra (U : Submodule k (Fock ι k)) : Prop where
  vacuum : 1 ∈ U
  nprod_mem : ∀ u ∈ U, ∀ v ∈ U, ∀ n, nprod n u v ∈ U

/-- The vertex subalgebra generated by a set of states: the smallest one that contains it. -/
noncomputable def generated (S : Set (Fock ι k)) : Submodule k (Fock ι k) :=
  sInf {U | IsVertexSubalgebra U ∧ S ⊆ U}

lemma subset_generated (S : Set (Fock ι k)) : S ⊆ generated S := fun _ hx =>
  Submodule.mem_sInf.2 fun _ hU => hU.2 hx

theorem generated_isVertexSubalgebra (S : Set (Fock ι k)) :
    IsVertexSubalgebra (generated S) where
  vacuum := Submodule.mem_sInf.2 fun _ hU => hU.1.vacuum
  nprod_mem u hu v hv n := Submodule.mem_sInf.2 fun U hU =>
    hU.1.nprod_mem u (Submodule.mem_sInf.1 hu U hU) v (Submodule.mem_sInf.1 hv U hU) n

lemma generated_le {S : Set (Fock ι k)} {U : Submodule k (Fock ι k)} (hU : IsVertexSubalgebra U)
    (h : S ⊆ U) : generated S ≤ U := sInf_le ⟨hU, h⟩

/-! ### The modes of the quadratic states -/

variable [Fintype ι]

/-- The state `x_{p+1} · x_{q+1} = ∑ᵢ a^i_{-p-1} a^i_{-q-1} 1`. -/
noncomputable def dot (ι k : Type*) [Field k] [Fintype ι] (p q : ℕ) : Fock ι k :=
  ∑ i, X (i, p) * X (i, q)

lemma dot_comm (p q : ℕ) : dot ι k p q = dot ι k q p :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The polarization `x_{p+1} · ∂_{q+1}`. -/
noncomputable def pol (p q : ℕ) : Fock ι k →ₗ[k] Fock ι k :=
  ∑ i, (LinearMap.mulLeft k (X (i, p))).comp (pderiv (i, q)).toLinearMap

/-- The Laplacian `∂_{p+1} · ∂_{q+1}`. -/
noncomputable def lap (p q : ℕ) : Fock ι k →ₗ[k] Fock ι k :=
  ∑ i, (pderiv (i, p)).toLinearMap.comp (pderiv (i, q)).toLinearMap

lemma pol_apply (p q : ℕ) (v : Fock ι k) : pol p q v = ∑ i, X (i, p) * pderiv (i, q) v := by
  rw [pol, LinearMap.sum_apply]; rfl

lemma lap_apply (p q : ℕ) (v : Fock ι k) :
    lap p q v = ∑ i, pderiv (i, p) (pderiv (i, q) v) := by
  rw [lap, LinearMap.sum_apply]; rfl

/-- The operator `:a_{-J-1} · a_{J-s-1}:` at the node `J`, and `:a_{m+1} · a_{-m-s-3}:` at the
node `-m-2`. -/
noncomputable def term (s : ℤ) (v : Fock ι k) : ℕ ⊕ ℕ → Fock ι k
  | .inl J => ∑ i, X (i, J) * mode i (J - s - 1) v
  | .inr m => (m + 1 : k) • ∑ i, mode i (-m - s - 3) (pderiv (i, m) v)

omit [Fintype ι] in
lemma mode_eq_zero {M : ℕ} {v : Fock ι k} {i : ι} (hM : ∀ m, M ≤ m → pderiv (i, m) v = 0) {m : ℤ}
    (hm : (M : ℤ) < m) : mode i m v = 0 := by
  rw [mode_of_nonneg i (by omega), hM _ (by omega), smul_zero]

/-- The modes of `x_{p+1} · x_1`, as sums of the operators `:a_j · a_l:`. -/
theorem nprod_dot (p : ℕ) (n : ℤ) {v : Fock ι k} {M : ℕ}
    (hM : ∀ i m, M ≤ m → pderiv (i, m) v = 0) {K : ℕ} (hK : (M : ℤ) + p - n + 1 ≤ K) :
    nprod n (dot ι k p 0) v = ∑ a ∈ (Finset.range (K + p)).disjSum (Finset.range M),
      binPoly k p a • term (p - n - 1) v a := by
  rw [Finset.sum_disjSum, nprod_apply, dot, _root_.map_sum, LinearMap.sum_apply]
  rw [HahnSeries.coeff_sum]
  have h1 : ∀ i, (Y (X (i, p) * X (i, 0)) v).coeff (-n - 1) = _ := fun i =>
    coeff_Y_X_mul (i, p) (X (i, 0)) (hM i) (-n - 1) (K := K) fun j hj => by
      rw [coeff_Y_X]
      exact mode_eq_zero (hM i) (by omega)
  simp only [h1, coeff_Y_X, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, add_comm K p, Finset.sum_range_add]
    symm
    rw [Finset.sum_eq_zero, zero_add]
    · symm
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = ((p + j).choose p : k) • ∑ i, X (i, p + j) * mode i (((p + j : ℕ) : ℤ) - _ - 1) v
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, _root_.map_natCast, add_comm p j, mul_assoc]
      congr 4
      push_cast; ring
    · intro j hj
      change (j.choose p : k) • _ = 0
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj), Nat.cast_zero, zero_smul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    change _ = ((-1) ^ p * ((m + 1 + p).choose p : k)) • ((m + 1 : k) • _)
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cof]
    congr 2
    ring_nf

/-- A subspace that contains the modes of all the states `x_p · x_1` on `v` contains the products of
`v` with the `x_p · x_q`, and the values of the polarizations and of the Laplacians on `v`. -/
theorem mem_of_modes [CharZero k] (U : Submodule k (Fock ι k)) {v : Fock ι k}
    (h : ∀ (p : ℕ) (n : ℤ), nprod n (dot ι k p 0) v ∈ U) (p q : ℕ) :
    dot ι k p q * v ∈ U ∧ pol p q v ∈ U ∧ lap p q v ∈ U := by
  obtain ⟨M, hM⟩ := exists_bound v
  have hM' : ∀ {M'}, M ≤ M' → ∀ i m, M' ≤ m → pderiv (i, m) v = 0 := fun h i m hm =>
    hM i m (h.trans hm)
  have key : ∀ (s : ℤ) (a : ℕ ⊕ ℕ), term s v a ∈ U := by
    intro s a
    -- a range that contains the node `a`
    obtain ⟨L, hL⟩ : ∃ L : ℕ, a ∈ (Finset.range L).disjSum (Finset.range L) := by
      rcases a with J | m
      · exact ⟨J + 1, by simp⟩
      · exact ⟨m + 1, by simp⟩
    set M' := M + L
    set K := (M' + s + 2).toNat + L
    refine mem_of_binPoly U ((Finset.range K).disjSum (Finset.range M')) (term s v) (fun p => ?_) ?_
    · have h2 := h p (p - s - 1)
      rw [nprod_dot p _ (hM' (M' := M') (by omega)) (K := K) (by omega)] at h2
      rw [show (p : ℤ) - (p - s - 1) - 1 = s by ring] at h2
      refine (congrArg (· ∈ U) ?_).mp h2
      rw [Finset.sum_disjSum, Finset.sum_disjSum]
      congr 1
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
      have h3 : term s v (.inl j) = 0 := Finset.sum_eq_zero fun i _ => by
        rw [Finset.mem_range] at hj
        rw [mode_eq_zero (hM' (M' := M') (by omega) i) (by omega), mul_zero]
      rw [h3, smul_zero]
    · rcases a with J | m
      · simp at hL ⊢; omega
      · simp at hL ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 := key (p + q) (.inl p)
    refine (congrArg (· ∈ U) ?_).mp h1
    change ∑ i, X (i, p) * mode i (p - (p + q) - 1) v = _
    rw [dot, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mode_of_neg i (by omega),
      show (-((p : ℤ) - (p + q) - 1) - 1).toNat = q by omega, mul_assoc]
  · have h1 := key (p - q - 2) (.inl p)
    have h2 : term (p - q - 2) v (.inl p) = (q + 1 : k) • pol p q v := by
      change ∑ i, X (i, p) * mode i (p - (p - q - 2) - 1) v = _
      rw [pol_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mode_of_nonneg i (by omega),
        show ((p : ℤ) - (p - q - 2) - 1 - 1).toNat = q by omega, mul_smul_comm]
      congr 1; push_cast; ring
    rw [h2] at h1
    exact (U.smul_mem_iff (Nat.cast_add_one_ne_zero q)).1 h1
  · have h1 := key (-p - q - 4) (.inr q)
    have h2 : term (-p - q - 4) v (.inr q) = ((q + 1) * (p + 1) : k) • lap p q v := by
      change (q + 1 : k) • ∑ i, mode i (-q - (-p - q - 4) - 3) (pderiv (i, q) v) = _
      rw [lap_apply, mul_smul]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mode_of_nonneg i (by omega),
        show (-(q : ℤ) - (-p - q - 4) - 3 - 1).toNat = p by omega]
      congr 1; push_cast; ring
    rw [h2] at h1
    exact (U.smul_mem_iff (mul_ne_zero (Nat.cast_add_one_ne_zero q)
      (Nat.cast_add_one_ne_zero p))).1 h1

end TripleCoincidence
