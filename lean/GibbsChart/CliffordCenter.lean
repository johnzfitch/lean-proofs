/-
"Softmax Beyond the Simplex", Corollary 9.22, two facts on Clifford algebras that the
identification of the stabilizer of a frame of `H₃(𝕆)` with `Spin(8)` uses. Let the polar form of
`Q` be nondegenerate. Then an even element of the Clifford algebra of `Q` that commutes with all
vectors is a scalar (`clifford_even_central`), so the kernel of the vector representation of the
spin group is `{1, -1}`. And a proper two-sided ideal that is stable under the grade involution is
zero (`clifford_ideal_eq_bot`), so a module of the Clifford algebra with a grading is faithful.

For a vector `x` and an element `a` one has `ι(x) a - a' ι(x) = d_x ⌋ a`, with `a'` the grade
involution of `a` and `d_x(y) = Q(x + y) - Q(x) - Q(y)`. So an even element that commutes with all
vectors is annihilated by all contractions. Contractions commute with the linear isomorphism of the
Clifford algebra with the exterior algebra. There the Euler operator `a ↦ ∑ᵢ bᵢ ∧ (bᵢ* ⌋ a)`
multiplies the elements of degree `k` by `k`, so an element that all contractions annihilate has
degree zero. An ideal as above is stable under the contractions, which lower the degree by one. So
a nonzero ideal contains a nonzero scalar.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Tactic.NoncommRing

namespace GibbsChart

open CliffordAlgebra

section Twisted

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {Q : QuadraticForm K M}

/-- `ι(x) a - a' ι(x)`, with `a'` the grade involution of `a`, is the contraction of `a` with the
linear form `y ↦ Q(x + y) - Q(x) - Q(y)`. -/
lemma ι_mul_sub_involute_mul_ι (x : M) (a : CliffordAlgebra Q) :
    ι Q x * a - involute a * ι Q x = contractLeft (Q.polarBilin x) a := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, contractLeft_algebraMap, Algebra.commutes, sub_self]
  | add a b ha hb => rw [mul_add, map_add, add_mul, map_add, ← ha, ← hb]; abel
  | ι_mul a y ha =>
    rw [contractLeft_ι_mul, ← ha, map_mul, involute_ι, QuadraticMap.polarBilin_apply_apply,
      Algebra.smul_def, ← ι_mul_ι_add_swap]
    noncomm_ring

end Twisted

section Exterior

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' K M)

/-- The Euler operator `a ↦ ∑ᵢ bᵢ ∧ (bᵢ* ⌋ a)` of the exterior algebra. It multiplies the elements
of degree `k` by `k`. -/
noncomputable def euler : ExteriorAlgebra K M →ₗ[K] ExteriorAlgebra K M :=
  ∑ i, LinearMap.mulLeft K (ExteriorAlgebra.ι K (b i)) ∘ₗ contractLeft (b.coord i)

lemma euler_apply (a : ExteriorAlgebra K M) :
    euler b a = ∑ i, ExteriorAlgebra.ι K (b i) * contractLeft (b.coord i) a := by
  simp [euler]

lemma euler_ι_mul (x : M) (a : ExteriorAlgebra K M) :
    euler b (ExteriorAlgebra.ι K x * a) =
      ExteriorAlgebra.ι K x * a + ExteriorAlgebra.ι K x * euler b a := by
  have h1 : ∀ i, ExteriorAlgebra.ι K (b i) * contractLeft (b.coord i) (ExteriorAlgebra.ι K x * a) =
      b.coord i x • (ExteriorAlgebra.ι K (b i) * a) +
        ExteriorAlgebra.ι K x * (ExteriorAlgebra.ι K (b i) * contractLeft (b.coord i) a) :=
    fun i => by
      have h := ExteriorAlgebra.ι_add_mul_swap (R := K) (b i) x
      rw [show ExteriorAlgebra.ι K x = CliffordAlgebra.ι 0 x from rfl, contractLeft_ι_mul, mul_sub,
        mul_smul_comm, ← mul_assoc, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul,
        sub_neg_eq_add]
  rw [euler_apply, euler_apply, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  congr 1
  simp_rw [← smul_mul_assoc, ← map_smul]
  rw [← Finset.sum_mul, ← map_sum]
  simp only [Module.Basis.coord_apply, b.sum_repr]

lemma euler_of_mem {k : ℕ} {a : ExteriorAlgebra K M} (ha : a ∈ ⋀[K]^k M) :
    euler b a = (k : K) • a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [euler_apply, Nat.cast_zero, zero_smul]
    exact Finset.sum_eq_zero fun i _ => by rw [contractLeft_algebraMap, mul_zero]
  | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, smul_add]
  | mem_mul m hm i x hx ih =>
    obtain ⟨y, rfl⟩ := hm
    rw [euler_ι_mul, ih, mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]

variable [CharZero K]

/-- An element of the exterior algebra that is annihilated by the contractions with the
coordinates of a basis is a scalar. -/
lemma exterior_scalar_of_contract {κ : Type*} [Finite κ] (b : Module.Basis κ K M)
    {a : ExteriorAlgebra K M} (h : ∀ i, contractLeft (b.coord i) a = 0) :
    ∃ c : K, a = algebraMap K _ c := by
  classical
  have := Fintype.ofFinite κ
  have h0 : euler b a = 0 := by
    rw [euler_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]
  let 𝒜 : ℕ → Submodule K (ExteriorAlgebra K M) := fun n => ⋀[K]^n M
  have key : ∀ x : ExteriorAlgebra K M, ∀ n : ℕ,
      (DirectSum.decompose 𝒜 (euler b x) n : ExteriorAlgebra K M) =
        (n : K) • (DirectSum.decompose 𝒜 x n : ExteriorAlgebra K M) := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => intro n; simp
    | @homogeneous i m =>
      intro n
      rw [euler_of_mem b m.2, DirectSum.decompose_smul]
      rcases eq_or_ne i n with rfl | hin
      · rfl
      · rw [DirectSum.smul_apply, Submodule.coe_smul, DirectSum.decompose_of_mem_ne 𝒜 m.2 hin,
          smul_zero, smul_zero]
    | add x y hx hy =>
      intro n
      rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
        DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, hx, hy, smul_add]
  have h1 : ∀ n : ℕ, n ≠ 0 → DirectSum.decompose 𝒜 a n = 0 := fun n hn => by
    have h2 := key a n
    rw [h0, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero, eq_comm,
      smul_eq_zero] at h2
    exact Subtype.ext (h2.resolve_left (Nat.cast_ne_zero.2 hn))
  have h2 : DirectSum.decompose 𝒜 a = DirectSum.of _ 0 (DirectSum.decompose 𝒜 a 0) := by
    refine DFinsupp.ext fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hn, h1 n hn]
  have h3 : a ∈ 𝒜 0 := by
    have h4 := congrArg (DirectSum.decompose 𝒜).symm h2
    rw [Equiv.symm_apply_apply, DirectSum.decompose_symm_of] at h4
    rw [h4]
    exact (DirectSum.decompose 𝒜 a 0).2
  change a ∈ (LinearMap.range (ExteriorAlgebra.ι K (M := M))) ^ 0 at h3
  rw [pow_zero, Submodule.mem_one] at h3
  obtain ⟨c, hc⟩ := h3
  exact ⟨c, hc.symm⟩

end Exterior

section Center

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} {ι' : Type*} [Finite ι'] (b : Module.Basis ι' K M)

/-- An element of a Clifford algebra that is annihilated by the contractions with the coordinates
of a basis is a scalar. -/
lemma clifford_scalar_of_contract {a : CliffordAlgebra Q}
    (h : ∀ i, contractLeft (b.coord i) a = 0) : ∃ c : K, a = algebraMap K _ c := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨c, hc⟩ := exterior_scalar_of_contract b (a := equivExterior Q a) fun i => by
    rw [equivExterior, changeFormEquiv_apply, ← changeForm_contractLeft, h i, map_zero]
  refine ⟨c, (equivExterior Q).injective ?_⟩
  rw [hc, equivExterior, changeFormEquiv_apply, changeForm_algebraMap]

/-- Let the polar form of `Q` be nondegenerate: every coordinate of the basis `b` is a multiple of
a form `y ↦ Q(x + y) - Q(x) - Q(y)`. Then an even element of the Clifford algebra that commutes
with all vectors is a scalar. -/
theorem clifford_even_central (hQ : ∀ i, ∃ (t : K) (x : M), b.coord i = t • Q.polarBilin x)
    {a : CliffordAlgebra Q} (ha : a ∈ evenOdd Q 0) (hc : ∀ x, ι Q x * a = a * ι Q x) :
    ∃ c : K, a = algebraMap K _ c := by
  refine clifford_scalar_of_contract b fun i => ?_
  obtain ⟨t, x, hx⟩ := hQ i
  rw [hx, map_smul, LinearMap.smul_apply, ← ι_mul_sub_involute_mul_ι, involute_eq_of_mem_even ha,
    hc x, sub_self, smul_zero]

end Center

section Stable

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

local notation "𝒜" => fun n : ℕ => ⋀[K]^n M

/-- A contraction lowers the degree in the exterior algebra by one. -/
lemma contractLeft_mem_exteriorPower (d : Module.Dual K M) {k : ℕ} {a : ExteriorAlgebra K M}
    (ha : a ∈ ⋀[K]^k M) :
    contractLeft d a ∈ ⋀[K]^(k - 1) M ∧ (k = 0 → contractLeft d a = 0) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [contractLeft_algebraMap]
    exact ⟨zero_mem _, fun _ => rfl⟩
  | add x y i hx hy ihx ihy =>
    rw [map_add]
    exact ⟨add_mem ihx.1 ihy.1, fun h => by rw [ihx.2 h, ihy.2 h, add_zero]⟩
  | mem_mul m hm i x hx ih =>
    obtain ⟨y, rfl⟩ := hm
    refine ⟨?_, fun h => absurd h (Nat.succ_ne_zero i)⟩
    rw [show ExteriorAlgebra.ι K y = CliffordAlgebra.ι 0 y from rfl, contractLeft_ι_mul,
      Nat.succ_sub_one]
    refine sub_mem (Submodule.smul_mem _ _ hx) ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [ih.2 rfl, mul_zero]
      exact zero_mem _
    · have h := Submodule.mul_mem_mul (LinearMap.mem_range_self (ExteriorAlgebra.ι K) y) ih.1
      rw [← pow_succ', Nat.sub_add_cancel hi] at h
      exact h

/-- The component of degree `k` of a contraction is the contraction of the component of degree
`k + 1`. -/
lemma decompose_contractLeft (d : Module.Dual K M) (a : ExteriorAlgebra K M) (k : ℕ) :
    (DirectSum.decompose 𝒜 (contractLeft d a) k : ExteriorAlgebra K M) =
      contractLeft d (DirectSum.decompose 𝒜 a (k + 1) : ExteriorAlgebra K M) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    obtain ⟨h1, h2⟩ := contractLeft_mem_exteriorPower d m.2
    rcases eq_or_ne i (k + 1) with rfl | hik
    · rw [Nat.add_sub_cancel] at h1
      rw [DirectSum.decompose_of_mem_same 𝒜 m.2, DirectSum.decompose_of_mem_same 𝒜 h1]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 m.2 hik, map_zero]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [h2 rfl, DirectSum.decompose_zero]
        rfl
      · exact DirectSum.decompose_of_mem_ne 𝒜 h1 (by omega)
  | add x y hx hy =>
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, hx, hy, map_add]

variable [CharZero K] {κ : Type*} [Finite κ] (b : Module.Basis κ K M)

/-- A subspace of the exterior algebra that is stable under the contractions with the coordinates
of a basis, and that contains no scalar other than zero, is zero. -/
lemma exterior_stable_eq_bot {S : Submodule K (ExteriorAlgebra K M)}
    (hS : ∀ i, ∀ a ∈ S, contractLeft (b.coord i) a ∈ S)
    (h0 : ∀ c : K, algebraMap K _ c ∈ S → c = 0) : S = ⊥ := by
  classical
  have hbd : ∀ a : ExteriorAlgebra K M, ∃ n : ℕ, ∀ k, n ≤ k →
      (DirectSum.decompose 𝒜 a k : ExteriorAlgebra K M) = 0 := by
    intro a
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact ⟨0, fun k _ => by simp⟩
    | @homogeneous i m =>
      exact ⟨i + 1, fun k hk => DirectSum.decompose_of_mem_ne 𝒜 m.2 (by omega)⟩
    | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨n', hn'⟩ := hy
      exact ⟨max n n', fun k hk => by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
          hn k (le_of_max_le_left hk), hn' k (le_of_max_le_right hk), add_zero]⟩
  have key : ∀ n : ℕ, ∀ a ∈ S,
      (∀ k, n ≤ k → (DirectSum.decompose 𝒜 a k : ExteriorAlgebra K M) = 0) → a = 0 := by
    intro n
    induction n with
    | zero =>
      intro a _ h
      have h1 : DirectSum.decompose 𝒜 a = 0 :=
        DFinsupp.ext fun k => Subtype.ext (h k (Nat.zero_le k))
      exact (DirectSum.decompose 𝒜).injective (h1.trans (DirectSum.decompose_zero 𝒜).symm)
    | succ n ih =>
      intro a ha h
      obtain ⟨c, rfl⟩ := exterior_scalar_of_contract b fun i =>
        ih _ (hS i a ha) fun k hk => by
          rw [decompose_contractLeft, h (k + 1) (Nat.succ_le_succ hk), map_zero]
      rw [h0 c ha, map_zero]
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  obtain ⟨n, hn⟩ := hbd a
  exact key n a ha hn

variable {Q : QuadraticForm K M}

/-- A subspace of a Clifford algebra that is stable under the contractions with the coordinates of
a basis, and that contains no scalar other than zero, is zero. -/
lemma clifford_stable_eq_bot {S : Submodule K (CliffordAlgebra Q)}
    (hS : ∀ i, ∀ a ∈ S, contractLeft (b.coord i) a ∈ S)
    (h0 : ∀ c : K, algebraMap K _ c ∈ S → c = 0) : S = ⊥ := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have he : ∀ (d : Module.Dual K M) (a : CliffordAlgebra Q),
      contractLeft d (equivExterior Q a) = equivExterior Q (contractLeft d a) := fun d a => by
    rw [equivExterior, changeFormEquiv_apply, changeFormEquiv_apply, changeForm_contractLeft]
  have hs : ∀ c : K, equivExterior Q (algebraMap K _ c) = algebraMap K _ c := fun c => by
    rw [equivExterior, changeFormEquiv_apply, changeForm_algebraMap]
  have h := exterior_stable_eq_bot b (S := S.map (equivExterior Q).toLinearMap)
    (by
      rintro i _ ⟨a, ha, rfl⟩
      exact ⟨_, hS i a ha, (he _ a).symm⟩)
    (by
      rintro c ⟨a, ha, hac⟩
      have h1 : a = algebraMap K _ c := (equivExterior Q).injective (hac.trans (hs c).symm)
      exact h0 c (h1 ▸ ha))
  refine (Submodule.eq_bot_iff _).2 fun a ha => (equivExterior Q).injective ?_
  rw [map_zero]
  exact (Submodule.eq_bot_iff _).1 h _ (Submodule.mem_map_of_mem ha)

/-- Let the polar form of `Q` be nondegenerate: every coordinate of the basis `b` is a multiple of
a form `y ↦ Q(x + y) - Q(x) - Q(y)`. Then a proper two-sided ideal of the Clifford algebra that is
stable under the grade involution is zero. -/
theorem clifford_ideal_eq_bot (hQ : ∀ i, ∃ (t : K) (x : M), b.coord i = t • Q.polarBilin x)
    {S : Submodule K (CliffordAlgebra Q)} (hl : ∀ x, ∀ a ∈ S, ι Q x * a ∈ S)
    (hr : ∀ x, ∀ a ∈ S, a * ι Q x ∈ S) (hi : ∀ a ∈ S, involute a ∈ S)
    (h1 : (1 : CliffordAlgebra Q) ∉ S) : S = ⊥ := by
  refine clifford_stable_eq_bot b (fun i a ha => ?_) fun c hc => ?_
  · obtain ⟨t, x, hx⟩ := hQ i
    rw [hx, map_smul, LinearMap.smul_apply, ← ι_mul_sub_involute_mul_ι]
    exact S.smul_mem _ (S.sub_mem (hl x a ha) (hr x _ (hi a ha)))
  · by_contra hc0
    have h := S.smul_mem c⁻¹ hc
    rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc0, map_one] at h
    exact h1 h

end Stable

end GibbsChart
