/-
"Beyond the Communication Map", Proposition 4.4 on the carrier `Sym(d)`, `d ≥ 2`, and Remark 4.4.

`SO(d)` acts on `Sym(d)` by `x ↦ R x Rᵀ`. The file proves that the action on the traceless matrices
is irreducible, that their dimension is `(d-1)(d+2)/2`, and that `SO(d)` is compact, and then takes
the mean and the variance from `haar_null`. The statement is given for every compact group that maps
onto a group between `SO(d)` and `O(d)`, so that it covers Haar measure on both.

Irreducibility: an invariant subspace `W ≠ 0` contains a diagonal matrix that is not a multiple of
`I`, its difference with a transposed copy is a multiple of `E_ii - E_jj`, permutations give all
`E_kk - E_ll`, these span the traceless diagonal matrices, and every traceless symmetric matrix is
conjugate to one of those.
-/
import CommunicationTransport.HaarNull
import CommunicationTransport.Singular
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic

namespace CommunicationTransport

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The dimension -/

/-- A symmetric matrix as a function on unordered pairs of indices. -/
def symEquiv (n : Type*) : Sym n ≃ₗ[ℝ] (Sym2 n → ℝ) where
  toFun X s := s.lift ⟨fun i j => X.1 i j, fun i j => (congrFun (congrFun X.2 j) i)⟩
  map_add' X Y := by ext s; induction s with | _ i j => rfl
  map_smul' c X := by ext s; induction s with | _ i j => rfl
  invFun f := ⟨Matrix.of fun i j => f s(i, j), by
    ext i j; simp only [transpose_apply, of_apply, Sym2.eq_swap]⟩
  left_inv X := by ext i j; rfl
  right_inv f := by ext s; induction s with | _ i j => rfl

omit [DecidableEq n] in
/-- `dim Sym(d) = d(d+1)/2`. -/
theorem finrank_sym : Module.finrank ℝ (Sym n) = Fintype.card n * (Fintype.card n + 1) / 2 := by
  classical
  rw [(symEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

instance {n : Type*} [Finite n] : FiniteDimensional ℝ (Sym n) :=
  FiniteDimensional.finiteDimensional_submodule _

omit [DecidableEq n] in
/-- `dim J₀ = (d-1)(d+2)/2` for the traceless symmetric matrices. -/
theorem finrank_traceless [Nonempty n] : (Module.finrank ℝ (LinearMap.ker (Sym.tr (n := n))) : ℝ) =
    ((Fintype.card n : ℝ) - 1) * (Fintype.card n + 2) / 2 := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker (Sym.tr (n := n))
  have h2 : LinearMap.range (Sym.tr (n := n)) = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
    intro h
    have h3 := Sym.tr_one (n := n)
    rw [h, LinearMap.zero_apply] at h3
    exact (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := n))) h3.symm
  rw [h2, finrank_top, Module.finrank_self, finrank_sym] at h1
  have h4 : 2 ∣ Fintype.card n * (Fintype.card n + 1) := (Nat.even_mul_succ_self _).two_dvd
  have h5 : (1 : ℝ) + Module.finrank ℝ (LinearMap.ker (Sym.tr (n := n))) =
      (Fintype.card n : ℝ) * (Fintype.card n + 1) / 2 := by
    rw [← Nat.cast_one, ← Nat.cast_add, h1, Nat.cast_div h4 (by norm_num)]
    push_cast; ring
  linarith

omit [DecidableEq n] in
/-- Proposition 4.4 needs rank at least two: for `d = 1` the space `J₀` is zero, and `1/dim J₀` has
no meaning. -/
theorem traceless_eq_bot (h : Fintype.card n = 1) : LinearMap.ker (Sym.tr (n := n)) = ⊥ := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have h1 := finrank_traceless (n := n)
  rw [h, Nat.cast_one, sub_self, zero_mul, zero_div, Nat.cast_eq_zero] at h1
  exact Submodule.finrank_eq_zero.1 h1

/-! ### Irreducibility -/

/-- Every orthogonal frame can be changed to one of determinant one without changing the matrices
that are diagonal in it. -/
lemma exists_special [Nonempty n] {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) :
    ∃ R ∈ specialOrthogonalGroup n ℝ, ∀ d : n → ℝ,
      R * diagonal d * Rᵀ = U * diagonal d * Uᵀ := by
  have hdet : U.det * U.det = 1 := by
    have h := congrArg det ((mem_orthogonalGroup_iff _ _).1 hU)
    rwa [det_mul, det_transpose, det_one] at h
  let i₀ : n := Classical.arbitrary n
  set s : n → ℝ := Function.update 1 i₀ U.det with hs
  have hss : ∀ i, s i * s i = 1 := by
    intro i
    by_cases h : i = i₀
    · subst h; rw [hs, Function.update_self, hdet]
    · rw [hs, Function.update_of_ne h]; simp
  refine ⟨U * diagonal s, mem_specialOrthogonalGroup_iff.2 ⟨mul_mem hU ?_, ?_⟩, fun d => ?_⟩
  · rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
    simp only [hss, diagonal_one]
  · rw [det_mul, det_diagonal, hs, prod_update_of_mem (mem_univ _)]
    simp [hdet]
  · rw [transpose_mul, diagonal_transpose]
    calc _ = U * (diagonal s * diagonal d * diagonal s) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 3 with i
        rw [mul_right_comm, hss, one_mul]

omit [Fintype n] in
/-- The symmetric matrix `diag(d)`, as a linear function of `d`. -/
def diagSym : (n → ℝ) →ₗ[ℝ] Sym n where
  toFun d := ⟨diagonal d, diagonal_transpose d⟩
  map_add' c d := Subtype.ext (diagonal_add c d).symm
  map_smul' c d := Subtype.ext (diagonal_smul c d)

lemma permMatrix_conj (σ : Equiv.Perm n) (d : n → ℝ) :
    σ.permMatrix ℝ * diagonal d * (σ.permMatrix ℝ)ᵀ = diagonal fun i => d (σ i) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_some_iff, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  rw [sum_eq_single (σ i) (fun k _ hk => by simp [hk.symm]) (by simp)]
  by_cases h : i = j
  · subst h; simp
  · simp [h, σ.injective.eq_iff, Ne.symm h]

lemma permMatrix_mem (σ : Equiv.Perm n) : σ.permMatrix ℝ ∈ orthogonalGroup n ℝ := by
  have h := permMatrix_conj σ (fun _ => 1)
  rw [mem_orthogonalGroup_iff]
  rwa [diagonal_one, Matrix.mul_one] at h

lemma sum_zero_of_mem_ker {d : n → ℝ} {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) :
    trace (R * diagonal d * Rᵀ) = ∑ i, d i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc,
    mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hR), Matrix.one_mul, trace_diagonal]

/-- The traceless symmetric matrices are irreducible under `SO(d)`. -/
theorem sym_irreducible {W : Submodule ℝ (Sym n)} (hW : W ≤ LinearMap.ker Sym.tr)
    (hinv : ∀ R ∈ specialOrthogonalGroup n ℝ, ∀ x ∈ W, Ad R x ∈ W) :
    W = ⊥ ∨ W = LinearMap.ker Sym.tr := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Or.inl ((Submodule.eq_bot_iff _).2 fun x _ => Subtype.ext (Subsingleton.elim _ _))
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  -- each symmetric matrix is `R diag(d) Rᵀ` with `R ∈ SO(d)`
  have hframe : ∀ x : Sym n, ∃ R ∈ specialOrthogonalGroup n ℝ, ∃ d : n → ℝ,
      x = Ad R (diagSym d) ∧ diagSym d = Ad Rᵀ x ∧ Sym.tr x = ∑ i, d i := by
    intro x
    obtain ⟨U, d, hU, hd⟩ := exists_frame x.2
    obtain ⟨R, hR, h1⟩ := exists_special
      ((mem_orthogonalGroup_iff _ _).2 (mul_eq_one_comm.1 hU) : U ∈ orthogonalGroup n ℝ)
    have hR' := (mem_specialOrthogonalGroup_iff.1 hR).1
    have h2 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hR')
    have hx : x.1 = R * diagonal d * Rᵀ := by rw [h1]; exact hd
    refine ⟨R, hR, d, Subtype.ext hx, Subtype.ext ?_, ?_⟩
    · rw [coe_Ad, hx, transpose_transpose]
      calc diagonal d = (Rᵀ * R) * diagonal d * (Rᵀ * R) := by
            rw [h2, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    · rw [Sym.tr_apply, hx, sum_zero_of_mem_ker hR']
  have hT : ∀ R ∈ specialOrthogonalGroup n ℝ, Rᵀ ∈ specialOrthogonalGroup n ℝ := by
    intro R hR
    rw [mem_specialOrthogonalGroup_iff] at hR ⊢
    exact ⟨transpose_mem_orthogonalGroup hR.1, by rw [det_transpose, hR.2]⟩
  set D := W.comap diagSym
  have hperm : ∀ (σ : Equiv.Perm n) (d : n → ℝ), d ∈ D → (fun i => d (σ i)) ∈ D := by
    intro σ d hd
    obtain ⟨R, hR, h1⟩ := exists_special (permMatrix_mem σ)
    have h2 := hinv R hR _ (Submodule.mem_comap.1 hd)
    have h3 : Ad R (diagSym d) = diagSym fun i => d (σ i) :=
      Subtype.ext ((h1 d).trans (permMatrix_conj σ d))
    rw [h3] at h2
    exact h2
  -- one difference `e_i - e_j`
  obtain ⟨x, hxW, hx0⟩ := (Submodule.ne_bot_iff W).1 hbot
  obtain ⟨R, hR, l, hxl, hlx, htr⟩ := hframe x
  have hlD : l ∈ D := Submodule.mem_comap.2 (hlx ▸ hinv _ (hT R hR) x hxW)
  have hsum : ∑ i, l i = 0 := by rw [← htr]; exact LinearMap.mem_ker.1 (hW hxW)
  obtain ⟨i, j, hij⟩ : ∃ i j, l i ≠ l j := by
    by_contra hcon
    push Not at hcon
    refine hx0 ?_
    have h1 : l = 0 := by
      ext i
      have h2 : ∑ k, l k = Fintype.card n * l i := by
        rw [sum_congr rfl fun k _ => hcon k i]; simp
      rw [hsum, eq_comm, mul_eq_zero] at h2
      exact h2.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    rw [hxl, h1, map_zero, map_zero]
  have hne : i ≠ j := fun h => hij (by rw [h])
  have h1 : (Pi.single i 1 - Pi.single j 1 : n → ℝ) ∈ D := by
    have h2 := D.sub_mem hlD (hperm (Equiv.swap i j) l hlD)
    have h3 : l - (fun k => l (Equiv.swap i j k)) =
        (l i - l j) • (Pi.single i 1 - Pi.single j 1 : n → ℝ) := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [hne]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
    rw [h3] at h2
    exact (D.smul_mem_iff (sub_ne_zero.2 hij)).1 h2
  -- all differences
  have hsingle : ∀ (σ : Equiv.Perm n) (a : n),
      (fun k => (Pi.single (σ a) 1 : n → ℝ) (σ k)) = Pi.single a 1 := by
    intro σ a
    ext k
    by_cases h : k = a
    · subst h; simp
    · simp [h]
  have hall : ∀ k k', k ≠ k' → (Pi.single k 1 - Pi.single k' 1 : n → ℝ) ∈ D := by
    intro k k' hkk
    obtain ⟨σ, hσi, hσj⟩ : ∃ σ : Equiv.Perm n, σ k = i ∧ σ k' = j := by
      refine ⟨Equiv.swap (Equiv.swap k i k') j * Equiv.swap k i, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) hne
        have := congrArg (Equiv.swap k i) h
        rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
        exact hkk this
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have h2 := hperm σ _ h1
    have h3 : (fun a => (Pi.single i 1 - Pi.single j 1 : n → ℝ) (σ a)) =
        Pi.single k 1 - Pi.single k' 1 := by
      rw [← hσi, ← hσj, ← hsingle σ k, ← hsingle σ k']; rfl
    rwa [h3] at h2
  have hdiag : ∀ d : n → ℝ, ∑ i, d i = 0 → d ∈ D := by
    intro d hd
    let k₀ : n := Classical.arbitrary n
    have h2 : d = ∑ k, d k • (Pi.single k 1 - Pi.single k₀ 1 : n → ℝ) := by
      simp_rw [smul_sub]
      rw [sum_sub_distrib, ← sum_smul, hd, zero_smul, sub_zero]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h2]
    refine D.sum_mem fun k _ => D.smul_mem _ ?_
    by_cases hk : k = k₀
    · subst hk; rw [sub_self]; exact D.zero_mem
    · exact hall k k₀ hk
  refine le_antisymm hW fun y hy => ?_
  obtain ⟨S, hS, d, hyd, -, htr'⟩ := hframe y
  rw [hyd]
  exact hinv S hS _ (hdiag d (by rw [← htr']; exact LinearMap.mem_ker.1 hy))

/-! ### The action, and compactness of `SO(d)` -/

/-- `Ad(R)` is an automorphism of `Sym(d)` for orthogonal `R`. -/
theorem isAut_Ad {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) : Jordan.IsAut (Ad R) := by
  have h1 := (mem_orthogonalGroup_iff _ _).1 hR
  have h2 := mul_eq_one_comm.1 h1
  have key : ∀ {R : Matrix n n ℝ}, Rᵀ * R = 1 → ∀ x, Ad Rᵀ (Ad R x) = x := by
    intro R h x
    refine Subtype.ext ?_
    rw [coe_Ad, coe_Ad, transpose_transpose]
    calc _ = (Rᵀ * R) * x.1 * (Rᵀ * R) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.one_mul, Matrix.mul_one]
  refine ⟨⟨Function.LeftInverse.injective (key h2), fun y => ⟨Ad Rᵀ y, ?_⟩⟩, fun x y => ?_⟩
  · have := key (R := Rᵀ) (by rw [transpose_transpose, h1]) y
    rwa [transpose_transpose] at this
  · refine Subtype.ext ?_
    have h3 : ∀ x y : Matrix n n ℝ, R * (x * y) * Rᵀ = R * x * Rᵀ * (R * y * Rᵀ) := by
      intro x y
      calc _ = R * x * (Rᵀ * R) * y * Rᵀ := by rw [h2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [coe_Ad, Sym.coe_mul, Sym.coe_mul, coe_Ad, coe_Ad, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, h3, h3]

/-- `R ↦ Ad(R)`, the homomorphism `O(d) → Aut(Sym(d))`. -/
def AdHom (n : Type*) [Fintype n] [DecidableEq n] :
    orthogonalGroup n ℝ →* Module.End ℝ (Sym n) where
  toFun R := Ad (R : Matrix n n ℝ)
  map_one' := Ad_one
  map_mul' R S := LinearMap.ext fun x => Subtype.ext (by
    rw [Module.End.mul_apply, coe_Ad, coe_Ad, coe_Ad, Submonoid.coe_mul, transpose_mul]
    simp only [Matrix.mul_assoc])

instance : CompactSpace (orthogonalGroup n ℝ) :=
  isCompact_iff_compactSpace.1 isCompact_orthogonalGroup

/-- `SO(d)` is compact. -/
theorem isCompact_specialOrthogonalGroup :
    IsCompact (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
  have h1 : (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) =
      (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) ∩ {A | A.det = 1} := by
    ext A; exact mem_specialOrthogonalGroup_iff
  rw [h1]
  exact isCompact_orthogonalGroup.inter_right
    (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)

instance : CompactSpace (specialOrthogonalGroup n ℝ) :=
  isCompact_iff_compactSpace.1 isCompact_specialOrthogonalGroup

instance : IsTopologicalGroup (specialOrthogonalGroup n ℝ) where
  continuous_inv := by
    refine Continuous.subtype_mk (f := fun R : specialOrthogonalGroup n ℝ =>
      star (R : Matrix n n ℝ)) ?_ _
    exact continuous_star.comp continuous_subtype_val

/-- The inclusion `SO(d) → O(d)`. -/
def soInclusion (n : Type*) [Fintype n] [DecidableEq n] :
    specialOrthogonalGroup n ℝ →* orthogonalGroup n ℝ :=
  Submonoid.inclusion fun _ hR => (mem_specialOrthogonalGroup_iff.1 hR).1

/-! ### Proposition 4.4 on `Sym(d)` -/

section Null

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [ContinuousMul G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Proposition 4.4 on `Sym(d)`, `d ≥ 2`. Let `R = φ(g)` be the random orthogonal matrix given by a
compact group with invariant probability measure and a continuous homomorphism `φ` to `O(d)` whose
image contains `SO(d)`. For symmetric `q`, `K` with nonzero traces, `⟨q, R K Rᵀ⟩/(tr q tr K)` has
the mean `1/d` and the variance
`2/((d-1)(d+2)) (‖q‖²/(tr q)² - 1/d) (‖K‖²/(tr K)² - 1/d)`. -/
theorem sym_null [Nontrivial n] (φ : G →* orthogonalGroup n ℝ) (hφ : Continuous φ)
    (hrange : ∀ R ∈ specialOrthogonalGroup n ℝ, ∃ g, (φ g : Matrix n n ℝ) = R)
    {q K : Matrix n n ℝ} (hq : qᵀ = q) (hK : Kᵀ = K) (hq0 : trace q ≠ 0) (hK0 : trace K ≠ 0) :
    let X : G → ℝ := fun g =>
      trace (q * ((φ g : Matrix n n ℝ) * K * (φ g : Matrix n n ℝ)ᵀ)) / (trace q * trace K)
    let d : ℝ := Fintype.card n
    ∫ g, X g ∂μ = 1 / d ∧
    Var[X; μ] = 2 / ((d - 1) * (d + 2)) * (trace (q * q) / trace q ^ 2 - 1 / d) *
      (trace (K * K) / trace K ^ 2 - 1 / d) := by
  intro X d
  let q' : Sym n := ⟨q, hq⟩
  let K' : Sym n := ⟨K, hK⟩
  have hcard : (2 : ℝ) ≤ d := by
    have : 2 ≤ Fintype.card n := Fintype.one_lt_card
    change (2 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast this
  have hdim := finrank_traceless (n := n)
  have hX : ∀ g, X g = Sym.tr (q' * ((AdHom n).comp φ) g K') / (Sym.tr q' * Sym.tr K') := by
    intro g; rw [Sym.tr_mul]; rfl
  have h1 := haar_null (μ := μ) (J := Sym n) Sym.tr (fun x hx => Sym.tr_mul_self_pos hx)
    ((AdHom n).comp φ) (fun g => isAut_Ad (φ g).2)
    (fun g x => by
      have h2 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 (φ g).2)
      change trace ((φ g : Matrix n n ℝ) * x.1 * (φ g : Matrix n n ℝ)ᵀ) = trace x.1
      rw [trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul])
    (fun x y => by
      have h2 : Continuous fun g => (φ g : Matrix n n ℝ) := continuous_subtype_val.comp hφ
      have h3 : Continuous fun g => trace (x.1 * ((φ g : Matrix n n ℝ) * y.1 *
          (φ g : Matrix n n ℝ)ᵀ)) :=
        (continuous_const.matrix_mul ((h2.matrix_mul continuous_const).matrix_mul
          h2.matrix_transpose)).matrix_trace
      refine h3.congr fun g => ?_
      rw [Sym.tr_mul]; rfl)
    (fun W hW hinv => sym_irreducible hW fun R hR x hx => by
      obtain ⟨g, hg⟩ := hrange R hR
      have := hinv g x hx
      change Ad (φ g : Matrix n n ℝ) x ∈ W at this
      rwa [hg] at this)
    (fun h => by
      rw [h] at hdim
      change ((1 : ℕ) : ℝ) = (d - 1) * (d + 2) / 2 at hdim
      push_cast at hdim
      nlinarith)
    (q := q') (K := K') hq0 hK0
  have hXf : X = fun g => Sym.tr (q' * ((AdHom n).comp φ) g K') / (Sym.tr q' * Sym.tr K') :=
    funext hX
  rw [hXf]
  refine ⟨h1.1.trans (by rw [Sym.tr_one]), h1.2.2.trans ?_⟩
  rw [hdim, Sym.tr_one, Sym.tr_mul, Sym.tr_mul, one_div_div]
  rfl

end Null

/-! ### A family of states for Remark 4.4 -/

/-- The state `s E_ii + (1 - s) I/d`, between the isotropic state (`s = 0`) and a rank-one state
(`s = 1`). -/
noncomputable def mixState (i : n) (s : ℝ) : Matrix n n ℝ :=
  s • single i i 1 + ((1 - s) / Fintype.card n) • 1

lemma mixState_spec [Nonempty n] (i : n) (s : ℝ) : (mixState i s)ᵀ = mixState i s ∧
    trace (mixState i s) = 1 ∧ trace (mixState i s * mixState i s) - 1 / Fintype.card n =
      s ^ 2 * (1 - 1 / Fintype.card n) := by
  have hd : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨by simp [mixState], ?_, ?_⟩
  · rw [mixState, trace_add, trace_smul, trace_smul, trace_single_eq_same, trace_one]
    simp only [smul_eq_mul]; field_simp; ring
  · have h1 : mixState i s * mixState i s = (s ^ 2 + 2 * s * ((1 - s) / Fintype.card n)) •
        single i i (1 : ℝ) + ((1 - s) / Fintype.card n) ^ 2 • (1 : Matrix n n ℝ) := by
      rw [mixState, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, single_mul_single_same,
        smul_smul, mul_one]
      module
    rw [h1, trace_add, trace_smul, trace_smul, trace_single_eq_same, trace_one]
    simp only [smul_eq_mul]; field_simp
    ring

section Haar

variable [MeasurableSpace (specialOrthogonalGroup n ℝ)] [BorelSpace (specialOrthogonalGroup n ℝ)]

/-- The Haar probability measure of `SO(d)`. -/
noncomputable def haarSO : Measure (specialOrthogonalGroup n ℝ) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (haarSO (n := n)) :=
  ⟨by rw [haarSO, ← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩

instance : (haarSO (n := n)).IsMulLeftInvariant := by rw [haarSO]; infer_instance

/-- Proposition 4.4 for Haar measure on `SO(d)`, `d ≥ 2`: the chance level `1/d` and the variance
with the prefactor `2/((d-1)(d+2)) = 1/dim J₀`. -/
theorem sym_null_haar [Nontrivial n] {q K : Matrix n n ℝ} (hq : qᵀ = q) (hK : Kᵀ = K)
    (hq0 : trace q ≠ 0) (hK0 : trace K ≠ 0) :
    let X : specialOrthogonalGroup n ℝ → ℝ := fun R =>
      trace (q * ((R : Matrix n n ℝ) * K * (R : Matrix n n ℝ)ᵀ)) / (trace q * trace K)
    let d : ℝ := Fintype.card n
    ∫ R, X R ∂haarSO = 1 / d ∧
    Var[X; haarSO] = 2 / ((d - 1) * (d + 2)) * (trace (q * q) / trace q ^ 2 - 1 / d) *
      (trace (K * K) / trace K ^ 2 - 1 / d) :=
  sym_null (soInclusion n) (continuous_subtype_val.subtype_mk _)
    (fun R hR => ⟨⟨R, hR⟩, rfl⟩) hq hK hq0 hK0

/-- The chance level for the coupling coefficient: if the writer is rotated by a Haar-distributed
`R ∈ SO(d)`, then `C²` has the mean `1/d`. -/
theorem coupling_chance_level [Nontrivial n] {Mr Mw : Matrix n n ℝ} (hr : Mr ≠ 0) (hw : Mw ≠ 0) :
    ∫ R : specialOrthogonalGroup n ℝ, coupling Mr ((R : Matrix n n ℝ) * Mw) ^ 2 ∂haarSO =
      1 / (Fintype.card n : ℝ) := by
  have h1 := (sym_null_haar (q := readerGram Mr) (K := writerGram Mw)
    (transpose_of_posSemidef (readerGram_posSemidef Mr))
    (transpose_of_posSemidef (writerGram_posSemidef Mw))
    (by rw [trace_readerGram]; exact fun h => hr (frobSq_eq_zero.1 h))
    (by rw [trace_writerGram]; exact fun h => hw (frobSq_eq_zero.1 h))).1
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun R => ?_)
  have h2 : writerGram ((R : Matrix n n ℝ) * Mw) =
      (R : Matrix n n ℝ) * writerGram Mw * (R : Matrix n n ℝ)ᵀ := by
    rw [writerGram, writerGram, transpose_mul]; simp only [Matrix.mul_assoc]
  have hR := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1
    (mem_specialOrthogonalGroup_iff.1 R.2).1)
  have h3 : trace ((R : Matrix n n ℝ) * writerGram Mw * (R : Matrix n n ℝ)ᵀ) =
      trace (writerGram Mw) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  change coupling Mr ((R : Matrix n n ℝ) * Mw) ^ 2 = _
  rw [coupling_sq_raw, trace_interaction (readerGram_posSemidef Mr), h2, h3]

/-! ### Remark 4.4 -/

/-- Remark 4.4: the variance is not universal. For the pairs `q = K = s E_ii + (1 - s) I/d`, all of
unit trace, the null variance is `s⁴ (1 - 1/d)²` times `2/((d-1)(d+2))`: zero for the isotropic pair
and strictly increasing in `s ∈ [0, 1]`. -/
theorem variance_not_universal [Nontrivial n] (i : n) (s : ℝ) :
    let X : specialOrthogonalGroup n ℝ → ℝ := fun R => trace (mixState i s *
      ((R : Matrix n n ℝ) * mixState i s * (R : Matrix n n ℝ)ᵀ)) /
        (trace (mixState i s) * trace (mixState i s))
    let d : ℝ := Fintype.card n
    Var[X; haarSO] = 2 / ((d - 1) * (d + 2)) * (s ^ 4 * (1 - 1 / d) ^ 2) ∧
    0 < 2 / ((d - 1) * (d + 2)) * (1 - 1 / d) ^ 2 := by
  intro X d
  obtain ⟨h1, h2, h3⟩ := mixState_spec i s
  have hcard : (2 : ℝ) ≤ d := by
    have : 2 ≤ Fintype.card n := Fintype.one_lt_card
    change (2 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast this
  have h4 := (sym_null_haar h1 h1 (by rw [h2]; norm_num) (by rw [h2]; norm_num)).2
  refine ⟨h4.trans ?_, ?_⟩
  · rw [h2, one_pow, div_one, h3]; ring
  · have h5 : 0 < 1 - 1 / d := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have h6 : 0 < d - 1 := by linarith
    positivity

end Haar

end CommunicationTransport
