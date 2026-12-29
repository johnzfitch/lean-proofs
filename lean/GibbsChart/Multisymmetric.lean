/-
"Softmax Beyond the Simplex", Proposition 7.7 (invariants of an arbitrary carrier).

The carrier is given by an isomorphism `φ : J ≅ ⨁_a K_a^{⊕ m_a}` with pairwise nonisomorphic simple
algebras `K_a` (`exists_isotypic` gives one for every `J`), and `x_{a,i}` is `φ x ⟨a, i⟩`. An
automorphism permutes the summands (`JIso.map_single`), which gives the wreath products and the
orbits.

For the invariant ring the paper averages over the compact group `Aut(J)`. Here a polynomial in the
eigenvalues that is symmetric in every block of variables is averaged over the permutations inside
the blocks only: the average of a monomial is a product of symmetric polynomials in the single
blocks, and each of these extends to an invariant polynomial on its summand by Proposition 7.6.
-/
import GibbsChart.Invariants
import GibbsChart.Isotypic
import Mathlib.GroupTheory.SemidirectProduct

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module MvPolynomial

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  {α : Type*} [Fintype α] {m : α → ℕ} {K : α → Type*}
  [∀ a, NormedAddCommGroup (K a)] [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)]

variable (m K) in
/-- The direct sum `⨁_a K_a^{⊕ m_a}`. -/
abbrev IsoSum : Type _ := PiLp 2 fun p : Σ a, Fin (m a) => K p.1

/-! ### The automorphism group -/

variable (m K) in
/-- The group `∏_a Aut(K_a) ≀ S_{m_a}`. The wreath product is the semidirect product of the group of
functions `Fin (m a) → Aut(K_a)` with `S_{m_a}`, which permutes the arguments. -/
abbrev WreathProd : Type _ :=
  ∀ a, (Fin (m a) → JAut (K a)) ⋊[mulAutArrow] Equiv.Perm (Fin (m a))

/-- An automorphism of `⨁_a K_a^{⊕ m_a}` permutes the copies of each `K_a` and acts on each copy by
an automorphism of `K_a`. -/
lemma exists_perm_aut (hK : ∀ a, IsSimple (K a)) (hne : ∀ a b, Nonempty (JIso (K a) (K b)) → a = b)
    (g : JAut (IsoSum m K)) :
    ∃ (σ : ∀ a, Equiv.Perm (Fin (m a))) (f : ∀ a, Fin (m a) → JAut (K a)),
      ∀ x a i, g.1 x ⟨a, σ a i⟩ = (f a i).1 (x ⟨a, i⟩) := by
  classical
  obtain ⟨τ, f, hf⟩ := JIso.exists_equiv (fun p : Σ a, Fin (m a) => hK p.1)
    (fun p : Σ a, Fin (m a) => hK p.1) (JIso.ofAut g)
  have h1 : ∀ a i, ∃ (j : Fin (m a)) (f : JAut (K a)), τ ⟨a, i⟩ = ⟨a, j⟩ ∧
      ∀ x : IsoSum m K, g.1 x ⟨a, j⟩ = f.1 (x ⟨a, i⟩) := fun a i => by
    have h2 : ∀ x : IsoSum m K, g.1 x (τ ⟨a, i⟩) = (f ⟨a, i⟩).1 (x ⟨a, i⟩) := fun x => by
      refine Eq.trans ?_ (JIso.piCongr_apply (K := fun p : Σ a, Fin (m a) => K p.1)
        (K' := fun p : Σ a, Fin (m a) => K p.1) τ f x ⟨a, i⟩)
      rw [← hf]; rfl
    revert h2
    generalize f ⟨a, i⟩ = f'
    revert f'
    rcases τ ⟨a, i⟩ with ⟨b, j⟩
    intro f' h2
    obtain rfl : a = b := hne _ _ ⟨f'⟩
    exact ⟨j, f'.toAut, rfl, h2⟩
  choose s f' hs hf' using h1
  have h3 : ∀ a, Function.Bijective (s a) := fun a => Finite.injective_iff_bijective.1
    fun i j h => by
      have h4 := τ.injective ((hs a i).trans ((congrArg (Sigma.mk a) h).trans (hs a j).symm))
      simpa using h4
  exact ⟨fun a => Equiv.ofBijective (s a) (h3 a), f', fun x a i => hf' a i x⟩

/-- The automorphism of `⨁_a K_a^{⊕ m_a}` given by permutations and automorphisms of the copies. -/
noncomputable def wreathAut (w : WreathProd m K) : JAut (IsoSum m K) :=
  (JIso.piCongr (K := fun p : Σ a, Fin (m a) => K p.1) (K' := fun p : Σ a, Fin (m a) => K p.1)
    (Equiv.sigmaCongrRight fun a => (w a).right) fun p =>
      JIso.ofAut ((w p.1).left ((w p.1).right p.2))).toAut

lemma wreathAut_apply (w : WreathProd m K) (x : IsoSum m K) (a : α) (i : Fin (m a)) :
    (wreathAut w).1 x ⟨a, i⟩ = ((w a).left i).1 (x ⟨a, (w a).right⁻¹ i⟩) := by
  obtain ⟨j, rfl⟩ := (w a).right.surjective i
  rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  exact JIso.piCongr_apply (K := fun p : Σ a, Fin (m a) => K p.1)
    (K' := fun p : Σ a, Fin (m a) => K p.1) (Equiv.sigmaCongrRight fun a => (w a).right)
    (fun p => JIso.ofAut ((w p.1).left ((w p.1).right p.2))) x ⟨a, j⟩

/-- Proposition 7.7, the automorphism group of `⨁_a K_a^{⊕ m_a}`. -/
theorem isoSum_aut (hK : ∀ a, IsSimple (K a))
    (hne : ∀ a b, Nonempty (JIso (K a) (K b)) → a = b) :
    ∃ Θ : WreathProd m K ≃* JAut (IsoSum m K), ∀ w x a i,
      (Θ w).1 x ⟨a, i⟩ = ((w a).left i).1 (x ⟨a, (w a).right⁻¹ i⟩) := by
  classical
  have hmul : ∀ w w' : WreathProd m K, wreathAut (w * w') = wreathAut w * wreathAut w' :=
    fun w w' => Subtype.ext <| LinearEquiv.ext fun x => PiLp.ext fun ⟨a, i⟩ => by
      rw [JAut.coe_mul_apply, wreathAut_apply, wreathAut_apply, wreathAut_apply, Pi.mul_apply,
        SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_inv_rev]
      rfl
  let Θ : WreathProd m K →* JAut (IsoSum m K) := MonoidHom.mk' wreathAut hmul
  have hinj : Function.Injective Θ := (injective_iff_map_eq_one Θ).2 fun w hw => by
    have h1 : ∀ (x : IsoSum m K) a i,
        ((w a).left i).1 (x ⟨a, (w a).right⁻¹ i⟩) = x ⟨a, i⟩ := fun x a i => by
      rw [← wreathAut_apply]
      exact congrArg (fun g : JAut (IsoSum m K) => g.1 x ⟨a, i⟩) hw
    have h2 : ∀ a i, (w a).right⁻¹ i = i := fun a i => by
      by_contra h
      have := (hK a).1
      have h3 := h1 (single ⟨a, i⟩ (e : K a)) a i
      rw [single_same, single_ne fun h' => h (by simpa using h'), map_zero] at h3
      exact e_ne_zero h3.symm
    funext a
    refine SemidirectProduct.ext (funext fun i => Subtype.ext (LinearEquiv.ext fun y => ?_)) ?_
    · have h3 := h1 (single ⟨a, i⟩ y) a i
      rw [h2, single_same] at h3
      exact h3
    · exact inv_eq_one.1 (Equiv.ext (h2 a))
  have hsur : Function.Surjective Θ := fun g => by
    obtain ⟨σ, f, h⟩ := exists_perm_aut hK hne g
    refine ⟨fun a => ⟨fun i => f a ((σ a)⁻¹ i), σ a⟩, Subtype.ext <| LinearEquiv.ext fun x =>
      PiLp.ext fun ⟨a, i⟩ => ?_⟩
    refine (wreathAut_apply _ x a i).trans ?_
    rw [← h]
    obtain ⟨j, rfl⟩ := (σ a).surjective i
    change g.1 x ⟨a, σ a ((σ a)⁻¹ (σ a j))⟩ = _
    rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  exact ⟨MulEquiv.ofBijective Θ ⟨hinj, hsur⟩, wreathAut_apply⟩

/-- Proposition 7.7, the automorphism group: for `φ : J ≅ ⨁_a K_a^{⊕ m_a}` with pairwise
nonisomorphic simple `K_a` there is an isomorphism `Θ : ∏_a Aut(K_a) ≀ S_{m_a} ≅ Aut(J)`; the
element with the permutations `σ_a` and the automorphisms `f_{a,i}` acts by
`(g x)_{a,i} = f_{a,i} (x_{a,σ_a⁻¹(i)})`. -/
theorem isotypic_aut (φ : JIso J (IsoSum m K)) (hK : ∀ a, IsSimple (K a))
    (hne : ∀ a b, Nonempty (JIso (K a) (K b)) → a = b) :
    ∃ Θ : WreathProd m K ≃* JAut J, ∀ w x a i,
      φ.1 ((Θ w).1 x) ⟨a, i⟩ = ((w a).left i).1 (φ.1 x ⟨a, (w a).right⁻¹ i⟩) := by
  obtain ⟨Θ, hΘ⟩ := isoSum_aut (m := m) hK hne
  refine ⟨Θ.trans φ.symm.autCongr, fun w x a i => ?_⟩
  rw [← hΘ]
  change φ.1 (φ.symm.1 ((Θ w).1 (φ.1 x))) _ = _
  rw [φ.apply_symm_apply]

/-! ### The orbits -/

lemma map_univ_comp_perm {ι β : Type*} [Fintype ι] (f : ι → β) (σ : Equiv.Perm ι) :
    (univ : Finset ι).val.map (f ∘ σ) = (univ : Finset ι).val.map f := by
  rw [← Multiset.map_map]
  exact congrArg _ (congrArg Finset.val (map_univ_equiv σ))

variable [∀ a, FiniteDimensional ℝ (K a)] [∀ a, TraceForm (K a)]

/-- Proposition 7.7, the orbits: `x` and `y` lie in the same orbit of `Aut(J)` exactly when for
every `a` the multisets of the component spectra `spec x_{a,i}` and `spec y_{a,i}` agree. -/
theorem isotypic_orbit (φ : JIso J (IsoSum m K)) (hK : ∀ a, IsSimple (K a))
    (hne : ∀ a b, Nonempty (JIso (K a) (K b)) → a = b) (x y : J) :
    (∃ g : JAut J, g.1 x = y) ↔
      ∀ a, (univ : Finset (Fin (m a))).val.map (fun i => spec (φ.1 x ⟨a, i⟩)) =
        (univ : Finset (Fin (m a))).val.map fun i => spec (φ.1 y ⟨a, i⟩) := by
  constructor
  · rintro ⟨g, rfl⟩ a
    obtain ⟨σ, f, h⟩ := exists_perm_aut hK hne (φ.autCongr g)
    have h1 : ∀ i, spec (φ.1 (g.1 x) ⟨a, σ a i⟩) = spec (φ.1 x ⟨a, i⟩) := fun i => by
      rw [← (f a i).spec_map (φ.1 x ⟨a, i⟩), ← h, φ.autCongr_apply, φ.symm_apply_apply]
    have h2 : (fun i => spec (φ.1 x ⟨a, i⟩)) =
        (fun i => spec (φ.1 (g.1 x) ⟨a, i⟩)) ∘ σ a := funext fun i => (h1 i).symm
    rw [h2, map_univ_comp_perm]
  · intro h
    choose σ hσ using fun a => exists_perm_of_map_eq (h a)
    choose f hf using fun (a : α) (i : Fin (m a)) =>
      ((hK a).frameTransitive.spec_eq_iff_orbit (φ.1 x ⟨a, i⟩) (φ.1 y ⟨a, σ a i⟩)).1
        (congrFun (hσ a) i)
    refine ⟨φ.symm.autCongr (wreathAut fun a => ⟨fun i => f a ((σ a)⁻¹ i), σ a⟩),
      φ.1.injective (PiLp.ext fun ⟨a, i⟩ => ?_)⟩
    change φ.1 (φ.symm.1 ((wreathAut _).1 (φ.1 x))) _ = _
    rw [φ.apply_symm_apply, wreathAut_apply]
    change (f a ((σ a)⁻¹ i)).1 (φ.1 x ⟨a, (σ a)⁻¹ i⟩) = _
    rw [hf, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

/-! ### The invariant ring -/

variable (m K) in
/-- The indices of the eigenvalues `λ^{(a,i)}_k` with `k = 1, …, r_a` and `r_a = rank K_a`. -/
abbrev EigIdx : Type _ := Σ p : Σ a, Fin (m a), Fin (rank (K p.1))

/-- The permutation of the eigenvalue variables that moves the block `(a, i)` to the block
`(a, σ_a(i))` and permutes the variables in it by `ρ_{a,i}`. -/
def blockPerm (σ : ∀ a, Equiv.Perm (Fin (m a)))
    (ρ : ∀ p : Σ a, Fin (m a), Equiv.Perm (Fin (rank (K p.1)))) : Equiv.Perm (EigIdx m K) where
  toFun q := ⟨⟨q.1.1, σ q.1.1 q.1.2⟩, ρ q.1 q.2⟩
  invFun q := ⟨⟨q.1.1, (σ q.1.1).symm q.1.2⟩, (ρ ⟨q.1.1, (σ q.1.1).symm q.1.2⟩).symm q.2⟩
  left_inv := by
    rintro ⟨⟨a, i⟩, k⟩
    have h : ∀ j, j = i →
        (⟨⟨a, j⟩, (ρ ⟨a, j⟩).symm (ρ ⟨a, i⟩ k)⟩ : EigIdx m K) = ⟨⟨a, i⟩, k⟩ := by
      rintro _ rfl; rw [Equiv.symm_apply_apply]
    exact h _ ((σ a).symm_apply_apply i)
  right_inv := by rintro ⟨⟨a, i⟩, k⟩; simp

variable (m K) in
/-- The algebra `⨂_a (ℝ[λ^{(a,1)}]^{S_{r_a}} ⊗ ⋯ ⊗ ℝ[λ^{(a,m_a)}]^{S_{r_a}})^{S_{m_a}}`, written as
an algebra of polynomials in all the variables: those that do not change when the variables inside a
block are permuted, or the blocks of one family are permuted. -/
noncomputable def multisym : Subalgebra ℝ (MvPolynomial (EigIdx m K) ℝ) where
  carrier := {p | ∀ σ ρ, rename (blockPerm σ ρ) p = p}
  mul_mem' ha hb σ ρ := by rw [map_mul, ha, hb]
  add_mem' ha hb σ ρ := by rw [map_add, ha, hb]
  algebraMap_mem' t σ ρ := by rw [MvPolynomial.algebraMap_eq, rename_C]

/-- The composition of a polynomial function with a linear map is a polynomial function. -/
lemma polyFun_comp {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {h : W → ℝ} (hh : h ∈ polyFun W)
    (l : V →ₗ[ℝ] W) : (fun x => h (l x)) ∈ polyFun V := by
  let c : (W → ℝ) →ₐ[ℝ] (V → ℝ) := AlgHom.pi fun x => Pi.evalAlgHom ℝ _ (l x)
  have h1 : polyFun W ≤ (polyFun V).comap c := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l', rfl⟩
    exact Algebra.subset_adjoin ⟨l' ∘ₗ l, rfl⟩
  exact h1 hh

/-- The symmetrization of a monomial in the eigenvalues is an invariant polynomial. -/
lemma FrameTransitive.exists_monomial {A ι : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [EuclideanJordan A] [FiniteDimensional ℝ A] [TraceForm A] [Fintype ι] [DecidableEq ι]
    (hA : FrameTransitive A) (F : Frame A ι) (d : ι → ℕ) :
    ∃ h ∈ invPoly A, ∀ (y : A) (t : ι → ℝ), spec y = (univ : Finset ι).val.map t →
      h y = ∑ ρ : Equiv.Perm ι, ∏ k, t (ρ k) ^ d k := by
  obtain ⟨Φ, hΦ, -⟩ := invariant_polynomials hA F
  let q : MvPolynomial ι ℝ := ∑ ρ : Equiv.Perm ι, ∏ k, X (ρ k) ^ d k
  have hq : q ∈ symmetricSubalgebra ι ℝ := (mem_symmetricSubalgebra q).2 fun s => by
    simp only [q, map_sum, map_prod, map_pow, rename_X]
    exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun ρ => rfl
  refine ⟨Φ.symm ⟨q, hq⟩, (Φ.symm ⟨q, hq⟩).2, fun y t hy => ?_⟩
  obtain ⟨g, rfl⟩ := (hA.spec_eq_iff_orbit (F.diag t) y).1 (by rw [spec_diag, hy])
  rw [(Φ.symm ⟨q, hq⟩).2.2, ← hΦ, Φ.apply_symm_apply]
  simp [q]

/-- Proposition 7.7, the invariant ring: `ℝ[J]^{Aut(J)}` is isomorphic to the algebra `multisym m K`
of the multisymmetric polynomials in the component eigenvalues. The value of an invariant polynomial
at `x` is the value of its image at the eigenvalues `b` of the components `x_{a,i}`, in any order
within a component. -/
theorem isotypic_invariants (φ : JIso J (IsoSum m K)) (hK : ∀ a, IsSimple (K a))
    (hne : ∀ a b, Nonempty (JIso (K a) (K b)) → a = b) :
    ∃ Φ : invPoly J ≃ₐ[ℝ] multisym m K, ∀ (f : invPoly J) (x : J) (b : EigIdx m K → ℝ),
      (∀ p, spec (φ.1 x p) = (univ : Finset (Fin (rank (K p.1)))).val.map fun k => b ⟨p, k⟩) →
        (f : J → ℝ) x = eval b (Φ f : MvPolynomial (EigIdx m K) ℝ) := by
  classical
  have hF : ∀ a, ∃ _F : Frame (K a) (Fin (rank (K a))), True := fun a =>
    ⟨(exists_frame_rank (0 : K a)).choose, trivial⟩
  choose F _ using hF
  let G : Frame J (EigIdx m K) := (Frame.sum fun p : Σ a, Fin (m a) => F p.1).mapIso φ.symm
  let Cond : J → (EigIdx m K → ℝ) → Prop := fun x b =>
    ∀ p, spec (φ.1 x p) = (univ : Finset (Fin (rank (K p.1)))).val.map fun k => b ⟨p, k⟩
  have hG : ∀ b, Cond (G.diag b) b := fun b p => by
    rw [Frame.mapIso_diag, φ.apply_symm_apply, Frame.sum_diag_apply, spec_diag]
  have hb : ∀ x, ∃ b, Cond x b := fun x => by
    choose F' b h using fun p => exists_frame_rank (φ.1 x p)
    exact ⟨fun q => b q.1 q.2, fun p => by rw [h, spec_diag]⟩
  have horb : ∀ {x b}, Cond x b → ∃ g : JAut J, g.1 (G.diag b) = x := fun {x b} h =>
    (isotypic_orbit φ hK hne _ _).2 fun a => by
      congr 1; funext i; rw [hG, h]
  -- the coordinates of two elements of an orbit differ by a block permutation
  have hperm : ∀ {x b} (g : JAut J), Cond (g.1 x) b → ∃ σ, Cond x (b ∘ blockPerm σ 1) :=
    fun {x b} g h => by
      choose σ hσ using fun a => exists_perm_of_map_eq
        ((isotypic_orbit φ hK hne x (g.1 x)).1 ⟨g, rfl⟩ a)
      exact ⟨σ, fun ⟨a, i⟩ => (congrFun (hσ a) i).trans (h ⟨a, σ a i⟩)⟩
  have hblock : ∀ σ ρ (b : EigIdx m K → ℝ), ∃ g : JAut J,
      g.1 (G.diag (b ∘ blockPerm σ ρ)) = G.diag b := fun σ ρ b =>
    (isotypic_orbit φ hK hne _ _).2 fun a => by
      rw [← map_univ_comp_perm (fun i => spec (φ.1 (G.diag b) ⟨a, i⟩)) (σ a)]
      congr 1; funext i
      rw [hG, Function.comp_apply, hG]
      exact map_univ_comp_perm (fun k => b ⟨⟨a, σ a i⟩, k⟩) (ρ ⟨a, i⟩)
  -- every multisymmetric polynomial comes from an invariant polynomial
  have hsur : ∀ P ∈ multisym m K, ∃ f ∈ invPoly J, ∀ b, f (G.diag b) = eval b P := fun P hP => by
    choose h hh hv using fun (p : Σ a, Fin (m a)) (d : Fin (rank (K p.1)) → ℕ) =>
      (hK p.1).frameTransitive.exists_monomial (F p.1) d
    let B := ∀ p : Σ a, Fin (m a), Equiv.Perm (Fin (rank (K p.1)))
    let f : J → ℝ := fun x => (Fintype.card B : ℝ)⁻¹ *
      ∑ d ∈ P.support, P.coeff d * ∏ p, h p (fun k => d ⟨p, k⟩) (φ.1 x p)
    have hf : ∀ x b, Cond x b → f x = eval b P := fun x b hx => by
      have h1 : ∀ ρ : B, eval (b ∘ blockPerm 1 ρ) P = eval b P := fun ρ => by
        rw [← eval_rename, hP]
      have h2 : ∑ d ∈ P.support, P.coeff d * ∏ p, h p (fun k => d ⟨p, k⟩) (φ.1 x p) =
          ∑ ρ : B, eval (b ∘ blockPerm 1 ρ) P := by
        simp only [eval_eq']
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [← mul_sum]
        congr 1
        rw [prod_congr rfl fun p _ => hv p _ _ _ (hx p), Fintype.prod_sum]
        refine sum_congr rfl fun ρ _ => ?_
        exact (Fintype.prod_sigma fun q : EigIdx m K => (b ∘ blockPerm 1 ρ) q ^ d q).symm
      change (Fintype.card B : ℝ)⁻¹ * _ = _
      rw [h2, sum_congr rfl fun ρ _ => h1 ρ, sum_const, card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    refine ⟨f, ⟨?_, fun g x => ?_⟩, fun b => hf _ _ (hG b)⟩
    · have h1 : f = (Fintype.card B : ℝ)⁻¹ • ∑ d ∈ P.support, P.coeff d •
          ∏ p, fun x => h p (fun k => d ⟨p, k⟩) (φ.1 x p) := by
        funext x; simp [f, Finset.sum_apply, Finset.prod_apply]
      rw [h1]
      refine Subalgebra.smul_mem _ ?_ _
      refine sum_mem fun d _ => ?_
      refine Subalgebra.smul_mem _ ?_ _
      refine prod_mem fun p _ => ?_
      exact polyFun_comp (hh p _).1 ((LinearMap.proj p ∘ₗ
        (WithLp.linearEquiv 2 ℝ (∀ p : Σ a, Fin (m a), K p.1)).toLinearMap) ∘ₗ φ.1.toLinearMap)
    · obtain ⟨b, h1⟩ := hb (g.1 x)
      obtain ⟨σ, h2⟩ := hperm g h1
      rw [hf _ _ h1, hf _ _ h2, ← eval_rename, hP]
  -- the restriction to the diagonal of `G`
  have hrange : (G.res.comp (invPoly J).val).range =
      ((evalFun (ι := EigIdx m K)).comp (multisym m K).val).range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨f, hf, hinv⟩, rfl⟩
      obtain ⟨p, hp⟩ := G.res_mem_range hf
      have h1 : ∀ b, eval b p = f (G.diag b) := fun b => by
        rw [← evalFun_apply]; exact congrFun hp b
      refine ⟨⟨p, fun σ ρ => MvPolynomial.funext fun b => ?_⟩, hp⟩
      obtain ⟨g, hg⟩ := hblock σ ρ b
      rw [eval_rename, h1, h1, ← hg, hinv]
    · rintro _ ⟨⟨P, hP⟩, rfl⟩
      obtain ⟨f, hf, h1⟩ := hsur P hP
      exact ⟨⟨f, hf⟩, funext fun b => (h1 b).trans (evalFun_apply P b).symm⟩
  have hi1 : Function.Injective (G.res.comp (invPoly J).val) := by
    rintro ⟨f, hf, hfi⟩ ⟨f', hf', hfi'⟩ hff
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨b, h1⟩ := hb x
    obtain ⟨g, rfl⟩ := horb h1
    change f _ = f' _
    rw [hfi, hfi']
    exact congrFun hff b
  have hi2 : Function.Injective ((evalFun (ι := EigIdx m K)).comp (multisym m K).val) :=
    evalFun_injective.comp Subtype.val_injective
  let Φ := (AlgEquiv.ofInjective _ hi1).trans
    ((Subalgebra.equivOfEq _ _ hrange).trans (AlgEquiv.ofInjective _ hi2).symm)
  have hΦ : ∀ f, (evalFun (ι := EigIdx m K)).comp (multisym m K).val (Φ f) =
      G.res.comp (invPoly J).val f := fun f =>
    congrArg Subtype.val ((AlgEquiv.ofInjective _ hi2).apply_symm_apply
      ((Subalgebra.equivOfEq _ _ hrange) (AlgEquiv.ofInjective _ hi1 f)))
  refine ⟨Φ, fun f x b h => ?_⟩
  obtain ⟨g, rfl⟩ := horb h
  rw [f.2.2, ← evalFun_apply]
  exact (congrFun (hΦ f) b).symm

end GibbsChart
