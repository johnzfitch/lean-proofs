/-
"Albert 27", Theorem 9.3: the isomorphism `(V₃)^𝔤 ≅ (Sym³ 𝔤)^𝔤 ⊕ ℂ∂T` for a simple Lie algebra.

Let `g` be a real Lie algebra with an invariant form `Φ` and a basis `e_a` such that
`Φ(e_a, e_b) = ε δ_{ab}`, `ε ≠ 0`, for example the compact form of a simple complex Lie algebra with
a multiple of the Killing form. Suppose that `g` has no invariant linear form and that every
invariant bilinear form is a multiple of `Φ`; these two conditions stand for "simple". The module
`V^k(g)` is a vector space over a field `K` that contains `ℝ`. The space `(Sym³ 𝔤)^𝔤` of the paper
is the space `invCubic g K` of the invariant symmetric trilinear forms on `g` with values in `K`.

`invariants_weight_three_equiv`: at every level `k` the map `(F, c) ↦ X_F + c ∂T` is a linear
isomorphism of `invCubic g K × K` with the space of the invariant vectors of conformal weight three
in `V^k(g)`. Here `X_F = Σ F(e_a, e_b, e_c) J_{-1}(e_a)J_{-1}(e_b)J_{-1}(e_c)|0⟩`.

The map is onto in every vacuum module (`CurrentModule.invThree_le_range`): by `VacuumThree.lean`
an invariant vector of weight three is the image of invariant tensors of degree 3, 2 and 1, the
invariant tensor of degree 2 gives `∂T`, and a tensor of degree 3 gives the vector of its
symmetrization. The map is injective in `V^k(g)` by `VacuumCubic.lean`. The theorem of Poincaré,
Birkhoff and Witt is not used.

The last theorem checks the hypotheses for the compact form of `𝔣₄`.
-/
import Albert27.NoWeightThree
import Albert27.VacuumCubic

namespace Albert27

open Module (Basis)

noncomputable section

section

variable {g : Type*} [LieRing g] [LieAlgebra ℝ g] {Φ : LinearMap.BilinForm ℝ g}
  {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module K M] [Module ℝ M]
  [IsScalarTower ℝ K M] {k : K} (S : CurrentModule g Φ K M k)

variable (g K) in
/-- The space `(Sym³ g)^g` of the paper, as the space of the invariant symmetric trilinear forms
on `g` with values in `K`. The invariant form of `g` identifies `g` with its dual. -/
def invCubic : Submodule K (g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) where
  carrier := {F | (∀ A B C, F A B C = F B A C) ∧ (∀ A B C, F A B C = F A C B) ∧
    ∀ X A B C : g, F ⁅X, A⁆ B C + F A ⁅X, B⁆ C + F A B ⁅X, C⁆ = 0}
  add_mem' := by
    rintro F G ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun A B C => ?_, fun A B C => ?_, fun X A B C => ?_⟩
    · simp only [LinearMap.add_apply]; rw [a1, b1]
    · simp only [LinearMap.add_apply]; rw [a2, b2]
    · simp only [LinearMap.add_apply]; linear_combination a3 X A B C + b3 X A B C
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => by simp⟩
  smul_mem' := by
    rintro c F ⟨a1, a2, a3⟩
    refine ⟨fun A B C => ?_, fun A B C => ?_, fun X A B C => ?_⟩
    · simp only [LinearMap.smul_apply]; rw [a1]
    · simp only [LinearMap.smul_apply]; rw [a2]
    · simp only [LinearMap.smul_apply, smul_eq_mul]; linear_combination c * a3 X A B C

/-- The symmetrization `Σ_σ F(A_{σ1}, A_{σ2}, A_{σ3})` of a real trilinear form, as a form with
values in `K`. -/
def symK (K : Type*) [Field K] [Algebra ℝ K] (F : g →ₗ[ℝ] g →ₗ[ℝ] Module.Dual ℝ g) :
    g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K :=
  (F + (LinearMap.lflip (R₀ := ℝ)).toLinearMap ∘ₗ F + F.flip +
    (LinearMap.lflip (R₀ := ℝ)).toLinearMap ∘ₗ F.flip +
    ((LinearMap.lflip (R₀ := ℝ)).toLinearMap ∘ₗ F).flip +
    ((LinearMap.lflip (R₀ := ℝ)).toLinearMap ∘ₗ F.flip).flip).compr₂
      (LinearMap.compRight ℝ (Algebra.linearMap ℝ K))

lemma symK_apply (F : g →ₗ[ℝ] g →ₗ[ℝ] Module.Dual ℝ g) (A B C : g) :
    symK K F A B C = algebraMap ℝ K (F A B C + F A C B + F B A C + F C A B + F B C A +
      F C B A) := rfl

lemma symK_mem {F : g →ₗ[ℝ] g →ₗ[ℝ] Module.Dual ℝ g}
    (hF : ∀ X A B C : g, F ⁅X, A⁆ B C + F A ⁅X, B⁆ C + F A B ⁅X, C⁆ = 0) :
    symK K F ∈ invCubic g K := by
  refine ⟨fun A B C => ?_, fun A B C => ?_, fun X A B C => ?_⟩
  · rw [symK_apply, symK_apply]; congr 1; ring
  · rw [symK_apply, symK_apply]; congr 1; ring
  · rw [symK_apply, symK_apply, symK_apply, ← map_add, ← map_add, ← map_zero (algebraMap ℝ K)]
    congr 1
    linear_combination hF X A B C + hF X A C B + hF X B A C + hF X C A B + hF X B C A +
      hF X C B A

namespace CurrentModule

/-- The invariant vectors of conformal weight three: `L_0 v = 3v` and `J_0(A)v = 0` for all
`A`. -/
def invThree : Submodule K M where
  carrier := {v | S.L 0 v = (3 : K) • v ∧ ∀ A, S.J 0 A v = 0}
  add_mem' := by
    rintro u v ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by rw [map_add, a1, b1, smul_add], fun A => by rw [map_add, a2, b2, add_zero]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun A => map_zero _⟩
  smul_mem' := by
    rintro c v ⟨a1, a2⟩
    exact ⟨by rw [map_smul, a1, smul_comm], fun A => by rw [map_smul, a2, smul_zero]⟩

variable {ι : Type*} [Fintype ι]

/-- The vector of a real trilinear form in `VacuumThree.lean` is the vector of its
symmetrization. -/
lemma c3_sym_eq (b : Basis ι ℝ g) (F : g →ₗ[ℝ] g →ₗ[ℝ] Module.Dual ℝ g) :
    c3 b F S.sym = S.cubic b (symK K F) := by
  have s1 : ∀ f : ι → ι → ι → M, ∑ i, ∑ j, ∑ l, f i j l = ∑ i, ∑ j, ∑ l, f i l j := fun f =>
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have s2 : ∀ f : ι → ι → ι → M, ∑ i, ∑ j, ∑ l, f i j l = ∑ i, ∑ j, ∑ l, f j i l := fun f =>
    Finset.sum_comm
  have key : c3 b F S.sym = ∑ i, ∑ j, ∑ l, (F (b i) (b j) (b l) + F (b i) (b l) (b j) +
      F (b j) (b i) (b l) + F (b l) (b i) (b j) + F (b j) (b l) (b i) + F (b l) (b j) (b i)) •
        S.s3 (b i) (b j) (b l) := by
    simp only [c3, sym_apply, smul_add, add_smul, Finset.sum_add_distrib]
    refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ rfl (s1 _)) (s2 _))
      ?_) ?_) ?_
    · rw [s2, s1]
    · rw [s1, s2]
    · rw [s1, s2, s1]
  rw [key, cubic_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => by rw [symK_apply, algebraMap_smul]

lemma L_zero_s2 (A B : g) : S.L 0 (S.s2 A B) = (3 : K) • S.s2 A B := by
  have h : S.Mon 3 (S.s2 A B) := Mon.cons 1 1 A _ (Mon.cons 0 0 B _ Mon.vac)
  have h3 := S.mon_L h
  rwa [Nat.cast_ofNat] at h3

variable [DecidableEq ι] {β : LinearMap.BilinForm ℝ g} {b : Basis ι ℝ g}
  (hs : ∀ x y, β x y = β y x) (hi : ∀ X A B : g, β ⁅X, A⁆ B = -β A ⁅X, B⁆)
  (hb : ∀ i j, β (b i) (b j) = if i = j then 1 else 0)

include hs hi hb

omit S in
/-- The operators `ad X` are skew for `Σ e_i ⊗ e_i`, for a form with values in `K`. -/
lemma move_K (f : g →ₗ[ℝ] K) (t : g →ₗ[ℝ] M) (X : g) :
    ∑ i, f (b i) • t ⁅X, b i⁆ = -∑ i, f ⁅X, b i⁆ • t (b i) := by
  have h1 : ∀ i, t ⁅X, b i⁆ = ∑ j, β ⁅X, b i⁆ (b j) • t (b j) := fun i =>
    (onb_apply hb t _).symm
  have h2 : ∀ j, f ⁅X, b j⁆ = ∑ i, β ⁅X, b j⁆ (b i) • f (b i) := fun j =>
    (onb_apply hb f _).symm
  simp only [h1, h2, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hi X (b j) (b i), hs (b j), neg_smul, neg_smul, neg_neg, smul_assoc, smul_comm]

/-- The vector of an invariant form is invariant. -/
lemma J_zero_cubic {F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K}
    (hF : ∀ X A B C : g, F ⁅X, A⁆ B C + F A ⁅X, B⁆ C + F A B ⁅X, C⁆ = 0) (X : g) :
    S.J 0 X (S.cubic b F) = 0 := by
  have sc : ∀ f : ι → ι → ι → M, ∑ i, ∑ j, ∑ l, f i j l = ∑ j, ∑ l, ∑ i, f i j l := fun f => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have e1 : ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) • S.s3 ⁅X, b i⁆ (b j) (b l) =
      -∑ i, ∑ j, ∑ l, F ⁅X, b i⁆ (b j) (b l) • S.s3 (b i) (b j) (b l) := by
    rw [sc, sc (fun i j l => F ⁅X, b i⁆ (b j) (b l) • S.s3 (b i) (b j) (b l))]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_neg_distrib]
    exact move_K hs hi hb ((F.flip (b j)).flip (b l)) ((S.s3.flip (b j)).flip (b l)) X
  have e2 : ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) • S.s3 (b i) ⁅X, b j⁆ (b l) =
      -∑ i, ∑ j, ∑ l, F (b i) ⁅X, b j⁆ (b l) • S.s3 (b i) (b j) (b l) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j l => -(F (b i) ⁅X, b j⁆ (b l) • _))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_neg_distrib]
    exact move_K hs hi hb ((F (b i)).flip (b l)) ((S.s3 (b i)).flip (b l)) X
  have e3 : ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) • S.s3 (b i) (b j) ⁅X, b l⁆ =
      -∑ i, ∑ j, ∑ l, F (b i) (b j) ⁅X, b l⁆ • S.s3 (b i) (b j) (b l) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_neg_distrib]
    exact move_K hs hi hb (F (b i) (b j)) (S.s3 (b i) (b j)) X
  simp only [cubic_apply, map_sum, map_smul, S.s3_inv, smul_add, Finset.sum_add_distrib]
  rw [e1, e2, e3, ← neg_add, ← neg_add, neg_eq_zero]
  simp only [← Finset.sum_add_distrib, ← add_smul, hF, zero_smul, Finset.sum_const_zero]

/-- `Σ_a J_{-2}(e_a)J_{-1}(e_a)|0⟩` is invariant. -/
lemma J_zero_s2 (X : g) : S.J 0 X (∑ i, S.s2 (b i) (b i)) = 0 := by
  have h : S.Ψ b (0, β, 0) = ∑ i, S.s2 (b i) (b i) := by
    change c3 b 0 S.sym + c2 b β S.s2 + c1 b 0 S.s1 = _
    simp [c3, c2, c1, hb]
  have h0 : ρ X ((0, β, 0) : Tens g) = 0 := by
    rw [ρ_apply]
    refine Prod.ext (lie_zero X) (Prod.ext ?_ (lie_zero X))
    refine LinearMap.ext fun A => LinearMap.ext fun B => ?_
    change ⁅X, (β : g →ₗ[ℝ] Module.Dual ℝ g)⁆ A B = 0
    rw [lie_two, hi]
    ring
  rw [← h, S.Ψ_lie hs hi hb, h0, map_zero]


/-- `∂T = L_{-1}T` is an invariant vector of conformal weight three. -/
lemma descendant_mem : S.L (-1) (S.suga b) ∈ S.invThree := by
  rw [S.L_suga]
  refine ⟨?_, fun X => ?_⟩
  · simp only [map_smul, map_sum, S.L_zero_s2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  · rw [map_smul, S.J_zero_s2 hs hi hb, smul_zero]

omit hs hi hb in
/-- The map `(F, c) ↦ X_F + c ∂T` from `(Sym³ g)^g ⊕ K` to the vacuum module. -/
def cubicMap (b : Basis ι ℝ g) : (invCubic g K × K) →ₗ[K] M :=
  (S.cubic b ∘ₗ (invCubic g K).subtype).coprod
    (LinearMap.toSpanSingleton K M (S.L (-1) (S.suga b)))

omit [DecidableEq ι] hs hi hb in
lemma cubicMap_apply (F : invCubic g K) (c : K) :
    S.cubicMap b (F, c) = S.cubic b F + c • S.L (-1) (S.suga b) := rfl

lemma cubicMap_mem (x : invCubic g K × K) : S.cubicMap b x ∈ S.invThree :=
  S.invThree.add_mem ⟨S.L_zero_cubic b x.1, S.J_zero_cubic hs hi hb x.1.2.2.2⟩
    (S.invThree.smul_mem x.2 (S.descendant_mem hs hi hb))

/-- **Theorem 9.3**, the invariant vectors of weight three in a vacuum module. Let `β` be an
invariant form on `g` with an orthonormal basis `e_a`. Suppose that an invariant linear form on
`g` is 0 and that every invariant bilinear form is a multiple of `β`, as for a simple Lie algebra.
Then in every vacuum module of the affine algebra of `g`, at every level, an invariant vector of
conformal weight three is `X_F + c ∂T` for an invariant symmetric trilinear form `F` on `g` with
values in `K` and a `c` in `K`. -/
theorem invThree_le_range (h1 : ∀ F : Module.Dual ℝ g, (∀ X A : g, F ⁅X, A⁆ = 0) → F = 0)
    (h2 : ∀ F : g →ₗ[ℝ] Module.Dual ℝ g, (∀ X A B : g, F ⁅X, A⁆ B + F A ⁅X, B⁆ = 0) →
      ∃ r : ℝ, ∀ A B, F A B = r * β A B) :
    S.invThree ≤ LinearMap.range (S.cubicMap b) := by
  rintro v ⟨hv, hv0⟩
  have : Module.Finite ℝ g := Module.Finite.of_basis b
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  obtain ⟨n, c, w, rfl⟩ := Submodule.mem_span_set'.1 (S.mem_span_Ψ hb hv)
  -- a sum of `n` copies of the tensors
  choose u hu using fun i => (w i).2
  let P : (Fin n → Tens g) →ₗ[ℝ] M := ∑ i, c i • (S.Ψ b ∘ₗ LinearMap.proj i)
  have hP : ∀ u, P u = ∑ i, c i • S.Ψ b (u i) := fun u => by
    simp only [P, LinearMap.sum_apply]; rfl
  have hPu : ∑ i, c i • (w i : M) = P u := by
    rw [hP]; exact Finset.sum_congr rfl fun i _ => by rw [hu]
  rw [hPu] at hv0 ⊢
  let B : LinearMap.BilinForm ℝ (Fin n → Tens g) :=
    ∑ i, (tensForm b).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)
  have hB : ∀ u u', B u u' = ∑ i, tensForm b (u i) (u' i) := fun u u' => by
    simp only [B, LinearMap.sum_apply]; rfl
  obtain ⟨u', hu'0, hu'⟩ := lift_invariant (β := B)
    (fun x y => by rw [hB, hB]; exact Finset.sum_congr rfl fun i _ => tensForm_symm b _ _)
    (fun x hx => by
      have h0 : ∀ i, 0 ≤ tensForm b (x i) (x i) := fun i => by
        by_cases h : x i = 0
        · rw [h, map_zero]
        · exact (tensForm_pos b h).le
      rw [hB]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun i _ => h0 i) ⟨i, Finset.mem_univ i, tensForm_pos b hi⟩)
    (fun X : g => LinearMap.pi fun i => ρ X ∘ₗ LinearMap.proj i)
    (fun X x y => by
      rw [hB, hB, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => tensForm_lie hs hi hb X _ _)
    P (fun X => (S.J 0 X).toAddMonoidHom) (fun X x => by
      change S.J 0 X (P x) = P _
      rw [hP, hP, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, S.Ψ_lie hs hi hb]; rfl) u hv0
  rw [← hu', hP]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  -- the invariant tensors
  have h0 : ∀ X, ρ X (u' i) = 0 := fun X => congrFun (hu'0 X) i
  have a1 : (u' i).2.2 = 0 := h1 _ fun X A => by
    have := LinearMap.congr_fun (congrArg (fun w : Tens g => w.2.2) (h0 X)) A
    change ⁅X, (u' i).2.2⁆ A = 0 at this
    rw [lie_dual] at this
    exact neg_eq_zero.1 this
  obtain ⟨r, hr⟩ := h2 (u' i).2.1 fun X A C => by
    have := LinearMap.congr_fun (LinearMap.congr_fun
      (congrArg (fun w : Tens g => w.2.1) (h0 X)) A) C
    change ⁅X, (u' i).2.1⁆ A C = 0 at this
    rw [lie_two] at this
    linarith
  have a3 : ∀ X A C D : g, (u' i).1 ⁅X, A⁆ C D + (u' i).1 A ⁅X, C⁆ D + (u' i).1 A C ⁅X, D⁆ = 0 :=
    fun X A C D => by
      have := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
        (congrArg (fun w : Tens g => w.1) (h0 X)) A) C) D
      change ⁅X, (u' i).1⁆ A C D = 0 at this
      rw [lie_three] at this
      linarith
  refine ⟨(⟨symK K (u' i).1, symK_mem a3⟩, algebraMap ℝ K r / 2), ?_⟩
  rw [cubicMap_apply, ← c3_sym_eq, S.L_suga, smul_smul, div_mul_cancel₀ _ two_ne_zero,
    algebraMap_smul]
  change _ = c3 b (u' i).1 S.sym + c2 b (u' i).2.1 S.s2 + c1 b (u' i).2.2 S.s1
  rw [a1, c1]
  simp only [LinearMap.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rw [c2, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.sum_eq_single j]
  · rw [hr, hb, ite_eq_left rfl, mul_one]
  · intro l _ hl
    rw [hr, hb, ite_eq_right (Ne.symm hl), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ j) h

end CurrentModule

end

/-! ### The isomorphism for the universal module -/

section Universal

open CurrentModule

variable {g : Type*} [LieRing g] [LieAlgebra ℝ g] {Φ : LinearMap.BilinForm ℝ g}
  (hs : ∀ x y, Φ x y = Φ y x) (hi : ∀ A B C : g, Φ ⁅A, B⁆ C = Φ A ⁅B, C⁆)
  {K : Type*} [Field K] [Algebra ℝ K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ}
  {b : Basis ι ℝ g}

/-- **Theorem 9.3 (No invariant weight-three vacuum primary)**, the isomorphism
`(V₃)^𝔤 ≅ (Sym³ 𝔤)^𝔤 ⊕ ℂ∂T` for the universal vacuum module, at every level `k`. Here `g` is a
real Lie algebra, not 0, with an invariant form `Φ` and a basis `e_a` such that
`Φ(e_a, e_b) = ε δ_{ab}`, `ε ≠ 0`, for example the compact form of a simple complex Lie algebra;
an invariant linear form on `g` is 0, and every invariant bilinear form is a multiple of `Φ`. The
module `V^k(g)` is a vector space over a field `K` that contains `ℝ`, and `(Sym³ 𝔤)^𝔤` is the space
`invCubic g K` of the invariant symmetric trilinear forms with values in `K`. The isomorphism maps
`(F, c)` to `X_F + c ∂T`, where `X_F = Σ F(e_a, e_b, e_c) J_{-1}(e_a)J_{-1}(e_b)J_{-1}(e_c)|0⟩` and
`∂T = L_{-1}T`, `T = Σ_a J_{-1}(e_a)J_{-1}(e_a)|0⟩`. -/
theorem invariants_weight_three_equiv (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0)
    (hε : ε ≠ 0) [Nonempty ι] (h1 : ∀ F : Module.Dual ℝ g, (∀ X A : g, F ⁅X, A⁆ = 0) → F = 0)
    (h2 : ∀ F : g →ₗ[ℝ] Module.Dual ℝ g, (∀ X A B : g, F ⁅X, A⁆ B + F A ⁅X, B⁆ = 0) →
      ∃ r : ℝ, ∀ A B, F A B = r * Φ A B) (k : K) :
    ∃ e : (invCubic g K × K) ≃ₗ[K] (currentUniv K k hs hi).invThree, ∀ F c,
      (e (F, c) : VkOf K k hs hi) = (currentUniv K k hs hi).cubic b F +
        c • (currentUniv K k hs hi).L (-1) ((currentUniv K k hs hi).suga b) := by
  have hsβ : ∀ x y, (ε⁻¹ • Φ) x y = (ε⁻¹ • Φ) y x := fun x y => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hs]
  have hiβ : ∀ X A B : g, (ε⁻¹ • Φ) ⁅X, A⁆ B = -(ε⁻¹ • Φ) A ⁅X, B⁆ := fun X A B => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      hi, hs A, hi, ← lie_skew A B, map_neg, smul_neg]
  have h2β : ∀ F : g →ₗ[ℝ] Module.Dual ℝ g, (∀ X A B : g, F ⁅X, A⁆ B + F A ⁅X, B⁆ = 0) →
      ∃ r : ℝ, ∀ A B, F A B = r * (ε⁻¹ • Φ) A B := fun F hF => by
    obtain ⟨r, hr⟩ := h2 F hF
    refine ⟨r * ε, fun A B => ?_⟩
    rw [hr, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc,
      mul_inv_cancel_left₀ hε]
  have hmem := (currentUniv K k hs hi).cubicMap_mem hsβ hiβ (onb_scaled hb hε)
  have hinj : Function.Injective
      (((currentUniv K k hs hi).cubicMap b).codRestrict _ hmem) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨F, c⟩ h
    have h' : (currentUniv K k hs hi).cubic b F +
        c • (currentUniv K k hs hi).L (-1) ((currentUniv K k hs hi).suga b) = 0 :=
      congrArg Subtype.val h
    obtain ⟨hF, hc⟩ := cubic_injective hs hi hb hε k F.2.1 F.2.2.1 h'
    exact Prod.ext (Subtype.ext hF) hc
  have hsurj : Function.Surjective
      (((currentUniv K k hs hi).cubicMap b).codRestrict _ hmem) := fun v => by
    obtain ⟨x, hx⟩ := (currentUniv K k hs hi).invThree_le_range hsβ hiβ (onb_scaled hb hε) h1
      h2β v.2
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun F c => rfl⟩

end Universal

/-! ### The compact form of `𝔣₄` -/

section F4

open EiconalAlgebra
open Module (finrank)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- The hypotheses of `invariants_weight_three_equiv` hold for the compact form `Der(J)` of `𝔣₄`
(`n = 26`) with the form `normForm`, so the isomorphism holds for `V^k(𝔣₄)` at every level. -/
theorem IsCarrier.invariants_weight_three_equiv (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K : Type*} [Field K]
    [Algebra ℝ K] (k : K) :
    let S := currentUniv K k (normForm_symm (E := E)) normForm_inv
    ∃ e : (invCubic E.kerDefect K × K) ≃ₗ[K] S.invThree, ∀ F c,
      (e (F, c) : VkOf K k (normForm_symm (E := E)) normForm_inv) =
        S.cubic b F + c • S.L (-1) (S.suga b) := by
  have hpos : 0 < finrank ℝ E.kerDefect := by rw [hE.finrank_der.2.2.2 hn]; norm_num
  have := Module.nontrivial_of_finrank_pos hpos
  have := b.index_nonempty
  refine Albert27.invariants_weight_three_equiv normForm_symm normForm_inv (ε := -1)
    (fun i j => ?_) (by norm_num) (hE.der_linear_zero hn) (fun F hF => ?_) k
  · rw [← neg_neg (normForm E (b i) (b j)), hb]
    split_ifs <;> simp
  · obtain ⟨r, hr⟩ := hE.der_form_unique hn F hF
    refine ⟨6 * r, fun A B => ?_⟩
    rw [hr, normForm_eq hE hn, derForm_apply]
    ring

end F4

end

end Albert27
