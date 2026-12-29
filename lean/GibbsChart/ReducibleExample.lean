/-
"Softmax Beyond the Simplex", Example 7.1: on the carrier `ℝ ⊕ Sym₂(ℝ)` the spectrum does not
separate the orbits of the automorphism group.

The scalar component of `(a, A)` is `⟨(a, A), c⟩` for the primitive idempotent `c = (1, 0)`. This is
the only primitive idempotent with `V_{1/2}(c) = 0`: a primitive idempotent of `Sym₂(ℝ)` has a
one-dimensional space `V_{1/2}`. So every automorphism fixes `c`, and the scalar component is
invariant.
-/
import GibbsChart.Carriers

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module

lemma map_univ_eq_sum {β : Type*} [Fintype β] (f : β → ℝ) :
    (univ : Finset β).val.map f = ∑ i, ({f i} : Multiset ℝ) := by
  rw [Finset.sum, ← Multiset.sum_map_singleton (Multiset.map f _), Multiset.map_map]; rfl

/-- The spectrum of an element of a direct sum is the union of the spectra of its components. -/
lemma pi_spec {κ : Type*} [Fintype κ] {J : κ → Type*} [∀ a, NormedAddCommGroup (J a)]
    [∀ a, InnerProductSpace ℝ (J a)] [∀ a, EuclideanJordan (J a)]
    [∀ a, FiniteDimensional ℝ (J a)] [∀ a, TraceForm (J a)] (x : PiLp 2 J) :
    spec x = ∑ a, spec (x a) := by
  classical
  choose n F s h using fun a => exists_frame (x a)
  have hx : x = (Frame.sum F).diag fun i => s i.1 i.2 := by
    ext a; rw [Frame.sum_diag_apply]; exact h a
  have h1 : ∀ a, spec (x a) = ∑ i, {s a i} := fun a => by
    conv_lhs => rw [h a, spec_diag]
    exact map_univ_eq_sum _
  rw [sum_congr rfl fun a _ => h1 a]
  conv_lhs => rw [hx, spec_diag]
  rw [map_univ_eq_sum, Fintype.sum_sigma]

lemma real_spec (x : ℝ) : spec x = {x} := by
  conv_lhs => rw [← realFrame_diag x]
  rw [spec_diag]; rfl

/-- The summands `ℝ` and `Sym₂(ℝ)`. -/
def Summand : Bool → Type
  | false => ℝ
  | true => Herm (Fin 2) ℝ

noncomputable instance : ∀ b, NormedAddCommGroup (Summand b)
  | false => inferInstanceAs (NormedAddCommGroup ℝ)
  | true => inferInstanceAs (NormedAddCommGroup (Herm (Fin 2) ℝ))

noncomputable instance : ∀ b, InnerProductSpace ℝ (Summand b)
  | false => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | true => inferInstanceAs (InnerProductSpace ℝ (Herm (Fin 2) ℝ))

noncomputable instance : ∀ b, EuclideanJordan (Summand b)
  | false => inferInstanceAs (EuclideanJordan ℝ)
  | true => inferInstanceAs (EuclideanJordan (Herm (Fin 2) ℝ))

instance : ∀ b, FiniteDimensional ℝ (Summand b)
  | false => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | true => inferInstanceAs (FiniteDimensional ℝ (Herm (Fin 2) ℝ))

instance : ∀ b, TraceForm (Summand b)
  | false => inferInstanceAs (TraceForm ℝ)
  | true => inferInstanceAs (TraceForm (Herm (Fin 2) ℝ))

/-- The carrier `ℝ ⊕ Sym₂(ℝ)`. -/
abbrev RealSym : Type := PiLp 2 Summand

/-- The element `(a, A)` of `ℝ ⊕ Sym₂(ℝ)`. -/
def RealSym.mk (a : ℝ) (A : Herm (Fin 2) ℝ) : RealSym :=
  WithLp.toLp 2 fun b => match b with | false => a | true => A

/-- The scalar component `P(a, A) = a`. -/
def RealSym.scalar (x : RealSym) : ℝ := x false

lemma RealSym.scalar_mk (a : ℝ) (A : Herm (Fin 2) ℝ) : (mk a A).scalar = a := rfl

lemma RealSym.spec_mk (a : ℝ) (A : Herm (Fin 2) ℝ) : spec (mk a A) = {a} + spec A := by
  rw [pi_spec, Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·) (real_spec a) rfl

lemma RealSym.rank_eq : rank RealSym = 3 := by
  rw [pi_rank, Fintype.sum_bool]
  change rank (Herm (Fin 2) ℝ) + rank ℝ = 3
  rw [Herm.rank_eq, real_rank, Fintype.card_fin]

lemma RealSym.finrank_eq : finrank ℝ RealSym = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (∀ b, Summand b)).finrank_eq, finrank_pi_fintype,
    Fintype.sum_bool]
  change finrank ℝ (Herm (Fin 2) ℝ) + finrank ℝ ℝ = 4
  rw [(table_sym (r := 2) le_rfl).1.dim, finrank_self]

/-- The number 1 as an element of the first summand. -/
def Summand.one : Summand false := (1 : ℝ)

/-- The primitive idempotent `(1, 0)`. -/
noncomputable def RealSym.unit : RealSym := single false Summand.one

lemma RealSym.isPrim_unit : IsPrim unit :=
  pi_isPrim.2 ⟨false, Summand.one, real_isPrim.2 rfl, rfl⟩

lemma RealSym.unit_false : unit false = Summand.one := single_same ..

lemma RealSym.unit_true : unit true = 0 :=
  single_ne (a := false) (b := true) (by decide) Summand.one

lemma RealSym.scalar_eq (x : RealSym) : x.scalar = ⟪x, unit⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_bool, unit_false, unit_true, inner_zero_right, zero_add]
  change x.scalar = ⟪x.scalar, (1 : ℝ)⟫_ℝ
  simp

/-- `(1, 0)` is the only primitive idempotent of `ℝ ⊕ Sym₂(ℝ)` with `V_{1/2}(c) = 0`. -/
lemma RealSym.half_eq_bot_iff {c : RealSym} (hc : IsPrim c) : V (1 / 2) c = ⊥ ↔ c = unit := by
  constructor
  · intro h
    obtain ⟨b, d, hd, rfl⟩ := pi_isPrim.1 hc
    cases b with
    | false =>
      have h1 : d = Summand.one := real_isPrim.1 hd
      rw [h1]; rfl
    | true =>
      exfalso
      have h1 : finrank ℝ (V (1 / 2) (d : Herm (Fin 2) ℝ)) = 1 :=
        (table_sym (r := 2) le_rfl).1.prim d hd
      have h2 : V (1 / 2) (d : Herm (Fin 2) ℝ) ≠ ⊥ := fun h0 => by
        rw [h0, finrank_bot] at h1; exact zero_ne_one h1
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
      refine hw0 ?_
      have h3 : (single true w : RealSym) ∈ V (1 / 2) (single true d : RealSym) := by
        rw [mem_V, single_mul_single]
        ext b
        cases b with
        | false => simp [single_ne]
        | true => simpa using mem_V.1 hw
      rw [h, Submodule.mem_bot] at h3
      simpa using congrArg (fun x : RealSym => x true) h3
  · rintro rfl
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [mem_V] at hv
    ext b
    have h1 := congrArg (fun x : RealSym => x b) hv
    cases b with
    | false =>
      have h2 : unit false ∘ⱼ v false = (1 / 2 : ℝ) • v false := h1
      rw [unit_false] at h2
      have h3 : (1 : ℝ) * v.scalar = (1 / 2 : ℝ) * v.scalar := h2
      change v.scalar = (0 : ℝ)
      linarith
    | true =>
      have h2 : unit true ∘ⱼ v true = (1 / 2 : ℝ) • v true := h1
      rw [unit_true, map_zero, LinearMap.zero_apply] at h2
      exact (smul_eq_zero.1 h2.symm).resolve_left (by norm_num)

/-- Every automorphism of `ℝ ⊕ Sym₂(ℝ)` fixes `(1, 0)`. -/
lemma RealSym.map_unit (g : JAut RealSym) : g.1 unit = unit := by
  refine (half_eq_bot_iff (g.map_prim isPrim_unit)).1 ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
  have h : g⁻¹.1 v ∈ V (1 / 2) unit := by
    rw [mem_V] at hv ⊢
    have h1 := congrArg g⁻¹.1 hv
    rwa [JAut.map_mul, JAut.coe_inv_apply, map_smul] at h1
  rw [(half_eq_bot_iff isPrim_unit).2 rfl, Submodule.mem_bot] at h
  have h2 := congrArg g.1 h
  rwa [JAut.coe_apply_inv, map_zero] at h2

/-- The element `x = (0, diag(1, 2))` of Example 7.1. -/
noncomputable def RealSym.x₀ : RealSym := mk 0 (Herm.diagonal ![1, 2])

/-- The element `y = (1, diag(0, 2))` of Example 7.1. -/
noncomputable def RealSym.y₀ : RealSym := mk 1 (Herm.diagonal ![0, 2])

/-- Example 7.1 (the restriction in Proposition 7.6 is necessary): on `J = ℝ ⊕ Sym₂(ℝ)`, of rank 3
and dimension 4, the elements `x = (0, diag(1, 2))` and `y = (1, diag(0, 2))` both have the
eigenvalues `0, 1, 2`. The polynomial `P(a, A) = a` is invariant under `Aut(J)`, and `P(x) = 0`,
`P(y) = 1`. So no automorphism carries `x` to `y`, `P` is not a function of the spectrum, and `J` is
not frame-transitive. -/
theorem RealSym.spectrum_not_complete :
    rank RealSym = 3 ∧ finrank ℝ RealSym = 4 ∧ spec x₀ = {0, 1, 2} ∧ spec y₀ = {0, 1, 2} ∧
      scalar ∈ invPoly RealSym ∧ scalar x₀ = 0 ∧ scalar y₀ = 1 ∧
      (∀ g : JAut RealSym, g.1 x₀ ≠ y₀) ∧ (¬ ∃ f : Multiset ℝ → ℝ, ∀ x, scalar x = f (spec x)) ∧
      ¬ FrameTransitive RealSym := by
  have hs : ∀ a : Fin 2 → ℝ, spec (Herm.diagonal a : Herm (Fin 2) ℝ) = {a 0, a 1} := fun a => by
    rw [← Herm.diagFrame_diag, spec_diag]; rfl
  have hx : spec x₀ = {0, 1, 2} := by rw [x₀, spec_mk, hs]; rfl
  have hy : spec y₀ = {0, 1, 2} := by
    rw [y₀, spec_mk, hs]
    change ({1} : Multiset ℝ) + {0, 2} = {0, 1, 2}
    rw [Multiset.singleton_add]; exact Multiset.cons_swap _ _ _
  have hinv : ∀ (g : JAut RealSym) x, scalar (g.1 x) = scalar x := fun g x => by
    rw [scalar_eq, scalar_eq, g.inner_map_left, map_unit]
  have h0 : scalar x₀ = 0 := rfl
  have h1 : scalar y₀ = 1 := rfl
  have hg : ∀ g : JAut RealSym, g.1 x₀ ≠ y₀ := fun g h => by
    have h2 := hinv g x₀
    rw [h, h0, h1] at h2
    exact one_ne_zero h2
  refine ⟨rank_eq, finrank_eq, hx, hy, ⟨?_, hinv⟩, h0, h1, hg, ?_, fun h => ?_⟩
  · refine Algebra.subset_adjoin ⟨(innerₛₗ ℝ unit : RealSym →ₗ[ℝ] ℝ), ?_⟩
    funext x
    rw [scalar_eq, real_inner_comm]; rfl
  · rintro ⟨f, hf⟩
    have h2 := (hf x₀).trans ((congrArg f (hx.trans hy.symm)).trans (hf y₀).symm)
    rw [h0, h1] at h2
    exact zero_ne_one h2
  · obtain ⟨g, h2⟩ := (h.spec_eq_iff_orbit x₀ y₀).1 (hx.trans hy.symm)
    exact hg g h2

end GibbsChart
