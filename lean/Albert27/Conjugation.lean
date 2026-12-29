/-
"Albert 27", Theorem 9.3, the invariant theory: `(Sym³ 𝔣₄)^{F₄} = 0`.

The paper takes this from the degrees 2, 6, 8, 12 of the basic invariants of `𝔣₄`. Here it follows
from a stronger statement with a direct proof: for `n = 26` every derivation `A` is conjugate to
`-A` under `Aut(J)`. So an invariant function `F` on `Der(J)` with `F(-A) = -F(A)` is 0.

The proof has three steps.

(1) `A` kills an idempotent vector. Let `u` be an eigenvector of `A²` for its lowest eigenvalue
`μ < 0`. With `v = Au` one finds `A²x = 4μx` for `x = μ u*u + v*v`, so `x = 0`, then `u*v = 0` and
`A(u*u) = 0`. The kernel of `A` is closed under `*` and contains `u*u ≠ 0`, and so it contains an
idempotent vector `w`.

(2) `A` kills a frame. It acts on the eigenspace of `L_w` for -1, which has the odd dimension 9, and
kills a vector `y` there; `w` and `y` give a frame `(a, b, c)`.

(3) A skew operator on a Euclidean space `S` is conjugate to its negative: there is a subspace `P`
of `S` such that `A` exchanges `P` and its orthogonal complement in `S`, and the reflection `h` that
is -1 on `P` satisfies `hA = -Ah`. For `S = V₁₂` the map `h` is a product of reflections in vectors,
and these are induced by automorphisms (`exists_flip`). An operator of `Der(J)` that kills the frame
is determined by its restriction to `V₁₂` (`IsCarrier.isotropy_frame`).
-/
import Albert27.AdjointModule
import Albert27.Components

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-! ### Skew operators on subspaces -/

/-- A self-adjoint operator has an eigenvector in every invariant subspace that is not 0. -/
lemma IsCarrier.exists_eigen {T : Module.End ℝ V} (hT : ∀ x y, E.B (T x) y = E.B x (T y))
    (S : Submodule ℝ V) (hS : ∀ x ∈ S, T x ∈ S) (h0 : S ≠ ⊥) :
    ∃ u ∈ S, u ≠ 0 ∧ ∃ μ : ℝ, T u = μ • u := by
  have := hE.finite
  let _ : NormedAddCommGroup V := hE.innerCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore hE.innerCore.toCore
  have h1 : T.IsSymmetric := hT
  have h2 := h1.restrict_invariant hS
  by_contra hne
  have h3 : Subsingleton S := h2.subsingleton_of_no_eigenvalue_finiteDimensional fun μ => by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    by_contra hx0
    exact hne ⟨x, x.2, fun h => hx0 (Subtype.ext h), μ,
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx)⟩
  exact h0 (Submodule.subsingleton_iff_eq_bot.1 h3)

omit hE in
private lemma skew_sq {A : Module.End ℝ V} (hA : ∀ x y, E.B (A x) y = -E.B x (A y)) (x y : V) :
    E.B ((A * A) x) y = E.B x ((A * A) y) := by
  change E.B (A (A x)) y = E.B x (A (A y))
  rw [hA, hA, neg_neg]

omit hE in
private lemma skew_self {A : Module.End ℝ V} (hA : ∀ x y, E.B (A x) y = -E.B x (A y)) (x : V) :
    E.B (A x) x = 0 := by
  have := hA x x
  rw [E.symm x] at this
  linarith

omit hE in
private lemma mem_sup_line {P : Submodule ℝ V} {u x : V} :
    x ∈ P ⊔ Submodule.span ℝ {u} ↔ ∃ p ∈ P, ∃ r : ℝ, p + r • u = x := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, y, hy, h⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨p, hp, r, h⟩
  · rintro ⟨p, hp, r, h⟩
    exact ⟨p, hp, r • u, Submodule.mem_span_singleton.2 ⟨r, rfl⟩, h⟩

/-- For a skew operator `A` and an invariant subspace `S` there is a subspace `P` of `S` such that
`A` maps `P` into the orthogonal complement of `P` in `S` and conversely. If the dimension of `S` is
odd, then `A` kills a vector of `S` that is not 0. -/
theorem IsCarrier.exists_exchange {A : Module.End ℝ V} (hA : ∀ x y, E.B (A x) y = -E.B x (A y))
    (S : Submodule ℝ V) (hS : ∀ x ∈ S, A x ∈ S) :
    (∃ P ≤ S, (∀ p ∈ P, ∀ p' ∈ P, E.B (A p) p' = 0) ∧
      ∀ x ∈ S, (∀ p ∈ P, E.B x p = 0) → A x ∈ P) ∧
    (Odd (finrank ℝ S) → ∃ y ∈ S, y ≠ 0 ∧ A y = 0) := by
  classical
  have := hE.finite
  -- a subspace with these properties of the largest dimension
  let good : ℕ → Prop := fun d => ∃ P ≤ S, (∀ p ∈ P, A (A p) ∈ P) ∧
    (∀ p ∈ P, ∀ p' ∈ P, E.B (A p) p' = 0) ∧ finrank ℝ P = d
  have g0 : good 0 := ⟨⊥, bot_le, fun p hp => by
      rw [Submodule.mem_bot] at hp; rw [hp, map_zero, map_zero]; exact zero_mem _,
    fun p hp p' _ => by rw [Submodule.mem_bot] at hp; rw [hp, map_zero, map_zero]; rfl,
    finrank_bot ℝ V⟩
  have hb : ∀ d, good d → d ≤ finrank ℝ V := fun d ⟨P, _, _, _, h⟩ => h ▸ P.finrank_le
  obtain ⟨P, hPS, hP2, hP1, hd⟩ := Nat.findGreatest_spec (P := good) (Nat.zero_le (finrank ℝ V)) g0
  have hmax : ∀ d, good d → d ≤ finrank ℝ P := fun d h => by
    rw [hd]; exact Nat.le_findGreatest (hb d h) h
  -- the vectors of `S` orthogonal to `P` and `AP`
  have hR : ∀ x ∈ S, (∀ p ∈ P, E.B x p = 0) → (∀ p ∈ P, E.B x (A p) = 0) → x = 0 := by
    let R : Submodule ℝ V :=
      { carrier := {x | x ∈ S ∧ ∀ p ∈ P, E.B x p = 0 ∧ E.B x (A p) = 0}
        add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun p hp => by
          rw [map_add, LinearMap.add_apply, LinearMap.add_apply, (hx.2 p hp).1, (hx.2 p hp).2,
            (hy.2 p hp).1, (hy.2 p hp).2, add_zero]
          exact ⟨rfl, rfl⟩⟩
        zero_mem' := ⟨zero_mem _, fun p _ => by rw [map_zero]; exact ⟨rfl, rfl⟩⟩
        smul_mem' := fun r x hx => ⟨S.smul_mem r hx.1, fun p hp => by
          rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, (hx.2 p hp).1, (hx.2 p hp).2,
            smul_zero]
          exact ⟨rfl, rfl⟩⟩ }
    have hR0 : R = ⊥ := by
      by_contra h0
      obtain ⟨u, hu, hu0, μ, hμ⟩ := hE.exists_eigen (skew_sq hA) R (fun x hx =>
        ⟨hS _ (hS _ hx.1), fun p hp => by
          have h1 := (hx.2 _ (hP2 p hp)).1
          have h2 := (hx.2 _ (hP2 p hp)).2
          exact ⟨(skew_sq hA x p).trans h1, (skew_sq hA x (A p)).trans h2⟩⟩) h0
      have hμ : A (A u) = μ • u := hμ
      have huP : u ∉ P := fun h => hu0 (hE.eq_zero (hu.2 u h).1)
      have h1 : good (finrank ℝ (P ⊔ Submodule.span ℝ {u} : Submodule ℝ V)) := by
        refine ⟨_, sup_le hPS ((Submodule.span_singleton_le_iff_mem _ _).2 hu.1), ?_, ?_, rfl⟩
        · intro x hx
          obtain ⟨p, hp, r, rfl⟩ := mem_sup_line.1 hx
          rw [map_add, map_add, map_smul, map_smul, hμ, smul_comm]
          exact mem_sup_line.2 ⟨_, hP2 p hp, μ * r, by rw [mul_smul]⟩
        · intro x hx x' hx'
          obtain ⟨p, hp, r, rfl⟩ := mem_sup_line.1 hx
          obtain ⟨p', hp', r', rfl⟩ := mem_sup_line.1 hx'
          have e1 : E.B (A u) p' = 0 := by rw [hA, (hu.2 p' hp').2, neg_zero]
          have e2 : E.B (A p) u = 0 := by rw [E.symm, (hu.2 p hp).2]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hP1 p hp p' hp',
            e1, e2, skew_self hA, smul_zero, add_zero]
      have h2 := hmax _ h1
      have h3 : P < P ⊔ Submodule.span ℝ {u} := lt_of_le_of_ne le_sup_left fun h =>
        huP (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
      exact absurd (Submodule.finrank_lt_finrank_of_lt h3) (not_lt.2 h2)
    intro x hx h1 h2
    have : x ∈ R := ⟨hx, fun p hp => ⟨h1 p hp, h2 p hp⟩⟩
    rwa [hR0, Submodule.mem_bot] at this
  -- the orthogonal projection to `P`
  have hproj : ∀ x, ∃ p ∈ P, ∀ p' ∈ P, E.B (x - p) p' = 0 := fun x => by
    have hB : (E.B.restrict P).Nondegenerate := by
      have h : ∀ x : P, (∀ y, E.B.restrict P x y = 0) → x = 0 := fun x h =>
        Subtype.ext (hE.eq_zero (h x))
      exact ⟨h, fun x h3 => h x fun y => (E.symm x y).trans (h3 y)⟩
    refine ⟨_, (((E.B.restrict P).toDual hB).symm ((E.B x).domRestrict P)).2, fun p' hp' => ?_⟩
    have h := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) ((E.B x).domRestrict P)
      ⟨p', hp'⟩
    have h : E.B (((E.B.restrict P).toDual hB).symm ((E.B x).domRestrict P) : V) p' = E.B x p' := h
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  have hswap : ∀ x ∈ S, (∀ p ∈ P, E.B x p = 0) → A x ∈ P := fun x hx h => by
    obtain ⟨p, hp, h1⟩ := hproj (A x)
    have h2 : A x - p = 0 := hR _ (sub_mem (hS x hx) (hPS hp)) h1 fun p' hp' => by
      rw [map_sub, LinearMap.sub_apply, hA, h _ (hP2 p' hp'), E.symm p, hP1 p' hp' p hp, neg_zero,
        sub_zero]
    rw [sub_eq_zero.1 h2]; exact hp
  refine ⟨⟨P, hPS, hP1, hswap⟩, fun hodd => ?_⟩
  by_contra hne
  have hinj : ∀ y ∈ S, A y = 0 → y = 0 := fun y hy h => by
    by_contra h0; exact hne ⟨y, hy, h0, h⟩
  -- `S = P ⊕ Q` with `Q` the orthogonal complement, and `A` exchanges `P` and `Q`
  let Q : Submodule ℝ V := S ⊓ LinearMap.BilinForm.orthogonal E.B P
  have hQ : ∀ x, x ∈ Q ↔ x ∈ S ∧ ∀ p ∈ P, E.B x p = 0 := fun x =>
    and_congr Iff.rfl ⟨fun h p hp => (E.symm x p).trans (h p hp),
      fun h p hp => (E.symm p x).trans (h p hp)⟩
  have d1 : finrank ℝ P ≤ finrank ℝ Q := by
    refine LinearMap.finrank_le_finrank_of_injective (f := A.restrict fun p hp =>
      (hQ _).2 ⟨hS p (hPS hp), hP1 p hp⟩) ((injective_iff_map_eq_zero _).2 fun p hp => ?_)
    exact Subtype.ext (hinj p (hPS p.2) (congrArg Subtype.val hp))
  have d2 : finrank ℝ Q ≤ finrank ℝ P := by
    refine LinearMap.finrank_le_finrank_of_injective (f := A.restrict fun q hq =>
      hswap q ((hQ q).1 hq).1 ((hQ q).1 hq).2) ((injective_iff_map_eq_zero _).2 fun q hq => ?_)
    exact Subtype.ext (hinj q ((hQ q).1 q.2).1 (congrArg Subtype.val hq))
  have d3 : P ⊔ Q = S := by
    refine le_antisymm (sup_le hPS inf_le_left) fun x hx => ?_
    obtain ⟨p, hp, h1⟩ := hproj x
    exact Submodule.mem_sup.2 ⟨p, hp, x - p, (hQ _).2 ⟨sub_mem hx (hPS hp), h1⟩, by abel⟩
  have d4 : P ⊓ Q = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
    hE.eq_zero (((hQ x).1 hx.2).2 x hx.1)
  have d5 := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [d3, d4, finrank_bot] at d5
  obtain ⟨m, hm⟩ := hodd
  omega

/-! ### Every derivation kills a frame -/

/-- The idempotent vector of `IsCarrier.exists_idem` is a combination of `x` and `x*x`. So a
subspace that is closed under `*` and is not 0 contains an idempotent vector. -/
lemma IsCarrier.exists_idem_mem {S : Submodule ℝ V} (hS : ∀ x ∈ S, E.mul x x ∈ S) {x : V}
    (hx : x ∈ S) (hx0 : x ≠ 0) : ∃ w ∈ S, IsIdem E w := by
  obtain ⟨t, ht⟩ := exists_cubic_root (E.B x x / 2) (E.C x)
  set s := E.B x x with hs
  have hs0 : 0 < s := hE.pos x hx0
  have hC : E.C x = t ^ 3 - s / 2 * t := by linarith
  have hqx : E.B (E.mul x x) x = 3 * E.C x := by rw [C_def]; ring
  by_cases hv : E.mul x x + t • x = 0
  · have h1 : E.mul x x = -(t • x) := by rw [← add_eq_zero_iff_eq_neg, hv]
    have ht0 : t ≠ 0 := by
      rintro rfl
      have h2 := E.form_sq_sq x
      rw [h1, zero_smul, neg_zero, map_zero, ← hs] at h2
      have : 0 < 6⁻¹ * s ^ 2 := by positivity
      exact this.ne h2
    refine ⟨(-t⁻¹) • x, S.smul_mem _ hx, smul_ne_zero (neg_ne_zero.2 (inv_ne_zero ht0)) hx0, ?_⟩
    simp only [map_smul, LinearMap.smul_apply, h1, smul_neg, smul_smul]
    rw [← neg_smul]
    congr 1; field_simp
  · set v := E.mul x x + t • x with hvd
    set m := t ^ 2 - s / 6 with hm
    have hvv : E.mul v v = m • v := by
      simp only [hvd, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, E.sq_mul_sq,
        E.comm (E.mul x x) x, E.eiconal, ← hs, hC, hm]
      module
    have hm0 : m ≠ 0 := by
      intro h
      have h1 := E.form_sq_sq v
      rw [hvv, h, zero_smul, map_zero] at h1
      have h2 := hE.pos v hv
      have : 0 < 6⁻¹ * E.B v v ^ 2 := by positivity
      exact this.ne h1
    refine ⟨m⁻¹ • v, S.smul_mem _ (add_mem (hS x hx) (S.smul_mem t hx)),
      smul_ne_zero (inv_ne_zero hm0) hv, ?_⟩
    rw [map_smul, map_smul, LinearMap.smul_apply, hvv, smul_smul, smul_smul]
    congr 1; field_simp

/-- A derivation kills an idempotent vector. -/
lemma IsCarrier.der_kills_idem {A : Module.End ℝ V} (hA : A ∈ E.kerDefect) :
    ∃ w, IsIdem E w ∧ A w = 0 := by
  have := hE.finite
  by_cases hA0 : A = 0
  · obtain ⟨f⟩ := hE.exists_a_frame
    exact ⟨f.a, f.ha, by rw [hA0]; rfl⟩
  have hskew := der_skew hA
  have hder := der_mul hE.nondeg hA
  have hle : ∀ μ, (A * A).HasEigenvalue μ → μ ≤ 0 := fun μ h => by
    obtain ⟨u, hu⟩ := h.exists_hasEigenvector
    have h1 : A (A u) = μ • u := hu.apply_eq_smul
    have h2 : E.B (A (A u)) u = -E.B (A u) (A u) := hskew _ _
    rw [h1, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
    have h3 := hE.nonneg (A u)
    have h4 := hE.pos u hu.2
    by_contra h5
    have := mul_pos (not_le.1 h5) h4
    linarith
  -- a negative eigenvalue
  obtain ⟨ν, hν, hν0⟩ : ∃ ν, (A * A).HasEigenvalue ν ∧ ν < 0 := by
    have h0 : LinearMap.range A ≠ ⊥ := fun h => hA0 (LinearMap.range_eq_bot.1 h)
    obtain ⟨u, ⟨x, rfl⟩, hu0, μ, hμ⟩ := hE.exists_eigen (skew_sq hskew) (LinearMap.range A)
      (fun x _ => ⟨A x, rfl⟩) h0
    have h1 := Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hμ, hu0⟩)
    refine ⟨μ, h1, lt_of_le_of_ne (hle μ h1) fun h2 => hu0 ?_⟩
    have h3 : A (A (A x)) = 0 := by rw [h2, zero_smul] at hμ; exact hμ
    have h4 : A (A x) = 0 := hE.eq_zero (by rw [hskew, h3, map_zero, neg_zero])
    exact hE.eq_zero (by rw [hskew, h4, map_zero, neg_zero])
  -- the lowest eigenvalue
  obtain ⟨μ, hμ, hmin⟩ := Set.exists_min_image {μ | (A * A).HasEigenvalue μ} id
    (Module.End.finite_hasEigenvalue _) ⟨ν, hν⟩
  have hμ0 : μ < 0 := lt_of_le_of_lt (hmin ν hν) hν0
  obtain ⟨u, hu⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  have hu1 : A (A u) = μ • u := hu.apply_eq_smul
  have a1 : A (E.mul u u) = (2 : ℝ) • E.mul u (A u) := by
    rw [hder, E.comm (A u) u]; module
  have a2 : A (E.mul (A u) (A u)) = (2 * μ) • E.mul u (A u) := by
    rw [hder, hu1, map_smul, map_smul, LinearMap.smul_apply, E.comm (A u) u]; module
  have a3 : A (E.mul u (A u)) = μ • E.mul u u + E.mul (A u) (A u) := by
    rw [hder, hu1, map_smul, add_comm]
  have b1 : μ • E.mul u u + E.mul (A u) (A u) = 0 := by
    by_contra h0
    have h1 : (A * A) (μ • E.mul u u + E.mul (A u) (A u)) =
        (4 * μ) • (μ • E.mul u u + E.mul (A u) (A u)) := by
      change A (A _) = _
      rw [map_add, map_smul, a1, a2, map_add, map_smul, map_smul, map_smul, a3]
      module
    have h2 := hmin _ (Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 h1, h0⟩))
    simp only [id_eq] at h2
    linarith
  have b2 : E.mul u (A u) = 0 := by
    have h1 := congrArg A b1
    rw [map_add, map_smul, a1, a2, map_zero] at h1
    have h2 : (4 * μ) • E.mul u (A u) = 0 := by linear_combination (norm := module) h1
    exact (smul_eq_zero.1 h2).resolve_left (by linarith)
  have b3 : E.mul u u ≠ 0 := fun h => by
    have h1 := E.form_sq_sq u
    rw [h, map_zero] at h1
    have h2 := hE.pos u hu.2
    have : 0 < 6⁻¹ * E.B u u ^ 2 := by positivity
    exact this.ne h1
  obtain ⟨w, hw, hw'⟩ := hE.exists_idem_mem (S := LinearMap.ker A) (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hder, hx, map_zero, map_zero, LinearMap.zero_apply, add_zero]) (x := E.mul u u)
    (by rw [LinearMap.mem_ker, a1, b2, smul_zero]) b3
  exact ⟨w, hw', hw⟩

/-- For `n = 26` a derivation kills a frame: it lies in a subalgebra `so(8)`. -/
theorem IsCarrier.der_kills_frame (hn : finrank ℝ V = 26) {A : Module.End ℝ V}
    (hA : A ∈ E.kerDefect) : ∃ f : Frame E, A f.a = 0 ∧ A f.b = 0 ∧ A f.c = 0 := by
  obtain ⟨w, hw, hAw⟩ := hE.der_kills_idem hA
  have h9 := hE.finrank_neg hw
  obtain ⟨y, hy, hy0, hAy⟩ := (hE.exists_exchange (der_skew hA) (neg E w) fun x hx => by
    have h1 := der_mul hE.nondeg hA w x
    rw [mem_neg.1 hx, hAw, map_zero, LinearMap.zero_apply, zero_add, map_neg] at h1
    exact mem_neg.2 h1.symm).2 (by rw [show finrank ℝ (neg E w) = 9 by omega]; decide)
  obtain ⟨s, -, hss⟩ := hE.exists_unit hy0 (c := 9 / 2) (by norm_num)
  refine ⟨frameOf hw ((neg E w).smul_mem s hy) hss, hAw, ?_, ?_⟩
  · change A (-((2⁻¹ : ℝ) • w) + s • y) = 0
    rw [map_add, map_neg, map_smul, map_smul, hAw, hAy, smul_zero, smul_zero, neg_zero, add_zero]
  · change A (-((2⁻¹ : ℝ) • w) - s • y) = 0
    rw [map_sub, map_neg, map_smul, map_smul, hAw, hAy, smul_zero, smul_zero, neg_zero, sub_zero]

/-! ### Reflections of `V₁₂` -/

/-- For a subspace `P` of `V₁₂` there is a product of Peirce reflections that fixes `c`, fixes or
exchanges `a` and `b`, is -1 on `P`, and fixes the vectors of `V₁₂` orthogonal to `P`. -/
theorem IsCarrier.exists_reflection (f : Frame E) (d : ℕ) : ∀ P ≤ f.U, finrank ℝ P = d →
    ∃ g ∈ reflGroup E, g f.c = f.c ∧ (g f.a = f.a ∧ g f.b = f.b ∨ g f.a = f.b ∧ g f.b = f.a) ∧
      (∀ y ∈ P, g y = -y) ∧ ∀ y ∈ f.U, (∀ p ∈ P, E.B y p = 0) → g y = y := by
  have := hE.finite
  induction d with
  | zero =>
    intro P _ hP
    rw [Submodule.finrank_eq_zero] at hP
    refine ⟨1, one_mem _, rfl, Or.inl ⟨rfl, rfl⟩, fun y hy => ?_, fun _ _ _ => rfl⟩
    rw [hP, Submodule.mem_bot] at hy
    rw [hy, map_zero, neg_zero]
  | succ d ih =>
    intro P hP hd
    obtain ⟨z, hz, hzz⟩ := hE.exists_form_eq P (by omega) (c := 9 / 2) (by norm_num)
    -- the orthogonal complement of `z` in `P`
    have d1 := finrank_inf_ker (E := E) P z
    have hz0 : z ∉ P ⊓ LinearMap.ker (E.B z) := fun h => by
      have h1 : E.B z z = 0 := h.2
      rw [hzz] at h1; norm_num at h1
    have d2 : finrank ℝ (P ⊓ LinearMap.ker (E.B z) : Submodule ℝ V) < finrank ℝ P :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h =>
        hz0 (by rw [h]; exact hz))
    obtain ⟨g, hg, gc, gab, g1, g2⟩ := ih (P ⊓ LinearMap.ker (E.B z)) (inf_le_left.trans hP)
      (by omega)
    obtain ⟨k, hk, ka, kb, kc, ky⟩ := exists_flip' f (hP hz) hzz
    obtain ⟨ra, rb, rc⟩ := refl_frame f
    have hr : ∀ y ∈ f.U, refl f.ha y = -y := fun y hy => by
      rw [refl_apply, reflMap_half f.ha hy.1]
    -- `s` is the reflection in `z`
    let s : V ≃ₗ[ℝ] V := refl f.ha * k
    have hs : s ∈ reflGroup E := mul_mem (refl_mem_reflGroup f.ha) hk
    have sa : s f.a = f.b := by change refl f.ha (k f.a) = _; rw [ka, rb]
    have sb : s f.b = f.a := by change refl f.ha (k f.b) = _; rw [kb, ra]
    have sc : s f.c = f.c := by change refl f.ha (k f.c) = _; rw [kc, rc]
    have sy : ∀ y ∈ f.U, s y = y - (4 / 9 * E.B z y) • z := fun y hy => by
      change refl f.ha (k y) = _
      rw [ky y hy, map_add, map_neg, map_smul, hr y hy, hr z (hP hz)]; module
    have sz : s z = -z := by rw [sy z (hP hz), hzz]; module
    have gz : g z = z := g2 z (hP hz) fun p hp => hp.2
    refine ⟨g * s, mul_mem hg hs, ?_, ?_, fun y hy => ?_, fun y hy h => ?_⟩
    · change g (s f.c) = _; rw [sc, gc]
    · rcases gab with ⟨ga, gb⟩ | ⟨ga, gb⟩
      · exact Or.inr ⟨by change g (s f.a) = _; rw [sa, gb], by change g (s f.b) = _; rw [sb, ga]⟩
      · exact Or.inl ⟨by change g (s f.a) = _; rw [sa, gb], by change g (s f.b) = _; rw [sb, ga]⟩
    · change g (s y) = _
      have h1 : y - (2 / 9 * E.B z y) • z ∈ P ⊓ LinearMap.ker (E.B z) :=
        ⟨sub_mem hy (P.smul_mem _ hz), by
          change E.B z (y - (2 / 9 * E.B z y) • z) = 0
          rw [map_sub, map_smul, hzz, smul_eq_mul]; ring⟩
      have h2 := g1 _ h1
      rw [map_sub, map_smul, gz] at h2
      rw [sy y (hP hy), map_sub, map_smul, gz]
      linear_combination (norm := module) h2
    · change g (s y) = _
      rw [sy y hy, E.symm z, h z hz, mul_zero, zero_smul, sub_zero]
      exact g2 y hy fun p hp => h p hp.1

/-- For `n = 26` every derivation `A` is conjugate to `-A`: there is an automorphism `g` with
`g A g⁻¹ = -A`. It can be taken as a product of Peirce reflections. -/
theorem IsCarrier.der_conj_neg (hn : finrank ℝ V = 26) (A : E.kerDefect) :
    ∃ g : Aut E, g.1 ∈ reflGroup E ∧ derRep E g A = -A := by
  have := hE.finite
  obtain ⟨f, ha, hb, hc⟩ := hE.der_kills_frame hn A.2
  have hU : ∀ x ∈ f.U, (A : Module.End ℝ V) x ∈ f.U := fun x hx => by
    have h1 := der_mul hE.nondeg A.2 f.a x
    have h2 := der_mul hE.nondeg A.2 f.b x
    rw [mem_half.1 hx.1, ha, map_zero, LinearMap.zero_apply, zero_add, map_smul] at h1
    rw [mem_half.1 hx.2, hb, map_zero, LinearMap.zero_apply, zero_add, map_smul] at h2
    exact ⟨mem_half.2 h1.symm, mem_half.2 h2.symm⟩
  obtain ⟨P, hP, h1, h2⟩ := (hE.exists_exchange (der_skew A.2) f.U hU).1
  obtain ⟨g, hg', gc, gab, g1, g2⟩ := hE.exists_reflection f _ P hP rfl
  have hg := reflGroup_le hg'
  refine ⟨⟨g, hg⟩, hg', ?_⟩
  -- `g A = -A g` on `V₁₂`
  have key : ∀ y ∈ f.U, g ((A : Module.End ℝ V) y) = -(A : Module.End ℝ V) (g y) := fun y hy => by
    -- the orthogonal projection of `y` to `P`
    obtain ⟨p, hp, hq⟩ : ∃ p ∈ P, ∀ p' ∈ P, E.B (y - p) p' = 0 := by
      have hB : (E.B.restrict P).Nondegenerate := by
        have h : ∀ x : P, (∀ y, E.B.restrict P x y = 0) → x = 0 := fun x h =>
          Subtype.ext (hE.eq_zero (h x))
        exact ⟨h, fun x h3 => h x fun y => (E.symm x y).trans (h3 y)⟩
      refine ⟨_, (((E.B.restrict P).toDual hB).symm ((E.B y).domRestrict P)).2, fun p' hp' => ?_⟩
      have h := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) ((E.B y).domRestrict P)
        ⟨p', hp'⟩
      have h : E.B (((E.B.restrict P).toDual hB).symm ((E.B y).domRestrict P) : V) p' =
        E.B y p' := h
      rw [map_sub, LinearMap.sub_apply, h, sub_self]
    have hqU : y - p ∈ f.U := sub_mem hy (hP hp)
    have e1 : g ((A : Module.End ℝ V) p) = (A : Module.End ℝ V) p :=
      g2 _ (hU p (hP hp)) (h1 p hp)
    have e2 : g ((A : Module.End ℝ V) (y - p)) = -(A : Module.End ℝ V) (y - p) :=
      g1 _ (h2 _ hqU hq)
    have e3 : g y = y - p - p := by
      have : y = (y - p) + p := by abel
      conv_lhs => rw [this]
      rw [map_add, g2 _ hqU hq, g1 p hp]; abel
    have : y = (y - p) + p := by abel
    conv_lhs => rw [this]
    rw [e3, map_add, map_add, e1, e2, map_sub _ (y - p) p]; abel
  have gsymm : g.symm f.c = f.c ∧
      (g.symm f.a = f.a ∧ g.symm f.b = f.b ∨ g.symm f.a = f.b ∧ g.symm f.b = f.a) := by
    refine ⟨(LinearEquiv.symm_apply_eq g).2 gc.symm, ?_⟩
    rcases gab with ⟨ga, gb⟩ | ⟨ga, gb⟩
    · exact Or.inl ⟨(LinearEquiv.symm_apply_eq g).2 ga.symm,
        (LinearEquiv.symm_apply_eq g).2 gb.symm⟩
    · exact Or.inr ⟨(LinearEquiv.symm_apply_eq g).2 gb.symm,
        (LinearEquiv.symm_apply_eq g).2 ga.symm⟩
  -- the derivation `g A g⁻¹ + A` kills the frame and `V₁₂`
  set T := derRep E ⟨g, hg⟩ A + A with hT
  have hTx : ∀ x, (T : Module.End ℝ V) x = g ((A : Module.End ℝ V) (g.symm x)) +
    (A : Module.End ℝ V) x := fun x => rfl
  have ta : (T : Module.End ℝ V) f.a = 0 := by
    rw [hTx, ha]
    rcases gsymm.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp [ha, hb]
  have tb : (T : Module.End ℝ V) f.b = 0 := by
    rw [hTx, hb]
    rcases gsymm.2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp [ha, hb]
  have tc : (T : Module.End ℝ V) f.c = 0 := by rw [hTx, hc, gsymm.1, hc, map_zero, add_zero]
  have tU : ∀ y ∈ f.U, (T : Module.End ℝ V) y = 0 := fun y hy => by
    have hy' : g.symm y ∈ f.U := by
      have hi := inv_mem hg
      have m1 := Aut.mem_half hi hy.1
      have m2 := Aut.mem_half hi hy.2
      change g.symm y ∈ half E (g.symm f.a) at m1
      change g.symm y ∈ half E (g.symm f.b) at m2
      rcases gsymm.2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at m1 <;> rw [h'] at m2
      · exact ⟨m1, m2⟩
      · exact ⟨m2, m1⟩
    rw [hTx, key _ hy', g.apply_symm_apply, neg_add_cancel]
  obtain ⟨φ, hφ, -, hbij⟩ := hE.isotropy_frame f
  have h3 : (⟨T.1, T.2, fun x hx => by
      rcases hx with rfl | rfl | rfl
      · exact ta
      · exact tb
      · exact tc⟩ : isotropy E {f.a, f.b, f.c}) = 0 := by
    refine (hbij hn).1.1 ?_
    rw [map_zero]
    refine Subtype.ext (LinearMap.ext fun y => Subtype.ext ?_)
    rw [hφ]
    exact tU y y.2
  have h4 : T = 0 := by
    have h5 : (T : Module.End ℝ V) = 0 := congrArg Subtype.val h3
    exact Subtype.ext h5
  exact eq_neg_of_add_eq_zero_left h4

/-- `(Sym³ 𝔣₄)^{F₄} = 0`, in the form that Theorem 9.3 uses: for `n = 26` a trilinear form `F` on
`Der(J)` that is invariant under `Aut(J)` satisfies `F(A,A,A) = 0`. So a symmetric one is 0. The
same holds for every invariant function with `F(-A) = -F(A)`; in particular the invariant
polynomials of `𝔣₄` have only parts of even degree. -/
theorem IsCarrier.no_invariant_cubic (hn : finrank ℝ V = 26) :
    (∀ F : E.kerDefect → ℝ, (∀ (g : Aut E) A, F (derRep E g A) = F A) → (∀ A, F (-A) = -F A) →
      ∀ A, F A = 0) ∧
    ∀ F : E.kerDefect →ₗ[ℝ] E.kerDefect →ₗ[ℝ] E.kerDefect →ₗ[ℝ] ℝ,
      (∀ (g : Aut E) A B C, F (derRep E g A) (derRep E g B) (derRep E g C) = F A B C) →
      (∀ A, F A A A = 0) ∧
      ((∀ A B C, F A B C = F B A C) → (∀ A B C, F A B C = F A C B) → F = 0) := by
  have h1 : ∀ F : E.kerDefect → ℝ, (∀ (g : Aut E) A, F (derRep E g A) = F A) →
      (∀ A, F (-A) = -F A) → ∀ A, F A = 0 := fun F h h' A => by
    obtain ⟨g, -, hg⟩ := hE.der_conj_neg hn A
    have := h g A
    rw [hg, h'] at this
    linarith
  refine ⟨h1, fun F hF => ?_⟩
  have h2 : ∀ A, F A A A = 0 := h1 (fun A => F A A A) (fun g A => hF g A A A) fun A => by
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  refine ⟨h2, fun s1 s2 => ?_⟩
  have h3 : ∀ A B, F A A B = 0 := fun A B => by
    have e1 := h2 (A + B)
    have e2 := h2 (A - B)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h2, s1 B A, s2 A B A,
      s2 B B A] at e1 e2
    have e3 := s1 A B B
    linarith
  ext A B C
  have e1 := h3 (A + B) C
  simp only [map_add, LinearMap.add_apply, h3, s1 B A] at e1
  change F A B C = 0
  linarith

end

end Albert27
