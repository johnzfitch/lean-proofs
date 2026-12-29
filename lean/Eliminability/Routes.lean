/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
Section 7, the statements around the double category `𝒫`: lossy compilers have no left inverse
(Proposition 7.2), the relation to the factorization theorem (Remark 7.5), and the least cost over
all routes (Remark 7.7).
-/
import Eliminability.DoubleCategory
import Eliminability.Factorization
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Data.DFinsupp.WellFounded

namespace Eliminability

open CategoryTheory

universe w v₁ v₂ v u

/-! ### Lossy compilers -/

/-- Definition 7.1: a map `c` from programs of `A` to programs of `B` is lossy if it sends two
programs that behave differently in `A` to the same program. -/
def Lossy {A B X : Type*} (beh : A → X) (c : A → B) : Prop := ∃ p q, beh p ≠ beh q ∧ c p = c q

/-- A lossy map has no left inverse. -/
theorem Lossy.not_leftInverse {A B X : Type*} {beh : A → X} {c : A → B} (h : Lossy beh c)
    (g : B → A) : g ∘ c ≠ id := by
  obtain ⟨p, q, hne, hc⟩ := h
  intro e
  have hp := congrFun e p
  have hq := congrFun e q
  simp only [Function.comp_apply, id_eq] at hp hq
  exact hne (by rw [← hp, ← hq, hc])

/-- The action of both classes of arrows on programs (text after Definition 7.1). Each environment
has programs, and each program has a behaviour in its environment. A composite of compilers acts as
the composite of the actions. -/
structure Programs {Env : Type u} (P : Runtimes.{v₁, v₂} Env) where
  /-- the programs of an environment -/
  Prog : Env → Type w
  /-- the possible behaviours of its programs -/
  Behaviour : Env → Type w
  /-- the behaviour of a program -/
  beh : ∀ {A : Env}, Prog A → Behaviour A
  /-- a compiler sends a program of `A` to a program of `B` -/
  actC : ∀ {A B : Env}, P.compile.Hom A B → Prog A → Prog B
  /-- a host arrow sends a guest to the host program that runs it. Here it goes from the guest to
  the host; the paper draws it from the host to the guest -/
  actH : ∀ {A B : Env}, P.host.Hom A B → Prog A → Prog B
  actC_id : ∀ A, actC (P.compile.id A) = id
  actC_comp : ∀ {A B C : Env} (f : P.compile.Hom A B) (g : P.compile.Hom B C),
    actC (P.compile.comp f g) = actC g ∘ actC f

/-- **Proposition 7.2 (Non-invertibility).** A lossy compile-class arrow `c : A ⇒ B` has no left
inverse: no map from programs of `B` to programs of `A` undoes it, and no compile-class arrow
`B ⇒ A` does. In particular no host-class arrow satisfies `h ∘ c = id` on programs. The paper
draws `h : A → B`, from the host to the guest, and it sends programs of `B` to programs of `A`. The
first part covers this map, and the last part covers arrows `h : B → A` that act in their own
direction. -/
theorem non_invertibility {Env : Type u} {P : Runtimes.{v₁, v₂} Env} (𝒜 : Programs.{w} P)
    {A B : Env} (c : P.compile.Hom A B) (hc : Lossy 𝒜.beh (𝒜.actC c)) :
    (∀ g : 𝒜.Prog B → 𝒜.Prog A, g ∘ 𝒜.actC c ≠ id) ∧
    (∀ c' : P.compile.Hom B A, P.compile.comp c c' ≠ P.compile.id A) ∧
    (∀ h : P.host.Hom B A, 𝒜.actH h ∘ 𝒜.actC c ≠ id) := by
  refine ⟨hc.not_leftInverse, fun c' e => hc.not_leftInverse (𝒜.actC c') ?_,
    fun h => hc.not_leftInverse _⟩
  rw [← 𝒜.actC_comp, e, 𝒜.actC_id]

/-- A model of the build constraint `//go:build !wasip1`. A package is a common file and a guarded
file, both matter to the native behaviour, and the compiler drops the guarded one. It is lossy, and
it still has a right inverse, so the proposition says nothing about the other order `c ∘ h`. -/
theorem lossy_example : Lossy (id : Byte × Byte → Byte × Byte) Prod.fst ∧
    ∃ h : Byte → Byte × Byte, Prod.fst ∘ h = id :=
  ⟨⟨(0, 0), (0, 1), by decide, rfl⟩, fun b => (b, 0), rfl⟩

/-! ### Minimal costs -/

/-- Remark 7.5: since `ℕ³` has no infinite descending chains, below every morphism `φ` there is one
with the same payload map whose cost is minimal among all morphisms with this payload map. -/
theorem CostModel.exists_minimal_cost {Rep : Type u} [Category.{v} Rep] (M : CostModel Rep)
    {A B : Rep} (φ : A ⟶ B) : ∃ ψ : A ⟶ B, M.U.map ψ = M.U.map φ ∧ M.cost ψ ≤ M.cost φ ∧
      ∀ χ : A ⟶ B, M.U.map χ = M.U.map φ → ¬ M.cost χ < M.cost ψ := by
  let s : Set Cost := {c | c ≤ M.cost φ ∧ ∃ ψ : A ⟶ B, M.U.map ψ = M.U.map φ ∧ M.cost ψ = c}
  obtain ⟨c, ⟨hc, ψ, hψ, rfl⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt (α := Cost)) s ⟨M.cost φ, le_rfl, φ, rfl, rfl⟩
  exact ⟨ψ, hψ, hc, fun χ hχ hlt => hmin _ ⟨hlt.le.trans hc, χ, hχ, rfl⟩ hlt⟩

/-- Remark 7.5: there may be several minimal costs that are not comparable. Here two morphisms with
the same ends and the same payload map cost `(1,1,0)` and `(1,0,1)`, and there are no others. -/
theorem minimal_costs_incomparable : ∃ (M : CostModel Limits.WalkingParallelPair)
    (φ ψ : Limits.WalkingParallelPair.zero ⟶ Limits.WalkingParallelPair.one),
    M.U.map φ = M.U.map ψ ∧ ¬ M.cost φ ≤ M.cost ψ ∧ ¬ M.cost ψ ≤ M.cost φ ∧
      ∀ χ : Limits.WalkingParallelPair.zero ⟶ Limits.WalkingParallelPair.one,
        ¬ M.cost χ < M.cost φ ∧ ¬ M.cost χ < M.cost ψ := by
  let M : CostModel Limits.WalkingParallelPair :=
    { U := (Functor.const _).obj allBytes
      cost := fun f => match f with
        | .left => ![1, 1, 0]
        | .right => ![1, 0, 1]
        | .id _ => 0
      cost_id := fun _ => rfl
      cost_comp := fun f g => by
        cases f <;> cases g <;> first | exact (add_zero _).symm | exact (zero_add _).symm }
  have hl : M.cost Limits.WalkingParallelPairHom.left = ![1, 1, 0] := rfl
  have hr : M.cost Limits.WalkingParallelPairHom.right = ![1, 0, 1] := rfl
  refine ⟨M, .left, .right, rfl, ?_, ?_, fun χ => ?_⟩
  · rw [hl, hr]; exact cost_incomparable.1
  · rw [hl, hr]; exact cost_incomparable.2
  · have h1 := cost_incomparable
    cases χ
    · exact ⟨lt_irrefl _, fun h => h1.1 h.le⟩
    · exact ⟨fun h => h1.2 h.le, lt_irrefl _⟩

section Runtimes

variable {Env : Type u} (P : Runtimes.{v₁, v₂} Env)

/-! ### Costs on the two classes of arrows -/

/-- Remark 7.7: each arrow of `𝒫` carries a cost, zero on identities and additive on composites. -/
structure Runtimes.Costs where
  /-- the cost of a compile-class arrow -/
  costC : ∀ {A B : Env}, P.compile.Hom A B → Cost
  /-- the cost of a host-class arrow -/
  costH : ∀ {A B : Env}, P.host.Hom A B → Cost
  costC_id : ∀ A, costC (P.compile.id A) = 0
  costC_comp : ∀ {A B C : Env} (f : P.compile.Hom A B) (g : P.compile.Hom B C),
    costC (P.compile.comp f g) = costC f + costC g
  costH_id : ∀ A, costH (P.host.id A) = 0
  costH_comp : ∀ {A B C : Env} (f : P.host.Hom A B) (g : P.host.Hom B C),
    costH (P.host.comp f g) = costH f + costH g

variable {P} (K : P.Costs)

/-- The host-class arrows with their payload maps and costs, as a model for the theorems of
Section 4. -/
def Runtimes.Costs.hostModel : @CostModel Env P.host :=
  letI := P.host
  { U := { obj := P.contents, map := P.payH, map_id := P.payH_id, map_comp := P.payH_comp }
    cost := K.costH
    cost_id := K.costH_id
    cost_comp := K.costH_comp }

/-- Remark 7.5: two host-class arrows `v, w : A → C` have the same payload map exactly when there is
a square with identity horizontal sides between them. -/
theorem Runtimes.nonempty_sq_id_iff {A C : Env} (v w : P.host.Hom A C) :
    Nonempty (P.double.Sq (P.compile.id A) (P.compile.id C) v w) ↔ P.payH v = P.payH w := by
  rw [nonempty_sq_iff, P.payC_id, P.payC_id, Category.id_comp, Category.comp_id]
  exact eq_comm

/-- **Remark 7.5, the relation to Theorem 4.2.** For a chain of host-class arrows and a run that
satisfies the hypotheses of the factorization theorem, there is a square with identity horizontal
sides whose vertical sides are the direct transfer and the composite of the run, and the direct
transfer costs less. -/
theorem Runtimes.factorization_square :
    let _ : Category Env := P.host
    ∀ {n : ℕ} (S : ComposableArrows Env n) {a b : Fin (n + 1)} (h : a < b)
      (_ : (a : ℕ) + 1 < b) (_ : K.hostModel.IsRun S a b)
      (_ : ∀ k ∈ steps a b, 1 ≤ K.costH (factor S k) 0)
      (δ : S.obj a ⟶ S.obj b) (_ : K.hostModel.PayloadIso δ) (_ : K.costH δ = ![1, 0, 0]),
      Nonempty (P.double.Sq (P.compile.id _) (P.compile.id _) δ (between S h.le)) ∧
        K.costH δ < K.costH (between S h.le) := by
  intro _ n S a b h hab hU hcopy δ hδU hδ
  obtain ⟨h1, ⟨h2, h3⟩, h4, -⟩ :=
    CostModel.factorization (M := K.hostModel) S h hab hU hcopy δ hδU hδ
  refine ⟨(nonempty_sq_id_iff _ _).2 h1, ?_⟩
  exact lt_of_le_of_lt h2 (h3.trans_eq h4.symm)

/-! ### Routes -/

/-- The quiver of all arrows of `𝒫`, of both classes. Its paths are the routes between two
runtimes. -/
def Runtimes.Routes (_ : Runtimes.{v₁, v₂} Env) : Type u := Env

instance : Quiver P.Routes where
  Hom A B := P.compile.Hom A B ⊕ P.host.Hom A B

/-- A compile-class arrow as a step of a route. -/
def Runtimes.stepC {A B : Env} (f : P.compile.Hom A B) : @Quiver.Hom P.Routes _ A B := Sum.inl f

/-- A host-class arrow as a step of a route. -/
def Runtimes.stepH {A B : Env} (v : P.host.Hom A B) : @Quiver.Hom P.Routes _ A B := Sum.inr v

/-- Remark 7.7: the routes of `𝒫` with their payload maps and costs. -/
def Runtimes.Costs.routesModel : CostModel (Paths P.Routes) :=
  pathModel (V := P.Routes) (fun e => Sum.elim K.costC K.costH e)
    { obj := P.contents, map := fun e => Sum.elim P.payC P.payH e }

lemma Runtimes.Costs.cost_nil_cons {A B : P.Routes} (e : A ⟶ B) :
    K.routesModel.cost (A := A) (B := B) (Quiver.Path.nil.cons e) =
      Sum.elim K.costC K.costH e := by
  change pathCost (V := P.Routes) (fun e => Sum.elim K.costC K.costH e) _ = _
  rw [pathCost_cons, pathCost_nil, zero_add]

lemma Runtimes.Costs.cost_cons_cons {A B C : P.Routes} (e : A ⟶ B) (e' : B ⟶ C) :
    K.routesModel.cost (A := A) (B := C) ((Quiver.Path.nil.cons e).cons e') =
      Sum.elim K.costC K.costH e + Sum.elim K.costC K.costH e' := by
  change pathCost (V := P.Routes) (fun e => Sum.elim K.costC K.costH e) _ = _
  rw [pathCost_cons, pathCost_cons, pathCost_nil, zero_add]

/-- Remark 7.7: the least cost over all routes between two runtimes, in each component. -/
noncomputable def Runtimes.Costs.dist (A B : Env) : Fin 3 → ℕ∞ :=
  K.routesModel.d (Rep := Paths P.Routes) A B

/-- **Remark 7.7.** The least cost over all routes between two runtimes is a Lawvere metric in each
component, and no arrow of either class costs less. -/
theorem Runtimes.routes_metric :
    (∀ A : Env, K.dist A A = 0) ∧
    (∀ A B C : Env, K.dist A C ≤ K.dist A B + K.dist B C) ∧
    (∀ {A B : Env} (f : P.compile.Hom A B) (i : Fin 3), K.dist A B i ≤ K.costC f i) ∧
    (∀ {A B : Env} (v : P.host.Hom A B) (i : Fin 3), K.dist A B i ≤ K.costH v i) := by
  refine ⟨K.routesModel.d_self, K.routesModel.d_triangle, fun f i => ?_, fun v i => ?_⟩
  · refine (K.routesModel.d_le (Quiver.Path.nil.cons (stepC f)) i).trans (le_of_eq ?_)
    exact congrArg (fun c : Cost => (c i : ℕ∞)) (K.cost_nil_cons _)
  · refine (K.routesModel.d_le (Quiver.Path.nil.cons (stepH v)) i).trans (le_of_eq ?_)
    exact congrArg (fun c : Cost => (c i : ℕ∞)) (K.cost_nil_cons _)

/-- Remark 7.7: a square relates two routes, `f` then `v'` and `v` then `f'`, with the same payload
map. Their costs are `R(f) + R(v')` and `R(v) + R(f')`. -/
theorem Runtimes.nonempty_sq_iff_routes {A B C D : Env} (f : P.compile.Hom A B)
    (f' : P.compile.Hom C D) (v : P.host.Hom A C) (v' : P.host.Hom B D) :
    let p : Quiver.Path (V := P.Routes) A D := (Quiver.Path.nil.cons (stepC f)).cons (stepH v')
    let q : Quiver.Path (V := P.Routes) A D := (Quiver.Path.nil.cons (stepH v)).cons (stepC f')
    (Nonempty (P.double.Sq f f' v v') ↔ K.routesModel.U.map p = K.routesModel.U.map q) ∧
      K.routesModel.cost p = K.costC f + K.costH v' ∧
      K.routesModel.cost q = K.costH v + K.costC f' := by
  intro p q
  refine ⟨?_, K.cost_cons_cons _ _, K.cost_cons_cons _ _⟩
  rw [nonempty_sq_iff]
  exact Iff.rfl

end Runtimes

end Eliminability
