/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
Sections 7.3 and 7.4: the PHP-Go-Wasm triangle as an instance of the double category `𝒫`. The
triangle commutes on payloads and not on costs. The compile-class arrows listed in Definition 7.1
all end at Wasm, so the host-class arrow from Go to Wasm has no conjoint and `𝒫` is not fibrant. A
second instance is fibrant, so both sides of Proposition 7.8(c) occur.
-/
import Eliminability.Routes

namespace Eliminability

open CategoryTheory

/-! ### The triangle -/

/-- The runtime environments of the example. -/
inductive Env
  | php | go | rust | wasm

/-- The compile-class arrows listed in Definition 7.1: Go and Rust compile to Wasm. -/
inductive CompileStep : Env → Env → Type
  | goWasm : CompileStep .go .wasm
  | rustWasm : CompileStep .rust .wasm

/-- The host-class arrows of the triangle: PHP calls Go through a C extension and CGO, Go hosts Wasm
with Wazero, and PHP hosts Wasm through a C extension and Wasmtime. -/
inductive HostStep : Env → Env → Type
  | cgo : HostStep .php .go
  | wazero : HostStep .go .wasm
  | wasmtime : HostStep .php .wasm

/-- Costs for the example: the CGO step as in Section 3.2, and one copy into linear memory with one
call for each way of hosting Wasm. The paper gives no costs for the two last arrows by themselves;
these values are chosen for the example. -/
def HostStep.cost : ∀ {A B : Env}, HostStep A B → Cost
  | _, _, .cgo => ![1, 1, 1]
  | _, _, .wazero => ![1, 0, 1]
  | _, _, .wasmtime => ![1, 0, 1]

/-- The quiver of the compile-class arrows. -/
abbrev compileQuiver : Quiver Env := ⟨CompileStep⟩

/-- The quiver of the host-class arrows. -/
abbrev hostQuiver : Quiver Env := ⟨HostStep⟩

/-- The double category `𝒫` of the triangle. Both classes are closed under composition freely, and
every arrow leaves the bytes unchanged. -/
def triangle : Runtimes Env where
  compile := @Paths.categoryPaths Env compileQuiver
  host := @Paths.categoryPaths Env hostQuiver
  contents _ := allBytes
  payC _ := 𝟙 _
  payH _ := 𝟙 _
  payC_id _ := rfl
  payC_comp _ _ := rfl
  payH_id _ := rfl
  payH_comp _ _ := rfl

/-- The costs of the triangle. Compilation happens before the call and costs nothing here. -/
def triangleCosts : triangle.Costs where
  costC _ := 0
  costH {A B} p := @pathCost Env hostQuiver HostStep.cost A B p
  costC_id _ := rfl
  costC_comp _ _ := rfl
  costH_id A := @pathCost_nil Env hostQuiver HostStep.cost A
  costH_comp f g := @pathCost_comp Env hostQuiver HostStep.cost _ _ f _ g

/-- One step as a host-class arrow. -/
def hostArrow {A B : Env} (e : HostStep A B) : triangle.host.Hom A B :=
  @Quiver.Hom.toPath Env hostQuiver A B e

/-- The route from PHP to Wasm through Go. -/
def viaGo : triangle.host.Hom .php .wasm :=
  triangle.host.comp (hostArrow .cgo) (hostArrow .wazero)

/-- The route from PHP to Wasm through Wasmtime. -/
def direct : triangle.host.Hom .php .wasm := hostArrow .wasmtime

/-- Section 7.3: the triangle commutes on `U` and not on `R`. There is a square with identity
horizontal sides between the two routes, and the route through Go costs more. -/
theorem triangle_commutes :
    Nonempty (triangle.double.Sq (triangle.compile.id .php) (triangle.compile.id .wasm)
      viaGo direct) ∧ triangleCosts.costH direct < triangleCosts.costH viaGo := by
  refine ⟨(Runtimes.nonempty_sq_id_iff _ _).2 rfl, ?_⟩
  have h : ∀ {A B : Env} (e : HostStep A B), triangleCosts.costH (hostArrow e) = e.cost :=
    fun {A B} e => (@pathCost_cons Env hostQuiver HostStep.cost A A B
      (@Quiver.Path.nil Env hostQuiver A) e).trans (by
        rw [@pathCost_nil Env hostQuiver HostStep.cost A, zero_add])
  rw [viaGo, triangleCosts.costH_comp, direct, h, h, h]
  exact lt_iff_le_not_ge.2 (by decide)

/-- Section 7.4: no nonidentity compile-class arrow leaves Wasm. -/
theorem compile_from_wasm {A : Env} (p : triangle.compile.Hom .wasm A) :
    (⟨A, p⟩ : Σ A, triangle.compile.Hom .wasm A) = ⟨.wasm, triangle.compile.id .wasm⟩ := by
  change @Quiver.Path Env compileQuiver .wasm A at p
  induction p with
  | nil => rfl
  | cons p e ih =>
    obtain rfl := congrArg Sigma.fst ih
    exact nomatch e

lemma isEmpty_compile_wasm_go : IsEmpty (triangle.compile.Hom .wasm .go) :=
  ⟨fun p => nomatch congrArg Sigma.fst (compile_from_wasm p)⟩

/-- Section 7.4: the host-class arrow from Go to Wasm has no conjoint. -/
theorem wazero_isEmpty_conjoint : IsEmpty (triangle.double.Conjoint (hostArrow .wazero)) :=
  Runtimes.isEmpty_conjoint _ isEmpty_compile_wasm_go

/-- Section 7.4: with the compile-class arrows of Definition 7.1, `𝒫` is not fibrant. -/
theorem triangle_not_fibrant : ¬ triangle.double.Fibrant :=
  Runtimes.not_fibrant (hostArrow .wazero) (Or.inl isEmpty_compile_wasm_go)

/-! ### A fibrant instance -/

/-- The category on a type with exactly one arrow from each object to each object. -/
@[implicit_reducible] def oneArrow (Env : Type) : Category Env where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

/-- Runtimes that all host each other and all compile to each other, with the bytes unchanged. -/
def mutualRuntimes (Env : Type) : Runtimes Env where
  compile := oneArrow Env
  host := oneArrow Env
  contents _ := allBytes
  payC _ := 𝟙 _
  payH _ := 𝟙 _
  payC_id _ := rfl
  payC_comp _ _ := rfl
  payH_id _ := rfl
  payH_comp _ _ := rfl

/-- When every host-class arrow is matched by compilers in both directions, `𝒫` is fibrant. -/
theorem mutualRuntimes_fibrant (Env : Type) : (mutualRuntimes Env).double.Fibrant := by
  rw [Runtimes.fibrant_iff]
  refine fun v => ⟨⟨(), rfl⟩, Function.bijective_id, (), ?_⟩
  exact funext fun x => ((Equiv.ofBijective _ _).symm_apply_eq.2 rfl).symm

end Eliminability
