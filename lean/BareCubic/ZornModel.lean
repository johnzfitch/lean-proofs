/-
The Zorn matrices `(a, u; v, b)`, that is, the split octonions, as a symmetric composition, and the
Albert algebra of the hermitian `3 × 3` matrices over them. This holds over every field of
characteristic zero. The coordinates of a Zorn matrix are `a, u₁, u₂, u₃, v₁, v₂, v₃, b`, as in
`EiconalAlgebra/SplitOctonions.lean`.
-/
import EiconalAlgebra.AlbertModel
import EiconalAlgebra.SplitOctonions

namespace BareCubic

open Module EiconalAlgebra

section Zorn

variable (k : Type*) [Field k] [CharZero k]

lemma zornForm_nondegenerate : (zorn k).n.Nondegenerate := by
  have key : ∀ x, (∀ y, (zorn k).n x y = 0) → x = 0 := by
    intro x h
    have h' : ∀ y : Fin 8 → k, zornForm x y = 0 := h
    ext i
    fin_cases i
    · simpa [zornForm] using h' (Pi.single 7 1)
    · simpa [zornForm] using h' (Pi.single 4 1)
    · simpa [zornForm] using h' (Pi.single 5 1)
    · simpa [zornForm] using h' (Pi.single 6 1)
    · simpa [zornForm] using h' (Pi.single 1 1)
    · simpa [zornForm] using h' (Pi.single 2 1)
    · simpa [zornForm] using h' (Pi.single 3 1)
    · simpa [zornForm] using h' (Pi.single 0 1)
  exact ⟨key, fun y h => key y fun x => by rw [(zorn k).symm]; exact h x⟩

variable {k}

/-- The product `P(x, y)`, the conjugate of the product `xy` of Zorn matrices. The conjugate of
`(a, u; v, b)` is `(b, -u; -v, a)`. -/
def zornP (x y : Fin 8 → k) : Fin 8 → k := ![
  x 7 * y 7 + (x 4 * y 1 + x 5 * y 2 + x 6 * y 3),
  -(x 0 * y 1 + y 7 * x 1 - (x 5 * y 6 - x 6 * y 5)),
  -(x 0 * y 2 + y 7 * x 2 - (x 6 * y 4 - x 4 * y 6)),
  -(x 0 * y 3 + y 7 * x 3 - (x 4 * y 5 - x 5 * y 4)),
  -(y 0 * x 4 + x 7 * y 4 + (x 2 * y 3 - x 3 * y 2)),
  -(y 0 * x 5 + x 7 * y 5 + (x 3 * y 1 - x 1 * y 3)),
  -(y 0 * x 6 + x 7 * y 6 + (x 1 * y 2 - x 2 * y 1)),
  x 0 * y 0 + (x 1 * y 4 + x 2 * y 5 + x 3 * y 6)]

lemma zornP_cyc (x y z : Fin 8 → k) : zornForm (zornP x y) z = zornForm x (zornP y z) := by
  simp [zornForm, zornP]
  ring

lemma zornP_left (x y : Fin 8 → k) : zornP (zornP x y) x = zornForm x x • y := by
  rw [zornForm_self]
  ext i
  fin_cases i <;> simp [zornP] <;> ring

lemma zornP_right (x y : Fin 8 → k) : zornP x (zornP y x) = zornForm x x • y := by
  rw [zornForm_self]
  ext i
  fin_cases i <;> simp [zornP] <;> ring

omit [CharZero k] in
lemma zornP_add_left (x x' y : Fin 8 → k) : zornP (x + x') y = zornP x y + zornP x' y := by
  ext i
  fin_cases i <;> simp [zornP] <;> ring

omit [CharZero k] in
lemma zornP_add_right (x y y' : Fin 8 → k) : zornP x (y + y') = zornP x y + zornP x y' := by
  ext i
  fin_cases i <;> simp [zornP] <;> ring

omit [CharZero k] in
lemma zornP_smul_left (a : k) (x y : Fin 8 → k) : zornP (a • x) y = a • zornP x y := by
  ext i
  fin_cases i <;> simp [zornP] <;> ring

omit [CharZero k] in
lemma zornP_smul_right (a : k) (x y : Fin 8 → k) : zornP x (a • y) = a • zornP x y := by
  ext i
  fin_cases i <;> simp [zornP] <;> ring

variable (k) in
/-- The Zorn matrices as a symmetric composition. -/
def zornComp : SymComp k (Fin 8 → k) where
  n := (zorn k).n
  P := LinearMap.mk₂ k zornP zornP_add_left zornP_smul_left zornP_add_right zornP_smul_right
  symm := (zorn k).symm
  cyc := zornP_cyc
  left := zornP_left
  right := zornP_right

variable (k) in
/-- The hermitian matrices over the Zorn matrices. -/
def zornModel : EiconalAlgebra k (k × k × (Fin 8 → k) × (Fin 8 → k) × (Fin 8 → k)) :=
  hermModel (zornComp k)

variable (k)

lemma zornModel_nondegenerate : (zornModel k).B.Nondegenerate :=
  hermModel_nondegenerate _ (zornForm_nondegenerate k)

omit [CharZero k] in
lemma finrank_zornModel :
    finrank k (k × k × (Fin 8 → k) × (Fin 8 → k) × (Fin 8 → k)) = 26 := by
  rw [finrank_hermModel, Module.finrank_fin_fun]

lemma zornModel_isAlbert : IsAlbert k (zornModel k).J :=
  (isAlbert_iff_rho (zornModel_nondegenerate k) (finrank_zornModel k)).2
    (hermModel_rho _ (zornForm_nondegenerate k))

end Zorn

end BareCubic
