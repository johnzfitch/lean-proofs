# Rotation Maps and Copying: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`rotations-not-orientation`](https://github.com/johnzfitch/rotations-not-orientation). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Section 2, the forms

The determinant and the 3-form `φ = ∑_{r ∈ ℤ₇} e^{r, r+1, r+3}` on one chunk, the Hadamard form, and the sums over chunks. `φ(x, y, z) = ⟨x × y, z⟩` for the octonion cross product. The forms are cyclic, `det` and `φ` are alternating, Hadamard is symmetric. `Chunked m n` is the head space with `m` chunks of `n` coordinates.

```lean
-- Forms.lean
abbrev Tri (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def det3 (x y z : Fin 3 → ℝ) : ℝ := (Matrix.of ![x, y, z]).det

def phi (x y z : Fin 7 → ℝ) : ℝ :=
  ∑ r : Fin 7, !![x r, x (r + 1), x (r + 3); y r, y (r + 1), y (r + 3);
    z r, z (r + 1), z (r + 3)].det

def had {ι : Type*} [Fintype ι] (x y z : ι → ℝ) : ℝ := ∑ i, x i * y i * z i

abbrev Chunked (m n : ℕ) := Fin m → Fin n → ℝ

def chunkSum {n : ℕ} (T₀ : Tri (Fin n → ℝ)) (m : ℕ) : Tri (Chunked m n) :=
  Tri.of (fun x y z => ∑ c, T₀ (x c) (y c) (z c))
    (by intros; simp [Finset.sum_add_distrib]) (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib]) (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib]) (by intros; simp [Finset.mul_sum])

abbrev detForm (m : ℕ) : Tri (Chunked m 3) := chunkSum det3T m

abbrev phiForm (m : ℕ) : Tri (Chunked m 7) := chunkSum phiT m

def hadForm (d : ℕ) : Tri (Fin d → ℝ) :=
  Tri.of had (by intros; simp [had, add_mul, Finset.sum_add_distrib])
    (by intros; simp [had, Finset.mul_sum, mul_assoc])
    (by intros; simp [had, mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [had, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (by intros; simp [had, mul_add, Finset.sum_add_distrib])
    (by intros; simp only [had, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring)

def cross7 (x y : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![x 1 * y 3 - x 3 * y 1 + x 4 * y 5 - x 5 * y 4 + x 2 * y 6 - x 6 * y 2,
    x 3 * y 0 - x 0 * y 3 + x 2 * y 4 - x 4 * y 2 + x 5 * y 6 - x 6 * y 5,
    x 4 * y 1 - x 1 * y 4 + x 3 * y 5 - x 5 * y 3 + x 6 * y 0 - x 0 * y 6,
    x 0 * y 1 - x 1 * y 0 + x 5 * y 2 - x 2 * y 5 + x 4 * y 6 - x 6 * y 4,
    x 1 * y 2 - x 2 * y 1 + x 6 * y 3 - x 3 * y 6 + x 5 * y 0 - x 0 * y 5,
    x 2 * y 3 - x 3 * y 2 + x 0 * y 4 - x 4 * y 0 + x 6 * y 1 - x 1 * y 6,
    x 3 * y 4 - x 4 * y 3 + x 1 * y 5 - x 5 * y 1 + x 0 * y 2 - x 2 * y 0]

theorem phi_eq_cross7 (x y z : Fin 7 → ℝ) : phi x y z = cross7 x y ⬝ᵥ z

def octMul (p q : ℝ × (Fin 7 → ℝ)) : ℝ × (Fin 7 → ℝ) :=
  (p.1 * q.1 - p.2 ⬝ᵥ q.2, p.1 • q.2 + q.1 • p.2 + cross7 p.2 q.2)

theorem octMul_norm (p q : ℝ × (Fin 7 → ℝ)) :
    octNorm (octMul p q) = octNorm p * octNorm q ∧ octMul (1, 0) p = p ∧ octMul p (1, 0) = p ∧
      (octMul (0, p.2) (0, q.2)).2 = cross7 p.2 q.2

lemma detForm_cyclic {m : ℕ} (x y z : Chunked m 3) : detForm m x y z = detForm m y z x

lemma phiForm_cyclic {m : ℕ} (x y z : Chunked m 7) : phiForm m x y z = phiForm m y z x

lemma trace_cyclic (X Y Z : Matrix (Fin 2) (Fin 2) ℝ) : (X * Y * Z).trace = (Y * Z * X).trace

lemma det3_alternating (x y : Fin 3 → ℝ) : det3 x x y = 0 ∧ det3 x y y = 0 ∧ det3 x y x = 0

lemma phi_alternating (x y : Fin 7 → ℝ) : phi x x y = 0 ∧ phi x y y = 0 ∧ phi x y x = 0

lemma had_symm {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    had x y z = had y x z ∧ had x y z = had x z y
```

## The group `G₂`

`G₂` is the stabilizer of `φ` in `GL(7)`.

```lean
-- Forms.lean
def G2 : Subgroup (GL (Fin 7) ℝ) where
  carrier := {g | ∀ x y z, phi (g.1 *ᵥ x) (g.1 *ᵥ y) (g.1 *ᵥ z) = phi x y z}
  mul_mem' {g h} hg hh x y z := by
    simp only [Set.mem_ofPred_eq] at hg hh
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh]
  one_mem' x y z := by simp
  inv_mem' {g} hg x y z := by
    simp only [Set.mem_ofPred_eq] at hg
    have h (v : Fin 7 → ℝ) : g.1 *ᵥ (g⁻¹.1 *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hg, h, h, h]

def act {m n : ℕ} (g : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Chunked m n) : Chunked m n :=
  fun c => g c *ᵥ x c
```

## Theorem 3.1 (Invariant trilinear forms)

With `SO(3)^m` acting chunkwise on `(ℝ³)^m`, the invariant trilinear forms are exactly `∑_c λ_c det_c`. With `G₂^m` acting on `(ℝ⁷)^m` they are exactly `∑_c λ_c φ_c`. Every invariant is alternating, and there is no nonzero symmetric or mixed invariant. The coefficients are determined by the form, so the space of invariants has dimension `m`.

```lean
-- Invariant.lean
def Tri.IsAlt (T : Tri V) : Prop := ∀ x y, T x x y = 0 ∧ T x y y = 0 ∧ T x y x = 0

def Tri.IsSymm (T : Tri V) : Prop := ∀ x y z, T x y z = T y x z ∧ T x y z = T x z y

def Tri.IsMixed (T : Tri V) : Prop := ∀ x y z,
  T x y z + T y z x + T z x y + T y x z + T x z y + T z y x = 0 ∧
    T x y z + T y z x + T z x y - T y x z - T x z y - T z y x = 0

theorem invariant_so3 {m : ℕ} (T : Tri (Chunked m 3)) :
    (∀ g : Fin m → specialOrthogonalGroup (Fin 3) ℝ, ∀ x y z,
        T (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) x)
          (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) y)
          (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) z) = T x y z) ↔
      ∃ lam : Fin m → ℝ, ∀ x y z, T x y z = ∑ c, lam c * det3 (x c) (y c) (z c)

theorem invariant_g2 {m : ℕ} (T : Tri (Chunked m 7)) :
    (∀ g : Fin m → G2, ∀ x y z,
        T (act (fun c => (g c).1.1) x) (act (fun c => (g c).1.1) y)
          (act (fun c => (g c).1.1) z) = T x y z) ↔
      ∃ lam : Fin m → ℝ, ∀ x y z, T x y z = ∑ c, lam c * phi (x c) (y c) (z c)

theorem invariant_so3_alternating {m : ℕ} (T : Tri (Chunked m 3))
    (h : ∀ g : Fin m → specialOrthogonalGroup (Fin 3) ℝ, ∀ x y z,
      T (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) x)
        (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) y)
        (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) z) = T x y z) :
    T.IsAlt ∧ (T.IsSymm → T = 0) ∧ (T.IsMixed → T = 0)

theorem invariant_g2_alternating {m : ℕ} (T : Tri (Chunked m 7))
    (h : ∀ g : Fin m → G2, ∀ x y z,
      T (act (fun c => (g c).1.1) x) (act (fun c => (g c).1.1) y)
        (act (fun c => (g c).1.1) z) = T x y z) :
    T.IsAlt ∧ (T.IsSymm → T = 0) ∧ (T.IsMixed → T = 0)

theorem coeff_det3_unique {m : ℕ} {lam mu : Fin m → ℝ}
    (h : ∀ x y z : Chunked m 3, ∑ c, lam c * det3 (x c) (y c) (z c) =
      ∑ c, mu c * det3 (x c) (y c) (z c)) : lam = mu

theorem coeff_phi_unique {m : ℕ} {lam mu : Fin m → ℝ}
    (h : ∀ x y z : Chunked m 7, ∑ c, lam c * phi (x c) (y c) (z c) =
      ∑ c, mu c * phi (x c) (y c) (z c)) : lam = mu
```

## After Theorem 3.1, the multiplicities

The trivial representation occurs in `Λ³V` with multiplicity `m` and in neither `Sym³V` nor the mixed Schur functor. In Lean: the trilinear forms are the sum of the alternating, the symmetric and the mixed ones; the invariant alternating forms have dimension `m`, and the invariant symmetric and mixed forms are zero.

```lean
-- Multiplicity.lean
def altForms (V : Type*) [AddCommGroup V] [Module ℝ V] : Submodule ℝ (Tri V) where
  carrier := {T | T.IsAlt}
  zero_mem' := fun _ _ => ⟨rfl, rfl, rfl⟩
  add_mem' := fun {S T} hS hT x y => by
    obtain ⟨a1, a2, a3⟩ := hS x y
    obtain ⟨b1, b2, b3⟩ := hT x y
    simp [a1, a2, a3, b1, b2, b3]
  smul_mem' := fun r T hT x y => by
    obtain ⟨a1, a2, a3⟩ := hT x y
    simp [a1, a2, a3]

def symForms (V : Type*) [AddCommGroup V] [Module ℝ V] : Submodule ℝ (Tri V) where
  carrier := {T | T.IsSymm}
  zero_mem' := fun _ _ _ => ⟨rfl, rfl⟩
  add_mem' := fun {S T} hS hT x y z => by
    simp only [LinearMap.add_apply]
    exact ⟨by rw [(hS x y z).1, (hT x y z).1], by rw [(hS x y z).2, (hT x y z).2]⟩
  smul_mem' := fun r T hT x y z => by
    simp only [LinearMap.smul_apply]
    exact ⟨by rw [(hT x y z).1], by rw [(hT x y z).2]⟩

def mixedForms (V : Type*) [AddCommGroup V] [Module ℝ V] : Submodule ℝ (Tri V) where
  carrier := {T | T.IsMixed}
  zero_mem' := fun _ _ _ => by simp
  add_mem' := fun {S T} hS hT x y z => by
    obtain ⟨a1, a2⟩ := hS x y z
    obtain ⟨b1, b2⟩ := hT x y z
    simp only [LinearMap.add_apply]
    exact ⟨by linear_combination a1 + b1, by linear_combination a2 + b2⟩
  smul_mem' := fun r T hT x y z => by
    obtain ⟨a1, a2⟩ := hT x y z
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination r * a1, by linear_combination r * a2⟩

theorem alt_sup_sym_sup_mixed : altForms V ⊔ symForms V ⊔ mixedForms V = ⊤

def invForms3 (m : ℕ) : Submodule ℝ (Tri (Chunked m 3)) where
  carrier := {T | ∀ g : Fin m → specialOrthogonalGroup (Fin 3) ℝ, ∀ x y z,
    T (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) x)
      (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) y)
      (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) z) = T x y z}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {S T} hS hT g x y z => by simp only [LinearMap.add_apply, hS g x y z, hT g x y z]
  smul_mem' := fun r T hT g x y z => by simp only [LinearMap.smul_apply, hT g x y z]

def invForms7 (m : ℕ) : Submodule ℝ (Tri (Chunked m 7)) where
  carrier := {T | ∀ g : Fin m → G2, ∀ x y z,
    T (act (fun c => (g c).1.1) x) (act (fun c => (g c).1.1) y)
      (act (fun c => (g c).1.1) z) = T x y z}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {S T} hS hT g x y z => by simp only [LinearMap.add_apply, hS g x y z, hT g x y z]
  smul_mem' := fun r T hT g x y z => by simp only [LinearMap.smul_apply, hT g x y z]

theorem multiplicity_so3 (m : ℕ) :
    Module.finrank ℝ (invForms3 m ⊓ altForms (Chunked m 3) : Submodule ℝ _) = m ∧
      invForms3 m ⊓ symForms (Chunked m 3) = ⊥ ∧ invForms3 m ⊓ mixedForms (Chunked m 3) = ⊥

theorem multiplicity_g2 (m : ℕ) :
    Module.finrank ℝ (invForms7 m ⊓ altForms (Chunked m 7) : Submodule ℝ _) = m ∧
      invForms7 m ⊓ symForms (Chunked m 7) = ⊥ ∧ invForms7 m ⊓ mixedForms (Chunked m 7) = ⊥
```

## Position maps, relative scores, eq. (2.1)

A position map is a continuous one-parameter group. The score is `T(A_i q, B_j k, C_l k')`, and it is relative when it depends only on `(j - i, l - i)`, for all inputs and all real positions.

```lean
-- Relative.lean
structure OnePar (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- the map at position `t` -/
  toFun : ℝ → V →L[ℝ] V
  map_zero' : toFun 0 = 1
  map_add' : ∀ s t, toFun (s + t) = toFun s * toFun t
  continuous' : Continuous toFun

def score (T : Tri V) (A B C : ℝ → V →L[ℝ] V) (i j l : ℝ) (q k k' : V) : ℝ :=
  T (A i q) (B j k) (C l k')

def IsRelative (T : Tri V) (A B C : ℝ → V →L[ℝ] V) : Prop :=
  ∀ q k k' (i j l i' j' l' : ℝ), j - i = j' - i' → l - i = l' - i' →
    score T A B C i j l q k k' = score T A B C i' j' l' q k k'

def Stab (T : Tri V) : Set ((V →L[ℝ] V) × (V →L[ℝ] V) × (V →L[ℝ] V)) :=
  {g | ∀ u v w, T (g.1 u) (g.2.1 v) (g.2.2 w) = T u v w}

def StabLie (T : Tri V) : Set ((V →L[ℝ] V) × (V →L[ℝ] V) × (V →L[ℝ] V)) :=
  {g | ∀ u v w, T (g.1 u) v w + T u (g.2.1 v) w + T u v (g.2.2 w) = 0}
```

## Theorem 3.2 (Relative position maps)

The score is relative if and only if every `(A_t, B_t, C_t)` lies in the stabilizer of `T`, that is, if and only if the generator lies in the Lie algebra of the stabilizer.

```lean
-- Relative.lean
theorem OnePar.exists_generator [CompleteSpace V] (A : OnePar V) :
    ∃ X : V →L[ℝ] V, ∀ t, A t = exp (t • X)

theorem relative_iff_stab (T : Tri V) (A B C : OnePar V) :
    IsRelative T A B C ↔ ∀ t, (A t, B t, C t) ∈ Stab T

-- assumes [FiniteDimensional ℝ V]
theorem stab_iff_stabLie (T : Tri V) (X Y Z : V →L[ℝ] V) :
    (∀ t : ℝ, (exp (t • X), exp (t • Y), exp (t • Z)) ∈ Stab T) ↔ (X, Y, Z) ∈ StabLie T

-- assumes [FiniteDimensional ℝ V]
theorem relative_iff_stabLie (T : Tri V) {A B C : OnePar V} {X Y Z : V →L[ℝ] V}
    (hA : ∀ t, A t = exp (t • X)) (hB : ∀ t, B t = exp (t • Y)) (hC : ∀ t, C t = exp (t • Z)) :
    IsRelative T A B C ↔ (X, Y, Z) ∈ StabLie T

-- assumes [FiniteDimensional ℝ V]
theorem relative_iff_generator (T : Tri V) (A B C : OnePar V) :
    ∃ X Y Z : V →L[ℝ] V, (∀ t, A t = exp (t • X) ∧ B t = exp (t • Y) ∧ C t = exp (t • Z)) ∧
      (IsRelative T A B C ↔ ∀ t, (A t, B t, C t) ∈ Stab T) ∧
      (IsRelative T A B C ↔ (X, Y, Z) ∈ StabLie T)
```

## Proposition 3.3 (Bounded relative maps), first sentence

A one-parameter group is bounded exactly when its generator is semisimple with imaginary spectrum.

```lean
-- Semisimple.lean
def BoundedMap (F : ℝ → V →L[ℝ] V) : Prop := ∃ M, ∀ t, ‖F t‖ ≤ M

-- assumes [FiniteDimensional ℝ V]
theorem bounded_iff (X : V →L[ℝ] V) :
    BoundedMap (fun t => exp (t • X)) ↔ Module.End.IsSemisimple (X : V →ₗ[ℝ] V) ∧
      ∀ z ∈ (X : V →ₗ[ℝ] V).charpoly.aroots ℂ, z.re = 0
```

## Proposition 3.3, chunks

Continuous stabilizer maps preserve every chunk. The full stabilizer also contains chunk swaps, which do not occur in continuous relative maps. A bounded relative map is the same on all three slots.

```lean
-- Bounded.lean
structure IsCrossForm {n : ℕ} (T₀ : Tri (Fin n → ℝ)) : Prop where
  cyclic : ∀ x y z, T₀ x y z = T₀ y z x
  alt : ∀ x y, T₀ x x y = 0
  parallel : ∀ {x y}, x ≠ 0 → (∀ z, T₀ y x z = 0) → ∃ r : ℝ, y = r • x
  nondeg : ∀ {x}, (∀ y z, T₀ x y z = 0) → x = 0

lemma isCrossForm_det3 : IsCrossForm det3T where
  cyclic x y z

lemma isCrossForm_phi : IsCrossForm phiT where
  cyclic x y z

def PreservesChunks (X : Chunked m n →L[ℝ] Chunked m n) : Prop :=
  ∀ c d, c ≠ d → ∀ u, X (single d u) c = 0

theorem relative_preservesChunks (h : IsCrossForm T₀) (A B C : OnePar (Chunked m n))
    (hr : IsRelative (chunkSum T₀ m) A B C) (t : ℝ) :
    PreservesChunks (A t) ∧ PreservesChunks (B t) ∧ PreservesChunks (C t)

theorem swap_mem_stab (e : Equiv.Perm (Fin m)) (x y z : Chunked m n) :
    chunkSum T₀ m (x ∘ e) (y ∘ e) (z ∘ e) = chunkSum T₀ m x y z

theorem swap_not_relative [NeZero n] (h : IsCrossForm T₀) (A B C : OnePar (Chunked m n))
    (hr : IsRelative (chunkSum T₀ m) A B C) {e : Equiv.Perm (Fin m)} (he : e ≠ 1) (t : ℝ) :
    ¬ ∀ x, A t x = x ∘ e

theorem bounded_relative [NeZero n] (h : IsCrossForm T₀) (A B C : OnePar (Chunked m n))
    (hr : IsRelative (chunkSum T₀ m) A B C) (hA : BoundedMap A) (hB : BoundedMap B)
    (hC : BoundedMap C) :
    (∀ t, B t = A t ∧ C t = A t) ∧ ∃ X : Fin m → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      (∀ c, BoundedMap fun t => exp (t • X c)) ∧
      (∀ c u v w, T₀ (X c u) v w + T₀ u (X c v) w + T₀ u v (X c w) = 0) ∧
      ∀ t x c, A t x c = exp (t • X c) (x c)

noncomputable def conjGroup (P : Fin m → GL (Fin n) ℝ) (R : Fin m → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h0 : ∀ c, R c 0 = 1) (hadd : ∀ c s t, R c (s + t) = R c s * R c t)
    (hc : ∀ c, Continuous (R c)) : OnePar (Chunked m n) where
  toFun t := matMap m n fun c => (P c).1 * R c t * (P c)⁻¹.1
  map_zero' := by
    ext1 x; funext c
    rw [matMap_apply, h0, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
    rfl
  map_add' s t := by
    ext1 x; funext c
    rw [mul_apply_eq_comp, matMap_apply, matMap_apply, matMap_apply, Matrix.mulVec_mulVec, hadd]
    congr 1
    have h : (P c)⁻¹.1 * (P c).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (P c).1 * (R c s * R c t) * (P c)⁻¹.1 =
        (P c).1 * R c s * 1 * (R c t * (P c)⁻¹.1) := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← h]; simp only [mul_assoc]
  continuous' := by
    refine (matMap m n).continuous_of_finiteDimensional.comp (continuous_pi fun c => ?_)
    exact (continuous_const.matrix_mul (hc c)).matrix_mul continuous_const
```

## Proposition 3.3(a)

For the determinant, a bounded relative map is the same on all three slots, preserves every chunk, and on each chunk is a fixed conjugate `P_c diag(R_{ϑ_c t}, 1) P_c⁻¹` of a rotation. It leaves at least one axis of each chunk position-blind, but need not be orthogonal, as `P = diag(2, 1, 1)` shows.

```lean
-- BoundedDet.lean
noncomputable def rot3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

noncomputable def rotGroup {m : ℕ} (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) :
    OnePar (Chunked m 3) :=
  conjGroup P (fun c t => rot3 (ϑ c * t)) (fun c => by rw [mul_zero, rot3_zero])
    (fun c s t => by rw [mul_add, rot3_add])
    fun c => continuous_rot3.comp (continuous_const.mul continuous_id)

theorem det_bounded_iff (A B C : OnePar (Chunked m 3)) :
    (IsRelative (detForm m) A B C ∧ BoundedMap A ∧ BoundedMap B ∧ BoundedMap C) ↔
      ∃ (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ),
        A = rotGroup P ϑ ∧ B = rotGroup P ϑ ∧ C = rotGroup P ϑ

theorem det_blind_axis (A B C : OnePar (Chunked m 3)) (hr : IsRelative (detForm m) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) (c : Fin m) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ t, A t (single c n) = single c n

noncomputable def stretch : GL (Fin 3) ℝ where
  val := diagonal ![2, 1, 1]
  inv := diagonal ![1 / 2, 1, 1]
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp

theorem bounded_not_orthogonal :
    IsRelative (detForm 1) (rotGroup (fun _ => stretch) fun _ => 1)
        (rotGroup (fun _ => stretch) fun _ => 1) (rotGroup (fun _ => stretch) fun _ => 1) ∧
      BoundedMap (rotGroup (fun _ : Fin 1 => stretch) fun _ => 1) ∧
      ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ x, rotGroup (fun _ : Fin 1 => stretch) (fun _ => 1) (Real.pi / 2) x 0 = M *ᵥ x 0) ∧
        Mᵀ * M = diagonal ![1 / 4, 4, 1] ∧ M ∉ orthogonalGroup (Fin 3) ℝ
```

## Proposition 3.3(b)

For `φ`, a bounded relative map lies in a maximal torus of `G₂`, which rotates three planes of each chunk at rates with `ρ₁ + ρ₂ + ρ₃ = 0` and fixes the seventh axis.

```lean
-- Splitting.lean
noncomputable def torus7 (θ : Fin 3 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0;
     0, Real.cos (θ 0), 0, -Real.sin (θ 0), 0, 0, 0;
     0, 0, Real.cos (θ 1), 0, 0, 0, -Real.sin (θ 1);
     0, Real.sin (θ 0), 0, Real.cos (θ 0), 0, 0, 0;
     0, 0, 0, 0, Real.cos (θ 2), -Real.sin (θ 2), 0;
     0, 0, 0, 0, Real.sin (θ 2), Real.cos (θ 2), 0;
     0, 0, Real.sin (θ 1), 0, 0, 0, Real.cos (θ 1)]
```

```lean
-- BoundedG2.lean
noncomputable def torusGroup (P : Fin m → GL (Fin 7) ℝ) (ρ : Fin m → Fin 3 → ℝ) :
    OnePar (Chunked m 7) :=
  conjGroup P (fun c t => torus7 fun k => ρ c k * t)
    (fun c => by
      have h0 : (fun k => ρ c k * 0) = (0 : Fin 3 → ℝ) := by ext k; simp
      rw [h0, torus7_zero_angle])
    (fun c s t => by
      rw [← torus7_add]; congr 1; ext k; simp [mul_add])
    fun c => continuous_torus7.comp
      (continuous_pi fun k => continuous_const.mul continuous_id)

theorem phi_bounded_iff (A B C : OnePar (Chunked m 7)) :
    (IsRelative (phiForm m) A B C ∧ BoundedMap A ∧ BoundedMap B ∧ BoundedMap C) ↔
      ∃ (P : Fin m → GL (Fin 7) ℝ) (ρ : Fin m → Fin 3 → ℝ),
        (∀ c, P c ∈ G2) ∧ (∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) ∧
        A = torusGroup P ρ ∧ B = torusGroup P ρ ∧ C = torusGroup P ρ

theorem phi_blind_axis (A B C : OnePar (Chunked m 7)) (hr : IsRelative (phiForm m) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) (c : Fin m) :
    ∃ n : Fin 7 → ℝ, n ≠ 0 ∧ ∀ t, A t (single c n) = single c n
```

```lean
-- TorusG2.lean
theorem torus7_centralizer {g : GL (Fin 7) ℝ} (hg : g ∈ G2)
    (hc : ∀ θ : Fin 3 → ℝ, θ 0 + θ 1 + θ 2 = 0 → g.1 * torus7 θ = torus7 θ * g.1) :
    ∃ θ : Fin 3 → ℝ, θ 0 + θ 1 + θ 2 = 0 ∧ g.1 = torus7 θ
```

## Proposition 3.3(c)

For the Hadamard form, the only bounded relative map is the identity. Its relative maps are the per-coordinate exponentials, which multiply coordinate `m` of the score by `e^{-μ_m(i-j) - ν_m(i-l)}`.

```lean
-- Hadamard.lean
theorem had_relative_iff (A B C : OnePar (Fin d → ℝ)) :
    IsRelative (hadForm d) A B C ↔ ∃ μ ν : Fin d → ℝ, ∀ t u m,
      A t u m = Real.exp (-(μ m + ν m) * t) * u m ∧ B t u m = Real.exp (μ m * t) * u m ∧
        C t u m = Real.exp (ν m * t) * u m

theorem had_relative_score (A B C : OnePar (Fin d → ℝ)) (hr : IsRelative (hadForm d) A B C) :
    ∃ μ ν : Fin d → ℝ, ∀ i j l q k k', score (hadForm d) A B C i j l q k k' =
      ∑ m, Real.exp (-μ m * (i - j) - ν m * (i - l)) * (q m * k m * k' m)

theorem had_bounded (A B C : OnePar (Fin d → ℝ)) (hr : IsRelative (hadForm d) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) (t : ℝ) :
    A t = 1 ∧ B t = 1 ∧ C t = 1
```

## Proposition 3.3, last sentence

RoPE with adjacent coordinates that pairs across chunk boundaries is not relative for the chunked alternating forms, and it is not relative for Hadamard.

```lean
-- Hadamard.lean
noncomputable def rope (N : ℕ) (ω : ℕ → ℝ) : OnePar (Fin N → ℝ) := OnePar.exp (ropeGen N ω)

theorem rope_apply (ω : ℕ → ℝ) (t : ℝ) (x : Fin N → ℝ) (p : ℕ) (hp : 2 * p + 1 < N) :
    rope N ω t x ⟨2 * p, by omega⟩ =
        Real.cos (ω p * t) * x ⟨2 * p, by omega⟩ - Real.sin (ω p * t) * x ⟨2 * p + 1, hp⟩ ∧
      rope N ω t x ⟨2 * p + 1, hp⟩ =
        Real.sin (ω p * t) * x ⟨2 * p, by omega⟩ + Real.cos (ω p * t) * x ⟨2 * p + 1, hp⟩

noncomputable def ropeChunk (m n : ℕ) (ω : ℕ → ℝ) : OnePar (Chunked m n) :=
  OnePar.exp ((flat m n).symm ∘L ropeGen (m * n) ω ∘L flat m n)

lemma flat_ropeChunk {m n : ℕ} (ω : ℕ → ℝ) (t : ℝ) (x : Chunked m n) :
    flat m n (ropeChunk m n ω t x) = rope (m * n) ω t (flat m n x)

theorem rope_not_relative {m n : ℕ} {T₀ : Tri (Fin n → ℝ)} (hT : IsCrossForm T₀) (ω : ℕ → ℝ)
    {p c : ℕ} (hc : c < m) (hpc : 2 * p + 1 = n * c) (hω : ω p ≠ 0) (B C : OnePar (Chunked m n)) :
    ¬ IsRelative (chunkSum T₀ m) (ropeChunk m n ω) B C

theorem rope_not_relative_det {m : ℕ} (hm : 2 ≤ m) (ω : ℕ → ℝ) (hω : ω 1 ≠ 0)
    (B C : OnePar (Chunked m 3)) : ¬ IsRelative (detForm m) (ropeChunk m 3 ω) B C

theorem rope_not_relative_phi {m : ℕ} (hm : 2 ≤ m) (ω : ℕ → ℝ) (hω : ω 3 ≠ 0)
    (B C : OnePar (Chunked m 7)) : ¬ IsRelative (phiForm m) (ropeChunk m 7 ω) B C

theorem rope_not_relative_had (ω : ℕ → ℝ) (p : ℕ) (hp : 2 * p + 1 < N) (hω : ω p ≠ 0)
    (B C : OnePar (Fin N → ℝ)) : ¬ IsRelative (hadForm N) (rope N ω) B C
```

## Theorem 3.4 (Single-offset limit), one term

Each nonzero term of `T` in the weight spaces of `X` has weights with `λ₁ + λ₂ + λ₃ = 0` and contributes the phase `e^{i(λ₂x + λ₃y)}`. That term is a sum `f₁(x) + f₂(y) + f₃(x - y)` if and only if some `λ_k` is zero.

```lean
-- Offsets.lean
def SingleOffset [Add R] (F : G → G → R) : Prop :=
  ∃ f₁ f₂ f₃ : G → R, ∀ x y, F x y = f₁ x + f₂ y + f₃ (x - y)

def tripleDiff [AddCommGroup R] (h : G) (F : G → G → R) (x y : G) : R :=
  F (x + h + h) (y + h + h) - F (x + h + h) (y + h) - F (x + h) (y + h + h) + F (x + h) y +
    F x (y + h) - F x y

lemma tripleDiff_eq [AddCommGroup R] (h : G) (F : G → G → R) :
    let D₁ : (G → G → R) → G → G → R := fun F x y => F x (y + h) - F x y
    let D₂ : (G → G → R) → G → G → R := fun F x y => F (x + h) y - F x y
    let D₃ : (G → G → R) → G → G → R := fun F x y => F (x + h) (y + h) - F x y
    tripleDiff h F = D₁ (D₂ (D₃ F))

theorem SingleOffset.tripleDiff [AddCommGroup R] {F : G → G → R} (hF : SingleOffset F) (h : G) :
    tripleDiff h F = 0

noncomputable def phase (l₂ l₃ x y : ℝ) : ℂ := Complex.exp (Complex.I * (l₂ * x + l₃ * y))

lemma tripleDiff_phase (l₂ l₃ h x y : ℝ) : tripleDiff h (phase l₂ l₃) x y =
    (Complex.exp (Complex.I * (l₂ * h)) - 1) * (Complex.exp (Complex.I * (l₃ * h)) - 1) *
      (Complex.exp (Complex.I * ((l₂ + l₃) * h)) - 1) * phase l₂ l₃ x y

theorem phase_singleOffset_iff {l₁ l₂ l₃ : ℝ} (h : l₁ + l₂ + l₃ = 0) :
    SingleOffset (phase l₂ l₃) ↔ l₁ = 0 ∨ l₂ = 0 ∨ l₃ = 0
```

```lean
-- Semisimple.lean
abbrev Cx (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := ℂ ⊗[ℝ] V

noncomputable def cxMap (M : V →L[ℝ] V) : Cx V →ₗ[ℂ] Cx V := (M : V →ₗ[ℝ] V).baseChange ℂ

def IsWeightVec (X : V →L[ℝ] V) (lam : ℝ) (u : Cx V) : Prop :=
  cxMap X u = (Complex.I * lam) • u

-- assumes [FiniteDimensional ℝ V]
theorem span_weightVec {X : V →L[ℝ] V} (hb : BoundedMap fun t => exp (t • X)) :
    Submodule.span ℂ {u : Cx V | ∃ lam : ℝ, IsWeightVec X lam u} = ⊤
```

```lean
-- Weights.lean
noncomputable def Tri.cx (T : Tri V) : Cx V →ₗ[ℂ] Cx V →ₗ[ℂ] Cx V →ₗ[ℂ] ℂ :=
  liftCx V _ (liftCx V _ ∘ₗ LinearMap.llcomp ℝ V (V →ₗ[ℝ] ℝ) (Cx V →ₗ[ℂ] ℂ)
    (liftCx V ℂ ∘ₗ LinearMap.llcomp ℝ V ℝ ℂ Complex.ofRealCLM.toLinearMap) ∘ₗ T)

lemma Tri.cx_tmul (T : Tri V) (a b c : ℂ) (u v w : V) :
    T.cx (a ⊗ₜ u) (b ⊗ₜ v) (c ⊗ₜ w) = a * b * c * T u v w

-- assumes [FiniteDimensional ℝ V]
theorem weight_sum_zero (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    {l₁ l₂ l₃ : ℝ} {u v w : Cx V} (hu : IsWeightVec X l₁ u) (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (hne : T.cx u v w ≠ 0) : l₁ + l₂ + l₃ = 0

-- assumes [FiniteDimensional ℝ V]
theorem weight_phase (T : Tri V) {l₂ l₃ : ℝ} (u : Cx V) {v w : Cx V} (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (x y : ℝ) :
    T.cx u (cxMap (exp (x • X)) v) (cxMap (exp (y • X)) w) = T.cx u v w * phase l₂ l₃ x y

-- assumes [FiniteDimensional ℝ V]
theorem term_singleOffset_iff
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    {l₁ l₂ l₃ : ℝ} {u v w : Cx V} (hu : IsWeightVec X l₁ u) (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (hne : T.cx u v w ≠ 0) :
    SingleOffset (fun x y : ℝ => T.cx u (cxMap (exp (x • X)) v) (cxMap (exp (y • X)) w)) ↔
      l₁ = 0 ∨ l₂ = 0 ∨ l₃ = 0
```

## Theorem 3.4, the whole score

The operator of the proof kills every term with a zero weight and not the others, so the score escapes for generic inputs when some nonzero term has three nonzero weights. "Generic" means off the zero set of a nonzero trilinear form of the inputs.

```lean
-- Offsets.lean
def ScoreSingleOffset (T : Tri V) (A B C : G → V →L[ℝ] V) (q k k' : V) : Prop :=
  ∃ f₁ f₂ f₃ : G → ℝ, ∀ i j l, T (A i q) (B j k) (C l k') = f₁ (j - i) + f₂ (l - i) + f₃ (j - l)

def ForGenericInputs (P : V → V → V → Prop) : Prop :=
  ∃ Q : Tri V, Q ≠ 0 ∧ ∀ u v w, Q u v w ≠ 0 → P u v w

-- assumes [FiniteDimensional ℝ V]
theorem ForGenericInputs.exists_open_dense {P : V → V → V → Prop} (h : ForGenericInputs P) :
    ∃ U : Set (V × V × V), IsOpen U ∧ Dense U ∧ ∀ p ∈ U, P p.1 p.2.1 p.2.2
```

```lean
-- Weights.lean
def HasEscapingTerm (T : Tri V) (X : V →L[ℝ] V) : Prop :=
  ∃ (l₁ l₂ l₃ : ℝ) (u v w : Cx V), IsWeightVec X l₁ u ∧ IsWeightVec X l₂ v ∧ IsWeightVec X l₃ w ∧
    T.cx u v w ≠ 0 ∧ l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ l₃ ≠ 0

-- assumes [FiniteDimensional ℝ V]; [CompleteSpace V]
theorem generic_of_weights (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (h : HasEscapingTerm T X) :
    ForGenericInputs fun q k k' =>
      ¬ ScoreSingleOffset T (OnePar.exp X) (OnePar.exp X) (OnePar.exp X) q k k'

-- assumes [FiniteDimensional ℝ V]; [CompleteSpace V]
theorem singleOffset_iff_weights
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (hb : BoundedMap fun t => exp (t • X)) :
    (∀ q k k', ScoreSingleOffset T (OnePar.exp X) (OnePar.exp X) (OnePar.exp X) q k k') ↔
      ¬ HasEscapingTerm T X
```

## Theorem 3.4(a)

Every determinant score under a bounded relative map is a sum of single-offset functions.

```lean
-- Separable.lean
theorem det_score_singleOffset (A B C : OnePar (Chunked m 3)) (hr : IsRelative (detForm m) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) (q k k' : Chunked m 3) :
    ScoreSingleOffset (detForm m) A B C q k k'
```

## Theorem 3.4(b)

Under the `G₂` torus with all three rates nonzero the score of `φ` is not a sum of single-offset functions, for generic inputs, and the terms that escape are exactly those of `Re Ω` in `φ = e⁰ ∧ ω + Re Ω`. If one rate vanishes, the score is a sum of single-offset functions.

```lean
-- Splitting.lean
noncomputable def zc (x : Fin 7 → ℝ) : Fin 3 → ℂ :=
  ![(x 1 : ℂ) + I * x 3, (x 2 : ℂ) + I * x 6, (x 4 : ℂ) + I * x 5]

noncomputable def omegaC (x y : Fin 7 → ℝ) : ℂ :=
  I / 2 * ∑ k, (zc x k * (starRingEnd ℂ) (zc y k) - zc y k * (starRingEnd ℂ) (zc x k))

noncomputable def omega (x y : Fin 7 → ℝ) : ℝ := (omegaC x y).re

lemma omegaC_eq (x y : Fin 7 → ℝ) : omegaC x y = omega x y

noncomputable def Omega (x y z : Fin 7 → ℝ) : ℂ := (Matrix.of ![zc x, zc y, zc z]).det

noncomputable def e0omega (x y z : Fin 7 → ℝ) : ℝ :=
  x 0 * omega y z - y 0 * omega x z + z 0 * omega x y

noncomputable def reOmega (x y z : Fin 7 → ℝ) : ℝ := (Omega x y z).re

theorem phi_split (x y z : Fin 7 → ℝ) : phi x y z = e0omega x y z + reOmega x y z

lemma zc_torus7 (θ : Fin 3 → ℝ) (x : Fin 7 → ℝ) (k : Fin 3) :
    zc (torus7 θ *ᵥ x) k = exp (I * θ k) * zc x k
```

```lean
-- Separable.lean
theorem e0omega_singleOffset : SingleOffset fun x y : ℝ =>
    e0omega u (torus7 (fun k => ρ k * x) *ᵥ v) (torus7 (fun k => ρ k * y) *ᵥ w)

theorem reOmega_phase (x y : ℝ) :
    reOmega u (torus7 (fun k => ρ k * x) *ᵥ v) (torus7 (fun k => ρ k * y) *ᵥ w) =
      (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (zc u (σ 0) * zc v (σ 1) * zc w (σ 2)) * phase (ρ (σ 1)) (ρ (σ 2)) x y).re

theorem reOmega_term_iff (hρ : ρ 0 + ρ 1 + ρ 2 = 0) (σ : Equiv.Perm (Fin 3)) :
    SingleOffset (phase (ρ (σ 1)) (ρ (σ 2))) ↔ ∃ k, ρ k = 0

theorem phi_score_split {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2) (ρ : Fin m → Fin 3 → ℝ)
    (q k k' : Chunked m 7) (x y : ℝ) :
    phiForm m q (torusGroup P ρ x k) (torusGroup P ρ y k') =
      ∑ c, e0omega ((P c)⁻¹.1 *ᵥ q c) (torus7 (fun j => ρ c j * x) *ᵥ ((P c)⁻¹.1 *ᵥ k c))
        (torus7 (fun j => ρ c j * y) *ᵥ ((P c)⁻¹.1 *ᵥ k' c)) +
      ∑ c, reOmega ((P c)⁻¹.1 *ᵥ q c) (torus7 (fun j => ρ c j * x) *ᵥ ((P c)⁻¹.1 *ᵥ k c))
        (torus7 (fun j => ρ c j * y) *ᵥ ((P c)⁻¹.1 *ᵥ k' c))

theorem phi_score_iff_reOmega {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) (q k k' : Chunked m 7) :
    ScoreSingleOffset (phiForm m) (torusGroup P ρ) (torusGroup P ρ) (torusGroup P ρ) q k k' ↔
      SingleOffset fun x y : ℝ => ∑ c, reOmega ((P c)⁻¹.1 *ᵥ q c)
        (torus7 (fun j => ρ c j * x) *ᵥ ((P c)⁻¹.1 *ᵥ k c))
        (torus7 (fun j => ρ c j * y) *ᵥ ((P c)⁻¹.1 *ᵥ k' c))

theorem phi_score_generic {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) {c : Fin m}
    (hc : ∀ j, ρ c j ≠ 0) :
    ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (phiForm m) (torusGroup P ρ)
      (torusGroup P ρ) (torusGroup P ρ) q k k'

theorem phi_score_singleOffset_iff {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) :
    (∀ q k k', ScoreSingleOffset (phiForm m) (torusGroup P ρ) (torusGroup P ρ) (torusGroup P ρ)
      q k k') ↔ ∀ c, ∃ j, ρ c j = 0

theorem phi_score_dichotomy (A B C : OnePar (Chunked m 7)) (hr : IsRelative (phiForm m) A B C)
    (hA : BoundedMap A) (hB : BoundedMap B) (hC : BoundedMap C) :
    ∃ (P : Fin m → GL (Fin 7) ℝ) (ρ : Fin m → Fin 3 → ℝ), (∀ c, P c ∈ G2) ∧
      (∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) ∧
      A = torusGroup P ρ ∧ B = torusGroup P ρ ∧ C = torusGroup P ρ ∧
      ((∃ c, ∀ j, ρ c j ≠ 0) →
        ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (phiForm m) A B C q k k') ∧
      ((∀ c, ∃ j, ρ c j = 0) → ∀ q k k', ScoreSingleOffset (phiForm m) A B C q k k')
```

## After Theorem 3.4, Hadamard with decays and the trace form

The paper reports numerically that Hadamard with decays, and the trace form `tr(XYZ)` with slot-dependent rotations, are not separable.

```lean
-- Clocks.lean
theorem had_decay_generic {d : ℕ} (A B C : OnePar (Fin d → ℝ))
    (hr : IsRelative (hadForm d) A B C) {μ ν : Fin d → ℝ}
    (hB : ∀ t u i, B t u i = Real.exp (μ i * t) * u i)
    (hC : ∀ t u i, C t u i = Real.exp (ν i * t) * u i) {i : Fin d} (h1 : μ i ≠ 0) (h2 : ν i ≠ 0)
    (h3 : μ i + ν i ≠ 0) :
    ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (hadForm d) A B C q k k'
```

```lean
-- Trace.lean
def mat2 (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x 0, x 1; x 2, x 3]

def traceT : Tri (Fin 4 → ℝ) :=
  Tri.of (fun x y z => (mat2 x * mat2 y * mat2 z).trace)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)
    (fun _ _ _ _ => by simp [mat2, trace_fin_two]; ring)

abbrev traceForm (m : ℕ) : Tri (Chunked m 4) := chunkSum traceT m

noncomputable def rot2 (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos a, -Real.sin a; Real.sin a, Real.cos a]

noncomputable def slot4 (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos a * Real.cos b, -(Real.cos a * Real.sin b),
        -(Real.sin a * Real.cos b), Real.sin a * Real.sin b;
     Real.cos a * Real.sin b, Real.cos a * Real.cos b,
        -(Real.sin a * Real.sin b), -(Real.sin a * Real.cos b);
     Real.sin a * Real.cos b, -(Real.sin a * Real.sin b),
        Real.cos a * Real.cos b, -(Real.cos a * Real.sin b);
     Real.sin a * Real.sin b, Real.sin a * Real.cos b,
        Real.cos a * Real.sin b, Real.cos a * Real.cos b]

noncomputable def slotGroup (g h : Fin m → ℝ) : OnePar (Chunked m 4) :=
  conjGroup (fun _ => 1) (fun c t => slot4 (g c * t) (h c * t))
    (fun c => by simp only [mul_zero, slot4_zero])
    (fun c s t => by simp only [mul_add, slot4_add]) fun c => continuous_slot4 (g c) (h c)

lemma slotGroup_apply (g h : Fin m → ℝ) (t : ℝ) (x : Chunked m 4) (c : Fin m) :
    mat2 (slotGroup g h t x c) = rot2 (g c * t) * mat2 (x c) * (rot2 (h c * t))ᵀ

lemma slotGroup_bounded (g h : Fin m → ℝ) : BoundedMap (slotGroup g h)

theorem trace_relative (g h k : Fin m → ℝ) :
    IsRelative (traceForm m) (slotGroup g h) (slotGroup h k) (slotGroup k g)

theorem trace_generic {g h k : Fin m → ℝ} {c : Fin m} (h1 : g c ≠ h c) (h2 : h c ≠ k c)
    (h3 : k c ≠ g c) :
    ForGenericInputs fun x y z => ¬ ScoreSingleOffset (traceForm m) (slotGroup g h)
      (slotGroup h k) (slotGroup k g) x y z
```

## After Theorem 3.4, the weights

What matters is the weights of the representation the form lives on: the determinant's has no zero-sum triple of nonzero weights, and the 3-form's does.

```lean
-- Separable.lean
theorem det_not_hasEscapingTerm {X : Chunked m 3 →L[ℝ] Chunked m 3}
    (hr : IsRelative (detForm m) (OnePar.exp X) (OnePar.exp X) (OnePar.exp X))
    (hb : BoundedMap (OnePar.exp X)) : ¬ HasEscapingTerm (detForm m) X

theorem phi_hasEscapingTerm_iff {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0)
    {X : Chunked m 7 →L[ℝ] Chunked m 7} (hX : OnePar.exp X = torusGroup P ρ) :
    HasEscapingTerm (phiForm m) X ↔ ∃ c, ∀ j, ρ c j ≠ 0
```

## Integer positions

If only integer positions are required, `A₁`, `B₁`, `C₁` may be any stabilizer element, and the condition of Theorem 3.4 becomes "some `λ_k ≡ 0 (mod 2π)`". The cyclic permutation of all `d` coordinates is a bounded relative map for Hadamard, and for `d ≥ 3` it escapes the single-offset sums for generic inputs. So does `A^n, (-1)^n A^n, (-1)^n A^n` for the determinant, where `A` is a chunk rotation whose angle on some chunk is not a multiple of `π`. In the language model every rate is at most `2` radians per position, so no weight aliases to zero. The formal statements also give the converse for both examples.

```lean
-- Relative.lean
def IsRelativeInt (T : Tri V) (A B C : ℤ → V →L[ℝ] V) : Prop :=
  ∀ q k k' (i j l i' j' l' : ℤ), j - i = j' - i' → l - i = l' - i' →
    T (A i q) (B j k) (C l k') = T (A i' q) (B j' k) (C l' k')

theorem relativeInt_iff_stab (T : Tri V) (A B C : (V →L[ℝ] V)ˣ) :
    IsRelativeInt T (fun n => ↑(A ^ n)) (fun n => ↑(B ^ n)) (fun n => ↑(C ^ n)) ↔
      ((A : V →L[ℝ] V), (B : V →L[ℝ] V), (C : V →L[ℝ] V)) ∈ Stab T
```

```lean
-- Offsets.lean
def IsZeroMod (l : ℝ) : Prop := ∃ n : ℤ, l = n * (2 * Real.pi)

theorem phase_singleOffset_int_iff {l₁ l₂ l₃ : ℝ} (h : IsZeroMod (l₁ + l₂ + l₃)) :
    SingleOffset (fun x y : ℤ => phase l₂ l₃ x y) ↔
      IsZeroMod l₁ ∨ IsZeroMod l₂ ∨ IsZeroMod l₃
```

```lean
-- Weights.lean
-- assumes [FiniteDimensional ℝ V]
theorem term_singleOffset_int_iff
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    {l₁ l₂ l₃ : ℝ} {u v w : Cx V} (hu : IsWeightVec X l₁ u) (hv : IsWeightVec X l₂ v)
    (hw : IsWeightVec X l₃ w) (hne : T.cx u v w ≠ 0) :
    SingleOffset (fun x y : ℤ =>
        T.cx u (cxMap (exp ((x : ℝ) • X)) v) (cxMap (exp ((y : ℝ) • X)) w)) ↔
      IsZeroMod l₁ ∨ IsZeroMod l₂ ∨ IsZeroMod l₃

def HasEscapingTermInt (T : Tri V) (X : V →L[ℝ] V) : Prop :=
  ∃ (l₁ l₂ l₃ : ℝ) (u v w : Cx V), IsWeightVec X l₁ u ∧ IsWeightVec X l₂ v ∧ IsWeightVec X l₃ w ∧
    T.cx u v w ≠ 0 ∧ ¬ IsZeroMod l₁ ∧ ¬ IsZeroMod l₂ ∧ ¬ IsZeroMod l₃

-- assumes [FiniteDimensional ℝ V]; [CompleteSpace V]
theorem generic_of_weights_int
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (h : HasEscapingTermInt T X) :
    ForGenericInputs fun q k k' => ¬ ScoreSingleOffset T (fun n : ℤ => OnePar.exp X n)
      (fun n => OnePar.exp X n) (fun n => OnePar.exp X n) q k k'

-- assumes [FiniteDimensional ℝ V]; [CompleteSpace V]
theorem singleOffset_int_iff_weights
    (hT : ∀ t : ℝ, (exp (t • X), exp (t • X), exp (t • X)) ∈ Stab T)
    (hb : BoundedMap fun t => exp (t • X)) :
    (∀ q k k', ScoreSingleOffset T (fun n : ℤ => OnePar.exp X n) (fun n => OnePar.exp X n)
      (fun n => OnePar.exp X n) q k k') ↔ ¬ HasEscapingTermInt T X
```

```lean
-- Clocks.lean
theorem phi_score_generic_int {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) {c : Fin m}
    (hc : ∀ j, ¬ IsZeroMod (ρ c j)) :
    ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (phiForm m)
      (fun n : ℤ => torusGroup P ρ n) (fun n => torusGroup P ρ n) (fun n => torusGroup P ρ n)
      q k k'

theorem phi_score_singleOffset_int_iff {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) :
    (∀ q k k', ScoreSingleOffset (phiForm m) (fun n : ℤ => torusGroup P ρ n)
      (fun n => torusGroup P ρ n) (fun n => torusGroup P ρ n) q k k') ↔
        ∀ c, ∃ j, IsZeroMod (ρ c j)

noncomputable def ladder (c : ℕ) : Fin 3 → ℝ :=
  ![(256 : ℝ) ^ (-(2 * c / 17) : ℝ), (256 : ℝ) ^ (-((2 * c + 1) / 17) : ℝ),
    -(256 : ℝ) ^ (-(2 * c / 17) : ℝ) - (256 : ℝ) ^ (-((2 * c + 1) / 17) : ℝ)]

theorem ladder_spec (c : ℕ) : ladder c 0 + ladder c 1 + ladder c 2 = 0 ∧
    ∀ j, |ladder c j| ≤ 2 ∧ ¬ IsZeroMod (ladder c j)

theorem ladder_generic [NeZero m] : ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (phiForm m)
    (fun n : ℤ => torusGroup (fun _ => 1) (fun c => ladder c) n)
    (fun n => torusGroup (fun _ => 1) (fun c => ladder c) n)
    (fun n => torusGroup (fun _ => 1) (fun c => ladder c) n) q k k'
```

```lean
-- Clocks.lean
-- assumes [NeZero d]
noncomputable def cyc (n : ℤ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ fun h : Fin d => h + n • (1 : Fin d))

-- assumes [NeZero d]
lemma cyc_add (m n : ℤ) : cyc d (m + n) = cyc d m * cyc d n

-- assumes [NeZero d]
theorem cyc_norm (n : ℤ) (x : Fin d → ℝ) : ‖cyc d n x‖ = ‖x‖

-- assumes [NeZero d]
theorem cyc_relative : IsRelativeInt (hadForm d) (cyc d) (cyc d) (cyc d)

-- assumes [NeZero d]
theorem cyc_generic (hd : 3 ≤ d) : ForGenericInputs fun q k k' =>
    ¬ ScoreSingleOffset (hadForm d) (cyc d) (cyc d) (cyc d) q k k'

-- assumes [NeZero d]
theorem cyc_singleOffset_iff :
    (∀ q k k', ScoreSingleOffset (hadForm d) (cyc d) (cyc d) (cyc d) q k k') ↔ d ≤ 2

noncomputable def signedRot (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) (n : ℤ) :
    Chunked m 3 →L[ℝ] Chunked m 3 := (-1 : ℝ) ^ n • rotGroup P ϑ n

lemma signedRot_add (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) (a b : ℤ) :
    signedRot P ϑ (a + b) = signedRot P ϑ a * signedRot P ϑ b

theorem clock_relative (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) :
    IsRelativeInt (detForm m) (fun n => rotGroup P ϑ n) (signedRot P ϑ) (signedRot P ϑ)

theorem clock_generic (P : Fin m → GL (Fin 3) ℝ) {ϑ : Fin m → ℝ} {c : Fin m}
    (hc : ∀ n : ℤ, ϑ c ≠ n * Real.pi) : ForGenericInputs fun q k k' =>
      ¬ ScoreSingleOffset (detForm m) (fun n : ℤ => rotGroup P ϑ n) (signedRot P ϑ)
        (signedRot P ϑ) q k k'

theorem clock_singleOffset_iff (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) :
    (∀ q k k', ScoreSingleOffset (detForm m) (fun n : ℤ => rotGroup P ϑ n) (signedRot P ϑ)
      (signedRot P ϑ) q k k') ↔ ∀ c, ∃ n : ℤ, ϑ c = n * Real.pi
```

## Proposition 3.5 (Containment)

`∑_c det_c(q, k, k') = Had([q, q], [S₁k, -S₂k], [S₂k', S₁k'])`, the same with width `6d` for `φ`, and a Hadamard head of width `d` is a determinant head of width `3d`. `det₃` has tensor rank `5`, so a Hadamard head of width `105` contains a determinant head of width `63`.

```lean
-- Containment.lean
def shiftC {m n : ℕ} [NeZero n] (s : Fin n) (x : Chunked m n) : Fin m × Fin n → ℝ :=
  fun p => x p.1 (p.2 + s)

abbrev cat {ι κ : Type*} (x : ι → ℝ) (y : κ → ℝ) : ι ⊕ κ → ℝ := Sum.elim x y

theorem det_eq_had {m : ℕ} (q k k' : Chunked m 3) :
    detForm m q k k' = had (cat (shiftC 0 q) (shiftC 0 q)) (cat (shiftC 1 k) (-shiftC 2 k))
      (cat (shiftC 2 k') (shiftC 1 k'))

theorem phi_eq_had {m : ℕ} (q k k' : Chunked m 7) :
    phiForm m q k k' =
      had (cat (cat (cat (shiftC 0 q) (shiftC 0 q)) (cat (shiftC 0 q) (shiftC 0 q)))
          (cat (shiftC 0 q) (shiftC 0 q)))
        (cat (cat (cat (shiftC 1 k) (-shiftC 3 k)) (cat (shiftC 2 k) (-shiftC 6 k)))
          (cat (shiftC 4 k) (-shiftC 5 k)))
        (cat (cat (cat (shiftC 3 k') (shiftC 1 k')) (cat (shiftC 6 k') (shiftC 2 k')))
          (cat (shiftC 5 k') (shiftC 4 k')))

def onAxis {d : ℕ} (a : Fin 3) (x : Fin d → ℝ) : Chunked d 3 := fun h => Pi.single a (x h)

theorem had_eq_det {d : ℕ} (q k k' : Fin d → ℝ) :
    had q k k' = detForm d (onAxis 0 q) (onAxis 1 k) (onAxis 2 k')

def RankLE {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Tri V) (r : ℕ) : Prop :=
  ∃ a b c : Fin r → V →ₗ[ℝ] ℝ, ∀ x y z, T x y z = ∑ i, a i x * b i y * c i z

theorem det3_rank : RankLE det3T 5 ∧ ∀ r < 5, ¬ RankLE det3T r

theorem chunkSum_eq_had {n r : ℕ} {T₀ : Tri (Fin n → ℝ)} (h : RankLE T₀ r) (m : ℕ) :
    ∃ A B C : Chunked m n →ₗ[ℝ] (Fin (m * r) → ℝ), ∀ q k k',
      chunkSum T₀ m q k k' = had (A q) (B k) (C k')

theorem had105_contains_det63 : ∃ A B C : Chunked 21 3 →ₗ[ℝ] (Fin 105 → ℝ), ∀ q k k',
    detForm 21 q k k' = had (A q) (B k) (C k')
```

## After Proposition 3.5, the operation counts

A head forms `op(q_i, k_j)` once per query and first key and then takes a dot product of length `d` with each second key. With this logit path, the value path `∑_j v_j ⊙ ∑_l P_{ijl} v'_l` and the full windows `(256, 32)`, a determinant head of width `63` costs `2.145`M operations per query and a Hadamard head of width `64` costs `2.146`M.

```lean
-- Cost.lean
def detOpCost (d : ℕ) : ℕ := 9 * (d / 3)

def hadOpCost (d : ℕ) : ℕ := d

def logitCost (w₁ w₂ d op : ℕ) : ℕ := w₁ * op + w₁ * w₂ * (2 * d)

def valueCost (w₁ w₂ d : ℕ) : ℕ := w₁ * w₂ * (2 * d) + w₁ * (2 * d)

def queryCost (w₁ w₂ d op : ℕ) : ℕ := logitCost w₁ w₂ d op + valueCost w₁ w₂ d

theorem queryCost_values :
    queryCost 256 32 63 (detOpCost 63) = 2145024 ∧
      queryCost 256 32 64 (hadOpCost 64) = 2146304 ∧
      queryCost 256 32 105 (hadOpCost 105) = 3521280

theorem queryCost_rounded :
    |(queryCost 256 32 63 (detOpCost 63) : ℝ) / 10 ^ 6 - 2.145| < 0.0005 ∧
      |(queryCost 256 32 64 (hadOpCost 64) : ℝ) / 10 ^ 6 - 2.146| < 0.0005
```

## Proposition 3.6 (Match3 with two determinants), the task

A table of scores, its margin, the output of the head, and the task. The value of a token is `1`, the value of the blank is `0`.

```lean
-- Match3.lean
noncomputable def ang (M : ℕ) (a : ZMod M) : ℝ := 2 * π * a.val / M

abbrev Table (M : ℕ) := ZMod M → Option (ZMod M) → Option (ZMod M) → ℝ

def headTable {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Tri V) (q : ZMod M → V)
    (k k' : Option (ZMod M) → V) : Table M := fun a p p' => T (q a) (k p) (k' p')

def IsMatch (a : ZMod M) (p p' : Option (ZMod M)) : Prop :=
  ∃ b b', p = some b ∧ p' = some b' ∧ a + b + b' = 0

def gaps (S : Table M) : Set ℝ :=
  {r | ∃ a p p', IsMatch a p p' ∧ r = S a p p' - S a none none} ∪
    {r | ∃ a p p', ¬ IsMatch a p p' ∧ ¬ (p = none ∧ p' = none) ∧ r = S a none none - S a p p'}

def HasMargin (S : Table M) (δ : ℝ) : Prop := IsLeast (gaps S) δ

noncomputable def headOut (S : Table M) (β : ℝ) {N : ℕ} (x : Fin N → ZMod M) (i : Fin N) : ℝ :=
  (∑ p : Option (Fin N) × Option (Fin N), exp (β * S (x i) (p.1.map x) (p.2.map x)) *
      ((if p.1.isSome then 1 else 0) * (if p.2.isSome then 1 else 0))) /
    ∑ p : Option (Fin N) × Option (Fin N), exp (β * S (x i) (p.1.map x) (p.2.map x))

def ComputesMatch3 (S : Table M) : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (x : Fin N → ZMod M) (i : Fin N),
    ((∃ j₁ j₂, x i + x j₁ + x j₂ = 0) → |headOut S β x i - 1| < ε) ∧
      ((¬ ∃ j₁ j₂, x i + x j₁ + x j₂ = 0) → |headOut S β x i| < ε)

theorem computes_of_gaps {S : Table M} {δ : ℝ} (hδ : 0 < δ) (h : ∀ r ∈ gaps S, δ ≤ r) :
    ComputesMatch3 S
```

## Proposition 3.6, the construction

The vectors of the construction and the scores of all pairs. The blank pair scores `B = a₁(κ ∧ u)` through the axis component of the query.

```lean
-- Match3.lean
noncomputable def qDet (M : ℕ) (c a₁ a₂ : ℝ) (a : ZMod M) : Chunked 2 3 :=
  ![![c * cos (ang M a), c * sin (ang M a), a₁], ![-c * sin (ang M a), c * cos (ang M a), a₂]]

noncomputable def kDet (M : ℕ) (κ : Fin 2 → ℝ) : Option (ZMod M) → Chunked 2 3
  | some b => ![![sin (ang M b), cos (ang M b), 0], ![-sin (ang M b), -cos (ang M b), 0]]
  | none => ![![κ 0, κ 1, 0], 0]

noncomputable def kDet' (M : ℕ) (a₁ a₂ : ℝ) (u : Fin 2 → ℝ) : Option (ZMod M) → Chunked 2 3
  | some b => ![![0, 0, cos (ang M b)], ![0, 0, -sin (ang M b)]]
  | none => ![![u 0, u 1, 0], ![a₁ / a₂ * u 0, a₁ / a₂ * u 1, 0]]

noncomputable def detTable (M : ℕ) (c a₁ a₂ : ℝ) (κ u : Fin 2 → ℝ) : Table M :=
  headTable (detForm 2) (qDet M c a₁ a₂) (kDet M κ) (kDet' M a₁ a₂ u)

lemma detTable_tokens (a b b' : ZMod M) : detTable M c a₁ a₂ κ u a (some b) (some b') =
    c * cos (ang M a + ang M b + ang M b')

lemma detTable_blank (a : ZMod M) : detTable M c a₁ a₂ κ u a none none =
    a₁ * (κ 0 * u 1 - κ 1 * u 0)

lemma detTable_token_blank (a b : ZMod M) (h : a₂ ≠ 0) :
    detTable M c a₁ a₂ κ u a (some b) none = 0

lemma detTable_blank_token (a b : ZMod M) : detTable M c a₁ a₂ κ u a none (some b) =
    c * (cos (ang M b) * (cos (ang M a) * κ 1 - sin (ang M a) * κ 0))

lemma detTable_blank_token_le (hc : 0 ≤ c) (a b : ZMod M) :
    detTable M c a₁ a₂ κ u a none (some b) ≤ c * √(κ 0 ^ 2 + κ 1 ^ 2)

theorem other_signs (θ θ' : ℝ) (a : ZMod M) (h : a₂ ≠ 0) :
    detForm 2 (qDet M c a₁ a₂ a) ![![sin θ, cos θ, 0], ![sin θ, cos θ, 0]]
        ![![0, 0, cos θ'], ![0, 0, sin θ']] = c * cos (ang M a + θ + θ') ∧
      detForm 2 (qDet M c a₁ a₂ a) ![![sin θ, cos θ, 0], ![sin θ, cos θ, 0]]
        (kDet' M a₁ a₂ u none) = 2 * a₁ * (sin θ * u 1 - cos θ * u 0)
```

## Proposition 3.6, the statement

For every `M ≥ 4` there is a head with a strict sum of two 3-chunk determinants as logits (`d = 6`, hence also `d = 7`) that separates matches from non-matches and computes Match3. For `M ≥ 5` its margin is half the gap `c(1 - cos(2π/M))` between a match and the nearest non-match. For `M = 4` the margin is positive and can be made arbitrarily close to half the gap.

```lean
-- Match3.lean
-- assumes [NeZero M]
theorem match3_separates (hM : 4 ≤ M) (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c * (1 + cos (2 * π / M)) / 2)
    (hκ : √(κ 0 ^ 2 + κ 1 ^ 2) < (1 + cos (2 * π / M)) / 2) :
    (∃ δ > 0, ∀ r ∈ gaps (detTable M c a₁ a₂ κ u), δ ≤ r) ∧
      ComputesMatch3 (detTable M c a₁ a₂ κ u)

-- assumes [NeZero M]
theorem match3_margin (hM : 5 ≤ M) (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c * (1 + cos (2 * π / M)) / 2)
    (hκ : √(κ 0 ^ 2 + κ 1 ^ 2) ≤ cos (2 * π / M)) :
    HasMargin (detTable M c a₁ a₂ κ u) (c * (1 - cos (2 * π / M)) / 2)

-- assumes [NeZero M]
theorem match3_nearest (hM : 2 ≤ M) (hc : 0 < c) (a : ZMod M) :
    IsLeast {r | ∃ b b' d d' : ZMod M, a + b + b' = 0 ∧ a + d + d' ≠ 0 ∧
      r = detTable M c a₁ a₂ κ u a (some b) (some b') -
        detTable M c a₁ a₂ κ u a (some d) (some d')} (c * (1 - cos (2 * π / M)))

theorem match3_margin_four (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c / 2) :
    HasMargin (detTable 4 c a₁ a₂ κ u) (c / 2 - c * max |κ 0| |κ 1|)

theorem match3_margin_four_ge (hc : 0 < c) (h2 : a₂ ≠ 0)
    (hB : a₁ * (κ 0 * u 1 - κ 1 * u 0) = c / 2) :
    ∀ r ∈ gaps (detTable 4 c a₁ a₂ κ u), c / 2 - c * √(κ 0 ^ 2 + κ 1 ^ 2) ≤ r

-- assumes [NeZero M]
theorem match3_two_determinants (hM : 4 ≤ M) (hc : 0 < c) :
    (5 ≤ M → ∃ (q : ZMod M → Chunked 2 3) (k k' : Option (ZMod M) → Chunked 2 3),
      HasMargin (headTable (detForm 2) q k k') (c * (1 - cos (2 * π / M)) / 2) ∧
      0 < c * (1 - cos (2 * π / M)) / 2 ∧ ComputesMatch3 (headTable (detForm 2) q k k')) ∧
    (M = 4 → ∀ ε > 0, ∃ (q : ZMod M → Chunked 2 3) (k k' : Option (ZMod M) → Chunked 2 3),
      ∃ δ, 0 < δ ∧ c * (1 - cos (2 * π / M)) / 2 - ε < δ ∧
        HasMargin (headTable (detForm 2) q k k') δ ∧
        ComputesMatch3 (headTable (detForm 2) q k k'))

def detForm7 : Tri (Fin 7 → ℝ) :=
  Tri.of (fun x y z => det3 ![x 0, x 1, x 2] ![y 0, y 1, y 2] ![z 0, z 1, z 2] +
      det3 ![x 3, x 4, x 5] ![y 3, y 4, y 5] ![z 3, z 4, z 5])
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.add_apply]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.add_apply]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.add_apply]; ring)
    (fun _ _ _ _ => by simp only [det3_eq, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring)

theorem match3_width_seven (q : ZMod M → Chunked 2 3) (k k' : Option (ZMod M) → Chunked 2 3) :
    headTable detForm7 (fun a => pad (q a)) (fun p => pad (k p)) (fun p => pad (k' p)) =
      headTable (detForm 2) q k k'

-- assumes [NeZero M]
theorem match3_two_determinants_seven (hM : 4 ≤ M) (hc : 0 < c) :
    (5 ≤ M → ∃ (q : ZMod M → Fin 7 → ℝ) (k k' : Option (ZMod M) → Fin 7 → ℝ),
      HasMargin (headTable detForm7 q k k') (c * (1 - cos (2 * π / M)) / 2) ∧
      0 < c * (1 - cos (2 * π / M)) / 2 ∧ ComputesMatch3 (headTable detForm7 q k k')) ∧
    (M = 4 → ∀ ε > 0, ∃ (q : ZMod M → Fin 7 → ℝ) (k k' : Option (ZMod M) → Fin 7 → ℝ),
      ∃ δ, 0 < δ ∧ c * (1 - cos (2 * π / M)) / 2 - ε < δ ∧
        HasMargin (headTable detForm7 q k k') δ ∧
        ComputesMatch3 (headTable detForm7 q k k'))
```

## A correction to Theorem 5.1 of Roy et al.

With the vectors of the printed proof, scored by the sum of two chunk determinants at `d = 7`, the seventh coordinate lies in no chunk and the blank pair scores `0`. The head built strictly from these vectors answers "match" wrongly.

```lean
-- Match3.lean
noncomputable def royTable (M : ℕ) (c : ℝ) : Table M :=
  headTable detForm7
    (fun a => ![c * cos (ang M a), c * sin (ang M a), 0, -c * sin (ang M a), c * cos (ang M a), 0,
      c])
    (fun p => p.elim (Pi.single 6 1)
      fun b => ![sin (ang M b), cos (ang M b), 0, -sin (ang M b), -cos (ang M b), 0, 0])
    (fun p => p.elim (Pi.single 6 1) fun b => ![0, 0, cos (ang M b), 0, 0, -sin (ang M b), 0])

theorem royTable_scores (c : ℝ) (a : ZMod M) :
    (∀ b b', royTable M c a (some b) (some b') = c * cos (ang M a + ang M b + ang M b')) ∧
      ∀ p p', p = none ∨ p' = none → royTable M c a p p' = 0

theorem royTable_answers_match (hc : 0 < c) {N : ℕ} (x : Fin N → ZMod M) (i : Fin N)
    (h : ∃ j₁ j₂, 0 < cos (ang M (x i) + ang M (x j₁) + ang M (x j₂))) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, |headOut (royTable M c) β x i - 1| < ε

theorem royTable_not_computes (hM : 5 ≤ M) (hc : 0 < c) : ¬ ComputesMatch3 (royTable M c)
```

## After Proposition 3.6, one chunk of `φ`

The 3-form realizes the construction at `d = 7` strictly with one chunk, through the splitting `e⁰ ∧ ω + Re Ω`.

```lean
-- Match3.lean
noncomputable def phiTable (M : ℕ) (c B : ℝ) : Table M :=
  headTable phiT (fun a => vec7 1 (c * Complex.exp (ang M a * Complex.I)) 0 0)
    (fun p => p.elim (vec7 0 1 0 0) fun b => vec7 0 0 (Complex.exp (ang M b * Complex.I)) 0)
    (fun p => p.elim (vec7 0 (B * Complex.I) 0 0)
      fun b => vec7 0 0 0 (Complex.exp (ang M b * Complex.I)))

theorem phiTable_scores (c B : ℝ) (a : ZMod M) :
    (∀ b b', phiTable M c B a (some b) (some b') = c * cos (ang M a + ang M b + ang M b')) ∧
      phiTable M c B a none none = B ∧ (∀ b, phiTable M c B a (some b) none = 0) ∧
      ∀ b, phiTable M c B a none (some b) = 0

theorem match3_phi [NeZero M] (hM : 4 ≤ M) {c : ℝ} (hc : 0 < c) :
    HasMargin (phiTable M c (c * (1 + cos (2 * π / M)) / 2)) (c * (1 - cos (2 * π / M)) / 2) ∧
      ComputesMatch3 (phiTable M c (c * (1 + cos (2 * π / M)) / 2))
```
