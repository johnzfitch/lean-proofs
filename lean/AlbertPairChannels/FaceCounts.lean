/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.6, the counts for the stabilizer `K` of the primitive idempotent `E 2` (in the paper:
`Spin(9)`).

The four representations `1, 9, 16, 36` of `FaceTypes.lean` are irreducible, real and pairwise not
isomorphic (`sigK_irreducible`, `sigK_real`, `sigK_hom_zero`). The dimensions of the spaces of the
equivariant maps `a ⊗ b → c` for `a, b ∈ {1, 9, 16}` follow from the three cases of
`FaceProducts.lean`, from the action of the central element of `K`, which is `-1` on `16`, and from
the symmetry of `dim Hom(a ⊗ b, c)` in the three representations (`finrank_triple`).
-/
import AlbertPairChannels.FaceProducts
import AlbertPairChannels.AltMaps

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### The four types -/

/-- The names of the four representations of `K`. -/
inductive TK
  | one
  | vec
  | spin
  | adj
  deriving DecidableEq

instance : Fintype TK := ⟨{.one, .vec, .spin, .adj}, fun t => by cases t <;> decide⟩

/-- The spaces of the four representations. -/
def TKU : TK → Type
  | .one => ℝ
  | .vec => WS.toSubmodule
  | .spin => HS.toSubmodule
  | .adj => DS.toSubmodule

noncomputable instance : ∀ t, NormedAddCommGroup (TKU t)
  | .one => inferInstanceAs (NormedAddCommGroup ℝ)
  | .vec => inferInstanceAs (NormedAddCommGroup WS.toSubmodule)
  | .spin => inferInstanceAs (NormedAddCommGroup HS.toSubmodule)
  | .adj => inferInstanceAs (NormedAddCommGroup DS.toSubmodule)

noncomputable instance : ∀ t, InnerProductSpace ℝ (TKU t)
  | .one => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | .vec => inferInstanceAs (InnerProductSpace ℝ WS.toSubmodule)
  | .spin => inferInstanceAs (InnerProductSpace ℝ HS.toSubmodule)
  | .adj => inferInstanceAs (InnerProductSpace ℝ DS.toSubmodule)

instance : ∀ t, FiniteDimensional ℝ (TKU t)
  | .one => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | .vec => inferInstanceAs (FiniteDimensional ℝ WS.toSubmodule)
  | .spin => inferInstanceAs (FiniteDimensional ℝ HS.toSubmodule)
  | .adj => inferInstanceAs (FiniteDimensional ℝ DS.toSubmodule)

/-- The four representations `1, 9, 16, 36` of `K`. -/
noncomputable def sigK : ∀ t, Representation ℝ KF (TKU t)
  | .one => tau1
  | .vec => tau9
  | .spin => tau16
  | .adj => tau36

lemma sigK_ortho : ∀ t, IsOrtho (sigK t)
  | .one => tau1_ortho
  | .vec => tau9_ortho
  | .spin => tau16_ortho
  | .adj => tau36_ortho

/-- The dimensions. -/
def dK : TK → ℕ
  | .one => 1
  | .vec => 9
  | .spin => 16
  | .adj => 36

/-- The dimensions of the four representations are `1, 9, 16, 36`. -/
theorem finrank_TKU : ∀ t, Module.finrank ℝ (TKU t) = dK t
  | .one => Module.finrank_self ℝ
  | .vec => (finrank_peirce prim_E2).2.1
  | .spin => (finrank_peirce prim_E2).2.2
  | .adj => (der_split prim_E2).2.1

instance (t : TK) : Nontrivial (TKU t) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
  rw [finrank_TKU]; cases t <;> decide)

/-- The central element of `K` acts by `-1` on `16`, and trivially on the others. -/
def isOdd : TK → Bool
  | .one => false
  | .vec => false
  | .spin => true
  | .adj => false

/-- The sign of the central element of `K`. -/
def sgK (t : TK) : ℝ := bif isOdd t then -1 else 1

lemma sgK_ne {s t : TK} (h : isOdd s ≠ isOdd t) : sgK s ≠ sgK t := by
  revert h; rw [sgK, sgK]
  cases isOdd s <;> cases isOdd t <;> norm_num

lemma sgK_mul_ne {s t u : TK} (h : (isOdd s ^^ isOdd t) ≠ isOdd u) :
    sgK s * sgK t ≠ sgK u := by
  revert h; rw [sgK, sgK, sgK]
  cases isOdd s <;> cases isOdd t <;> cases isOdd u <;> norm_num

lemma exists_sgK : ∃ z : KF, ∀ t (x : TKU t), sigK t z x = sgK t • x := by
  obtain ⟨z, h9, h16, h36⟩ := exists_odd
  refine ⟨z, fun t => ?_⟩
  cases t
  · exact fun x => (one_smul ℝ x).symm
  · exact fun x => (h9 x).trans (one_smul ℝ x).symm
  · exact fun x => (h16 x).trans (neg_one_smul ℝ x).symm
  · exact fun x => (h36 x).trans (one_smul ℝ x).symm

lemma odd_zero {s t : TK} (h : sgK s ≠ sgK t) (f : IntertwiningMap (sigK s) (sigK t)) : f = 0 := by
  obtain ⟨z, hz⟩ := exists_sgK
  refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  have h1 := IntertwiningMap.isIntertwining _ _ f z x
  rw [hz, hz, map_smul, ← sub_eq_zero, ← sub_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h)

lemma odd_zero' {s t u : TK} (h : sgK s * sgK t ≠ sgK u)
    (f : IntertwiningMap ((sigK s).tprod (sigK t)) (sigK u)) : f = 0 := by
  obtain ⟨z, hz⟩ := exists_sgK
  refine IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_)
  have h1 := inter_tmul f z x y
  rw [hz, hz, hz, smul_tmul_smul, map_smul, ← sub_eq_zero, ← sub_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h)

lemma tau1_real : IsReal tau1 := fun f => ⟨f 1, fun x => by
  have h : x = x • (1 : ℝ) := (mul_one x).symm
  conv_lhs => rw [h, map_smul]
  exact mul_comm x _⟩

/-- The equivariant endomorphisms of the four representations are the real numbers. -/
theorem sigK_real : ∀ t, IsReal (sigK t)
  | .one => tau1_real
  | .vec => tau9_real
  | .spin => tau16_real
  | .adj => tau36_real

/-- There is no equivariant map between two different ones of the four representations. -/
theorem sigK_hom_zero {s t : TK} (h : s ≠ t) (f : IntertwiningMap (sigK s) (sigK t)) : f = 0 := by
  have sy : ∀ {s t : TK}, (∀ f : IntertwiningMap (sigK s) (sigK t), f = 0) →
      ∀ f : IntertwiningMap (sigK t) (sigK s), f = 0 := fun {s t} h =>
    hom_zero_symm (sigK_ortho s) (sigK_ortho t) h
  cases s <;> cases t <;> first
    | exact absurd rfl h
    | exact odd_zero (sgK_ne (by decide)) f
    | exact sy (s := .vec) (t := .one) vec_one f
    | exact one_adj f
    | exact vec_one f
    | exact vec_adj f
    | exact sy (s := .one) (t := .adj) one_adj f
    | exact sy (s := .vec) (t := .adj) vec_adj f

/-- The four representations are irreducible. -/
theorem sigK_irreducible (t : TK) : (sigK t).IsIrreducible :=
  (sigK_real t).irreducible (sigK_ortho t)

lemma finrank_zero {A C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup C] [Module ℝ C]
    {a : Representation ℝ KF A} {c : Representation ℝ KF C} (h : ∀ f : IntertwiningMap a c, f = 0) :
    Module.finrank ℝ (IntertwiningMap a c) = 0 := by
  have : Subsingleton (IntertwiningMap a c) := ⟨fun f g => (h f).trans (h g).symm⟩
  exact Module.finrank_zero_of_subsingleton

lemma finrank_two (s t : TK) :
    Module.finrank ℝ (IntertwiningMap (sigK s) (sigK t)) = if s = t then 1 else 0 := by
  split_ifs with h
  · subst h; exact (sigK_real s).finrank
  · exact finrank_zero (sigK_hom_zero h)

/-! ### The products of two of the representations `1, 9, 16` -/

/-- The multiplicities `dim Hom_K(a ⊗ b, c)` for `a, b ∈ {1, 9, 16}`. -/
def n3 : TK → TK → TK → ℕ
  | .one, t, u => if t = u then 1 else 0
  | .vec, .one, .vec => 1
  | .vec, .vec, .one => 1
  | .vec, .vec, .adj => 1
  | .vec, .spin, .spin => 1
  | .spin, .one, .spin => 1
  | .spin, .vec, .spin => 1
  | .spin, .spin, .one => 1
  | .spin, .spin, .vec => 1
  | .spin, .spin, .adj => 1
  | _, _, _ => 0

/-- The dimension of the space of the equivariant maps `s ⊗ t → u`. -/
noncomputable abbrev h3 (s t u : TK) : ℕ :=
  Module.finrank ℝ (IntertwiningMap ((sigK s).tprod (sigK t)) (sigK u))

lemma h3_swap (s t u : TK) : h3 s t u = h3 t s u := finrank_swap
lemma h3_one (t u : TK) : h3 .one t u = if t = u then 1 else 0 :=
  (finrank_one_left (b := sigK t) (c := sigK u)).trans (finrank_two t u)
lemma h3_cycle (s t u : TK) : h3 s t u = h3 t u s := by
  rw [h3, finrank_curry (sigK_ortho t),
    finrank_symm (sigK_ortho s) ((sigK_ortho t).tprod (sigK_ortho u))]
lemma h3_odd {s t u : TK} (h : (isOdd s ^^ isOdd t) ≠ isOdd u) : h3 s t u = 0 :=
  finrank_zero (odd_zero' (sgK_mul_ne h))

lemma h3_vec_vec_vec : h3 .vec .vec .vec = 0 :=
  finrank_zero (a := tau9.tprod tau9) (c := tau9) vec_vec_vec
lemma h3_same (t : TK) : h3 t t .one = 1 := by rw [h3_cycle, h3_swap, h3_one, ite_eq_left rfl]
lemma h3_one' (t u : TK) : h3 t .one u = if t = u then 1 else 0 := by rw [h3_swap, h3_one]
lemma h3_vec_vec_adj : h3 .vec .vec .adj = 1 := finrank_vec_vec_adj
lemma h3_spin_spin_vec : h3 .spin .spin .vec = 1 := finrank_spin_spin_vec
lemma h3_spin_spin_adj : h3 .spin .spin .adj = 1 := finrank_spin_spin_adj
lemma h3_vec_spin_spin : h3 .vec .spin .spin = 1 := by rw [h3_cycle, h3_spin_spin_vec]
lemma h3_spin_vec_spin : h3 .spin .vec .spin = 1 := by rw [h3_swap, h3_vec_spin_spin]

lemma h3_eq : ∀ s t u : TK, s ≠ .adj → t ≠ .adj → h3 s t u = n3 s t u
  | .one, t, u, _, _ => h3_one t u
  | .adj, _, _, hs, _ => absurd rfl hs
  | .vec, .adj, _, _, ht => absurd rfl ht
  | .spin, .adj, _, _, ht => absurd rfl ht
  | .vec, .one, .one, _, _ => h3_one' .vec .one
  | .vec, .one, .vec, _, _ => h3_one' .vec .vec
  | .vec, .one, .spin, _, _ => h3_one' .vec .spin
  | .vec, .one, .adj, _, _ => h3_one' .vec .adj
  | .vec, .vec, .one, _, _ => h3_same .vec
  | .vec, .vec, .vec, _, _ => h3_vec_vec_vec
  | .vec, .vec, .spin, _, _ => h3_odd (by decide)
  | .vec, .vec, .adj, _, _ => h3_vec_vec_adj
  | .vec, .spin, .one, _, _ => h3_odd (by decide)
  | .vec, .spin, .vec, _, _ => h3_odd (by decide)
  | .vec, .spin, .spin, _, _ => h3_vec_spin_spin
  | .vec, .spin, .adj, _, _ => h3_odd (by decide)
  | .spin, .one, .one, _, _ => h3_one' .spin .one
  | .spin, .one, .vec, _, _ => h3_one' .spin .vec
  | .spin, .one, .spin, _, _ => h3_one' .spin .spin
  | .spin, .one, .adj, _, _ => h3_one' .spin .adj
  | .spin, .vec, .one, _, _ => h3_odd (by decide)
  | .spin, .vec, .vec, _, _ => h3_odd (by decide)
  | .spin, .vec, .spin, _, _ => h3_spin_vec_spin
  | .spin, .vec, .adj, _, _ => h3_odd (by decide)
  | .spin, .spin, .one, _, _ => h3_same .spin
  | .spin, .spin, .vec, _, _ => h3_spin_spin_vec
  | .spin, .spin, .spin, _, _ => h3_odd (by decide)
  | .spin, .spin, .adj, _, _ => h3_spin_spin_adj

/-- **Proposition 4.6**, the products: `9 ⊗ 9` contains `1, 36`, `9 ⊗ 16` contains `16`, and
`16 ⊗ 16` contains `1, 9, 36`, each once, and none of the others of `1, 9, 16, 36`. -/
theorem finrank_triple {s t : TK} (hs : s ≠ .adj) (ht : t ≠ .adj) (u : TK) :
    Module.finrank ℝ (IntertwiningMap ((sigK s).tprod (sigK t)) (sigK u)) = n3 s t u :=
  h3_eq s t u hs ht

end AlbertPairChannels
