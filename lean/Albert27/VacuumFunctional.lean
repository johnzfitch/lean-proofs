/-
"Albert 27", Sections 9 and 10: the vacuum functional of a Lie algebra with a cocycle.

Let `L` be a Lie algebra over `K` with a 2-cocycle `ω` and a decomposition `L = L₊ ⊕ L₋` into two
subalgebras on which `ω` vanishes; `P` is the projection onto `L₊`. This file constructs a linear
functional `Λ` on the tensor algebra of `L` with `Λ(1) = 1`, `Λ(y·a) = 0` for `y ∈ L₋`, and
`Λ(a(xy - yx - [x,y] - ω(x,y))b) = 0`. It is the expectation value `⟨0|a|0⟩` of the vacuum. For the
loop algebra of `e₆` it shows that the vacuum of `V^k(e₆)` is not 0, and it gives the invariant
form. The paper quotes both from the literature, where they follow from the theorem of Poincaré,
Birkhoff and Witt, which is not used here.

`Λ` is defined by recursion on the length of the words: `Λ(x·a) = Λ(T_x a)` for `x ∈ L₊`, where
`T_x` is the derivation of the tensor algebra with `T_x(y) = [x,y] + ω(x,y)`.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

namespace Albert27

noncomputable section

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

open TensorAlgebra (ι)

/-! ### Derivations of the tensor algebra -/

/-- The homomorphism `a ↦ a + D(a)ε` for the derivation `D` with `D(y) = δ(y) + c(y)`. -/
def derHom (δ : L →ₗ[K] L) (c : L →ₗ[K] K) :
    TensorAlgebra K L →ₐ[K] TrivSqZeroExt (TensorAlgebra K L) (TensorAlgebra K L) :=
  TensorAlgebra.lift K
    { toFun := fun y => .inl (ι K y) + .inr (ι K (δ y) + algebraMap K _ (c y))
      map_add' := fun y z => by
        ext
        · simp
        · simp [add_add_add_comm]
      map_smul' := fun r y => by
        ext
        · simp
        · simp [Algebra.algebraMap_eq_smul_one, mul_smul] }

/-- The derivation of the tensor algebra with `y ↦ δ(y) + c(y)` for `y ∈ L`. -/
def tder (δ : L →ₗ[K] L) (c : L →ₗ[K] K) : TensorAlgebra K L →ₗ[K] TensorAlgebra K L :=
  (TrivSqZeroExt.sndHom _ _).restrictScalars K ∘ₗ (derHom δ c).toLinearMap

variable (δ : L →ₗ[K] L) (c : L →ₗ[K] K)

lemma tder_ι (y : L) : tder δ c (ι K y) = ι K (δ y) + algebraMap K _ (c y) := by
  simp [tder, derHom]

lemma derHom_fst (a : TensorAlgebra K L) : (derHom δ c a).fst = a := by
  have h : (TrivSqZeroExt.fstHom K _ _).comp (derHom δ c) = AlgHom.id K _ := by
    ext y
    simp [derHom]
  exact DFunLike.congr_fun h a

lemma tder_mul (a b : TensorAlgebra K L) : tder δ c (a * b) = a * tder δ c b + tder δ c a * b := by
  change (derHom δ c (a * b)).snd = a * (derHom δ c b).snd + (derHom δ c a).snd * b
  rw [map_mul, TrivSqZeroExt.snd_mul, derHom_fst, derHom_fst]
  rfl

lemma tder_algebraMap (r : K) : tder δ c (algebraMap K _ r) = 0 := by
  change (derHom δ c (algebraMap K _ r)).snd = 0
  rw [AlgHom.commutes]
  rfl

lemma tder_one : tder δ c 1 = 0 := by
  rw [← map_one (algebraMap K _), tder_algebraMap]

/-- Two derivations that agree on `L` agree. -/
lemma tder_ext {D D' : TensorAlgebra K L →ₗ[K] TensorAlgebra K L}
    (h : ∀ a b, D (a * b) = a * D b + D a * b) (h' : ∀ a b, D' (a * b) = a * D' b + D' a * b)
    (he : ∀ y, D (ι K y) = D' (ι K y)) : D = D' := by
  have h1 : ∀ {D : TensorAlgebra K L →ₗ[K] TensorAlgebra K L},
      (∀ a b, D (a * b) = a * D b + D a * b) → D 1 = 0 := fun {D} h => by
    have := h 1 1
    rw [one_mul, one_mul, mul_one] at this
    exact left_eq_add.1 this
  refine LinearMap.ext fun a => ?_
  induction a using TensorAlgebra.induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1 h, h1 h']
  | ι y => exact he y
  | mul a b ha hb => rw [h, h', ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-! ### The data -/

variable (K L) in
/-- A 2-cocycle `ω` on `L` and a projection `P` of `L` onto a subalgebra `L₊` along a subalgebra
`L₋`, such that `ω` vanishes on `L₊` and on `L₋`. -/
structure Polarization where
  ω : L →ₗ[K] L →ₗ[K] K
  P : L →ₗ[K] L
  skew : ∀ x y, ω x y = -ω y x
  cocycle : ∀ x y z, ω x ⁅y, z⁆ = ω ⁅x, y⁆ z + ω y ⁅x, z⁆
  proj : ∀ x, P (P x) = P x
  pos : ∀ x y, P ⁅P x, P y⁆ = ⁅P x, P y⁆ ∧ ω (P x) (P y) = 0
  neg : ∀ x y, P x = 0 → P y = 0 → P ⁅x, y⁆ = 0 ∧ ω x y = 0

namespace Polarization

variable (S : Polarization K L)

/-- The derivation `T_x` with `T_x(y) = [x,y] + ω(x,y)`. -/
def T : L →ₗ[K] TensorAlgebra K L →ₗ[K] TensorAlgebra K L where
  toFun x := tder (LieModule.toEnd K L L x) (S.ω x)
  map_add' x y := tder_ext (tder_mul _ _) (fun a b => by
      simp only [LinearMap.add_apply, tder_mul, mul_add, add_mul]; abel) fun z => by
    simp only [LinearMap.add_apply, tder_ι, map_add, LieModule.toEnd_apply_apply]
    abel
  map_smul' r x := tder_ext (tder_mul _ _) (fun a b => by
      simp only [LinearMap.smul_apply, RingHom.id_apply, tder_mul, smul_add, mul_smul_comm,
        smul_mul_assoc]) fun z => by
    simp only [LinearMap.smul_apply, RingHom.id_apply, tder_ι, map_smul, smul_eq_mul, mul_smul,
      smul_add, Algebra.algebraMap_eq_smul_one]

lemma T_ι (x y : L) : S.T x (ι K y) = ι K ⁅x, y⁆ + algebraMap K _ (S.ω x y) := tder_ι _ _ y

lemma T_mul (x : L) (a b : TensorAlgebra K L) : S.T x (a * b) = a * S.T x b + S.T x a * b :=
  tder_mul _ _ a b

lemma T_one (x : L) : S.T x 1 = 0 := tder_one _ _

lemma T_algebraMap (x : L) (r : K) : S.T x (algebraMap K _ r) = 0 := tder_algebraMap _ _ r

/-- `[T_x, T_y] = T_{[x,y]}`. -/
lemma T_lie (x y : L) (a : TensorAlgebra K L) :
    S.T x (S.T y a) - S.T y (S.T x a) = S.T ⁅x, y⁆ a := by
  have h := tder_ext (D := S.T x ∘ₗ S.T y - S.T y ∘ₗ S.T x) (D' := S.T ⁅x, y⁆) (fun a b => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, T_mul, map_add, mul_sub, sub_mul]
    abel) (S.T_mul _) fun z => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, T_ι, map_add, T_algebraMap, add_zero]
    rw [leibniz_lie x y z, map_add, S.cocycle x y z, map_add]
    abel
  exact LinearMap.congr_fun h a

/-- The relation `xy - yx - [x,y] - ω(x,y)`. -/
def rel (x y : L) : TensorAlgebra K L :=
  ι K x * ι K y - ι K y * ι K x - ι K ⁅x, y⁆ - algebraMap K _ (S.ω x y)

lemma rel_swap (x y : L) : S.rel x y = -S.rel y x := by
  rw [rel, rel, S.skew x y, ← lie_skew x y, map_neg, map_neg]
  abel

lemma rel_add (x x' y : L) : S.rel (x + x') y = S.rel x y + S.rel x' y := by
  simp only [rel, map_add, add_lie, LinearMap.add_apply, add_mul, mul_add]
  abel

lemma rel_add' (x y y' : L) : S.rel x (y + y') = S.rel x y + S.rel x y' := by
  rw [rel_swap, rel_add, neg_add, ← rel_swap, ← rel_swap]

/-- A derivation of `L` that preserves `ω` maps relations to relations. -/
lemma tder_rel (hδ : ∀ x y, δ ⁅x, y⁆ = ⁅δ x, y⁆ + ⁅x, δ y⁆)
    (hc : ∀ x y, c ⁅x, y⁆ = S.ω (δ x) y + S.ω x (δ y)) (x y : L) :
    tder δ c (S.rel x y) = S.rel (δ x) y + S.rel x (δ y) := by
  simp only [rel, map_sub, tder_mul, tder_ι, tder_algebraMap, hδ, hc, map_add, mul_add, add_mul]
  rw [Algebra.commutes (c x), Algebra.commutes (c y)]
  abel

lemma T_rel (z x y : L) : S.T z (S.rel x y) = S.rel ⁅z, x⁆ y + S.rel x ⁅z, y⁆ :=
  S.tder_rel _ _ (fun x y => leibniz_lie z x y) (fun x y => S.cocycle z x y) x y

/-! ### The recursion -/

/-- The operators `(r, a) ↦ (f(T_{Py} a), y·a)` on `K × T(L)`. -/
def step (f : TensorAlgebra K L →ₗ[K] K) : L →ₗ[K] Module.End K (K × TensorAlgebra K L) where
  toFun y := LinearMap.prod (f ∘ₗ S.T (S.P y) ∘ₗ LinearMap.snd K _ _)
    (LinearMap.mulLeft K (ι K y) ∘ₗ LinearMap.snd K _ _)
  map_add' y z := LinearMap.ext fun p => Prod.ext (by simp) (by simp [add_mul])
  map_smul' r y := LinearMap.ext fun p => Prod.ext (by simp) (by simp)

/-- The functional with `1 ↦ 1` and `y·a ↦ f(T_{Py} a)`. -/
def next (f : TensorAlgebra K L →ₗ[K] K) : TensorAlgebra K L →ₗ[K] K :=
  LinearMap.fst K _ _ ∘ₗ LinearMap.applyₗ ((1 : K), (1 : TensorAlgebra K L)) ∘ₗ
    (TensorAlgebra.lift K (S.step f)).toLinearMap

lemma next_apply (f : TensorAlgebra K L →ₗ[K] K) (a : TensorAlgebra K L) :
    S.next f a = (TensorAlgebra.lift K (S.step f) a (1, 1)).1 := rfl

lemma next_one (f : TensorAlgebra K L →ₗ[K] K) : S.next f 1 = 1 := by
  rw [next_apply, map_one]; rfl

lemma lift_step_snd (f : TensorAlgebra K L →ₗ[K] K) (a : TensorAlgebra K L) :
    ∀ p, (TensorAlgebra.lift K (S.step f) a p).2 = a * p.2 := by
  induction a using TensorAlgebra.induction with
  | algebraMap r =>
    intro p
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Prod.smul_snd, Algebra.smul_def]
  | ι y => intro p; rw [TensorAlgebra.lift_ι_apply]; rfl
  | mul a b ha hb => intro p; rw [map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  | add a b ha hb => intro p; rw [map_add, LinearMap.add_apply, Prod.snd_add, ha, hb, add_mul]

lemma next_mul (f : TensorAlgebra K L →ₗ[K] K) (y : L) (a : TensorAlgebra K L) :
    S.next f (ι K y * a) = f (S.T (S.P y) a) := by
  rw [next_apply, map_mul, Module.End.mul_apply, TensorAlgebra.lift_ι_apply]
  change f (S.T (S.P y) (TensorAlgebra.lift K (S.step f) a (1, 1)).2) = _
  rw [lift_step_snd, mul_one]

/-- The approximations of `Λ`. The `n`-th one is right on words of length at most `n`. -/
def lam : ℕ → TensorAlgebra K L →ₗ[K] K
  | 0 => S.next 0
  | n + 1 => S.next (lam n)

lemma lam_one (n : ℕ) : S.lam n 1 = 1 := by cases n <;> exact S.next_one _

end Polarization

variable (K) in
/-- The linear combinations of words of length at most `n`. -/
inductive Deg : ℕ → TensorAlgebra K L → Prop
  | one (n : ℕ) : Deg n 1
  | add {n : ℕ} {a b : TensorAlgebra K L} : Deg n a → Deg n b → Deg n (a + b)
  | smul {n : ℕ} (r : K) {a : TensorAlgebra K L} : Deg n a → Deg n (r • a)
  | mul {n : ℕ} (y : L) {a : TensorAlgebra K L} : Deg n a → Deg (n + 1) (ι K y * a)

lemma Deg.succ {n : ℕ} {a : TensorAlgebra K L} (h : Deg K n a) : Deg K (n + 1) a := by
  induction h with
  | one n => exact .one _
  | add _ _ h h' => exact h.add h'
  | smul r _ h => exact h.smul r
  | mul y _ h => exact h.mul y

lemma Deg.mono {n m : ℕ} (hn : n ≤ m) {a : TensorAlgebra K L} (h : Deg K n a) : Deg K m a := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.succ

lemma exists_deg (a : TensorAlgebra K L) : ∃ n, Deg K n a := by
  have key : ∀ a : TensorAlgebra K L, ∀ b n, Deg K n b → ∃ m, Deg K m (a * b) := fun a => by
    induction a using TensorAlgebra.induction with
    | algebraMap r => intro b n h; exact ⟨n, by rw [← Algebra.smul_def]; exact h.smul r⟩
    | ι y => intro b n h; exact ⟨n + 1, h.mul y⟩
    | mul a a' ha ha' =>
      intro b n h
      obtain ⟨m, h1⟩ := ha' b n h
      rw [mul_assoc]
      exact ha _ m h1
    | add a a' ha ha' =>
      intro b n h
      obtain ⟨m, h1⟩ := ha b n h
      obtain ⟨m', h1'⟩ := ha' b n h
      rw [add_mul]
      exact ⟨max m m', (h1.mono (le_max_left _ _)).add (h1'.mono (le_max_right _ _))⟩
  obtain ⟨m, h⟩ := key a 1 0 (.one 0)
  exact ⟨m, by rwa [mul_one] at h⟩

/-- A property that is linear and that holds for `y·a` if it holds for all the words of the length
of `a` holds everywhere. -/
lemma deg_induction {Q : TensorAlgebra K L → Prop} (h1 : Q 1) (ha : ∀ a b, Q a → Q b → Q (a + b))
    (hs : ∀ (r : K) a, Q a → Q (r • a))
    (hm : ∀ n, (∀ a, Deg K n a → Q a) → ∀ y a, Deg K n a → Q (ι K y * a)) (a) : Q a := by
  have key : ∀ n, (∀ m < n, ∀ a, Deg K m a → Q a) → ∀ a, Deg K n a → Q a := fun n hn a h => by
    induction h with
    | one n => exact h1
    | add _ _ h h' => exact ha _ _ (h hn) (h' hn)
    | smul r _ h => exact hs r _ (h hn)
    | @mul n y a h _ => exact hm n (hn n (Nat.lt_succ_self n)) y a h
  obtain ⟨n, h⟩ := exists_deg a
  have key' : ∀ n, ∀ a, Deg K n a → Q a := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih => exact key n ih
  exact key' n a h

namespace Polarization

variable (S : Polarization K L)

lemma T_deg (x : L) {n : ℕ} {a : TensorAlgebra K L} (h : Deg K n a) : Deg K n (S.T x a) := by
  induction h with
  | one n => rw [T_one, ← zero_smul K (1 : TensorAlgebra K L)]; exact (Deg.one n).smul 0
  | add _ _ h h' => rw [map_add]; exact h.add h'
  | smul r _ h => rw [map_smul]; exact h.smul r
  | mul y h0 h =>
    rw [T_mul, T_ι, add_mul, ← Algebra.smul_def]
    exact (h.mul y).add ((h0.mul _).add (h0.succ.smul _))

lemma lam_stable (n : ℕ) : ∀ a, Deg K n a → ∀ m, n ≤ m → S.lam m a = S.lam n a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a h
    induction h with
    | one n => intro m _; rw [lam_one, lam_one]
    | add _ _ h h' => intro m hm; rw [map_add, map_add, h ih m hm, h' ih m hm]
    | smul r _ h => intro m hm; rw [map_smul, map_smul, h ih m hm]
    | @mul n y a h _ =>
      intro m hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [lam, lam, next_mul, next_mul]
      exact ih n (Nat.lt_succ_self n) _ (S.T_deg _ h) m (by omega)

open Classical in
/-- The vacuum functional `Λ`. -/
def vev : TensorAlgebra K L →ₗ[K] K :=
  have key : ∀ {a : TensorAlgebra K L} {n : ℕ}, Deg K n a →
      S.lam (Nat.find (exists_deg a)) a = S.lam n a := fun {a n} h =>
    (S.lam_stable _ _ (Nat.find_spec (exists_deg a)) n (Nat.find_min' _ h)).symm
  { toFun := fun a => S.lam (Nat.find (exists_deg a)) a
    map_add' := fun a b => by
      obtain ⟨n, h⟩ := exists_deg a
      obtain ⟨m, h'⟩ := exists_deg b
      have h := h.mono (le_max_left n m)
      have h' := h'.mono (le_max_right n m)
      rw [key h, key h', key (h.add h'), map_add]
    map_smul' := fun r a => by
      obtain ⟨n, h⟩ := exists_deg a
      rw [key h, key (h.smul r), map_smul, RingHom.id_apply] }

lemma vev_eq {a : TensorAlgebra K L} {n : ℕ} (h : Deg K n a) : S.vev a = S.lam n a := by
  classical
  exact (S.lam_stable _ _ (Nat.find_spec (exists_deg a)) n (Nat.find_min' _ h)).symm

lemma vev_one : S.vev 1 = 1 := by rw [S.vev_eq (.one 0), lam_one]

/-- `Λ(y·a) = Λ(T_{Py} a)`. -/
lemma vev_mul (y : L) (a : TensorAlgebra K L) : S.vev (ι K y * a) = S.vev (S.T (S.P y) a) := by
  obtain ⟨n, h⟩ := exists_deg a
  rw [S.vev_eq (h.mul y), S.vev_eq (S.T_deg _ h), lam, next_mul]

/-- `Λ(y·a) = 0` for `y ∈ L₋`. -/
lemma vev_neg {y : L} (hy : S.P y = 0) (a : TensorAlgebra K L) : S.vev (ι K y * a) = 0 := by
  rw [vev_mul, hy, map_zero, LinearMap.zero_apply, map_zero]

lemma vev_rel_left (x y : L) (b : TensorAlgebra K L) : S.vev (S.rel x y * b) = 0 := by
  have hexp : ∀ x y, S.vev (S.rel x y * b) = S.vev (ι K x * (ι K y * b)) -
      S.vev (ι K y * (ι K x * b)) - S.vev (ι K ⁅x, y⁆ * b) - S.ω x y * S.vev b := fun x y => by
    simp only [rel, sub_mul, map_sub, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hpos : ∀ x y, S.vev (ι K (S.P x) * (ι K y * b)) = S.vev (ι K y * S.T (S.P x) b) +
      S.vev (ι K ⁅S.P x, y⁆ * b) + S.ω (S.P x) y * S.vev b := fun x y => by
    rw [vev_mul, S.proj, T_mul, T_ι, add_mul, map_add, map_add, ← Algebra.smul_def, map_smul,
      smul_eq_mul, add_assoc]
  have hpp : ∀ x y, S.vev (S.rel (S.P x) (S.P y) * b) = 0 := fun x y => by
    obtain ⟨h1, h2⟩ := S.pos x y
    have h3 := congrArg S.vev (S.T_lie (S.P x) (S.P y) b)
    have h4 : S.vev (ι K ⁅S.P y, S.P x⁆ * b) = -S.vev (ι K ⁅S.P x, S.P y⁆ * b) := by
      rw [← lie_skew, map_neg, neg_mul, map_neg]
    rw [hexp, hpos, hpos, h4, h2, S.skew, h2, vev_mul, vev_mul S (S.P x), S.proj, S.proj, vev_mul,
      h1, ← h3, map_sub]
    ring
  have hpn : ∀ x y, S.P y = 0 → S.vev (S.rel (S.P x) y * b) = 0 := fun x y hy => by
    rw [hexp, hpos, S.vev_neg hy, S.vev_neg hy]
    ring
  have hnn : ∀ x y, S.P x = 0 → S.P y = 0 → S.vev (S.rel x y * b) = 0 := fun x y hx hy => by
    obtain ⟨h1, h2⟩ := S.neg x y hx hy
    rw [hexp, S.vev_neg hx, S.vev_neg hy, S.vev_neg h1, h2]
    ring
  have hx : S.P (x - S.P x) = 0 := by rw [map_sub, S.proj, sub_self]
  have hy : S.P (y - S.P y) = 0 := by rw [map_sub, S.proj, sub_self]
  have ex : x = S.P x + (x - S.P x) := by abel
  have ey : y = S.P y + (y - S.P y) := by abel
  rw [ex, ey, rel_add, rel_add', rel_add', S.rel_swap (x - S.P x) (S.P y)]
  simp only [add_mul, neg_mul, map_add, map_neg, hpp, hpn _ _ hx, hpn _ _ hy, hnn _ _ hx hy,
    neg_zero, add_zero]

/-- `Λ` vanishes on the two-sided ideal of the relations. -/
theorem vev_rel (a : TensorAlgebra K L) : ∀ x y b, S.vev (a * (S.rel x y * b)) = 0 := by
  induction a using deg_induction with
  | h1 => intro x y b; rw [one_mul, vev_rel_left]
  | ha a a' h h' => intro x y b; rw [add_mul, map_add, h, h', add_zero]
  | hs r a h => intro x y b; rw [smul_mul_assoc, map_smul, h, smul_zero]
  | hm n h z a ha =>
    intro x y b
    rw [mul_assoc, vev_mul, T_mul, T_mul, T_rel, add_mul, mul_add, mul_add, map_add, map_add,
      map_add, h a ha, h a ha, h a ha, h _ (S.T_deg _ ha)]
    simp

/-- Let `U ⊆ L` be a subspace with `[L₊, U] ⊆ U` and `ω(L₊, U) = 0`. Then `Λ(a·u) = 0` for
`u ∈ U`. -/
theorem vev_right {U : Submodule K L} (hU : ∀ x, ∀ u ∈ U, ⁅S.P x, u⁆ ∈ U ∧ S.ω (S.P x) u = 0)
    (a : TensorAlgebra K L) : ∀ u ∈ U, S.vev (a * ι K u) = 0 := by
  induction a using deg_induction with
  | h1 => intro u _; rw [one_mul, ← mul_one (ι K u), vev_mul, T_one, map_zero]
  | ha a a' h h' => intro u hu; rw [add_mul, map_add, h u hu, h' u hu, add_zero]
  | hs r a h => intro u hu; rw [smul_mul_assoc, map_smul, h u hu, smul_zero]
  | hm n h z a ha =>
    intro u hu
    obtain ⟨h1, h2⟩ := hU z u hu
    rw [mul_assoc, vev_mul, T_mul, T_ι, h2, map_zero, add_zero, map_add, h a ha _ h1,
      h _ (S.T_deg _ ha) _ hu, add_zero]

end Polarization

end

end Albert27
