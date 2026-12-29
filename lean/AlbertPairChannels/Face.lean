/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", Section
4.4: Proposition 4.14 (1), (4), (5) and Proposition 4.15, the Peirce one-space `J₁(c)` of a rank-two
idempotent `c`.

With the complementary primitive idempotent `p = e - c` one has `J₁(c) = J₀(p)`. An automorphism
moves `p` to `E₃₃`; there `J₀(p)` consists of the matrices with one block `H₂(𝕆)`. The two facts
that are checked on the entries are the product of `J₀(p)`, which is a spin factor (`J0_mul`), and
the action of `J₀(p)` on the Peirce half-space (`clifford`). The rest uses only these two. The
determinant of the rank-two algebra `J₀(p)` is the quadratic form `σ(x) = ((tr x)² - tr x²) / 2`.
-/
import AlbertPairChannels.Polar
import AlbertPairChannels.Traceless

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### The Peirce spaces -/

/-- The Peirce one-space `J₁(c) = {x | c ∘ x = x}`. -/
noncomputable def J1 (c : J) : Submodule ℝ J := LinearMap.ker (L c - 1)

/-- The Peirce zero-space `J₀(c) = {x | c ∘ x = 0}`. -/
noncomputable def J0 (c : J) : Submodule ℝ J := LinearMap.ker (L c)

/-- The Peirce half-space `J_{1/2}(c) = {x | c ∘ x = x / 2}`. -/
noncomputable def Jh (c : J) : Submodule ℝ J := LinearMap.ker (L c - (1 / 2 : ℝ) • 1)

/-- The elements of `J₀(p)` of trace zero. -/
noncomputable def W0 (p : J) : Submodule ℝ J := J0 p ⊓ V

/-- An idempotent of rank two: an idempotent of trace two. -/
def IsRankTwo (c : J) : Prop := c * c = c ∧ tr c = 2

variable {p c x y z u v : J}

lemma mem_J1 : x ∈ J1 c ↔ c * x = x := by
  rw [J1, LinearMap.mem_ker]; exact sub_eq_zero
lemma mem_J0 : x ∈ J0 c ↔ c * x = 0 := LinearMap.mem_ker
lemma mem_Jh : x ∈ Jh c ↔ c * x = (1 / 2 : ℝ) • x := by
  rw [Jh, LinearMap.mem_ker]; exact sub_eq_zero
lemma mem_W0 : x ∈ W0 p ↔ p * x = 0 ∧ tr x = 0 := by
  rw [W0, Submodule.mem_inf, mem_J0, mem_V]

lemma mem_J0_map (g : F4) : g x ∈ J0 (g p) ↔ x ∈ J0 p := by
  rw [mem_J0, mem_J0, ← F4.map_mul]
  exact ⟨fun h => F4.injective g (h.trans (F4.map_zero g).symm), fun h => by rw [h, F4.map_zero]⟩

lemma mem_Jh_map (g : F4) : g x ∈ Jh (g p) ↔ x ∈ Jh p := by
  rw [mem_Jh, mem_Jh, ← F4.map_mul, ← F4.map_smul]
  exact ⟨fun h => F4.injective g h, fun h => by rw [h]⟩

lemma mem_W0_map (g : F4) : g x ∈ W0 (g p) ↔ x ∈ W0 p := by
  rw [W0, W0, Submodule.mem_inf, Submodule.mem_inf, mem_J0_map, mem_V, mem_V, F4.tr_map]

/-- `c` has rank two exactly if `e - c` is a primitive idempotent. -/
lemma isRankTwo_iff : IsRankTwo c ↔ IsPrimitive (1 - c) := by
  rw [isPrimitive_iff, IsRankTwo, map_sub, tr_one]
  have h : (1 - c) * (1 - c) = 1 - c ↔ c * c = c := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one]
    constructor
    · intro h
      have h1 : c * c - c = (1 - c - (c - c * c)) - (1 - c) := by abel
      rw [← sub_eq_zero, h1, h, sub_self]
    · intro h; rw [h]; abel
  rw [h]
  exact and_congr_right fun _ => ⟨fun h => by rw [h]; norm_num, fun h => by linarith⟩

lemma IsPrimitive.compl (hp : IsPrimitive p) : IsRankTwo (1 - p) := by
  rw [isRankTwo_iff, sub_sub_cancel]; exact hp

/-- `J₁(c) = J₀(e - c)`. -/
lemma J1_eq (c : J) : J1 c = J0 (1 - c) := by
  ext x
  rw [mem_J1, mem_J0, sub_mul, one_mul, sub_eq_zero, eq_comm]

/-- `J₀(c) = ℝ (e - c)` for an idempotent of rank two. -/
theorem J0_rankTwo (hc : IsRankTwo c) : J0 c = Submodule.span ℝ {1 - c} := by
  have hp := isRankTwo_iff.1 hc
  ext x
  rw [mem_J0, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h1 : (1 - c) * x = x := by rw [sub_mul, one_mul, h, sub_zero]
    exact ⟨_, ((peirce1_eq hp x).symm.trans (peirce_of_one hp.1 h1).1)⟩
  · rintro ⟨r, rfl⟩
    rw [mul_smul_comm, mul_sub, mul_one, hc.1, sub_self, smul_zero]

/-! ### The base point -/

lemma mem_J0_E : x ∈ J0 (E 2) ↔ x.dg 2 = 0 ∧ x.en 0 = 0 ∧ x.en 1 = 0 := by
  rw [mem_J0]
  constructor
  · intro h
    have h1 := congrArg (fun y => y.dg 2) h
    have h2 := congrArg (fun y => y.en 0) h
    have h3 := congrArg (fun y => y.en 1) h
    simp only [dg_E_mul, en_E_mul, J.dg_zero, J.en_zero] at h1 h2 h3
    simpa using And.intro h1 (And.intro h2 h3)
  · rintro ⟨h1, h2, h3⟩
    refine J.ext (fun k => ?_) fun k => ?_
    · rw [dg_E_mul, J.dg_zero]
      split_ifs with hk
      · rw [hk, h1]
      · rfl
    · rw [en_E_mul, J.en_zero]
      fin_cases k
      · simpa using h2
      · simpa using h3
      · rfl

lemma mem_Jh_E : x ∈ Jh (E 2) ↔ (∀ k, x.dg k = 0) ∧ x.en 2 = 0 := by
  rw [mem_Jh]
  constructor
  · intro h
    have h1 : ∀ k, (E 2 * x).dg k = ((1 / 2 : ℝ) • x).dg k := fun k => by rw [h]
    have h2 := congrArg (fun y => y.en 2) h
    simp only [dg_E_mul, en_E_mul, J.dg_smul, J.en_smul] at h1 h2
    refine ⟨fun k => ?_, ?_⟩
    · have h3 := h1 k
      split_ifs at h3 with hk <;> linarith
    · simpa using h2.symm
  · rintro ⟨h1, h2⟩
    refine J.ext (fun k => ?_) fun k => ?_
    · rw [dg_E_mul, J.dg_smul, h1]; split_ifs <;> simp
    · rw [en_E_mul, J.en_smul]
      split_ifs with hk
      · rw [hk, h2, smul_zero]
      · rfl

/-- The element of `J₀(E₃₃)` with the diagonal entries `a`, `b` and the entry `o`. -/
noncomputable def blk (a b : ℝ) (o : Oct) : J := J.mk ![a, b, 0] ![0, 0, o]

lemma exists_blk (hx : x ∈ J0 (E 2)) : ∃ a b o, x = blk a b o := by
  obtain ⟨h1, h2, h3⟩ := mem_J0_E.1 hx
  refine ⟨x.dg 0, x.dg 1, x.en 2, J.ext (fun k => ?_) fun k => ?_⟩
  · fin_cases k <;> simp [blk, h1]
  · fin_cases k <;> simp [blk, h2, h3]

lemma blk_mem (a b : ℝ) (o : Oct) : blk a b o ∈ J0 (E 2) := by rw [mem_J0_E]; simp [blk]

lemma tr_blk (a b : ℝ) (o : Oct) : tr (blk a b o) = a + b := by simp [tr_eq, blk]

lemma inner_blk (a b a' b' : ℝ) (o o' : Oct) :
    ⟪blk a b o, blk a' b' o'⟫ = a * a' + b * b' + 2 * inn o o' := by
  rw [inner_coord, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [blk, inn_zero_left]

/-- On `J₀(E₃₃) = H₂(𝕆)` the form `σ` is the determinant `ab - |o|²`. -/
lemma sig_blk (a b : ℝ) (o : Oct) : sig (blk a b o) = a * b - Oct.normSq o := by
  rw [sig, tr_blk, ← inner_eq, inner_blk, inn_self]; ring

/-- The product of `H₂(𝕆)`. -/
lemma blk_mul (a b a' b' : ℝ) (o o' : Oct) : blk a b o * blk a' b' o' =
    blk (a * a' + inn o o') (b * b' + inn o o')
      ((1 / 2 : ℝ) • ((a + b) • o' + (a' + b') • o)) := by
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_mul]
    fin_cases k <;> simp [blk, inn_zero_left]
  · rw [en_mul]
    fin_cases k <;> simp [blk]

/-- The element of `J_{1/2}(E₃₃)` with the entries `o`, `o'`. -/
noncomputable def hlf (o o' : Oct) : J := J.mk 0 ![o, o', 0]

lemma exists_hlf (hx : x ∈ Jh (E 2)) : ∃ o o', x = hlf o o' := by
  obtain ⟨h1, h2⟩ := mem_Jh_E.1 hx
  refine ⟨x.en 0, x.en 1, J.ext (fun k => ?_) fun k => ?_⟩
  · simp [hlf, h1]
  · fin_cases k <;> simp [hlf, h2]

lemma hlf_mem (o o' : Oct) : hlf o o' ∈ Jh (E 2) := by rw [mem_Jh_E]; simp [hlf]

lemma smul_hlf (r : ℝ) (o o' : Oct) : r • hlf o o' = hlf (r • o) (r • o') := by
  refine J.ext (fun k => ?_) fun k => ?_
  · simp [hlf]
  · fin_cases k <;> simp [hlf]

/-- The action of `H₂(𝕆)` on the half-space. -/
lemma blk_mul_hlf (a b : ℝ) (o x y : Oct) : blk a b o * hlf x y =
    hlf ((1 / 2 : ℝ) • (b • x + star (y * o))) ((1 / 2 : ℝ) • (a • y + star (o * x))) := by
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_mul]
    fin_cases k <;> simp [blk, hlf, inn_zero_left, inn_zero_right]
  · rw [en_mul]
    fin_cases k <;> simp [blk, hlf]

lemma compl_E : (1 : J) - E 2 = blk 1 1 0 := by
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [J.dg_sub, J.dg_one, dg_E]; fin_cases k <;> simp [blk]
  · rw [J.en_sub, J.en_one, en_E]; fin_cases k <;> simp [blk]

/-! ### The product of `J₀(p)` and its action on the half-space -/

/-- For a primitive idempotent `p` the algebra `J₀(p)` is a spin factor with the unit `e - p`. -/
theorem J0_mul (hp : IsPrimitive p) (hx : x ∈ J0 p) (hy : y ∈ J0 p) :
    x * y = (tr x / 2) • y + (tr y / 2) • x + ((⟪x, y⟫ - tr x * tr y) / 2) • (1 - p) := by
  obtain ⟨hp1, hp2⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E hp1 hp2 2
  rw [← mem_J0_map g, hg] at hx hy
  refine F4.injective g ?_
  rw [F4.map_mul, F4.map_add, F4.map_add, F4.map_smul, F4.map_smul, F4.map_smul, F4.map_sub,
    F4.map_one, hg, ← F4.tr_map g x, ← F4.tr_map g y, ← F4.inner_map g x y, compl_E]
  obtain ⟨a, b, o, h1⟩ := exists_blk hx
  obtain ⟨a', b', o', h2⟩ := exists_blk hy
  rw [h1, h2, blk_mul, tr_blk, tr_blk, inner_blk]
  refine J.ext (fun k => ?_) fun k => ?_
  · fin_cases k <;> simp [blk] <;> ring
  · fin_cases k <;> simp [blk]; module

/-- The product of two traceless elements of `J₀(p)`. -/
lemma W0_mul (hp : IsPrimitive p) (hu : u ∈ W0 p) (hv : v ∈ W0 p) :
    u * v = (⟪u, v⟫ / 2) • (1 - p) := by
  rw [J0_mul hp hu.1 hv.1, (mem_W0.1 hu).2, (mem_W0.1 hv).2, zero_div, zero_smul, zero_smul,
    zero_add, zero_add, mul_zero, sub_zero]

/-- The product with an element of `J₀(p)` preserves the half-space. -/
lemma J0_mul_Jh (hp : IsPrimitive p) (hu : u ∈ J0 p) (hz : z ∈ Jh p) : u * z ∈ Jh p := by
  obtain ⟨hp1, hp2⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E hp1 hp2 2
  rw [← mem_J0_map g, hg] at hu
  rw [← mem_Jh_map g, hg] at hz
  rw [← mem_Jh_map g, hg, F4.map_mul]
  obtain ⟨a, b, o, h1⟩ := exists_blk hu
  obtain ⟨x, y, h2⟩ := exists_hlf hz
  rw [h1, h2, blk_mul_hlf]
  exact hlf_mem _ _

/-- **The Clifford relation**: for a traceless element `u` of `J₀(p)` the operator `T_u = 2 L_u` on
the half-space `J_{1/2}(p)` has the square `T_u² = ⟨u, u⟩ / 2`. -/
theorem clifford (hp : IsPrimitive p) (hu : u ∈ W0 p) (hz : z ∈ Jh p) :
    u * (u * z) = (⟪u, u⟫ / 8) • z := by
  obtain ⟨hp1, hp2⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E hp1 hp2 2
  rw [← mem_W0_map g, hg] at hu
  rw [← mem_Jh_map g, hg] at hz
  refine F4.injective g ?_
  rw [F4.map_mul, F4.map_mul, F4.map_smul, ← F4.inner_map g u u]
  obtain ⟨a, b, o, h1⟩ := exists_blk hu.1
  obtain ⟨x, y, h2⟩ := exists_hlf hz
  have h4 := (mem_W0.1 hu).2
  rw [h1, tr_blk] at h4
  obtain rfl : b = -a := by linarith
  have hs : ∀ (r : ℝ) (o : Oct), star (r • o) = r • star o := fun r o => oct_star_smul r o
  have h5 := star_star_mul_mul o x
  have h6 := star_mul_star_mul o y
  rw [h1, h2, inner_blk, inn_self, blk_mul_hlf, blk_mul_hlf, smul_hlf]
  congr 1
  · rw [smul_mul_oct, add_mul, smul_mul_oct, hs, star_add, hs, h5]
    module
  · rw [mul_smul_oct, mul_add, mul_smul_oct, hs, star_add, hs, h6]
    module

/-- The polarized Clifford relation. -/
lemma clifford_polar (hp : IsPrimitive p) (hu : u ∈ W0 p) (hv : v ∈ W0 p) (hz : z ∈ Jh p) :
    u * (v * z) + v * (u * z) = (⟪u, v⟫ / 4) • z := by
  have h := clifford hp ((W0 p).add_mem hu hv) hz
  have e : (u + v) * ((u + v) * z) =
      u * (u * z) + v * (v * z) + (u * (v * z) + v * (u * z)) := by
    simp only [add_mul, mul_add]; abel
  rw [e, clifford hp hu hz, clifford hp hv hz, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm u v] at h
  rw [← sub_eq_iff_eq_add'.2 h.symm]
  module

/-! ### Dimensions -/

lemma finrank_transport (g : F4) {A B : Submodule ℝ J} (h : ∀ x, g x ∈ B ↔ x ∈ A) :
    Module.finrank ℝ A = Module.finrank ℝ B := by
  have h1 : B = A.map g.1.toLinearMap := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · intro hy
      exact ⟨g⁻¹ y, (h _).1 (by rw [F4.apply_inv]; exact hy), F4.apply_inv g y⟩
    · rintro ⟨x, hx, rfl⟩; exact (h x).2 hx
  rw [h1]
  exact (LinearEquiv.finrank_map_eq g.1 A).symm

/-- The dimensions of the Peirce spaces of a primitive idempotent. -/
theorem finrank_peirce (hp : IsPrimitive p) : Module.finrank ℝ (J0 p) = 10 ∧
    Module.finrank ℝ (W0 p) = 9 ∧ Module.finrank ℝ (Jh p) = 16 := by
  obtain ⟨hp1, hp2⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E hp1 hp2 2
  rw [finrank_transport g (A := J0 p) (B := J0 (E 2)) fun x => by rw [← hg, mem_J0_map],
    finrank_transport g (A := W0 p) (B := W0 (E 2)) fun x => by rw [← hg, mem_W0_map],
    finrank_transport g (A := Jh p) (B := Jh (E 2)) fun x => by rw [← hg, mem_Jh_map]]
  let f0 : ((ℝ × ℝ) × Oct) ≃ₗ[ℝ] J0 (E 2) :=
    { toFun := fun m => ⟨blk m.1.1 m.1.2 m.2, blk_mem _ _ _⟩
      map_add' := fun m m' => Subtype.ext <| J.ext
        (fun k => by fin_cases k <;> simp [blk]) fun k => by fin_cases k <;> simp [blk]
      map_smul' := fun r m => Subtype.ext <| J.ext
        (fun k => by fin_cases k <;> simp [blk]) fun k => by fin_cases k <;> simp [blk]
      invFun := fun x => ((x.1.dg 0, x.1.dg 1), x.1.en 2)
      left_inv := fun m => by simp [blk]
      right_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
        obtain ⟨a, b, o, rfl⟩ := exists_blk hx
        simp [blk] }
  let fW : (ℝ × Oct) ≃ₗ[ℝ] W0 (E 2) :=
    { toFun := fun m => ⟨blk m.1 (-m.1) m.2, blk_mem _ _ _, mem_V.2 (by rw [tr_blk]; ring)⟩
      map_add' := fun m m' => Subtype.ext <| J.ext
        (fun k => by fin_cases k <;> simp [blk]; ring) fun k => by fin_cases k <;> simp [blk]
      map_smul' := fun r m => Subtype.ext <| J.ext
        (fun k => by fin_cases k <;> simp [blk]) fun k => by fin_cases k <;> simp [blk]
      invFun := fun x => (x.1.dg 0, x.1.en 2)
      left_inv := fun m => by simp [blk]
      right_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
        obtain ⟨a, b, o, rfl⟩ := exists_blk hx.1
        have h4 := (mem_W0.1 hx).2
        rw [tr_blk] at h4
        obtain rfl : b = -a := by linarith
        simp [blk] }
  let fh : (Oct × Oct) ≃ₗ[ℝ] Jh (E 2) :=
    { toFun := fun m => ⟨hlf m.1 m.2, hlf_mem _ _⟩
      map_add' := fun m m' => Subtype.ext <| J.ext
        (fun k => by simp [hlf]) fun k => by fin_cases k <;> simp [hlf]
      map_smul' := fun r m => Subtype.ext <| J.ext
        (fun k => by simp [hlf]) fun k => by fin_cases k <;> simp [hlf]
      invFun := fun x => (x.1.en 0, x.1.en 1)
      left_inv := fun m => by simp [hlf]
      right_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
        obtain ⟨o, o', rfl⟩ := exists_hlf hx
        simp [hlf] }
  rw [← f0.finrank_eq, ← fW.finrank_eq, ← fh.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_Oct]
  norm_num

/-! ### The spectral decomposition in the rank-two algebra -/

lemma compl_mem (hp : IsPrimitive p) : 1 - p ∈ J0 p := by
  rw [mem_J0, mul_sub, mul_one, hp.1, sub_self]

lemma compl_mul (hx : x ∈ J0 p) : (1 - p) * x = x := by
  rw [sub_mul, one_mul, mem_J0.1 hx, sub_zero]

lemma inner_compl (hx : x ∈ J0 p) : ⟪1 - p, x⟫ = tr x := by rw [inner_eq, compl_mul hx]

/-- An orthogonal frame of `J₀(p)`: two orthogonal primitive idempotents with the sum `e - p`. -/
structure IsPair (p : J) (f : Fin 2 → J) : Prop where
  prim : ∀ i, IsPrimitive (f i)
  mem : ∀ i, f i ∈ J0 p
  orth : f 0 * f 1 = 0
  sum : f 0 + f 1 = 1 - p

/-- A pair together with `p` is a Jordan frame of `J`. -/
lemma IsPair.isFrame {f : Fin 2 → J} (h : IsPair p f) (hp : IsPrimitive p) :
    IsFrame ![f 0, f 1, p] := by
  have h0 := mem_J0.1 (h.mem 0)
  have h1 := mem_J0.1 (h.mem 1)
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    exacts [h.prim 0, h.prim 1, hp]
  · fin_cases i <;> fin_cases j <;> simp_all [h.orth, mul_comm (f 1) (f 0), mul_comm _ p]
  · rw [Fin.sum_univ_three]
    change f 0 + f 1 + p = 1
    rw [h.sum, sub_add_cancel]

/-- Every element of `J₀(p)` is a combination `a₀ f₀ + a₁ f₁` of a pair of orthogonal primitive
idempotents. -/
theorem exists_pair (hp : IsPrimitive p) (hx : x ∈ J0 p) :
    ∃ (f : Fin 2 → J) (a : Fin 2 → ℝ), IsPair p f ∧ x = a 0 • f 0 + a 1 • f 1 := by
  have hc := compl_mem hp
  have hcc : (1 - p) * (1 - p) = 1 - p := compl_mul hc
  have ht : tr (1 - p) = 2 := hp.compl.2
  -- a traceless direction of square `e - p`
  obtain ⟨u, b, hu, hu2, hxu⟩ : ∃ (u : J) (b : ℝ), u ∈ W0 p ∧ ⟪u, u⟫ = 2 ∧
      x = (tr x / 2) • (1 - p) + b • u := by
    have hw : x - (tr x / 2) • (1 - p) ∈ W0 p := by
      refine mem_W0.2 ⟨mem_J0.1 ((J0 p).sub_mem hx ((J0 p).smul_mem _ hc)), ?_⟩
      rw [map_sub, map_smul, ht, smul_eq_mul]; ring
    have key : ∀ w ∈ W0 p, w ≠ 0 → ∃ (u : J) (b : ℝ), u ∈ W0 p ∧ ⟪u, u⟫ = 2 ∧ w = b • u := by
      intro w hw h0
      have h1 : 0 < ⟪w, w⟫ := real_inner_self_pos.2 h0
      have h2 : 0 < √(2 / ⟪w, w⟫) := Real.sqrt_pos.2 (by positivity)
      have h3 : √(2 / ⟪w, w⟫) ^ 2 = 2 / ⟪w, w⟫ := Real.sq_sqrt (by positivity)
      refine ⟨√(2 / ⟪w, w⟫) • w, (√(2 / ⟪w, w⟫))⁻¹, (W0 p).smul_mem _ hw, ?_, ?_⟩
      · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← pow_two, h3]
        field_simp
      · rw [smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
    by_cases h0 : x - (tr x / 2) • (1 - p) = 0
    · have h1 : W0 p ≠ ⊥ := fun h => by
        have := (finrank_peirce hp).2.1
        rw [h, finrank_bot] at this
        omega
      obtain ⟨w, hw1, hw2⟩ := (Submodule.ne_bot_iff _).1 h1
      obtain ⟨u, b, h2, h3, -⟩ := key w hw1 hw2
      exact ⟨u, 0, h2, h3, by rw [zero_smul, add_zero]; exact sub_eq_zero.1 h0⟩
    · obtain ⟨u, b, h2, h3, h4⟩ := key _ hw h0
      exact ⟨u, b, h2, h3, by rw [← h4]; abel⟩
  have hu3 : u * u = 1 - p := by rw [W0_mul hp hu hu, hu2]; norm_num
  have hcu : (1 - p) * u = u := compl_mul hu.1
  have huc : u * (1 - p) = u := by rw [mul_comm, hcu]
  have htu := (mem_W0.1 hu).2
  refine ⟨![(1 / 2 : ℝ) • ((1 - p) + u), (1 / 2 : ℝ) • ((1 - p) - u)],
    ![tr x / 2 + b, tr x / 2 - b], ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩, ?_⟩
  · rw [isPrimitive_iff]
    fin_cases i
    · change ((1 / 2 : ℝ) • ((1 - p) + u)) * ((1 / 2 : ℝ) • ((1 - p) + u)) = _ ∧
        tr ((1 / 2 : ℝ) • ((1 - p) + u)) = 1
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hcc, hcu, huc, hu3, map_smul, map_add, ht,
        htu]
      refine ⟨?_, by norm_num⟩
      change _ = (1 / 2 : ℝ) • ((1 - p) + u)
      module
    · change ((1 / 2 : ℝ) • ((1 - p) - u)) * ((1 / 2 : ℝ) • ((1 - p) - u)) = _ ∧
        tr ((1 / 2 : ℝ) • ((1 - p) - u)) = 1
      rw [smul_mul_smul_comm, sub_mul _ u, mul_sub _ _ u, mul_sub u, hcc, hcu, huc, hu3, map_smul,
        map_sub tr (1 - p), ht, htu]
      refine ⟨?_, by norm_num⟩
      change _ = (1 / 2 : ℝ) • ((1 - p) - u)
      module
  · fin_cases i
    · exact (J0 p).smul_mem _ ((J0 p).add_mem hc hu.1)
    · exact (J0 p).smul_mem _ ((J0 p).sub_mem hc hu.1)
  · change ((1 / 2 : ℝ) • ((1 - p) + u)) * ((1 / 2 : ℝ) • ((1 - p) - u)) = 0
    rw [smul_mul_smul_comm, add_mul, mul_sub _ _ u, mul_sub u, hcc, hcu, huc, hu3]
    module
  · change (1 / 2 : ℝ) • ((1 - p) + u) + (1 / 2 : ℝ) • ((1 - p) - u) = 1 - p
    module
  · change x = (tr x / 2 + b) • (1 / 2 : ℝ) • ((1 - p) + u) +
      (tr x / 2 - b) • (1 / 2 : ℝ) • ((1 - p) - u)
    conv_lhs => rw [hxu]
    module

namespace IsPair

variable {f : Fin 2 → J} (h : IsPair p f) (a b : Fin 2 → ℝ)
include h

lemma idem (i : Fin 2) : f i * f i = f i := (h.prim i).1

lemma mul : (a 0 • f 0 + a 1 • f 1) * (b 0 • f 0 + b 1 • f 1) =
    (a 0 * b 0) • f 0 + (a 1 * b 1) • f 1 := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, h.idem, h.idem, h.orth, mul_comm (f 1), h.orth]
  module

lemma mem_comb : a 0 • f 0 + a 1 • f 1 ∈ J0 p :=
  (J0 p).add_mem ((J0 p).smul_mem _ (h.mem 0)) ((J0 p).smul_mem _ (h.mem 1))

lemma tr_comb : tr (a 0 • f 0 + a 1 • f 1) = a 0 + a 1 := by
  rw [map_add, map_smul, map_smul, (isPrimitive_iff.1 (h.prim 0)).2,
    (isPrimitive_iff.1 (h.prim 1)).2, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- The determinant of the rank-two algebra is the product of the two eigenvalues. -/
lemma sig_comb : sig (a 0 • f 0 + a 1 • f 1) = a 0 * a 1 := by
  rw [sig, h.mul, h.tr_comb]
  have := h.tr_comb fun i => a i * a i
  rw [this]; ring

lemma P_comb : P (a 0 • f 0 + a 1 • f 1) (b 0 • f 0 + b 1 • f 1) =
    (a 0 ^ 2 * b 0) • f 0 + (a 1 ^ 2 * b 1) • f 1 := by
  have h1 := h.mul a fun i => a i * b i
  have h2 := h.mul (fun i => a i * a i) b
  rw [P_apply, h.mul, h.mul, h1, h2]
  module

end IsPair

/-! ### Proposition 4.14 (1) and (5) -/

/-- For `x` in `J₀(p)`: the cubic norm is `N(λ p + x) = λ det(x)`, with the determinant `σ` of the
rank-two algebra. -/
theorem nrm_add_smul (hp : IsPrimitive p) (hx : x ∈ J0 p) (l : ℝ) :
    nrm (l • p + x) = l * sig x := by
  obtain ⟨f, a, hf, rfl⟩ := exists_pair hp hx
  obtain ⟨g, hg⟩ := frame_conj (hf.isFrame hp)
  have h0 : g (f 0) = E 0 := hg 0
  have h1 : g (f 1) = E 1 := hg 1
  have h2 : g p = E 2 := hg 2
  rw [hf.sig_comb, ← F4.nrm_map g, F4.map_add, F4.map_add, F4.map_smul, F4.map_smul, F4.map_smul,
    h0, h1, h2]
  have e : l • E 2 + (a 0 • E 0 + a 1 • E 1) = diag ![a 0, a 1, l] := by
    rw [diag_eq_sum, Fin.sum_univ_three]
    change _ = a 0 • E 0 + a 1 • E 1 + l • E 2
    abel
  rw [e, nrm_diag, Fin.prod_univ_three]
  change a 0 * a 1 * l = l * (a 0 * a 1)
  ring

/-- **Proposition 4.14 (1)**: the determinant `N` vanishes on `J₁(c)` for an idempotent `c` of rank
two. -/
theorem face_nrm (hc : IsRankTwo c) (hx : x ∈ J1 c) : nrm x = 0 := by
  have hp := isRankTwo_iff.1 hc
  rw [J1_eq] at hx
  have h := nrm_add_smul hp hx 0
  rwa [zero_smul, zero_add, zero_mul] at h

/-- **Proposition 4.14 (1)**: the face `J₁(c) ∩ closure Ω` lies in the boundary of `Ω`. -/
theorem face_subset_frontier (hc : IsRankTwo c) : (J1 c : Set J) ∩ closure Om ⊆ frontier Om := by
  rintro x ⟨hx, hx2⟩
  rw [isOpen_Om.frontier_eq]
  refine ⟨hx2, fun h => ?_⟩
  have h1 := (mem_Om_iff_coeff.1 h).2.2
  rw [face_nrm hc hx] at h1
  exact lt_irrefl _ h1

/-- The polarization `B` of the determinant of the rank-two algebra `J₀(p)`, with
`B(x, x) = det(x)`. -/
noncomputable def detB (x y : J) : ℝ := (sig (x + y) - sig x - sig y) / 2

lemma detB_eq (x y : J) : detB x y = (tr x * tr y - ⟪x, y⟫) / 2 := by
  rw [detB, sig, sig, sig, map_add, add_mul, mul_add, mul_add, map_add, map_add, map_add,
    mul_comm y x, inner_eq]
  ring

lemma detB_self (x : J) : detB x x = sig x := by rw [detB_eq, sig, inner_eq]; ring

/-- **Proposition 4.14 (5)**: `d_N(P, Q, p) = B(P, Q) / 3` for `P`, `Q` in `J₀(p)`, where `B` is the
polarization of the determinant of `J₀(p) = H₂(𝕆)`. -/
theorem face_polarization (hp : IsPrimitive p) (hx : x ∈ J0 p) (hy : y ∈ J0 p) :
    dN x y p = 1 / 3 * detB x y := by
  have hp2 := (isPrimitive_iff.1 hp).2
  have h1 : ⟪x, p⟫ = 0 := by rw [real_inner_comm, inner_eq, mem_J0.1 hx, map_zero]
  have h2 : ⟪y, p⟫ = 0 := by rw [real_inner_comm, inner_eq, mem_J0.1 hy, map_zero]
  have h3 : y * p = 0 := by rw [mul_comm]; exact hy
  rw [dN, inner_cross_right, cross_eq, h3, hp2, h2, detB_eq]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, h1, inner_one_right]
  rw [inner_zero_right]
  ring

/-! ### Proposition 4.15 -/

/-- The space `B_c = J₁(c) ⊕ ℝ (e - c)`. -/
noncomputable def liftB (c : J) : Submodule ℝ J := J1 c ⊔ Submodule.span ℝ {1 - c}

lemma mem_liftB : x ∈ liftB c ↔ ∃ y ∈ J1 c, ∃ r : ℝ, x = y + r • (1 - c) := by
  rw [liftB, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨y, hy, r, rfl⟩
  · rintro ⟨y, hy, r, rfl⟩
    exact ⟨y, hy, _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩

/-- `J₁(c) ∩ ℝ (e - c) = 0`. -/
lemma disjoint_liftB (hc : IsRankTwo c) : Disjoint (J1 c) (Submodule.span ℝ {1 - c}) := by
  rw [← J0_rankTwo hc, Submodule.disjoint_def]
  intro x h1 h2
  rw [← mem_J1.1 h1, mem_J0.1 h2]

/-- **Proposition 4.15**: for an idempotent `c` of rank two the space `B_c = J₁(c) ⊕ ℝ (e - c)` has
dimension `11`, contains `e` and is closed under the Jordan product, with
`(x + r (e - c)) ∘ (y + s (e - c)) = x ∘ y + r s (e - c)`. -/
theorem liftB_subalgebra (hc : IsRankTwo c) : Module.finrank ℝ (liftB c) = 11 ∧ 1 ∈ liftB c ∧
    (∀ x ∈ J1 c, ∀ y ∈ J1 c, x * y ∈ J1 c) ∧
    (∀ x ∈ J1 c, ∀ y ∈ J1 c, ∀ r s : ℝ,
      (x + r • (1 - c)) * (y + s • (1 - c)) = x * y + (r * s) • (1 - c)) ∧
    ∀ x ∈ liftB c, ∀ y ∈ liftB c, x * y ∈ liftB c := by
  have hp := isRankTwo_iff.1 hc
  have h1 : ∀ x ∈ J1 c, ∀ y ∈ J1 c, x * y ∈ J1 c := by
    intro x hx y hy
    rw [J1_eq] at hx hy ⊢
    rw [J0_mul hp hx hy]
    exact (J0 _).add_mem ((J0 _).add_mem ((J0 _).smul_mem _ hy) ((J0 _).smul_mem _ hx))
      ((J0 _).smul_mem _ (compl_mem hp))
  have h2 : ∀ x ∈ J1 c, ∀ y ∈ J1 c, ∀ r s : ℝ,
      (x + r • (1 - c)) * (y + s • (1 - c)) = x * y + (r * s) • (1 - c) := by
    intro x hx y hy r s
    rw [J1_eq, mem_J0] at hx hy
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, hy, mul_smul_comm, mul_comm x (1 - c), hx,
      smul_mul_smul_comm, hp.1, smul_zero, smul_zero, add_zero, zero_add]
  refine ⟨?_, ?_, h1, h2, ?_⟩
  · have h3 := Submodule.finrank_sup_add_finrank_inf_eq (J1 c) (Submodule.span ℝ {1 - c})
    rw [(disjoint_liftB hc).eq_bot, finrank_bot, J1_eq, (finrank_peirce hp).1,
      finrank_span_singleton (fun h => hp.2.1 h), ← J1_eq] at h3
    exact h3
  · exact mem_liftB.2 ⟨c, mem_J1.2 hc.1, 1, by rw [one_smul, add_sub_cancel]⟩
  · intro x hx y hy
    obtain ⟨x', hx', r, rfl⟩ := mem_liftB.1 hx
    obtain ⟨y', hy', s, rfl⟩ := mem_liftB.1 hy
    exact mem_liftB.2 ⟨_, h1 _ hx' _ hy', r * s, h2 _ hx' _ hy' r s⟩

/-- **Proposition 4.15**: `B_c` has rank three: it contains a Jordan frame of `J`. -/
theorem liftB_frame (hc : IsRankTwo c) : ∃ f : Fin 3 → J, IsFrame f ∧ ∀ i, f i ∈ liftB c := by
  have hp := isRankTwo_iff.1 hc
  obtain ⟨f, a, hf, -⟩ := exists_pair hp (J0 (1 - c)).zero_mem
  have h1 : J0 (1 - c) ≤ liftB c := by rw [← J1_eq]; exact le_sup_left
  refine ⟨_, hf.isFrame hp, fun i => ?_⟩
  fin_cases i
  · exact h1 (hf.mem 0)
  · exact h1 (hf.mem 1)
  · exact mem_liftB.2 ⟨0, (J1 c).zero_mem, 1, by rw [one_smul, zero_add]; rfl⟩

/-- **Proposition 4.15**: `B_c` is the smallest unital Jordan subalgebra that contains `J₁(c)`. (It
suffices that the subspace contains `e` and `J₁(c)`.) -/
theorem liftB_minimal (hc : IsRankTwo c) {A : Submodule ℝ J} (h1 : (1 : J) ∈ A) (h2 : J1 c ≤ A) :
    liftB c ≤ A := by
  refine sup_le h2 ?_
  rw [Submodule.span_singleton_le_iff_mem]
  exact A.sub_mem h1 (h2 (mem_J1.2 hc.1))

/-- `q` is positive in the subalgebra `A`: it lies in `A` and the multiplication by `q` is positive
definite on `A`. For `A = J` this is the cone `Ω`. -/
def PosIn (A : Submodule ℝ J) (q : J) : Prop := q ∈ A ∧ ∀ y ∈ A, y ≠ 0 → 0 < ⟪q * y, y⟫

lemma posIn_top : PosIn ⊤ x ↔ x ∈ Om :=
  ⟨fun h y hy => h.2 y trivial hy, fun h => ⟨trivial, fun y _ hy => h y hy⟩⟩

/-- An element of the rank-two algebra is positive exactly if its two eigenvalues are positive. -/
theorem IsPair.posIn_iff {f : Fin 2 → J} (h : IsPair p f) (hp : IsPrimitive p) (a : Fin 2 → ℝ) :
    PosIn (J0 p) (a 0 • f 0 + a 1 • f 1) ↔ ∀ i, 0 < a i := by
  have hne : ∀ i, f i ≠ 0 := fun i => (h.prim i).2.1
  constructor
  · rintro ⟨-, h2⟩ i
    have h3 := h2 (f i) (h.mem i) (hne i)
    have h4 : (a 0 • f 0 + a 1 • f 1) * f i = a i • f i := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      fin_cases i
      · change a 0 • (f 0 * f 0) + a 1 • (f 1 * f 0) = a 0 • f 0
        rw [h.idem, mul_comm (f 1), h.orth, smul_zero, add_zero]
      · change a 0 • (f 0 * f 1) + a 1 • (f 1 * f 1) = a 1 • f 1
        rw [h.idem, h.orth, smul_zero, zero_add]
    rw [h4, inner_smul_left, inner_eq, h.idem, (isPrimitive_iff.1 (h.prim i)).2, mul_one] at h3
    exact h3
  · intro ha
    refine ⟨h.mem_comb a, fun y hy hy0 => ?_⟩
    have h1 : a 0 • f 0 + a 1 • f 1 + p ∈ Om := by
      obtain ⟨g, hg⟩ := frame_conj (h.isFrame hp)
      have h0 : g (f 0) = E 0 := hg 0
      have h1 : g (f 1) = E 1 := hg 1
      have h2 : g p = E 2 := hg 2
      have e : g (a 0 • f 0 + a 1 • f 1 + p) = diag ![a 0, a 1, 1] := by
        rw [F4.map_add, F4.map_add, F4.map_smul, F4.map_smul, h0, h1, h2, diag_eq_sum,
          Fin.sum_univ_three]
        change _ = a 0 • E 0 + a 1 • E 1 + (1 : ℝ) • E 2
        rw [one_smul]
      rw [← mem_Om_map g, e, diag_mem_Om]
      intro i
      fin_cases i
      exacts [ha 0, ha 1, one_pos]
    have h2 := h1 y hy0
    rwa [add_mul, mem_J0.1 hy, add_zero] at h2

/-- **Proposition 4.15**: if `q` is positive in `J₁(c)`, then `q + ε (e - c)` is positive in `B_c`
for `ε > 0`; it even lies in `Ω`. -/
theorem liftB_positive (hc : IsRankTwo c) {q : J} (hq : PosIn (J1 c) q) {ε : ℝ} (hε : 0 < ε) :
    PosIn (liftB c) (q + ε • (1 - c)) ∧ q + ε • (1 - c) ∈ Om := by
  have hp := isRankTwo_iff.1 hc
  have hq1 := hq.1
  rw [J1_eq] at hq hq1
  obtain ⟨f, a, hf, e⟩ := exists_pair hp hq1
  rw [e, hf.posIn_iff hp] at hq
  have h1 : q + ε • (1 - c) ∈ Om := by
    obtain ⟨g, hg⟩ := frame_conj (hf.isFrame hp)
    have h0 : g (f 0) = E 0 := hg 0
    have h1 : g (f 1) = E 1 := hg 1
    have h2 : g (1 - c) = E 2 := hg 2
    have e' : g (q + ε • (1 - c)) = diag ![a 0, a 1, ε] := by
      rw [e, F4.map_add, F4.map_add, F4.map_smul, F4.map_smul, F4.map_smul, h0, h1, h2,
        diag_eq_sum, Fin.sum_univ_three]
      rfl
    rw [← mem_Om_map g, e', diag_mem_Om]
    intro i
    fin_cases i
    exacts [hq 0, hq 1, hε]
  exact ⟨⟨mem_liftB.2 ⟨q, by rw [J1_eq]; exact hq1, ε, rfl⟩, fun y _ hy => h1 y hy⟩, h1⟩

end AlbertPairChannels
