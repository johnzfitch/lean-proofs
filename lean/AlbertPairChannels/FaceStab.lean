/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", Section
4.4: the operators on the half-space `J_{1/2}(p)` of a primitive idempotent `p` that commute or
anticommute with the products by the traceless elements of `J₀(p)`. The first are the multiples of
the identity (`commutant`), the second vanish (`anticommutant`). The proofs are computations with
octonions at `p = E₃₃`: the entries of such an operator are multiplications by one octonion `u`, and
the relations say that `u` is real or that it vanishes. Theorem 4.13 and Proposition 4.14 use this.
-/
import AlbertPairChannels.Face
import RotationSeparation.TorusConjugate

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Oct
open scoped RealInnerProductSpace

variable {p x y z u v w : J}

/-! ### Operators that commute with the Clifford operators -/

/-- No octonion `y ≠ 0` associates in this way with all `a`, `b`. -/
lemma oct_eq_zero {y : Oct} (h : ∀ a b : Oct, (y * b) * a = y * (a * b)) : y = 0 := by
  have k1 := congrArg Oct.fst (h (Oct.mk ⟨0, 1, 0, 0⟩ 0) (Oct.mk ⟨0, 0, 1, 0⟩ 0))
  have k4 := congrArg Oct.fst (h (Oct.mk ⟨0, 0, 1, 0⟩ 0) (Oct.mk 0 1))
  have k5 := congrArg Oct.fst (h (Oct.mk ⟨0, 1, 0, 0⟩ 0) (Oct.mk 0 1))
  have k6 := congrArg Oct.fst (h (Oct.mk ⟨0, 1, 0, 0⟩ 0) (Oct.mk 0 ⟨0, 0, 1, 0⟩))
  simp only [fst_mul, snd_mul, fst_mk, snd_mk, QuaternionAlgebra.ext_iff] at k1 k4 k5 k6
  simp at k1 k4 k5 k6
  refine Oct.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
    simp <;> linarith [k1.1, k1.2.1, k1.2.2.1, k1.2.2.2, k4.1, k4.2, k5.1, k6.1, k6.2]

lemma smul_star (r : ℝ) (o : Oct) : star (r • o) = r • star o := oct_star_smul r o

lemma blk_mem_W0 (a : ℝ) (o : Oct) : blk a (-a) o ∈ W0 (E 2) :=
  ⟨blk_mem _ _ _, mem_V.2 (by rw [tr_blk]; ring)⟩

lemma hlf_inj {a b c d : Oct} (h : hlf a b = hlf c d) : a = c ∧ b = d :=
  ⟨congrArg (fun x => x.en 0) h, congrArg (fun x => x.en 1) h⟩

lemma hlf_split (x y : Oct) : hlf x y = hlf x 0 + hlf 0 y := by
  refine J.ext (fun k => ?_) fun k => ?_
  · simp [hlf]
  · fin_cases k <;> simp [hlf]

lemma blk_hlf_left (o x : Oct) : blk 0 (-0) o * hlf x 0 = (1 / 2 : ℝ) • hlf 0 (star (o * x)) := by
  rw [blk_mul_hlf, smul_hlf]; simp

lemma blk_hlf_right (o x : Oct) : blk 0 (-0) o * hlf 0 x = (1 / 2 : ℝ) • hlf (star (x * o)) 0 := by
  rw [blk_mul_hlf, smul_hlf]; simp

lemma blk_one_left (x : Oct) : blk 1 (-1) 0 * hlf x 0 = (-(1 / 2) : ℝ) • hlf x 0 := by
  rw [blk_mul_hlf, smul_hlf]; simp

lemma blk_one_right (x : Oct) : blk 1 (-1) 0 * hlf 0 x = (1 / 2 : ℝ) • hlf 0 x := by
  rw [blk_mul_hlf, smul_hlf]; simp

/-- The base point `E₃₃` of `commutant`. -/
lemma commutant_E {S : J →ₗ[ℝ] J} (hS : ∀ z ∈ Jh (E 2), S z ∈ Jh (E 2))
    (h : ∀ w ∈ W0 (E 2), ∀ z ∈ Jh (E 2), S (w * z) = w * S z) :
    ∃ r : ℝ, ∀ z ∈ Jh (E 2), S z = r • z := by
  have h0 : ∀ x, ∃ a, S (hlf x 0) = hlf a 0 := fun x => by
    obtain ⟨a, b, e⟩ := exists_hlf (hS _ (hlf_mem x 0))
    have h1 := h _ (blk_mem_W0 1 0) _ (hlf_mem x 0)
    rw [blk_one_left, map_smul, e, blk_mul_hlf, smul_hlf] at h1
    have h3 := (hlf_inj h1).2
    simp only [zero_mul, star_zero, add_zero, one_smul] at h3
    have h4 : b = 0 := by
      have h5 : b = (1 / 2 : ℝ) • b - (-(1 / 2) : ℝ) • b := by module
      rw [h5, h3, sub_self]
    exact ⟨a, by rw [e, h4]⟩
  have h0' : ∀ y, ∃ b, S (hlf 0 y) = hlf 0 b := fun y => by
    obtain ⟨a, b, e⟩ := exists_hlf (hS _ (hlf_mem 0 y))
    have h1 := h _ (blk_mem_W0 1 0) _ (hlf_mem 0 y)
    rw [blk_one_right, map_smul, e, blk_mul_hlf, smul_hlf] at h1
    have h3 := (hlf_inj h1).1
    simp only [mul_zero, star_zero, add_zero] at h3
    have h4 : a = 0 := by
      have h5 : a = (1 / 2 : ℝ) • a - (1 / 2 : ℝ) • (-1 : ℝ) • a := by module
      rw [h5, h3, sub_self]
    exact ⟨b, by rw [e, h4]⟩
  choose A hA using h0
  choose F hF using h0'
  have e1 : ∀ o x, F (star (o * x)) = star (o * A x) := fun o x => by
    have h1 := h _ (blk_mem_W0 0 o) _ (hlf_mem x 0)
    rw [blk_hlf_left, map_smul, hA, blk_hlf_left, hF] at h1
    exact (hlf_inj (smul_right_injective J (by norm_num : (1 / 2 : ℝ) ≠ 0) h1)).2
  have e2 : ∀ o y, A (star (y * o)) = star (F y * o) := fun o y => by
    have h1 := h _ (blk_mem_W0 0 o) _ (hlf_mem 0 y)
    rw [blk_hlf_right, map_smul, hF, blk_hlf_right, hA] at h1
    exact (hlf_inj (smul_right_injective J (by norm_num : (1 / 2 : ℝ) ≠ 0) h1)).1
  have f1 : ∀ t, F t = star (star t * A 1) := fun t => by
    have := e1 (star t) 1
    rwa [mul_one_oct, star_star] at this
  have f2 : ∀ t, A t = t * A 1 := fun t => by
    have := e2 1 (star t)
    rwa [mul_one_oct, star_star, mul_one_oct, f1, star_star, star_star] at this
  have hu : A 1 = ofR (A 1).re := real_of_assoc fun x y => by
    have h1 := congrArg star (e1 x y)
    rw [f1, star_star, star_star, star_star, f2 y] at h1
    exact h1.symm
  refine ⟨(A 1).re, fun z hz => ?_⟩
  obtain ⟨x, y, rfl⟩ := exists_hlf hz
  have h2 : ∀ t : Oct, t * A 1 = (A 1).re • t := fun t => by
    conv_lhs => rw [hu, mul_ofR]
  rw [hlf_split, map_add, hA, hF, f1, f2, h2, h2, smul_star, star_star, smul_add, smul_hlf,
    smul_hlf, smul_zero]

/-- The base point `E₃₃` of `anticommutant`. -/
lemma anticommutant_E {S : J →ₗ[ℝ] J} (hS : ∀ z ∈ Jh (E 2), S z ∈ Jh (E 2))
    (h : ∀ w ∈ W0 (E 2), ∀ z ∈ Jh (E 2), S (w * z) = -(w * S z)) :
    ∀ z ∈ Jh (E 2), S z = 0 := by
  have hn : ∀ a b, -hlf a b = hlf (-a) (-b) := fun a b => by
    rw [← neg_one_smul ℝ, smul_hlf, neg_one_smul, neg_one_smul]
  have h0 : ∀ x, ∃ b, S (hlf x 0) = hlf 0 b := fun x => by
    obtain ⟨a, b, e⟩ := exists_hlf (hS _ (hlf_mem x 0))
    have h1 := h _ (blk_mem_W0 1 0) _ (hlf_mem x 0)
    rw [blk_one_left, map_smul, e, blk_mul_hlf, smul_hlf, hn] at h1
    have h3 := (hlf_inj h1).1
    simp only [mul_zero, star_zero, add_zero] at h3
    have h4 : a = 0 := by
      have h5 : a = -((1 / 2 : ℝ) • (-1 : ℝ) • a) - (-(1 / 2) : ℝ) • a := by module
      rw [h5, h3, sub_self]
    exact ⟨b, by rw [e, h4]⟩
  have h0' : ∀ y, ∃ a, S (hlf 0 y) = hlf a 0 := fun y => by
    obtain ⟨a, b, e⟩ := exists_hlf (hS _ (hlf_mem 0 y))
    have h1 := h _ (blk_mem_W0 1 0) _ (hlf_mem 0 y)
    rw [blk_one_right, map_smul, e, blk_mul_hlf, smul_hlf, hn] at h1
    have h3 := (hlf_inj h1).2
    simp only [zero_mul, star_zero, add_zero, one_smul] at h3
    have h4 : b = 0 := by
      have h5 : b = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • b := by module
      rw [h5]
      nth_rw 1 [h3]
      exact neg_add_cancel _
    exact ⟨a, by rw [e, h4]⟩
  choose C hC using h0
  choose B hB using h0'
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have e1 : ∀ o x, B (star (o * x)) = -star (C x * o) := fun o x => by
    have h1 := h _ (blk_mem_W0 0 o) _ (hlf_mem x 0)
    rw [blk_hlf_left, map_smul, hC, blk_hlf_right, hB, ← smul_neg, hn] at h1
    exact (hlf_inj (smul_right_injective J h2 h1)).1
  have e2 : ∀ o y, C (star (y * o)) = -star (o * B y) := fun o y => by
    have h1 := h _ (blk_mem_W0 0 o) _ (hlf_mem 0 y)
    rw [blk_hlf_right, map_smul, hB, blk_hlf_left, hC, ← smul_neg, hn] at h1
    exact (hlf_inj (smul_right_injective J h2 h1)).2
  have f1 : ∀ t, B t = -star (C 1 * star t) := fun t => by
    have := e1 (star t) 1
    rwa [mul_one_oct, star_star] at this
  have f2 : ∀ t, C t = C 1 * t := fun t => by
    have := e2 1 (star t)
    rwa [mul_one_oct, star_star, one_mul_oct, f1, star_star, star_neg, star_star, neg_neg] at this
  have h3 : C 1 = 0 := oct_eq_zero fun a b => by
    have h1 := e1 a b
    rw [f1, star_star, neg_inj, f2 b] at h1
    exact (star_injective h1).symm
  intro z hz
  obtain ⟨x, y, rfl⟩ := exists_hlf hz
  rw [hlf_split, map_add, hC, hB, f1, f2, h3, zero_mul, zero_mul, star_zero, neg_zero]
  have h4 : hlf 0 0 = 0 := by simpa using (smul_hlf 0 0 0).symm
  rw [h4, add_zero]

/-- The operator `g S g⁻¹`. -/
noncomputable def cnj (g : F4) (S : J →ₗ[ℝ] J) : J →ₗ[ℝ] J :=
  g.1.toLinearMap ∘ₗ S ∘ₗ (g⁻¹).1.toLinearMap

lemma cnj_apply (g : F4) (S : J →ₗ[ℝ] J) (x : J) : cnj g S (g x) = g (S x) := by
  change g (S (g⁻¹ (g x))) = _
  rw [F4.inv_apply]

lemma forall_map {q : J} {g : F4} (hg : g p = q) {Q : J → Prop} :
    ((∀ z ∈ Jh q, Q z) ↔ ∀ z ∈ Jh p, Q (g z)) ∧ ((∀ z ∈ W0 q, Q z) ↔ ∀ z ∈ W0 p, Q (g z)) ∧
      ((∀ z ∈ J0 q, Q z) ↔ ∀ z ∈ J0 p, Q (g z)) := by
  rw [← hg]
  refine ⟨⟨fun h z hz => h _ ((mem_Jh_map g).2 hz), fun h z hz => ?_⟩,
    ⟨fun h z hz => h _ ((mem_W0_map g).2 hz), fun h z hz => ?_⟩,
    ⟨fun h z hz => h _ ((mem_J0_map g).2 hz), fun h z hz => ?_⟩⟩
  · rw [← F4.apply_inv g z] at hz ⊢; exact h _ ((mem_Jh_map g).1 hz)
  · rw [← F4.apply_inv g z] at hz ⊢; exact h _ ((mem_W0_map g).1 hz)
  · rw [← F4.apply_inv g z] at hz ⊢; exact h _ ((mem_J0_map g).1 hz)

/-- A linear map of the half-space `J_{1/2}(p)` that commutes with the products by the traceless
elements of `J₀(p)` is a multiple of the identity. -/
theorem commutant (hp : IsPrimitive p) {S : J →ₗ[ℝ] J} (hS : ∀ z ∈ Jh p, S z ∈ Jh p)
    (h : ∀ w ∈ W0 p, ∀ z ∈ Jh p, S (w * z) = w * S z) : ∃ r : ℝ, ∀ z ∈ Jh p, S z = r • z := by
  obtain ⟨hp1, hp2⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E hp1 hp2 2
  obtain ⟨r, hr⟩ := commutant_E (S := cnj g S)
    ((forall_map hg).1.2 fun z hz => by rw [cnj_apply, ← hg, mem_Jh_map]; exact hS z hz)
    ((forall_map hg).2.1.2 fun w hw => (forall_map hg).1.2 fun z hz => by
      rw [← F4.map_mul, cnj_apply, cnj_apply, h w hw z hz, F4.map_mul])
  exact ⟨r, fun z hz => F4.injective g (by
    rw [← cnj_apply, hr _ (by rw [← hg, mem_Jh_map]; exact hz), F4.map_smul])⟩

/-- A linear map of the half-space `J_{1/2}(p)` that anticommutes with the products by the traceless
elements of `J₀(p)` is zero. -/
theorem anticommutant (hp : IsPrimitive p) {S : J →ₗ[ℝ] J} (hS : ∀ z ∈ Jh p, S z ∈ Jh p)
    (h : ∀ w ∈ W0 p, ∀ z ∈ Jh p, S (w * z) = -(w * S z)) : ∀ z ∈ Jh p, S z = 0 := by
  obtain ⟨hp1, hp2⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E hp1 hp2 2
  have h1 := anticommutant_E (S := cnj g S)
    ((forall_map hg).1.2 fun z hz => by rw [cnj_apply, ← hg, mem_Jh_map]; exact hS z hz)
    ((forall_map hg).2.1.2 fun w hw => (forall_map hg).1.2 fun z hz => by
      rw [← F4.map_mul, cnj_apply, cnj_apply, h w hw z hz, F4.map_neg, F4.map_mul])
  exact fun z hz => F4.injective g (by
    rw [← cnj_apply, h1 _ (by rw [← hg, mem_Jh_map]; exact hz), F4.map_zero])

/-! ### Irreducibility -/

/-- The base point `E₃₃` of `half_irreducible`. -/
lemma half_irreducible_E {U : Submodule ℝ J} (hU : U ≤ Jh (E 2))
    (h : ∀ u ∈ W0 (E 2), ∀ v ∈ W0 (E 2), ∀ z ∈ U, u * (v * z) ∈ U) : U = ⊥ ∨ U = Jh (E 2) := by
  have h4 : ∀ {z : J}, (1 / 4 : ℝ) • z ∈ U → z ∈ U := fun {z} hz => by
    have := U.smul_mem 4 hz
    rwa [smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul] at this
  have h4' : ∀ {z : J}, (-(1 / 4) : ℝ) • z ∈ U → z ∈ U := fun {z} hz => by
    have := U.smul_mem (-4) hz
    rwa [smul_smul, show (-4 : ℝ) * -(1 / 4) = 1 by norm_num, one_smul] at this
  -- `U` is closed under `(x, y) ↦ (b x, y b)`
  have h1 : ∀ b x y, hlf x y ∈ U → hlf (b * x) (y * b) ∈ U := fun b x y hz => by
    have h2 := h _ (blk_mem_W0 0 1) _ (blk_mem_W0 0 b) _ hz
    rw [blk_mul_hlf, blk_mul_hlf] at h2
    refine h4 ?_
    rw [smul_hlf]
    convert h2 using 2
    · simp only [neg_zero, zero_smul, zero_add, mul_one_oct, smul_star, star_star]
      module
    · simp only [neg_zero, zero_smul, zero_add, one_mul_oct, smul_star, star_star]
      module
  have hn : ∀ {x : Oct}, x ≠ 0 → Oct.normSq x ≠ 0 := fun hx h0 => hx (normSq_eq_zero' h0)
  have hd : ∀ {x : Oct} (t : Oct), x ≠ 0 → ((Oct.normSq x)⁻¹ • (t * star x)) * x = t :=
    fun {x} t hx => by
      have h2 := mul_star_cancel (star x) t
      rw [star_star, normSq_star] at h2
      rw [smul_mul_oct, h2, smul_smul, inv_mul_cancel₀ (hn hx), one_smul]
  have hd' : ∀ {x : Oct} (t : Oct), x ≠ 0 → x * ((Oct.normSq x)⁻¹ • (star x * t)) = t :=
    fun {x} t hx => by
      have h2 := star_mul_cancel (star x) t
      rw [star_star, normSq_star] at h2
      rw [mul_smul_oct, h2, smul_smul, inv_mul_cancel₀ (hn hx), one_smul]
  have htop : (∀ t, hlf t 0 ∈ U) → (∀ t, hlf 0 t ∈ U) → U = Jh (E 2) := fun k1 k2 =>
    le_antisymm hU fun z hz => by
      obtain ⟨x, y, rfl⟩ := exists_hlf hz
      rw [hlf_split]; exact U.add_mem (k1 x) (k2 y)
  have c1 : ∀ x, x ≠ 0 → hlf x 0 ∈ U → U = Jh (E 2) := fun x hx hz => by
    have k1 : ∀ t, hlf t 0 ∈ U := fun t => by
      have := h1 ((Oct.normSq x)⁻¹ • (t * star x)) _ _ hz
      rwa [hd t hx, zero_mul] at this
    refine htop k1 fun t => ?_
    have h2 := h _ (blk_mem_W0 1 0) _ (blk_mem_W0 0 (star t)) _ (k1 1)
    rw [blk_hlf_left, mul_smul_comm, blk_one_right, smul_smul, mul_one_oct, star_star] at h2
    refine h4 ?_
    convert h2 using 2; norm_num
  have c2 : ∀ y, y ≠ 0 → hlf 0 y ∈ U → U = Jh (E 2) := fun y hy hz => by
    have k1 : ∀ t, hlf 0 t ∈ U := fun t => by
      have := h1 ((Oct.normSq y)⁻¹ • (star y * t)) _ _ hz
      rwa [hd' t hy, mul_zero] at this
    refine htop (fun t => ?_) k1
    have h2 := h _ (blk_mem_W0 1 0) _ (blk_mem_W0 0 (star t)) _ (k1 1)
    rw [blk_hlf_right, mul_smul_comm, blk_one_left, smul_smul, one_mul_oct, star_star] at h2
    refine h4' ?_
    convert h2 using 2; norm_num
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  refine Or.inr ?_
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hU0
  obtain ⟨x, y, rfl⟩ := exists_hlf (hU hz)
  by_cases hx : x = 0
  · rw [hx] at hz hz0
    refine c2 y (fun hy => hz0 ?_) hz
    rw [hy]; simpa using (smul_hlf 0 0 0).symm
  by_cases hy : y = 0
  · rw [hy] at hz
    exact c1 x hx hz
  -- the case `x = 1`
  set y' := y * ((Oct.normSq x)⁻¹ • (1 * star x)) with hy'
  have k1 : hlf 1 y' ∈ U := by
    have := h1 ((Oct.normSq x)⁻¹ • (1 * star x)) _ _ hz
    rwa [hd 1 hx] at this
  have k2 : y' ≠ 0 := fun h0 => hy <| by
    have h2 := mul_star_cancel (star x) y
    rw [star_star, normSq_star] at h2
    rw [hy', mul_smul_oct, one_mul_oct] at h0
    have h3 : (y * star x) = 0 := (smul_eq_zero.1 h0).resolve_left (inv_ne_zero (hn hx))
    rw [h3, zero_mul] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left (hn hx)
  by_contra hne
  refine k2 (oct_eq_zero fun a b => ?_)
  by_contra h5
  refine hne (c2 _ (sub_ne_zero.2 h5) ?_)
  have h6 := U.sub_mem (h1 a _ _ (h1 b _ _ k1)) (h1 (a * b) _ _ k1)
  rw [mul_one_oct, mul_one_oct] at h6
  convert h6 using 1
  refine J.ext (fun k => ?_) fun k => ?_
  · simp [hlf]
  · fin_cases k <;> simp [hlf]

/-- The half-space `J_{1/2}(p)` has no proper subspace that is preserved by all the products
`L_u L_v`, `u, v` traceless elements of `J₀(p)`. -/
theorem half_irreducible (hp : IsPrimitive p) {U : Submodule ℝ J} (hU : U ≤ Jh p)
    (h : ∀ u ∈ W0 p, ∀ v ∈ W0 p, ∀ z ∈ U, u * (v * z) ∈ U) : U = ⊥ ∨ U = Jh p := by
  obtain ⟨hp1, hp2⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E hp1 hp2 2
  have hm : ∀ {A : Submodule ℝ J} {x : J}, g x ∈ A.map g.1.toLinearMap ↔ x ∈ A := fun {A x} =>
    ⟨fun ⟨y, hy, e⟩ => by rwa [← F4.injective g e], fun hx => ⟨x, hx, rfl⟩⟩
  have hJ : (Jh p).map g.1.toLinearMap = Jh (E 2) := by
    ext y
    rw [← F4.apply_inv g y, hm, ← hg, mem_Jh_map]
  have h1 := half_irreducible_E (U := U.map g.1.toLinearMap)
    (by rw [← hJ]; exact Submodule.map_mono hU)
    ((forall_map hg).2.1.2 fun u hu => (forall_map hg).2.1.2 fun v hv => by
      rintro _ ⟨z, hz, rfl⟩
      change g u * (g v * g z) ∈ _
      rw [← F4.map_mul, ← F4.map_mul, hm]
      exact h u hu v hv z hz)
  rcases h1 with h1 | h1
  · left
    rw [eq_bot_iff]
    intro z hz
    have h2 : g z ∈ U.map g.1.toLinearMap := hm.2 hz
    rw [h1, Submodule.mem_bot] at h2
    exact F4.injective g (h2.trans (F4.map_zero g).symm)
  · right
    refine le_antisymm hU fun z hz => ?_
    have h2 : g z ∈ Jh (E 2) := by rw [← hJ, hm]; exact hz
    rwa [← h1, hm] at h2

/-! ### The decomposition of `J` -/

lemma exists_peirce (hp : IsPrimitive p) (x : J) :
    ∃ (a b : ℝ) (w z : J), w ∈ W0 p ∧ z ∈ Jh p ∧ x = a • p + b • (1 - p) + w + z := by
  obtain ⟨h1, h2, h3, h4⟩ := peirce_spectral hp.1 x
  have h0 : peirce0 p x ∈ J0 p := h4
  have hc := compl_mem hp
  refine ⟨⟪x, p⟫, tr (peirce0 p x) / 2, peirce0 p x - (tr (peirce0 p x) / 2) • (1 - p),
    peirceHalf p x, mem_W0.2 ⟨(J0 p).sub_mem h0 ((J0 p).smul_mem _ hc), ?_⟩, mem_Jh.2 h3, ?_⟩
  · rw [map_sub, map_smul, hp.compl.2, smul_eq_mul]; ring
  · conv_lhs => rw [← h1, peirce1_eq hp]
    abel

/-- Two linear maps agree if they agree at `p`, at `e - p`, on the traceless part of `J₀(p)` and on
the half-space. -/
lemma peirce_ext (hp : IsPrimitive p) {M : Type*} [AddCommGroup M] [Module ℝ M] {S T : J →ₗ[ℝ] M}
    (h1 : S p = T p) (h2 : S (1 - p) = T (1 - p)) (h3 : ∀ w ∈ W0 p, S w = T w)
    (h4 : ∀ z ∈ Jh p, S z = T z) : S = T := LinearMap.ext fun x => by
  obtain ⟨a, b, w, z, hw, hz, rfl⟩ := exists_peirce hp x
  simp only [map_add, map_smul, h1, h2, h3 w hw, h4 z hz]

/-- The product of an element of the half-space with `J₀(p)` is orthogonal to `J₀(p)`. -/
lemma inner_Jh_J0 (hz : z ∈ Jh p) (hx : x ∈ J0 p) : ⟪z, x⟫ = 0 := by
  have h1 : ⟪p * z, x⟫ = ⟪z, p * x⟫ := inner_mul_left p z x
  rw [mem_Jh.1 hz, mem_J0.1 hx, inner_smul_left, inner_zero_right] at h1
  simpa using h1

end AlbertPairChannels
