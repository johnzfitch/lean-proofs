/-
"The Triple Coincidence at c = 26", Section 6 for the Albert algebra `J = H₃(𝕆)`: the dimensions of
the Peirce spaces, the splitting `26 = 16 + 9 + 1` of the traceless part, and the multiplication
rules of a frame.

`J`, its automorphism group `F₄`, its trace form and its frames are those of the library
`AlbertPairChannels`. There every primitive idempotent and every frame is moved to the diagonal one
by an automorphism, and on the diagonal frame the statements are read off from the entries.
-/
import AlbertPairChannels.Traceless
import TripleCoincidence.Peirce

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (Oct)
open Module (finrank)

/-! ### The Peirce spaces of the diagonal idempotents -/

/-- An automorphism maps the Peirce spaces of `p` to those of `g p`. -/
lemma map_mem_peirceSpace (g : F4) {p x : J} {a : ℝ} :
    g x ∈ peirceSpace ℝ (g p) a ↔ x ∈ peirceSpace ℝ p a := by
  rw [mem_peirceSpace, mem_peirceSpace, ← F4.map_mul, ← F4.map_smul]
  exact (F4.injective g).eq_iff

lemma peirceSpace_map (g : F4) (p : J) (a : ℝ) :
    peirceSpace ℝ (g p) a = (peirceSpace ℝ p a).map (g.1 : J →ₗ[ℝ] J) := by
  ext y
  constructor
  · intro hy
    exact ⟨g⁻¹ y, (map_mem_peirceSpace g).1 (by rwa [F4.apply_inv]), F4.apply_inv g y⟩
  · rintro ⟨x, hx, rfl⟩
    exact (map_mem_peirceSpace g).2 hx

lemma mem_peirce_E {i : Fin 3} {a : ℝ} {x : J} : x ∈ peirceSpace ℝ (E i) a ↔
    (∀ k, (if k = i then x.dg k else 0) = a * x.dg k) ∧
      ∀ k, (if k = i then 0 else (1 / 2 : ℝ) • x.en k) = a • x.en k := by
  rw [mem_peirceSpace]
  constructor
  · intro h
    exact ⟨fun k => by rw [← dg_E_mul, h, J.dg_smul], fun k => by rw [← en_E_mul, h, J.en_smul]⟩
  · rintro ⟨h1, h2⟩
    exact J.ext (fun k => by rw [dg_E_mul, h1, J.dg_smul]) fun k => by
      rw [en_E_mul, h2, J.en_smul]

lemma mem_peirce_one {i : Fin 3} {x : J} : x ∈ peirceSpace ℝ (E i) 1 ↔
    (∀ k, k ≠ i → x.dg k = 0) ∧ ∀ k, x.en k = 0 := by
  rw [mem_peirce_E]
  refine and_congr (forall_congr' fun k => ?_) (forall_congr' fun k => ?_)
  · by_cases h : k = i <;> simp [h, eq_comm]
  · by_cases h : k = i
    · simp [h, eq_comm]
    · rw [ite_eq_right h, one_smul, ← sub_eq_zero,
        show (1 / 2 : ℝ) • x.en k - x.en k = (-1 / 2 : ℝ) • x.en k by module, smul_eq_zero]
      norm_num

lemma mem_peirce_half {i : Fin 3} {x : J} : x ∈ peirceSpace ℝ (E i) (2⁻¹) ↔
    (∀ k, x.dg k = 0) ∧ x.en i = 0 := by
  rw [mem_peirce_E]
  refine and_congr (forall_congr' fun k => ?_) ?_
  · by_cases h : k = i
    · rw [ite_eq_left h]; constructor <;> intro h <;> linarith
    · rw [ite_eq_right h]; constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have := h i
      rw [ite_eq_left rfl, eq_comm, smul_eq_zero] at this
      exact this.resolve_left (by norm_num)
    · intro h k
      by_cases hk : k = i
      · rw [ite_eq_left hk, hk, h, smul_zero]
      · rw [ite_eq_right hk, one_div]

lemma mem_peirce_zero {i : Fin 3} {x : J} : x ∈ peirceSpace ℝ (E i) 0 ↔
    x.dg i = 0 ∧ ∀ k, k ≠ i → x.en k = 0 := by
  rw [mem_peirce_E]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1 i, fun k hk => ?_⟩
    have := h2 k
    rw [ite_eq_right hk, zero_smul, smul_eq_zero] at this
    exact this.resolve_left (by norm_num)
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · by_cases h : k = i
      · rw [h, h1]; simp
      · simp [h]
    · by_cases h : k = i
      · simp [h]
      · rw [h2 k h]; simp

/-- Coordinates of `V_{1/2}(E₁)`: two octonions. -/
noncomputable def halfEquiv : peirceSpace ℝ (E 0) (2⁻¹) ≃ₗ[ℝ] Oct × Oct where
  toFun x := (x.1.en 1, x.1.en 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨J.mk 0 ![0, q.1, q.2], mem_peirce_half.2 ⟨fun k => by simp, by simp⟩⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := mem_peirce_half.1 x.2
    refine Subtype.ext (J.ext (fun k => by simp [h1]) fun k => ?_)
    fin_cases k <;> simp [h2]
  right_inv q := by simp

/-- Coordinates of `V₀(E₁)`: two real numbers and one octonion. -/
noncomputable def zeroEquiv : peirceSpace ℝ (E 0) 0 ≃ₗ[ℝ] (ℝ × ℝ) × Oct where
  toFun x := ((x.1.dg 1, x.1.dg 2), x.1.en 0)
  map_add' x y := by simp
  map_smul' r x := by simp
  invFun q := ⟨J.mk ![0, q.1.1, q.1.2] ![q.2, 0, 0], mem_peirce_zero.2 ⟨by simp, fun k hk => by
    fin_cases k <;> simp at hk ⊢⟩⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := mem_peirce_zero.1 x.2
    refine Subtype.ext (J.ext (fun k => ?_) fun k => ?_)
    · fin_cases k <;> simp [h1]
    · fin_cases k
      · simp
      · simpa using (h2 1 (by decide)).symm
      · simpa using (h2 2 (by decide)).symm
  right_inv q := by simp

/-- Coordinates of the traceless part of `V₀(E₁)`: a real number and an octonion. -/
noncomputable def nineEquiv : (peirceSpace ℝ (E 0) 0 ⊓ V : Submodule ℝ J) ≃ₗ[ℝ] ℝ × Oct where
  toFun x := (x.1.dg 1, x.1.en 0)
  map_add' x y := by simp
  map_smul' r x := by simp
  invFun q := ⟨J.mk ![0, q.1, -q.1] ![q.2, 0, 0], mem_peirce_zero.2 ⟨by simp, fun k hk => by
    fin_cases k <;> simp at hk ⊢⟩, by rw [SetLike.mem_coe, mem_V, tr_eq]; simp⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := mem_peirce_zero.1 x.2.1
    have h3 := mem_V.1 x.2.2
    rw [tr_eq, h1] at h3
    refine Subtype.ext (J.ext (fun k => ?_) fun k => ?_)
    · fin_cases k <;> simp [h1]
      linarith
    · fin_cases k
      · simp
      · simpa using (h2 1 (by decide)).symm
      · simpa using (h2 2 (by decide)).symm
  right_inv q := by simp

/-! ### The Peirce decomposition at a primitive idempotent -/

lemma prim_trace {p : J} (hp : IsPrimitive p) : tr p = 1 := (isPrimitive_iff.1 hp).2

/-- An idempotent `p ≠ 0` is primitive when it is not the sum of two nonzero idempotents: the
orthogonality in the definition of `IsPrimitive` is automatic. -/
theorem isPrimitive_iff_sum {p : J} : IsPrimitive p ↔ p * p = p ∧ p ≠ 0 ∧
    ∀ u v : J, u * u = u → v * v = v → u + v = p → u = 0 ∨ v = 0 := by
  refine and_congr_right fun hp => and_congr_right fun _ => forall₄_congr fun u v hu hv => ?_
  refine ⟨fun h h1 => h ?_ h1, fun h _ => h⟩
  have h2 : (2 : ℝ) • (u * v) = 0 := by
    have h3 : (u + v) * (u + v) = u + v := by rw [h1, hp]
    rw [mul_add, add_mul, add_mul, hu, hv, mul_comm v u] at h3
    linear_combination (norm := module) h3
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma exists_E {p : J} (hp : IsPrimitive p) : ∃ g : F4, g (E 0) = p := by
  obtain ⟨g, hg⟩ := exists_map_E hp.1 (prim_trace hp) 0
  exact ⟨g⁻¹, by rw [← hg, F4.inv_apply]⟩

/-- **Section 6.5**: the primitive idempotents are one orbit of `F₄`. -/
theorem primitive_transitive {p q : J} (hp : IsPrimitive p) (hq : IsPrimitive q) :
    ∃ g : F4, g p = q := by
  obtain ⟨g, hg⟩ := exists_E hp
  obtain ⟨h, hh⟩ := exists_E hq
  exact ⟨h * g⁻¹, by rw [F4.mul_apply, ← hg, F4.inv_apply, hh]⟩

lemma finrank_map' (g : F4) (W : Submodule ℝ J) :
    finrank ℝ (W.map (g.1 : J →ₗ[ℝ] J)) = finrank ℝ W := LinearEquiv.finrank_map_eq g.1 W

lemma V_map (g : F4) : V.map (g.1 : J →ₗ[ℝ] J) = V := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_V.2 ((F4.tr_map g x).trans (mem_V.1 hx))
  · intro hy
    exact ⟨g⁻¹ y, mem_V.2 ((F4.tr_map _ y).trans (mem_V.1 hy)), F4.apply_inv g y⟩

/-- **Section 6.4**: at a primitive idempotent `p` of the Albert algebra, `V₁(p) = ℝ p`, and the
Peirce spaces `V₁`, `V_{1/2}`, `V₀` have the dimensions `1`, `16`, `10`. That `J` is their direct
sum is `peirce_decomposition` and `peirce_unique`. -/
theorem peirce_dims {p : J} (hp : IsPrimitive p) :
    peirceSpace ℝ p 1 = Submodule.span ℝ {p} ∧ finrank ℝ (peirceSpace ℝ p 1) = 1 ∧
      finrank ℝ (peirceSpace ℝ p (2⁻¹)) = 16 ∧ finrank ℝ (peirceSpace ℝ p 0) = 10 := by
  have h1 : peirceSpace ℝ p 1 = Submodule.span ℝ {p} := by
    obtain ⟨g, rfl⟩ := exists_E hp
    ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := mem_peirce_one.1 ((map_mem_peirceSpace g⁻¹).2 hx |> fun h => by
        rwa [F4.inv_apply] at h)
      refine ⟨(g⁻¹ x).dg 0, ?_⟩
      have h3 : g⁻¹ x = (g⁻¹ x).dg 0 • E 0 := J.ext (fun k => by
        rw [J.dg_smul, dg_E]
        by_cases h : k = 0
        · rw [ite_eq_left h, h, mul_one]
        · rw [ite_eq_right h, h1 k h, mul_zero]) fun k => by rw [h2, J.en_smul, en_E, smul_zero]
      rw [← F4.map_smul, ← h3, F4.apply_inv]
    · rintro ⟨r, rfl⟩
      rw [mem_peirceSpace, mul_smul_comm, hp.1, one_smul]
  have h0 : p ≠ 0 := hp.2.1
  refine ⟨h1, by rw [h1, finrank_span_singleton h0], ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := exists_E hp
    rw [peirceSpace_map, finrank_map', halfEquiv.finrank_eq, Module.finrank_prod, finrank_Oct]
  · obtain ⟨g, rfl⟩ := exists_E hp
    rw [peirceSpace_map, finrank_map', zeroEquiv.finrank_eq, Module.finrank_prod,
      Module.finrank_prod, finrank_Oct, Module.finrank_self]

/-- `dim J₀ = 26`. -/
theorem finrank_V : finrank ℝ V = 26 := by
  have h := LinearMap.finrank_range_add_finrank_ker tr
  have h1 : LinearMap.range tr = ⊤ := LinearMap.range_eq_top.2 fun r =>
    ⟨(r / 3) • (1 : J), by rw [map_smul, tr_one, smul_eq_mul]; ring⟩
  rw [h1, finrank_top, Module.finrank_self, finrank_J] at h
  change finrank ℝ (LinearMap.ker tr) = 26
  omega

/-- **Section 6.5**, equation (7): the splitting `26 = 16 + 9 + 1` of the traceless part at a
primitive idempotent `p`: `J₀` contains `V_{1/2}(p)`, of dimension `16`, the traceless part of
`V₀(p)`, of dimension `9`, and the line of `1 - 3p`, and it is their direct sum. -/
theorem traceless_split {p : J} (hp : IsPrimitive p) :
    peirceSpace ℝ p (2⁻¹) ≤ V ∧ finrank ℝ (peirceSpace ℝ p 0 ⊓ V : Submodule ℝ J) = 9 ∧
      (1 - (3 : ℝ) • p ∈ V ∧ 1 - (3 : ℝ) • p ≠ 0) ∧
      ∀ x ∈ V, ∃! q : J × J × ℝ, q.1 ∈ peirceSpace ℝ p (2⁻¹) ∧
        q.2.1 ∈ peirceSpace ℝ p 0 ⊓ V ∧ x = q.1 + q.2.1 + q.2.2 • (1 - (3 : ℝ) • p) := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hV : 1 - (3 : ℝ) • p ∈ V := by
    rw [mem_V, map_sub, map_smul, tr_one, prim_trace hp, smul_eq_mul]; ring
  have hpp : p * p = p := hp.1
  have hhalf : peirceSpace ℝ p (2⁻¹) ≤ V := by
    intro x hx
    rw [mem_peirceSpace] at hx
    have h1 : tr (p * x) = 2⁻¹ * tr x := by rw [hx, map_smul, smul_eq_mul]
    have h3 : tr (p * (p * x)) = tr (p * x) := by rw [← tr_assoc, hpp]
    rw [hx, mul_smul_comm, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul] at h3
    rw [mem_V]; linarith
  refine ⟨hhalf, ?_, ⟨hV, ?_⟩, fun x hx => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_E hp
    have h : peirceSpace ℝ (g (E 0)) 0 ⊓ V =
        (peirceSpace ℝ (E 0) 0 ⊓ V).map (g.1 : J →ₗ[ℝ] J) := by
      rw [Submodule.map_inf _ (F4.injective g), V_map, peirceSpace_map]
    rw [h, finrank_map', nineEquiv.finrank_eq, Module.finrank_prod, finrank_Oct,
      Module.finrank_self]
  · intro h
    have h1 : p * (1 - (3 : ℝ) • p) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_one, mul_smul_comm, hpp] at h1
    have h3 : (-2 : ℝ) • p = 0 := by rw [← h1]; module
    exact hp.2.1 ((smul_eq_zero.1 h3).resolve_left (by norm_num))
  · -- the component along `p` is `t p`; it is `-(t/2)(1 - 3p)` up to `V₀(p)`
    obtain ⟨m1, m2, m3, hs⟩ := peirce_decomposition h2 hpp x
    set a := (2 : ℝ) • (p * (p * x)) - p * x
    set b := (4 : ℝ) • (p * x - p * (p * x))
    set c := x - (3 : ℝ) • (p * x) + (2 : ℝ) • (p * (p * x))
    rw [(peirce_dims hp).1, Submodule.mem_span_singleton] at m1
    obtain ⟨t, ht⟩ := m1
    have hq : (1 : J) - p ∈ peirceSpace ℝ p 0 := by
      rw [mem_peirceSpace, mul_sub, mul_one, hpp, sub_self, zero_smul]
    have hc : c + (t / 2) • (1 - p) ∈ peirceSpace ℝ p 0 ⊓ V := by
      refine ⟨Submodule.add_mem _ m3 (Submodule.smul_mem _ _ hq), ?_⟩
      have h1 : c + (t / 2) • (1 - p) = x - b + (t / 2) • (1 - (3 : ℝ) • p) := by
        rw [hs, ← ht]; module
      rw [h1]
      exact Submodule.add_mem _ (Submodule.sub_mem _ hx (hhalf m2)) (Submodule.smul_mem _ _ hV)
    refine ⟨(b, c + (t / 2) • (1 - p), -(t / 2)), ⟨m2, hc, ?_⟩, ?_⟩
    · change x = b + (c + (t / 2) • (1 - p)) + (-(t / 2)) • (1 - (3 : ℝ) • p)
      rw [hs, ← ht]; module
    · rintro ⟨b', c', s⟩ ⟨n2, n3, hs'⟩
      change x = b' + c' + s • (1 - (3 : ℝ) • p) at hs'
      have k1 : t • p + (2 * s) • p ∈ peirceSpace ℝ p 1 := by
        rw [(peirce_dims hp).1, ← add_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)
      have k2 : b - b' ∈ peirceSpace ℝ p (2⁻¹) := Submodule.sub_mem _ m2 n2
      have k3 : c - c' - s • (1 - p) ∈ peirceSpace ℝ p 0 :=
        Submodule.sub_mem _ (Submodule.sub_mem _ m3 n3.1) (Submodule.smul_mem _ _ hq)
      obtain ⟨l1, l2, l3⟩ := peirce_unique h2 k1 k2 k3 (by
        have h1 : t • p + b + c = b' + c' + s • (1 - (3 : ℝ) • p) := by rw [← hs', hs, ht]
        rw [← sub_eq_zero] at h1
        rw [← h1]; module)
      rw [← add_smul, smul_eq_zero] at l1
      have ls : s = -(t / 2) := by linarith [l1.resolve_right hp.2.1]
      refine Prod.ext (sub_eq_zero.1 l2).symm (Prod.ext ?_ ls)
      change c' = c + (t / 2) • (1 - p)
      rw [ls] at l3
      rw [← sub_eq_zero, ← neg_eq_zero, ← l3]; module

/-- The three pieces of the splitting are kept by the automorphisms that fix `p`. -/
theorem split_invariant {p : J} {g : F4} (hg : g p = p) {x : J} :
    (x ∈ peirceSpace ℝ p (2⁻¹) → g x ∈ peirceSpace ℝ p (2⁻¹)) ∧
      (x ∈ peirceSpace ℝ p 0 ⊓ V → g x ∈ peirceSpace ℝ p 0 ⊓ V) ∧
      g (1 - (3 : ℝ) • p) = 1 - (3 : ℝ) • p := by
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩, ?_⟩
  · have := (map_mem_peirceSpace g).2 h
    rwa [hg] at this
  · have := (map_mem_peirceSpace g).2 h.1
    rwa [hg] at this
  · exact mem_V.2 ((F4.tr_map g x).trans (mem_V.1 h.2))
  · rw [F4.map_sub, F4.map_smul, F4.map_one, hg]

/-! ### The frame decomposition -/

/-- The edge `J_{ij}(e)` of a frame, `{i, j, k} = {1, 2, 3}`, named by the opposite vertex `k`: the
common eigenspace of `e_i` and `e_j` for the eigenvalue `1/2`. -/
noncomputable def edge (e : Fin 3 → J) (k : Fin 3) : Submodule ℝ J :=
  peirceSpace ℝ (e (k + 1)) (2⁻¹) ⊓ peirceSpace ℝ (e (k + 2)) (2⁻¹)

lemma edge_map (g : F4) (e : Fin 3 → J) (k : Fin 3) :
    edge (fun i => g (e i)) k = (edge e k).map (g.1 : J →ₗ[ℝ] J) := by
  rw [edge, edge, Submodule.map_inf _ (F4.injective g), peirceSpace_map, peirceSpace_map]

lemma edge_E (k : Fin 3) : edge E k = LinearMap.range (cellL k) := by
  ext x
  rw [edge, Submodule.mem_inf, mem_peirce_half, mem_peirce_half]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    refine ⟨x.en k, J.ext (fun i => by rw [cellL_apply, dg_cell, h1]) fun i => ?_⟩
    rw [cellL_apply, en_cell]
    have : ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
    rcases this i k with rfl | rfl | rfl
    · simp
    · rw [h2]; simp
    · rw [h3]; simp
  · rintro ⟨a, rfl⟩
    refine ⟨⟨fun i => dg_cell k a i, ?_⟩, fun i => dg_cell k a i, ?_⟩
    · rw [cellL_apply, en_cell, ite_eq_right (by revert k; decide)]
    · rw [cellL_apply, en_cell, ite_eq_right (by revert k; decide)]

lemma exists_frame_E {e : Fin 3 → J} (he : IsFrame e) : ∃ g : F4, e = fun i => g (E i) := by
  obtain ⟨g, hg⟩ := frame_conj he
  exact ⟨g⁻¹, funext fun i => by rw [← hg, F4.inv_apply]⟩

/-- **Section 6.2**: each edge of a frame has dimension `8`. -/
theorem finrank_edge {e : Fin 3 → J} (he : IsFrame e) (k : Fin 3) : finrank ℝ (edge e k) = 8 := by
  obtain ⟨g, rfl⟩ := exists_frame_E he
  rw [edge_map, finrank_map', edge_E, LinearMap.finrank_range_of_inj, finrank_Oct]
  intro a b h
  have := congrArg (fun x => J.en x k) h
  simpa using this

/-- **Section 6.2**, equation (5): the decomposition `J = ⨁ ℝ e_i ⊕ ⨁ J_{ij}(e)` at a frame. -/
theorem frame_decomposition {e : Fin 3 → J} (he : IsFrame e) (x : J) :
    ∃! q : (Fin 3 → ℝ) × (Fin 3 → J), (∀ k, q.2 k ∈ edge e k) ∧
      x = ∑ i, q.1 i • e i + ∑ k, q.2 k := by
  obtain ⟨g, rfl⟩ := exists_frame_E he
  have hmem : ∀ k y, y ∈ edge (fun i => g (E i)) k ↔ g⁻¹ y = cell k ((g⁻¹ y).en k) := by
    intro k y
    rw [edge_map, edge_E]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      change g⁻¹ (g _) = cell k ((g⁻¹ (g _)).en k)
      rw [F4.inv_apply, cellL_apply, en_cell_self]
    · intro h
      exact ⟨g⁻¹ y, ⟨_, h.symm⟩, F4.apply_inv g y⟩
  refine ⟨((g⁻¹ x).dg, fun k => g (cell k ((g⁻¹ x).en k))), ⟨fun k => ?_, ?_⟩, ?_⟩
  · rw [hmem, F4.inv_apply, en_cell_self]
  · conv_lhs => rw [← F4.apply_inv g x, eq_sum_cell (g⁻¹ x)]
    simp only [F4.map_add, F4.map_sum, F4.map_smul]
  · rintro ⟨d, y⟩ ⟨h1, h2⟩
    have h3 : g⁻¹ x = ∑ i, d i • E i + ∑ k, cell k ((g⁻¹ (y k)).en k) := by
      rw [h2]
      simp only [F4.map_add, F4.map_sum, F4.map_smul, F4.inv_apply]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => (hmem k _).1 (h1 k))
    have h4 : (g⁻¹ x).dg = d := funext fun i => by
      rw [h3, J.dg_add, dg_sum, dg_sum]
      simp [dg_E]
    have h5 : ∀ k, (g⁻¹ x).en k = (g⁻¹ (y k)).en k := fun k => by
      conv_lhs => rw [h3, J.en_add, en_sum, en_sum]
      simp [en_cell]
    refine Prod.ext h4.symm (funext fun k => ?_)
    change y k = g (cell k ((g⁻¹ x).en k))
    rw [h5, ← (hmem k _).1 (h1 k), F4.apply_inv]

/-- **Section 6.3**, the multiplication rules of a frame. With `J_k = J_{ij}(e)` for
`{i, j, k} = {1, 2, 3}`: `e_i ∘ e_i = e_i`, `e_i ∘ e_j = 0`, `e_i ∘ u = ½ u` for `u ∈ J_k`, `i ≠ k`,
`e_k ∘ u = 0` for `u ∈ J_k`, `J_k ∘ J_k ⊆ ℝ e_i ⊕ ℝ e_j`, and `J_k ∘ J_l ⊆ J_m` for
`{k, l, m} = {1, 2, 3}`. -/
theorem frame_rules {e : Fin 3 → J} (he : IsFrame e) :
    (∀ i, e i * e i = e i) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ k i, i ≠ k → ∀ u ∈ edge e k, e i * u = (2⁻¹ : ℝ) • u) ∧
      (∀ k, ∀ u ∈ edge e k, e k * u = 0) ∧
      (∀ k, ∀ u ∈ edge e k, ∀ v ∈ edge e k,
        ∃ r s : ℝ, u * v = r • e (k + 1) + s • e (k + 2)) ∧
      ∀ k, ∀ u ∈ edge e (k + 1), ∀ v ∈ edge e (k + 2), u * v ∈ edge e k := by
  obtain ⟨g, rfl⟩ := exists_frame_E he
  have hmem : ∀ {k u}, u ∈ edge (fun i => g (E i)) k → ∃ a, u = g (cell k a) := by
    intro k u hu
    rw [edge_map, edge_E] at hu
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hu
    exact ⟨a, rfl⟩
  have hmem' : ∀ k a, g (cell k a) ∈ edge (fun i => g (E i)) k := fun k a => by
    rw [edge_map, edge_E]
    exact ⟨_, ⟨a, rfl⟩, rfl⟩
  refine ⟨he.idem, he.orth, fun k i hi u hu => ?_, fun k u hu => ?_, fun k u hu v hv => ?_,
    fun k u hu v hv => ?_⟩
  · have : ∀ i k : Fin 3, i ≠ k → i = k + 1 ∨ i = k + 2 := by decide
    rcases this i k hi with rfl | rfl
    · exact hu.1
    · exact hu.2
  · obtain ⟨a, rfl⟩ := hmem hu
    have : E k * cell k a = 0 := J.ext (fun i => by simp [dg_E_mul]) fun i => by
      rw [en_E_mul, en_cell, J.en_zero]
      by_cases h : i = k <;> simp [h]
    change g (E k) * g (cell k a) = 0
    rw [← F4.map_mul, this, F4.map_zero]
  · obtain ⟨a, rfl⟩ := hmem hu
    obtain ⟨b, rfl⟩ := hmem hv
    refine ⟨RotationSeparation.inn a b, RotationSeparation.inn a b, ?_⟩
    have : cell k a * cell k b = RotationSeparation.inn a b • E (k + 1) +
        RotationSeparation.inn a b • E (k + 2) := by
      refine J.ext (fun i => ?_) fun i => ?_
      · rw [dg_mul, J.dg_add, J.dg_smul, J.dg_smul, dg_E, dg_E]
        simp only [dg_cell, en_cell]
        fin_cases k <;> fin_cases i <;> simp [inn_zero_left]
      · rw [en_mul, J.en_add, J.en_smul, J.en_smul, en_E, en_E]
        simp only [dg_cell, en_cell]
        fin_cases k <;> fin_cases i <;> simp
    change g (cell k a) * g (cell k b) = _
    rw [← F4.map_mul, this, F4.map_add, F4.map_smul, F4.map_smul]
  · obtain ⟨a, rfl⟩ := hmem hu
    obtain ⟨b, rfl⟩ := hmem hv
    have : cell (k + 1) a * cell (k + 2) b = cell k ((1 / 2 : ℝ) • star (a * b)) := by
      refine J.ext (fun i => ?_) fun i => ?_
      · rw [dg_mul]
        simp only [dg_cell, en_cell]
        fin_cases k <;> fin_cases i <;> simp [inn_zero_left, inn_zero_right]
      · rw [en_mul]
        simp only [dg_cell, en_cell]
        fin_cases k <;> fin_cases i <;> simp
    rw [← F4.map_mul, this]
    exact hmem' _ _

/-- With a frame `(p, q, r)`: `q + r - 2p = 1 - 3p`, and `q - r` lies in the `9`. -/
theorem frame_traceless {e : Fin 3 → J} (he : IsFrame e) :
    e 1 + e 2 - (2 : ℝ) • e 0 = 1 - (3 : ℝ) • e 0 ∧ e 1 - e 2 ∈ peirceSpace ℝ (e 0) 0 ⊓ V := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← he.sum, Fin.sum_univ_three]; module
  · change e 0 * (e 1 - e 2) = (0 : ℝ) • (e 1 - e 2)
    rw [mul_sub, he.orth 0 1 (by decide), he.orth 0 2 (by decide), sub_self, zero_smul]
  · rw [SetLike.mem_coe, mem_V, map_sub, prim_trace (he.prim 1), prim_trace (he.prim 2), sub_self]

end TripleCoincidence
