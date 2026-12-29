/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollaries 6.34 and 6.35: the centralizer and the fixed space of a strongly regular compact
factor; with the splitting of the centralizer of Lemma 6.23 for every generic pair.

An automorphism maps a generic pair into the standard copy of `H₃(ℂ)` and its compact factor to
`(diag w, 1)`. There the centralizer consists of the derivations with the data `(Z, X, S)`, where
`Z` commutes with `diag w` and `w_i w_j S_ij = S_ij`.
-/
import AlbertPairChannels.AdjointSpectrum

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

variable {q K : J} {w : Fin 3 → ℂ}

/-! ### Transport by an automorphism -/

lemma mem_stabDer_map (g : F4) {D : DerJ} :
    AdJ g D ∈ stabDer (g q) (g K) ↔ D ∈ stabDer q K := by
  rw [mem_stabDer, mem_stabDer, AdJ_apply, AdJ_apply, F4.inv_apply, F4.inv_apply]
  exact ⟨fun h => ⟨F4.injective g (h.1.trans (F4.map_zero g).symm),
    F4.injective g (h.2.trans (F4.map_zero g).symm)⟩,
    fun h => ⟨by rw [h.1, F4.map_zero], by rw [h.2, F4.map_zero]⟩⟩

lemma mem_cenDer_map (g : F4) {D : DerJ} :
    AdJ g D ∈ cenDer (g q) (g K) ↔ D ∈ cenDer q K := by
  constructor
  · intro h E hE
    have h1 := h _ ((mem_stabDer_map g).2 hE)
    rw [← AdJ_lie] at h1
    exact (AdJ g).injective (h1.trans (map_zero _).symm)
  · intro h E hE
    obtain ⟨E, rfl⟩ := (AdJ g).surjective E
    rw [← AdJ_lie, h E ((mem_stabDer_map g).1 hE), map_zero]

lemma mem_zDer_map (g U : F4) {D : DerJ} : AdJ g D ∈ zDer (g * U * g⁻¹) ↔ D ∈ zDer U := by
  rw [mem_zDer, mem_zDer, ← AdJ_mul, inv_mul_cancel_right, AdJ_mul]
  exact (AdJ g).injective.eq_iff

lemma cenDer_copy (hq : q ∈ HC) (hK : K ∈ HC) (h : IsGeneric q K) :
    cenDer q K = LinearMap.range hInc' := by
  ext D
  rw [← centralizer_h]
  constructor
  · intro hD X
    exact hD _ (by rw [stabDer_copy hq hK h]; exact ⟨X, rfl⟩)
  · intro hD E hE
    rw [stabDer_copy hq hK h] at hE
    obtain ⟨X, rfl⟩ := hE
    exact hD X

/-- A generic pair is mapped into the copy such that the compact factor becomes `(W, 1)`. -/
lemma exists_diag_copy (hq : q ∈ Om) (hK : K ∈ Om) : ∃ (g : F4) (w : Fin 3 → ℂ) (h : IsTor w),
    PolarEig q K w ∧ g q ∈ HC ∧ g K ∈ HC ∧ g * Uc q K * g⁻¹ = act (dS w h, 1) := by
  obtain ⟨w, g, a, b, s, W, ha, hb, hs, h, h1, h2, hw⟩ := exists_polarEig hq hK
  obtain ⟨ht, V, hV⟩ := hw.exists_conj
  have hp : PolarEig q K w := ⟨g, a, b, s, W, ha, hb, hs, h, h1, h2, hw⟩
  have hh : ∀ {a : M3}, a.PosDef → (a * a).IsHermitian := fun {a} ha => by
    rw [IsHermitian, conjTranspose_mul, ha.1]
  have h3 : g * Uc q K * g⁻¹ = act (W, 1) := by rw [← Uc_map, h1, h2, Uc_copy ha hb hs h]
  refine ⟨act (V⁻¹, 1) * g, w, ht, hp, ?_, ?_, ?_⟩
  · rw [F4.mul_apply, h1, act_phi _ _ (hh ha)]; exact phi_mem_HC _
  · rw [F4.mul_apply, h2, act_phi _ _ (hh hb)]; exact phi_mem_HC _
  · have h4 : act (V⁻¹, 1) * g * Uc q K * (act (V⁻¹, 1) * g)⁻¹ =
        act (V⁻¹, 1) * (g * Uc q K * g⁻¹) * (act (V⁻¹, 1))⁻¹ := by group
    rw [h4, h3, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    refine Prod.ext ?_ (by simp)
    change V⁻¹ * W * V⁻¹⁻¹ = dS w ht
    rw [hV]; group

/-! ### The splitting of the centralizer -/

/-- **Lemma 6.23**, the splitting `z_f(𝒰) = h ⊕ z_{h'}(𝒰) ⊕ m^𝒰`: let `(q, K)` be a generic pair in
`Ω × Ω`. There is an automorphism `g` with `h = Ad_g⁻¹ {(0, X, 0)}`, `h' = Ad_g⁻¹ {(Z, 0, 0)}` such
that the elements of the centralizer are the images of the data `(Z, X, S)` with `W Z W* = Z` and
`W S_l Wᵀ = S_l`, where `W = diag(w₁, w₂, w₃)`. -/
theorem zDer_split (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K) :
    ∃ (g : F4) (w : Fin 3 → ℂ), PolarEig q K w ∧
      (∀ D, D ∈ stabDer q K ↔ ∃ X, AdJ g D = hInc X) ∧
      (∀ D, D ∈ cenDer q K ↔ ∃ Z, AdJ g D = hInc' Z) ∧
      ∀ p : DerData, (AdJ g).symm (cder p) ∈ zDer (Uc q K) ↔
        diagonal w * p.1.1 * (diagonal w)ᴴ = (p.1.1 : M3) ∧
          ∀ l, diagonal w * p.2 l * (diagonal w)ᵀ = (p.2 l : M3) := by
  obtain ⟨g, w, ht, hp, h1, h2, h3⟩ := exists_diag_copy hq hK
  have hg := (isGeneric_map g).2 h
  refine ⟨g, w, hp, fun D => ?_, fun D => ?_, fun p => ?_⟩
  · rw [← mem_stabDer_map g, stabDer_copy h1 h2 hg]
    exact exists_congr fun X => eq_comm
  · rw [← mem_cenDer_map g, cenDer_copy h1 h2 hg]
    exact exists_congr fun X => eq_comm
  · rw [← mem_zDer_map g, h3, LinearEquiv.apply_symm_apply, mem_zDer_act]
    rfl

/-- The entries of a matrix that commutes with `diag w`. -/
lemma conj_diag_iff (ht : IsTor w) (Z : M3) :
    diagonal w * Z * (diagonal w)ᴴ = Z ↔ ∀ i j, w i ≠ w j → Z i j = 0 := by
  have h1 : ∀ i j, (diagonal w * Z * (diagonal w)ᴴ) i j = w i * conj (w j) * Z i j := fun i j => by
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    change w i * Z i j * conj (w j) = _
    ring
  constructor
  · intro h i j hij
    have h2 := h1 i j
    rw [h] at h2
    by_contra h3
    refine hij ?_
    have h4 : w i * conj (w j) = 1 := mul_right_cancel₀ h3 (by rw [one_mul]; exact h2.symm)
    linear_combination w j * h4 - w i * ht.1 j
  · intro h
    ext i j
    rw [h1]
    by_cases hij : w i = w j
    · rw [hij, ht.1, one_mul]
    · rw [h i j hij, mul_zero]

/-- For a strongly regular `w` no symmetric matrix is fixed by `S ↦ W S Wᵀ`. -/
lemma sym_diag_zero (ht : IsTor w) (h : ∀ k, w k ^ 2 ≠ 1) {S : M3}
    (hS : diagonal w * S * (diagonal w)ᵀ = S) : S = 0 := by
  obtain ⟨c0, c1, c2⟩ := ht.conj_eq
  have h1 : ∀ i j, w i * w j * S i j = S i j := fun i j => by
    have := congrFun (congrFun hS i) j
    rw [diagonal_transpose, mul_diagonal, diagonal_mul] at this
    linear_combination this
  have h2 : ∀ k, conj (w k) ≠ 1 := fun k hk => h k (by
    have h3 : w k = 1 := (map_eq_one_iff conj (RingHom.injective _)).1 hk
    rw [h3, one_pow])
  have h3 : ∀ i j, w i * w j ≠ 1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · change w 0 * w 0 ≠ 1; rw [← pow_two]; exact h 0
    · change w 0 * w 1 ≠ 1; rw [← c2]; exact h2 2
    · change w 0 * w 2 ≠ 1; rw [mul_comm, ← c1]; exact h2 1
    · change w 1 * w 0 ≠ 1; rw [mul_comm, ← c2]; exact h2 2
    · change w 1 * w 1 ≠ 1; rw [← pow_two]; exact h 1
    · change w 1 * w 2 ≠ 1; rw [← c0]; exact h2 0
    · change w 2 * w 0 ≠ 1; rw [← c1]; exact h2 1
    · change w 2 * w 1 ≠ 1; rw [mul_comm, ← c0]; exact h2 0
    · change w 2 * w 2 ≠ 1; rw [← pow_two]; exact h 2
  ext i j
  by_contra h4
  exact h3 i j (mul_right_cancel₀ h4 (by rw [one_mul]; exact h1 i j))

lemma hInc'_comm {Z Z' : su3} : ⁅hInc' Z, hInc' Z'⁆ = 0 ↔ (Z : M3) * Z' = Z' * Z := by
  have h0 : (Z : M3) * Z' - Z' * Z ∈ su3 := by
    refine mem_su3.2 ⟨?_, ?_⟩
    · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Z.2.1, Z'.2.1]; noncomm_ring
    · rw [trace_sub, trace_mul_comm, sub_self]
  rw [hInc'_lie Z Z' ⟨_, h0⟩ rfl, ← map_zero hInc', hInc'_injective.eq_iff, Subtype.ext_iff]
  exact sub_eq_zero

/-- **Corollary 6.34**: let `(q, K)` be a generic pair of `Ω × Ω` whose compact factor `𝒰` is
strongly regular, let `h` be the Lie algebra of the stabilizer, `h'` its centralizer in the
derivations and `t'` the centralizer of `𝒰` in `h'`. Then the centralizer of `𝒰` in the derivations
is the direct sum `h ⊕ t'`, `t'` is commutative and equal to its own centralizer in `h'` (a maximal
torus), and `t'` is the center of `h ⊕ t'`. The dimensions are `10` for the centralizer, `8` for
`h`, `2` for `t'` and `42` for the range of `Ad_𝒰 - 1`, the tangent space of the conjugacy class of
`𝒰`. -/
theorem strong_centralizer (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K)
    (hr : StronglyRegular q K) :
    zDer (Uc q K) = stabDer q K ⊔ (cenDer q K ⊓ zDer (Uc q K)) ∧
    Disjoint (stabDer q K) (cenDer q K ⊓ zDer (Uc q K)) ∧
    (∀ D ∈ cenDer q K ⊓ zDer (Uc q K), ∀ D' ∈ cenDer q K ⊓ zDer (Uc q K), ⁅D, D'⁆ = 0) ∧
    (∀ D ∈ cenDer q K, (∀ D' ∈ cenDer q K ⊓ zDer (Uc q K), ⁅D, D'⁆ = 0) →
      D ∈ cenDer q K ⊓ zDer (Uc q K)) ∧
    (∀ D, (D ∈ zDer (Uc q K) ∧ ∀ D' ∈ zDer (Uc q K), ⁅D, D'⁆ = 0) ↔
      D ∈ cenDer q K ⊓ zDer (Uc q K)) ∧
    Module.finrank ℝ (zDer (Uc q K)) = 10 ∧ Module.finrank ℝ (stabDer q K) = 8 ∧
    Module.finrank ℝ ((cenDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ)) = 2 ∧
    Module.finrank ℝ (LinearMap.range ((AdJ (Uc q K)).toLinearMap - LinearMap.id)) = 42 := by
  obtain ⟨g, w, hp, h1, h2, h3⟩ := zDer_split hq hK h
  obtain ⟨hd, hs⟩ := (hp.stronglyRegular_iff hq hK).1 hr
  have ht := hp.isTor
  have h10 := (stronglyRegular_iff_ten hq hK).1 hr
  have h8 := (cenDer_finrank h).1
  have h42 := finrank_range_Ad (Uc q K)
  -- the elements of the centralizer in the coordinates
  have hz : ∀ D, D ∈ zDer (Uc q K) ↔ ∃ (Z X : su3), (∀ i j, i ≠ j → (Z : M3) i j = 0) ∧
      AdJ g D = hInc' Z + hInc X := fun D => by
    obtain ⟨p, hpD⟩ := derEquiv.surjective (AdJ g D)
    rw [derEquiv_apply] at hpD
    have e : D = (AdJ g).symm (cder p) := by rw [hpD, LinearEquiv.symm_apply_apply]
    constructor
    · intro hD
      rw [e, h3] at hD
      have h0 : p.2 = 0 := funext fun l => Subtype.ext (sym_diag_zero ht hs (hD.2 l))
      refine ⟨p.1.1, p.1.2, fun i j hij => (conj_diag_iff ht _).1 hD.1 i j (hd i j hij), ?_⟩
      rw [← hpD, cder_split, h0, map_zero, add_zero]
    · rintro ⟨Z, X, hZ, hD⟩
      have h0 : p = ((Z, X), 0) := cder_injective (by
        rw [hpD, hD, cder_split, map_zero, add_zero])
      rw [e, h3, h0]
      refine ⟨(conj_diag_iff ht _).2 fun i j hij => hZ i j fun h => hij (by rw [h]), fun l => ?_⟩
      change diagonal w * (0 : M3) * _ = 0
      rw [mul_zero, zero_mul]
  have hc : ∀ D, D ∈ cenDer q K ⊓ zDer (Uc q K) ↔ ∃ Z : su3,
      (∀ i j, i ≠ j → (Z : M3) i j = 0) ∧ AdJ g D = hInc' Z := fun D => by
    rw [Submodule.mem_inf, h2, hz]
    constructor
    · rintro ⟨⟨Z, hZ⟩, Z', X, hZ', hD⟩
      refine ⟨Z', hZ', ?_⟩
      have h4 : cder ((Z, 0), 0) = cder ((Z', X), 0) := by
        rw [cder_split ((Z', X), 0), map_zero, add_zero, ← hD, hZ]; rfl
      have h5 := cder_injective h4
      have h6 : Z = Z' := (Prod.ext_iff.1 (Prod.ext_iff.1 h5).1).1
      rw [hZ, h6]
    · rintro ⟨Z, hZ, hD⟩
      exact ⟨⟨Z, hD⟩, Z, 0, hZ, by rw [map_zero, add_zero, hD]⟩
  have hsum : zDer (Uc q K) = stabDer q K ⊔ (cenDer q K ⊓ zDer (Uc q K)) := by
    refine le_antisymm (fun D hD => ?_) (sup_le (fun D hD => ?_) inf_le_right)
    · obtain ⟨Z, X, hZ, hD⟩ := (hz D).1 hD
      rw [Submodule.mem_sup]
      refine ⟨(AdJ g).symm (hInc X), (h1 _).2 ⟨X, LinearEquiv.apply_symm_apply _ _⟩,
        (AdJ g).symm (hInc' Z), (hc _).2 ⟨Z, hZ, LinearEquiv.apply_symm_apply _ _⟩, ?_⟩
      rw [← map_add, add_comm, ← hD, LinearEquiv.symm_apply_apply]
    · obtain ⟨X, hX⟩ := (h1 D).1 hD
      exact (hz D).2 ⟨0, X, fun _ _ _ => rfl, by rw [map_zero, zero_add, hX]⟩
  have hdisj : Disjoint (stabDer q K) (cenDer q K ⊓ zDer (Uc q K)) := by
    rw [Submodule.disjoint_def]
    intro D hD hD'
    obtain ⟨X, hX⟩ := (h1 D).1 hD
    obtain ⟨Z, -, hZ⟩ := (hc D).1 hD'
    rw [hX, hInc_apply, hInc'_apply, cder_injective.eq_iff] at hZ
    have h4 : X = 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 hZ).1).2
    exact (AdJ g).injective (by rw [hX, h4, map_zero, map_zero])
  have hcomm : ∀ D ∈ cenDer q K ⊓ zDer (Uc q K), ∀ D' ∈ cenDer q K ⊓ zDer (Uc q K),
      ⁅D, D'⁆ = 0 := by
    intro D hD D' hD'
    obtain ⟨Z, hZ, e⟩ := (hc D).1 hD
    obtain ⟨Z', hZ', e'⟩ := (hc D').1 hD'
    refine (AdJ g).injective ?_
    rw [AdJ_lie, e, e', map_zero, hInc'_comm]
    have hdiag : ∀ {A : M3}, (∀ i j, i ≠ j → A i j = 0) → A = diagonal fun i => A i i :=
      fun {A} hA => by
        ext i j
        by_cases hij : i = j
        · rw [hij, diagonal_apply_eq]
        · rw [hA i j hij, diagonal_apply_ne _ hij]
    rw [hdiag hZ, hdiag hZ', diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => mul_comm _ _)
  refine ⟨hsum, hdisj, hcomm, fun D hD hD' => ?_, fun D => ⟨fun hD => ?_, fun hD => ?_⟩, h10, h8,
    ?_, by omega⟩
  · obtain ⟨Z, hZ⟩ := (h2 D).1 hD
    refine (hc D).2 ⟨Z, ?_, hZ⟩
    -- the diagonal element `i diag(1, 0, -1)`
    have hT : diagonal ![Complex.I, 0, -Complex.I] ∈ su3 := by
      refine mem_su3.2 ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [diagonal]
      · rw [trace_diagonal, Fin.sum_univ_three]; simp
    have h4 := hD' ((AdJ g).symm (hInc' ⟨_, hT⟩)) ((hc _).2 ⟨⟨_, hT⟩, fun i j hij =>
      diagonal_apply_ne _ hij, LinearEquiv.apply_symm_apply _ _⟩)
    have h5 := congrArg (AdJ g) h4
    rw [AdJ_lie, hZ, LinearEquiv.apply_symm_apply, map_zero, hInc'_comm] at h5
    intro i j hij
    have h6 := congrFun (congrFun h5 i) j
    change ((Z : M3) * diagonal ![Complex.I, 0, -Complex.I]) i j =
      (diagonal ![Complex.I, 0, -Complex.I] * (Z : M3)) i j at h6
    rw [mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul] at h6
    refine (mul_eq_zero.1 h6).resolve_left fun h7 => hij ?_
    have h8 := congrArg Complex.im h7
    clear h6 h7 hij
    revert h8
    fin_cases i <;> fin_cases j <;> norm_num
  · refine Submodule.mem_inf.2 ⟨fun E hE => hD.2 E ?_, hD.1⟩
    rw [hsum]; exact Submodule.mem_sup_left hE
  · refine ⟨hD.2, fun D' hD' => ?_⟩
    rw [hsum, Submodule.mem_sup] at hD'
    obtain ⟨E, hE, F, hF, rfl⟩ := hD'
    rw [lie_add, hD.1 E hE, hcomm D hD F hF, add_zero]
  · have h4 := Submodule.finrank_sup_add_finrank_inf_eq (stabDer q K)
      (cenDer q K ⊓ zDer (Uc q K))
    rw [← hsum, hdisj.eq_bot, finrank_bot, h10, h8] at h4
    omega

/-- **Corollary 6.35**: the fixed space of a strongly regular compact factor has dimension three,
and it is a subalgebra that contains `e`. -/
theorem strong_fix (hq : q ∈ Om) (hK : K ∈ Om) (hr : StronglyRegular q K) :
    Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) = 3 ∧ Uc q K 1 = 1 ∧
      ∀ x y, Uc q K x = x → Uc q K y = y → Uc q K (x * y) = x * y := by
  obtain ⟨w, hw⟩ := exists_polarEig hq hK
  obtain ⟨h1, h2⟩ := (hw.stronglyRegular_iff hq hK).1 hr
  refine ⟨(finrank_fix_eq_three_iff hw).2 ⟨fun k hk => h2 k (by rw [hk, one_pow]), h1⟩,
    F4.map_one _, fun x y hx hy => by rw [F4.map_mul, hx, hy]⟩

end AlbertPairChannels
