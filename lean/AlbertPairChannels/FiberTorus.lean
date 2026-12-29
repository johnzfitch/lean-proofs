/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.36, the identity component of the fiber: at a generic pair `(q, K)` with a strongly
regular compact factor the component of `(q, K)` in the fiber of the combined observable is the
orbit of `(q, K)` under the torus `T'`, the centralizer of `𝒰(q, K)` in `H'`.

An element `h` of `F₄` near the unit that commutes with `𝒰` is `exp Z` for an element `Z` of the
chart of the logarithm. The logarithm is equivariant, so `Z` commutes with `𝒰`, and by
Corollary 6.34 it is a sum `X + Y` with `X` in the Lie algebra of the stabilizer and `Y` in the Lie
algebra of `T'`. They commute, so `h = exp Y exp X`, and `h (q, K) = exp Y (q, K)`. Hence the orbit
of `T'` is open in the fiber. It is also compact and connected.
-/
import AlbertPairChannels.CombinedFiber
import AlbertPairChannels.ClassTorus
import AlbertPairChannels.PrincipalLog
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Topology
open Matrix
open NormedSpace (exp)
open scoped RealInnerProductSpace ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] F4.topology F4.compactSpace F4.t2Space

variable {q K : J}

/-- The fiber of the combined observable through `(q, K)`: the pairs in the orbit of `(q, K)` with
the same compact factor. -/
def fiberPair (q K : J) : Set (J × J) :=
  {p | (∃ g : F4, p = (g q, g K)) ∧ Uc p.1 p.2 = Uc q K}

/-- The group `T'`: the automorphisms that commute with the stabilizer of the pair, thus lie in
`H'`, and commute with the compact factor. -/
noncomputable def torPair (q K : J) : Subgroup F4 :=
  Subgroup.centralizer (stabPair q K : Set F4) ⊓ Subgroup.centralizer {Uc q K}

lemma mem_torPair {t : F4} : t ∈ torPair q K ↔
    (∀ a ∈ stabPair q K, t * a = a * t) ∧ t * Uc q K = Uc q K * t := by
  rw [torPair, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_iff]
  exact and_congr_left fun _ => ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩

/-! ### The group `T'` is a torus -/

lemma act_left_injective {A B : SU3} (h : act (A, 1) = act (B, 1)) : A = B := by
  have h1 := congrArg (fun g : F4 => g (psi 1)) h
  have e1 : ((1 : SU3) : M3)ᴴ = 1 := conjTranspose_one
  simp only [act_psi, e1, mul_one] at h1
  have h2 := congrArg cj (psi_injective h1)
  rw [cj_cj, cj_cj] at h2
  exact Subtype.ext h2

/-- A matrix of `SU(3)` that commutes with a diagonal matrix with distinct entries is diagonal. -/
lemma eq_dS_of_commute {w : Fin 3 → ℂ} (hw : IsTor w) (hd : ∀ i j, i ≠ j → w i ≠ w j) {W : SU3}
    (h : W * dS w hw = dS w hw * W) : ∃ (v : Fin 3 → ℂ) (hv : IsTor v), W = dS v hv := by
  have h1 : ∀ i j, i ≠ j → (W : M3) i j = 0 := fun i j hij => by
    have h2 := congrFun (congrFun (congrArg (fun A : SU3 => (A : M3)) h) i) j
    change ((W : M3) * (dS w hw : M3)) i j = ((dS w hw : M3) * (W : M3)) i j at h2
    rw [dS_val, mul_diagonal, diagonal_mul] at h2
    have h3 : (w i - w j) * (W : M3) i j = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (hd i j hij))
  have h2 : (W : M3) = diagonal fun k => (W : M3) k k := by
    ext i j
    by_cases hij : i = j
    · rw [hij, diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij, h1 i j hij]
  have hv : IsTor fun k => (W : M3) k k := by
    refine ⟨fun k => ?_, ?_⟩
    · have h3 := congrFun (congrFun W.mul_star k) k
      rw [h2, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq,
        one_apply_eq] at h3
      exact h3
    · have h3 : (W : M3).det = 1 := W.2.2
      rw [h2, det_diagonal, Fin.prod_univ_three] at h3
      exact h3
  exact ⟨_, hv, Subtype.ext (h2.trans (dS_val _ hv).symm)⟩

/-- **Corollary 6.36**, the group `T'`: it is conjugate to the group of the diagonal matrices of the
first factor of `SU(3) × SU(3)`, a torus of dimension two, and its elements in the stabilizer `H`
are the scalar matrices. -/
theorem torPair_eq (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K) (hr : StronglyRegular q K) :
    ∃ g : F4, (∀ t, t ∈ torPair q K ↔
      ∃ (v : Fin 3 → ℂ) (hv : IsTor v), t = g⁻¹ * act (dS v hv, 1) * g) ∧
    ∀ (v : Fin 3 → ℂ) (hv : IsTor v),
      g⁻¹ * act (dS v hv, 1) * g ∈ stabPair q K ↔ ∀ i j, v i = v j := by
  obtain ⟨w, hw⟩ := exists_polarEig hq hK
  have hd := ((hw.stronglyRegular_iff hq hK).1 hr).1
  obtain ⟨g, h1, h2, h3⟩ := hw.exists_diag
  have hs : ∀ f, f ∈ stabPair q K ↔ ∃ a : SU3, g * f * g⁻¹ = act (1, a) := fun f => by
    rw [← stabPair_copy h1 h2 ((isGeneric_map g).2 h)]
    simp only [mem_stabPair, F4.mul_apply, F4.inv_apply]
    exact ⟨fun h => ⟨by rw [h.1], by rw [h.2]⟩, fun h => ⟨F4.injective g h.1, F4.injective g h.2⟩⟩
  have hconj : ∀ x : F4, g⁻¹ * (g * x * g⁻¹) * g = x := fun x => by group
  have hconj' : ∀ x : F4, g * (g⁻¹ * x * g) * g⁻¹ = x := fun x => by group
  refine ⟨g, fun t => ?_, fun v hv => ?_⟩
  · rw [mem_torPair]
    constructor
    · rintro ⟨h4, h5⟩
      have h6 : ∀ a : SU3, (g * t * g⁻¹) * act (1, a) = act (1, a) * (g * t * g⁻¹) := fun a => by
        have h7 := h4 (g⁻¹ * act (1, a) * g) ((hs _).2 ⟨a, hconj' _⟩)
        have h8 := congrArg (fun x => g * x * g⁻¹) h7
        simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using h8
      obtain ⟨W, hW⟩ := centralizer_H.1 h6
      have h7 : act (W * dS w hw.isTor, 1) = act (dS w hw.isTor * W, 1) := by
        have e : ∀ A B : SU3, act (A * B, 1) = act (A, 1) * act (B, 1) := fun A B => by
          rw [← map_mul, Prod.mk_mul_mk, mul_one]
        rw [e, e, ← hW, ← h3]
        have h8 := congrArg (fun x => g * x * g⁻¹) h5
        simpa only [mul_assoc, inv_mul_cancel_left] using h8
      obtain ⟨v, hv, rfl⟩ := eq_dS_of_commute hw.isTor hd (act_left_injective h7)
      exact ⟨v, hv, by rw [← hW, hconj]⟩
    · rintro ⟨v, hv, rfl⟩
      constructor
      · intro a ha
        obtain ⟨b, hb⟩ := (hs a).1 ha
        have e : a = g⁻¹ * act (1, b) * g := by rw [← hb, hconj]
        have h4 := centralizer_H.2 ⟨dS v hv, rfl⟩ b
        have h5 := congrArg (fun x => g⁻¹ * x * g) h4
        rw [e]
        simpa only [mul_assoc, mul_inv_cancel_left] using h5
      · have e : Uc q K = g⁻¹ * act (dS w hw.isTor, 1) * g := by rw [← h3, hconj]
        have h4 : act (dS v hv, 1) * act (dS w hw.isTor, 1) =
            act (dS w hw.isTor, 1) * act (dS v hv, 1) := by
          rw [← map_mul, ← map_mul]
          congr 1
          refine Prod.ext (Subtype.ext ?_) rfl
          change (dS v hv : M3) * (dS w hw.isTor : M3) = (dS w hw.isTor : M3) * (dS v hv : M3)
          rw [dS_val, dS_val, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1; funext k; ring
        have h5 := congrArg (fun x => g⁻¹ * x * g) h4
        rw [e]
        simpa only [mul_assoc, mul_inv_cancel_left] using h5
  · have hu : ∀ k, conj (v k) = (v k)⁻¹ := fun k => eq_inv_of_mul_eq_one_right (hv.1 k)
    have hact : ∀ {y : M3}, y.IsHermitian →
        act (dS v hv, 1) (phi y) = phi (fun i j => v i * y i j * conj (v j)) := fun {y} hy => by
      rw [act_phi _ _ hy, dS_val, diagonal_conjTranspose]
      congr 1
      ext i j
      rw [mul_diagonal, diagonal_mul]; rfl
    rw [hs, hconj', ← fix_HC_iff]
    constructor
    · intro h4 i j
      let y : M3 := Matrix.of fun _ _ => (1 : ℂ)
      have hy : y.IsHermitian := by
        ext i j; exact map_one conj
      have h5 := h4 _ (phi_mem_HC y)
      rw [hact hy] at h5
      have hy' : (Matrix.of fun i j => v i * y i j * conj (v j)).IsHermitian := by
        ext i j
        change conj (v j * 1 * conj (v i)) = v i * 1 * conj (v j)
        rw [map_mul, map_mul, map_one, Complex.conj_conj]; ring
      have h6 := congrFun (congrFun (phi_injective hy' hy h5) i) j
      change v i * 1 * conj (v j) = 1 at h6
      rw [mul_one, hu] at h6
      exact (mul_inv_eq_one₀ (hv.ne_zero j)).1 h6
    · intro h4 x hx
      rw [eq_phi hx, hact (yp_herm x)]
      congr 1
      ext i j
      rw [h4 i j, mul_right_comm, hv.1 j, one_mul]

/-- **Corollary 6.36**: the group `T' ∩ H` has three elements, thus it is finite. -/
theorem card_torPair_inf (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K)
    (hr : StronglyRegular q K) : Nat.card (torPair q K ⊓ stabPair q K : Subgroup F4) = 3 := by
  obtain ⟨g, hg, hs⟩ := torPair_eq hq hK h hr
  have hz : ∀ z : rootsOfUnity 3 ℂ, IsTor fun _ => ((z : ℂˣ) : ℂ) := fun z => by
    have h1 : ((z : ℂˣ) : ℂ) ^ 3 = 1 := by
      have := congrArg (fun u : ℂˣ => (u : ℂ)) ((mem_rootsOfUnity 3 _).1 z.2)
      simpa using this
    refine ⟨fun _ => ?_, by linear_combination h1⟩
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one h1 three_ne_zero]
    simp
  let F : rootsOfUnity 3 ℂ → (torPair q K ⊓ stabPair q K : Subgroup F4) := fun z =>
    ⟨g⁻¹ * act (dS _ (hz z), 1) * g, (hg _).2 ⟨_, hz z, rfl⟩, (hs _ (hz z)).2 fun _ _ => rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · intro z z' e
      have h1 : g⁻¹ * act (dS _ (hz z), 1) * g = g⁻¹ * act (dS _ (hz z'), 1) * g :=
        congrArg Subtype.val e
      have h2 := act_left_injective (mul_left_cancel (mul_right_cancel h1))
      have h3 := congrFun (congrFun (congrArg (fun A : SU3 => (A : M3)) h2) 0) 0
      simp only [dS_val, diagonal_apply_eq] at h3
      exact Subtype.ext (Units.ext h3)
    · rintro ⟨t, ht1, ht2⟩
      obtain ⟨v, hv, rfl⟩ := (hg t).1 ht1
      have h1 := (hs v hv).1 ht2
      have h2 : v 0 ^ 3 = 1 := by
        have h3 := hv.2
        rw [← h1 0 1, ← h1 0 2] at h3
        linear_combination h3
      refine ⟨⟨Units.mk0 (v 0) (hv.ne_zero 0), (mem_rootsOfUnity 3 _).2 (Units.ext h2)⟩,
        Subtype.ext ?_⟩
      have h3 : (fun _ => v 0) = v := funext fun k => h1 0 k
      have h4 : dS (fun _ => v 0) (h3 ▸ hv) = dS v hv :=
        Subtype.ext (by rw [dS_val, dS_val, h3])
      exact congrArg (fun W : SU3 => g⁻¹ * act (W, 1) * g) h4
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Complex.card_rootsOfUnity]

/-! ### The Lie algebra of `T'` -/

/-- An automorphism that fixes a derivation commutes with its exponential. -/
lemma commute_exp {g t : F4} {D : DerJ} (hD : AdJ g D = D)
    (ht : F4.toCLM t = exp (toC (D : Module.End ℝ J))) : g * t = t * g := by
  have h1 : F4.toCLM (g * t * g⁻¹) = F4.toCLM t := by
    rw [F4.toCLM_mul, F4.toCLM_mul, ht, ← exp_conj, ← toC_AdJ, hD]
  exact mul_inv_eq_iff_eq_mul.1 (F4.toCLM_injective h1)

/-- The second factor of `SU(3) × SU(3)` fixes the Lie algebra of the first one. -/
lemma AdJ_hInc' (a : SU3) (Z : su3) : AdJ (act (1, a)) (hInc' Z) = hInc' Z := by
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  have e1 : ((1 : SU3) : M3)ᴴ = 1 := conjTranspose_one
  have e2 : cj ((1 : SU3) : M3) = 1 := cj_one
  obtain ⟨x, rfl⟩ : ∃ y, x = act (1, a) y := ⟨(act (1, a))⁻¹ x, (F4.apply_inv _ _).symm⟩
  rw [AdJ_apply, F4.inv_apply]
  have hz : ∀ y : M3, y.IsHermitian →
      ((Z : M3) * y + y * (Z : M3)ᴴ).IsHermitian := fun y hy => by
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hy.eq, add_comm]
  have h1 : ∀ y : M3, y.IsHermitian → act (1, a) (phi y) = phi y := fun y hy => by
    rw [act_phi _ _ hy, e1, mul_one]; congr 1; exact one_mul y
  have h2 : ∀ m : M3, act (1, a) (psi m) = psi (m * (a : M3)ᴴ) := fun m => by
    rw [act_psi, e2, one_mul]
  conv_lhs => rw [← phi_add_psi x]
  conv_rhs => rw [← phi_add_psi x]
  rw [F4.map_add, map_add, F4.map_add, map_add, h1 _ (yp_herm x), h2, hInc'_phi Z (yp_herm x),
    hInc'_psi, hInc'_psi, h1 _ (hz _ (yp_herm x)), h2, mul_assoc]

/-- The exponential of an element of `h'` that commutes with `𝒰` lies in `T'`. -/
lemma exp_mem_torPair (h : IsGeneric q K) {D : DerJ} (hD : D ∈ cenDer q K ⊓ zDer (Uc q K))
    {t : F4} (ht : F4.toCLM t = exp (toC (D : Module.End ℝ J))) : t ∈ torPair q K := by
  rw [mem_torPair]
  refine ⟨fun s hs => (commute_exp ?_ ht).symm, (commute_exp (mem_zDer.1 hD.2) ht).symm⟩
  obtain ⟨g, -, -, h3, -, -, h6⟩ := generic_pair_factors h
  obtain ⟨a, rfl⟩ := (h3 s).1 hs
  obtain ⟨Z, rfl⟩ := (h6 D).1 hD.1
  rw [← AdJ_mul, mul_inv_cancel_right, AdJ_mul, AdJ_hInc']

/-! ### The orbit of `T'` is open in the fiber -/

lemma continuous_orbit (q K : J) : Continuous fun g : F4 => (g q, g K) := by
  have h : ∀ x : J, Continuous fun g : F4 => g x := fun x =>
    F4.isInducing_toCLM.continuous.clm_apply continuous_const
  exact (h q).prodMk (h K)

/-- The orbit map is open at the unit. -/
lemma orbit_nhds {N : Set (J →L[ℝ] J)} (hN : IsOpen N) (h1 : F4.toCLM 1 ∈ N) :
    ∃ V : Set (J × J), IsOpen V ∧ (q, K) ∈ V ∧
      ∀ g : F4, (g q, g K) ∈ V → ∃ s ∈ stabPair q K, F4.toCLM (g * s) ∈ N := by
  let C : Set F4 := {g | ∀ s : stabPair q K, F4.toCLM (g * s) ∈ Nᶜ}
  have hC : IsClosed C := isClosed_all fun s => hN.isClosed_compl.preimage
    (F4.isInducing_toCLM.continuous.comp (F4.continuous_mul continuous_id continuous_const))
  refine ⟨((fun g : F4 => (g q, g K)) '' C)ᶜ,
    (hC.isCompact.image (continuous_orbit q K)).isClosed.isOpen_compl, ?_, fun g hg => ?_⟩
  · rintro ⟨g, hg, h⟩
    have h2 : g ∈ stabPair q K := ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have h3 := hg ⟨g⁻¹, (stabPair q K).inv_mem h2⟩
    rw [mul_inv_cancel] at h3
    exact h3 h1
  · by_contra h2
    push Not at h2
    exact hg ⟨g, fun s => h2 s s.2, rfl⟩

/-- Near `(q, K)` the fiber is contained in the orbit of `T'`. -/
lemma fiber_local (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K) (hr : StronglyRegular q K) :
    ∃ V : Set (J × J), IsOpen V ∧ (q, K) ∈ V ∧
      ∀ p ∈ V, p ∈ fiberPair q K → ∃ t ∈ torPair q K, p = (t q, t K) := by
  obtain ⟨B, hB, -⟩ := exists_logChart_principal
  obtain ⟨N, hN, hNB⟩ := hB.image
  obtain ⟨V, hV, h0, h1⟩ := orbit_nhds (q := q) (K := K) hN
    ((hNB 1).2 ⟨0, hB.zero_mem, NormedSpace.exp_zero⟩)
  refine ⟨V, hV, h0, fun p hpV hp => ?_⟩
  obtain ⟨g, hg, rfl⟩ := (combined_fiber p).1 hp
  obtain ⟨s, hs, hsN⟩ := h1 g hpV
  obtain ⟨Z, hZ, hZe⟩ := (hNB _).1 hsN
  -- the element `g s` commutes with the compact factor, and so does its logarithm
  have h2 : Uc q K * (g * s) * (Uc q K)⁻¹ = g * s := by
    rw [mul_inv_eq_iff_eq_mul, ← mul_assoc, ← Subgroup.mem_centralizer_singleton_iff.1 hg,
      mul_assoc, ← Uc_commutes hs, mul_assoc]
  have h3 := logF_conj hB (Uc q K) (g * s)
  rw [h2, logF_eq hB hZ hZe.symm] at h3
  obtain ⟨D, rfl⟩ : ∃ D : DerJ, toC (D : Module.End ℝ J) = Z :=
    ⟨⟨Z.toLinearMap, hB.mem_derC hZ⟩, ContinuousLinearMap.ext fun _ => rfl⟩
  have h4 : D ∈ zDer (Uc q K) := by
    rw [mem_zDer]
    rw [← toC_AdJ] at h3
    exact Subtype.ext (toC_injective h3.symm)
  rw [(strong_centralizer hq hK h hr).1] at h4
  obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.1 h4
  have hc : Commute (toC (Y : Module.End ℝ J)) (toC (X : Module.End ℝ J)) := by
    have h5 : ⁅Y, X⁆ = 0 := hY.1 X hX
    refine ContinuousLinearMap.ext fun x => ?_
    have h6 := congrArg (fun D : DerJ => (D : Module.End ℝ J) x) h5
    exact sub_eq_zero.1 h6
  obtain ⟨t, ht⟩ := exp_mem_F4 (toC_mem_derC.2 Y.2)
  obtain ⟨r, hr'⟩ := exp_mem_F4 (toC_mem_derC.2 X.2)
  have h5 : g * s = t * r := F4.toCLM_injective (by
    let _ := NormedAlgebra.restrictScalars ℚ ℝ (J →L[ℝ] J)
    rw [← hZe, F4.toCLM_mul, ht, hr', ← NormedSpace.exp_add_of_commute hc, ← map_add, add_comm]
    rfl)
  have h6 : ∀ x, (X : Module.End ℝ J) x = 0 → r x = x := fun x hx => by
    rw [← F4.toCLM_apply, hr']; exact exp_apply_of_zero hx
  have h7 : ∀ x, s x = x → r x = x → g x = t x := fun x h8 h9 => by
    have := congrArg (fun f : F4 => f x) h5
    simpa only [F4.mul_apply, h8, h9] using this
  exact ⟨t, exp_mem_torPair h hY ht,
    Prod.ext (h7 q hs.1 (h6 q hX.1)) (h7 K hs.2 (h6 K hX.2))⟩

/-! ### The component of the fiber -/

/-- **Corollary 6.36**, the identity component: let `(q, K)` be a generic pair of `Ω × Ω` with a
strongly regular compact factor. The connected component of `(q, K)` in the fiber of the combined
observable is the orbit of `(q, K)` under `T'`, that is `T'/(T' ∩ H)`. By `torPair_eq` the group
`T'` is a two-dimensional torus, and by `card_torPair_inf` the group `T' ∩ H` is finite. -/
theorem fiber_component (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K)
    (hr : StronglyRegular q K) : connectedComponentIn (fiberPair q K) (q, K) =
      {p | ∃ t ∈ torPair q K, p = (t q, t K)} := by
  have h0 : (q, K) ∈ fiberPair q K := ⟨⟨1, rfl⟩, rfl⟩
  obtain ⟨g, hg, -⟩ := torPair_eq hq hK h hr
  have hsub : {p : J × J | ∃ t ∈ torPair q K, p = (t q, t K)} ⊆ fiberPair q K := by
    rintro _ ⟨t, ht, rfl⟩
    exact (combined_fiber _).2 ⟨t, ht.2, rfl⟩
  -- the orbit is the continuous image of the plane
  let f : ℝ × ℝ → F4 := fun θ => g⁻¹ * act (dS (ang θ) (ang_isTor θ), 1) * g
  have hf : Continuous f := F4.continuous_mul (F4.continuous_mul continuous_const
    (F4.continuous_iff.2 ang_contDiff.continuous)) continuous_const
  have hr1 : {p : J × J | ∃ t ∈ torPair q K, p = (t q, t K)} =
      Set.range fun θ => (f θ q, f θ K) := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (hg t).1 ht
      obtain ⟨θ, rfl⟩ := exists_ang hv
      exact ⟨θ, rfl⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨f θ, (hg _).2 ⟨_, ang_isTor θ, rfl⟩, rfl⟩
  have hT0 : (q, K) ∈ {p : J × J | ∃ t ∈ torPair q K, p = (t q, t K)} :=
    ⟨1, (torPair q K).one_mem, rfl⟩
  refine Set.Subset.antisymm ?_ (IsPreconnected.subset_connectedComponentIn ?_ hT0 hsub)
  swap
  · rw [hr1]; exact isPreconnected_range ((continuous_orbit q K).comp hf)
  -- the orbit is closed
  have hcl : IsClosed {p : J × J | ∃ t ∈ torPair q K, p = (t q, t K)} := by
    have h1 : IsClosed (torPair q K : Set F4) := by
      have e : (torPair q K : Set F4) = {t : F4 | ∀ a : stabPair q K, t * a = a * t} ∩
          {t : F4 | t * Uc q K = Uc q K * t} := by
        ext t
        rw [SetLike.mem_coe, mem_torPair]
        exact ⟨fun h => ⟨fun a => h.1 a a.2, h.2⟩, fun h => ⟨fun a ha => h.1 ⟨a, ha⟩, h.2⟩⟩
      rw [e]
      exact (isClosed_all fun a => isClosed_eq (F4.continuous_mul continuous_id continuous_const)
        (F4.continuous_mul continuous_const continuous_id)).inter
        (isClosed_eq (F4.continuous_mul continuous_id continuous_const)
          (F4.continuous_mul continuous_const continuous_id))
    have e : {p : J × J | ∃ t ∈ torPair q K, p = (t q, t K)} =
        (fun g : F4 => (g q, g K)) '' (torPair q K) := by
      ext p
      exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩⟩
    rw [e]
    exact (h1.isCompact.image (continuous_orbit q K)).isClosed
  -- the orbit is open in the fiber
  obtain ⟨V, hV, hV0, hV1⟩ := fiber_local hq hK h hr
  let U : Set (J × J) := ⋃ t : torPair q K, {p | ((t : F4)⁻¹ p.1, (t : F4)⁻¹ p.2) ∈ V}
  have hU : IsOpen U := isOpen_iUnion fun t => hV.preimage
    (((F4.toCLM (t : F4)⁻¹).continuous.comp continuous_fst).prodMk
      ((F4.toCLM (t : F4)⁻¹).continuous.comp continuous_snd))
  have hUF : ∀ p ∈ fiberPair q K, p ∈ U → ∃ t ∈ torPair q K, p = (t q, t K) := by
    intro p hp hpU
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hpU
    obtain ⟨a, ha, rfl⟩ := (combined_fiber p).1 hp
    obtain ⟨b, hb, h1⟩ := hV1 _ ht ((combined_fiber _).2 ⟨(t : F4)⁻¹ * a,
      Subgroup.mul_mem _ (Subgroup.inv_mem _ t.2.2) ha, rfl⟩)
    have h2 : (t : F4)⁻¹ (a q) = b q := congrArg Prod.fst h1
    have h3 : (t : F4)⁻¹ (a K) = b K := congrArg Prod.snd h1
    refine ⟨t * b, Subgroup.mul_mem _ t.2 hb, Prod.ext ?_ ?_⟩
    · change a q = (t : F4) (b q)
      rw [← h2, F4.apply_inv]
    · change a K = (t : F4) (b K)
      rw [← h3, F4.apply_inv]
  have hTU : {p : J × J | ∃ t ∈ torPair q K, p = (t q, t K)} ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    refine Set.mem_iUnion.2 ⟨⟨t, ht⟩, ?_⟩
    change (t⁻¹ (t q), t⁻¹ (t K)) ∈ V
    rwa [F4.inv_apply, F4.inv_apply]
  have hC := connectedComponentIn_subset (fiberPair q K) (q, K)
  have h1 := isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn
    (x := (q, K)) (F := fiberPair q K)) U _ hU hcl.isOpen_compl (fun p _ => by
      by_cases hpU : p ∈ U
      · exact Or.inl hpU
      · exact Or.inr fun h' => hpU (hTU h'))
    (Set.eq_empty_iff_forall_notMem.2 fun p hp => hp.2.2 (hUF p (hC hp.1) hp.2.1))
  rcases h1 with h1 | h1
  · exact fun p hp => hUF p (hC hp) (h1 hp)
  · exact absurd hT0 (h1 (mem_connectedComponentIn h0))

end AlbertPairChannels
