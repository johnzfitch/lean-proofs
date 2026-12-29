/-
"How many points can a rotation separate?", Theorems 1.3, 1.4 and 1.5 and their consequences for
the Jordan algebras `H₃(K)`, `K = ℂ, ℍ, 𝕆`.

A rotation is here an automorphism of `H₃(K)` that is conjugate, by an automorphism, to an element
of the torus of `Rotation.lean`. The paper takes the elements of the identity component of the
automorphism group. By `isRot_iff` in `IdentityComponent.lean` the two are the same; this is the
fact (F1) of Section 8.1, which the paper cites.

The proofs are in the files before this one, for sets of mass distributions; here the sets are the
distributions of the primitive idempotents and those of all unit vectors of `V`.
-/
import RotationSeparation.Rotation

namespace RotationSeparation

open Finset MeasureTheory Filter Topology

variable {K : Alg} {k n : ℕ} {L : ℝ}

/-! ### Rotations and the extremal score -/

/-- A rotation of `H₃(K)`: an automorphism that is conjugate to an element of the torus. -/
def IsRot (g : AutJ K) : Prop := ∃ h : AutJ K, ∃ t ∈ torus K, g = h * torAut K t * h⁻¹

/-- `λ_k(g, x)`, the least eigenvalue of the Gram matrix of `x, g x, …, g^{k-1} x`. -/
noncomputable def lamJ (k : ℕ) (g : AutJ K) (x : H3 K) : ℝ := lamMin (gramJ k g x)

/-- **Definition 1.1**: `Λ_k(L)`, the supremum of `λ_k(g, p)` over the rotations `g` with
`Δ(g) ≤ L` and the primitive idempotents `p`. -/
noncomputable def LamJ (K : Alg) (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ g : AutJ K, ∃ p : H3 K, IsRot g ∧ IsPrimIdem p ∧ defectJ g ≤ L ∧
    l = lamJ k g (xhat p)}

/-- `Λ'_k(L)` of Proposition 11.1: the same with an arbitrary unit vector of `V`. -/
noncomputable def LamV (K : Alg) (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ g : AutJ K, ∃ x : H3 K, IsRot g ∧ IsUnitV x ∧ defectJ g ≤ L ∧ l = lamJ k g x}

/-- **Definition 6.1**: `E_n(K)`, the supremum of `κ_n(μ_{u,p})` over the unit vectors `u` of the
torus and the primitive idempotents `p` of `H₃(K)`. -/
noncomputable def EJ (K : Alg) (n : ℕ) : ℝ :=
  sSup {r | ∃ u ∈ torus K, ∃ p : H3 K, nsq u = 1 ∧ IsPrimIdem p ∧
    r = kappa n (nu (massV (xhat p)) u)}

/-- `E'_n(K)` of Proposition 11.1. -/
noncomputable def EV (K : Alg) (n : ℕ) : ℝ :=
  sSup {r | ∃ u ∈ torus K, ∃ x : H3 K, nsq u = 1 ∧ IsUnitV x ∧ r = kappa n (nu (massV x) u)}

lemma isRot_torAut {t : Fin 4 → ℝ} (ht : t ∈ torus K) : IsRot (torAut K t) :=
  ⟨1, t, ht, by simp⟩

lemma IsUnitV.map {x : H3 K} (hx : IsUnitV x) (g : AutJ K) : IsUnitV (g x) :=
  ⟨by rw [mem_VJ, AutJ.tr_map]; exact hx.1, by rw [AutJ.ip_map]; exact hx.2⟩

/-- The Gram matrix of a rotation is the Toeplitz matrix of the spectral measure of the point in the
eigenplanes of the rotation. -/
lemma gramJ_isRot (h : AutJ K) (t : Fin 4 → ℝ) {x : H3 K} (hx : IsUnitV x) (k : ℕ) :
    gramJ k (h * torAut K t * h⁻¹) x = toep k (nu (massV (h⁻¹ x)) t) := by
  have h1 := gramJ_conj k (torAut K t) h (h⁻¹ x)
  rw [AutJ.apply_inv] at h1
  rw [h1, gramJ_torAut k t (hx.map h⁻¹)]

theorem LamJ_eq (K : Alg) (k : ℕ) (L : ℝ) : LamJ K k L = LamS K (idemMass K) k L := by
  refine congrArg sSup (Set.ext fun l => ⟨?_, ?_⟩)
  · rintro ⟨_, p, ⟨h, t, ht, rfl⟩, hp, hd, rfl⟩
    rw [defectJ_conj, defectJ_torAut] at hd
    refine ⟨t, ht, _, ⟨h⁻¹ p, hp.map _, rfl⟩, hd, ?_⟩
    rw [lamJ, gramJ_isRot h t (isUnitV_xhat hp), xhat_map]
  · rintro ⟨t, ht, _, ⟨p, hp, rfl⟩, hd, rfl⟩
    refine ⟨torAut K t, p, isRot_torAut ht, hp, by rwa [defectJ_torAut], ?_⟩
    rw [lamJ, gramJ_torAut k t (isUnitV_xhat hp)]

theorem EJ_eq (K : Alg) (n : ℕ) : EJ K n = ES K (idemMass K) n := by
  refine congrArg sSup (Set.ext fun l => ⟨?_, ?_⟩)
  · rintro ⟨u, hu, p, h1, hp, rfl⟩
    exact ⟨u, hu, _, ⟨p, hp, rfl⟩, h1, rfl⟩
  · rintro ⟨u, hu, _, ⟨p, hp, rfl⟩, h1, rfl⟩
    exact ⟨u, hu, p, h1, hp, rfl⟩

/-- Every distribution of masses on the turning planes is that of a unit vector of `V`. -/
lemma exists_massV {m : Pl → ℝ} (hm : IsMass K m) : ∃ x : H3 K, IsUnitV x ∧ massV x = m := by
  set r := √((1 - ∑ w, m w) / 2) with hr
  have hr2 : r ^ 2 = (1 - ∑ w, m w) / 2 := Real.sq_sqrt (by linarith [hm.sum_le])
  have hz : ∀ w ∉ planes K, ((√(m w / 2) : ℝ) : ℂ) = 0 := fun w hw => by
    rw [hm.supp w hw]; simp
  set x : H3 K := elt ![r, -r, 0] (fun w => ((√(m w / 2) : ℝ) : ℂ)) hz with hx
  have hx1 : x.1 = bld ![r, -r, 0] (fun w => ((√(m w / 2) : ℝ) : ℂ)) := rfl
  have hd : dg x.1 = ![r, -r, 0] := by rw [hx1, dg_bld]
  have hc : ∀ w, co w x.1 = ((√(m w / 2) : ℝ) : ℂ) := fun w => by rw [hx1, co_bld]
  have hmass : massV x = m := funext fun w => by
    rw [massV, hc, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith [hm.nonneg w])]; ring
  refine ⟨x, ⟨?_, ?_⟩, hmass⟩
  · rw [mem_VJ, tr_eq, hd]; simp [Fin.sum_univ_three]
  · rw [ip_self, hd]
    change _ + ∑ w, massV x w = 1
    rw [hmass]
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    linarith

lemma massV_mem {x : H3 K} (hx : IsUnitV x) : massV x ∈ allMass K := isMass_massV hx

theorem LamV_eq (K : Alg) (k : ℕ) (L : ℝ) : LamV K k L = LamS K (allMass K) k L := by
  refine congrArg sSup (Set.ext fun l => ⟨?_, ?_⟩)
  · rintro ⟨_, x, ⟨h, t, ht, rfl⟩, hx, hd, rfl⟩
    rw [defectJ_conj, defectJ_torAut] at hd
    exact ⟨t, ht, _, massV_mem (hx.map h⁻¹), hd, by rw [lamJ, gramJ_isRot h t hx]⟩
  · rintro ⟨t, ht, m, hm, hd, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_massV hm
    exact ⟨torAut K t, x, isRot_torAut ht, hx, by rwa [defectJ_torAut],
      by rw [lamJ, gramJ_torAut k t hx]⟩

theorem EV_eq (K : Alg) (n : ℕ) : EV K n = ES K (allMass K) n := by
  refine congrArg sSup (Set.ext fun l => ⟨?_, ?_⟩)
  · rintro ⟨u, hu, x, h1, hx, rfl⟩
    exact ⟨u, hu, _, massV_mem hx, h1, rfl⟩
  · rintro ⟨u, hu, m, hm, h1, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_massV hm
    exact ⟨u, hu, x, h1, hx, rfl⟩

/-! ### The three theorems of Section 1 -/

/-- **Theorem 1.3 (Chebyshev bound)** on `H₃(K)`, for `k = n + 1 ≥ 2` points: at the defect
`Δ_φ`, `0 ≤ φ ≤ π/2`, `Λ_{n+1} ≤ B_{n+1} = 1 / ⟨T_n (sin α / sin φ)²⟩`. The closed forms of `B_2`,
`B_3` and `B_4` are `B_one`, `B_two` and `B_three`. -/
theorem chebyshev_bound (K : Alg) (hn : 1 ≤ n) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamJ K (n + 1) (Dref K.d φ) ≤ B n φ := by
  rw [LamJ_eq]; exact (idemMass_isIdemMass K).toMassSet.chebyshev hn hφ

/-- Theorem 1.3 as a function of `L`: `Λ_k(L) ≤ B_k(L)` for `0 ≤ L ≤ Δ_{π/2}`. -/
theorem chebyshev_bound' (K : Alg) (hk : 2 ≤ k) (hL : L ∈ Set.Icc 0 (Dref K.d (Real.pi / 2))) :
    LamJ K k L ≤ B (k - 1) (phiL K.d L) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h1, h2⟩ := phiL_spec hL
  have := chebyshev_bound K (n := n) (by omega) h1
  rwa [h2] at this

/-- Theorem 1.3 for one rotation and one point. -/
theorem lamJ_le_B {g : AutJ K} (hg : IsRot g) {x : H3 K} (hx : IsUnitV x) (hn : 1 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (hd : defectJ g ≤ Dref K.d φ) :
    lamJ (n + 1) g x ≤ B n φ := by
  obtain ⟨h, t, ht, rfl⟩ := hg
  rw [defectJ_conj, defectJ_torAut] at hd
  rw [lamJ, gramJ_isRot h t hx]
  exact lamMin_nu_le_B (isMass_massV (hx.map h⁻¹)) hn hφ hd

/-- **Theorem 1.4 (Three points)** on `H₃(K)`: `Λ_3 = min {1, B_3}` for `0 ≤ φ_L ≤ π/2`. -/
theorem three_points (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamJ K 3 (Dref K.d φ) = min 1 (B 2 φ) := by
  rw [LamJ_eq]; exact (idemMass_isIdemMass K).three_points hφ

/-- Theorem 1.4, second sentence: the minimum is `B_3(L)` exactly when `L ≤ Δ_{π/3}`. -/
theorem three_points_min_iff (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    min 1 (B 2 φ) = B 2 φ ↔ Dref K.d φ ≤ Dref K.d (Real.pi / 3) := by
  have hpi := Real.pi_pos
  rw [min_eq_right_iff, B_two_le_one_iff hφ]
  exact ((strictMonoOn_Dref K.d).le_iff_le hφ ⟨by positivity, by linarith⟩).symm

/-- Theorem 1.4, third sentence: `Δ_{π/3} = (d + 3) / (3 d + 2)` is the least defect at which three
points can be orthonormal. -/
theorem least_defect_three (K : Alg) :
    IsLeast {L | ∃ g : AutJ K, ∃ p : H3 K, IsRot g ∧ IsPrimIdem p ∧ defectJ g = L ∧
      gramJ 3 g (xhat p) = 1} (((K.d : ℝ) + 3) / (3 * K.d + 2)) := by
  obtain ⟨⟨t, ht, _, ⟨p, hp, rfl⟩, hd, h1⟩, h2⟩ := (idemMass_isIdemMass K).least_defect_three
  refine ⟨⟨torAut K t, p, isRot_torAut ht, hp, by rw [defectJ_torAut, hd], ?_⟩, ?_⟩
  · rw [gramJ_torAut 3 t (isUnitV_xhat hp), h1]
  · rintro _ ⟨_, q, ⟨h, s, hs, rfl⟩, hq, rfl, h3⟩
    rw [gramJ_isRot h s (isUnitV_xhat hq), xhat_map] at h3
    exact h2 ⟨s, hs, _, ⟨_, hq.map _, rfl⟩, by rw [defectJ_conj, defectJ_torAut], h3⟩

/-- **Theorem 1.5 (Small defect)** on `H₃(K)`: `Λ_k(L) / B_k(L)` has a limit as `L → 0`; it is
`3/4` for `k = 2`, `1` for `k = 3, 4`, and less than `1` for `k ≥ 5`. -/
theorem small_defect (K : Alg) (hk : 2 ≤ k) :
    ∃ s, Tendsto (fun L => LamJ K k L / B (k - 1) (phiL K.d L)) (𝓝[>] 0) (𝓝 s) ∧
      (k = 2 → s = 3 / 4) ∧ (k = 3 ∨ k = 4 → s = 1) ∧ (5 ≤ k → s < 1) := by
  simp only [LamJ_eq]; exact (idemMass_isIdemMass K).small_defect hk

/-! ### Sections 6 to 9 on `H₃(K)` -/

/-- **Proposition 6.6 / 8.4 (Small-defect limit)**, first formula: with `n = k - 1`,
`Λ_{n+1}(L) = (4 N L / (d + 4))^n (E_n + R) / C(2n, n)`, `N = 3d + 2`, `|R| ≤ C L`. For `d = 2` the
base is `16 L / 3`. -/
theorem small_defect_asymp (K : Alg) (hn : 1 ≤ n) : ∃ C : ℝ, ∃ L₀ > 0, ∀ L, 0 < L → L < L₀ →
    ∃ R, |R| ≤ C * L ∧
      LamJ K (n + 1) L = (4 * K.n * L / (K.d + 4)) ^ n * (EJ K n + R) / n.centralBinom := by
  simp only [LamJ_eq, EJ_eq]; exact (idemMass_isIdemMass K).toMassSet.asymp hn

/-- **Proposition 6.6 / 8.4**, second formula: `Λ_{n+1}(L) / B_{n+1}(L) → 4^{n-1} E_n(K)`. -/
theorem small_defect_ratio (K : Alg) (hn : 1 ≤ n) :
    Tendsto (fun L => LamJ K (n + 1) L / B n (phiL K.d L)) (𝓝[>] 0)
      (𝓝 (4 ^ (n - 1) * EJ K n)) := by
  simp only [LamJ_eq, EJ_eq]; exact (idemMass_isIdemMass K).toMassSet.tendsto_ratio hn

/-- **Lemma 7.3 (Attainment)**: `E_n(K)` is a maximum. -/
theorem EJ_attained (K : Alg) (n : ℕ) : ∃ u ∈ torus K, nsq u = 1 ∧ ∃ p : H3 K, IsPrimIdem p ∧
    EJ K n = kappa n (nu (massV (xhat p)) u) := by
  obtain ⟨u, hu, h1, _, ⟨p, hp, rfl⟩, h⟩ := (idemMass_isIdemMass K).toMassSet.ES_attained n
  exact ⟨u, hu, h1, p, hp, by rw [EJ_eq, h]⟩

/-- **Proposition 7.5 (Dichotomy)**, for all three algebras: `E_n(K) ≤ 4^{1-n}`, with equality
exactly for `n = 2, 3`; and `E_1(K) = 3/4` (**Lemma 7.4**, **Proposition 8.6**). -/
theorem dichotomy (K : Alg) :
    (∀ n : ℕ, 1 ≤ n → EJ K n ≤ 4 ^ (1 - (n : ℤ))) ∧
      (∀ n : ℕ, 1 ≤ n → (EJ K n = 4 ^ (1 - (n : ℤ)) ↔ n = 2 ∨ n = 3)) ∧ EJ K 1 = 3 / 4 := by
  simp only [EJ_eq]; exact (idemMass_isIdemMass K).dichotomy

/-- **Proposition 8.6** (for `K = ℂ` Lemma 7.4): `E_1(K) = 3/4`. -/
theorem EJ_one (K : Alg) : EJ K 1 = 3 / 4 := (dichotomy K).2.2

/-- **Proposition 9.1 (Four or more points at a positive defect)**, `k = n + 1 ≥ 4`:
`Λ_k(L) < B_k(L)` for `0 < L ≤ Δ_{π/2}`. -/
theorem four_plus (K : Alg) (hn : 3 ≤ n) {φ : ℝ} (hφ : φ ∈ Set.Ioc 0 (Real.pi / 2)) :
    LamJ K (n + 1) (Dref K.d φ) < B n φ := by
  rw [LamJ_eq]; exact (idemMass_isIdemMass K).toMassSet.four_plus hn hφ

lemma sub_mono : Alg.C.sub ≤ Alg.H.sub ∧ Alg.H.sub ≤ Alg.O.sub :=
  ⟨fun _ hx => mem_sub_H.2 (mem_sub_C.1 hx).1, fun _ _ => trivial⟩

lemma EJ_mono_aux {K K' : Alg} (hsub : K.sub ≤ K'.sub) (ht : torus K ⊆ torus K') (n : ℕ) :
    EJ K n ≤ EJ K' n := by
  obtain ⟨u, hu, h1, p, hp, he⟩ := EJ_attained K n
  have hS := (idemMass_isIdemMass K').toMassSet
  set p' : H3 K' := ⟨p.1, p.2.1, fun i j => hsub (p.2.2 i j)⟩ with hp'
  have h2 : IsPrimIdem p' := by
    have h := congrArg Subtype.val hp.1
    exact ⟨Subtype.ext h, hp.2⟩
  have h3 : massV (xhat p') = massV (xhat p) := funext fun w => by
    rw [massV_xhat, massV_xhat]
  rw [he, ← h3, EJ_eq]
  exact hS.le_ES (ht hu) h1 ⟨p', h2, rfl⟩

/-- **Proposition 9.2 (Monotonicity in `K`)**: `E_n(ℂ) ≤ E_n(ℍ) ≤ E_n(𝕆)`. -/
theorem EJ_mono (n : ℕ) : EJ .C n ≤ EJ .H n ∧ EJ .H n ≤ EJ .O n :=
  ⟨EJ_mono_aux sub_mono.1 (fun _ h => h.1) n, EJ_mono_aux sub_mono.2 (fun _ _ => trivial) n⟩

/-- **Proposition 9.3 (Long orbits)**: `E_n(K) = 0` for `n ≥ 3 d + 1`. -/
theorem long_orbits (K : Alg) (hn : 3 * K.d + 1 ≤ n) : EJ K n = 0 := by
  rw [EJ_eq]; exact (idemMass_isIdemMass K).toMassSet.long_orbits hn

/-- Proposition 9.3: the share is `0` for `k ≥ 3 d + 2` points, for example for `k ≥ 8` on
`H₃(ℂ)`. -/
theorem long_orbits_share (K : Alg) (hk : K.n ≤ k) :
    Tendsto (fun L => LamJ K k L / B (k - 1) (phiL K.d L)) (𝓝[>] 0) (𝓝 0) := by
  simp only [LamJ_eq]; exact (idemMass_isIdemMass K).toMassSet.long_orbits_share hk

/-! ### Proposition 11.1 -/

/-- **Proposition 11.1 (An arbitrary unit vector)**: Theorem 1.3 for `Λ'_k`. -/
theorem chebyshev_boundV (K : Alg) (hn : 1 ≤ n) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamV K (n + 1) (Dref K.d φ) ≤ B n φ := by
  rw [LamV_eq]; exact (massSet_allMass K).chebyshev hn hφ

/-- Proposition 11.1: Proposition 8.4 for `Λ'_k` and `E'_n(K)`. -/
theorem small_defectV (K : Alg) (hn : 1 ≤ n) :
    (∃ C : ℝ, ∃ L₀ > 0, ∀ L, 0 < L → L < L₀ → ∃ R, |R| ≤ C * L ∧
      LamV K (n + 1) L = (4 * K.n * L / (K.d + 4)) ^ n * (EV K n + R) / n.centralBinom) ∧
    Tendsto (fun L => LamV K (n + 1) L / B n (phiL K.d L)) (𝓝[>] 0)
      (𝓝 (4 ^ (n - 1) * EV K n)) := by
  simp only [LamV_eq, EV_eq]
  exact ⟨(massSet_allMass K).asymp hn, (massSet_allMass K).tendsto_ratio hn⟩

/-- Proposition 11.1: the share `4^{n-1} E'_n(K)` is `1` for `n = 1, 2, 3` and less than `1` for
`n ≥ 4`. -/
theorem EV_share (K : Alg) : (∀ n : ℕ, n = 1 ∨ n = 2 ∨ n = 3 → 4 ^ (n - 1) * EV K n = 1) ∧
    ∀ n : ℕ, 4 ≤ n → 4 ^ (n - 1) * EV K n < 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := ES_allMass K
  simp only [EV_eq]
  refine ⟨?_, fun n hn => ?_⟩
  · rintro n (rfl | rfl | rfl)
    · rw [h1]; norm_num
    · rw [h2]; norm_num
    · rw [h3]; norm_num
  · have h5 := h4 n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h6 : (4 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = (4 ^ m)⁻¹ := by
      rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [h6] at h5
    rw [Nat.add_sub_cancel]
    calc (4 : ℝ) ^ m * ES K (allMass K) (m + 1) < 4 ^ m * (4 ^ m)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)

/-- Proposition 11.1: for two points `Λ'_2(L) = min {1, B_2(L)}` at every defect up to
`Δ_{π/2}`. -/
theorem two_pointsV (K : Alg) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamV K 2 (Dref K.d φ) = min 1 (B 1 φ) := by
  rw [LamV_eq]; exact two_points_allMass K hφ

end RotationSeparation
