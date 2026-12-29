/-
"The Shadow Line", Definition 2.1, the sentences on horocycles: the centre `p_∞` is the only ideal
endpoint, the curvatures are constant, and the geodesic curvature is 1 for the horocycles of a
totally real `ℝH²` and 2 for those of a complex line `ℂH¹`.

The definition of a horocycle, `IsHorocycle`, is in `ShadowLine/HelixHorocycle.lean`. Idea of the
proof that the centre `p` is the endpoint (`IsHorocycle.tendsToIdeal`): let `N = U(s₀) - 1 ≠ 0` for
the one-parameter group `U`. `N` moves the point `γ(0)`, since a unipotent isometry with a fixed
point in `ℂHⁿ` is the identity (`eq_one_of_fix`). So a power of `N` maps the curve to a curve
`u + k e` with `e ≠ 0`, and the curve is not bounded. On a horosphere centred at `p` every curve
that leaves all bounded sets converges to `p` (`tendsToIdeal_of_norm`).
-/
import ShadowLine.LieHypersurface
import ShadowLine.ReebFlow
import ShadowLine.SolvableGroup

namespace ShadowLine

open Complex ComplexConjugate Filter Topology Matrix

variable {n m : ℕ}

/-! ### The ideal endpoint of a horocycle -/

lemma norm_le_zero_coord {w : Fin (n + 1) → ℂ} (hw : form w w = -1) (i : Fin (n + 1)) :
    ‖w i‖ ≤ ‖w 0‖ := by
  rw [form_self] at hw
  have h1 : (-‖w 0‖ ^ 2 + ∑ i : Fin n, ‖w i.succ‖ ^ 2 : ℝ) = -1 := by exact_mod_cast hw
  refine Fin.cases le_rfl (fun j => ?_) i
  have h2 := Finset.single_le_sum (f := fun i : Fin n => ‖w i.succ‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2

lemma form_sub_left (x y z : Fin (n + 1) → ℂ) : form (x - y) z = form x z - form y z := by
  rw [← form_conj, form_sub_right, map_sub, form_conj, form_conj]

lemma null_zero_coord {p : Fin (n + 1) → ℂ} (hp0 : p ≠ 0) (hp : form p p = 0) : p 0 ≠ 0 := by
  intro h
  rw [form_self, h, norm_zero] at hp
  have h1 : (-0 ^ 2 + ∑ i : Fin n, ‖p i.succ‖ ^ 2 : ℝ) = 0 := by exact_mod_cast hp
  rw [zero_pow two_ne_zero, neg_zero, zero_add,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h1
  refine hp0 (funext fun i => Fin.cases h (fun i => ?_) i)
  simpa using h1 i (Finset.mem_univ i)

/-- A curve on a horosphere centred at `p` that leaves every bounded set converges to `p`. -/
lemma tendsToIdeal_of_norm {γ : ℝ → Fin (n + 1) → ℂ} {l : Filter ℝ} {p : Fin (n + 1) → ℂ} {κ : ℝ}
    (hγ : ∀ s, form (γ s) (γ s) = -1) (hp0 : p ≠ 0) (hp : form p p = 0)
    (hκ : ∀ s, ‖form p (γ s)‖ = κ) (h : Tendsto (fun s => ‖γ s 0‖) l atTop) :
    TendsToIdeal γ l p := by
  have hp1 := null_zero_coord hp0 hp
  have hw0 : ∀ s, γ s 0 ≠ 0 := fun s h0 => by
    have h1 : γ s = 0 := funext fun i => by
      simpa [h0] using norm_le_zero_coord (hγ s) i
    have h2 := hγ s
    rw [h1] at h2; simp [form] at h2
  refine ⟨hp0, hp, fun s => p 0 / γ s 0, ?_⟩
  set x : ℝ → Fin (n + 1) → ℂ := fun s => (p 0 / γ s 0) • γ s with hx
  have hx0 : ∀ s, (x s - p) 0 = 0 := fun s => by
    simp only [hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ (hw0 s), sub_self]
  -- the sum of the squares of the other coordinates of the difference
  have hsum : ∀ s, ∑ i : Fin n, ‖(x s - p) i.succ‖ ^ 2 ≤
      2 * (‖p 0‖ * κ) * ‖γ s 0‖⁻¹ := fun s => by
    have h1 := form_self (x s - p)
    rw [hx0, norm_zero] at h1
    have h2 : form (x s - p) (x s - p) = -(‖p 0 / γ s 0‖ ^ 2 : ℝ) -
        ((2 * (form p (x s)).re : ℝ) : ℂ) := by
      have h3 : form (x s) (x s) = -(‖p 0 / γ s 0‖ ^ 2 : ℝ) := by
        simp only [hx]
        rw [form_smul_left, form_smul_right, hγ, ← mul_assoc, conj_mul']; push_cast; ring
      have h4 : form (x s) p = conj (form p (x s)) := (form_conj _ _).symm
      have h5 := add_conj (form p (x s))
      rw [form_sub_right, form_sub_left, form_sub_left, hp, h3, h4]
      linear_combination -h5
    have h3 : (∑ i : Fin n, ‖(x s - p) i.succ‖ ^ 2) = -‖p 0 / γ s 0‖ ^ 2 -
        2 * (form p (x s)).re := by
      rw [h2] at h1
      have : (-‖p 0 / γ s 0‖ ^ 2 - 2 * (form p (x s)).re : ℝ) =
        (-0 ^ 2 + ∑ i : Fin n, ‖(x s - p) i.succ‖ ^ 2 : ℝ) := by exact_mod_cast h1
      linarith
    have h4 : ‖form p (x s)‖ = ‖p 0‖ * κ * ‖γ s 0‖⁻¹ := by
      simp only [hx]
      rw [form_smul_right, norm_mul, hκ, norm_div]; ring
    have h5 := (abs_le.1 (abs_re_le_norm (form p (x s)))).1
    rw [h3]
    have h6 := sq_nonneg ‖p 0 / γ s 0‖
    rw [h4] at h5
    linarith
  have hlim : Tendsto (fun s => 2 * (‖p 0‖ * κ) * ‖γ s 0‖⁻¹) l (𝓝 0) := by
    simpa using h.inv_tendsto_atTop.const_mul (2 * (‖p 0‖ * κ))
  have hsub : Tendsto (fun s => x s - p) l (𝓝 0) := tendsto_pi_nhds.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hx0]; exact tendsto_const_nhds
    · have h1 : Tendsto (fun s => ‖(x s - p) j.succ‖ ^ 2) l (𝓝 0) :=
        squeeze_zero (fun s => sq_nonneg _) (fun s => (Finset.single_le_sum
          (f := fun i : Fin n => ‖(x s - p) i.succ‖ ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ j)).trans (hsum s)) hlim
      have h2 := h1.sqrt
      rw [Real.sqrt_zero] at h2
      refine tendsto_zero_iff_norm_tendsto_zero.2 (h2.congr fun s => ?_)
      rw [Real.sqrt_sq (norm_nonneg _)]
  simpa using hsub.add_const p

/-- A unipotent matrix that preserves the form and fixes a point of `ℂHⁿ` is the identity. -/
lemma eq_one_of_fix {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hM : ∀ v w, form (M *ᵥ v) (M *ᵥ w) = form v w) (hN : IsNilpotent (M - 1))
    {v : Fin (n + 1) → ℂ} (hv : form v v = -1) (hMv : M *ᵥ v = v) : M = 1 := by
  by_contra h1
  have h0 : M - 1 ≠ 0 := sub_ne_zero.2 h1
  -- a vector `x` with `N x ≠ 0` and `N² x = 0`
  obtain ⟨d, hd, hd'⟩ : ∃ d, (M - 1) ^ (d + 1) = 0 ∧ (M - 1) ^ d ≠ 0 := by
    classical
    have h2 := Nat.find_spec hN
    have h3 : Nat.find hN ≠ 0 := fun h => by
      rw [h, pow_zero] at h2; exact one_ne_zero h2
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h3
    exact ⟨d, (congrArg ((M - 1) ^ ·) hd).symm.trans h2, Nat.find_min hN (by omega)⟩
  have hd1 : d ≠ 0 := fun h => by rw [h, zero_add, pow_one] at hd; exact h0 hd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd1
  obtain ⟨y, hy⟩ : ∃ y, (M - 1) ^ (j + 1) *ᵥ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hd' (Matrix.ext_of_mulVec_single fun i => by rw [h, zero_mulVec])
  set x := (M - 1) ^ j *ᵥ y with hx
  set e := (M - 1) *ᵥ x with he
  have he0 : e ≠ 0 := by rwa [he, hx, mulVec_mulVec, ← pow_succ']
  have hNe : (M - 1) *ᵥ e = 0 := by
    rw [he, hx, mulVec_mulVec, mulVec_mulVec, mul_assoc, ← pow_succ', ← pow_succ', hd,
      zero_mulVec]
  have hMx : M *ᵥ x = x + e := by rw [he, sub_mulVec, one_mulVec]; abel
  have hMe : M *ᵥ e = e := by rw [sub_mulVec, one_mulVec, sub_eq_zero] at hNe; exact hNe
  -- `e` is null and orthogonal to `v`
  have h2 := hM x e
  rw [hMx, hMe, form_add_left] at h2
  have h3 := hM v x
  rw [hMv, hMx, form_add_right] at h3
  exact he0 (eq_zero_of_null hv (by linear_combination h3) (by linear_combination h2))

/-- **Definition 2.1**: a horocycle with the centre `p` has `p` as its ideal endpoint in both
directions. -/
theorem IsHorocycle.tendsToIdeal {p : Fin (n + 1) → ℂ} {γ : ℝ → Fin (n + 1) → ℂ}
    (h : IsHorocycle p γ) (h0 : form (γ 0) (γ 0) = -1) :
    TendsToIdeal γ atTop p ∧ TendsToIdeal γ atBot p := by
  have hhoro := h.horosphere h0
  obtain ⟨⟨hp0, hp⟩, U, hadd, hcont, ⟨s₀, hs₀⟩, hnil, -, hU, hUp, hγ⟩ := h
  set v := γ 0 with hv
  have hU0 : U 0 = 1 := by
    have h1 := hadd 0 0
    rw [add_zero] at h1
    have h2 : IsUnit (U 0) := by
      have h3 := (hnil 0).isUnit_one_add
      rwa [add_sub_cancel] at h3
    exact (h2.mul_eq_left.1 h1.symm)
  have hpt : ∀ s, form (γ s) (γ s) = -1 := fun s => by
    obtain ⟨b, hb⟩ := hhoro
    exact (hb s).1
  have hs0 : s₀ ≠ 0 := fun h => hs₀ (by rw [h, hU0])
  set N := U s₀ - 1 with hN
  -- the vectors `u` and `e` with `N u = e`, `N e = 0`
  have hNv : N *ᵥ v ≠ 0 := fun h1 => hs₀ (eq_one_of_fix (hU s₀) (hnil s₀) h0 (by
    rw [hN, sub_mulVec, one_mulVec, sub_eq_zero] at h1; exact h1))
  obtain ⟨d, hd, hd'⟩ : ∃ d, N ^ (d + 2) *ᵥ v = 0 ∧ N ^ (d + 1) *ᵥ v ≠ 0 := by
    classical
    have hex : ∃ d, N ^ d *ᵥ v = 0 := by
      obtain ⟨d, hd⟩ := hnil s₀
      exact ⟨d, by rw [hN, hd, zero_mulVec]⟩
    have h2 := Nat.find_spec hex
    have h3 : Nat.find hex ≠ 0 := fun h => by
      rw [h, pow_zero, one_mulVec] at h2
      rw [h2] at h0; simp [form] at h0
    have h4 : Nat.find hex ≠ 1 := fun h => by
      rw [h, pow_one] at h2; exact hNv h2
    obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = d + 2 := ⟨Nat.find hex - 2, by omega⟩
    exact ⟨d, by rw [← hd]; exact h2, Nat.find_min hex (by omega)⟩
  set u := N ^ d *ᵥ v with hu
  set e := N ^ (d + 1) *ᵥ v with he
  have hMu : U s₀ *ᵥ u = u + e := by
    have h1 : N *ᵥ u = e := by rw [hu, he, mulVec_mulVec, ← pow_succ']
    rw [hN, sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at h1
    rw [h1, add_comm e u]
  have hMe : U s₀ *ᵥ e = e := by
    have h1 : N *ᵥ e = 0 := by rw [he, mulVec_mulVec, ← pow_succ']; exact hd
    rwa [hN, sub_mulVec, one_mulVec, sub_eq_zero] at h1
  have hinv : ∀ s x, U (-s) *ᵥ U s *ᵥ x = x := fun s x => by
    rw [mulVec_mulVec, ← hadd, neg_add_cancel, hU0, one_mulVec]
  have hk : ∀ k : ℤ, U (k * s₀) *ᵥ u = u + (k : ℂ) • e := fun k => by
    have hke : ∀ k : ℤ, U (k * s₀) *ᵥ e = e := fun k => by
      induction k using Int.induction_on with
      | zero => simp [hU0]
      | succ k ih =>
        push_cast at ih ⊢
        rw [add_mul, one_mul, hadd, ← mulVec_mulVec, hMe, ih]
      | pred k ih =>
        push_cast at ih ⊢
        have h1 : U (-s₀) *ᵥ e = e := by conv_lhs => rw [← hMe, hinv]
        rw [sub_mul, one_mul, sub_eq_add_neg, hadd, ← mulVec_mulVec, h1, ih]
    induction k using Int.induction_on with
    | zero => simp [hU0]
    | succ k ih =>
      have h2 := hke k
      push_cast at ih h2 ⊢
      rw [add_mul, one_mul, hadd, ← mulVec_mulVec, hMu, mulVec_add, ih, h2]; module
    | pred k ih =>
      have h2 := hke (-k)
      push_cast at ih h2 ⊢
      have h1 : U (-s₀) *ᵥ u = u - e := by
        have h3 : U (-s₀) *ᵥ (u + e) = u := by rw [← hMu, hinv]
        have h4 : U (-s₀) *ᵥ e = e := by conv_lhs => rw [← hMe, hinv]
        rw [mulVec_add, h4] at h3
        exact eq_sub_of_add_eq h3
      rw [sub_mul, one_mul, sub_eq_add_neg, hadd, ← mulVec_mulVec, h1, mulVec_sub, ih, h2]; module
  -- the bound of the size of the points from below
  have hcomm : ∀ s, N ^ d *ᵥ U s *ᵥ v = U s *ᵥ u := fun s => by
    have h1 : Commute N (U s) := by
      refine Commute.sub_left ?_ (Commute.one_left _)
      change U s₀ * U s = U s * U s₀
      rw [← hadd, ← hadd, add_comm s₀ s]
    rw [hu, mulVec_mulVec, mulVec_mulVec, (h1.pow_left d).eq]
  let b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℝ := fun A => ∑ i, ∑ j, ‖A i j‖
  have hb0 : ∀ A, 0 ≤ b A := fun A =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hb : ∀ A x, ‖A *ᵥ x‖ ≤ b A * ‖x‖ := fun A x => by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (hb0 A) (norm_nonneg x))).2 fun i => ?_
    calc ‖(A *ᵥ x) i‖ = ‖∑ j, A i j * x j‖ := rfl
      _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖A i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
      _ = (∑ j, ‖A i j‖) * ‖x‖ := by rw [Finset.sum_mul]
      _ ≤ b A * ‖x‖ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (f := fun i => ∑ j, ‖A i j‖) (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
          (Finset.mem_univ i)) (norm_nonneg x)
  have hbc : Continuous fun ρ => b (U ρ) := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hcont.matrix_elem i j).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -|s₀|) (b := |s₀|)).bddAbove_image hbc.continuousOn
  have hB' : ∀ ρ, |ρ| ≤ |s₀| → b (U ρ) ≤ B := fun ρ hρ =>
    hB ⟨ρ, ⟨(abs_le.1 hρ).1, (abs_le.1 hρ).2⟩, rfl⟩
  have hB0 : 0 ≤ B := (hb0 (U 0)).trans (hB' 0 (by rw [abs_zero]; exact abs_nonneg _))
  have hs1 : 0 < |s₀| := abs_pos.2 hs0
  have he1 : 0 < ‖e‖ := norm_pos_iff.2 hd'
  have key : ∀ s, (|s| / |s₀| - 1) * ‖e‖ - ‖u‖ ≤ (B * b (N ^ d) + 1) * ‖γ s 0‖ := fun s => by
    set k := ⌊s / s₀⌋ with hkd
    set ρ := s - k * s₀ with hρ
    have h1 : |s / s₀ - k| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (s / s₀), Int.lt_floor_add_one (s / s₀)]
    have h2 : |ρ| ≤ |s₀| := by
      have : ρ = (s / s₀ - k) * s₀ := by rw [hρ]; field_simp
      rw [this, abs_mul]; nlinarith
    have h3 : |s| / |s₀| - 1 ≤ |(k : ℝ)| := by
      rw [← abs_div]
      have := abs_sub_abs_le_abs_sub (s / s₀) k
      linarith
    have h4 : u + (k : ℂ) • e = U (-ρ) *ᵥ U s *ᵥ u := by
      have h5 : U (k * s₀) = U (-ρ) * U s := by rw [← hadd]; congr 1; rw [hρ]; ring
      rw [← hk, h5, ← mulVec_mulVec]
    have h5 : |(k : ℝ)| * ‖e‖ - ‖u‖ ≤ ‖u + (k : ℂ) • e‖ := by
      have h6 := norm_sub_le (u + (k : ℂ) • e) u
      rw [add_sub_cancel_left, norm_smul] at h6
      rw [norm_intCast] at h6; linarith
    have h6 : ‖U s *ᵥ v‖ ≤ ‖γ s 0‖ := by
      obtain ⟨c, hc, h7⟩ := hγ s
      have h8 : ‖U s *ᵥ v‖ = ‖γ s‖ := by rw [h7, norm_smul, hc, one_mul]
      rw [h8]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (norm_le_zero_coord (hpt s))
    have h7 : ‖U s *ᵥ u‖ ≤ b (N ^ d) * ‖γ s 0‖ := by
      rw [← hcomm]
      exact (hb _ _).trans (mul_le_mul_of_nonneg_left h6 (hb0 _))
    have h8 : ‖u + (k : ℂ) • e‖ ≤ B * (b (N ^ d) * ‖γ s 0‖) := by
      rw [h4]
      exact (hb _ _).trans (mul_le_mul (hB' _ (by rw [abs_neg]; exact h2)) h7 (norm_nonneg _) hB0)
    have h9 : (|s| / |s₀| - 1) * ‖e‖ ≤ |(k : ℝ)| * ‖e‖ := mul_le_mul_of_nonneg_right h3 he1.le
    nlinarith [norm_nonneg (γ s 0)]
  have hD : 0 < B * b (N ^ d) + 1 := by have := mul_nonneg hB0 (hb0 (N ^ d)); linarith
  have hlim : ∀ l : Filter ℝ, Tendsto (fun s : ℝ => |s|) l atTop →
      Tendsto (fun s => ‖γ s 0‖) l atTop := fun l hl => by
    have h1 : Tendsto (fun s : ℝ => ((|s| / |s₀| - 1) * ‖e‖ - ‖u‖) / (B * b (N ^ d) + 1)) l atTop :=
      (tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_right _ _
        (hl.atTop_div_const hs1)).atTop_mul_const he1)).atTop_div_const hD
    refine tendsto_atTop_mono (fun s => ?_) h1
    rw [div_le_iff₀ hD, mul_comm ‖γ s 0‖]
    exact key s
  have hκ : ∀ s, ‖form p (γ s)‖ = ‖form p v‖ := fun s => by
    obtain ⟨c, hc, h7⟩ := hγ s
    have h8 := hU s p v
    rw [hUp] at h8
    rw [h7, form_smul_right, norm_mul, hc, one_mul, h8]
  exact ⟨tendsToIdeal_of_norm hpt hp0 hp hκ (hlim _ tendsto_abs_atTop_atTop),
    tendsToIdeal_of_norm hpt hp0 hp hκ (hlim _ tendsto_abs_atBot_atTop)⟩

/-- **Definition 2.1**: the centre is the only ideal endpoint of a horocycle. -/
theorem IsHorocycle.only_end {p q : Fin (n + 1) → ℂ} {γ : ℝ → Fin (n + 1) → ℂ}
    (h : IsHorocycle p γ) (h0 : form (γ 0) (γ 0) = -1)
    (hq : TendsToIdeal γ atTop q ∨ TendsToIdeal γ atBot q) :
    HasOneIdealEnd γ ∧ ∃ c : ℂ, c ≠ 0 ∧ q = c • p := by
  obtain ⟨h1, h2⟩ := h.tendsToIdeal h0
  exact ⟨⟨p, h1, h2⟩, hq.elim h1.unique h2.unique⟩

/-- **Definition 2.1**: a horocycle has constant curvatures. For each `t` there is an isometry of
`ℂHⁿ` that maps the point with the parameter `s` to the point with the parameter `s + t`, for all
`s`. -/
theorem IsHorocycle.homogeneous {p : Fin (n + 1) → ℂ} {γ : ℝ → Fin (n + 1) → ℂ}
    (h : IsHorocycle p γ) (t : ℝ) : ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, M.det = 1 ∧
      (∀ v w, form (M *ᵥ v) (M *ᵥ w) = form v w) ∧
      ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧ γ (s + t) = c • M *ᵥ γ s := by
  obtain ⟨-, U, hadd, -, -, -, hdet, hU, -, hγ⟩ := h
  refine ⟨U t, hdet t, hU t, fun s => ?_⟩
  obtain ⟨c, hc, h1⟩ := hγ s
  obtain ⟨c', hc', h2⟩ := hγ (s + t)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  refine ⟨c' * c⁻¹, by rw [norm_mul, norm_inv, hc, hc', inv_one, one_mul], ?_⟩
  rw [h2, h1, mulVec_smul, mulVec_mulVec, ← hadd, add_comm t s, smul_smul, mul_assoc,
    inv_mul_cancel₀ hc0, mul_one]

/-! ### The horocycles of the Heisenberg group, and their curvature -/

/-- The generator of the Heisenberg translations by `(sβ, sb)`, `s ∈ ℝ`. -/
noncomputable def heisGen (β : Fin (m + 1) → ℂ) (b : ℝ) :
    Matrix (Fin (m + 2 + 1)) (Fin (m + 2 + 1)) ℂ :=
  LinearMap.toMatrix'
    { toFun := fun z => siegel (hip β (fun j => z j.succ.succ) + b * I * ((z 0 - z 1) / √2))
        (((z 0 - z 1) / √2 : ℂ) • β) 0
      map_add' := fun z w => by
        rw [siegel_add]
        congr 1
        · rw [show (fun j : Fin (m + 1) => (z + w) j.succ.succ) =
            (fun j => z j.succ.succ) + fun j => w j.succ.succ from rfl, hip_add_right]
          simp only [Pi.add_apply]; ring
        · simp only [Pi.add_apply]; module
        · rw [add_zero]
      map_smul' := fun c z => by
        rw [RingHom.id_apply, siegel_smul]
        congr 1
        · rw [show (fun j : Fin (m + 1) => (c • z) j.succ.succ) =
            c • fun j => z j.succ.succ from rfl, hip_smul_right]
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        · simp only [Pi.smul_apply, smul_eq_mul]; module
        · rw [mul_zero] }

lemma heisGen_siegel (β : Fin (m + 1) → ℂ) (b : ℝ) (U W : ℂ) (Z : Fin (m + 1) → ℂ) :
    heisGen β b *ᵥ siegel U Z W = siegel (hip β Z + b * I * W) (W • β) 0 := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  have e0 : siegel U Z W 0 = (U + W) / √2 := rfl
  have e1 : siegel U Z W 1 = (U - W) / √2 := rfl
  have e2 : (fun j : Fin (m + 1) => siegel U Z W j.succ.succ) = Z := rfl
  have e4 : ((U + W) / √2 - (U - W) / √2) / √2 = W := by
    field_simp; rw [h2]; ring
  rw [heisGen, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, e0, e1, e2, e4]

lemma siegel_zero : siegel 0 (0 : Fin (m + 1) → ℂ) 0 = 0 := by
  have h := siegel_smul 0 0 0 (0 : Fin (m + 1) → ℂ)
  rwa [zero_smul, zero_smul, zero_mul, eq_comm] at h

/-- **Definition 2.1**: the orbits of the one-parameter groups `s ↦ (sβ, sb)` of the Heisenberg
group are horocycles with the centre `p_∞`. -/
theorem heis_horocycle {β : Fin (m + 1) → ℂ} {b : ℝ} (h : β ≠ 0 ∨ b ≠ 0)
    (z : Fin (m + 2 + 1) → ℂ) : IsHorocycle pInf fun s : ℝ => an 0 ((s : ℂ) • β) (s * b) z := by
  have h2 : ∀ (U W : ℂ) (Z : Fin (m + 1) → ℂ), heisGen β b *ᵥ heisGen β b *ᵥ siegel U Z W =
      siegel (W * nsq β) 0 0 := fun U W Z => by
    rw [heisGen_siegel, heisGen_siegel, hip_smul_right, hip_self, zero_smul, mul_zero, add_zero]
  refine isHorocycle_unip (N := heisGen β b) ?_ ?_ ?_ pInf_null.1 pInf_null.2 ?_ ?_
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨U, Z, W, hz⟩ := siegel_surj (Pi.single i 1 : Fin (m + 2 + 1) → ℂ)
    rw [pow_succ', sq, ← mulVec_mulVec, ← mulVec_mulVec, hz, h2, heisGen_siegel, zero_mulVec,
      AN.hip_zero_right, zero_smul, mul_zero, add_zero, siegel_zero]
  · intro h0
    have h1 := heisGen_siegel β b 0 1 0
    rw [h0, zero_mulVec, AN.hip_zero_right, zero_add, mul_one, one_smul, ← siegel_zero] at h1
    obtain ⟨h3, h4, -⟩ := siegel_inj h1
    rcases h with h | h
    · exact h h4.symm
    · have := mul_eq_zero.1 h3.symm
      simp [h] at this
  · intro v w
    obtain ⟨U, Z, W, rfl⟩ := siegel_surj v
    obtain ⟨U', Z', W', rfl⟩ := siegel_surj w
    rw [heisGen_siegel, heisGen_siegel, form_siegel, form_siegel, hip_smul_left, hip_smul_right]
    simp only [map_add, map_mul, conj_ofReal, conj_I, hip_conj, map_zero]
    ring
  · rw [pInf, heisGen_siegel, AN.hip_zero_right, zero_smul, mul_zero, add_zero, siegel_zero]
  · intro s
    obtain ⟨U, Z, W, rfl⟩ := siegel_surj z
    refine ⟨1, norm_one, ?_⟩
    have h0 : an 0 (((0 : ℝ) : ℂ) • β) (0 * b) (siegel U Z W) = siegel U Z W := by
      rw [ofReal_zero, zero_smul, zero_mul]; exact AN.act_one _
    rw [h0, one_smul, unip_mulVec, h2, heisGen_siegel, an_siegel, siegel_smul, siegel_smul,
      siegel_add, siegel_add, nsq_ofReal_smul, hip_smul_left, conj_ofReal, neg_zero, Real.exp_zero]
    congr 1
    · push_cast; ring
    · rw [ofReal_one, one_mul, smul_smul, smul_smul, smul_zero, add_zero, mul_comm W]
    · rw [ofReal_one]; ring

/-- The curve with the lift `γ` has unit speed, and the covariant derivative of its unit tangent
vector has the length `κ`: `κ` is the geodesic curvature of the curve in `ℂHⁿ`. -/
def HasCurvature (γ : ℝ → Fin (n + 1) → ℂ) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ γ' T' : ℝ → Fin (n + 1) → ℂ, (∀ s, HasDerivAt γ (γ' s) s) ∧
    (∀ s, HasDerivAt (fun s => hor (γ s) (γ' s)) (T' s) s) ∧
    (∀ s, cmet (γ s) (γ' s) (γ' s) = 1) ∧
    ∀ s, form (covLift (γ s) (γ' s) (hor (γ s) (γ' s)) (T' s))
      (covLift (γ s) (γ' s) (hor (γ s) (γ' s)) (T' s)) = ((κ ^ 2 : ℝ) : ℂ)

/-- The null vector `(0, 0, 1)`, with `form p_∞ o = -1`. -/
noncomputable def oVec : Fin (m + 2 + 1) → ℂ := siegel 0 0 1

lemma form_oVec : form (pInf : Fin (m + 2 + 1) → ℂ) oVec = -1 ∧
    form (oVec : Fin (m + 2 + 1) → ℂ) pInf = -1 ∧
    form (eVec : Fin (m + 2 + 1) → ℂ) oVec = 0 ∧ form (oVec : Fin (m + 2 + 1) → ℂ) eVec = 0 := by
  simp only [pInf, eVec, oVec, form_siegel, AN.hip_zero_right, AN.hip_zero_left]
  simp

/-- The vector `p_∞ - γ` is a unit vector at the points `γ` of the horosphere `form γ p_∞ = -1`. -/
lemma form_pInf_sub {z : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1) (h : form z pInf = -1) :
    hor z pInf = pInf - z ∧ form (pInf - z) (pInf - z) = 1 := by
  have h1 : form pInf z = -1 := by rw [← form_conj, h, map_neg, map_one]
  refine ⟨by rw [hor, h, neg_one_smul, sub_eq_add_neg], ?_⟩
  rw [form_sub_right, form_sub_left, form_sub_left, hz, h, h1, pInf_null.2]; norm_num

/-- **Definition 2.1**: the horocycle `ζ = s e₀`, `v = 0` of the horosphere `t = 0` lies in a
totally real `ℝH²`, the points with real coordinates in the span of three vectors. It has the
geodesic curvature 1. -/
theorem horocycle_real :
    let γ := fun s : ℝ => lift 0 (Pi.single 0 (s : ℂ) : Fin (m + 1) → ℂ) 0
    IsHorocycle pInf γ ∧ (∀ s, ∃ a b c : ℝ, γ s = (a : ℂ) • pInf + (b : ℂ) • eVec +
      (c : ℂ) • oVec) ∧ HasCurvature γ 1 := by
  intro γ
  have hn : ∀ s : ℝ, nsq (Pi.single 0 (s : ℂ) : Fin (m + 1) → ℂ) = s ^ 2 := fun s => by
    have h1 := hip_self (Pi.single 0 (s : ℂ) : Fin (m + 1) → ℂ)
    have h2 : (Pi.single 0 (s : ℂ) : Fin (m + 1) → ℂ) = (s : ℂ) • Pi.single 0 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2, hip_smul_left, hip_single_left, Pi.smul_apply, Pi.single_eq_same, conj_ofReal,
      smul_eq_mul, mul_one, ← h2] at h1
    have h3 : ((s * s : ℝ) : ℂ) = (nsq (Pi.single 0 (s : ℂ) : Fin (m + 1) → ℂ) : ℂ) := by
      rw [← h1]; push_cast; ring
    rw [← ofReal_inj.1 h3]; ring
  have hγ : ∀ s, γ s = (((s ^ 2 + 1) / 2 : ℝ) : ℂ) • pInf + (s : ℂ) • eVec + oVec :=
    fun s => by
      change lift 0 _ 0 = _
      rw [lift, ucoord, hn, pInf, eVec, oVec, neg_zero, Real.exp_zero, ofReal_one, one_smul,
        siegel_smul, siegel_smul, siegel_add, siegel_add]
      congr 1
      · push_cast; ring
      · rw [smul_zero, zero_add, add_zero, ← Pi.single_smul, smul_eq_mul, mul_one]
      · ring
  have hz : ∀ s, form (γ s) (γ s) = -1 := fun s => lift_point _ _ _
  have hp : ∀ s, form (γ s) pInf = -1 := fun s => by
    change form (lift 0 _ 0) pInf = -1
    rw [form_lift_pInf, neg_zero, Real.exp_zero, ofReal_one]
  refine ⟨?_, fun s => ⟨(s ^ 2 + 1) / 2, s, 1, by rw [hγ, ofReal_one, one_smul]⟩, zero_le_one,
    fun s => (s : ℂ) • pInf + eVec, fun _ => pInf, ?_⟩
  · have h1 := heis_horocycle (β := (Pi.single 0 1 : Fin (m + 1) → ℂ)) (b := 0)
      (Or.inl fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h 0)) (lift 0 0 0)
    have h2 : (fun s : ℝ => an 0 ((s : ℂ) • (Pi.single 0 1 : Fin (m + 1) → ℂ)) (s * 0)
        (lift 0 0 0)) = γ := funext fun s => by
      have h3 := AN.act_base (⟨0, (s : ℂ) • Pi.single 0 1, s * 0⟩ : AN m)
      rw [AN.act] at h3
      rw [h3, mul_zero, ← Pi.single_smul, smul_eq_mul, mul_one]
    rwa [h2] at h1
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := fun s =>
    (hasDerivAt_id (s : ℂ)).comp_ofReal
  have h0 : ∀ s, form (γ s) ((s : ℂ) • pInf + eVec) = 0 := fun s => by
    obtain ⟨o1, o2, o3, o4⟩ := form_oVec (m := m)
    rw [form_add_right, form_smul_right, hp, hγ, form_add_left, form_add_left, form_smul_left,
      form_smul_left, form_pInf_eVec, form_eVec_self, o4, conj_ofReal, conj_ofReal]; ring
  have hT : ∀ s, hor (γ s) ((s : ℂ) • pInf + eVec) = (s : ℂ) • pInf + eVec := fun s =>
    hor_of_form (h0 s)
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [funext hγ]
    have h1 : HasDerivAt (fun s : ℝ => (((s ^ 2 + 1) / 2 : ℝ) : ℂ)) (s : ℂ) s :=
      ((((hasDerivAt_pow 2 s).add_const 1).div_const 2).ofReal_comp).congr_deriv (by
        push_cast; ring)
    exact (((h1.smul_const _).add ((hd s).smul_const _)).add_const _).congr_deriv (by
      rw [one_smul])
  · simp only [hT]
    exact (((hd s).smul_const pInf).add_const _).congr_deriv (by rw [one_smul])
  · rw [cmet, hT, form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, pInf_null.2, form_pInf_eVec, form_eVec_pInf, form_eVec_self]
    simp
  · obtain ⟨h1, h2⟩ := form_pInf_sub (hz s) (hp s)
    rw [covLift, h0, zero_smul, add_zero, h1, h2]; simp

/-- **Definition 2.1**: the horocycle `ζ = 0`, `v = s` of the horosphere `t = 0` lies in a complex
line `ℂH¹`, the points in the span of two vectors. It has the geodesic curvature 2. -/
theorem horocycle_complex :
    let γ := fun s : ℝ => lift 0 (0 : Fin (m + 1) → ℂ) s
    IsHorocycle pInf γ ∧ (∀ s, ∃ a b : ℂ, γ s = a • pInf + b • oVec) ∧ HasCurvature γ 2 := by
  intro γ
  have hγ : ∀ s, γ s = (1 / 2 + (s : ℂ) * I) • pInf + oVec := fun s => by
    have hn : nsq (0 : Fin (m + 1) → ℂ) = 0 := by simp [nsq]
    change lift 0 0 s = _
    rw [lift, ucoord, hn, pInf, oVec, neg_zero, Real.exp_zero, ofReal_one, one_smul, siegel_smul,
      siegel_add]
    congr 1
    · push_cast; ring
    · rw [smul_zero, zero_add]
    · ring
  have hz : ∀ s, form (γ s) (γ s) = -1 := fun s => lift_point _ _ _
  have hp : ∀ s, form (γ s) pInf = -1 := fun s => by
    change form (lift 0 0 s) pInf = -1
    rw [form_lift_pInf, neg_zero, Real.exp_zero, ofReal_one]
  refine ⟨?_, fun s => ⟨1 / 2 + s * I, 1, by rw [hγ, one_smul]⟩, zero_le_two,
    fun _ => I • pInf, fun _ => pInf, ?_⟩
  · have h1 := heis_horocycle (β := (0 : Fin (m + 1) → ℂ)) (b := 1) (Or.inr one_ne_zero)
      (lift 0 0 0)
    have h2 : (fun s : ℝ => an 0 ((s : ℂ) • (0 : Fin (m + 1) → ℂ)) (s * 1)
        (lift 0 0 0)) = γ := funext fun s => by
      have h3 := AN.act_base (⟨0, (s : ℂ) • 0, s * 1⟩ : AN m)
      rw [AN.act] at h3
      rw [h3, mul_one, smul_zero]
    rwa [h2] at h1
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := fun s =>
    (hasDerivAt_id (s : ℂ)).comp_ofReal
  have hd1 : ∀ s, HasDerivAt γ (I • pInf) s := fun s => by
    rw [funext hγ]
    exact (((((hd s).mul_const I).const_add (1 / 2)).smul_const _).add_const _).congr_deriv
      (by rw [one_mul])
  have h1 : ∀ s, hor (γ s) (I • pInf) = I • (pInf - γ s) := fun s => by
    rw [hor_smul, (form_pInf_sub (hz s) (hp s)).1]
  have hI : -I * (I * 1) = (1 : ℂ) := by linear_combination -I_sq
  refine ⟨hd1, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · simp only [h1]
    refine (((hd1 s).const_sub pInf).const_smul I).congr_deriv ?_
    rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  · rw [cmet, h1, form_smul_left, form_smul_right, (form_pInf_sub (hz s) (hp s)).2, conj_I, hI,
      one_re]
  · have h2 : covLift (γ s) (I • pInf) (hor (γ s) (I • pInf)) pInf =
        (2 : ℂ) • (pInf - γ s) := by
      have h3 : hor (γ s) (pInf - γ s) = pInf - γ s := hor_of_form (by
        rw [form_sub_right, hz, hp, sub_self])
      rw [covLift, h1, form_smul_right, hp, hor_add, (form_pInf_sub (hz s) (hp s)).1, smul_smul,
        hor_smul, h3, show I * -1 * I = (1 : ℂ) by linear_combination -I_sq]
      module
    rw [h2, form_smul_left, form_smul_right, (form_pInf_sub (hz s) (hp s)).2, map_ofNat]
    norm_num

end ShadowLine
