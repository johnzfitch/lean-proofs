/-
"Albert 27", Theorems 9.9, 10.2 and 10.3: the cubic `Ŵ_d` in the affine algebra of `e₆`.

`S` is an `AffineModule` of level `k` for a carrier `E` of dimension 26, so the theorems hold in the
universal vacuum module `V^k(e₆)` and in all its quotients. `F` is an invariant form with
`(|0⟩,|0⟩) = 1` and `D` is the operator `L_0`. That `Ŵ_d ≠ 0` is derived from `F`, for
`k ≠ 0, -3, -6`. `UniversalE6.lean` constructs `V^k(e₆)` with `F` and `D`, and proves `Ŵ_d ≠ 0` in
it for every `k`.
-/
import Albert27.AffineE6

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

noncomputable section

section AffineModuleDecls

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}
  {hE : IsCarrier E} {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M]
  [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {k : K} (S : AffineModule hE K M k)
  {ι : Type*} [Fintype ι] (b : Basis ι ℝ V)

/-- `Ŵ_d = ⅙ Σ d(e_i,e_j,e_l) X^i_{-1}X^j_{-1}X^l_{-1}|0⟩`. -/
def AffineModule.cubic : M := (6 : ℝ)⁻¹ • ∑ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) •
  S.X (-1) (b i) (S.X (-1) (b j) (S.X (-1) (b l) S.vac))

/-- `Σ_j X_{x*e_j,-1}X_{e_j,-1}|0⟩`. -/
def AffineModule.pairSum (x : V) : M := ∑ j, S.X (-1) (E.mul x (b j)) (S.X (-1) (b j) S.vac)

variable {b} (hn : finrank ℝ V = 26)

include hn

lemma AffineModule.cubic_eq : S.cubic b = (S.toVacuum hn).cubic b := rfl

lemma AffineModule.J_cubic [DecidableEq ι] (hb : IsONB E b) {n : ℤ} (h : 1 ≤ n) (A : E.kerDefect) :
    S.J n A (S.cubic b) = 0 := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h
  · exact (S.toVacuum hn).J_one_cubic hb hn A
  · exact (S.toVacuum hn).J_two_cubic hb hn A
  · exact (S.toVacuum hn).J_big_cubic h A

lemma AffineModule.X_cubic [DecidableEq ι] (hb : IsONB E b) {n : ℤ} (h : 2 ≤ n) (x : V) :
    S.X n x (S.cubic b) = 0 := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | h
  · exact (S.toVacuum hn).X_two_cubic hb x
  · exact (S.toVacuum hn).X_three_cubic hb x
  · exact (S.toVacuum hn).X_big_cubic h x

lemma AffineModule.X_one_cubic [DecidableEq ι] (hb : IsONB E b) (x : V) :
    S.X 1 x (S.cubic b) = ((k + 6) / 4) • S.pairSum b x := by
  have := (S.toVacuum hn).X_one_cubic hb x
  rw [hn, show (((26 : ℕ) : ℝ) - 2) / 16 = 3 / 2 by norm_num, map_div₀, map_ofNat, map_ofNat]
    at this
  refine Eq.trans this ?_
  change _ • S.pairSum b x = _
  congr 1
  have h2 : (2 : K) ≠ 0 := by
    have := (map_ne_zero (algebraMap ℝ K)).2 (two_ne_zero (α := ℝ))
    rwa [map_ofNat] at this
  have h4 : (4 : K) ≠ 0 := by
    have := (map_ne_zero (algebraMap ℝ K)).2 (four_ne_zero (α := ℝ))
    rwa [map_ofNat] at this
  field_simp
  ring

lemma AffineModule.X_one_pairSum [DecidableEq ι] (hb : IsONB E b) (x y : V) :
    S.X 1 y (S.pairSum b x) = (k + 3) • S.X (-1) (E.mul x y) S.vac := by
  have := (S.toVacuum hn).X_one_pairSum hb x y
  rw [hn, show (((26 : ℕ) : ℝ) - 2) / 8 = 3 by norm_num, map_ofNat] at this
  refine Eq.trans this ?_
  change _ • S.X (-1) (E.mul x y) S.vac = _
  congr 1
  have h2 : (2 : K) ≠ 0 := by
    have := (map_ne_zero (algebraMap ℝ K)).2 (two_ne_zero (α := ℝ))
    rwa [map_ofNat] at this
  field_simp

/-- **Theorem 9.9** (the level-six cubic primary), without the nonvanishing. (i) The state does not
depend on the order of the three modes: the commutators cancel in the sum over any two of the
indices, on every vector `u`, and the sums for all orders agree. (ii) `Ŵ_d` is killed by the modes
`J_{A,0}` and `J_{A,1}`; it is a Virasoro primary of weight three for any operators `L_n` with the
brackets of the conformal vector. (iii) The formulas (35) for the first modes. (iv) The coefficient
is 27 at `k = 6`. Here `cSum E b f` is `Σ c(e_i,e_j,e_l) f(e_i,e_j,e_l)`. For the nonvanishing see
`cubic_ne_zero`. -/
theorem AffineModule.level_six_cubic [DecidableEq ι] (hb : IsONB E b) :
    ((∀ (l : ι) (u : M), ∑ i, ∑ j, E.c (b i) (b j) (b l) •
        (S.X (-1) (b i) (S.X (-1) (b j) u) - S.X (-1) (b j) (S.X (-1) (b i) u)) = 0) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) v (S.X (-1) u (S.X (-1) w S.vac))) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) u (S.X (-1) w (S.X (-1) v S.vac))) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) v (S.X (-1) w (S.X (-1) u S.vac))) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) w (S.X (-1) u (S.X (-1) v S.vac))) ∧
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b
        (fun u v w => S.X (-1) w (S.X (-1) v (S.X (-1) u S.vac)))) ∧
    ((∀ A, S.J 0 A (S.cubic b) = 0) ∧ (∀ A, S.J 1 A (S.cubic b) = 0) ∧
      ∀ L : ℤ → Module.End K M,
        (∀ n, -1 ≤ n → ∀ m p u,
          L n (S.mode m p u) = S.mode m p (L n u) - (m : K) • S.mode (m + n) p u) →
        (∀ n, -1 ≤ n → L n S.vac = 0) →
        L 0 (S.cubic b) = (3 : K) • S.cubic b ∧ ∀ n, 1 ≤ n → L n (S.cubic b) = 0) ∧
    (∀ x, S.X 1 x (S.cubic b) =
      ((k + 6) / 4) • ∑ j, S.X (-1) (E.mul x (b j)) (S.X (-1) (b j) S.vac)) ∧
    (∀ x y, S.X 1 y (S.X 1 x (S.cubic b)) =
      ((k + 3) * (k + 6) / 4) • S.X (-1) (E.mul x y) S.vac) ∧
    (k = 6 → ∀ x y, S.X 1 y (S.X 1 x ((27 : K)⁻¹ • S.cubic b)) = S.X (-1) (E.mul x y) S.vac) := by
  have hXX : ∀ x y, S.X 1 y (S.X 1 x (S.cubic b)) =
      ((k + 3) * (k + 6) / 4) • S.X (-1) (E.mul x y) S.vac := fun x y => by
    rw [S.X_one_cubic hn hb, map_smul, S.X_one_pairSum hn hb, smul_smul]
    congr 1; ring
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := (S.toVacuum hn).cubic_order (b := b)
  have hc : ∀ f : V → V → V → M, cSum E b (S.toVacuum hn).three = cSum E b f →
      S.cubic b = (6 : ℝ)⁻¹ • cSum E b f := fun f h => by
    rw [← h]; rfl
  have hXX' : k = 6 → ∀ x y, S.X 1 y (S.X 1 x ((27 : K)⁻¹ • S.cubic b)) =
      S.X (-1) (E.mul x y) S.vac := fun hk x y => by
    have h27 : (27 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℝ K)).2 (by norm_num : (27 : ℝ) ≠ 0)
      rwa [map_ofNat] at this
    have h4 : (4 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℝ K)).2 (four_ne_zero (α := ℝ))
      rwa [map_ofNat] at this
    have e : (27 : K)⁻¹ * ((k + 3) * (k + 6) / 4) = 1 := by
      rw [hk]; field_simp; norm_num
    rw [map_smul, map_smul, hXX, smul_smul, e, one_smul]
  exact ⟨⟨o1, hc _ o2, hc _ o3, hc _ o4, hc _ o5, hc _ o6⟩,
    ⟨(S.toVacuum hn).J_zero_cubic hb, S.J_cubic hn hb le_rfl, fun L hL h0 =>
      (S.toVacuum hn).vir_cubic (fun n hn m x u => hL n hn m (Env.mk 0 x) u) h0 hb⟩,
    S.X_one_cubic hn hb, hXX, hXX'⟩

/-! ### The invariant form -/

variable {F : LinearMap.BilinForm K M} (hF : S.IsInvariant F) (h1 : F S.vac S.vac = 1)

include hF h1

/-- **Theorem 10.2**, formula (35a): `(Ŵ_d,Ŵ_d) = -(91/72) k(k+3)(k+6)`. -/
theorem AffineModule.norm_cubic [DecidableEq ι] (hb : IsONB E b) :
    F (S.cubic b) (S.cubic b) = -(91 / 72) * k * (k + 3) * (k + 6) := by
  have h := (S.toVacuum hn).norm_cubic hb (F := F) (fun x u v => hF (-1) (Env.mk 0 x) u v) h1
  rw [hn, show (((26 : ℕ) : ℝ) - 2) / 8 = 3 by norm_num,
    show (((26 : ℕ) : ℝ) - 2) / 16 = 3 / 2 by norm_num,
    show ((26 : ℕ) : ℝ) * (((26 : ℕ) : ℝ) + 2) / 12 = 182 / 3 by norm_num, map_div₀, map_div₀,
    map_ofNat, map_ofNat, map_ofNat] at h
  refine Eq.trans h ?_
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  field_simp
  ring

/-- The last statement of Theorem 9.9 (i) and (iv) for the levels other than 0, -3, -6, for a module
with an invariant form. At `k = 6` the norm is `-819`. -/
theorem AffineModule.cubic_ne_zero [DecidableEq ι] (hb : IsONB E b) :
    (k ≠ 0 → k ≠ -3 → k ≠ -6 → S.cubic b ≠ 0) ∧
      (k = 6 → F (S.cubic b) (S.cubic b) = -819 ∧ S.cubic b ≠ 0) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have h := S.norm_cubic hn hF h1 hb
  have key : k ≠ 0 → k ≠ -3 → k ≠ -6 → S.cubic b ≠ 0 := fun h0 h3 h6 hz => by
    rw [hz, map_zero] at h
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ h0) ?_) ?_ h.symm
    · norm_num
    · exact fun e => h3 (eq_neg_of_add_eq_zero_left e)
    · exact fun e => h6 (eq_neg_of_add_eq_zero_left e)
  refine ⟨key, fun hk => ⟨by rw [h, hk]; norm_num, key ?_ ?_ ?_⟩⟩ <;> rw [hk] <;> norm_num

omit h1 in
/-- At the levels 0, -3 and -6 the cubic lies in the radical of the invariant form. -/
lemma AffineModule.cubic_mem_rad [DecidableEq ι] (hg : S.Generated) (hb : IsONB E b)
    (hk : k = 0 ∨ k = -3 ∨ k = -6) : S.cubic b ∈ rad F := by
  have hsm : ∀ (r : ℝ) (v : M), v ∈ rad F → r • v ∈ rad F := fun r v hv => by
    rw [← algebraMap_smul K]; exact Submodule.smul_mem _ _ hv
  have hz : F S.vac (S.cubic b) = 0 := by
    rw [cubic, LinearMap.map_smul_of_tower, map_sum]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [LinearMap.map_smul_of_tower]
    exact smul_eq_zero_of_right _ (form_vac_neg hF (by norm_num) _ _)
  rcases hk with rfl | rfl | rfl
  · -- `k = 0`: the vectors `X_{-1}(x)|0⟩` are in the radical
    have hx : ∀ x, S.X (-1) x S.vac ∈ rad F := fun x => by
      refine mem_rad_of_pos hF hg (form_vac_neg hF (by norm_num) _ _) fun n h p => ?_
      have e1 : S.J n p.der (S.X (-1) x S.vac) = 0 := (S.toVacuum hn).J_one_pos h _ _
      have e2 : S.X n p.vec (S.X (-1) x S.vac) = 0 := by
        refine ((S.toVacuum hn).X_one h _ _).trans ?_
        split_ifs
        · exact smul_eq_zero_of_left (zero_div 2) _
        · rfl
      rw [S.mode_eq, e1, e2, add_zero]
      exact Submodule.zero_mem _
    refine hsm _ _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun l _ => hsm _ _ ?_)
    exact rad_stable hF _ _ _ (rad_stable hF _ _ _ (hx _))
  · -- `k = -3`: the first modes of `Ŵ` are in the radical
    have hp : ∀ x, S.pairSum b x ∈ rad F := fun x => by
      refine mem_rad_of_pos hF hg ?_ fun n h p => ?_
      · rw [pairSum, map_sum]
        exact Finset.sum_eq_zero fun j _ => form_vac_neg hF (by norm_num) _ _
      · obtain ⟨q1, q2⟩ := (S.toVacuum hn).pos_pairSum hb hn x
        have e1 : S.J n p.der (S.pairSum b x) = 0 := q1 n h _
        have e2 : S.X n p.vec (S.pairSum b x) = 0 := by
          rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h
          · rw [S.X_one_pairSum hn hb, neg_add_cancel, zero_smul]
          · exact q2 n h _
        rw [S.mode_eq, e1, e2, add_zero]
        exact Submodule.zero_mem _
    refine mem_rad_of_pos hF hg hz fun n h p => ?_
    rw [S.mode_eq, S.J_cubic hn hb h, zero_add]
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h
    · rw [S.X_one_cubic hn hb]
      exact Submodule.smul_mem _ _ (hp _)
    · rw [S.X_cubic hn hb h]
      exact Submodule.zero_mem _
  · -- `k = -6`: the positive modes of `Ŵ` are 0
    refine mem_rad_of_pos hF hg hz fun n h p => ?_
    rw [S.mode_eq, S.J_cubic hn hb h, zero_add]
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h
    · rw [S.X_one_cubic hn hb, neg_add_cancel, zero_div, zero_smul]
      exact Submodule.zero_mem _
    · rw [S.X_cubic hn hb h]
      exact Submodule.zero_mem _

/-- **Theorem 10.2** (the norm and the null levels of the cubic). `S` is a module of the affine
algebra of `e₆` at level `k` that is generated by the vacuum, `F` is the invariant form with
`(|0⟩,|0⟩) = 1` and `D` is `L_0`. Then `(Ŵ_d,Ŵ_d) = -(91/72) k(k+3)(k+6)`, and `Ŵ_d` lies in a
proper submodule, so that its image in the simple quotient is 0, exactly for `k` in `{0, -3, -6}`.
The condition `k ≠ -12` of the paper serves for the existence of `L_0`; here `D` is given. -/
theorem AffineModule.null_levels [DecidableEq ι] (hg : S.Generated) {D : Module.End K M}
    (hD : S.IsEnergy D)
    (hb : IsONB E b) :
    F (S.cubic b) (S.cubic b) = -(91 / 72) * k * (k + 3) * (k + 6) ∧
      (S.cubic b ∈ rad F ↔ k = 0 ∨ k = -3 ∨ k = -6) ∧
      ((∃ N : Submodule K M, S.Stable N ∧ (∀ u ∈ N, D u ∈ N) ∧ S.vac ∉ N ∧ S.cubic b ∈ N) ↔
        k = 0 ∨ k = -3 ∨ k = -6) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have h := S.norm_cubic hn hF h1 hb
  have h2 : S.cubic b ∈ rad F → k = 0 ∨ k = -3 ∨ k = -6 := fun hr => by
    rw [mem_rad.1 hr] at h
    rcases mul_eq_zero.1 h.symm with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact .inl ((mul_eq_zero.1 h).resolve_left (by norm_num))
      · exact .inr (.inl (eq_neg_of_add_eq_zero_left h))
    · exact .inr (.inr (eq_neg_of_add_eq_zero_left h))
  obtain ⟨r1, r2, r3, r4⟩ := rad_maximal hF hg hD h1
  exact ⟨h, ⟨h2, S.cubic_mem_rad hn hF hg hb⟩, fun ⟨N, n1, n2, n3, n4⟩ => h2 (r4 N n1 n2 n3 n4),
    fun hk => ⟨rad F, r1, r2, r3, S.cubic_mem_rad hn hF hg hb hk⟩⟩

omit hF h1 in
/-- **Theorem 10.3** (the cubic is singular at level minus six). At `k = -6` every positive mode of
the affine algebra kills `Ŵ_d`. If `|0⟩ ≠ 0` and `D` is `L_0`, then `Ŵ_d` lies in a submodule that
does not contain the vacuum. That its image in the simple quotient is 0 is part of
`null_levels`. -/
theorem AffineModule.singular_minus_six [DecidableEq ι] (hb : IsONB E b) (hk : k = -6) :
    (∀ n, 1 ≤ n → ∀ p, S.mode n p (S.cubic b) = 0) ∧
      ∀ D, S.IsEnergy D → S.vac ≠ 0 →
        ∃ N : Submodule K M, S.Stable N ∧ S.cubic b ∈ N ∧ S.vac ∉ N := by
  have e6 : (k + 6) / 4 = 0 := by rw [hk, neg_add_cancel, zero_div]
  have h1 : ∀ n, 1 ≤ n → ∀ p, S.mode n p (S.cubic b) = 0 := fun n h p => by
    rw [S.mode_eq, S.J_cubic hn hb h, zero_add]
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h
    · rw [S.X_one_cubic hn hb, e6, zero_smul]
    · rw [S.X_cubic hn hb h]
  refine ⟨h1, fun D hD hv => ⟨
    { carrier := {x | S.Word 1 (S.cubic b) x}
      add_mem' := .add
      zero_mem' := .zero
      smul_mem' := fun a _ h => .smul a h }, fun n p u hu => Word.stable h1 hu n p, .base,
    fun hw => ?_⟩⟩
  have e0 : ∀ x u, D (S.X (-1) x u) = S.X (-1) x (D u) + S.X (-1) x u := fun x u => by
    rw [X, hD.1]; push_cast; module
  have e3 : D (S.cubic b) = ((3 : ℤ) : K) • S.cubic b := by
    rw [cubic, LinearMap.map_smul_of_tower, smul_comm _ (6 : ℝ)⁻¹]
    congr 1
    simp only [map_sum, LinearMap.map_smul_of_tower, e0, hD.2, map_zero, zero_add, map_add,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm _ (E.c _ _ _)]
    congr 1
    push_cast; module
  obtain ⟨T, t1, t2⟩ := Word.exists_poly (m := 3) hD.1 le_rfl e3 hw
  have t3 := aeval_zero_eigen hD.2 T
  rw [t1] at t3
  have := t2 0 (by norm_num)
  rw [Int.cast_zero] at this
  exact (smul_ne_zero this hv) t3.symm

end AffineModuleDecls

end

end Albert27
