/-
"The Weight-Four Datum", Section 2.2, and "Eiconal Algebras in Dimension Twenty-Six", Section 9:
the root vectors of the Lie algebra of type `F₄` of an eiconal algebra with a split basis.

`RootTable.lean` lists for each of the 24 positive roots `α` of `WeightFourDatum/Weyl.lean` two
numbers `p, q` with `wt p + wt q = α`. The root vectors are `E_α = δ(vₚ, v_q)` and a multiple `F_α`
of the same expression in the opposite basis vectors. They satisfy `[Hⱼ, E_α] = ½ αⱼ E_α`,
`[Hⱼ, F_α] = -½ αⱼ F_α` and `[E_α, F_α] = ½ ∑ αⱼ Hⱼ` in doubled coordinates (`root_vectors`). Every
`δ(vₚ, v_q)` is a multiple of one `E_α` or `F_α`, a combination of the `Hⱼ`, or zero. So the 52
operators `Hⱼ, E_α, F_α` span the Lie algebra `ker D_c` of the derivations. Its dimension is 52, so
they are a basis (`rootFamily_basis`). The scalar factors are checked in the integers.
-/
import AlbertModules.RootTable
import AlbertModules.TopVector
import EiconalAlgebra.Dichotomy
import WeightFourDatum.Weyl
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank End)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The positive root `i` of `F₄`, multiplied by 2. -/
def posRoot (i : ℕ) : Fin 4 → ℤ := wtV (rp i) + wtV (rq i)

/-- The 24 weights are the positive roots of `WeightFourDatum/Weyl.lean`, in the same order. -/
theorem posRoot_eq (i : Fin 24) :
    posRoot i = WeightFourDatum.Weyl.posRoots.get (i.cast (by decide)) := by
  revert i; decide +kernel

lemma root_range (i : Fin 24) : rp i < 26 ∧ rq i < 26 ∧ rc i ≠ 0 ∧
    (rootE' i).2.2.2.2.2 ≠ 0 ∧ 0 < ht2 (rp i) (rq i) := by
  have h := allB_iff.1 root_range_check i i.2
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
    decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma wtV_opp (i : Fin 26) : wtV (opp i) = -wtV i := by
  funext j
  exact eq_of_beq (allB_iff.1 (allB_iff.1 opp_wt_check i i.2) j j.2)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V)

/-- The root vector `E_α` of the positive root `i`. -/
noncomputable def rootE (i : ℕ) : End K V := E.delta (ext b (rp i)) (ext b (rq i))

/-- The root vector `F_α` for the negative of the positive root `i`. -/
noncomputable def rootF (i : ℕ) : End K V :=
  ((72 : K) / rc i) • E.delta (ext b (opp (rp i))) (ext b (opp (rq i)))

variable {E b} [CharZero K] (h : IsSplitBasis E.toMetricAlgebra b)

lemma isRootNo_iff {p q i : ℕ} : isRootNo p q i = true ↔ wtV p + wtV q = posRoot i := by
  rw [isRootNo, allB_iff]
  constructor
  · intro h
    exact funext fun j => eq_of_beq (h j j.2)
  · intro h j hj
    exact beq_iff_eq.2 (congrFun h ⟨j, hj⟩)

omit [CharZero K] in
lemma delta_swap' (x y : V) : E.delta x y = -E.delta y x := by
  ext z; simp only [delta_apply, LinearMap.neg_apply]; module

omit [CharZero K] in
lemma delta_smul_smul (a c : K) (x y : V) : E.delta (a • x) (c • y) = (a * c) • E.delta x y := by
  rw [← deltaL_apply, map_smul, map_smul, LinearMap.smul_apply, smul_smul, deltaL_apply, mul_comm]

include h in
/-- `δ(vₚ, v_q)` is a multiple of `E_α` if `α = wt p + wt q`. -/
lemma delta_root (i : Fin 24) (p q : Fin 26) (hpq : wtV p + wtV q = posRoot i) :
    ∃ a : K, E.delta (b p) (b q) = a • rootE E b i := by
  have key : ∀ p q : Fin 26, (p : ℕ) < q → wtV p + wtV q = posRoot i →
      ∃ a : K, E.delta (b p) (b q) = a • rootE E b i := by
    intro p q hlt hpq
    have h0 := allB_iff.1 (allB_iff.1 (allB_iff.1 root_prop_check i i.2) p p.2) q q.2
    rw [isRootNo_iff.2 hpq, Bool.and_true, (Nat.blt_eq (x := p) (y := q)).mpr hlt,
      Bool.cond_true, propC] at h0
    have hd : ((rootE' i).2.2.2.2.2 : K) ≠ 0 := Int.cast_ne_zero.2 (root_range i).2.2.2.1
    refine ⟨((rootE' i).2.2.2.2.2 : K)⁻¹ *
      (Comb.coef (deltaC p q (rootE' i).2.2.2.1) (rootE' i).2.2.2.2.1 : K), b.ext fun k => ?_⟩
    have h1 := Comb.eval_eq_of_same (K := K) (ext b) (allB_iff.1 h0 k k.2)
    rw [Comb.eval_scale, Comb.eval_scale] at h1
    have h2 := delta_ext h p q k
    have h3 := delta_ext h (rp i) (rq i) k
    rw [ext_coe] at h3
    rw [ext_coe, ext_coe, ext_coe] at h2
    rw [LinearMap.smul_apply, rootE, h2, h3, mul_smul, smul_comm _ (36 : K)⁻¹, ← h1,
      smul_comm (36 : K)⁻¹, inv_smul_smul₀ hd]
  rcases lt_trichotomy (p : ℕ) q with hlt | heq | hgt
  · exact key p q hlt hpq
  · refine ⟨0, ?_⟩
    rw [Fin.ext heq, zero_smul]
    ext z; simp [delta_apply]
  · obtain ⟨a, ha⟩ := key q p hgt (by rw [add_comm, hpq])
    exact ⟨-a, by rw [delta_swap', ha, neg_smul]⟩

include h in
/-- For `wt p + wt q > 0` the operator `δ(vₚ, v_q)` is zero or a multiple of a root vector `E_α`
with `α = wt p + wt q`. -/
theorem delta_of_pos (p q : Fin 26) (hpq : 0 < ht2 p q) : E.delta (b p) (b q) = 0 ∨
    ∃ i : Fin 24, wtV p + wtV q = posRoot i ∧ ∃ a : K, E.delta (b p) (b q) = a • rootE E b i := by
  cases hr : isRootOrZero fun j => wt p j + wt q j with
  | false => exact .inl (delta_eq_zero h p q hr)
  | true =>
    have h0 := allB_iff.1 (allB_iff.1 root_exists_check p p.2) q q.2
    rw [hr, decide_eq_true hpq, Bool.and_true, Bool.cond_true, List.any_eq_true] at h0
    obtain ⟨i, hi, h1⟩ := h0
    have h2 := isRootNo_iff.1 h1
    exact .inr ⟨⟨i, List.mem_range.1 hi⟩, h2, delta_root h ⟨i, List.mem_range.1 hi⟩ p q h2⟩

lemma rootE_oppBasis (i : Fin 24) : ∃ a : K, a ≠ 0 ∧ rootE E (oppBasis b) i = a • rootF E b i := by
  obtain ⟨h1, h2, h3, -⟩ := root_range i
  have h4 := oppBasis_apply b ⟨rp i, h1⟩
  have h5 := oppBasis_apply b ⟨rq i, h2⟩
  rw [← ext_coe] at h4 h5
  have hs : ∀ j, (sgn j : K) ≠ 0 := fun j => by
    intro h0
    have h6 := congrArg (Int.cast (R := K)) (sgn_mul_self j)
    rw [Int.cast_mul, h0, zero_mul, Int.cast_one] at h6
    exact zero_ne_one h6
  have hc : (rc i : K) ≠ 0 := Int.cast_ne_zero.2 h3
  refine ⟨(sgn (rp i) : K) * sgn (rq i) * (rc i / 72), ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (hs _) (hs _)) (div_ne_zero hc (by norm_num))
  · rw [rootE, h4, h5, delta_smul_smul, rootF, smul_smul, mul_assoc _ _ (72 / (rc i : K)),
      div_mul_div_comm, mul_comm (rc i : K), div_self (mul_ne_zero (by norm_num) hc), mul_one]

include h in
/-- For `wt p + wt q < 0` the operator `δ(vₚ, v_q)` is zero or a multiple of a root vector `F_α`
with `-α = wt p + wt q`. -/
theorem delta_of_neg (p q : Fin 26) (hpq : ht2 p q < 0) : E.delta (b p) (b q) = 0 ∨
    ∃ i : Fin 24, wtV p + wtV q = -posRoot i ∧ ∃ a : K, E.delta (b p) (b q) = a • rootF E b i := by
  have hw : wtV (oppEquiv p) + wtV (oppEquiv q) = -(wtV p + wtV q) := by
    rw [neg_add]; exact congrArg₂ (· + ·) (wtV_opp p) (wtV_opp q)
  have h1 : 0 < ht2 (oppEquiv p) (oppEquiv q) := by
    have h2 : hgt (wtV (oppEquiv p) + wtV (oppEquiv q)) + hgt (wtV p + wtV q) = 0 := by
      rw [← hgt_add, hw, neg_add_cancel]; rfl
    rw [ht2_eq] at hpq ⊢; omega
  have h3 : ∀ p : Fin 26, b p = (sgn (oppEquiv p) : K) • oppBasis b (oppEquiv p) := fun p => by
    have e : ext b (opp (oppEquiv p)) = b p := by
      rw [show opp (oppEquiv p : Fin 26) = p from opp_opp p p.2, ext_coe]
    rw [oppBasis_apply, e, smul_smul, ← Int.cast_mul, sgn_mul_self, Int.cast_one, one_smul]
  have h4 : E.delta (b p) (b q) = ((sgn (oppEquiv p) : K) * sgn (oppEquiv q)) •
      E.delta (oppBasis b (oppEquiv p)) (oppBasis b (oppEquiv q)) := by
    rw [← delta_smul_smul, ← h3, ← h3]
  rcases delta_of_pos h.opp _ _ h1 with h5 | ⟨i, h5, a, h6⟩
  · exact .inl (by rw [h4, h5, smul_zero])
  · obtain ⟨c, -, h7⟩ := rootE_oppBasis (E := E) (b := b) i
    exact .inr ⟨i, by rw [← h5, hw, neg_neg], _, by rw [h4, h6, h7, smul_smul, smul_smul]⟩

include h in
/-- A vector is a top vector if and only if the 24 root vectors `E_α` kill it. -/
theorem isTop_iff {W : Type*} [AddCommGroup W] [Module K W] (φ : End K V →ₗ[K] End K W) (u : W) :
    IsTop E b φ u ↔ ∀ i : Fin 24, φ (rootE E b i) u = 0 := by
  constructor
  · intro hu i
    obtain ⟨h1, h2, -, -, h3⟩ := root_range i
    have h4 := hu ⟨rp i, h1⟩ ⟨rq i, h2⟩ h3
    rwa [← ext_coe, ← ext_coe] at h4
  · intro hu p q hpq
    rcases delta_of_pos h p q hpq with h1 | ⟨i, -, a, h1⟩
    · rw [h1, map_zero, LinearMap.zero_apply]
    · rw [h1, map_smul, LinearMap.smul_apply, hu, smul_zero]

/-! ### The relations -/

variable (hB : E.B.Nondegenerate)

include h hB in
/-- `[Hⱼ, δ(vₚ, v_q)] = ½ (wt p + wt q)ⱼ δ(vₚ, v_q)`. -/
lemma commutator_cartan (j : Fin 4) (p q : Fin 26) :
    cartan E b j * E.delta (b p) (b q) - E.delta (b p) (b q) * cartan E b j =
      (((wtV p + wtV q) j : K) / 2) • E.delta (b p) (b q) := by
  refine LinearMap.ext fun u => ?_
  have h1 := cartan_delta h hB (φ := LinearMap.id) (fun _ _ _ _ => rfl) j p q u
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_eq_iff_eq_add']
  exact h1

lemma mem_cart {l l' : Comb} {x : ℕ × ℤ} (hx : x ∈ cart l l') : x.1 < 4 := by
  rw [cart, List.mem_flatMap] at hx
  obtain ⟨y, -, hx⟩ := hx
  rw [List.mem_flatMap] at hx
  obtain ⟨z, -, hx⟩ := hx
  rw [List.mem_map] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact List.mem_range.1 hj

include h hB in
/-- `[E_α, F_α] = ½ ∑ αⱼ Hⱼ`. -/
theorem commutator_root (i : Fin 24) :
    rootE E b i * rootF E b i - rootF E b i * rootE E b i =
      ∑ j : Fin 4, ((posRoot i j : K) / 2) • cartan E b j := by
  obtain ⟨-, -, h3, -⟩ := root_range i
  have hc : (rc i : K) ≠ 0 := Int.cast_ne_zero.2 h3
  have h0 := allB_iff.1 root_comm_check i i.2
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨h4, h5⟩, h6⟩ := h0
  have h7 := mul_delta hB (delta_mem_kerDefect hB (ext b (rp i)) (ext b (rq i)))
    (ext b (opp (rp i))) (ext b (opp (rq i)))
  have e1 : ∀ m, Comb.eval K (ext b) [(m, 1)] = ext b m := fun m => by
    rw [Comb.eval_cons, Comb.eval_nil, Int.cast_one, one_smul, add_zero]
  have h8 := delta_eval h _ _ h4
  have h9 := delta_eval h _ _ h5
  rw [e1] at h8 h9
  have h10 : ∀ (a : K) (x y : V), E.delta (a • x) y = a • E.delta x y := fun a x y => by
    simpa using delta_smul_smul (E := E) a 1 x y
  have h11 : ∀ (a : K) (x y : V), E.delta x (a • y) = a • E.delta x y := fun a x y => by
    simpa using delta_smul_smul (E := E) 1 a x y
  rw [delta_ext h, delta_ext h, h10, h11, h8, h9, ← smul_add, ← smul_add, ← Comb.eval_append,
    eval_eq_sum (cartan E b) 4 fun x hx => by
      rcases List.mem_append.1 hx with hx | hx <;> exact mem_cart hx] at h7
  have h12 : rootE E b i * rootF E b i - rootF E b i * rootE E b i = ((72 : K) / rc i) •
      (rootE E b i * E.delta (ext b (opp (rp i))) (ext b (opp (rq i))) -
        E.delta (ext b (opp (rp i))) (ext b (opp (rq i))) * rootE E b i) := by
    rw [rootF, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [h12, rootE, h7, smul_smul, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq_of_beq (allB_iff.1 h6 j j.2), smul_smul]
  congr 1
  change 72 / (rc i : K) * 36⁻¹ * 4⁻¹ * ((rc i * posRoot i j : ℤ) : K) = _
  push_cast
  field_simp
  ring

lemma exists_dot_ne : ∀ i : Fin 24, ∃ k : Fin 26, ∑ j : Fin 4, posRoot i j * wtV k j ≠ 0 := by
  decide +kernel

include h hB in
/-- The relations of the root vectors, in doubled coordinates: `[Hⱼ, H_l] = 0`,
`[Hⱼ, E_α] = ½ αⱼ E_α`, `[Hⱼ, F_α] = -½ αⱼ F_α`, `[E_α, F_α] = ½ ∑ αⱼ Hⱼ`, for the 24 positive
roots `α` of `F₄`. All root vectors are different from zero. -/
theorem root_vectors : (∀ j l : Fin 4, cartan E b j * cartan E b l = cartan E b l * cartan E b j) ∧
    ∀ i : Fin 24, rootE E b i ≠ 0 ∧ rootF E b i ≠ 0 ∧
      (∀ j : Fin 4, cartan E b j * rootE E b i - rootE E b i * cartan E b j =
        ((posRoot i j : K) / 2) • rootE E b i) ∧
      (∀ j : Fin 4, cartan E b j * rootF E b i - rootF E b i * cartan E b j =
        (-(posRoot i j : K) / 2) • rootF E b i) ∧
      rootE E b i * rootF E b i - rootF E b i * rootE E b i =
        ∑ j : Fin 4, ((posRoot i j : K) / 2) • cartan E b j := by
  refine ⟨fun j l => b.ext fun k => ?_, fun i => ?_⟩
  · rw [Module.End.mul_apply, Module.End.mul_apply, cartan_apply h, cartan_apply h, map_smul,
      map_smul, cartan_apply h, cartan_apply h, smul_comm]
  have hne : rootE E b i * rootF E b i - rootF E b i * rootE E b i ≠ 0 := fun h0 => by
    obtain ⟨k, hk⟩ := exists_dot_ne i
    rw [commutator_root h hB] at h0
    have h1 := LinearMap.congr_fun h0 (b k)
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at h1
    have h2 : ∀ j : Fin 4, (((posRoot i j : K) / 2) • cartan E b j) (b k) =
        (((posRoot i j * wtV k j : ℤ) : K) / 4) • b k := fun j => by
      rw [LinearMap.smul_apply, cartan_apply h, smul_smul]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.sum_smul, ← Finset.sum_div, ← Int.cast_sum,
      smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [div_eq_zero_iff, Int.cast_eq_zero] at h1
      exact h1.elim hk (by norm_num)
    · exact b.ne_zero k h1
  obtain ⟨h1, h2, -⟩ := root_range i
  refine ⟨fun h0 => hne (by rw [h0, zero_mul, mul_zero, sub_zero]),
    fun h0 => hne (by rw [h0, zero_mul, mul_zero, sub_zero]), fun j => ?_, fun j => ?_,
    commutator_root h hB i⟩
  · have h3 := commutator_cartan h hB j ⟨rp i, h1⟩ ⟨rq i, h2⟩
    rw [← ext_coe, ← ext_coe] at h3
    exact h3
  · have h3 := commutator_cartan h hB j ⟨opp (rp i), opp_lt h1⟩ ⟨opp (rq i), opp_lt h2⟩
    rw [← ext_coe, ← ext_coe] at h3
    rw [rootF, mul_smul_comm, smul_mul_assoc, ← smul_sub, h3, smul_comm]
    congr 3
    rw [wtV_opp ⟨rp i, h1⟩, wtV_opp ⟨rq i, h2⟩, ← neg_add]
    exact Int.cast_neg _

/-! ### The basis of the Lie algebra -/

omit [CharZero K] in
lemma delta_mem_of_basis {S : Submodule K (End K V)} (hS : ∀ p q, E.delta (b p) (b q) ∈ S)
    (x y : V) : E.delta x y ∈ S := by
  rw [← deltaL_apply]
  refine basis_induction b (p := fun x => ∀ y, deltaL E x y ∈ S) (fun y => ?_) (fun p => ?_)
    (fun x x' hx hx' y => ?_) (fun a x hx y => ?_) x y
  · rw [map_zero]; exact S.zero_mem
  · refine basis_induction b (p := fun y => deltaL E (b p) y ∈ S) ?_ (hS p) (fun y y' hy hy' => ?_)
      fun a y hy => ?_
    · rw [map_zero]; exact S.zero_mem
    · rw [map_add]; exact S.add_mem hy hy'
    · rw [map_smul]; exact S.smul_mem _ hy
  · rw [map_add]; exact S.add_mem (hx y) (hx' y)
  · rw [map_smul]; exact S.smul_mem _ (hx y)

variable [FiniteDimensional K V]

/-- For `ρ = 0` in dimension 26 the operators `δ(x, y)` span the Lie algebra `ker D_c`. -/
theorem span_delta (h0 : E.rho hB = 0) (hn : finrank K V = 26) :
    Submodule.span K (Set.range fun p : V × V => E.delta p.1 p.2) = E.kerDefect.toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun A hA => ?_
  · rintro _ ⟨p, rfl⟩; exact delta_mem_kerDefect hB p.1 p.2
  let A' : E.so := ⟨A, hA.1⟩
  have h1 := Rstar_of_mem_rho_zero hB h0 (A := A') ((E.mem_kerSo A').2 hA)
  have h2 : ∀ X : E.so, (Rstar hB X : End K V) ∈
      Submodule.span K (Set.range fun p : V × V => E.delta p.1 p.2) := fun X => by
    have hX : X ∈ Submodule.span K (Set.range fun p : V × V => E.wedgeSo p.1 p.2) := by
      rw [span_wedge hB]; trivial
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      rw [Rstar_wedge]; exact Submodule.subset_span ⟨p, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have h3 := h2 A'
  rw [h1, hn] at h3
  have h4 : (((26 : ℕ) : K) + 10) / 24 ≠ 0 := by norm_num
  exact (Submodule.smul_mem_iff _ h4).1 h3

variable (E b) in
/-- The family of the 52 operators `Hⱼ`, `E_α`, `F_α`. -/
noncomputable def rootFamily : Fin 4 ⊕ (Fin 24 ⊕ Fin 24) → End K V :=
  Sum.elim (fun j => cartan E b j) (Sum.elim (fun i => rootE E b i) fun i => rootF E b i)

include h in
/-- The 52 operators `Hⱼ`, `E_α`, `F_α` are a basis of the Lie algebra `ker D_c`, which is the Lie
algebra of the derivations of the Albert algebra. -/
theorem rootFamily_basis (h0 : E.rho hB = 0) : LinearIndependent K (rootFamily E b) ∧
    Submodule.span K (Set.range (rootFamily E b)) = E.kerDefect.toSubmodule ∧
      finrank K E.kerDefect = 52 := by
  have hn : finrank K V = 26 := by rw [Module.finrank_eq_card_basis b]; rfl
  have h1 : ∀ x y, E.delta x y ∈ Submodule.span K (Set.range (rootFamily E b)) := by
    refine delta_mem_of_basis (b := b) fun p q => ?_
    rcases lt_trichotomy (ht2 p q) 0 with h1 | h1 | h1
    · rcases delta_of_neg h p q h1 with h2 | ⟨i, -, a, h2⟩
      · rw [h2]; exact Submodule.zero_mem _
      · rw [h2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (.inr i), rfl⟩)
    · have h2 := allB_iff.1 (allB_iff.1 ht_check p p.2) q q.2
      rw [h1, beq_self_eq_true, Bool.cond_true] at h2
      rw [delta_opp h p q h2]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl j, rfl⟩))
    · rcases delta_of_pos h p q h1 with h2 | ⟨i, -, a, h2⟩
      · rw [h2]; exact Submodule.zero_mem _
      · rw [h2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (.inl i), rfl⟩)
  have h2 : Submodule.span K (Set.range (rootFamily E b)) = E.kerDefect.toSubmodule := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨x, rfl⟩
      rcases x with j | i | i
      · exact E.kerDefect.toSubmodule.smul_mem _ (delta_mem_kerDefect hB _ _)
      · exact delta_mem_kerDefect hB _ _
      · exact E.kerDefect.toSubmodule.smul_mem _ (delta_mem_kerDefect hB _ _)
    · rw [← span_delta hB h0 hn, Submodule.span_le]
      rintro _ ⟨p, rfl⟩; exact h1 p.1 p.2
  have h3 : finrank K E.kerDefect = 52 := by
    rw [← finrank_Der hB (by omega)]; exact (finrank_Der_cases hB hn).1 h0
  refine ⟨linearIndependent_iff_card_eq_finrank_span.2 ?_, h2, h3⟩
  rw [Set.finrank, h2]
  exact h3.symm

end AlbertModules
