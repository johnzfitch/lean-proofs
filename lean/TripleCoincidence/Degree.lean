/-
"The Triple Coincidence at c = 26", Section 8.6: a vertex subalgebra of the Fock space that contains
all the states `x_p · x_q` is a subalgebra of the polynomial ring (`mul_mem_of_modes`).

The part of highest polynomial degree of `u_(-1) v` is the product `u v` (`nprod_top`), and the
homogeneous parts of a state are obtained from it with the Euler operator, which is a sum of the
polarizations `x_p · ∂_p`.
-/
import TripleCoincidence.Generation
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace TripleCoincidence

open MvPolynomial

variable {ι k : Type*} [Field k]

/-! ### The filtration by the degree -/

/-- The polynomials of degree at most `d`, for an integer `d`. -/
def degLE (ι k : Type*) [Field k] (d : ℤ) : Submodule k (Fock ι k) where
  carrier := {f | ∀ s : ι × ℕ →₀ ℕ, d < s.degree → f.coeff s = 0}
  add_mem' hf hg s hs := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf s hs, hg s hs, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r f hf s hs := by rw [coeff_smul, hf s hs, smul_zero]

lemma mem_degLE {d : ℤ} {f : Fock ι k} :
    f ∈ degLE ι k d ↔ ∀ s : ι × ℕ →₀ ℕ, d < s.degree → f.coeff s = 0 := Iff.rfl

lemma degLE_mono {d e : ℤ} (h : d ≤ e) : degLE ι k d ≤ degLE ι k e := fun _ hf s hs =>
  hf s (h.trans_lt hs)

lemma mul_mem_degLE {d e : ℤ} {f g : Fock ι k} (hf : f ∈ degLE ι k d) (hg : g ∈ degLE ι k e) :
    f * g ∈ degLE ι k (d + e) := fun s hs => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 : (s.degree : ℤ) = p.1.degree + p.2.degree := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, _root_.map_add]; push_cast; rfl
  rcases lt_or_ge d p.1.degree with h | h
  · rw [hf _ h, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

lemma pderiv_mem_degLE {d : ℤ} {f : Fock ι k} (hf : f ∈ degLE ι k d) (a : ι × ℕ) :
    pderiv a f ∈ degLE ι k (d - 1) := fun s hs => by
  rw [coeff_pderiv, hf, zero_mul]
  rw [_root_.map_add, Finsupp.degree_single]; push_cast; omega

lemma X_mem_degLE (a : ι × ℕ) : (X a : Fock ι k) ∈ degLE ι k 1 := fun s hs => by
  classical
  rw [coeff_X, ite_eq_right]
  rintro rfl
  rw [Finsupp.degree_single] at hs
  exact lt_irrefl _ hs

lemma one_mem_degLE : (1 : Fock ι k) ∈ degLE ι k 0 := fun s hs => by
  classical
  rw [coeff_one, ite_eq_right]
  rintro rfl
  simp at hs

lemma homogeneous_mem_degLE {n : ℕ} {f : Fock ι k} (hf : f.IsHomogeneous n) :
    f ∈ degLE ι k n := fun s hs => hf.coeff_eq_zero (by omega)

/-- The Laurent series whose coefficients have degree at most `d`. -/
def serLE (ι k : Type*) [Field k] (d : ℤ) : Set (Ser ι k) := {s | ∀ N, s.coeff N ∈ degLE ι k d}

lemma serLE_add {d : ℤ} {s t : Ser ι k} (hs : s ∈ serLE ι k d) (ht : t ∈ serLE ι k d) :
    s + t ∈ serLE ι k d := fun N => by
  rw [HahnSeries.coeff_add]; exact Submodule.add_mem _ (hs N) (ht N)

lemma serLE_mul {d e : ℤ} {s t : Ser ι k} (hs : s ∈ serLE ι k d) (ht : t ∈ serLE ι k e) :
    s * t ∈ serLE ι k (d + e) := fun N => by
  rw [HahnSeries.coeff_mul]
  exact Submodule.sum_mem _ fun _ _ => mul_mem_degLE (hs _) (ht _)

lemma cre_mem_serLE (a : ι × ℕ) : (cre a : Ser ι k) ∈ serLE ι k 1 := fun N => by
  rcases lt_or_ge N 0 with h | h
  · rw [coeff_cre_neg a h]; exact Submodule.zero_mem _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [coeff_cre_nat, ← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (X_mem_degLE _)

lemma C_mem_serLE {d : ℤ} {v : Fock ι k} (hv : v ∈ degLE ι k d) :
    (HahnSeries.C v : Ser ι k) ∈ serLE ι k d := fun N => by
  classical
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact hv
  · exact Submodule.zero_mem _

lemma ann_mul_mem_serLE {d : ℤ} {s : Ser ι k} (hs : s ∈ serLE ι k d) (p m : ℕ) :
    ann ι p m * s ∈ serLE ι k d := fun N => by
  rw [coeff_ann_mul]; exact Submodule.smul_mem _ _ (hs _)

/-- The polynomial `f` in the creation parts of the fields. -/
noncomputable def crePoly : Fock ι k →+* Ser ι k :=
  eval₂Hom ((HahnSeries.C : Fock ι k →+* Ser ι k).comp MvPolynomial.C) cre

lemma crePoly_X_mul (a : ι × ℕ) (f : Fock ι k) : crePoly (X a * f) = cre a * crePoly f := by
  rw [_root_.map_mul, crePoly, coe_eval₂Hom, eval₂_X]

lemma crePoly_smul (r : k) (f : Fock ι k) : crePoly (r • f) = r • crePoly f := by
  rw [smul_eq_C_mul, _root_.map_mul, crePoly, coe_eval₂Hom, eval₂_C, RingHom.comp_apply,
    HahnSeries.C_mul_eq_smul]
  exact HahnSeries.ext (funext fun N => (MvPolynomial.smul_eq_C_mul _ _).symm)

/-- The fields of `f` and the polynomial `f` in the creation parts agree up to terms of lower
degree. -/
structure Top (n : ℕ) (f : Fock ι k) : Prop where
  cre_mem : crePoly f ∈ serLE ι k n
  sub_mem : ∀ (e : ℤ), ∀ v ∈ degLE ι k e,
    Y f v - crePoly f * HahnSeries.C v ∈ serLE ι k (n + e - 1)

lemma top_one : Top 0 (1 : Fock ι k) where
  cre_mem := by
    rw [_root_.map_one, ← _root_.map_one (HahnSeries.C : Fock ι k →+* Ser ι k)]
    exact C_mem_serLE one_mem_degLE
  sub_mem e v _ N := by
    rw [Y_one, _root_.map_one, one_mul, sub_self]; exact Submodule.zero_mem _

lemma Top.X_mul {n : ℕ} {f : Fock ι k} (h : Top n f) (a : ι × ℕ) : Top (n + 1) (X a * f) where
  cre_mem := by
    rw [crePoly_X_mul, show ((n + 1 : ℕ) : ℤ) = 1 + n by push_cast; ring]
    exact serLE_mul (cre_mem_serLE a) h.cre_mem
  sub_mem e v hv := by
    obtain ⟨M, hM⟩ := exists_bound v
    have e1 : ∀ A B C D E : Ser ι k, A * B + E - A * C * D = A * (B - C * D) + E := fun _ _ _ _ _ =>
      by ring
    rw [show ((n + 1 : ℕ) : ℤ) + e - 1 = 1 + (n + e - 1) by push_cast; ring,
      Y_X_mul a f (hM a.1), crePoly_X_mul, e1]
    refine serLE_add (serLE_mul (cre_mem_serLE a) (h.sub_mem e v hv)) fun N => ?_
    rw [HahnSeries.coeff_sum]
    refine Submodule.sum_mem _ fun m _ => ann_mul_mem_serLE (fun N => ?_) _ _ _
    have h1 := h.sub_mem _ _ (pderiv_mem_degLE hv (a.1, m)) N
    have h2 := serLE_mul h.cre_mem (C_mem_serLE (pderiv_mem_degLE hv (a.1, m))) N
    rw [HahnSeries.coeff_sub] at h1
    have h3 := Submodule.add_mem _ (degLE_mono (show (n : ℤ) + (e - 1) - 1 ≤ 1 + (n + e - 1) by
      omega) h1) (degLE_mono (show (n : ℤ) + (e - 1) ≤ 1 + (n + e - 1) by omega) h2)
    rwa [sub_add_cancel] at h3

lemma Top.add {n : ℕ} {f g : Fock ι k} (hf : Top n f) (hg : Top n g) : Top n (f + g) where
  cre_mem := by rw [_root_.map_add]; exact serLE_add hf.cre_mem hg.cre_mem
  sub_mem e v hv := by
    rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, add_mul, add_sub_add_comm]
    exact serLE_add (hf.sub_mem e v hv) (hg.sub_mem e v hv)

lemma Top.smul {n : ℕ} {f : Fock ι k} (hf : Top n f) (r : k) : Top n (r • f) where
  cre_mem N := by
    rw [crePoly_smul, HahnSeries.coeff_smul]; exact Submodule.smul_mem _ _ (hf.cre_mem N)
  sub_mem e v hv N := by
    have h1 : r • crePoly f * HahnSeries.C v = r • (crePoly f * HahnSeries.C v) := by
      rw [mul_comm, mul_comm (crePoly f)]
      exact (mulS (HahnSeries.C v)).map_smul r (crePoly f)
    rw [_root_.map_smul, LinearMap.smul_apply, crePoly_smul, h1, ← smul_sub, HahnSeries.coeff_smul]
    exact Submodule.smul_mem _ _ (hf.sub_mem e v hv N)

lemma top_monomial (n : ℕ) : ∀ s : ι × ℕ →₀ ℕ, s.degree = n → Top n (monomial s (1 : k)) := by
  classical
  induction n with
  | zero =>
    intro s hs
    rw [(Finsupp.degree_eq_zero_iff s).1 hs]; exact top_one
  | succ n ih =>
    intro s hs
    obtain ⟨a, ha⟩ : ∃ a, s a ≠ 0 := by
      by_contra h
      push Not at h
      rw [show s = 0 from Finsupp.ext h, _root_.map_zero] at hs
      omega
    have h1 : Finsupp.single a 1 + (s - Finsupp.single a 1) = s :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))
    have h2 : (s - Finsupp.single a 1).degree = n := by
      have := congrArg Finsupp.degree h1
      rw [_root_.map_add, Finsupp.degree_single, hs] at this
      omega
    rw [← h1, monomial_single_add, pow_one]
    exact (ih _ h2).X_mul a

lemma top_of_homogeneous {n : ℕ} {f : Fock ι k} (hf : f.IsHomogeneous n) : Top n f := by
  have h0 : Top n (0 : Fock ι k) :=
    ⟨fun N => by rw [_root_.map_zero]; exact Submodule.zero_mem _, fun e v _ N => by
      rw [_root_.map_zero, _root_.map_zero, zero_mul, LinearMap.zero_apply, sub_zero]
      exact Submodule.zero_mem _⟩
  rw [f.as_sum]
  refine Finset.sum_induction _ (Top n) (fun _ _ => Top.add) h0 fun s hs => ?_
  have h1 := (top_monomial (k := k) _ s rfl).smul (f.coeff s)
  rw [smul_monomial, smul_eq_mul, mul_one] at h1
  have h2 : s.degree = n := by
    by_contra h
    exact (mem_support_iff.1 hs) (hf.coeff_eq_zero h)
  rwa [h2] at h1

lemma coeff_crePoly (f v : Fock ι k) :
    Reg (crePoly f * HahnSeries.C v) ∧ (crePoly f * HahnSeries.C v).coeff 0 = f * v := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have : crePoly (C r : Fock ι k) * HahnSeries.C v = HahnSeries.C (C r * v) := by
      rw [crePoly, coe_eval₂Hom, eval₂_C, _root_.map_mul]; rfl
    rw [this]
    exact ⟨reg_C _, HahnSeries.coeff_single_same _ _⟩
  | add f g hf hg =>
    rw [_root_.map_add, add_mul, add_mul, HahnSeries.coeff_add, hf.2, hg.2]
    exact ⟨fun N hN => by rw [HahnSeries.coeff_add, hf.1 N hN, hg.1 N hN, add_zero], rfl⟩
  | mul_X f a hf =>
    rw [mul_comm f, crePoly_X_mul, mul_assoc, hf.1.coeff_zero, hf.2, mul_assoc]
    exact ⟨hf.1.mul a, rfl⟩

/-- The part of highest degree of `u_(-1) v` is `u v`. -/
theorem nprod_top {m n : ℕ} {u v : Fock ι k} (hu : u.IsHomogeneous m) (hv : v.IsHomogeneous n) :
    homogeneousComponent (m + n) (nprod (-1) u v) = u * v := by
  have h1 := (top_of_homogeneous hu).sub_mem n v (homogeneous_mem_degLE hv) 0
  rw [HahnSeries.coeff_sub, (coeff_crePoly u v).2] at h1
  have h2 : nprod (-1) u v = u * v + ((Y u v).coeff 0 - u * v) := by
    rw [nprod_apply, neg_neg, sub_self]; ring
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_homogeneousComponent, h2]
  split_ifs with h
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1 s (by omega), add_zero]
  · exact ((hu.mul hv).coeff_eq_zero h).symm

/-! ### Homogeneous components -/

lemma coeff_X_mul_pderiv (a : ι × ℕ) (v : Fock ι k) (s : ι × ℕ →₀ ℕ) :
    (X a * pderiv a v).coeff s = (s a : k) * v.coeff s := by
  classical
  induction v using MvPolynomial.induction_on' with
  | monomial t r =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial, nsmul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  | add p q hp hq =>
    rw [_root_.map_add, mul_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

variable [Fintype ι]

/-- The Euler operator as a sum of polarizations. -/
lemma coeff_euler {M : ℕ} {v : Fock ι k} (hM : ∀ a ∈ v.vars, a.2 < M) (s : ι × ℕ →₀ ℕ) :
    (∑ m ∈ Finset.range M, pol m m v).coeff s = (s.degree : k) * v.coeff s := by
  simp only [pol_apply]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_sum, coeff_X_mul_pderiv, ← Finset.sum_mul]
  by_cases h : v.coeff s = 0
  · rw [h, mul_zero, mul_zero]
  congr 1
  have h1 : ∀ a, s a ≠ 0 → a.2 < M := fun a ha => hM a
    ((mem_vars_iff_mem_support a).2 ⟨s, mem_support_iff.2 h, Finsupp.mem_support_iff.2 ha⟩)
  have h2 : s.degree = ∑ m ∈ Finset.range M, ∑ i, s (i, m) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_of_injOn (fun a : ι × ℕ => (a.2, a.1)) ?_ ?_ ?_ fun a _ => rfl)
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro a ha
      simpa using h1 a (Finsupp.mem_support_iff.1 ha)
    · rintro ⟨m, i⟩ _ hn
      by_contra h3
      exact hn ⟨(i, m), Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h3), rfl⟩
  rw [h2]; push_cast; rfl

/-- A subspace that is closed under the polarizations `x_p · ∂_p` contains the homogeneous parts of
its elements. -/
theorem component_mem [CharZero k] (U : Submodule k (Fock ι k))
    (hU : ∀ v ∈ U, ∀ p, pol p p v ∈ U) {v : Fock ι k} (hv : v ∈ U) (n : ℕ) :
    homogeneousComponent n v ∈ U := by
  set M := v.vars.sup Prod.snd + 1 with hM
  let E : Fock ι k →ₗ[k] Fock ι k := ∑ m ∈ Finset.range M, pol m m
  have hE : ∀ w, E w = ∑ m ∈ Finset.range M, pol m m w := fun w => LinearMap.sum_apply _ _ _
  -- the powers of the Euler operator
  have h1 : ∀ r : ℕ, (E ^ r) v = ∑ d ∈ Finset.range (v.totalDegree + 1),
      (d : k) ^ r • homogeneousComponent d v := by
    intro r
    induction r with
    | zero => simp [sum_homogeneousComponent]
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, ih, _root_.map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [_root_.map_smul, pow_succ, mul_smul]
      congr 1
      refine MvPolynomial.ext _ _ fun s => ?_
      rw [hE, coeff_euler, coeff_smul, coeff_homogeneousComponent, smul_eq_mul]
      · split_ifs with h
        · rw [h]
        · rw [mul_zero, mul_zero]
      · intro a ha
        obtain ⟨s, hs, has⟩ := (mem_vars_iff_mem_support a).1 ha
        rw [mem_support_iff, coeff_homogeneousComponent] at hs
        have : a ∈ v.vars := (mem_vars_iff_mem_support a).2 ⟨s, mem_support_iff.2 fun h => hs (by
          rw [h, ite_self]), has⟩
        exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) this)
  have h2 : ∀ r : ℕ, (E ^ r) v ∈ U := by
    intro r
    induction r with
    | zero => exact hv
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, hE]
      exact U.sum_mem fun m _ => hU _ ih m
  by_cases hn : n ∈ Finset.range (v.totalDegree + 1)
  · exact mem_of_powers U (Finset.range (v.totalDegree + 1)) (fun d => (d : k))
      Nat.cast_injective.injOn (fun d => homogeneousComponent d v) (fun r => h1 r ▸ h2 r) hn
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hn)]; exact U.zero_mem

/-- Let `I` be closed under the modes of the states `x_p · x_q` and under the modes `u_(-1)` of the
elements `u` of a space `U` that is itself closed under the former. Then `I` is closed under the
multiplication with the elements of `U`. -/
theorem mul_mem_of_modes [CharZero k] {U I : Submodule k (Fock ι k)}
    (hU : ∀ v ∈ U, ∀ (p : ℕ) (n : ℤ), nprod n (dot ι k p 0) v ∈ U)
    (hI : ∀ v ∈ I, ∀ (p : ℕ) (n : ℤ), nprod n (dot ι k p 0) v ∈ I)
    (hUI : ∀ u ∈ U, ∀ v ∈ I, nprod (-1) u v ∈ I) {u v : Fock ι k} (hu : u ∈ U) (hv : v ∈ I) :
    u * v ∈ I := by
  have cU := fun n => component_mem U (fun v hv p => (mem_of_modes U (hU v hv) p p).2.1) hu n
  have cI := fun {w} (hw : w ∈ I) n =>
    component_mem I (fun v hv p => (mem_of_modes I (hI v hv) p p).2.1) hw n
  rw [← sum_homogeneousComponent u, ← sum_homogeneousComponent v, Finset.sum_mul_sum]
  refine I.sum_mem fun a _ => I.sum_mem fun b _ => ?_
  rw [← nprod_top (homogeneousComponent_isHomogeneous a u)
    (homogeneousComponent_isHomogeneous b v)]
  exact cI (hUI _ (cU a) _ (cI hv b)) _

end TripleCoincidence
