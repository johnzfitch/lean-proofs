/-
"The Householder Seam is the Self-Cup of the Tautological Class", Remark 7.1 and the last part of
the proof of Proposition 7.1: the invariant polynomials of degree four of `F₄` on `𝒥°`.

* `exists_diagonal`: every element of `H₃(𝕆)` is moved to a real diagonal matrix by an automorphism;
* `exists_permute`: the automorphisms contain the permutations of the diagonal;
* `invariant_quartic`: a homogeneous polynomial of degree four on the trace-free part `𝒥°` that is
  invariant under all automorphisms is a multiple of `(tr x²)²`.

The paper cites these facts. The proof of the first one: the function `p ↦ ⟨p, x⟩` has a maximum on
the primitive idempotents, which form a compact set. Move the maximum to `E₃₃`. The first variation
shows that the entries `(1,3)` and `(2,3)` of the new element are zero. Then the same argument for
the idempotents orthogonal to `E₃₃` gives the entry `(1,2)`. On the diagonal matrices of trace zero
an invariant quartic is a binary form of degree four that is symmetric in `a`, `b`, `-a-b`, and such
a form is a multiple of `(a² + ab + b²)²`.
-/
import HouseholderSeam.Carrier
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial

namespace HouseholderSeam

open Matrix RotationSeparation

/-! ### Diagonal form -/

/-- The primitive idempotents with zeros in the row `k` and the entry `w` opposite to `k`. -/
lemma isPrimIdem_plane {k : Fin 3} {d : Fin 3 → ℝ} {w : Oct} (h0 : d k = 0)
    (h1 : d (k + 1) + d (k + 2) = 1) (h2 : d (k + 1) * d (k + 2) = Oct.normSq w) :
    IsPrimIdem (lO d (Pi.single k w)) := by
  have hz : Oct.normSq 0 = 0 := by simp [Oct.normSq]
  have hc : ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  have h11 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 ∧
      k + 1 ≠ k ∧ k + 2 ≠ k := by decide
  obtain ⟨e1, e2, e3, e4, n1, n2⟩ := h11 k
  have s1 : (Pi.single k w : Fin 3 → Oct) (k + 1) = 0 := Pi.single_eq_of_ne n1 _
  have s2 : (Pi.single k w : Fin 3 → Oct) (k + 2) = 0 := Pi.single_eq_of_ne n2 _
  refine ⟨?_, trace_eq_one_iff.2 ?_⟩
  · rw [Jm_self_lO]
    refine ext_lO ?_ fun l => ?_
    · rw [dg_lO, dg_lO]; funext i
      rcases hc i k with rfl | rfl | rfl
      · rw [s1, s2, hz, h0]; ring
      · rw [e1, e2, s2, hz, Pi.single_eq_same, ← h2]; linear_combination d (k + 1) * h1
      · rw [e3, e4, s1, hz, Pi.single_eq_same, ← h2]; linear_combination d (k + 2) * h1
    · rw [en_lO, en_lO]
      rcases hc l k with rfl | rfl | rfl
      · rw [s1, s2, h1, one_smul, mul_zero, star_zero, add_zero]
      · rw [e1, s1, s2, smul_zero, zero_mul, star_zero, add_zero]
      · rw [e4, s1, s2, smul_zero, mul_zero, star_zero, add_zero]
  · rw [tr_eq, dg_lO, ← Equiv.sum_comp (Equiv.addLeft k) d, Fin.sum_univ_three]
    change d (k + 0) + d (k + 1) + d (k + 2) = 1
    rw [add_zero, h0, zero_add, h1]

/-- The first variation: if the primitive idempotent `E_ii` maximizes `⟨p, x⟩` among the primitive
idempotents with zeros in the row `k ≠ i`, then the entry of `x` opposite to `k` is zero. -/
lemma en_eq_zero_of_max {x : H3 .O} {i k : Fin 3} (hik : i ≠ k)
    (h : ∀ p : H3 .O, IsPrimIdem p → dg p.1 k = 0 → ip p.1 x.1 ≤ dg x.1 i) : en x k = 0 := by
  by_contra hne
  set N := Oct.normSq (en x k) with hN
  have hp : 0 < N := lt_of_le_of_ne (normSq_nonneg' _) fun h => hne (eq_zero_of_normSq h.symm)
  -- the third index
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by
    have h1 : ∀ i k : Fin 3, i ≠ k →
        ∃ j : Fin 3, (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by decide
    exact h1 i k hik
  have hij : j ≠ i := by
    have h1 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(h1 k).symm, h1 k]
  have hkj : k ≠ j := by
    have h1 : ∀ k : Fin 3, k ≠ k + 1 ∧ k ≠ k + 2 := by decide
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(h1 k).2, (h1 k).1]
  have key : ∀ t : ℝ, 2 * t * N ≤ t ^ 2 * N * (dg x.1 i - dg x.1 j) := fun t => by
    have hs : 0 < 1 + t ^ 2 * N := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = (1 + t ^ 2 * N)⁻¹ := ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ inv_pos.2 hs
    have hr1 : r * (1 + t ^ 2 * N) = 1 := by rw [hr, inv_mul_cancel₀ hs.ne']
    let d : Fin 3 → ℝ := fun l => if l = i then r else if l = j then r * (t ^ 2 * N) else 0
    have hd : ∀ (f : ℝ → ℝ → Prop), (∀ a b, f a b → f b a) → f (d i) (d j) →
        f (d (k + 1)) (d (k + 2)) := fun f hf h => by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact hf _ _ h
    have hdi : d i = r := ite_eq_left rfl
    have hdj : d j = r * (t ^ 2 * N) := by simp [d, hij]
    have hdk : d k = 0 := by simp [d, hik.symm, hkj]
    have hw : Oct.normSq ((r * t) • en x k) = r * (r * (t ^ 2 * N)) := by
      have h2 : Oct.normSq ((r * t) • en x k) = (r * t) ^ 2 * N := by
        simp only [hN, Oct.normSq, Oct.fst_smul, Oct.snd_smul, Quaternion.normSq_smul]; ring
      rw [h2]; ring
    have hid : IsPrimIdem (lO d (Pi.single k ((r * t) • en x k))) := by
      refine isPrimIdem_plane hdk ?_ ?_
      · exact hd (fun a b => a + b = 1) (fun a b h => by rw [add_comm]; exact h) (by
          rw [hdi, hdj]; linear_combination hr1)
      · exact hd (fun a b => a * b = _) (fun a b h => by rw [mul_comm]; exact h) (by
          rw [hdi, hdj, hw])
    have h3 := h _ hid (by rw [dg_lO]; exact hdk)
    have h4 : ∀ y, inn 0 y = 0 := fun y => by rw [← re_mul_star, zero_mul]; rfl
    have h5 : inn ((r * t) • en x k) (en x k) = r * t * N := by
      rw [← re_mul_star, smul_mul_oct, re_smul_oct, re_mul_star, inn_self]
    have h6 : ∑ l, d l * dg x.1 l = r * dg x.1 i + r * (t ^ 2 * N) * dg x.1 j := by
      rw [← hdj, ← hdi]
      refine Finset.sum_eq_add i j hij.symm (fun l _ hl => ?_) (by simp) (by simp)
      simp [d, hl.1, hl.2]
    rw [ip_en] at h3
    simp only [en_lO, dg_lO] at h3
    rw [h6, Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl, h4])
      (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, h5] at h3
    have h7 : r * (2 * t * N) ≤ r * (t ^ 2 * N * (dg x.1 i - dg x.1 j)) := by
      linear_combination h3 - dg x.1 i * hr1
    exact le_of_mul_le_mul_left h7 hr0
  -- a small `t > 0`
  obtain ⟨D, hD⟩ : ∃ D, D = dg x.1 i - dg x.1 j := ⟨_, rfl⟩
  have h1 := key (1 / (|D| + 1))
  rw [← hD] at h1
  have h2 : 0 < |D| + 1 := by positivity
  have h3 : 2 * (1 / (|D| + 1)) * N * (|D| + 1) ^ 2 ≤
      (1 / (|D| + 1)) ^ 2 * N * D * (|D| + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h4 : 2 * (1 / (|D| + 1)) * N * (|D| + 1) ^ 2 = N * (2 * (|D| + 1)) := by field_simp
  have h5 : (1 / (|D| + 1)) ^ 2 * N * D * (|D| + 1) ^ 2 = N * D := by field_simp
  rw [h4, h5] at h3
  have h6 := le_of_mul_le_mul_left h3 hp
  have := le_abs_self D
  have := abs_nonneg D
  linarith

/-- A permutation matrix as an orthogonal matrix. -/
def permO (σ : Equiv.Perm (Fin 3)) : orthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of fun i j => if σ i = j then 1 else 0, (mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
    ext i j
    simp [mul_apply, one_apply])⟩

/-- The automorphisms of `H₃(𝕆)` contain the permutations of the three idempotents `E_ii`. -/
lemma permO_unitD (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    conjR .O (permO σ) (unitD .O (σ i)) = unitD .O i := by
  rw [unitD_eq, unitD_eq, conjR_vvT]
  congr 1
  funext j
  simp [permO, mulVec, dotProduct, Pi.single_apply]

lemma lO_eq_sum (d : Fin 3 → ℝ) : lO d 0 = ∑ i, d i • unitD .O i := by
  simp only [Fin.sum_univ_three, unitD_lO, lO_smul, lO_add]
  refine ext_lO ?_ fun k => ?_
  · rw [dg_lO, dg_lO]; funext i; fin_cases i <;> simp
  · rw [en_lO, en_lO]; simp

/-- `F₄` contains the permutations of the diagonal. -/
theorem exists_permute (σ : Equiv.Perm (Fin 3)) :
    ∃ g : AutJ .O, ∀ d : Fin 3 → ℝ, g (lO d 0) = lO (d ∘ σ) 0 := by
  refine ⟨conjR .O (permO σ), fun d => ?_⟩
  rw [lO_eq_sum, lO_eq_sum, ← Equiv.sum_comp σ]
  simp only [Fin.sum_univ_three, AutJ.map_add, AutJ.map_smul, permO_unitD, Function.comp]

lemma continuous_ip (x : H3 .O) : Continuous fun p : H3 .O => ip p.1 x.1 := by
  let f : H3 .O →ₗ[ℝ] ℝ :=
    { toFun := fun p => ip p.1 x.1
      map_add' := fun p q => ip_add_left _ _ _
      map_smul' := fun r p => ip_smul_left _ _ _ }
  exact f.continuous_of_finiteDimensional

/-- Every element of `H₃(𝕆)` is moved to a real diagonal matrix by an automorphism. -/
theorem exists_diagonal (x : H3 .O) : ∃ (g : AutJ .O) (d : Fin 3 → ℝ), g x = lO d 0 := by
  -- the maximum over all primitive idempotents is moved to `E₃₃`
  obtain ⟨p, hp, hmax⟩ := (isCompact_primIdem .O).exists_isMaxOn ⟨_, isPrimIdem_unitD 0⟩
    (continuous_ip x).continuousOn
  have hmax : ∀ q, IsPrimIdem q → ip q.1 x.1 ≤ ip p.1 x.1 := fun q hq => hmax hq
  obtain ⟨h, hh⟩ : ∃ h : AutJ .O, h p = unitD .O 2 := by
    obtain ⟨h, hh⟩ := exists_move hp
    refine ⟨conjR .O (permO (Equiv.swap 0 2)) * h, ?_⟩
    rw [AutJ.mul_apply, hh]
    exact permO_unitD (Equiv.swap 0 2) 2
  -- the maximum over the idempotents orthogonal to `E₃₃` is moved to `E₁₁`
  have hd0 : dg (unitD .O 0).1 2 = 0 := by rw [dg_unitD]; simp
  have hcomp : IsCompact ({q : H3 .O | IsPrimIdem q} ∩ {q | dg q.1 2 = 0}) :=
    (isCompact_primIdem .O).inter_right (isClosed_eq (continuous_dg 2) continuous_const)
  obtain ⟨q, ⟨hq, hq2⟩, hmaxq⟩ := hcomp.exists_isMaxOn ⟨_, isPrimIdem_unitD 0, hd0⟩
    (continuous_ip (h x)).continuousOn
  have hmaxq : ∀ r : H3 .O, IsPrimIdem r → dg r.1 2 = 0 → ip r.1 (h x).1 ≤ ip q.1 (h x).1 :=
    fun r hr h => hmaxq ⟨hr, h⟩
  obtain ⟨f, θ, hf0, hf2, hfq⟩ := exists_stab_three hq hq2
  set u := (refRot .O θ)⁻¹ * f with hu
  have hu2 : u (unitD .O 2) = unitD .O 2 := by
    rw [hu, AutJ.mul_apply, hf2]
    conv_lhs => rw [← refRot_unitD_two θ]
    rw [AutJ.inv_apply]
  have huq : u q = unitD .O 0 := by rw [hu, AutJ.mul_apply, hfq, AutJ.inv_apply]
  obtain ⟨y, hy⟩ : ∃ y, y = u (h x) := ⟨_, rfl⟩
  have h1 : ∀ r : H3 .O, IsPrimIdem r → ip r.1 y.1 ≤ dg y.1 2 := fun r hr => by
    rw [← ip_unitD, ← hu2, ← hh, hy, AutJ.ip_map, AutJ.ip_map, ip_move, ip_move]
    exact hmax _ ((hr.map _).map _)
  have h2 : ∀ r : H3 .O, IsPrimIdem r → dg r.1 2 = 0 → ip r.1 y.1 ≤ dg y.1 0 := fun r hr h0 => by
    rw [← ip_unitD, ← huq, hy, AutJ.ip_map, ip_move]
    refine hmaxq _ (hr.map _) ?_
    rw [← ip_unitD, ip_move, inv_inv, hu2, ip_unitD]; exact h0
  refine ⟨u * h, dg y.1, ?_⟩
  rw [AutJ.mul_apply, ← hy]
  refine ext_lO (dg_lO _ _).symm fun k => ?_
  rw [en_lO]
  fin_cases k
  · exact en_eq_zero_of_max (i := 2) (k := 0) (by decide) fun p hp _ => h1 p hp
  · exact en_eq_zero_of_max (i := 2) (k := 1) (by decide) fun p hp _ => h1 p hp
  · exact en_eq_zero_of_max (i := 0) (k := 2) (by decide) h2

/-! ### Quartics -/

/-- A binary form of degree four that is symmetric in the three numbers `a`, `b`, `-a-b` is a
multiple of `(a² + ab + b²)²`. -/
lemma binary_quartic {f : ℝ → ℝ → ℝ} {c : Fin 5 → ℝ}
    (hf : ∀ a b, f a b = c 0 * a ^ 4 + c 1 * a ^ 3 * b + c 2 * a ^ 2 * b ^ 2 + c 3 * a * b ^ 3 +
      c 4 * b ^ 4)
    (h1 : ∀ a b, f b a = f a b) (h2 : ∀ a b, f a (-a - b) = f a b) (a b : ℝ) :
    f a b = c 0 * (a ^ 2 + a * b + b ^ 2) ^ 2 := by
  simp only [hf] at h1 h2 ⊢
  have e1 := h1 1 0
  have e2 := h1 2 1
  have e3 := h2 1 0
  have e4 := h2 1 1
  have e5 := h2 1 2
  have e6 := h1 3 1
  norm_num at e1 e2 e3 e4 e5 e6
  have c4 : c 4 = c 0 := by linarith
  have c3 : c 3 = 2 * c 0 := by linarith
  have c1 : c 1 = 2 * c 0 := by linarith
  have c2 : c 2 = 3 * c 0 := by linarith
  rw [c1, c2, c3, c4]; ring

/-- A homogeneous polynomial of degree `k` scales by the factor `r ^ k`. -/
lemma eval_smul_of_homogeneous {n k : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P.IsHomogeneous k)
    (r : ℝ) (u : Fin n → ℝ) : MvPolynomial.eval (r • u) P = r ^ k * MvPolynomial.eval u P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i, d i = k := by
    rw [hP.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      Finsupp.notMem_support_iff.1 hi).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h]
  ring

/-- The restriction of a homogeneous polynomial of degree four to a plane is a binary form. -/
lemma exists_binary {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P.IsHomogeneous 4)
    (v w : Fin n → ℝ) : ∃ c : Fin 5 → ℝ, ∀ a b : ℝ, MvPolynomial.eval (a • v + b • w) P =
      c 0 * a ^ 4 + c 1 * a ^ 3 * b + c 2 * a ^ 2 * b ^ 2 + c 3 * a * b ^ 3 + c 4 * b ^ 4 := by
  -- the polynomial `t ↦ P(v + t w)`
  let g : Polynomial ℝ := MvPolynomial.aeval
    (fun i => Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X) P
  have hg : g.natDegree < 5 := by
    refine Nat.lt_succ_of_le (MvPolynomial.aeval_natDegree_le (n := 1) P hP.totalDegree_le _ ?_)
    intro i
    compute_degree
  have hg1 : ∀ t : ℝ, MvPolynomial.eval (v + t • w) P = g.eval t := fun t => by
    have h : g.eval t = Polynomial.aeval t g := (Polynomial.coe_aeval_eq_eval t ▸ rfl)
    rw [h, MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
    change MvPolynomial.aeval _ P = _
    congr 2
    funext i
    change v i + t * w i =
      Polynomial.aeval t (Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X)
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  refine ⟨fun i => g.coeff i, fun a b => ?_⟩
  have h1 : ∀ a : ℝ, a ≠ 0 → MvPolynomial.eval (a • v + b • w) P =
      g.coeff 0 * a ^ 4 + g.coeff 1 * a ^ 3 * b + g.coeff 2 * a ^ 2 * b ^ 2 +
        g.coeff 3 * a * b ^ 3 + g.coeff 4 * b ^ 4 := fun a ha => by
    have h2 : a • v + b • w = a • (v + (b / a) • w) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ha]
    rw [h2, eval_smul_of_homogeneous hP, hg1, Polynomial.eval_eq_sum_range' hg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    field_simp
    ring
  -- the case `a = 0` by continuity
  have h3 : (fun a : ℝ => MvPolynomial.eval (a • v + b • w) P) = fun a =>
      g.coeff 0 * a ^ 4 + g.coeff 1 * a ^ 3 * b + g.coeff 2 * a ^ 2 * b ^ 2 +
        g.coeff 3 * a * b ^ 3 + g.coeff 4 * b ^ 4 := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) ?_ (by fun_prop) fun a ha => h1 a ha
    exact (MvPolynomial.continuous_eval P).comp (by fun_prop)
  exact congrFun h3 a

/-- **Remark 7.1**, "every invariant quartic is a multiple of `(Tr x²)²`": let `P` be a homogeneous
polynomial of degree four in any linear coordinates `e` of `𝒥°`. If the function `x ↦ P(e x)` is
invariant under all automorphisms of `H₃(𝕆)`, then `P(e x) = c (tr x²)²` with a real number `c`.
Here `ip x x = tr (x ∘ x)`. -/
theorem invariant_quartic {e : VJ .O ≃ₗ[ℝ] (Fin 26 → ℝ)} {P : MvPolynomial (Fin 26) ℝ}
    (hP : P.IsHomogeneous 4)
    (h : ∀ (g : AutJ .O) (x : VJ .O),
      MvPolynomial.eval (e (onV g x)) P = MvPolynomial.eval (e x) P) :
    ∃ c : ℝ, ∀ x : VJ .O, MvPolynomial.eval (e x) P = c * ip x.1.1 x.1.1 ^ 2 := by
  -- the diagonal matrices of trace zero
  let D : ℝ → ℝ → VJ .O := fun a b => ⟨lO ![a, b, -a - b] 0, by
    rw [mem_VJ, tr_eq, dg_lO, Fin.sum_univ_three]; simp⟩
  have hD : ∀ a b, D a b = a • D 1 0 + b • D 0 1 := fun a b => Subtype.ext (by
    change lO _ 0 = a • lO _ 0 + b • lO _ 0
    rw [lO_smul, lO_smul, lO_add]
    refine ext_lO ?_ fun k => ?_
    · rw [dg_lO, dg_lO]; funext i; fin_cases i <;> simp; ring
    · rw [en_lO, en_lO]; simp)
  obtain ⟨c, hc⟩ := exists_binary hP (e (D 1 0)) (e (D 0 1))
  have hc' : ∀ a b, MvPolynomial.eval (e (D a b)) P = c 0 * a ^ 4 + c 1 * a ^ 3 * b +
      c 2 * a ^ 2 * b ^ 2 + c 3 * a * b ^ 3 + c 4 * b ^ 4 := fun a b => by
    rw [hD, map_add, map_smul, map_smul, hc]
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)) (a b a' b' : ℝ),
      ![a, b, -a - b] ∘ σ = ![a', b', -a' - b'] →
      MvPolynomial.eval (e (D a' b')) P = MvPolynomial.eval (e (D a b)) P := by
    intro σ a b a' b' hσ
    obtain ⟨g, hg⟩ := exists_permute σ
    have h1 : D a' b' = onV g (D a b) := Subtype.ext (by
      change lO _ 0 = g (lO _ 0); rw [hg, hσ])
    rw [h1, h]
  have key := binary_quartic hc'
    (fun a b => hperm (Equiv.swap 0 1) a b b a (by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]; ring))
    (fun a b => hperm (Equiv.swap 1 2) a b a (-a - b) (by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]))
  refine ⟨c 0 / 4, fun x => ?_⟩
  obtain ⟨g, d, hd⟩ := exists_diagonal x.1
  have h1 : onV g x = D (d 0) (d 1) := by
    refine Subtype.ext ?_
    change g x.1 = lO _ 0
    have h2 : d 0 + d 1 + d 2 = 0 := by
      have := mem_VJ.1 (onV g x).2
      rw [onV_apply, hd, tr_eq, dg_lO, Fin.sum_univ_three] at this
      exact this
    rw [hd]; congr 1
    funext i; fin_cases i <;> simp; linarith
  have h2 : ip x.1.1 x.1.1 = 2 * (d 0 ^ 2 + d 0 * d 1 + d 1 ^ 2) := by
    have h3 : ip (onV g x).1.1 (onV g x).1.1 = ip x.1.1 x.1.1 := AutJ.ip_map _ _ _
    have h4 : ∀ y, inn 0 y = 0 := fun y => by rw [← re_mul_star, zero_mul]; rfl
    rw [← h3, h1, ip_en]
    simp only [D, dg_lO, en_lO, Fin.sum_univ_three]
    simp [h4]; ring
  rw [← h g, h1, key, h2]; ring

end HouseholderSeam
