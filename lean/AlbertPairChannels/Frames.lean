/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", Section
2.2: idempotents, Jordan frames and Peirce projections, Proposition 2.6 (the shared square) and
item (6) of Proposition 2.9.

The spectral projections of `L_p` for an idempotent `p` are written as polynomials in `L_p`: `Π¹ =
P(p)`, `Π⁰ = P(e - p)` and `Π^{1/2} = 4 (L_p - L_p²)`. Every Jordan frame is moved to the diagonal
frame by an automorphism (`frame_conj`), so that statements on a frame are checked on the entries
of the matrix.
-/
import AlbertPairChannels.Quadratic
import Mathlib.Data.Fintype.Perm

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### Permutations of the diagonal -/

/-- A permutation of the diagonal is given by an automorphism. -/
lemma exists_perm (σ : Equiv.Perm (Fin 3)) : ∃ g : F4, ∀ d, g (diag d) = diag (d ∘ σ) := by
  have h : ∀ σ : Equiv.Perm (Fin 3), ∃ j, (∀ k, σ k = k + j) ∨ ∀ k, σ k = -k + j := by decide
  obtain ⟨j, h | h⟩ := h σ
  · exact ⟨cyc j, fun d => J.ext (fun k => by simp [h]) fun k => by simp⟩
  · exact ⟨swap * cyc j, fun d => J.ext (fun k => by simp [h]) fun k => by simp⟩

/-! ### Idempotents -/

lemma diag_idem {d : Fin 3 → ℝ} (h : diag d * diag d = diag d) (k : Fin 3) : d k = 0 ∨ d k = 1 := by
  rw [diag_mul_diag] at h
  have := congrFun (diag_injective h) k
  rw [Pi.mul_apply] at this
  rcases mul_eq_zero.1 (show d k * (d k - 1) = 0 by linarith) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma dg_E (i k : Fin 3) : (E i).dg k = if k = i then 1 else 0 := by
  rw [E, dg_diag, Pi.single_apply]
@[simp] lemma en_E (i k : Fin 3) : (E i).en k = 0 := en_diag _ k

lemma E_mul_self (i : Fin 3) : E i * E i = E i := by
  rw [E, diag_mul_diag]; congr 1; funext k; by_cases h : k = i <;> simp [h]

lemma E_mul_E {i j : Fin 3} (h : i ≠ j) : E i * E j = 0 := by
  rw [E, E, diag_mul_diag]
  refine J.ext (fun k => ?_) fun k => by simp
  rw [dg_diag, dg_zero, Pi.mul_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) h
  · ring
  · ring
  · ring

@[simp] lemma tr_E (i : Fin 3) : tr (E i) = 1 := by rw [E, tr_diag]; simp

lemma sum_E : ∑ i, E i = 1 := by
  rw [← diag_one, diag_eq_sum]; simp

lemma E_ne_zero (i : Fin 3) : E i ≠ 0 := fun h => by
  have := congrArg tr h
  rw [tr_E, map_zero] at this
  exact one_ne_zero this

/-- A primitive idempotent: an idempotent `p ≠ 0` that is not a sum of two orthogonal idempotents
different from zero. -/
def IsPrimitive (p : J) : Prop :=
  p * p = p ∧ p ≠ 0 ∧ ∀ u v, u * u = u → v * v = v → u * v = 0 → u + v = p → u = 0 ∨ v = 0

lemma tr_idem_nonneg {p : J} (h : p * p = p) : 0 ≤ tr p := by rw [← h]; exact tr_mul_self_nonneg p

lemma idem_eq_zero {p : J} (h : p * p = p) (h0 : tr p = 0) : p = 0 :=
  eq_zero_of_tr_mul_self (by rw [h, h0])

/-- The trace of an idempotent is `0`, `1`, `2` or `3`, and it decides the idempotent up to an
automorphism. -/
lemma exists_idem {p : J} (h : p * p = p) :
    ∃ g : F4, g p = 0 ∨ g p = E 0 ∨ g p = 1 - E 0 ∨ g p = 1 := by
  obtain ⟨g, d, hg⟩ := exists_diag p
  have hd := diag_idem (d := d) (by rw [← hg, ← F4.map_mul, h])
  have hz : diag 0 = 0 := J.ext (fun k => by simp) fun k => by simp
  have key : ∃ σ : Equiv.Perm (Fin 3), d ∘ σ = 0 ∨ d ∘ σ = Pi.single 0 1 ∨
      d ∘ σ = 1 - Pi.single 0 1 ∨ d ∘ σ = 1 := by
    have hb : ∃ b : Fin 3 → Bool, d = fun k => if b k then 1 else 0 := by
      refine ⟨fun k => decide (d k = 1), funext fun k => ?_⟩
      rcases hd k with h | h <;> simp [h]
    obtain ⟨b, rfl⟩ := hb
    have hf : ∀ b : Fin 3 → Bool, ∃ σ : Equiv.Perm (Fin 3), (∀ k, b (σ k) = false) ∨
        (∀ k, b (σ k) = decide (k = 0)) ∨ (∀ k, b (σ k) = !decide (k = 0)) ∨
        ∀ k, b (σ k) = true := by decide
    obtain ⟨σ, h | h | h | h⟩ := hf b
    · exact ⟨σ, Or.inl (funext fun k => by simp [h])⟩
    · exact ⟨σ, Or.inr (Or.inl (funext fun k => by simp [h, Pi.single_apply]))⟩
    · refine ⟨σ, Or.inr (Or.inr (Or.inl (funext fun k => ?_)))⟩
      by_cases hk : k = 0 <;> simp [h, hk]
    · exact ⟨σ, Or.inr (Or.inr (Or.inr (funext fun k => by simp [h])))⟩
  obtain ⟨σ, hσ⟩ := key
  obtain ⟨f, hf⟩ := exists_perm σ
  refine ⟨f * g, ?_⟩
  rw [F4.mul_apply, hg, hf]
  rcases hσ with h | h | h | h <;> rw [h]
  · exact Or.inl hz
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [← diag_one]
    exact J.ext (fun k => by simp [E]) fun k => by simp [E]
  · exact Or.inr (Or.inr (Or.inr diag_one))

/-- An idempotent of trace one is moved to `E_i` by an automorphism. -/
theorem exists_map_E {p : J} (h : p * p = p) (h1 : tr p = 1) (i : Fin 3) :
    ∃ g : F4, g p = E i := by
  obtain ⟨g, hg⟩ := exists_idem h
  have ht := F4.tr_map g p
  rw [h1] at ht
  have h0 : g p = E 0 := by
    rcases hg with h | h | h | h
    · rw [h, map_zero] at ht; norm_num at ht
    · exact h
    · rw [h, map_sub, tr_one, tr_E] at ht; norm_num at ht
    · rw [h, tr_one] at ht; norm_num at ht
  refine ⟨cyc (-i) * g, ?_⟩
  rw [F4.mul_apply, h0]
  refine J.ext (fun k => ?_) fun k => by simp [E]
  simp [E, Pi.single_apply, sub_eq_zero, ← sub_eq_add_neg]

/-- The primitive idempotents are the idempotents of trace one. -/
theorem isPrimitive_iff {p : J} : IsPrimitive p ↔ p * p = p ∧ tr p = 1 := by
  constructor
  · rintro ⟨h, h0, h2⟩
    refine ⟨h, ?_⟩
    obtain ⟨g, hg⟩ := exists_idem h
    have key : ∀ i, g p * E i = E i → g p = E i := fun i hi => by
      have hi' : p * g⁻¹ (E i) = g⁻¹ (E i) := F4.injective g (by
        rw [F4.map_mul, F4.apply_inv, hi])
      have hE : g⁻¹ (E i) * g⁻¹ (E i) = g⁻¹ (E i) := by rw [← F4.map_mul, E_mul_self]
      rcases h2 (g⁻¹ (E i)) (p - g⁻¹ (E i)) hE
        (by rw [mul_sub, sub_mul, sub_mul, h, mul_comm _ p, hi', hE]; abel)
        (by rw [mul_sub, mul_comm _ p, hi', hE, sub_self]) (by abel) with h3 | h3
      · refine absurd ?_ (E_ne_zero i)
        rw [← F4.apply_inv g (E i), h3, F4.map_zero]
      · rw [sub_eq_zero.1 h3, F4.apply_inv]
    rcases hg with h | h | h | h
    · exact absurd (F4.injective g (h.trans (F4.map_zero g).symm)) h0
    · rw [← F4.tr_map g, h, tr_E]
    · have := key 1 (by rw [h, sub_mul, one_mul, E_mul_E (by decide), sub_zero])
      rw [← F4.tr_map g, this, tr_E]
    · rw [← F4.tr_map g, key 0 (by rw [h, one_mul]), tr_E]
  · rintro ⟨h, h1⟩
    refine ⟨h, fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1, ?_⟩
    intro u v hu hv _ hs
    have ht : tr u + tr v = 1 := by rw [← map_add, hs, h1]
    have hint : ∀ w : J, w * w = w → tr w = 0 ∨ 1 ≤ tr w := fun w hw => by
      obtain ⟨g, hg⟩ := exists_idem hw
      rw [← F4.tr_map g]
      rcases hg with h | h | h | h <;> rw [h] <;> simp; norm_num
    have hv0 := tr_idem_nonneg hv
    rcases hint u hu with h2 | h2
    · exact Or.inl (idem_eq_zero hu h2)
    · exact Or.inr (idem_eq_zero hv (by linarith))

/-! ### Jordan frames -/

/-- A Jordan frame: an ordered triple of primitive orthogonal idempotents with sum `e`. -/
structure IsFrame (e : Fin 3 → J) : Prop where
  prim : ∀ i, IsPrimitive (e i)
  orth : ∀ i j, i ≠ j → e i * e j = 0
  sum : ∑ i, e i = 1

lemma IsFrame.idem {e : Fin 3 → J} (h : IsFrame e) (i : Fin 3) : e i * e i = e i := (h.prim i).1

/-- The diagonal frame. -/
theorem isFrame_E : IsFrame E :=
  ⟨fun i => isPrimitive_iff.2 ⟨E_mul_self i, tr_E i⟩, fun _ _ => E_mul_E, sum_E⟩

lemma IsFrame.map {e : Fin 3 → J} (h : IsFrame e) (g : F4) : IsFrame fun i => g (e i) := by
  refine ⟨fun i => isPrimitive_iff.2 ⟨?_, ?_⟩, fun i j hij => ?_, ?_⟩
  · rw [← F4.map_mul, h.idem]
  · rw [F4.tr_map]; exact (isPrimitive_iff.1 (h.prim i)).2
  · rw [← F4.map_mul, h.orth i j hij, F4.map_zero]
  · rw [← F4.map_sum, h.sum, F4.map_one]

/-- Every Jordan frame is moved to the diagonal frame by an automorphism. -/
theorem frame_conj {e : Fin 3 → J} (h : IsFrame e) : ∃ g : F4, ∀ i, g (e i) = E i := by
  -- the coefficients of a combination of the frame
  have hm : ∀ a b : Fin 3 → ℝ, (∑ i, a i • e i) * (∑ i, b i • e i) = ∑ i, (a i * b i) • e i := by
    intro a b
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_eq_single i]
    · rw [smul_mul_smul_comm, h.idem]
    · intro j _ hj
      rw [smul_mul_smul_comm, h.orth i j (Ne.symm hj), smul_zero]
    · exact fun hi => absurd (mem_univ i) hi
  obtain ⟨g, d, hg⟩ := exists_diag (∑ i : Fin 3, ((i : ℕ) : ℝ) • e i)
  -- the frame elements are polynomials in the combination with the coefficients `0, 1, 2`
  have hp : ∀ i, ∃ f : ℝ → ℝ, (∀ j : Fin 3, f ((j : ℕ) : ℝ) = if j = i then 1 else 0) ∧
      g (e i) = diag fun k => f (d k) := by
    intro i
    have hq : ∀ a b c : ℝ, g (∑ j : Fin 3, (a + b * ((j : ℕ) : ℝ) +
        c * (((j : ℕ) : ℝ) * ((j : ℕ) : ℝ))) • e j) =
        diag fun k => a + b * d k + c * (d k * d k) := by
      intro a b c
      have : ∑ j : Fin 3, (a + b * ((j : ℕ) : ℝ) + c * (((j : ℕ) : ℝ) * ((j : ℕ) : ℝ))) • e j =
          a • (1 : J) + b • (∑ j : Fin 3, ((j : ℕ) : ℝ) • e j) +
            c • ((∑ j : Fin 3, ((j : ℕ) : ℝ) • e j) * ∑ j : Fin 3, ((j : ℕ) : ℝ) • e j) := by
        rw [hm, ← h.sum, smul_sum, smul_sum, smul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by module
      rw [this, F4.map_add, F4.map_add, F4.map_smul, F4.map_smul, F4.map_smul, F4.map_mul, hg,
        F4.map_one, ← diag_one, diag_mul_diag, diag_smul, diag_smul, diag_smul, diag_add, diag_add]
      congr 1; funext k; simp
    have hs : ∀ f : ℝ → ℝ, (∀ j : Fin 3, f ((j : ℕ) : ℝ) = if j = i then 1 else 0) →
        ∑ j : Fin 3, f ((j : ℕ) : ℝ) • e j = e i := fun f hf => by
      rw [sum_eq_single i]
      · rw [hf, ite_eq_left rfl, one_smul]
      · intro j _ hj; rw [hf, ite_eq_right hj, zero_smul]
      · exact fun hi => absurd (mem_univ i) hi
    have fin : ∃ a b c : ℝ, ∀ j : Fin 3, a + b * ((j : ℕ) : ℝ) +
        c * (((j : ℕ) : ℝ) * ((j : ℕ) : ℝ)) = if j = i then 1 else 0 := by
      fin_cases i
      · exact ⟨1, -3 / 2, 1 / 2, fun j => by fin_cases j <;> norm_num⟩
      · exact ⟨0, 2, -1, fun j => by fin_cases j <;> norm_num⟩
      · exact ⟨0, -1 / 2, 1 / 2, fun j => by fin_cases j <;> norm_num⟩
    obtain ⟨a, b, c, habc⟩ := fin
    exact ⟨fun t => a + b * t + c * (t * t), habc,
      by rw [← hq, ← hs (fun t => a + b * t + c * (t * t)) habc]⟩
  choose f hf1 hf2 using hp
  -- each frame element is a diagonal idempotent
  have h01 : ∀ i k, f i (d k) = 0 ∨ f i (d k) = 1 := fun i k =>
    diag_idem (d := fun k => f i (d k)) (by rw [← hf2, ← F4.map_mul, h.idem]) k
  have hex : ∀ i, ∃ k, f i (d k) = 1 := fun i => by
    by_contra hn
    push Not at hn
    refine (h.prim i).2.1 (F4.injective g ?_)
    rw [hf2, F4.map_zero]
    exact J.ext (fun k => by rw [dg_diag, dg_zero]; exact (h01 i k).resolve_right (hn k))
      fun k => by simp
  choose τ hτ using hex
  have horth : ∀ i j k, i ≠ j → f i (d k) = 1 → f j (d k) = 0 := fun i j k hij hk => by
    have := congrArg (fun x => (g x).dg k) (h.orth i j hij)
    simp only [F4.map_mul, hf2, diag_mul_diag, dg_diag, Pi.mul_apply, F4.map_zero, dg_zero, hk,
      one_mul] at this
    exact this
  have hinj : Function.Injective τ := fun i j hij => by
    by_contra hn
    have := horth i j (τ i) hn (hτ i)
    rw [hij, hτ j] at this
    exact one_ne_zero this
  obtain ⟨g', hg'⟩ := exists_perm (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj))
  refine ⟨g' * g, fun i => ?_⟩
  rw [F4.mul_apply, hf2, hg', E]
  congr 1
  funext k
  change f i (d (τ k)) = _
  rw [Pi.single_apply]
  split_ifs with hk
  · rw [hk, hτ]
  · exact horth k i (τ k) hk (hτ k)

/-! ### Peirce projections -/

/-- The spectral projection of `L_p` for the eigenvalue `1`. -/
noncomputable def peirce1 (p : J) : J →ₗ[ℝ] J := P p
/-- The spectral projection of `L_p` for the eigenvalue `0`. -/
noncomputable def peirce0 (p : J) : J →ₗ[ℝ] J := P (1 - p)
/-- The spectral projection of `L_p` for the eigenvalue `1/2`. -/
noncomputable def peirceHalf (p : J) : J →ₗ[ℝ] J := (4 : ℝ) • (L p - L p ∘ₗ L p)

lemma peirce0_apply {p : J} (h : p * p = p) (x : J) :
    peirce0 p x = x - (3 : ℝ) • (p * x) + (2 : ℝ) • (p * (p * x)) := by
  rw [peirce0, P_apply]
  simp only [sub_mul, mul_sub, one_mul, mul_one, h]
  module

lemma peirce1_apply {p : J} (h : p * p = p) (x : J) :
    peirce1 p x = (2 : ℝ) • (p * (p * x)) - p * x := by rw [peirce1, P_apply, h]

lemma peirceHalf_apply (p x : J) :
    peirceHalf p x = (4 : ℝ) • (p * x - p * (p * x)) := rfl

/-- `L_p (L_p - 1/2) (L_p - 1) = 0` for an idempotent `p`. -/
lemma idem_cubic {p : J} (h : p * p = p) (x : J) :
    p * (p * (p * x)) = (3 / 2 : ℝ) • (p * (p * x)) - (1 / 2 : ℝ) • (p * x) := by
  obtain ⟨g, d, hg⟩ := exists_diag p
  have hd := diag_idem (d := d) (by rw [← hg, ← F4.map_mul, h])
  refine F4.injective g ?_
  simp only [F4.map_sub, F4.map_smul, F4.map_mul, hg]
  refine J.ext (fun k => ?_) fun k => ?_
  · simp only [J.dg_sub, J.dg_smul, dg_diag_mul]
    rcases hd k with h | h <;> rw [h] <;> ring
  · simp only [J.en_sub, J.en_smul, en_diag_mul]
    rcases hd (k + 1) with h | h <;> rcases hd (k + 2) with h' | h' <;> rw [h, h'] <;> module

/-- The three maps are the spectral projections of `L_p`: their sum is the identity and `L_p` is
`1`, `1/2`, `0` on their ranges. -/
theorem peirce_spectral {p : J} (h : p * p = p) (x : J) :
    peirce1 p x + peirceHalf p x + peirce0 p x = x ∧ p * peirce1 p x = peirce1 p x ∧
      p * peirceHalf p x = (1 / 2 : ℝ) • peirceHalf p x ∧ p * peirce0 p x = 0 := by
  rw [peirce1_apply h, peirce0_apply h, peirceHalf_apply]
  simp only [mul_sub, mul_add, mul_smul_comm, idem_cubic h]
  refine ⟨by module, by module, by module, by module⟩

/-- On an eigenvector of `L_p` for the eigenvalue `1`. -/
lemma peirce_of_one {p x : J} (h : p * p = p) (hx : p * x = x) :
    peirce1 p x = x ∧ peirceHalf p x = 0 ∧ peirce0 p x = 0 := by
  rw [peirce1_apply h, peirce0_apply h, peirceHalf_apply, hx, hx]
  refine ⟨by module, by module, by module⟩

/-- On an eigenvector of `L_p` for the eigenvalue `0`. -/
lemma peirce_of_zero {p x : J} (h : p * p = p) (hx : p * x = 0) :
    peirce1 p x = 0 ∧ peirceHalf p x = 0 ∧ peirce0 p x = x := by
  rw [peirce1_apply h, peirce0_apply h, peirceHalf_apply, hx, mul_zero]
  refine ⟨by module, by module, by module⟩

/-- On an eigenvector of `L_p` for the eigenvalue `1/2`. -/
lemma peirce_of_half {p x : J} (h : p * p = p) (hx : p * x = (1 / 2 : ℝ) • x) :
    peirce1 p x = 0 ∧ peirceHalf p x = x ∧ peirce0 p x = 0 := by
  rw [peirce1_apply h, peirce0_apply h, peirceHalf_apply, hx, mul_smul_comm, hx]
  refine ⟨by module, by module, by module⟩

lemma peirce0_map (g : F4) (p x : J) : peirce0 (g p) (g x) = g (peirce0 p x) := by
  rw [peirce0, peirce0, ← F4.P_map, F4.map_sub, F4.map_one]
lemma peirce1_map (g : F4) (p x : J) : peirce1 (g p) (g x) = g (peirce1 p x) := by
  rw [peirce1, peirce1, ← F4.P_map]
lemma peirceHalf_map (g : F4) (p x : J) : peirceHalf (g p) (g x) = g (peirceHalf p x) := by
  rw [peirceHalf_apply, peirceHalf_apply, F4.map_smul, F4.map_sub, F4.map_mul, F4.map_mul,
    F4.map_mul]

lemma dg_E_mul (i : Fin 3) (x : J) (k : Fin 3) :
    (E i * x).dg k = if k = i then x.dg k else 0 := by
  rw [E, dg_diag_mul, Pi.single_apply]; split_ifs <;> ring

lemma en_E_mul (i : Fin 3) (x : J) (k : Fin 3) :
    (E i * x).en k = if k = i then 0 else (1 / 2 : ℝ) • x.en k := by
  have h : ∀ i k : Fin 3, (k = i ∧ k + 1 ≠ i ∧ k + 2 ≠ i) ∨ (k ≠ i ∧ k + 1 = i ∧ k + 2 ≠ i) ∨
      (k ≠ i ∧ k + 1 ≠ i ∧ k + 2 = i) := by decide
  rw [E, en_diag_mul, Pi.single_apply, Pi.single_apply]
  rcases h i k with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

lemma dg_peirce0_E (i : Fin 3) (x : J) (k : Fin 3) :
    (peirce0 (E i) x).dg k = if k = i then 0 else x.dg k := by
  rw [peirce0_apply (E_mul_self i)]
  simp only [J.dg_add, J.dg_sub, J.dg_smul, dg_E_mul]
  split_ifs <;> ring

lemma en_peirce0_E (i : Fin 3) (x : J) (k : Fin 3) :
    (peirce0 (E i) x).en k = if k = i then x.en k else 0 := by
  rw [peirce0_apply (E_mul_self i)]
  simp only [J.en_add, J.en_sub, J.en_smul, en_E_mul]
  split_ifs <;> module

lemma dg_peirceHalf_E (i : Fin 3) (x : J) (k : Fin 3) : (peirceHalf (E i) x).dg k = 0 := by
  rw [peirceHalf_apply]
  simp only [J.dg_sub, J.dg_smul, dg_E_mul]
  split_ifs <;> ring

lemma en_peirceHalf_E (i : Fin 3) (x : J) (k : Fin 3) :
    (peirceHalf (E i) x).en k = if k = i then 0 else x.en k := by
  rw [peirceHalf_apply]
  simp only [J.en_sub, J.en_smul, en_E_mul]
  split_ifs <;> module

lemma peirce1_E (i : Fin 3) (x : J) : peirce1 (E i) x = x.dg i • E i := by
  rw [peirce1_apply (E_mul_self i)]
  refine J.ext (fun k => ?_) fun k => ?_
  · simp only [J.dg_sub, J.dg_smul, dg_E_mul, dg_E]
    split_ifs with h
    · rw [h]; ring
    · ring
  · simp only [J.en_sub, J.en_smul, en_E_mul, en_E]
    split_ifs <;> module

/-- `Π¹_p x = ⟨x, p⟩ p` for a primitive idempotent `p`. -/
lemma peirce1_eq {p : J} (hp : IsPrimitive p) (x : J) : peirce1 p x = inner ℝ x p • p := by
  obtain ⟨h, h1⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E h h1 0
  refine F4.injective g ?_
  rw [← peirce1_map, F4.map_smul, ← F4.inner_map g, hg, peirce1_E]
  congr 1
  rw [real_inner_comm, inner_eq, tr_eq, dg_E_mul, dg_E_mul, dg_E_mul]; simp

/-! ### The shared square -/

/-- `E_off = J₁₂ ⊕ J₂₃ ⊕ J₃₁`, the elements without a component on the frame. -/
noncomputable def Eoff (e : Fin 3 → J) : Submodule ℝ J := ⨅ a, LinearMap.ker (peirce1 (e a))

lemma mem_Eoff {e : Fin 3 → J} {r : J} : r ∈ Eoff e ↔ ∀ a, peirce1 (e a) r = 0 := by
  rw [Eoff, Submodule.mem_iInf]; rfl

/-- **Proposition 2.6** (the shared square): for a Jordan frame `(e₁, e₂, e₃)` and `r ∈ E_off`, the
sum of `H_a(π_a r) = Π⁰_a((π_a r) ∘ (π_a r))` with `π_a = Π^{1/2}_a` is `r ∘ r`. -/
theorem shared_square {e : Fin 3 → J} (he : IsFrame e) {r : J} (hr : r ∈ Eoff e) :
    ∑ a, peirce0 (e a) (peirceHalf (e a) r * peirceHalf (e a) r) = r * r := by
  obtain ⟨g, hg⟩ := frame_conj he
  have h0 : ∀ a, (g r).dg a = 0 := fun a => by
    have h := congrArg (fun x => (g x).dg a) (mem_Eoff.1 hr a)
    simp only [← peirce1_map, hg, peirce1_E, F4.map_zero, J.dg_smul, dg_zero] at h
    simpa [dg_E] using h
  refine F4.injective g ?_
  rw [F4.map_sum, F4.map_mul]
  simp only [← peirce0_map, F4.map_mul, ← peirceHalf_map, hg]
  have n1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have n2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  have n3 : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [← dgL_apply, map_sum, sum_cyc _ k]
    simp only [dgL_apply, dg_peirce0_E, dg_mul, dg_peirceHalf_E, en_peirceHalf_E, h0,
      n1 k, n2 k, n3 k, (n1 k).symm, (n2 k).symm, (n3 k).symm, ite_true, ite_false, inn_zero_left]
    ring
  · rw [← enL_apply, map_sum, sum_cyc _ k]
    simp only [enL_apply, en_peirce0_E, en_mul, dg_peirceHalf_E, en_peirceHalf_E, h0,
      n1 k, n2 k, n3 k, (n1 k).symm, (n2 k).symm, (n3 k).symm, ite_true, ite_false]
    module

/-! ### Peirce triple products -/

/-- The Jordan triple product `{a, b, c} = (a ∘ b) ∘ c + (b ∘ c) ∘ a - (a ∘ c) ∘ b`. -/
noncomputable def triple (a b c : J) : J := (a * b) * c + (b * c) * a - (a * c) * b

/-- The square of an element of `J_{1/2}(p)` has no component in `J_{1/2}(p)`. -/
lemma peirceHalf_mul {p u v : J} (hp : IsPrimitive p) (hu : p * u = (1 / 2 : ℝ) • u)
    (hv : p * v = (1 / 2 : ℝ) • v) : p * (p * (u * v)) = p * (u * v) := by
  obtain ⟨h, h1⟩ := isPrimitive_iff.1 hp
  obtain ⟨g, hg⟩ := exists_map_E h h1 0
  have key : ∀ w, p * w = (1 / 2 : ℝ) • w → (∀ k, (g w).dg k = 0) ∧ (g w).en 0 = 0 :=
    fun w hw => by
      have h2 := congrArg g hw
      rw [F4.map_mul, hg, F4.map_smul] at h2
      constructor
      · intro k
        have h3 := congrArg (fun x => J.dg x k) h2
        simp only [dg_E_mul, J.dg_smul] at h3
        split_ifs at h3 <;> linarith
      · have h3 := congrArg (fun x => J.en x 0) h2
        simp only [en_E_mul, J.en_smul, ite_true] at h3
        exact ((smul_eq_zero.1 h3.symm).resolve_left (by norm_num))
  obtain ⟨u1, u2⟩ := key u hu
  obtain ⟨v1, v2⟩ := key v hv
  refine F4.injective g ?_
  simp only [F4.map_mul, hg]
  refine J.ext (fun k => ?_) fun k => ?_
  · simp only [dg_E_mul]; split_ifs <;> rfl
  · simp only [en_E_mul]
    have h3 : ∀ k : Fin 3, k = 0 ∨ k + 1 = 0 ∨ k + 2 = 0 := by decide
    split_ifs with hk
    · rfl
    · have : (g u * g v).en k = 0 := by
        rw [en_mul, u1, u1, v1, v1]
        rcases (h3 k).resolve_left hk with h | h <;> rw [h, u2, v2] <;> simp
      rw [this]; simp

/-- **Proposition 2.9** (6): `{u, v, p} = Π¹_p(u ∘ v)` and `{u, p, v} = Π⁰_p(u ∘ v)` for
`u, v ∈ J_{1/2}(p)` at a primitive idempotent `p`. -/
theorem peirce_triple {p u v : J} (hp : IsPrimitive p) (hu : p * u = (1 / 2 : ℝ) • u)
    (hv : p * v = (1 / 2 : ℝ) • v) :
    triple u v p = peirce1 p (u * v) ∧ triple u p v = peirce0 p (u * v) := by
  rw [peirce1_apply hp.1, peirce0_apply hp.1, peirceHalf_mul hp hu hv, triple, triple,
    mul_comm v p, mul_comm u p, hu, hv, smul_mul_assoc, smul_mul_assoc, mul_comm v u,
    mul_comm (u * v) p]
  exact ⟨by module, by module⟩

end AlbertPairChannels
