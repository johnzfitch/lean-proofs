/-
"Softmax Beyond the Simplex", Section 2: the spectral theorem, equation (1). Every element of a
Euclidean Jordan algebra is a combination `∑ λ_i c_i` of the members of a Jordan frame.

The proof does not use the structure theory. `L x` is a symmetric operator, so a polynomial that
vanishes on its eigenvalues vanishes at `x`. The Lagrange polynomials of the eigenvalues give
orthogonal idempotents, and an idempotent is a sum of primitive ones by induction on the dimension
of `V₁`.
-/
import GibbsChart.Peirce
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

namespace GibbsChart

open scoped InnerProductSpace Polynomial
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]

/-! ### Frames -/

variable (J) in
/-- A Jordan frame indexed by `ι`: primitive idempotents, pairwise orthogonal, with sum `e`. -/
structure Frame (ι : Type*) [Fintype ι] where
  /-- The members of the frame. -/
  c : ι → J
  prim : ∀ i, IsPrim (c i)
  orth : ∀ i j, i ≠ j → c i ∘ⱼ c j = 0
  sum_eq : ∑ i, c i = e

namespace Frame

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

@[ext] lemma ext {F G : Frame J ι} (h : ∀ i, F.c i = G.c i) : F = G := by
  cases F; cases G; congr; exact funext h

lemma idem (F : Frame J ι) (i : ι) : IsIdem (F.c i) := (F.prim i).idem

lemma sq (F : Frame J ι) (i : ι) : F.c i ∘ⱼ F.c i = F.c i := (F.prim i).idem

lemma mul [DecidableEq ι] (F : Frame J ι) (i j : ι) :
    F.c i ∘ⱼ F.c j = if i = j then F.c i else 0 := by
  split_ifs with h
  · rw [← h, F.sq]
  · exact F.orth i j h

/-- The frame with another index type. -/
def reindex (F : Frame J ι) (s : κ ≃ ι) : Frame J κ where
  c k := F.c (s k)
  prim k := F.prim _
  orth i j h := F.orth _ _ fun h' => h (s.injective h')
  sum_eq := by rw [s.sum_comp F.c, F.sum_eq]

@[simp] lemma reindex_c (F : Frame J ι) (s : κ ≃ ι) (k : κ) : (F.reindex s).c k = F.c (s k) := rfl

/-- The element `∑ λ_i c_i`. -/
def diag (F : Frame J ι) (lam : ι → ℝ) : J := ∑ i, lam i • F.c i

lemma diag_def (F : Frame J ι) (lam : ι → ℝ) : F.diag lam = ∑ i, lam i • F.c i := rfl

lemma diag_reindex (F : Frame J ι) (s : κ ≃ ι) (lam : ι → ℝ) :
    (F.reindex s).diag (lam ∘ s) = F.diag lam := by
  simp only [diag, reindex_c, Function.comp]
  exact s.sum_comp fun i => lam i • F.c i

lemma diag_add (F : Frame J ι) (a b : ι → ℝ) : F.diag (a + b) = F.diag a + F.diag b := by
  simp [diag, add_smul, sum_add_distrib]

lemma diag_smul (F : Frame J ι) (t : ℝ) (a : ι → ℝ) : F.diag (t • a) = t • F.diag a := by
  simp [diag, mul_smul, smul_sum]

lemma diag_sub (F : Frame J ι) (a b : ι → ℝ) : F.diag (a - b) = F.diag a - F.diag b := by
  simp [diag, sub_smul, sum_sub_distrib]

lemma diag_const (F : Frame J ι) (t : ℝ) : F.diag (fun _ => t) = t • e := by
  rw [diag, ← smul_sum, F.sum_eq]

lemma diag_one (F : Frame J ι) : F.diag 1 = e := by
  rw [show (1 : ι → ℝ) = fun _ => 1 from rfl, diag_const, one_smul]

lemma diag_single [DecidableEq ι] (F : Frame J ι) (i : ι) : F.diag (Pi.single i 1) = F.c i := by
  simp [diag, Pi.single_apply, ite_smul]

lemma c_mul_diag (F : Frame J ι) (a : ι → ℝ) (i : ι) : F.c i ∘ⱼ F.diag a = a i • F.c i := by
  classical
  simp only [diag, map_sum, map_smul, F.mul]
  simp

lemma diag_mul_c (F : Frame J ι) (a : ι → ℝ) (i : ι) : F.diag a ∘ⱼ F.c i = a i • F.c i := by
  rw [jcomm, c_mul_diag]

lemma diag_mul (F : Frame J ι) (a b : ι → ℝ) : F.diag a ∘ⱼ F.diag b = F.diag (a * b) := by
  conv_lhs => rw [diag_def F b]
  simp only [map_sum, map_smul, diag_mul_c]
  simp [diag, smul_smul, mul_comm]

lemma inner_c (F : Frame J ι) {i j : ι} (h : i ≠ j) : ⟪F.c i, F.c j⟫_ℝ = 0 :=
  IsIdem.inner_eq_zero (F.orth i j h)

lemma inner_diag_c [TraceForm J] (F : Frame J ι) (a : ι → ℝ) (i : ι) :
    ⟪F.diag a, F.c i⟫_ℝ = a i := by
  rw [inner_eq_tr, diag_mul_c, tr_smul, (F.prim i).tr, mul_one]

lemma tr_diag [TraceForm J] (F : Frame J ι) (a : ι → ℝ) : tr (F.diag a) = ∑ i, a i := by
  simp [diag, (F.prim _).tr]

lemma inner_diag [TraceForm J] (F : Frame J ι) (a b : ι → ℝ) :
    ⟪F.diag a, F.diag b⟫_ℝ = ∑ i, a i * b i := by
  rw [inner_eq_tr, diag_mul, tr_diag]; rfl

/-- The coefficients are determined by the element. -/
lemma diag_injective (F : Frame J ι) : Function.Injective F.diag := fun a b h => by
  funext i
  have h1 := F.diag_mul_c a i
  rw [h, diag_mul_c] at h1
  exact (smul_left_injective ℝ (F.prim i).ne_zero h1).symm

lemma jpow_diag (F : Frame J ι) (a : ι → ℝ) (n : ℕ) : jpow (F.diag a) n = F.diag (a ^ n) := by
  induction n with
  | zero => rw [jpow_zero, pow_zero, diag_one]
  | succ n ih => rw [jpow_succ, ih, diag_mul, pow_succ']

/-- `p(∑ λ_i c_i) = ∑ p(λ_i) c_i` for a polynomial `p`. -/
lemma jev_diag (F : Frame J ι) (a : ι → ℝ) (p : ℝ[X]) :
    jev (F.diag a) p = F.diag fun i => p.eval (a i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [jev_add, hp, hq, ← diag_add]; congr 1; funext i; simp
  | monomial n t =>
    rw [← Polynomial.smul_X_eq_monomial, jev_smul, jev_X_pow, jpow_diag, ← diag_smul]
    congr 1; funext i; simp

/-- Two decompositions of `e` that agree up to scaling have the same number of members. -/
lemma card_eq [TraceForm J] (F : Frame J ι) : (Fintype.card ι : ℝ) = ⟪(e : J), e⟫_ℝ := by
  have h := F.tr_diag 1
  rw [diag_one] at h
  rw [show ⟪(e : J), e⟫_ℝ = tr e from rfl, h]
  simp

end Frame

/-! ### Idempotents from polynomials -/

variable [FiniteDimensional ℝ J]

/-- The eigenvalues of `L x`. -/
noncomputable def eigL (x : J) : Finset ℝ :=
  univ.image ((L_symmetric x).eigenvalues rfl)

/-- A polynomial that vanishes on the eigenvalues of `L x` vanishes at `x`. -/
lemma jev_eq_zero {x : J} {p : ℝ[X]} (h : ∀ t ∈ eigL x, p.eval t = 0) : jev x p = 0 := by
  have h1 : Polynomial.aeval (L x) p = 0 := by
    refine ((L_symmetric x).eigenvectorBasis rfl).toBasis.ext fun i => ?_
    have h2 := (L_symmetric x).hasEigenvector_eigenvectorBasis rfl i
    rw [OrthonormalBasis.coe_toBasis, Module.End.aeval_apply_of_hasEigenvector h2,
      LinearMap.zero_apply]
    have h3 := h _ (mem_image_of_mem _ (mem_univ i))
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [h3, zero_smul]
  rw [jev, h1, LinearMap.zero_apply]

lemma jev_congr {x : J} {p q : ℝ[X]} (h : ∀ t ∈ eigL x, p.eval t = q.eval t) :
    jev x p = jev x q := by
  rw [← sub_eq_zero, ← jev_sub]
  exact jev_eq_zero fun t ht => by simp [h t ht]

/-- The spectral idempotent of `x` for the number `μ` (zero if `μ` is not an eigenvalue). -/
noncomputable def sproj (x : J) (μ : ℝ) : J :=
  jev x (Lagrange.interpolate (eigL x) id fun t => if t = μ then 1 else 0)

lemma eval_interp (x : J) (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ eigL x) :
    (Lagrange.interpolate (eigL x) id f).eval t = f t := by
  have := Lagrange.eval_interpolate_at_node (s := eigL x) (v := id) f (Set.injOn_id _) ht
  simpa using this

lemma sproj_mul (x : J) (μ ν : ℝ) :
    sproj x μ ∘ⱼ sproj x ν = if μ = ν then sproj x μ else 0 := by
  rw [sproj, sproj, ← jev_mul]
  split_ifs with h
  · refine jev_congr fun t ht => ?_
    rw [Polynomial.eval_mul, eval_interp x _ ht, eval_interp x _ ht, h]
    split_ifs <;> simp
  · refine jev_eq_zero fun t ht => ?_
    rw [Polynomial.eval_mul, eval_interp x _ ht, eval_interp x _ ht]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    all_goals simp

lemma isIdem_sproj (x : J) (μ : ℝ) : IsIdem (sproj x μ) := by
  rw [IsIdem, sproj_mul, ite_eq_left rfl]

lemma mul_sproj (x : J) (μ : ℝ) : x ∘ⱼ sproj x μ = μ • sproj x μ := by
  rw [sproj, ← jev_smul]
  have h := jev_mul x Polynomial.X
    (Lagrange.interpolate (eigL x) id fun t => if t = μ then 1 else 0)
  rw [jev_X] at h
  rw [← h]
  refine jev_congr fun t ht => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_smul, eval_interp x _ ht, Polynomial.eval_X]
  split_ifs with h1 <;> simp [h1]

lemma sum_sproj (x : J) : ∑ μ ∈ eigL x, sproj x μ = e := by
  simp only [sproj]
  rw [← jev_sum, ← jev_one x]
  refine jev_congr fun t ht => ?_
  rw [Polynomial.eval_finsetSum, sum_congr rfl fun μ _ => eval_interp x _ ht]
  simp [ht]

/-- The first form of the spectral theorem: `x = ∑ μ E_μ` with orthogonal idempotents. -/
theorem sum_smul_sproj (x : J) : ∑ μ ∈ eigL x, μ • sproj x μ = x := by
  conv_rhs => rw [← jmul_e x, ← sum_sproj x, map_sum]
  exact sum_congr rfl fun μ _ => (mul_sproj x μ).symm

/-! ### Primitive idempotents -/

/-- If `c` is primitive then `V₁(c)` is the line `ℝ c`. -/
theorem IsPrim.eq_smul {c : J} (hc : IsPrim c) {x : J} (hx : c ∘ⱼ x = x) : ∃ t : ℝ, x = t • c := by
  have hcomm : Commute (L c) (L x) := hc.idem.commute_of_mem (.inl (mem_V_one.2 hx))
  have hE : ∀ μ, c ∘ⱼ (c ∘ⱼ sproj x μ) = c ∘ⱼ sproj x μ := fun μ => by
    have h : ∀ (p : ℝ[X]) (y : J), c ∘ⱼ Polynomial.aeval (L x) p y =
        Polynomial.aeval (L x) p (c ∘ⱼ y) := fun p y => by
      have h1 : Commute (L c) (Polynomial.aeval (L x) p) := by
        induction p using Polynomial.induction_on' with
        | add q q' hq hq' => rw [map_add]; exact hq.add_right hq'
        | monomial n a =>
          rw [Polynomial.aeval_monomial]
          exact (Algebra.commute_algebraMap_right a _).mul_right (hcomm.pow_right n)
      exact LinearMap.congr_fun h1.eq y
    rw [sproj, jev, h, h, jmul_e, hc.sq]
  have hE1 : ∀ μ, μ ≠ 0 → c ∘ⱼ sproj x μ = sproj x μ := fun μ hμ => by
    have h1 := commute_of_idem hc.idem (hE μ)
    have h2 := LinearMap.congr_fun h1.eq x
    simp only [Module.End.mul_apply] at h2
    rw [hx, jcomm _ x, mul_sproj, map_smul] at h2
    exact smul_right_injective J hμ h2
  by_cases h : ∃ μ, μ ≠ 0 ∧ sproj x μ ≠ 0
  · obtain ⟨μ, hμ, h0⟩ := h
    have h1 := hE1 μ hμ
    have h2 := isIdem_sproj x μ
    have h3 : c - sproj x μ = 0 := by
      refine (hc.indec (sproj x μ) (c - sproj x μ) h2 ?_ ?_ (by abel)).resolve_left h0
      · have h2 : sproj x μ ∘ⱼ sproj x μ = sproj x μ := h2
        simp [IsIdem, hc.sq, h1, h2, jcomm (sproj x μ) c]
      · have h2 : sproj x μ ∘ⱼ sproj x μ = sproj x μ := h2
        simp [h1, h2, jcomm (sproj x μ) c]
    refine ⟨μ, ?_⟩
    have h4 := mul_sproj x μ
    rw [← sub_eq_zero.1 h3, jcomm, hx] at h4
    exact h4
  · push Not at h
    refine ⟨0, ?_⟩
    conv_lhs => rw [← sum_smul_sproj x]
    rw [zero_smul]
    refine sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ = 0
    · rw [hμ, zero_smul]
    · rw [h μ hμ, smul_zero]

/-- With the canonical inner product the coefficient is `⟨x, c⟩`. -/
theorem IsPrim.eq_inner_smul [TraceForm J] {c : J} (hc : IsPrim c) {x : J} (hx : c ∘ⱼ x = x) :
    x = ⟪x, c⟫_ℝ • c := by
  obtain ⟨t, rfl⟩ := hc.eq_smul hx
  rw [inner_smul_left, hc.inner_self]; simp

/-- Every idempotent is a sum of pairwise orthogonal primitive idempotents. -/
theorem IsIdem.exists_prim {c : J} (hc : IsIdem c) :
    ∃ s : Finset J, (∀ d ∈ s, IsPrim d ∧ c ∘ⱼ d = d) ∧
      (∀ d ∈ s, ∀ d' ∈ s, d ≠ d' → d ∘ⱼ d' = 0) ∧ ∑ d ∈ s, d = c := by
  classical
  induction hn : Module.finrank ℝ (V 1 c) using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  by_cases h0 : c = 0
  · exact ⟨∅, by simp, by simp, by simp [h0]⟩
  by_cases hp : IsPrim c
  · exact ⟨{c}, by simp [hp, hp.sq], by simp, by simp⟩
  have : ∃ a b : J, IsIdem a ∧ IsIdem b ∧ a ∘ⱼ b = 0 ∧ a + b = c ∧ a ≠ 0 ∧ b ≠ 0 := by
    by_contra h
    push Not at h
    exact hp ⟨hc, h0, fun a b ha hb hab hs => by
      by_contra h'; push Not at h'; exact h'.2 (h a b ha hb hab hs h'.1)⟩
  obtain ⟨a, b, ha, hb, hab, hs, ha0, hb0⟩ := this
  have key : ∀ {a b : J}, IsIdem a → IsIdem b → a ∘ⱼ b = 0 → a + b = c → b ≠ 0 →
      (∀ v, a ∘ⱼ v = v → c ∘ⱼ v = v) ∧ Module.finrank ℝ (V 1 a) < n := by
    intro a b ha hb hab hs hb0
    have h1 : ∀ v, a ∘ⱼ v = v → c ∘ⱼ v = v := fun v hv => by
      rw [← hs, map_add, LinearMap.add_apply, hv, ha.mul_of_orth (by rw [jcomm, hab]) hv, add_zero]
    refine ⟨h1, ?_⟩
    rw [← hn]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (fun v hv => mem_V_one.2 (h1 v (mem_V_one.1 hv))) fun h => hb0 ?_)
    have h2 : b ∈ V 1 c := by
      rw [mem_V_one, ← hs, map_add, LinearMap.add_apply, hab, zero_add]; exact hb
    rw [← h, mem_V_one, hab] at h2
    exact h2.symm
  have hba : b ∘ⱼ a = 0 := by rw [jcomm, hab]
  have ka := key ha hb hab hs hb0
  have kb := key hb ha hba (by rw [add_comm, hs]) ha0
  obtain ⟨s, hs1, hs2, hs3⟩ := ih _ ka.2 ha rfl
  obtain ⟨t, ht1, ht2, ht3⟩ := ih _ kb.2 hb rfl
  have hst : ∀ d ∈ s, ∀ d' ∈ t, d ∘ⱼ d' = 0 := fun d hd d' hd' =>
    ha.mul_eq_zero hb hab (hs1 d hd).2 (ht1 d' hd').2
  have hdis : Disjoint s t := by
    rw [disjoint_left]
    intro d hd hd'
    have h := hst d hd d hd'
    rw [(hs1 d hd).1.sq] at h
    exact (hs1 d hd).1.ne_zero h
  refine ⟨s ∪ t, fun d hd => ?_, fun d hd d' hd' hne => ?_, by rw [sum_union hdis, hs3, ht3, hs]⟩
  · rcases mem_union.1 hd with h | h
    · exact ⟨(hs1 d h).1, ka.1 d (hs1 d h).2⟩
    · exact ⟨(ht1 d h).1, kb.1 d (ht1 d h).2⟩
  · rcases mem_union.1 hd with h | h <;> rcases mem_union.1 hd' with h' | h'
    · exact hs2 d h d' h' hne
    · exact hst d h d' h'
    · rw [jcomm]; exact hst d' h' d h
    · exact ht2 d h d' h' hne

/-! ### The spectral theorem -/

/-- A frame that contains given pairwise orthogonal idempotents with sum `e` as partial sums. -/
theorem exists_refinement {κ : Type*} [Fintype κ] [DecidableEq κ] (E : κ → J)
    (hE : ∀ a, IsIdem (E a))
    (ho : ∀ a b, a ≠ b → E a ∘ⱼ E b = 0) (hs : ∑ a, E a = e) :
    ∃ (n : ℕ) (F : Frame J (Fin n)) (g : Fin n → κ),
      (∀ i, E (g i) ∘ⱼ F.c i = F.c i) ∧ ∀ a, E a = ∑ i with g i = a, F.c i := by
  classical
  choose s h1 h2 h3 using fun a => (hE a).exists_prim
  have h4 : ∀ a b, a ≠ b → ∀ d ∈ s a, ∀ d' ∈ s b, d ∘ⱼ d' = 0 := fun a b hab d hd d' hd' =>
    (hE a).mul_eq_zero (hE b) (ho a b hab) (h1 a d hd).2 (h1 b d' hd').2
  let ι := Σ a, {d // d ∈ s a}
  have sq : ∀ i : ι, (i.2 : J) ∘ⱼ (i.2 : J) = i.2 := fun i => (h1 i.1 i.2 i.2.2).1.sq
  let F : Frame J ι :=
    { c := fun i => i.2
      prim := fun i => (h1 i.1 i.2 i.2.2).1
      orth := fun i j hij => by
        obtain ⟨a, d, hd⟩ := i
        obtain ⟨b, d', hd'⟩ := j
        by_cases hab : a = b
        · subst hab
          exact h2 a d hd d' hd' fun h => hij (by subst h; rfl)
        · exact h4 a b hab d hd d' hd'
      sum_eq := by
        rw [Fintype.sum_sigma, ← hs]
        exact sum_congr rfl fun a _ => by
          rw [← h3 a]; exact sum_coe_sort (s a) fun d => d }
  let σ := (Fintype.equivFin ι).symm
  have h5 : ∀ i : ι, E i.1 ∘ⱼ F.c i = F.c i := fun i => (h1 i.1 i.2 i.2.2).2
  refine ⟨_, F.reindex σ, fun k => (σ k).1, fun i => h5 _, fun a => ?_⟩
  have h6 : ∀ i : ι, E a ∘ⱼ F.c i = if i.1 = a then F.c i else 0 := fun i => by
    split_ifs with h
    · rw [← h]; exact h5 i
    · exact (hE i.1).mul_of_orth (ho a i.1 (Ne.symm h)) (h5 i)
  calc E a = E a ∘ⱼ e := (jmul_e _).symm
    _ = ∑ k, E a ∘ⱼ (F.reindex σ).c k := by rw [← (F.reindex σ).sum_eq, map_sum]
    _ = _ := by
      rw [sum_filter]
      exact sum_congr rfl fun k _ => h6 (σ k)

/-- The spectral theorem, equation (1): every `x` is `∑ λ_i c_i` for a Jordan frame `c`. -/
theorem exists_frame (x : J) :
    ∃ (n : ℕ) (F : Frame J (Fin n)) (lam : Fin n → ℝ), x = F.diag lam := by
  classical
  obtain ⟨n, F, g, h1, h2⟩ := exists_refinement (fun μ : {μ // μ ∈ eigL x} => sproj x μ)
    (fun μ => isIdem_sproj x μ) (fun μ ν h => by
      rw [sproj_mul, ite_eq_right fun h' => h (Subtype.ext h')])
    (by rw [← sum_sproj x]; exact sum_coe_sort (eigL x) fun μ => sproj x μ)
  refine ⟨n, F, fun i => g i, ?_⟩
  have h3 : ∀ i, x ∘ⱼ F.c i = (g i : ℝ) • F.c i := fun i => by
    have h : ∀ μ : {μ // μ ∈ eigL x}, sproj x μ ∘ⱼ F.c i = if g i = μ then F.c i else 0 :=
      fun μ => by
        split_ifs with h
        · rw [← h]; exact h1 i
        · refine (isIdem_sproj x (g i)).mul_of_orth ?_ (h1 i)
          rw [sproj_mul, ite_eq_right fun h' => h (Subtype.ext h'.symm)]
    conv_lhs => rw [← sum_smul_sproj x, ← sum_coe_sort]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]
    simp
  conv_lhs => rw [← jmul_e x, ← F.sum_eq, map_sum]
  exact sum_congr rfl fun i _ => h3 i

end GibbsChart
