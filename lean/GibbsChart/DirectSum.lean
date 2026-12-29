/-
"Softmax Beyond the Simplex": direct sums of Euclidean Jordan algebras, and the carrier `ℝ`.

The direct sum of the algebras `J a` is `PiLp 2 J` with the componentwise product, so that the inner
product is the sum of the inner products. Frames of the summands together form a frame of the sum,
and therefore spectral calculus, trace and cone are componentwise. With `ℝ` as a one-dimensional
algebra this also gives the carrier `EuclideanSpace ℝ ι = ℝⁿ` with the componentwise product.
-/
import GibbsChart.Chart
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace GibbsChart

open scoped InnerProductSpace
open Finset

section
variable {κ : Type*} [Fintype κ] {J : κ → Type*} [∀ a, NormedAddCommGroup (J a)]
  [∀ a, InnerProductSpace ℝ (J a)] [∀ a, EuclideanJordan (J a)]

/-- The direct sum of Euclidean Jordan algebras with the componentwise product. -/
noncomputable instance instEuclideanJordanPi : EuclideanJordan (PiLp 2 J) where
  L := LinearMap.mk₂ ℝ (fun x y => WithLp.toLp 2 fun a => x a ∘ⱼ y a)
    (fun x x' y => by ext a; simp) (fun t x y => by ext a; simp)
    (fun x y y' => by ext a; simp) (fun t x y => by ext a; simp)
  e := WithLp.toLp 2 fun a => e
  comm' x y := by ext a; exact jcomm _ _
  one' x := by ext a; exact e_jmul _
  jordan' x y := by ext a; exact jordan _ _
  symm' x y z := by
    simp only [PiLp.inner_apply]
    exact sum_congr rfl fun a _ => inner_L _ _ _

@[simp] lemma pi_mul_apply (x y : PiLp 2 J) (a : κ) : (x ∘ⱼ y) a = x a ∘ⱼ y a := rfl

@[simp] lemma pi_e_apply (a : κ) : (e : PiLp 2 J) a = e := rfl

lemma pi_tr (x : PiLp 2 J) : tr x = ∑ a, tr (x a) := by
  simp only [tr, PiLp.inner_apply]; rfl

lemma pi_P_apply (x y : PiLp 2 J) (a : κ) : P x y a = P (x a) (y a) := rfl

lemma pi_isIdem {c : PiLp 2 J} : IsIdem c ↔ ∀ a, IsIdem (c a) :=
  ⟨fun h a => congrArg (fun x : PiLp 2 J => x a) h, fun h => by ext a; exact h a⟩

variable [DecidableEq κ]

/-- The embedding of a summand. -/
noncomputable def single (a : κ) (x : J a) : PiLp 2 J := WithLp.toLp 2 (Pi.single a x)

omit [Fintype κ] [(a : κ) → EuclideanJordan (J a)] in
omit [(a : κ) → InnerProductSpace ℝ (J a)] in
lemma single_apply (a b : κ) (x : J a) : single a x b = Pi.single (M := J) a x b := rfl

omit [Fintype κ] [(a : κ) → EuclideanJordan (J a)] in
omit [(a : κ) → InnerProductSpace ℝ (J a)] in
@[simp] lemma single_same (a : κ) (x : J a) : single a x a = x := by simp [single_apply]

omit [Fintype κ] [(a : κ) → EuclideanJordan (J a)] in
omit [(a : κ) → InnerProductSpace ℝ (J a)] in
lemma single_ne {a b : κ} (h : b ≠ a) (x : J a) : (single a x : PiLp 2 J) b = 0 := by
  simp [single_apply, h]

lemma single_mul_single (a : κ) (x y : J a) :
    (single a x : PiLp 2 J) ∘ⱼ single a y = single a (x ∘ⱼ y) := by
  ext b
  rcases eq_or_ne b a with rfl | h
  · simp
  · simp [single_ne h]

lemma single_mul_single_ne {a b : κ} (h : a ≠ b) (x : J a) (y : J b) :
    (single a x : PiLp 2 J) ∘ⱼ single b y = 0 := by
  ext c
  rcases eq_or_ne c a with rfl | hc
  · simp [single_ne h]
  · simp [single_ne hc]

omit [Fintype κ] [(a : κ) → EuclideanJordan (J a)] in
omit [(a : κ) → InnerProductSpace ℝ (J a)] in
lemma single_zero (a : κ) : (single a (0 : J a) : PiLp 2 J) = 0 := by
  ext b; rcases eq_or_ne b a with rfl | h
  · simp
  · simp [single_ne h]

omit [Fintype κ] [(a : κ) → EuclideanJordan (J a)] in
omit [(a : κ) → InnerProductSpace ℝ (J a)] in
lemma single_add (a : κ) (x y : J a) :
    (single a (x + y) : PiLp 2 J) = single a x + single a y := by
  ext b; rcases eq_or_ne b a with rfl | h
  · simp
  · simp [single_ne h]

lemma isIdem_single {a : κ} {x : J a} : IsIdem (single a x : PiLp 2 J) ↔ IsIdem x := by
  rw [pi_isIdem]
  refine ⟨fun h => by simpa using h a, fun h b => ?_⟩
  rcases eq_or_ne b a with rfl | hb
  · simpa using h
  · rw [single_ne hb]; exact IsIdem.zero

/-- The primitive idempotents of a direct sum are the primitive idempotents of the summands. -/
theorem pi_isPrim {c : PiLp 2 J} : IsPrim c ↔ ∃ a, ∃ d : J a, IsPrim d ∧ c = single a d := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
      by_contra h'; push Not at h'
      exact h.ne_zero (by ext a; exact h' a)
    have hI := pi_isIdem.1 h.idem
    have h1 : c - single a (c a) = 0 := by
      refine (h.indec (single a (c a)) (c - single a (c a)) (isIdem_single.2 (hI a)) ?_ ?_
        (by abel)).resolve_left fun h0 => ha ?_
      · refine pi_isIdem.2 fun b => ?_
        rcases eq_or_ne b a with rfl | hb
        · simpa using IsIdem.zero
        · simpa [single_ne hb] using hI b
      · ext b
        rcases eq_or_ne b a with rfl | hb
        · simp
        · simp [single_ne hb]
      · simpa using congrArg (fun x : PiLp 2 J => x a) h0
    have h2 : c = single a (c a) := sub_eq_zero.1 h1
    refine ⟨a, c a, ⟨hI a, ha, fun x y hx hy hxy hs => ?_⟩, h2⟩
    have h3 := h.indec (single a x) (single a y) (isIdem_single.2 hx) (isIdem_single.2 hy)
      (by rw [single_mul_single, hxy, single_zero]) (by rw [← single_add, hs, ← h2])
    refine h3.imp (fun h => ?_) fun h => ?_
    · simpa using congrArg (fun x : PiLp 2 J => x a) h
    · simpa using congrArg (fun x : PiLp 2 J => x a) h
  · rintro ⟨a, d, hd, rfl⟩
    refine ⟨isIdem_single.2 hd.idem, fun h => hd.ne_zero ?_, fun x y hx hy hxy hs => ?_⟩
    · simpa using congrArg (fun x : PiLp 2 J => x a) h
    · have hx' := pi_isIdem.1 hx
      have hy' := pi_isIdem.1 hy
      have h0 : ∀ b, b ≠ a → x b = 0 ∧ y b = 0 := fun b hb => by
        have h1 : x b + y b = 0 := by
          simpa [single_ne hb] using congrArg (fun x : PiLp 2 J => x b) hs
        have h2 : x b ∘ⱼ y b = 0 := congrArg (fun x : PiLp 2 J => x b) hxy
        have h3 : x b = 0 := by
          have h4 : x b ∘ⱼ x b = x b := hx' b
          rw [← h4]
          nth_rw 2 [eq_neg_of_add_eq_zero_left h1]
          rw [map_neg, h2, neg_zero]
        exact ⟨h3, by rwa [h3, zero_add] at h1⟩
      have h1 := hd.indec (x a) (y a) (hx' a) (hy' a) (congrArg (fun x : PiLp 2 J => x a) hxy)
        (by simpa using congrArg (fun x : PiLp 2 J => x a) hs)
      refine h1.imp (fun h => ?_) fun h => ?_
      · ext b; rcases eq_or_ne b a with rfl | hb
        · exact h
        · exact (h0 b hb).1
      · ext b; rcases eq_or_ne b a with rfl | hb
        · exact h
        · exact (h0 b hb).2

end

/-- The sum of the canonical trace forms is the canonical trace form of a direct sum. -/
instance instTraceFormPi {κ : Type*} [Fintype κ] {J : κ → Type*} [∀ a, NormedAddCommGroup (J a)]
    [∀ a, InnerProductSpace ℝ (J a)] [∀ a, EuclideanJordan (J a)] [∀ a, TraceForm (J a)] :
    TraceForm (PiLp 2 J) where
  prim_norm c hc := by
    classical
    obtain ⟨a, d, hd, rfl⟩ := pi_isPrim.1 hc
    rw [PiLp.inner_apply, sum_eq_single a]
    · simpa using hd.inner_self
    · intro b _ hb; rw [single_ne hb, inner_zero_left]
    · simp

section
variable {κ : Type*} [Fintype κ] {J : κ → Type*} [∀ a, NormedAddCommGroup (J a)]
  [∀ a, InnerProductSpace ℝ (J a)] [∀ a, EuclideanJordan (J a)] [DecidableEq κ]

/-- Frames of the summands together form a frame of the direct sum. -/
noncomputable def Frame.sum {ι : κ → Type*} [∀ a, Fintype (ι a)] (F : ∀ a, Frame (J a) (ι a)) :
    Frame (PiLp 2 J) (Σ a, ι a) where
  c i := single i.1 ((F i.1).c i.2)
  prim i := pi_isPrim.2 ⟨i.1, _, (F i.1).prim i.2, rfl⟩
  orth := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    by_cases hab : a = b
    · subst hab
      rw [single_mul_single, (F a).orth i j fun h' => h (by rw [h']), single_zero]
    · exact single_mul_single_ne hab _ _
  sum_eq := by
    ext b
    rw [Fintype.sum_sigma, WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single b, WithLp.ofLp_sum,
      Finset.sum_apply]
    · simpa using (F b).sum_eq
    · intro a _ hab
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_eq_zero fun i _ => single_ne hab.symm _
    · simp

lemma Frame.sum_c {ι : κ → Type*} [∀ a, Fintype (ι a)] (F : ∀ a, Frame (J a) (ι a)) (a : κ)
    (i : ι a) : (Frame.sum F).c ⟨a, i⟩ = single a ((F a).c i) := rfl

lemma Frame.sum_diag_apply {ι : κ → Type*} [∀ a, Fintype (ι a)] (F : ∀ a, Frame (J a) (ι a))
    (s : (Σ a, ι a) → ℝ) (b : κ) :
    (Frame.sum F).diag s b = (F b).diag fun i => s ⟨b, i⟩ := by
  rw [Frame.diag, Fintype.sum_sigma, WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single b,
    WithLp.ofLp_sum, Finset.sum_apply]
  · simp [Frame.diag, Frame.sum_c]
  · intro a _ hab
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact sum_eq_zero fun i _ => by simp [Frame.sum_c, single_ne hab.symm]
  · simp

variable [∀ a, FiniteDimensional ℝ (J a)]

omit [DecidableEq κ] in
/-- Spectral calculus is componentwise. -/
lemma pi_jfun_apply (f : ℝ → ℝ) (x : PiLp 2 J) (a : κ) : jfun f x a = jfun f (x a) := by
  classical
  choose n F s h using fun a => exists_frame (x a)
  have hx : x = (Frame.sum F).diag fun i => s i.1 i.2 := by
    ext b; rw [Frame.sum_diag_apply]; exact h b
  rw [hx, jfun_diag, Frame.sum_diag_apply, Frame.sum_diag_apply, jfun_diag]

omit [DecidableEq κ] in
lemma pi_jexp_apply (x : PiLp 2 J) (a : κ) : jexp x a = jexp (x a) := by
  rw [jexp_eq_jfun, pi_jfun_apply, jexp_eq_jfun]

omit [DecidableEq κ] in
lemma pi_jlog_apply (x : PiLp 2 J) (a : κ) : jlog x a = jlog (x a) := pi_jfun_apply _ x a

omit [DecidableEq κ] in
lemma pi_jsqrt_apply (x : PiLp 2 J) (a : κ) : jsqrt x a = jsqrt (x a) := pi_jfun_apply _ x a

omit [DecidableEq κ] [∀ a, FiniteDimensional ℝ (J a)] in
/-- The closed cone of a direct sum is the product of the closed cones. -/
lemma pi_mem_cone {x : PiLp 2 J} : x ∈ cone (PiLp 2 J) ↔ ∀ a, x a ∈ cone (J a) := by
  constructor
  · rintro ⟨y, rfl⟩ a; exact ⟨y a, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨WithLp.toLp 2 y, by ext a; exact hy a⟩

variable [∀ a, TraceForm (J a)]

omit [DecidableEq κ] in
/-- The open cone of a direct sum is the product of the open cones. -/
lemma pi_mem_ocone {x : PiLp 2 J} : x ∈ ocone (PiLp 2 J) ↔ ∀ a, x a ∈ ocone (J a) := by
  classical
  choose n F s h using fun a => exists_frame (x a)
  have hx : x = (Frame.sum F).diag fun i => s i.1 i.2 := by
    ext b; rw [Frame.sum_diag_apply]; exact h b
  rw [hx, Frame.diag_mem_ocone]
  simp only [Frame.sum_diag_apply, Frame.diag_mem_ocone, Sigma.forall]

omit [DecidableEq κ] in
lemma pi_rank : rank (PiLp 2 J) = ∑ a, rank (J a) := by
  have h : (rank (PiLp 2 J) : ℝ) = ∑ a, (rank (J a) : ℝ) := by
    rw [← tr_e, pi_tr]; simp
  exact_mod_cast h

end

/-! ### The carrier `ℝ` and the simplicial carrier `ℝⁿ` -/

noncomputable instance instEuclideanJordanReal : EuclideanJordan ℝ where
  L := LinearMap.mul ℝ ℝ
  e := 1
  comm' x y := mul_comm x y
  one' x := one_mul x
  jordan' x y := by simp only [LinearMap.mul_apply_apply]; ring
  symm' x y z := by simp only [LinearMap.mul_apply_apply, real_inner_eq_re_inner]; simp; ring

@[simp] lemma real_mul (x y : ℝ) : x ∘ⱼ y = x * y := rfl

@[simp] lemma real_e : (e : ℝ) = 1 := rfl

lemma real_isIdem {c : ℝ} : IsIdem c ↔ c = 0 ∨ c = 1 := by
  rw [IsIdem, real_mul]
  constructor
  · intro h
    have h1 : c * (c - 1) = 0 := by linarith
    exact (mul_eq_zero.1 h1).imp id fun h => by linarith
  · rintro (rfl | rfl) <;> norm_num

lemma real_isPrim {c : ℝ} : IsPrim c ↔ c = 1 := by
  constructor
  · intro h; exact (real_isIdem.1 h.idem).resolve_left h.ne_zero
  · rintro rfl
    refine ⟨real_isIdem.2 (.inr rfl), one_ne_zero, fun a b _ _ hab _ => ?_⟩
    exact mul_eq_zero.1 hab

instance instTraceFormReal : TraceForm ℝ where
  prim_norm c hc := by rw [real_isPrim.1 hc]; simp

@[simp] lemma real_tr (x : ℝ) : tr x = x := by simp [tr]

lemma real_mem_cone {x : ℝ} : x ∈ cone ℝ ↔ 0 ≤ x :=
  ⟨fun ⟨y, hy⟩ => hy ▸ mul_self_nonneg y, fun h => ⟨√x, (Real.mul_self_sqrt h).symm⟩⟩

/-- The frame of `ℝ`. -/
noncomputable def realFrame : Frame ℝ Unit where
  c _ := 1
  prim _ := real_isPrim.2 rfl
  orth i j h := absurd (Subsingleton.elim i j) h
  sum_eq := by simp

lemma realFrame_diag (x : ℝ) : realFrame.diag (fun _ => x) = x := by simp [Frame.diag, realFrame]

lemma real_jfun (f : ℝ → ℝ) (x : ℝ) : jfun f x = f x := by
  conv_lhs => rw [← realFrame_diag x]
  rw [jfun_diag, realFrame_diag]

lemma real_mem_ocone {x : ℝ} : x ∈ ocone ℝ ↔ 0 < x := by
  conv_lhs => rw [← realFrame_diag x]
  rw [Frame.diag_mem_ocone]; simp

lemma real_jexp (x : ℝ) : jexp x = Real.exp x := by rw [jexp_eq_jfun, real_jfun]

lemma real_rank : rank ℝ = 1 := by
  have h : (rank ℝ : ℝ) = 1 := by rw [← tr_e, real_tr, real_e]
  exact_mod_cast h

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard basis as a frame of `ℝⁿ`. -/
noncomputable def stdFrame : Frame (EuclideanSpace ℝ ι) ι where
  c i := single (J := fun _ : ι => ℝ) i 1
  prim i := pi_isPrim.2 ⟨i, 1, real_isPrim.2 rfl, rfl⟩
  orth i j h := single_mul_single_ne (J := fun _ : ι => ℝ) h _ _
  sum_eq := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ h; exact single_ne (J := fun _ : ι => ℝ) h.symm _
    · simp

lemma stdFrame_c_apply (i j : ι) : (stdFrame (ι := ι)).c i j = if j = i then 1 else 0 := by
  rcases eq_or_ne j i with rfl | h
  · simp [stdFrame]
  · rw [ite_eq_right h]; exact single_ne (J := fun _ : ι => ℝ) h _

lemma stdFrame_diag (a : EuclideanSpace ℝ ι) : (stdFrame (ι := ι)).diag a = a := by
  ext j
  rw [Frame.diag, WithLp.ofLp_sum, Finset.sum_apply]
  simp [stdFrame_c_apply]

/-- The primitive idempotents of `ℝⁿ` are the standard basis vectors. -/
theorem eucl_isPrim {c : EuclideanSpace ℝ ι} : IsPrim c ↔ ∃ i, c = (stdFrame (ι := ι)).c i := by
  constructor
  · intro h
    obtain ⟨i, d, hd, rfl⟩ := pi_isPrim.1 h
    exact ⟨i, by rw [real_isPrim.1 hd]; rfl⟩
  · rintro ⟨i, rfl⟩; exact stdFrame.prim i

end

end GibbsChart
