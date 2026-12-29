/-
"Beyond the Communication Map", Section 3.1 for a general Euclidean Jordan algebra `J`: primitive
idempotents and Jordan frames.

A primitive idempotent is a nonzero idempotent that is not the sum of two nonzero orthogonal
idempotents. The file proves that its Peirce space `J_1(c)` is the line `ℝc`, that every idempotent
is a sum of orthogonal primitive idempotents, and that every primitive idempotent belongs to a
Jordan frame. The proofs use the spectral theorem of `JordanSpectral.lean`: if `c x = x`, the
spectral idempotents of `x` for the nonzero eigenvalues satisfy `c E = E`, so `c = E + (c - E)`, and
a primitive `c` is one of them.
-/
import CommunicationTransport.JordanSpectral
import CommunicationTransport.PeirceFrame

namespace CommunicationTransport

open Finset Polynomial

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J]

/-- A primitive idempotent: a nonzero idempotent that is not a sum of two nonzero orthogonal
idempotents. -/
def Jordan.IsPrimIdem (c : J) : Prop :=
  c * c = c ∧ c ≠ 0 ∧ ∀ a b, a * a = a → b * b = b → a * b = 0 → a + b = c → a = 0 ∨ b = 0

section Peirce
variable [IsCommJordan J] {a b c d x : J}

/-- `J_1(a)` and an idempotent `b` orthogonal to `a` multiply to zero. -/
lemma Jordan.mul_eq_zero_of_orth (ha : a * a = a) (hb : b * b = b) (hab : a * b = 0)
    (hx : a * x = x) : b * x = 0 := by
  have h1 := orth_comm ha hab x
  rw [hx] at h1
  have h2 := orth_half ha hb hab x
  rw [← h1, ← h1] at h2
  have h3 : (1 / 2 : ℝ) • (b * x) = 0 := by linear_combination (norm := module) h2
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

variable [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]

/-- `L_c` commutes with `L_x` for `x ∈ J_1(c)`. -/
lemma Jordan.commute_L_of_one (hc : c * c = c) (hx : c * x = x) : Commute (L c) (L x) := by
  have h := L_cyclic c c x
  rw [mul_comm x c, hx, hc] at h
  refine sub_eq_zero.1 ?_
  linear_combination (norm := module) h

variable [FiniteDimensional ℝ J] {tr : J →ₗ[ℝ] ℝ}

/-- For `x ∈ J_1(c)` the spectral idempotents for the nonzero eigenvalues are in `J_1(c)`. -/
lemma Jordan.mul_specIdem_of_one (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hc : c * c = c) (hx : c * x = x) {γ : ℝ} (hγ : γ ≠ 0) :
    c * specIdem x γ = specIdem x γ := by
  set p : ℝ[X] := Lagrange.interpolate (eig x) id fun t => if t = γ then γ⁻¹ else 0
  have h1 : specIdem x γ = ev x (p * X) := by
    refine fc_eq_ev htr hpos x fun t ht => ?_
    rw [eval_mul, eval_X, eval_interp x _ ht]
    by_cases h : t = γ
    · rw [ite_eq_left h, ite_eq_left h, h, inv_mul_cancel₀ hγ]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have h2 : Commute (L c) (aeval (L x) p) := by
    refine Polynomial.induction_on' (motive := fun p => Commute (L c) (aeval (L x) p)) p ?_ ?_
    · intro p q hp hq
      rw [map_add]; exact hp.add_right hq
    · intro k a
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right a _).mul_right
        ((commute_L_of_one hc hx).pow_right k)
  have h3 : ev x (p * X) = aeval (L x) p x := by
    rw [ev_apply, map_mul, Module.End.mul_apply, aeval_X, L_apply, mul_one]
  rw [h1, h3]
  have h4 := LinearMap.congr_fun h2.eq x
  rwa [Module.End.mul_apply, Module.End.mul_apply, L_apply, L_apply, hx] at h4

/-- `J_1(c) = ℝc` for a primitive idempotent `c`. -/
theorem Jordan.IsPrimIdem.line (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hc : IsPrimIdem c) (hx : c * x = x) :
    ∃ t : ℝ, x = t • c := by
  obtain ⟨hcc, -, hprim⟩ := hc
  obtain ⟨e1, -, e3, -, e5⟩ := spectral_theorem htr hpos x
  suffices h : x ∈ Submodule.span ℝ {c} by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨t, ht.symm⟩
  rw [← e1]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  by_cases h0 : γ = 0
  · rw [h0, zero_smul]; exact Submodule.zero_mem _
  · have h1 := mul_specIdem_of_one htr hpos hcc hx h0
    have h2 := hprim (specIdem x γ) (c - specIdem x γ) (e3 γ)
      (by rw [mul_sub, sub_mul, sub_mul, hcc, mul_comm (specIdem x γ) c, h1, e3]; abel)
      (by rw [mul_sub, mul_comm (specIdem x γ) c, h1, e3, sub_self]) (add_sub_cancel _ _)
    have h3 : c = specIdem x γ := sub_eq_zero.1 (h2.resolve_left (e5 γ hγ))
    exact Submodule.smul_mem _ _ (h3 ▸ Submodule.mem_span_singleton_self c)

/-- A finite system of orthogonal primitive idempotents. With the sum `e` it is a Jordan frame. -/
structure Jordan.IsPrimSystem (s : Finset J) : Prop where
  prim : ∀ c ∈ s, IsPrimIdem c
  orth : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → c * d = 0

omit [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [FiniteDimensional ℝ J]
  [IsCommJordan J] in
lemma Jordan.IsPrimSystem.sum_mul {s : Finset J} (hs : IsPrimSystem s) {c : J} (hc : c ∈ s) :
    (∑ d ∈ s, d) * c = c := by
  rw [Finset.sum_mul, sum_eq_single_of_mem c hc fun d hd h => hs.orth d hd c hc h,
    (hs.prim c hc).1]

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [FiniteDimensional ℝ J] in
/-- Two systems with orthogonal idempotent sums together are a system. -/
lemma Jordan.IsPrimSystem.union [DecidableEq J] {s t : Finset J} (hs : IsPrimSystem s)
    (ht : IsPrimSystem t) (ha : (∑ c ∈ s, c) * ∑ c ∈ s, c = ∑ c ∈ s, c)
    (hb : (∑ c ∈ t, c) * ∑ c ∈ t, c = ∑ c ∈ t, c) (hab : (∑ c ∈ s, c) * ∑ c ∈ t, c = 0) :
    IsPrimSystem (s ∪ t) ∧ ∑ c ∈ s ∪ t, c = ∑ c ∈ s, c + ∑ c ∈ t, c := by
  have hst : ∀ c ∈ s, ∀ d ∈ t, c * d = 0 := by
    intro c hc d hd
    have h1 := mul_eq_zero_of_orth hb ha (by rw [mul_comm, hab]) (ht.sum_mul hd)
    rw [mul_comm]
    exact mul_eq_zero_of_orth ha (ht.prim d hd).1 h1 (hs.sum_mul hc)
  have hdisj : Disjoint s t := by
    refine disjoint_left.2 fun c hc hd => (hs.prim c hc).2.1 ?_
    rw [← (hs.prim c hc).1]; exact hst c hc c hd
  refine ⟨⟨fun c hc => (mem_union.1 hc).elim (hs.prim c) (ht.prim c), fun c hc d hd h => ?_⟩,
    sum_union hdisj⟩
  rcases mem_union.1 hc with hc | hc <;> rcases mem_union.1 hd with hd | hd
  · exact hs.orth c hc d hd h
  · exact hst c hc d hd
  · rw [mul_comm]; exact hst d hd c hc
  · exact ht.orth c hc d hd h

/-- Every idempotent is a sum of orthogonal primitive idempotents. -/
theorem Jordan.exists_primitive_sum {e : J} (he : e * e = e) :
    ∃ s : Finset J, IsPrimSystem s ∧ ∑ c ∈ s, c = e := by
  classical
  let V : J → Submodule ℝ J := fun e => Module.End.eigenspace (L e) 1
  have hV : ∀ e x, x ∈ V e ↔ e * x = x := fun e x => by
    rw [Module.End.mem_eigenspace_iff, one_smul, L_apply]
  induction hn : Module.finrank ℝ (V e) using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases h0 : e = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp [h0]⟩
    by_cases hp : IsPrimIdem e
    · exact ⟨{e}, ⟨by simpa using hp, by simp +contextual⟩, by simp⟩
    have hsplit : ∃ a b, a * a = a ∧ b * b = b ∧ a * b = 0 ∧ a + b = e ∧ a ≠ 0 ∧ b ≠ 0 := by
      by_contra! h
      refine hp ⟨he, h0, fun a b h1 h2 h3 h4 => ?_⟩
      by_contra! h5
      exact h5.2 (h a b h1 h2 h3 h4 h5.1)
    obtain ⟨a, b, ha, hb, hab, rfl, ha0, hb0⟩ := hsplit
    have hba : b * a = 0 := by rw [mul_comm, hab]
    have key : ∀ a b : J, a * a = a → b * b = b → a * b = 0 → b ≠ 0 →
        Module.finrank ℝ (V a) < Module.finrank ℝ (V (a + b)) := by
      intro a b ha hb hab hb0
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun x hx => ?_) fun h => ?_)
      · rw [hV] at hx ⊢
        rw [add_mul, hx, mul_eq_zero_of_orth ha hb hab hx, add_zero]
      · have h1 : b ∈ V (a + b) := by rw [hV, add_mul, hab, hb, zero_add]
        rw [← h, hV, hab] at h1
        exact hb0 h1.symm
    obtain ⟨s, s1, s2⟩ := ih _ (hn ▸ key a b ha hb hab hb0) ha rfl
    obtain ⟨t, t1, t2⟩ := ih _ (hn ▸ add_comm a b ▸ key b a hb ha hba ha0) hb rfl
    obtain ⟨h1, h2⟩ := s1.union t1 (by rw [s2, ha]) (by rw [t2, hb]) (by rw [s2, t2, hab])
    exact ⟨s ∪ t, h1, by rw [h2, s2, t2]⟩

/-- Every system of orthogonal primitive idempotents extends to one with the sum `e`. -/
theorem Jordan.IsPrimSystem.extend {s : Finset J} (hs : IsPrimSystem s) :
    ∃ t : Finset J, s ⊆ t ∧ IsPrimSystem t ∧ ∑ c ∈ t, c = 1 := by
  classical
  set e := ∑ c ∈ s, c with he
  have h1 : e * e = e := by
    conv_lhs => rw [he, mul_sum]
    exact sum_congr rfl fun c hc => hs.sum_mul hc
  have h2 : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, sub_mul, sub_mul, h1]; simp
  obtain ⟨t, t1, t2⟩ := exists_primitive_sum h2
  obtain ⟨h3, h4⟩ := hs.union t1 h1 (by rw [t2, h2])
    (by rw [t2, ← he, mul_sub, mul_one, h1, sub_self])
  exact ⟨s ∪ t, subset_union_left, h3, by rw [h4, t2, ← he, add_sub_cancel]⟩

/-- A system of orthogonal primitive idempotents with the sum `e` is a Jordan frame, if the trace of
every primitive idempotent is one. -/
theorem Jordan.IsPrimSystem.jordanFrame (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (h1 : ∀ c : J, IsPrimIdem c → tr c = 1) {s : Finset J}
    (hs : IsPrimSystem s) (hsum : ∑ c ∈ s, c = 1) : JordanFrame tr fun d : s => (d : J) :=
  ⟨fun d => (hs.prim d d.2).1, fun d d' h => hs.orth d d.2 d' d'.2 fun h' => h (Subtype.ext h'),
    by rw [sum_coe_sort s fun d => d, hsum], fun d x hx => (hs.prim d d.2).line htr hpos hx,
    fun d => h1 _ (hs.prim d d.2)⟩

/-- Every primitive idempotent belongs to a Jordan frame of primitive idempotents. -/
theorem Jordan.IsPrimIdem.exists_frame (hc : IsPrimIdem c) :
    ∃ s : Finset J, c ∈ s ∧ IsPrimSystem s ∧ ∑ d ∈ s, d = 1 := by
  obtain ⟨t, h1, h2⟩ := IsPrimSystem.extend (s := {c})
    ⟨by simpa using hc, by simp +contextual⟩
  exact ⟨t, h1 (mem_singleton_self c), h2⟩

/-- Two orthogonal primitive idempotents belong to a common Jordan frame. -/
theorem Jordan.IsPrimIdem.exists_frame₂ (hc : IsPrimIdem c) (hd : IsPrimIdem d) (hcd : c * d = 0) :
    ∃ s : Finset J, c ∈ s ∧ d ∈ s ∧ IsPrimSystem s ∧ ∑ d ∈ s, d = 1 := by
  classical
  obtain ⟨t, h1, h2⟩ := IsPrimSystem.extend (s := {c, d})
    ⟨by simp only [mem_insert, mem_singleton]; rintro x (rfl | rfl) <;> assumption, by
      simp only [mem_insert, mem_singleton]
      rintro x (rfl | rfl) y (rfl | rfl) h
      · exact (h rfl).elim
      · exact hcd
      · rw [mul_comm]; exact hcd
      · exact (h rfl).elim⟩
  exact ⟨t, h1 (mem_insert_self _ _), h1 (mem_insert_of_mem (mem_singleton_self d)), h2⟩

/-- The spectral decomposition in a Jordan frame, `x = ∑ λ_c c` over a system of orthogonal
primitive idempotents with the sum `e`. -/
theorem Jordan.exists_frame_diag (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (x : J) :
    ∃ (s : Finset J) (l : J → ℝ), IsPrimSystem s ∧ ∑ c ∈ s, c = 1 ∧ ∑ c ∈ s, l c • c = x := by
  classical
  obtain ⟨e1, e2, e3, e4, -⟩ := spectral_theorem htr hpos x
  -- the statement for a part of the eigenvalues, by induction
  have key : ∀ T : Finset ℝ, ∃ (s : Finset J) (l : J → ℝ), IsPrimSystem s ∧
      ∑ c ∈ s, c = ∑ γ ∈ T, specIdem x γ ∧ ∑ c ∈ s, l c • c = ∑ γ ∈ T, γ • specIdem x γ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨∅, 0, ⟨by simp, by simp⟩, by simp, by simp⟩
    | insert γ T hγ ih =>
      obtain ⟨s, l, hs, h1, h2⟩ := ih
      obtain ⟨t, ht, h3⟩ := exists_primitive_sum (e3 γ)
      have hid : (∑ c ∈ s, c) * ∑ c ∈ s, c = ∑ c ∈ s, c := by
        conv_lhs => rw [mul_sum]
        exact sum_congr rfl fun c hc => hs.sum_mul hc
      have hts : (∑ c ∈ t, c) * ∑ c ∈ s, c = 0 := by
        rw [h3, h1, mul_sum]
        exact sum_eq_zero fun δ hδ => e4 γ δ fun h => hγ (h ▸ hδ)
      obtain ⟨h4, h5⟩ := ht.union hs (by rw [h3, e3]) hid hts
      have hnot : ∀ c ∈ s, c ∉ t := by
        intro c hc hct
        have h6 := mul_eq_zero_of_orth (by rw [h3, e3]) hid hts (ht.sum_mul hct)
        rw [hs.sum_mul hc] at h6
        exact (hs.prim c hc).2.1 h6
      have hdisj : Disjoint t s := disjoint_right.2 hnot
      refine ⟨t ∪ s, fun c => if c ∈ t then γ else l c, h4, by rw [h5, h1, h3, sum_insert hγ], ?_⟩
      rw [sum_union hdisj, sum_insert hγ, ← h2, ← h3, smul_sum]
      congr 1
      · exact sum_congr rfl fun c hc => by simp [hc]
      · exact sum_congr rfl fun c hc => by simp [hnot c hc]
  obtain ⟨s, l, hs, h1, h2⟩ := key (specSet x)
  exact ⟨s, l, hs, h1.trans e2, h2.trans e1⟩

end Peirce

end CommunicationTransport
