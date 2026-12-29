/-
"Softmax Beyond the Simplex", Section 2: the rank, the spectrum and the spectral calculus
`f(x) = ∑ f(λ_i) c_i`. All three are shown to be independent of the frame that diagonalizes `x`.
-/
import GibbsChart.Spectral
import Mathlib.Data.Fin.Tuple.Sort

namespace GibbsChart

open scoped InnerProductSpace Polynomial
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Spectral calculus -/

/-- The element `f(x)`, defined through a polynomial that agrees with `f` on the eigenvalues. -/
noncomputable def jfun (f : ℝ → ℝ) (x : J) : J := jev x (Lagrange.interpolate (eigL x) id f)

/-- `f(∑ λ_i c_i) = ∑ f(λ_i) c_i` for every frame that diagonalizes the element. -/
theorem jfun_diag (F : Frame J ι) (a : ι → ℝ) (f : ℝ → ℝ) :
    jfun f (F.diag a) = F.diag fun i => f (a i) := by
  classical
  set s := eigL (F.diag a) ∪ univ.image a with hs
  have h : ∀ t ∈ s, (Lagrange.interpolate s id f).eval t = f t := fun t ht => by
    simpa using Lagrange.eval_interpolate_at_node (s := s) (v := id) f (Set.injOn_id _) ht
  rw [jfun, jev_congr (q := Lagrange.interpolate s id f), F.jev_diag]
  · congr 1; funext i
    exact h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  · intro t ht
    rw [eval_interp _ _ ht, h t (mem_union_left _ ht)]

lemma jfun_congr {f g : ℝ → ℝ} {F : Frame J ι} {a : ι → ℝ} (h : ∀ i, f (a i) = g (a i)) :
    jfun f (F.diag a) = jfun g (F.diag a) := by
  rw [jfun_diag, jfun_diag]; congr 1; funext i; exact h i

lemma jfun_id (x : J) : jfun id x = x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jfun_diag]; rfl

lemma jfun_const (t : ℝ) (x : J) : jfun (fun _ => t) x = t • e := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jfun_diag, F.diag_const]

lemma jfun_comp (f g : ℝ → ℝ) (x : J) : jfun f (jfun g x) = jfun (f ∘ g) x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jfun_diag, jfun_diag, jfun_diag]; rfl

lemma jfun_add (f g : ℝ → ℝ) (x : J) : jfun (f + g) x = jfun f x + jfun g x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jfun_diag, jfun_diag, jfun_diag, ← F.diag_add]; rfl

lemma jfun_mul (f g : ℝ → ℝ) (x : J) : jfun (f * g) x = jfun f x ∘ⱼ jfun g x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jfun_diag, jfun_diag, jfun_diag, F.diag_mul]; rfl

lemma jfun_smul (t : ℝ) (f : ℝ → ℝ) (x : J) : jfun (t • f) x = t • jfun f x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jfun_diag, jfun_diag, ← F.diag_smul]; rfl

lemma jfun_smul_apply (t : ℝ) (f : ℝ → ℝ) (x : J) :
    jfun f (t • x) = jfun (fun s => f (t * s)) x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.diag_smul, jfun_diag, jfun_diag]; rfl

lemma jfun_add_smul_e (t : ℝ) (f : ℝ → ℝ) (x : J) :
    jfun f (x + t • e) = jfun (fun s => f (s + t)) x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.diag_const, ← F.diag_add, jfun_diag, jfun_diag]; rfl

/-! ### The rank -/

variable (J) in
/-- The rank: the number of members of a Jordan frame. -/
noncomputable def rank : ℕ := (exists_frame (0 : J)).choose

lemma rank_eq_inner [TraceForm J] : (rank J : ℝ) = ⟪(e : J), e⟫_ℝ := by
  obtain ⟨F, -⟩ := (exists_frame (0 : J)).choose_spec
  rw [← F.card_eq, rank, Fintype.card_fin]

/-- `tr e = r`. -/
@[simp] lemma tr_e [TraceForm J] : tr (e : J) = rank J := rank_eq_inner.symm

/-- All Jordan frames have the same number of members. -/
theorem card_eq_rank [TraceForm J] (F : Frame J ι) : Fintype.card ι = rank J := by
  have := F.card_eq
  rw [← rank_eq_inner] at this
  exact_mod_cast this

lemma exists_frame_rank [TraceForm J] (x : J) :
    ∃ (F : Frame J (Fin (rank J))) (a : Fin (rank J) → ℝ), x = F.diag a := by
  obtain ⟨n, F, a, h⟩ := exists_frame x
  have : n = rank J := by rw [← card_eq_rank F, Fintype.card_fin]
  subst this
  exact ⟨F, a, h⟩

/-- The eigenvalues can be listed in decreasing order. -/
lemma exists_frame_antitone [TraceForm J] (x : J) :
    ∃ (F : Frame J (Fin (rank J))) (a : Fin (rank J) → ℝ), Antitone a ∧ x = F.diag a := by
  obtain ⟨F, a, h⟩ := exists_frame_rank x
  refine ⟨F.reindex (Tuple.sort (-a)), a ∘ Tuple.sort (-a), fun i j hij => ?_, ?_⟩
  · have := Tuple.monotone_sort (-a) hij
    simpa using this
  · rw [F.diag_reindex, h]

lemma rank_pos [TraceForm J] [Nontrivial J] : 0 < rank J := by
  have h : (0 : ℝ) < rank J := by
    rw [rank_eq_inner, real_inner_self_pos]
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : J)
    apply hx
    rw [← e_jmul x, h, map_zero, LinearMap.zero_apply]
  exact_mod_cast h

/-! ### The spectrum -/

/-- Two families with the same multiset of values differ by a permutation of the index. -/
lemma exists_perm_of_map_eq {α : Type*} {a b : ι → α}
    (h : (univ : Finset ι).val.map a = (univ : Finset ι).val.map b) :
    ∃ s : Equiv.Perm ι, a = b ∘ s := by
  classical
  have h1 : ∀ t, Fintype.card {i // a i = t} = Fintype.card {i // b i = t} := fun t => by
    have := congrArg (Multiset.count t) h
    rw [Multiset.count_map, Multiset.count_map] at this
    simp only [Fintype.card_subtype, eq_comm (b := t)]
    exact this
  let f := fun t => Fintype.equivOfCardEq (h1 t)
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv b)), funext fun i => ?_⟩
  exact ((f (a i)) ⟨i, rfl⟩).2.symm

/-- The spectrum of `x`: the multiset of its eigenvalues. -/
noncomputable def spec (x : J) : Multiset ℝ :=
  (univ : Finset (Fin (exists_frame x).choose)).val.map
    (exists_frame x).choose_spec.choose_spec.choose

lemma count_map_eq_tr [TraceForm J] (F : Frame J ι) (a : ι → ℝ) (t : ℝ) :
    (((univ : Finset ι).val.map a).count t : ℝ) =
      tr (jfun (fun s => if s = t then 1 else 0) (F.diag a)) := by
  rw [jfun_diag, F.tr_diag, Multiset.count_map]
  simp only [sum_boole, eq_comm (a := t)]
  rfl

/-- The eigenvalues with multiplicity do not depend on the frame. -/
theorem spec_diag [TraceForm J] (F : Frame J ι) (a : ι → ℝ) :
    spec (F.diag a) = (univ : Finset ι).val.map a := by
  have h := (exists_frame (F.diag a)).choose_spec.choose_spec.choose_spec
  refine Multiset.ext' fun t => ?_
  have h1 := count_map_eq_tr F a t
  conv_rhs at h1 => rw [h]
  rw [← count_map_eq_tr] at h1
  exact_mod_cast h1.symm

/-- `tr x` is the sum of the eigenvalues. -/
theorem tr_eq_sum [TraceForm J] (x : J) : tr x = (spec x).sum := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [spec_diag, F.tr_diag]; rfl

lemma card_spec [TraceForm J] (x : J) : (spec x).card = rank J := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank x
  rw [spec_diag]; simp

lemma spec_jfun [TraceForm J] (f : ℝ → ℝ) (x : J) : spec (jfun f x) = (spec x).map f := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [jfun_diag, spec_diag, spec_diag, Multiset.map_map]; rfl

/-- Two decompositions of the same element have the same coefficients up to a permutation. -/
theorem exists_perm_of_diag_eq [TraceForm J] {F G : Frame J ι} {a b : ι → ℝ}
    (h : F.diag a = G.diag b) : ∃ s : Equiv.Perm ι, a = b ∘ s := by
  classical
  have h1 : (univ : Finset ι).val.map a = (univ : Finset ι).val.map b := by
    rw [← spec_diag F, ← spec_diag G, h]
  exact exists_perm_of_map_eq h1

/-- When the eigenvalues are distinct the frame is unique up to order. -/
theorem frame_unique [TraceForm J] {F G : Frame J ι} {a b : ι → ℝ} (ha : Function.Injective a)
    (h : F.diag a = G.diag b) : ∃ s : Equiv.Perm ι, a = b ∘ s ∧ F = G.reindex s := by
  classical
  obtain ⟨s, hs⟩ := exists_perm_of_diag_eq h
  refine ⟨s, hs, Frame.ext fun i => ?_⟩
  have h1 := congrArg (jfun fun t => if t = a i then 1 else 0) h
  rw [jfun_diag, jfun_diag] at h1
  have h2 : (fun j => if a j = a i then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext j; simp [Pi.single_apply, ha.eq_iff]
  have h3 : (fun j => if b j = a i then (1 : ℝ) else 0) = Pi.single (s i) 1 := by
    funext j
    have hb : b = a ∘ s.symm := by rw [hs]; funext j; simp
    rw [hb]
    simp [Pi.single_apply, ha.eq_iff, Equiv.symm_apply_eq]
  rw [h2, h3, F.diag_single, G.diag_single] at h1
  exact h1

/-- With distinct eigenvalues in decreasing order, the frame and the coefficients are unique. -/
theorem frame_unique_strictAnti [TraceForm J] {n : ℕ} {F G : Frame J (Fin n)} {a b : Fin n → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) (h : F.diag a = G.diag b) : a = b ∧ F = G := by
  obtain ⟨s, hs, hF⟩ := frame_unique ha.injective h
  have h1 : StrictMono s := fun i j hij => by
    have := ha hij
    rw [hs] at this
    exact hb.lt_iff_gt.1 this
  have h2 : s = Equiv.refl _ := by
    have := Subsingleton.elim (h1.orderIsoOfSurjective _ s.surjective) (OrderIso.refl _)
    ext i
    have h3 := congrArg (fun f : Fin n ≃o Fin n => f i) this
    simpa using congrArg Fin.val h3
  subst h2
  exact ⟨hs, hF⟩

end GibbsChart
