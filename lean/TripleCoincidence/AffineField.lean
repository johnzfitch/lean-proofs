/-
"The Triple Coincidence at c = 26", Theorem 8.2, the conclusion: a vacuum module of the affine
algebra of `f₄` contains no copy of `J₀` in weight 3 (`no_map_from`, `multiplicity_zero`), so there
is no `J₀`-valued field of weight 3.

`AffineVacuum.no_map_to` says that there is no equivariant map from the space of weight 3 to `J₀`.
For maps in the other direction the space of weight 3 is written as an equivariant image of a
representation `X` with an invariant inner product, a sum of tensor powers of `f₄`. The orthogonal
complement of the kernel in `X` gives a copy of the image, and an equivariant map `h` from `J₀` to
it has an equivariant adjoint, which is zero (`no_from`).
-/
import TripleCoincidence.AffineVacuum

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open scoped RealInnerProductSpace TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The orthogonal complement for a positive definite form. -/
lemma isCompl_orth {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {B : LinearMap.BilinForm ℝ X} (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (K : Submodule ℝ X) : IsCompl K (B.orthogonal K) := by
  refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (fun x y hxy => (hs y x).trans hxy) ?_
  have key : ∀ x : K, (∀ y : K, B x y = 0) → x = 0 := fun x hx => Subtype.ext (by
    by_contra h0; exact absurd (hx x) (hp x h0).ne')
  exact ⟨key, fun y hy => key y fun x => (hs _ _).trans (hy x)⟩

/-- Let `π : X → M` be an equivariant map, where `X` has a positive definite invariant form `B`.
Then `π` has an equivariant section over its image. -/
theorem exists_section {X M : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup M] [Module ℝ M] {ρ : F4 → X →ₗ[ℝ] X} (hρ : ∀ g x, ρ g (ρ g⁻¹ x) = x)
    {B : LinearMap.BilinForm ℝ X} (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hi : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {act : F4 → M →ₗ[ℝ] M} {π : X →ₗ[ℝ] M}
    (hπ : ∀ g x, π (ρ g x) = act g (π x)) :
    ∃ σ : LinearMap.range π →ₗ[ℝ] X, (∀ m, π (σ m) = m) ∧
      ∀ g (m n : LinearMap.range π), (n : M) = act g m → σ n = ρ g (σ m) := by
  classical
  set K := LinearMap.ker π with hK
  have hz : ∀ x, B x x = 0 → x = 0 := fun x hx => by
    by_contra h0; exact absurd hx (hp x h0).ne'
  have hc : IsCompl K (B.orthogonal K) := isCompl_orth hs hp K
  -- the section with values in the orthogonal complement of the kernel
  obtain ⟨σ₀, hσ₀⟩ := π.rangeRestrict.exists_rightInverse_of_surjective π.range_rangeRestrict
  let σ : LinearMap.range π →ₗ[ℝ] X :=
    (B.orthogonal K).subtype ∘ₗ Submodule.projectionOnto _ _ hc.symm ∘ₗ σ₀
  have hσ : ∀ m, π (σ m) = m := fun m => by
    have h1 : σ₀ m - σ m ∈ K := by
      rw [← Submodule.ker_projectionOnto hc.symm, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (Submodule.projectionOnto_apply_left hc.symm _).symm
    have h2 : π (σ₀ m) = m := congrArg Subtype.val (LinearMap.congr_fun hσ₀ m)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
    rw [← h1, h2]
  have hσo : ∀ m, ∀ k ∈ K, B k (σ m) = 0 := fun m =>
    (Submodule.projectionOnto _ _ hc.symm (σ₀ m)).2
  have uniq : ∀ x, (∀ k ∈ K, B k x = 0) → ∀ m : LinearMap.range π, π x = m → x = σ m := by
    intro x hx m hm
    have h1 : x - σ m ∈ K := by rw [LinearMap.mem_ker, map_sub, hm, hσ, sub_self]
    refine sub_eq_zero.1 (hz _ ?_)
    rw [map_sub (B _), hx _ h1, hσo m _ h1, sub_zero]
  have hKi : ∀ g, ∀ k ∈ K, ρ g k ∈ K := fun g k hk => by
    rw [LinearMap.mem_ker] at hk ⊢; rw [hπ, hk, map_zero]
  refine ⟨σ, hσ, fun g m n hn => (uniq _ (fun k hk => ?_) _ ?_).symm⟩
  · rw [← hρ g k, hi]; exact hσo m _ (hKi _ _ hk)
  · rw [hπ, hσ, hn]

/-- Let `π : X → M` be an equivariant map, where `X` has a positive definite invariant form `B`. If
every equivariant map from the image of `π` to `J₀` is zero, then so is every equivariant map from
`J₀` to the image of `π`. -/
theorem no_from {X M : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup M] [Module ℝ M] {ρ : F4 → X →ₗ[ℝ] X} (hρ : ∀ g x, ρ g (ρ g⁻¹ x) = x)
    {B : LinearMap.BilinForm ℝ X} (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hi : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {act : F4 → M →ₗ[ℝ] M} {π : X →ₗ[ℝ] M}
    (hπ : ∀ g x, π (ρ g x) = act g (π x))
    (hto : ∀ f : M →ₗ[ℝ] V, (∀ g, ∀ v ∈ LinearMap.range π, f (act g v) = F4.onV g (f v)) →
      ∀ v ∈ LinearMap.range π, f v = 0)
    {h : V →ₗ[ℝ] M} (hh : ∀ g v, h (F4.onV g v) = act g (h v))
    (hr : ∀ v, h v ∈ LinearMap.range π) : h = 0 := by
  classical
  obtain ⟨σ, hσ, hσg⟩ := exists_section hρ hs hp hi hπ
  have hz : ∀ x, B x x = 0 → x = 0 := fun x hx => by
    by_contra h0; exact absurd hx (hp x h0).ne'
  have hmem : ∀ g, ∀ m : LinearMap.range π, act g m ∈ LinearMap.range π := fun g m => by
    obtain ⟨x, hx⟩ := m.2
    exact ⟨ρ g x, by rw [hπ, hx]⟩
  let k : V →ₗ[ℝ] X := σ ∘ₗ h.codRestrict _ hr
  have hkg : ∀ g v, k (F4.onV g v) = ρ g (k v) := fun g v => by
    exact hσg g _ _ (hh g v)
  -- the adjoint
  let f₀ : LinearMap.range π →ₗ[ℝ] V := ∑ i, ((B.flip (k (bV i))) ∘ₗ σ).smulRight (bV i)
  have hf₀ : ∀ m v, ⟪f₀ m, v⟫ = B (σ m) (k v) := fun m v => by
    have h1 : f₀ m = ∑ i, B (σ m) (k (bV i)) • bV i := by
      simp [f₀, LinearMap.sum_apply]
    rw [h1, sum_inner]
    conv_rhs => rw [← bV.sum_repr v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, map_smul, map_smul, bV.repr_apply_apply, smul_eq_mul, mul_comm]
  obtain ⟨f, hf⟩ := LinearMap.exists_extend f₀
  have hf' : ∀ m : LinearMap.range π, f m = f₀ m := fun m => LinearMap.congr_fun hf m
  have hf0 := hto f fun g v hv => by
    rw [hf' ⟨v, hv⟩, hf' ⟨act g v, hmem g ⟨v, hv⟩⟩]
    refine ext_inner_right ℝ fun w => ?_
    have h1 : w = F4.onV g (F4.onV g⁻¹ w) := by
      rw [← F4.onV_mul, mul_inv_cancel]; rfl
    rw [hf₀, hσg g ⟨v, hv⟩ ⟨act g v, hmem g ⟨v, hv⟩⟩ rfl, h1, hkg, hi, ← hf₀,
      (F4.onV g).inner_map_map]
  refine LinearMap.ext fun v => ?_
  have h1 := hf₀ ⟨h v, hr v⟩ v
  rw [← hf', hf0 _ (hr v), inner_zero_left] at h1
  have h2 : k v = 0 := hz _ h1.symm
  have h3 := hσ ⟨h v, hr v⟩
  rw [show σ ⟨h v, hr v⟩ = 0 from h2, map_zero] at h3
  exact h3.symm

/-! ### Tensor powers of `f₄` -/

/-- A real vector space with operators for the elements of `F₄` and a positive definite form that
they preserve. -/
structure OrthAct (X : Type*) [AddCommGroup X] [Module ℝ X] where
  /-- the operators -/
  ρ : F4 → X →ₗ[ℝ] X
  inv : ∀ g x, ρ g (ρ g⁻¹ x) = x
  /-- the form -/
  B : LinearMap.BilinForm ℝ X
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x
  inva : ∀ g x y, B (ρ g x) (ρ g y) = B x y

/-- An orthogonal representation. -/
noncomputable def OrthAct.ofRep {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ρ : Representation ℝ F4 X) (h : IsOrtho ρ) : OrthAct X where
  ρ := ρ
  inv g x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  B := LinearMap.mk₂ ℝ (fun x y => ⟪x, y⟫) inner_add_left (fun r x y => real_inner_smul_left x y r)
    inner_add_right (fun r x y => real_inner_smul_right x y r)
  symm x y := real_inner_comm y x
  pos x hx := real_inner_self_pos.2 hx
  inva := h

/-- The sum of two such spaces. -/
noncomputable def OrthAct.prod {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (P : OrthAct X) (Q : OrthAct Y) : OrthAct (X × Y) where
  ρ g := (P.ρ g).prodMap (Q.ρ g)
  inv g x := Prod.ext (P.inv g x.1) (Q.inv g x.2)
  B := P.B.compl₁₂ (LinearMap.fst ℝ X Y) (LinearMap.fst ℝ X Y) +
    Q.B.compl₁₂ (LinearMap.snd ℝ X Y) (LinearMap.snd ℝ X Y)
  symm x y := congrArg₂ (· + ·) (P.symm x.1 y.1) (Q.symm x.2 y.2)
  pos x hx := by
    change 0 < P.B x.1 x.1 + Q.B x.2 x.2
    have h1 : 0 ≤ P.B x.1 x.1 := by
      by_cases h : x.1 = 0
      · rw [h, map_zero]
      · exact (P.pos _ h).le
    have h2 : 0 ≤ Q.B x.2 x.2 := by
      by_cases h : x.2 = 0
      · rw [h, map_zero]
      · exact (Q.pos _ h).le
    by_cases h : x.1 = 0
    · have := Q.pos x.2 fun h3 => hx (Prod.ext h h3)
      linarith
    · have := P.pos _ h
      linarith
  inva g x y := congrArg₂ (· + ·) (P.inva g x.1 y.1) (Q.inva g x.2 y.2)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (A : AffineVacuum M)

/-- The vectors `J^D_n 1`. -/
noncomputable def AffineVacuum.L1 (n : ℤ) : DerJ →ₗ[ℝ] M where
  toFun D := A.cur n D A.vac
  map_add' D F := by rw [map_add]; rfl
  map_smul' r D := by rw [map_smul]; rfl

/-- The vectors `J^D_m v` for `v` in the image of a linear map. -/
noncomputable def AffineVacuum.Ln {X : Type*} [AddCommGroup X] [Module ℝ X] (m : ℤ)
    (f : X →ₗ[ℝ] M) :
    DerJ ⊗[ℝ] X →ₗ[ℝ] M :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun D x => A.cur m D (f x))
    (fun D F x => by rw [map_add]; rfl) (fun r D x => by rw [map_smul]; rfl)
    (fun D x y => by rw [map_add, map_add])
    (fun r D x => by rw [map_smul, (A.cur m D).map_smul_of_tower]))

lemma AffineVacuum.Ln_tmul {X : Type*} [AddCommGroup X] [Module ℝ X] (m : ℤ)
    (f : X →ₗ[ℝ] M) (D : DerJ)
    (x : X) : A.Ln m f (D ⊗ₜ x) = A.cur m D (f x) := rfl

lemma AffineVacuum.act_L1 (g : F4) (n : ℤ) (D : DerJ) : A.L1 n (rhoD g D) = A.act g (A.L1 n D) := by
  change A.cur n _ _ = A.act g (A.cur n _ _)
  rw [A.act_cur, A.act_vac]

lemma AffineVacuum.act_Ln {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ρ : Representation ℝ F4 X} (m : ℤ)
    {f : X →ₗ[ℝ] M} (hf : ∀ g x, f (ρ g x) = A.act g (f x)) (g : F4) (t : DerJ ⊗[ℝ] X) :
    A.Ln m f (rhoD.tprod ρ g t) = A.act g (A.Ln m f t) := by
  induction t with
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  | tmul D x =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, Ln_tmul, Ln_tmul, A.act_cur, hf]

/-- The sum of the tensor powers of `f₄` that is mapped onto the vectors of weight 3. -/
abbrev Three : Type := (DerJ ⊗[ℝ] (DerJ ⊗[ℝ] DerJ)) × (DerJ ⊗[ℝ] DerJ) × (DerJ ⊗[ℝ] DerJ) × DerJ

/-- The invariant form of `Three`. -/
noncomputable def AffineVacuum.threeAct : OrthAct Three :=
  (OrthAct.ofRep _ (rhoD_ortho.tprod (rhoD_ortho.tprod rhoD_ortho))).prod
    ((OrthAct.ofRep _ (rhoD_ortho.tprod rhoD_ortho)).prod
      ((OrthAct.ofRep _ (rhoD_ortho.tprod rhoD_ortho)).prod (OrthAct.ofRep _ rhoD_ortho)))

/-- The map of `Three` onto the real span of the words of weight 3. -/
noncomputable def AffineVacuum.realWords : Three →ₗ[ℝ] M :=
  (A.Ln (-1) (A.Ln (-1) (A.L1 (-1)))).coprod ((A.Ln (-2) (A.L1 (-1))).coprod
    ((A.Ln (-1) (A.L1 (-2))).coprod (A.L1 (-3))))

lemma AffineVacuum.realWords_apply (a : DerJ ⊗[ℝ] (DerJ ⊗[ℝ] DerJ))
    (b c : DerJ ⊗[ℝ] DerJ) (d : DerJ) :
    A.realWords (a, b, c, d) = A.Ln (-1) (A.Ln (-1) (A.L1 (-1))) a + (A.Ln (-2) (A.L1 (-1)) b +
      (A.Ln (-1) (A.L1 (-2)) c + A.L1 (-3) d)) := rfl

lemma AffineVacuum.act_realWords (g : F4) (x : Three) :
    A.realWords (threeAct.ρ g x) = A.act g (A.realWords x) := by
  obtain ⟨a, b, c, d⟩ := x
  change A.Ln _ _ (rhoD.tprod (rhoD.tprod rhoD) g a) + (A.Ln _ _ (rhoD.tprod rhoD g b) +
    (A.Ln _ _ (rhoD.tprod rhoD g c) + A.L1 _ (rhoD g d))) = A.act g (A.Ln _ _ a + (A.Ln _ _ b +
    (A.Ln _ _ c + A.L1 _ d)))
  rw [A.act_Ln _ (A.act_Ln _ fun g => A.act_L1 g _), A.act_Ln _ fun g => A.act_L1 g _,
    A.act_Ln _ fun g => A.act_L1 g _, A.act_L1, map_add, map_add, map_add]

lemma AffineVacuum.realWords_mem (x : Three) : A.realWords x ∈ A.weightSpace 3 := by
  have h : ∀ l, (l.map fun p : ℕ × DerJ => p.1 + 1).sum = 3 → A.word l ∈ A.weightSpace 3 :=
    fun l h => Submodule.subset_span ⟨l, h, rfl⟩
  have h2 : ∀ (m n : ℤ), (∀ D F, A.cur m D (A.cur n F A.vac) ∈ A.weightSpace 3) →
      ∀ t, A.Ln m (A.L1 n) t ∈ A.weightSpace 3 := fun m n hm t => by
    induction t with
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul D F => exact hm D F
  have h3 : ∀ t, A.Ln (-1) (A.Ln (-1) (A.L1 (-1))) t ∈ A.weightSpace 3 := fun t => by
    induction t with
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul D x =>
      induction x with
      | add s t hs ht => rw [TensorProduct.tmul_add, map_add]; exact add_mem hs ht
      | tmul F G => exact h [(0, D), (0, F), (0, G)] rfl
  exact add_mem (h3 _) (add_mem (h2 _ _ (fun D F => h [(1, D), (0, F)] rfl) _)
    (add_mem (h2 _ _ (fun D F => h [(0, D), (1, F)] rfl) _) (h [(2, _)] rfl)))

omit A in
lemma AffineVacuum.smul_aux (r : ℂ) (x y : M) :
    (r.re • x - r.im • y) + Complex.I • (r.im • x + r.re • y) =
    r • (x + Complex.I • y) := by
  have h : ∀ (a : ℝ) (z : M), a • z = (a : ℂ) • z := fun a z => (Complex.coe_smul a z).symm
  rw [h, h, h, h]
  conv_rhs => rw [← Complex.re_add_im r]
  have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h3 : ((r.re : ℂ) + r.im * Complex.I) * Complex.I = r.re * Complex.I - r.im := by
    linear_combination (r.im : ℂ) * h2
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, h3, add_smul, sub_smul,
    mul_comm Complex.I, mul_comm Complex.I]
  abel

/-- The map of two copies of `Three` onto the space of weight 3. -/
noncomputable def AffineVacuum.allWords : Three × Three →ₗ[ℝ] M :=
  A.realWords.coprod ((LinearMap.lsmul ℂ M Complex.I).restrictScalars ℝ ∘ₗ A.realWords)

lemma AffineVacuum.allWords_apply (x : Three × Three) :
    A.allWords x = A.realWords x.1 + Complex.I • A.realWords x.2 := rfl

lemma AffineVacuum.mem_range_allWords {v : M} :
    v ∈ LinearMap.range A.allWords ↔ v ∈ A.weightSpace 3 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact add_mem (A.realWords_mem _) (Submodule.smul_mem _ _ (A.realWords_mem _))
  · intro hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, hl, rfl⟩ := hv
      have h : ∀ x : Three, A.realWords x = A.word l → A.word l ∈ LinearMap.range A.allWords :=
        fun x hx => ⟨(x, 0), by rw [allWords_apply, map_zero, smul_zero, add_zero, hx]⟩
      obtain ⟨D, rfl⟩ | ⟨D, F, rfl⟩ | ⟨D, F, rfl⟩ | ⟨D, F, G, rfl⟩ := words_three hl
      · refine h (0, 0, 0, D) ?_
        rw [realWords_apply, map_zero, map_zero, map_zero, zero_add, zero_add, zero_add]; rfl
      · refine h (0, D ⊗ₜ[ℝ] F, 0, 0) ?_
        rw [realWords_apply, map_zero, map_zero, map_zero, zero_add, add_zero, add_zero]; rfl
      · refine h (0, 0, D ⊗ₜ[ℝ] F, 0) ?_
        rw [realWords_apply, map_zero, map_zero, map_zero, zero_add, zero_add, add_zero]; rfl
      · refine h (D ⊗ₜ[ℝ] (F ⊗ₜ[ℝ] G), 0, 0, 0) ?_
        rw [realWords_apply, map_zero, map_zero, map_zero, add_zero, add_zero, add_zero]; rfl
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem hv hw
    | smul r v _ hv =>
      obtain ⟨x, rfl⟩ := hv
      refine ⟨(r.re • x.1 - r.im • x.2, r.im • x.1 + r.re • x.2), ?_⟩
      rw [allWords_apply, allWords_apply, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
      exact smul_aux r _ _

/-- **Theorem 8.2**, the consequence: the space of weight 3 of a vacuum module of the affine algebra
of `f₄` contains no copy of `J₀`: every real linear equivariant map from `J₀` to it is zero. This
holds at every level and for every quotient of the universal vacuum module, so in particular for
`L₉(f₄)`. -/
theorem AffineVacuum.no_map_from (h : V →ₗ[ℝ] M) (hh : ∀ (g : F4) v, h (F4.onV g v) = A.act g (h v))
    (hw : ∀ v, h v ∈ A.weightSpace 3) : h = 0 := by
  refine no_from (threeAct.prod threeAct).inv (threeAct.prod threeAct).symm
    (threeAct.prod threeAct).pos (threeAct.prod threeAct).inva
    (act := fun g => (A.act g).restrictScalars ℝ) (π := A.allWords) (fun g x => ?_)
    (fun f hf v hv => ?_) hh fun v => A.mem_range_allWords.2 (hw v)
  · change A.realWords (threeAct.ρ g x.1) + Complex.I • A.realWords (threeAct.ρ g x.2) =
      A.act g (A.realWords x.1 + Complex.I • A.realWords x.2)
    rw [act_realWords, act_realWords, map_add, map_smul]
  · exact A.eq_zero_on_three f (fun g v hv => hf g v (A.mem_range_allWords.2 hv)) v
      (A.mem_range_allWords.1 hv)

/-- **Theorem 8.2**, the last statement: the multiplicity of the irreducible representation
`J₀ ⊗ ℂ`, of dimension `26`, in the space of weight 3 of a vacuum module of the affine algebra of
`f₄` is zero: every complex linear equivariant map from `J₀ ⊗ ℂ` to this space is zero. The module
can have any level and can be any quotient of the universal vacuum module, so this applies to the
universal one and to `L₉(f₄)`. -/
theorem AffineVacuum.multiplicity_zero (h : ℂ ⊗[ℝ] V →ₗ[ℂ] M)
    (hh : ∀ (g : F4) x, h ((F4.onV g).toLinearEquiv.toLinearMap.baseChange ℂ x) = A.act g (h x))
    (hw : ∀ x, h x ∈ A.weightSpace 3) : h = 0 := by
  have h0 := A.no_map_from (h.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ V 1)
    (fun g v => hh g (1 ⊗ₜ v)) fun v => hw _
  refine TensorProduct.AlgebraTensorModule.ext fun z v => ?_
  have h1 : h (1 ⊗ₜ v) = 0 := LinearMap.congr_fun h0 v
  have h2 : (z ⊗ₜ[ℝ] v : ℂ ⊗[ℝ] V) = z • ((1 : ℂ) ⊗ₜ[ℝ] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h2, map_smul, h1, smul_zero, LinearMap.zero_apply]

end TripleCoincidence
