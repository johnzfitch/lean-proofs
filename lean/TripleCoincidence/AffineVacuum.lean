/-
"The Triple Coincidence at c = 26", Theorem 8.2, last part: the 26-dimensional representation `J₀`
does not occur in the space of weight 3 of the vacuum module of the affine algebra of `f₄`, at any
level, nor in that of a quotient such as `L₉(f₄)`.

The paper reads this off from a computation with characters. Here a module is given by the
operators `J^D_n` for `D ∈ f₄ = Der(J)`, their commutators, a vacuum vector and the action of `F₄`
(`AffineVacuum`). The space of weight 3 is spanned by the vectors `J^D_{-1} J^E_{-1} J^F_{-1} 1`,
`J^D_{-2} J^E_{-1} 1`, `J^D_{-1} J^E_{-2} 1` and `J^D_{-3} 1`. An equivariant map into `J₀` is
zero on the last three kinds by `odd_equivariant_eq_zero` and `bilinear_eq_zero`. So by the
commutators it is symmetric in `D`, `E`, `F` on the first kind, and there it is zero because a cubic
map is odd. The decomposition of the space into its other irreducible parts is not proved.
-/
import TripleCoincidence.BilinearMaps

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A module over the affine Lie algebra of `f₄` with a vacuum vector, with an action of `F₄`. The
operator `cur n D` is the mode `J^D_n` of the current of the derivation `D`. The number `κ` is the
level in the normalization of the form `⟨D, E⟩ = -tr_J (D E)`. The universal vacuum module at any
level and all its quotients are of this kind. -/
structure AffineVacuum (M : Type*) [AddCommGroup M] [Module ℂ M] where
  /-- the level -/
  κ : ℂ
  /-- the modes of the currents -/
  cur : ℤ → DerJ →ₗ[ℝ] Module.End ℂ M
  comm : ∀ (m n : ℤ) (D F : DerJ) (v : M), cur m D (cur n F v) = cur n F (cur m D v) +
    cur (m + n) ⁅D, F⁆ v + (if m + n = 0 then m * κ * (⟪D, F⟫ : ℝ) else 0) • v
  /-- the vacuum -/
  vac : M
  cur_vac : ∀ (n : ℤ) (D : DerJ), 0 ≤ n → cur n D vac = 0
  /-- the action of `F₄` -/
  act : Representation ℂ F4 M
  act_cur : ∀ (g : F4) (n : ℤ) (D : DerJ) (v : M),
    act g (cur n D v) = cur n (rhoD g D) (act g v)
  act_vac : ∀ g : F4, act g vac = vac

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (A : AffineVacuum M)

/-- The vector `J^{D₁}_{-n₁-1} ⋯ J^{D_r}_{-n_r-1} 1`. -/
def AffineVacuum.word (l : List (ℕ × DerJ)) : M :=
  l.foldr (fun p v => A.cur (-(p.1 : ℤ) - 1) p.2 v) A.vac

/-- The space of conformal weight `n`: the span of the vectors `J^{D₁}_{-n₁-1} ⋯ J^{D_r}_{-n_r-1} 1`
with `∑ (n_i + 1) = n`. -/
def AffineVacuum.weightSpace (n : ℕ) : Submodule ℂ M :=
  Submodule.span ℂ {v | ∃ l : List (ℕ × DerJ), (l.map fun p => p.1 + 1).sum = n ∧ A.word l = v}

lemma AffineVacuum.act_word (g : F4) (l : List (ℕ × DerJ)) :
    A.act g (A.word l) = A.word (l.map fun p => (p.1, rhoD g p.2)) := by
  induction l with
  | nil => exact A.act_vac g
  | cons p l ih =>
    change A.act g (A.cur _ _ (A.word l)) = A.cur _ _ (A.word _)
    rw [A.act_cur, ih]

lemma AffineVacuum.act_mem {n : ℕ} (g : F4) {v : M} (hv : v ∈ A.weightSpace n) :
    A.act g v ∈ A.weightSpace n := by
  have h := Submodule.mem_map_of_mem (f := A.act g) hv
  rw [weightSpace, Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  refine ⟨_, ?_, (A.act_word g l).symm⟩
  rw [← hl, List.map_map]; rfl

/-- The words of weight 3. -/
lemma AffineVacuum.words_three {l : List (ℕ × DerJ)} (h : (l.map fun p => p.1 + 1).sum = 3) :
    (∃ D, l = [(2, D)]) ∨ (∃ D F, l = [(1, D), (0, F)]) ∨ (∃ D F, l = [(0, D), (1, F)]) ∨
      ∃ D F G, l = [(0, D), (0, F), (0, G)] := by
  rcases l with _ | ⟨⟨a, D⟩, _ | ⟨⟨b, F⟩, _ | ⟨⟨c, G⟩, l⟩⟩⟩
  · simp at h
  · left; exact ⟨D, by rw [show a = 2 by simpa using h]⟩
  · right
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rcases a with _ | _ | a
    · right; left; exact ⟨D, F, by rw [show b = 1 by omega]⟩
    · left; exact ⟨D, F, by rw [show b = 0 by omega]⟩
    · omega
  · right; right; right
    simp only [List.map_cons, List.sum_cons] at h
    rcases l with _ | ⟨p, l⟩
    · exact ⟨D, F, G, by
        simp only [List.map_nil, List.sum_nil] at h
        rw [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega]⟩
    · simp only [List.map_cons, List.sum_cons] at h; omega

/-- A real linear map on `M` is zero on the space of weight 3 if it is zero on the multiples of the
vectors `J^D_{-3} 1`, `J^D_{-2} J^F_{-1} 1`, `J^D_{-1} J^F_{-2} 1` and
`J^D_{-1} J^D_{-1} J^D_{-1} 1`. By the commutators it is then symmetric in the three letters of a
word, and a symmetric trilinear map is determined by its values on the diagonal. -/
lemma AffineVacuum.eq_zero_of_low {U : Type*} [AddCommGroup U] [Module ℝ U] (f : M →ₗ[ℝ] U)
    (h1 : ∀ (c : ℂ) D, f (c • A.cur (-3) D A.vac) = 0)
    (h21 : ∀ (c : ℂ) D F, f (c • A.cur (-2) D (A.cur (-1) F A.vac)) = 0)
    (h12 : ∀ (c : ℂ) D F, f (c • A.cur (-1) D (A.cur (-2) F A.vac)) = 0)
    (h0 : ∀ (c : ℂ) D, f (c • A.cur (-1) D (A.cur (-1) D (A.cur (-1) D A.vac))) = 0) :
    ∀ v ∈ A.weightSpace 3, f v = 0 := by
  -- the words with three letters
  have h111 : ∀ (c : ℂ) D F G, f (c • A.cur (-1) D (A.cur (-1) F (A.cur (-1) G A.vac))) = 0 := by
    intro c
    set t : DerJ → DerJ → DerJ → U := fun D F G =>
      f (c • A.cur (-1) D (A.cur (-1) F (A.cur (-1) G A.vac))) with ht
    have s1 : ∀ D F G, t D F G = t F D G := fun D F G => by
      change f _ = f _
      rw [A.comm (-1) (-1) D F, smul_add, smul_add, map_add, map_add]
      have := h21 c ⁅D, F⁆ G
      norm_num at this ⊢
      exact this
    have s2 : ∀ D F G, t D F G = t D G F := fun D F G => by
      change f _ = f _
      rw [A.comm (-1) (-1) F G, map_add, map_add, smul_add, smul_add, map_add, map_add]
      have := h12 c D ⁅F, G⁆
      norm_num at this ⊢
      exact this
    have a1 : ∀ D D' F G, t (D + D') F G = t D F G + t D' F G := fun D D' F G => by
      simp only [ht, map_add, LinearMap.add_apply, smul_add]
    have a2 : ∀ D F F' G, t D (F + F') G = t D F G + t D F' G := fun D F F' G => by
      rw [s1, a1, s1 F, s1 F']
    have a3 : ∀ D F G G', t D F (G + G') = t D F G + t D F G' := fun D F G G' => by
      rw [s2, a2, s2 D G, s2 D G']
    have h0 : ∀ D, t D D D = 0 := h0 c
    intro D F G
    have e : ∀ D F, t D D F + t D F F = 0 := fun D F => by
      have h := h0 (D + F)
      simp only [a1, a2, a3, h0, s1 F D, s2 D F D, s2 F F D, zero_add, add_zero] at h
      have h3 : (3 : ℝ) • (t D D F + t D F F) = 0 := by
        rw [← h]; module
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    have e2 : ∀ D F, t D D F = 0 := fun D F => by
      have n1 : t D D (-F) = -t D D F := by
        simp only [ht, map_neg, LinearMap.neg_apply, smul_neg]
      have n2 : t D (-F) (-F) = t D F F := by
        simp only [ht, map_neg, LinearMap.neg_apply, neg_neg]
      have h := e D (-F)
      rw [n1, n2] at h
      have h2 : (2 : ℝ) • t D D F = 0 := by
        have h3 : (2 : ℝ) • t D D F = (t D D F + t D F F) - (-t D D F + t D F F) := by module
        rw [h3, e, h, sub_zero]
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h := e2 (D + F) G
    rw [a1, a2, a2, e2, e2, zero_add, add_zero, s1 F D, ← two_smul ℝ] at h
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  intro v hv
  have h : ∀ c : ℂ, f (c • v) = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      intro c
      obtain ⟨l, hl, rfl⟩ := hv
      obtain ⟨D, rfl⟩ | ⟨D, F, rfl⟩ | ⟨D, F, rfl⟩ | ⟨D, F, G, rfl⟩ := words_three hl
      · exact h1 c D
      · exact h21 c D F
      · exact h12 c D F
      · exact h111 c D F G
    | zero => intro c; rw [smul_zero, map_zero]
    | add v w _ _ hv hw => intro c; rw [smul_add, map_add, hv, hw, add_zero]
    | smul r v _ hv => intro c; rw [smul_smul]; exact hv _
  rw [← one_smul ℂ v]; exact h 1

/-- The space of weight 3 contains the multiples of the words. -/
lemma AffineVacuum.smul_word_mem (c : ℂ) {l : List (ℕ × DerJ)}
    (h : (l.map fun p => p.1 + 1).sum = 3) :
    c • A.word l ∈ A.weightSpace 3 := Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, h, rfl⟩)

/-- A real linear map on `M` that is equivariant on the space of weight 3 is zero there. -/
lemma AffineVacuum.eq_zero_on_three (f : M →ₗ[ℝ] V)
    (hf : ∀ g : F4, ∀ v ∈ A.weightSpace 3, f (A.act g v) = F4.onV g (f v)) :
    ∀ v ∈ A.weightSpace 3, f v = 0 := by
  have hg : ∀ (c : ℂ) (g : F4) l, (l.map fun p : ℕ × DerJ => p.1 + 1).sum = 3 →
      f (c • A.word (l.map fun p => (p.1, rhoD g p.2))) = F4.onV g (f (c • A.word l)) :=
    fun c g l h => by rw [← hf g _ (A.smul_word_mem c h), (A.act g).map_smul, A.act_word]
  have h1 : ∀ (c : ℂ) D, f (c • A.cur (-3) D A.vac) = 0 := fun c D => by
    have h := odd_equivariant_eq_zero (c := fun D => (f (c • A.cur (-3) D A.vac) : J))
      (fun g D => congrArg Subtype.val (hg c g [(2, D)] rfl)) fun D => by
        simp only [map_neg, LinearMap.neg_apply, smul_neg, Submodule.coe_neg]
    exact Subtype.ext (congrFun h D)
  have two : ∀ (c : ℂ) (m n : ℤ), (∀ g D F, f (c • A.cur m (rhoD g D) (A.cur n (rhoD g F) A.vac)) =
      F4.onV g (f (c • A.cur m D (A.cur n F A.vac)))) → ∀ D F,
      f (c • A.cur m D (A.cur n F A.vac)) = 0 := fun c m n h D F => by
    let b : DerJ →ₗ[ℝ] DerJ →ₗ[ℝ] V := LinearMap.mk₂ ℝ
      (fun D F => f (c • A.cur m D (A.cur n F A.vac)))
      (fun D D' F => by simp only [map_add, LinearMap.add_apply, smul_add])
      (fun r D F => by
        rw [(A.cur m).map_smul, LinearMap.smul_apply, smul_comm c r, f.map_smul])
      (fun D F F' => by simp only [map_add, LinearMap.add_apply, smul_add])
      (fun r D F => by
        rw [(A.cur n).map_smul, LinearMap.smul_apply, (A.cur m D).map_smul_of_tower, smul_comm c r,
          f.map_smul])
    have hb : b = 0 := bilinear_eq_zero fun g D F => h g D F
    exact LinearMap.congr_fun (LinearMap.congr_fun hb D) F
  have h21 : ∀ (c : ℂ) D F, f (c • A.cur (-2) D (A.cur (-1) F A.vac)) = 0 := fun c =>
    two c _ _ fun g D F => hg c g [(1, D), (0, F)] rfl
  have h12 : ∀ (c : ℂ) D F, f (c • A.cur (-1) D (A.cur (-2) F A.vac)) = 0 := fun c =>
    two c _ _ fun g D F => hg c g [(0, D), (1, F)] rfl
  refine A.eq_zero_of_low f h1 h21 h12 fun c D => ?_
  have h := odd_equivariant_eq_zero
    (c := fun D => (f (c • A.cur (-1) D (A.cur (-1) D (A.cur (-1) D A.vac))) : J))
    (fun g D => congrArg Subtype.val (hg c g [(0, D), (0, D), (0, D)] rfl)) fun D => by
      simp only [map_neg, LinearMap.neg_apply, smul_neg, Submodule.coe_neg, neg_neg]
  exact Subtype.ext (congrFun h D)

/-- **Theorem 8.2**, the multiplicity of the `26`: every real linear equivariant map from the space
of weight 3 of a vacuum module of the affine algebra of `f₄` to `J₀` is zero. This holds at every
level and for every quotient of the universal vacuum module, so in particular for `L₉(f₄)`. A
complex linear map to `J₀ ⊗ ℂ` consists of two real linear maps to `J₀`. -/
theorem AffineVacuum.no_map_to (f : A.weightSpace 3 →ₗ[ℝ] V)
    (hf : ∀ (g : F4) (v : A.weightSpace 3), f ⟨A.act g v, A.act_mem g v.2⟩ = F4.onV g (f v)) :
    f = 0 := by
  obtain ⟨f', hf'⟩ := LinearMap.exists_extend (p := (A.weightSpace 3).restrictScalars ℝ) f
  have h : ∀ v : A.weightSpace 3, f' (v : M) = f v := fun v => LinearMap.congr_fun hf' v
  have h1 := A.eq_zero_on_three f' fun g v hv => by
    rw [h ⟨v, hv⟩, ← hf g ⟨v, hv⟩, ← h]
  exact LinearMap.ext fun v => by rw [← h v, h1 _ v.2]; rfl

end TripleCoincidence
