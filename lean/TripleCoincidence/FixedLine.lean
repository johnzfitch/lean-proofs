/-
"The Triple Coincidence at c = 26", Proposition 7.1 (Fixed line) and the irreducibility in
Proposition 2.2 (The 26 as F₄-module), with equation (1), `J = 26 ⊕ 1`.

`F₄` is the group `Aut(J)`, as in the paper. The paper takes the irreducibility of the traceless
part from the representation theory of `F₄`. Here it is proved with a few automorphisms: an element
of an invariant subspace is moved to a diagonal matrix, two of its entries are exchanged, the
difference `E_i - E_j` is rotated to a matrix with entries `1` off the diagonal, and the
multiplications by unit octonions give all matrices with zero diagonal.

The last clause of Proposition 7.1 is about proper subspaces of `J₀`, because `J₀` itself is an
invariant subspace of `J₀` (`invariant_V`).
-/
import AlbertPairChannels.Restriction
import AlbertPairChannels.Traceless
import Mathlib.RepresentationTheory.Irreducible

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (Oct ofR)
open Module (finrank)

/-- An `F₄`-invariant subspace of `J`. -/
def Invariant (W : Submodule ℝ J) : Prop := ∀ (g : F4), ∀ x ∈ W, g x ∈ W

/-- `J₀` is an invariant subspace. -/
theorem invariant_V : Invariant V := fun g x hx => mem_V.2 ((F4.tr_map g x).trans (mem_V.1 hx))

/-- **Proposition 7.1**, first part: an automorphism fixes every multiple of the unit. -/
theorem fixed_line (g : F4) (r : ℝ) : g (r • (1 : J)) = r • (1 : J) := by
  rw [F4.map_smul, F4.map_one]

lemma perm_diff {W : Submodule ℝ J} (hW : Invariant W) {i j : Fin 3} (h : E i - E j ∈ W)
    (hij : i ≠ j) (a b : Fin 3) : E a - E b ∈ W := by
  by_cases hab : a = b
  · rw [hab, sub_self]; exact W.zero_mem
  have h1 : ∀ a b i j : Fin 3, a ≠ b → i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ a = i ∧ σ b = j := by
    decide
  obtain ⟨σ, h2, h3⟩ := h1 a b i j hab hij
  obtain ⟨g, hg⟩ := exists_perm σ
  have h4 : ∀ c d : Fin 3, E c - E d = diag (Pi.single c 1 - Pi.single d 1) := fun c d =>
    J.ext (fun k => by simp [E]) fun k => by simp [E]
  have h5 := hW g _ h
  rw [h4, hg] at h5
  rw [h4]
  convert h5 using 2
  funext k
  have e : ∀ c d : Fin 3, (Pi.single c (1 : ℝ) : Fin 3 → ℝ) d = if d = c then 1 else 0 :=
    fun c d => Pi.single_apply c 1 d
  simp only [Pi.sub_apply, Function.comp_apply, e, ← h2, ← h3, σ.injective.eq_iff]

/-- An invariant subspace that contains an element which is not a multiple of the unit contains
`J₀`. -/
theorem V_le_of_mem {W : Submodule ℝ J} (hW : Invariant W) {x : J} (hx : x ∈ W)
    (h1 : x ∉ Submodule.span ℝ {(1 : J)}) : V ≤ W := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  have hdW : diag d ∈ W := hd ▸ hW g x hx
  -- two entries of `d` are different
  obtain ⟨i, j, hij⟩ : ∃ i j, d i ≠ d j := by
    by_contra hc
    push Not at hc
    refine h1 (Submodule.mem_span_singleton.2 ⟨d 0, ?_⟩)
    have h2 : diag d = d 0 • (1 : J) := by
      rw [← diag_one, diag_smul]; congr 1; funext k; simpa using hc k 0
    apply F4.injective g
    rw [hd, h2, F4.map_smul, F4.map_one]
  have hne : i ≠ j := fun h => hij (by rw [h])
  -- `E_i - E_j` lies in `W`
  have h3 : E i - E j ∈ W := by
    obtain ⟨g', hg'⟩ := exists_perm (Equiv.swap i j)
    have h4 : diag d - diag (d ∘ Equiv.swap i j) = (d i - d j) • (E i - E j) := by
      refine J.ext (fun k => ?_) fun k => by simp
      rw [J.dg_sub, dg_diag, dg_diag, J.dg_smul, J.dg_sub, dg_E, dg_E, Function.comp_apply]
      by_cases hk : k = i
      · subst hk; rw [Equiv.swap_apply_left]; simp [hne]
      · by_cases hk' : k = j
        · subst hk'; rw [Equiv.swap_apply_right]; simp [hk]
        · rw [Equiv.swap_apply_of_ne_of_ne hk hk']; simp [hk, hk']
    have h5 : (d i - d j) • (E i - E j) ∈ W := by
      rw [← h4]; exact W.sub_mem hdW (hg' d ▸ hW g' _ hdW)
    exact (W.smul_mem_iff (sub_ne_zero.2 hij)).1 h5
  have hE := perm_diff hW h3 hne
  -- the matrix with the entries `1` at `(1,2)` and `(2,1)`
  have h6 : cell 2 1 ∈ W := by
    have h7 : rot (Real.pi / 4) (E 0 - E 1) = cell 2 1 := by
      have hc : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
        rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
      have hs : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hcs : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by rw [hs, ← sq, hc]
      refine J.ext (fun k => ?_) fun k => ?_
      · fin_cases k
        · change (rot _ _).dg 0 = _
          rw [dg_rot_zero, hs, hc]; simp [dg_E]
        · change (rot _ _).dg 1 = _
          rw [dg_rot_one, hs, hc]; simp [dg_E]
        · change (rot _ _).dg 2 = _
          rw [dg_rot_two]; simp [dg_E]
      · fin_cases k
        · change (rot _ _).en 0 = _
          rw [en_rot_zero]; simp [en_cell]
        · change (rot _ _).en 1 = _
          rw [en_rot_one]; simp [en_cell]
        · change (rot _ _).en 2 = _
          rw [en_rot_two, hcs]; simp [dg_E, ofR_eq_smul]
          norm_num
    rw [← h7]
    exact hW _ _ (hE 0 1)
  have h8 : ∀ k a, cell k a ∈ W := by
    have h9 : ∀ k, cell k 1 ∈ W := fun k => by
      have : cyc (2 - k) (cell 2 1) = cell k 1 := by
        refine J.ext (fun i => by simp) fun i => ?_
        rw [en_cyc, en_cell, en_cell]
        have : i + (2 - k) = 2 ↔ i = k := by revert i k; decide
        simp only [this]
      rw [← this]; exact hW _ _ h6
    intro k a
    obtain ⟨r, u, hu, rfl⟩ := exists_unit a
    obtain ⟨f, A, hf, hA⟩ := exists_left k u hu
    have h10 := hW f _ (h9 k)
    rw [hf.map_cell, hA, RotationSeparation.mul_one_oct] at h10
    rw [cell_smul]
    exact W.smul_mem r h10
  intro y hy
  rw [eq_sum_cell y]
  refine W.add_mem ?_ (W.sum_mem fun k _ => h8 k _)
  have h11 : ∑ i, y.dg i • E i = y.dg 0 • (E 0 - E 2) + y.dg 1 • (E 1 - E 2) := by
    have h12 := mem_V.1 hy
    rw [tr_eq] at h12
    rw [Fin.sum_univ_three, show y.dg 2 = -y.dg 0 - y.dg 1 by linarith]
    module
  rw [h11]
  exact W.add_mem (W.smul_mem _ (hE 0 2)) (W.smul_mem _ (hE 1 2))

lemma one_not_mem_V : (1 : J) ∉ V := fun h => by
  have := mem_V.1 h; rw [tr_one] at this; norm_num at this

lemma span_one_invariant : Invariant (Submodule.span ℝ {(1 : J)}) := fun g x hx => by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [fixed_line]; exact hx

lemma one_ne_zero' : (1 : J) ≠ 0 := fun h => one_not_mem_V (by rw [h]; exact V.zero_mem)

/-- **Proposition 7.1**, last clause, and **Proposition 2.2**, the irreducibility: an `F₄`-invariant
subspace of `J₀` is `0` or `J₀`. -/
theorem invariant_le_V {W : Submodule ℝ J} (hW : Invariant W) (h : W ≤ V) : W = ⊥ ∨ W = V := by
  by_cases h1 : W = ⊥
  · exact Or.inl h1
  · obtain ⟨x, hx, h0⟩ := W.ne_bot_iff.1 h1
    refine Or.inr (le_antisymm h (V_le_of_mem hW hx fun hs => ?_))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hs
    have h2 := mem_V.1 (h hx)
    rw [map_smul, tr_one, smul_eq_mul] at h2
    have : r = 0 := by linarith
    exact h0 (by rw [this, zero_smul])

/-- The invariant subspaces of `J` are `0`, `ℝ 1`, `J₀` and `J`. This is equation (1), `J = 26 ⊕ 1`,
in the form that the two summands are irreducible and not isomorphic. -/
theorem invariant_iff {W : Submodule ℝ J} :
    Invariant W ↔ W = ⊥ ∨ W = Submodule.span ℝ {(1 : J)} ∨ W = V ∨ W = ⊤ := by
  constructor
  · intro hW
    by_cases h1 : W ≤ Submodule.span ℝ {(1 : J)}
    · by_cases h2 : W = ⊥
      · exact Or.inl h2
      · obtain ⟨x, hx, h0⟩ := W.ne_bot_iff.1 h2
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (h1 hx)
        refine Or.inr (Or.inl (le_antisymm h1 ?_))
        rw [Submodule.span_singleton_le_iff_mem]
        exact (W.smul_mem_iff fun h => h0 (by rw [h, zero_smul])).1 hx
    · obtain ⟨x, hx, h2⟩ := IsConcreteLE.not_le_iff_exists.1 h1
      have h3 := V_le_of_mem hW hx h2
      by_cases h4 : W ≤ V
      · exact Or.inr (Or.inr (Or.inl (le_antisymm h4 h3)))
      · obtain ⟨y, hy, h5⟩ := IsConcreteLE.not_le_iff_exists.1 h4
        have h6 : (tr y / 3) • (1 : J) ∈ W := by
          have h7 : (tr y / 3) • (1 : J) = y - (pi0 y : J) := by rw [coe_pi0]; abel
          rw [h7]; exact W.sub_mem hy (h3 (pi0 y).2)
        have h7 : (1 : J) ∈ W := (W.smul_mem_iff fun h => h5 (mem_V.2 (by linarith))).1 h6
        refine Or.inr (Or.inr (Or.inr (eq_top_iff.2 fun z _ => ?_)))
        have h8 : z = (pi0 z : J) + (tr z / 3) • (1 : J) := by rw [coe_pi0]; abel
        rw [h8]
        exact W.add_mem (h3 (pi0 z).2) (W.smul_mem _ h7)
  · rintro (rfl | rfl | rfl | rfl)
    · intro g x hx
      rw [Submodule.mem_bot] at hx ⊢; rw [hx, F4.map_zero]
    · exact span_one_invariant
    · exact invariant_V
    · exact fun _ _ _ => Submodule.mem_top

/-- **Proposition 7.1**: `ℝ 1` is the unique `F₄`-invariant line of `J`. -/
theorem unique_invariant_line : ∃! W : Submodule ℝ J, finrank ℝ W = 1 ∧ Invariant W := by
  refine ⟨Submodule.span ℝ {(1 : J)}, ⟨finrank_span_singleton one_ne_zero', span_one_invariant⟩, ?_⟩
  rintro W ⟨h1, h2⟩
  rcases invariant_iff.1 h2 with rfl | h | rfl | rfl
  · rw [finrank_bot] at h1; omega
  · exact h
  · have h := LinearMap.finrank_range_add_finrank_ker tr
    have h3 : finrank ℝ (LinearMap.ker tr) = 1 := h1
    have h4 : finrank ℝ (LinearMap.range tr) ≤ finrank ℝ ℝ := Submodule.finrank_le _
    rw [h3, finrank_J] at h
    rw [Module.finrank_self] at h4
    omega
  · rw [finrank_top, finrank_J] at h1; omega

/-- **Proposition 7.1**: the elements of `J` that every automorphism fixes are the multiples of
the unit. In particular no element of `J₀` except `0` is fixed. -/
theorem fixed_iff {x : J} : (∀ g : F4, g x = x) ↔ x ∈ Submodule.span ℝ {(1 : J)} := by
  constructor
  · intro h
    by_contra h1
    have h2 : Invariant (Submodule.span ℝ {x}) := fun g y hy => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [F4.map_smul, h]; exact hy
    have hx : x ≠ 0 := fun h0 => h1 (by rw [h0]; exact Submodule.zero_mem _)
    obtain ⟨W, -, hu⟩ := unique_invariant_line
    have h3 := hu _ ⟨finrank_span_singleton hx, h2⟩
    have h4 := hu _ ⟨finrank_span_singleton one_ne_zero', span_one_invariant⟩
    exact h1 (by rw [h4, ← h3]; exact Submodule.mem_span_singleton_self x)
  · intro h g
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact fixed_line g r

theorem fixed_V {x : V} (h : ∀ g : F4, F4.onV g x = x) : x = 0 := by
  have h1 := fixed_iff.1 fun g => congrArg Subtype.val (h g)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := tr_coe x
  rw [← hr, map_smul, tr_one, smul_eq_mul] at h2
  have h3 : r = 0 := by linarith
  exact Subtype.ext (by rw [← hr, h3, zero_smul]; rfl)

/-! ### The representation -/

/-- The representation of `F₄` on `J₀`. -/
noncomputable def repV : Representation ℝ F4 V where
  toFun g := (F4.onV g).toLinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma repV_apply (g : F4) (x : V) : repV g x = F4.onV g x := rfl

instance : Nontrivial V := by
  refine ⟨⟨E 0 - E 1, by rw [mem_V, map_sub, tr_E, tr_E, sub_self]⟩, 0, fun h => ?_⟩
  have := congrArg (fun x : V => (x : J).dg 0) h
  simp [dg_E] at this

/-- An invariant subspace of `V` is `0` or everything. -/
theorem invariant_subspace {W : Submodule ℝ V} (hW : ∀ (g : F4), ∀ x ∈ W, F4.onV g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have h1 : Invariant (W.map V.subtype) := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨F4.onV g x, hW g x hx, rfl⟩
  have h2 : W.map V.subtype ≤ V := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  rcases invariant_le_V h1 h2 with h | h
  · exact Or.inl (Submodule.map_injective_of_injective V.injective_subtype
      (h.trans (Submodule.map_bot _).symm))
  · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
    have h3 : (x : J) ∈ W.map V.subtype := by rw [h]; exact x.2
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [← Subtype.ext hyx]

/-- **Proposition 2.2**, the irreducibility: the representation of `F₄` on `J₀` is irreducible. -/
theorem repV_irreducible : repV.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have h1 : (⊥ : Submodule ℝ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h1
  · rcases invariant_subspace (W := W.toSubmodule) fun g x hx => W.apply_mem_toSubmodule g hx
      with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

end TripleCoincidence
