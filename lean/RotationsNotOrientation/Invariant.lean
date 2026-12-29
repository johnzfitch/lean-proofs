/-
"Rotation Maps and Copying", Theorem 3.1: the trilinear forms on `V = V_1 ⊕ ... ⊕ V_m` that are
invariant under independent rotations of the 3-chunks are the sums `∑_c λ_c det_c`, and under
independent elements of `G₂` on 7-chunks they are the sums `∑_c λ_c φ_c`.

The paper argues with the decomposition of `ℝ³ ⊗ ℝ³` and `ℝ⁷ ⊗ ℝ⁷` and Schur's lemma. The proof
here is elementary. Two signed permutations of the coordinates are used on each chunk. They leave
no linear functional invariant, which removes every term in which some chunk occurs in exactly one
slot. On a single chunk they relate the coefficients `T(e_i, e_j, e_k)` to each other, and a finite
check shows that each coefficient is `±` one of them or is its own negative.
-/
import RotationsNotOrientation.Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace RotationsNotOrientation

open Matrix

/-! ### Alternating, symmetric and mixed forms -/

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `T` vanishes whenever two of its arguments are equal. -/
def Tri.IsAlt (T : Tri V) : Prop := ∀ x y, T x x y = 0 ∧ T x y y = 0 ∧ T x y x = 0

/-- `T` does not change when its arguments are permuted. -/
def Tri.IsSymm (T : Tri V) : Prop := ∀ x y z, T x y z = T y x z ∧ T x y z = T x z y

/-- `T` has mixed symmetry: its symmetric part and its alternating part both vanish. These are the
forms that belong to the mixed Schur functor. -/
def Tri.IsMixed (T : Tri V) : Prop := ∀ x y z,
  T x y z + T y z x + T z x y + T y x z + T x z y + T z y x = 0 ∧
    T x y z + T y z x + T z x y - T y x z - T x z y - T z y x = 0

lemma Tri.IsAlt.swap₁₂ {T : Tri V} (h : T.IsAlt) (x y z : V) : T y x z = -T x y z := by
  have := (h (x + y) z).1
  simp only [map_add, LinearMap.add_apply, (h x z).1, (h y z).1] at this
  linarith

lemma Tri.IsAlt.swap₂₃ {T : Tri V} (h : T.IsAlt) (x y z : V) : T x z y = -T x y z := by
  have := (h x (y + z)).2.1
  simp only [map_add, LinearMap.add_apply, (h x y).2.1, (h x z).2.1] at this
  linarith

/-- An alternating form that is symmetric is zero. -/
lemma Tri.IsAlt.eq_zero_of_isSymm {T : Tri V} (h : T.IsAlt) (h' : T.IsSymm) : T = 0 := by
  ext x y z
  have h1 := h.swap₁₂ x y z
  have h2 := (h' x y z).1
  simp only [LinearMap.zero_apply]
  linarith

/-- An alternating form of mixed symmetry is zero. -/
lemma Tri.IsAlt.eq_zero_of_isMixed {T : Tri V} (h : T.IsAlt) (h' : T.IsMixed) : T = 0 := by
  ext x y z
  have h1 := (h' x y z).2
  have e1 : T y x z = -T x y z := h.swap₁₂ x y z
  have e2 : T x z y = -T x y z := h.swap₂₃ x y z
  have e3 : T y z x = T x y z := by rw [h.swap₂₃, h.swap₁₂]; ring
  have e4 : T z x y = T x y z := by rw [h.swap₁₂, h.swap₂₃]; ring
  have e5 : T z y x = -T x y z := by rw [h.swap₁₂, e3]
  simp only [LinearMap.zero_apply]
  linarith

end

/-! ### Reduction to one chunk -/

lemma act_single {m n : ℕ} (g : Fin m → Matrix (Fin n) (Fin n) ℝ) (a : Fin m) (u : Fin n → ℝ) :
    act g (single a u) = single a (g a *ᵥ u) := by
  ext b
  by_cases h : b = a
  · subst h; simp [single_same]
  · simp [single_ne h]

/-- Expansion of a trilinear form over the chunks. -/
lemma tri_eq_sum {m n : ℕ} (T : Tri (Chunked m n)) (x y z : Chunked m n) :
    T x y z = ∑ a, ∑ b, ∑ c, T (single a (x a)) (single b (y b)) (single c (z c)) := by
  have h1 : T x y z = ∑ a, T (single a (x a)) y z := by
    conv_lhs => rw [← sum_single x]
    simp only [map_sum, LinearMap.sum_apply]
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : T (single a (x a)) y z = ∑ b, T (single a (x a)) (single b (y b)) z := by
    conv_lhs => rw [← sum_single y]
    simp only [map_sum, LinearMap.sum_apply]
  rw [h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => rw [← sum_single z]
  simp only [map_sum]

/-- If the matrices in `G` have no common invariant linear functional, and their only common
invariant trilinear forms are the multiples of `T₀`, then the forms on `m` chunks that are
invariant under independent elements of `G` are the sums `∑_c λ_c T₀`. -/
lemma invariant_of_chunk {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℝ)} (h1 : 1 ∈ G)
    {T₀ : Tri (Fin n → ℝ)} (hT₀ : ∀ g ∈ G, ∀ x y z, T₀ (g *ᵥ x) (g *ᵥ y) (g *ᵥ z) = T₀ x y z)
    (hlin : ∀ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ g ∈ G, ∀ x, f (g *ᵥ x) = f x) → f = 0)
    (htri : ∀ T : Tri (Fin n → ℝ), (∀ g ∈ G, ∀ x y z, T (g *ᵥ x) (g *ᵥ y) (g *ᵥ z) = T x y z) →
      ∃ r : ℝ, ∀ x y z, T x y z = r * T₀ x y z)
    {m : ℕ} (T : Tri (Chunked m n)) :
    (∀ g : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ c, g c ∈ G) → ∀ x y z,
        T (act g x) (act g y) (act g z) = T x y z) ↔
      ∃ lam : Fin m → ℝ, ∀ x y z, T x y z = ∑ c, lam c * T₀ (x c) (y c) (z c) := by
  classical
  constructor
  · intro h
    -- the element that acts by `g` on the chunk `a` and trivially elsewhere
    have hup : ∀ (a : Fin m) (g : Matrix (Fin n) (Fin n) ℝ), g ∈ G →
        ∀ c, Function.update (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) a g c ∈ G := by
      intro a g hg c
      by_cases hc : c = a
      · subst hc; simpa
      · simpa [Function.update_of_ne hc]
    have hs : ∀ (a : Fin m) (g : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ),
        act (Function.update (fun _ => 1) a g) (single a u) = single a (g *ᵥ u) := by
      intro a g u; rw [act_single]; simp
    have hs' : ∀ (a b : Fin m), b ≠ a → ∀ (g : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ),
        act (Function.update (fun _ => 1) a g) (single b u) = single b u := by
      intro a b hb g u; rw [act_single]; simp [Function.update_of_ne hb]
    -- a chunk that occurs in exactly one slot contributes nothing
    have z1 : ∀ a b c : Fin m, b ≠ a → c ≠ a → ∀ u v w,
        T (single a u) (single b v) (single c w) = 0 := by
      intro a b c hb hc u v w
      have := hlin ((T.flip (single b v)).flip (single c w) ∘ₗ singleL n a) fun g hg x => by
        have := h _ (hup a g hg) (single a x) (single b v) (single c w)
        rw [hs, hs' a b hb, hs' a c hc] at this
        simpa using this
      simpa using LinearMap.congr_fun this u
    have z2 : ∀ a b c : Fin m, a ≠ b → c ≠ b → ∀ u v w,
        T (single a u) (single b v) (single c w) = 0 := by
      intro a b c ha hc u v w
      have := hlin ((T (single a u)).flip (single c w) ∘ₗ singleL n b) fun g hg x => by
        have := h _ (hup b g hg) (single a u) (single b x) (single c w)
        rw [hs, hs' b a ha, hs' b c hc] at this
        simpa using this
      simpa using LinearMap.congr_fun this v
    have z3 : ∀ a b c : Fin m, a ≠ c → b ≠ c → ∀ u v w,
        T (single a u) (single b v) (single c w) = 0 := by
      intro a b c ha hb u v w
      have := hlin (T (single a u) (single b v) ∘ₗ singleL n c) fun g hg x => by
        have := h _ (hup c g hg) (single a u) (single b v) (single c x)
        rw [hs, hs' c a ha, hs' c b hb] at this
        simpa using this
      simpa using LinearMap.congr_fun this w
    have z : ∀ a b c : Fin m, ¬ (b = a ∧ c = a) → ∀ u v w,
        T (single a u) (single b v) (single c w) = 0 := by
      intro a b c hne
      by_cases hb : b = a
      · subst hb
        have hc : c ≠ b := fun hc => hne ⟨rfl, hc⟩
        exact z3 b b c hc.symm hc.symm
      · by_cases hc : c = a
        · subst hc; exact z2 c b c (Ne.symm hb) (Ne.symm hb)
        · exact z1 a b c hb hc
    -- on one chunk the form is a multiple of `T₀`
    have hd : ∀ a : Fin m, ∃ r : ℝ, ∀ u v w,
        T (single a u) (single a v) (single a w) = r * T₀ u v w := by
      intro a
      obtain ⟨r, hr⟩ := htri (Tri.of (fun u v w => T (single a u) (single a v) (single a w))
        (by intros; simp only [← singleL_apply, map_add, LinearMap.add_apply])
        (by intros; simp only [← singleL_apply, map_smul, LinearMap.smul_apply, smul_eq_mul])
        (by intros; simp only [← singleL_apply, map_add, LinearMap.add_apply])
        (by intros; simp only [← singleL_apply, map_smul, LinearMap.smul_apply, smul_eq_mul])
        (by intros; simp only [← singleL_apply, map_add])
        (by intros; simp only [← singleL_apply, map_smul, smul_eq_mul])) fun g hg x y z => by
          have := h _ (hup a g hg) (single a x) (single a y) (single a z)
          rw [hs, hs, hs] at this
          exact this
      exact ⟨r, hr⟩
    choose lam hlam using hd
    refine ⟨lam, fun x y z' => ?_⟩
    rw [tri_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a, hlam]
    · intro c _ hc; exact z a a c (fun h => hc h.2) _ _ _
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => z a b c (fun h => hb h.1) _ _ _
    · simp
  · rintro ⟨lam, h⟩ g hg x y z
    rw [h, h]
    exact Finset.sum_congr rfl fun c _ => by simp only [act_apply, hT₀ _ (hg c)]

/-! ### Signed permutations on one chunk -/

/-- The matrix with `e_i ↦ s_i e_{π(i)}`, where `g i = (π(i), s_i)`. -/
def signed {n : ℕ} (g : Fin n → Fin n × ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if r = (g c).1 then ((g c).2 : ℝ) else 0

lemma signed_mulVec {n : ℕ} (g : Fin n → Fin n × ℤ) (i : Fin n) :
    signed g *ᵥ Pi.single i 1 = ((g i).2 : ℝ) • Pi.single (g i).1 1 := by
  ext r
  simp [signed, Pi.single_apply]

/-- A triple of indices with a sign, moved by a signed permutation. -/
def move {n : ℕ} (g : Fin n → Fin n × ℤ) (p : (Fin n × Fin n × Fin n) × ℤ) :
    (Fin n × Fin n × Fin n) × ℤ :=
  (((g p.1.1).1, (g p.1.2.1).1, (g p.1.2.2).1),
    p.2 * ((g p.1.1).2 * (g p.1.2.1).2 * (g p.1.2.2).2))

/-- A triple moved by a word in two signed permutations. -/
def walk {n : ℕ} (g h : Fin n → Fin n × ℤ) (w : List Bool) (p : (Fin n × Fin n × Fin n) × ℤ) :
    (Fin n × Fin n × Fin n) × ℤ :=
  w.foldl (fun p b => move (bif b then h else g) p) p

/-- Suppose that for every triple some word leads to a triple in the list `P`, or back to the triple
with the opposite sign. Then a trilinear form that is invariant under the two signed permutations
and vanishes at the triples in `P` is zero. -/
lemma eq_zero_of_walk {n : ℕ} (g h : Fin n → Fin n × ℤ) (W : List (List Bool))
    (P : List (Fin n × Fin n × Fin n))
    (hW : ∀ p : Fin n × Fin n × Fin n, ∃ w ∈ W,
      (walk g h w (p, 1)).1 ∈ P ∨ walk g h w (p, 1) = (p, -1))
    (T : Tri (Fin n → ℝ))
    (hg : ∀ x y z, T (signed g *ᵥ x) (signed g *ᵥ y) (signed g *ᵥ z) = T x y z)
    (hh : ∀ x y z, T (signed h *ᵥ x) (signed h *ᵥ y) (signed h *ᵥ z) = T x y z)
    (h0 : ∀ p ∈ P, T (Pi.single p.1 1) (Pi.single p.2.1 1) (Pi.single p.2.2 1) = 0) : T = 0 := by
  set t : Fin n × Fin n × Fin n → ℝ := fun p =>
    T (Pi.single p.1 1) (Pi.single p.2.1 1) (Pi.single p.2.2 1) with ht
  have hmove : ∀ g : Fin n → Fin n × ℤ,
      (∀ x y z, T (signed g *ᵥ x) (signed g *ᵥ y) (signed g *ᵥ z) = T x y z) →
      ∀ p : (Fin n × Fin n × Fin n) × ℤ, ((move g p).2 : ℝ) * t (move g p).1 = p.2 * t p.1 := by
    intro g hg p
    have := hg (Pi.single p.1.1 1) (Pi.single p.1.2.1 1) (Pi.single p.1.2.2 1)
    simp only [signed_mulVec, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    simp only [ht, move, ← this]
    push_cast
    ring
  have hwalk : ∀ w p, ((walk g h w p).2 : ℝ) * t (walk g h w p).1 = p.2 * t p.1 := by
    intro w
    induction w with
    | nil => intro p; rfl
    | cons b w ih =>
      intro p
      refine (ih _).trans ?_
      cases b
      · exact hmove g hg p
      · exact hmove h hh p
  have ht0 : ∀ p, t p = 0 := by
    intro p
    obtain ⟨w, -, hw | hw⟩ := hW p
    · have := hwalk w (p, 1)
      rw [show t (walk g h w (p, 1)).1 = 0 from h0 _ hw] at this
      simpa using this.symm
    · have := hwalk w (p, 1)
      rw [hw] at this
      simp only [Int.cast_neg, Int.cast_one, one_mul, neg_mul] at this
      linarith
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring (LinearMap.pi_ext' fun j =>
    LinearMap.ext_ring (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_))
  exact ht0 (i, j, k)

/-! ### Rotations of `ℝ³` -/

/-- The cyclic permutation `e₀ → e₁ → e₂ → e₀`. -/
def cyc3 : Fin 3 → Fin 3 × ℤ := ![(1, 1), (2, 1), (0, 1)]
/-- The quarter turn `e₀ → e₁ → -e₀`. -/
def quarter3 : Fin 3 → Fin 3 × ℤ := ![(1, 1), (0, -1), (2, 1)]

lemma cyc3_mem : signed cyc3 ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [signed, cyc3, mul_apply, Fin.sum_univ_three]
  · simp [signed, cyc3, det_fin_three]

lemma quarter3_mem : signed quarter3 ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [signed, quarter3, mul_apply, Fin.sum_univ_three]
  · simp [signed, quarter3, det_fin_three]

/-- **Theorem 3.1** for `SO(3)`: the trilinear forms on `V = V_1 ⊕ ... ⊕ V_m`, `V_c = ℝ³`, that are
invariant under `SO(3)^m` acting chunkwise are exactly the forms `∑_c λ_c det_c`. -/
theorem invariant_so3 {m : ℕ} (T : Tri (Chunked m 3)) :
    (∀ g : Fin m → specialOrthogonalGroup (Fin 3) ℝ, ∀ x y z,
        T (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) x)
          (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) y)
          (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) z) = T x y z) ↔
      ∃ lam : Fin m → ℝ, ∀ x y z, T x y z = ∑ c, lam c * det3 (x c) (y c) (z c) := by
  have key := invariant_of_chunk (G := {g | g ∈ specialOrthogonalGroup (Fin 3) ℝ})
    (show (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ specialOrthogonalGroup (Fin 3) ℝ from one_mem _)
    (T₀ := det3T)
    (fun g hg x y z => by
      rw [det3T_apply, det3_mulVec, ((mem_specialOrthogonalGroup_iff).1 hg).2, one_mul]; rfl)
    (fun f hf => by
      have h1 := fun i => hf _ cyc3_mem (Pi.single i 1)
      have h2 := fun i => hf _ quarter3_mem (Pi.single i 1)
      simp only [signed_mulVec, map_smul, smul_eq_mul] at h1 h2
      have a0 := h1 0; have a1 := h1 1; have b0 := h2 0; have b1 := h2 1
      simp [cyc3, quarter3] at a0 a1 b0 b1
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      fin_cases i <;> simp <;> linarith)
    (fun T hT => by
      refine ⟨T (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1), ?_⟩
      have := eq_zero_of_walk cyc3 quarter3
        [[true, true], [false, false, true, true, false], [false], [true], [false, true],
          [false, false], [true, false]] [(0, 1, 2)] (by decide +kernel)
        (T - T (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) • det3T)
        (fun x y z => by
          simp [hT _ cyc3_mem, det3_mulVec, ((mem_specialOrthogonalGroup_iff).1 cyc3_mem).2])
        (fun x y z => by
          simp [hT _ quarter3_mem, det3_mulVec,
            ((mem_specialOrthogonalGroup_iff).1 quarter3_mem).2])
        (by simp [det3_eq])
      intro x y z
      have h := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun this x) y) z
      simpa [sub_eq_zero] using h)
    T
  simp only [det3T_apply] at key
  rw [← key]
  exact ⟨fun h g hg => h fun c => ⟨g c, hg c⟩, fun h g => h _ fun c => (g c).2⟩

/-! ### The group `G₂` on `ℝ⁷` -/

/-- The cyclic shift `e_i ↦ e_{i+1}` of `ℝ⁷`. -/
def cyc7 : Fin 7 → Fin 7 × ℤ := fun i => (i + 1, 1)
/-- The quarter turn `e₁ → e₃ → -e₁`, `e₂ → -e₆ → -e₂` of two of the three planes. -/
def quarter7 : Fin 7 → Fin 7 × ℤ :=
  ![(0, 1), (3, 1), (6, -1), (1, -1), (4, 1), (5, 1), (2, 1)]

/-- Words that move every triple of indices to one of `(r, r+1, r+3)`, or back to itself with the
opposite sign (`false` is `cyc7`, `true` is `quarter7`). -/
def words7 : List (List Bool) :=
  [[true, true], [false, false, false, false, false, true, true, false, false],
    [false, false, false, true, true, false, false, false, false],
    [true, false, false, true, false, true], [true, false, true, false, false, true], [true],
    [true, false, false, true], [false, false, false, false, true, false, true], [false, true],
    [true, false, true], [false, false, false, true], [false, true, false, true],
    [false, true, false, false, true]]

/-- The triples `(r, r+1, r+3)`. -/
def lines7 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]

lemma words7_spec : ∀ p : Fin 7 × Fin 7 × Fin 7, ∃ w ∈ words7,
    (walk cyc7 quarter7 w (p, 1)).1 ∈ lines7 ∨ walk cyc7 quarter7 w (p, 1) = (p, -1) := by
  decide +kernel

lemma cyc7_phi (x y z : Fin 7 → ℝ) :
    phi (signed cyc7 *ᵥ x) (signed cyc7 *ᵥ y) (signed cyc7 *ᵥ z) = phi x y z := by
  have h : ∀ x : Fin 7 → ℝ, signed cyc7 *ᵥ x = ![x 6, x 0, x 1, x 2, x 3, x 4, x 5] := by
    intro x; ext i
    fin_cases i <;> simp [signed, cyc7, mulVec, dotProduct, Fin.sum_univ_seven]
  simp only [h, phi_eq]
  simp
  ring

lemma quarter7_phi (x y z : Fin 7 → ℝ) :
    phi (signed quarter7 *ᵥ x) (signed quarter7 *ᵥ y) (signed quarter7 *ᵥ z) = phi x y z := by
  have h : ∀ x : Fin 7 → ℝ, signed quarter7 *ᵥ x = ![x 0, -x 3, x 6, x 1, x 4, x 5, -x 2] := by
    intro x; ext i
    fin_cases i <;> simp [signed, quarter7, mulVec, dotProduct, Fin.sum_univ_seven]
  simp only [h, phi_eq]
  simp
  ring

/-- **Theorem 3.1** for `G₂`: the trilinear forms on `V = V_1 ⊕ ... ⊕ V_m`, `V_c = ℝ⁷`, that are
invariant under `G₂^m` acting chunkwise are exactly the forms `∑_c λ_c φ_c`. -/
theorem invariant_g2 {m : ℕ} (T : Tri (Chunked m 7)) :
    (∀ g : Fin m → G2, ∀ x y z,
        T (act (fun c => (g c).1.1) x) (act (fun c => (g c).1.1) y)
          (act (fun c => (g c).1.1) z) = T x y z) ↔
      ∃ lam : Fin m → ℝ, ∀ x y z, T x y z = ∑ c, lam c * phi (x c) (y c) (z c) := by
  obtain ⟨S, hS, hS'⟩ := exists_G2 cyc7_phi
  obtain ⟨Q, hQ, hQ'⟩ := exists_G2 quarter7_phi
  have mS : signed cyc7 ∈ {M : Matrix (Fin 7) (Fin 7) ℝ | ∃ g ∈ G2, g.1 = M} := ⟨S, hS, hS'⟩
  have mQ : signed quarter7 ∈ {M : Matrix (Fin 7) (Fin 7) ℝ | ∃ g ∈ G2, g.1 = M} := ⟨Q, hQ, hQ'⟩
  have key := invariant_of_chunk (G := {M | ∃ g ∈ G2, g.1 = M}) ⟨1, one_mem _, rfl⟩ (T₀ := phiT)
    (fun M hM x y z => by
      obtain ⟨g, hg, rfl⟩ := hM
      exact hg x y z)
    (fun f hf => by
      have h1 := fun i => hf _ mS (Pi.single i 1)
      have h2 := fun i => hf _ mQ (Pi.single i 1)
      simp only [signed_mulVec, map_smul, smul_eq_mul] at h1 h2
      have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3; have a4 := h1 4
      have a5 := h1 5; have b1 := h2 1; have b3 := h2 3
      simp [cyc7, quarter7] at a0 a1 a2 a3 a4 a5 b1 b3
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      fin_cases i <;> simp <;> linarith)
    (fun T hT => by
      refine ⟨T (Pi.single 0 1) (Pi.single 1 1) (Pi.single 3 1), ?_⟩
      have hr : ∀ r : Fin 7, T (Pi.single (r + 1) 1) (Pi.single (r + 1 + 1) 1)
          (Pi.single (r + 3 + 1) 1) = T (Pi.single r 1) (Pi.single (r + 1) 1)
            (Pi.single (r + 3) 1) := fun r => by
        have := hT _ mS (Pi.single r 1) (Pi.single (r + 1) 1) (Pi.single (r + 3) 1)
        simpa only [signed_mulVec, cyc7, Int.cast_one, one_smul] using this
      have r0 := hr 0; have r1 := hr 1; have r2 := hr 2; have r3 := hr 3; have r4 := hr 4
      have r5 := hr 5
      simp only [Fin.isValue, Fin.reduceAdd] at r0 r1 r2 r3 r4 r5
      have := eq_zero_of_walk cyc7 quarter7 words7 lines7 words7_spec
        (T - T (Pi.single 0 1) (Pi.single 1 1) (Pi.single 3 1) • phiT)
        (fun x y z => by simp [hT _ mS, cyc7_phi])
        (fun x y z => by simp [hT _ mQ, quarter7_phi])
        (by
          intro p hp
          simp only [lines7, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [phi_eq] <;> linarith)
      intro x y z
      have h := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun this x) y) z
      simpa [sub_eq_zero] using h)
    T
  simp only [phiT_apply] at key
  rw [← key]
  constructor
  · intro h g hg
    choose g' hg' h' using hg
    have := h fun c => ⟨g' c, hg' c⟩
    simpa only [h'] using this
  · exact fun h g => h _ fun c => ⟨_, (g c).2, rfl⟩

/-! ### The coefficients are determined by the form -/

/-- The coefficients `λ_c` of `∑_c λ_c det_c` are determined by the form. So the invariant forms of
Theorem 3.1 are a space of dimension `m`, the multiplicity that the paper reports after the
theorem. -/
theorem coeff_det3_unique {m : ℕ} {lam mu : Fin m → ℝ}
    (h : ∀ x y z : Chunked m 3, ∑ c, lam c * det3 (x c) (y c) (z c) =
      ∑ c, mu c * det3 (x c) (y c) (z c)) : lam = mu := by
  have key : ∀ (r : Fin m → ℝ) (a : Fin m), ∑ c, r c * det3 ((single a (Pi.single 0 1) :
      Chunked m 3) c) ((single a (Pi.single 1 1) : Chunked m 3) c)
        ((single a (Pi.single 2 1) : Chunked m 3) c) = r a := fun r a => by
    rw [Finset.sum_eq_single a]
    · simp [single_same, det3_eq]
    · intro b _ hb; simp [single_ne hb, det3_eq]
    · simp
  funext a
  rw [← key lam a, h, key]

/-- The coefficients `λ_c` of `∑_c λ_c φ_c` are determined by the form. -/
theorem coeff_phi_unique {m : ℕ} {lam mu : Fin m → ℝ}
    (h : ∀ x y z : Chunked m 7, ∑ c, lam c * phi (x c) (y c) (z c) =
      ∑ c, mu c * phi (x c) (y c) (z c)) : lam = mu := by
  have key : ∀ (r : Fin m → ℝ) (a : Fin m), ∑ c, r c * phi ((single a (Pi.single 0 1) :
      Chunked m 7) c) ((single a (Pi.single 1 1) : Chunked m 7) c)
        ((single a (Pi.single 3 1) : Chunked m 7) c) = r a := fun r a => by
    rw [Finset.sum_eq_single a]
    · simp [single_same, phi_eq]
    · intro b _ hb; simp [single_ne hb, phi_eq]
    · simp
  funext a
  rw [← key lam a, h, key]

/-! ### Every invariant is alternating -/

lemma isAlt_of_sum_det3 {m : ℕ} {T : Tri (Chunked m 3)} {lam : Fin m → ℝ}
    (h : ∀ x y z, T x y z = ∑ c, lam c * det3 (x c) (y c) (z c)) : T.IsAlt := fun x y => by
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> refine Finset.sum_eq_zero fun c _ => ?_
  · rw [(det3_alternating _ _).1, mul_zero]
  · rw [(det3_alternating _ _).2.1, mul_zero]
  · rw [(det3_alternating _ _).2.2, mul_zero]

lemma isAlt_of_sum_phi {m : ℕ} {T : Tri (Chunked m 7)} {lam : Fin m → ℝ}
    (h : ∀ x y z, T x y z = ∑ c, lam c * phi (x c) (y c) (z c)) : T.IsAlt := fun x y => by
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> refine Finset.sum_eq_zero fun c _ => ?_
  · rw [(phi_alternating _ _).1, mul_zero]
  · rw [(phi_alternating _ _).2.1, mul_zero]
  · rw [(phi_alternating _ _).2.2, mul_zero]

/-- **Theorem 3.1**, last sentence, for `SO(3)`: every invariant form is alternating, and an
invariant form that is symmetric or of mixed symmetry is zero. -/
theorem invariant_so3_alternating {m : ℕ} (T : Tri (Chunked m 3))
    (h : ∀ g : Fin m → specialOrthogonalGroup (Fin 3) ℝ, ∀ x y z,
      T (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) x)
        (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) y)
        (act (fun c => (g c : Matrix (Fin 3) (Fin 3) ℝ)) z) = T x y z) :
    T.IsAlt ∧ (T.IsSymm → T = 0) ∧ (T.IsMixed → T = 0) := by
  obtain ⟨lam, hlam⟩ := (invariant_so3 T).1 h
  have h1 := isAlt_of_sum_det3 hlam
  exact ⟨h1, h1.eq_zero_of_isSymm, h1.eq_zero_of_isMixed⟩

/-- **Theorem 3.1**, last sentence, for `G₂`: every invariant form is alternating, and an
invariant form that is symmetric or of mixed symmetry is zero. -/
theorem invariant_g2_alternating {m : ℕ} (T : Tri (Chunked m 7))
    (h : ∀ g : Fin m → G2, ∀ x y z,
      T (act (fun c => (g c).1.1) x) (act (fun c => (g c).1.1) y)
        (act (fun c => (g c).1.1) z) = T x y z) :
    T.IsAlt ∧ (T.IsSymm → T = 0) ∧ (T.IsMixed → T = 0) := by
  obtain ⟨lam, hlam⟩ := (invariant_g2 T).1 h
  have h1 := isAlt_of_sum_phi hlam
  exact ⟨h1, h1.eq_zero_of_isSymm, h1.eq_zero_of_isMixed⟩

end RotationsNotOrientation
