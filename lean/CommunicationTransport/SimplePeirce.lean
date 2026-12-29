/-
"Beyond the Communication Map", Section 3.1 and Proposition 4.4: the Peirce constant of a simple
Euclidean Jordan algebra `J`.

For orthogonal primitive idempotents `c`, `d` of a simple `J` the space `J_cd` has a dimension
`a > 0` that does not depend on `c` and `d`, and `n = r + a r (r - 1)/2`. The trace is normalized as
in the paper, where it is the sum of the eigenvalues: a primitive idempotent has the trace one.

* A nonzero `u ∈ J_cd` is scaled to `u² = c + d`. Then `P(w)`, `w = u + (e - c - d)`, is an
  automorphism that exchanges `c` and `d` and fixes the other elements of a frame (`exchange`). So
  `J_cd ≠ 0` is an equivalence relation on a frame, and all spaces in a class have the same
  dimension.
* The sum `e'` of a class satisfies `J_{1/2}(e') = 0`, so `J_1(e')` is an ideal, and it is `J`.
* The dimension is the same in two frames, because the trace of `L_c` is `1 + a (r - 1)/2`, and
  `x ↦ Tr L_x` is a multiple of the trace of `J`.
-/
import CommunicationTransport.PrimitiveFrame
import Mathlib.LinearAlgebra.Trace

namespace CommunicationTransport

open Finset

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [FiniteDimensional ℝ J] {tr : J →ₗ[ℝ] ℝ} {b c d e u : J}

/-! ### The automorphism that exchanges two primitive idempotents -/

omit [IsScalarTower ℝ J J] [IsCommJordan J] [FiniteDimensional ℝ J] in
lemma Jordan.peirceSpace_comm (c d : J) : peirceSpace c d = peirceSpace d c :=
  Submodule.ext fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

omit [FiniteDimensional ℝ J] in
lemma Jordan.half_sq (hc : c * c = c) (h1 : c * u = (1 / 2 : ℝ) • u) :
    c * (c * (u * u)) = c * (u * u) := by
  have h := linearized c u u c
  simp only [mul_comm u c, mul_comm (u * u) c, h1, hc, smul_mul_assoc, mul_smul_comm,
    smul_smul] at h
  linear_combination (norm := module) h

/-- `u² = α (c + d)` for `u ∈ J_cd` and orthogonal primitive idempotents `c`, `d`. -/
lemma Jordan.exists_sq_peirceSpace (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hc : IsPrimIdem c) (hd : IsPrimIdem d) (hcd : c * d = 0)
    (hu : u ∈ peirceSpace c d) : ∃ α : ℝ, u * u = α • (c + d) := by
  by_cases hu0 : u = 0
  · exact ⟨0, by simp [hu0]⟩
  obtain ⟨α, hα⟩ := hc.line htr hpos (half_sq hc.1 hu.1)
  obtain ⟨β, hβ⟩ := hd.line htr hpos (half_sq hd.1 hu.2)
  have hp : (c + d) * (c + d) = c + d := by
    rw [add_mul, mul_add, mul_add, hc.1, hd.1, mul_comm d c, hcd, zero_add, add_zero]
  have h1 : (c + d) * u = u := by rw [add_mul, hu.1, hu.2]; module
  have h2 : (c + d) * (u * u) = u * u := by
    have h := linearized (c + d) (c + d) u u
    simp only [mul_comm u (c + d), h1, hp] at h
    linear_combination (norm := module) h
  have h3 : u * u = α • c + β • d := by rw [← h2, add_mul, hα, hβ]
  -- `L_u` commutes with multiplication by `u²`
  have h4 := IsCommJordan.lmul_comm_rmul_rmul u c
  rw [mul_comm u c, hu.1, hα, h3, smul_mul_assoc, mul_smul_comm, mul_add, mul_smul_comm,
    mul_smul_comm, mul_comm u c, mul_comm u d, hu.1, hu.2] at h4
  have h5 : ((β - α) / 4) • u = 0 := by linear_combination (norm := module) h4
  have h6 : β = α := by
    have := (smul_eq_zero.1 h5).resolve_right hu0
    linarith
  exact ⟨α, by rw [h3, h6, smul_add]⟩

/-- For orthogonal primitive idempotents `c`, `d` with `J_cd ≠ 0` there is an automorphism that
exchanges them and fixes every idempotent orthogonal to both. -/
theorem Jordan.exchange (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hc : IsPrimIdem c) (hd : IsPrimIdem d) (hcd : c * d = 0)
    (hne : peirceSpace c d ≠ ⊥) : ∃ T : Module.End ℝ J, IsAut T ∧ T c = d ∧ T d = c ∧
      ∀ b, b * b = b → c * b = 0 → d * b = 0 → T b = b := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨α, hα⟩ := exists_sq_peirceSpace htr hpos hc hd hcd hv
  have hn : ∀ x : J, 0 ≤ tr (x * x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have hα0 : 0 < α := by
    have h1 := hpos v hv0
    rw [hα, map_smul, smul_eq_mul, map_add] at h1
    have h2 := hn c
    have h3 := hn d
    rw [hc.1] at h2
    rw [hd.1] at h3
    exact pos_of_mul_pos_left h1 (by linarith)
  set u := (√α)⁻¹ • v with hu
  have hu1 : c * u = (1 / 2 : ℝ) • u := by rw [hu, mul_smul_comm, hv.1, smul_comm]
  have hu2 : d * u = (1 / 2 : ℝ) • u := by rw [hu, mul_smul_comm, hv.2, smul_comm]
  have huu : u * u = c + d := by
    rw [hu, smul_mul_assoc, mul_smul_comm, hα, smul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hα0.le, inv_mul_cancel₀ hα0.ne', one_smul]
  set w := u + (1 - c - d) with hw
  have hww : w * w = 1 := by
    simp only [hw, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, huu, hu1, hu2, hc.1, hd.1,
      hcd, mul_comm d c, mul_comm u c, mul_comm u d]
    module
  have hwu : w * u = c + d := by
    rw [hw, add_mul, huu, sub_mul, sub_mul, one_mul, hu1, hu2]; module
  have hwc : w * c = (1 / 2 : ℝ) • u := by
    rw [hw, add_mul, sub_mul, sub_mul, one_mul, hc.1, mul_comm d c, hcd, mul_comm u c, hu1]; module
  have hwd : w * d = (1 / 2 : ℝ) • u := by
    rw [hw, add_mul, sub_mul, sub_mul, one_mul, hd.1, hcd, mul_comm u d, hu2]; module
  refine ⟨P w, isAut_of_quad (T' := P w) (fun x => fundamental_formula w x)
    (by rw [P_apply_one, hww]), ?_, ?_, fun b hb hcb hdb => ?_⟩
  · rw [P_apply, hwc, mul_smul_comm, hwu, hww, one_mul]; module
  · rw [P_apply, hwd, mul_smul_comm, hwu, hww, one_mul]; module
  · have hp : (c + d) * (c + d) = c + d := by
      rw [add_mul, mul_add, mul_add, hc.1, hd.1, mul_comm d c, hcd, zero_add, add_zero]
    have h1 : b * u = 0 := mul_eq_zero_of_orth hp hb (by rw [add_mul, hcb, hdb, add_zero])
      (by rw [add_mul, hu1, hu2]; module)
    have h2 : w * b = b := by
      rw [hw, add_mul, sub_mul, sub_mul, one_mul, hcb, hdb, mul_comm u b, h1]; module
    rw [P_apply, h2, h2, hww, one_mul]; module

omit [IsScalarTower ℝ J J] [IsCommJordan J] [FiniteDimensional ℝ J] in
/-- An automorphism maps `J_cd` onto `J_(Tc)(Td)`. -/
lemma Jordan.IsAut.map_peirceSpace {T : Module.End ℝ J} (hT : IsAut T) (c d : J) :
    (peirceSpace c d).map T = peirceSpace (T c) (T d) := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by rw [← hT.2, hx.1, map_smul], by rw [← hT.2, hx.2, map_smul]⟩
  · intro hy
    obtain ⟨x, rfl⟩ := hT.1.2 y
    exact ⟨x, ⟨hT.1.1 (by rw [hT.2, hy.1, map_smul]), hT.1.1 (by rw [hT.2, hy.2, map_smul])⟩, rfl⟩

omit [IsScalarTower ℝ J J] [IsCommJordan J] [FiniteDimensional ℝ J] in
lemma Jordan.IsAut.finrank_peirceSpace {T : Module.End ℝ J} (hT : IsAut T) (c d : J) :
    Module.finrank ℝ (peirceSpace (T c) (T d)) = Module.finrank ℝ (peirceSpace c d) := by
  rw [← hT.map_peirceSpace]
  exact (Submodule.equivMapOfInjective T hT.1.1 _).finrank_eq.symm

/-! ### A frame of a simple algebra has one class -/

omit [FiniteDimensional ℝ J] in
/-- If `J_{1/2}(e) = 0` for an idempotent `e`, then `J_1(e)` is an ideal. -/
lemma Jordan.ideal_of_idem (he : e * e = e) (h : ∀ x, e * (e * x) = e * x) (x y : J)
    (hy : e * y = y) : e * (x * y) = x * y := by
  have h1 : ∀ z, e * (y * z) = y * (e * z) :=
    fun z => LinearMap.congr_fun (commute_L_of_one he hy).eq z
  have hf : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, sub_mul, sub_mul, he]; simp
  set z := x - e * x with hz
  have h2 : (1 - e) * z = z := by rw [hz, sub_mul, one_mul, mul_sub, h, sub_self, sub_zero]
  have h3 := LinearMap.congr_fun (commute_L_of_one hf h2).eq y
  rw [Module.End.mul_apply, Module.End.mul_apply, L_apply, L_apply, L_apply, L_apply, sub_mul 1 e y,
    one_mul, hy, sub_self, mul_zero, sub_mul, one_mul, sub_eq_zero] at h3
  have h4 : z * y = 0 := by
    rw [h3, mul_comm z y, h1, hz, mul_sub, h, sub_self, mul_zero]
  have h5 : x * y = y * (e * x) := by
    have : x = e * x + z := by rw [hz, add_sub_cancel]
    conv_lhs => rw [this, add_mul, h4, add_zero, mul_comm]
  rw [h5, h1, h]

/-- In a simple algebra `J_cd ≠ 0` for any two different elements `c`, `d` of a Jordan frame. -/
theorem Jordan.IsPrimSystem.peirceSpace_ne_bot
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    {s : Finset J} (hs : IsPrimSystem s) (h1 : ∑ x ∈ s, x = 1) (hc : c ∈ s) (hd : d ∈ s)
    (hcd : c ≠ d) : peirceSpace c d ≠ ⊥ := by
  classical
  intro h0
  set A := s.filter fun x => x = c ∨ peirceSpace c x ≠ ⊥ with hA
  set B := s.filter fun x => ¬(x = c ∨ peirceSpace c x ≠ ⊥) with hB
  have hcA : c ∈ A := mem_filter.2 ⟨hc, Or.inl rfl⟩
  have hdB : d ∈ B := mem_filter.2 ⟨hd, by push Not; exact ⟨hcd.symm, h0⟩⟩
  have hsum : ∑ x ∈ A, x + ∑ x ∈ B, x = 1 := by rw [hA, hB, sum_filter_add_sum_filter_not, h1]
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rintro a ha b hb rfl
    exact (mem_filter.1 hb).2 (mem_filter.1 ha).2
  have hbot : ∀ a ∈ A, ∀ b ∈ B, peirceSpace a b = ⊥ := by
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    push Not at hb2
    rcases ha2 with rfl | ha2
    · exact hb2.2
    by_cases hac : a = c
    · rw [hac]; exact hb2.2
    obtain ⟨T, hT, -, hTa, hTb⟩ := exchange htr hpos (hs.prim c hc) (hs.prim a ha1)
      (hs.orth c hc a ha1 (Ne.symm hac)) ha2
    have h2 := hT.map_peirceSpace a b
    rw [hTa, hTb b (hs.prim b hb1).1 (hs.orth c hc b hb1 (Ne.symm hb2.1))
      (hs.orth a ha1 b hb1 (hAB a ha b hb)), hb2.2] at h2
    refine (Submodule.eq_bot_iff _).2 fun x hx => hT.1.1 ?_
    rw [map_zero]
    exact (Submodule.eq_bot_iff _).1 h2 _ (Submodule.mem_map_of_mem hx)
  set e := ∑ x ∈ A, x with he
  have hmul : ∀ x ∈ s, ∀ D ⊆ s, (∑ y ∈ D, y) * x = if x ∈ D then x else 0 := by
    intro x hx D hD
    by_cases hxD : x ∈ D
    · rw [Finset.sum_mul, sum_eq_single_of_mem x hxD fun y hy hyx => hs.orth y (hD hy) x hx hyx,
        (hs.prim x hx).1]
      simp [hxD]
    · rw [Finset.sum_mul, sum_eq_zero fun y hy => hs.orth y (hD hy) x hx fun h => hxD (h ▸ hy)]
      simp [hxD]
  have hee : e * e = e := by
    conv_lhs => rw [he, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hmul x (mem_filter.1 hx).1 A (filter_subset _ _)]; simp [hx]
  have hhalf : ∀ x, e * (e * x) = e * x := by
    intro x
    have h2 : (∑ y ∈ B, y) * (e * x) = 0 := by
      rw [he, Finset.sum_mul, Finset.sum_mul]
      refine sum_eq_zero fun b hb => ?_
      rw [mul_sum]
      refine sum_eq_zero fun a ha => ?_
      have ha1 := (mem_filter.1 ha).1
      have hb1 := (mem_filter.1 hb).1
      have h3 := projection_mem (hs.prim b hb1).1 (hs.prim a ha1).1
        (hs.orth b hb1 a ha1 (hAB a ha b hb).symm) x
      rw [peirceSpace_comm, hbot a ha b hb, Submodule.mem_bot] at h3
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    have h3 : ∑ y ∈ B, y = 1 - e := by rw [← hsum]; abel
    rw [h3, sub_mul, one_mul, sub_eq_zero] at h2
    exact h2.symm
  have hed : e * d = 0 := by
    rw [hmul d hd A (filter_subset _ _), ite_eq_right fun h => hAB d h d hdB rfl]
  have hec : e * c = c := by
    rw [hmul c hc A (filter_subset _ _)]; simp [hcA]
  rcases hsimple (Module.End.eigenspace (L e) 1) (fun x y hy => by
    rw [Module.End.mem_eigenspace_iff, one_smul, L_apply] at hy ⊢
    exact ideal_of_idem hee hhalf x y hy) with h | h
  · refine (hs.prim c hc).2.1 ((Submodule.eq_bot_iff _).1 h c ?_)
    rw [Module.End.mem_eigenspace_iff, one_smul, L_apply, hec]
  · have h2 : d ∈ Module.End.eigenspace (L e) 1 := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, one_smul, L_apply, hed] at h2
    exact (hs.prim d hd).2.1 h2.symm

/-- In a simple algebra all spaces `J_cd` of a Jordan frame have the same dimension. -/
theorem Jordan.IsPrimSystem.finrank_eq (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    {s : Finset J} (hs : IsPrimSystem s) (h1 : ∑ x ∈ s, x = 1) {c' d' : J} (hc : c ∈ s)
    (hd : d ∈ s) (hcd : c ≠ d) (hc' : c' ∈ s) (hd' : d' ∈ s) (hcd' : c' ≠ d') :
    Module.finrank ℝ (peirceSpace c d) = Module.finrank ℝ (peirceSpace c' d') := by
  -- moving the first index from `a` to `b`, with the second index `x` fixed
  have key : ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ s, a ≠ x → b ≠ x →
      Module.finrank ℝ (peirceSpace a x) = Module.finrank ℝ (peirceSpace b x) := by
    intro a ha b hb x hx hax hbx
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨T, hT, hTa, -, hTx⟩ := exchange htr hpos (hs.prim a ha) (hs.prim b hb)
      (hs.orth a ha b hb hab) (hs.peirceSpace_ne_bot htr hpos hsimple h1 ha hb hab)
    have h := hT.finrank_peirceSpace a x
    rw [hTa, hTx x (hs.prim x hx).1 (hs.orth a ha x hx hax) (hs.orth b hb x hx hbx)] at h
    exact h.symm
  by_cases h : c' = d
  · rw [h] at hcd' ⊢
    by_cases h2 : d' = c
    · rw [h2, peirceSpace_comm]
    · rw [key c hc d' hd' d hd hcd (Ne.symm hcd'), peirceSpace_comm]
  · rw [key c hc c' hc' d hd hcd h, peirceSpace_comm c' d, peirceSpace_comm c' d',
      key d hd d' hd' c' hc' (Ne.symm h) (Ne.symm hcd')]

/-! ### The trace -/

omit [IsCommJordan J] in
/-- Every linear functional is `tr(w ·)` for some `w`. -/
lemma Jordan.exists_dual (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (σ : J →ₗ[ℝ] ℝ) : ∃ w, ∀ y, σ y = tr (w * y) := by
  let B : J →ₗ[ℝ] J →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => tr (x * y))
    (fun x x' y => by simp [add_mul]) (fun c x y => by simp [smul_mul_assoc])
    (fun x y y' => by simp [mul_add]) (fun c x y => by simp [mul_smul_comm])
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun x hx => ?_
    by_contra hne
    exact (hpos x hne).ne' (LinearMap.congr_fun hx x)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := J)).symm).1 hinj σ
  exact ⟨w, fun y => (LinearMap.congr_fun hw y).symm⟩

/-- In a simple algebra every linear functional with an associative form is a multiple of the
trace. -/
theorem Jordan.functional_of_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (σ : J →ₗ[ℝ] ℝ) (hσ : ∀ x y z, σ (x * y * z) = σ (x * (y * z))) :
    ∃ t : ℝ, ∀ x, σ x = t * tr x := by
  -- `σ = tr(w ·)`, and multiplication by `w` commutes with all multiplications
  obtain ⟨w, hw'⟩ := exists_dual hpos σ
  have hcomm : ∀ z x, w * (z * x) = z * (w * x) := by
    intro z x
    refine sub_eq_zero.1 (by_contra fun hne => (hpos _ hne).ne' ?_)
    have h2 : ∀ y, tr ((w * (z * x) - z * (w * x)) * y) = 0 := by
      intro y
      rw [sub_mul, map_sub, htr, ← hw', mul_comm z (w * x), htr (w * x), htr w x, ← hw',
        mul_comm z x, hσ, sub_self]
    exact h2 _
  obtain ⟨e1, e2, -, -, e5⟩ := spectral_theorem htr hpos w
  rcases (specSet w).eq_empty_or_nonempty with h0 | ⟨γ, hγ⟩
  · refine ⟨0, fun x => ?_⟩
    rw [h0, sum_empty] at e2
    rw [← one_mul x, ← e2, zero_mul, map_zero, map_zero, mul_zero]
  refine ⟨γ, fun x => ?_⟩
  rcases hsimple (Module.End.eigenspace (L w) γ) (fun z y hy => by
    rw [Module.End.mem_eigenspace_iff, L_apply] at hy ⊢
    rw [hcomm, hy, mul_smul_comm]) with h | h
  · refine (e5 γ hγ ((Submodule.eq_bot_iff _).1 h _ ?_)).elim
    rw [Module.End.mem_eigenspace_iff, L_apply, mul_specIdem htr hpos]
  · have h2 : x ∈ Module.End.eigenspace (L w) γ := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, L_apply] at h2
    rw [hw', h2, map_smul, smul_eq_mul]

/-- All primitive idempotents of a simple algebra have the same trace. -/
theorem Jordan.tr_eq_of_primitive (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hc : IsPrimIdem c) (hd : IsPrimIdem d) : tr c = tr d := by
  -- first inside a frame
  have hframe : ∀ s : Finset J, IsPrimSystem s → ∑ x ∈ s, x = 1 → ∀ a ∈ s, ∀ b ∈ s,
      tr a = tr b := by
    intro s hs h1 a ha b hb
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (hs.peirceSpace_ne_bot htr hpos hsimple h1 ha hb hab)
    have hab0 := hs.orth a ha b hb hab
    obtain ⟨α, hα⟩ := exists_sq_peirceSpace htr hpos (hs.prim a ha) (hs.prim b hb) hab0 hv
    have h2 : tr (a * (v * v)) = tr (b * (v * v)) := by
      rw [← htr, ← htr, hv.1, hv.2]
    have h3 : α ≠ 0 := by
      rintro rfl
      exact (hpos v hv0).ne' (by rw [hα, zero_smul, map_zero])
    rw [hα, mul_smul_comm, mul_smul_comm, mul_add, mul_add, (hs.prim a ha).1, (hs.prim b hb).1,
      hab0, mul_comm b a, hab0, add_zero, zero_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul] at h2
    exact mul_left_cancel₀ h3 h2
  -- then for `d` and an element `a` of a frame through `c` with `tr(d a) ≠ 0`
  obtain ⟨s, hcs, hs, h1⟩ := hc.exists_frame
  obtain ⟨a, ha, hda⟩ : ∃ a ∈ s, tr (d * a) ≠ 0 := by
    by_contra! h
    have h2 : tr (d * ∑ x ∈ s, x) = 0 := by
      rw [mul_sum, map_sum]; exact sum_eq_zero h
    rw [h1, mul_one, ← hd.1] at h2
    exact (hpos d hd.2.1).ne' h2
  have ha' := hs.prim a ha
  have hP : ∀ {c x : J}, c * c = c → c * P c x = P c x := fun {c x} hc => by
    rw [P_apply, hc, mul_sub, mul_smul_comm, idem_cubic hc]; module
  obtain ⟨t, ht⟩ := hd.line htr hpos (hP (x := a) hd.1)
  obtain ⟨u, hu⟩ := ha'.line htr hpos (hP (x := d) ha'.1)
  have h2 := LinearMap.congr_fun (fundamental_formula d a) d
  have h3 : P d d = d := by rw [P_apply, hd.1, hd.1]; module
  rw [Module.End.mul_apply, Module.End.mul_apply, h3, hu, map_smul, ht, P_smul,
    LinearMap.smul_apply, h3, smul_smul] at h2
  have e1 := trace_quad tr htr d a
  have e2 := trace_quad tr htr a d
  rw [ht, hd.1, map_smul, smul_eq_mul] at e1
  rw [hu, ha'.1, map_smul, smul_eq_mul, mul_comm a d] at e2
  have ht0 : t ≠ 0 := by rintro rfl; exact hda (by rw [← e1, zero_mul])
  have h4 : t * t = u * t := by
    have h5 := congrArg tr h2
    have h6 := hpos d hd.2.1
    rw [hd.1] at h6
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h5
    exact mul_right_cancel₀ h6.ne' h5
  have h5 : t = u := mul_right_cancel₀ ht0 h4
  rw [hframe s hs h1 c hcs a ha]
  exact mul_left_cancel₀ ht0 (by rw [e1, h5, e2])

/-- The normalization of the trace: a simple algebra with a positive definite associative trace form
has exactly one for which every primitive idempotent has the trace one. It is the trace of the
paper, the sum of the eigenvalues. -/
theorem Jordan.exists_normalized_trace [Nontrivial J]
    (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) :
    ∃! tr' : J →ₗ[ℝ] ℝ, (∀ x y z, tr' (x * y * z) = tr' (x * (y * z))) ∧
      (∀ x, x ≠ 0 → 0 < tr' (x * x)) ∧ ∀ c, IsPrimIdem c → tr' c = 1 := by
  obtain ⟨s, hs, h1⟩ := exists_primitive_sum (one_mul (1 : J))
  obtain ⟨c, hc⟩ : s.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact one_ne_zero (h1.symm.trans sum_empty)
  have hc' := hs.prim c hc
  have h2 := hpos c hc'.2.1
  rw [hc'.1] at h2
  refine ⟨(tr c)⁻¹ • tr, ⟨fun x y z => ?_, fun x hx => ?_, fun d hd => ?_⟩, ?_⟩
  · simp only [LinearMap.smul_apply, htr]
  · exact mul_pos (inv_pos.2 h2) (hpos x hx)
  · rw [LinearMap.smul_apply, tr_eq_of_primitive htr hpos hsimple hd hc', smul_eq_mul,
      inv_mul_cancel₀ h2.ne']
  · rintro σ ⟨h3, -, h4⟩
    obtain ⟨t, ht⟩ := functional_of_simple htr hpos hsimple σ h3
    have h5 := ht c
    rw [h4 c hc'] at h5
    ext x
    rw [ht, LinearMap.smul_apply, smul_eq_mul, eq_inv_of_mul_eq_one_left h5.symm]

/-! ### The trace of `L_c`, and the Peirce constant -/

/-- `Tr L_c = 1 + ½ ∑_(d ≠ c) dim J_cd` for an element `c` of a Jordan frame. -/
theorem Jordan.IsPrimSystem.trace_L (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) [DecidableEq J] {s : Finset J} (hs : IsPrimSystem s)
    (h1 : ∑ x ∈ s, x = 1) (hc : c ∈ s) : LinearMap.trace ℝ J (L c) =
      1 + (1 / 2 : ℝ) * ∑ d ∈ s.erase c, (Module.finrank ℝ (peirceSpace c d) : ℝ) := by
  have hc' := hs.prim c hc
  have h2 : ∑ d ∈ s.erase c, d = 1 - c := by
    rw [← h1, ← add_sum_erase s (fun x => x) hc, add_sub_cancel_left]
  have h3 : L c = P c + (1 / 2 : ℝ) • ∑ d ∈ s.erase c, (4 : ℝ) • (L c * L d) := by
    rw [← smul_sum, ← mul_sum, ← map_sum, h2]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, L_apply, P_apply,
      hc'.1, sub_mul, one_mul, mul_sub]
    module
  have h4 : LinearMap.trace ℝ J (P c) = 1 := by
    have hp : LinearMap.IsProj (Submodule.span ℝ {c}) (P c) := by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · obtain ⟨t, ht⟩ := hc'.line htr hpos (x := P c x) (by
          rw [P_apply, hc'.1, mul_sub, mul_smul_comm, idem_cubic hc'.1]; module)
        rw [ht]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c)
      · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [map_smul, P_apply, hc'.1, hc'.1]; module
    rw [hp.trace, finrank_span_singleton hc'.2.1, Nat.cast_one]
  have h5 : ∀ d ∈ s.erase c, LinearMap.trace ℝ J ((4 : ℝ) • (L c * L d)) =
      Module.finrank ℝ (peirceSpace c d) := by
    intro d hd
    obtain ⟨hdc, hds⟩ := mem_erase.1 hd
    have hp : LinearMap.IsProj (peirceSpace c d) ((4 : ℝ) • (L c * L d)) := by
      refine ⟨fun x => projection_mem hc'.1 (hs.prim d hds).1 (hs.orth c hc d hds hdc.symm) x,
        fun x hx => ?_⟩
      rw [LinearMap.smul_apply, Module.End.mul_apply, L_apply, L_apply, hx.2, mul_smul_comm, hx.1]
      module
    exact hp.trace
  conv_lhs => rw [h3]
  rw [map_add, map_smul, map_sum, h4, sum_congr rfl h5, smul_eq_mul]

omit [FiniteDimensional ℝ J] in
/-- `x ↦ Tr L_x` has an associative form. -/
lemma Jordan.trace_L_assoc (x y z : J) :
    LinearMap.trace ℝ J (L (x * y * z)) = LinearMap.trace ℝ J (L (x * (y * z))) := by
  have h : x * y * z = x * (y * z) + δ z x y := by
    rw [δ_apply, mul_comm z (x * y), mul_comm z y]; abel
  rw [h, map_add, ← δ_comm_L, map_add, map_sub, LinearMap.trace_mul_comm, sub_self, add_zero]

omit [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J] [FiniteDimensional ℝ J] in
/-- The rank `r = tr e` is the number of elements of every Jordan frame. -/
lemma Jordan.IsPrimSystem.tr_one (hone : ∀ c : J, IsPrimIdem c → tr c = 1) {s : Finset J}
    (hs : IsPrimSystem s) (h1 : ∑ x ∈ s, x = 1) : tr (1 : J) = #s := by
  rw [← h1, map_sum, sum_congr rfl fun c hc => hone c (hs.prim c hc)]; simp

/-- The Peirce constant of a simple Euclidean Jordan algebra. There is `a > 0` such that `J_cd` has
the dimension `a` for all orthogonal primitive idempotents `c`, `d`, and
`n = r + a r (r - 1)/2` with `n = dim J` and the rank `r = tr e`. The trace is normalized by
`tr c = 1` for primitive `c`. -/
theorem Jordan.exists_peirce_constant (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hone : ∀ c : J, IsPrimIdem c → tr c = 1)
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) :
    ∃ a : ℕ, 0 < a ∧ (∀ c d : J, IsPrimIdem c → IsPrimIdem d → c * d = 0 →
        Module.finrank ℝ (peirceSpace c d) = a) ∧
      (Module.finrank ℝ J : ℝ) = tr 1 + a * tr 1 * (tr 1 - 1) / 2 := by
  classical
  have hcard : ∀ s : Finset J, IsPrimSystem s → ∑ x ∈ s, x = 1 → tr (1 : J) = #s :=
    fun s hs h1 => hs.tr_one hone h1
  obtain ⟨t, ht⟩ := functional_of_simple htr hpos hsimple ((LinearMap.trace ℝ J).comp L)
    trace_L_assoc
  -- `Tr L_c = 1 + a (r - 1)/2`, with the common dimension `a` in a frame
  have key : ∀ s : Finset J, IsPrimSystem s → ∑ x ∈ s, x = 1 → ∀ c ∈ s, ∀ d ∈ s, c ≠ d →
      t = 1 + (1 / 2 : ℝ) * ((tr (1 : J) - 1) * Module.finrank ℝ (peirceSpace c d)) := by
    intro s hs h1 c hc d hd hcd
    have h2 := hs.trace_L htr hpos h1 hc
    have h3 := ht c
    rw [LinearMap.comp_apply, h2, hone c (hs.prim c hc), mul_one] at h3
    rw [← h3, sum_congr rfl fun x hx => by
      rw [hs.finrank_eq htr hpos hsimple h1 hc (mem_erase.1 hx).2 (mem_erase.1 hx).1.symm hc hd
        hcd]]
    rw [sum_const, card_erase_of_mem hc, nsmul_eq_mul, hcard s hs h1,
      Nat.cast_pred (card_pos.2 ⟨c, hc⟩)]
  have hn : (Module.finrank ℝ J : ℝ) = t * tr 1 := by
    have h2 := ht 1
    have h3 : L (1 : J) = 1 := LinearMap.ext fun x => by rw [L_apply, one_mul]; rfl
    rw [LinearMap.comp_apply, h3, LinearMap.trace_one] at h2
    exact h2
  by_cases h : ∃ c d : J, IsPrimIdem c ∧ IsPrimIdem d ∧ c * d = 0
  · obtain ⟨c, d, hc, hd, hcd⟩ := h
    have hne : ∀ c d : J, IsPrimIdem c → c * d = 0 → c ≠ d := by
      rintro c _ hc h rfl
      exact hc.2.1 (by rw [← hc.1, h])
    obtain ⟨s, h1, h2, hs, h3⟩ := hc.exists_frame₂ hd hcd
    have hr : (1 : ℝ) < tr (1 : J) := by
      rw [hcard s hs h3]
      exact_mod_cast one_lt_card.2 ⟨c, h1, d, h2, hne c d hc hcd⟩
    have h4 := key s hs h3 c h1 d h2 (hne c d hc hcd)
    refine ⟨Module.finrank ℝ (peirceSpace c d), ?_, fun c' d' hc' hd' hcd' => ?_, ?_⟩
    · have := Submodule.one_le_finrank_iff.2
        (hs.peirceSpace_ne_bot htr hpos hsimple h3 h1 h2 (hne c d hc hcd))
      omega
    · obtain ⟨s', h1', h2', hs', h3'⟩ := hc'.exists_frame₂ hd' hcd'
      have h4' := key s' hs' h3' c' h1' d' h2' (hne c' d' hc' hcd')
      have h5 : (tr (1 : J) - 1) * Module.finrank ℝ (peirceSpace c' d') =
          (tr (1 : J) - 1) * Module.finrank ℝ (peirceSpace c d) := by linarith
      exact_mod_cast mul_left_cancel₀ (by linarith) h5
    · rw [hn, h4]; ring
  · push Not at h
    refine ⟨1, one_pos, fun c d hc hd hcd => (h c d hc hd hcd).elim, ?_⟩
    obtain ⟨s, hs, h1⟩ := exists_primitive_sum (one_mul (1 : J))
    rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · have h2 : tr (1 : J) = 0 := by rw [← h1, sum_empty, map_zero]
      rw [hn, h2]; ring
    · have h2 : s.erase c = ∅ := by
        refine eq_empty_of_forall_notMem fun d hd => ?_
        obtain ⟨hdc, hds⟩ := mem_erase.1 hd
        exact h c d (hs.prim c hc) (hs.prim d hds) (hs.orth c hc d hds hdc.symm)
      have h3 := hs.trace_L htr hpos h1 hc
      rw [h2, sum_empty, mul_zero, add_zero] at h3
      have h4 := ht c
      rw [LinearMap.comp_apply, h3, hone c (hs.prim c hc), mul_one] at h4
      have h5 : tr (1 : J) = 1 := by
        rw [← h1, ← add_sum_erase s (fun x => x) hc, h2, sum_empty, add_zero,
          hone c (hs.prim c hc)]
      rw [hn, h5, ← h4]; ring

/-- No simple Euclidean Jordan algebra has the dimension two. So `dim J₀ ≠ 1`, which the mean in
Proposition 4.4 needs. -/
theorem Jordan.finrank_ne_two_of_simple (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x))
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤) :
    Module.finrank ℝ J ≠ 2 := by
  intro h
  have : Nontrivial J := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨σ, ⟨h1, h2, h3⟩, -⟩ := exists_normalized_trace htr hpos hsimple
  obtain ⟨a, ha, -, hn⟩ := exists_peirce_constant h1 h2 h3 hsimple
  obtain ⟨s, hs, hs1⟩ := exists_primitive_sum (one_mul (1 : J))
  rw [hs.tr_one h3 hs1, h] at hn
  have hn' : 4 = 2 * (#s : ℤ) + a * #s * (#s - 1) := by
    have : (4 : ℝ) = 2 * #s + a * #s * (#s - 1) := by push_cast at hn; linarith
    exact_mod_cast this
  have h4 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  rcases Nat.lt_or_ge #s 2 with h5 | h5
  · interval_cases #s <;> omega
  · have h6 : (2 : ℤ) ≤ #s := by exact_mod_cast h5
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ a - 1) (by linarith : (0 : ℤ) ≤ #s))
      (by linarith : (0 : ℤ) ≤ (#s : ℤ) - 1)]

end CommunicationTransport
