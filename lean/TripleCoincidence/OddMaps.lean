/-
"The Triple Coincidence at c = 26", Theorem 8.2 and Remark 8.2, first part: maps from the Lie
algebra `f₄ = Der(J)` that are equivariant and odd.

The paper reads the multiplicities off from characters. Here they come from the Weyl group element
`-1`. Every derivation `D` of `J` is conjugate to an element of the Lie algebra of the standard
torus (`exists_torus`). There is an automorphism `γ` that fixes the diagonal matrices and inverts
the torus. So `D` is conjugate to `-D` (`exists_conj_neg`), an odd invariant function on `f₄` is
zero (`odd_invariant_eq_zero`), and an odd equivariant map `c : f₄ → J` is zero
(`odd_equivariant_eq_zero`): for `D` in the torus `c(D)` is fixed by the torus, so it is diagonal
and fixed by `γ`, and `c(D) = γ c(D) = c(-D) = -c(D)`.

That every automorphism of `J` is conjugate to an element of the torus is proved in the library
`RotationSeparation` (`isRot_O`). The step from the group to its Lie algebra uses that the
exponential is injective near zero (`exists_logChart` in `AlbertPairChannels`).
-/
import AlbertPairChannels.LogChart
import AlbertPairChannels.Ledger
import RotationSeparation.TorusConjugate

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (Oct torAut ang circ cpt en_torAut dg_torAut isRot_O exists_of_triple)
open Quaternion RotationSeparation.Oct
open NormedSpace (exp)

/-! ### The torus and its inversion -/

/-- The element `exp(t)` of the standard torus. -/
noncomputable def tor (t : Fin 4 → ℝ) : F4 := F4.ofAut (torAut .O t)

lemma dg_tor (t : Fin 4 → ℝ) (x : J) (k : Fin 3) : (tor t x).dg k = x.dg k :=
  congrFun (dg_torAut t x) k

lemma cpt_tor (t : Fin 4 → ℝ) (x : J) (k : Fin 3) (s : Fin 4) :
    cpt s ((tor t x).en k) = circ (ang (k, s) t) * cpt s (x.en k) := en_torAut t x k s

lemma tor_add (s t : Fin 4 → ℝ) : tor (s + t) = tor s * tor t :=
  F4.ext fun x => LinearEquiv.congr_fun (congrArg Subtype.val (RotationSeparation.torAut_add s t)) x

lemma tor_zero : tor 0 = 1 := by
  have h : tor 0 = tor 0 * tor 0 := by rw [← tor_add, add_zero]
  exact (left_eq_mul.1 h)

lemma tor_neg (t : Fin 4 → ℝ) : tor (-t) = (tor t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← tor_add, neg_add_cancel, tor_zero])

lemma tor_comm (s t : Fin 4 → ℝ) : tor s * tor t = tor t * tor s := by
  rw [← tor_add, ← tor_add, add_comm]

lemma cpt_ext {a b : Oct} (h : ∀ s, cpt s a = cpt s b) : a = b := by
  rw [← RotationSeparation.oct_cpt a, ← RotationSeparation.oct_cpt b]
  exact congrArg _ (funext h)

/-- A matrix that is fixed by the torus is diagonal. -/
lemma eq_diag_of_tor {x : J} (h : ∀ t, tor t x = x) : x = diag x.dg := by
  refine J.ext (fun k => by simp [diag]) fun k => cpt_ext fun s => ?_
  have h1 := cpt_tor ![0, 1, 2, 3] x k s
  rw [h] at h1
  have h2 : circ (ang (k, s) ![0, 1, 2, 3]) ≠ 1 := fun h2 => by
    obtain ⟨N, hN⟩ := RotationSeparation.circ_eq_one_iff.1 h2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
      RotationSeparation.ang_values ![0, 1, 2, 3]
    have h3 : ang (k, s) ![0, 1, 2, 3] ≠ 0 ∧ |ang (k, s) ![0, 1, 2, 3]| ≤ 5 := by
      fin_cases k <;> fin_cases s <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a1, a2, a3, a4, a5, a6, a7, a8, a9,
          a10, a11, a12] <;>
        norm_num [abs_le, Fin.isValue, Matrix.cons_val]
    have h4 := Real.pi_gt_three
    rw [hN] at h3
    have h5 : N ≠ 0 := fun h => h3.1 (by rw [h]; simp)
    have h6 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs h5
    rw [abs_mul, abs_of_pos (by positivity)] at h3
    nlinarith [h3.2]
  have h3 : (circ (ang (k, s) ![0, 1, 2, 3]) - 1) * cpt s (x.en k) = 0 := by
    rw [sub_mul, one_mul, ← h1, sub_self]
  rw [(mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)]
  fin_cases k <;> fin_cases s <;> simp [diag, cpt] <;> rfl

/-- The conjugation of a quaternion by `j`. -/
noncomputable def flipQ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r q := by ext <;> simp

lemma flipQ_flipQ (q : ℍ[ℝ]) : flipQ (flipQ q) = q := by ext <;> simp [flipQ]

/-- The conjugation by `j` in both parts of an octonion. It is an automorphism of the octonions. -/
noncomputable def flipO : Oct ≃ₗ[ℝ] Oct where
  toFun x := mk (flipQ x.fst) (flipQ x.snd)
  map_add' x y := by ext1 <;> simp
  map_smul' r x := by ext1 <;> simp
  invFun x := mk (flipQ x.fst) (flipQ x.snd)
  left_inv x := by ext1 <;> simp [flipQ_flipQ]
  right_inv x := by ext1 <;> simp [flipQ_flipQ]

lemma flipO_apply (x : Oct) : flipO x = mk (flipQ x.fst) (flipQ x.snd) := rfl

lemma normSq_flipO (x : Oct) : normSq (flipO x) = normSq x := by
  simp only [Oct.normSq, flipO_apply, fst_mk, snd_mk, Quaternion.normSq_def', flipQ,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma flipO_mul (x y : Oct) : star (flipO x * flipO y) = flipO (star (x * y)) := by
  ext1 <;> ext <;> simp [flipO_apply, flipQ] <;> ring

lemma cpt_flipO (s : Fin 4) (x : Oct) : cpt s (flipO x) = (starRingEnd ℂ) (cpt s x) := by
  fin_cases s <;> refine Complex.ext ?_ ?_ <;> simp [cpt, flipO_apply, flipQ]

lemma conj_circ (a : ℝ) : (starRingEnd ℂ) (circ a) = circ (-a) := by
  refine Complex.ext ?_ ?_ <;>
    simp only [Complex.conj_re, Complex.conj_im, RotationSeparation.circ_re,
      RotationSeparation.circ_im, Real.cos_neg, Real.sin_neg]

/-- There is an automorphism that fixes the diagonal matrices and inverts the torus. -/
lemma exists_flip : ∃ γ : F4, (∀ x k, (γ x).dg k = x.dg k) ∧ (∀ d, γ (diag d) = diag d) ∧
    ∀ t, γ * tor t * γ⁻¹ = tor (-t) := by
  obtain ⟨f, hf⟩ := exists_of_triple (fun _ => flipO) (fun _ => normSq_flipO)
    (fun _ => flipO_mul)
  have hd : ∀ x k, (F4.ofAut f x).dg k = x.dg k := fun x k => congrFun (hf.diag x) k
  have he : ∀ x k, (F4.ofAut f x).en k = flipO (x.en k) := hf.entry
  refine ⟨F4.ofAut f, hd, fun d => J.ext (fun k => hd _ k) fun k => ?_, fun t => ?_⟩
  · rw [he]; simp [diag]
  · rw [mul_inv_eq_iff_eq_mul]
    refine F4.ext fun x => J.ext (fun k => ?_) fun k => cpt_ext fun s => ?_
    · rw [F4.mul_apply, F4.mul_apply, hd, dg_tor, dg_tor, hd]
    · rw [F4.mul_apply, F4.mul_apply, he, cpt_flipO, cpt_tor, cpt_tor, he, cpt_flipO, map_mul,
        conj_circ]
      congr 2
      simp [ang, RotationSeparation.dotR, Finset.sum_neg_distrib]

/-! ### The torus of a derivation -/

/-- For every derivation `D` there is a number `s ≠ 0` such that `s D` lies in a neighbourhood of
zero that is invariant under the conjugations and on which the exponential is injective. -/
lemma exists_small (D : DerJ) : ∃ s : ℝ, s ≠ 0 ∧ ∃ B, IsLogChart B ∧ toC (s • D).1 ∈ B ∧
    toC (-(s • D)).1 ∈ B := by
  obtain ⟨r, hr, h⟩ := exists_logChart
  have h1 := h r hr le_rfl
  have hp : 0 < ‖toC D.1‖ + 1 := by positivity
  have hs : 0 < r / (‖toC D.1‖ + 1) := by positivity
  have h2 : ‖toC ((r / (‖toC D.1‖ + 1)) • D).1‖ < r := by
    change ‖toC ((r / (‖toC D.1‖ + 1)) • D.1)‖ < r
    rw [map_smul, norm_smul, Real.norm_of_nonneg hs.le, div_mul_eq_mul_div, div_lt_iff₀ hp]
    nlinarith
  refine ⟨_, hs.ne', _, h1, ⟨mem_ball_zero_iff.2 h2, toC_mem_derC.2 (Subtype.property _)⟩,
    ⟨mem_ball_zero_iff.2 ?_, toC_mem_derC.2 (Subtype.property _)⟩⟩
  change ‖toC (-((r / (‖toC D.1‖ + 1)) • D).1)‖ < r
  rw [map_neg, norm_neg]; exact h2

lemma toC_rhoD (g : F4) (D : DerJ) :
    toC (rhoD g D).1 = F4.toCLM g * toC D.1 * F4.toCLM g⁻¹ := rfl

lemma toCLM_mul (g h : F4) : F4.toCLM (g * h) = F4.toCLM g * F4.toCLM h := rfl

/-- **The torus of a derivation**: every derivation `D` of `J` is conjugate to a derivation `D'`
that is fixed by the torus and that an automorphism `γ` with `γ d = d` for the diagonal matrices
maps to `-D'`. -/
theorem exists_torus (D : DerJ) : ∃ g : F4, (∀ t, rhoD (tor t) (rhoD g D) = rhoD g D) ∧
    ∃ γ : F4, (∀ d, γ (diag d) = diag d) ∧ rhoD γ (rhoD g D) = -rhoD g D := by
  obtain ⟨s, hs, B, hB, h1, h2⟩ := exists_small D
  obtain ⟨f, hf⟩ := exp_mem_F4 (toC_mem_derC.2 (s • D).2)
  obtain ⟨h, t, -, ht⟩ := isRot_O (F4.toAut f)
  have ht' : f = F4.ofAut h * tor t * (F4.ofAut h)⁻¹ :=
    F4.ext fun x => LinearEquiv.congr_fun (congrArg Subtype.val ht) x
  set g := (F4.ofAut h)⁻¹ with hg
  have ht2 : g * f * g⁻¹ = tor t := by rw [ht', hg, inv_inv]; group
  have h3 : toC (rhoD g (s • D)).1 ∈ B := by rw [toC_rhoD]; exact hB.conj g _ h1
  have h3' : toC (-rhoD g (s • D)).1 ∈ B := by
    rw [← map_neg, toC_rhoD]; exact hB.conj g _ h2
  have h4 : exp (toC (rhoD g (s • D)).1) = F4.toCLM (tor t) := by
    rw [toC_rhoD, exp_conj, ← hf, ← ht2]; rfl
  have key : ∀ (k : F4) (E : DerJ), toC E.1 ∈ B →
      exp (toC E.1) = F4.toCLM (k * tor t * k⁻¹) → rhoD k (rhoD g (s • D)) = E := by
    intro k E hE h5
    refine Subtype.ext (toC_injective (hB.injOn ?_ hE ?_))
    · rw [toC_rhoD]; exact hB.conj k _ h3
    · rw [toC_rhoD, exp_conj, h4, h5]; rfl
  have cancel : ∀ E F : DerJ, s • E = s • F → E = F := fun E F h => by
    have := congrArg (s⁻¹ • ·) h
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using this
  refine ⟨g, fun t' => cancel _ _ ?_, ?_⟩
  · rw [← map_smul, ← map_smul]
    refine key _ _ h3 ?_
    rw [h4, tor_comm, mul_inv_cancel_right]
  · obtain ⟨γ, -, hγ, hγt⟩ := exists_flip
    refine ⟨γ, hγ, cancel _ _ ?_⟩
    rw [← map_smul, ← map_smul, smul_neg, ← map_smul]
    refine key _ _ h3' ?_
    rw [hγt]
    have h6 : toC (-rhoD g (s • D)).1 = -toC (rhoD g (s • D)).1 := map_neg toC _
    refine ContinuousLinearMap.ext fun x => ?_
    have h7 := exp_neg_apply (toC (rhoD g (s • D)).1) (tor (-t) x)
    rw [h4] at h7
    rw [h6]
    change exp (-toC (rhoD g (s • D)).1) x = tor (-t) x
    rw [← h7]
    change _ = exp (-toC (rhoD g (s • D)).1) (tor t (tor (-t) x))
    rw [tor_neg, F4.apply_inv]

/-- Every derivation `D` of the Albert algebra is conjugate to `-D`. -/
theorem exists_conj_neg (D : DerJ) : ∃ g : F4, rhoD g D = -D := by
  obtain ⟨g, -, γ, -, h⟩ := exists_torus D
  refine ⟨g⁻¹ * γ * g, ?_⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h, map_neg,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- **Remark 8.2**: an odd `F₄`-invariant function on `f₄` is zero. In particular there is no
invariant cubic form on `f₄`. -/
theorem odd_invariant_eq_zero {p : DerJ → ℝ} (h : ∀ g D, p (rhoD g D) = p D)
    (ho : ∀ D, p (-D) = -p D) : p = 0 := by
  funext D
  obtain ⟨g, hg⟩ := exists_conj_neg D
  have h1 := h g D
  rw [hg, ho] at h1
  change p D = 0
  linarith

/-- An odd equivariant map from `f₄` to the Albert algebra is zero. -/
theorem odd_equivariant_eq_zero {c : DerJ → J} (h : ∀ g D, c (rhoD g D) = g (c D))
    (ho : ∀ D, c (-D) = -c D) : c = 0 := by
  funext D
  obtain ⟨g, hT, γ, hγ, h1⟩ := exists_torus D
  have h2 : c (rhoD g D) = diag (c (rhoD g D)).dg := eq_diag_of_tor fun t => by rw [← h, hT]
  have h3 : c (rhoD g D) = -c (rhoD g D) := by
    have h4 : c (rhoD γ (rhoD g D)) = c (rhoD g D) := by rw [h γ, h2, hγ]
    rw [← ho, ← h1, h4]
  have h4 : c (rhoD g D) = 0 := by
    have h5 : (2 : ℝ) • c (rhoD g D) = 0 := by rw [two_smul]; nth_rw 2 [h3]; exact add_neg_cancel _
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  rw [h] at h4
  exact F4.injective g (h4.trans (F4.map_zero g).symm)

end TripleCoincidence
