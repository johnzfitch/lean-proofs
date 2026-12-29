/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.3 for pairs, on the level of the group, and Theorem 6.15(1).

A pair `(q, K)` is called generic here if the nine elements `e, q, q², K, K², q K, q² K, q K²,
q² K²` are linearly independent. The generic pairs form an open dense set whose complement has
measure zero. For a generic pair in the standard copy of `H₃(ℂ)` these elements span the copy, so
an automorphism that fixes the pair fixes the copy. On the orthogonal complement `M₃(ℂ)` it
commutes with the left multiplications by all complex matrices; so it is a right multiplication,
and the formula for the squares puts the factor in `SU(3)`. This is a proof different from the
chain `Spin(8) ⊃ Spin(7) ⊃ G₂ ⊃ SU(3)` of the paper.
-/
import AlbertPairChannels.PairCopy
import AlbertPairChannels.Generic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Analytic.Linear

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-! ### Generic pairs -/

/-- The nine elements `e, q, q², K, K², q K, q² K, q K², q² K²`. -/
noncomputable def nineWords (q K : J) : Fin 9 → J :=
  ![1, q, q * q, K, K * K, q * K, (q * q) * K, q * (K * K), (q * q) * (K * K)]

/-- A pair is generic if its nine words are linearly independent. -/
def IsGeneric (q K : J) : Prop := LinearIndependent ℝ (nineWords q K)

lemma nineWords_map (g : F4) (q K : J) : nineWords (g q) (g K) = fun i => g (nineWords q K i) := by
  funext i
  fin_cases i <;> simp [nineWords, F4.map_mul, F4.map_one]

lemma isGeneric_map (g : F4) {q K : J} : IsGeneric (g q) (g K) ↔ IsGeneric q K := by
  rw [IsGeneric, nineWords_map]
  exact g.1.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.2 g.1.injective)

lemma an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → J} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun y => f y * g y) x :=
  (mulC.analyticAt_bilinear (f x, g x)).comp₂ hf hg

lemma nineWords_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → J}
    {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (i : Fin 9) :
    AnalyticAt ℝ (fun y => nineWords (f y) (g y) i) x := by
  have h1 := an_mul hf hf
  have h2 := an_mul hg hg
  fin_cases i
  exacts [analyticAt_const, hf, h1, hg, h2, an_mul hf hg, an_mul h1 hg, an_mul hf h2, an_mul h1 h2]

/-- The Gram determinant of the nine words. -/
noncomputable def gramDet (p : J × J) : ℝ := (Matrix.gram ℝ (nineWords p.1 p.2)).det

lemma gramDet_ne_zero {p : J × J} : gramDet p ≠ 0 ↔ IsGeneric p.1 p.2 :=
  Matrix.det_gram_ne_zero_iff_linearIndependent

lemma gramDet_analytic : AnalyticOnNhd ℝ gramDet Set.univ := fun p _ => by
  have h : gramDet = fun p : J × J => ∑ σ : Equiv.Perm (Fin 9), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, ⟪nineWords p.1 p.2 (σ i), nineWords p.1 p.2 i⟫ := by
    funext p; rw [gramDet, Matrix.det_apply']; rfl
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  exact ((innerSL ℝ).analyticAt_bilinear _).comp₂
    (nineWords_analytic analyticAt_fst analyticAt_snd _)
    (nineWords_analytic analyticAt_fst analyticAt_snd _)

/-- The matrix `[[0, 1, -i], [1, 0, 1], [i, 1, 0]]`. -/
noncomputable def wit : M3 := !![0, 1, -Complex.I; 1, 0, 1; Complex.I, 1, 0]

lemma wit_herm : wit.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wit]

lemma phi_one : phi (1 : M3) = 1 := by
  refine J.ext (fun k => by simp) fun k => ?_
  rw [en_phi, en_one, one_apply_ne ((by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k), oc_zero]

/-- The nine words of two hermitian matrices. -/
noncomputable def matWords (a b : M3) : Fin 9 → M3 :=
  ![1, a, a * a, b, b * b, (1 / 2 : ℝ) • (a * b + b * a),
    (1 / 2 : ℝ) • ((a * a) * b + b * (a * a)), (1 / 2 : ℝ) • (a * (b * b) + (b * b) * a),
    (1 / 2 : ℝ) • ((a * a) * (b * b) + (b * b) * (a * a))]

lemma matWords_herm {a b : M3} (ha : a.IsHermitian) (hb : b.IsHermitian) (i : Fin 9) :
    (matWords a b i).IsHermitian := by
  have h1 := herm_sq ha
  have h2 := herm_sq hb
  fin_cases i
  exacts [herm_one, ha, h1, hb, h2, herm_jordan ha hb, herm_jordan h1 hb, herm_jordan ha h2,
    herm_jordan h1 h2]

lemma nineWords_phi {a b : M3} (ha : a.IsHermitian) (hb : b.IsHermitian) (i : Fin 9) :
    nineWords (phi a) (phi b) i = phi (matWords a b i) := by
  have h1 := herm_sq ha
  have h2 := herm_sq hb
  have h : ∀ {r : M3}, r.IsHermitian → phi r * phi r = phi (r * r) := fun {r} hr => by
    have : (1 / 2 : ℝ) • (r * r + r * r) = r * r := by module
    rw [phi_mul hr hr, this]
  fin_cases i
  · exact phi_one.symm
  · rfl
  · exact h ha
  · rfl
  · exact h hb
  · exact phi_mul ha hb
  · change (phi a * phi a) * phi b = _
    rw [h ha]; exact phi_mul h1 hb
  · change phi a * (phi b * phi b) = _
    rw [h hb]; exact phi_mul ha h2
  · change (phi a * phi a) * (phi b * phi b) = _
    rw [h hb, h ha]; exact phi_mul h1 h2

/-- A pair in the copy is generic if the nine words of the two matrices are independent. -/
lemma isGeneric_phi {a b : M3} (ha : a.IsHermitian) (hb : b.IsHermitian) :
    IsGeneric (phi a) (phi b) ↔ ∀ c : Fin 9 → ℝ, ∑ i, c i • matWords a b i = 0 → c = 0 := by
  rw [IsGeneric, Fintype.linearIndependent_iff]
  refine forall_congr' fun c => ?_
  have h1 : ∑ i, c i • nineWords (phi a) (phi b) i = phi (∑ i, c i • matWords a b i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [nineWords_phi ha hb, map_smul]
  have h2 : (∑ i, c i • matWords a b i).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => herm_rsmul _ (matWords_herm ha hb i)
  have h3 : phi (∑ i, c i • matWords a b i) = 0 ↔ ∑ i, c i • matWords a b i = 0 := by
    refine ⟨fun h => phi_injective h2 (by simp [Matrix.IsHermitian]) (by rw [h, map_zero]),
      fun h => by rw [h, map_zero]⟩
  rw [h1, h3]
  exact imp_congr_right fun _ => funext_iff.symm

lemma diag_eq_phi (d : Fin 3 → ℝ) : diag d = phi (diagonal fun i => (d i : ℂ)) := by
  refine J.ext (fun k => by simp) fun k => ?_
  rw [en_diag, en_phi, diagonal_apply_ne _ ((by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k), oc_zero]

lemma herm_diagonal (d : Fin 3 → ℝ) : (diagonal fun i => (d i : ℂ) : M3).IsHermitian := by
  rw [Matrix.IsHermitian, diagonal_conjTranspose]
  congr 1; funext i; simp

/-- An example of a generic pair. -/
lemma isGeneric_witness : IsGeneric (diag ![1, 0, -1]) (phi wit) := by
  rw [diag_eq_phi, isGeneric_phi (herm_diagonal _) wit_herm]
  intro c hc
  have h := fun i j => congrFun (congrFun hc i) j
  have h00 := congrArg Complex.re (h 0 0)
  have h11 := congrArg Complex.re (h 1 1)
  have h22 := congrArg Complex.re (h 2 2)
  have h01 := congrArg Complex.re (h 0 1)
  have h01' := congrArg Complex.im (h 0 1)
  have h02 := congrArg Complex.re (h 0 2)
  have h02' := congrArg Complex.im (h 0 2)
  have h12 := congrArg Complex.re (h 1 2)
  have h12' := congrArg Complex.im (h 1 2)
  simp only [Fin.sum_univ_succ, matWords, wit] at h00 h11 h22 h01 h01' h02 h02' h12 h12'
  simp [Matrix.mul_apply, Fin.sum_univ_three, vecMul_diagonal]
    at h00 h11 h22 h01 h01' h02 h02' h12 h12'
  have c3 : c 3 = 0 := by linarith
  have c4 : c 4 = 0 := by linarith
  have c5 : c 5 = 0 := by linarith
  have c6 : c 6 = 0 := by linarith
  have c7 : c 7 = 0 := by linarith
  have c8 : c 8 = 0 := by linarith
  have c0 : c 0 = 0 := by linarith
  have c1 : c 1 = 0 := by linarith
  have c2 : c 2 = 0 := by linarith
  funext i; fin_cases i <;> assumption

/-- Theorem 6.3: the generic pairs form an open dense subset of `J × J` whose complement has measure
zero. -/
theorem generic_open_dense : IsOpen {p : J × J | IsGeneric p.1 p.2} ∧
    Dense {p : J × J | IsGeneric p.1 p.2} := by
  have h := gramDet_ne_zero (p := (diag ![1, 0, -1], phi wit)).2 isGeneric_witness
  simp only [← gramDet_ne_zero]
  exact ⟨isOpen_ne_zero gramDet_analytic, dense_ne_zero gramDet_analytic h⟩

theorem generic_ae [MeasurableSpace (J × J)] [BorelSpace (J × J)]
    (μ : MeasureTheory.Measure (J × J)) [μ.IsAddHaarMeasure] :
    μ {p | ¬ IsGeneric p.1 p.2} = 0 := by
  have h := gramDet_ne_zero (p := (diag ![1, 0, -1], phi wit)).2 isGeneric_witness
  simp only [← gramDet_ne_zero, not_not]
  exact measure_zeros gramDet_analytic h μ

/-! ### The copy of `H₃(ℂ)` as a subspace -/

/-- The standard copy of `H₃(ℂ)` in `J`. -/
noncomputable def HC : Submodule ℝ J := LinearMap.ker mp

lemma mem_HC {x : J} : x ∈ HC ↔ mp x = 0 := LinearMap.mem_ker

lemma phi_mem_HC (y : M3) : phi y ∈ HC := mp_phi y

lemma mul_mem_HC {x y : J} (hx : x ∈ HC) (hy : y ∈ HC) : x * y ∈ HC := by
  rw [mem_HC] at *
  rw [eq_phi hx, eq_phi hy, phi_mul (yp_herm x) (yp_herm y), mp_phi]

lemma one_mem_HC : (1 : J) ∈ HC := by rw [← diag_one]; exact mp_diag _

lemma finrank_HC : Module.finrank ℝ HC = 9 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker mp
  have h2 : LinearMap.range mp = ⊤ := LinearMap.range_eq_top.2 fun m => ⟨psi m, mp_psi m⟩
  have h3 : Module.finrank ℝ M3 = 18 := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex]; simp
  rw [h2, finrank_top, h3, finrank_J] at h1
  change 18 + Module.finrank ℝ HC = 27 at h1
  omega

lemma nineWords_mem_HC {q K : J} (hq : q ∈ HC) (hK : K ∈ HC) (i : Fin 9) :
    nineWords q K i ∈ HC := by
  have h1 := mul_mem_HC hq hq
  have h2 := mul_mem_HC hK hK
  fin_cases i
  exacts [one_mem_HC, hq, h1, hK, h2, mul_mem_HC hq hK, mul_mem_HC h1 hK, mul_mem_HC hq h2,
    mul_mem_HC h1 h2]

/-- The nine words of a generic pair in the copy span the copy. -/
lemma span_nineWords {q K : J} (hq : q ∈ HC) (hK : K ∈ HC) (h : IsGeneric q K) :
    Submodule.span ℝ (Set.range (nineWords q K)) = HC := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact nineWords_mem_HC hq hK i
  · rw [finrank_span_eq_card h, finrank_HC]; rfl

/-! ### The automorphisms that fix the copy -/

lemma inner_phi_psi (y m : M3) : ⟪phi y, psi m⟫ = 0 := by
  rw [inner_coord]; simp [inn_oc]

/-- The multiplication by `i` is a sum of products of hermitian matrices. -/
lemma I_smul_one_eq : (Complex.I • (1 : M3)) =
    !![0, 1, 0; 1, 0, 0; 0, 0, 0] * !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] *
      !![1, 0, 0; 0, 0, 0; 0, 0, 0] +
    !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] * !![0, 1, 0; 1, 0, 0; 0, 0, 0] *
      !![0, 0, 0; 0, 1, 0; 0, 0, 0] +
    !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0] * !![0, 0, 0; 0, 0, 1; 0, 1, 0] *
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A real linear map of `M₃(ℂ)` that commutes with the left multiplications by hermitian matrices
is a right multiplication. -/
lemma right_mul_of_commute {T : M3 →ₗ[ℝ] M3}
    (h : ∀ z : M3, z.IsHermitian → ∀ m, T (z * m) = z * T m) (m : M3) : T m = m * T 1 := by
  have hI : ∀ m, T (Complex.I • m) = Complex.I • T m := by
    intro m
    have e : ∀ m : M3, Complex.I • m = (Complex.I • (1 : M3)) * m := fun m => by
      rw [smul_mul_assoc, one_mul]
    rw [e m, e (T m), I_smul_one_eq]
    simp only [add_mul, map_add, mul_assoc]
    have hh : ∀ a b c : M3, a.IsHermitian → b.IsHermitian → c.IsHermitian →
        T (a * (b * (c * m))) = a * (b * (c * T m)) := fun a b c ha hb hc => by
      rw [h a ha, h b hb, h c hc]
    congr 1
    · congr 1 <;> refine hh _ _ _ ?_ ?_ ?_ <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp)
    · refine hh _ _ _ ?_ ?_ ?_ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h2 : m = (1 / 2 : ℝ) • (m + mᴴ) +
      Complex.I • ((1 / 2 : ℝ) • (-Complex.I • (m - mᴴ))) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination (1 / 2 * (m i j - star (m j i))) * Complex.I_sq
  have h3 : ((1 / 2 : ℝ) • (m + mᴴ)).IsHermitian :=
    herm_rsmul _ (isHermitian_add_transpose_self m)
  have h4 : ((1 / 2 : ℝ) • (-Complex.I • (m - mᴴ))).IsHermitian := by
    refine herm_rsmul _ ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul]
    rw [← smul_neg, neg_sub]
  obtain ⟨a, ha⟩ : ∃ a, a = (1 / 2 : ℝ) • (m + mᴴ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 / 2 : ℝ) • (-Complex.I • (m - mᴴ)) := ⟨_, rfl⟩
  rw [← ha, ← hb] at h2
  rw [← ha] at h3
  rw [← hb] at h4
  have h5 := h a h3 1
  have h6 := h b h4 1
  rw [mul_one] at h5 h6
  rw [h2, map_add, hI, h5, h6, add_mul, smul_mul_assoc]

/-- An automorphism that fixes every element of the copy of `H₃(ℂ)` is the action of `(1, h)` with
an element `h` of `SU(3)`. -/
theorem fix_HC_iff {f : F4} : (∀ x ∈ HC, f x = x) ↔ ∃ h : SU3, f = act (1, h) := by
  constructor
  swap
  · rintro ⟨h, rfl⟩ x hx; exact mp_eq_zero_iff.1 hx h
  intro hf
  have hphi : ∀ y, f (phi y) = phi y := fun y => hf _ (phi_mem_HC y)
  have h1 : ∀ m, yp (f (psi m)) = 0 := fun m => by
    obtain ⟨y, hy⟩ : ∃ y, y = yp (f (psi m)) := ⟨_, rfl⟩
    have h2 : ⟪phi y, f (psi m)⟫ = 0 := by
      rw [← hphi y, F4.inner_map, inner_phi_psi]
    rw [← phi_add_psi (f (psi m)), ← hy, inner_add_right, inner_phi_psi, add_zero,
      inner_self_eq_zero] at h2
    have h3 := congrArg yp h2
    rwa [yp_phi (by rw [hy]; exact yp_herm _), map_zero, hy] at h3
  let T : M3 →ₗ[ℝ] M3 := mp ∘ₗ f.1.toLinearMap ∘ₗ psi
  have hT : ∀ m, f (psi m) = psi (T m) := fun m => by
    conv_lhs => rw [← phi_add_psi (f (psi m)), h1, map_zero, zero_add]
    rfl
  have h2 : ∀ z : M3, z.IsHermitian → ∀ m, T (z * m) = z * T m := by
    intro z hz m
    have hh : (z.trace • (1 : M3) - zᵀ).IsHermitian :=
      (herm_trace_smul hz herm_one).sub hz.transpose
    have hy : ((z.trace • (1 : M3) - (2 : ℝ) • zᵀ)).IsHermitian :=
      (herm_trace_smul hz herm_one).sub (herm_rsmul _ hz.transpose)
    have h3 := congrArg f (phi_mul_psi hy m)
    rw [F4.map_mul, hphi, hT, hT, phi_mul_psi hy] at h3
    have h4 : (1 / 2 : ℝ) • ((z.trace • (1 : M3) - (2 : ℝ) • zᵀ).trace • (1 : M3) -
        (z.trace • (1 : M3) - (2 : ℝ) • zᵀ)ᵀ) = z := by
      rw [trace_sub, trace_smul, trace_smul, trace_transpose, trace_one, transpose_sub,
        transpose_smul, transpose_smul, transpose_one, transpose_transpose, Fintype.card_fin]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.real_smul]
      push_cast; ring
    rw [← smul_mul_assoc, ← smul_mul_assoc, h4] at h3
    exact psi_injective h3.symm
  have h3 := right_mul_of_commute h2
  obtain ⟨u, hu⟩ : ∃ u, u = T 1 := ⟨_, rfl⟩
  have h4 : u * uᴴ = 1 ∧ uᴴ = adjugate u := by
    have e1 := congrArg f (psi_sq 1)
    rw [F4.map_mul, F4.map_sub, hphi, hT, hT, h3 ((adjugate 1)ᵀ.map conj), ← hu, psi_sq,
      adjugate_one, transpose_one] at e1
    have e2 : ((1 : M3).map conj) = 1 := cj_one
    rw [e2, one_mul, conjTranspose_one, one_mul, trace_one, transpose_one, Fintype.card_fin,
      sub_eq_add_neg (phi _), sub_eq_add_neg (phi _), ← map_neg, ← map_neg] at e1
    have hh : ((u * uᴴ).trace • (1 : M3) - (u * uᴴ)ᵀ).IsHermitian :=
      (herm_trace_smul (herm_mul_conjTranspose u) herm_one).sub
        (herm_mul_conjTranspose u).transpose
    have hh' : (((3 : ℕ) : ℂ) • (1 : M3) - 1).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have e3 := congrArg yp e1
    have e4 := congrArg mp e1
    rw [yp_add_psi hh, yp_add_psi hh'] at e3
    rw [mp_add_psi, mp_add_psi, neg_inj] at e4
    have e5 : (u * uᴴ).trace = 3 := by
      have := congrArg Matrix.trace e3
      simp only [trace_sub, trace_smul, trace_one, trace_transpose, Fintype.card_fin,
        smul_eq_mul] at this
      push_cast at this
      linear_combination (1 / 2) * this
    constructor
    · rw [e5] at e3
      have := sub_right_injective e3
      rwa [← transpose_one, transpose_inj] at this
    · conv_lhs => rw [← e4]
      change (cj (adjugate u)ᵀ)ᴴ = _
      rw [conjTranspose_cj, transpose_transpose]
  have h5 : u.det = 1 := by
    have h6 := mul_adjugate u
    rw [← h4.2, h4.1] at h6
    have h7 := congrFun (congrFun h6 0) 0
    simpa using h7.symm
  have h6 : uᴴ ∈ specialUnitaryGroup (Fin 3) ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
    · rw [star_eq_conjTranspose, conjTranspose_conjTranspose]; exact h4.1
    · rw [det_conjTranspose, h5, star_one]
  refine ⟨⟨uᴴ, h6⟩, F4.ext fun x => ?_⟩
  rw [act_apply]
  conv_lhs => rw [← phi_add_psi x]
  rw [F4.map_add, hphi, hT, h3]
  change _ = phi (1 * yp x * (1 : M3)ᴴ) + psi (cj 1 * mp x * uᴴᴴ)
  rw [conjTranspose_one, one_mul, mul_one, cj_one, one_mul, conjTranspose_conjTranspose, hu]

/-! ### The stabilizer of a generic pair -/

/-- The stabilizer of a pair in `F₄`. -/
def stabPair (q K : J) : Subgroup F4 where
  carrier := {f | f q = q ∧ f K = K}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {f g} hf hg := by
    refine ⟨?_, ?_⟩
    · rw [F4.mul_apply, hg.1, hf.1]
    · rw [F4.mul_apply, hg.2, hf.2]
  inv_mem' {f} hf := by
    refine ⟨?_, ?_⟩
    · nth_rw 1 [← hf.1]; rw [F4.inv_apply]
    · nth_rw 1 [← hf.2]; rw [F4.inv_apply]

lemma mem_stabPair {q K : J} {f : F4} : f ∈ stabPair q K ↔ f q = q ∧ f K = K := Iff.rfl

/-- For a generic pair in the copy the stabilizer is the second factor of `SU(3) × SU(3)`. -/
theorem stabPair_copy {q K : J} (hq : q ∈ HC) (hK : K ∈ HC) (h : IsGeneric q K) {f : F4} :
    f ∈ stabPair q K ↔ ∃ h : SU3, f = act (1, h) := by
  rw [← fix_HC_iff, mem_stabPair]
  constructor
  · intro hf x hx
    rw [← span_nineWords hq hK h] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have := congrFun (nineWords_map f q K) i
      rw [hf.1, hf.2] at this
      exact this.symm
    | zero => exact F4.map_zero _
    | add x y _ _ h1 h2 => rw [F4.map_add, h1, h2]
    | smul r x _ h1 => rw [F4.map_smul, h1]
  · intro hf; exact ⟨hf q hq, hf K hK⟩

lemma act_right_injective : Function.Injective fun h : SU3 => act (1, h) := fun h h' e => by
  have h1 := congrArg (fun f : F4 => f (psi 1)) e
  simp only [act_psi] at h1
  have h2 := psi_injective h1
  change cj 1 * 1 * (h : M3)ᴴ = cj 1 * 1 * (h' : M3)ᴴ at h2
  rw [cj_one, one_mul, one_mul, one_mul] at h2
  exact Subtype.ext (conjTranspose_injective h2)

/-- Theorem 6.3 for pairs: the stabilizer of a generic pair in `F₄` is isomorphic to `SU(3)`. More
exactly, an automorphism `g` moves the pair into the standard copy of `H₃(ℂ)`, and the stabilizer
is conjugate by `g` to the second factor of `SU(3) × SU(3)`. -/
theorem generic_stabilizer {q K : J} (h : IsGeneric q K) :
    (∃ g : F4, g q ∈ HC ∧ g K ∈ HC ∧
      ∀ f, f ∈ stabPair q K ↔ ∃ h : SU3, f = g⁻¹ * act (1, h) * g) ∧
    Nonempty (SU3 ≃* stabPair q K) := by
  obtain ⟨g, -, h1, h2⟩ := exists_pair_copy q K
  have h3 : ∀ f, f ∈ stabPair q K ↔ ∃ h : SU3, f = g⁻¹ * act (1, h) * g := fun f => by
    have e : f ∈ stabPair q K ↔ g * f * g⁻¹ ∈ stabPair (g q) (g K) := by
      simp only [mem_stabPair, F4.mul_apply, F4.inv_apply]
      exact ⟨fun h => ⟨by rw [h.1], by rw [h.2]⟩, fun h => ⟨F4.injective g h.1, F4.injective g h.2⟩⟩
    rw [e, stabPair_copy h1 h2 ((isGeneric_map g).2 h)]
    refine exists_congr fun h => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h]; group
    · rw [h]; group
  let F : SU3 →* stabPair q K :=
    { toFun := fun h => ⟨g⁻¹ * act (1, h) * g, (h3 _).2 ⟨h, rfl⟩⟩
      map_one' := Subtype.ext (by
        change g⁻¹ * act (1, 1) * g = 1
        rw [show act (1, 1) = 1 from map_one act]; group)
      map_mul' := fun a b => Subtype.ext (by
        change g⁻¹ * act (1, a * b) * g = (g⁻¹ * act (1, a) * g) * (g⁻¹ * act (1, b) * g)
        have : act (1, a * b) = act (1, a) * act (1, b) := by
          rw [← map_mul, Prod.mk_mul_mk, one_mul]
        rw [this]; group) }
  refine ⟨⟨g, h1, h2, h3⟩, ⟨MulEquiv.ofBijective F ⟨fun a b hab => ?_, fun f => ?_⟩⟩⟩
  · have := congrArg Subtype.val hab
    change g⁻¹ * act (1, a) * g = g⁻¹ * act (1, b) * g at this
    exact act_right_injective (mul_left_cancel (mul_right_cancel this))
  · obtain ⟨h, hh⟩ := (h3 f.1).1 f.2
    exact ⟨h, Subtype.ext hh.symm⟩

end AlbertPairChannels
