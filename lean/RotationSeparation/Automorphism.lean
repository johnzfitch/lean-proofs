/-
"How many points can a rotation separate?", the automorphisms of `H₃(K)`: they fix the identity
matrix, preserve the trace and the inner product, and act on the trace-free part `V`; the defect of
an automorphism (Definition 1.1).

That an automorphism keeps the trace is proved as in the literature: the operator `x ↦ a ∘ x` has
the trace `(d + 1) tr a`, and an automorphism conjugates it to the operator of the image of `a`.
-/
import RotationSeparation.Jordan
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RotationSeparation

open Quaternion Oct Finset

variable {K : Alg}

/-! ### Products in coordinates -/

lemma ofR_mul (r : ℝ) (x : Oct) : ofR r * x = r • x := by
  ext1
  · simp [Quaternion.coe_mul_eq_smul]
  · simp [Quaternion.mul_coe_eq_smul]

lemma mul_ofR (r : ℝ) (x : Oct) : x * ofR r = r • x := by
  ext1
  · simp [Quaternion.mul_coe_eq_smul]
  · simp [Quaternion.mul_coe_eq_smul]

lemma ofR_add (r s : ℝ) : ofR r + ofR s = ofR (r + s) := by ext1 <;> simp

lemma ofR_smul (r s : ℝ) : r • ofR s = ofR (r * s) := by
  ext1
  · simp [Quaternion.smul_coe]
  · simp

lemma ofR_inj {r s : ℝ} (h : ofR r = ofR s) : r = s := by
  have := congrArg Oct.re h; simpa using this

lemma oct_star_smul (r : ℝ) (x : Oct) : star (r • x) = r • star x := by ext1 <;> simp

lemma normSq_star (x : Oct) : normSq (star x) = normSq x := by simp [Oct.normSq]

lemma star_mul_self' (x : Oct) : star x * x = ofR (normSq x) := by
  have h := mul_star_self (star x)
  rw [star_star, normSq_star] at h; exact h

lemma mul_star_self' (x : Oct) : x * star x = ofR (normSq x) := mul_star_self x

lemma lit_congr {d d' : Fin 3 → ℝ} {o o' : Fin 3 → Oct} (hd : ∀ i, d i = d' i)
    (ho : ∀ i, o i = o' i) : lit d o = lit d' o' := by rw [funext hd, funext ho]

lemma lit_inj {d d' : Fin 3 → ℝ} {o o' : Fin 3 → Oct} (h : lit d o = lit d' o') :
    d = d' ∧ o = o' := by
  refine ⟨by rw [← dg_lit d o, h, dg_lit], funext fun k => ?_⟩
  rw [← lit_entry d o k, h, lit_entry]

/-- The square of a Hermitian matrix. -/
lemma sq_lit (d : Fin 3 → ℝ) (o : Fin 3 → Oct) : lit d o * lit d o =
    lit (fun k => d k ^ 2 + normSq (o (k + 1)) + normSq (o (k + 2)))
      (fun k => (d (k + 1) + d (k + 2)) • o k + star (o (k + 1) * o (k + 2))) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [lit, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val, Fin.isValue, Fin.reduceAdd, ofR_mul,
      mul_ofR, star_mul_self', mul_star_self', star_mul, star_star, star_add, ofR_smul, ofR_add,
      add_smul, zero_add, oct_star_smul] <;>
    first
    | (refine congrArg ofR ?_; ring)
    | abel

/-- The entry opposite to `k` of a product of Hermitian matrices. -/
lemma mul_lit_entry (d d' : Fin 3 → ℝ) (o o' : Fin 3 → Oct) (k : Fin 3) :
    (lit d o * lit d' o') (k + 1) (k + 2) =
      d (k + 1) • o' k + d' (k + 2) • o k + star (o (k + 2)) * star (o' (k + 1)) := by
  fin_cases k <;>
    simp only [lit, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val, Fin.isValue, Fin.reduceAdd, ofR_mul,
      mul_ofR, zero_add] <;> abel

/-- The trace, a real number. -/
def tr (x : M3O) : ℝ := x.trace.re

lemma tr_eq (x : M3O) : tr x = ∑ i, dg x i := by
  simp [tr, Matrix.trace, dg, Fin.sum_univ_three]

/-- The trace of a Hermitian matrix is real. -/
lemma trace_eq_ofR {x : M3O} (hx : x.conjTranspose = x) : x.trace = ofR (tr x) := by
  rw [tr_eq, Matrix.trace, ← lit_eq hx, dg_lit]
  simp only [lit, Fin.sum_univ_three, Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val', ofR_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]

/-- The inner product `⟨x, y⟩ = tr (x ∘ y)`. -/
noncomputable def ip (x y : M3O) : ℝ := tr (jmul x y)

/-- The inner product of octonions, `Re (a b̄)`. -/
noncomputable def inn (a b : Oct) : ℝ := ∑ s, (cpt s a * (starRingEnd ℂ) (cpt s b)).re

lemma re_mul_star (a b : Oct) : (a * star b).re = inn a b := by
  simp only [inn, Fin.sum_univ_four, cpt, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Oct.re_def, fst_mul, fst_star, snd_star, Quaternion.re_sub, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

lemma re_star_mul (a b : Oct) : (star a * b).re = inn a b := by
  simp only [inn, Fin.sum_univ_four, cpt, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Oct.re_def, fst_mul, fst_star, snd_star, Quaternion.re_sub, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

lemma inn_comm (a b : Oct) : inn a b = inn b a := by
  refine sum_congr rfl fun s _ => ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma inn_self (a : Oct) : inn a a = normSq a := by
  rw [← re_mul_star, mul_star_self']; simp

lemma re_add (a b : Oct) : (a + b).re = a.re + b.re := by simp

lemma tr_mul_lit (d d' : Fin 3 → ℝ) (o o' : Fin 3 → Oct) :
    tr (lit d o * lit d' o') = ∑ i, d i * d' i + 2 * ∑ k, inn (o k) (o' k) := by
  rw [tr_eq]
  simp only [dg, lit, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, re_add,
    ofR_mul, re_mul_star, re_star_mul]
  simp
  ring

lemma tr_add (x y : M3O) : tr (x + y) = tr x + tr y := by simp [tr]
lemma tr_smul (r : ℝ) (x : M3O) : tr (r • x) = r * tr x := by simp [tr]

/-- The inner product in coordinates. -/
lemma ip_eq {x y : M3O} (hx : x.conjTranspose = x) (hy : y.conjTranspose = y) :
    ip x y = ∑ i, dg x i * dg y i + 2 * ∑ w, (co w x * (starRingEnd ℂ) (co w y)).re := by
  have h : ip x y = ∑ i, dg x i * dg y i +
      2 * ∑ k : Fin 3, inn (x (k + 1) (k + 2)) (y (k + 1) (k + 2)) := by
    conv_lhs => rw [← lit_eq hx, ← lit_eq hy]
    rw [ip, jmul, tr_smul, tr_add, tr_mul_lit, tr_mul_lit]
    simp only [inn_comm (y _ _), mul_comm (dg y _)]
    ring
  rw [h, Fintype.sum_prod_type]
  rfl

/-! ### Automorphisms -/

/-- The Jordan product of `H₃(K)`. -/
noncomputable def Jm (x y : H3 K) : H3 K := ⟨jmul x.1 y.1, jmul_mem x.2 y.2⟩

lemma Jm_comm (x y : H3 K) : Jm x y = Jm y x := Subtype.ext (jmul_comm _ _)

/-- The automorphism group of the Jordan algebra `H₃(K)`. -/
noncomputable def AutJ (K : Alg) : Subgroup (H3 K ≃ₗ[ℝ] H3 K) where
  carrier := {g | ∀ x y, g (Jm x y) = Jm (g x) (g y)}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x y := by
    change g (h (Jm x y)) = Jm (g (h x)) (g (h y))
    rw [hh, hg]
  inv_mem' {g} hg x y := by
    change g.symm (Jm x y) = Jm (g.symm x) (g.symm y)
    rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- An automorphism as a map. -/
noncomputable instance : CoeFun (AutJ K) fun _ => H3 K → H3 K := ⟨fun g => g.1⟩

lemma AutJ.map_Jm (g : AutJ K) (x y : H3 K) : g (Jm x y) = Jm (g x) (g y) := g.2 x y
lemma AutJ.mul_apply (g h : AutJ K) (x : H3 K) : (g * h) x = g (h x) := rfl
lemma AutJ.one_apply (x : H3 K) : (1 : AutJ K) x = x := rfl
lemma AutJ.inv_apply (g : AutJ K) (x : H3 K) : g⁻¹ (g x) = x := g.1.symm_apply_apply x
lemma AutJ.apply_inv (g : AutJ K) (x : H3 K) : g (g⁻¹ x) = x := g.1.apply_symm_apply x
lemma AutJ.map_add (g : AutJ K) (x y : H3 K) : g (x + y) = g x + g y := g.1.map_add x y
lemma AutJ.map_sub (g : AutJ K) (x y : H3 K) : g (x - y) = g x - g y := g.1.map_sub x y
lemma AutJ.map_smul (g : AutJ K) (r : ℝ) (x : H3 K) : g (r • x) = r • g x := g.1.map_smul r x

/-- The operator `x ↦ a ∘ x`. -/
noncomputable def Lop (a : H3 K) : H3 K →ₗ[ℝ] H3 K where
  toFun x := Jm a x
  map_add' x y := Subtype.ext (by
    change jmul a.1 (x.1 + y.1) = jmul a.1 x.1 + jmul a.1 y.1
    simp only [jmul, mul_add, add_mul, ← smul_add]; congr 1; abel)
  map_smul' r x := Subtype.ext (by
    change jmul a.1 (r • x.1) = r • jmul a.1 x.1
    have h1 : a.1 * (r • x.1) = r • (a.1 * x.1) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_sum]
      refine sum_congr rfl fun l _ => ?_
      ext1 <;> simp [smul_sub, smul_add]
    have h2 : (r • x.1) * a.1 = r • (x.1 * a.1) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_sum]
      refine sum_congr rfl fun l _ => ?_
      ext1 <;> simp [smul_sub, smul_add]
    rw [jmul, h1, h2, ← smul_add, smul_comm, jmul])

lemma jmul_diag (x : M3O) (hx : x.conjTranspose = x) (i : Fin 3) :
    dg (jmul x (bld (Pi.single i 1) 0)) i = dg x i := by
  conv_lhs => rw [← lit_eq hx]
  have h0 : bld (Pi.single i 1) 0 = lit (Pi.single i 1) 0 := rfl
  rw [h0, jmul, dg_smul, dg_add]
  fin_cases i <;> simp [dg, lit, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma jmul_plane (x : M3O) (hx : x.conjTranspose = x) (w : Pl) (ζ : ℂ) :
    co w (jmul x (bld 0 (Pi.single w ζ))) = ((dg x (w.1 + 1) + dg x (w.1 + 2)) / 2 : ℝ) • ζ := by
  obtain ⟨k, s⟩ := w
  set o : Fin 3 → Oct := fun l => oct fun r => (Pi.single (k, s) ζ : Pl → ℂ) (l, r) with ho
  have h0 : bld 0 (Pi.single (k, s) ζ) = lit 0 o := rfl
  have h1 : ∀ l, l ≠ k → o l = 0 := fun l hl => by
    rw [← oct_zero, ho]
    refine congrArg oct (funext fun r => Pi.single_eq_of_ne ?_ _)
    exact fun h => hl (congrArg Prod.fst h)
  have h2 : cpt s (o k) = ζ := by rw [ho, cpt_oct, Pi.single_eq_same]
  have k1 : k + 1 ≠ k := (by decide : ∀ k : Fin 3, k + 1 ≠ k) k
  have k2 : k + 2 ≠ k := (by decide : ∀ k : Fin 3, k + 2 ≠ k) k
  have e : jmul x (lit 0 o) (k + 1) (k + 2) = ((dg x (k + 1) + dg x (k + 2)) / 2) • o k := by
    conv_lhs => rw [← lit_eq hx]
    rw [jmul, Matrix.smul_apply, Matrix.add_apply, mul_lit_entry, mul_lit_entry, h1 _ k1, h1 _ k2]
    simp only [Pi.zero_apply, zero_smul, star_zero, mul_zero, zero_mul, add_zero, zero_add,
      ← add_smul, smul_smul]
    congr 1; ring
  rw [co, h0]
  change cpt s (jmul x (lit 0 o) (k + 1) (k + 2)) = _
  rw [e, cpt_smul, h2]

/-- The operator `x ↦ a ∘ x` has the trace `(d + 1) tr a`. -/
lemma trace_Lop (a : H3 K) : LinearMap.trace ℝ (H3 K) (Lop a) = (K.d + 1) * tr a.1 := by
  rw [trace_eq_coords]
  have h1 : ∀ i, dg (Lop a (unitD K i)).1 i = dg a.1 i := fun i => jmul_diag a.1 a.2.1 i
  have h2 : ∀ w : planes K, (co w.1 (Lop a (unitP w 1)).1).re +
      (co w.1 (Lop a (unitP w Complex.I)).1).im = dg a.1 (w.1.1 + 1) + dg a.1 (w.1.1 + 2) := by
    intro w
    have h3 := jmul_plane a.1 a.2.1 w.1 1
    have h4 := jmul_plane a.1 a.2.1 w.1 Complex.I
    change (co w.1 (jmul a.1 (bld 0 (Pi.single w.1 1)))).re +
      (co w.1 (jmul a.1 (bld 0 (Pi.single w.1 Complex.I)))).im = _
    rw [h3, h4]; simp
  simp only [h1, h2]
  rw [← tr_eq, sum_coe_sort (planes K) fun w : Pl => dg a.1 (w.1 + 1) + dg a.1 (w.1 + 2)]
  have h5 : ∑ w ∈ planes K, (dg a.1 (w.1 + 1) + dg a.1 (w.1 + 2)) = K.d * tr a.1 := by
    have h6 : planes K = univ ×ˢ (univ.filter fun s : Fin 4 => s.val < K.h) := by
      ext ⟨k, s⟩; simp [planes]
    rw [h6, sum_product]
    simp only [sum_const, ← smul_sum]
    have h7 : #(univ.filter fun s : Fin 4 => s.val < K.h) = K.h := by cases K <;> rfl
    rw [h7, tr_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.reduceAdd, zero_add, nsmul_eq_mul, Alg.d]
    push_cast; ring
  rw [h5]; ring

/-- An automorphism of `H₃(K)` preserves the trace. -/
theorem AutJ.tr_map (g : AutJ K) (x : H3 K) : tr (g x).1 = tr x.1 := by
  have h : Lop (g x) = (g.1 : H3 K →ₗ[ℝ] H3 K) ∘ₗ Lop x ∘ₗ (g.1.symm : H3 K →ₗ[ℝ] H3 K) := by
    refine LinearMap.ext fun y => ?_
    change Jm (g x) y = g (Jm x (g.1.symm y))
    rw [AutJ.map_Jm g]; congr 1; exact (g.1.apply_symm_apply y).symm
  have h1 : LinearMap.trace ℝ (H3 K) (Lop (g x)) = LinearMap.trace ℝ (H3 K) (Lop x) := by
    rw [h]; exact LinearMap.trace_conj' (Lop x) g.1
  rw [trace_Lop, trace_Lop] at h1
  exact mul_left_cancel₀ (by positivity : ((K.d : ℝ) + 1) ≠ 0) h1

/-- An automorphism of `H₃(K)` preserves the inner product. -/
theorem AutJ.ip_map (g : AutJ K) (x y : H3 K) : ip (g x).1 (g y).1 = ip x.1 y.1 := by
  have := AutJ.tr_map g (Jm x y)
  rw [AutJ.map_Jm g] at this; exact this

/-- The identity matrix. -/
noncomputable def oneJ (K : Alg) : H3 K := elt (fun _ => 1) 0 fun _ _ => rfl

lemma oneJ_val (K : Alg) : (oneJ K).1 = 1 := by
  change lit (fun _ => 1) 0 = 1
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [lit] <;> rfl

lemma one_Jm (x : H3 K) : Jm (oneJ K) x = x := by
  refine Subtype.ext ?_
  change (1 / 2 : ℝ) • ((oneJ K).1 * x.1 + x.1 * (oneJ K).1) = x.1
  have h : ∀ a : Oct, 1 * a = a ∧ a * 1 = a := fun a => by constructor <;> ext1 <;> simp
  have h1 : (1 : M3O) * x.1 = x.1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, sum_eq_single i]
    · rw [Matrix.one_apply_eq, (h _).1]
    · intro l _ hl; rw [Matrix.one_apply_ne hl.symm, zero_mul]
    · simp
  have h2 : x.1 * (1 : M3O) = x.1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, sum_eq_single j]
    · rw [Matrix.one_apply_eq, (h _).2]
    · intro l _ hl; rw [Matrix.one_apply_ne hl, mul_zero]
    · simp
  rw [oneJ_val, h1, h2, ← two_smul ℝ x.1, smul_smul]; norm_num

/-- An automorphism fixes the identity matrix. -/
theorem AutJ.map_one' (g : AutJ K) : g (oneJ K) = oneJ K := by
  have h : ∀ x, Jm (g (oneJ K)) x = x := fun x => by
    have := AutJ.map_Jm g (oneJ K) (g⁻¹ x)
    rwa [one_Jm, AutJ.apply_inv g, eq_comm] at this
  have h1 := h (oneJ K)
  rwa [Jm_comm, one_Jm] at h1

lemma tr_oneJ (K : Alg) : tr (oneJ K).1 = 3 := by
  rw [tr_eq]; change ∑ i, dg (bld _ _) i = 3; rw [dg_bld]; simp

/-! ### The trace-free part and the defect -/

/-- The trace as a linear functional. -/
noncomputable def trL (K : Alg) : H3 K →ₗ[ℝ] ℝ where
  toFun x := tr x.1
  map_add' _ _ := tr_add _ _
  map_smul' _ _ := tr_smul _ _

/-- `V`, the trace-free part of `H₃(K)`. -/
noncomputable def VJ (K : Alg) : Submodule ℝ (H3 K) := LinearMap.ker (trL K)

lemma mem_VJ {x : H3 K} : x ∈ VJ K ↔ tr x.1 = 0 := Iff.rfl

/-- The action of an automorphism on `V`. -/
noncomputable def onV (g : AutJ K) : VJ K →ₗ[ℝ] VJ K :=
  (g.1 : H3 K →ₗ[ℝ] H3 K).restrict fun x hx => by
    rw [mem_VJ] at hx ⊢
    exact (AutJ.tr_map g x).trans hx

lemma onV_apply (g : AutJ K) (x : VJ K) : (onV g x : H3 K) = g x.1 := rfl

/-- `J = ℝ I ⊕ V`. -/
noncomputable def splitJ (K : Alg) : (ℝ × VJ K) ≃ₗ[ℝ] H3 K where
  toFun p := p.1 • oneJ K + p.2.1
  map_add' p q := by
    change (p.1 + q.1) • oneJ K + (p.2.1 + q.2.1) = _
    rw [add_smul]; abel
  map_smul' r p := by
    change (r * p.1) • oneJ K + r • p.2.1 = r • (p.1 • oneJ K + p.2.1)
    rw [smul_add, smul_smul]
  invFun x := (tr x.1 / 3, ⟨x - (tr x.1 / 3) • oneJ K, by
    change trL K (x - (tr x.1 / 3) • oneJ K) = 0
    rw [map_sub, map_smul]
    change tr x.1 - tr x.1 / 3 * tr (oneJ K).1 = 0
    rw [tr_oneJ]; ring⟩)
  left_inv p := by
    have h : tr (p.1 • oneJ K + p.2.1 : H3 K).1 = p.1 * 3 := by
      change trL K (p.1 • oneJ K + p.2.1) = _
      rw [map_add, map_smul]
      change p.1 * tr (oneJ K).1 + tr p.2.1.1 = _
      rw [tr_oneJ, mem_VJ.1 p.2.2, add_zero]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change tr (p.1 • oneJ K + p.2.1 : H3 K).1 / 3 = p.1
      rw [h]; ring
    · change p.1 • oneJ K + p.2.1 - (tr (p.1 • oneJ K + p.2.1 : H3 K).1 / 3) • oneJ K = p.2.1
      rw [h, mul_div_cancel_right₀ _ three_ne_zero]; abel
  right_inv x := by
    change (tr x.1 / 3) • oneJ K + (x - (tr x.1 / 3) • oneJ K) = x
    abel

instance : Module.Finite ℝ (H3 K) := Module.Finite.equiv (coordEquiv K).symm
instance : Module.Finite ℝ (VJ K) := FiniteDimensional.finiteDimensional_submodule _

/-- `dim V = 3 d + 2`. -/
theorem finrank_VJ (K : Alg) : Module.finrank ℝ (VJ K) = K.n := by
  have h1 := (coordEquiv K).finrank_eq
  have h2 := (splitJ K).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h2
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype] at h1
  simp only [Complex.finrank_real_complex, sum_const, card_univ, Fintype.card_coe,
    smul_eq_mul] at h1
  have h3 := card_planes K
  have h4 : K.n = 3 * K.d + 2 := rfl
  have h5 : K.d = 2 * K.h := rfl
  omega

/-- The trace on `J` is `1` more than the trace on `V`. -/
lemma trace_J (g : AutJ K) :
    LinearMap.trace ℝ (H3 K) (g.1 : H3 K →ₗ[ℝ] H3 K) = 1 + LinearMap.trace ℝ (VJ K) (onV g) := by
  have h : (g.1 : H3 K →ₗ[ℝ] H3 K) = (splitJ K).conj (LinearMap.id.prodMap (onV g)) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := (splitJ K).surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change g (p.1 • oneJ K + p.2.1) = p.1 • oneJ K + g p.2.1
    rw [AutJ.map_add g, AutJ.map_smul g, AutJ.map_one' g]
  rw [h, LinearMap.trace_conj', LinearMap.trace_prodMap', LinearMap.trace_id, Module.finrank_self,
    Nat.cast_one]

/-- **Definition 1.1**: the defect `Δ(g) = 1 - tr(g|_V) / n`. -/
noncomputable def defectJ (g : AutJ K) : ℝ := 1 - LinearMap.trace ℝ (VJ K) (onV g) / K.n

/-- The defect does not change under conjugation (equation (1)). -/
theorem defectJ_conj (g h : AutJ K) : defectJ (h * g * h⁻¹) = defectJ g := by
  have h1 := trace_J (h * g * h⁻¹)
  have h2 := trace_J g
  have h3 : LinearMap.trace ℝ (H3 K) ((h * g * h⁻¹ : AutJ K).1 : H3 K →ₗ[ℝ] H3 K) =
      LinearMap.trace ℝ (H3 K) (g.1 : H3 K →ₗ[ℝ] H3 K) :=
    LinearMap.trace_conj' (g.1 : H3 K →ₗ[ℝ] H3 K) h.1
  rw [defectJ, defectJ]
  congr 2; linarith

end RotationSeparation
