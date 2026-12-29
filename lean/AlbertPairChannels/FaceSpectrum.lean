/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.14 (4): the relative spectrum of a pair of positive elements of `J₁(c)`, for an
idempotent `c` of rank two, and of a pair in `Ω`.

The relative eigenvalues are the roots of `z ↦ det(κ - z q)`. A change of the scales of `q` and `κ`
multiplies them by a common factor, and all pairs of positive numbers occur. In logarithmic
coordinates a common factor is a translation along `(1, …, 1)`, so `r - 1` coordinates remain for an
algebra of rank `r`.
-/
import AlbertPairChannels.Face

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

variable {p c x y q κ r : J}

/-! ### The passage to `J` -/

lemma add_mul_add (hp : IsPrimitive p) (hx : x ∈ J0 p) (hy : y ∈ J0 p) :
    (x + p) * (y + p) = x * y + p := by
  rw [add_mul, mul_add, mul_add, hp.1, mem_J0.1 hy, mul_comm x p, mem_J0.1 hx, zero_add, add_zero]

lemma mul_mem_J0 (hp : IsPrimitive p) (hx : x ∈ J0 p) (hy : y ∈ J0 p) : x * y ∈ J0 p := by
  rw [J0_mul hp hx hy]
  exact (J0 _).add_mem ((J0 _).add_mem ((J0 _).smul_mem _ hy) ((J0 _).smul_mem _ hx))
    ((J0 _).smul_mem _ (compl_mem hp))

lemma P_mem_J0 (hp : IsPrimitive p) (hx : x ∈ J0 p) (hy : y ∈ J0 p) : P x y ∈ J0 p := by
  rw [P_apply]
  exact (J0 p).sub_mem ((J0 p).smul_mem _ (mul_mem_J0 hp hx (mul_mem_J0 hp hx hy)))
    (mul_mem_J0 hp (mul_mem_J0 hp hx hx) hy)

lemma P_add_add (hp : IsPrimitive p) (hx : x ∈ J0 p) (hy : y ∈ J0 p) :
    P (x + p) (y + p) = P x y + p := by
  rw [P_apply, P_apply, add_mul_add hp hx hy, add_mul_add hp hx hx,
    add_mul_add hp hx (mul_mem_J0 hp hx hy), add_mul_add hp (mul_mem_J0 hp hx hx) hy]
  module

lemma sig_eq_nrm (hp : IsPrimitive p) (hx : x ∈ J0 p) : sig x = nrm (x + p) := by
  have h := nrm_add_smul hp hx 1
  rw [one_smul, one_mul] at h
  rw [← h, add_comm]

/-- The determinant of the rank-two algebra: `det(P(x) y) = det(x)² det(y)`. -/
lemma sig_P (hp : IsPrimitive p) (hx : x ∈ J0 p) (hy : y ∈ J0 p) :
    sig (P x y) = sig x ^ 2 * sig y := by
  rw [sig_eq_nrm hp (P_mem_J0 hp hx hy), ← P_add_add hp hx hy, nrm_P, sig_eq_nrm hp hx,
    sig_eq_nrm hp hy]

lemma posIn_iff_Om (hp : IsPrimitive p) (hx : x ∈ J0 p) : PosIn (J0 p) x ↔ x + p ∈ Om := by
  constructor
  · intro h
    have hc := hp.compl
    have e : (1 : J) - (1 - p) = p := by abel
    have h2 := (liftB_positive hc (q := x) (by rw [J1_eq, e]; exact h) one_pos).2
    rwa [e, one_smul] at h2
  · intro h
    refine ⟨hx, fun y hy h0 => ?_⟩
    have h2 := h y h0
    rwa [add_mul, mem_J0.1 hy, add_zero] at h2

lemma PosIn.sig_pos (hp : IsPrimitive p) (h : PosIn (J0 p) x) : 0 < sig x := by
  rw [sig_eq_nrm hp h.1]
  exact (mem_Om_iff_coeff.1 ((posIn_iff_Om hp h.1).1 h)).2.2

lemma sig_smul (t : ℝ) (x : J) : sig (t • x) = t ^ 2 * sig x := by
  rw [sig, sig, map_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-! ### The pair in `J₁(c)` -/

/-- A positive element `q` of `J₁(c)` has a positive inverse square root `r` in `J₁(c)`, that is
`P(r) q = c`. -/
lemma exists_invSqrt (hc : IsRankTwo c) (hq : PosIn (J1 c) q) :
    ∃ r, PosIn (J1 c) r ∧ P r q = c := by
  have hp := isRankTwo_iff.1 hc
  rw [J1_eq] at hq ⊢
  obtain ⟨f, a, hf, rfl⟩ := exists_pair hp hq.1
  have ha := (hf.posIn_iff hp a).1 hq
  refine ⟨(√(a 0))⁻¹ • f 0 + (√(a 1))⁻¹ • f 1,
    (hf.posIn_iff hp fun i => (√(a i))⁻¹).2 fun i => inv_pos.2 (Real.sqrt_pos.2 (ha i)), ?_⟩
  have h := hf.P_comb (fun i => (√(a i))⁻¹) a
  have h1 : ∀ i, (√(a i))⁻¹ ^ 2 * a i = 1 := fun i => by
    rw [inv_pow, Real.sq_sqrt (ha i).le, inv_mul_cancel₀ (ha i).ne']
  rw [h1, h1, one_smul, one_smul, hf.sum, sub_sub_cancel] at h
  exact h

/-- **Proposition 4.14 (4)**: for positive elements `q`, `κ` of `J₁(c)` and `r = q^{-1/2}` the
element `P(q^{-1/2}) κ` has two positive eigenvalues `l₀`, `l₁` in `J₁(c)`, and they are the roots
of `z ↦ det(κ - z q)`, where the determinant of the rank-two algebra is `σ`. -/
theorem face_relspec (hc : IsRankTwo c) (hq : PosIn (J1 c) q) (hκ : PosIn (J1 c) κ)
    (hr : PosIn (J1 c) r) (hrq : P r q = c) :
    ∃ (f : Fin 2 → J) (l : Fin 2 → ℝ), IsPair (1 - c) f ∧ (∀ i, 0 < l i) ∧
      P r κ = l 0 • f 0 + l 1 • f 1 ∧
      ∀ z : ℝ, sig (κ - z • q) = sig q * ((l 0 - z) * (l 1 - z)) := by
  have hp := isRankTwo_iff.1 hc
  rw [J1_eq] at hq hκ hr
  have h1 : PosIn (J0 (1 - c)) (P r κ) := by
    rw [posIn_iff_Om hp (P_mem_J0 hp hr.1 hκ.1), ← P_add_add hp hr.1 hκ.1]
    refine P_mem_Om ?_ ((posIn_iff_Om hp hκ.1).1 hκ)
    rw [← sig_eq_nrm hp hr.1]
    exact (hr.sig_pos hp).ne'
  obtain ⟨f, l, hf, e⟩ := exists_pair hp h1.1
  refine ⟨f, l, hf, ?_, e, fun z => ?_⟩
  · rwa [e, hf.posIn_iff hp] at h1
  · have hcc : c = f 0 + f 1 := by rw [hf.sum]; abel
    have h2 : P r (κ - z • q) = (l 0 - z) • f 0 + (l 1 - z) • f 1 := by
      rw [map_sub, map_smul, hrq, e]
      nth_rw 1 [hcc]
      module
    have h3 := sig_P hp hr.1 ((J0 _).sub_mem hκ.1 ((J0 _).smul_mem z hq.1))
    have h4 := sig_P hp hr.1 hq.1
    have h5 : sig c = 1 := by
      have := hf.sig_comb fun _ => 1
      rw [one_smul, one_smul, ← hcc, one_mul] at this
      exact this
    have h6 : sig ((l 0 - z) • f 0 + (l 1 - z) • f 1) = _ := hf.sig_comb fun i => l i - z
    rw [h2, h6] at h3
    rw [hrq, h5] at h4
    rw [h3]
    linear_combination sig (κ - z • q) * h4

/-- A change of scale `q ↦ s q`, `κ ↦ t κ` multiplies the relative eigenvalues by `t / s`. -/
theorem face_relspec_scale {l : Fin 2 → ℝ} {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : ∀ z : ℝ, sig (κ - z • q) = sig q * ((l 0 - z) * (l 1 - z))) (z : ℝ) :
    sig (t • κ - z • s • q) = sig (s • q) * ((t / s * l 0 - z) * (t / s * l 1 - z)) := by
  have e : t • κ - z • s • q = t • (κ - (z * s / t) • q) := by
    rw [smul_sub, smul_smul, smul_smul]
    congr 2
    field_simp
  rw [e, sig_smul, sig_smul, h]
  field_simp

/-- All pairs of positive numbers occur as relative eigenvalues, for every positive `q`. -/
theorem face_relspec_all (hc : IsRankTwo c) (hq : PosIn (J1 c) q) {l : Fin 2 → ℝ}
    (hl : ∀ i, 0 < l i) : ∃ κ, PosIn (J1 c) κ ∧
      ∀ z : ℝ, sig (κ - z • q) = sig q * ((l 0 - z) * (l 1 - z)) := by
  have hp := isRankTwo_iff.1 hc
  rw [J1_eq] at hq ⊢
  obtain ⟨f, a, hf, rfl⟩ := exists_pair hp hq.1
  have ha := (hf.posIn_iff hp a).1 hq
  refine ⟨(l 0 * a 0) • f 0 + (l 1 * a 1) • f 1,
    (hf.posIn_iff hp fun i => l i * a i).2 fun i => mul_pos (hl i) (ha i), fun z => ?_⟩
  have h := hf.sig_comb fun i => (l i - z) * a i
  have e : (l 0 * a 0) • f 0 + (l 1 * a 1) • f 1 - z • (a 0 • f 0 + a 1 • f 1) =
      ((l 0 - z) * a 0) • f 0 + ((l 1 - z) * a 1) • f 1 := by module
  rw [e, h, hf.sig_comb]
  ring

/-! ### The pair in `Ω` -/

/-- For `κ` in `Ω` and elements `q`, `r` with `P(r) q = e` the three eigenvalues of `P(r) κ` are
positive and they are the roots of `z ↦ N(κ - z q)`. -/
theorem relspec (hκ : κ ∈ Om) (hrq : P r q = 1) :
    ∃ (g : F4) (l : Fin 3 → ℝ), (∀ i, 0 < l i) ∧ g (P r κ) = diag l ∧
      ∀ z : ℝ, nrm (κ - z • q) = nrm q * ∏ i, (l i - z) := by
  have h4 := nrm_P r q
  have h1 : nrm (1 : J) = 1 := by rw [← diag_one, nrm_diag]; simp
  rw [hrq, h1] at h4
  have h5 : nrm r ≠ 0 := fun h => by rw [h] at h4; norm_num at h4
  obtain ⟨g, l, hg⟩ := exists_diag (P r κ)
  refine ⟨g, l, ?_, hg, fun z => ?_⟩
  · have h2 := (mem_Om_map g).2 (P_mem_Om h5 hκ)
    rwa [hg, diag_mem_Om] at h2
  · have h2 : g (P r (κ - z • q)) = diag fun i => l i - z := by
      rw [map_sub, map_smul, hrq, F4.map_sub, F4.map_smul, F4.map_one, hg]
      refine J.ext (fun k => ?_) fun k => ?_
      · simp
      · simp
    have h3 := nrm_P r (κ - z • q)
    rw [← F4.nrm_map g, h2, nrm_diag] at h3
    rw [h3]
    linear_combination nrm (κ - z • q) * h4

/-- All triples of positive numbers occur as relative eigenvalues, for every `q` in `Ω`. -/
theorem relspec_all (hq : q ∈ Om) {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) : ∃ κ ∈ Om,
    ∀ z : ℝ, nrm (κ - z • q) = nrm q * ∏ i, (l i - z) := by
  obtain ⟨g, a, hg⟩ := exists_diag q
  have ha := (mem_Om_map g).2 hq
  rw [hg, diag_mem_Om] at ha
  refine ⟨g⁻¹ (diag (l * a)), ?_, fun z => ?_⟩
  · rw [← mem_Om_map g, F4.apply_inv, diag_mem_Om]
    exact fun i => mul_pos (hl i) (ha i)
  · rw [← F4.nrm_map g, F4.map_sub, F4.map_smul, F4.apply_inv, ← F4.nrm_map g q, hg]
    have e : diag (l * a) - z • diag a = diag fun i => (l i - z) * a i := by
      refine J.ext (fun k => ?_) fun k => ?_
      · simp; ring
      · simp
    rw [e, nrm_diag, nrm_diag, prod_mul_distrib, mul_comm]

/-- **Proposition 4.14 (4)**, the count: in the logarithms of the relative eigenvalues a change of
scale adds a multiple of `(1, …, 1)`, and the quotient by these translations has dimension `r - 1`,
that is `1` for `J₁(c)` and `2` for `J`. -/
theorem scale_free_count (r : ℕ) (hr : 0 < r) :
    Module.finrank ℝ ((Fin r → ℝ) ⧸ Submodule.span ℝ {(1 : Fin r → ℝ)}) = r - 1 := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [Submodule.finrank_quotient, Module.finrank_fin_fun, finrank_span_singleton one_ne_zero]

end AlbertPairChannels
