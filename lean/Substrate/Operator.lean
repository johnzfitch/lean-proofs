/-
"The Substrate" (paper 06 of the shadow series), Section 5.1: the operator `L_k` on `L²(X, dμ_k)`.

`X = [a, b]`, `0 < a < b`, is a bounded interval on the recency axis and `dμ_k = y^{k-2} dy`. The
operator is `L_k u = -y^{2-k} (y^k u')'` with the Neumann conditions `u'(a) = u'(b) = 0` in the
variable `y`. Here it is an unbounded operator on the Hilbert space `L²(X, dμ_k)`, with its domain.
The file proves what the paper says about it before Theorem 5.1: it is self-adjoint, its eigenvalues
are an increasing sequence `λ_0(X) < λ_1(X) < …` and nothing else is in its spectrum. It defines
`λ_n(X)`, the eigenspaces and the spectral projection `P_0(X)`.

The analysis is in the library `RecencyOperator`, where the operator acts on functions.
-/
import RecencyOperator.Restriction
import RecencyOperator.Operator
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Substrate

open RecencyOperator Real Set MeasureTheory

/-! ### Intervals -/

/-- A bounded interval `X = [a, b]` on the recency axis `{y > 0}`. -/
@[ext] structure Interval where
  /-- the left end -/
  a : ℝ
  /-- the right end -/
  b : ℝ
  pos : 0 < a
  lt : a < b

namespace Interval

/-- The interval as a set of positive numbers. -/
def set (X : Interval) : Set ℝ := Icc X.a X.b

/-- `X ≤ Y` means that `X` is contained in `Y`. -/
instance : PartialOrder Interval where
  le X Y := X.set ⊆ Y.set
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm X Y h1 h2 := by
    have h3 := (Icc_subset_Icc_iff X.lt.le).1 h1
    have h4 := (Icc_subset_Icc_iff Y.lt.le).1 h2
    exact Interval.ext (le_antisymm h4.1 h3.1) (le_antisymm h3.2 h4.2)

variable {X Y : Interval}

lemma le_iff : X ≤ Y ↔ Y.a ≤ X.a ∧ X.b ≤ Y.b := Icc_subset_Icc_iff X.lt.le

/-- The length `T = log (b / a)` of the interval, measured in `t = log y`. -/
noncomputable def len (X : Interval) : ℝ := log (X.b / X.a)

lemma len_pos (X : Interval) : 0 < X.len := span_pos X.pos X.lt

lemma pos_b (X : Interval) : 0 < X.b := X.pos.trans X.lt

/-- A proper part of an interval is shorter. -/
lemma len_lt_len (h : X < Y) : X.len < Y.len := by
  have h1 := le_iff.1 h.le
  have h2 : Y.a < X.a ∨ X.b < Y.b := by
    by_contra hcon
    push Not at hcon
    exact h.ne (Interval.ext (le_antisymm hcon.1 h1.1) (le_antisymm h1.2 hcon.2))
  have hb := X.pos_b
  have ha := Y.pos
  refine log_lt_log (div_pos hb X.pos) ?_
  rw [div_lt_div_iff₀ X.pos Y.pos]
  rcases h2 with h3 | h3 <;> nlinarith [X.pos, h1.1, h1.2]

end Interval

/-! ### The Hilbert space -/

/-- The measure `dμ_k = y^{k-2} dy` on `X`. -/
noncomputable abbrev mu (k : ℝ) (X : Interval) : Measure ℝ := muP k X.a X.b

/-- The Hilbert space `L²(X, dμ_k)`. -/
abbrev L2 (k : ℝ) (X : Interval) : Type := Lp ℝ 2 (mu k X)

instance (k : ℝ) (X : Interval) : IsFiniteMeasure (mu k X) := isFiniteMeasure_muP X.pos X.lt

section

variable {k : ℝ} {X : Interval}

lemma ae_mu {p : ℝ → Prop} :
    (∀ᵐ y ∂mu k X, p y) ↔ ∀ᵐ y ∂volume.restrict (Ioc X.a X.b), p y := ae_muP_iff X.pos

/-- Almost every point of `X` is an interior point. -/
lemma ae_mem (k : ℝ) (X : Interval) : ∀ᵐ y ∂mu k X, y ∈ Ioo X.a X.b := ae_mu.2 (ae_mem_Ioo _ _)

lemma inner_eq (v w : L2 k X) : inner ℝ v w = pip k X.a X.b v w := by
  rw [pip_eq X.pos X.lt, L2.inner_def]
  exact integral_congr_ae (.of_forall fun y => by simp [mul_comm])

lemma pip_congr {f f' g g' : ℝ → ℝ} (h1 : f =ᵐ[mu k X] f') (h2 : g =ᵐ[mu k X] g') :
    pip k X.a X.b f g = pip k X.a X.b f' g' := by
  rw [pip_eq X.pos X.lt, pip_eq X.pos X.lt]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with y h3 h4
  rw [h3, h4]

/-! ### The operator -/

/-- Two functions of the domain that agree almost everywhere have the same `L_k u`. -/
lemma recencyOp_congr {u u' w w' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u')
    (h2 : RecencyDom k X.a X.b w w') (he : u =ᵐ[mu k X] w) :
    recencyOp k u' =ᵐ[mu k X] recencyOp k w' := by
  have hc : ∀ y ∈ Icc X.a X.b, u y - w y = 0 := eqOn_zero_of_ae X.lt
    (fun y hy => ((h.hasDeriv y hy).continuousWithinAt.sub (h2.hasDeriv y hy).continuousWithinAt))
    ((ae_mu.1 he).mono fun y hy => sub_eq_zero.2 hy)
  have hd : ∀ y ∈ Ioo X.a X.b, u' y = w' y := fun y hy => by
    have h3 := hasDerivAt_of_mem_Ioo h.hasDeriv hy
    have h4 := hasDerivAt_of_mem_Ioo h2.hasDeriv hy
    refine h3.unique (h4.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact sub_eq_zero.1 (hc z (Ioo_subset_Icc_self hz))
  filter_upwards [ae_mem k X] with y hy
  rw [recencyOp, recencyOp, Filter.EventuallyEq.deriv_eq]
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  rw [hd z hz]

/-- The domain of `L_k` on `X`: the classes of the functions `u` that are differentiable on `X`,
with `y^k u'` absolutely continuous, `L_k u` square integrable, and `u'(a) = u'(b) = 0`. -/
def dom (k : ℝ) (X : Interval) : Submodule ℝ (L2 k X) where
  carrier := {v | ∃ u u', RecencyDom k X.a X.b u u' ∧ v =ᵐ[mu k X] u}
  zero_mem' := by
    obtain ⟨u', h, -⟩ := isGround_const (k := k) X.pos X.lt 0
    exact ⟨_, u', h, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro v w ⟨u, u', h, he⟩ ⟨u2, u2', h2, he2⟩
    refine ⟨_, _, h.add_const_mul X.pos X.lt h2 1, ?_⟩
    filter_upwards [Lp.coeFn_add v w, he, he2] with y h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5, one_mul]
  smul_mem' := by
    rintro c v ⟨u, u', h, he⟩
    obtain ⟨w', h0, -⟩ := isGround_const (k := k) X.pos X.lt 0
    refine ⟨_, _, h0.add_const_mul X.pos X.lt h c, ?_⟩
    filter_upwards [Lp.coeFn_smul c v, he] with y h3 h4
    rw [h3, Pi.smul_apply, h4, smul_eq_mul, zero_add]

/-- The value of `L_k` on an element of its domain: the class of `L_k u`. -/
noncomputable def opFun (k : ℝ) (X : Interval) (v : dom k X) : L2 k X :=
  v.2.choose_spec.choose_spec.1.sq.toLp

/-- The definition of `opFun` does not depend on the function `u`. -/
lemma opFun_ae (v : dom k X) {u u' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u')
    (he : v.1 =ᵐ[mu k X] u) : opFun k X v =ᵐ[mu k X] recencyOp k u' := by
  have h1 := v.2.choose_spec.choose_spec
  exact h1.1.sq.coeFn_toLp.trans (recencyOp_congr h1.1 h (h1.2.symm.trans he))

/-- **The operator `L_k` on `X`** with the Neumann conditions in `y`, an unbounded operator on
`L²(X, dμ_k)`: `L_k u = -y^{2-k} (y^k u')'` on the domain `dom k X`. -/
noncomputable def Lk (k : ℝ) (X : Interval) : L2 k X →ₗ.[ℝ] L2 k X where
  domain := dom k X
  toFun :=
    { toFun := opFun k X
      map_add' := fun v w => by
        obtain ⟨u, u', h, he⟩ := v.2
        obtain ⟨u2, u2', h2, he2⟩ := w.2
        refine Lp.ext ?_
        have h3 := opFun_ae (v + w) (h.add_const_mul X.pos X.lt h2 1) (by
          filter_upwards [Lp.coeFn_add v.1 w.1, he, he2] with y h3 h4 h5
          rw [Submodule.coe_add, h3, Pi.add_apply, h4, h5, one_mul])
        filter_upwards [h3, Lp.coeFn_add (opFun k X v) (opFun k X w), opFun_ae v h he,
          opFun_ae w h2 he2, ae_mu.2 (recencyOp_add_const_mul X.lt h h2 1)] with y h4 h5 h6 h7 h8
        rw [h4, h5, Pi.add_apply, h6, h7, h8, one_mul]
      map_smul' := fun c v => by
        obtain ⟨u, u', h, he⟩ := v.2
        obtain ⟨w', h0, hw⟩ := isGround_const (k := k) X.pos X.lt 0
        refine Lp.ext ?_
        have h3 := opFun_ae (c • v) (h0.add_const_mul X.pos X.lt h c) (by
          filter_upwards [Lp.coeFn_smul c v.1, he] with y h3 h4
          rw [Submodule.coe_smul, h3, Pi.smul_apply, h4, smul_eq_mul, zero_add])
        filter_upwards [h3, Lp.coeFn_smul c (opFun k X v), opFun_ae v h he, ae_mu.2 hw,
          ae_mu.2 (recencyOp_add_const_mul X.lt h0 h c)] with y h4 h5 h6 h7 h8
        rw [h4, RingHom.id_apply, h5, Pi.smul_apply, h6, h8, h7, smul_eq_mul, zero_add] }

/-- The formula of the definition: if `v` is the class of `u`, then `L_k v` is the class of
`-y^{2-k} (y^k u')'`. -/
theorem Lk_ae (v : (Lk k X).domain) {u u' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u')
    (he : v.1 =ᵐ[mu k X] u) : Lk k X v =ᵐ[mu k X] recencyOp k u' := opFun_ae v h he

/-- The class of a function of the domain. -/
noncomputable def cls {u u' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u') : (Lk k X).domain :=
  ⟨(h.memLp X.pos X.lt).toLp u, u, u', h, (h.memLp X.pos X.lt).coeFn_toLp⟩

lemma cls_ae {u u' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u') :
    (cls h : L2 k X) =ᵐ[mu k X] u := (h.memLp X.pos X.lt).coeFn_toLp

lemma Lk_cls {u u' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u') :
    Lk k X (cls h) =ᵐ[mu k X] recencyOp k u' := Lk_ae _ h (cls_ae h)

lemma mem_domain {v : L2 k X} :
    v ∈ (Lk k X).domain ↔ ∃ u u', RecencyDom k X.a X.b u u' ∧ v =ᵐ[mu k X] u := Iff.rfl

/-- `v` lies in the domain and `L_k v = w`, in terms of a function `u` in the class `v`. -/
lemma Lk_eq_iff {v w : L2 k X} : (∃ h : v ∈ (Lk k X).domain, Lk k X ⟨v, h⟩ = w) ↔
    ∃ u u', RecencyDom k X.a X.b u u' ∧ v =ᵐ[mu k X] u ∧ w =ᵐ[mu k X] recencyOp k u' := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨u, u', h1, h2⟩ := h
    exact ⟨u, u', h1, h2, Lk_ae _ h1 h2⟩
  · rintro ⟨u, u', h1, h2, h3⟩
    exact ⟨⟨u, u', h1, h2⟩, Lp.ext ((Lk_ae ⟨v, _⟩ h1 h2).trans h3.symm)⟩

/-! ### The spectrum -/

/-- The eigenspace of `L_k` on `X` for the number `l`: the `v` in the domain with `L_k v = l v`. -/
def eigenspace (k : ℝ) (X : Interval) (l : ℝ) : Submodule ℝ (L2 k X) where
  carrier := {v | ∃ h : v ∈ (Lk k X).domain, Lk k X ⟨v, h⟩ = l • v}
  zero_mem' := ⟨zero_mem _, by rw [smul_zero]; exact (Lk k X).map_zero⟩
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨add_mem h1 h3, by rw [smul_add, ← h2, ← h4, ← LinearPMap.map_add]; rfl⟩
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    exact ⟨Submodule.smul_mem _ c h1, by rw [smul_comm, ← h2, ← LinearPMap.map_smul]; rfl⟩

lemma mem_eigenspace {l : ℝ} {v : L2 k X} :
    v ∈ eigenspace k X l ↔ ∃ h : v ∈ (Lk k X).domain, Lk k X ⟨v, h⟩ = l • v := Iff.rfl

/-- The eigenfunction number `n` as an element of `L²(X, dμ_k)`, normalized. -/
noncomputable def emode (k : ℝ) (X : Interval) (n : ℕ) : L2 k X :=
  ((isL2Basis_phi (k := k) X.pos X.lt).memLp n).toLp _

lemma emode_ae (k : ℝ) (X : Interval) (n : ℕ) : emode k X n =ᵐ[mu k X] phi k X.a X.b n :=
  MemLp.coeFn_toLp _

lemma norm_emode (k : ℝ) (X : Interval) (n : ℕ) : ‖emode k X n‖ = 1 :=
  (isL2Basis_phi (k := k) X.pos X.lt).orthonormal.1 n

lemma emode_ne_zero (k : ℝ) (X : Interval) (n : ℕ) : emode k X n ≠ 0 := fun h => by
  have := norm_emode k X n
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma emode_mem (k : ℝ) (X : Interval) (n : ℕ) :
    emode k X n ∈ eigenspace k X (lam k X.len n) := by
  obtain ⟨u', h, he⟩ := recencyDom_phi (k := k) X.pos X.lt n
  refine Lk_eq_iff.2 ⟨_, u', h, emode_ae k X n, ?_⟩
  filter_upwards [Lp.coeFn_smul (lam k X.len n) (emode k X n), emode_ae k X n, ae_mu.2 he]
    with y h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]; rfl

/-- Each eigenspace is a line. -/
theorem eigenspace_lam (k : ℝ) (X : Interval) (n : ℕ) :
    eigenspace k X (lam k X.len n) = Submodule.span ℝ {emode k X n} := by
  refine le_antisymm (fun v hv => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (emode_mem k X n))
  obtain ⟨u, u', h, h1, h2⟩ := Lk_eq_iff.1 hv
  obtain ⟨a, ha⟩ := recency_eigenspace X.pos X.lt h (n := n) (ae_mu.1 (by
    filter_upwards [h2, Lp.coeFn_smul (lam k X.len n) v, h1] with y h3 h4 h5
    rw [← h3, h4, Pi.smul_apply, h5, smul_eq_mul]; rfl))
  rw [Submodule.mem_span_singleton]
  set N := √(pip k X.a X.b (ymode k X.a X.b n) (ymode k X.a X.b n)) with hN
  have hN0 : N ≠ 0 := fun h0 => by
    refine emode_ne_zero k X n ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    filter_upwards [emode_ae k X n, ae_mem k X] with y h3 h4
    rw [h3, phi_eq X.pos X.lt n (X.pos.trans h4.1), ← hN, h0, div_zero]; rfl
  refine ⟨a * N, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_smul (a * N) (emode k X n), emode_ae k X n, ae_mem k X, h1]
    with y h3 h4 h5 h6
  rw [h3, Pi.smul_apply, h4, h6, ha y (Ioo_subset_Icc_self h5),
    phi_eq X.pos X.lt n (X.pos.trans h5.1), ← hN, smul_eq_mul]
  field_simp

/-- The numbers with a nonzero eigenspace are the `λ_n`. -/
lemma eigenspace_ne_bot_iff {l : ℝ} : eigenspace k X l ≠ ⊥ ↔ ∃ n, lam k X.len n = l := by
  constructor
  · intro h
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨u, u', h, h1, h2⟩ := Lk_eq_iff.1 hv
    have h3 : ∃ y ∈ Icc X.a X.b, u y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hv0 ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
      filter_upwards [h1, ae_mem k X] with y h3 h4
      rw [h3, hcon y (Ioo_subset_Icc_self h4)]; rfl
    obtain ⟨n, hn⟩ := (recency_eigen_iff X.pos X.lt l).1 ⟨u, u', h, h3, ae_mu.1 (by
      filter_upwards [h2, Lp.coeFn_smul l v, h1] with y h3 h4 h5
      rw [← h3, h4, Pi.smul_apply, h5, smul_eq_mul])⟩
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩ h
    have := emode_mem k X n
    rw [h] at this
    exact emode_ne_zero k X n this

/-- `λ_0(X) < λ_1(X) < …` is the increasing list of the eigenvalues of `L_k` on `X`. There is
exactly one. -/
theorem existsUnique_eigenvalues (k : ℝ) (X : Interval) :
    ∃! l : ℕ → ℝ, StrictMono l ∧ ∀ r, eigenspace k X r ≠ ⊥ ↔ ∃ n, l n = r := by
  refine ⟨lam k X.len, ⟨lam_strictMono k X.len_pos, fun r => eigenspace_ne_bot_iff⟩, ?_⟩
  rintro l ⟨h1, h2⟩
  refine (StrictMono.range_inj_of_wellFoundedLT h1 (lam_strictMono k X.len_pos)).1
    (Set.ext fun r => ?_)
  exact (h2 r).symm.trans eigenspace_ne_bot_iff

/-- The eigenvalue `λ_n(X)`: the number `n` in the increasing list of the eigenvalues of `L_k` on
`X`, counted from `0`. -/
noncomputable def eigval (k : ℝ) (X : Interval) : ℕ → ℝ :=
  (existsUnique_eigenvalues k X).choose

lemma eigval_spec (k : ℝ) (X : Interval) :
    StrictMono (eigval k X) ∧ ∀ r, eigenspace k X r ≠ ⊥ ↔ ∃ n, eigval k X n = r :=
  (existsUnique_eigenvalues k X).choose_spec.1

lemma eigval_eq_lam (k : ℝ) (X : Interval) : eigval k X = lam k X.len :=
  (existsUnique_eigenvalues k X).unique (eigval_spec k X)
    ⟨lam_strictMono k X.len_pos, fun _ => eigenspace_ne_bot_iff⟩

instance (l : ℝ) : FiniteDimensional ℝ (eigenspace k X l) := by
  by_cases h : ∃ n, lam k X.len n = l
  · obtain ⟨n, rfl⟩ := h
    rw [eigenspace_lam]; infer_instance
  · rw [← eigenspace_ne_bot_iff, not_not] at h
    rw [h]; infer_instance

/-- Every eigenspace has dimension one: "any two one-dimensional spaces are isomorphic, and the
eigenspaces of mode 5 at two scopes are as isomorphic as those of mode 0" (Section 6). -/
theorem finrank_eigenspace (k : ℝ) (X : Interval) (n : ℕ) :
    Module.finrank ℝ (eigenspace k X (eigval k X n)) = 1 := by
  rw [eigval_eq_lam, eigenspace_lam]
  exact finrank_span_singleton (emode_ne_zero k X n)

/-- The orthonormal basis of `L²(X, dμ_k)` that consists of eigenfunctions: the spectrum is
discrete. -/
theorem exists_eigenbasis (k : ℝ) (X : Interval) :
    ∃ b : HilbertBasis ℕ ℝ (L2 k X), ∀ n, b n ∈ eigenspace k X (eigval k X n) := by
  refine ⟨(isL2Basis_phi (k := k) X.pos X.lt).basis, fun n => ?_⟩
  rw [eigval_eq_lam, IsL2Basis.basis_apply]
  exact emode_mem k X n

lemma dense_dom (k : ℝ) (X : Interval) : Dense ((Lk k X).domain : Set (L2 k X)) := by
  obtain ⟨b, hb⟩ := exists_eigenbasis k X
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← b.dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  exact (hb n).1

lemma inner_Lk (v w : (Lk k X).domain) :
    inner ℝ (Lk k X v) (w : L2 k X) = inner ℝ (v : L2 k X) (Lk k X w) := by
  obtain ⟨u, u', h, he⟩ := v.2
  obtain ⟨u2, u2', h2, he2⟩ := w.2
  rw [inner_eq, inner_eq, pip_congr (Lk_ae v h he) he2, pip_congr he (Lk_ae w h2 he2)]
  exact h.symm X.pos X.lt h2

lemma mem_of_formal {w g : L2 k X}
    (h : ∀ v : (Lk k X).domain, inner ℝ g (v : L2 k X) = inner ℝ w (Lk k X v)) :
    ∃ h : w ∈ (Lk k X).domain, Lk k X ⟨w, h⟩ = g := by
  refine Lk_eq_iff.2 ?_
  obtain ⟨u, u', h1, h2, h3⟩ := recency_selfAdjoint (k := k) X.pos X.lt (Lp.memLp w)
    (Lp.memLp g) fun u u' h0 => by
      have h1 := h (cls h0)
      rw [inner_eq, inner_eq, pip_congr .rfl (cls_ae h0), pip_congr .rfl (Lk_cls h0)] at h1
      simp only [pip] at h1 ⊢
      simp_rw [mul_comm (recencyOp k u' _), mul_comm (u _)]
      exact h1.symm
  exact ⟨u, u', h1, ae_mu.2 h2, ae_mu.2 (h3.mono fun _ h => h.symm)⟩

/-- **`L_k` with the Neumann conditions in `y` is self-adjoint** on `L²(X, dμ_k)`: it equals its
adjoint, domains included. -/
theorem Lk_isSelfAdjoint (k : ℝ) (X : Interval) : IsSelfAdjoint (Lk k X) := by
  have hd := dense_dom k X
  rw [LinearPMap.isSelfAdjoint_def]
  generalize hA : (Lk k X).adjoint = A
  have key : ∀ w : A.domain, ∃ h : (w : L2 k X) ∈ (Lk k X).domain, Lk k X ⟨w, h⟩ = A w :=
    fun w => mem_of_formal fun v => by
      subst hA
      exact LinearPMap.adjoint_isFormalAdjoint hd w v
  have h1 : A ≤ Lk k X := ⟨fun w hw => (key ⟨w, hw⟩).1, fun v w hvw => by
    obtain ⟨h, he⟩ := key v
    rw [← he]
    congr 1
    exact Subtype.ext hvw⟩
  refine le_antisymm h1 ?_
  rw [← hA]
  exact LinearPMap.IsFormalAdjoint.le_adjoint hd inner_Lk

lemma exists_solution {l δ : ℝ} (hδ : 0 < δ) (hd : ∀ n, δ ≤ |lam k (log (X.b / X.a)) n - l|)
    (f : L2 k X) : ∃ v : (Lk k X).domain, Lk k X v - l • (v : L2 k X) = f := by
  obtain ⟨⟨u, u', h, he⟩, -⟩ := recency_resolvent X.pos X.lt hδ hd (Lp.memLp f)
  refine ⟨cls h, Lp.ext ?_⟩
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [Lk_cls h, cls_ae h, Lp.coeFn_smul l (cls h : L2 k X), ae_mu.2 he]
    with y h2 h3 h4 h5
  rw [Pi.sub_apply, h2, h4, Pi.smul_apply, h3, smul_eq_mul, h5]

lemma solution_bound {l δ : ℝ} (hδ : 0 < δ) (hd : ∀ n, δ ≤ |lam k (log (X.b / X.a)) n - l|)
    (v : (Lk k X).domain) : ‖(v : L2 k X)‖ ≤ δ⁻¹ * ‖Lk k X v - l • (v : L2 k X)‖ := by
  obtain ⟨u, u', h, he⟩ := v.2
  have h0 := Lk_ae v h he
  have h7 := Lp.coeFn_sub (Lk k X v) (l • (v : L2 k X))
  generalize Lk k X v = w at h0 h7 ⊢
  have h3 := (recency_resolvent X.pos X.lt hδ hd
      (Lp.memLp (w - l • (v : L2 k X)))).2 u u' h (ae_mu.1 (by
    filter_upwards [h0, h7, Lp.coeFn_smul l (v : L2 k X), he] with y h3 h4 h5 h6
    rw [h4, Pi.sub_apply, h3, h5, Pi.smul_apply, h6, smul_eq_mul]))
  rw [← pip_congr he he, ← inner_eq, ← inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← div_pow] at h3
  rw [← div_eq_inv_mul]
  exact le_of_sq_le_sq h3 (by positivity)

/-- **Nothing else is in the spectrum.** If `l` is not one of the `λ_n(X)`, then `L_k - l` is a
bijection of the domain onto `L²(X, dμ_k)` with a bounded inverse `R`. -/
theorem Lk_resolvent (k : ℝ) (X : Interval) {l : ℝ} (hl : ∀ n, eigval k X n ≠ l) :
    ∃ R : L2 k X →L[ℝ] L2 k X,
      (∀ f, ∃ h : R f ∈ (Lk k X).domain, Lk k X ⟨R f, h⟩ - l • R f = f) ∧
        ∀ v : (Lk k X).domain, R (Lk k X v - l • (v : L2 k X)) = v := by
  rw [eigval_eq_lam] at hl
  obtain ⟨δ, hδ, hd⟩ := recency_exists_dist X.pos X.lt hl
  have h2 := solution_bound (k := k) (X := X) hδ hd
  have h3 : ∀ v w : (Lk k X).domain,
      Lk k X v - l • (v : L2 k X) = Lk k X w - l • (w : L2 k X) → v = w := fun v w h => by
    have h4 := h2 (v - w)
    rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub, sub_sub_sub_comm, h, sub_self, norm_zero,
      mul_zero] at h4
    exact Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h4))
  choose S hS using exists_solution (k := k) (X := X) hδ hd
  let R : L2 k X →ₗ[ℝ] L2 k X :=
    { toFun := fun f => S f
      map_add' := fun f g => by
        rw [← Submodule.coe_add]
        congr 1
        refine h3 _ _ ?_
        rw [hS, LinearPMap.map_add, Submodule.coe_add, smul_add, add_sub_add_comm, hS, hS]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← Submodule.coe_smul]
        congr 1
        refine h3 _ _ ?_
        rw [hS, LinearPMap.map_smul, Submodule.coe_smul, smul_comm, ← smul_sub, hS] }
  refine ⟨R.mkContinuous δ⁻¹ fun f => ?_, fun f => ⟨(S f).2, hS f⟩, fun v => ?_⟩
  · have := h2 (S f)
    rwa [hS] at this
  · exact congrArg Subtype.val (h3 _ _ (hS _))

/-! ### The spectral projection -/

/-- `P_0(X)`, the spectral projection onto the eigenspace at the lowest eigenvalue `λ_0(X)`: the
orthogonal projection of `L²(X, dμ_k)` onto that eigenspace. -/
noncomputable def P0 (k : ℝ) (X : Interval) : L2 k X →L[ℝ] L2 k X :=
  (eigenspace k X (eigval k X 0)).starProjection

end

end Substrate
