/-
"Albert 27", Section 8 (Proposition 8.4): the invariant states of weight three.

Let `E` be a carrier over `ℝ` and `K` a field that contains `ℝ`, for example `ℂ`. The group `Aut E`
acts on `K ⊗ V` and on the Fock space of `K ⊗ V`. The invariant linear, bilinear and symmetric
trilinear forms on `K ⊗ V` are 0, the multiples of `B` and the multiples of `c`. This follows from
the real statements in `InvariantRing.lean` by composition with the real linear maps `K → ℝ`. A
state of weight three is determined by its three tensors (`Primary.lean`), so the invariant states
of weight three are the combinations of `W_d` and `∂T = L_{-1}ω`, and only the multiples of `W_d`
are primary.
-/
import Albert27.CubicPrimary

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open TensorProduct

noncomputable section

/-! ### Invariant forms over an extension field -/

section Scalars

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)
  {K : Type*} [Field K] [Algebra ℝ K]

/-- If the real parts `φ ∘ T` are multiples of one real function, then `T` is a multiple of it. -/
lemma exists_const {A : Type*} (T : A → K) (T₀ : A → ℝ)
    (h : ∀ φ : K →ₗ[ℝ] ℝ, ∃ t : ℝ, ∀ a, φ (T a) = t * T₀ a) : ∃ c : K, ∀ a, T a = T₀ a • c := by
  by_cases h0 : ∃ a, T₀ a ≠ 0
  · obtain ⟨a₀, h0⟩ := h0
    refine ⟨(T₀ a₀)⁻¹ • T a₀, fun a => ?_⟩
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
    obtain ⟨t, ht⟩ := h φ
    rw [map_sub, map_smul, map_smul, ht, ht, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · refine ⟨0, fun a => ?_⟩
    rw [smul_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
    obtain ⟨t, ht⟩ := h φ
    rw [ht, not_not.1 (not_exists.1 h0 a), mul_zero]

variable (K) in
/-- The real vectors in `K ⊗ V`. -/
def incl : V →ₗ[ℝ] K ⊗[ℝ] V := TensorProduct.mk ℝ K V 1

lemma tens_ext {M : Type*} [AddCommGroup M] [Module K M] {f g : K ⊗[ℝ] V →ₗ[K] M}
    (h : ∀ x : V, f (incl K x) = g (incl K x)) : f = g := by
  refine LinearMap.ext fun z => ?_
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x =>
    have e : a ⊗ₜ[ℝ] x = a • incl K x := by
      rw [incl, TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]

variable (K) in
/-- The action of `g` on `K ⊗ V`. -/
def ext (g : V ≃ₗ[ℝ] V) : K ⊗[ℝ] V ≃ₗ[K] K ⊗[ℝ] V :=
  LinearEquiv.ofLinearMap (LinearMap.baseChange K g.toLinearMap)
    (LinearMap.baseChange K g.symm.toLinearMap)
    (tens_ext fun x => by simp [incl]) (tens_ext fun x => by simp [incl])

lemma ext_incl (g : V ≃ₗ[ℝ] V) (x : V) : ext K g (incl K x) = incl K (g x) := by
  change LinearMap.baseChange K g.toLinearMap (1 ⊗ₜ x) = _
  rw [LinearMap.baseChange_tmul]; rfl

lemma baseChange_B_incl (x y : V) :
    (E.baseChange K).B (incl K x) (incl K y) = algebraMap ℝ K (E.B x y) := by
  rw [incl, TensorProduct.mk_apply, TensorProduct.mk_apply, baseChange_B_tmul, mul_one, mul_one]

lemma baseChange_c_incl (x y z : V) :
    (E.baseChange K).c (incl K x) (incl K y) (incl K z) = algebraMap ℝ K (E.c x y z) := by
  rw [MetricAlgebra.c, incl, TensorProduct.mk_apply, TensorProduct.mk_apply,
    TensorProduct.mk_apply, baseChange_mul_tmul, baseChange_B_tmul]
  simp [MetricAlgebra.c]

lemma ext_mem_Aut {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) : ext K g ∈ Aut (E.baseChange K) := by
  constructor
  · intro x y
    have : ((E.baseChange K).B.compl₁₂ (ext K g).toLinearMap (ext K g).toLinearMap) =
        (E.baseChange K).B := by
      refine tens_ext fun x => tens_ext fun y => ?_
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, ext_incl, baseChange_B_incl]
      rw [Aut.form hg]
    exact LinearMap.congr_fun (LinearMap.congr_fun this x) y
  · intro x y
    have : ((E.baseChange K).mul.compl₁₂ (ext K g).toLinearMap (ext K g).toLinearMap) =
        (E.baseChange K).mul.compr₂ (ext K g).toLinearMap := by
      refine tens_ext fun x => tens_ext fun y => ?_
      simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe, ext_incl]
      have e : ∀ x y : V, (E.baseChange K).mul (incl K x) (incl K y) = incl K (E.mul x y) :=
        fun x y => by
          simp only [incl, TensorProduct.mk_apply, baseChange_mul_tmul, mul_one]
      rw [e, e, ext_incl, Aut.map_mul hg]
    exact (LinearMap.congr_fun (LinearMap.congr_fun this x) y).symm

include hE

/-- An `Aut E`-invariant linear form on `K ⊗ V` is 0. -/
theorem inv_linear_ext (f : K ⊗[ℝ] V →ₗ[K] K) (h : ∀ g ∈ Aut E, ∀ x, f (ext K g x) = f x) :
    f = 0 := by
  refine tens_ext fun x => ?_
  rw [LinearMap.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
  have := hE.inv_linear (φ ∘ₗ f.restrictScalars ℝ ∘ₗ incl K) fun g hg x => by
    change φ (f (incl K (g x))) = φ (f (incl K x))
    rw [← ext_incl, h g hg]
  exact LinearMap.congr_fun this x

/-- An `Aut E`-invariant bilinear form on `K ⊗ V` is a multiple of `B`. -/
theorem inv_bilinear_ext (f : K ⊗[ℝ] V →ₗ[K] K ⊗[ℝ] V →ₗ[K] K)
    (h : ∀ g ∈ Aut E, ∀ x y, f (ext K g x) (ext K g y) = f x y) :
    ∃ c : K, f = c • (E.baseChange K).B := by
  obtain ⟨c, hc⟩ := exists_const (fun p : V × V => f (incl K p.1) (incl K p.2))
    (fun p => E.B p.1 p.2) fun φ => by
      obtain ⟨t, ht⟩ := hE.inv_bilinear (LinearMap.mk₂ ℝ
        (fun x y => φ (f (incl K x) (incl K y)))
        (fun _ _ _ => by simp) (fun a x y => by simp [LinearMap.map_smul_of_tower])
        (fun _ _ _ => by simp) (fun a x y => by simp [LinearMap.map_smul_of_tower]))
        fun g hg x y => by
          simp only [LinearMap.mk₂_apply]
          rw [← ext_incl, ← ext_incl, h g hg]
      exact ⟨t, fun p => LinearMap.congr_fun (LinearMap.congr_fun ht p.1) p.2⟩
  refine ⟨c, tens_ext fun x => tens_ext fun y => ?_⟩
  rw [hc (x, y), LinearMap.smul_apply, LinearMap.smul_apply, baseChange_B_incl, smul_eq_mul,
    Algebra.smul_def, mul_comm]

/-- An `Aut E`-invariant symmetric trilinear form on `K ⊗ V` is a multiple of `c`. -/
theorem inv_trilinear_ext (f : K ⊗[ℝ] V →ₗ[K] K ⊗[ℝ] V →ₗ[K] K ⊗[ℝ] V →ₗ[K] K)
    (h1 : ∀ x y z, f x y z = f y x z) (h2 : ∀ x y z, f x y z = f x z y)
    (h : ∀ g ∈ Aut E, ∀ x y z, f (ext K g x) (ext K g y) (ext K g z) = f x y z) :
    ∃ c : K, f = c • (E.baseChange K).cTri := by
  obtain ⟨c, hc⟩ := exists_const
    (fun p : V × V × V => f (incl K p.1) (incl K p.2.1) (incl K p.2.2))
    (fun p => E.c p.1 p.2.1 p.2.2) fun φ => by
      let F : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
        { toFun := fun x => LinearMap.mk₂ ℝ (fun y z => φ (f (incl K x) (incl K y) (incl K z)))
            (fun _ _ _ => by simp) (fun a x y => by simp [LinearMap.map_smul_of_tower])
            (fun _ _ _ => by simp) (fun a x y => by simp [LinearMap.map_smul_of_tower])
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp [LinearMap.map_smul_of_tower] }
      have hF : ∀ x y z, F x y z = φ (f (incl K x) (incl K y) (incl K z)) := fun _ _ _ => rfl
      obtain ⟨t, ht⟩ := hE.inv_trilinear F (fun x y z => by rw [hF, hF, h1])
        (fun x y z => by rw [hF, hF, h2]) fun g hg x y z => by
          rw [hF, hF, ← ext_incl, ← ext_incl, ← ext_incl, h g hg]
      exact ⟨t, fun p => by rw [← hF, ht]; rfl⟩
  refine ⟨c, tens_ext fun x => tens_ext fun y => tens_ext fun z => ?_⟩
  rw [hc (x, y, z), LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, cTri_apply,
    baseChange_c_incl, smul_eq_mul, Algebra.smul_def, mul_comm]

end Scalars

/-! ### The invariant states -/

section States

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V} (hb : IsONB E b)
  (K : Type*) [Field K] [CharZero K] [Algebra ℝ K]

omit [Fintype ι] [CharZero K] in
include hb in
/-- An orthonormal basis stays orthonormal over `K`. -/
lemma baseChange_onb (i j : ι) : (E.baseChange K).B (b.baseChange K i) (b.baseChange K j) =
    if i = j then 1 else 0 := by
  rw [Basis.baseChange_apply, Basis.baseChange_apply, baseChange_B_tmul, hb]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
include hE in
/-- The multiplications still have trace 0 over `K`. -/
lemma baseChange_trace_zero (x : K ⊗[ℝ] V) :
    LinearMap.trace K _ ((E.baseChange K).L x) = 0 := by
  have := hE.finite
  have h : LinearMap.trace K _ ∘ₗ (E.baseChange K).mul = 0 := by
    refine tens_ext fun x => ?_
    have e : (E.baseChange K).mul (incl K x) = (E.L x).baseChange K := by
      refine tens_ext fun y => ?_
      change (E.baseChange K).mul (incl K x) (incl K y) = _
      simp only [incl, TensorProduct.mk_apply, baseChange_mul_tmul, LinearMap.baseChange_tmul,
        mul_one]
    rw [LinearMap.comp_apply, e, LinearMap.trace_baseChange, hE.trace_zero, map_zero]
    rfl
  exact LinearMap.congr_fun h x

variable (E b)

/-- The states of weight three in the Heisenberg algebra of `K ⊗ V` that are fixed by `Aut E`. -/
def invStates : Submodule K (Fock ι K) where
  carrier := {p | vir (b.baseChange K) 0 p = (3 : K) • p ∧
    ∀ g ∈ Aut E, fockMap (b.baseChange K) (ext K g).toLinearMap p = p}
  add_mem' {p r} hp hr := ⟨by rw [map_add, hp.1, hr.1, smul_add], fun g hg => by
    rw [map_add, hp.2 g hg, hr.2 g hg]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], fun _ _ => map_zero _⟩
  smul_mem' a p hp := ⟨by rw [map_smul, hp.1, smul_comm], fun g hg => by
    rw [map_smul, hp.2 g hg]⟩

/-- `∂T = L_{-1}ω`. -/
def derivT : Fock ι K := vir (b.baseChange K) (-1) (conformalVector (b.baseChange K))

variable {E b K}

omit [DecidableEq ι] [Algebra ℝ K] in
lemma state_comb {W : Type*} [AddCommGroup W] [Module K W] {β : Basis ι K W} (a c : K)
    (t : W →ₗ[K] W →ₗ[K] W →ₗ[K] K) (f : W →ₗ[K] W →ₗ[K] K) :
    state β (a • t) (c • f) 0 = a • state β t 0 0 + c • state β 0 f 0 := by
  have e0 : quadSt β (-2) (0 : W →ₗ[K] W →ₗ[K] K) = 0 := by
    simp only [quadSt, LinearMap.zero_apply, zero_smul, Finset.sum_const_zero]
  have e1 : cubSt β (0 : W →ₗ[K] W →ₗ[K] W →ₗ[K] K) = 0 := by
    simp only [cubSt, LinearMap.zero_apply, zero_smul, Finset.sum_const_zero]
  have e2 : linSt β (-3) (0 : W →ₗ[K] K) = 0 := by
    simp only [linSt, LinearMap.zero_apply, zero_smul, Finset.sum_const_zero]
  rw [state, state, state, cubSt_smul, quadSt_smul, e0, e1, e2]
  module

include hE hb

/-- The invariant states of weight three are the combinations of `W_d` and `∂T`. -/
lemma mem_invStates_iff {p : Fock ι K} : p ∈ invStates E b K ↔ ∃ a c : K,
    p = a • cubicState (E.baseChange K) (b.baseChange K) + c • derivT b K := by
  have hb' := baseChange_onb (K := K) hb
  have := hE.finite
  have hW := cubic_primary hb' (baseChange_trace_zero hE K)
  constructor
  · rintro ⟨h3, hg⟩
    have ht := fun g hg' => (fockMap_eq_iff hb' (g := ext K g)
      (Aut.form (ext_mem_Aut hg')) h3).1 (hg g hg')
    obtain ⟨c₃, hc3⟩ := inv_trilinear_ext hE (tensT (b.baseChange K) p)
      (fun x y z => (tensT_symm hb' p x y z).1) (fun x y z => (tensT_symm hb' p x y z).2)
      fun g hg' => (ht g hg').1
    obtain ⟨c₂, hc2⟩ := inv_bilinear_ext hE (tensB (b.baseChange K) p)
      fun g hg' => (ht g hg').2.1
    have hc1 := inv_linear_ext hE (tensL (b.baseChange K) p) fun g hg' => (ht g hg').2.2
    refine ⟨c₃, c₂ / 2, ?_⟩
    have e : c₂ • (E.baseChange K).B = (c₂ / 2) • ((2 : K) • (E.baseChange K).B) := by
      rw [smul_smul, div_mul_cancel₀ _ two_ne_zero]
    rw [eq_state hb' h3, hc3, hc2, hc1, e, state_comb, cubicState_eq, derivT,
      vir_neg_one_conformalVector hb']
  · rintro ⟨a, c, rfl⟩
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ⟨hW.1, fun g hg =>
      hW.2.2.1 _ (ext_mem_Aut hg)⟩) (Submodule.smul_mem _ _ ⟨?_, fun g hg => ?_⟩)
    · rw [derivT, vir_neg_one_conformalVector hb', vir_zero_state hb']
    · have h1 := (heisenberg_automorphisms hb').2 (ext K g) (Aut.form (ext_mem_Aut hg))
      rw [derivT, h1.2.2.2.1 _ _ le_rfl, h1.2.2.1]

/-- **Proposition 8.4**. The invariant states of weight three form a space of dimension 2 with the
basis `W_d`, `∂T`. Among them the primary states are the multiples of `W_d`. Here `K` is any field
that contains `ℝ`, the group is the compact group `Aut E`, and `E` is any of the four carriers; the
paper's case is `K = ℂ` and the Albert carrier. -/
theorem IsCarrier.invariant_weight_three :
    finrank K (invStates E b K) = 2 ∧
      invStates E b K =
        Submodule.span K {cubicState (E.baseChange K) (b.baseChange K), derivT b K} ∧
      (∀ p ∈ invStates E b K, (∀ n : ℤ, 1 ≤ n → vir (b.baseChange K) n p = 0) ↔
        p ∈ Submodule.span K {cubicState (E.baseChange K) (b.baseChange K)}) ∧
      cubicState (E.baseChange K) (b.baseChange K) ≠ 0 ∧
      vir (b.baseChange K) 1 (derivT b K) = (4 : K) • conformalVector (b.baseChange K) := by
  have hb' := baseChange_onb (K := K) hb
  have := hE.finite
  have hs1 := fun x y z => (cTri_symm (E := E.baseChange K) x y z).1
  have hs2 := fun x y z => (cTri_symm (E := E.baseChange K) x y z).2
  have hW := cubic_primary hb' (baseChange_trace_zero hE K)
  set W := cubicState (E.baseChange K) (b.baseChange K) with hWdef
  set T := derivT b K with hTdef
  have hcomb : ∀ a c : K, a • W + c • T = state (b.baseChange K) (a • (E.baseChange K).cTri)
      (c • ((2 : K) • (E.baseChange K).B)) 0 := fun a c => by
    rw [state_comb, ← cubicState_eq, hTdef, derivT, vir_neg_one_conformalVector hb']
  have hsym : ∀ a : K, (∀ x y z, (a • (E.baseChange K).cTri) x y z =
      (a • (E.baseChange K).cTri) y x z) ∧ ∀ x y z, (a • (E.baseChange K).cTri) x y z =
      (a • (E.baseChange K).cTri) x z y := fun a => by
    simp only [LinearMap.smul_apply]
    exact ⟨fun x y z => by rw [hs1], fun x y z => by rw [hs2]⟩
  obtain ⟨w, hw⟩ : ∃ w, IsIdem E w := by
    have := hE.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨w, -, hw, -⟩ := hE.exists_idem hx
    exact ⟨w, hw⟩
  have hBw : (E.baseChange K).B (incl K w) (incl K w) = 6 := by
    rw [baseChange_B_incl, hw.form, map_ofNat]
  have hcw : (E.baseChange K).c (incl K w) (incl K w) (incl K w) = 6 := by
    rw [baseChange_c_incl, MetricAlgebra.c, hw.2, hw.form, map_ofNat]
  have hzero : ∀ a c : K, a • W + c • T = 0 → a = 0 ∧ c = 0 := fun a c h => by
    have h2 := tens_state hb' (hsym a).1 (hsym a).2 (c • ((2 : K) • (E.baseChange K).B)) 0
    rw [← hcomb, h] at h2
    have e1 : tensT (b.baseChange K) (0 : Fock ι K) = 0 := by
      refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
      simp only [tensT_apply, map_zero, LinearMap.zero_apply]
    have e2 : tensB (b.baseChange K) (0 : Fock ι K) = 0 := by
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      simp only [tensB_apply, map_zero, LinearMap.zero_apply]
    rw [e1, e2] at h2
    have h3 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h2.1 (incl K w))
      (incl K w)) (incl K w)
    have h4 := LinearMap.congr_fun (LinearMap.congr_fun h2.2.1 (incl K w)) (incl K w)
    simp only [LinearMap.zero_apply, LinearMap.smul_apply, cTri_apply, hcw, hBw, smul_eq_mul]
      at h3 h4
    constructor
    · exact (mul_eq_zero.1 h3.symm).resolve_right (by norm_num)
    · exact (mul_eq_zero.1 h4.symm).resolve_right (by norm_num)
  have hspan : invStates E b K = Submodule.span K {W, T} := by
    ext p
    rw [mem_invStates_iff hE hb, Submodule.mem_span_pair]
    exact ⟨fun ⟨a, c, h⟩ => ⟨a, c, h.symm⟩, fun ⟨a, c, h⟩ => ⟨a, c, h.symm⟩⟩
  refine ⟨?_, hspan, fun p hp => ?_, fun h => ?_, ?_⟩
  · have hli : LinearIndependent K ![W, T] := LinearIndependent.pair_iff.2 hzero
    have := finrank_span_eq_card hli
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, ← hspan, Fintype.card_fin] at this
  · obtain ⟨a, c, rfl⟩ := (mem_invStates_iff hE hb).1 hp
    rw [Submodule.mem_span_singleton]
    constructor
    · intro h
      have h1 : ∀ n : ℤ, 1 ≤ n → virB (b.baseChange K) 0 0 n (state (b.baseChange K)
          (a • (E.baseChange K).cTri) (c • ((2 : K) • (E.baseChange K).B)) 0) = 0 := fun n hn => by
        rw [virB_apply, zero_mul, zero_smul, sub_zero, ← hcomb]; exact h n hn
      have h2 := ((primary_iff hb' (hsym a).1 (hsym a).2 _ _ _ _).1 h1).1 (incl K w) (incl K w)
      simp only [LinearMap.smul_apply, hBw, smul_eq_mul, zero_mul, mul_zero] at h2
      have h3 : c = 0 := by linear_combination (1 / 24 : K) * h2
      exact ⟨a, by rw [h3, zero_smul, add_zero]⟩
    · rintro ⟨d, hd⟩ n hn
      rw [← hd, map_smul, hW.2.1 n hn, smul_zero]
  · exact one_ne_zero (hzero 1 0 (by rw [h, smul_zero, zero_smul, add_zero])).1
  · have h0 := virB_one hb' (hsym 0).1 (hsym 0).2 ((2 : K) • (E.baseChange K).B) 0 0 0
    have e1 : (0 : K) • (E.baseChange K).cTri = 0 := zero_smul _ _
    have e2 : state (b.baseChange K) 0 ((2 : K) • (E.baseChange K).B) 0 = T := by
      rw [hTdef, derivT, vir_neg_one_conformalVector hb']
    rw [e1, e2, virB_apply, zero_mul, zero_smul, sub_zero, zero_smul, sub_zero, zero_smul,
      sub_zero] at h0
    rw [h0, quadSt_smul]
    have e3 : linSt (b.baseChange K) (-2) (0 : K ⊗[ℝ] V →ₗ[K] K) = 0 := by
      simp only [linSt, LinearMap.zero_apply, zero_smul, Finset.sum_const_zero]
    have e4 : quadSt (b.baseChange K) (-1) (E.baseChange K).B =
        (2 : K) • conformalVector (b.baseChange K) := by
      rw [conformalVector, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
      simp only [quadSt, hb', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    rw [e3, e4, add_zero, smul_smul]
    norm_num

end States

end

end Albert27
