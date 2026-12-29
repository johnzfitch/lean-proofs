/-
"Softmax Beyond the Simplex", Section 9.4: radial and effect coordinates (Proposition 9.5) and the
normalization of a singular family inside the support face (Proposition 9.6).

For an idempotent `s` the Peirce space `V_1(s)` is a Euclidean Jordan algebra with unit `s`; this is
the type `Face hs`, with the inner product of `J`, for which its primitive idempotents have norm
one.
-/
import GibbsChart.ExpDerivative
import GibbsChart.Transporter

namespace GibbsChart

open scoped InnerProductSpace
open Finset

/-! ### The face algebra -/

section Face

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]

/-- The face algebra `J_s = V_1(s)` of an idempotent `s`. -/
def Face {s : J} (_ : IsIdem s) : Type _ := V 1 s

variable {s : J} (hs : IsIdem s)

noncomputable instance : NormedAddCommGroup (Face hs) :=
  inferInstanceAs (NormedAddCommGroup (V 1 s))

noncomputable instance : InnerProductSpace ℝ (Face hs) :=
  inferInstanceAs (InnerProductSpace ℝ (V 1 s))

instance [FiniteDimensional ℝ J] : FiniteDimensional ℝ (Face hs) :=
  inferInstanceAs (FiniteDimensional ℝ (V 1 s))

/-- The inclusion of the face algebra into `J`. -/
noncomputable def Face.incl : Face hs →ₗ[ℝ] J := (V 1 s).subtype

/-- An element of `V_1(s)` as an element of the face algebra. -/
def Face.mk (x : J) (hx : s ∘ⱼ x = x) : Face hs := ⟨x, mem_V_one.2 hx⟩

@[simp] lemma Face.incl_mk (x : J) (hx : s ∘ⱼ x = x) : Face.incl hs (Face.mk hs x hx) = x := rfl

lemma Face.incl_injective : Function.Injective (Face.incl hs) := Subtype.val_injective

lemma Face.mul_incl (x : Face hs) : s ∘ⱼ Face.incl hs x = Face.incl hs x := mem_V_one.1 x.2

lemma Face.inner_incl (x y : Face hs) : ⟪Face.incl hs x, Face.incl hs y⟫_ℝ = ⟪x, y⟫_ℝ := rfl

lemma Face.mul_mem (x y : Face hs) :
    s ∘ⱼ (Face.incl hs x ∘ⱼ Face.incl hs y) = Face.incl hs x ∘ⱼ Face.incl hs y :=
  mem_V_one.1 (hs.mul_mem (Or.inl x.2) y.2)

/-- `V_1(s)` is a Euclidean Jordan algebra with unit `s`. -/
noncomputable instance : EuclideanJordan (Face hs) where
  L := LinearMap.mk₂ ℝ (fun x y => Face.mk hs _ (Face.mul_mem hs x y))
    (fun x y z => Face.incl_injective hs (by simp))
    (fun c x y => Face.incl_injective hs (by simp))
    (fun x y z => Face.incl_injective hs (by simp))
    (fun c x y => Face.incl_injective hs (by simp))
  e := Face.mk hs s hs
  comm' x y := Face.incl_injective hs (by simp [jcomm (Face.incl hs x)])
  one' x := Face.incl_injective hs (Face.mul_incl hs x)
  jordan' x y := Face.incl_injective hs (by simp [jordan])
  symm' x y z := by
    rw [← Face.inner_incl, ← Face.inner_incl]
    exact inner_L _ _ _

@[simp] lemma Face.incl_mul (x y : Face hs) :
    Face.incl hs (x ∘ⱼ y) = Face.incl hs x ∘ⱼ Face.incl hs y := rfl

@[simp] lemma Face.incl_e : Face.incl hs e = s := rfl

lemma Face.incl_P (x y : Face hs) :
    Face.incl hs (P x y) = P (Face.incl hs x) (Face.incl hs y) := by
  simp only [P_apply, map_sub, map_smul, Face.incl_mul]

lemma Face.isIdem_incl {x : Face hs} : IsIdem (Face.incl hs x) ↔ IsIdem x :=
  (Face.incl_injective hs).eq_iff (a := x ∘ⱼ x) (b := x)

/-- A primitive idempotent of the face algebra is primitive in `J`. -/
lemma Face.isPrim_incl {c : Face hs} (hc : IsPrim c) : IsPrim (Face.incl hs c) where
  idem := (Face.isIdem_incl hs).2 hc.idem
  ne_zero h := hc.ne_zero (Face.incl_injective hs (h.trans (map_zero _).symm))
  indec a b ha hb hab h := by
    have key : ∀ x : J, Face.incl hs c ∘ⱼ x = x → s ∘ⱼ x = x := fun x hx => by
      have h1 : (e - s) ∘ⱼ Face.incl hs c = 0 := by
        rw [map_sub, LinearMap.sub_apply, e_jmul, Face.mul_incl, sub_self]
      have h2 := IsIdem.mul_of_orth ((Face.isIdem_incl hs).2 hc.idem) h1 hx
      rw [map_sub, LinearMap.sub_apply, e_jmul, sub_eq_zero] at h2
      exact h2.symm
    have h1 : s ∘ⱼ a = a := key a (by
      rw [← h, map_add, LinearMap.add_apply, jcomm b, hab, add_zero]; exact ha)
    have h2 : s ∘ⱼ b = b := key b (by
      rw [← h, map_add, LinearMap.add_apply, hab, zero_add]; exact hb)
    have h3 := hc.indec (Face.mk hs a h1) (Face.mk hs b h2)
      ((Face.isIdem_incl hs).1 ha) ((Face.isIdem_incl hs).1 hb)
      (Face.incl_injective hs hab) (Face.incl_injective hs h)
    exact h3.imp (congrArg (Face.incl hs)) (congrArg (Face.incl hs))

instance [TraceForm J] : TraceForm (Face hs) where
  prim_norm c hc := by rw [← Face.inner_incl]; exact (Face.isPrim_incl hs hc).inner_self

lemma Face.incl_mem_cone {x : Face hs} (h : x ∈ cone (Face hs)) : Face.incl hs x ∈ cone J := by
  obtain ⟨y, rfl⟩ := h; exact sq_mem_cone _

end Face

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {m : Type*} [Fintype m]

/-! ### `P` as an operator-valued analytic function -/

/-- `P(a)` as a continuous operator. -/
noncomputable def PL (a : J) : J →L[ℝ] J := clm (P a)

@[simp] lemma PL_apply (a x : J) : PL a x = P a x := rfl

lemma PL_eq (a : J) :
    PL a = (2 : ℝ) • (mulCL J a).comp (mulCL J a) - mulCL J (a ∘ⱼ a) := by
  ext x; rfl

lemma analyticAt_PL (a : J) : AnalyticAt ℝ (PL (J := J)) a := by
  have h1 : AnalyticAt ℝ (fun a : J => mulCL J a) a := (mulCL J).analyticAt a
  have h2 : AnalyticAt ℝ (fun a : J => a ∘ⱼ a) a :=
    ((mulCL J).analyticAt_bilinear (a, a)).comp (f := fun a : J => (a, a))
      (analyticAt_id.prod analyticAt_id)
  have h3 : AnalyticAt ℝ (fun a : J => mulCL J (a ∘ⱼ a)) a :=
    ((mulCL J).analyticAt (a ∘ⱼ a)).comp (f := fun a : J => a ∘ⱼ a) h2
  have h4 : AnalyticAt ℝ (fun a : J => (mulCL J a).comp (mulCL J a)) a :=
    ((ContinuousLinearMap.compL ℝ J J J).analyticAt_bilinear (mulCL J a, mulCL J a)).comp
      (f := fun a : J => (mulCL J a, mulCL J a)) (h1.prod h1)
  exact ((h4.const_smul (c := (2 : ℝ))).sub h3).congr
    (Filter.Eventually.of_forall fun a => (PL_eq a).symm)

/-- `(a, x) ↦ P(a) x` is analytic along analytic families. -/
lemma analyticAt_P_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → J} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun x => P (f x) (g x)) x := by
  have h1 : AnalyticAt ℝ (fun x => PL (f x)) x := (analyticAt_PL (f x)).comp hf
  exact ((ContinuousLinearMap.id ℝ (J →L[ℝ] J)).analyticAt_bilinear (PL (f x), g x)).comp
    (f := fun x => (PL (f x), g x)) (h1.prod hg)

variable [TraceForm J]

/-! ### Proposition 9.5 -/

variable (J m) in
/-- The strict effect manifold `{(E_j) ∈ Ω^m | ∑ E_j = e}`. -/
def strictEffects : Set (m → J) := {E | (∀ j, E j ∈ ocone J) ∧ ∑ j, E j = e}

/-- The radial and effect coordinates `(S, (E_j))` of a family `(A_j)`. -/
noncomputable def radialEffect (A : m → J) : J × (m → J) := (∑ j, A j, effect A)

/-- The inverse `A_j = P(S^{1/2}) E_j`. -/
noncomputable def radialEffectInv (p : J × (m → J)) : m → J := fun j => P (jsqrt p.1) (p.2 j)

lemma sum_mem_ocone [Nonempty m] {A : m → J} (h : ∀ j, A j ∈ ocone J) : ∑ j, A j ∈ ocone J := by
  classical
  obtain ⟨j0⟩ := ‹Nonempty m›
  rw [← add_sum_erase _ _ (mem_univ j0)]
  exact add_mem_ocone (h j0) (sum_mem_cone fun i _ => ocone_subset (h i))

omit [TraceForm J] in
lemma sum_radialEffectInv {p : J × (m → J)} (h : ∑ j, p.2 j = e) (hp : P (jsqrt p.1) e = p.1) :
    ∑ j, radialEffectInv p j = p.1 := by
  simp only [radialEffectInv]; rw [← map_sum, h, hp]

lemma radialEffectInv_radialEffect {A : m → J} (hS : ∑ j, A j ∈ ocone J) :
    radialEffectInv (radialEffect A) = A :=
  funext fun j => P_jsqrt_jisqrt_apply hS (A j)

lemma radialEffect_radialEffectInv {p : J × (m → J)} (hS : p.1 ∈ ocone J) (h : ∑ j, p.2 j = e) :
    radialEffect (radialEffectInv p) = p := by
  have h1 := sum_radialEffectInv h (P_jsqrt_e (ocone_subset hS))
  refine Prod.ext h1 (funext fun j => ?_)
  change P (jisqrt (∑ i, radialEffectInv p i)) (P (jsqrt p.1) (p.2 j)) = p.2 j
  rw [h1, P_jisqrt_jsqrt_apply hS]

/-- Proposition 9.5: `(A_j) ↦ (S, (E_j))` and `(S, (E_j)) ↦ (P(S^{1/2}) E_j)` are mutually inverse
real-analytic maps between `Ω^m` and `Ω × E°_m(J)`. The index set is not empty, as in the paper. -/
theorem radial_effect_diffeo [Nonempty m] :
    AnalyticDiffeoOn (radialEffect (J := J) (m := m)) radialEffectInv
      {A | ∀ j, A j ∈ ocone J} (ocone J ×ˢ strictEffects J m) := {
  mapsTo A hA := by
    have hS := sum_mem_ocone hA
    exact ⟨hS, fun j => P_jisqrt_mem_ocone hS (hA j),
      (effect_normalization (fun j => ocone_subset (hA j)) hS).2.1⟩
  mapsTo_inv p hp := fun j => P_jsqrt_mem_ocone hp.1 (hp.2.1 j)
  left_inv A hA := radialEffectInv_radialEffect (sum_mem_ocone hA)
  right_inv p hp := radialEffect_radialEffectInv hp.1 hp.2.2
  analytic A hA := by
    have h0 : ∀ j, AnalyticAt ℝ (fun A : m → J => A j) A := fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => J) j).analyticAt A
    have h1 : AnalyticAt ℝ (fun A : m → J => ∑ j, A j) A :=
      Finset.analyticAt_fun_sum _ fun j _ => h0 j
    have h2 : AnalyticAt ℝ (fun A : m → J => jisqrt (∑ j, A j)) A :=
      (analyticAt_jisqrt (sum_mem_ocone hA)).comp (f := fun A : m → J => ∑ j, A j) h1
    exact h1.prod (AnalyticAt.pi fun j => analyticAt_P_apply h2 (h0 j))
  analytic_inv p hp := by
    have h1 : AnalyticAt ℝ (fun p : J × (m → J) => jsqrt p.1) p :=
      (analyticAt_jsqrt hp.1).comp (f := fun p : J × (m → J) => p.1) analyticAt_fst
    refine AnalyticAt.pi fun j => analyticAt_P_apply h1 ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => J) j).analyticAt p.2).comp
      (f := fun p : J × (m → J) => p.2) analyticAt_snd }

/-- The text after Proposition 9.5: on the larger locus `A_j ∈ Ω̄`, `S ∈ Ω`, the same formulas give
a bijection onto `Ω × {(E_j) ∈ Ω̄^m | ∑ E_j = e}`. -/
theorem radial_effect_bijOn : Set.BijOn (radialEffect (J := J) (m := m))
    {A | (∀ j, A j ∈ cone J) ∧ ∑ j, A j ∈ ocone J}
    (ocone J ×ˢ {E | (∀ j, E j ∈ cone J) ∧ ∑ j, E j = e}) := by
  refine Set.InvOn.bijOn (f' := radialEffectInv)
    ⟨fun A hA => radialEffectInv_radialEffect hA.2,
      fun p hp => radialEffect_radialEffectInv hp.1 hp.2.2⟩ (fun A hA => ?_) fun p hp => ?_
  · have h := effect_normalization hA.1 hA.2
    exact ⟨hA.2, h.1, h.2.1⟩
  · refine ⟨fun j => P_mem_cone _ (hp.2.1 j), ?_⟩
    rw [sum_radialEffectInv hp.2.2 (P_jsqrt_e (ocone_subset hp.1))]
    exact hp.1

/-- Proposition 9.5, the two channels: for `g = P(q^{1/2}) P(K^{1/2})`, `g e = S`,
`g = P(S^{1/2}) U(q, K)`, and `A_j = P(S^{1/2}) U(q, K) Ê_j`. -/
theorem two_channel {q : J} (hq : q ∈ ocone J) {k : m → J} (hK : ∑ j, k j ∈ ocone J) :
    (P (jsqrt q) ∘ₗ P (jsqrt (∑ j, k j))) e = score J q (∑ j, k j) ∧
      P (jsqrt q) ∘ₗ P (jsqrt (∑ j, k j)) =
        P (jsqrt (score J q (∑ j, k j))) ∘ₗ transporter q (∑ j, k j) ∧
      ∀ j, P (jsqrt q) (k j) =
        P (jsqrt (score J q (∑ j, k j))) (transporter q (∑ j, k j) (effect k j)) := by
  have h1 := (polar_factorization hq hK).1
  refine ⟨?_, h1, fun j => ?_⟩
  · rw [LinearMap.comp_apply, P_jsqrt_e (ocone_subset hK)]; rfl
  · have h2 := LinearMap.congr_fun h1 (effect k j)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, effect, P_jsqrt_jisqrt_apply hK] at h2
    exact h2

/-- The triple `(S / tr S, log tr S, U)` after Proposition 9.6 determines `S` and
`g = P(S^{1/2}) U`. -/
theorem triple_reconstructs [Nontrivial J] {q K : J} (hq : q ∈ ocone J) (hK : K ∈ ocone J) :
    score J q K = Real.exp (Real.log (tr (score J q K))) • normalize (score J q K) ∧
      P (jsqrt q) ∘ₗ P (jsqrt K) = P (jsqrt (Real.exp (Real.log (tr (score J q K))) •
        normalize (score J q K))) ∘ₗ transporter q K := by
  have h1 := tr_pos (score_mem hq hK)
  have h2 : score J q K =
      Real.exp (Real.log (tr (score J q K))) • normalize (score J q K) := by
    rw [Real.exp_log h1, normalize, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  exact ⟨h2, by rw [← h2]; exact (polar_factorization hq hK).1⟩

/-! ### Proposition 9.6 -/

section
omit [TraceForm J]

/-- The support idempotent of `S`: the sum of the frame elements with a nonzero eigenvalue. -/
noncomputable def supp (S : J) : J := jfun (fun t => if t = 0 then 0 else 1) S

lemma supp_diag {ι : Type*} [Fintype ι] (F : Frame J ι) (a : ι → ℝ) :
    supp (F.diag a) = F.diag fun i => if a i = 0 then 0 else 1 := jfun_diag _ _ _

lemma isIdem_supp (S : J) : IsIdem (supp S) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame S
  rw [supp_diag, IsIdem, F.diag_mul]
  congr 1; funext i; simp

lemma supp_mul_self (S : J) : supp S ∘ⱼ S = S := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame S
  rw [supp_diag, F.diag_mul]
  congr 1; funext i
  by_cases h : a i = 0 <;> simp [h]

end

/-- A primitive idempotent of the support face pairs positively with `S`. -/
lemma inner_pos_of_supp {S c : J} (hS : S ∈ cone J) (hc : IsPrim c) (h : supp S ∘ⱼ c = c) :
    0 < ⟪S, c⟫_ℝ := by
  refine lt_of_le_of_ne (hc.idem.inner_nonneg hS) fun h0 => ?_
  obtain ⟨n, F, a, rfl⟩ := exists_frame S
  have ha := F.diag_mem_cone.1 hS
  rw [F.inner_diag_right] at h0
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (ha i) (hc.idem.inner_nonneg (F.prim i).mem_cone)).1 h0.symm
  have h2 : ⟪supp (F.diag a), c⟫_ℝ = 0 := by
    rw [supp_diag, F.inner_diag_right]
    refine sum_eq_zero fun i hi => ?_
    by_cases h : a i = 0
    · simp [h]
    · rw [(mul_eq_zero.1 (h1 i hi)).resolve_left h, mul_zero]
  have h3 : ⟪supp (F.diag a), c⟫_ℝ = 1 := by
    calc ⟪supp (F.diag a), c⟫_ℝ = ⟪supp (F.diag a), c ∘ⱼ c⟫_ℝ := by rw [hc.sq]
      _ = ⟪c ∘ⱼ supp (F.diag a), c⟫_ℝ := (inner_L _ _ _).symm
      _ = 1 := by rw [jcomm, h, hc.inner_self]
  linarith

omit [TraceForm J] in
/-- Proposition 9.6, first part: the members of the family lie in `V_1(s)`. -/
theorem mem_support_face {A : m → J} (hA : ∀ j, A j ∈ cone J) (j : m) :
    supp (∑ i, A i) ∘ⱼ A j = A j := by
  have hs := isIdem_supp (∑ i, A i)
  have h1 : ∑ i, ⟪A i, e - supp (∑ i, A i)⟫_ℝ = 0 := by
    rw [← sum_inner]
    calc ⟪∑ i, A i, e - supp (∑ i, A i)⟫_ℝ
        = ⟪supp (∑ i, A i) ∘ⱼ ∑ i, A i, e - supp (∑ i, A i)⟫_ℝ := by rw [supp_mul_self]
      _ = 0 := by rw [inner_L, hs.mul_compl, inner_zero_right]
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => hs.compl.inner_nonneg (hA i)).1 h1 j (mem_univ _)
  have h3 := hs.compl.mul_eq_zero_of_inner (hA j) h2
  rw [map_sub, LinearMap.sub_apply, e_jmul, sub_eq_zero] at h3
  exact h3.symm

/-- The family `(A_j)` as a family in the face algebra of the support of `S = ∑ A_j`. -/
noncomputable def faceFamily {A : m → J} (hA : ∀ j, A j ∈ cone J) (j : m) :
    Face (isIdem_supp (∑ i, A i)) := Face.mk _ (A j) (mem_support_face hA j)

omit [TraceForm J] in
lemma incl_sum_faceFamily {A : m → J} (hA : ∀ j, A j ∈ cone J) :
    Face.incl _ (∑ j, faceFamily hA j) = ∑ j, A j := by
  rw [map_sum]; rfl

lemma sum_faceFamily_mem_ocone {A : m → J} (hA : ∀ j, A j ∈ cone J) :
    ∑ j, faceFamily hA j ∈ ocone (Face (isIdem_supp (∑ i, A i))) := by
  refine mem_ocone_iff_prim.2 fun c hc => ?_
  rw [← Face.inner_incl, incl_sum_faceFamily hA]
  exact inner_pos_of_supp (sum_mem_cone fun i _ => hA i) (Face.isPrim_incl _ hc) (Face.mul_incl _ c)

lemma faceFamily_mem_cone {A : m → J} (hA : ∀ j, A j ∈ cone J) (j : m) :
    faceFamily hA j ∈ cone (Face (isIdem_supp (∑ i, A i))) := by
  refine mem_cone_iff_prim.2 fun c hc => ?_
  rw [← Face.inner_incl]
  exact (Face.isPrim_incl _ hc).idem.inner_nonneg (hA j)

/-- Proposition 9.6: let `A_j ∈ Ω̄` and let `s` be the support idempotent of `S = ∑ A_j`. Every
`A_j` lies in the face algebra `J_s = V_1(s)`, in which `S` is in the open cone. The effects
`E_j = P_{J_s}(S^{-1/2}) A_j`, computed in `J_s`, lie in the cone and sum to `s`; with `E_0 = e - s`
they form an effect family in `J`. The paper assumes `S ≠ 0`, which is not needed. -/
theorem support_face_effects {A : m → J} (hA : ∀ j, A j ∈ cone J) :
    (∀ j, supp (∑ i, A i) ∘ⱼ A j = A j) ∧
      ∑ j, faceFamily hA j ∈ ocone (Face (isIdem_supp (∑ i, A i))) ∧
      ∑ j, Face.incl _ (effect (faceFamily hA) j) = supp (∑ i, A i) ∧
      (∀ j, Face.incl _ (effect (faceFamily hA) j) ∈ cone J) ∧
      e - supp (∑ i, A i) ∈ cone J ∧
      e - supp (∑ i, A i) + ∑ j, Face.incl _ (effect (faceFamily hA) j) = e := by
  have h := effect_normalization (faceFamily_mem_cone hA) (sum_faceFamily_mem_ocone hA)
  have h1 : ∑ j, Face.incl _ (effect (faceFamily hA) j) = supp (∑ i, A i) := by
    rw [← map_sum, h.2.1]; rfl
  exact ⟨mem_support_face hA, sum_faceFamily_mem_ocone hA, h1,
    fun j => Face.incl_mem_cone _ (h.1 j), (isIdem_supp _).compl.mem_cone,
    by rw [h1, sub_add_cancel]⟩

end GibbsChart
