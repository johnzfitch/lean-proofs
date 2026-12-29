/-
"Albert 27", Sections 9 and 10: the universal vacuum module by generators and relations.

Let `L` be a Lie algebra with a polarization `(ω, P)` as in `VacuumFunctional.lean` and `U ⊆ L` a
subspace. `VacMod S U` is the quotient of the tensor algebra of `L` by the left ideal of the
elements `a(xy - yx - [x,y] - ω(x,y))b` and `a·u` with `u ∈ U`. The elements of `L` act on it by
left multiplication, with `[x,y] = xy - yx - ω(x,y)`, and the class of 1 is killed by `U`. The
module is universal with this property. The functional `Λ` gives the invariant form, and a
derivation of `L` gives an operator on the module.
-/
import Albert27.VacuumFunctional
import Mathlib.LinearAlgebra.BilinearForm.Hom

namespace Albert27

noncomputable section

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

open TensorAlgebra (ι)

/-- The left ideal of the elements `a(xy - yx - [x,y] - ω(x,y))b` and `a·u`, `u ∈ U`. -/
def vacIdeal (S : Polarization K L) (U : Submodule K L) :
    Submodule (TensorAlgebra K L) (TensorAlgebra K L) :=
  Submodule.span _ ({a | ∃ x y b, a = S.rel x y * b} ∪ {a | ∃ u ∈ U, a = ι K u})

/-- The universal vacuum module. -/
abbrev VacMod (S : Polarization K L) (U : Submodule K L) : Type _ :=
  TensorAlgebra K L ⧸ vacIdeal S U

namespace VacMod

variable {S : Polarization K L} {U : Submodule K L}

lemma rel_mem (a : TensorAlgebra K L) (x y : L) (b : TensorAlgebra K L) :
    a * (S.rel x y * b) ∈ vacIdeal S U :=
  Submodule.smul_mem _ a (Submodule.subset_span (.inl ⟨x, y, b, rfl⟩))

lemma right_mem (a : TensorAlgebra K L) {u : L} (hu : u ∈ U) : a * ι K u ∈ vacIdeal S U :=
  Submodule.smul_mem _ a (Submodule.subset_span (.inr ⟨u, hu, rfl⟩))

/-- A `K`-linear condition that holds for the generators holds on the ideal. -/
lemma ideal_induction {N : Type*} [AddCommGroup N] [Module K N] (f : TensorAlgebra K L →ₗ[K] N)
    (h1 : ∀ a x y b, f (a * (S.rel x y * b)) = 0) (h2 : ∀ a, ∀ u ∈ U, f (a * ι K u) = 0)
    {a : TensorAlgebra K L} (ha : a ∈ vacIdeal S U) : f a = 0 := by
  have key : ∀ c, f (c * a) = 0 := by
    induction ha using Submodule.span_induction with
    | mem a h =>
      rintro c
      rcases h with ⟨x, y, b, rfl⟩ | ⟨u, hu, rfl⟩
      · exact h1 c x y b
      · exact h2 c u hu
    | zero => intro c; rw [mul_zero, map_zero]
    | add a b _ _ h h' => intro c; rw [mul_add, map_add, h, h', add_zero]
    | smul r a _ h => intro c; rw [smul_eq_mul, ← mul_assoc, h]
  simpa using key 1

/-- A `K`-linear map on the quotient. -/
def descend {N : Type*} [AddCommGroup N] [Module K N] (f : TensorAlgebra K L →ₗ[K] N)
    (h : ∀ a ∈ vacIdeal S U, f a = 0) : VacMod S U →ₗ[K] N :=
  ((vacIdeal S U).restrictScalars K).liftQ f (fun a ha => h a ha) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K (vacIdeal S U)).symm.toLinearMap

lemma descend_mk {N : Type*} [AddCommGroup N] [Module K N] (f : TensorAlgebra K L →ₗ[K] N)
    (h : ∀ a ∈ vacIdeal S U, f a = 0) (a : TensorAlgebra K L) :
    descend f h (Submodule.Quotient.mk a) = f a := rfl

lemma ind {C : VacMod S U → Prop} (h : ∀ a, C (Submodule.Quotient.mk a)) (u) : C u :=
  Submodule.Quotient.induction_on _ u h

variable (S U) in
/-- The projection as a `K`-linear map. -/
def proj : TensorAlgebra K L →ₗ[K] VacMod S U := (vacIdeal S U).mkQ.restrictScalars K

lemma proj_apply (a : TensorAlgebra K L) : proj S U a = Submodule.Quotient.mk a := rfl

lemma proj_eq_zero {a : TensorAlgebra K L} (h : a ∈ vacIdeal S U) : proj S U a = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 h

variable (S U) in
/-- The class of 1. -/
def vac : VacMod S U := Submodule.Quotient.mk 1

variable (S U) in
/-- The action of `L`. -/
def act : L →ₗ[K] Module.End K (VacMod S U) where
  toFun x := descend (proj S U ∘ₗ LinearMap.mulLeft K (ι K x))
    fun _ ha => proj_eq_zero (Submodule.smul_mem _ (ι K x) ha)
  map_add' x y := LinearMap.ext fun u => by
    induction u using ind with
    | h a =>
      rw [LinearMap.add_apply, descend_mk, descend_mk, descend_mk, ← LinearMap.add_apply,
        ← LinearMap.comp_add]
      congr 2
      ext b; simp [add_mul]
  map_smul' r x := LinearMap.ext fun u => by
    induction u using ind with
    | h a =>
      rw [RingHom.id_apply, LinearMap.smul_apply, descend_mk, descend_mk]
      simp

lemma act_mk (x : L) (a : TensorAlgebra K L) :
    act S U x (Submodule.Quotient.mk a) = Submodule.Quotient.mk (ι K x * a) := rfl

/-- The action satisfies the relations of the central extension. -/
theorem act_comm (x y : L) (u : VacMod S U) :
    act S U x (act S U y u) = act S U y (act S U x u) + act S U ⁅x, y⁆ u + S.ω x y • u := by
  induction u using ind with
  | h a =>
    have h := proj_eq_zero (S := S) (U := U) (rel_mem 1 x y a)
    simp only [Polarization.rel, one_mul, sub_mul, map_sub, mul_assoc, ← Algebra.smul_def,
      map_smul] at h
    simp only [act_mk]
    rw [sub_sub, sub_sub, sub_eq_zero] at h
    rw [add_assoc]
    exact h

theorem act_vac {x : L} (hx : x ∈ U) : act S U x (vac S U) = 0 := by
  rw [vac, act_mk, ← proj_apply, mul_one, ← one_mul (ι K x)]
  exact proj_eq_zero (right_mem 1 hx)

/-- A subspace that contains the vacuum and is stable under `L` is everything. -/
theorem generated (N : Submodule K (VacMod S U)) (hN : ∀ x, ∀ u ∈ N, act S U x u ∈ N)
    (h0 : vac S U ∈ N) : N = ⊤ := by
  have key : ∀ a : TensorAlgebra K L, ∀ b, (Submodule.Quotient.mk b : VacMod S U) ∈ N →
      (Submodule.Quotient.mk (a * b) : VacMod S U) ∈ N := fun a => by
    induction a using TensorAlgebra.induction with
    | algebraMap r => intro b hb; rw [← Algebra.smul_def]; exact N.smul_mem r hb
    | ι y => intro b hb; exact hN y _ hb
    | mul a a' h h' => intro b hb; rw [mul_assoc]; exact h _ (h' b hb)
    | add a a' h h' => intro b hb; rw [add_mul]; exact N.add_mem (h b hb) (h' b hb)
  refine Submodule.eq_top_iff'.2 fun u => ?_
  induction u using ind with
  | h a => rw [← mul_one a]; exact key a 1 h0

/-- The universal property. -/
theorem lift_exists {N : Type*} [AddCommGroup N] [Module K N] (f : L →ₗ[K] Module.End K N) (v : N)
    (hf : ∀ x y u, f x (f y u) = f y (f x u) + f ⁅x, y⁆ u + S.ω x y • u)
    (hv : ∀ u ∈ U, f u v = 0) :
    ∃ φ : VacMod S U →ₗ[K] N, φ (vac S U) = v ∧ ∀ x u, φ (act S U x u) = f x (φ u) := by
  let G := TensorAlgebra.lift K f
  have hrel : ∀ x y, G (S.rel x y) = 0 := fun x y => LinearMap.ext fun u => by
    simp only [G, Polarization.rel, map_sub, map_mul, TensorAlgebra.lift_ι_apply, AlgHom.commutes,
      LinearMap.sub_apply, Module.End.mul_apply, Module.algebraMap_end_apply, hf x y u,
      LinearMap.zero_apply]
    abel
  refine ⟨descend (LinearMap.applyₗ v ∘ₗ G.toLinearMap) fun a ha =>
    ideal_induction _ (fun a x y b => ?_) (fun a u hu => ?_) ha, ?_, fun x u => ?_⟩
  · change G (a * (S.rel x y * b)) v = 0
    rw [map_mul, map_mul, hrel, zero_mul, mul_zero, LinearMap.zero_apply]
  · change G (a * ι K u) v = 0
    rw [map_mul, Module.End.mul_apply, TensorAlgebra.lift_ι_apply, hv u hu, map_zero]
  · change G 1 v = v
    rw [map_one]; rfl
  · induction u using ind with
    | h a =>
      change G (ι K x * a) v = f x (G a v)
      rw [map_mul, Module.End.mul_apply, TensorAlgebra.lift_ι_apply]

/-! ### The operator of a derivation -/

lemma tder_ι_zero (δ : L →ₗ[K] L) (y : L) : tder δ 0 (ι K y) = ι K (δ y) := by
  rw [tder_ι, LinearMap.zero_apply, map_zero, add_zero]

/-- The operator on the module that is given by a derivation `δ` of `L` with
`ω(δx, y) + ω(x, δy) = 0` and `δU ⊆ U`. -/
theorem derivation_exists (δ : L →ₗ[K] L) (h1 : ∀ x y, δ ⁅x, y⁆ = ⁅δ x, y⁆ + ⁅x, δ y⁆)
    (h2 : ∀ x y, S.ω (δ x) y + S.ω x (δ y) = 0) (h3 : ∀ u ∈ U, δ u ∈ U) :
    ∃ D : Module.End K (VacMod S U), D (vac S U) = 0 ∧
      ∀ x u, D (act S U x u) = act S U x (D u) + act S U (δ x) u := by
  refine ⟨descend (proj S U ∘ₗ tder δ 0) fun a ha =>
    ideal_induction _ (fun a x y b => ?_) (fun a u hu => ?_) ha, ?_, fun x u => ?_⟩
  · rw [LinearMap.comp_apply, tder_mul, tder_mul, S.tder_rel δ 0 h1 fun x y => (h2 x y).symm,
      add_mul, mul_add, mul_add, map_add, map_add, map_add, proj_eq_zero (rel_mem _ _ _ _),
      proj_eq_zero (rel_mem _ _ _ _), proj_eq_zero (rel_mem _ _ _ _),
      proj_eq_zero (rel_mem _ _ _ _)]
    simp
  · rw [LinearMap.comp_apply, tder_mul, tder_ι_zero, map_add,
      proj_eq_zero (right_mem _ (h3 u hu)), proj_eq_zero (right_mem _ hu), add_zero]
  · change proj S U (tder δ 0 1) = 0
    rw [tder_one, map_zero]
  · induction u using ind with
    | h a =>
      change proj S U (tder δ 0 (ι K x * a)) = _
      rw [tder_mul, tder_ι_zero, map_add]
      rfl

/-! ### The invariant form -/

/-- The antiautomorphism of the tensor algebra with `x ↦ -σ(x)`. -/
def anti (σ : L →ₗ[K] L) : TensorAlgebra K L →ₐ[K] (TensorAlgebra K L)ᵐᵒᵖ :=
  TensorAlgebra.lift K ((MulOpposite.opLinearEquiv K).toLinearMap ∘ₗ (-(ι K ∘ₗ σ)))

lemma anti_ι (σ : L →ₗ[K] L) (x : L) : (anti σ (ι K x)).unop = -ι K (σ x) := by
  rw [anti, TensorAlgebra.lift_ι_apply]; rfl

lemma anti_mul (σ : L →ₗ[K] L) (a b : TensorAlgebra K L) :
    (anti σ (a * b)).unop = (anti σ b).unop * (anti σ a).unop := by
  rw [map_mul]; rfl

lemma anti_rel (σ : L →ₗ[K] L) (h1 : ∀ x y, σ ⁅x, y⁆ = ⁅σ x, σ y⁆)
    (h2 : ∀ x y, S.ω (σ x) (σ y) = -S.ω x y) (x y : L) :
    (anti σ (S.rel x y)).unop = -S.rel (σ x) (σ y) := by
  rw [Polarization.rel, map_sub, map_sub, map_sub, AlgHom.commutes, MulOpposite.unop_sub,
    MulOpposite.unop_sub, MulOpposite.unop_sub, anti_mul, anti_mul, anti_ι, anti_ι, anti_ι, h1,
    Polarization.rel, h2, map_neg]
  change _ - algebraMap K _ (S.ω x y) = _
  rw [neg_mul_neg, neg_mul_neg]
  abel

/-- The invariant form. Let `σ` be an automorphism of `L` with `ω(σx, σy) = -ω(x, y)` that maps `U`
into `L₋`. Then there is a bilinear form `F` on the module with `F(|0⟩, |0⟩) = 1` and
`F(x·u, v) = -F(u, σ(x)·v)`. -/
theorem form_exists (hU : ∀ x, ∀ u ∈ U, ⁅S.P x, u⁆ ∈ U ∧ S.ω (S.P x) u = 0) (σ : L →ₗ[K] L)
    (h1 : ∀ x y, σ ⁅x, y⁆ = ⁅σ x, σ y⁆) (h2 : ∀ x y, S.ω (σ x) (σ y) = -S.ω x y)
    (h3 : ∀ u ∈ U, S.P (σ u) = 0) :
    ∃ F : LinearMap.BilinForm K (VacMod S U), F (vac S U) (vac S U) = 1 ∧
      ∀ x u v, F (act S U x u) v = -F u (act S U (σ x) v) := by
  have hI : ∀ c, ∀ b ∈ vacIdeal S U, S.vev (c * b) = 0 := fun c b hb =>
    ideal_induction (S.vev ∘ₗ LinearMap.mulLeft K c)
      (fun a x y b => by
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, S.vev_rel])
      (fun a u hu => by
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, S.vev_right hU _ u hu]) hb
  let G : TensorAlgebra K L →ₗ[K] VacMod S U →ₗ[K] K :=
    { toFun := fun a => descend (S.vev ∘ₗ LinearMap.mulLeft K (anti σ a).unop) fun b hb => hI _ b hb
      map_add' := fun a a' => LinearMap.ext fun u => by
        induction u using ind with
        | h b =>
          change S.vev ((anti σ (a + a')).unop * b) =
            S.vev ((anti σ a).unop * b) + S.vev ((anti σ a').unop * b)
          rw [map_add, MulOpposite.unop_add, add_mul, map_add]
      map_smul' := fun r a => LinearMap.ext fun u => by
        induction u using ind with
        | h b =>
          change S.vev ((anti σ (r • a)).unop * b) = r • S.vev ((anti σ a).unop * b)
          rw [map_smul, MulOpposite.unop_smul, smul_mul_assoc, map_smul] }
  have hG : ∀ a b, G a (Submodule.Quotient.mk b) = S.vev ((anti σ a).unop * b) := fun a b => rfl
  refine ⟨descend G fun a ha => ideal_induction G (fun a x y b => LinearMap.ext fun u => ?_)
    (fun a w hw => LinearMap.ext fun u => ?_) ha, ?_, fun x u v => ?_⟩
  · induction u using ind with
    | h c =>
      rw [hG, anti_mul, anti_mul, anti_rel σ h1 h2, mul_assoc, mul_assoc, neg_mul, mul_neg, map_neg,
        S.vev_rel, neg_zero, LinearMap.zero_apply]
  · induction u using ind with
    | h c =>
      rw [hG, anti_mul, anti_ι, neg_mul, neg_mul, mul_assoc, map_neg, S.vev_neg (h3 w hw), neg_zero,
        LinearMap.zero_apply]
  · change S.vev ((anti σ 1).unop * 1) = 1
    rw [map_one, MulOpposite.unop_one, one_mul, S.vev_one]
  · induction u using ind with
    | h a =>
      induction v using ind with
      | h b =>
        change S.vev ((anti σ (ι K x * a)).unop * b) = -S.vev ((anti σ a).unop * (ι K (σ x) * b))
        rw [anti_mul, anti_ι, mul_assoc, neg_mul, mul_neg, map_neg]

end VacMod

end

end Albert27
