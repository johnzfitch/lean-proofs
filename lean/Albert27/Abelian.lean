/-
"Albert 27", Proposition 9.2: the carrier alone is abelian.

The paper takes a conformal vertex algebra of CFT type whose weight-one space is `V = 26` as an
`F₄`-module. The commutator formula for two weight-one fields then reads
`[x_m, y_n] = β(x,y)_{m+n} + m F(x,y) δ_{m+n,0}` with a bilinear map `β : V × V → V` (the
first-order pole) and a bilinear form `F` (the second-order pole), both `F₄`-invariant. This formula
is the input here; it is the content of the structure `Currents`. What is proved is the
representation theory:

* every invariant alternating bilinear map `V × V → V` is 0 (`alternating_zero`);
* so the currents commute up to the central term, and `F` is a multiple of `q`, nondegenerate if it
  is not 0 (`carrier_abelian`).

The first point also gives that `*` is the only invariant product on `V` up to a factor
(`product_unique`), which is the finite part of Theorem 9.4.

The paper reads the first point from `Λ²V = 52 ⊕ 273`. Here is a direct proof. Let `w` be an
idempotent vector. Products of two reflections of `V_{-1}(w)` come from automorphisms that fix `w`,
so on `V_{-1}(w)` an invariant `β(w, ·)` is a scalar, and in the same way `β(a, ·)` is a scalar on
the block `V₁₂` of a frame `a, b, c` if the block has dimension at least 3. The relation
`a + b + c = 0` and the symmetries of the frame make both scalars 0. For `dim V = 8` the blocks have
dimension 2 and the argument fails: `V` is then the adjoint module of `SU(3)`, and the bracket of
the Lie algebra is an invariant alternating map that is not 0. The statement is proved for 14 and
26.
-/
import Albert27.InvariantStates
import Mathlib.LinearAlgebra.Center

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open TensorProduct

noncomputable section

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- In a subspace of dimension at least 3 there is a vector of given length that is orthogonal to
two given vectors. -/
lemma IsCarrier.exists_orth {S : Submodule ℝ V} (h3 : 3 ≤ finrank ℝ S) (x y : V) :
    ∃ z ∈ S, E.B x z = 0 ∧ E.B y z = 0 ∧ E.B z z = 9 / 2 := by
  have := hE.finite
  let φ : S →ₗ[ℝ] ℝ × ℝ := ((E.B x).comp S.subtype).prod ((E.B y).comp S.subtype)
  have hk : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_self]; omega)
  obtain ⟨z, hz, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h1 : (E.B x z, E.B y z) = (0, 0) := LinearMap.mem_ker.1 hz
  obtain ⟨t, -, ht⟩ := hE.exists_unit (y := (z : V)) (fun h => h0 (Subtype.ext h))
    (c := 9 / 2) (by norm_num)
  refine ⟨t • z, S.smul_mem t z.2, ?_, ?_, ht⟩
  · rw [map_smul, show E.B x z = 0 from congrArg Prod.fst h1, smul_zero]
  · rw [map_smul, show E.B y z = 0 from congrArg Prod.snd h1, smul_zero]

/-- Let `S` be a subspace of dimension at least 3 of `V_{-1}(w)` and `T` a linear map that preserves
`S`. If `T` commutes on `S` with the automorphisms that fix `w` and the orthogonal complement of `S`
in `V_{-1}(w)`, then `T` is a scalar on `S`. -/
lemma IsCarrier.scalar_of_comm {w : V} (hw : IsIdem E w) {S : Submodule ℝ V} (hS : S ≤ neg E w)
    (h3 : 3 ≤ finrank ℝ S) (T : V →ₗ[ℝ] V) (hT : ∀ x ∈ S, T x ∈ S)
    (hg : ∀ g ∈ Aut E, g w = w → (∀ y ∈ neg E w, (∀ s ∈ S, E.B s y = 0) → g y = y) →
      ∀ x ∈ S, T (g x) = g (T x)) : ∃ σ : ℝ, ∀ x ∈ S, T x = σ • x := by
  have := hE.finite
  -- the product of the reflections at two orthogonal vectors
  have key : ∀ x ∈ S, ∀ z ∈ S, E.B x x = 9 / 2 → E.B z z = 9 / 2 → E.B x z = 0 →
      (2 : ℝ) • T x = (4 / 9 * E.B x (T x)) • x + (4 / 9 * E.B z (T x)) • z := by
    intro x hx z hz hxx hzz hxz
    obtain ⟨g₁, h1, h1w, h1y⟩ := refl_second hw (hS hx) hxx
    obtain ⟨g₂, h2, h2w, h2y⟩ := refl_second hw (hS hz) hzz
    have hy : ∀ y ∈ neg E w, g₁ (g₂ y) = y - (4 / 9 * E.B x y) • x - (4 / 9 * E.B z y) • z := by
      intro y hy
      rw [h2y y hy, map_add, map_neg, map_smul, h1y y hy, h1y z (hS hz), hxz]
      module
    have h := hg (g₁ * g₂) (mul_mem h1 h2) (by change g₁ (g₂ w) = w; rw [h2w, h1w])
      (fun y hy' h0 => by
        change g₁ (g₂ y) = y
        rw [hy y hy', h0 x hx, h0 z hz]; module) x hx
    change T (g₁ (g₂ x)) = g₁ (g₂ (T x)) at h
    rw [hy x (hS hx), hy (T x) (hS (hT x hx)), hxx, E.symm z x, hxz] at h
    have h' : -(T x) = T x - (4 / 9 * E.B x (T x)) • x - (4 / 9 * E.B z (T x)) • z := by
      rw [← h, ← map_neg]
      congr 1
      module
    linear_combination (norm := module) -h'
  have hsm : ∀ x ∈ S, ∃ σ : ℝ, T x = σ • x := by
    intro x hx
    by_cases h0 : x = 0
    · exact ⟨0, by rw [h0, map_zero, smul_zero]⟩
    obtain ⟨t, ht0, ht⟩ := hE.exists_unit h0 (c := 9 / 2) (by norm_num)
    have hx' := S.smul_mem t hx
    obtain ⟨z, hz, hxz, -, hzz⟩ := hE.exists_orth h3 (t • x) (t • x)
    obtain ⟨z', hz', hxz', hzz', hz1⟩ := hE.exists_orth h3 (t • x) z
    have k1 := key _ hx' z hz ht hzz hxz
    obtain ⟨p, q, k2⟩ : ∃ p q : ℝ, (2 : ℝ) • T (t • x) = p • (t • x) + q • z' :=
      ⟨_, _, key _ hx' z' hz' ht hz1 hxz'⟩
    have h4 : E.B z (T (t • x)) = 0 := by
      have h5 : E.B z ((2 : ℝ) • T (t • x)) = 0 := by
        rw [k2, map_add, (E.B z).map_smul p, (E.B z).map_smul q, E.symm z (t • x), hxz, hzz',
          smul_zero, smul_zero, add_zero]
      rw [(E.B z).map_smul (2 : ℝ), smul_eq_mul] at h5
      linarith
    rw [h4, mul_zero, zero_smul, add_zero, map_smul] at k1
    refine ⟨2⁻¹ * (4 / 9 * E.B (t • x) (t • T x)), smul_right_injective V ht0.ne' ?_⟩
    change t • T x = t • _
    refine smul_right_injective V (two_ne_zero (α := ℝ)) ?_
    change (2 : ℝ) • t • T x = (2 : ℝ) • t • _
    rw [k1]
    module
  obtain ⟨σ, hσ⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := T.restrict hT) fun v => by
      obtain ⟨σ, h⟩ := hsm v v.2
      rw [LinearIndependent.pair_iff]
      intro h1
      have := (h1 σ (-1) (Subtype.ext (by
        change σ • (v : V) + (-1 : ℝ) • T v = 0
        rw [h]; module))).2
      norm_num at this
  exact ⟨σ, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hσ ⟨x, hx⟩)⟩

/-- For `dim V = 14` and `dim V = 26` every `Aut E`-invariant alternating bilinear map
`V × V → V` is 0: the module `Λ²V` does not contain `V`. -/
theorem IsCarrier.alternating_zero (hn : 8 < finrank ℝ V) (β : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hα : ∀ x, β x x = 0) (hβ : ∀ g ∈ Aut E, ∀ x y, β (g x) (g y) = g (β x y)) : β = 0 := by
  have := hE.finite
  have hs : ∀ x y, β x y = -β y x := fun x y => by
    have h := hα (x + y)
    simp only [map_add, LinearMap.add_apply, hα] at h
    linear_combination (norm := module) h
  -- `β(a, ·)` is a scalar on `V_{-1}(a)`
  have h1 : ∀ w, IsIdem E w → ∃ τ : ℝ, ∀ y ∈ neg E w, β w y = τ • y := by
    intro w hw
    have hd := hE.finrank_neg hw
    refine hE.scalar_of_comm hw le_rfl (by omega) (β w) (fun y hy => ?_) fun g hg hgw _ x _ => by
      conv_lhs => rw [← hgw]
      rw [hβ g hg]
    obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp (β w y)
    have r1 := hβ _ (refl_mem hw) w y
    rw [refl_apply, refl_apply, reflMap_self hw, reflMap_neg hw hy, refl_apply, hx, map_add,
      map_add, map_smul, reflMap_self hw, reflMap_half hw hu, reflMap_neg hw hv] at r1
    have hu0 : u = 0 := by
      have : (2 : ℝ) • u = 0 := by linear_combination (norm := module) r1
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    obtain ⟨z, hz, hyz, -, hzz⟩ := hE.exists_orth (S := neg E w) (by omega) y y
    obtain ⟨g, hg, hgw, hgy⟩ := refl_second hw hz hzz
    have r2 := hβ g hg w y
    rw [hgw, hgy y hy, E.symm z y, hyz, mul_zero, zero_smul, add_zero, map_neg] at r2
    have r3 : E.B w (β w y) = 0 := by
      have := Aut.form hg w (β w y)
      rw [hgw, ← r2, map_neg] at this
      linarith
    rw [hx, r3, hu0, zero_div, zero_smul, zero_add, zero_add]
    exact hv
  -- the scalar is 0
  have h2 : ∀ w, IsIdem E w → ∀ y ∈ neg E w, β w y = 0 := by
    intro w hw y hy
    obtain ⟨f, hf⟩ := hE.exists_frame hw
    obtain ⟨τ, hτ⟩ := h1 _ f.ha
    obtain ⟨τ', hτ'⟩ := h1 _ f.rot.rot.ha
    have m1 : f.b + (2⁻¹ : ℝ) • f.a ∈ neg E f.a := (frame_second f).1
    have m2 : f.a + (2⁻¹ : ℝ) • f.c ∈ neg E f.c := (frame_second f.rot.rot).1
    have e1 := hτ _ m1
    have e2 : β f.c (f.a + (2⁻¹ : ℝ) • f.c) = τ' • (f.a + (2⁻¹ : ℝ) • f.c) := hτ' _ m2
    rw [map_add, map_smul, hα, smul_zero, add_zero] at e1 e2
    have e3 : β f.c f.a = β f.a f.b := by
      rw [f.c_eq, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hα, hs f.b f.a]
      module
    have e4 := congrArg (E.B f.c) (e1.symm.trans (e3.symm.trans e2))
    have s1 : E.B f.c f.a = -3 := f.rot.rot.form_ab
    have s2 : E.B f.c f.b = -3 := by rw [E.symm]; exact f.rot.form_ab
    simp only [map_smul, map_add, smul_eq_mul, s1, s2, f.hc.form] at e4
    have h0 : τ = 0 := by linear_combination (-2 / 9 : ℝ) * e4
    rw [← hf] at hy ⊢
    rw [hτ y hy, h0, zero_smul]
  -- the scalar on the block of a frame is 0
  have h3 : ∀ f : Frame E, ∀ x ∈ f.U, β f.a x = 0 := by
    intro f
    have hd := hE.finrank_U f
    have hmem := hE.finrank_mem
    have hd3 : 3 ≤ finrank ℝ f.U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    have hc : ∀ x ∈ f.U, β f.a x + β f.b x = 0 := fun x hx => by
      have := h2 f.c f.hc x (f.U_le_neg hx)
      rw [f.c_eq, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply] at this
      linear_combination (norm := module) -this
    have hh : ∀ (w : V) (hw : IsIdem E w) (v : V), refl hw v = -v → v ∈ half E w := by
      intro w hw v hv
      have e : v = halfProj E w v := by
        rw [refl_apply, reflMap, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply] at hv
        refine smul_right_injective V (two_ne_zero (α := ℝ)) ?_
        change (2 : ℝ) • v = (2 : ℝ) • halfProj E w v
        linear_combination (norm := module) hv
      rw [e]
      exact hw.halfProj_isProj.map_mem v
    have k1 : ∀ x ∈ f.U, β f.a x ∈ f.U := fun x hx => by
      refine ⟨hh _ f.ha _ ?_, hh _ f.hb _ ?_⟩
      · rw [← hβ _ (refl_mem f.ha), refl_apply, refl_apply, reflMap_self f.ha,
          reflMap_half f.ha hx.1, map_neg]
      · have e : β f.a x = -β f.b x := by linear_combination (norm := module) hc x hx
        rw [e, map_neg, ← hβ _ (refl_mem f.hb), refl_apply, refl_apply, reflMap_self f.hb,
          reflMap_half f.hb hx.2, map_neg]
    have k2 : ∀ g ∈ Aut E, g f.c = f.c →
        (∀ y ∈ neg E f.c, (∀ s ∈ f.U, E.B s y = 0) → g y = y) →
          ∀ x ∈ f.U, β f.a (g x) = g (β f.a x) := fun g hg hgc hgy x hx => by
      have ha : f.a = (f.a + (2⁻¹ : ℝ) • f.c) - (2⁻¹ : ℝ) • f.c := by module
      have hgac : g (f.a + (2⁻¹ : ℝ) • f.c) = f.a + (2⁻¹ : ℝ) • f.c :=
        hgy _ (frame_second f.rot.rot).1 fun s hs' => by
          rw [map_add, map_smul, E.symm s f.a, E.symm s f.c, f.ha.form_half hs'.1,
            f.hc.form_neg (f.U_le_neg hs'), smul_zero, add_zero]
      have hga : g f.a = f.a := by
        rw [ha, map_sub, map_smul, hgc, hgac]
      conv_lhs => rw [← hga]
      rw [hβ g hg]
    obtain ⟨σ, hσ⟩ := hE.scalar_of_comm f.hc f.U_le_neg hd3 (β f.a) k1 k2
    -- the exchange of `a` and `b` changes the sign of the scalar
    obtain ⟨g, hg, ga, gb, -⟩ := hE.frame_transitive f f.swap
    have ga' : g f.a = f.b := ga
    have gb' : g f.b = f.a := gb
    intro x hx
    have hgx : g x ∈ f.U := by
      rw [f.mem_U]
      constructor
      · rw [← gb', ← Aut.map_mul hg, (f.mem_U.1 hx).2, map_smul]
      · rw [← ga', ← Aut.map_mul hg, (f.mem_U.1 hx).1, map_smul]
    have e1 := hβ g hg f.a x
    have e2 := hc _ hgx
    rw [ga', hσ x hx, map_smul] at e1
    rw [e1, hσ _ hgx] at e2
    have e3 : g ((2 * σ) • x) = 0 := by rw [map_smul]; linear_combination (norm := module) e2
    have e4 := (LinearEquiv.map_eq_zero_iff g).1 e3
    rw [hσ x hx]
    refine (smul_eq_zero.1 (?_ : (2 : ℝ) • σ • x = 0)).resolve_left two_ne_zero
    rw [smul_smul, e4]
  -- so `β(w, ·) = 0` for every idempotent vector `w`
  have h4 : ∀ w, IsIdem E w → β w = 0 := by
    intro w hw
    obtain ⟨f, hf⟩ := hE.exists_frame hw
    refine LinearMap.ext fun x => ?_
    obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
    rw [hx, map_add, map_add, map_smul, hα, smul_zero, zero_add, h2 w hw v hv, add_zero,
      LinearMap.zero_apply]
    rw [← hf, f.half_eq] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
    have e2 : β f.a u₂ = 0 := h3 f.rot.rot.swap u₂ (by rw [f.rot.rot.U_swap]; exact hu₂)
    rw [← hf, map_add, h3 f u₁ hu₁, e2, add_zero]
  have h5 : Submodule.span ℝ {w | IsIdem E w} ≤ LinearMap.ker β :=
    Submodule.span_le.2 fun w hw => h4 w hw
  rw [hE.span_idem] at h5
  exact LinearMap.ker_eq_top.1 (top_le_iff.1 h5)

/-- The finite part of Theorem 9.4: for `dim V = 14` and `dim V = 26` every `Aut E`-equivariant
bilinear map `V × V → V` is a multiple of the product `*`. So the restriction of an intertwining
operator of that theorem to the top components is a multiple of `*`. The theorem on intertwining
operators itself is not proved. -/
theorem IsCarrier.product_unique (hn : 8 < finrank ℝ V) (β : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hβ : ∀ g ∈ Aut E, ∀ x y, β (g x) (g y) = g (β x y)) : ∃ t : ℝ, β = t • E.mul := by
  have := hE.finite
  -- `β` is symmetric
  have h1 : ∀ x y, β x y = β y x := fun x y => by
    have h := hE.alternating_zero hn (β - β.flip) (fun x => sub_self _) fun g hg x y => by
      simp only [LinearMap.sub_apply, LinearMap.flip_apply, hβ g hg, map_sub]
    exact sub_eq_zero.1 (LinearMap.congr_fun (LinearMap.congr_fun h x) y)
  -- the trilinear form `B(β(x,y),z)` is symmetric
  let F : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := β.compr₂ E.B
  have hF : ∀ x y z, F x y z = E.B (β x y) z := fun _ _ _ => rfl
  have hFg : ∀ g ∈ Aut E, ∀ x y z, F (g x) (g y) (g z) = F x y z := fun g hg x y z => by
    rw [hF, hF, hβ g hg, Aut.form hg]
  let H : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.lflip.toLinearMap ∘ₗ F.flip
  have hH : ∀ x y z, H y z x = F x y z := fun _ _ _ => rfl
  let γ : V →ₗ[ℝ] V →ₗ[ℝ] V :=
    (H - H.flip).compr₂ (E.B.toDual hE.nondeg).symm.toLinearMap
  have hγ : ∀ x y z, E.B (γ y z) x = F x y z - F x z y := fun x y z =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hE.nondeg) _ x
  have h2 : γ = 0 := hE.alternating_zero hn γ (fun y => hE.eq_zero (by rw [hγ, sub_self]))
    fun g hg y z => sub_eq_zero.1 (hE.eq_zero (by
      have h : ∀ x, E.B (γ (g y) (g z) - g (γ y z)) x = 0 := fun x => by
        obtain ⟨x, rfl⟩ := g.surjective x
        rw [map_sub, LinearMap.sub_apply, hγ, hFg g hg, hFg g hg, Aut.form hg, hγ, sub_self]
      exact h _))
  have h3 : ∀ x y z, F x y z = F x z y := fun x y z => by
    have h := hγ x y z
    rw [h2, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at h
    exact (sub_eq_zero.1 h.symm)
  obtain ⟨t, ht⟩ := hE.inv_trilinear F (fun x y z => by rw [hF, hF, h1]) h3 hFg
  refine ⟨t, LinearMap.ext fun x => LinearMap.ext fun y => sub_eq_zero.1 (hE.eq_zero ?_)⟩
  have h : ∀ z, E.B (β x y - (t • E.mul) x y) z = 0 := fun z => by
    have h4 : F x y z = t * E.c x y z := by rw [ht]; rfl
    rw [map_sub, LinearMap.sub_apply, ← hF, h4, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact sub_self _
  exact h _

end Real

section Scalars

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)
  {K : Type*} [Field K] [Algebra ℝ K]

/-- The map `K ⊗ V → V` given by a linear map `K → ℝ`. -/
def scal (φ : K →ₗ[ℝ] ℝ) : K ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap ∘ₗ LinearMap.rTensor V φ

lemma scal_tmul (φ : K →ₗ[ℝ] ℝ) (a : K) (x : V) : scal φ (a ⊗ₜ[ℝ] x) = φ a • x := by
  simp [scal]

lemma scal_ext (φ : K →ₗ[ℝ] ℝ) (g : V ≃ₗ[ℝ] V) (z : K ⊗[ℝ] V) :
    scal φ (ext K g z) = g (scal φ z) := by
  have h : scal φ ∘ₗ (ext K g).toLinearMap.restrictScalars ℝ = g.toLinearMap ∘ₗ scal φ := by
    refine TensorProduct.ext' fun a x => ?_
    change scal φ (LinearMap.baseChange K g.toLinearMap (a ⊗ₜ[ℝ] x)) = g (scal φ (a ⊗ₜ[ℝ] x))
    rw [LinearMap.baseChange_tmul, scal_tmul, scal_tmul, map_smul]
    rfl
  exact LinearMap.congr_fun h z

lemma scal_separates {z : K ⊗[ℝ] V} (h : ∀ φ : K →ₗ[ℝ] ℝ, scal φ z = 0) : z = 0 := by
  let b := Basis.ofVectorSpace ℝ V
  have hr : ∀ (φ : K →ₗ[ℝ] ℝ) (z : K ⊗[ℝ] V) i,
      b.repr (scal φ z) i = φ ((b.baseChange K).repr z i) := by
    intro φ z i
    induction z using TensorProduct.inductionOn with
    | tmul a x => rw [scal_tmul, Basis.baseChange_repr_tmul]; simp [mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  refine (b.baseChange K).repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
  have := hr φ z i
  rw [h φ, map_zero] at this
  exact this.symm

include hE in
/-- For `dim V = 14` and `dim V = 26` every `Aut E`-invariant alternating bilinear map on `K ⊗ V`
with values in `K ⊗ V` is 0. -/
theorem alternating_zero_ext (hn : 8 < finrank ℝ V)
    (β : K ⊗[ℝ] V →ₗ[K] K ⊗[ℝ] V →ₗ[K] K ⊗[ℝ] V) (hα : ∀ x, β x x = 0)
    (hβ : ∀ g ∈ Aut E, ∀ x y, β (ext K g x) (ext K g y) = ext K g (β x y)) : β = 0 := by
  refine tens_ext fun x => tens_ext fun y => scal_separates fun φ => ?_
  have h := hE.alternating_zero hn (LinearMap.mk₂ ℝ
    (fun x y => scal φ (β (incl K x) (incl K y)))
    (fun _ _ _ => by simp) (fun a x y => by simp [LinearMap.map_smul_of_tower])
    (fun _ _ _ => by simp) (fun a x y => by simp [LinearMap.map_smul_of_tower]))
    (fun x => by rw [LinearMap.mk₂_apply, hα, map_zero]) fun g hg x y => by
      simp only [LinearMap.mk₂_apply]
      rw [← ext_incl, ← ext_incl, hβ g hg, scal_ext]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Weight-one currents: modes `x_n`, `n ∈ ℤ`, for `x` in a vector space `W`, on a space with a
vacuum, with the commutator formula of a vertex algebra of CFT type,
`[x_m, y_n] = β(x,y)_{m+n} + m F(x,y) δ_{m+n,0}`. The map `x ↦ x_{-1}|0⟩` is injective, since `W` is
the weight-one space. The skew-symmetry of the pole terms is not assumed. -/
structure Currents (K W M : Type*) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup M]
    [Module K M] where
  /-- the modes -/
  mode : ℤ → W →ₗ[K] Module.End K M
  /-- the vacuum -/
  vac : M
  /-- the first-order pole -/
  bracket : W →ₗ[K] W →ₗ[K] W
  /-- the second-order pole -/
  form : W →ₗ[K] W →ₗ[K] K
  vac_ne : vac ≠ 0
  inj : ∀ x, mode (-1) x vac = 0 → x = 0
  comm : ∀ m n x y, mode m x * mode n y - mode n y * mode m x =
    mode (m + n) (bracket x y) + (if m + n = 0 then (m : K) * form x y else 0) • 1

namespace Currents

variable {W M : Type*} [AddCommGroup W] [Module K W] [AddCommGroup M] [Module K M]

omit [Algebra ℝ K] in
/-- The first-order pole is antisymmetric. In a vertex algebra this is the skew-symmetry
`a_(0)b = -b_(0)a + L_{-1}(b_(1)a)` with `L_{-1}|0⟩ = 0`. -/
lemma bracket_swap (C : Currents K W M) (x y : W) : C.bracket x y = -C.bracket y x := by
  have h1 := C.comm 0 (-1) x y
  have h2 := C.comm (-1) 0 y x
  simp only [zero_add, add_zero, neg_eq_zero, one_ne_zero, ite_false, zero_smul] at h1 h2
  have h3 : C.mode (-1) (C.bracket x y + C.bracket y x) = 0 := by
    rw [map_add, ← h1, ← h2]; abel
  have h4 := C.inj _ (LinearMap.congr_fun h3 C.vac)
  exact eq_neg_of_add_eq_zero_left h4

end Currents

variable [CharZero K]

include hE in
/-- **Proposition 9.2**, from the commutator formula of weight-one currents. Let the weight-one
space be `K ⊗ V` with `dim V = 26` (or 14) and let `Aut E` preserve the two pole terms. Then the
first-order pole vanishes, and the second-order pole is `t B`; so
`[x_m, y_n] = m t B(x,y) δ_{m+n,0}`. If the second-order pole is not 0 it is nondegenerate and the
currents `x_n` with the form `t B` are a Heisenberg algebra of rank `dim V`. -/
theorem carrier_abelian (hn : 8 < finrank ℝ V) {M : Type*} [AddCommGroup M] [Module K M]
    (C : Currents K (K ⊗[ℝ] V) M)
    (h0 : ∀ g ∈ Aut E, ∀ x y, C.bracket (ext K g x) (ext K g y) = ext K g (C.bracket x y))
    (h1 : ∀ g ∈ Aut E, ∀ x y, C.form (ext K g x) (ext K g y) = C.form x y) :
    C.bracket = 0 ∧ (∀ m x y, C.mode m x * C.mode 0 y = C.mode 0 y * C.mode m x) ∧
      ∃ t : K, C.form = t • (E.baseChange K).B ∧
        (∀ m n x y, C.mode m x * C.mode n y - C.mode n y * C.mode m x =
          (if m + n = 0 then (m : K) * (t * (E.baseChange K).B x y) else 0) • 1) ∧
        (C.form ≠ 0 → t ≠ 0 ∧ C.form.Nondegenerate ∧ finrank K (K ⊗[ℝ] V) = finrank ℝ V) := by
  have hb : C.bracket = 0 := alternating_zero_ext hE hn _ (fun x => by
    have h := C.bracket_swap x x
    have h2 : (2 : K) • C.bracket x x = 0 := by linear_combination (norm := module) h
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero) h0
  obtain ⟨t, ht⟩ := inv_bilinear_ext hE C.form h1
  have hc : ∀ m n x y, C.mode m x * C.mode n y - C.mode n y * C.mode m x =
      (if m + n = 0 then (m : K) * (t * (E.baseChange K).B x y) else 0) • 1 := fun m n x y => by
    rw [C.comm, hb, ht]
    simp only [LinearMap.zero_apply, map_zero, zero_add, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨hb, fun m x y => ?_, t, ht, hc, fun hF => ?_⟩
  · have h := hc m 0 x y
    by_cases hm : m = 0
    · subst hm
      rw [Int.cast_zero, zero_mul, ite_self, zero_smul] at h
      exact sub_eq_zero.1 h
    · rw [add_zero, ite_eq_right hm, zero_smul] at h
      exact sub_eq_zero.1 h
  · have ht0 : t ≠ 0 := by rintro rfl; exact hF (by rw [ht, zero_smul])
    refine ⟨ht0, ?_, Module.finrank_baseChange⟩
    have := hE.finite
    have hnd := baseChange_nondegenerate (K := K) hE.nondeg
    rw [ht]
    constructor
    · intro x hx
      exact hnd.1 x fun y => (mul_eq_zero.1 (hx y)).resolve_left ht0
    · intro y hy
      exact hnd.2 y fun x => (mul_eq_zero.1 (hy x)).resolve_left ht0

end Scalars

end

end Albert27
