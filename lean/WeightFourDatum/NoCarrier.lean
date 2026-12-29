/-
"The Weight-Four Datum", Remark 7.1 and Lemma 4.1: with the fields `X` and `A` alone the mode
identity forces `L_{-1} A_D = 0`. The paper cites this from Theorem 4.2 of the companion paper "The
Albert-Griess Carrier"; here it is proved over the real numbers.

Theorem (`transl_A_eq_zero`). In a vertex algebra `U` let `X : V → U`, `A : 𝔣₄ → U` be linear and
`w ∈ U`, with `X_a(0) X_b = ½ L_{-1}(X_{a*b} + m ⟨a, b⟩ w) + A_{D_{a,b}}` for all `a, b`. Then
`L_{-1} A_D = 0` for all `D`. So `(A_D)_(0) = 0`, and the datum of the paper is zero (`datum_zero`).

The proof is that of the companion paper. For a trilinear map `f` on `V` with values in a module put
`f̂(D) = ∑ f(D(vⱼ * v_k), vⱼ, v_k)`, with an orthonormal basis of `V` (`trip`). If `f` is
equivariant, so is `f̂`, and by the Casimir operator it is zero for a module with no part `𝔣₄`, such
as `V` and `𝔣₄ ⊗ V`. For `f(a, b, c) = D_{a, b*c} - D_{b, a*c}` it is an isomorphism `𝔣₄ → 𝔣₄`. The
commutator formula expresses `L_{-1} A_{f(a,b,c)}` for this `f` by equivariant maps with values in
`V` and `𝔣₄ ⊗ V`. The sum `f̂` replaces the right inverse in the companion paper, which comes from
complete reducibility.

If moreover `w` is a vector for which the `X_a` are primary of weight 2 and the `A_D` have weight 3,
such as the conformal vector, then `A = 0` and `X = 0` (`no_carrier`). For `X` this uses the same
commutator: with `A = 0` it says that `L_{-1}² X` is zero on the vectors
`D_{a,b} c - (⅓ - 2 m)(⟨b, c⟩ a - ⟨a, c⟩ b)`, and these span `V`.
-/
import WeightFourDatum.Trilinear
import WeightFourDatum.VertexFormulas
import WeightFourDatum.TwoFields

namespace WeightFourDatum

noncomputable section

open Albert VertexAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The theorem -/

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]

/-- Remark 7.1, over `ℝ`: with the fields `X` and `A` alone the mode identity forces
`L_{-1} A_D = 0` for all `D`. The number `m` and the vector `w` are arbitrary, and no action of `F₄`
on `U` is assumed. This is Theorem 4.2 of "The Albert-Griess Carrier" for real vertex algebras. -/
theorem transl_A_eq_zero (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (w : U) (m : ℝ)
    (h0 : ∀ a b : V, prod 0 (X a) (X b) = (2⁻¹ : ℝ) • transl (X (starV a b) +
      (m * inner ℝ a b : ℝ) • w) + A (dd (a : Albert) b)) (D : f4) : transl (A D) = 0 := by
  -- the four maps of the proof
  let Φ₁ : T →ₗ[ℝ] U := TensorProduct.lift ((prod 0 ∘ₗ A).compl₂ X)
  let Φ₂ : T →ₗ[ℝ] U := TensorProduct.lift ((prod 0 ∘ₗ X).compl₂ A).flip
  let Φ₃ : V →ₗ[ℝ] U := (transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X
  let Φ₄ : V →ₗ[ℝ] U := (transl : U →ₗ[ℝ] U) ∘ₗ (prod 0).flip w ∘ₗ X
  let mk : f4 →ₗ[ℝ] V →ₗ[ℝ] T := TensorProduct.mk ℝ f4 V
  let f₁ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] T := ddV.compr₂ mk
  let f₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] T := cmp mk.flip ddV
  let f₃ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V := cmp starV starV
  let f₄ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V := cmp (LinearMap.lsmul ℝ V).flip (innerₗ V)
  have hskew : ∀ (Z : f4) (a b : V), (inner ℝ (act Z a) b : ℝ) = -inner ℝ a (act Z b) :=
    fun Z a b => ev_skew Z a b
  have e₁ : trip f₁ = 0 := trip_T fun Z a b c => by
    change lieT Z (ddV a b ⊗ₜ[ℝ] c) = ddV (act Z a) b ⊗ₜ[ℝ] c + ddV a (act Z b) ⊗ₜ[ℝ] c +
      ddV a b ⊗ₜ[ℝ] act Z c
    rw [lieT_tmul, lie_ddV, TensorProduct.add_tmul]
  have e₂ : trip f₂ = 0 := trip_T fun Z a b c => by
    change lieT Z (ddV b c ⊗ₜ[ℝ] a) = ddV b c ⊗ₜ[ℝ] act Z a + ddV (act Z b) c ⊗ₜ[ℝ] a +
      ddV b (act Z c) ⊗ₜ[ℝ] a
    rw [lieT_tmul, lie_ddV, TensorProduct.add_tmul]; abel
  have e₂' : trip f₂.flip = 0 := trip_T fun Z a b c => by
    change lieT Z (ddV a c ⊗ₜ[ℝ] b) = ddV (act Z a) c ⊗ₜ[ℝ] b + ddV a c ⊗ₜ[ℝ] act Z b +
      ddV a (act Z c) ⊗ₜ[ℝ] b
    rw [lieT_tmul, lie_ddV, TensorProduct.add_tmul]; abel
  have e₃ : trip f₃ = 0 := trip_V fun Z a b c => by
    change act Z (starV a (starV b c) : V) = starV (act Z a) (starV b c) +
      starV a (starV (act Z b) c) + starV a (starV b (act Z c))
    rw [act_starV, act_starV, map_add]; abel
  have e₃' : trip f₃.flip = 0 := trip_V fun Z a b c => by
    change act Z (starV b (starV a c) : V) = starV b (starV (act Z a) c) +
      starV (act Z b) (starV a c) + starV b (starV a (act Z c))
    rw [act_starV, act_starV, map_add]; abel
  have e₄ : trip f₄ = 0 := trip_V fun Z a b c => by
    change actV Z ((inner ℝ b c : ℝ) • a) = (inner ℝ b c : ℝ) • act Z a +
      (inner ℝ (act Z b) c : ℝ) • a + (inner ℝ b (act Z c) : ℝ) • a
    rw [map_smul, hskew, actV_apply]; module
  have e₄' : trip f₄.flip = 0 := trip_V fun Z a b c => by
    change actV Z ((inner ℝ a c : ℝ) • b) = (inner ℝ (act Z a) c : ℝ) • b +
      (inner ℝ a c : ℝ) • act Z b + (inner ℝ a (act Z c) : ℝ) • b
    rw [map_smul, hskew, actV_apply]; module
  -- the identity for one triple
  have key : ∀ a b c : V, (2⁻¹ : ℝ) • transl (A (jac a b c)) = Φ₁ (f₁ a b c) -
      (Φ₂ (f₂ a b c) - Φ₂ (f₂.flip a b c)) - (4⁻¹ : ℝ) • (Φ₃ (f₃ a b c) - Φ₃ (f₃.flip a b c)) -
      (2⁻¹ * m : ℝ) • (Φ₄ (f₄ a b c) - Φ₄ (f₄.flip a b c)) := fun a b c => by
    have h1 := VertexAlgebra.prod_zero (0 : ℤ) (X a) (X b) (X c)
    have h2 : prod 0 (prod 0 (X a) (X b)) (X c) = Φ₁ (f₁ a b c) := by
      rw [h0 a b, ← map_smul, map_add, LinearMap.add_apply, transl_prod_zero, zero_add]; rfl
    have h3 : ∀ a b : V, prod 0 (X a) (prod 0 (X b) (X c)) = (4⁻¹ : ℝ) • Φ₃ (f₃ a b c) +
        (4⁻¹ * (m * inner ℝ a (starV b c)) : ℝ) • transl (transl w) +
        (2⁻¹ : ℝ) • transl (A (ddV a (starV b c))) + (2⁻¹ * m : ℝ) • Φ₄ (f₄ a b c) +
        Φ₂ (f₂ a b c) := fun a b => by
      have h4 : Φ₄ (f₄ a b c) = (inner ℝ b c : ℝ) • transl (prod 0 (X a) w) := by
        change transl (prod 0 (X ((inner ℝ b c : ℝ) • a)) w) = _
        rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]
      have h5 : Φ₂ (f₂ a b c) = prod 0 (X a) (A (dd (b : Albert) c)) := rfl
      have h6 : Φ₃ (f₃ a b c) = transl (transl (X (starV a (starV b c)))) := rfl
      rw [h4, h5, h6, h0 b c, map_add, map_smul, prod_zero_transl, map_add, map_smul, h0 a,
        ← ddV_apply a (starV b c)]
      simp only [map_add, map_smul]
      module
    have h4 : (inner ℝ a (starV b c) : ℝ) = inner ℝ b (starV a c) := by
      rw [← starV_symm, starV_comm, starV_symm]
    have h5 : ∀ (N : Type) [AddCommGroup N] [Module ℝ N] (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] N),
        f.flip a b c = f b a c := fun _ _ _ _ => rfl
    rw [h2, h3 a b, h3 b a, h4] at h1
    rw [h5, h5, h5, jac_apply, map_sub, map_sub]
    linear_combination (norm := module) h1
  have hsum : ∀ {N : Type} [AddCommGroup N] [Module ℝ N] (Φ : N →ₗ[ℝ] U)
      (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] N) (Y : f4), Φ (trip f Y) = ∑ j, ∑ k,
        Φ (f (act Y (starV (stdOrthonormalBasis ℝ V j) (stdOrthonormalBasis ℝ V k) : V))
          (stdOrthonormalBasis ℝ V j) (stdOrthonormalBasis ℝ V k)) := fun Φ f Y => by
    rw [trip_apply]; simp only [map_sum]
  obtain ⟨Y, rfl⟩ := trip_jac_surjective D
  have h1 : (2⁻¹ : ℝ) • transl (A (trip jac Y)) = 0 := by
    have h2 := hsum ((transl : U →ₗ[ℝ] U) ∘ₗ A) jac Y
    rw [LinearMap.comp_apply] at h2
    rw [h2]
    simp only [Finset.smul_sum, LinearMap.comp_apply, key, Finset.sum_sub_distrib]
    simp only [← Finset.smul_sum, Finset.sum_sub_distrib, ← hsum, e₁, e₂, e₂', e₃, e₃', e₄, e₄',
      LinearMap.zero_apply, map_zero, smul_zero, sub_zero]
  exact (smul_eq_zero.1 h1).resolve_left (by norm_num)

/-- Remark 7.1: with the fields `X` and `A` alone `(A_D)_(0) = -(L_{-1} A_D)_(1) = 0`. So the
weight-four datum `(A_{D_{a,b}})_(0) X_c` is zero outright. -/
theorem datum_zero (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (w : U) (m : ℝ)
    (h0 : ∀ a b : V, prod 0 (X a) (X b) = (2⁻¹ : ℝ) • transl (X (starV a b) +
      (m * inner ℝ a b : ℝ) • w) + A (dd (a : Albert) b)) (D : f4) (u : U) :
    prod 0 (A D) u = 0 := by
  have h := transl_prod 1 (A D) u
  rw [transl_A_eq_zero X A w m h0, map_zero, LinearMap.zero_apply, one_smul, sub_self] at h
  exact neg_eq_zero.1 h.symm

/-- A linear map on `V` that is zero on all `D_{a,b} d` is zero. -/
lemma eq_zero_of_dd_zero {M : Type*} [AddCommGroup M] [Module ℝ M] {Y : V →ₗ[ℝ] M}
    (h : ∀ a b d : V, Y (act (dd (a : Albert) b) d) = 0) : Y = 0 := by
  refine LinearMap.ext fun d => ?_
  let t := stdOrthonormalBasis ℝ f4
  have h5 := congrArg Y (sum_act_act' t d)
  have h6 : ∀ (x : V) (Z : f4), Y (act Z x) = 0 := fun x Z => by
    have hZ : Z ∈ Submodule.span ℝ (Set.range fun p : Albert × Albert => dd p.1 p.2) := by
      rw [span_dd]; trivial
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨p, rfl⟩ := hZ
      have h2 := h (traceless p.1) (traceless p.2) x
      rw [dd_traceless_left, dd_traceless_right] at h2
      exact h2
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero]
    | add Z Z' _ _ h1 h2 => rw [map_add, LinearMap.add_apply, map_add, h1, h2, add_zero]
    | smul r Z _ h1 => rw [map_smul, LinearMap.smul_apply, map_smul, h1, smul_zero]
  rw [map_sum, Finset.sum_eq_zero fun c _ => h6 _ _, map_smul] at h5
  exact (smul_eq_zero.1 h5.symm).resolve_left (by norm_num)

/-- A linear map `Y` on `V` with `Y(D_{a,b} c) = k (⟨b, c⟩ Y(a) - ⟨a, c⟩ Y(b))` for all `a, b, c` is
zero. -/
lemma eq_zero_of_dd {M : Type*} [AddCommGroup M] [Module ℝ M] {Y : V →ₗ[ℝ] M} {k : ℝ}
    (h : ∀ a b c : V, Y (act (dd (a : Albert) b) c) =
      k • ((inner ℝ b c : ℝ) • Y a - (inner ℝ a c : ℝ) • Y b)) : Y = 0 := by
  let v := stdOrthonormalBasis ℝ V
  let t := stdOrthonormalBasis ℝ f4
  -- the contraction of `b` and `c`
  have h1 : ∀ a, (6 - 25 * k) • Y a = 0 := fun a => by
    have h2 : ∀ i, Y (act (dd (a : Albert) (v i)) (v i)) = Y (starV a (starV (v i) (v i))) -
        Y (starV (v i) (starV (v i) a)) + (3⁻¹ : ℝ) • (Y a - Y ((inner ℝ (v i) a : ℝ) • v i)) :=
      fun i => by
        rw [act_dd_starV, starV_comm a (v i), real_inner_comm (v i) a, real_inner_self_eq_norm_sq,
          v.norm_eq_one, one_pow, one_smul, map_add, map_sub, map_smul, map_sub]
    have h3 : ∀ i, k • ((inner ℝ (v i) (v i) : ℝ) • Y a - (inner ℝ a (v i) : ℝ) • Y (v i)) =
        k • (Y a - Y ((inner ℝ (v i) a : ℝ) • v i)) := fun i => by
      rw [real_inner_comm (v i) a, real_inner_self_eq_norm_sq, v.norm_eq_one, one_pow, one_smul,
        map_smul]
    have h4 : ∑ i, (Y a - Y ((inner ℝ (v i) a : ℝ) • v i)) = (25 : ℝ) • Y a := by
      have h5 : ∑ i, Y ((inner ℝ (v i) a : ℝ) • v i) = Y a := by rw [← map_sum, v.sum_repr' a]
      rw [Finset.sum_sub_distrib, h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        finrank_V, ← Nat.cast_smul_eq_nsmul ℝ]
      push_cast
      module
    have h5 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
      (h2 i).symm.trans ((h a (v i) (v i)).trans (h3 i))
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← map_sum, ← map_sum,
      ← Finset.smul_sum, ← Finset.smul_sum, h4, sum_starV, sum_starV_starV, map_zero, map_zero,
      map_smul] at h5
    linear_combination (norm := module) h5
  -- the sum over `T_C a`, `T_C b`
  have h2 : ∀ a b d : V, (3 - 2 * k) • Y (act (dd (a : Albert) b) d) = 0 := fun a b d => by
    have h3 : ∑ c, Y (act (dd (act (t c) a : Albert) (act (t c) b : V)) d) =
        (3 : ℝ) • Y (act (dd (a : Albert) b) d) := by
      have h4 := congrArg (fun Z => Y (act Z (d : Albert))) (sum_dd_ev_ev t (a : Albert) b)
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] at h4
      refine (Finset.sum_congr rfl fun c _ => ?_).trans h4
      rw [coe_act, coe_act]
    have h4 : ∀ a b : V, ∑ c, (inner ℝ (act (t c) b) d : ℝ) • Y (act (t c) a) =
        (-2 : ℝ) • Y (act (dd (b : Albert) d) a) := fun a b => by
      rw [← map_smul, ← sum_inner_smul_act t d b a, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, real_inner_comm]
    rw [Finset.sum_congr rfl fun c _ => h (act (t c) a) (act (t c) b) d, ← Finset.smul_sum,
      Finset.sum_sub_distrib, h4, h4, h b d a, h a d b, real_inner_comm a b] at h3
    have h5 := h a b d
    rw [real_inner_comm d b, real_inner_comm d a] at h5
    linear_combination (norm := module) -h3 - (2 * k) • h5
  by_cases hk : 6 - 25 * k = 0
  · exact eq_zero_of_dd_zero fun a b d =>
      (smul_eq_zero.1 (h2 a b d)).resolve_left (by intro h4; linarith)
  · exact LinearMap.ext fun a => (smul_eq_zero.1 (h1 a)).resolve_left hk

/-- There is no carrier with the fields `X` and `A` alone. Let the relation for `X_a(0) X_b` hold
with some `m` and a vector `w` for which the `X_a` are primary of weight 2 and the `A_D` have weight
3; in the paper `w` is the conformal vector. Then `X = 0` and `A = 0`. -/
theorem no_carrier (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (w : U) (m : ℝ)
    (h0 : ∀ a b : V, prod 0 (X a) (X b) = (2⁻¹ : ℝ) • transl (X (starV a b) +
      (m * inner ℝ a b : ℝ) • w) + A (dd (a : Albert) b))
    (hw0 : ∀ a, prod 0 w (X a) = transl (X a)) (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hw2 : ∀ (n : ℤ) (a : V), 2 ≤ n → prod n w (X a) = 0)
    (hA : ∀ D, prod 1 w (A D) = (3 : ℝ) • A D) : X = 0 ∧ A = 0 := by
  have hA0 : A = 0 := LinearMap.ext fun D =>
    eq_zero_of_transl_eq_zero (by norm_num) (hA D) (transl_A_eq_zero X A w m h0 D)
  subst hA0
  simp only [LinearMap.zero_apply, add_zero] at h0
  refine ⟨?_, rfl⟩
  -- `X_a(0) w = L_{-1} X_a`
  have h1 : ∀ a, prod 0 (X a) w = transl (X a) := fun a => by
    have h2 := skew 0 w (X a) (N := 2) fun k hk => hw2 k a (by simpa using hk)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Int.negOnePow_zero, Units.val_one,
      one_smul, Nat.cast_zero, Nat.cast_one, zero_add, hw0, hw1, pow_zero, pow_one,
      Nat.factorial, Module.End.one_apply, map_smul] at h2
    rw [h2]
    push_cast
    module
  -- `L_{-1}² X = 0`
  have h2 : (transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X = 0 := by
    refine eq_zero_of_dd (k := 3⁻¹ - 2 * m) fun a b c => ?_
    have h3 : ∀ a b : V, prod 0 (X a) (prod 0 (X b) (X c)) =
        (4⁻¹ : ℝ) • transl (transl (X (starV a (starV b c)))) +
        (4⁻¹ * (m * inner ℝ a (starV b c)) : ℝ) • transl (transl w) +
        (2⁻¹ * (m * inner ℝ b c) : ℝ) • transl (transl (X a)) := fun a b => by
      rw [h0 b c, map_smul, prod_zero_transl, map_add, map_smul, h0 a, h1]
      simp only [map_add, map_smul]
      module
    have h4 : (inner ℝ a (starV b c) : ℝ) = inner ℝ b (starV a c) := by
      rw [← starV_symm, starV_comm, starV_symm]
    have h5 := VertexAlgebra.prod_zero (0 : ℤ) (X a) (X b) (X c)
    rw [h0 a b, ← map_smul, transl_prod_zero, h3 a b, h3 b a, h4] at h5
    rw [act_dd_starV]
    simp only [LinearMap.comp_apply, map_add, map_sub, map_smul]
    linear_combination (norm := module) (4 : ℝ) • h5
  -- the weights
  refine LinearMap.ext fun a => eq_zero_of_transl_eq_zero two_ne_zero (hw1 a) ?_
  refine eq_zero_of_transl_eq_zero (w := w) (r := 3) (by norm_num) ?_ (LinearMap.congr_fun h2 a)
  have h3 := transl_prod_right 1 w (X a)
  rw [transl_prod, one_smul, sub_self, hw0, hw1, map_smul] at h3
  linear_combination (norm := module) -h3

end

end WeightFourDatum
