/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 4.13, second part: the derivations that vanish on the three idempotents of a Jordan frame
form a Lie algebra isomorphic to `𝔰𝔬(8)`, by the restriction to the Peirce space `J₁₂`.

The proof is that of `FaceLadder.lean` with `J₁₂` in place of `W`; the traceless part of `J₀(e₃)` is
`ℝ (e₁ - e₂) ⊕ J₁₂`.
-/
import AlbertPairChannels.FaceLadder
import AlbertPairChannels.FrameBundle

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J LieAlgebra.Orthogonal
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {x u v w : J}

/-! ### The stabilizer of a frame -/

/-- The Peirce space `J₁₂` of a frame. -/
noncomputable def J12 (e : Fin 3 → J) : Submodule ℝ J := Jh (e 0) ⊓ Jh (e 1)

variable {e : Fin 3 → J}

lemma J12_le (he : IsFrame e) : J12 e ≤ W0 (e 2) := by
  intro u hu
  have h0 := mem_Jh.1 hu.1
  have h1 := mem_Jh.1 hu.2
  have hs := he.sum
  rw [Fin.sum_univ_three] at hs
  have h2 : e 2 * u = 0 := by
    rw [← eq_sub_iff_add_eq'] at hs
    rw [hs, sub_mul, one_mul, add_mul, h0, h1]
    module
  have h3 : ⟪e 0 * u, e 1⟫ = 0 := by
    rw [inner_mul_left, he.orth 0 1 (by decide), inner_zero_right]
  have h4 : tr (e 1 * u) = tr u / 2 := by rw [h1, map_smul, smul_eq_mul]; ring
  rw [h0, inner_smul_left, inner_eq, mul_comm u, h4, RCLike.conj_to_real] at h3
  exact mem_W0.2 ⟨h2, by linarith⟩

lemma J12_map (g : F4) : g x ∈ J12 (fun i => g (e i)) ↔ x ∈ J12 e := by
  rw [J12, J12, Submodule.mem_inf, Submodule.mem_inf, mem_Jh_map, mem_Jh_map]

lemma blk_mem_J12 (o : Oct) : blk 0 0 o ∈ J12 E := by
  refine ⟨mem_Jh.2 (J.ext (fun k => ?_) fun k => ?_), mem_Jh.2 (J.ext (fun k => ?_) fun k => ?_)⟩
  · rw [dg_E_mul, J.dg_smul]; fin_cases k <;> simp [blk]
  · rw [en_E_mul, J.en_smul]; fin_cases k <;> simp [blk]
  · rw [dg_E_mul, J.dg_smul]; fin_cases k <;> simp [blk]
  · rw [en_E_mul, J.en_smul]; fin_cases k <;> simp [blk]

/-- `W = ℝ (e₁ - e₂) ⊕ J₁₂`. -/
lemma W0_split (he : IsFrame e) (hw : w ∈ W0 (e 2)) :
    ∃ (a : ℝ) (u : J), u ∈ J12 e ∧ w = a • (e 0 - e 1) + u := by
  obtain ⟨g, hg⟩ := frame_conj he
  rw [← mem_W0_map g, hg] at hw
  obtain ⟨a, b, o, h⟩ := exists_blk hw.1
  have h4 := (mem_W0.1 hw).2
  rw [h, tr_blk] at h4
  obtain rfl : b = -a := by linarith
  refine ⟨a, w - a • (e 0 - e 1), ?_, by abel⟩
  have hE : (fun i => g (e i)) = E := funext hg
  rw [← J12_map g, hE, F4.map_sub, F4.map_smul, F4.map_sub, hg, hg, h]
  convert blk_mem_J12 o using 1
  refine J.ext (fun k => ?_) fun k => ?_
  · simp only [J.dg_sub, J.dg_smul, dg_E]; fin_cases k <;> simp [blk]
  · simp only [J.en_sub, J.en_smul, en_E]; fin_cases k <;> simp [blk]

lemma finrank_J12 (he : IsFrame e) : Module.finrank ℝ (J12 e) = 8 := by
  obtain ⟨g, hg⟩ := frame_conj he
  have hE : (fun i => g (e i)) = E := funext hg
  rw [finrank_transport g (A := J12 e) (B := J12 E) fun x => by rw [← hE, J12_map]]
  let f : Oct ≃ₗ[ℝ] J12 E :=
    { toFun := fun o => ⟨blk 0 0 o, blk_mem_J12 o⟩
      map_add' := fun m m' => Subtype.ext <| J.ext
        (fun k => by fin_cases k <;> simp [blk]) fun k => by fin_cases k <;> simp [blk]
      map_smul' := fun r m => Subtype.ext <| J.ext
        (fun k => by fin_cases k <;> simp [blk]) fun k => by fin_cases k <;> simp [blk]
      invFun := fun x => x.1.en 2
      left_inv := fun m => by simp [blk]
      right_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
        obtain ⟨a, b, o, rfl⟩ := exists_blk (J12_le isFrame_E hx).1
        have h0 := (congrArg (fun x => x.dg 0) (mem_Jh.1 hx.1))
        have h1 := (congrArg (fun x => x.dg 1) (mem_Jh.1 hx.2))
        rw [dg_E_mul, J.dg_smul] at h0 h1
        simp only [blk, dg_mk, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        obtain rfl : a = 0 := by linarith
        obtain rfl : b = 0 := by linarith
        simp [blk] }
  rw [← f.finrank_eq, finrank_Oct]

lemma derFr_le {D : DerJ} (hD : D ∈ derFr e) :
    D ∈ derStab (e 2) ∧ ∀ x ∈ J12 e, D.1 x ∈ J12 e :=
  have h : ∀ i, D ∈ derStab (e i) := fun i => hD i
  ⟨h 2, fun x hx => ⟨(derStab_mem (h 0)).2.2 x hx.1, (derStab_mem (h 1)).2.2 x hx.2⟩⟩

lemma brD_mem_derFr (he : IsFrame e) (hu : u ∈ J12 e) (hv : v ∈ J12 e) : brD u v ∈ derFr e := by
  intro i
  change br u v (e i) = 0
  have h : ∀ i, (e i * u = (1 / 2 : ℝ) • u) → (e i * v = (1 / 2 : ℝ) • v) → br u v (e i) = 0 :=
    fun i h1 h2 => by
      rw [br_apply, mul_comm v, h2, mul_comm u (e i), h1, mul_smul_comm, mul_smul_comm, mul_comm v,
        sub_self]
  fin_cases i
  · exact h 0 (mem_Jh.1 hu.1) (mem_Jh.1 hv.1)
  · exact h 1 (mem_Jh.1 hu.2) (mem_Jh.1 hv.2)
  · exact brD_mem (J12_le he hu).1 (J12_le he hv).1

/-- **Theorem 4.13**, the second isomorphism: the derivations of `J` that vanish on the three
idempotents of a Jordan frame form a Lie algebra isomorphic to `𝔰𝔬(8)`, of dimension `28`. The
isomorphism is the restriction to the Peirce space `J₁₂`, of dimension `8`. These derivations act
trivially on the span of the frame. -/
theorem frame_so8 (he : IsFrame e) : (∃ (b : OrthonormalBasis (Fin 8) ℝ (J12 e))
    (f : derFr e ≃ₗ⁅ℝ⁆ so (Fin 8) ℝ), ∀ (D : derFr e) (i j : Fin 8),
      (f D : Matrix (Fin 8) (Fin 8) ℝ) i j = ⟪(b i : J), D.1.1 (b j)⟫) ∧
    Module.finrank ℝ (derFr e) = 28 ∧
    ∀ D ∈ derFr e, ∀ x ∈ Submodule.span ℝ (Set.range e), D.1 x = 0 := by
  have key : ∀ {e : Fin 3 → J}, IsFrame e → ∃ (b : OrthonormalBasis (Fin 8) ℝ (J12 e))
      (f : derFr e ≃ₗ⁅ℝ⁆ so (Fin 8) ℝ), ∀ (D : derFr e) (i j : Fin 8),
      (f D : Matrix (Fin 8) (Fin 8) ℝ) i j = ⟪(b i : J), D.1.1 (b j)⟫ := fun {e} he => by
    let b := (stdOrthonormalBasis ℝ (J12 e)).reindex (finCongr (finrank_J12 he))
    have hp : IsPrimitive (e 2) := he.prim 2
    refine ⟨b, LieEquiv.ofBijective _ (toSo_bijective b
      (fun _ hD => (derFr_le hD).2) (fun D hD h => ?_) (fun _ hu _ hv => brD_mem_derFr he hu hv)
      fun _ hu _ hv _ hw => br_W0 hp (J12_le he hu) (J12_le he hv) (J12_le he hw)).1,
      fun D i j => rfl⟩
    refine derStab_eq_zero hp (hD 2) fun x hx => ?_
    obtain ⟨a, u, hu, rfl⟩ := W0_split he hx
    rw [map_add, map_smul, map_sub, hD, hD, h u hu, sub_self, smul_zero, add_zero]
  refine ⟨key he, ?_, fun D hD x hx => ?_⟩
  · obtain ⟨-, f, -⟩ := key he
    obtain ⟨-, f', -⟩ := key isFrame_E
    rw [f.toLinearEquiv.finrank_eq, ← f'.toLinearEquiv.finrank_eq]
    exact finrank_derFrame
  · induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hD i
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]

end AlbertPairChannels
