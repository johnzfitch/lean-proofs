/-
"The Weight-Four Datum", Lemma 2.1 and Lemma 2.2: the highest weights of the summands.

The meaning of `V_λ` is `HasHighestWeight` (`HighestWeight.lean`). Proved here are the labels
`V = V_{ω₄}`, `𝔣₄ = V_{ω₁}`, the decompositions `V_{ω₁} ⊗ V_{ω₄} = V_{ω₄} ⊕ V_{ω₃} ⊕ V_{ω₁+ω₄}` and
`Λ³ V_{ω₄} = V_{ω₃} ⊕ V_{ω₁+ω₄} ⊕ V_{ω₂}` of Lemma 2.1, and `Sym² 𝔣₄ = V₀ ⊕ V_{2ω₄} ⊕ V_{2ω₁}`,
the decomposition in the proof of Lemma 2.2. The paper takes the decompositions from tables.

For `V`, `𝔣₄`, the **1053** in `𝔣₄ ⊗ V`, the **1274**, the **1053** in `Sym² 𝔣₄` and the summands
273 and 324 of `V ⊗ V` the criterion `hasHighestWeight_of_scan` applies: in the list of the sums of
weights only one has the Casimir value of the summand, and it occurs once. The others are isomorphic
to one of these: the **26** to `V` by `q`, the two summands of `Λ³V` to those of `𝔣₄ ⊗ V` by `𝒪`,
the **324** in `Sym² 𝔣₄` to that of `Sym²V` (`Summand324.lean`), and the **273** in `𝔣₄ ⊗ V` to that
of `Λ²V` by the map `X ⊗ c ↦ X L_c + L_c X` to the skew operators on `V`.
-/
import AlbertModules.HighestWeight
import AlbertModules.Summand324
import AlbertModules.ThreeForms

namespace AlbertModules

noncomputable section

open EiconalAlgebra EiconalAlgebra.MetricAlgebra EiconalAlgebra.TwoTensor
open WeightFourDatum WeightFourDatum.Albert
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

lemma wt_sums : Weyl.wt ![0, 0, 0, 1] = wtV 2 ∧ Weyl.wt ![1, 0, 0, 0] = wtV 2 + wtV 3 ∧
    Weyl.wt ![1, 0, 0, 1] = wtV 2 + wtV 3 + wtV 2 ∧
    Weyl.wt ![0, 1, 0, 0] = wtV 2 + wtV 16 + wtV 25 ∧ Weyl.wt ![0, 0, 1, 0] = wtV 2 + wtV 25 ∧
    Weyl.wt ![2, 0, 0, 0] = wtV 2 + wtV 3 + (wtV 2 + wtV 3) ∧
    Weyl.wt ![0, 0, 0, 2] = wtV 2 + wtV 2 := by decide +kernel

lemma IsScan.mono {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {E : EiconalAlgebra K V} {b : Basis (Fin 26) K V} {φ : End K V →ₗ[K] End K W}
    {S S' : Submodule K W} {c : ℤ} {v : W} (h : IsScan E b φ S c v) (hS : S' ≤ S) :
    IsScan E b φ S' c v := by
  obtain ⟨ι, hι, s, w, h1, h2, h3, h4⟩ := h
  exact ⟨ι, hι, s, w, h1, hS.trans h2, h3, h4⟩

lemma ne_bot_of_finrank {W : Type*} [AddCommGroup W] [Module ℝ W] {S : Submodule ℝ W} {d : ℕ}
    (h : finrank ℝ S = d) (hd : d ≠ 0) : S ≠ ⊥ := fun h0 => hd (by rw [← h, h0, finrank_bot])

/-! ### `V` and `𝔣₄` -/

/-- `V = V_{ω₄}`. -/
theorem highestWeight_V : HasHighestWeight LinearMap.id (⊤ : Submodule ℝ V) ![0, 0, 0, 1] := by
  refine hasHighestWeight_of_scan (isRep_id realE) (fun _ _ _ _ => Submodule.mem_top)
    (ne_bot_of_finrank ((finrank_top ℝ V).trans finrank_V) (by norm_num))
    (fun U _ hU => eq_bot_or_eq_top_V realE_nondegenerate realE_rho finrank_V U hU) (c := 12)
    (fun u _ => ?_) fun b h => ⟨b 2, (isScan_V h).mono le_top, ?_⟩
  · rw [casimir_V realE_nondegenerate realE_rho finrank_V u]; norm_num
  · rw [wt_sums.1]; exact (weightSpan_ext h).1 2

/-- The Casimir operator is 18 on `𝔣₄`. -/
lemma casimir_repF (X : f4) : casimir realE_nondegenerate (ofRep repF) X = (18 : ℝ) • X := by
  rw [casimir_ofRep repF (stdOrthonormalBasis ℝ f4)]
  have h := LinearMap.congr_fun opA_one X
  rw [opA_apply] at h
  simpa only [LinearMap.neg_apply, LinearMap.sum_apply, Module.End.mul_apply, repF_apply,
    Module.End.one_apply, LinearMap.smul_apply] using h

/-- The weight of the vector `D(b₂, b₃)` is `ω₁`. -/
lemma isWeight_top_f4 {b : Basis (Fin 26) ℂ (ℂ ⊗[ℝ] V)}
    (h : IsSplitBasis (realE.baseChange ℂ).toMetricAlgebra b) :
    IsWeight (realE.baseChange ℂ) b (extRep ℂ (ofRep repF)) (wtV 2 + wtV 3)
      (extBil ℂ ddV (b 2) (b 3)) := (isDerModel_f4.weightSpan h).1 (2, 3)

/-- `𝔣₄` contains no subspace that is stable under `𝔣₄`, except zero and itself. -/
theorem lie_irreducible_f4 {U : Submodule ℝ f4} (h : Stable realE (ofRep repF) U) :
    U = ⊥ ∨ U = ⊤ := by
  obtain ⟨b, hb⟩ := exists_splitBasis_complex
  refine eq_bot_or_eq_of_pos ℂ (S := ⊤) (fun _ _ _ _ => Submodule.mem_top) (β := innerₗ f4)
    (isInvariant_ofRep inner_lie_f4) (fun _ hS => real_inner_self_pos.2 hS)
    (fun N _ h0 hst => isDerModel_f4.mem_of_stable hb
      (baseChange_nondegenerate ℂ realE_nondegenerate) (isRep_ofRep repF_lie) h0 hst
        fun u _ => ?_) le_top h
  rw [casimir_extend_of_eq ℂ realE_nondegenerate (N := ⊤) (fun X _ => casimir_repF X) u
    (by rw [Submodule.baseChange_top]; trivial)]
  simp

/-- `𝔣₄ = V_{ω₁}`. -/
theorem highestWeight_f4 : HasHighestWeight (ofRep repF) (⊤ : Submodule ℝ f4) ![1, 0, 0, 0] := by
  refine hasHighestWeight_of_scan (isRep_ofRep repF_lie) (fun _ _ _ _ => Submodule.mem_top)
    (ne_bot_of_finrank ((finrank_top ℝ f4).trans finrank_f4) (by norm_num))
    (fun U _ hU => lie_irreducible_f4 hU) (c := 18)
    (fun X _ => ?_) fun b h => ⟨_, (isDerModel_f4.isScan h).mono le_top, ?_⟩
  · rw [casimir_repF]; norm_num
  · rw [wt_sums.2.1]; exact isWeight_top_f4 h

/-! ### The summand 1053 of `𝔣₄ ⊗ V` -/

/-- The action of `𝔣₄` on `𝔣₄ ⊗ V`, as a linear map. -/
def lieTL : f4 →ₗ[ℝ] End ℝ T where
  toFun := lieT
  map_add' X Y := TensorProduct.ext' fun Z c => by
    change lieT (X + Y) (Z ⊗ₜ[ℝ] c) = lieT X (Z ⊗ₜ[ℝ] c) + lieT Y (Z ⊗ₜ[ℝ] c)
    rw [lieT_tmul, lieT_tmul, lieT_tmul, add_lie, map_add, LinearMap.add_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  map_smul' r X := TensorProduct.ext' fun Z c => by
    change lieT (r • X) (Z ⊗ₜ[ℝ] c) = r • lieT X (Z ⊗ₜ[ℝ] c)
    rw [lieT_tmul, lieT_tmul, smul_lie, map_smul, LinearMap.smul_apply, smul_add,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul' r ⁅X, Z⁆]

lemma lieTL_apply (Z : f4) : lieTL Z = lieT Z := rfl

lemma lieTL_lie (X Y : f4) : lieTL ⁅X, Y⁆ = lieTL X * lieTL Y - lieTL Y * lieTL X :=
  TensorProduct.ext' fun Z c => by
    have h : actV ⁅X, Y⁆ c = actV X (actV Y c) - actV Y (actV X c) :=
      Subtype.ext (ev_lie_apply _ _ _)
    change lieT ⁅X, Y⁆ (Z ⊗ₜ[ℝ] c) = lieT X (lieT Y (Z ⊗ₜ[ℝ] c)) - lieT Y (lieT X (Z ⊗ₜ[ℝ] c))
    simp only [lieT_tmul, map_add, lie_lie]
    change _ ⊗ₜ[ℝ] c + Z ⊗ₜ[ℝ] actV ⁅X, Y⁆ c = _
    rw [h, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    simp only [actV_apply]
    abel

lemma isEquivariant_mkT : IsEquivariant realE (ofRep repF) LinearMap.id (ofRep lieTL)
    (TensorProduct.mk ℝ f4 V) := fun x y u v => by
  rw [ofRep_delta, ofRep_delta, LinearMap.id_apply, delta_realE]; rfl

lemma top_le_mkT : (⊤ : Submodule ℝ T) ≤ Submodule.map₂ (TensorProduct.mk ℝ f4 V) ⊤ ⊤ := by
  rw [TensorProduct.map₂_mk_top_top_eq_top]

lemma casimir_T (u : T) : casimir realE_nondegenerate (ofRep lieTL) u =
    (-∑ c, lieT (stdOrthonormalBasis ℝ f4 c) * lieT (stdOrthonormalBasis ℝ f4 c)) u :=
  LinearMap.congr_fun (casimir_ofRep lieTL (stdOrthonormalBasis ℝ f4)) u

lemma stable_Ch (r : ℝ) : Stable realE (ofRep lieTL) (Module.End.eigenspace cross r) :=
  (stable_ofRep _ _).2 fun Z u hu => by
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    rw [lieTL_apply, ← lieT_cross, hu, map_smul]

/-- The channel **1053** of `𝔣₄ ⊗ V` contains no subspace that is stable under `𝔣₄`, except zero and
itself. -/
theorem lie_irreducible_Ch1053 {U : Submodule ℝ T} (hU : U ≤ Ch1053)
    (h : Stable realE (ofRep lieTL) U) : U = ⊥ ∨ U = Ch1053 := by
  obtain ⟨b, hb⟩ := exists_splitBasis_complex
  refine eq_bot_or_eq_of_pos ℂ (stable_Ch 1) (β := innerₗ T)
    (isInvariant_ofRep lieT_skew) (fun _ hS => real_inner_self_pos.2 hS)
    (fun N hN h0 hst => (isDerModel_f4.isScan_V hb isEquivariant_mkT top_le_mkT).mem hb
      (baseChange_nondegenerate ℂ realE_nondegenerate) ((isRep_ofRep lieTL_lie).extend ℂ) le_top
        h0 hst fun u hu => ?_) hU h
  rw [casimir_extend_of_eq ℂ realE_nondegenerate (c := 32) (fun u hu => by
    rw [casimir_T]; exact (casimir_channels _).2.2 u hu) u (hN hu)]
  simp

/-- The **1053** in `𝔣₄ ⊗ V` is `V_{ω₁+ω₄}`. -/
theorem highestWeight_Ch1053 : HasHighestWeight (ofRep lieTL) Ch1053 ![1, 0, 0, 1] := by
  refine hasHighestWeight_of_scan (isRep_ofRep lieTL_lie) (stable_Ch 1)
    (ne_bot_of_finrank finrank_channels.2.2 (by norm_num))
    (fun U hU h => lie_irreducible_Ch1053 hU h) (c := 32) (fun u hu => ?_) fun b h =>
    ⟨_, (isDerModel_f4.isScan_V h isEquivariant_mkT top_le_mkT).mono le_top, ?_⟩
  · rw [casimir_T, (casimir_channels _).2.2 u hu]; norm_num
  · rw [wt_sums.2.2.1]
    exact (isEquivariant_mkT.extend ℂ).isWeight (isWeight_top_f4 h) ((weightSpan_ext h).1 2)

/-! ### The summand 1274 of `Λ³V` -/

/-- The **1274** in `Λ³V` is `V_{ω₂}`. -/
theorem highestWeight_La1274 : HasHighestWeight der3L La1274 ![0, 1, 0, 0] := by
  refine hasHighestWeight_of_scan isRep_der3L stable_La1274
    (ne_bot_of_finrank finrank_La.2.2 (by norm_num))
    (fun U hU h => lie_irreducible_La1274 hU ((stable_actV _ _).1 h)) (c := 36)
    (fun u hu => ?_) fun b h => ⟨_, (isScan_alternating h wedgeB_swap wedgeB_rotate
      isEquivariant_wedgeB top_le_wedgeB).mono le_top, ?_⟩
  · rw [casimir_La1274 u hu]; norm_num
  · rw [wt_sums.2.2.2.1]
    exact (weightSpan_triple h isEquivariant_wedgeB top_le_wedgeB).1 ((2, 16), 25)

/-! ### The summand 1053 of `Sym² 𝔣₄` -/

/-- The **1053** in `Sym² 𝔣₄` is `V_{2ω₁}`. -/
theorem highestWeight_Sy1053 : HasHighestWeight (ofRep repE) Sy1053 ![2, 0, 0, 0] := by
  refine hasHighestWeight_of_scan (isRep_ofRep repE_lie) ((stable_ofRep _ _).2 diag1053.2.1)
    (ne_bot_of_finrank finrank_Sy.2.2 (by norm_num))
    (fun U hU h => lie_irreducible_Sy1053 hU ((stable_ofRep _ _).1 h)) (c := 40)
    (fun S hS => ?_) fun b h =>
    ⟨_, (isDerModel_f4.isScan_mul h isEquivariant_rankOne top_le_rankOne).mono le_top, ?_⟩
  · rw [casimir_repE, Module.End.mem_eigenspace_iff.1 hS.2]; push_cast; module
  · rw [wt_sums.2.2.2.2.2.1]
    exact (isEquivariant_rankOne.extend ℂ).isWeight (isWeight_top_f4 h) (isWeight_top_f4 h)

/-! ### The summands 273 and 324 of `V ⊗ V` -/

/-- The summand of dimension 324 of `Sym²V` is `V_{2ω₄}`. -/
theorem highestWeight_S324 : HasHighestWeight (actL ℝ V) S324 ![0, 0, 0, 2] := by
  rw [S324_eq]
  refine hasHighestWeight_of_scan (isRep_actL realE) (stable_lieSubmodule realE_nondegenerate _)
    (ne_bot_of_finrank (finrank_part324 realE_nondegenerate realE_rho finrank_V) (by norm_num))
    (fun U hU h => eq_bot_or_eq_part324 realE_nondegenerate realE_rho finrank_V hU h) (c := 26)
    (fun u hu => ?_) fun b h => ⟨_, (isScan_324 h).mono le_top, ?_⟩
  · rw [casimir_part324 realE_nondegenerate realE_rho finrank_V u hu]; norm_num
  · rw [wt_sums.2.2.2.2.2.2]; exact (weightSpan_tensor h).1 (2, 2)

/-- The summand of dimension 273 of `Λ²V`, the alternating tensors that `a ⊗ b ↦ D_{a,b}` takes to
zero. -/
def A273 : Submodule ℝ (V ⊗[ℝ] V) := (part273 realE_nondegenerate).toSubmodule

/-- The summand of dimension 273 of `Λ²V` is `V_{ω₃}`. -/
theorem highestWeight_A273 : HasHighestWeight (actL ℝ V) A273 ![0, 0, 1, 0] := by
  refine hasHighestWeight_of_scan (isRep_actL realE) (stable_lieSubmodule realE_nondegenerate _)
    (ne_bot_of_finrank (finrank_part273 realE_nondegenerate realE_rho finrank_V) (by norm_num))
    (fun U hU h => eq_bot_or_eq_part273 realE_nondegenerate realE_rho finrank_V hU h) (c := 24)
    (fun u hu => ?_) fun b h => ⟨_, isScan_273 realE_nondegenerate h, ?_⟩
  · rw [casimir_part273 realE_nondegenerate realE_rho finrank_V u hu]; norm_num
  · rw [wt_sums.2.2.2.2.1]
    exact ((isEquivariant_wedgeT (E := realE)).extend ℂ).isWeight ((weightSpan_ext h).1 2)
      ((weightSpan_ext h).1 25)

/-! ### The other summands of `𝔣₄ ⊗ V` and `Λ³V` -/

lemma q_lieT (Z : f4) (u : T) : q (lieT Z u) = actV Z (q u) := by
  induction u using TensorProduct.inductionOn with
  | tmul X c =>
    have h : actV ⁅Z, X⁆ c = actV Z (actV X c) - actV X (actV Z c) :=
      Subtype.ext (ev_lie_apply _ _ _)
    rw [lieT_tmul, map_add, q_tmul, q_tmul, q_tmul]
    change actV ⁅Z, X⁆ c + actV X (actV Z c) = _
    rw [h, sub_add_cancel]; rfl
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, map_add]

lemma q_injOn {u : T} (hu : u ∈ Ch26) (h : q u = 0) : u = 0 := by
  rw [← isProj_Pi26.map_id u hu]
  exact (projectors_ker h).1

lemma map_eq_of_finrank {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W']
    [Module ℝ W'] [FiniteDimensional ℝ W'] {f : W →ₗ[ℝ] W'} {S : Submodule ℝ W}
    {S' : Submodule ℝ W'}
    (h : ∀ u ∈ S, f u ∈ S') (hinj : ∀ u ∈ S, f u = 0 → u = 0) (hd : finrank ℝ S = finrank ℝ S') :
    S.map f = S' := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 h) ?_
  rw [← hd, ← Submodule.range_subtype S, ← LinearMap.range_comp, Submodule.range_subtype]
  exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1
    (LinearMap.ker_eq_bot'.2 fun u hu => Subtype.ext (hinj u u.2 hu)))

/-- The **26** in `𝔣₄ ⊗ V` is `V_{ω₄}`. -/
theorem highestWeight_Ch26 : HasHighestWeight (ofRep lieTL) Ch26 ![0, 0, 0, 1] := by
  refine HasHighestWeight.of_map (f := q) (φ' := LinearMap.id) (stable_Ch (-9)) (fun x y u _ => ?_)
    (fun u hu h => q_injOn hu h) ?_
  · rw [ofRep_delta, lieTL_apply, q_lieT, delta_realE]; rfl
  · rw [map_eq_of_finrank (S' := ⊤) (fun _ _ => trivial) (fun u hu h => q_injOn hu h)
      (by rw [finrank_channels.1, finrank_top, finrank_V])]
    exact highestWeight_V

lemma ObL_der3L (x y : V) (u : ⋀[ℝ]^3 V) :
    ObL (der3L (realE.delta x y) u) = ofRep lieTL (realE.delta x y) (ObL u) := by
  rw [ofRep_delta, delta_realE, der3L_actV, ObL_lieL]; rfl

lemma stable_La (r : ℝ) : Stable realE der3L (Module.End.eigenspace Om r) :=
  (stable_actV _ _).2 fun Z u hu => by
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    rw [der3L_actV, ← lieL_Om, hu, map_smul]

/-- The **1053** in `Λ³V` is `V_{ω₁+ω₄}`. -/
theorem highestWeight_La1053 : HasHighestWeight der3L La1053 ![1, 0, 0, 1] :=
  HasHighestWeight.of_map (f := ObL) (stable_La (-2)) (fun x y u _ => ObL_der3L x y u)
    (fun _ hu h => inj_ObL (by norm_num) (mem_La1053.1 hu) h)
    (by rw [map_ObL_channels.2.1]; exact highestWeight_Ch1053)

/-! ### The summand 273 of `𝔣₄ ⊗ V` -/

/-- The map `X ⊗ c ↦ X L_c + L_c X` from `𝔣₄ ⊗ V` to the operators on `V`. -/
def skewOp : T →ₗ[ℝ] End ℝ V := TensorProduct.lift
  (((LinearMap.mul ℝ (End ℝ V)) + (LinearMap.mul ℝ (End ℝ V)).flip).compl₁₂ actV starV)

lemma skewOp_tmul (X : f4) (c : V) :
    skewOp (X ⊗ₜ c) = actV X * starV c + starV c * actV X := rfl

lemma actV_mul_starV (Z : f4) (c : V) :
    actV Z * starV c - starV c * actV Z = starV (actV Z c) := LinearMap.ext fun x => by
  have h := act_starV Z c x
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  change act Z (starV c x : Albert) - _ = _
  rw [h]; simp

lemma skewOp_lieT (Z : f4) (u : T) :
    skewOp (lieT Z u) = actV Z * skewOp u - skewOp u * actV Z := by
  induction u using TensorProduct.inductionOn with
  | tmul X c =>
    have h : actV ⁅Z, X⁆ = actV Z * actV X - actV X * actV Z :=
      LinearMap.ext fun x => Subtype.ext (ev_lie_apply _ _ _)
    have h1 := actV_mul_starV Z c
    rw [lieT_tmul, map_add, skewOp_tmul, skewOp_tmul, skewOp_tmul, h]
    change _ + (actV X * starV (actV Z c) + starV (actV Z c) * actV X) = _
    rw [← h1]
    noncomm_ring
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]; noncomm_ring

lemma skewOp_mem (u : T) : skewOp u ∈ realE.so := by
  induction u using TensorProduct.inductionOn with
  | tmul X c =>
    have hX : ∀ x y : V, (inner ℝ (actV X x) y : ℝ) = -inner ℝ x (actV X y) := fun x y =>
      ev_skew X (x : Albert) y
    rw [skewOp_tmul, MetricAlgebra.mem_so]
    intro x y
    simp only [LinearMap.add_apply, Module.End.mul_apply, map_add]
    change (inner ℝ (actV X (starV c x)) y : ℝ) + inner ℝ (starV c (actV X x)) y =
      -(inner ℝ x (actV X (starV c y)) + inner ℝ x (starV c (actV X y)))
    rw [hX, starV_symm, starV_symm, hX]; ring
  | add u v hu hv => rw [map_add]; exact add_mem hu hv

/-- The map takes the channel **273** to the summand of `Λ²V` after the identification of `V ⊗ V`
with the operators. -/
lemma skewOp_273 {u : T} (hu : u ∈ Ch273) :
    opTensor realE_nondegenerate (skewOp u) ∈ A273 := by
  refine (opTensor_mem_part273 realE_nondegenerate).2 ⟨skewOp_mem u, ?_⟩
  have h1 := casimir_map realE_nondegenerate (φ := ofRep lieTL) (φ' := adL ℝ V) skewOp
    (fun x y w => by rw [ofRep_delta, lieTL_apply, skewOp_lieT, adL_apply, delta_realE]) u
  rw [casimir_T, (casimir_channels _).2.1 u hu, map_smul] at h1
  refine LinearMap.ext fun z => ?_
  have h2 := LinearMap.congr_fun h1 z
  rw [casimir_adL realE_nondegenerate realE_rho finrank_V (Module.finBasis ℝ V),
    crossP_of_so realE_nondegenerate _ (skewOp_mem u), LinearMap.smul_apply] at h2
  rw [LinearMap.zero_apply]
  linear_combination (norm := module) (4⁻¹ : ℝ) • h2

/-- On the skew operators the Casimir operator has no values except 18 and 24. -/
lemma eq_zero_of_casimir {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
    (hn : finrank k V = 26) {S : End k V} (hs : S ∈ E.so) {c : k} (h1 : c ≠ 18) (h2 : c ≠ 24)
    (hc : casimir hB (adL k V) S = c • S) : S = 0 := by
  have h4 : (24 - c) • S = (4 : k) • RstarEnd hB S := by
    refine LinearMap.ext fun z => ?_
    have h5 := LinearMap.congr_fun hc z
    rw [casimir_adL hB h0 hn (Module.finBasis k V), crossP_of_so hB _ hs,
      LinearMap.smul_apply] at h5
    simp only [LinearMap.smul_apply]
    linear_combination (norm := module) h5
  have h6 : S ∈ E.kerDefect := by
    have h7 : S = ((24 - c)⁻¹ * 4) • RstarEnd hB S := by
      rw [mul_smul, ← h4, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h2.symm), one_smul]
    rw [h7]
    exact E.kerDefect.smul_mem _ ((E.mem_kerSo _).1 (Rstar_mem hB (⟨S, hs⟩ : E.so)))
  rw [Rstar_eq hB h0 hn h6] at h4
  have h7 : (18 - c) • S = 0 := by linear_combination (norm := module) h4
  exact (smul_eq_zero.1 h7).resolve_left (sub_ne_zero.2 h1.symm)

/-- The map is zero on the two other channels, where the Casimir operator is 12 and 32. -/
lemma skewOp_eq_zero {u : T} {c : ℝ} (h1 : c ≠ 18) (h2 : c ≠ 24)
    (hu : casimir realE_nondegenerate (ofRep lieTL) u = c • u) : skewOp u = 0 := by
  have h3 := casimir_map realE_nondegenerate (φ := ofRep lieTL) (φ' := adL ℝ V) skewOp
    (fun x y w => by rw [ofRep_delta, lieTL_apply, skewOp_lieT, adL_apply, delta_realE]) u
  rw [hu, map_smul] at h3
  exact eq_zero_of_casimir realE_nondegenerate realE_rho finrank_V (skewOp_mem u) h1 h2 h3.symm

lemma starV_offV (j : Fin 8) : starV (traceless (E 0)) (offV j) = (-(3⁻¹) : ℝ) • offV j := by
  have h1 : (traceless (E 0) : Albert) * offV j = (-(3⁻¹) : ℝ) • (offV j : Albert) := by
    change (E 0 - (3⁻¹ * Albert.tr (E 0)) • (1 : Albert)) * off 0 (Oct.u j) =
      (-(3⁻¹) : ℝ) • off 0 (Oct.u j)
    have h2 : Albert.tr (E 0) = 1 := by rw [tr_apply]; simp
    rw [h2, sub_mul, E_mul_off, ite_eq_left rfl, smul_mul_assoc, one_mul]
    module
  change traceless ((traceless (E 0) : Albert) * offV j) = _
  rw [h1, map_smul]
  refine congrArg _ (Subtype.ext ?_)
  have h2 : Albert.tr (offV j : Albert) = 0 := LinearMap.mem_ker.1 (offV j).2
  rw [coe_traceless, h2, mul_zero, zero_smul, sub_zero]

attribute [local irreducible] offV

/-- The map is not zero. The example is `X = D_{a,b}` for two orthogonal elements `a`, `b` in the
same place outside the diagonal and `c = E₁ - ⅓`. -/
lemma skewOp_ne_zero : skewOp ≠ 0 := fun h => by
  have h2 := LinearMap.congr_fun (LinearMap.congr_fun h
    (ddV (offV 0) (offV 2) ⊗ₜ traceless (E 0))) (offV 0)
  rw [skewOp_tmul, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, starV_offV,
    map_smul, actV_offV, map_neg, starV_offV, LinearMap.zero_apply, LinearMap.zero_apply] at h2
  have h3 : offV 2 = 0 := by
    have : (2 / 3 : ℝ) • offV 2 = 0 := by linear_combination (norm := module) h2
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have h4 := offV_mul 2 2
  rw [h3, ite_eq_left rfl, one_smul] at h4
  have h5 := congrArg (fun x : Albert => x.d 1) h4
  simp at h5

/-- The channel **273** is mapped onto the summand of `Λ²V`. -/
theorem map_skewOp : Ch273.map (opTensor realE_nondegenerate ∘ₗ skewOp) = A273 := by
  have hst : Stable realE (actL ℝ V) (Ch273.map (opTensor realE_nondegenerate ∘ₗ skewOp)) := by
    rintro x y _ ⟨u, hu, rfl⟩
    refine ⟨ofRep lieTL (realE.delta x y) u, stable_Ch (-3) x y u hu, ?_⟩
    rw [ofRep_delta, lieTL_apply, LinearMap.comp_apply, skewOp_lieT, ← delta_realE,
      ← act_opTensor realE_nondegenerate (realE.delta_mem x y)]
    rfl
  refine (eq_bot_or_eq_part273 realE_nondegenerate realE_rho finrank_V
    (by rintro _ ⟨u, hu, rfl⟩; exact skewOp_273 hu) hst).resolve_left fun h => ?_
  refine skewOp_ne_zero (LinearMap.ext fun u => ?_)
  rw [← Pi_sum u, map_add, map_add,
    skewOp_eq_zero (u := Pi26 u) (c := 12) (by norm_num) (by norm_num) (by
      rw [casimir_T]; exact (casimir_channels _).1 _ (isProj_Pi26.map_mem u)),
    skewOp_eq_zero (u := Pi1053 u) (c := 32) (by norm_num) (by norm_num) (by
      rw [casimir_T]; exact (casimir_channels _).2.2 _ (isProj_Pi1053.map_mem u))]
  have h1 : opTensor realE_nondegenerate (skewOp (Pi273 u)) ∈
      Ch273.map (opTensor realE_nondegenerate ∘ₗ skewOp) := ⟨_, isProj_Pi273.map_mem u, rfl⟩
  rw [h, Submodule.mem_bot] at h1
  rw [opTensor_injective realE_nondegenerate (h1.trans (map_zero _).symm)]
  simp

/-- The **273** in `𝔣₄ ⊗ V` is `V_{ω₃}`. -/
theorem highestWeight_Ch273 : HasHighestWeight (ofRep lieTL) Ch273 ![0, 0, 1, 0] := by
  refine HasHighestWeight.of_map (f := opTensor realE_nondegenerate ∘ₗ skewOp) (φ' := actL ℝ V)
    (stable_Ch (-3)) (fun x y u _ => ?_) (fun u hu h => ?_) ?_
  · rw [ofRep_delta, lieTL_apply, LinearMap.comp_apply, skewOp_lieT, ← delta_realE,
      ← act_opTensor realE_nondegenerate (realE.delta_mem x y)]
    rfl
  · have h1 := LinearMap.finrank_range_add_finrank_ker
      ((opTensor realE_nondegenerate ∘ₗ skewOp) ∘ₗ Ch273.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, map_skewOp, finrank_channels.2.1] at h1
    have h2 : finrank ℝ A273 = 273 :=
      finrank_part273 realE_nondegenerate realE_rho finrank_V
    rw [h2] at h1
    have h3 := Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 h1)
    exact congrArg Subtype.val (LinearMap.ker_eq_bot'.1 h3 ⟨u, hu⟩ h)
  · rw [map_skewOp]; exact highestWeight_A273

/-- The **273** in `Λ³V` is `V_{ω₃}`. -/
theorem highestWeight_La273 : HasHighestWeight der3L La273 ![0, 0, 1, 0] :=
  HasHighestWeight.of_map (f := ObL) (stable_La (-6)) (fun x y u _ => ObL_der3L x y u)
    (fun _ hu h => inj_ObL (by norm_num) (mem_La273.1 hu) h)
    (by rw [map_ObL_channels.1]; exact highestWeight_Ch273)

/-! ### The other summands of `Sym² 𝔣₄` -/

/-- The **324** in `Sym² 𝔣₄` is `V_{2ω₄}`. -/
theorem highestWeight_Sy324 : HasHighestWeight (ofRep repE) Sy324 ![0, 0, 0, 2] := by
  rw [← map_symMap]
  refine highestWeight_S324.map (fun x y u _ => ?_) fun u hu h => symMap_injective hu h
  rw [ofRep_delta, ← ddV_apply, ← symMap_lie2, delta_realE]; rfl

lemma repE_one (Z : f4) : repE Z 1 = 0 := LinearMap.ext fun X => by
  rw [repE_apply, lieE_apply, Module.End.one_apply, Module.End.one_apply, sub_self,
    LinearMap.zero_apply]

/-- The line of the identity in `Sym² 𝔣₄` is the trivial module `V₀`. -/
theorem highestWeight_Sy1 : HasHighestWeight (ofRep repE) Sy1 0 := by
  let v : ℂ ⊗[ℝ] End ℝ f4 := 1 ⊗ₜ 1
  have hv : v ≠ 0 := fun h => by
    have h1 := mem_of_tmul_mem (S := ⊥) (w := (1 : End ℝ f4)) (by
      rw [show (1 : ℂ) ⊗ₜ[ℝ] (1 : End ℝ f4) = 0 from h]; exact Submodule.zero_mem _)
    have h2 := finrank_Sy.1
    rw [Sy1, (Submodule.mem_bot ℝ).1 h1, Submodule.span_zero_singleton, finrank_bot] at h2
    norm_num at h2
  have hS : Sy1.baseChange ℂ = Submodule.span ℂ {v} := by
    rw [Sy1, Submodule.baseChange_span, Set.image_singleton]; rfl
  have h0 : ∀ x y, extRep ℂ (ofRep repE) ((realE.baseChange ℂ).delta x y) v = 0 := fun x y => by
    refine delta_induction ℂ (p := fun A => extRep ℂ (ofRep repE) A v = 0) (fun x y => ?_)
      (fun A A' h h' => ?_) (fun a A h => ?_) x y
    · rw [extRep_baseChange, LinearMap.baseChange_tmul, ofRep_delta, repE_one,
        TensorProduct.tmul_zero]
    · rw [map_add, LinearMap.add_apply, h, h', add_zero]
    · rw [map_smul, LinearMap.smul_apply, h, smul_zero]
  refine ⟨(stable_ofRep _ _).2 fun Z S hS => ?_, ne_bot_of_finrank finrank_Sy.1 one_ne_zero,
    fun N hN _ => ?_, fun b _ => ⟨v, ?_, hv, fun i => h0 _ _, fun j => ?_, fun u hu _ => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hS
    rw [map_smul, repE_one, smul_zero]; exact Submodule.zero_mem _
  · rw [hS] at hN ⊢
    refine or_iff_not_imp_left.2 fun h1 => le_antisymm hN ?_
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hN hu)
    have ha : a ≠ 0 := fun ha => hu0 (by rw [ha, zero_smul])
    have h2 := N.smul_mem a⁻¹ hu
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
    exact (Submodule.span_singleton_le_iff_mem _ _).2 h2
  · rw [hS]; exact Submodule.mem_span_singleton_self _
  · rw [cartan, map_smul, LinearMap.smul_apply, h0, smul_zero]
    simp [Weyl.wt]
  · rwa [hS] at hu

/-! ### Lemma 2.1 and Lemma 2.2 -/

/-- Lemma 2.1 of "The Weight-Four Datum", with (1) and (2):
`V_{ω₁} ⊗ V_{ω₄} = V_{ω₄} ⊕ V_{ω₃} ⊕ V_{ω₁+ω₄}` and `Λ³ V_{ω₄} = V_{ω₃} ⊕ V_{ω₁+ω₄} ⊕ V_{ω₂}`. The
summands are the eigenspaces of the cross operators `Δ` and `Ω`. (Eigenspaces for different
eigenvalues are independent, so the sums are direct.) In particular the **1053** in `𝔣₄ ⊗ V` and the
**1053** in `Λ³V` are both `V_{ω₁+ω₄}`; `same1053` gives an isomorphism between them. -/
theorem lemma21 :
    (HasHighestWeight (ofRep repF) (⊤ : Submodule ℝ f4) ![1, 0, 0, 0] ∧
      HasHighestWeight LinearMap.id (⊤ : Submodule ℝ V) ![0, 0, 0, 1]) ∧
    (Ch26 ⊔ Ch273 ⊔ Ch1053 = ⊤ ∧ HasHighestWeight (ofRep lieTL) Ch26 ![0, 0, 0, 1] ∧
      HasHighestWeight (ofRep lieTL) Ch273 ![0, 0, 1, 0] ∧
      HasHighestWeight (ofRep lieTL) Ch1053 ![1, 0, 0, 1]) ∧
    (La273 ⊔ La1053 ⊔ La1274 = ⊤ ∧ HasHighestWeight der3L La273 ![0, 0, 1, 0] ∧
      HasHighestWeight der3L La1053 ![1, 0, 0, 1] ∧
      HasHighestWeight der3L La1274 ![0, 1, 0, 0]) := by
  refine ⟨⟨highestWeight_f4, highestWeight_V⟩, ⟨eq_top_iff.2 fun u _ => ?_, highestWeight_Ch26,
    highestWeight_Ch273, highestWeight_Ch1053⟩, sup_La, highestWeight_La273, highestWeight_La1053,
    highestWeight_La1274⟩
  rw [← Pi_sum u]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup (isProj_Pi26.map_mem u)
    (isProj_Pi273.map_mem u)) (isProj_Pi1053.map_mem u)

lemma lieT_Pi (Z : f4) (u : T) : lieT Z (Pi26 u) = Pi26 (lieT Z u) ∧
    lieT Z (Pi273 u) = Pi273 (lieT Z u) ∧ lieT Z (Pi1053 u) = Pi1053 (lieT Z u) := by
  rw [Pi26_apply, Pi273_apply, Pi1053_apply, Pi26_apply, Pi273_apply, Pi1053_apply]
  simp only [map_smul, map_sub, map_add, lieT_cross, and_self]

/-- An equivariant map from a module whose label is not `ω₄`, `ω₃` or `ω₁ + ω₄` to `𝔣₄ ⊗ V` is
zero. -/
lemma hom_T_eq_zero {W : Type*} [AddCommGroup W] [Module ℝ W] {r : f4 →ₗ[ℝ] End ℝ W}
    {S : Submodule ℝ W} {n : Fin 4 → ℤ} (h : HasHighestWeight (ofRep r) S n)
    (h1 : n ≠ ![0, 0, 0, 1]) (h2 : n ≠ ![0, 0, 1, 0]) (h3 : n ≠ ![1, 0, 0, 1]) {f : W →ₗ[ℝ] T}
    (hf : ∀ Z, ∀ u ∈ S, f (r Z u) = lieT Z (f u)) : ∀ u ∈ S, f u = 0 := fun u hu => by
  have key : ∀ (P : End ℝ T) (C : Submodule ℝ T) (n' : Fin 4 → ℤ),
      HasHighestWeight (ofRep lieTL) C n' → n ≠ n' → (∀ u, P u ∈ C) →
        (∀ Z u, lieT Z (P u) = P (lieT Z u)) → P (f u) = 0 := fun P C n' hC hn hP hPl =>
    h.hom_eq_zero (f := P ∘ₗ f) hC hn (fun x y u hu => by
      rw [ofRep_delta, ofRep_delta, LinearMap.comp_apply, hf _ u hu, ← hPl]; rfl)
      (fun u _ => hP (f u)) u hu
  rw [← Pi_sum (f u), key Pi26 _ _ highestWeight_Ch26 h1 isProj_Pi26.map_mem
      fun Z u => (lieT_Pi Z u).1,
    key Pi273 _ _ highestWeight_Ch273 h2 isProj_Pi273.map_mem fun Z u => (lieT_Pi Z u).2.1,
    key Pi1053 _ _ highestWeight_Ch1053 h3 isProj_Pi1053.map_mem fun Z u => (lieT_Pi Z u).2.2,
    add_zero, add_zero]

/-- Lemma 2.2 of "The Weight-Four Datum": `Sym² 𝔣₄ = V₀ ⊕ V_{2ω₄} ⊕ V_{2ω₁}` with the dimensions 1,
324, 1053. So the **1053** in `Sym² 𝔣₄` is `V_{2ω₁}`, the ones in `𝔣₄ ⊗ V` and `Λ³V` are
`V_{ω₁+ω₄}` (`lemma21`), and `Hom(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0`, as the lists of labels have no common
element. `Sym² 𝔣₄` is the space `Sy` of the symmetric operators on `𝔣₄`. -/
theorem lemma22 :
    (iSupIndep ![Sy1, Sy324, Sy1053] ∧ Sy1 ⊔ Sy324 ⊔ Sy1053 = Sy ∧
      finrank ℝ Sy1 = 1 ∧ finrank ℝ Sy324 = 324 ∧ finrank ℝ Sy1053 = 1053) ∧
    (HasHighestWeight (ofRep repE) Sy1 0 ∧ HasHighestWeight (ofRep repE) Sy324 ![0, 0, 0, 2] ∧
      HasHighestWeight (ofRep repE) Sy1053 ![2, 0, 0, 0]) ∧
    ∀ f : End ℝ f4 →ₗ[ℝ] T, (∀ (Z : f4), ∀ S ∈ Sy, f (lieE Z S) = lieT Z (f S)) →
      ∀ S ∈ Sy, f S = 0 := by
  refine ⟨⟨iSupIndep_Sy, sup_Sy, finrank_Sy⟩, ⟨highestWeight_Sy1, highestWeight_Sy324,
    highestWeight_Sy1053⟩, fun f hf => ?_⟩
  have h1 : Sy1 ≤ Sy := (le_sup_left.trans le_sup_left).trans sup_Sy.le
  have h2 : Sy324 ≤ Sy := (le_sup_right.trans le_sup_left).trans sup_Sy.le
  have h3 : Sy1053 ≤ Sy := le_sup_right.trans sup_Sy.le
  change Sy ≤ LinearMap.ker f
  rw [← sup_Sy]
  exact sup_le (sup_le
    (hom_T_eq_zero highestWeight_Sy1 (by decide) (by decide) (by decide) fun Z S hS =>
      hf Z S (h1 hS))
    (hom_T_eq_zero highestWeight_Sy324 (by decide) (by decide) (by decide) fun Z S hS =>
      hf Z S (h2 hS)))
    (hom_T_eq_zero highestWeight_Sy1053 (by decide) (by decide) (by decide) fun Z S hS =>
      hf Z S (h3 hS))

/-- The dimensions of the modules are the numbers that Weyl's dimension formula gives for their
highest weights. This is a comparison of numbers for these seven modules. The formula itself is not
proved. -/
theorem weylDim_summands : (finrank ℝ V : ℚ) = Weyl.weylDim ![0, 0, 0, 1] ∧
    (finrank ℝ f4 : ℚ) = Weyl.weylDim ![1, 0, 0, 0] ∧
    (finrank ℝ Ch273 : ℚ) = Weyl.weylDim ![0, 0, 1, 0] ∧
    (finrank ℝ Sy324 : ℚ) = Weyl.weylDim ![0, 0, 0, 2] ∧
    (finrank ℝ Ch1053 : ℚ) = Weyl.weylDim ![1, 0, 0, 1] ∧
    (finrank ℝ Sy1053 : ℚ) = Weyl.weylDim ![2, 0, 0, 0] ∧
    (finrank ℝ La1274 : ℚ) = Weyl.weylDim ![0, 1, 0, 0] := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := Weyl.dimensions
  rw [h1, h2, h3, h4, h5, h6, h7, finrank_V, finrank_f4, finrank_channels.2.1, finrank_Sy.2.1,
    finrank_channels.2.2, finrank_Sy.2.2, finrank_La.2.2]
  norm_num

end

end AlbertModules
