/-
"Albert 27", Sections 9 and 10: the universal vacuum module of an affine Lie algebra and its simple
quotient, as examples of the vacuum modules of `VacuumThree.lean`.

For a real Lie algebra `g` with an invariant form `Φ` and a field `K` that contains `ℝ`,
`currentUniv` is the module `V^k(g)`, given by generators and relations (`LoopModule.lean`).
`CurrentModule.simple` is the quotient of a vacuum module by the largest subspace that is stable
under the modes and `L_0` and does not contain the vacuum. That `L_{-1}` and `L_1` descend to it is
proved from the grading, for every level: if `N` is such a subspace, then `N + L_r N` is one too.
`loop_shift` compares the modules of two levels.
-/
import Albert27.LoopModule
import Albert27.VacuumThree
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

namespace Albert27

open scoped TensorProduct

noncomputable section

/-! ### Quotients -/

section Quotient

variable {g : Type*} [LieRing g] [LieAlgebra ℝ g] {Φ : LinearMap.BilinForm ℝ g}
  {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module K M] [Module ℝ M]
  [IsScalarTower ℝ K M] {k : K} (S : CurrentModule g Φ K M k)

/-- The quotient of a vacuum module by a subspace that is stable under the modes and under `L_{-1}`,
`L_0` and `L_1`. -/
def CurrentModule.quotient (N : Submodule K M) (hJ : ∀ n A, ∀ u ∈ N, S.J n A u ∈ N)
    (hL : ∀ r, -1 ≤ r → r ≤ 1 → ∀ u ∈ N, S.L r u ∈ N) : CurrentModule g Φ K (M ⧸ N) k where
  J n :=
    { toFun := fun A => N.mapQ N (S.J n A) (hJ n A)
      map_add' := fun A B => by
        refine LinearMap.ext fun u => ?_
        obtain ⟨u, rfl⟩ := N.mkQ_surjective u
        change N.mkQ (S.J n (A + B) u) = N.mkQ (S.J n A u) + N.mkQ (S.J n B u)
        rw [← map_add, map_add (S.J n), LinearMap.add_apply]
      map_smul' := fun r A => by
        refine LinearMap.ext fun u => ?_
        obtain ⟨u, rfl⟩ := N.mkQ_surjective u
        change N.mkQ (S.J n (r • A) u) = r • N.mkQ (S.J n A u)
        rw [map_smul (S.J n), LinearMap.smul_apply]
        rfl }
  vac := N.mkQ S.vac
  comm m n A B u := by
    obtain ⟨u, rfl⟩ := N.mkQ_surjective u
    change N.mkQ (S.J m A (S.J n B u)) = N.mkQ (S.J n B (S.J m A u)) +
      N.mkQ (S.J (m + n) ⁅A, B⁆ u) + _
    rw [S.comm, map_add, map_add]
    congr 1
    split_ifs
    · rfl
    · exact map_zero _
  J_vac n hn A := by
    change N.mkQ (S.J n A S.vac) = 0
    rw [S.J_vac n hn, map_zero]
  generated P hP h0 := by
    have h1 : P.comap N.mkQ = ⊤ := S.generated _ (fun n A u hu => hP n A _ hu) h0
    refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨u, rfl⟩ := N.mkQ_surjective u
    have h2 : u ∈ P.comap N.mkQ := by rw [h1]; trivial
    exact h2
  L r := if h : -1 ≤ r ∧ r ≤ 1 then N.mapQ N (S.L r) (hL r h.1 h.2) else 0
  L_vac r h1 h2 := by
    rw [dite_eq_left ⟨h1, h2⟩]
    change N.mkQ (S.L r S.vac) = 0
    rw [S.L_vac r h1 h2, map_zero]
  L_comm r h1 h2 n A u := by
    obtain ⟨u, rfl⟩ := N.mkQ_surjective u
    rw [dite_eq_left ⟨h1, h2⟩]
    change N.mkQ (S.L r (S.J n A u)) = N.mkQ (S.J n A (S.L r u)) -
      (n : K) • N.mkQ (S.J (n + r) A u)
    rw [S.L_comm r h1 h2, map_sub, map_smul]

lemma CurrentModule.quotient_L (N : Submodule K M) (hJ : ∀ n A, ∀ u ∈ N, S.J n A u ∈ N)
    (hL : ∀ r, -1 ≤ r → r ≤ 1 → ∀ u ∈ N, S.L r u ∈ N) {r : ℤ} (h1 : -1 ≤ r) (h2 : r ≤ 1) (u : M) :
    (S.quotient N hJ hL).L r (N.mkQ u) = N.mkQ (S.L r u) := by
  change (if h : -1 ≤ r ∧ r ≤ 1 then N.mapQ N (S.L r) (hL r h.1 h.2) else 0) (N.mkQ u) = _
  rw [dite_eq_left ⟨h1, h2⟩]
  rfl

/-! ### The simple quotient -/

/-- The largest subspace that is stable under the modes and under `L_0` and does not contain the
vacuum: the sum of all these subspaces. The quotient by it is the simple quotient. -/
def CurrentModule.rad : Submodule K M :=
  sSup {N | (∀ n A, ∀ u ∈ N, S.J n A u ∈ N) ∧ (∀ u ∈ N, S.L 0 u ∈ N) ∧ S.vac ∉ N}

lemma CurrentModule.le_rad {N : Submodule K M} (h1 : ∀ n A, ∀ u ∈ N, S.J n A u ∈ N)
    (h2 : ∀ u ∈ N, S.L 0 u ∈ N) (h3 : S.vac ∉ N) : N ≤ S.rad := le_sSup ⟨h1, h2, h3⟩

lemma CurrentModule.rad_J (n : ℤ) (A : g) : ∀ u ∈ S.rad, S.J n A u ∈ S.rad := by
  have h : S.rad ≤ S.rad.comap (S.J n A) :=
    sSup_le fun N hN u hu => S.le_rad hN.1 hN.2.1 hN.2.2 (hN.1 n A u hu)
  exact fun u hu => h hu

/-- `[L_0, L_r] = -r L_r` for `r = -1, 0, 1`. -/
lemma CurrentModule.L_zero_comm {r : ℤ} (h1 : -1 ≤ r) (h2 : r ≤ 1) (u : M) :
    S.L 0 (S.L r u) = S.L r (S.L 0 u) - (r : K) • S.L r u := by
  let N : Submodule K M := LinearMap.eqLocus (S.L 0 ∘ₗ S.L r) (S.L r ∘ₗ S.L 0 - (r : K) • S.L r)
  have hN : ∀ u, u ∈ N ↔ S.L 0 (S.L r u) = S.L r (S.L 0 u) - (r : K) • S.L r u := fun _ => Iff.rfl
  have h : N = ⊤ := S.generated N (fun n A u hu => by
    rw [hN] at hu ⊢
    have h0 : ∀ n A u, S.L 0 (S.J n A u) = S.J n A (S.L 0 u) - (n : K) • S.J n A u :=
      fun n A u => by
        have := S.L_comm 0 (by norm_num) (by norm_num) n A u
        rwa [add_zero] at this
    have a1 : S.L 0 (S.L r (S.J n A u)) =
        S.L 0 (S.J n A (S.L r u)) - (n : K) • S.L 0 (S.J (n + r) A u) := by
      rw [S.L_comm r h1 h2, map_sub, map_smul]
    have a2 : S.L r (S.L 0 (S.J n A u)) =
        S.L r (S.J n A (S.L 0 u)) - (n : K) • S.L r (S.J n A u) := by
      rw [h0, map_sub, map_smul]
    have a3 : S.J n A (S.L 0 (S.L r u)) =
        S.J n A (S.L r (S.L 0 u)) - (r : K) • S.J n A (S.L r u) := by
      rw [hu, map_sub, map_smul]
    rw [a1, a2, h0, h0, a3, S.L_comm r h1 h2 n A (S.L 0 u), S.L_comm r h1 h2 n A u]
    push_cast
    module) (by
    rw [hN, S.L_vac r h1 h2, S.L_vac 0 (by norm_num) (by norm_num), map_zero, map_zero, smul_zero,
      sub_zero])
  exact (hN u).1 (by rw [h]; trivial)

/-- The vectors without a component of conformal weight zero: a polynomial in `L_0` with a nonzero
constant term kills them. -/
def CurrentModule.pos : Submodule K M where
  carrier := {u | ∃ p : Polynomial K, p.eval 0 ≠ 0 ∧ Polynomial.aeval (S.L 0) p u = 0}
  zero_mem' := ⟨1, by rw [Polynomial.eval_one]; exact one_ne_zero, map_zero _⟩
  add_mem' := by
    rintro u v ⟨p, hp, hu⟩ ⟨q, hq, hv⟩
    refine ⟨p * q, by rw [Polynomial.eval_mul]; exact mul_ne_zero hp hq, ?_⟩
    rw [map_add, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv, map_zero, add_zero,
      ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hu, map_zero]
  smul_mem' := by
    rintro c u ⟨p, hp, hu⟩
    exact ⟨p, hp, by rw [map_smul, hu, smul_zero]⟩

lemma CurrentModule.mem_pos {u : M} {c : K} (hc : c ≠ 0) (hu : S.L 0 u = c • u) : u ∈ S.pos := by
  refine ⟨Polynomial.X - Polynomial.C c, by simpa using hc, ?_⟩
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, hu,
    Module.algebraMap_end_apply, sub_self]

lemma CurrentModule.aeval_vac (p : Polynomial K) :
    Polynomial.aeval (S.L 0) p S.vac = p.eval 0 • S.vac :=
  Module.End.aeval_apply_of_mem_apply_eq_smul
    (by rw [S.L_vac 0 (by norm_num) (by norm_num), zero_smul])

lemma CurrentModule.vac_notMem_pos (h : S.vac ≠ 0) : S.vac ∉ S.pos := by
  rintro ⟨p, hp, hv⟩
  rw [S.aeval_vac] at hv
  exact (smul_ne_zero hp h) hv

/-- The vectors of positive conformal weight. -/
def CurrentModule.plus : Submodule K M := ⨆ d, Submodule.span K {v | S.Mon (d + 1) v}

lemma CurrentModule.plus_le_pos : S.plus ≤ S.pos := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  exact iSup_le fun d => Submodule.span_le.2 fun v hv =>
    S.mem_pos (Nat.cast_ne_zero.2 d.succ_ne_zero) (S.mon_L hv)

lemma CurrentModule.exists_split (u : M) : ∃ c : K, ∃ x ∈ S.plus, u = c • S.vac + x := by
  have h : Submodule.span K {S.vac} ⊔ S.plus = ⊤ := by
    rw [eq_top_iff, ← S.span_mon]
    refine iSup_le fun d => ?_
    cases d with
    | zero =>
      refine le_trans (Submodule.span_mono fun v hv => ?_) le_sup_left
      obtain ⟨-, rfl⟩ | ⟨n, d, A, v', -, h, -⟩ := S.mon_inv hv
      · rfl
      · exact absurd h (by omega)
    | succ d =>
      exact (le_iSup (fun d => Submodule.span K {v | S.Mon (d + 1) v}) d).trans le_sup_right
  have h1 : u ∈ Submodule.span K {S.vac} ⊔ S.plus := by rw [h]; trivial
  obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  exact ⟨c, x, hx, rfl⟩

/-- A subspace that is stable under `L_0` and does not contain the vacuum is in positive weight. -/
lemma CurrentModule.le_plus {N : Submodule K M} (h2 : ∀ u ∈ N, S.L 0 u ∈ N) (h3 : S.vac ∉ N) :
    N ≤ S.plus := by
  intro u hu
  obtain ⟨c, x, hx, rfl⟩ := S.exists_split u
  obtain ⟨p, hp, hpx⟩ := S.plus_le_pos hx
  have hN : ∀ q : Polynomial K, ∀ u ∈ N, Polynomial.aeval (S.L 0) q u ∈ N := fun q u hu => by
    induction q using Polynomial.induction_on' with
    | add q q' h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
      refine N.smul_mem a ?_
      induction n with
      | zero => exact hu
      | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact h2 _ ih
  have h := hN p _ hu
  rw [map_add, map_smul, S.aeval_vac, hpx, add_zero, smul_smul] at h
  by_cases hc : c = 0
  · rwa [hc, zero_smul, zero_add]
  · refine absurd ?_ h3
    have h4 := N.smul_mem (c * p.eval 0)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hp), one_smul] at h4

/-- `L_r` maps the vectors of positive weight to vectors without a component of weight zero. This
is clear from the grading, except for `L_1J_{-1}(A)|0⟩ = J_0(A)|0⟩ = 0`. -/
lemma CurrentModule.L_plus {r : ℤ} (h1 : -1 ≤ r) (h2 : r ≤ 1) : ∀ u ∈ S.plus, S.L r u ∈ S.pos := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have h : S.plus ≤ S.pos.comap (S.L r) := by
    refine iSup_le fun d => Submodule.span_le.2 fun v hv => ?_
    change S.L r v ∈ S.pos
    by_cases hd : ((d : ℤ) + 1 - r) = 0
    · obtain ⟨rfl, rfl⟩ : d = 0 ∧ r = 1 := by omega
      obtain ⟨h, -⟩ | ⟨n, d, A, v', hv', h, rfl⟩ := S.mon_inv hv
      · exact absurd h (by norm_num)
      obtain ⟨rfl, rfl⟩ : d = 0 ∧ n = 0 := by omega
      obtain ⟨-, rfl⟩ | ⟨n, d, B, w, -, h, -⟩ := S.mon_inv hv'
      · rw [S.L_comm 1 h1 h2, S.L_vac 1 h1 h2, map_zero, S.J_vac _ (by norm_num), smul_zero,
          sub_zero]
        exact zero_mem _
      · exact absurd h (by omega)
    · refine S.mem_pos (c := (((d : ℤ) + 1 - r : ℤ) : K)) (Int.cast_ne_zero.2 hd) ?_
      rw [S.L_zero_comm h1 h2, S.mon_L hv, map_smul]
      push_cast
      module
  exact fun u hu => h hu

/-- The subspace `rad` is stable under `L_{-1}`, `L_0` and `L_1`, at every level. -/
lemma CurrentModule.rad_L {r : ℤ} (h1 : -1 ≤ r) (h2 : r ≤ 1) : ∀ u ∈ S.rad, S.L r u ∈ S.rad := by
  have h : S.rad ≤ S.rad.comap (S.L r) := by
    refine sSup_le fun N hN u hu => ?_
    have hv : S.vac ≠ 0 := fun h => hN.2.2 (h ▸ zero_mem N)
    have hle := S.le_plus hN.2.1 hN.2.2
    have key : N ⊔ N.map (S.L r) ≤ S.rad := by
      refine S.le_rad (fun n A u hu => ?_) (fun u hu => ?_) fun hu => ?_
      · obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
        have h3 : S.J n A (S.L r b) = S.L r (S.J n A b) + (n : K) • S.J (n + r) A b := by
          rw [S.L_comm r h1 h2, sub_add_cancel]
        rw [map_add, h3, add_left_comm]
        exact add_mem (Submodule.mem_sup_right ⟨_, hN.1 n A b hb, rfl⟩) (Submodule.mem_sup_left
          (add_mem (hN.1 n A a ha) (N.smul_mem _ (hN.1 _ A b hb))))
      · obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
        rw [map_add, S.L_zero_comm h1 h2]
        have h4 : S.L r b ∈ N.map (S.L r) := ⟨b, hb, rfl⟩
        exact add_mem (Submodule.mem_sup_left (hN.2.1 a ha)) (Submodule.mem_sup_right
          (sub_mem ⟨_, hN.2.1 b hb, rfl⟩ (Submodule.smul_mem _ _ h4)))
      · refine S.vac_notMem_pos hv ?_
        have h5 : N ⊔ N.map (S.L r) ≤ S.pos := by
          refine sup_le (hle.trans S.plus_le_pos) ?_
          rintro _ ⟨b, hb, rfl⟩
          exact S.L_plus h1 h2 b (hle hb)
        exact h5 hu
    exact key (Submodule.mem_sup_right ⟨u, hu, rfl⟩)
  exact fun u hu => h hu

lemma CurrentModule.vac_notMem_rad (h : S.vac ≠ 0) : S.vac ∉ S.rad := by
  have h1 : S.rad ≤ S.pos :=
    sSup_le fun N hN => (S.le_plus hN.2.1 hN.2.2).trans S.plus_le_pos
  exact fun h2 => S.vac_notMem_pos h (h1 h2)

/-- The simple quotient of a vacuum module, for `V^k(g)` the module `L_k(g)`. It is a vacuum module
again: `L_{-1}`, `L_0`, `L_1` descend to it. -/
def CurrentModule.simple : CurrentModule g Φ K (M ⧸ S.rad) k :=
  S.quotient S.rad S.rad_J fun _ h1 h2 => S.rad_L h1 h2

/-- A subspace of the simple quotient that is stable under the modes and `L_0` is 0 or the whole
module. -/
theorem CurrentModule.simple_simple (N : Submodule K (M ⧸ S.rad))
    (h1 : ∀ n A, ∀ u ∈ N, S.simple.J n A u ∈ N) (h2 : ∀ u ∈ N, S.simple.L 0 u ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  by_cases h : S.simple.vac ∈ N
  · exact Or.inr (S.simple.generated N h1 h)
  · refine Or.inl (eq_bot_iff.2 fun u hu => ?_)
    obtain ⟨u, rfl⟩ := S.rad.mkQ_surjective u
    have h3 : N.comap S.rad.mkQ ≤ S.rad := S.le_rad (fun n A u hu => h1 n A _ hu) (fun u hu => by
      have h4 := h2 _ hu
      rwa [simple, S.quotient_L _ _ _ (by norm_num) (by norm_num)] at h4) h
    exact (Submodule.Quotient.mk_eq_zero S.rad).2 (h3 hu)

end Quotient

/-! ### Two levels -/

section Shift

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g]

section Tensor

variable {N N' : Type*} [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N']

/-- The operators `f(u) ⊗ 1 + 1 ⊗ f'(u)` on a tensor product. -/
def tensorMode (f : g →ₗ[K] Module.End K N) (f' : g →ₗ[K] Module.End K N') :
    g →ₗ[K] Module.End K (N ⊗[K] N') where
  toFun u := (f u).rTensor N' + (f' u).lTensor N
  map_add' u v := by
    rw [map_add, map_add, LinearMap.rTensor_add, LinearMap.lTensor_add]; abel
  map_smul' r u := by
    rw [map_smul, map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, ← smul_add]; rfl

lemma tensorMode_tmul (f : g →ₗ[K] Module.End K N) (f' : g →ₗ[K] Module.End K N') (u : g) (x : N)
    (y : N') : tensorMode f f' u (x ⊗ₜ y) = f u x ⊗ₜ y + x ⊗ₜ f' u y := rfl

lemma tensorMode_comm {f₁ f₂ f₃ : g →ₗ[K] Module.End K N} {f₁' f₂' f₃' : g →ₗ[K] Module.End K N'}
    {u w : g} {c c' : K} (h : ∀ x, f₁ u (f₂ w x) = f₂ w (f₁ u x) + f₃ ⁅u, w⁆ x + c • x)
    (h' : ∀ y, f₁' u (f₂' w y) = f₂' w (f₁' u y) + f₃' ⁅u, w⁆ y + c' • y) (z : N ⊗[K] N') :
    tensorMode f₁ f₁' u (tensorMode f₂ f₂' w z) =
      tensorMode f₂ f₂' w (tensorMode f₁ f₁' u z) + tensorMode f₃ f₃' ⁅u, w⁆ z + (c + c') • z := by
  induction z using TensorProduct.inductionOn with
  | add x y h h' => simp only [map_add, h, h', smul_add]; abel
  | tmul x y =>
    simp only [tensorMode_tmul, map_add]
    rw [h, h']
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, add_smul]
    abel

/-- The functional `F` on the second factor. -/
def tensorEval (N : Type*) [AddCommGroup N] [Module K N] (F : N' →ₗ[K] K) : N ⊗[K] N' →ₗ[K] N :=
  TensorProduct.lift (LinearMap.flip ((LinearMap.lsmul K N).comp F))

lemma tensorEval_tmul (F : N' →ₗ[K] K) (x : N) (y : N') : tensorEval N F (x ⊗ₜ y) = F y • x := rfl

lemma tensorEval_mode (F : N' →ₗ[K] K) (f : g →ₗ[K] Module.End K N) (f' : g →ₗ[K] Module.End K N')
    (u : g) (h : ∀ y, F (f' u y) = 0) (z : N ⊗[K] N') :
    tensorEval N F (tensorMode f f' u z) = f u (tensorEval N F z) := by
  induction z using TensorProduct.inductionOn with
  | add x y h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul x y =>
    rw [tensorMode_tmul, map_add, tensorEval_tmul, tensorEval_tmul, tensorEval_tmul, h, zero_smul,
      add_zero, map_smul]

end Tensor

variable {Φ Φ' : LinearMap.BilinForm K g}

/-- The negative modes do not see the level: for two invariant forms on `g` there is a linear map
between the universal vacuum modules that maps the vacuum to the vacuum and commutes with the modes
`u_n`, `n < 0`. It is the map to `V' ⊗ V₂`, where the form of `V₂` is the difference of the two
forms, followed by the functional `(|0⟩, ·)` on `V₂`. This replaces the theorem of Poincaré,
Birkhoff and Witt. -/
theorem loop_shift (hs : ∀ u v, Φ u v = Φ v u) (hi : ∀ u v w, Φ ⁅u, v⁆ w = Φ u ⁅v, w⁆)
    (hs' : ∀ u v, Φ' u v = Φ' v u) (hi' : ∀ u v w, Φ' ⁅u, v⁆ w = Φ' u ⁅v, w⁆) :
    ∃ φ : LoopVac hs hi →ₗ[K] LoopVac hs' hi', φ (VacMod.vac _ _) = VacMod.vac _ _ ∧
      ∀ n, n < 0 → ∀ u x, φ (loopMode hs hi n u x) = loopMode hs' hi' n u (φ x) := by
  have hs₂ : ∀ u v, (Φ - Φ') u v = (Φ - Φ') v u := fun u v => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hs, hs']
  have hi₂ : ∀ u v w, (Φ - Φ') ⁅u, v⁆ w = (Φ - Φ') u ⁅v, w⁆ := fun u v w => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hi, hi']
  have hc : ∀ (m n : ℤ) (u w : g), (if m + n = 0 then (m : K) * Φ u w else 0) =
      (if m + n = 0 then (m : K) * Φ' u w else 0) +
        if m + n = 0 then (m : K) * (Φ - Φ') u w else 0 := fun m n u w => by
    split_ifs
    · rw [LinearMap.sub_apply, LinearMap.sub_apply]; ring
    · rw [add_zero]
  obtain ⟨ψ, p1, p2⟩ := loop_lift hs hi
    (fun n => tensorMode (loopMode hs' hi' n) (loopMode hs₂ hi₂ n))
    (VacMod.vac _ _ ⊗ₜ VacMod.vac _ _)
    (fun m n u w x => by
      rw [hc]
      exact tensorMode_comm (loopMode_comm hs' hi' m n u w) (loopMode_comm hs₂ hi₂ m n u w) x)
    (fun n hn u => by
      rw [tensorMode_tmul, loopMode_vac _ _ hn, loopMode_vac _ _ hn, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero])
  obtain ⟨F, f1, f2⟩ := loop_form hs₂ hi₂
  refine ⟨tensorEval _ (F (VacMod.vac _ _)) ∘ₗ ψ, ?_, fun n hn u x => ?_⟩
  · rw [LinearMap.comp_apply, p1, tensorEval_tmul, f1, one_smul]
  · rw [LinearMap.comp_apply, p2, LinearMap.comp_apply]
    refine tensorEval_mode _ _ _ u (fun y => ?_) _
    have h := f2 (-n) u (VacMod.vac _ _) y
    rw [neg_neg, loopMode_vac _ _ (by omega), map_zero, LinearMap.zero_apply, eq_comm,
      neg_eq_zero] at h
    exact h

end Shift

/-! ### The universal module -/

section Universal

variable {g : Type*} [LieRing g] [LieAlgebra ℝ g] {Φ : LinearMap.BilinForm ℝ g}
  (K : Type*) [Field K] [Algebra ℝ K] (k : K)

/-- The form `kΦ` on `K ⊗ g`. -/
def scaledForm (Φ : LinearMap.BilinForm ℝ g) : LinearMap.BilinForm K (K ⊗[ℝ] g) :=
  k • LinearMap.BilinForm.baseChange K Φ

lemma scaledForm_tmul (a b : K) (p q : g) :
    scaledForm K k Φ (a ⊗ₜ p) (b ⊗ₜ q) = k * (Φ p q • (a * b)) := rfl

lemma scaledForm_symm (hs : ∀ x y, Φ x y = Φ y x) (u v : K ⊗[ℝ] g) :
    scaledForm K k Φ u v = scaledForm K k Φ v u := by
  induction u using TensorProduct.inductionOn with
  | add u u' h h' => rw [map_add, LinearMap.add_apply, h, h', map_add]
  | tmul a p =>
    induction v using TensorProduct.inductionOn with
    | add v v' h h' => rw [map_add, h, h', map_add, LinearMap.add_apply]
    | tmul b q => rw [scaledForm_tmul, scaledForm_tmul, hs, mul_comm b a]

lemma scaledForm_inv (hi : ∀ A B C : g, Φ ⁅A, B⁆ C = Φ A ⁅B, C⁆) (u v w : K ⊗[ℝ] g) :
    scaledForm K k Φ ⁅u, v⁆ w = scaledForm K k Φ u ⁅v, w⁆ := by
  induction u using TensorProduct.inductionOn with
  | add u u' h h' => rw [add_lie, map_add, LinearMap.add_apply, h, h', map_add, LinearMap.add_apply]
  | tmul a p =>
    induction v using TensorProduct.inductionOn with
    | add v v' h h' => rw [lie_add, map_add, LinearMap.add_apply, h, h', add_lie, map_add]
    | tmul b q =>
      induction w using TensorProduct.inductionOn with
      | add w w' h h' => rw [map_add, h, h', lie_add, map_add]
      | tmul c r =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
          scaledForm_tmul, scaledForm_tmul, hi, mul_assoc a b c]

variable (hs : ∀ x y, Φ x y = Φ y x) (hi : ∀ A B C : g, Φ ⁅A, B⁆ C = Φ A ⁅B, C⁆)

/-- The universal vacuum module `V^k(g)` of the affine algebra of `g` for the form `Φ`. It is given
by generators and relations. -/
def VkOf : Type _ := LoopVac (scaledForm_symm K k hs) (scaledForm_inv K k hi)

instance : AddCommGroup (VkOf K k hs hi) :=
  inferInstanceAs (AddCommGroup (LoopVac (scaledForm_symm K k hs) (scaledForm_inv K k hi)))

instance : Module K (VkOf K k hs hi) :=
  inferInstanceAs (Module K (LoopVac (scaledForm_symm K k hs) (scaledForm_inv K k hi)))

instance : Module ℝ (VkOf K k hs hi) := Module.compHom _ (algebraMap ℝ K)

instance : IsScalarTower ℝ K (VkOf K k hs hi) :=
  ⟨fun r a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

/-- The modes of `V^k(g)`. -/
def vacMode (n : ℤ) : K ⊗[ℝ] g →ₗ[K] Module.End K (VkOf K k hs hi) :=
  loopMode (scaledForm_symm K k hs) (scaledForm_inv K k hi) n

lemma vacMode_comm (m n : ℤ) (p q : g) (x : VkOf K k hs hi) :
    vacMode K k hs hi m (1 ⊗ₜ p) (vacMode K k hs hi n (1 ⊗ₜ q) x) =
      vacMode K k hs hi n (1 ⊗ₜ q) (vacMode K k hs hi m (1 ⊗ₜ p) x) +
        vacMode K k hs hi (m + n) (1 ⊗ₜ ⁅p, q⁆) x +
          if m + n = 0 then ((m : K) * k) • Φ p q • x else 0 := by
  refine (loopMode_comm (scaledForm_symm K k hs) (scaledForm_inv K k hi) m n (1 ⊗ₜ p) (1 ⊗ₜ q)
    x).trans ?_
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, scaledForm_tmul, one_mul]
  refine congrArg₂ (· + ·) rfl ?_
  split_ifs
  · have h : ∀ (r : ℝ) (u : VkOf K k hs hi),
        ((m : K) * (k * (r • (1 : K)))) • u = ((m : K) * k) • r • u := fun r u => by
      rw [← algebraMap_smul K r u, smul_smul, Algebra.smul_def, mul_one, mul_assoc]
    exact h _ x
  · exact zero_smul K _

lemma vacMode_generated (N : Submodule K (VkOf K k hs hi))
    (hN : ∀ n p, ∀ x ∈ N, vacMode K k hs hi n (1 ⊗ₜ p) x ∈ N) (h0 : VacMod.vac _ _ ∈ N) :
    N = ⊤ := by
  have key : ∀ n u, ∀ x ∈ N, vacMode K k hs hi n u x ∈ N := fun n u x hx => by
    induction u using TensorProduct.inductionOn with
    | add u v h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
    | tmul a p =>
      rw [show (a ⊗ₜ[ℝ] p : K ⊗[ℝ] g) = a • (1 ⊗ₜ p) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply]
      exact N.smul_mem a (hN n p x hx)
  exact loop_generated _ _ N key h0

private lemma exists_L (r : ℤ) : ∃ D : Module.End K (VkOf K k hs hi), -1 ≤ r → r ≤ 1 →
    D (VacMod.vac _ _) = 0 ∧ ∀ n u x, D (vacMode K k hs hi n u x) =
      vacMode K k hs hi n u (D x) - (n : K) • vacMode K k hs hi (n + r) u x := by
  by_cases hr : -1 ≤ r
  · obtain ⟨D, h⟩ := loop_virasoro (scaledForm_symm K k hs) (scaledForm_inv K k hi) hr
    exact ⟨D, fun _ _ => h⟩
  · exact ⟨0, fun h => absurd h hr⟩

/-- `V^k(g)` as a vacuum module: the hypotheses of `CurrentModule` hold for it, at every level. -/
def currentUniv : CurrentModule g Φ K (VkOf K k hs hi) k where
  J n :=
    { toFun := fun p => vacMode K k hs hi n (1 ⊗ₜ p)
      map_add' := fun p q => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r p => by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K r (1 ⊗ₜ[ℝ] p : K ⊗[ℝ] g), map_smul]
        rfl }
  vac := VacMod.vac _ _
  comm := vacMode_comm K k hs hi
  J_vac _ hn _ := loopMode_vac _ _ hn _
  generated := vacMode_generated K k hs hi
  L r := (exists_L K k hs hi r).choose
  L_vac r h1 h2 := ((exists_L K k hs hi r).choose_spec h1 h2).1
  L_comm r h1 h2 n p x := ((exists_L K k hs hi r).choose_spec h1 h2).2 n (1 ⊗ₜ p) x

/-- `V^k(g)` and its simple quotient are not zero. -/
theorem currentUniv_vac :
    (currentUniv K k hs hi).vac ≠ 0 ∧ (currentUniv K k hs hi).simple.vac ≠ 0 := by
  have h : (currentUniv K k hs hi).vac ≠ 0 := fun h => by
    obtain ⟨F, hF, -⟩ := loop_form (scaledForm_symm K k hs) (scaledForm_inv K k hi)
    refine one_ne_zero (α := K) (hF.symm.trans ?_)
    exact (congrArg (fun x => F x _) h).trans (LinearMap.congr_fun (map_zero F) _)
  exact ⟨h, fun h1 => (currentUniv K k hs hi).vac_notMem_rad h
    ((Submodule.Quotient.mk_eq_zero _).1 h1)⟩

/-- `T = Σ_a J_{-1}(e_a)J_{-1}(e_a)|0⟩` is not 0 in `V^k(g)` if it is not 0 in `V^{k'}(g)`. -/
theorem suga_ne_zero_of (k' : K) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ g)
    (h : (currentUniv K k' hs hi).suga b ≠ 0) : (currentUniv K k hs hi).suga b ≠ 0 := by
  obtain ⟨φ, h1, h2⟩ := loop_shift (scaledForm_symm K k hs) (scaledForm_inv K k hi)
    (scaledForm_symm K k' hs) (scaledForm_inv K k' hi)
  intro h0
  have h3 : φ ((currentUniv K k hs hi).suga b) = (currentUniv K k' hs hi).suga b := by
    refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (h2 (-1) (by norm_num) _ _).trans ?_
    refine congrArg (loopMode (scaledForm_symm K k' hs) (scaledForm_inv K k' hi) (-1)
      (1 ⊗ₜ b i)) ?_
    exact (h2 (-1) (by norm_num) _ _).trans (congrArg (loopMode (scaledForm_symm K k' hs)
      (scaledForm_inv K k' hi) (-1) (1 ⊗ₜ b i)) h1)
  exact h (h3.symm.trans ((congrArg φ h0).trans (map_zero φ)))

end Universal

end

end Albert27
