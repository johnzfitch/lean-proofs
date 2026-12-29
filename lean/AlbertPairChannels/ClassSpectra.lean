/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.14, Theorem 6.15(3), Corollary 6.17, Theorem 6.25 and Corollary 6.27: the spectrum
of the compact factor on `J`.

By Theorem 6.15 the compact factor of a pair is conjugate to the action of an element `W` of
`SU(3)` on `J = H₃(ℂ) ⊕ M₃(ℂ)`, `y ↦ W y W*` and `m ↦ W̄ m`. For diagonal `W` with the entries
`w₁, w₂, w₃` this operator is the identity on the three real diagonal entries and multiplies three
complex coordinates by `w_i w̄_j` and nine complex coordinates by `w̄_k`. The characteristic
polynomial, the trace, the determinant of `1 + 𝒰` and the dimension of the fixed space are read
off from this. Everything holds for every pair of `Ω × Ω`, not only for the generic ones.
-/
import AlbertPairChannels.PairFactor
import AlbertPairChannels.ModelSpectrum
import AlbertPairChannels.Torus

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

/-! ### The model -/

/-- The automorphism as an endomorphism of the real vector space `J`. -/
def F4.toEnd (g : F4) : Module.End ℝ J := g.1.toLinearMap

lemma F4.toEnd_apply (g : F4) (x : J) : F4.toEnd g x = g x := rfl

lemma F4.toEnd_mul (g h : F4) : F4.toEnd (g * h) = F4.toEnd g * F4.toEnd h := rfl

lemma F4.toEnd_one : F4.toEnd 1 = 1 := rfl

lemma F4.toEnd_pow (g : F4) (m : ℕ) : F4.toEnd (g ^ m) = F4.toEnd g ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, F4.toEnd_mul, ih]

/-- The coordinates of an element of `J`. -/
noncomputable def modE : J ≃ₗ[ℝ] Mod27 where
  toFun x := (x.dg, Sum.elim (fun k => ocz (x.en k)) fun p => ocv (x.en p.1) p.2)
  map_add' x y := by
    refine Prod.ext (funext (J.dg_add x y)) (funext fun i => ?_)
    rcases i with k | p
    · change ocz ((x + y).en k) = _
      rw [J.en_add, ocz_add]; rfl
    · change ocv ((x + y).en p.1) p.2 = _
      rw [J.en_add, ocv_add]; rfl
  map_smul' r x := by
    refine Prod.ext (funext (J.dg_smul r x)) (funext fun i => ?_)
    rcases i with k | p
    · change ocz ((r • x).en k) = _
      rw [J.en_smul, ocz_smul]; rfl
    · change ocv ((r • x).en p.1) p.2 = _
      rw [J.en_smul, ocv_smul]; rfl
  invFun p := J.mk p.1 fun k => oc (p.2 (Sum.inl k)) fun l => p.2 (Sum.inr (k, l))
  left_inv x := by
    refine J.ext (fun k => by rw [dg_mk]) fun k => ?_
    rw [en_mk]; exact oc_eta _
  right_inv p := by
    refine Prod.ext (dg_mk _ _) (funext fun i => ?_)
    rcases i with k | q
    · change ocz ((J.mk _ _).en k) = _
      rw [en_mk, ocz_oc]
    · change ocv ((J.mk _ _).en q.1) q.2 = _
      rw [en_mk, ocv_oc]

lemma hasSpec_dS (w : Fin 3 → ℂ) (h : IsTor w) : HasSpec (F4.toEnd (act (dS w h, 1))) w := by
  refine ⟨modE, LinearMap.ext fun x => ?_⟩
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, ← LinearEquiv.symm_apply_eq,
    LinearEquiv.symm_symm]
  have e1 : ((1 : SU3) : M3)ᴴ = 1 := conjTranspose_one
  have h1 : act (dS w h, 1) x = phi (diagonal w * yp x * (diagonal w)ᴴ) +
      psi (cj (diagonal w) * mp x) := by
    rw [act_apply, e1, mul_one]; rfl
  rw [F4.toEnd_apply, h1]
  have h2 : cj (diagonal w) = diagonal fun k => conj (w k) := by
    rw [cj, diagonal_map (map_zero _)]
  rw [h2, diagonal_conjTranspose]
  refine Prod.ext (funext fun k => ?_) (funext fun i => ?_)
  · change (phi _ + psi _ : J).dg k = x.dg k
    rw [J.dg_add, dg_phi, dg_psi, add_zero, mul_diagonal, diagonal_mul]
    have h3 : yp x k k = (x.dg k : ℂ) := by fin_cases k <;> rfl
    have h4 : w k * yp x k k * star w k = yp x k k * (w k * conj (w k)) := by
      change w k * yp x k k * conj (w k) = _
      ring
    rw [h4, h.1, mul_one, h3, Complex.ofReal_re]
  · rcases i with k | p
    · change ocz ((phi _ + psi _ : J).en k) = w (k + 1) * conj (w (k + 2)) * ocz (x.en k)
      rw [J.en_add, en_phi, en_psi, oc_add, ocz_oc, add_zero, mul_diagonal, diagonal_mul]
      have h3 : yp x (k + 1) (k + 2) = ocz (x.en k) := by fin_cases k <;> rfl
      rw [h3]
      change _ * _ * conj (w (k + 2)) = _
      ring
    · change ocv ((phi _ + psi _ : J).en p.1) p.2 = conj (w p.1) * ocv (x.en p.1) p.2
      rw [J.en_add, en_phi, en_psi, oc_add, ocv_oc, zero_add, diagonal_mul]
      rfl

lemma HasSpec.conj {u : F4} {w : Fin 3 → ℂ} (h : HasSpec (F4.toEnd u) w) (g : F4) :
    HasSpec (F4.toEnd (g * u * g⁻¹)) w := by
  obtain ⟨e, he⟩ := h
  refine ⟨g⁻¹.1.trans e, LinearMap.ext fun x => ?_⟩
  have h1 := LinearMap.congr_fun he (g⁻¹ x)
  rw [LinearEquiv.conj_apply_apply] at h1 ⊢
  change g (u (g⁻¹ x)) = g⁻¹.1.symm (e.symm _)
  have h2 : u (g⁻¹ x) = e.symm (modA (cf w) (e (g⁻¹ x))) := h1
  rw [h2]
  rfl

/-- The operator `y ↦ W y W*`, `m ↦ W̄ m` has the spectrum belonging to the eigenvalues of
`W`. -/
theorem IsEig.hasSpec {W : SU3} {w : Fin 3 → ℂ} (hw : IsEig W w) :
    HasSpec (F4.toEnd (act (W, 1))) w := by
  obtain ⟨h, V, rfl⟩ := hw.exists_conj
  have h1 := (hasSpec_dS w h).conj (act (V, 1))
  rw [← map_inv, ← map_mul, ← map_mul] at h1
  simpa using h1


end AlbertPairChannels
