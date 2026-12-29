/-
"Three Models, One Forcing", Definition 6.4 and the end of the proof of Theorem 4.2: the line of
Whittaker functions of a given `K̃`-type for the character `ψ_n`, `n ≠ 0`.

A function on `Mp₂(ℝ)` that transforms by `ψ_n` under `Ñ` from the left and by a `K̃`-type from the
right is determined by its values on `Ã`. If it is an eigenfunction of the Casimir operator and has
moderate growth at the cusp, it is a multiple of one Whittaker function (`nMode_iff`). The Jacquet
integral `𝒥_n v_{s,k}` spans this line where its constant (N-C) is not zero.
-/
import ThreeModels.Jacquet
import ThreeModels.WhittakerUnique

namespace ThreeModels

open Complex Set Filter Topology Asymptotics
open UpperHalfPlane hiding I I_re I_im re im re_add_im

/-- **Definition 6.4, the signed Whittaker line** for `ψ_n`, the `K̃`-type `k = m/2` and the
parameter `s`: the multiples of `e^{2πinx} e^{ikθ} W_{sgn(n)k/2,s-1/2}(4π|n|y)`. The paper has
`s = 1/2 + iξ`. -/
def whitLine (s : ℂ) (m : ℤ) (n : ℝ) : Submodule ℂ (Mp → ℂ) where
  carrier := {F | ∃ C : ℂ, ∀ (x y : ℝ) (hy : 0 < y) (θ : ℝ),
    F (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) = C * (exp (2 * Real.pi * n * x * I) *
      exp (((m / 2 : ℝ) : ℂ) * θ * I) *
        whittaker (kap (m / 2) n) (s - 1 / 2) (4 * Real.pi * |n| * y))}
  add_mem' := by
    rintro F G ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x y hy θ => by rw [Pi.add_apply, hC, hD]; ring⟩
  zero_mem' := ⟨0, fun x y hy θ => by simp⟩
  smul_mem' := by
    rintro c F ⟨C, hC⟩
    exact ⟨c * C, fun x y hy θ => by rw [Pi.smul_apply, hC, smul_eq_mul]; ring⟩

lemma ext_iwasawa {F G : Mp → ℂ} (h : ∀ (x y : ℝ) (hy : 0 < y) (θ : ℝ),
    F (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) = G (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ)) : F = G := by
  funext g
  obtain ⟨θ, hθ⟩ := Mp.iwasawa g
  rw [hθ]
  exact h _ _ _ _

lemma whitVec_mem (n : ℝ) (s : ℂ) (m : ℤ) : whitVec n s m ∈ whitLine s m n :=
  ⟨jacquetConst n s (m / 2), fun x y hy θ => by rw [whitVec_nak]; ring⟩

/-- The line is spanned by `whitVec` where the constant (N-C) is not zero. -/
theorem whitLine_eq_span {n : ℝ} {s : ℂ} {m : ℤ} (h : jacquetConst n s (m / 2) ≠ 0) :
    whitLine s m n = Submodule.span ℂ {whitVec n s m} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 (whitVec_mem n s m))
  rintro F ⟨C, hC⟩
  refine Submodule.mem_span_singleton.2 ⟨C / jacquetConst n s (m / 2), ?_⟩
  refine ext_iwasawa fun x y hy θ => ?_
  rw [Pi.smul_apply, whitVec_nak, hC, smul_eq_mul]
  field_simp

/-- **Definition 6.4 on the unitary axis**: for half-integers `k = m/2`, `m` odd, and `n ≠ 0` the
line is spanned by the value at `s = 1/2 + iξ` of the continuation of `𝒥_n v_{s,k}`. -/
theorem whitLine_unitary {n : ℝ} (hn : n ≠ 0) (ξ : ℝ) {m : ℤ} (hm : Odd m) :
    whitLine (1 / 2 + ξ * I) m n = Submodule.span ℂ {whitVec n (1 / 2 + ξ * I) m} :=
  whitLine_eq_span (jacquetConst_unitary_ne_zero hn ξ hm)

/-- **The end of the proof of Theorem 4.2**: for `Re s > 1/2` and `n ≠ 0` the Jacquet integral of
`v_{s,k}`, `k = m/2`, spans the line, if the constant (N-C) is not zero. -/
theorem whitLine_jacquet {n : ℝ} (hn : n ≠ 0) {s : ℂ} (hs : 1 / 2 < s.re) {m : ℤ}
    (h : jacquetConst n s (m / 2) ≠ 0) :
    whitLine s m n = Submodule.span ℂ {jacquet n (vec s m)} := by
  rw [whitLine_eq_span h, funext fun g => jacquet_vec hs m hn g]
  rfl

/-- **The proof of Theorem 4.2, uniqueness.** Let `n ≠ 0` and let `F` be a function on `Mp₂(ℝ)` with
`F(ñ(x)g) = e^{2πinx} F(g)` and of right `K̃`-type `k = m/2`. Let `w(y) = F(ã(y))` be twice
differentiable, with `w(y) = O(y^N)` for `y → ∞`, for some `N`, and let `e^{2πinx} w(y)` be an
eigenfunction of `Δ_k` with the eigenvalue `s(1-s)`. Then `F` is in the line `whitLine s m n`. -/
theorem whittaker_model_unique {n : ℝ} (hn : n ≠ 0) (s : ℂ) (m : ℤ) {F : Mp → ℂ}
    (h1 : ∀ (x : ℝ) (g : Mp), F (Mp.nUp x * g) = exp (2 * Real.pi * n * x * I) * F g)
    (h2 : RightType (m / 2) F) {w w' w'' : ℝ → ℂ} (hw : ∀ y (hy : 0 < y), F (Mp.aUp y hy) = w y)
    (d1 : ∀ y, 0 < y → HasDerivAt w (w' y) y) (d2 : ∀ y, 0 < y → HasDerivAt w' (w'' y) y) {N : ℝ}
    (hN : w =O[atTop] fun y : ℝ => y ^ N) (hE : ∀ z : ℂ, 0 < z.im →
      laplacian (m / 2) (nMode n w) z = s * (1 - s) * nMode n w z) : F ∈ whitLine s m n := by
  obtain ⟨c, hc⟩ := (nMode_iff (m / 2) s hn d1 d2 hN).1 hE
  refine ⟨c, fun x y hy θ => ?_⟩
  rw [h2, h1, hw y hy, hc y hy]
  ring

end ThreeModels
