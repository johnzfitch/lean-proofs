# Three Models, One Forcing: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`three-models-one-forcing`](https://github.com/johnzfitch/three-models-one-forcing). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Section 2.1, the group `Mp₂(ℝ)`

An element is a pair `(γ, j̃)` with `γ ∈ SL₂(ℝ)` and one of the two holomorphic square roots of `cτ+d`. The cover is the non-trivial double cover of `SL₂(ℝ)`. (The two components of the structure `Mp` and its group law are in `Metaplectic.lean`.)

```lean
-- Metaplectic.lean
noncomputable def jac (γ : SL(2, ℝ)) (τ : ℍ) : ℂ := (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)

@[ext]
structure Mp where
  /-- The matrix `γ`. -/
  mat : SL(2, ℝ)
  /-- The square root `j̃(γ̃, ·)`. -/
  root : ℍ → ℂ
  holo : MDiff root
  sq : ∀ τ, root τ ^ 2 = jac mat τ

noncomputable def Mp.proj : Mp →* SL(2, ℝ) where
  toFun := mat
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def Mp.eps : Mp :=
  ⟨1, fun _ => -1, mdifferentiable_const, fun τ => by rw [jac_one]; ring⟩

theorem Mp.proj_eq_one_iff (g : Mp) : proj g = 1 ↔ g = 1 ∨ g = eps

theorem Mp.proj_surjective : Function.Surjective proj

theorem Mp.not_split : ¬ ∃ s : SL(2, ℝ) →* Mp, ∀ γ, proj (s γ) = γ
```

## Section 2.1, the slash action

`(f|_k γ̃)(τ) = j̃(γ̃,τ)^{-2k} f(γτ)`; for `k ∈ ½ℤ`, `k ∉ ℤ`, it does not descend to `SL₂(ℝ)`.

```lean
-- SlashAction.lean
noncomputable def slash (m : ℤ) (g : Mp) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  g.root τ ^ (-m) * f (g.mat • τ)

theorem slash_mul (m : ℤ) (g h : Mp) (f : ℍ → ℂ) :
    slash m (g * h) f = slash m h (slash m g f)

theorem slash_eps (m : ℤ) (f : ℍ → ℂ) : slash m Mp.eps f = fun τ => (-1) ^ m * f τ

theorem slash_not_descend {m : ℤ} (hm : Odd m) :
    (∀ f : ℍ → ℂ, slash m Mp.eps f = fun τ => -f τ) ∧
    ¬ ∃ A : SL(2, ℝ) → (ℍ → ℂ) → ℍ → ℂ, ∀ (g : Mp) (f : ℍ → ℂ), slash m g f = A (Mp.proj g) f

theorem slash_descends {m : ℤ} (hm : Even m) {g h : Mp} (hgh : g.mat = h.mat) (f : ℍ → ℂ) :
    slash m g f = slash m h f
```

## Section 2.2, the Iwasawa decomposition

`γ = n_x a_y k_θ` uniquely; `N` and `A` lift, and `K` lifts to a double cover.

```lean
-- Metaplectic.lean
noncomputable def Mp.nMat (x : ℝ) : SL(2, ℝ) := ⟨!![1, x; 0, 1], by simp⟩

noncomputable def Mp.aMat (y : ℝ) (hy : 0 < y) : SL(2, ℝ) := ⟨!![√y, 0; 0, 1 / √y], by
  simp [mul_inv_cancel₀ (Real.sqrt_pos.2 hy).ne']⟩

noncomputable def Mp.kMat (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq θ]⟩

noncomputable def Mp.nUp (x : ℝ) : Mp :=
  ⟨nMat x, fun _ => 1, mdifferentiable_const, fun τ => by rw [jac_nMat, one_pow]⟩

noncomputable def Mp.aUp (y : ℝ) (hy : 0 < y) : Mp :=
  ⟨aMat y hy, fun _ => (y ^ (-1 / 4 : ℝ) : ℝ), mdifferentiable_const, fun τ => by
    rw [jac_aMat, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hy.le]
    norm_num⟩

noncomputable def Mp.kUp (θ : ℝ) : Mp :=
  ⟨kMat θ, fun τ => exp (-(θ / 2) * I) *
    (exp (θ * I) * (Real.cos θ - τ * Real.sin θ)) ^ (1 / 2 : ℂ), by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h : MDiff (fun τ : ℍ => exp (θ * I) * (Real.cos θ - τ * Real.sin θ)) := by
      have h1 := (mdiff_jac (kMat θ)).const_smul (exp (θ * I))
      have h2 : (fun τ : ℍ => exp (θ * I) * (Real.cos θ - τ * Real.sin θ)) =
          exp (θ * I) • jac (kMat θ) := by
        funext τ; simp [jac_kMat]
      rw [h2]; exact h1
    exact ((UpperHalfPlane.mdifferentiable_iff.1 h).cpow (differentiableOn_const _)
      fun z _ => kRoot_mem θ _).const_mul _, fun τ => by
    rw [jac_kMat, mul_pow, ← cpow_nat_mul, ← exp_nat_mul]
    norm_num
    rw [← mul_assoc, ← exp_add]
    ring_nf
    simp⟩

theorem Mp.nUp_add (x t : ℝ) : nUp (x + t) = nUp x * nUp t

theorem Mp.aUp_mul {y r : ℝ} (hy : 0 < y) (hr : 0 < r) :
    aUp (y * r) (mul_pos hy hr) = aUp y hy * aUp r hr

theorem Mp.kUp_add (θ φ : ℝ) : kUp (θ + φ) = kUp θ * kUp φ

theorem Mp.kUp_two_pi : kUp (2 * Real.pi) = eps

theorem Mp.iwasawa (g : Mp) : ∃ θ : ℝ,
    g = nUp (g.mat • 𝐢 : ℍ).re * aUp (g.mat • 𝐢 : ℍ).im (g.mat • 𝐢 : ℍ).im_pos * kUp θ

theorem Mp.iwasawa_unique {x x' y y' θ θ' : ℝ} (hy : 0 < y) (hy' : 0 < y')
    (h : nUp x * aUp y hy * kUp θ = nUp x' * aUp y' hy' * kUp θ') :
    x = x' ∧ y = y' ∧ ∃ n : ℤ, θ = θ' + n * (4 * Real.pi)
```

## Section 2.3, the principal series

`π_{s,k}` is induced from the character with parameter `s` on `A` and `k` on the centralizer of `A` in `K̃`; its `K`-types are `k + 2ℤ`.

```lean
-- Reducible.lean
def InPS (s : ℂ) (k : ℝ) (v : Mp → ℂ) : Prop :=
  InI s v ∧ ∀ g, v (Mp.kUp Real.pi * g) = exp (Real.pi * k * I) * v g

def KFinite (v : Mp → ℂ) : Prop := v ∈ Submodule.span ℂ {f : Mp → ℂ | ∃ k : ℝ, RightType k f}

theorem vec_inPS_iff (s : ℂ) (m m' : ℤ) :
    InPS s (m / 2) (vec s m') ↔ ∃ j : ℤ, m' = m + 4 * j

theorem kFinite_inPS (s : ℂ) (m : ℤ) :
    {v | InPS s (m / 2) v ∧ KFinite v} =
      (Submodule.span ℂ (range fun j : ℤ => vec s (m + 4 * j)) : Set (Mp → ℂ))
```

## Section 2.3, equation (1), the model on the line

`(π_{s,k}(γ̃)f)(x) = j̃(γ̃,x)^{-2k} |j(γ,x)|^{-2s+k} f(γx)`. The multiplier has modulus `|j(γ,x)|^{-2 Re s}`; the action is a right action, unitary on `L²(ℝ)` for `Re s = 1/2`, and turned into a left action by the anti-automorphism over `(a,b;c,d) ↦ (d,b;c,a)`, which fixes `N` and `K̃`, it is the induced representation. Here `k = m/2`, and `j̃(γ̃,x)` is the boundary value of the square root.

```lean
-- LineModel.lean
def Mp.lj (g : Mp) (x : ℝ) : ℝ := g.mat 1 0 * x + g.mat 1 1

noncomputable def Mp.mob (g : Mp) (x : ℝ) : ℝ := (g.mat 0 0 * x + g.mat 0 1) / g.lj x

noncomputable def Mp.bd (g : Mp) (x : ℝ) : ℂ :=
  extendFrom {z : ℂ | 0 < z.im} (g.root ∘ ofComplex) x

theorem Mp.bd_sq (g : Mp) {x : ℝ} (hx : g.lj x ≠ 0) : g.bd x ^ 2 = g.lj x

theorem Mp.bd_mul (g h : Mp) {x : ℝ} (hx : h.lj x ≠ 0) (hx' : (g * h).lj x ≠ 0) :
    (g * h).bd x = g.bd (h.mob x) * h.bd x

noncomputable def line (s : ℂ) (m : ℤ) (g : Mp) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  g.bd x ^ (-m) * ((|g.lj x| : ℝ) : ℂ) ^ (-2 * s + m / 2) * f (g.mob x)

theorem norm_line (s : ℂ) (m : ℤ) (g : Mp) (f : ℝ → ℂ) {x : ℝ} (hx : g.lj x ≠ 0) :
    ‖line s m g f x‖ = |g.lj x| ^ (-2 * s.re) * ‖f (g.mob x)‖

theorem line_mul (s : ℂ) (m : ℤ) (g h : Mp) (f : ℝ → ℂ) {x : ℝ} (hx : h.lj x ≠ 0)
    (hx' : (g * h).lj x ≠ 0) : line s m (g * h) f x = line s m h (line s m g f) x

theorem line_one (s : ℂ) (m : ℤ) (f : ℝ → ℂ) : line s m 1 f = f

theorem memLp_line {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) (g : Mp) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (line s m g f) 2 volume ∧ eLpNorm (line s m g f) 2 volume = eLpNorm f 2 volume

noncomputable def lineRep {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) : Mp →* (L2R →ₗᵢ[ℂ] L2R) where
  toFun g :=
    { toFun := fun f => (memLp_line hs m g⁻¹ (Lp.memLp f)).1.toLp _
      map_add' := fun f f' => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp (f + f'))).1,
          MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp f)).1,
          MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp f')).1,
          Lp.coeFn_add ((memLp_line hs m g⁻¹ (Lp.memLp f)).1.toLp _)
            ((memLp_line hs m g⁻¹ (Lp.memLp f')).1.toLp _),
          line_congr s m g⁻¹ (Lp.coeFn_add f f')] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5]
        simp only [line, Pi.add_apply]; ring
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp (c • f))).1,
          MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp f)).1,
          Lp.coeFn_smul c ((memLp_line hs m g⁻¹ (Lp.memLp f)).1.toLp _),
          line_congr s m g⁻¹ (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4]
        simp only [line, Pi.smul_apply, smul_eq_mul]; ring
      norm_map' := fun f => by
        change ‖(memLp_line hs m g⁻¹ (Lp.memLp f)).1.toLp _‖ = ‖f‖
        rw [Lp.norm_toLp, (memLp_line hs m g⁻¹ (Lp.memLp f)).2, Lp.norm_def] }
  map_one' := by
    ext f : 1
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_line hs m (1 : Mp)⁻¹ (Lp.memLp f)).1] with x h1
    refine h1.trans ?_
    rw [inv_one, line_one]; rfl
  map_mul' g h := by
    ext f : 1
    refine Lp.ext ?_
    have e := line_congr s m g⁻¹ (MemLp.coeFn_toLp (memLp_line hs m h⁻¹ (Lp.memLp f)).1)
    filter_upwards [MemLp.coeFn_toLp (memLp_line hs m (g * h)⁻¹ (Lp.memLp f)).1,
      MemLp.coeFn_toLp (memLp_line hs m g⁻¹ (Lp.memLp
        ((memLp_line hs m h⁻¹ (Lp.memLp f)).1.toLp _))).1, e, g⁻¹.ae_lj, (h⁻¹ * g⁻¹).ae_lj]
      with x h1 h2 h3 h4 h5
    refine h1.trans ?_
    rw [mul_inv_rev, line_mul s m _ _ _ h4 h5]
    exact (h2.trans h3).symm

theorem lineRep_ae {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) (g : Mp) (f : L2R) :
    lineRep hs m g f =ᵐ[volume] line s m g⁻¹ f

theorem InPS.parabolic {s : ℂ} {m : ℤ} {v : Mp → ℂ} (hv : InPS s (m / 2) v) {q : Mp}
    (h0 : q.mat 1 0 = 0) (g : Mp) : v (q * g) =
      q.root 𝐢 ^ (-m) * ((|q.mat 1 1| : ℝ) : ℂ) ^ (-2 * s + m / 2) * v g

lemma Mp.mat_flip_inv (h : Mp) : ((Mp.flip h⁻¹).mat : Matrix (Fin 2) (Fin 2) ℝ) =
    !![h.mat 1 1, h.mat 0 1; h.mat 1 0, h.mat 0 0]

theorem line_eq_induced {s : ℂ} {m : ℤ} {v : Mp → ℂ} (hv : InPS s (m / 2) v) (h : Mp) {x : ℝ}
    (hx : (Mp.flip h⁻¹).lj x ≠ 0) :
    v (Mp.wUp * Mp.nUp x * h) =
      line s m (Mp.flip h⁻¹) (fun u => v (Mp.wUp * Mp.nUp u)) x

theorem line_kUp (s : ℂ) {m m' : ℤ} (hm : ∃ j : ℤ, m' = m + 4 * j) (θ : ℝ) {x : ℝ}
    (hx : (Mp.kUp θ).lj x ≠ 0) :
    line s m (Mp.kUp θ) (fun u => vec s m' (Mp.wUp * Mp.nUp u)) x =
      exp (((m' / 2 : ℝ) : ℂ) * θ * I) * vec s m' (Mp.wUp * Mp.nUp x)
```

## Section 2.3, the left actions and their `K`-types

The anti-automorphism over `(a,b;c,d) ↦ (d,b;c,a)`, in Lean `g ↦ (Mp.flip g)⁻¹`, turns (1) and the slash action into left actions and keeps the `K`-types; `γ̃ ↦ γ̃^{-1}` changes their signs. For (1) see `line_eq_induced` and `line_kUp` above.

```lean
-- LowestWeight.lean
noncomputable def Mp.flip : Mp →* Mp where
  toFun g := ⟨flipMat g.mat, fun τ => conj (g.root (refl τ)), by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h := UpperHalfPlane.mdifferentiable_iff.1 g.holo
    intro z hz
    have hz : 0 < z.im := hz
    have hz' : 0 < (-conj z).im := by simpa using hz
    have h1 : DifferentiableAt ℂ (g.root ∘ ofComplex) (-conj z) :=
      (h _ hz').differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz')
    have h2 : DifferentiableAt ℂ (fun w => (g.root ∘ ofComplex) (-w)) (conj z) :=
      h1.comp (conj z) differentiableAt_id.neg
    have h3 := h2.conj_conj
    rw [conj_conj] at h3
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    have hw : 0 < w.im := hw
    simp only [Function.comp_apply]
    congr 2
    ext
    rw [coe_refl, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos (by simpa using hw)],
    fun τ => by rw [← map_pow, g.sq, jac_flipMat]⟩
  map_one' := by
    refine Mp.ext ?_ (by funext τ; simp)
    refine Subtype.ext ?_
    change !![((1 : SL(2, ℝ)) 0 0 : ℝ), -(1 : SL(2, ℝ)) 0 1; -(1 : SL(2, ℝ)) 1 0,
      (1 : SL(2, ℝ)) 1 1] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    refine Mp.ext (flipMat_mul _ _) ?_
    funext τ
    simp only [root_mul, map_mul, flipMat_act]

noncomputable def lrep (m : ℤ) (g : Mp) (F : ℍ → ℂ) : ℍ → ℂ := slash m (Mp.flip g)⁻¹ F

theorem lrep_mul (m : ℤ) (g h : Mp) (F : ℍ → ℂ) : lrep m (g * h) F = lrep m g (lrep m h F)

noncomputable def lowV (m : ℤ) (j : ℕ) (τ : ℍ) : ℂ := disc τ ^ j * qrt τ ^ (-m)

theorem lrep_kUp_lowV (m : ℤ) (j : ℕ) (θ : ℝ) :
    lrep m (Mp.kUp θ) (lowV m j) = exp ((((m + 4 * j : ℤ) / 2 : ℝ) : ℂ) * θ * I) • lowV m j

theorem slash_inv_kUp_lowV (m : ℤ) (j : ℕ) (θ : ℝ) :
    slash m (Mp.kUp θ)⁻¹ (lowV m j) =
      exp (-(((m + 4 * j : ℤ) / 2 : ℝ) : ℂ) * θ * I) • lowV m j

theorem neg_type_not_mem {m : ℤ} (hm : Odd m) : ¬ ∃ j : ℤ, -(m / 2 : ℝ) = m / 2 + 2 * j
```

## Definition 3.1

The Poisson transform `(𝒫_{s,k}F)(z) = ∫ P_s^{(k)}(z,u) F(u) du` with the kernel (2), for `Re s > 1/2`.

```lean
-- Poisson.lean
noncomputable def twist (k : ℝ) (z : ℂ) (u : ℝ) : ℂ := exp (-(k * arg (z - u)) * I)

theorem twist_sq {z : ℂ} (hz : 0 < z.im) (u : ℝ) : twist 2 z u = (conj z - u) / (z - u)

noncomputable def poissonKernel (s : ℂ) (k : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ((z.im / ‖z - u‖ ^ 2 : ℝ) : ℂ) ^ s * twist k z u

noncomputable def poisson (s : ℂ) (k : ℝ) (F : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, poissonKernel s k z u * F u
```

## Proposition 3.2

For `Re s > 1/2`, `Δ_k 𝒫_{s,k}F = s(1-s) 𝒫_{s,k}F`, `Δ_k = -y²(∂_x²+∂_y²) + iky ∂_x`. For the kernel the equation holds for every `s`.

```lean
-- Poisson.lean
noncomputable def laplacian (k : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(z.im : ℂ) ^ 2 * (dx (dx f) z + dy (dy f) z) + I * k * z.im * dx f z

theorem laplacian_poissonKernel (s : ℂ) (k u : ℝ) {z : ℂ} (hz : 0 < z.im) :
    laplacian k (fun z => poissonKernel s k z u) z = s * (1 - s) * poissonKernel s k z u

theorem laplacian_poisson {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F volume) {M : ℝ} (hM : ∀ u, ‖F u‖ ≤ M) {z : ℂ} (hz : 0 < z.im) :
    laplacian k (poisson s k F) z = s * (1 - s) * poisson s k F z

theorem laplacian_poisson_boundary {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) (F : C(OnePoint ℝ, ℂ))
    {z : ℂ} (hz : 0 < z.im) : laplacian k (poisson s k fun u => F u) z =
      s * (1 - s) * poisson s k (fun u => F u) z
```

```lean
-- Boundary.lean
theorem not_integrable_poissonKernel {s : ℂ} (hs : s.re ≤ 1 / 2) (k : ℝ) :
    ¬ Integrable fun u : ℝ => poissonKernel s k I u
```

```lean
-- Smooth.lean
theorem contDiffOn_poisson {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F volume) {M : ℝ} (hM : ∀ u, ‖F u‖ ≤ M) :
    ContDiffOn ℝ ∞ (poisson s k F) {z | 0 < z.im}

theorem contDiffOn_poisson_boundary {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) (F : C(OnePoint ℝ, ℂ)) :
    ContDiffOn ℝ ∞ (poisson s k fun u => F u) {z | 0 < z.im}
```

## Definition 3.3

For `F` continuous on `∂ℍ` with `F(∞) = 1`, `c(s,k)` is the limit of `e^{iπk/2} y^{s-1} (𝒫_{s,k}F)(iy)`, and it is `∫ (1+x²)^{-s} ((1-ix)/(1+ix))^{k/2} dx`. For `F = 1`, `(𝒫_{s,k}1)(x+iy) = e^{-iπk/2} c(s,k) y^{1-s}`.

```lean
-- CFunction.lean
noncomputable def cFn (s : ℂ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s) * ((1 - x * I) / (1 + x * I)) ^ ((k : ℂ) / 2)
```

```lean
-- Boundary.lean
theorem tendsto_poisson {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) (F : C(OnePoint ℝ, ℂ))
    (hF : F OnePoint.infty = 1) :
    Tendsto (fun y : ℝ => exp (Real.pi * k / 2 * I) * (y : ℂ) ^ (s - 1) *
      poisson s k (fun u => F u) (y * I)) atTop (𝓝 (cFn s k))

theorem poisson_one (s : ℂ) (k : ℝ) {z : ℂ} (hz : 0 < z.im) :
    poisson s k (fun _ => 1) z =
      exp (-(Real.pi * k / 2) * I) * cFn s k * (z.im : ℂ) ^ (1 - s)
```

## Section 3, the intertwining operator `𝒥_0`

`I(s)` is the space of functions with `v(ñ(x)ã(y)g) = y^s v(g)`; `v_{s,k}` is its vector of right `K`-type `k` with `v_{s,k}(1) = 1`; `𝒥_0` maps `I(s)` to `I(1-s)`, commutes with `K̃`, and `𝒥_0 v_{s,k} = e^{-iπk/2} c(s,k) v_{1-s,k}`.

```lean
-- Jacquet.lean
def InI (s : ℂ) (v : Mp → ℂ) : Prop :=
  ∀ (x y : ℝ) (hy : 0 < y) (g : Mp), v (Mp.nUp x * Mp.aUp y hy * g) = (y : ℂ) ^ s * v g

def RightType (k : ℝ) (v : Mp → ℂ) : Prop :=
  ∀ (g : Mp) (θ : ℝ), v (g * Mp.kUp θ) = exp (k * θ * I) * v g

noncomputable def vec (s : ℂ) (m : ℤ) (g : Mp) : ℂ :=
  (‖g.root 𝐢‖ : ℂ) ^ (-4 * s) * (g.root 𝐢 / ‖g.root 𝐢‖) ^ (-m)

theorem vec_left (s : ℂ) (m : ℤ) : InI s (vec s m)

theorem vec_right (s : ℂ) (m : ℤ) : RightType (m / 2) (vec s m)

theorem vec_one (s : ℂ) (m : ℤ) : vec s m 1 = 1

theorem vec_nak (s : ℂ) (m : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    vec s m (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      (y : ℂ) ^ s * exp (((m / 2 : ℝ) : ℂ) * θ * I)

theorem eq_smul_vec {s : ℂ} {m : ℤ} {v : Mp → ℂ} (h1 : InI s v) (h2 : RightType (m / 2) v) :
    v = v 1 • vec s m

noncomputable def Mp.wUp : Mp := Mp.kUp (-(Real.pi / 2))

theorem Mp.mat_wUp : (Mp.wUp.mat : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0]

noncomputable def jacquet (n : ℝ) (v : Mp → ℂ) (g : Mp) : ℂ :=
  ∫ u : ℝ, v (Mp.wUp * Mp.nUp u * g) * exp (-(2 * Real.pi * n * u) * I)

theorem jacquet_translate (n : ℝ) (v : Mp → ℂ) (h g : Mp) :
    jacquet n (fun g => v (g * h)) g = jacquet n v (g * h)

theorem jacquet_zero_left {s : ℂ} {v : Mp → ℂ} (h : InI s v) : InI (1 - s) (jacquet 0 v)

theorem jacquet_zero_vec (s : ℂ) (m : ℤ) :
    jacquet 0 (vec s m) =
      (exp (-(Real.pi * (m / 2 : ℝ) / 2) * I) * cFn s (m / 2)) • vec (1 - s) m
```

```lean
-- Reducible.lean
theorem integrable_vec {s : ℂ} (hs : 1 / 2 < s.re) (m : ℤ) (g : Mp) :
    Integrable fun u : ℝ => vec s m (Mp.wUp * Mp.nUp u * g)
```

## Theorem 3.4

For `Re s > 1/2` and every real `k`, `c(s,k) = π 2^{2-2s} Γ(2s-1)/(Γ(s+k/2)Γ(s-k/2))`, and this continues `c` meromorphically. `|c(1/2+iξ,k)|^{-2} = ξ sinh 2πξ/(π(cosh 2πξ + cos πk))`.

```lean
-- CFunction.lean
noncomputable def cStd (s : ℂ) (k : ℝ) : ℂ :=
  Real.pi * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) / (Gamma (s + k / 2) * Gamma (s - k / 2))

theorem cFn_eq {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) :
    cFn s k = Real.pi * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) /
      (Gamma (s + k / 2) * Gamma (s - k / 2))

theorem cFn_continuation (k : ℝ) :
    Meromorphic (fun s => cStd s k) ∧ ∀ s : ℂ, 1 / 2 < s.re → cFn s k = cStd s k

theorem normSq_cStd {ξ : ℝ} (hξ : ξ ≠ 0) (k : ℝ) :
    1 / ‖cStd (1 / 2 + ξ * I) k‖ ^ 2 =
      ξ * Real.sinh (2 * Real.pi * ξ) /
        (Real.pi * (Real.cosh (2 * Real.pi * ξ) + Real.cos (Real.pi * k)))
```

## The displays after Theorem 3.4

`c(s,0) = √π Γ(s-½)/Γ(s)`; `π|c|^{-2}` is `ξ tanh πξ`, `ξ coth πξ`, `ξ tanh 2πξ` for `k` even, odd, and in `½+ℤ`.

```lean
-- CFunction.lean
theorem cStd_zero {s : ℂ} (hs : 1 / 2 < s.re) :
    cStd s 0 = (√Real.pi : ℝ) * Gamma (s - 1 / 2) / Gamma s

theorem density_even {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℤ) :
    Real.pi * (1 / ‖cStd (1 / 2 + ξ * I) (2 * m)‖ ^ 2) = ξ * Real.tanh (Real.pi * ξ)

theorem density_odd {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℤ) :
    Real.pi * (1 / ‖cStd (1 / 2 + ξ * I) (2 * m + 1)‖ ^ 2) =
      ξ * (Real.cosh (Real.pi * ξ) / Real.sinh (Real.pi * ξ))

theorem density_half {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℤ) :
    Real.pi * (1 / ‖cStd (1 / 2 + ξ * I) (m + 1 / 2)‖ ^ 2) = ξ * Real.tanh (2 * Real.pi * ξ)
```

## Corollary 3.5

`c(s,3/2)`, and its two forms on the unitary axis.

```lean
-- CFunction.lean
theorem cFn_three_halves {s : ℂ} (hs : 1 / 2 < s.re) :
    cFn s (3 / 2) = Real.pi * 2 ^ (2 - 2 * s) * Gamma (2 * s - 1) /
      (Gamma (s + 3 / 4) * Gamma (s - 3 / 4))

theorem cStd_three_halves (ξ : ℝ) :
    cStd (1 / 2 + ξ * I) (3 / 2) = Real.pi * 2 ^ (1 - 2 * ξ * I) * Gamma (2 * ξ * I) /
      (Gamma (5 / 4 + ξ * I) * Gamma (-1 / 4 + ξ * I))

theorem cStd_three_halves' (ξ : ℝ) :
    cStd (1 / 2 + ξ * I) (3 / 2) = (I * ξ - 1 / 4) / (I * ξ + 1 / 4) *
      ((√(2 * Real.pi) : ℝ) * Gamma (2 * I * ξ) / Gamma (1 / 2 + 2 * I * ξ))
```

## Remark 3.6

The real parts of `½ ± k/2 + iξ` are in `½ℤ` for integer `k`, and in `¼+½ℤ` for `k ∈ ½+ℤ`; for the character of the `K`-type see Theorem 3.7.

```lean
-- Remarks.lean
theorem gamma_args (m : ℤ) (ξ : ℝ) :
    (Even m → (∃ j : ℤ, (1 / 2 + ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = j / 2) ∧
      ∃ j : ℤ, (1 / 2 - ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = j / 2) ∧
    (Odd m → (∃ j : ℤ, (1 / 2 + ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = 1 / 4 + j / 2) ∧
      ∃ j : ℤ, (1 / 2 - ((m / 2 : ℝ) : ℂ) / 2 + ξ * I : ℂ).re = 1 / 4 + j / 2)
```

## Theorem 3.7

`c(s,3/2)` is the scalar of `𝒥_0` on the `K`-type `3/2` of `π_{s,3/2}`. It is not the scalar of any `K`-type of a principal series of `SL₂(ℝ)`, not even up to a constant factor and a phase.

```lean
-- Reducible.lean
theorem jacquet_zero_three_halves (s : ℂ) :
    jacquet 0 (vec s 3) = (exp (-(3 * Real.pi / 4) * I) * cFn s (3 / 2)) • vec (1 - s) 3
```

```lean
-- Jacquet.lean
theorem rightType_half {k : ℝ} {v : Mp → ℂ} (h : RightType k v) (hv : v ≠ 0) :
    ∃ m : ℤ, k = m / 2

theorem rightType_descends {k : ℝ} {u : SL(2, ℝ) → ℂ} (h : RightType k (fun g => u (Mp.proj g)))
    (hu : u ≠ 0) : ∃ m : ℤ, k = m
```

```lean
-- CFunction.lean
theorem half_integer_not_proportional (m n : ℤ) : ¬ ∃ C : ℝ, ∀ ξ : ℝ, 0 < ξ →
    ‖cStd (1 / 2 + ξ * I) (m + 1 / 2)‖ = C * ‖cStd (1 / 2 + ξ * I) n‖
```

## Remark 3.8

The pole at `ξ = 0`, and the values of `|c(½+iξ,3/2)|` at `ξ = 0.25, 0.5, 1, 2`. The table has `3.70155, 2.51131, 1.77246, 1.25331`.

```lean
-- Remarks.lean
theorem residue_cStd : Tendsto (fun s : ℂ => (s - 1 / 2) * cStd s (3 / 2)) (𝓝[≠] (1 / 2))
    (𝓝 (-(1 / √2 : ℝ)))

theorem norm_cStd_values :
    (3.7015548 < ‖cStd (1 / 2 + ((1 / 4 : ℝ) : ℂ) * I) (3 / 2)‖ ∧
      ‖cStd (1 / 2 + ((1 / 4 : ℝ) : ℂ) * I) (3 / 2)‖ < 3.7015550) ∧
    (2.511313 < ‖cStd (1 / 2 + ((1 / 2 : ℝ) : ℂ) * I) (3 / 2)‖ ∧
      ‖cStd (1 / 2 + ((1 / 2 : ℝ) : ℂ) * I) (3 / 2)‖ < 2.511314) ∧
    (1.772459 < ‖cStd (1 / 2 + ((1 : ℝ) : ℂ) * I) (3 / 2)‖ ∧
      ‖cStd (1 / 2 + ((1 : ℝ) : ℂ) * I) (3 / 2)‖ < 1.772461) ∧
    (1.253314 < ‖cStd (1 / 2 + ((2 : ℝ) : ℂ) * I) (3 / 2)‖ ∧
      ‖cStd (1 / 2 + ((2 : ℝ) : ℂ) * I) (3 / 2)‖ < 1.253315)
```

## Definition 4.1

`(𝒥_n v)(g) = ∫ v(w̃ ñ(u) g) e^{-2πinu} du`, continued in `s`.

```lean
-- Jacquet.lean
noncomputable def jacquet (n : ℝ) (v : Mp → ℂ) (g : Mp) : ℂ :=
  ∫ u : ℝ, v (Mp.wUp * Mp.nUp u * g) * exp (-(2 * Real.pi * n * u) * I)

theorem jacquet_continuation (m : ℤ) {n : ℝ} (hn : n ≠ 0) (g : Mp) :
    Differentiable ℂ (fun s => whitVec n s m g) ∧
    (∀ s : ℂ, 1 / 2 < s.re → jacquet n (vec s m) g = whitVec n s m g) ∧
    ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 1 / 2 < s.re → F s = jacquet n (vec s m) g) →
      F = fun s => whitVec n s m g
```

## Theorem 4.2

The equivariance under `N` and `K̃`; (N-W): `W_{n,s,k} = C_{n,s,k} e^{2πinx} e^{ikθ} W_{sgn(n)k/2,s-1/2}(4π|n|y)`; (N-U) on the unitary axis; the constant (N-C). The Jacquet integral spans the model for `ψ_n` in the `K`-type `k` if it is not zero; it is zero exactly at the poles of `Γ(s+sgn(n)k/2)`, and never on the unitary axis for `k ∈ ½+ℤ`. For the span see `whitLine_jacquet` (`Re s > 1/2`) here and `whitLine_unitary` (the unitary axis) under Definition 6.4.

```lean
-- Whittaker.lean
noncomputable def whittaker (κ μ : ℂ) (t : ℝ) : ℂ :=
  exp (-t / 2) * (t : ℂ) ^ (μ + 1 / 2) * tricomi (μ - κ + 1 / 2) (μ + κ - 1 / 2) t

theorem whittaker_eq_integral {κ μ : ℂ} (h : 0 < (μ - κ + 1 / 2).re) {t : ℝ} (ht : 0 < t) :
    whittaker κ μ t = exp (-t / 2) * (t : ℂ) ^ (μ + 1 / 2) / Gamma (μ - κ + 1 / 2) *
      ∫ s in Ioi (0 : ℝ), exp (-(t * s)) * (s : ℂ) ^ (μ - κ - 1 / 2) *
        ((1 + s : ℝ) : ℂ) ^ (μ + κ - 1 / 2)

theorem hasDerivAt_whittaker' (κ μ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (whittaker' κ μ)
      (-((-1 / 4 + κ / t + (1 / 4 - μ ^ 2) / t ^ 2) * whittaker κ μ t)) t

theorem tendsto_whittaker (κ μ : ℂ) :
    Tendsto (fun t : ℝ => exp (t / 2) * (t : ℂ) ^ (-κ) * whittaker κ μ t) atTop (𝓝 1)

noncomputable def kap (k n : ℝ) : ℂ := ((Real.sign n * k / 2 : ℝ) : ℂ)
```

```lean
-- Boundary.lean
theorem jacquet_radial {s : ℂ} (hs : 1 / 2 < s.re) (κ : ℂ) {h : ℝ} (hh : 0 < h) :
    ∫ x : ℝ, (1 + x * I : ℂ) ^ (-(s - κ)) * (1 - x * I) ^ (-(s + κ)) * exp (-(h * x) * I) =
      2 * Real.pi * (h : ℂ) ^ (2 * s - 1) * ((2 * h : ℝ) : ℂ) ^ (-s) / Gamma (s + κ) *
        whittaker κ (s - 1 / 2) (2 * h)

noncomputable def jacquetConst (n : ℝ) (s : ℂ) (k : ℝ) : ℂ :=
  exp (-(Real.pi * k / 2) * I) * ((Real.pi : ℂ) ^ s * (|n| : ℝ) ^ (s - 1) / Gamma (s + kap k n))
```

```lean
-- Jacquet.lean
theorem jacquet_left (n : ℝ) (v : Mp → ℂ) (x : ℝ) (g : Mp) :
    jacquet n v (Mp.nUp x * g) = exp (2 * Real.pi * n * x * I) * jacquet n v g

theorem jacquet_right (n : ℝ) {k : ℝ} {v : Mp → ℂ} (h : RightType k v) :
    RightType k (jacquet n v)

theorem jacquet_nak {s : ℂ} (hs : 1 / 2 < s.re) (m : ℤ) {n : ℝ} (hn : n ≠ 0) (x : ℝ) {y : ℝ}
    (hy : 0 < y) (θ : ℝ) :
    jacquet n (vec s m) (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      jacquetConst n s (m / 2) * exp (2 * Real.pi * n * x * I) *
        exp (((m / 2 : ℝ) : ℂ) * θ * I) *
          whittaker (kap (m / 2) n) (s - 1 / 2) (4 * Real.pi * |n| * y)

noncomputable def whitVec (n : ℝ) (s : ℂ) (m : ℤ) (g : Mp) : ℂ :=
  (g.root 𝐢 / ‖g.root 𝐢‖) ^ (-m) * (jacquetConst n s (m / 2) *
    exp (2 * Real.pi * n * ((g.mat • 𝐢 : ℍ) : ℂ).re * I) *
      whittaker (kap (m / 2) n) (s - 1 / 2) (4 * Real.pi * |n| * ((g.mat • 𝐢 : ℍ) : ℂ).im))

theorem whitVec_nak (n : ℝ) (s : ℂ) (m : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    whitVec n s m (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      jacquetConst n s (m / 2) * exp (2 * Real.pi * n * x * I) *
        exp (((m / 2 : ℝ) : ℂ) * θ * I) *
          whittaker (kap (m / 2) n) (s - 1 / 2) (4 * Real.pi * |n| * y)

theorem whitVec_unitary (n ξ : ℝ) (m : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    whitVec n (1 / 2 + ξ * I) m (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      jacquetConst n (1 / 2 + ξ * I) (m / 2) * exp (2 * Real.pi * n * x * I) *
        exp (((m / 2 : ℝ) : ℂ) * θ * I) *
          whittaker (kap (m / 2) n) (ξ * I) (4 * Real.pi * |n| * y)

theorem jacquetConst_eq_zero_iff {n : ℝ} (hn : n ≠ 0) (s : ℂ) (k : ℝ) :
    jacquetConst n s k = 0 ↔ ∃ j : ℕ, s + kap k n = -j

theorem jacquetConst_unitary_ne_zero {n : ℝ} (hn : n ≠ 0) (ξ : ℝ) {m : ℤ} (hm : Odd m) :
    jacquetConst n (1 / 2 + ξ * I) (m / 2) ≠ 0

theorem jacquetConst_reducible {n : ℝ} (hn : n < 0) (k : ℝ) : jacquetConst n (k / 2) k = 0
```

```lean
-- WhittakerUnique.lean
noncomputable def nMode (n : ℝ) (w : ℝ → ℂ) (z : ℂ) : ℂ := exp (2 * Real.pi * n * z.re * I) * w z.im

theorem laplacian_nMode (k n : ℝ) {w w' w'' : ℝ → ℂ} (h1 : ∀ y, 0 < y → HasDerivAt w (w' y) y)
    (h2 : ∀ y, 0 < y → HasDerivAt w' (w'' y) y) {z : ℂ} (hz : 0 < z.im) :
    laplacian k (nMode n w) z = nMode n (fun y => -(y : ℂ) ^ 2 * w'' y +
      4 * Real.pi ^ 2 * n ^ 2 * y ^ 2 * w y - 2 * Real.pi * k * n * y * w y) z

theorem whittaker_unique {κ μ : ℂ} {w w' : ℝ → ℂ} (h1 : ∀ t, 0 < t → HasDerivAt w (w' t) t)
    (h2 : ∀ t, 0 < t → HasDerivAt w'
      (-((-1 / 4 + κ / t + (1 / 4 - μ ^ 2) / t ^ 2) * w t)) t)
    {N : ℝ} (hN : w =O[atTop] fun t : ℝ => t ^ N) :
    ∃ c : ℂ, ∀ t, 0 < t → w t = c * whittaker κ μ t

theorem nMode_iff (k : ℝ) (s : ℂ) {n : ℝ} (hn : n ≠ 0) {w w' w'' : ℝ → ℂ}
    (h1 : ∀ y, 0 < y → HasDerivAt w (w' y) y) (h2 : ∀ y, 0 < y → HasDerivAt w' (w'' y) y)
    {N : ℝ} (hN : w =O[atTop] fun y : ℝ => y ^ N) :
    (∀ z : ℂ, 0 < z.im → laplacian k (nMode n w) z = s * (1 - s) * nMode n w z) ↔
      ∃ c : ℂ, ∀ y : ℝ, 0 < y → w y = c * whittaker (kap k n) (s - 1 / 2) (4 * Real.pi * |n| * y)
```

```lean
-- WhittakerModel.lean
theorem whittaker_model_unique {n : ℝ} (hn : n ≠ 0) (s : ℂ) (m : ℤ) {F : Mp → ℂ}
    (h1 : ∀ (x : ℝ) (g : Mp), F (Mp.nUp x * g) = exp (2 * Real.pi * n * x * I) * F g)
    (h2 : RightType (m / 2) F) {w w' w'' : ℝ → ℂ} (hw : ∀ y (hy : 0 < y), F (Mp.aUp y hy) = w y)
    (d1 : ∀ y, 0 < y → HasDerivAt w (w' y) y) (d2 : ∀ y, 0 < y → HasDerivAt w' (w'' y) y) {N : ℝ}
    (hN : w =O[atTop] fun y : ℝ => y ^ N) (hE : ∀ z : ℂ, 0 < z.im →
      laplacian (m / 2) (nMode n w) z = s * (1 - s) * nMode n w z) : F ∈ whitLine s m n

theorem whitLine_jacquet {n : ℝ} (hn : n ≠ 0) {s : ℂ} (hs : 1 / 2 < s.re) {m : ℤ}
    (h : jacquetConst n s (m / 2) ≠ 0) :
    whitLine s m n = Submodule.span ℂ {jacquet n (vec s m)}
```

## Corollary 4.3

The case `k = 3/2`: `W_{3/4,iξ}` for `n > 0` and `W_{-3/4,iξ}` for `n < 0`.

```lean
-- Jacquet.lean
theorem whitVec_three_halves_pos {n : ℝ} (hn : 0 < n) (ξ x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    whitVec n (1 / 2 + ξ * I) 3 (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      exp (-(3 * Real.pi / 4) * I) * ((Real.pi : ℂ) ^ (1 / 2 + ξ * I) *
        (n : ℂ) ^ (-1 / 2 + ξ * I) / Gamma (5 / 4 + ξ * I)) * exp (2 * Real.pi * n * x * I) *
          exp (3 / 2 * θ * I) * whittaker (3 / 4) (ξ * I) (4 * Real.pi * n * y)

theorem whitVec_three_halves_neg {n : ℝ} (hn : n < 0) (ξ x : ℝ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    whitVec n (1 / 2 + ξ * I) 3 (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
      exp (-(3 * Real.pi / 4) * I) * ((Real.pi : ℂ) ^ (1 / 2 + ξ * I) *
        ((|n| : ℝ) : ℂ) ^ (-1 / 2 + ξ * I) / Gamma (-1 / 4 + ξ * I)) *
          exp (2 * Real.pi * n * x * I) * exp (3 / 2 * θ * I) *
            whittaker (-3 / 4) (ξ * I) (4 * Real.pi * |n| * y)
```

## Remark 4.4

`W_{k/2,(k-1)/2}(t) = e^{-t/2} t^{k/2}`.

```lean
-- Whittaker.lean
theorem whittaker_lowest (κ : ℂ) {t : ℝ} (ht : 0 < t) :
    whittaker κ (κ - 1 / 2) t = exp (-t / 2) * (t : ℂ) ^ κ

theorem whittaker_holomorphic (k : ℝ) {t : ℝ} (ht : 0 < t) :
    whittaker (k / 2) ((k - 1) / 2) t = exp (-t / 2) * (t : ℂ) ^ (k / 2 : ℂ)
```

## Definition 4.5

`(𝓔_k f)(τ) = ∫_τ^{i∞} f(z)(z-τ)^{k-2} dz` along the vertical ray. The paper assumes `k > 1` and `f(τ+it) = O(t^{-a})` for `t → ∞` with some `a > k-1`. Moderate growth is not enough.

```lean
-- EichlerSymbol.lean
noncomputable def eichler (k : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), f (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I

theorem not_integrableOn_one (k : ℝ) :
    ¬ IntegrableOn (fun t : ℝ => (1 : ℂ) * (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0)
```

## Theorem 4.6

`𝓔_k f = Σ a_n σ(k,n) e^{2πinτ}`, `σ(k,n) = i^{k-1}(2πn)^{1-k}Γ(k-1)`, for `k > 1`.

```lean
-- EichlerSymbol.lean
noncomputable def sigma (k n : ℝ) : ℂ :=
  I ^ ((k : ℂ) - 1) * ((2 * Real.pi * n) ^ (1 - k) : ℝ) * Real.Gamma (k - 1)

theorem eichler_mode {k n : ℝ} (hk : 1 < k) (hn : 0 < n) (τ : ℂ) :
    eichler k (fun z => exp (2 * Real.pi * I * n * z)) τ =
      sigma k n * exp (2 * Real.pi * I * n * τ)

theorem eichler_eq {k : ℝ} (hk : 1 < k) {a : ℤ → ℂ} (ha : ∀ n ≤ 0, a n = 0) {f : ℂ → ℂ} {τ : ℂ}
    (hf : ∀ z : ℂ, τ.im ≤ z.im → HasSum (fun n : ℤ => a n * exp (2 * Real.pi * I * n * z)) (f z))
    (hs : Summable fun n : ℤ => ‖a n * exp (2 * Real.pi * I * n * τ)‖) :
    (Summable fun n : ℤ => ‖a n * sigma k n * exp (2 * Real.pi * I * n * τ)‖) ∧
    IntegrableOn (fun t : ℝ => f (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0) ∧
    eichler k f τ = ∑' n : ℤ, a n * sigma k n * exp (2 * Real.pi * I * n * τ)

theorem not_integrableOn_mode {k : ℝ} (hk : k ≤ 1) (n : ℝ) (τ : ℂ) :
    ¬ IntegrableOn (fun t : ℝ => exp (2 * Real.pi * I * n * (τ + t * I)) *
      (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0)
```

## Corollary 4.7

`σ(3/2,n) = i^{1/2}(2πn)^{-1/2}Γ(1/2) = e^{iπ/4}/√(2n)`.

```lean
-- EichlerSymbol.lean
theorem sigma_three_halves {n : ℝ} (hn : 0 < n) :
    sigma (3 / 2) n = I ^ (1 / 2 : ℂ) * ((2 * Real.pi * n) ^ (-(1 / 2) : ℝ) : ℝ) *
      Real.Gamma (1 / 2) ∧
    sigma (3 / 2) n = exp (Real.pi / 4 * I) / (√(2 * n) : ℝ)
```

## Theorem 4.10

`(γz-γτ)^{-1/2} d(γz) = j̃(γ̃,z)^{-3} j̃(γ̃,τ)(z-τ)^{-1/2} dz` for a suitable sign; neither slash action descends (see Section 2.1 above); the phase of `σ(3/2,n)` is a primitive eighth root of unity and not `i^{k-1}` for an integer `k`.

```lean
-- SlashAction.lean
theorem act_sub_act (γ : SL(2, ℝ)) (z τ : ℍ) :
    ((γ • z : ℍ) : ℂ) - ((γ • τ : ℍ) : ℂ) = (z - τ) / (jac γ z * jac γ τ)

theorem hasDerivAt_act (γ : SL(2, ℝ)) (z : ℍ) :
    HasDerivAt (fun w : ℂ => ((γ 0 0 : ℂ) * w + γ 0 1) / ((γ 1 0 : ℂ) * w + γ 1 1))
      ((jac γ z ^ 2)⁻¹) z

noncomputable def ray (τ : ℍ) (t : ℝ) (ht : 0 ≤ t) : ℍ :=
  ⟨τ + t * I, by simpa using add_pos_of_pos_of_nonneg τ.im_pos ht⟩

theorem kernel_identity (g : Mp) (τ : ℍ) (b : Ioi (0 : ℝ) → ℂ) (hb : Continuous b)
    (hb2 : ∀ t : Ioi (0 : ℝ), b t ^ 2 =
      (((g.mat • ray τ t t.2.le : ℍ) : ℂ) - ((g.mat • τ : ℍ) : ℂ))⁻¹) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ t : Ioi (0 : ℝ),
      ε * b t * deriv (fun w : ℂ => ((g.mat 0 0 : ℂ) * w + g.mat 0 1) /
        ((g.mat 1 0 : ℂ) * w + g.mat 1 1)) (ray τ t t.2.le) =
      g.root (ray τ t t.2.le) ^ (-3 : ℤ) * g.root τ *
        (ray τ t t.2.le - τ : ℂ) ^ (-(1 / 2) : ℂ)

theorem kernel_intertwines (g : Mp) (τ : ℍ) (b : Ioi (0 : ℝ) → ℂ) (hb : Continuous b)
    (hb2 : ∀ t : Ioi (0 : ℝ), b t ^ 2 =
      (((g.mat • ray τ t t.2.le : ℍ) : ℂ) - ((g.mat • τ : ℍ) : ℂ))⁻¹) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (f : ℍ → ℂ) (t : Ioi (0 : ℝ)),
      slash 3 g f (ray τ t t.2.le) * (ray τ t t.2.le - τ : ℂ) ^ (-(1 / 2) : ℂ) =
      g.root τ ^ (-1 : ℤ) * (f (g.mat • ray τ t t.2.le) * (ε * b t) *
        deriv (fun w : ℂ => ((g.mat 0 0 : ℂ) * w + g.mat 0 1) /
          ((g.mat 1 0 : ℂ) * w + g.mat 1 1)) (ray τ t t.2.le))
```

```lean
-- EichlerSymbol.lean
theorem sigma_phase {k n : ℝ} (hk : 1 < k) (hn : 0 < n) :
    sigma k n / ‖sigma k n‖ = I ^ ((k : ℂ) - 1)

theorem sigma_phase_three_halves {n : ℝ} (hn : 0 < n) :
    sigma (3 / 2) n / ‖sigma (3 / 2) n‖ = exp (Real.pi / 4 * I) ∧
    IsPrimitiveRoot (sigma (3 / 2) n / ‖sigma (3 / 2) n‖) 8 ∧
    (∀ k : ℤ, sigma (3 / 2) n / ‖sigma (3 / 2) n‖ ≠ I ^ (k - 1)) ∧
    ∀ k : ℤ, 1 < k → ∀ m : ℝ, 0 < m →
      sigma (3 / 2) n / ‖sigma (3 / 2) n‖ ≠ sigma k m / ‖sigma k m‖
```

## Remark 4.11

The decimals of `σ(3/2,n)` for `n = 1, 2, 3, 4`.

```lean
-- Remarks.lean
theorem sigma_values : (∀ n : ℝ, 0 < n → sigma (3 / 2) n = ((1 / (2 * √n) : ℝ) : ℂ) * (1 + I)) ∧
    1 / (2 * √1) = 1 / 2 ∧ |1 / (2 * √2) - 0.35355| < 0.000005 ∧
    |1 / (2 * √3) - 0.28868| < 0.000005 ∧ 1 / (2 * √4) = 1 / 4
```

## Definition 5.1

`L_k = -y²∂_y² - ky∂_y = -y^{2-k}∂_y(y^k ∂_y ·)`, `V_0(k) = k(2-k)/4`.

```lean
-- Recency.lean
noncomputable def recL (k : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  -(y : ℂ) ^ 2 * deriv (deriv f) y - k * y * deriv f y

noncomputable def V0 (k : ℝ) : ℝ := k * (2 - k) / 4

def TwiceDiff (f : ℝ → ℂ) : Prop :=
  (∀ y, 0 < y → DifferentiableAt ℝ f y) ∧ ∀ y, 0 < y → DifferentiableAt ℝ (deriv f) y

theorem recL_divergence (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    recL k f y =
      -((y ^ (2 - k) : ℝ) : ℂ) * deriv (fun t : ℝ => ((t ^ k : ℝ) : ℂ) * deriv f t) y
```

## Proposition 5.2

`Δ_k` is `-y²∂_y²` on functions of `y`, and `L_k + V_0(k) = y^{-k/2}(-y²∂_y²)y^{k/2}`.

```lean
-- Recency.lean
theorem laplacian_of_im (k : ℝ) (F : ℝ → ℂ) (z : ℂ) :
    laplacian k (fun z => F z.im) z = -(z.im : ℂ) ^ 2 * deriv (deriv F) z.im

theorem recL_conj (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    recL k f y + V0 k * f y = ((y ^ (-(k / 2)) : ℝ) : ℂ) *
      (-(y : ℂ) ^ 2 * deriv (deriv fun t : ℝ => ((t ^ (k / 2) : ℝ) : ℂ) * f t) y)
```

## Definition 5.3

`V_k : L²((0,∞), y^{k-2}dy) → L²(ℝ,dt)`, `(V_k f)(t) = e^{(k-1)t/2} f(e^t)`.

```lean
-- Recency.lean
noncomputable def vk (k : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.exp ((k - 1) / 2 * t) : ℝ) : ℂ) * f (Real.exp t)
```

```lean
-- MellinModel.lean
noncomputable def petM (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y => ENNReal.ofReal (y ^ (k - 2))

noncomputable abbrev HA (k : ℝ) := Lp ℂ 2 (petM k)

noncomputable def Vk (k : ℝ) : HA k ≃ₗᵢ[ℂ] L2R := (wcov_vk k).unitary

theorem Vk_ae (k : ℝ) (f : HA k) : Vk k f =ᵐ[volume] vk k f
```

## Proposition 5.4

`V_k L_k V_k^{-1} = -∂_t² + (k-1)²/4`; `V_0 + V_0^{Roelcke} = 1/4`.

```lean
-- Recency.lean
theorem vk_recL (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) (t : ℝ) :
    vk k (recL k f) t = -deriv (deriv (vk k f)) t + ((k - 1) ^ 2 / 4 : ℝ) * vk k f t

theorem V0_add_V0R (k : ℝ) : V0 k + V0R k = 1 / 4
```

## Section 5.3, the spectrum of `L_k`

The spectrum of `L_k` on `L²((0,∞), y^{k-2}dy)` is `[(k-1)²/4, ∞)`.

```lean
-- Spectrum.lean
def SolvesL (k : ℝ) (z : ℂ) (f h : HA k) : Prop :=
  ∃ (h1 : f ∈ (PA k).domain) (h2 : PA k ⟨f, h1⟩ ∈ (PA k).domain),
    PA k ⟨PA k ⟨f, h1⟩, h2⟩ + ((V0R k : ℂ) - z) • f = h

theorem recency_spectrum (k : ℝ) (z : ℂ) :
    (∀ h : HA k, ∃! f : HA k, SolvesL k z f h) ↔ ¬ ∃ t : ℝ, V0R k ≤ t ∧ z = t
```

```lean
-- Recency.lean
noncomputable def V0R (k : ℝ) : ℝ := (k - 1) ^ 2 / 4
```

## Definition 5.5

The kernel `K_h(y,y')` of the spectral multiplier `h`, and the eigenfunctions `φ_ξ`.

```lean
-- Recency.lean
noncomputable def phi (k ξ y : ℝ) : ℂ := (y : ℂ) ^ (-((k : ℂ) - 1) / 2 + ξ * I)

theorem recL_phi (k ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    recL k (phi k ξ) y = ((ξ ^ 2 + (k - 1) ^ 2 / 4 : ℝ) : ℂ) * phi k ξ y ∧
    ((ξ ^ 2 + (k - 1) ^ 2 / 4 : ℝ) : ℂ) =
      (1 / 2 + ξ * I) * (1 - (1 / 2 + ξ * I)) - V0 k

noncomputable def specKernel (k : ℝ) (h : ℝ → ℂ) (y y' : ℝ) : ℂ :=
  ∫ ξ : ℝ, h ξ * phi k ξ y * conj (phi k ξ y') * (1 / (2 * Real.pi) : ℝ)
```

## Theorem 5.6

The Plancherel measure of `L_k` is `dξ/2π`, and the multiplier of the kernel `(yy')^{1/2}(y+y')^{-k}` is `|Γ(k/2+iξ)|²/Γ(k)`. The symbol is `EichlerKernel.symb`.

```lean
-- MellinModel.lean
noncomputable def coefPhi (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), f y * conj (phi k ξ y) * ((y ^ (k - 2) : ℝ) : ℂ)

theorem plancherel_phi (k : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 (petM k)) (hi : Integrable (vk k f)) :
    ∫ ξ : ℝ, ‖coefPhi k f ξ‖ ^ 2 * (1 / (2 * Real.pi)) =
      ∫ y in Ioi (0 : ℝ), ‖f y‖ ^ 2 * y ^ (k - 2)

theorem inversion_phi (k : ℝ) {f : ℝ → ℂ} (hc : Continuous (vk k f)) (hi : Integrable (vk k f))
    (hi2 : Integrable (coefPhi k f)) {y : ℝ} (hy : 0 < y) :
    f y = ∫ ξ : ℝ, coefPhi k f ξ * phi k ξ y * (1 / (2 * Real.pi) : ℝ)
```

```lean
-- Recency.lean
theorem specKernel_symb {k : ℝ} (hk : 0 < k) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    specKernel k (fun ξ => symb k ξ) y y' =
      (((y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) : ℝ) : ℂ)
```

## Corollary 5.7

At `k = 3/2` the multiplier is `|Γ(3/4+iξ)|²/Γ(3/2)`.

```lean
-- Comparison.lean
theorem symb_three_halves (ξ : ℝ) :
    symb (3 / 2) ξ = ‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2)
```

## Theorem 5.9

`⟨U_{e^u}F_0,F_0⟩/⟨F_0,F_0⟩ = (cosh(u/2))^{-k} = (2^k/2π)∫ a_k(ξ)e^{iξu}dξ` in `D_k`, `k ∈ ½ℤ`, `k > 1` (in Lean for every real `k > 1`); the symbols for different real `k > 0` are not proportional; `D_{3/2}` does not descend.

```lean
-- MatrixCoefficient.lean
def InD (k : ℝ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z | 0 < z.im} ∧
    IntegrableOn (fun p => ‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2)) uhp

noncomputable def ipD (k : ℝ) (F G : ℂ → ℂ) : ℂ :=
  ∫ p in uhp, F (pt p) * conj (G (pt p)) * ((p.2 ^ (k - 2) : ℝ) : ℂ)

noncomputable def dil (k r : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ((r ^ (k / 2) : ℝ) : ℂ) * F (r * z)

noncomputable def lowF (k : ℝ) (z : ℂ) : ℂ := (z + I) ^ (-(k : ℂ))

theorem dil_inD {k r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : InD k F) :
    InD k (dil k r F) ∧ ∫ p in uhp, ‖dil k r F (pt p)‖ ^ 2 * p.2 ^ (k - 2) =
      ∫ p in uhp, ‖F (pt p)‖ ^ 2 * p.2 ^ (k - 2)

theorem lowF_inD {k : ℝ} (hk : 1 < k) : InD k (lowF k)

theorem matrix_coefficient {k : ℝ} (hk : 1 < k) (u : ℝ) :
    ipD k (dil k (Real.exp u) (lowF k)) (lowF k) / ipD k (lowF k) (lowF k) =
      ((Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ)

theorem cosh_eq_integral {k : ℝ} (hk : 0 < k) (u : ℝ) :
    ((Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ) =
      ((2 ^ k : ℝ) : ℂ) / (2 * Real.pi) * ∫ ξ : ℝ, (symb k ξ : ℂ) * exp (ξ * u * I)

theorem spectral_density {k : ℝ} (hk : 1 < k) (u : ℝ) :
    ipD k (dil k (Real.exp u) (lowF k)) (lowF k) =
      ((2 ^ (1 - k) / (k - 1) : ℝ) : ℂ) * ∫ ξ : ℝ, (symb k ξ : ℂ) * exp (ξ * u * I)

theorem symb_not_proportional {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (hne : k ≠ k') :
    ¬ ∃ C : ℝ, ∀ ξ, symb k ξ = C * symb k' ξ
```

```lean
-- DiscreteSeries.lean
def InDH (m : ℤ) (F : ℍ → ℂ) : Prop :=
  MDiff F ∧ Integrable fun τ : ℍ => ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ)

theorem inDH_iff (m : ℤ) (F : ℂ → ℂ) :
    (InDH m (fun τ : ℍ => F τ) ↔ InD (m / 2) F) ∧
    ∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) =
      ∫ p in uhp, ‖F (pt p)‖ ^ 2 * p.2 ^ ((m / 2 : ℝ) - 2)

theorem slash_inDH (m : ℤ) (g : Mp) {F : ℍ → ℂ} (hF : InDH m F) :
    InDH m (slash m g F) ∧ ∫ τ : ℍ, ‖slash m g F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) =
      ∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ)
```

```lean
-- Main.lean
theorem slash_aUp (m : ℤ) {r : ℝ} (hr : 0 < r) (F : ℂ → ℂ) (τ : ℍ) :
    slash m (Mp.aUp r hr) (fun τ => F τ) τ = dil (m / 2) r F τ
```

```lean
-- Representations.lean
theorem lrep_eps (m : ℤ) (F : ℍ → ℂ) : lrep m Mp.eps F = fun τ => (-1) ^ m * F τ
```

## Definition 6.1

The weighted Mellin transform `𝓜_k = 𝓕 ∘ V_k`.

```lean
-- MellinModel.lean
noncomputable def Mk (k : ℝ) : HA k ≃ₗᵢ[ℂ] L2R := (Vk k).trans fou

noncomputable def mellinK (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((1 / √(2 * Real.pi) : ℝ) : ℂ) *
    ∫ y in Ioi (0 : ℝ), f y * (y : ℂ) ^ (((k : ℂ) - 1) / 2 - ξ * I) / y

theorem Mk_ae (k : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 (petM k)) (hi : Integrable (vk k f)) :
    Mk k (hf.toLp f) =ᵐ[volume] mellinK k f
```

## Proposition 6.2

`P_{A,k} = -i(D+α_k)` is self-adjoint, `𝓜_k P 𝓜_k^{-1} = ξ`, `P²+¼ = L_k+V_0(k)`, and `𝓜_k` turns it into `ξ²+¼ = s(1-s)`.

```lean
-- Recency.lean
noncomputable def pA (k : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  -I * (y * deriv f y + (k - 1) / 2 * f y)

theorem casimir_eq (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    pA k (pA k f) y + 1 / 4 * f y = recL k f y + V0 k * f y

theorem vk_pA (k : ℝ) {f : ℝ → ℂ} (hf : ∀ y, 0 < y → DifferentiableAt ℝ f y) :
    vk k (pA k f) = fun t => -I * deriv (vk k f) t

theorem pA_phi (k ξ : ℝ) {y : ℝ} (hy : 0 < y) : pA k (phi k ξ) y = ξ * phi k ξ y

theorem casimir_phi (k ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    recL k (phi k ξ) y + V0 k * phi k ξ y = ((ξ ^ 2 + 1 / 4 : ℝ) : ℂ) * phi k ξ y ∧
    ((ξ ^ 2 + 1 / 4 : ℝ) : ℂ) = (1 / 2 + ξ * I) * (1 - (1 / 2 + ξ * I))
```

```lean
-- SelfAdjoint.lean
noncomputable def PA (k : ℝ) : HA k →ₗ.[ℂ] HA k where
  domain := mulXDom.comap ((Mk k).toLinearEquiv : HA k →ₗ[ℂ] L2R)
  toFun := ((Mk k).symm.toLinearEquiv : L2R →ₗ[ℂ] HA k) ∘ₗ mulX ∘ₗ
    (((Mk k).toLinearEquiv : HA k →ₗ[ℂ] L2R).restrict fun _ h => h)

theorem Mk_PA {k : ℝ} (f : (PA k).domain) :
    Mk k (PA k f) =ᵐ[volume] fun ξ : ℝ => (ξ : ℂ) * Mk k (f : HA k) ξ

theorem PA_core (k : ℝ) (g : 𝓢(ℝ, ℂ)) : ∃ h : coreV k g ∈ (PA k).domain,
    coreV k g =ᵐ[petM k] vkInv k g ∧ PA k ⟨coreV k g, h⟩ =ᵐ[petM k] pA k (vkInv k g)

theorem PA_selfAdjoint (k : ℝ) : IsSelfAdjoint (PA k)

noncomputable def PCore (k : ℝ) : HA k →ₗ.[ℂ] HA k :=
  (PA k).domRestrict (LinearMap.range
    (((Vk k).symm.toLinearEquiv : L2R →ₗ[ℂ] HA k) ∘ₗ (toLpCLM ℂ (E := ℝ) ℂ 2 volume).toLinearMap))

theorem PCore_adjoint (k : ℝ) : (PCore k)† = PA k

theorem Mk_casimir {k : ℝ} (f : (PA k).domain) (hf : PA k f ∈ (PA k).domain) :
    Mk k (PA k ⟨PA k f, hf⟩ + (1 / 4 : ℂ) • (f : HA k)) =ᵐ[volume] fun ξ : ℝ =>
      (1 / 2 + ξ * I) * (1 - (1 / 2 + ξ * I)) * Mk k (f : HA k) ξ

theorem casimir_core (k : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ∃ (h1 : coreV k g ∈ (PA k).domain) (h2 : PA k ⟨coreV k g, h1⟩ ∈ (PA k).domain),
      PA k ⟨PA k ⟨coreV k g, h1⟩, h2⟩ + (1 / 4 : ℂ) • coreV k g =ᵐ[petM k] fun y =>
        recL k (vkInv k g) y + V0 k * vkInv k g y
```

## Theorem 6.3

`T̃_k` with the kernel `(yy')^{1/2}(y+y')^{-k}` is diagonalized by `𝓜_k` with the symbol `Γ(k/2+iξ)Γ(k/2-iξ)/Γ(k)`.

```lean
-- Recency.lean
noncomputable def tKer (k : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ y' in Ioi (0 : ℝ),
    (((y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) : ℝ) : ℂ) * f y' * ((y' ^ (k - 2) : ℝ) : ℂ)

theorem tKer_phi {k : ℝ} (hk : 0 < k) (ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    tKer k (phi k ξ) y = symb k ξ * phi k ξ y ∧
    (symb k ξ : ℂ) = Gamma (k / 2 + ξ * I) * Gamma (k / 2 - ξ * I) / Gamma k

theorem vk_tKer (k : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    vk k (tKer k f) t = ∫ s, (ptFun k (t - s) : ℂ) * vk k f s
```

```lean
-- MellinModel.lean
theorem beta_diagonalization {k : ℝ} (hk : 0 < k) : ∃ T : HA k →L[ℂ] HA k,
    (∀ f : HA k, T f =ᵐ[petM k] tKer k f) ∧
    (∀ f : HA k, Mk k (T f) =ᵐ[volume] fun ξ => (symb k ξ : ℂ) * Mk k f ξ) ∧
    ‖T‖ ≤ symb k 0
```

## Definition 6.4

The signed Whittaker line at `n ≠ 0`, spanned by `e^{2πinx} e^{ikθ} W_{sgn(n)k/2,iξ}(4π|n|y)`.

```lean
-- WhittakerModel.lean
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

theorem whitLine_eq_span {n : ℝ} {s : ℂ} {m : ℤ} (h : jacquetConst n s (m / 2) ≠ 0) :
    whitLine s m n = Submodule.span ℂ {whitVec n s m}

theorem whitLine_unitary {n : ℝ} (hn : n ≠ 0) (ξ : ℝ) {m : ℤ} (hm : Odd m) :
    whitLine (1 / 2 + ξ * I) m n = Submodule.span ℂ {whitVec n (1 / 2 + ξ * I) m}
```

## Proposition 6.5

`a(r)n(x)a(r)^{-1} = n(rx)`; `ψ_n ↦ ψ_{rn}`; the radial argument `4π|n|y`.

```lean
-- Metaplectic.lean
theorem Mp.conj_mat (x : ℝ) {r : ℝ} (hr : 0 < r) :
    aMat r hr * nMat x * (aMat r hr)⁻¹ = nMat (r * x)

theorem Mp.conj_up (x : ℝ) {r : ℝ} (hr : 0 < r) :
    aUp r hr * nUp x * (aUp r hr)⁻¹ = nUp (r * x)
```

```lean
-- Comparison.lean
noncomputable def psiN (n x : ℝ) : ℂ := exp (2 * Real.pi * I * n * x)

theorem psiN_conj (n x : ℝ) {r : ℝ} (hr : 0 < r) (ψ : Mp → ℂ)
    (hψ : ∀ x, ψ (Mp.nUp x) = psiN n x) :
    ψ (Mp.aUp r hr * Mp.nUp x * (Mp.aUp r hr)⁻¹) = psiN (r * n) x

theorem radial_coupling (k n y : ℝ) (μ : ℂ) {r : ℝ} (hr : 0 < r) :
    whittaker (kap k (r * n)) μ (4 * Real.pi * |r * n| * y) =
      whittaker (kap k n) μ (4 * Real.pi * |n| * (r * y))
```

## Theorem 6.6

The Whittaker-Mellin bridge, `Re u > -1/2`, and its continuation; the denominators `Γ(u+1/4)` and `Γ(u+7/4)` at `k = 3/2`.

```lean
-- Whittaker.lean
theorem mellin_whittaker {κ μ u : ℂ} (h1 : 0 < (u + 1 / 2 + μ).re)
    (h2 : 0 < (u + 1 / 2 - μ).re) :
    ∫ t in Ioi (0 : ℝ), exp (-t / 2) * whittaker κ μ t * (t : ℂ) ^ (u - 1) =
      Gamma (u + 1 / 2 + μ) * Gamma (u + 1 / 2 - μ) / Gamma (u + 1 - κ)

noncomputable def bridge (n k ξ : ℝ) (u : ℂ) : ℂ :=
  ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) *
    (Gamma (u + 1 / 2 + ξ * I) * Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 1 - kap k n))

theorem whittaker_mellin_bridge {n : ℝ} (hn : n ≠ 0) (k ξ : ℝ) {u : ℂ} (hu : -1 / 2 < u.re) :
    ∫ y in Ioi (0 : ℝ), exp (-(2 * Real.pi * |n| * y)) *
      whittaker (kap k n) (ξ * I) (4 * Real.pi * |n| * y) * (y : ℂ) ^ (u - 1) =
      ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) *
        (Gamma (u + 1 / 2 + ξ * I) * Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 1 - kap k n))

theorem meromorphic_bridge {n : ℝ} (hn : n ≠ 0) (k ξ : ℝ) : Meromorphic (bridge n k ξ)

theorem bridge_pos {n : ℝ} (hn : 0 < n) (ξ : ℝ) {u : ℂ} (hu : -1 / 2 < u.re) :
    ∫ y in Ioi (0 : ℝ), exp (-(2 * Real.pi * n * y)) *
      whittaker (3 / 4) (ξ * I) (4 * Real.pi * n * y) * (y : ℂ) ^ (u - 1) =
      ((4 * Real.pi * n : ℝ) : ℂ) ^ (-u) *
        (Gamma (u + 1 / 2 + ξ * I) * Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 1 / 4))

theorem bridge_neg {n : ℝ} (hn : n < 0) (ξ : ℝ) {u : ℂ} (hu : -1 / 2 < u.re) :
    ∫ y in Ioi (0 : ℝ), exp (-(2 * Real.pi * |n| * y)) *
      whittaker (-3 / 4) (ξ * I) (4 * Real.pi * |n| * y) * (y : ℂ) ^ (u - 1) =
      ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) *
        (Gamma (u + 1 / 2 + ξ * I) * Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 7 / 4))
```

## Definition 6.7

The zero mode for `ξ ≠ 0`: `C₊ y^{1/2+iξ} + C₋ y^{1/2-iξ}`. At `ξ = 0` the second solution is `y^{1/2} log y`.

```lean
-- Comparison.lean
theorem zero_mode {s : ℂ} (hs : s ≠ 1 / 2) {w w' w'' : ℝ → ℂ}
    (h1 : ∀ y, 0 < y → HasDerivAt w (w' y) y) (h2 : ∀ y, 0 < y → HasDerivAt w' (w'' y) y) :
    (∀ y : ℝ, 0 < y → -(y : ℂ) ^ 2 * w'' y = s * (1 - s) * w y) ↔
      ∃ C D : ℂ, ∀ y : ℝ, 0 < y → w y = C * (y : ℂ) ^ s + D * (y : ℂ) ^ (1 - s)

theorem zero_mode_log : ∃ w w' w'' : ℝ → ℂ, (∀ y, 0 < y → w y = ((√y * Real.log y : ℝ) : ℂ)) ∧
    (∀ y, 0 < y → HasDerivAt w (w' y) y) ∧ (∀ y, 0 < y → HasDerivAt w' (w'' y) y) ∧
    (∀ y : ℝ, 0 < y → -(y : ℂ) ^ 2 * w'' y = 1 / 4 * w y) ∧
    ¬ ∃ C D : ℂ, ∀ y : ℝ, 0 < y →
      w y = C * (y : ℂ) ^ (1 / 2 : ℂ) + D * (y : ℂ) ^ (1 / 2 : ℂ)
```

## Definition 6.9 and the display (K-c)

The raw scalars, the defect `Δ_{3/2}` and its closed form; the relation of the raw scalar and the `c`-function.

```lean
-- Comparison.lean
noncomputable def cRaw (ξ : ℝ) : ℂ :=
  Gamma (3 / 4 + ξ * I) * Gamma (1 / 4 + ξ * I) / Gamma (1 + 2 * ξ * I)

noncomputable def cRawS (ξ : ℝ) : ℂ :=
  Gamma (3 / 4 - ξ * I) * Gamma (5 / 4 - ξ * I) / Gamma (1 - 2 * ξ * I)

noncomputable def defect (ξ : ℝ) : ℂ := (symb (3 / 2) ξ : ℂ) / (cRaw ξ * cRawS ξ)

theorem defect_eq (ξ : ℝ) : defect ξ = Gamma (1 + 2 * ξ * I) * Gamma (1 - 2 * ξ * I) /
    (Gamma (3 / 2) * Gamma (1 / 4 + ξ * I) * Gamma (5 / 4 - ξ * I))

theorem cRaw_mul_cStd {ξ : ℝ} (hξ : ξ ≠ 0) :
    cRaw ξ * cStd (1 / 2 + ξ * I) (3 / 2) =
      (I * ξ - 1 / 4) / (I * ξ + 1 / 4) * (Real.pi * 4 ^ (-(I * ξ)) / (I * ξ))

theorem normSq_cRaw {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖cRaw ξ‖ ^ 2 = Real.pi * Real.tanh (2 * Real.pi * ξ) / ξ
```

## Proposition 6.10

`a_{3/2} = Δ_{3/2} c^{raw} c^{raw,σ}`, and `Δ_{3/2}` is not identically `1`.

```lean
-- Comparison.lean
theorem symb_eq_defect_mul (ξ : ℝ) : (symb (3 / 2) ξ : ℂ) = defect ξ * cRaw ξ * cRawS ξ

theorem defect_ne_one : defect 0 ≠ 1
```

## Theorem 6.11

The eight items of the transfer datum at `k = 3/2`.

```lean
-- Main.lean
theorem transfer_datum (ξ : ℝ) :
    (∀ s : ℂ, RightType (3 / 2) (vec s 3) ∧ ∀ g, vec s 3 (g * Mp.eps) = -vec s 3 g) ∧
    (∀ n x y θ : ℝ, n ≠ 0 → ∀ hy : 0 < y, jacquetConst n (1 / 2 + ξ * I) (3 / 2) ≠ 0 ∧
      whitVec n (1 / 2 + ξ * I) 3 (Mp.nUp x * Mp.aUp y hy * Mp.kUp θ) =
        jacquetConst n (1 / 2 + ξ * I) (3 / 2) * (exp (2 * Real.pi * n * x * I) *
          exp (3 / 2 * θ * I) * whittaker (kap (3 / 2) n) (ξ * I) (4 * Real.pi * |n| * y))) ∧
    (∀ (f : (PA (3 / 2)).domain) (hf : PA (3 / 2) f ∈ (PA (3 / 2)).domain),
      Mk (3 / 2) (PA (3 / 2) ⟨PA (3 / 2) f, hf⟩ + (1 / 4 : ℂ) • (f : HA (3 / 2))) =ᵐ[volume]
        fun ξ : ℝ => ((ξ : ℂ) ^ 2 + 1 / 4) * Mk (3 / 2) (f : HA (3 / 2)) ξ) ∧
    (∀ f : ℝ → ℂ, TwiceDiff f → ∀ y : ℝ, 0 < y →
      pA (3 / 2) (pA (3 / 2) f) y + 1 / 4 * f y = -(y : ℂ) ^ 2 * deriv (deriv f) y -
        3 / 2 * y * deriv f y + 3 / 16 * f y) ∧
    (∃ T : HA (3 / 2) →L[ℂ] HA (3 / 2), (∀ f, T f =ᵐ[petM (3 / 2)] tKer (3 / 2) f) ∧
      ∀ f, Mk (3 / 2) (T f) =ᵐ[volume] fun ξ =>
        ((‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) : ℝ) : ℂ) * Mk (3 / 2) f ξ) ∧
    (∀ (n : ℝ) (u : ℂ), n ≠ 0 → -1 / 2 < u.re →
      ∫ y in Ioi (0 : ℝ), exp (-(2 * Real.pi * |n| * y)) *
        whittaker (kap (3 / 2) n) (ξ * I) (4 * Real.pi * |n| * y) * (y : ℂ) ^ (u - 1) =
        ((4 * Real.pi * |n| : ℝ) : ℂ) ^ (-u) * (Gamma (u + 1 / 2 + ξ * I) *
          Gamma (u + 1 / 2 - ξ * I) / Gamma (u + 1 - kap (3 / 2) n))) ∧
    (ξ ≠ 0 → ∀ w w' w'' : ℝ → ℂ, (∀ y, 0 < y → HasDerivAt w (w' y) y) →
      (∀ y, 0 < y → HasDerivAt w' (w'' y) y) →
      ((∀ y : ℝ, 0 < y → -(y : ℂ) ^ 2 * w'' y = ((ξ : ℂ) ^ 2 + 1 / 4) * w y) ↔
        ∃ C D : ℂ, ∀ y : ℝ, 0 < y →
          w y = C * (y : ℂ) ^ (1 / 2 + ξ * I) + D * (y : ℂ) ^ (1 / 2 - ξ * I))) ∧
    ((symb (3 / 2) ξ : ℂ) = defect ξ * cRaw ξ * cRawS ξ ∧ defect 0 ≠ 1)
```

## Theorem 7.1

The identity (13), written out, and `Δ_{3/2}(0) = 0.34336…`.

```lean
-- Comparison.lean
theorem knapp_stein :
    (∀ ξ : ℝ, ((‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) : ℝ) : ℂ) =
      defect ξ * (Gamma (3 / 4 + ξ * I) * Gamma (1 / 4 + ξ * I) / Gamma (1 + 2 * ξ * I)) *
        (Gamma (3 / 4 - ξ * I) * Gamma (5 / 4 - ξ * I) / Gamma (1 - 2 * ξ * I))) ∧
    ¬ ∀ ξ, defect ξ = 1

theorem defect_zero : defect 0 =
    ((1 / (Real.Gamma (3 / 2) * Real.Gamma (1 / 4) * Real.Gamma (5 / 4)) : ℝ) : ℂ)

theorem defect_num : ∃ x : ℝ, defect 0 = x ∧ 0.34336 < x ∧ x < 0.34337
```

## Theorem 7.3

The five parts.

```lean
-- Main.lean
theorem unified :
    ((∀ s : ℂ, 1 / 2 < s.re → jacquet 0 (vec s 3) =
        (exp (-(3 * Real.pi / 4) * I) * cStd s (3 / 2)) • vec (1 - s) 3) ∧
      ∀ s : ℂ, 1 / 2 < s.re → ∀ n : ℝ, n ≠ 0 → jacquet n (vec s 3) = whitVec n s 3) ∧
    (cFn (3 / 4) (3 / 2) = 0 ∧
      kerJ = (Submodule.span ℂ (range fun j : ℕ => vec (3 / 4) (3 + 4 * j)) : Set (Mp → ℂ)) ∧
      ∃ Φ : DK 3 →ₗ[ℂ] (Mp → ℂ), (∀ F : DK 3, HasBval 3 F (Φ F)) ∧ Function.Injective Φ ∧
        range Φ = kerJ ∧
        ∀ (h : Mp) (F G : DK 3), (G : ℍ → ℂ) = lrep 3 h F → Φ G = fun g => Φ F (g * h)) ∧
    (∀ F : ℂ → ℂ, InD (3 / 2) F → ∃ φ : ℝ → ℂ, InPhi (3 / 2) φ ∧
      (∀ z : ℂ, 0 < z.im → F z = synth φ z) ∧
      (∀ τ : ℂ, 0 < τ.im →
        eichler (3 / 2) F τ = synth (fun n => sigma (3 / 2) n * φ n) τ) ∧
      ((∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (2 * I) ^ (-1 / 2 : ℂ) *
        ∫ n in Ioi (0 : ℝ), sigma (3 / 2) n * ((‖φ n‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ u : ℝ, ipD (3 / 2) (dil (3 / 2) (Real.exp u) (lowF (3 / 2))) (lowF (3 / 2)) =
      (√2 : ℝ) * ∫ ξ : ℝ, (symb (3 / 2) ξ : ℂ) * exp (ξ * u * I)) ∧
    ∀ ξ : ℝ, ((‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) : ℝ) : ℂ) =
      (√Real.pi : ℝ) / Real.Gamma (3 / 2) * ∫ t in Ioi (0 : ℝ),
        whittaker (3 / 4) (ξ * I) t * whittaker (3 / 4) (1 / 4) t *
          (t : ℂ) ^ (-1 / 2 : ℂ) / t
```

## Theorem 7.3(2)

At `s = 3/4` the `K`-finite part of `ker 𝒥_0` is spanned by the `K`-types `3/2+2m`, `m ≥ 0`, and it is `D_{3/2}`. For the action `lrep` and the vectors `lowV` see Section 2.3 above.

```lean
-- Reducible.lean
theorem cFn_zero_iff (j : ℤ) : cFn (3 / 4) (((3 + 4 * j : ℤ) : ℝ) / 2) = 0 ↔ 0 ≤ j

theorem ker_jacquet_zero :
    {v | InPS (3 / 4) (((3 : ℤ) : ℝ) / 2) v ∧ KFinite v ∧ jacquet 0 v = 0} =
      (Submodule.span ℂ (range fun j : ℕ => vec (3 / 4) (3 + 4 * j)) : Set (Mp → ℂ))
```

```lean
-- LowestWeight.lean
noncomputable def infH : Filter ℍ := comap ((↑) : ℍ → ℂ) (cocompact ℂ)

def HasBval (m : ℤ) (F : ℍ → ℂ) (v : Mp → ℂ) : Prop :=
  ∀ g, Tendsto (fun τ : ℍ => ((τ : ℂ) ^ (1 / 2 : ℂ)) ^ m * lrep m g F τ) infH (𝓝 (v g))

theorem HasBval.lrep {m : ℤ} {F : ℍ → ℂ} {v : Mp → ℂ} (h : HasBval m F v) (h' : Mp) :
    HasBval m (lrep m h' F) fun g => v (g * h')
```

```lean
-- DiscreteSeries.lean
theorem lrep_inDH (m : ℤ) (g : Mp) {F : ℍ → ℂ} (hF : InDH m F) :
    InDH m (lrep m g F) ∧ ∫ τ : ℍ, ‖lrep m g F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) =
      ∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ)

theorem eq_smul_lowV {m : ℤ} {F : ℍ → ℂ} (hF : MDiff F) (h0 : F ≠ 0) {κ : ℝ}
    (hK : ∀ θ, lrep m (Mp.kUp θ) F = exp (κ * θ * I) • F) :
    ∃ j : ℕ, κ = m / 2 + 2 * j ∧ ∃ c : ℂ, F = c • lowV m j

def DK (m : ℤ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ {F | InDH m F ∧ ∃ κ : ℝ, ∀ θ, lrep m (Mp.kUp θ) F = exp (κ * θ * I) • F}

theorem DK_eq {m : ℤ} (hm : 2 < m) : DK m = Submodule.span ℂ (range (lowV m))

theorem hasBval_lowV (m : ℤ) (j : ℕ) : HasBval m (lowV m j) (vec (m / 4) (m + 4 * j))

def kerJ : Set (Mp → ℂ) :=
  {v | InPS (3 / 4) (((3 : ℤ) : ℝ) / 2) v ∧ KFinite v ∧ jacquet 0 v = 0}

theorem kernel_eq_lowest_weight :
    ∃ Φ : DK 3 →ₗ[ℂ] (Mp → ℂ), (∀ F : DK 3, HasBval 3 F (Φ F)) ∧ Function.Injective Φ ∧
      range Φ = kerJ ∧
      ∀ (j : ℕ) (h : lowV 3 j ∈ DK 3), Φ ⟨lowV 3 j, h⟩ = vec (3 / 4) (3 + 4 * j)
```

## Theorem 7.3(3)

`F = ∫_0^∞ φ(n)e^{2πinz}dn` with `∫_0^∞ |φ(n)|² n^{-1/2} dn < ∞` (Paley and Wiener); the Eichler operator multiplies `φ(n)` by `σ(3/2,n)`, as in the text after Theorem 4.6; the invariant norm is `(2i)^{-1/2}∫σ(3/2,n)|φ(n)|²dn`.

```lean
-- NormFormula.lean
def InPhi (k : ℝ) (φ : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable φ (volume.restrict (Ioi 0)) ∧
    IntegrableOn (fun n => ‖φ n‖ ^ 2 * n ^ (1 - k)) (Ioi 0)

noncomputable def synth (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ n in Ioi (0 : ℝ), φ n * exp (2 * Real.pi * I * n * z)

theorem plancherel_height {k : ℝ} (hk : 0 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) {y : ℝ} (hy : 0 < y)
    (hφ2 : IntegrableOn (fun n => ‖φ n‖ ^ 2 * Real.exp (-(4 * Real.pi * y * n))) (Ioi 0)) :
    Integrable (fun x : ℝ => ‖synth φ (pt (x, y))‖ ^ 2) ∧
    ∫ x : ℝ, ‖synth φ (pt (x, y))‖ ^ 2 =
      ∫ n in Ioi (0 : ℝ), ‖φ n‖ ^ 2 * Real.exp (-(4 * Real.pi * y * n))

theorem norm_synth {k : ℝ} (hk : 1 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) :
    InD k (synth φ) ∧
    ∫ p in uhp, ‖synth φ (pt p)‖ ^ 2 * p.2 ^ (k - 2) =
      Real.Gamma (k - 1) * ∫ n in Ioi (0 : ℝ), (4 * Real.pi * n) ^ (1 - k) * ‖φ n‖ ^ 2

theorem norm_eq_sigma {k : ℝ} (hk : 1 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) :
    ((∫ p in uhp, ‖synth φ (pt p)‖ ^ 2 * p.2 ^ (k - 2) : ℝ) : ℂ) =
      (2 * I) ^ (1 - (k : ℂ)) *
        ∫ n in Ioi (0 : ℝ), sigma k n * ((‖φ n‖ ^ 2 : ℝ) : ℂ)

theorem norm_three_halves {φ : ℝ → ℂ} (hφ : InPhi (3 / 2) φ) :
    ((∫ p in uhp, ‖synth φ (pt p)‖ ^ 2 * p.2 ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
      (2 * I) ^ (-1 / 2 : ℂ) *
        ∫ n in Ioi (0 : ℝ), sigma (3 / 2) n * ((‖φ n‖ ^ 2 : ℝ) : ℂ)

theorem eichler_synth {k : ℝ} (hk : 1 < k) (hk2 : k < 2) {φ : ℝ → ℂ} (hφ : InPhi k φ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    IntegrableOn (fun t : ℝ => synth φ (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0) ∧
    eichler k (synth φ) τ = synth (fun n => sigma k n * φ n) τ
```

```lean
-- PaleyWiener.lean
theorem paley_wiener {k : ℝ} (hk : 1 < k) {F : ℂ → ℂ} (hF : InD k F) :
    ∃ φ, InPhi k φ ∧ ∀ z : ℂ, 0 < z.im → F z = synth φ z
```

```lean
-- FourierD.lean
theorem inD_iff_synth {k : ℝ} (hk : 1 < k) (F : ℂ → ℂ) :
    InD k F ↔ ∃ φ, InPhi k φ ∧ ∀ z : ℂ, 0 < z.im → F z = synth φ z

theorem n_side {F : ℂ → ℂ} (hF : InD (3 / 2) F) :
    ∃ φ : ℝ → ℂ, InPhi (3 / 2) φ ∧ (∀ z : ℂ, 0 < z.im → F z = synth φ z) ∧
      (∀ τ : ℂ, 0 < τ.im →
        IntegrableOn (fun t : ℝ => F (τ + t * I) * (t * I) ^ (((3 / 2 : ℝ) : ℂ) - 2) * I) (Ioi 0) ∧
        eichler (3 / 2) F τ = synth (fun n => sigma (3 / 2) n * φ n) τ) ∧
      ((∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (2 * I) ^ (-1 / 2 : ℂ) *
        ∫ n in Ioi (0 : ℝ), sigma (3 / 2) n * ((‖φ n‖ ^ 2 : ℝ) : ℂ)
```

## Theorem 7.3(5)

The Mellin pairing of `W_{3/4,iξ}` with `W_{3/4,1/4}` is the `A`-side symbol.

```lean
-- Whittaker.lean
theorem symbol_eq_pairing (ξ : ℝ) :
    ((‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2) : ℝ) : ℂ) =
      (√Real.pi : ℝ) / Real.Gamma (3 / 2) * ∫ t in Ioi (0 : ℝ),
        whittaker (3 / 4) (ξ * I) t * whittaker (3 / 4) (1 / 4) t * (t : ℂ) ^ (-1 / 2 : ℂ) / t
```

## Theorem 1.2 and Theorem 7.4

The three formulas (K), (N), (A), and none of the representations descends to `SL₂(ℝ)`.

```lean
-- Main.lean
theorem inPS_eps {s : ℂ} {k : ℝ} {v : Mp → ℂ} (h : InPS s k v) (g : Mp) :
    v (g * Mp.eps) = exp (2 * Real.pi * k * I) * v g

theorem inPS_eps_three_halves {s : ℂ} {v : Mp → ℂ} (h : InPS s (3 / 2) v) (g : Mp) :
    v (g * Mp.eps) = -v g

theorem mp2_trinity :
    (∀ ξ : ℝ, ξ ≠ 0 → cStd (1 / 2 + ξ * I) (3 / 2) = Real.pi * 2 ^ (1 - 2 * ξ * I) *
      Gamma (2 * ξ * I) / (Gamma (5 / 4 + ξ * I) * Gamma (-1 / 4 + ξ * I))) ∧
    (∀ n : ℝ, 0 < n → sigma (3 / 2) n = exp (Real.pi / 4 * I) / (√(2 * n) : ℝ)) ∧
    (∀ ξ : ℝ, symb (3 / 2) ξ = ‖Gamma (3 / 4 + ξ * I)‖ ^ 2 / Real.Gamma (3 / 2)) ∧
    (∀ (s : ℂ) (v : Mp → ℂ), InPS s (3 / 2) v → ∀ g, v (g * Mp.eps) = -v g) ∧
    (∀ F : ℍ → ℂ, InDH 3 F → lrep 3 Mp.eps F = fun τ => -F τ) ∧
    (∀ s : ℂ, ¬ ∃ ρ : SL(2, ℝ) →* Module.End ℂ (PS s (3 / 2)),
      psRep s (3 / 2) = ρ.comp Mp.proj) ∧
    ¬ ∃ ρ : SL(2, ℝ) →* Module.End ℂ (DS 3), dsRep 3 = ρ.comp Mp.proj
```

```lean
-- Representations.lean
def PS (s : ℂ) (k : ℝ) : Submodule ℂ (Mp → ℂ) where
  carrier := {v | InPS s k v}
  add_mem' := fun {v w} hv hw => ⟨fun x y hy g => by
    simp only [Pi.add_apply]; rw [hv.1 x y hy, hw.1 x y hy]; ring, fun g => by
    simp only [Pi.add_apply]; rw [hv.2, hw.2]; ring⟩
  zero_mem' := ⟨fun x y hy g => by simp, fun g => by simp⟩
  smul_mem' := fun c v hv => ⟨fun x y hy g => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hv.1 x y hy]; ring, fun g => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hv.2]; ring⟩

noncomputable def psRep (s : ℂ) (k : ℝ) : Mp →* Module.End ℂ (PS s k) where
  toFun h :=
    { toFun := fun v => ⟨fun g => v.1 (g * h), InPS.translate v.2 h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v g; simp
  map_mul' h h' := by
    ext v g; simp [mul_assoc]

theorem psRep_descends_iff (s : ℂ) (m : ℤ) :
    (∃ ρ : SL(2, ℝ) →* Module.End ℂ (PS s (m / 2)), psRep s (m / 2) = ρ.comp Mp.proj) ↔
      Even m

theorem psRep_three_halves (s : ℂ) :
    ¬ ∃ ρ : SL(2, ℝ) →* Module.End ℂ (PS s (3 / 2)), psRep s (3 / 2) = ρ.comp Mp.proj

theorem lineRep_descends_iff {s : ℂ} (hs : s.re = 1 / 2) (m : ℤ) :
    (∃ ρ : SL(2, ℝ) →* (L2R →ₗᵢ[ℂ] L2R), lineRep hs m = ρ.comp Mp.proj) ↔ Even m

def DS (m : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {F | InDH m F}
  add_mem' := fun {F G} hF hG => by
    refine ⟨hF.1.add hG.1, ((hF.2.add hG.2).const_mul 2).mono' ?_ (.of_forall fun τ => ?_)⟩
    · have h1 : Continuous fun τ : ℍ => τ.im ^ (m / 2 : ℝ) :=
        UpperHalfPlane.continuous_im.rpow_const fun τ => Or.inl τ.im_pos.ne'
      exact (((hF.1.continuous.add hG.1.continuous).norm.pow 2).mul h1).aestronglyMeasurable
    · have h1 : 0 ≤ τ.im ^ (m / 2 : ℝ) := Real.rpow_nonneg τ.im_pos.le _
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      have h2 : ‖F τ + G τ‖ ^ 2 ≤ 2 * (‖F τ‖ ^ 2 + ‖G τ‖ ^ 2) := by
        have := norm_add_le (F τ) (G τ)
        nlinarith [norm_nonneg (F τ + G τ), sq_nonneg (‖F τ‖ - ‖G τ‖), norm_nonneg (F τ),
          norm_nonneg (G τ)]
      calc _ ≤ 2 * (‖F τ‖ ^ 2 + ‖G τ‖ ^ 2) * τ.im ^ (m / 2 : ℝ) := by gcongr
        _ = _ := by ring
  zero_mem' := ⟨mdifferentiable_const, by simp⟩
  smul_mem' := fun c F hF => by
    refine ⟨hF.1.const_smul c, (hF.2.const_mul (‖c‖ ^ 2)).congr (.of_forall fun τ => ?_)⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    ring

noncomputable def dsRep (m : ℤ) : Mp →* Module.End ℂ (DS m) where
  toFun g :=
    { toFun := fun F => ⟨lrep m g F.1, (lrep_inDH m g F.2).1⟩
      map_add' := fun F G => Subtype.ext (slash_add m _ F.1 G.1)
      map_smul' := fun c F => Subtype.ext (slash_smul m _ c F.1) }
  map_one' := by
    ext F : 2; exact lrep_one m F.1
  map_mul' g h := by
    ext F : 2; exact lrep_mul m g h F.1

theorem dsRep_descends_iff {m : ℤ} (hm : 2 < m) :
    (∃ ρ : SL(2, ℝ) →* Module.End ℂ (DS m), dsRep m = ρ.comp Mp.proj) ↔ Even m

theorem dsRep_three_halves :
    ¬ ∃ ρ : SL(2, ℝ) →* Module.End ℂ (DS 3), dsRep 3 = ρ.comp Mp.proj
```

## Corollary 7.5, the mathematical content

`k̃(2π)` is the non-trivial element of the kernel; a representation descends exactly when it acts trivially; the `K`-type `3/2` does not occur in representations of `SL₂(ℝ)`.

```lean
-- Cocycle.lean
theorem descends_iff {M : Type*} [Monoid M] (ρ : Mp →* M) :
    (∃ ρ' : SL(2, ℝ) →* M, ρ = ρ'.comp Mp.proj) ↔ ρ (Mp.kUp (2 * Real.pi)) = 1

theorem type_integral {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : SL(2, ℝ) →* (V →ₗ[ℂ] V))
    {v : V} (hv : v ≠ 0) {κ : ℝ} (h : ∀ θ : ℝ, ρ (Mp.kMat θ) v = exp (κ * θ * I) • v) :
    (∃ n : ℤ, κ = n) ∧ κ ≠ 3 / 2
```

## Section 8, the two `A`-realizations

`-y²∂_y²` on the zero mode, the conjugate operator `-y²∂_y² - ky∂_y + k(2-k)/4` with the eigenfunctions `y^{(1-k)/2±iξ}` and the eigenvalue `ξ²+¼`, diagonalized by `𝓜_k`. See also Propositions 5.2 and 6.2 above.

```lean
-- Recency.lean
theorem laplacian_of_im (k : ℝ) (F : ℝ → ℂ) (z : ℂ) :
    laplacian k (fun z => F z.im) z = -(z.im : ℂ) ^ 2 * deriv (deriv F) z.im

theorem recL_conj (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    recL k f y + V0 k * f y = ((y ^ (-(k / 2)) : ℝ) : ℂ) *
      (-(y : ℂ) ^ 2 * deriv (deriv fun t : ℝ => ((t ^ (k / 2) : ℝ) : ℂ) * f t) y)

theorem casimir_phi (k ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    recL k (phi k ξ) y + V0 k * phi k ξ y = ((ξ ^ 2 + 1 / 4 : ℝ) : ℂ) * phi k ξ y ∧
    ((ξ ^ 2 + 1 / 4 : ℝ) : ℂ) = (1 / 2 + ξ * I) * (1 - (1 / 2 + ξ * I))
```

```lean
-- Corrections.lean
noncomputable def eulerD (f : ℝ → ℂ) (y : ℝ) : ℂ := y * deriv f y

theorem casimir_euler (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    recL k f y + V0 k * f y =
      -eulerD (eulerD f) y + (1 - k) * eulerD f y + k * (2 - k) / 4 * f y
```

## Section 8, the two `K`-spectra

The principal series has the `K`-types `k+2m`, `m ∈ ℤ`; the lowest-weight constituent has `k, k+2, k+4, …`.

```lean
-- Reducible.lean
theorem kFinite_inPS (s : ℂ) (m : ℤ) :
    {v | InPS s (m / 2) v ∧ KFinite v} =
      (Submodule.span ℂ (range fun j : ℤ => vec s (m + 4 * j)) : Set (Mp → ℂ))
```

```lean
-- DiscreteSeries.lean
theorem DK_eq {m : ℤ} (hm : 2 < m) : DK m = Submodule.span ℂ (range (lowV m))
```

## Section 8, the scalar of a triangle of models

Intertwiners between the models of an irreducible representation compose to a scalar around a triangle, by Schur's lemma; the scalar can be normalized to `1`. If `ρ(g)ρ(h) = ω(g,h)ρ(gh)`, then `ω` satisfies the cocycle identity, and another choice of the lift changes `ω` by a coboundary.

```lean
-- Corrections.lean
def Irr (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ x ∈ S, ρ g x ∈ S) → S = ⊥ ∨ S = ⊤

-- assumes [CompleteSpace H]
theorem schur {ρ : G →* (H ≃ₗᵢ[ℂ] H)} (hρ : Irr ρ) {T : H →L[ℂ] H}
    (h : ∀ g x, T (ρ g x) = ρ g (T x)) : ∃ c : ℂ, T = c • 1

-- assumes [CompleteSpace H]
theorem triangle_scalar {ρK : G →* (H ≃ₗᵢ[ℂ] H)} (hρ : Irr ρK) {ρA : G →* (H₂ ≃ₗᵢ[ℂ] H₂)}
    {ρN : G →* (H₃ ≃ₗᵢ[ℂ] H₃)} {TAK : H →L[ℂ] H₂} {TNA : H₂ →L[ℂ] H₃} {TKN : H₃ →L[ℂ] H}
    (h1 : ∀ g x, TAK (ρK g x) = ρA g (TAK x)) (h2 : ∀ g x, TNA (ρA g x) = ρN g (TNA x))
    (h3 : ∀ g x, TKN (ρN g x) = ρK g (TKN x)) :
    ∃ Ω : ℂ, ∀ x, TKN (TNA (TAK x)) = Ω • x

theorem triangle_normalize {TAK : H →L[ℂ] H₂} {TNA : H₂ →L[ℂ] H₃} {TKN : H₃ →L[ℂ] H} {Ω : ℂ}
    (hΩ : Ω ≠ 0) (h : ∀ x, TKN (TNA (TAK x)) = Ω • x) (x : H) :
    (Ω⁻¹ • TKN) (TNA (TAK x)) = x

theorem multiplier_cocycle [Nontrivial V] {ρ : G → V ≃ₗ[ℂ] V} {ω : G → G → ℂ}
    (h : ∀ g h v, ρ g (ρ h v) = ω g h • ρ (g * h) v) (g k l : G) :
    ω g k * ω (g * k) l = ω k l * ω g (k * l)

theorem multiplier_change {ρ : G → V ≃ₗ[ℂ] V} {ω : G → G → ℂ}
    (h : ∀ g h v, ρ g (ρ h v) = ω g h • ρ (g * h) v) {b : G → ℂ} (hb : ∀ g, b g ≠ 0) (g k : G)
    (v : V) : b g • ρ g (b k • ρ k v) =
      (b g * b k * (b (g * k))⁻¹ * ω g k) • (b (g * k) • ρ (g * k) v)
```

## Section 8, the square-root automorphy cocycle

`ω` takes values in `{±1}`, satisfies the cocycle identity, and its class in `H²(SL₂(ℝ),{±1})` is not trivial.

```lean
-- Cocycle.lean
noncomputable def omega (γ₁ γ₂ : SL(2, ℝ)) : ℂ :=
  jac γ₁ (γ₂ • 𝐢) ^ (1 / 2 : ℂ) * jac γ₂ 𝐢 ^ (1 / 2 : ℂ) / jac (γ₁ * γ₂) 𝐢 ^ (1 / 2 : ℂ)

theorem omega_eq (γ₁ γ₂ : SL(2, ℝ)) : (omega γ₁ γ₂ = 1 ∨ omega γ₁ γ₂ = -1) ∧ ∀ τ : ℍ,
    jac γ₁ (γ₂ • τ) ^ (1 / 2 : ℂ) * jac γ₂ τ ^ (1 / 2 : ℂ) / jac (γ₁ * γ₂) τ ^ (1 / 2 : ℂ) =
      omega γ₁ γ₂

theorem omega_cocycle (g h l : SL(2, ℝ)) :
    omega g h * omega (g * h) l = omega h l * omega g (h * l)

theorem omega_not_coboundary : ¬ ∃ b : SL(2, ℝ) → ℂ, (∀ g, b g = 1 ∨ b g = -1) ∧
    ∀ g h, omega g h = b g * b h * (b (g * h))⁻¹
```

## Section 8, the precise flattening obstruction

For `0 → C → E → Q → 0`: `β ∈ H¹(Γ,Q)` lifts to `H¹(Γ,E)` exactly when `∂β = 0`; `[α] ∈ H¹(Γ,E)` comes from `H¹(Γ,C)` exactly when its image in `H¹(Γ,Q)` is `0`; `∂` of this image is always `0`.

```lean
-- Corrections.lean
theorem lifts_iff (hX : X.ShortExact) (β : groupCohomology X.X₃ 1) :
    (∃ α : groupCohomology X.X₂ 1, map (MonoidHom.id Γ) X.g 1 α = β) ↔
      δ hX 1 2 rfl β = 0

theorem flattens_iff (hX : X.ShortExact) (α : groupCohomology X.X₂ 1) :
    (∃ γ : groupCohomology X.X₁ 1, map (MonoidHom.id Γ) X.f 1 γ = α) ↔
      map (MonoidHom.id Γ) X.g 1 α = 0

theorem boundary_of_image (hX : X.ShortExact) (α : groupCohomology X.X₂ 1) :
    δ hX 1 2 rfl (map (MonoidHom.id Γ) X.g 1 α) = 0
```

## Proposition 9.1

Two singular modes with spectra at `±ω`, equal magnitude and phase difference `±π/2` span a plane on which translation acts by rotations.

```lean
-- Attention.lean
noncomputable def mode (ω : ℝ) (c : ℂ) (n : ℤ) : ℝ := 2 * (c * exp (ω * n * I)).re

theorem rope_quadrature {ω : ℝ} (h1 : 0 < ω) (h2 : ω < Real.pi) {c₁ c₂ : ℂ} (h0 : c₁ ≠ 0)
    (hn : ‖c₂‖ = ‖c₁‖) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ha : ((arg c₂ - arg c₁ : ℝ) : Real.Angle) = ((ε * (Real.pi / 2) : ℝ) : Real.Angle)) :
    (∃ a φ : ℝ, 0 < a ∧ ∀ n : ℤ, mode ω c₁ n = a * Real.cos (ω * n + φ) ∧
      mode ω c₂ n = -ε * a * Real.sin (ω * n + φ)) ∧
    (∀ m n : ℤ,
      mode ω c₁ (n + m) = Real.cos (ε * (ω * m)) * mode ω c₁ n +
        Real.sin (ε * (ω * m)) * mode ω c₂ n ∧
      mode ω c₂ (n + m) = -Real.sin (ε * (ω * m)) * mode ω c₁ n +
        Real.cos (ε * (ω * m)) * mode ω c₂ n) ∧
    LinearIndependent ℝ ![mode ω c₁, mode ω c₂] ∧
    ∃ C : ℂ, C ≠ 0 ∧ ∀ n : ℤ,
      (mode ω c₁ n : ℂ) - ε * I * mode ω c₂ n = C * exp (ω * n * I)
```

## Proposition 9.2

If `log p(d) = α - λd + o(1)` for `d → ∞`, then `p(d+m)/p(d) → e^{-λm}` for every `m ≥ 0`: in the limit the head realizes an exponential character of the translation semigroup.

```lean
-- Attention.lean
theorem alibi_character {p : ℕ → ℝ} (hp : ∀ d, 0 < p d) {α l : ℝ}
    (h : Tendsto (fun d => Real.log (p d) - (α - l * d)) atTop (𝓝 0)) :
    Tendsto (fun d => p d * Real.exp (l * d)) atTop (𝓝 (Real.exp α)) ∧
    ∀ m : ℕ, Tendsto (fun d => p (d + m) / p d) atTop (𝓝 (Real.exp (-(l * m))))
```

## Proposition 9.3 (Two tokens)

Let `u₁`, `u₂` be orthonormal real vectors that vanish outside two positions `p < q`, neither of them on one position alone, and `d = q - p`. (i) Among the real frequencies `0 < ω < π` the product `|û₁(ω) û₂(ω)|` is largest exactly where `cos(ωd) = 0`, and there the phases differ by `π/2`. (ii) If only `ω = 2πj/T` with `0 < j < T/2` are allowed and `T` does not divide `6d`, then at the largest product the phases differ from `π/2` by at most `π/10`. In Lean the vectors are functions on `ℕ` of which the values at `0, …, T-1` count, and the phase difference is Mathlib's `angle` in `ℂ`. `abs_angle_sub_isLeast` proves that `|angle - π/2|` is the distance of the phase difference to the nearest odd multiple of `π/2`, so it is counted up to sign and up to `π`. `two_tokens` is the calculation for part (i), and `two_tokens_real` is part (i), with the list of these `d` frequencies. `two_tokens_discrete` is part (ii): a largest product exists, it is not zero, and the bound holds at every `j` where it is attained. `gap_isLeast` and `gap_bound` are the case list of the proof with `T' = T/gcd(d,T)`. The last three theorems show that the bounds cannot be improved, and that the condition on `6d` is needed whenever there is a frequency at all.

```lean
-- PhaseTest.lean
theorem two_tokens (θ ω p q : ℝ) :
    let C₁ := Real.cos θ * Real.cos (ω * p) + Real.sin θ * Real.cos (ω * q)
    let S₁ := Real.cos θ * Real.sin (ω * p) + Real.sin θ * Real.sin (ω * q)
    let C₂ := -Real.sin θ * Real.cos (ω * p) + Real.cos θ * Real.cos (ω * q)
    let S₂ := -Real.sin θ * Real.sin (ω * p) + Real.cos θ * Real.sin (ω * q)
    (C₁ ^ 2 + S₁ ^ 2) * (C₂ ^ 2 + S₂ ^ 2)
        = 1 - Real.sin (2 * θ) ^ 2 * Real.cos (ω * (q - p)) ^ 2 ∧
    C₁ * C₂ + S₁ * S₂ = Real.cos (2 * θ) * Real.cos (ω * (q - p)) ∧
    (Real.sin (2 * θ) ≠ 0 →
      (C₁ ^ 2 + S₁ ^ 2) * (C₂ ^ 2 + S₂ ^ 2) ≤ 1 ∧
      ((C₁ ^ 2 + S₁ ^ 2) * (C₂ ^ 2 + S₂ ^ 2) = 1 ↔ Real.cos (ω * (q - p)) = 0))
```

```lean
-- TwoTokens.lean
noncomputable def hat (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ℂ :=
  ∑ n ∈ range T, (u n : ℂ) * Complex.exp (((-(ω * n) : ℝ) : ℂ) * Complex.I)

theorem hat_eq (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) :
    hat T u ω = cosSum T u ω - sinSum T u ω * Complex.I

theorem abs_angle_sub_isLeast {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (α β : ℝ) :
    IsLeast {x : ℝ | ∃ m : ℤ, x = |α - β - (2 * m + 1) * (Real.pi / 2)|}
      |angle (r * Complex.exp (α * Complex.I)) (s * Complex.exp (β * Complex.I))
        - Real.pi / 2|

structure TwoTokens (T p q : ℕ) (u₁ u₂ : ℕ → ℝ) : Prop where
  lt : p < q
  lt_length : q < T
  zero₁ : ∀ n < T, n ≠ p → n ≠ q → u₁ n = 0
  zero₂ : ∀ n < T, n ≠ p → n ≠ q → u₂ n = 0
  norm₁ : ∑ n ∈ range T, u₁ n ^ 2 = 1
  norm₂ : ∑ n ∈ range T, u₂ n ^ 2 = 1
  orthogonal : ∑ n ∈ range T, u₁ n * u₂ n = 0
  spread₁ : ∀ m, ∃ n < T, n ≠ m ∧ u₁ n ≠ 0
  spread₂ : ∀ m, ∃ n < T, n ≠ m ∧ u₂ n ≠ 0

theorem twoTokens_of_angle {T p q : ℕ} (hpq : p < q) (hq : q < T) {θ : ℝ}
    (hθ : Real.sin (2 * θ) ≠ 0) :
    TwoTokens T p q (fun n => if n = p then Real.cos θ else if n = q then Real.sin θ else 0)
      (fun n => if n = p then -Real.sin θ else if n = q then Real.cos θ else 0)

theorem two_tokens_real {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂) :
    (∀ ω ∈ Set.Ioo 0 Real.pi,
      IsMaxOn (fun ω => ‖hat T u₁ ω * hat T u₂ ω‖) (Set.Ioo 0 Real.pi) ω ↔
        Real.cos (ω * (q - p : ℕ)) = 0) ∧
    (∀ ω, Real.cos (ω * (q - p : ℕ)) = 0 →
      ‖hat T u₁ ω * hat T u₂ ω‖ = 1 ∧ angle (hat T u₁ ω) (hat T u₂ ω) = Real.pi / 2) ∧
    ∀ ω, ω ∈ Set.Ioo 0 Real.pi ∧ Real.cos (ω * (q - p : ℕ)) = 0 ↔
      ∃ m < q - p, ω = (2 * m + 1) * Real.pi / (2 * (q - p : ℕ))

noncomputable def gap (t : ℕ) : ℝ :=
  if 4 ∣ t then 0 else if 2 ∣ t then Real.pi / t else Real.pi / (2 * t)

theorem gap_isLeast {T : ℕ} (hT : 3 ≤ T) (d : ℕ) :
    IsLeast {x : ℝ | ∃ j : ℕ, 0 < j ∧ 2 * j < T ∧
        ∃ m : ℤ, x = |freq T j * d - (2 * m + 1) * (Real.pi / 2)|} (gap (T / Nat.gcd d T))

theorem gap_bound {T : ℕ} (hT : 0 < T) (d : ℕ) :
    (T ∣ 6 * d ↔ T / Nat.gcd d T ∈ ({1, 2, 3, 6} : Finset ℕ)) ∧
      (¬ T ∣ 6 * d → gap (T / Nat.gcd d T) ≤ Real.pi / 10) ∧
      (T ∣ 6 * d → Real.pi / 6 ≤ gap (T / Nat.gcd d T))

def LargestAt (T : ℕ) (u₁ u₂ : ℕ → ℝ) (j : ℕ) : Prop :=
  0 < j ∧ 2 * j < T ∧ ∀ i, 0 < i → 2 * i < T →
    ‖hat T u₁ (freq T i) * hat T u₂ (freq T i)‖ ≤ ‖hat T u₁ (freq T j) * hat T u₂ (freq T j)‖

theorem two_tokens_gap {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂) {j : ℕ}
    (hj : LargestAt T u₁ u₂ j) :
    |angle (hat T u₁ (freq T j)) (hat T u₂ (freq T j)) - Real.pi / 2| ≤
      gap (T / Nat.gcd (q - p) T)

theorem two_tokens_discrete {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂)
    (hT : ¬ T ∣ 6 * (q - p)) :
    (∃ j, LargestAt T u₁ u₂ j) ∧ ∀ j, LargestAt T u₁ u₂ j →
      hat T u₁ (freq T j) * hat T u₂ (freq T j) ≠ 0 ∧
      |angle (hat T u₁ (freq T j)) (hat T u₂ (freq T j)) - Real.pi / 2| ≤ Real.pi / 10

theorem two_tokens_sharp {T p q : ℕ} (hT : 3 ≤ T) (hpq : p < q) (hq : q < T) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ u₁ u₂ : ℕ → ℝ, TwoTokens T p q u₁ u₂ ∧ (∃ j, LargestAt T u₁ u₂ j) ∧
      ∀ j, LargestAt T u₁ u₂ j → hat T u₁ (freq T j) * hat T u₂ (freq T j) ≠ 0 ∧
        gap (T / Nat.gcd (q - p) T) - ε <
          |angle (hat T u₁ (freq T j)) (hat T u₂ (freq T j)) - Real.pi / 2|

theorem two_tokens_excluded {T p q : ℕ} (hT : 3 ≤ T) (hpq : p < q) (hq : q < T)
    (h : T ∣ 6 * (q - p)) :
    ∃ u₁ u₂ : ℕ → ℝ, TwoTokens T p q u₁ u₂ ∧ (∃ j, LargestAt T u₁ u₂ j) ∧
      ∀ j, LargestAt T u₁ u₂ j → hat T u₁ (freq T j) * hat T u₂ (freq T j) ≠ 0 ∧
        Real.pi / 10 < |angle (hat T u₁ (freq T j)) (hat T u₂ (freq T j)) - Real.pi / 2|

theorem two_tokens_five {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ u₂ : ℕ → ℝ, TwoTokens 5 0 1 u₁ u₂ ∧ (∃ j, LargestAt 5 u₁ u₂ j) ∧
      ∀ j, LargestAt 5 u₁ u₂ j → hat 5 u₁ (freq 5 j) * hat 5 u₂ (freq 5 j) ≠ 0 ∧
        Real.pi / 10 - ε < |angle (hat 5 u₁ (freq 5 j)) (hat 5 u₂ (freq 5 j)) - Real.pi / 2|
```

## Proposition 9.4

For orthogonal vectors with the shares `e₁`, `e₂` of their energies at `±ω`, `|cos Δφ| ≤ √((1-e₁)(1-e₂)/(e₁e₂))`. The Lean statement is the square of this, without denominators. With shares above 72.4 % the phases differ from `π/2` by less than `π/8`: `|cos Δφ| < cos(3π/8)`.

```lean
-- PhaseTest.lean
noncomputable def cosSum (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ℝ := ∑ n ∈ range T, u n * Real.cos (ω * n)

noncomputable def sinSum (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ℝ := ∑ n ∈ range T, u n * Real.sin (ω * n)

noncomputable def energy (T : ℕ) (u : ℕ → ℝ) : ℝ := ∑ n ∈ range T, u n ^ 2

noncomputable def share (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ℝ :=
  2 * (cosSum T u ω ^ 2 + sinSum T u ω ^ 2) / (T * energy T u)

noncomputable def freq (T j : ℕ) : ℝ := 2 * Real.pi * j / T

theorem energy_phase {T j : ℕ} (h0 : 0 < j) (h1 : 2 * j < T) {u v : ℕ → ℝ}
    (hu : 0 < energy T u) (hv : 0 < energy T v) (h : ∑ n ∈ range T, u n * v n = 0) :
    share T u (freq T j) * share T v (freq T j) *
        (cosSum T u (freq T j) * cosSum T v (freq T j)
          + sinSum T u (freq T j) * sinSum T v (freq T j)) ^ 2
      ≤ (1 - share T u (freq T j)) * (1 - share T v (freq T j)) *
        ((cosSum T u (freq T j) ^ 2 + sinSum T u (freq T j) ^ 2) *
          (cosSum T v (freq T j) ^ 2 + sinSum T v (freq T j) ^ 2))

theorem energy_phase_close {T j : ℕ} (h0 : 0 < j) (h1 : 2 * j < T) {u v : ℕ → ℝ}
    (hu : 0 < energy T u) (hv : 0 < energy T v) (h : ∑ n ∈ range T, u n * v n = 0)
    (h2 : 0.724 < share T u (freq T j)) (h3 : 0.724 < share T v (freq T j)) :
    |cosSum T u (freq T j) * cosSum T v (freq T j) + sinSum T u (freq T j) * sinSum T v (freq T j)|
      < Real.cos (3 * Real.pi / 8) *
        (√(cosSum T u (freq T j) ^ 2 + sinSum T u (freq T j) ^ 2) *
          √(cosSum T v (freq T j) ^ 2 + sinSum T v (freq T j) ^ 2))
```

## Proposition 9.5

(i) For a matrix without negative entries the first key-side mode has one sign, if it is unique up to its sign. (ii) A vector without negative entries has at most `2/3` of its energy at `±ω`, and at most `1/2` if the period of `ω` is even. The value `2/3` is attained for `T = 3`, and `1/2` for `T = 4`.

```lean
-- PhaseTest.lean
theorem first_mode_one_signed {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i k, 0 ≤ A i k) {u : n → ℝ} (hu : ∑ k, u k ^ 2 = 1)
    (hmax : ∀ v : n → ℝ, ∑ k, v k ^ 2 = 1 →
      ∑ i, (∑ k, A i k * v k) ^ 2 ≤ ∑ i, (∑ k, A i k * u k) ^ 2) :
    (∑ k, |u k| ^ 2 = 1 ∧
      ∑ i, (∑ k, A i k * |u k|) ^ 2 = ∑ i, (∑ k, A i k * u k) ^ 2) ∧
    ((∀ v : n → ℝ, ∑ k, v k ^ 2 = 1 →
        ∑ i, (∑ k, A i k * v k) ^ 2 = ∑ i, (∑ k, A i k * u k) ^ 2 → v = u ∨ v = -u) →
      (∀ k, 0 ≤ u k) ∨ ∀ k, u k ≤ 0)

theorem share_le_of_nonneg {T j : ℕ} (h0 : 0 < j) (h1 : 2 * j < T) {u : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hE : 0 < energy T u) :
    share T u (freq T j) ≤ 2 / 3 ∧
    (Even (T / Nat.gcd j T) → share T u (freq T j) ≤ 1 / 2)

theorem share_eq_two_thirds : share 3 (fun n => if n = 0 then 1 else 0) (freq 3 1) = 2 / 3

theorem share_eq_half : share 4 (fun n => if n = 0 then 1 else 0) (freq 4 1) = 1 / 2
```
